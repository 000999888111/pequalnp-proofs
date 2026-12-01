import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_113693__k12

namespace Lower

namespace Elimination

namespace PEqualNP.Outside.L_meta_40007.Base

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

theorem gate_elim_one (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Sum.inl b ∈ ins) : ∃ c, (simplify op m ins).2 = Sum.inl c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Sum.inl false) = Sum.inl c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Sum.inl false) = Sum.inl (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Sum.inl false) = Sum.inl c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Sum.inl false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩

theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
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
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Sum.inl false) ≠ Sum.inl c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Sum.inl false) = Sum.inl b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Sum.inl false)
      = Sum.inl b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1

theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      statVal (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y))
        ((elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) ≠ Sum.inl c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) with
  | inl c => exact absurd hst (hout b c)
  | inr j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

theorem snoc_swap (n : ℕ) (p : Fin (n + 1)) (x : Fin (n + 1) → Bool) (b : Bool) :
    (Fin.snoc (fun j : Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
        Fin (n + 1) → Bool) ∘ (Equiv.swap p (Fin.last n))
      = Function.update x p b := by
  funext j
  simp only [Function.comp_apply]
  by_cases hj : j = p
  · subst hj
    rw [Equiv.swap_apply_left, Fin.snoc_last, Function.update_self]
  · have hl : Equiv.swap p (Fin.last n) j ≠ Fin.last n := by
      intro e
      apply hj
      have := congrArg (Equiv.swap p (Fin.last n)) e
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    obtain ⟨t, ht⟩ := Fin.exists_castSucc_eq.2 hl
    rw [← ht, Fin.snoc_castSucc, ht, Equiv.swap_apply_self, Function.update_of_ne hj]

theorem one_gate_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s' : ℕ, s' + 1 ≤ s ∧
      HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s' := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) s := relabel_size (⇑σ) f s h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by simp [hσ, Equiv.swap_apply_right]
    rw [this]; exact hx0
  have hnc' : ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    obtain ⟨x, y, hxy⟩ := hnc
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  obtain ⟨s', hs, h'⟩ := gate_elim_one n _ b s hdep' hnc' hg
  refine ⟨s', hs, ?_⟩
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s' h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''

theorem gate_elim_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s' := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) s := relabel_size (⇑σ) f s h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by simp [hσ, Equiv.swap_apply_right]
    rw [this]; exact hx0
  have hnc' : ∀ b : Bool, ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    intro b
    obtain ⟨x, y, hxy⟩ := hnc b
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  obtain ⟨b, s', hs, h'⟩ := gate_elim_two n _ s hdep' hnc' hg
  refine ⟨b, s', hs, ?_⟩
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s' h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''

end PEqualNP.Outside.L_meta_40007.Base

end Elimination

namespace Donor0

namespace PEqualNP.Outside.V_meta_76760__k10

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

lemma wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

lemma wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w =
        wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

lemma length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

lemma getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

lemma getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

lemma getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def depGate {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

lemma mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

lemma mem_depGate {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ depGate L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def depsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [depGate L g]) L

lemma depsFrom_append {n : ℕ} (gs gs' : List Gate) (L : List (Finset (Fin n))) :
    depsFrom (gs ++ gs') L = depsFrom gs' (depsFrom gs L) := by
  simp [depsFrom, List.foldl_append]

lemma length_depsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (depsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; simp [depsFrom]
  | cons g gs ih =>
    intro L
    have : depsFrom (g :: gs) L = depsFrom gs (L ++ [depGate L g]) := rfl
    rw [this, ih]; simp; omega

def initDeps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

lemma agree_step {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (depsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [depGate L g])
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
      exact h3 a (fun i hi => hj i ((mem_depGate L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

lemma agree_init {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (initDeps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [initDeps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [initDeps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

lemma normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

lemma normGate_ok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate]

lemma wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w =
        wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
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

def simpGate (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

lemma simpGate_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simpGate op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simpGate] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simpAnd, Ok]
    subst g; simp
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simpOr, Ok]
    subst g; simp
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp_all [simpNot, Ok]
    subst g; simp
  · simp at hg
  · simp at hg

lemma simpGate_const_none (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simpGate op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simpGate, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simpGate, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simpGate, simpNot]

def isOr : GateOp → Bool
  | GateOp.or => true
  | _ => false

lemma simpGate_kill_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : Sum.inl (isOr op) ∈ ins) :
    (simpGate op m ins).1 = none ∧ ∃ c, (simpGate op m ins).2 = Sum.inl c := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [isOr, simpGate, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [isOr, simpGate, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [isOr, simpGate, simpNot]

lemma simpGate_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simpGate op w.length ins).1.toList.length) (simpGate op w.length ins).2 ∧
    statVal (wiresFrom (simpGate op w.length ins).1.toList w) (simpGate op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simpGate, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simpGate, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
        simp_all [simpGate, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simpGate, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simpGate, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
        simp_all [simpGate, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simpGate, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simpGate, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simpGate g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simpGate g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

lemma elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

lemma elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

lemma elim_len1 (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

lemma elim_getD_lt (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

lemma opt_toList_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

lemma elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simpGate_ok _ _ _ g' (by simpa using h1)

lemma elim_len_le (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := opt_toList_le (simpGate g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

lemma elim_drops_one (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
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
      have hnone : (simpGate g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simpGate_const_none
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simpGate g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len_le n gs (elimStep n acc g)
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
        have := opt_toList_le (simpGate g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

lemma statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

lemma statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

lemma elim_inv (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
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
    have hs := simpGate_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simpGate g.op (n + acc.2.length) ins with hr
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

def initStat (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

lemma inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStat n b, []) := by
  refine ⟨by simp [initStat], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStat]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStat]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

lemma ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

lemma deps_avoid_set (n : ℕ) (S : Finset ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ S, a ∉ g.inputs) → (∀ j : ℕ, j ∉ S → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ∉ S → Fin.last n ∉ (depsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [depGate L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_depGate L g _).1 hmem
      exact h a (fun haS => hno g List.mem_cons_self a haS ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

lemma initDeps_getD (m j : ℕ) (h : j < m) : (initDeps m).getD j ∅ = {⟨j, h⟩} := by
  simp [initDeps, h]

lemma initDeps_last (n : ℕ) : ∀ j : ℕ, j ≠ n → Fin.last n ∉ (initDeps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (initDeps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := initDeps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [initDeps]; omega)]; simp

lemma split_first_mem {α : Type} (P : α → Prop) [DecidablePred P] :
    ∀ l : List α, (∃ x ∈ l, P x) → ∃ pre x post, l = pre ++ x :: post ∧ (∀ y ∈ pre, ¬ P y) ∧ P x
  | [], h => by obtain ⟨_, hx, _⟩ := h; simp at hx
  | a :: l, h => by
    by_cases ha : P a
    · exact ⟨[], a, l, rfl, fun _ hy => by simp at hy, ha⟩
    · have h' : ∃ x ∈ l, P x := by
        obtain ⟨x, hx, hpx⟩ := h
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd hpx ha
        · exact ⟨x, hx, hpx⟩
      obtain ⟨pre, x, post, heq, hpre, hpx⟩ := split_first_mem P l h'
      exact ⟨a :: pre, x, post, by simp [heq], fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ha
        · exact hpre y hy, hpx⟩

lemma elim1_last (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_ok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStat n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact elim_inv n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_drops_one n n gs (initStat n b, []) hnok (by simp [initStat])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD_lt n n _ gs _ (by simp [initStat])] at hst
          have hb : (initStat n b).getD n (Sum.inl false) = Sum.inl b := getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStat n b, ([] : List Gate))).1 = initStat n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := deps_avoid_set n {n} gs (initDeps (n + 1))
          (fun g hg a ha => by rw [Finset.mem_singleton.1 ha]; exact hread g hg)
          (fun j hj => initDeps_last n j (by simpa using hj)) C.output (by simpa using hout)
        have hag := (agree_step (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_init _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

lemma elim2_last (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc0 : ∃ y y' : Fin n → Bool, f (Fin.snoc y false) ≠ f (Fin.snoc y' false))
    (hnc1 : ∃ y y' : Fin n → Bool, f (Fin.snoc y true) ≠ f (Fin.snoc y' true))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ b : Bool, ∃ s' : ℕ, s' + 2 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_ok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hread : ∃ g ∈ gs, n ∈ g.inputs := by
    by_contra hno
    push Not at hno
    by_cases hout : C.output = n
    · obtain ⟨y, y', hne⟩ := hnc0
      apply hne
      rw [← hevg, ← hevg, hout, ofFn_snoc, ofFn_snoc]
      obtain ⟨t1, ht1, _⟩ := wiresFrom_prefix gs (List.ofFn y ++ [false])
      obtain ⟨t2, ht2, _⟩ := wiresFrom_prefix gs (List.ofFn y' ++ [false])
      have h1 : (List.ofFn y ++ [false] ++ t1).getD n false = false := by
        rw [List.getD_append _ _ _ _ (by simp), getD_snoc_len _ _ _ _ (by simp)]
      have h2 : (List.ofFn y' ++ [false] ++ t2).getD n false = false := by
        rw [List.getD_append _ _ _ _ (by simp), getD_snoc_len _ _ _ _ (by simp)]
      rw [ht1, ht2, h1, h2]
    · obtain ⟨x, hx⟩ := hdep
      apply hx
      have hns := deps_avoid_set n {n} gs (initDeps (n + 1))
        (fun g hg a ha => by rw [Finset.mem_singleton.1 ha]; exact hno g hg)
        (fun j hj => initDeps_last n j (by simpa using hj)) C.output (by simpa using hout)
      have hag := (agree_step (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
        (agree_init _ _)).2.2 C.output (by
          intro k hk
          have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
          simp [Function.update_of_ne this])
      rw [← hevg, ← hevg]
      exact hag
  obtain ⟨pre, g, post, hsplit, hpre_no, hg_in⟩ := split_first_mem (fun g : Gate => n ∈ g.inputs) gs hread
  have hnok_pre : ∀ g' ∈ pre, NOk g' := fun g' hg' => hnok g' (by rw [hsplit]; simp [hg'])
  have hnok_g : NOk g := hnok g (by rw [hsplit]; simp)
  have hnok_post : ∀ g' ∈ post, NOk g' := fun g' hg' => hnok g' (by rw [hsplit]; simp [hg'])
  let b : Bool := isOr g.op
  set acc := elim n gs (initStat n b, []) with hacc
  set acc1 := elim n pre (initStat n b, []) with hacc1
  set acc2 := elimStep n acc1 g with hacc2
  have hacc_eq : acc = elim n post acc2 := by
    rw [hacc, hsplit, elim_append, elim_cons, ← hacc1, ← hacc2]
  have hn_lt1 : n < acc1.1.length := by
    rw [hacc1, elim_len1]; simp [initStat]; omega
  have hn_val1 : acc1.1.getD n (Sum.inl false) = Sum.inl b := by
    rw [hacc1, elim_getD_lt n n _ pre _ (by simp [initStat])]
    exact getD_snoc_len _ _ _ _ (by simp)
  have hkill : (simpGate g.op (n + acc1.2.length)
      (g.inputs.map fun i => acc1.1.getD i (Sum.inl false))).1 = none ∧
      ∃ c, (simpGate g.op (n + acc1.2.length)
      (g.inputs.map fun i => acc1.1.getD i (Sum.inl false))).2 = Sum.inl c := by
    apply simpGate_kill_const
    · exact hnok_g.1.1
    · simpa using hnok_g.1.2
    · intro h; simpa using hnok_g.2 h
    · exact List.mem_map.2 ⟨n, hg_in, hn_val1⟩
  have hacc2_len2 : acc2.2.length = acc1.2.length := by
    show (acc1.2 ++ (simpGate g.op (n + acc1.2.length)
      (g.inputs.map fun i => acc1.1.getD i (Sum.inl false))).1.toList).length = _
    rw [hkill.1]; simp
  have hacc1_le : acc1.2.length ≤ pre.length := by
    have := elim_len_le n pre (initStat n b, [])
    simpa [hacc1] using this
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact elim_inv n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hnc_b : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b) := by
    cases hb : b
    · exact hnc0
    · exact hnc1
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc_b
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 2 ≤ s := by
      have hglen : pre.length + 1 + post.length = C.gates.length := by
        have h1 : gs.length = C.gates.length := by simp [hgs]
        rw [hsplit, List.length_append, List.length_cons] at h1
        omega
      by_cases hpost_n : ∃ g' ∈ post, n ∈ g'.inputs
      · have hn_lt2 : n < acc2.1.length := by simp [hacc2, elimStep]; omega
        have hn_val2 : acc2.1.getD n (Sum.inl false) = Sum.inl b := by
          simp only [hacc2, elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega), hn_val1]
        have hdrop := elim_drops_one n n post acc2 hnok_post hn_lt2 ⟨b, hn_val2⟩ hpost_n
        rw [← hacc_eq, hacc2_len2] at hdrop
        omega
      · push Not at hpost_n
        set k := acc1.1.length with hk_def
        have hk_val : k = n + 1 + pre.length := by
          rw [hk_def, hacc1, elim_len1]; simp [initStat]
        have hk_lt2 : k < acc2.1.length := by simp [hacc2, elimStep, hk_def]
        have hk_const : ∃ c, acc2.1.getD k (Sum.inl false) = Sum.inl c := by
          obtain ⟨c, hc⟩ := hkill.2
          refine ⟨c, ?_⟩
          simp only [hacc2, elimStep, hk_def]
          rw [getD_snoc_eq, hc]
        have hpost_k : ∃ g' ∈ post, k ∈ g'.inputs := by
          by_contra hno_k
          push Not at hno_k
          have hout_n : C.output ≠ n := by
            intro e
            rw [e, hacc, elim_getD_lt n n _ gs _ (by simp [initStat])] at hst
            have hb : (initStat n b).getD n (Sum.inl false) = Sum.inl b := getD_snoc_len _ _ _ _ (by simp)
            rw [show ((initStat n b, ([] : List Gate))).1 = initStat n b from rfl, hb] at hst
            cases hst
          have hout_k : C.output ≠ k := by
            intro e
            rw [e, hacc_eq, elim_getD_lt n k _ post acc2 hk_lt2] at hst
            obtain ⟨c, hc⟩ := hk_const
            rw [hc] at hst
            cases hst
          obtain ⟨x, hx⟩ := hdep
          apply hx
          have hL1 : ∀ j : ℕ, j ≠ n → Fin.last n ∉ (depsFrom pre (initDeps (n + 1))).getD j ∅ :=
            fun j hj => deps_avoid_set n {n} pre (initDeps (n + 1))
              (fun g' hg' a ha => by rw [Finset.mem_singleton.1 ha]; exact hpre_no g' hg')
              (fun j' hj' => initDeps_last n j' (by simpa using hj')) j (by simpa using hj)
          have hL1_len : (depsFrom pre (initDeps (n + 1))).length = k := by
            rw [length_depsFrom, hk_val]; simp [initDeps]
          have hL2 : ∀ j : ℕ, j ∉ ({n, k} : Finset ℕ) →
              Fin.last n ∉ (depsFrom (pre ++ [g]) (initDeps (n + 1))).getD j ∅ := by
            intro j hj
            rw [depsFrom_append]
            have hj1 : j ≠ n := fun e => hj (by simp [e])
            have hj2 : j ≠ k := fun e => hj (by simp [e])
            have : depsFrom [g] (depsFrom pre (initDeps (n + 1))) =
                depsFrom pre (initDeps (n + 1)) ++ [depGate (depsFrom pre (initDeps (n + 1))) g] := rfl
            rw [this, getD_snoc_ne _ _ _ _ (by omega)]
            exact hL1 j hj1
          have hL3 : Fin.last n ∉ (depsFrom gs (initDeps (n + 1))).getD C.output ∅ := by
            have hgs2 : gs = (pre ++ [g]) ++ post := by rw [hsplit]; simp
            rw [hgs2, depsFrom_append]
            apply deps_avoid_set n {n, k} post _ _ hL2 C.output
            · simp [hout_n, hout_k]
            · intro g' hg' a ha
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl
              · exact hpost_n g' hg'
              · exact hno_k g' hg'
          have hag := (agree_step (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
            (agree_init _ _)).2.2 C.output (by
              intro i hi
              have : i ≠ Fin.last n := fun e => hL3 (e ▸ hi)
              simp [Function.update_of_ne this])
          rw [← hevg, ← hevg]
          exact hag
        have hdrop := elim_drops_one n k post acc2 hnok_post hk_lt2 hk_const hpost_k
        rw [← hacc_eq, hacc2_len2] at hdrop
        omega
    refine ⟨b, acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def rstep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

lemma rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (rstep W g) (rstep W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [rstep]; omega, by simp [rstep]; omega, ?_⟩
  intro w
  simp only [rstep, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

lemma rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl rstep W) ((gs.map (relGate n m π)).foldl rstep W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

lemma rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

lemma relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    exact (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output

def tblFn (n a : ℕ) (x : Fin n → Bool) : Bool := a.testBit (tableIndex x)
def pt (n a : ℕ) (i : Fin n) : Bool := a.testBit i.val
lemma vec3 (x : Fin 3 → Bool) : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
lemma eq3 {f g : BFn 3} (h : ∀ a b c : Bool, f ![a, b, c] = g ![a, b, c]) : f = g := by
  funext x; rw [vec3 x]; exact h (x 0) (x 1) (x 2)
lemma vec4 (x : Fin 4 → Bool) : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
lemma eq4 {f g : BFn 4} (h : ∀ a b c d : Bool, f ![a, b, c, d] = g ![a, b, c, d]) : f = g := by
  funext x; rw [vec4 x]; exact h (x 0) (x 1) (x 2) (x 3)
lemma vec5 (x : Fin 5 → Bool) : x = ![x 0, x 1, x 2, x 3, x 4] := by funext i; fin_cases i <;> rfl
lemma eq5 {f g : BFn 5} (h : ∀ a b c d e : Bool, f ![a, b, c, d, e] = g ![a, b, c, d, e]) : f = g := by
  funext x; rw [vec5 x]; exact h (x 0) (x 1) (x 2) (x 3) (x 4)
lemma vec6 (x : Fin 6 → Bool) : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by funext i; fin_cases i <;> rfl
lemma eq6 {f g : BFn 6} (h : ∀ a b c d e v : Bool, f ![a, b, c, d, e, v] = g ![a, b, c, d, e, v]) : f = g := by
  funext x; rw [vec6 x]; exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

namespace Leaf5454
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool), P s (inv a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section LocalProof
variable {α : Type} {inv : α → α} {meet join : α → α → α} {y : α}

theorem Run.done : Run inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : Run inv meet join y s xs) :
    Run inv meet join y s zs := fun P d q u b => q p (h P d q u b)

theorem Run.one {s a r} (save : Bool)
    (h : Run inv meet join y s (inv a :: kept save a r)) :
    Run inv meet join y (s + 1) (a :: r) := fun P d q u b => u save (h P d q u b)

theorem Run.two {s a b r} (c ka kb : Bool)
    (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s + 1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {P : ∀ t ws, Run inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h : Run inv meet join y s (inv a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k ⟨h', ih⟩ => ⟨Run.one k h', one k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

end LocalProof
theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by
  cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by
  cases b <;> simp [kept]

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
  | @one s a rest save _ ih =>
    have e1 : (inv a :: kept save a rest).map e
        = inv' (e a) :: kept save (e a) (rest.map e) := by
      simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_nil (w : List Bool) : wiresFrom [] w = w := rfl

theorem wiresFrom_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

theorem wiresFrom_append (gs₁ gs₂ : List Gate) (w : List Bool) :
    wiresFrom (gs₁ ++ gs₂) w = wiresFrom gs₂ (wiresFrom gs₁ w) :=
  List.foldl_append

theorem length_wiresFrom (gs : List Gate) : ∀ w : List Bool,
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wiresFrom]
  | cons g gs ih =>
    intro w
    rw [wiresFrom_cons, ih]
    simp
    omega

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom]⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    exact ⟨[g.op.eval (g.inputs.map fun i => w.getD i false)] ++ t, by
      rw [wiresFrom_cons, ht, List.append_assoc]⟩

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht⟩ := wiresFrom_prefix gs w
  rw [ht]
  exact List.getD_append _ _ _ _ h

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem split_at (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hgp : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp [hlt.le]⟩
  calc gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
    _ = gs.take p ++ gs[p] :: gs.drop (p + 1) := by rw [List.drop_eq_getElem_cons hlt]
    _ = gs.take p ++ g :: gs.drop (p + 1) := by rw [hgp]

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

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

def SCleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ j ≠ k ∧ g.inputs = [j, k])

theorem SCleanGate.lt {m : ℕ} {g : Gate} (h : SCleanGate m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, _, hin⟩ <;> rw [hin] <;> simp_all

def SCleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → SCleanGate (n + p) g

def statVal (w : List Bool) : Sum Bool ℕ → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Sum Bool ℕ → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Sum Bool ℕ, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Sum Bool ℕ, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def simpNot (m : ℕ) : List (Sum Bool ℕ) → Option Gate × Sum Bool ℕ
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List (Sum Bool ℕ) → Option Gate × Sum Bool ℕ
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, if c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, if c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] =>
      if j = k then (none, Sum.inr j) else (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List (Sum Bool ℕ) → Option Gate × Sum Bool ℕ
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, if c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, if c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] =>
      if j = k then (none, Sum.inr j) else (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List (Sum Bool ℕ)) : Option Gate × Sum Bool ℕ :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List (Sum Bool ℕ))
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, SCleanGate m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · simp [simpAnd] at hg
    · cases a <;> simp [simpAnd] at hg
    · cases a <;> cases b <;> simp only [simpAnd, Option.mem_def] at hg
      all_goals try contradiction
      rename_i j k
      by_cases hjk : j = k
      · simp [hjk] at hg
      · simp only [hjk, ite_false, Option.some.injEq] at hg
        subst hg
        exact Or.inr ⟨Or.inl rfl, j, k, hv (Sum.inr j) (by simp), hv (Sum.inr k) (by simp), hjk, rfl⟩
    · simp [simpAnd] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · simp [simpOr] at hg
    · cases a <;> simp [simpOr] at hg
    · cases a <;> cases b <;> simp only [simpOr, Option.mem_def] at hg
      all_goals try contradiction
      rename_i j k
      by_cases hjk : j = k
      · simp [hjk] at hg
      · simp only [hjk, ite_false, Option.some.injEq] at hg
        subst hg
        exact Or.inr ⟨Or.inr rfl, j, k, hv (Sum.inr j) (by simp), hv (Sum.inr k) (by simp), hjk, rfl⟩
    · simp [simpOr] at hg
  · rcases ins with _ | ⟨a, l⟩
    · simp [simpNot] at hg
    · cases a <;> simp only [simpNot, Option.mem_def] at hg
      · contradiction
      · rename_i j
        cases hg
        exact Or.inl ⟨rfl, j, hv (Sum.inr j) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_sound (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List (Sum Bool ℕ)) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b
      · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
      · rename_i c j; cases c <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
      · rename_i j c; cases c <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
      · rename_i j k
        by_cases hjk : j = k
        · subst hjk
          simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
        · simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b
      · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
      · rename_i c j; cases c <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
      · rename_i j c; cases c <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
      · rename_i j k
        by_cases hjk : j = k
        · subst hjk
          simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
        · simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def simpStep (n : ℕ) (acc : List (Sum Bool ℕ) × List Gate) (g : Gate) :
    List (Sum Bool ℕ) × List Gate :=
  let r := simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
  (acc.1 ++ [r.2], acc.2 ++ r.1.toList)

def simpPass (n : ℕ) (gs : List Gate) (acc : List (Sum Bool ℕ) × List Gate) :
    List (Sum Bool ℕ) × List Gate :=
  gs.foldl (simpStep n) acc

theorem simpPass_len (n : ℕ) (gs : List Gate) : ∀ acc : List (Sum Bool ℕ) × List Gate,
    (simpPass n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [simpPass]
  | cons g gs ih =>
    intro acc
    have h1 := ih (simpStep n acc g)
    have h2 : (simpStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [simpStep, List.length_append]
      cases (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 <;> simp
    have h3 : simpPass n (g :: gs) acc = simpPass n gs (simpStep n acc g) := rfl
    rw [h3, List.length_cons]
    omega

def SimpInv (n : ℕ) (x : List Bool) (w : List Bool) (acc : List (Sum Bool ℕ) × List Gate) : Prop :=
  acc.1.length = w.length ∧
  SCleanL n acc.2 ∧
  ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 x) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem simpPass_inv (n : ℕ) (x : List Bool) (hx : x.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List (Sum Bool ℕ) × List Gate),
      (∀ g ∈ gs,
        (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) →
      SimpInv n x w acc →
      SimpInv n x (wiresFrom gs w) (simpPass n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (simpStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hcl, hi⟩ := h
    set w' := wiresFrom acc.2 x with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hx]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hvins : ∀ s ∈ ins, statValid (n + acc.2.length) s := by
      intro s hs
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
      exact (hi a).1
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by rw [lw']; exact hvins)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) x = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht⟩ := wiresFrom_prefix r.1.toList w'
    have hcl' : SCleanL n (acc.2 ++ r.1.toList) := by
      intro p g' hpg'
      cases hr1 : r.1 with
      | none =>
        rw [hr1] at hpg'
        simp only [Option.toList_none, List.append_nil] at hpg'
        exact hcl p g' hpg'
      | some g0 =>
        rw [hr1] at hpg'
        simp only [Option.toList_some] at hpg'
        by_cases hp : p < acc.2.length
        · rw [List.getElem?_append_left hp] at hpg'
          exact hcl p g' hpg'
        · have hpe : p = acc.2.length := by
            have := (List.getElem?_eq_some_iff.1 hpg').1
            simp at this
            omega
          subst hpe
          rw [List.getElem?_append_right le_rfl] at hpg'
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hpg'
          subst hpg'
          exact simplify_clean g.op (n + acc.2.length) ins hvins g0 (by simp [← hr, hr1])
    refine ⟨by simp [simpStep, hl], hcl', ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) x) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_len _ _ _ _ rfl, hl, getD_snoc_len _ _ _ _ rfl]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem exists_sclean {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ gs o, gs.length ≤ s ∧ SCleanL n gs ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  have hok : ∀ g ∈ C.gates,
      (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    refine ⟨?_, hlen⟩
    rcases hop with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  set init : List (Sum Bool ℕ) := List.ofFn fun i : Fin n => Sum.inr i.val
  set acc := simpPass n C.gates (init, [])
  have hinit : ∀ x : Fin n → Bool, SimpInv n (List.ofFn x) (List.ofFn x) (init, []) := by
    intro x
    refine ⟨by simp [init], by intro p g hg; simp at hg, ?_⟩
    intro i
    by_cases hi : i < n
    · simp [init, hi, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by simp [init]; omega),
          List.getD_eq_default _ _ (by simp; omega)]
      exact ⟨trivial, rfl⟩
  have hinv : ∀ x : Fin n → Bool,
      SimpInv n (List.ofFn x) (wiresFrom C.gates (List.ofFn x)) acc := fun x =>
    simpPass_inv n (List.ofFn x) (by simp) C.gates (List.ofFn x) (init, []) hok (hinit x)
  have hlen : acc.2.length ≤ s := by
    have := simpPass_len n C.gates (init, [])
    simp only [List.length_nil, zero_add] at this
    exact le_trans this hsz
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have h1 := ((hinv y).2.2 C.output).2
    have h2 := ((hinv y').2.2 C.output).2
    rw [hst] at h1 h2
    have e1 : wiresFrom C.gates (List.ofFn y) = C.wires (List.ofFn y) := rfl
    have e2 : wiresFrom C.gates (List.ofFn y') = C.wires (List.ofFn y') := rfl
    rw [← hev y, ← hev y']
    show (C.wires (List.ofFn y)).getD C.output false = (C.wires (List.ofFn y')).getD C.output false
    rw [← e1, ← e2, ← h1, ← h2]
    rfl
  | inr o =>
    obtain ⟨y, _, _⟩ := hnc
    have ho : o < n + acc.2.length := by
      have hv := ((hinv y).2.2 C.output).1
      rw [hst] at hv
      exact hv
    refine ⟨acc.2, o, hlen, (hinv y).2.1, ho, ?_⟩
    intro x
    have hv := ((hinv x).2.2 C.output).2
    rw [hst] at hv
    have e1 : wiresFrom C.gates (List.ofFn x) = C.wires (List.ofFn x) := rfl
    rw [← hev x]
    show (wiresFrom acc.2 (List.ofFn x)).getD o false = (C.wires (List.ofFn x)).getD C.output false
    rw [← e1, ← hv]
    rfl

def redir (m a : ℕ) : ℕ := if m < a then a - 1 else a

theorem redir_lt {m b a : ℕ} (hm : m ≤ b) (ha : a < b + 1) (hne : a ≠ m) : redir m a < b := by
  unfold redir
  split <;> omega

theorem redir_inj {m a b : ℕ} (ha : a ≠ m) (hb : b ≠ m) (heq : redir m a = redir m b) :
    a = b := by
  unfold redir at heq
  split at heq <;> split at heq <;> omega

theorem getD_drop_wire (w₁ u : List Bool) (b : Bool) (a : ℕ) (hne : a ≠ w₁.length) :
    (w₁ ++ u).getD (redir w₁.length a) false = (w₁ ++ [b] ++ u).getD a false := by
  unfold redir
  by_cases hlt : w₁.length < a
  · simp only [hlt, ite_true]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega)]
    have hlen : (w₁ ++ [b]).length = w₁.length + 1 := by simp
    rw [List.getElem?_append_right (by omega), hlen]
    congr 2
    omega
  · simp only [hlt, ite_false]
    have ha : a < w₁.length := by omega
    rw [List.getD_append _ _ _ _ ha]
    rw [List.append_assoc, List.getD_append _ _ _ _ ha]

theorem wiresFrom_drop_dead (w₁ : List Bool) (b : Bool) (post : List Gate) :
    ∀ u : List Bool,
      (∀ g ∈ post, w₁.length ∉ g.inputs) →
      ∃ u',
        wiresFrom (post.map fun g => ⟨g.op, g.inputs.map (redir w₁.length)⟩) (w₁ ++ u) = w₁ ++ u' ∧
        wiresFrom post (w₁ ++ [b] ++ u) = w₁ ++ [b] ++ u' := by
  induction post with
  | nil => intro u _; exact ⟨u, rfl, rfl⟩
  | cons g gs ih =>
    intro u hdead
    have hg : w₁.length ∉ g.inputs := hdead g List.mem_cons_self
    have hmap : (g.inputs.map (redir w₁.length)).map (fun i => (w₁ ++ u).getD i false)
        = g.inputs.map (fun i => (w₁ ++ [b] ++ u).getD i false) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro a ha
      exact getD_drop_wire w₁ u b a (fun e => hg (e ▸ ha))
    set c := g.op.eval (g.inputs.map fun i => (w₁ ++ [b] ++ u).getD i false)
    obtain ⟨u', h1, h2⟩ := ih (u ++ [c]) (fun g' hg' => hdead g' (List.mem_cons_of_mem _ hg'))
    refine ⟨u', ?_, ?_⟩
    · simp only [List.map_cons, wiresFrom_cons, hmap]
      rw [List.append_assoc]
      exact h1
    · rw [wiresFrom_cons, List.append_assoc, List.append_assoc]
      rw [← List.append_assoc w₁ [b] (u ++ [c])]
      exact h2

theorem erase_dead (n : ℕ) (gs : List Gate) (o p : ℕ) (hcl : SCleanL n gs)
    (ho : o < n + gs.length) (hp : p < gs.length) (hne : n + p ≠ o)
    (hdead : ∀ (q : ℕ) (g : Gate), gs[q]? = some g → n + p ∉ g.inputs) :
    ∃ gs' o', gs'.length + 1 = gs.length ∧ SCleanL n gs' ∧ o' < n + gs'.length ∧
      ∀ x, val gs' n o' x = val gs n o x := by
  let gs' := gs.take p ++ (gs.drop (p + 1)).map fun g => ⟨g.op, g.inputs.map (redir (n + p))⟩
  let o' := redir (n + p) o
  have hlen' : gs'.length + 1 = gs.length := by
    simp [gs']
    omega
  have ho' : o' < n + gs'.length := redir_lt (by omega) (by omega) (Ne.symm hne)
  have hcl' : SCleanL n gs' := by
    intro q g hqg
    by_cases hqp : q < p
    · have h1 : gs'[q]? = gs[q]? := by
        simp only [gs']
        rw [List.getElem?_append_left (by simp; omega)]
        exact List.getElem?_take_of_lt hqp
      rw [h1] at hqg
      exact hcl q g hqg
    · have hlt' : q < gs'.length := (List.getElem?_eq_some_iff.1 hqg).1
      have hq1 : q + 1 < gs.length := by omega
      have h1 : gs'[q]? = ((gs.drop (p + 1)).map fun g => ⟨g.op, g.inputs.map (redir (n + p))⟩)[q - p]? := by
        simp only [gs']
        rw [List.getElem?_append_right (by simp; omega)]
        simp [Nat.min_eq_left (Nat.le_of_lt hp)]
      rw [h1, List.getElem?_map, List.getElem?_drop] at hqg
      have hidx : p + 1 + (q - p) = q + 1 := by omega
      rw [hidx] at hqg
      obtain ⟨g0, hg0, rfl⟩ := Option.map_eq_some_iff.1 hqg
      have hcl0 := hcl (q + 1) g0 hg0
      have hd0 := hdead (q + 1) g0 hg0
      rcases hcl0 with ⟨hop, j, hj, hin⟩ | ⟨hop, j, k, hj, hk, hjk, hin⟩
      · refine Or.inl ⟨hop, redir (n + p) j, ?_, by simp [hin]⟩
        exact redir_lt (by omega) (by omega) (fun e => hd0 (by rw [hin]; simp [e]))
      · refine Or.inr ⟨hop, redir (n + p) j, redir (n + p) k, ?_, ?_, ?_, by simp [hin]⟩
        · exact redir_lt (by omega) (by omega) (fun e => hd0 (by rw [hin]; simp [e]))
        · exact redir_lt (by omega) (by omega) (fun e => hd0 (by rw [hin]; simp [e]))
        · intro heq
          exact hjk (redir_inj (fun e => hd0 (by rw [hin]; simp [e]))
            (fun e => hd0 (by rw [hin]; simp [e])) heq)
  refine ⟨gs', o', hlen', hcl', ho', ?_⟩
  intro x
  unfold val
  have hsplit : gs = gs.take p ++ gs[p] :: gs.drop (p + 1) := by
    calc gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
      _ = gs.take p ++ gs[p] :: gs.drop (p + 1) := by rw [List.drop_eq_getElem_cons hp]
  set w₁ := wiresFrom (gs.take p) (List.ofFn x)
  have lw₁ : w₁.length = n + p := by
    rw [length_wiresFrom]
    simp [Nat.min_eq_left (Nat.le_of_lt hp)]
  have hdead_post : ∀ g ∈ gs.drop (p + 1), w₁.length ∉ g.inputs := by
    intro g hg
    obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hg
    rw [List.getElem_drop] at hgk
    rw [lw₁]
    have hlt_k : p + 1 + k < gs.length := by simp at hk; omega
    exact hdead (p + 1 + k) g (by rw [List.getElem?_eq_getElem hlt_k, hgk])
  set b := gs[p].op.eval (gs[p].inputs.map fun i => w₁.getD i false)
  obtain ⟨u', hu1, hu2⟩ := wiresFrom_drop_dead w₁ b (gs.drop (p + 1)) [] hdead_post
  have heq1 : wiresFrom gs' (List.ofFn x) = w₁ ++ u' := by
    simp only [gs', wiresFrom_append]
    rw [← lw₁]
    simpa [w₁] using hu1
  have heq2 : wiresFrom gs (List.ofFn x) = w₁ ++ [b] ++ u' := by
    conv_lhs => rw [hsplit]
    rw [wiresFrom_append, wiresFrom_cons]
    simpa [w₁, b] using hu2
  rw [heq1, heq2]
  show (w₁ ++ u').getD (redir (n + p) o) false = (w₁ ++ [b] ++ u').getD o false
  rw [← lw₁]
  exact getD_drop_wire w₁ u' b o (by rw [lw₁]; exact Ne.symm hne)

def Live (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : SCleanL n gs)
    (hnd : ∀ p, p < gs.length → n + p = o ∨ ∃ (q : ℕ) (g : Gate), gs[q]? = some g ∧ n + p ∈ g.inputs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live gs o (p + 1) a)) := by
  have hplt : p < gs.length := (List.getElem?_eq_some_iff.1 hg).1
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases hnd p hplt with h | ⟨q, g', hg', hin⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin⟩
        have := (hcl q g' hg').lt _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : SCleanL n gs) (ho : o < n + gs.length)
    (hnd : ∀ p, p < gs.length → n + p = o ∨ ∃ (q : ℕ) (g : Gate), gs[q]? = some g ∧ n + p ∈ g.inputs) :
    ∀ d p, p + d = gs.length →
      Run (invF (n := n)) meetF joinF (val gs n o) d ((liveList gs n o p).map (val gs n)) := by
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
      · rintro ⟨_, h | ⟨q, hq, g', hg', _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1
          omega
    exact Run.perm (hperm.map (val gs n)) Run.done
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    have IH := ih (p + 1) (by omega)
    have hstep := live_succ n gs o hcl hnd p g hg
    have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
      (mem_liveList _ _ _ _ _).2 ⟨(hcl p g hg).lt a ha, Or.inr ⟨p, le_rfl, g, hg, ha⟩⟩
    have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
      Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
    have hvg := val_gate n gs p g hg (hcl p g hg).lt
    have hnd0 := nodup_liveList gs n o p
    rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hjk, hinp⟩
    · have hjm := hin j (by simp [hinp])
      have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
        List.perm_cons_erase hjm
      have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
      have hp2 : (liveList gs n o (p + 1)).Perm
          ((n + p) :: kept (decide (Live gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
        refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
        · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
          rw [mem_kept]
          rintro (⟨_, h⟩ | h)
          · exact hnew j hjm h.symm
          · exact hnew _ (List.mem_of_mem_erase h) rfl
        · intro a
          rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff]
          simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (h | ⟨h1, h2⟩)
            · exact Or.inl h
            · by_cases haj : a = j
              · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
              · exact Or.inr (Or.inr ⟨haj, h1⟩)
          · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
            · exact Or.inl h
            · exact Or.inr ⟨hjm, fun _ => h1⟩
            · exact Or.inr ⟨h2, fun h => absurd h h1⟩
      have hval : val gs n (n + p) = invF (val gs n j) := by
        funext x
        rw [hvg x, hop, hinp]
        simp [GateOp.eval, invF]
      have IH' := Run.perm (hp2.map (val gs n)) IH
      rw [List.map_cons, kept_map, hval] at IH'
      exact Run.perm (hp1.map (val gs n)).symm (Run.one _ IH')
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
        intro a
        rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
      have hp2 : (liveList gs n o (p + 1)).Perm
          ((n + p) :: kept (decide (Live gs o (p + 1) j)) j
            (kept (decide (Live gs o (p + 1) k)) k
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
        funext x
        rw [hvg x, hinp]
        rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval, meetF, joinF]
      rw [List.map_cons, kept_map, kept_map, hval] at IH'
      exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')

open Classical in
theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  have hex : ∃ m, ∃ gs o, gs.length = m ∧ SCleanL n gs ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
    obtain ⟨gs, o, hl, hcl, ho, hev⟩ := exists_sclean f hnc s h
    exact ⟨gs.length, gs, o, rfl, hcl, ho, hev⟩
  set m := Nat.find hex
  have hm_le : m ≤ s := by
    obtain ⟨gs, o, hl, hcl, ho, hev⟩ := exists_sclean f hnc s h
    exact le_trans (Nat.find_min' hex ⟨gs, o, rfl, hcl, ho, hev⟩) hl
  obtain ⟨gs, o, hlen, hcl, ho, hev⟩ := Nat.find_spec hex
  have hnd : ∀ p, p < gs.length → n + p = o ∨
      ∃ (q : ℕ) (g : Gate), gs[q]? = some g ∧ n + p ∈ g.inputs := by
    intro p hp
    by_contra! hbad
    obtain ⟨hne, hdead⟩ := hbad
    obtain ⟨gs', o', hlen', hcl', ho', hev'⟩ := erase_dead n gs o p hcl ho hp hne hdead
    have hlt : gs'.length < m := by omega
    exact Nat.find_min hex hlt ⟨gs', o', rfl, hcl', ho', fun x => (hev' x).trans (hev x)⟩
  refine ⟨gs.length, by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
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
    exact run_live n gs o hcl ho hnd gs.length 0 (by omega)

abbrev fG : BFn 4 := fun x => decide (3 ≤ (List.ofFn x).count true)

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true, kept, List.mem_cons] at hmem
    · rcases hmem with rfl | hr
      · simp [ha, hm]
      · exact hw _ (by simp [hr])
    · rcases hmem with rfl | rfl | hr
      · simp [ha, hm]
      · exact ha
      · exact hw _ (by simp [hr])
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
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k + i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k + i) <;> simp_all

def lo (k : Nat) := 2 ^ k - 1
def mask (k : Nat) := lo (k + k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k + i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k + k by omega, show k + i < k + k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k + i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k + i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := a ^^^ m
       f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
            (slack ≥ 2 && f (w :: a :: b :: r)))

theorem next_one {k a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((a ^^^ mask k) :: kept save a rest))
    (f : List Nat → Bool)
    (hf : ∀ ys, NatRun (mask k) (goal k) s ys → f ys = true) :
    next (mask k) (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s + 2 - ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool)
    (hf : ∀ ys, NatRun (mask k) (goal k) s ys → f ys = true) :
    next (mask k) (s + 2 - ws.length) ws f = true := by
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
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool)
    (hf : ∀ ys, NatRun (mask k) (goal k) s ys → f ys = true) :
    next (mask k) (s + 2 - ws.length) ws f = true := by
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
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, NatRun (mask k) (goal k) s ys → f ys = true) →
      next (mask k) (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL]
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

def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag)

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else false) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_run {k s ws} (h : NatRun (mask k) (goal k) s ws) (tag d : Nat)
    (hz : (tag &&& (tag <<< d)) = 0) (hm : moveBits tag d (mask k) = mask k)
    (hy : moveBits tag d (goal k) = goal k) :
    NatRun (mask k) (goal k) s (ws.map (moveBits tag d)) := by
  rw [← hy]
  exact Run.map _ (fun a => (move_hom tag d hz a (mask k)).2.2.trans (by rw [hm]))
    (fun a b => (move_hom tag d hz a b).1) (fun a b => (move_hom tag d hz a b).2.1) h

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one save h ih =>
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
        grind
    · exact hw _ (by simp [ht])

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k + i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih =>
    simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s + 1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k + i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k + i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s + 1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s + 1)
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
    ws.length == s + 1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s + 1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o + a) = true) :
    span f (a + b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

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
    !(next (mask k) (s + 2 - ws.length) ws fun zs =>
        covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (zs : List Nat) :=
      covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs))
    have hF (zs) (hz : NatRun (mask k) (goal k) s zs) : F zs = true := by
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

def rowsG : List ℕ := [3, 3, 3, 3, 5, 5, 5, 5, 6, 6, 6, 6, 9, 9, 9, 9, 10, 10, 10, 10, 12, 12, 12, 12, 7, 11, 13, 14, 7, 11, 13, 14, 7, 11, 13, 14, 7, 11, 13, 14, 7, 11, 13, 14, 7, 11, 13, 14]

def xsG : List ℕ := [0x77777700f0ff, 0xbbbbbb0f0f0f, 0xddddddf00ff0, 0xeeeeeefff000]

theorem rowsG_len : rowsG.length = 48 := by decide +kernel

theorem enc_inputsG :
    (List.ofFn fun (i : Fin 4) => (fun x : Fin 4 → Bool => x i)).map (fun a => encL a rowsG)
      = xsG := by decide +kernel

theorem enc_goalG : encL fG rowsG = goal 24 := by decide +kernel

theorem maskG : mask 24 = 2 ^ rowsG.length - 1 := by rw [rowsG_len]; simp [mask, lo]

theorem proper_failG : ∀ zs ∈ xsG.sublists, zs ≠ xsG →
    (cov 24 zs &&& lo 24) ≠ lo 24 := by decide +kernel

theorem no_subG (noRunFull : ∀ s ≤ 6, ¬ NatRun (mask 24) (goal 24) s xsG) :
    ∀ s ≤ 6, ∀ zs : List ℕ, zs.Sublist xsG → NatRun (mask 24) (goal 24) s zs → False := by
  intro s hs zs hz h
  by_cases e : zs = xsG
  · subst e; exact noRunFull s hs h
  · exact proper_failG zs (List.mem_sublists.2 hz) e (required h)

theorem mainG (noRunFull : ∀ s ≤ 6, ¬ NatRun (mask 24) (goal 24) s xsG) :
    ¬ HasCircuitSize 4 fG 6 := by
  intro h
  obtain ⟨s', hs', ws, hsub, hrun⟩ :=
    exists_run fG ⟨fun _ => false, fun _ => true, by decide⟩ 6 h
  have hr : NatRun (mask 24) (encL fG rowsG) s' (ws.map fun a => encL a rowsG) :=
    Run.map (fun a : BFn 4 => encL a rowsG)
      (fun a => by rw [maskG]; exact encL_inv a rowsG)
      (fun a b => encL_and a b rowsG) (fun a b => encL_or a b rowsG) hrun
  rw [enc_goalG] at hr
  refine no_subG noRunFull s' hs' _ ?_ hr
  rw [← enc_inputsG]
  exact hsub.map _

def NN : Nat → Nat
  | 2 => 90
  | 3 => 227
  | 4 => 247
  | 5 => 21
  | 6 => 1
  | _ => 0

def HT : Nat → Nat
  | 2 => 0xfd8de339faafc7b6fa1b86e4f68e867af1027d83e80b4be9e7723cdbe596607ce4a7da5be41b243fe282f4a8e15b59b1e0c0d950daded0fad7b3f2c2d5cb1b30d2f54e59d25906d2cbb88e3acaaa8038c88da185c63ea3bdc4c1c870c27f8dd0c27ab72ac230884fc19bd999be08b70dbc5fe2acba4a39d8b8c5a942b8114fbfaf4d76edad8598b1a87160e9a85bceb09e50a81d9a076aeb94bae51192ac66cb9035518c903398a58c3ec37989bff89d83e32ebe7bf064ab7a4d02ef7a31f1b87891de127787a6d573a0ec3e70e38919709c3a59700e590566ba757565e6c62e6318f2af5cd760675b1fdb6159f4c5cd554b907f55157513525548c84c0a236649dc1d124996aa894790b60c46db25f146cce7e6455de5aa403708353f1032473ee365453ab004ea2398ea66197d94e418544055173c66c3149ecb29113d25e4111f14580fcdee440fb2dd0d0f4d1b330b043db108ee926506119701060288f70311bfed01400bcb
  | 3 => 0xff1cecfbfef50eb3fe2e6c97fdf39589fdee9651fd025d64fb66c30ffb363264f8eed471f6400fb7f44ca7b3f2e30b86f2534588ee10fd6deb8813deea11ad43e99e468ce9983df8e91e078be786f80be762c34ce6cd140fe6c6d141e6383025e59ac20ee57058e3e537e4b3e4459820e2f6ded1e1d0272cdfe77b06dec93bc1ddb325c5dd0fab3fdc9eb596dae063c4daded0fada88f099d9a5d7fad91b2830d2c99cddd25906d2d02ae943cdbd14bccae20094caaa8038ca52d912c962db92c5b4b023c575826ec1bb7bb4c15af4b8bfdc966cbf561627be08b70dbe08179abd8de625bd5525ddbb81307fb7f313cbb7d3abdbb7b8a001b6f105acb6b10821b40c85bfb370410eb302b26ab2e38af2b24ea708b05ecf2dadeb93b1ad8598b1abd23550abb44536ab0326c0a951e9d4a5eede8ea58d131fa4ec8d08a4ce9901a31d3654a03c37dfa0318d399ef174749e487d109d6020829c7918989c34114f9989b08696e5e9909680c4a3944c750693918fea938a2f2392dd72ca917c55ad9064404c8d5e35148c9a66ee8c5430f48c5423ee8b28495f8a634939886c3fde86d9b67285a75f4c859331398174761b8134fb6f80d8316a7f32ec9c7f19294d7dafffef7d2b283d7c4dff647bdb44877bb91b7a7ab1a71e792f622e77f443f97787a6d576f8a671740d89627389526c7326458b7262776570e389196e57017a6d420d976c5964d06bae03016b3bc00269d44484699c01ab693d3e3d69222d066897dcc565e6c62e65b547146546250563b06bd5605c122f5feb39155fbfcd7e5f92b4fc5ef3e9ad5dbc01825bb8dcbf5890121d586a9ad1585b2bb4559b6d4c55805c15550c1e77520f12f050df46a450914d0d5019d6be4edf49874cd2372048839dbf4790b60c4747c31546cce7e645dfba82449ce32844187cbf43fd6b88426987e1410e79d340a1b8613d48b18d3cbeb4293aed87063a7744d63a2ef07839a97aa5398d47ce386fdbb335b2788e358ad90e34f1ca00344e20f832222f8631e1596231cbbdf73163995a30f120fc3048645e2bc856d02b9fc71a2a5bab1c285e5e1f24afbc7024a689002419d03621d50f4320ac50071d266fe71cb15ab91c304da11b493b8a1a49bb1619919a0718d03fce16f5617016edb6ca16591cbf150b684d0fcdee440fb2dd0d0fb015740f295f7a0cfc3fd60b6e25ce0a9a034909434730091c214107df353206f4e8af06c074d606b325ff06a3955206241055057f88da03d6361a01da5025
  | 4 => 0xffb0a5d5ff449931ff1cecfbfe6032adfc44211dfbc078c2fb363264fab3b8f2f96b2e81f7928b19f5a36148f57933e4f5191107f378231ef21d1510ee10fd6dedf15330ebc80a30e8cd8e41e8296627e74d40e5e62d5237e622445be5ff0c41e59ac20ee4f06d35e330cac3e32d9f8ae0c0b238e09300c7deb3fd7ede9841e9dd5ed34cdc717bc5da368c7cd99b5506d5bd4f5dd4e6eaded3133136d2c99cddd191dcf8d02ae943cbc71cb8cb61231ecb585653c78d5d5dc6ca2fd5c634dcf9c5ae958fc509e06fc4fc5446c4e6a855c4695473c3dff119c2810163bfe20485bfdc966cbed1d7f6bdc1c301bd02207bbb59438cba507a91b8da13f6b580d153b363b7c8b302b26ab238bb3eb2158324b079790cb003a9f5ae5e7911ae23cb14adfaf123aa7347e0a83c0ce4a79e7cd8a389d378a2a18ff5a28bab97a1689d77a0318d399f5e11989e1a22f59da853db9d678d779d6020829c857b6f9c5bbd859c34114f9a8e72149a40dfa099ec90f99531912a944c750692ba859c90f7d1cf9034a4478fd232258e9778468e8e06f38e66c8b88ce28d378bad398a8b80c89489d093b0883c4c6887a0822d876fba6f868618ec868106b485b96c5f8344768b7f19294d7cce2c3a7c4dff647bcb21d27bb91b7a7ba32fb07b7ff7967b445f3c7aba0efb7a71588a7a2a48fd7a11680679cb8d737968849377f443f977db383c74f4f58f7488c65c746a050d73b90b0f73b4f3bb739b6fbc73174d3e73028b2672ca16f671fe0f3271870026702a558a7018d2336e57017a6cc601f46b8213516a30e7d969c3ade1699c01ab686f7aa7682cc8366712c84d602275f85feb39155cc2e0785ca8ec9a5c269bc75c11c202588c3cf95801ecb856c2d450569bae6154a58262545b97ec517b7229510af69f50da2ee150ac66e74ff6c01f4f4d41854baf7a044bad9e084b1241d84a69af6548f0ac4048ab49f548839dbf47f484d247804d6b45dfba8245df4a954553313844ea6c0843f1af1f43df646643a98de943a4b669437bdc78431353323f0a120c3d9245e63d1f682d38dc78d73895590337988a34369d94b03624dea035da24c435d76b0335b2788e33677b7b32efe6083248b57e32343f0531973ca8304187de2f9402fb2d4bc89b2c38ecdb2b22159d2ab27c7f29b09c7f290fe900285e5e1f28204f6728087dbe27523024225b8bed21d50f431f517f051cc2ddca1c79e1fa1a49bb1619e6633719e5508e194be66a18ba540418971bea1719b91e16f5617016591cbf14bf07170d5c23910b87a4bf09eaf06209a8bcc90969c6f60855ae8107e6a22706b325ff05e690c605aa15790504506e0429eca10246ed4901ede1e601da5025014b4fc10102fea6
  | 5 => 0xff449931ff1cecfbf5a36148e62d5237d3133136cb5856539c34114f9531912a9034a4477cce2c3a7ba32fb07b7ff796699c01ab6712c84d5801ecb850da2ee148839dbf3d1f682d35b2788e0d5c23910246ed49
  | 6 => 0xff1cecfb
  | _ => 0

def LT : Nat → Nat
  | 2 => 0x333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333
  | 3 => 0x44444444444444444444444444444444444434444344434444444434444444444444444344444444444444444444444444444444444444444444444434444434444444444344444444444444444444444343444444444444444444444444444444444444444444444334444444444444444
  | 4 => 0x5545554555555554555555554555555555555554545555555555555545555555545555555555555545555455455554555555555555555555454545555555554555555555555554555545555455555555555555555555554554555555555555555555545555555555555455554555455555544555555554555555455
  | 5 => 0x545555455555455545455
  | 6 => 0x4
  | _ => 0

def DT : Nat → Nat
  | 2 => 0xc12d18001664c000031c7880004b6260000b2bd300018debc00031bd5600063970c000ae9cf8001253930002c415e000506280000c31d180018dead00031972c0005682c4000c6b5500017ec970002ccb7e0005982bc000bf6690001425ac0002bc94e000508cc4000b305d800181eb10002cc84e00061968c000b29d080014253900020b12800056969c000b105c8001664a700030cb88000637cc4000b2c52800179eb10002bcb800005d968c000c7667800189eb90002c314c0005984c4000b30558001665a80002a971600047462c000c750b8001425b0000284a600005094c4000bf54b800189ead0002c971c0005882c4000969ca8001662a700030a33e0005eb25c000c6c548001520b100031d32e0003d6230000c72d200012d18d0002bcb4e0004b6064000c4f588000f568b0002531320005096b8000c4c5500018e323000284b74000638a8c000b3057000176c9700028303e0005196c4000a72d380018ea9700031c74600063b268000c68d100017cb9300028486200063ab48000c6f56000105793
  | 3 => 0x31d996c405982c5780bf565b1018ecca60031dfb25c05fb2c4f80f1425b1018ecca62035e3b25c063b305780b32d88e0186cc762030cb628c06dc764b80f3664a701665a706031e1968c04b724c580eb8dead017accb62031d92e1805992c4580c7565b901665af16031d9727c0637a8cb80d98ec9701b71d9a403963467c05992c5380c74e5b1018edb13a0315996e405a96c4500d58ec97018e5b320000637ab40637ac4200df8e5a3018ecc94e031b13e4c000bf64b80c3665b101c2ccb4e0314b624c000b305780a12e531018eccb5c031d992e4063b2b4f80d9660b101f284b7203ae37ac4058970588001865a301d31bd620315996b4059a12d800f3665c001d71b154031dc96dc06bb32d380f1665a7016684a62031d8627c063aec4f80b32dc8b018e4b126031cb5e4c072968c580c7665ba0002cc94e0284b62c0059b105880b305397017eccb7203d5096c4073b305880f32d3930176ccb62031d096c006296f588096c498b018ecb03e037e37ac4063ab2d880c742531018ecb13e02ccb623007bb305780bf2d893018accb62031d896bc063af25880b32d68b018ec4162031d990c4059af2d380c565eb101b71d52e02cc7622c063b2c5080e18e5a301a31cb46031d696c4063b339b00f35e5a701625b11603a5096c405796c4580f5660b1018e5b926038e3968c06ec72d880c7664b1015e5b14e031d996bc07ca12d800c765a1c01f284b620005096c005096c4080f942531018eccb76031d7969c063c4f5880014253101e6ccb4e030d9627c05996c0580c7658a0018ecc772031cb625005996c4580c756597018e5c746039638e8c000b105880b32988b018e5b12c03dd982e4063b12dc80bf665b1018ebcb72034e3b2c406396b4980b32d90801665b11a036d92e2c0638ec4980b305882018ecd52e031d98e8c075c4f5880c92d89201ee0b126031d996b0059727c580db7ec97018ecc662031d996e4000af2d380f92d899000313d6203963968c063b329c80c755897018e3b14603bd982c405082f5880f7658a600c4f93160335996e00639ac4880c75589f016663112033e3b32c050969d180c72d813018e5b126031d996f0063b32d580c72dead01eec4162031cb625406394c4980c56589f018e5a30a03963971005fb32cb80c7662b101d5eb116031d996b4077b32d380db8cb9301665c15e031d98ec4063b2f5680c7658a201ab1bd62031b93e4c076b32d880f7660b10186ccb72031d95e7c063b12d880e5865a3018ebcb6203e50627c000c754b80018e3a30182ccb62031bd62b4068c764b80f36539f0196cb13c03ae37ae4073c6f5880ab2d88b01665c94e030cb624c059627c580bf65897018ea4b62038d096c4061b32d180c7665b0
  | 4 => 0x1665b1162f1d996c4b80c7665b1f98ecca638e5b126431e1b32d880c766531b32d8a7178eccb629b1d97ac4be3b32d89fc76694b63cb1d9627fbe3b32d8e3a12deb101b71d92f8ecbd627f7e3b32d8e3b33a5b1cb8ecb13f665b9622f1d9a12d8edb32d88bb32d89316031d9727eccc96c45fbc7625b1c766acb638ecb13e7bee3b2c4fe3b32d89cc7665b9178eccb80c76dfb32d8f9c76589fc7665b94f8eccb92c71dbb32d8e3b32e0b1018d89f27665b1462c061b32d8e396c498bc7660bd63ef1d996c71cb624c96396c5393c7665b9738eccb62436e3b32dce396cd893c7665b9278ecb4627f1d9969d1f2b32d88bc78accb6203ae37ac71cb624c8fcb3425b1cd8eccb73665bd622fce3b3258e3b32d883c7665b1338e5b9624c05996e45edc72d893c72d893278eccb728f1d996c57d996c4589b5665b117f6ccb622fae3b2c4fe3b32d89df3665b117f31d096c7cd996c53f5c5665b1e58eccb72025b1262fe63b2c4fe3b2c4f80c72d8a3278eccb6220063ab2d8f0c7665b1c76589f2e031d9627f463b32d8e3b32deb9f38eccb4f8eccb622c062b32d8e3b2c4f9fc7665b1258eccb629f8e3b32d8f2c72d893b3425c1638eccb66c7ee3b32dcf2c7665a3c77eccb63665b2622f1d996c48e39b2d893c72deb127e71d996e75e3b32d8f8c7665b1c7668313e031cb724f1d996e5880c7664b1c76589f38031d996bf6e3b32d8e3b32d893c7665c763cb1d98ec71d9992d8f2c72d8a3fb8e5b1278ecc1625f1d996c4780f9425b1eb665b1178eccb621b1dcb32dcd996c458af7665c163e71cb624f363b32d8e3b32dcb6c72deb147b31d996c71dbb2c4fe3b32dcb8c7660b13f8eccb6ac4079b32d3fcb32d88bb32d88b01ab1d996c6ccb625c580b32d88bf78ecb13f931cb624f1d996c51d996c4f8b017eccb638ecd896c71d996c56e3b35e5b1c7665a72f8eccb96c7963b32d8f5c7665b9e78eccb638eccb94c7ce3af2d8e3b32e231c7666cb638eccb7ac6cd096c45e3b32d89bc7665b96f6684b629fe63b32dce5c7665b1c7665b9018eccb62ab1d996e4b80c7665b9f78eccb5fb71d9965c072c72d1fbc7660b1c76589f3b8ecd996c7ae396c49e3b32d889c7665b13d8ed5996c7ee3b32d8e3b32d885c7665b93f665c1622fce3b32d8fcc72d893b32e0b14f8e5b12603ae3b32d6e3b32d8b0c72d89727eeccb622c06396c49e3b32d8b1c7665a32f8ecb13e2f1d99d2dce4c7665b1f58eccb638ecd096e71d9629cfe396c4f93c772ccb638f1d996c71d996d98f2c3665b1018eccb5b8eccb70c71d996c4263b32da31db8ecb12e031d98ec71d996c98e3a12d893c7665c17203dd982c76e3ab2d8e3b2e589feb8e5bd63b71d9627f1d9627c9e3b32d887018ec4b62031d796c7de3b32dcf5c7665b1e98eccb638eccb622b1cb82c49e3b32d882c7425b147665b11620059627c5e3b32dbb1eb8ecbd63f31d996c31d9628cffcc7665b1f78e5b126031d996c31d996c40e3b32d880
  | 5 => 0x63b32d897018eccb638eccb627f1d9a12d8e3b32e0b1f78eccb62031d9627f1d996c45e3b32d8a7c7665b963b71d996c71d996c4980b32d88bc7665b147cb1d996c71d996f5880c7665b9f38eccb62031cb624fae3b32d8fcc7665b1
  | 6 => 0xc7665b1
  | _ => 0

def VT : Nat := 0xfffffffffffffffffffffff0ffffffffff0fffffffffff00fffffffff0fffffffffff0f0fffffffff00ffffffffff000ffffffff0fffffffffff0ff0ffffffff0f0ffffffff0fffffffffff0fff0fffffff0f0fffffffff00ffffffffff00ff0ffffff0fffffffffff0fff0fffffff0ff0ffffffff0f0fffffffff0f0f0fffffff00ffffffffff00f0ffeeeeeeffff00eeeeeefff0f0eeeeeefff00feeeeeefff000eeeeeeff0000eeeeeef0f000eeeeeef00000eeeeee0ff000eeeeee0f0000eeeeee00f000ddddddff0ff0ddddddf0fff0ddddddf00fffddddddf00ff0ddddddf00f00ddddddf000f0ddddddf00000dddddd000ff0dddddd000f00dddddd0000f0ccccccfffff0ccccccf0000fccccccf00000cccccc0ffff0bbbbbbff0f0fbbbbbb0fff0fbbbbbb0f0fffbbbbbb0f0f0fbbbbbb0f0f00bbbbbb0f000fbbbbbb0f0000bbbbbb000f0fbbbbbb000f00bbbbbb00000faaaaaaffff0faaaaaaf0ff0faaaaaa0f00f0aaaaaa0f0000999999ff0fff999999ff00ff99999900ff00999999000f00888888ffff00888888ff0ff0888888ff0f0f888888ff0f00888888ff0000888888f00f008888880f0f00888888000000777777f0f0ff7777770ff0ff77777700ffff77777700f0ff77777700f0f077777700f00f77777700f0007777770000ff7777770000f077777700000f666666fff0ff666666ff00ff66666600ff0066666600f000555555f0ffff555555f0ff0f5555550f00f05555550000f0444444fff0f0444444f0fff0444444f0f0ff444444f0f0f0444444f0f000444444f000f044444400f0f0444444000000333333f0000f3333330fffff3333330ffff033333300000f222222fff00f2222220fff0f2222220ff0ff2222220ff00f2222220ff0002222220f000f22222200f00f222222000000111111f00fff1111110f0fff11111100ffff111111000fff111111000ff0111111000f0f1111110000ff111111000000000000f000000000000f000000000000f000000000000f000000000000f000000000000f000000000000

def S (s j : Nat) : List Nat :=
  (List.range (fld (LT s) 4 j)).map (fun t => fld VT 48 (fld (DT s) 7 (5*j+t)))
def idx (s : Nat) (zs : List Nat) : Nat := bsr (HT s) 32 (hk zs) 12 0 (NN s)
def Z (s : Nat) := bar 24 S NN idx id [] s

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x0 : span (Z 2) 8 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x8 : span (Z 2) 8 8 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x16 : span (Z 2) 8 16 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x24 : span (Z 2) 8 24 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x32 : span (Z 2) 8 32 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x40 : span (Z 2) 8 40 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x48 : span (Z 2) 8 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x56 : span (Z 2) 8 56 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x64 : span (Z 2) 8 64 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x72 : span (Z 2) 8 72 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x80 : span (Z 2) 8 80 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x88 : span (Z 2) 2 88 = true := by decide +kernel
theorem z2 : span (Z 2) 90 0 = true := (@span_join (Z 2) 48 0 42 (@span_join (Z 2) 24 0 24 (@span_join (Z 2) 8 0 16 h2x0 (@span_join (Z 2) 8 8 8 h2x8 h2x16)) (@span_join (Z 2) 8 24 16 h2x24 (@span_join (Z 2) 8 32 8 h2x32 h2x40))) (@span_join (Z 2) 24 48 18 (@span_join (Z 2) 8 48 16 h2x48 (@span_join (Z 2) 8 56 8 h2x56 h2x64)) (@span_join (Z 2) 8 72 10 h2x72 (@span_join (Z 2) 8 80 2 h2x80 h2x88))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x0 : span (Z 3) 8 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x8 : span (Z 3) 8 8 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x16 : span (Z 3) 8 16 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x24 : span (Z 3) 8 24 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x32 : span (Z 3) 8 32 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x40 : span (Z 3) 8 40 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x48 : span (Z 3) 8 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x56 : span (Z 3) 8 56 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x64 : span (Z 3) 8 64 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x72 : span (Z 3) 8 72 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x80 : span (Z 3) 8 80 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x88 : span (Z 3) 8 88 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x96 : span (Z 3) 8 96 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x104 : span (Z 3) 8 104 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x112 : span (Z 3) 8 112 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x120 : span (Z 3) 8 120 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x128 : span (Z 3) 8 128 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x136 : span (Z 3) 8 136 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x144 : span (Z 3) 8 144 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x152 : span (Z 3) 8 152 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x160 : span (Z 3) 8 160 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x168 : span (Z 3) 8 168 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x176 : span (Z 3) 8 176 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x184 : span (Z 3) 8 184 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x192 : span (Z 3) 8 192 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x200 : span (Z 3) 8 200 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x208 : span (Z 3) 8 208 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x216 : span (Z 3) 8 216 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x224 : span (Z 3) 3 224 = true := by decide +kernel
theorem z3 : span (Z 3) 227 0 = true := (@span_join (Z 3) 112 0 115 (@span_join (Z 3) 56 0 56 (@span_join (Z 3) 24 0 32 (@span_join (Z 3) 8 0 16 h3x0 (@span_join (Z 3) 8 8 8 h3x8 h3x16)) (@span_join (Z 3) 16 24 16 (@span_join (Z 3) 8 24 8 h3x24 h3x32) (@span_join (Z 3) 8 40 8 h3x40 h3x48))) (@span_join (Z 3) 24 56 32 (@span_join (Z 3) 8 56 16 h3x56 (@span_join (Z 3) 8 64 8 h3x64 h3x72)) (@span_join (Z 3) 16 80 16 (@span_join (Z 3) 8 80 8 h3x80 h3x88) (@span_join (Z 3) 8 96 8 h3x96 h3x104)))) (@span_join (Z 3) 56 112 59 (@span_join (Z 3) 24 112 32 (@span_join (Z 3) 8 112 16 h3x112 (@span_join (Z 3) 8 120 8 h3x120 h3x128)) (@span_join (Z 3) 16 136 16 (@span_join (Z 3) 8 136 8 h3x136 h3x144) (@span_join (Z 3) 8 152 8 h3x152 h3x160))) (@span_join (Z 3) 32 168 27 (@span_join (Z 3) 16 168 16 (@span_join (Z 3) 8 168 8 h3x168 h3x176) (@span_join (Z 3) 8 184 8 h3x184 h3x192)) (@span_join (Z 3) 16 200 11 (@span_join (Z 3) 8 200 8 h3x200 h3x208) (@span_join (Z 3) 8 216 3 h3x216 h3x224)))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x0 : span (Z 4) 8 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x8 : span (Z 4) 8 8 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x16 : span (Z 4) 8 16 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x24 : span (Z 4) 8 24 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x32 : span (Z 4) 8 32 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x40 : span (Z 4) 8 40 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x48 : span (Z 4) 8 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x56 : span (Z 4) 8 56 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x64 : span (Z 4) 8 64 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x72 : span (Z 4) 8 72 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x80 : span (Z 4) 8 80 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x88 : span (Z 4) 8 88 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x96 : span (Z 4) 8 96 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x104 : span (Z 4) 8 104 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x112 : span (Z 4) 8 112 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x120 : span (Z 4) 8 120 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x128 : span (Z 4) 8 128 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x136 : span (Z 4) 8 136 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x144 : span (Z 4) 8 144 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x152 : span (Z 4) 8 152 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x160 : span (Z 4) 8 160 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x168 : span (Z 4) 8 168 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x176 : span (Z 4) 8 176 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x184 : span (Z 4) 8 184 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x192 : span (Z 4) 8 192 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x200 : span (Z 4) 8 200 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x208 : span (Z 4) 8 208 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x216 : span (Z 4) 8 216 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x224 : span (Z 4) 8 224 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x232 : span (Z 4) 8 232 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x240 : span (Z 4) 7 240 = true := by decide +kernel
theorem z4 : span (Z 4) 247 0 = true := (@span_join (Z 4) 120 0 127 (@span_join (Z 4) 56 0 64 (@span_join (Z 4) 24 0 32 (@span_join (Z 4) 8 0 16 h4x0 (@span_join (Z 4) 8 8 8 h4x8 h4x16)) (@span_join (Z 4) 16 24 16 (@span_join (Z 4) 8 24 8 h4x24 h4x32) (@span_join (Z 4) 8 40 8 h4x40 h4x48))) (@span_join (Z 4) 32 56 32 (@span_join (Z 4) 16 56 16 (@span_join (Z 4) 8 56 8 h4x56 h4x64) (@span_join (Z 4) 8 72 8 h4x72 h4x80)) (@span_join (Z 4) 16 88 16 (@span_join (Z 4) 8 88 8 h4x88 h4x96) (@span_join (Z 4) 8 104 8 h4x104 h4x112)))) (@span_join (Z 4) 64 120 63 (@span_join (Z 4) 32 120 32 (@span_join (Z 4) 16 120 16 (@span_join (Z 4) 8 120 8 h4x120 h4x128) (@span_join (Z 4) 8 136 8 h4x136 h4x144)) (@span_join (Z 4) 16 152 16 (@span_join (Z 4) 8 152 8 h4x152 h4x160) (@span_join (Z 4) 8 168 8 h4x168 h4x176))) (@span_join (Z 4) 32 184 31 (@span_join (Z 4) 16 184 16 (@span_join (Z 4) 8 184 8 h4x184 h4x192) (@span_join (Z 4) 8 200 8 h4x200 h4x208)) (@span_join (Z 4) 16 216 15 (@span_join (Z 4) 8 216 8 h4x216 h4x224) (@span_join (Z 4) 8 232 7 h4x232 h4x240)))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x0 : span (Z 5) 8 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x8 : span (Z 5) 8 8 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x16 : span (Z 5) 5 16 = true := by decide +kernel
theorem z5 : span (Z 5) 21 0 = true := (@span_join (Z 5) 8 0 13 h5x0 (@span_join (Z 5) 8 8 5 h5x8 h5x16))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x0 : span (Z 6) 1 0 = true := by decide +kernel
theorem z6 : span (Z 6) 1 0 = true := h6x0

theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · simp [NN]
  · simp [NN]
  · intro i hi
    exact span_ok z2 i (Nat.zero_le i) (by simpa [NN] using hi)
  · intro i hi
    exact span_ok z3 i (Nat.zero_le i) (by simpa [NN] using hi)
  · intro i hi
    exact span_ok z4 i (Nat.zero_le i) (by simpa [NN] using hi)
  · intro i hi
    exact span_ok z5 i (Nat.zero_le i) (by simpa [NN] using hi)
  · intro i hi
    exact span_ok z6 i (Nat.zero_le i) (by simpa [NN] using hi)

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : NatRun (mask 24) (goal 24) s xsG) : False := by
  have hl := run_len h
  have hlen : xsG.length = 4 := by decide +kernel
  rw [hlen] at hl
  have hlo : 3 ≤ s := by omega
  interval_cases s
  · exact bar_all (ori := id) (fun h => h) checked 3 (by decide) 226 (by decide)
      (Run.perm (by decide +kernel : xsG.Perm (S 3 226)) h)
  · exact bar_all (ori := id) (fun h => h) checked 4 (by decide) 244 (by decide)
      (Run.perm (by decide +kernel : xsG.Perm (S 4 244)) h)
  · exact bar_all (ori := id) (fun h => h) checked 5 (by decide) 19 (by decide)
      (Run.perm (by decide +kernel : xsG.Perm (S 5 19)) h)
  · exact bar_all (ori := id) (fun h => h) checked 6 (by decide) 0 (by decide)
      (Run.perm (by decide +kernel : xsG.Perm (S 6 0)) h)

theorem Run.swap_binary {α : Type} {i : α → α} {m j : α → α → α}
    {goal : α} {s : Nat} {xs : List α} (h : Run i m j goal s xs) : Run i j m goal s xs := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm hp ih
  | one save _ ih => exact Run.one save ih
  | two c ka kb _ ih =>
    cases c
    · exact Run.two true ka kb ih
    · exact Run.two false ka kb ih

def twoOfFour : BFn 4 := fun x =>
  (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2) || (x 1 && x 3) || (x 2 && x 3)

def flipFn (f : BFn 4) : BFn 4 := fun x => !(f (fun i => !(x i)))

theorem excludeTwo : ¬ HasCircuitSize 4 twoOfFour 6 := by
  intro h
  obtain ⟨s, hs, ws, sub, run⟩ := exists_run twoOfFour ⟨fun _ => false, fun _ => true, by decide⟩ 6 h
  have mapped : Run (invF (n := 4)) joinF meetF (flipFn twoOfFour) s (ws.map flipFn) := by
    apply Run.map flipFn (h := run)
    · intro a
      rfl
    · intro a b
      funext x
      simp [flipFn, meetF, joinF]
    · intro a b
      funext x
      simp [flipFn, meetF, joinF]
  have eq : flipFn twoOfFour = fG := by decide +kernel
  rw [eq] at mapped
  have rt : NatRun (mask 24) (encL fG rowsG) s ((ws.map flipFn).map fun a => encL a rowsG) :=
    Run.map (fun a : BFn 4 => encL a rowsG)
      (fun a => by rw [maskG]; exact encL_inv a rowsG)
      (fun a b => encL_and a b rowsG) (fun a b => encL_or a b rowsG) mapped.swap_binary
  rw [enc_goalG] at rt
  refine no_subG noRunFull s hs _ ?_ rt
  rw [← enc_inputsG]
  have mappedSub := sub.map flipFn
  have proj : (List.ofFn fun (i : Fin 4) => (fun x : Fin 4 → Bool => x i)).map flipFn =
      List.ofFn fun (i : Fin 4) => (fun x : Fin 4 → Bool => x i) := by decide +kernel
  rw [proj] at mappedSub
  exact mappedSub.map _

end Leaf5454

lemma twoOfFour_lb (t : ℕ) (h : HasCircuitSize 4 (tblFn 4 65256) t) : 7 ≤ t := by
  have heq : tblFn 4 65256 = Leaf5454.twoOfFour := eq4 (by decide)
  rw [heq] at h; by_contra hlt; obtain ⟨C, fan, sz, ev⟩ := h
  exact Leaf5454.excludeTwo ⟨C, fan, by omega, ev⟩

lemma threeOfFour_lb (t : ℕ) (h : HasCircuitSize 4 (tblFn 4 59520) t) : 7 ≤ t := by
  have heq : tblFn 4 59520 = Leaf5454.fG := eq4 (by decide)
  rw [heq] at h; by_contra hlt; obtain ⟨C, fan, sz, ev⟩ := h
  obtain ⟨s, hs, ws, sub, run⟩ := Leaf5454.exists_run Leaf5454.fG ⟨fun _ => false, fun _ => true, by decide⟩ 6 ⟨C, fan, by omega, ev⟩
  have rt : Leaf5454.NatRun (Leaf5454.mask 24) (Leaf5454.encL Leaf5454.fG Leaf5454.rowsG) s (ws.map fun a => Leaf5454.encL a Leaf5454.rowsG) :=
    Leaf5454.Run.map (fun a : BFn 4 => Leaf5454.encL a Leaf5454.rowsG)
      (fun a => by rw [Leaf5454.maskG]; exact Leaf5454.encL_inv a Leaf5454.rowsG)
      (fun a b => Leaf5454.encL_and a b Leaf5454.rowsG) (fun a b => Leaf5454.encL_or a b Leaf5454.rowsG) run
  rw [Leaf5454.enc_goalG] at rt
  refine Leaf5454.no_subG Leaf5454.noRunFull s hs _ ?_ rt
  rw [← Leaf5454.enc_inputsG]; exact sub.map _

lemma lb_3 (t : ℕ) (h : HasCircuitSize 4 (tblFn 4 59520) t) : 7 ≤ t :=
  threeOfFour_lb t h

lemma lb_2 (t : ℕ) (h : HasCircuitSize 5 (tblFn 5 3900735616) t) : 8 ≤ t := by
  have hp := relabel_size (![0, 1, 2, 4, 3] : Fin 5 → Fin 5) (tblFn 5 3900735616) t h
  have heqp : (fun x : Fin 5 → Bool => tblFn 5 3900735616 (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5))) = tblFn 5 3900735616 := eq5 (by decide)
  rw [heqp] at hp
  have hdep : ∃ x : Fin 5 → Bool, tblFn 5 3900735616 (Function.update x (Fin.last 4) (!(x (Fin.last 4)))) ≠ tblFn 5 3900735616 x :=
    ⟨pt 5 11, by decide⟩
  have hnc : ∃ y y' : Fin 4 → Bool, tblFn 5 3900735616 (Fin.snoc y true) ≠ tblFn 5 3900735616 (Fin.snoc y' true) :=
    ⟨pt 4 0, pt 4 7, by decide⟩
  obtain ⟨s', hs', hsub⟩ := elim1_last 4 (tblFn 5 3900735616) true t hdep hnc hp
  have heq : (fun y : Fin 4 → Bool => tblFn 5 3900735616 (Fin.snoc y true)) = tblFn 4 59520 := eq4 (by decide)
  rw [heq] at hsub
  have hlb := lb_3 s' hsub
  omega

lemma lb_5 (t : ℕ) (h : HasCircuitSize 4 (tblFn 4 59520) t) : 7 ≤ t :=
  threeOfFour_lb t h

lemma lb_4 (t : ℕ) (h : HasCircuitSize 5 (tblFn 5 3900737664) t) : 8 ≤ t := by
  have hp := relabel_size (![0, 1, 2, 3, 4] : Fin 5 → Fin 5) (tblFn 5 3900737664) t h
  have heqp : (fun x : Fin 5 → Bool => tblFn 5 3900737664 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5))) = tblFn 5 3900737664 := eq5 (by decide)
  rw [heqp] at hp
  have hdep : ∃ x : Fin 5 → Bool, tblFn 5 3900737664 (Function.update x (Fin.last 4) (!(x (Fin.last 4)))) ≠ tblFn 5 3900737664 x :=
    ⟨pt 5 13, by decide⟩
  have hnc : ∃ y y' : Fin 4 → Bool, tblFn 5 3900737664 (Fin.snoc y true) ≠ tblFn 5 3900737664 (Fin.snoc y' true) :=
    ⟨pt 4 0, pt 4 7, by decide⟩
  obtain ⟨s', hs', hsub⟩ := elim1_last 4 (tblFn 5 3900737664) true t hdep hnc hp
  have heq : (fun y : Fin 4 → Bool => tblFn 5 3900737664 (Fin.snoc y true)) = tblFn 4 59520 := eq4 (by decide)
  rw [heq] at hsub
  have hlb := lb_5 s' hsub
  omega

lemma lb_1 (t : ℕ) (h : HasCircuitSize 6 (tblFn 6 16753540701056172160) t) : 10 ≤ t := by
  have hp := relabel_size (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) (tblFn 6 16753540701056172160) t h
  have heqp : (fun x : Fin 6 → Bool => tblFn 6 16753540701056172160 (x ∘ (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6))) = tblFn 6 16753540701056172160 := eq6 (by decide)
  rw [heqp] at hp
  have hdep : ∃ x : Fin 6 → Bool, tblFn 6 16753540701056172160 (Function.update x (Fin.last 5) (!(x (Fin.last 5)))) ≠ tblFn 6 16753540701056172160 x :=
    ⟨pt 6 11, by decide⟩
  have hnc0 : ∃ y y' : Fin 5 → Bool, tblFn 6 16753540701056172160 (Fin.snoc y false) ≠ tblFn 6 16753540701056172160 (Fin.snoc y' false) :=
    ⟨pt 5 0, pt 5 7, by decide⟩
  have hnc1 : ∃ y y' : Fin 5 → Bool, tblFn 6 16753540701056172160 (Fin.snoc y true) ≠ tblFn 6 16753540701056172160 (Fin.snoc y' true) :=
    ⟨pt 5 0, pt 5 7, by decide⟩
  obtain ⟨b, s', hs', hsub⟩ := elim2_last 5 (tblFn 6 16753540701056172160) t hdep hnc0 hnc1 hp
  cases b
  · have heq : (fun y : Fin 5 → Bool => tblFn 6 16753540701056172160 (Fin.snoc y false)) = tblFn 5 3900735616 := eq5 (by decide)
    rw [heq] at hsub; have hlb := lb_2 s' hsub; omega
  · have heq : (fun y : Fin 5 → Bool => tblFn 6 16753540701056172160 (Fin.snoc y true)) = tblFn 5 3900737664 := eq5 (by decide)
    rw [heq] at hsub; have hlb := lb_4 s' hsub; omega

def witnessCirc : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.and, [3, 6]⟩,
    ⟨GateOp.and, [1, 12]⟩,
    ⟨GateOp.or, [8, 13]⟩,
    ⟨GateOp.and, [11, 14]⟩], 15⟩

theorem upper : HasCircuitSize 6 (tblFn 6 16753540701056172160) 10 := by
  refine ⟨witnessCirc, by simp [FanInTwo, witnessCirc], by decide, ?_⟩
  have eq : (fun x : Fin 6 → Bool => witnessCirc.eval (List.ofFn x)) = tblFn 6 16753540701056172160 := eq6 (by decide)
  exact congrFun eq

theorem lower : ∀ t : ℕ, HasCircuitSize 6 (tblFn 6 16753540701056172160) t → 10 ≤ t :=
  lb_1

end PEqualNP.Outside.V_meta_76760__k10

open PEqualNP.Outside.V_meta_76760__k10 in
theorem PEqualNP.Outside.V_meta_76760__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16753540701056172160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16753540701056172160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨upper, lower⟩

end Donor0

namespace Donor1

namespace PEqualNP.Outside.V_meta_75824__k10_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))

    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xe888a800e888a800e888a800e888a800e888a800e888a800e888a800e888a800
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xe8a8a800e888a800e8a8a800e888a800e8a8a800e888a800e8a8a800e888a800
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (5, 13), (7, 15), (7, 23), (9, 11), (9, 13), (10, 11), (12, 13), (14, 15), (14, 30), (17, 19), (18, 19), (21, 23), (21, 29), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [3, 3, 5, 7, 7, 9, 9, 10, 12, 14, 14, 17, 18, 21, 21, 22, 22, 25, 25, 26, 26, 28, 28]
def r2sG : List Nat := [11, 19, 13, 15, 23, 11, 13, 11, 13, 15, 30, 19, 19, 23, 29, 23, 30, 27, 29, 27, 30, 29, 30]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [15423598629643, 27548391968011]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ff80000000000000000000000000000000000000000000000000000000000007e07e0000000000000000000000000000000000000000000000000000000000061e71c000000000000000000000000000000000000000000000000000000000019969b000000000000000000000000000000000000000000000000000000000006687f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffc1200000000000000000000000000000000000000000000000000000000007f47ed000000000000000000000000000000000000000000000000000000000075e75c00000000000000000000000000000000000000000000000000000000005bbebb00000000000000000000000000000000000000000000000000000000002efbff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 6 := S_31.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (5, 13), (7, 15), (7, 23), (9, 11), (9, 13), (10, 11), (12, 13), (14, 15), (14, 30), (17, 19), (18, 19), (21, 23), (21, 29), (21, 53), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30), (35, 43), (35, 51), (37, 45), (37, 53), (39, 47), (39, 55), (41, 43), (41, 45), (42, 43), (44, 45), (46, 47), (46, 62), (49, 51), (49, 53), (50, 51), (52, 53), (54, 55), (54, 62), (57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 5, 7, 7, 9, 9, 10, 12, 14, 14, 17, 18, 21, 21, 21, 22, 22, 25, 25, 26, 26, 28, 28, 35, 35, 37, 37, 39, 39, 41, 41, 42, 44, 46, 46, 49, 49, 50, 52, 54, 54, 57, 57, 58, 58, 60, 60]
def r2sG : List Nat := [11, 19, 13, 15, 23, 11, 13, 11, 13, 15, 30, 19, 19, 23, 29, 53, 23, 30, 27, 29, 27, 30, 29, 30, 43, 51, 45, 53, 47, 55, 43, 45, 43, 45, 47, 62, 51, 53, 51, 53, 55, 62, 59, 61, 59, 62, 61, 62]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [64017496149259, 59571851954974, 62905066066741, 27518209035531, 59541905345299, 23348351671821, 66220762925854, 27548897389325, 24280460834067, 66138975112501, 66202979470622, 38681383408395, 62870706326285, 24250043018014, 64017497660947, 38728073940235, 66139110841869, 59571854060318, 27548391968011, 62840022307595, 66220460935966, 45278553840907, 45247834690315, 62870706328333, 64004559801118]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 21
  | 5 => 259
  | 6 => 909
  | 7 => 505
  | 8 => 30
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc50c5dd6c46bf7d6b12ac62d9bcfc20d89d3200789887c6d84efcdab7d5a1f5976265b616553afe764a571755b51a78057e2cb0d3c2517c8389bc99e21f255671cf82a9814d009f2132509e60a9e162707c8dd10
  | 5, 0 => 0x2458456423f5aadb22ea3da9228f24cf21a145592187b16c2160c00c20eea9571f11fed81da844911d29fc301c1533ab1b80ff011abc43ca1a6f41e91a077bf21996691c18bfb06718bcf604185a89e817a1d7d11767c2ba166b92cb155f2cdf155805da14c7e2941458c8dd11b8d530118df49d10fae39c10dfff01101373af100dbcec0f418e220dc9aafc0d95e0800d213aee0ca9a1b60ca3b5de0c4ea4ac0c115c7c0b6d30660a22e91c09ee80de09288af708fe0e3e08aa7ae508041d490784ed88075ff67d06f1b85b0688faac0557db330503b95604ed3a170351d1ce028b808e02268f8301d6f450012adb1700a7c56d00993710008bf3920015ed7f
  | 5, 1 => 0x4d0bc2944d040ac34bad533a4a4fbe8049ca1dc54848652c47d5a8ad4766bed6473048004620119a45e1d42a45cf8dc945a0d91945a0a325457a831344920d3c424f8c1c41abc18241531e7b40c9177c40960e184072612240472c73400e980e3fc9e9c03e1a06c33da62f473d8305c83d325e223cf725be3cf59fa73c811ffa3c60ea603c4b052b3bbd8ebe3aa49de5393421df38ef7fc6385af1a137b9bc98377c4b01374f52a736d7baf63420ed1033f12d9733cf6e9d33c1de563299c9973222c9232fa2c2262f227c872e4f20602dfaec982d6f37062d32e3c62c79a9c22c4bbfe82ba1138c2aba5c912a172a27297bbb5f291509f5282f6a75250ff24c
  | 5, 2 => 0x8486b98583a1f35482e0523f7fb24cab7f6292e57f33c49e7de510e67cb29ae77b44d3d77983ca617958c89678f95c1f75ae42fd746c6be2741d3b687405f87a73a8461472d11f46727f341270e9d2a26f67877f6f1637146eda380b6df85e5e6d2be5456d0490666cbf81356c66792d6bb424496b006ef06abf3d0969698717696209e6693bc00368f0709768cf076068c7bb0e686d9fcd66fbdf4c666b7e83626b4bdc616bf264605f6e836008e2ee5d92cf965bce23165b67788a59effd1959df37c558b4d59657a8071f55edf816541f25c853d7e1a45251930551622458508f59194f17a7a64ee461584ebb759d4ea5dfb24de3b8224d94e6fb4d84e556
  | 5, 3 => 0xe449d097dff948f9deb03050de56981fd92aa2b2d8a19c4cd1c6aa4fcd6d3f5fcc4c8453c97d20d6c4f4d7a6c158c543bfb4dc8dba346190b79f4364b5a82bdcb46d0942b434601db3527b19b195ed64afc50a13ace14ae7ac0137f4aaaefdf2aaac20fda8e5bf13a7fed1d9a49e584fa3114800a2ff1743a2973eb5a1eaf26aa1970f869f4449089f36a4059e1f432d9dbc1a859d0966ad9d016a929c6aabcb9c0c59cc9bafb5279af583569ac9f35e99bd0b2a9935b1769736f8969584095694e0318f93faf42c92b07c2f925a20fe91a99397911f9342907c07e39071a5ee905f5f8d8fba2a228e4324448c60f2d68b1bdcb98a2a485687683403871d2eb8
  | 5, 4 => 0xff387c8afcb792b2e7a001c0
  | 6, 0 => 0x930900608fe0e3e08f93be008defe5008c0717608be569a08a714d3088b9c37087bbfc208497536082a1dbb0807ec2507fe25ca07b6503707793dee074d7544073fa10a073b4383071ebcc607183318070b6e2706e534f106e4120e06df922f06b6b95906872e77064fcace063a013b0630c5f605a617bc0587e8c6057fb2bf0573298d0567fa510524aa2c051cab0704dd3876046755160462e13504547ac4043aed2d03ff13a503f1a14a03e8417903c606e502d338cd02a877cd027b432e023e5948022760e601d045a5019d10e701680781012adb17011ce9dd0104b42a00e71d0200df00610084b00c007d1f410070fb19004776160010041b000f0637
  | 6, 1 => 0x13277c441305faff12e6d7151296c3861274662d126c23b3123e6ab81203045e11fe555911d7ef0c11c71d0011ba5b9911a58ee011979c251182c6e911418fe4110c69a710fafe6d10f7dc1910d6ef02108dfb001089dc7e106a4d390feca8e60fbc9d250f73cf570f39231c0f0a2ca10ed48efb0eccb7400ec0b7fc0ea563de0e92f8d30e5c2def0e49fc2e0e45f06f0e3592780dc576640d8687440d7a66490d5e83790d58cc930d15d59f0ce919930cbb0cb60c95bc360c76b2fc0c4fde9f0c3fce240bf40aef0b760dc10b7562550b0dcc500ae213d90ab5165e0a9a08ae0a5e03e80a4b7ec00a07784409ee80de09abaf5b099bd7f7097f4255097b23d3
  | 6, 2 => 0x1ae508631abb96571ab0a9001aaef2791a977da81a86a2521a11db9019f58fc019ccae5619b9c86819ae0d63198f3d58194dd7861932068f19169432190d0e041909104b18fc80cd18a1db0a18917f9418667dc9185e1bcc185ae160184d71d418491f3e1837dadf181ff916180559ee17f4260017edf37f17e5a7ad17b91445178f9dc817802805176c3e871760c7b5173bcd84170d28fa170992d2170095b516fc533b16ec691516b79c5416a36f17167b58e81608a9d115e9c52315d87aeb15bd53df153315f2151be1361508db9b14dd4648149a449b146dd67814498cb91418b8d514157e5113e889c513e23a6c13b13c8e13a474e1138f3c1d135be6a3
  | 6, 3 => 0x25c57df7254f9c3425382dc5250ff24c24fac72624ecde5924c51141241a1c8a23ed20eb23a8da9422e5baf6227d20f922725c46226fc5be2261e21c223e427a223ceb57223769d321f40ce021e938f621dc168d21d8207721d6d2582190f9bd212acd6b20d3d93220683a73204765262039fdd72014b8841ffcb5301fe205301fbf3ceb1fb10f7a1fa76a351f3b74a81f3289d01eedcbb71ed2190f1ec054711ea7e76f1e740a581e0a2fbf1df565bf1df000af1de8e6291db0e5091daf23d21d7550671d62fcac1d5f696b1d5957db1d21e7271ceeaed11cb356241bdc203c1ba8fd461ba6bd471b8989a61b7a5ef31b2149f21af080381aed8a131ae55435
  | 6, 4 => 0x329818b0321de2bd31be3162318ed6dd314fc4ae3134e2c2310e074930f8d5e330e8fb7e30c5a1fa30b17a1b30880bf6306b06c73020be7a3007fae53002663c2f364e4c2f16dd022f0941b02eb2619a2ea773e12e717f782e346ced2d7a8e132cfd4cb22c9221e72c8856932c7756c52c5e54df2c5b3a6b2c2c43bc2bde99f52baf016a2b4cdf842b3aadc32b2d36a32a7a04d92a4f350e2a410c0329ea1d382979534b2967649129475b41291b64552866bf56282f6a75281ee37b281d34a22818b9f227fe7de527c3c57a27bf8f03275bfa662732949c2728ddce26b622e026833e65264a9d7c264570c026354fb42611b7412608ac4426057a5825cfafe5
  | 6, 5 => 0x3f8b2cfe3f313b653f0b3c833ebf5c103e51fe3b3e12c7723dac9a573d7b1e3a3d3209773cf725be3ccba3f23cb3b2033c904c443c8b9d9f3c153f903c147d313c0ea2853bcc4b8e3baf1fbf3b58b3da3aefc9ab3a7dbf433a728eb63a6071293a34dc6539f45ca439aa4f6c39a6d15b39955ad5396b594f382f5c6137ee6b1137ad689437a5ab2f3690e87b3641f862364134b4363f04843628707535fdbf9935d3d2c835823129358038233567f0b235389f97352155d034ebb57b34e1be4134bd92e33486220f344e166f344b14f1341a38d5340c055d33e111003395cf303387c5c43385f82633735f67334b79113342c8b8333c7658332ff082331227f4
  | 6, 6 => 0x4ce69ba94cc5fa3c4cad02654ca2cfc24c7875a54c3ac3c24c3713e34c32b65c4c2ce2ab4c2af8504c17e98e4bc972454b60c7774b49a5424b225d2b4aea70b74ae5bac34aa4fd714a974fec4a48324d4a4282984a19e0d649da412749b1cb3f499b524549534563494d6eaf494735504926b510484290cf47ab73274798997147623978475821f24745a72247224d9e46f8474e46c78d0645eb319d45d333c345c4616d44e31715448e9c834421a80f43e0c82343e051f743cfd02243a6d47543a5743a43a4ce57433fa33f4323f83b42d567a84247e360422bc45541814761417c5d42417ae7e7415c5884409f53bf40726122405380cd404969473fa021c5
  | 6, 7 => 0x5c8e153c5c7a379c5bef18b95bb55b165b4dc5895b3a8c005b1d38c35b0f4bc15a85e4375a4d4c4e59f16d3b59c6362a589b9a1a57bff5915745e0fb57258dfa56d8587356c1f2db5697767c56882d2e559b0952557f5c9154f4c9c454bc06ad549d984f547db453546b1a2b5450ce92541f25c853c061ca53b79f1453ac12f0534184d653416f075302a98252fc13d8527c93565270e9b852352cbc51f4736e51eea6ae518ce16f51602e4150fc577850c083ea5059fb934fd63c634f852c6d4f1d20fe4f0b02504eef42b84ed591294ecd1a174ec2e2d14eace9f14e7581dd4e7421054e240b844de987784d8edfa44d704fb84d587fdf4d28a2c64d167105
  | 6, 8 => 0x6a13670469f8a15f69dfc6f468b0ff8d689eda766821124f67fda5b667772902670627f367007b7966fbdf4c66e4cb6d66d3900e66cfa9b566c490a266c30d4f66c2968c6633053d6623651665f0de8965ccde6465c7f1e1658297b76539ae4664ef0a7e64b1e0f7648f1a2b648874166412729763b6134d62f60e5762d8cb5d62b9d8a962b51302628d2c46622abc3b61e23afd61cbb62361b265a16130f73c60c081b7605add076058fe9f602bb2d35fc420375fb3dde15fae7b465f3c4a0f5f16df6a5f0db5c25ea6e5b85e656a0e5e4e12195e3446a55df3c6e45ddfd9db5dd029f45da62f275d915def5d6eca4c5d1eb4005d03b9ec5cfc81f05cf2b5ff
  | 6, 9 => 0x7cc27c837c8d51b07c433b4a7c355bb07c1fa32f7c1f7c4b7bf891e37bb3936c7ba061757aa3a9357a9238007a70f6017a5d67a27a3f52817a32935a7a2be2bb7a01335f79bb57ff794f6d02792e645b78f4340478b54dc1773a24fb771196b77697c9ef75d6a32675985b9875300ff774a6c36f74391d8f7405f87a73bdd483737c6a2472bc4726722375c471c71b6c718e49e4715da114711184517086eda070802da07032209c6ff228d76fc7ff896fc54aba6faf6c706f7113956ee525036ebef2bf6e89a2ed6df384186db1357f6cd020406cb0550e6c8913746c5e9d666c5be4026c55d0e46bc331326ba2e3c56b97abef6b437eae6a3adcdc6a145e33
  | 6, 10 => 0x8d3dea5a8ced8c018cdb19438c87dbf08c8712ec8c7b4b3d8c0b847c8b974f2d8b53920a8b1bdcb98b047cde8ae435ad8a87ece88a7a9db88a4f9bed8a4ecf3d8a4ae59e89f2d53c89e18f4c89cec5d1891e422e88fcfe5588ad1ada888a4536880cdd5b87e0e1ce87b1a13f8785c8f48779fbe08747520086acf24a8697e97e862496c985a4a12685785a418577d88584fccbd184959beb8408a2fd83e4fe5d83b3482182771924819b4b088182b75981414c0580f5fc998094d00f801009e77ff693ae7fefa5537fe5081c7fcf8a267fc409ec7f5d02fb7f5b88137ed302697e8d0d417e1c26677de64f3c7dd684707da329187d8a11e37d1d729b7cc86c17
  | 6, 11 => 0xa3363a9ba2b12677a296fa28a1745b98a0fdb8f1a084a1fb9f67cab99f4449089f2bfd249f0d7f999efdaaf79e5b2f2f9e31fd9a9dccd3d09dcb5fb69dc7b8199d58cf549d48dcf29ce253c09cc81a939c6f54319c029e899bd345fc9ba0f5689aa4f57b99fd434d997f147c99428cac993cbbb5992c9f8b99179fc8983f162997ef9c3996bc370a95fd8d9795bdb7e29570bdb995100a4b947b455e94759ec39466acaa93ff390693d611bd936a0d269309a0c392f9ae4292bf5822927e36f2920a199591a39db89199b1d99180cfe5915e549890fd30bd90c0e84590be5ef18fc4b2748f9e45af8f8431c68f648a5d8f01131f8e725f848daa93db8d7ea707
  | 6, 12 => 0xb5a229e6b5a0c1abb57dd68fb570edadb53b688ab4f26a23b46d0942b3e58593b34b2de9b33174afb2a00218b2110892b1a8c23ab172d971b0f1945fb0b62913b094f4e0b08d31eeb03b1c5fafedb434afc50a13af320df4ae6f1de4ae4f062dadf7ea0aadce3011ada77e9fad81abe0ad7fcbc1ad7e5da4ad245454ad14b3cdac89e8cbac1a3638ac142108abf2e73dabd3209daba8a25fab827285ab3644beaaf860f8aab60831aa9e82cdaa97474aa97755a4a940276aa8cc5a0fa8255610a801fc3aa78229f8a6c7661ca6bf7766a6768364a60b95aca5da4240a5c4ec06a5053c33a4d670c4a4c467f2a4bc745ba3f6d802a3a74f86a3622b25a35a4b36
  | 6, 13 => 0xe3963e6de17ef874dd580b4fdbfcf2f5db68c271db2c04c2da92f594d9287fbcd8093b49d6985041d55324bed51552b6d45296d2d41c88e2d38e3562d205b6aad1256833d11892ced02ede41cfa9f353cfa8f22ecf7ef188cf352890cf171212ce6a62a9cdef7705cde714bccd029b64ca2c216cc996f330c92eff1fc87d69bec85246a6c82744dbc6fa342cc6efaa1ec5cd3b79c4bc64c2c484c5f5c406c3f6c3409628c3248b03c2d474bfc28973bbc1fd94bec19cda02c18412e0c1558437c13d0596c0f9195bc0ac00f5bf61e8f5bea3ddd5bdef137fbd31a824bcecec10b80a3c48b7c62c7eb792a617b7903527b749d50ab686bea0b6187b80b5ed3c51
  | 6, 14 => 0xfb964055f4535373f29356edefa703a7efa50aa1ecdb2a90ec41d777eb9ce958ea012874e95e0499e8d6a521e83449b9e3e26edd
  | 7, 0 => 0x11c9fc591147c85c108cbea2106602d20feca8e60f88aeee0edcd7070ed48efb0ecd7e060eccb7400e62c7b30e49fc2e0de1f81f0db6ae630d7a66490d359d660d31a8270c11c00d0b8bbf6b0b5d6d290b19a1d30b198ec00b0770120ae68dfb0ae213d90a5133e10a4a180909d69a7109c8d28f0954eda1093db6800937a1e20858d433082f241e0801277907cb403407852a5a07793dee07540f08073b438306e4120e06d33f7406c8af810626d8910587e8c60544cdf60499b2c1046cf47e0451cc9a043aed2d0402104d03a5f4b30306fda902fbbdeb02f5fddb02cb099502c7e1c60296fcee01dd076b01c0cf2f00f8abef00f26ece007bfa2a002f4827
  | 7, 1 => 0x22d42c94225227cd21f40ce021da3c20216845b4212bd5322039fdd7201138cd1ed943511eb180c41dbf2e791dad523a1d8af6f41d0c61251c7f660e1c1160c61c02e4e51bd38e271b9b06e31b6588df1b3be7891b22957d1ae554351a93f4c61a28899f19e4b47719c2d80519b15e681983ef5b19728323196939d2196926bf194d07b41909104b18bc18ae18b98c20189246be186b8f5c184d71d417c2485d17a9689617a485a0178028051728990216ed244d169ad4dc168319a4167ebc1d1658ec56161ad83315dadce1159b56a615303b8814c25be7147be17a147387c814445611141f8fdd140ddc3213ec0a3313b478a2131d3b5412766fe611f546a6
  | 7, 2 => 0x3a9cdd1a3a2919be3889bf72386dc67538495668376a4f69375c328c36c151b136a016f73661bf2535db2393358f846f35895b043578c84e356e0b5e34d1c21a34bd92e333ac49493387c5c433513a60333c7658321de2bd31c32ec331b30d7c315f0dca313507a630c2219f30b17a1b30a941483092a0e23002663c2ffd69612fd35fd92f1086872ee5f83b2ee1b4002eb8b4e82d54bb612cfda1512cf45da32ceb381e2cc710002c4d451b2b3aadc32aa950482aa4095a292e66d928f2496d28a5bcb42880e0ed280c081527c93ad1273fec7026f479f926c74c0626b6092925720095250869ae24f1d90e24ecde5924c4815c24bad1af242a74e022f2b390
  | 7, 3 => 0x509f8ca3502df8bd4f1c75a54eb1e7524e240b844def43ed4d8180284d2885244d1671054cd3f7294cccf8674c8364a34c50a0f34c1021324c034b734c02950f4b550f714b0d46544ae5bac349c137dd47f7376147e5621747c09368479da6ee470ecdb246f3f1d646cd9c504621c46945db640945d1eda14541e848452bb7f64514c0b444aae862448b58424488eff643cfd02243a4ce574323f83b42d860fb42a809fe4247e360417604ab409f8ab4408d44064027bccd3fe16c1f3ef2c9303ecde4943ecd8cab3eca17bc3e51fe3b3e22f7d83d99f5103d7b1e3a3d32d0403cf2ea2c3ca49d893c5cd0913c153f903bcc4b8e3ba453603b8c25f93aefec36
  | 7, 4 => 0x690b0d3968f8c50e6874221a679e3ab8679b211f6722ad0067108e5267103ec5664a2e4d6608c413655e0be164bb1a68644d15206448c29f6438425e6430b85d63d8096f62a89ff762a0b64a6271ccbe626c61f962615f4b61b3740a61b0ce8d61356e3460c081b7608a602b606aaea5603fd0126013f4556001d5a75faaa4325ee65ec95e6214035e4f53365e4e7aea5dfdbd4f5db7a25f5d017f515cfc81f05b53dfd65b1760205ad310425ab5abb15a24f22f5a0f56b1595bb8d45731eb8a571cea8356c7b29456b41d97564fc87855fdc57d55a9608453e4bf65538ed0be537f76e652bef5e252652dd55264f30151f4736e51d26b8151529dc450c1bb7d
  | 7, 5 => 0x8c0b847c8b974f2d8b3625d88ae474e18ac1d3288a7a9a9d88ad1ada8863d05b878389bf868acfaf85b3ccb185a3bc0f859d96c6857f3777855ede9884fccbd184d2c175842625b583490ab082843189824ebd7681c3b156813bcdaf8128f3f380cb920780b18522809d616c8077f7197f2d59fd7dc3c7c37db3707d7c3a52057b7c8fb07b3302f57b2a9c047a9238007a5ac6337a01335f79ff8fe979fc07f6795af53878e4f5a2770282c076abcfae768e636575a3370774b31bd7748bed8271cfbe3471cfa26f711184516f36b6b86ee525036ea4acc46d7ee3416d7263e76cb455396c96dad26bbf6b7e6ad542766a498d1169da458569904ec9697c3983
  | 7, 6 => 0xb34b2de9b0b62913b0b06ff8b03b1c5faf359018adf473f8acd99b96abf80939abd3209daa7319c3a99d0106a888922ba85bc329a77db8c7a5d0888ea5cfa42ba54349f0a4234630a3dc3944a3bebdf8a37ea8d1a3091510a258df4ea0c6aa12a07a6a939fb89e4d9f4449089f36c9de9deb9d439cee05e09c26fc249bea8a5f9b8b7f669b4c7f429b0132a199fd434d99d4553f9839f57d97e41072967edfc895f2f054956af0e4955b050b94ea215094dbd1b49492ddb29437159c93ffe5d593d86ffd935864a69353153f92a9353792a47a8491869cbe911bcb6190dec3a290c0e84590943691902d5b0c8ff96af68ed4acb68dbaa4a18d8425078cbedd85
  | 7, 7 => 0xfb2524caf56a71faf303c3f4efb5a3deef2e9b0fee12c54dece046c1ecdb2a90ec01c0ebeab44034e7125d9fe6527f1ce3963e6de2ce85b5de7c5035dc5b1b28db2c04c2d80e38fad71460e3d6a4388cd358ca24d2c7c583d271ba71d24ac501d205b6aad11892ced0bc3a17cf352890cedaf033cdef7705cda49f1acd52d7cdcc3c097fcc39a4bbca2c216cc7abb727c68acfd0c58557c3c5825014c3827a75c3753fb4c2d474bfc169a7a0c0a94172c02871debf75efa6bead66f1bc1d1430ba11faf3b9a8c71bb99fd817b7f96484b7c62c7eb7aa7e56b749d50ab65b2236b401a675
  | 8, 0 => 0xf56a71faee12c54deab44034c68acfd0c0a94172c02871debc1d1430b749d50ab03b1c5fa5d0888ea4234630a0e187959437159c8ff96af669904ec962a89ff75d017f514e31041e46d95771448b58423ef2c9303e51fe3b3ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d043aed2d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa000088880000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000c0c0c0c0c000c000000000000000000000000000000000000000000000000000a8a8a8a8a888a888000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8
  | 0, 1 => 0xaaaaaa00aa00aa00000000000000000000000000000000000000000000000000fcfc0000cccc0000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ff00aa00ee00aa00000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000cccccccccccccccc
  | 0, 2 => 0xff00aa00ff00aa00000000000000000000000000000000000000000000000000f0f0f0f0f000a000000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000ffaaaaaaff000000000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000e0e0e0e0e0c0e0c00000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000ffaa0000ffaa0000
  | 0, 3 => 0xaa00aa00aa00aa00000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000a8a8a8a888888888000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000f0a0f000f000f000000000000000000000000000000000000000000000000000ffaa0000ff000000000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000f0a0f0a0f000f000
  | 0, 4 => 0xeeee0000eeee0000000000000000000000000000000000000000000000000000ffaaaa00ff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000aaaaaa00aa88aa00000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000ffaaaa00ff00aa00000000000000000000000000000000000000000000000000ffaa0000cc880000
  | 0, 5 => 0x3333333333333333000000000000000000000000000000000000000000000000f0f0f000f000f000000000000000000000000000000000000000000000000000ececececcccccccc0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000555555555555555500000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000fcfcfcfccccccccc
  | 0, 6 => 0x5500ff00ff00ff000000000000000000000000000000000000000000000000fcfc0000fccc0000000000000000000000000000000000000000000000000000ecec0000cccc0000000000000000000000000000000000000000000000000000fafa0000faaa0000000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000f0f0f0c0f0c0f0c0000000000000000000000000000000000000000000000000ffffffff00000000
  | 0, 7 => 0xf0f0f0f0e0c0e0c0000000000000000000000000000000000000000000000000eeee0000cccc0000000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000cccc0000cccc00000000000000000000000000000000000000000000000000000000333333333333000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000cccc8800cccc8800
  | 0, 8 => 0xffaaff00ff00ff00000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000cccc3333cccc3333000000000000000000000000000000000000000000000000faaa0000faaa0000000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000cc88cc88cc88cc88
  | 0, 9 => 0xf800f800f800f800000000000000000000000000000000000000000000000000ffff0000ff0000000000000000000000000000000000000000000000000000000000ffff3333ffff0000000000000000000000000000000000000000000000000f0f0f0f0fff0fff000000000000000000000000000000000000000000000000ffff0000c8c80000000000000000000000000000000000000000000000000000ffccffccffccffcc0000000000000000000000000000000000000000000000000000ffff0033ffff000000000000000000000000000000000000000000000000f0f0f0f0f080f080
  | 0, 10 => 0xfff0fff0ccc0ccc0000000000000000000000000000000000000000000000000ffff0000ffcc00000000000000000000000000000000000000000000000000005a5a5a5a5a5a5a5a0000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000fafafafafaaafaaa000000000000000000000000000000000000000000000000a0a0a0a0a000a000000000000000000000000000000000000000000000000000aaaaaaaaaa88aa88000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee
  | 0, 11 => 0xcccc8888cccc8888000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000ff00ff00fc00fc00000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000ffff888888888888000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000ffaaff00ffaaff00
  | 0, 12 => 0xffffff00ffffff0000000000000000000000000000000000000000000000000000ff55ff00ff55ff0000000000000000000000000000000000000000000000007777777777777777000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000ffffcccccccccccc000000000000000000000000000000000000000000000000ffaaffaaff88ff88000000000000000000000000000000000000000000000000f0f0f000f0f0f000
  | 0, 13 => 0xffffffffaa00aa000000000000000000000000000000000000000000000000000303ffff3333ffff000000000000000000000000000000000000000000000000ffffff00ffccff00000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000f0a0f0a0f080f08000000000000000000000000000000000000000000000000000ffffff00ffffff000000000000000000000000000000000000000000000000ffffccccffffcccc
  | 0, 14 => 0x5555ffff5555ffff00000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000f030f030f000f000000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000cc33cc33cc33cc33000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000fafa0000fafa0000
  | 0, 15 => 0xfff0fff0ff00ff00000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000fcfccccccccccccc000000000000000000000000000000000000000000000000f0e0f0e0f0c0f0c0000000000000000000000000000000000000000000000000eeeeeeeeee00ee000000000000000000000000000000000000000000000000000f0ff0f00f0ff0f0000000000000000000000000000000000000000000000000aaa8aaa8aa88aa88000000000000000000000000000000000000000000000000ffffcc00cc00cc00
  | 1, 0 => 0xffaa000000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000005757575757575757000000000000000000000000000000000000000000000000fafa0000c8c80000000000000000000000000000000000000000000000000000f0f0f0f00f0f0f0f000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000a0a0a0a0000000000000000000000000000000000000000000000000000000000f5f0f5f0fff0fff
  | 1, 1 => 0xffffff00000000000000000000000000000000000000000000000000000000003333ffff3333ffff000000000000000000000000000000000000000000000000ffffffffc8c8c8c80000000000000000000000000000000000000000000000003333cccc3333cccc000000000000000000000000000000000000000000000000ff33ff00ff00ff00000000000000000000000000000000000000000000000000cccccccccc88cc88000000000000000000000000000000000000000000000000ccff0000cccc0000000000000000000000000000000000000000000000000000cccccc00cccccc00
  | 1, 2 => 0xffffffffc0c0c0c0000000000000000000000000000000000000000000000000fff0fff0ffc0ffc0000000000000000000000000000000000000000000000000ee00aa00ee00aa00000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000ffee0000cccc0000000000000000000000000000000000000000000000000000f0f0f0f0e000e000000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000ffffaa00cccc8800
  | 1, 3 => 0xffff0000cfcf0000000000000000000000000000000000000000000000000000ffff0000fccc0000000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000eaeaeaeac0c0c0c0000000000000000000000000000000000000000000000000aaaaaaaaaa88aa00000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000f8f8f8f800000000000000000000000000000000000000000000000000000000f0f0f000f0c0f000
  | 1, 4 => 0xf8f8f8f8f888f888000000000000000000000000000000000000000000000000ff000000cc000000000000000000000000000000000000000000000000000000ffff0000cc880000000000000000000000000000000000000000000000000000ffff0000ffaa0000000000000000000000000000000000000000000000000000f0f0a000f0f0a000000000000000000000000000000000000000000000000000ffaaff00ff88ff00000000000000000000000000000000000000000000000000aaa0aaa0aa00aa000000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f
  | 1, 5 => 0xffff0000dddd0000000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000e0e0e0e0c0c0c0c0000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000f0f0f0a0f000f000000000000000000000000000000000000000000000000000fafafafac8c8c8c80000000000000000000000000000000000000000000000005555555555775577
  | 1, 6 => 0x33cc33cc33cc33cc000000000000000000000000000000000000000000000000ffaaaa00ffaaaa00000000000000000000000000000000000000000000000000aaaaaaaa55555555000000000000000000000000000000000000000000000000fa00aa00fa00aa00000000000000000000000000000000000000000000000000ffa0ffa0ff00ff00000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000ff00ff00ee00ee00
  | 1, 7 => 0xf0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000fffff0f0fcfcf0f0000000000000000000000000000000000000000000000000f0f00000c0c00000000000000000000000000000000000000000000000000000aaaaaa000000000000000000000000000000000000000000000000000000000000ffff0000ffff00000000000000000000000000000000000000000000000000f0f0f0f0f000f0f0000000000000000000000000000000000000000000000000f0f00f0ff0f00f0f
  | 1, 8 => 0xfffffffff0f0f0f0000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ecececececcceccc000000000000000000000000000000000000000000000000e0a0e0a0e0a0e0a0000000000000000000000000000000000000000000000000fffc0000cccc0000000000000000000000000000000000000000000000000000ff00ff0000ff00ff00000000000000000000000000000000000000000000000055aa55aa55aa55aa0000000000000000000000000000000000000000000000009999999999999999
  | 1, 9 => 0xffffffccffccffcc000000000000000000000000000000000000000000000000ffffffff0000f0f0000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000ffff00ff00000000000000000000000000000000000000000000000000000000f0f0f0f05050505000000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000ffffffccff00ff00000000000000000000000000000000000000000000000000a8a8a8a800000000
  | 1, 10 => 0xfffffffffff0fff0000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa80000000000000000000000000000000000000000000000000f0f0000ffff0000000000000000000000000000000000000000000000000000ffffffffcccc00000000000000000000000000000000000000000000000000000000ffff0000cccc000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd
  | 1, 11 => 0xfff0fff0fff0fff0000000000000000000000000000000000000000000000000ffffffff0000ffff0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ffff0f0fffff0f0f0000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000ffffffffffccffcc00000000000000000000000000000000000000000000000000000000ffff0000
  | 1, 12 => 0x555555ff555555ff000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffffffff0f0fffff000000000000000000000000000000000000000000000000fffff0f0ff00f000000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000ffffffffff55ff55000000000000000000000000000000000000000000000000cccccc88cccccc8800000000000000000000000000000000000000000000000000ff00aa00ff00aa
  | 1, 13 => 0xffff3300ffff3300000000000000000000000000000000000000000000000000ffffaaaa0000000000000000000000000000000000000000000000000000000033ff33ff33ff33ff00000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000ffffffff44444444000000000000000000000000000000000000000000000000fffc0000fffc0000000000000000000000000000000000000000000000000000eeeeeeeeeecceecc000000000000000000000000000000000000000000000000f0f0000000000000
  | 1, 14 => 0xfefefefecccccccc000000000000000000000000000000000000000000000000aa00ffffaa00ffff000000000000000000000000000000000000000000000000aaaaaaaa0000aaaa000000000000000000000000000000000000000000000000ff00ff00ff33ff33000000000000000000000000000000000000000000000000f0f0f0a0f0f0f0a000000000000000000000000000000000000000000000000055555555ffffffff000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000ffff0000aa000000
  | 1, 15 => 0xa0a0a0a0000000000000000000000000000000000000000000000000ffffffffffc0ffc00000000000000000000000000000000000000000000000000f0f0f0fffffffff000000000000000000000000000000000000000000000000fffff0f00000000000000000000000000000000000000000000000000000000005ff05ff05ff05ff000000000000000000000000000000000000000000000000ffffffffff00cc0000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000cccccccc00000000
  | 2, 0 => 0xf0f0c0c0c0c0c0c0000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000303ffff0303ffff0000000000000000000000000000000000000000000000003030303000000000000000000000000000000000000000000000000000000000f0fff0fff0fff0ff00000000000000000000000000000000000000000000000000f000f000f000f0
  | 2, 1 => 0xfffffffff000f000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000ffffffff5555ffff000000000000000000000000000000000000000000000000ffffffffff00ffff000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ccffccffcccccccc000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000f0f0f0f00000f0f0
  | 2, 2 => 0xcccc0000ffff0000000000000000000000000000000000000000000000000000ffffffff0f0f0f0f000000000000000000000000000000000000000000000000ffff555555555555000000000000000000000000000000000000000000000000eeeecccccccccccc000000000000000000000000000000000000000000000000aaaaffff0000ffff000000000000000000000000000000000000000000000000ffeeffeecccccccc000000000000000000000000000000000000000000000000ffffffff505050500000000000000000000000000000000000000000000000000000555500005555
  | 2, 3 => 0xffffffffff0fff0f000000000000000000000000000000000000000000000000000000003333000000000000000000000000000000000000000000000000000000000000fafafafa0000000000000000000000000000000000000000000000000000cccc0000cccc000000000000000000000000000000000000000000000000fffffffff0000000000000000000000000000000000000000000000000000000ff00ee00ff00ee00000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000f0f0f0f0f0a0f0a0
  | 2, 4 => 0xffffffff11111111000000000000000000000000000000000000000000000000cccccccccccc88880000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000ff00fa00ff00fa00000000000000000000000000000000000000000000000000ccccccccffffffff0000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000ffffffff80808080
  | 2, 5 => 0xf0f0f0f0c0c00000000000000000000000000000000000000000000000000000e0e0e0e0000000000000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000ffffffff0000cccc000000000000000000000000000000000000000000000000ff00ff00aa00aa000000000000000000000000000000000000000000000000000505ffff0505ffff000000000000000000000000000000000000000000000000ccccccffccccccff0000000000000000000000000000000000000000000000000000ffffffffffff
  | 2, 6 => 0xffffcccc00000000000000000000000000000000000000000000000000000000ff00ff00ffffffff000000000000000000000000000000000000000000000000ccccfcfcccccfcfc000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffffaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffffaa00aa00aa00000000000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000ec00ec00ec00ec00
  | 2, 7 => 0xfffafffaff00ff00000000000000000000000000000000000000000000000000aaffaaff000000000000000000000000000000000000000000000000000000000000ffaa0000ffaa000000000000000000000000000000000000000000000000ffffffffccccc0c000000000000000000000000000000000000000000000000055ff000055ff0000000000000000000000000000000000000000000000000000ffffffffaaaaaaaa00000000000000000000000000000000000000000000000033773377337733770000000000000000000000000000000000000000000000000000aaaaaaaaaaaa
  | 2, 8 => 0xffffffff88008800000000000000000000000000000000000000000000000000f0f0f0f0f0fff0ff000000000000000000000000000000000000000000000000ea00ea00ea00ea00000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000ffaaffaacc88cc88000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000f0f0ffff0000ffff
  | 2, 9 => 0xffffffff00cc00cc000000000000000000000000000000000000000000000000000000003f3f3f3f000000000000000000000000000000000000000000000000afafafaf00000000000000000000000000000000000000000000000000000000fffffffffa00fa00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000f0f0ffff0000000000000000000000000000000000000000000000000000000000aa00aa00000000
  | 2, 10 => 0xccff0000ccff0000000000000000000000000000000000000000000000000000afafafaf0f0f0f0f0000000000000000000000000000000000000000000000003333000000000000000000000000000000000000000000000000000000000000ffff0f0f0f0f0f0f000000000000000000000000000000000000000000000000aaaa0000000000000000000000000000000000000000000000000000000000000000000000ff0000000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000aaaaaaaaaa000000
  | 2, 11 => 0xaa00aa00aa00aa0000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000ff0fff0fff0fff0f0000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f0fffff0f0fffff000000000000000000000000000000000000000000000000ffffffff00ff00ff000000000000000000000000000000000000000000000000abababababababab000000000000000000000000000000000000000000000000ffff0000fafa0000
  | 2, 12 => 0xffffffffcc88cc88000000000000000000000000000000000000000000000000ffff5555ffff555500000000000000000000000000000000000000000000000055550000555500000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000ff00ff00cc00cc000000000000000000000000000000000000000000000000ffff0000c0c00000000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8000000000000000000000000000000000000000000000000aaffaaffaaffaaff
  | 2, 13 => 0xf0f5f0f5f0f5f0f5000000000000000000000000000000000000000000000000aa00aa00aaaaaaaa000000000000000000000000000000000000000000000000ffffffff0f000f00000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000f0ff0000f0ff0000000000000000000000000000000000000000000000000000ffff0f00ffff0f00000000000000000000000000000000000000000000000000eccceccceccceccc0000000000000000000000000000000000000000000000000000eeee0000eeee
  | 2, 14 => 0x5555550055555500000000000000000000000000000000000000000000000000eeaa0000eeaa0000000000000000000000000000000000000000000000000000ffffffffaa88aa88000000000000000000000000000000000000000000000000eeeeaaaacccc0000000000000000000000000000000000000000000000000000ff33ff33ff00ff00000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e00000000000000000000000000000000000000000000000000000000033ff33ff
  | 2, 15 => 0xf0a0a0a0f0a0a0a00000000000000000000000000000000000000000000000005555555555ff55ff000000000000000000000000000000000000000000000000ffffffffcfcfcfcf000000000000000000000000000000000000000000000000ffeeffeeffccffcc000000000000000000000000000000000000000000000000fcfc000000000000000000000000000000000000000000000000000000000000ffffffffff88ff88000000000000000000000000000000000000000000000000aaaaaaaaa000a000000000000000000000000000000000000000000000000000ff00ff00ffffff00
  | 3, 0 => 0xfaf0faf0aa00aa00000000000000000000000000000000000000000000000000f0f0f5f5f0f0f5f50000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000ffffffffffcc0000000000000000000000000000000000000000000000000000eeaaeeaacc00cc00000000000000000000000000000000000000000000000000ffffffff03030303000000000000000000000000000000000000000000000000ffffffff0000aaaa
  | 3, 1 => 0xe0e0a0a0e0e0a0a0000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000ffffccccff00cc00000000000000000000000000000000000000000000000000ffff00000f0f00000000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000f0f0f0f3f3f3f3f000000000000000000000000000000000000000000000000aaaaaaaa88008800000000000000000000000000000000000000000000000000ff00ff00fff0fff0
  | 3, 2 => 0xfff0f0f0ff000000000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000f8f8f0f0f8f8f0f0000000000000000000000000000000000000000000000000ccffccffccffccff00000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000ffffffff0a0a0a0a000000000000000000000000000000000000000000000000fffffff0ff00ff00000000000000000000000000000000000000000000000000ffffffff0000ff00
  | 3, 3 => 0xaaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000ffffffff00003333000000000000000000000000000000000000000000000000fcf0fcf0cc00cc00000000000000000000000000000000000000000000000000ffffffff88880000000000000000000000000000000000000000000000000000ffffaaaacccc8888000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000ffff0303ffff0303000000000000000000000000000000000000000000000000000000000f0f0f0f
  | 3, 4 => 0xffffffff55550000000000000000000000000000000000000000000000000000ff00ff00ff00aa00000000000000000000000000000000000000000000000000f5f5f5f555555555000000000000000000000000000000000000000000000000ffffffffdddddddd000000000000000000000000000000000000000000000000ffffffcccccccccc000000000000000000000000000000000000000000000000cccc0c0ccccc0c0c000000000000000000000000000000000000000000000000ff11ff11ff11ff11000000000000000000000000000000000000000000000000fff0ff00ff00ff00
  | 3, 5 => 0xff05ff05ff05ff05000000000000000000000000000000000000000000000000c0c0c0c0f0f0f0f000000000000000000000000000000000000000000000000000000000fcfcfcfc0000000000000000000000000000000000000000000000003322332233223322000000000000000000000000000000000000000000000000ffff8800ffff8800000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa0000000000000000000000000000000000000000000000003333333300000000
  | 3, 6 => 0xf0fff0ff00000000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000333322223333222200000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000fffffffffc00fc00000000000000000000000000000000000000000000000000ffffffffffccff00000000000000000000000000000000000000000000000000a0a0a0a08080808000000000000000000000000000000000000000000000000055550000ffff0000
  | 3, 7 => 0xffffff00cccccc000000000000000000000000000000000000000000000000000000000000aa00aa000000000000000000000000000000000000000000000000000000007777777700000000000000000000000000000000000000000000000000000000fffff0f0000000000000000000000000000000000000000000000000ffffffff00000f0f0000000000000000000000000000000000000000000000000707070707070707000000000000000000000000000000000000000000000000ecec0000ecec0000000000000000000000000000000000000000000000000000fff0ff00fff0ff00
  | 3, 8 => 0xf0f0e0e0f0f0e0e0000000000000000000000000000000000000000000000000ffffffffcc000000000000000000000000000000000000000000000000000000aaaaaaaa0a0a0a0a000000000000000000000000000000000000000000000000f030f030f030f0300000000000000000000000000000000000000000000000001111ffff1111ffff000000000000000000000000000000000000000000000000fafa000000000000000000000000000000000000000000000000000000000000ffffffff0000555500000000000000000000000000000000000000000000000055ff55ff55ff55ff
  | 3, 9 => 0x55555555000000000000000000000000000000000000000000000000ff00ff00ffaaffaa000000000000000000000000000000000000000000000000ffffaa0000000000000000000000000000000000000000000000000000000000ffff00ffffff00ff00000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000fcfcf0f0cccc0000000000000000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000f5f5f5f500000000
  | 3, 10 => 0x55005500ff00ff00000000000000000000000000000000000000000000000003ff03ff03ff03ff000000000000000000000000000000000000000000000000ffff0055ffff0055000000000000000000000000000000000000000000000000ff55ff55ff55ff550000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000ffffffff55005500000000000000000000000000000000000000000000000000ff00fc00ff00fc00000000000000000000000000000000000000000000000000ffff000088880000
  | 3, 11 => 0xf0f00000000000000000000000000000000000000000000000000000ff33ff33000000000000000000000000000000000000000000000000000000000fff0fff0fff0fff000000000000000000000000000000000000000000000000f0f03030f0f03030000000000000000000000000000000000000000000000000afafafafafafafaf0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a00000000000000000000000000000000000000000000000033333300333333000000000000000000000000000000000000000000000000003333333333003300
  | 3, 12 => 0x3300330000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000ffcc0000ffcc0000000000000000000000000000000000000000000000000000ffff0000cc000000000000000000000000000000000000000000000000000000eeee000000000000000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a000000000000000000000000000000000000000000000000000000000ffffcccc000000000000000000000000000000000000000000000000ff00ff00ff000000
  | 3, 13 => 0xfffffffffafafafa000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000ffffffff3333333300000000000000000000000000000000000000000000000000000000ffaaffaa
  | 3, 14 => 0xf0c0f0c0f0c0f0c000000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000004444444444444444000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000ff00ffffff00ffff000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000fafafafaaaaaaaaa
  | 3, 15 => 0xfafafafaf0f0f0f0000000000000000000000000000000000000000000000000ffffc0c0ffffc0c00000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000ccccffffccccffff000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000fffff0f0ffff00000000000000000000000000000000000000000000000000003030303030303030
  | 4, 0 => 0xccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000ffccffcccccccccc0000000000000000000000000000000000000000000000002222222222222222
  | 4, 1 => 0xffeeffeeffeeffee000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000f0f0fffff0f0ffff000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000ffffffffaaaa0000
  | 4, 2 => 0xffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000fffafffafffafffa000000000000000000000000000000000000000000000000a0a00000a0a000000000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000ffff0000f0f00000
  | 4, 3 => 0xfffcfffcfffcfffc0000000000000000000000000000000000000000000000001111111111111111000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000dddddddddddddddd000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0
  | 4, 4 => 0x8800880088008800000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000a000a000a000a000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2102408055000080090201f4000060241e07500000c020701140000606c0804d00006809020134000190600802d00005c16020154018090300f045400050090201340000600812045000040090200f40000e0340c02d00002809020074000060080501100000c02004004
  | 4, 0, 1 => 0x98090201340180d0201f07540001818020134000250240809100000c0208c224
  | 5, 0, 0 => 0x60240c0ac3a500039008090e00b5000060240802c375000020d8090200b500002024350200b5000020d0330200b500002038090202a50003005c3202015500006008310200b5000300940904c2f500020008090200b5000060082e0200b5000060082d02c2c5000060241e0ac11500003024080a8295000020a00909c0b5
  | 5, 0, 1 => 0x6008480200b500006008090202450000611c0902c2f500006008461140b500030008091100b50003010c090201f500030018021080b5000060600802c1f500041018091000b50003909409020135018280340802c1f6000030080802c2c5000060083f0200b5000020243e0200b5000390f4090f00b5000020243c02c3b5
  | 5, 0, 2 => 0x30080902051500030008010005450000600853020525000060082d0700b5000060240814429500006008091401d5000300184f0200050004e00809020135000090200b0a44d50004b0080908c0b500003008460200b500006008080a84c50000611c1b0200b50004b008090200b500003128090300b5000020240802c495
  | 5, 0, 3 => 0x20380d0200b500006184090201f500003008600200b5000030080917c0b5000030081c0200b5000060245e07811500056128090300b5000301740d02013500003170090200b5000030080916c0b50005a008090f00b500006164090201350004e160090200b50000615c0d0200b5000560080802c2c50003001802020555
  | 5, 0, 4 => 0x6c01802070115000061ac330201f5000060086a0200b5000300240804c69500068008330f00b500067018180200b500030024080546650003001802070655000300186302000500006160090206450000611c0802c2c500056008090205150000318c090200b5000060e402004005000060083302c2f500062008090f00b5
  | 5, 0, 5 => 0x78008090f00b5000560240802c295000060cc080a8295000060600802c2950003005c09020775000250240804c76500006008750200b5000300087400400500030018091cc0b500006008090b40050000600872020715000300082707011500030008700200050006f040090201f5000020240802c6e50006d094090200b5
  | 5, 0, 6 => 0x6208090205150000600823088815018020340802c1d6000060080802c8050000300809020005000300180207011500025024080ac135000030087e0200b5000061fc0d0202a5000061f80802c295000021f4090f00b5000060087c0200b500006008091ec115000060080802c4c5000300080802c7a50000600809020795
  | 5, 0, 7 => 0x300080902c8c50000622c0902c2f5018020240803c11600006008332280b5000092240802c2950004e008092200b5000020b80802c5450001021c090201f5000192180d0200b500030018020048550006c040090201f50006c0180208c22500002210090200b500003008320200b500006008830200b500003028090200b5
  | 5, 0, 8 => 0x300180202094500030040091001f5000030080b0bc2c5000030241e0200b5000300180208c225000301740d2200b500093008090200b5000062481e0200b5000560087e0200b50009109409020135000060082e02c2f500090008090200b50006c05c090201550008f09409020135000620080902c8e50008d0180208c225
  | 5, 0, 9 => 0x9e008090200b5000030f4090200b500003008330200b5000060089d2700b5000062087e0200b50003002427078115000060cc0802c29500006008090209b5000060081c0209a5000062644f0200b5000301d03d0040b500003008980200b500003008090201350009701802004005000062580d0200b50003002495020155
  | 5, 0, 10 => 0x20f80802c2c500006008a70200b50006d298090200b5000a5008090200b5000a40080902064500041040090200b5000020cc0b0bc54500030008a30e00b500003288090200b5000060340802ca150009101802004005000301c06302022500006008091006450003001802044a0500006008090b42a50009f0080802c2c5
  | 5, 0, 11 => 0x56008090202a5000020200b13054500006008180202a50000600833140115000060089d2b40b500030008a3020135000020380902c2f5000060088607011500030024ac020135000030240b0bc2950000305c090200b500006008ab08c22500006008aa0200b500006008a90202250000600809020a8500003008090202a5
  | 5, 0, 12 => 0x62cc0d0200b5000b211c0902015500003008b10200b5000062c0090209a500006208330200b5000060cc1e0200b500003008092200b500010024860201f5000060088608c225000620083c02c2c5104060240c02c116000af008090202a50000600809020515000060080d0b40b500003008092b80b5000300081c044545
  | 5, 0, 13 => 0x67094330200b500003008090200b5000300180902cb750c05d0343c0300b60000300809020245000062180d020135000060b8080300b5000060a00d0300b5000300183d0040050003005c09020135000302d8090201f500030008230885450000600809020b550001702486020155000302d009020155000090f80802c295
  | 5, 0, 14 => 0x30094090201350003001802024c050000300809020715000620243c02c29500056008090200b500003008bf0200b500003008be0202250003005c090542f5000bd008bc0200b5000250240804cbb5000300240802cba500006008b90200b5000030080908c0b500030008b80200b500006170720200b5000300400907c2f5
  | 5, 0, 15 => 0xc6040090201f500006008230ac22500003008080a82c5000300186308c22500006008093140b50000600823088765000020240814454500006008120200b5000060081c0ac115000060200b130295000060081c0447650003001802310115000c3008090200b500006308090200b5000af008090200b50003001809020c15
  | 5, 1, 0 => 0x18090302b07c1160000612809030515018090200c02c0f6
  | 6, 0, 0 => 0x6334020200b0b1800018022f8080ac226000020240802c9a1518001b006008320200b6000cc018090200b0a5800000060082e0200b5000060080932c080a9800018020240b0bcca6000c9018020240802d800018020cc5d0200b600030018be18c080898001b0060080914011600006008be0cc0802d8000180202408000c86000c7008860200b1518000187f2180d0200b6
  | 6, 0, 1 => 0x3019c25024080a98000c06b0240807c546000300180202408351800018020cc0802c22600006008090200b34d800348020240802c54600030008090200b3458000c0020c80802c15600091018020240802d800138020240802c54600006008092b40802d8000c006008093400b6000cf018020240802d8000c0062f808088296000ce018020240802d8000c0020245009c116
  | 6, 0, 2 => 0xd20e4020240802d8000e4020240802c546000c7018022180b0bd80001809218080a8296000300089d0040b1518000c006008180200b6000dc018020240802d8000187f008090202a60003036c020200b369800364060240802c296000020240802c5436180035c06008330200b6000063583d0240802d8000c0d5008090f00b60000600c020240802d800018020a00902c2f6
  | 6, 0, 3 => 0x6c38c021740802d800000020243e0200b5000e2018020240802d800018020240b2682f60003001802024e102d80024406008091000b600030018090200b3818000c056008090200b6000d900c020240802d8000c0060f4090202a600030008be1c008089800244060080908c0b600030018020cc080a98000183937c0d0200b6000de018020240802d800008090200b150dd6
  | 6, 0, 4 => 0x61280202408145800018020cc0802c646000d2018020240b0bd80000874024860200b600006138020240b0bd8000c0060080902000600006008090209a08980000c02024bc0200b600030018020240839d8000c00600809398116000020245e09c0802d800000030080802c2c5000e5018020240802d80039006008090200b600002024080a8541d9800104020240802c546
  | 6, 0, 5 => 0x63c0020240802d800018020240b0bcdd6000060e4020240b0bd80006402024860200b6000303bc020240802d8003b8060080917c0b6000300184a0240b3b5800018020240802cec6000060080902c2f36180004002024860200b6000eb018020240802d8000c0ea008090200b600006008093a40802d8001b0020200b0b0546000300186b0241f0bd800008093a0080f00b6
  | 6, 0, 6 => 0x30008090200b3d980001802358090202a600091018022f808089800008090202b0a854600006008090a82f1d9800104060080902c2f6000020240802cf51518000c006008320200b6000063d0020240802d8000c010008090201f600030018023cc0802d800018090200b3c8296000f1018020240802d8000c0060080914011601802024080ac1f045c000c006008460040b6
  | 6, 0, 7 => 0xfe018020240802d800018020200b3f42c6000fc008090200b1518000e4020240802c8e60006c018820240802d8000c0060240802cfb601802024080300b269c003e806008090200b6000090200b0a4f915180024406008bf0200b60000600833020f802d80000c02208090200b600006008f70240802d800188060080802c2c600030024080a82915180034868008090f00b6
  | 6, 0, 8 => 0x60e46b0240807d800424060240802c29600002025080200b15180019c06008330200b6000060080941c0802d800418020240802c54600030018024140b4118000c0020240802d036000060080902c2f4098001a039008090f00b600030024270780802d8000c0060240802c66600030019010200b4018001b0060080b0bc2c600006008090202a3e5800018020240802cff6
  | 6, 0, 9 => 0x302c817024080558000c0e30085d0200b600006128092180c02d800018390089d0040b60010d018020240802d80001802024080ac3a60000600809020640a98003b8060240802c2960010c018020240802d80001802024180200b600030008600203c02d8000c006008090e00b600030018020200b28180001856008090200b6000300190b0240c02d800018094280802c296
  | 6, 0, 10 => 0x6164020240802d80036456008090200b60000600809114080a98000c0060242a0bc2960003001817024080a98003c406008090202b600030008090201544180043c06008090200b60009101802024081c58000c00205c09020156018020240d0200b269c0001802024330202a60003019c170240802d8000c0060f4090f00b600006008090ac2a0bd8001b0060090e0200b6
  | 6, 0, 11 => 0x6008462180802d800018470240802c15600030018250240804d80001802025140200b6000300189d18c0802d800018020240844c0b600003008091c80802d8003f0060080902c2f600006448020240802d8000c0b20080902077600039008090f00b0458001b0060080902013600067018860340802d80044406008090200b600030018020248804d8000180902c2f0a4f96
  | 6, 0, 12 => 0x300191a0240802d8000c006464090300b60006c018024600802d830008090f00b05411700006008090211702d8000c0021d00902c2f600091018093e00b0a58000c0062c0090200b600106018020240b0bd80031c03008090200b600030018020700b045800458060240802c29600115018020240802d800018ab0240802c29600030008091748802d8000c0020200b0b0546
  | 6, 0, 13 => 0x30064020240b0bd8001b006160090200b600091008090202a151800244030240802c296000060080948c0b48980048406008330200b600030040020240b0bd80048006008090200b60009100c02024f802d80047c06008090200b600006008090200b479800018020200b0b0ca60006f01802024080a9800018020240802d1d600039008090200b47180046c06008090200b6
  | 6, 0, 14 => 0x300089d1c00802d8000c0020240802d2a6000300180202c2f0b18000c067094092200b600030018020252902d80001839024080a829600030128090300b151800008090203c02d28600127018020240802d8000c006008094980b600003128020240802d800008ab1c0090200b600030018090780802d8003c406008090212560c0061740d0200c02dc000c006490090200b6
  | 6, 0, 15 => 0x30018094c00802d8000c0021180802c5460006c0183d0240802d80000062008090f00b500006008094bc0802d8001b006008330200b600006404860200b0a5800018cd0240802c296000060081c4b80802d8000c0060089d02d2d6000de008090202a15180001896008090200b60012c008090200b1518001b0064ac090200b60006c19c250240802d800018020cc0802c296
  | 6, 1, 0 => 0x39040020240802d8000184e0080802c2c60013300c020240802d8000c0680083c02c2c600132018020240802d8000c0191ac090201f6000300180228c0802d80024406008090a82f6000062180d0200b0a58000187f0080d0200b6000301ac100240807d8000e4021d0090200b600006008090200b4c58000c0060090e0200b6000300089d1d00102d800018020200b2682c6
  | 6, 1, 1 => 0x30018024600802d800018020200b0b0dd6000060e4020200b0b1800018020cc500200b600137008090203c02d800018020200b0b0d86000f1008090202a1518004d8020240802c54600002024e80200b1518000c0061ac0807c2c600030018020253502d800018020248617c0b6000d2018020200b0b1800000060083302c2f5000060089d0244502d8004d04e008090200b6
  | 6, 1, 2 => 0x300180208c0b0898000c0020240802d3d600003008090203c02d8004f006008090200b600030008090200b4ed8001b0090200b0a4546000300180211808089800104060080802c2c60013a008090202b1518000c0060080902d3960008f008090203c02d830008090203c02c13700030018021180b0bd80001802024cb0200b600006008090200b4e180001802024082042a6
  | 6, 1, 3 => 0x300081c0200b1518000187f008090200b600030018022c4080a9800018020cc080300b6000f1018020242a0bd80036406208090200b6000e3018020cc0802d800019360080902c2f600056128020240802d80001802024500209a60003019c250240802d80001802024e802c2f6000064fc020240802d800018090213e02c2960000618c092180802d8001b006008090202a6
  | 6, 1, 4 => 0x20240802c541d98001b403008090200b600030009441740802d80000c02024860200b600006008090200b2858004e806008090ac2f600030008600200b1518000c00600943020226000300183d0240802d8000c0020245f02c54600062018090200b0a580001942008090200b60006c019410240802d8000c006008330200b60013a0180202408191800009400240802c546
  | 6, 1, 5 => 0x21c0092180802d8000c0060340802d4a600002524090200b151800018090200b0a548600147018020240802d8001b006009460200b600030018095140802d8000180802c2c0a4f96000062180d0200c02d8000c0060202a0b02960006c0180902c2f0a580018803008090200b60000637c0d0200b1d9800018020cc0802c156000300089d1743c02d800018090200b3f4296
  | 6, 1, 6 => 0x154018020240802d800018020240b0bc766000b2008090201554d800018020240802d52600030018021800b0bd8000e402024085440b60003018c090200b151800018020240802d506000020248602c2f15180025c020240802c5460014f018090200b0a58000c0060081c02c2f600006008090200b539800018020214d02c2c60014c018630240802d8000180252c330200b6
  | 6, 1, 7 => 0x1060184a0240c02d8000c0e30080802d5b6000060080948c080a9800568060240802cf960003001802024080a98000c0060080902159600003008090200b01d8000c0b20080902015600030560020240802d800000060080802c4c5000300080955c0802d800018020215602c2c60000637c0d0200b0ad800018020240b0bd556000020240802c2b151800008091143e0200b6
  | 6, 1, 8 => 0x3001802024085858000c00605c090200b6000061ac090201f1d9800018020240b0ac2f60003001802024400a9800018020240802c6460000600809020640458000c00618c0902c2f600030018090216057d8000c0060240807d5e600006008090b40802d8000c006024950200b6000000c0060081c045400318020240802c546001160080802c2c1518000c0065740802d5c6
  | 6, 1, 9 => 0x6318020240b0bd800458060080b0bc2c601839008090300b045c000180202486020006000de008090200b591830018090343c0300b7000c7018860200b0a580001802024080a92260003000c020240b0bd800018022740102c76600030018025180802d8001b14b0240802c54600006008090200b58d80001962008090200b6000300180902c2f0a580024406008080a82c6
  | 6, 1, 10 => 0x91008090200b1518000c0025ac090200b6000061ac090202b07d8000c16a008090200b6000d2018090200b0a580025c060089d0040b600006138090200b0a580023c020240802c546000301a0090f00b0a5800338020240802c54600030018020256902d8000c0020240802d68600030008700240b0bd80059c06008090200b6000060240802c9a0a58000c16600809021656
  | 6, 1, 11 => 0x300189d0040b0a580059c06008091000b600030018025bc0802d800018020240802d6e60006c018020248802d800018022740102c2b6000d200c020240802d80000c020240802c54600006008860c80802d800018090200b0a4d860016d018020240802d800018020240802c0f600091018df0340802d800018020340802c816000300096c1740802d806008090203c02c9a7
  | 6, 1, 12 => 0x3008090200b0a980000c39008090200b60006c0080909c0802d8000186b318090201f600030018025c40802d80036406008090202a60006c018022c40802d830018090300b07c11700006008090200b5c1800378020240802c546000064d8020200b0b1800370020240802c54600006008720200b08980000c02094090200b6000060240802c29375800018390240802c296
  | 6, 1, 13 => 0x65e0020240802d800018030080902c2f60003001802024085dd8000c0061184f0200b600030008095d80802d8001b0060200b0b029600175018020240802d800244060080902c2f600006008095d00802d8000c0020240800054600030008090203c04d80037839008090200b60008f018020240b0bd80001973008090200b600030018090780b0458000c0065c80d0200b6
  | 6, 1, 14 => 0xc7018020cc0802d8000c0060240c02c3a600030008320200b151800064020240802c76600010008090200b1d98003c4020240802c546000390080902c2f1518000e4020203c02c2c6000dc018020240b0bd8001a137008090f00b6000021d17b0240802d8005e806008090200b6000000c0060082308940038c022185d0200b6000021d0090200b1d9800018020240802d796
  | 6, 1, 15 => 0xf1018020240b0bd800018092181e0200b6000303bc020240b0bd80060006008090200b60003001802004220458000c0060097f0200b600006008090200b5f9800008740240802c2b6000300180216c0102d8005f4060080802c2c600030018020b80802d8000197c008090200b60003001802024000bd80024468008090f00b60000600809020f20a9800008860200b0b0546
  | 6, 2, 0 => 0x30018020040b6118001b0060080908c0b600041018090200c02d8002c8ee0080902015600183018020240802d800018022180b0bc2c600097018020200b0b1800064020240802c2b600006008096080802d8000c0060083202c2f600181018020240802d80042406008090202a600006008280245002d800008091780802c54600030018022c40802d800040020240802c2b6
  | 6, 2, 1 => 0x60080802c2c4a18000c0030080802c2c600006008090200b62580001988008090200b6000060e402024080018000180261c090200b600030018022740100180031810008090200b6000300180802c2c0a58000c006009860200b600006008091c8080a98000c0020240802d8560006c018020244002d800164020240802c54600006128090300b1d98003b806008090202a6
  | 6, 2, 2 => 0x6164020240b0bd800018020240802c5160018d018020240802d8000198c008090200b6000060e402024500458000c0060080802d8b600091018090202a0a58000c0e30085d02c2f60009101802024f80a9800018020240802d8a6000ee018170240802d800104060240d0200b600006008091780b0bd80045806008090202a60008d018020240802d8000194b0240802cdd6
  | 6, 2, 3 => 0x60089d0cc0802d800018020242e0200b600091008740240802d806008091740802c647000300080b0bc2c1518001b00652c0802c2c60006c018022f80808980024403008090202a600006128090300b0ad80064406008090200b600000018330200b0a54000c0090780802c54600190018020240802d8000c0060098f0200b600030008096383c02d800234060080908c0b6
  | 6, 2, 4 => 0x600886034080a98000c0020240804c54600030018090780b0bd80023c060080802c2c600030658020240805580024419008090200b600030018026540802d8000c0060259402d93600030018580240807d800018cd008090202a600091040020240802d8004dc060080802c2c60006c008330200b1518004e803008090200b600006008330203c02d800648060080802c2c6
  | 6, 2, 5 => 0x6008091140b04580000c020240802c2c6000de018020200b0b18000c0a4008090200b6000dc018020200b0b1800018020245f02c76600006008090200b4898000c0021d0090200060000665c020240802d800018030080802c2c600030008094d40b1518000183d024860200b6000064d8090200b0a58000c0020940902013600006008330200b131800244060080802c2c6
  | 6, 2, 6 => 0xd9018020240802d8002c8020248602015600091018021180802d80066c06008090200b6000060e40202c2f0b1800018020245f02c2b6000060e4090780802d8000c0060089d6680b600039024080f00b0a580024406128090300b60003001802024130bd8000c199008090200b60006800c020240802d800018022180802d9860000000c02024080a94000c0190240d0200b6
  | 6, 2, 7 => 0x6680020240802d80000c020240802c76600091008090200b1358000c0b200809020136018020240c02c2b045c0001802024bc0200b6000dc018021180802d8000c006008090219f60019e018020240802d80000c02024080040b60000600809218080a980001802674090200b60019c018020240802d80000c020240802c116000300f4090200b15180038cfc0085d0200b6
  | 6, 2, 8 => 0x300180211808001800008700240802c7660000605c092180802d80025c060240802c29600006008720340802d80069c06008090202a600030019a60240802d80001802694090202a600091018020240814580069006008090202a600030018b40240802d8000c062008090f00b6001a3018020240802d8000c006008096880b600006008090202a3f58000c006684090200b6
  | 6, 2, 9 => 0x1160180802c2c0a58000c07018c090200b6000020240802cf91518000c00637c0d0202a600030008090202a151800018090200b0a5286000910185c0240802d80000c020240802c2b600006164020200b0b18000080902c2f150766001aa0e402024080a98000c006008096a4116000300183d0240b0bd8000c0060083302c2f600006008090a82f6a1800018092180b0bc296
  | 6, 2, 10 => 0x600809021ae02d800018023580902c2f600006008090200b0ed8000080902c2b0bc5460011f018020200b0b1800018020240802dad600109018020240802d8000c0060080902dac600006008090202a32980024406008600200b6000670e4250240802d800244060080917c0b6000306ac020240802d800008700240802c2b60008f018021800802d800244060081c0200b6
  | 6, 2, 11 => 0x3008a60240802d800018020240802db16000300080909c0b045800018020a0090202a6000060080902c2f3e5800018020240802db0600030018020242a0bd80001802024720200b600062018020243c02d800000060080902051500030019af0240802d8000c0060780802c2c6000060e43d0240802d8000c00902c2f0a45460003005c090200b151800018020cc0802cdd6
  | 6, 2, 12 => 0x30018020240b6d580019c4e008090200b600006008091140b0bd8000c0021740802db4600030018170240b0bd800018020243302c2f600091018090200b0a580038c02174e80200b6001b30183d0240802d8000c019008a30200b600030094090200b04d8000180202408000766001b2018020240802d8002440618c090200b600006008a90240802d8004dc060240802c296
  | 6, 2, 13 => 0x30018020200b6e980001802024080ac00600000018020242d02d4000c0060080802c4c600030008096e40802d8002c806008330200b6000b20e402024080558000c0066e00d0200b600006008090202a361800378060240802c296000066dc090200b0a5800370060240802c296000060089d3580102d8000c0060340802db6600006008180200b0ad80034806008090202a6
  | 6, 2, 14 => 0x1bf018020240802d800018020240802dbe6000bd00c020240802d8000187f0080802c2c600006008090200b6f580038c021740802c76600006050020240802d800018025180802cdd6000060e4170240802d800018022180d0200b6000020248609c0802d800018020240802dbc600006008862c40802d8000c0740f4090200b6001bb018020240802d80001802404860200b6
  | 6, 2, 15 => 0x91158020240802d80041806008090202a6000300181e0700802d8000c0020240802dc36000fc01802024080a980000870708090200b6000020200b0b0541d980000003008090200b5000c7018021c80802d800244020240802cd16001c1018020240802d8001bc061ac090201f6000300183d0200b0b18000c0061ac09021c0610406008090200b045c00008090200b204546
  | 6, 3, 0 => 0x1c6018020240802d800018020240802dc560003006402024080a98000080802c2b0b0546000060080b0bc2c1d98001b406008090200b60003004002024080a9800018020240802c4c600091018021f80802d800018020240b2042f6000020240802da8151800018090780802c7660003000874024080a98000c0022c40802c54600030018027100b0bd80038c021740802c2b6
  | 6, 3, 1 => 0x61ac020cc0802d8000c01905c090200b6000060241e0200b0ad800018020a00d0200b6000060080902c2f6a1800484060080902064600134018020cc0802d800018020240802dc96000300080909c0b0bd8000c006008b102c2f600006009c8024080a980024406008320200b60009101802024500458000c00600809070116000300180271c0802d8000c0b2008080542c6
  | 6, 3, 2 => 0x18090340802c2b07dc00065cd008090200b600030008090200b1518000c006128090302a600000158020240802d400018020240802c076000020240802d531518000c00605c0802c2c60014c018020240802d8000180202c2b0bc2c60c0021740d0203c02dc000c1cc0240802dcb60000337c020240802d800640020240802c5460014f018020240802d80001802728090200b6
  | 6, 3, 3 => 0x41018250240802d8000c00618c0802c226000060080902d530bd800018020cc0802c11600030019d10240802d8000c16a0080802c2c6000000c0250240804d400019d0008090200b600006008090200b329800104060082e0200b600006008090202b73d8001b0060089d0040b600006738020240802d8001b0060cc0802c296000060e4020b80802d8000c00637c0d0200b6
  | 6, 3, 4 => 0x2024860202a151800018020240b0bdd86000d9008090200b1518000183d0240802c2b6000061fc090200b0a5800018020240802dd7600030018090200b7598000c0060080908c226000060f4090200b1d9800018020a0090200b600030754020240802d80001802024e80202a600030018020240b0bd800244062c0090200b600030019d40240874d80074806008090202a6
  | 6, 3, 5 => 0x60240b0bc291d9800018170240802c76600030018df0200b7758000c00605c0917c0b6001b3018020240802d8000c006009dc02c2f600030040022c40802d8000c006008be0882f6000300186b0244007d8000c0060080876dda600006008090202a1d98002440600809020136000b200809020151d98000c0060080917c2a600030018020240b76580023c0600809020136
  | 6, 3, 6 => 0xee008090200b1518000c010008090200b60003000870024080a98000180902c2b0bc29600006778020240b0bd800018170240802c2b600030008740240802d8000c002024e60201560000631802024080a980041806008090200b600091018020cc0802d800018091781e0200b600006008090202b0a98000c0060240d020136000020240802cf21518000c0060085d020006
  | 6, 3, 7 => 0xf101802024080a9800018022c40802c76600030018090300b7998000e402024080a854600039794020240802d8000c006128090300b600006790020240802d8000080909de30200b6000300085d0200b7898000c006658090201f600006008090200b785800008ab0240802c5460006c019e00240802d800018020240802ddf600006008330200b0bd8000c019008090200b6
  | 6, 3, 8 => 0x18020240802de86000d90180202408145800018020240802de7600030008080a82c1518001b0020240b0bc54600030018020245f02d8000c0e30085d0202a6000d90184a0240c02d8000c00605c320200b6000300185c0240802d800018022c40802c2b600030018026880b0b18000c00600809020516
  | 7, 0, 0 => 0x30018df0240802c2970000024406008090200b600030018027ac090200b70000637c020240802c2b70000023c06008090200b600030018027a8090200b700030018020240802c13700006008092180d0200b7001aa0c0020240802c5470003001802024080541f700030018020240802dcf70006c0c0060080902c2f7000004dc06008090200b600030008091400802c54700006008092180802c157001e90c0060080902c2f7
  | 7, 0, 1 => 0x60e4020240802c2970006c018020240802c54700030018020245002c2f70006c0184e008090200b700006008090200b07c7670000037806008090200b600030008090200c02c547000000e4020240802c5460000037006008090200b60003038c020240802c54700030018020200102c2270003001802024082200b70000001803008090200b600030019d4008090200b700030018020240b0bda87000307b006008090200b7
  | 7, 0, 2 => 0x3001802024087c40b700030018020240802cca70003001802020f802c2c700030018027c0090200b70006c018020240802cdd70006c018020240802c2a70006c01839008090200b700030008090200b054547000000c006008090200060013a0c006008090202a7001ef0c006008090200b7001aa0c0060080902c2f700030018020240802dee70006c01802094090200b7000307b406008090200b70000600809174e80200b7
  | 7, 0, 3 => 0x3001802024080a82c7000060e402024500200b700030018020a0090200b7000300186b008090202a7000000c006008320200b600030018090200b07c29700006008090200b0ac1f7000003c406008090200b60003019c060080802c2c7000000c0060080914011600030018020240c02c2f700000018390080902c2f60003038c060080902c2f700030018090200b0a593700000018020240802cec600030008090340802c547
  | 7, 0, 4 => 0x18020245e0200b6000300184e008090200b70006c2c806008090200b700030018020240802df57000307d006008090200b7000300180252c0902c2f700006008091740802c767000307cc020240802c54700030018020240d02c2f700030018027c8090200b700006008be0240802c76700030018020240802c9a7000301a006008090202a7001aa01839008090200b700091018df008090200b700030018020240b0542f7
  | 7, 0, 5 => 0x3001802024080442a70000001859008090200b600030018020240808c0b700006008090200b088767000302c8020240802c15700030018020240802cd870000043c06008090200b60003001802025f70200b7000060e402024080300b70003001802094090200b7000000c0e30085d0200b6000e301839008090200b700030018020240802df6700030018025c8090200b7000d20c006008090200b700030018020240802c547
  | 7, 0, 6 => 0x30018020200b0b029700006008091740802c2b70003001802024080a876700006008be0240802c2b7000060e4020240802c157001fa24406008090200b7000000c0020200b0b0546001f901802024860200b700030018020240876c0b700030018020240802df8700030018be18c090200b70003001802024080042a700030018df0240d0200b70003001802024081000b700030018020240802cdd700030018020240802c2a7
  | 7, 0, 7 => 0xe33f006008090200b7000307f806008090200b7000000c0060080b0bc2c600030018020240802c8e700030008be1c0090200b700030018020240802dfd7000000c0060241e0200b600006008090200b0ac22700030018090200c02c1f70006c0c0060080802c2c700030008097f00802c54700091018020240802c1f7000060e4020240d0200b7000307ec06008090200b700030018091740802c29700030018be0240802c297
  | 7, 0, 8 => 0x67018020240802c76700006008091140802c2b700006009ff0240802c2b70003019c06008600200b70006c4e806008090200b70000612802024860200b7001aa0c0060080802c2c7001060c006008090200b7000300190b008090200b70010601802024080300b700030018021400802c2c7000001b006008330200b60015a0c006008090200b700030018090340802c1f7000302c806008090200b70003001802024080ac2a7
  | 7, 0, 9 => 0x6c01802024088080b7000300186b008b10200b700030018020200b0542c700091018020240802c2270006c018020240802c2c70006c0186b008090200b70003001802025a90200b700030018020240802d1c70003001919008090200b70003001a01008090200b7001341b006008090200b700000018390080802c2c60003001802024080a925700091018020245d0200b70003001802274090040b700030018020240802e007
  | 7, 0, 10 => 0x8090200b150766000c70c0060080902c2f7000000c0060f4090200b600030018020240802e047000000c006008330200b6000000187f008090200b6000910c006008090202a7000300180252c0802c2c700030128020240802c54700030018020340802c2c7002030c006008090200b7000000c067094090200b60003019c060240802c29700030018020240802c657000001b006008090202a600067018020240802c2b7
  | 7, 0, 11 => 0x1340c006008090200b700030018020240802db470006c018020240802c767000300184a0080902c2f70003006406008090200b70003001802024080a82f70003001810008090200b70010901802094090200b70006c01802024080040b700030018020240881c0b700006008090200b0a47670013a0c006008090200b70003001a06008090200b700030018021d0090200b7000060089d024860200b700030018020240802e057
  | 7, 0, 12 => 0x9119c06008090200b700000018020240802cf9600006008091400802c767000000c006008090202a60003001802024088080b70006723c06008090200b7000000c0b20080902015600006008090200b0ac297000c701839008090200b700030018021401c0200b7000f10c006008090202a700000008090200b0ac54600000018020240b0bc766000300186b008090200b70009101802024083e00b7002080c006008090200b7
  | 7, 0, 13 => 0xb23b806008090200b7000e3018020240802c76700030018020240802c1170003001802824090200b7000000c0060240b0bc296000000c00605c090200b600000018020240b0ac2f6000300e402024080f00b700030018020200b0b15c700000018020240802c6460003059806008090202a7001aa018020240802c7670006c0c0060240802c297000300186b008091000b70006c018020240802c2b7000301a006008090200b7
  | 7, 0, 14 => 0x300180282c090200b700006008090340802c76700000244020240802c5460003001802024085440b7001aa018020240802c2b700030018096500802c2970003082806008090200b700006009f0024860200b700030018020243c02c2f70003001802025050200b700030018091400802c29700006008091400802c2b70003019c060240d0200b70003036c060080802c2c700030008092180802c54700006008090200c02c767
  | 7, 0, 15 => 0x3001a0f008090200b7000060e402274090200b70003001802024080aa0e70006c24406008090200b700000378020240802c54600030018020240802e0d7000d201802024080f00b70003001802830090200b700000018390240802c296000300180250c090200b70000600828024860200b700006008090200c02c2b700030018020248602c2f7000970c006008090200b700091018020240802c297000e3018020240802c2b7
  | 7, 1, 0 => 0x18020240802c816001aa24406008090200b70006201839008090200b70c00600809034080f00b800030008090200b15164700006008092180802c2a70000600825024860200b7000300194b0240802c2970003001996008090200b700006008092180802c547001160c0060080802c2c700006008090340802c2b700000244060080902c2f600030018021740802c22700030019010240802c29700030018090200b054297
  | 7, 1, 1 => 0x91018020240802c1570c006008090200102c1f800030008250240802c5470003001803008090200b70c006008090200b07c1180003001a14008090200b7000910c006008090200b7000000c006008b10200b60009101802024080300b70003001a13008090200b70009138c06008090200b700030018020240802e12700030018020240802e11700030018020240802db670003001a10008090200b700006008090200b0bda87
  | 7, 1, 2 => 0x30018022740802c2c700030018020240802c2f70006f018020240802c1f70003019c060080902013700116018020240802c2c70003001809034080300b7000910180252c090200b700030018021c0090200b700091018020240d0200b7000000c0060200b0b0296002150c006008090200b7000b201802024860200b7000de0c006008090200b700030008090200b0a8547000300e4020240802c547000dc0c006008090200b7
  | 7, 1, 3 => 0x30018090200b0a50070003001802024080882a7000301a002024080f00b700030018020240b0bdf87000f10c006008090200b700030018020240b0a82f700030018390080902c2f700006008091405e0200b700030018020240802c3a700030018090216002c29700030018020940902c2f700030018020245d0202a700030018022f8090202a70003019c020245d0200b700030018020240b0bc54700030018020240802cda7
  | 7, 1, 4 => 0x13a01802024860200b70003001859008090200b700000018020240802d22600006128020240802c76700000244060080802c2c6000060e402094090200b7000060e4020240802c547000d924406008090200b70003059806008090200b700030730060240802c2970003001802274080040b7000302c8020240802c5470000001802025230200b60003001802858090200b7000000c006008090200b60006c018df008090200b7
  | 7, 1, 5 => 0x30008090200b1520570006801802024860200b7000b201839008090200b70000001802024860202a600030018020240802e0e70000036406008090200b6000300186b008090201f700030008090200b1520470003001a18008090200b70003019c06008090202a70003001a17008090200b700030018020240b0be00700006128020240802c2b70003001802024083e02a70006c018020240802c1f700030018020240102c117
  | 7, 1, 6 => 0x3001802021db02c2c700030018021740d0200b70013a0c0060080902c2f700000018020240802cf2600030018020940802c2c700006008090200b0888170006c018022f8090200b700030018020200b0b054700006008092180802c11700030018020240802de27000c724406008090200b7001fa0c006008090200b70003001802026190202a70003038c060085d0200b70006c0c006008330200b70013a0c0020240802c547
  | 7, 1, 7 => 0xc006008090a82f60000001802024720200b600030008090200b044547000300187f008090200b700030018020240b0bc2c7000003b806008090200b60000042406008090200b600030018020340802c2270003035406008090200b7000300184a024080300b7000300189d0240802c2970003001a1a008090200b7000301a0020240802c5470003001802024080a9d37000910184a008090200b7000000c002024080a8546
  | 7, 1, 8 => 0x9101802274090200b700030018022f80908c0b700030018020245b0200b700030018020240102c2f7000060e46b008090200b700030018020240802c6970003001a1b008090200b7001aa0c006008090202a700000244060240802c29600006008090200b1d8ca70000024406008093e00b600030018020245d0200b7000302c8060080802c2c70006c01802024330200b700030008090200b1507670006c018020240802c647
  | 7, 1, 9 => 0x60e4020240802c11700030018020240d0202a700006008090200b15076700000018022180d0200b6000300186b0240802c1f700030018020240817c0b700030018020240802d8470003001802024088700b70006801839008090200b70003001802024080302a70003019c06008092200b70003038c06008090202a700030008090200b0ac54700030018020240b0bc76700030018020240802c2270009101802024080f00b7
  | 7, 1, 10 => 0x6008090200b0ac2a70003019c06008090200b700030018020240802e1d7000302c8060080902015700006008250240802c2b70006c018020240802c29700006008090200b0ac54700030018020240802d98700030018020240802c777001211b006008090200b70000000003008090200b50c006008090200b05411800006008090200b0a876700006008090200b1d8d8700006008250240802c76700030018020240b0ac2f7
  | 7, 1, 11 => 0x18020240802cca6000000c00637c0d0200b6000302c8060240802c297000000c0020240802c54600030018020200b0442c70003088406008090200b7000006a839008090200b60006c01802024500200b700000018020240b0bda8600030018020240802e207000301a0060080802c2c70003001a1f008090200b700000018020240802cfd600030018020240802e1e70000001802024860200b60000637ccd008090200b7
  | 7, 1, 12 => 0x1802024080a87660013a018020240802c2b70003001802024080300b70003038c06008090200b7000300184a008090202a7000f1018020240802c2a7001aa0c006008090200b70013a018020240802c767000060e4020240802c2f700030018021180802c1170003088806008090200b700000018020a0090200b600030018020240802d5b7000000c0060080902c2f60003001802274be0200b70009101839008090200b7
  | 7, 1, 13 => 0xc010008090200b600030018020240b07c2f7000000c0021d0090200b600030018020200b0b0da70000041806008090200b60003019c02024080f00b700030018020200b0bc2c7000003f006008090200b600006008092185d0200b70000001802024080ac2a6000910c0060080802c2c700030018020240d0200b700030018df0080902c2f7002230c006008090200b70003001802024270200b700068018020240802c767
  | 7, 1, 14 => 0x300184a008090200b70c00600809174080300b8000004e806008090202b6000003c406008090202a60000001802024e80200b60003001802024ac0200b70003001802024088980b7000000c006128090300b600030018020240802e2570003001802025fc0200b700030008091740802c5470003001802024860202a7000d90c006008090200b700006008090200b1da0d70003001a24008090200b7000000c019008090200b6
  | 7, 1, 15 => 0xd90184a008090200b700000018020240802c2b600030018020240802ced700030018020240802e27700030018090200b0bc29700000018020240802c76600030018020240802de67000000c0060080917c0b600030018024ac090200b7
  | 8, 0, 0 => 0x30018020240802d830018020240802c2f724430018020240802dc30018020240802c2b70c006008090200b1d9c30018020240802c1170c068018020240802dc000c006008090202a60c0061ac020240802dd3a0c006008090200b70c0b2018020240802dc30018020240802c2a70c0060e4020240802dc3001802094090200b70c006008090200b151c0024406008090200b6
  | 8, 0, 1 => 0x6008090200b0ad800018020240802c7660c006128020240802dc30018020240d0200b70c006008090200c02dc3038c06008090200b76a830018020240802dc000c0060080902c2f600030008090200b15180001802024860200b60c067018020240802dc3001802024083e00b70c006008090200b089c30018020245d0200b7
  | 9, 0, 0 => 0xc006008090200b6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 74
  | 9 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc30000000000000000000000000000000000000000000000000000000000000fff000fff8000000000000000000000000000000000000000000000000000000030c30000600000000000000000000000000000000000000000000000000000000003f00001b0000000000000000000000000000000000000000000000000000fff0003310000000000000000000000000000000000000000000000000000000fc0fc0fc07e00000000000000000000000000000000000000000000000000000030c30030618000000000000000000000000000000000000000000000000000000003f00e01f
  | 0, 1 => 0xc30c00c00600000000000000000000000000000000000000000000000000000f3c0003310000000000000000000000000000000000000000000000000000000c00e00c007000000000000000000000000000000000000000000000000000000300d0030068000000000000000000000000000000000000000000000000000000c30ff0ce87f0000000000000000000000000000000000000000000000000000fc00c03c00600000000000000000000000000000000000000000000000000000c38e3cc3e71c0000000000000000000000000000000000000000000000000000334d3333169b
  | 0, 2 => 0xfc00c0fc00600000000000000000000000000000000000000000000000000000c38e3cc0000000000000000000000000000000000000000000000000000000000c30000ce8000000000000000000000000000000000000000000000000000000fc30fffc000000000000000000000000000000000000000000000000000000000c30c00ce8600000000000000000000000000000000000000000000000000000030c3c030618000000000000000000000000000000000000000000000000000000003300001b0000000000000000000000000000000000000000000000000000fc3000fce800
  | 0, 3 => 0xc00c00c006000000000000000000000000000000000000000000000000000003c0dc03c06e0000000000000000000000000000000000000000000000000000000003f00001b0000000000000000000000000000000000000000000000000000030c3c03e61c0000000000000000000000000000000000000000000000000000c00e00c007000000000000000000000000000000000000000000000000000000fc3000fc00000000000000000000000000000000000000000000000000000000fff0c0fff8600000000000000000000000000000000000000000000000000000c00e3cc00700
  | 0, 4 => 0x3f70003ff8000000000000000000000000000000000000000000000000000000fc30c0fc00000000000000000000000000000000000000000000000000000000fc0000fc000000000000000000000000000000000000000000000000000000000c30c00c00600000000000000000000000000000000000000000000000000000030c3303061b000000000000000000000000000000000000000000000000000000003c00e01c0000000000000000000000000000000000000000000000000000fc30c0fc00600000000000000000000000000000000000000000000000000000fc3000300000
  | 0, 5 => 0xccb2cccce9640000000000000000000000000000000000000000000000000000c38e00c007000000000000000000000000000000000000000000000000000000334d3f33169b00000000000000000000000000000000000000000000000000003c71c33c18e300000000000000000000000000000000000000000000000000000c30ff0000000000000000000000000000000000000000000000000000000000f3cf00f31780000000000000000000000000000000000000000000000000000003f03f03f81f0000000000000000000000000000000000000000000000000000f3cf3f33169b
  | 0, 6 => 0x3c03f03f81f0000000000000000000000000000000000000000000000000000f3c000f3100000000000000000000000000000000000000000000000000000003340003310000000000000000000000000000000000000000000000000000000cfb000cce8000000000000000000000000000000000000000000000000000000c38e3cc007000000000000000000000000000000000000000000000000000000c3803cc3e01c0000000000000000000000000000000000000000000000000000c38e30c307180000000000000000000000000000000000000000000000000000ffffff000000
  | 0, 7 => 0xc38e3c03061800000000000000000000000000000000000000000000000000003f70003310000000000000000000000000000000000000000000000000000000f00f00f00780000000000000000000000000000000000000000000000000000033400033100000000000000000000000000000000000000000000000000000000002cccce96400000000000000000000000000000000000000000000000000000c00f30c007b0000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000334000331000
  | 0, 8 => 0xfc3fc0fc07e00000000000000000000000000000000000000000000000000000c38e3fc3e71f00000000000000000000000000000000000000000000000000003f7dff33169b00000000000000000000000000000000000000000000000000003342cc3311640000000000000000000000000000000000000000000000000000cc3000cce80000000000000000000000000000000000000000000000000000000f3cf00f0e780000000000000000000000000000000000000000000000000000ffffc0fc07e00000000000000000000000000000000000000000000000000000300d3330069b
  | 0, 9 => 0xc00e00c007000000000000000000000000000000000000000000000000000000fff000fc00000000000000000000000000000000000000000000000000000000000fffccefff00000000000000000000000000000000000000000000000000003c71c33ff8ff0000000000000000000000000000000000000000000000000000fff0000300000000000000000000000000000000000000000000000000000000ff4ff3ff17fb0000000000000000000000000000000000000000000000000000000fff00efff0000000000000000000000000000000000000000000000000000c38e3cc00718
  | 0, 10 => 0xff8ffc3306980000000000000000000000000000000000000000000000000000fff000ff10000000000000000000000000000000000000000000000000000000cfbec3cf0f630000000000000000000000000000000000000000000000000000000fff0007ff0000000000000000000000000000000000000000000000000000cfbeffccef7f000000000000000000000000000000000000000000000000000000003c00000000000000000000000000000000000000000000000000000000000c30ff0c007b00000000000000000000000000000000000000000000000000003f7dff3ffeff
  | 0, 11 => 0x33403333101b00000000000000000000000000000000000000000000000000003f7dff0000000000000000000000000000000000000000000000000000000000c38000c3e0000000000000000000000000000000000000000000000000000000fc0fc0f007800000000000000000000000000000000000000000000000000000334d3f33f69f0000000000000000000000000000000000000000000000000000fff03300001b0000000000000000000000000000000000000000000000000000fc3ffffc07e00000000000000000000000000000000000000000000000000000fc3fc0fcefe0
  | 0, 12 => 0xffffc0ffffe0000000000000000000000000000000000000000000000000000003ff3f03ff9f0000000000000000000000000000000000000000000000000000ffffccffffe400000000000000000000000000000000000000000000000000000c30ff0c00600000000000000000000000000000000000000000000000000000cc0ec0cc07600000000000000000000000000000000000000000000000000000fffd3333169b0000000000000000000000000000000000000000000000000000fc3ffffc07fb0000000000000000000000000000000000000000000000000000c38e00c3e700
  | 0, 13 => 0xffffff0c006000000000000000000000000000000000000000000000000000000c3fffccefff0000000000000000000000000000000000000000000000000000ffffc0ff17e00000000000000000000000000000000000000000000000000000fffffffc07e00000000000000000000000000000000000000000000000000000fc3ffffcefff0000000000000000000000000000000000000000000000000000c00e3cc00718000000000000000000000000000000000000000000000000000003ffff03ffff0000000000000000000000000000000000000000000000000000fffd33fffe9b
  | 0, 14 => 0xf3cffff317ff0000000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000c08e0cc007000000000000000000000000000000000000000000000000000000f3c000f3f000000000000000000000000000000000000000000000000000000030bd0c30ee840000000000000000000000000000000000000000000000000000c38e3c03061800000000000000000000000000000000000000000000000000000c30ff00e01f0000000000000000000000000000000000000000000000000000cfb000cfe800
  | 0, 15 => 0xff8ffcfc07e00000000000000000000000000000000000000000000000000000c38e3cc307180000000000000000000000000000000000000000000000000000f3cd3333169b0000000000000000000000000000000000000000000000000000c30e3cc3071800000000000000000000000000000000000000000000000000003f7dff3c06e000000000000000000000000000000000000000000000000000003c7e3c3c1f1c00000000000000000000000000000000000000000000000000000c00ff0c007b0000000000000000000000000000000000000000000000000000fffd00300680
  | 1, 0 => 0xfc30000000000000000000000000000000000000000000000000000000000000c38e3c0000000000000000000000000000000000000000000000000000000000ffffc0ff1fe00000000000000000000000000000000000000000000000000000cfb0000300000000000000000000000000000000000000000000000000000000c38e3c3c18e30000000000000000000000000000000000000000000000000000fc0fc0300680000000000000000000000000000000000000000000000000000000003c00000000000000000000000000000000000000000000000000000000003ff1c33ff8ff
  | 1, 1 => 0xffffc00000000000000000000000000000000000000000000000000000000000ccbfffccefff0000000000000000000000000000000000000000000000000000ffffff03061b0000000000000000000000000000000000000000000000000000ccbd33ccee9b0000000000000000000000000000000000000000000000000000fcbfc0fc07e00000000000000000000000000000000000000000000000000000334d3330069b000000000000000000000000000000000000000000000000000033f0003310000000000000000000000000000000000000000000000000000000334d00331680
  | 1, 2 => 0xffffff0306180000000000000000000000000000000000000000000000000000ff8ffcff07f800000000000000000000000000000000000000000000000000003c00c03c0060000000000000000000000000000000000000000000000000000030413c30f09c0000000000000000000000000000000000000000000000000000ff70003310000000000000000000000000000000000000000000000000000000c38e3c0006000000000000000000000000000000000000000000000000000000ffffff33169b0000000000000000000000000000000000000000000000000000fff0c0331000
  | 1, 3 => 0xfff0003f18000000000000000000000000000000000000000000000000000000fff000f310000000000000000000000000000000000000000000000000000000f3cf3ff3f79f00000000000000000000000000000000000000000000000000000f3cff03061800000000000000000000000000000000000000000000000000000c30ff0c006000000000000000000000000000000000000000000000000000000c30ff00001b0000000000000000000000000000000000000000000000000000c38e3f0000000000000000000000000000000000000000000000000000000000c38e00c30700
  | 1, 4 => 0xc38e3fc0071b0000000000000000000000000000000000000000000000000000fc00003000000000000000000000000000000000000000000000000000000000fff0003000000000000000000000000000000000000000000000000000000000fff000fce8000000000000000000000000000000000000000000000000000000c38000c3e0000000000000000000000000000000000000000000000000000000fc3fc0fc07e000000000000000000000000000000000000000000000000000000c00fc0c00600000000000000000000000000000000000000000000000000000fcf3c3fc19e3
  | 1, 5 => 0xfff000f310000000000000000000000000000000000000000000000000000000334d3300001b0000000000000000000000000000000000000000000000000000030c3c0306180000000000000000000000000000000000000000000000000000c00000c000000000000000000000000000000000000000000000000000000000cfbeff0000000000000000000000000000000000000000000000000000000000c38e3cc007000000000000000000000000000000000000000000000000000000cfbeff03061b0000000000000000000000000000000000000000000000000000f3cf00f3ff84
  | 1, 6 => 0xcf42f3cf117b0000000000000000000000000000000000000000000000000000fc30c0fce86000000000000000000000000000000000000000000000000000000c30fff317800000000000000000000000000000000000000000000000000000cc00c0cc00600000000000000000000000000000000000000000000000000000fc0ffcfc07e00000000000000000000000000000000000000000000000000000fff0fffff87f0000000000000000000000000000000000000000000000000000c00e3cc0e71c0000000000000000000000000000000000000000000000000000fc0fc03c06e0
  | 1, 7 => 0xc38e3c03e61c0000000000000000000000000000000000000000000000000000cfbeffcfef7f0000000000000000000000000000000000000000000000000000fffe3cf3f71c0000000000000000000000000000000000000000000000000000c3800003000000000000000000000000000000000000000000000000000000000c30c0000000000000000000000000000000000000000000000000000000000003ffc003ffe00000000000000000000000000000000000000000000000000000c38e3cc0071c0000000000000000000000000000000000000000000000000000c381c3c3e0e3
  | 1, 8 => 0xffffffc3e71c0000000000000000000000000000000000000000000000000000fc3fff0000000000000000000000000000000000000000000000000000000000334d3f33169b0000000000000000000000000000000000000000000000000000000c3c00e61c0000000000000000000000000000000000000000000000000000ffc0003310000000000000000000000000000000000000000000000000000000fc0fc003f81f0000000000000000000000000000000000000000000000000000f03f3ff0ef9f0000000000000000000000000000000000000000000000000000c08233c0011b
  | 1, 9 => 0xfffff3ff17fb0000000000000000000000000000000000000000000000000000ffffff00071c0000000000000000000000000000000000000000000000000000ff8ffc0000000000000000000000000000000000000000000000000000000000fff03f0000000000000000000000000000000000000000000000000000000000c38e3cc3070000000000000000000000000000000000000000000000000000000000000ce87f0000000000000000000000000000000000000000000000000000fffff3fc07e0000000000000000000000000000000000000000000000000000000003f000000
  | 1, 10 => 0xffffffffe7fc0000000000000000000000000000000000000000000000000000f3cf3f0000000000000000000000000000000000000000000000000000000000fffd00fffe8000000000000000000000000000000000000000000000000000000c00ff0ce07f00000000000000000000000000000000000000000000000000003c7000fff8000000000000000000000000000000000000000000000000000000ffffff3310000000000000000000000000000000000000000000000000000000000fff00069b0000000000000000000000000000000000000000000000000000334d3333169b
  | 1, 11 => 0xff8ffcffe7fc0000000000000000000000000000000000000000000000000000ffffff0007ff000000000000000000000000000000000000000000000000000000000003f81f0000000000000000000000000000000000000000000000000000ffffff00001b0000000000000000000000000000000000000000000000000000fff1c3fff8e300000000000000000000000000000000000000000000000000003c70003c18000000000000000000000000000000000000000000000000000000ffffffff17fb0000000000000000000000000000000000000000000000000000000000fff800
  | 1, 12 => 0xf3cf3ff3179f00000000000000000000000000000000000000000000000000003f70ff3ff87f0000000000000000000000000000000000000000000000000000ffffff3c1fff0000000000000000000000000000000000000000000000000000fffe3cfc07000000000000000000000000000000000000000000000000000000fffe3cffff1c0000000000000000000000000000000000000000000000000000ffffffff17e00000000000000000000000000000000000000000000000000000334d3333169b000000000000000000000000000000000000000000000000000003f03f03f81f
  | 1, 13 => 0xfff2c0fff9600000000000000000000000000000000000000000000000000000fff0ff0000000000000000000000000000000000000000000000000000000000cff2ffcff97f0000000000000000000000000000000000000000000000000000000000c3e71c0000000000000000000000000000000000000000000000000000ffffff3316800000000000000000000000000000000000000000000000000000ffc000fff00000000000000000000000000000000000000000000000000000003f7dff3f16fb0000000000000000000000000000000000000000000000000000c38000000000
  | 1, 14 => 0xffffff33169b00000000000000000000000000000000000000000000000000000c0fff0c07ff00000000000000000000000000000000000000000000000000000c30ff00007f0000000000000000000000000000000000000000000000000000fc0fc0fcefe40000000000000000000000000000000000000000000000000000c38e3cc3e71c0000000000000000000000000000000000000000000000000000f3cf00ffffff0000000000000000000000000000000000000000000000000000fffffff317800000000000000000000000000000000000000000000000000000fff0000c0000
  | 1, 15 => 0xe01c0000000000000000000000000000000000000000000000000000ffffffff07f800000000000000000000000000000000000000000000000000003c71c3ffffff0000000000000000000000000000000000000000000000000000fffe3c000000000000000000000000000000000000000000000000000000000033f13f33f89f0000000000000000000000000000000000000000000000000000fffffffc0680000000000000000000000000000000000000000000000000000003f03f0000000000000000000000000000000000000000000000000000000000334d33000000
  | 2, 0 => 0xc38c300306180000000000000000000000000000000000000000000000000000ffffff30068000000000000000000000000000000000000000000000000000003f7df33f1efb000000000000000000000000000000000000000000000000000030410330108300000000000000000000000000000000000000000000000000000c3fff0c0fff0000000000000000000000000000000000000000000000000000c0820c0000000000000000000000000000000000000000000000000000000000c3fe3fc3ff1f000000000000000000000000000000000000000000000000000003803c03e01c
  | 2, 1 => 0xffffffc007000000000000000000000000000000000000000000000000000000c38e3cc3e7000000000000000000000000000000000000000000000000000000fffffff317ff0000000000000000000000000000000000000000000000000000fffffffc07ff0000000000000000000000000000000000000000000000000000ff4fc0ff17e0000000000000000000000000000000000000000000000000000033fd3f33169b0000000000000000000000000000000000000000000000000000fffffffc00000000000000000000000000000000000000000000000000000000c38e3c00071c
  | 2, 2 => 0x334000fff8000000000000000000000000000000000000000000000000000000ffffff3c18e30000000000000000000000000000000000000000000000000000ffff00f3178000000000000000000000000000000000000000000000000000003f7d3333169b00000000000000000000000000000000000000000000000000000c3fff0007ff0000000000000000000000000000000000000000000000000000ff7fff33169b0000000000000000000000000000000000000000000000000000ffffffc307000000000000000000000000000000000000000000000000000000000f00000780
  | 2, 3 => 0xfffffffc1fe30000000000000000000000000000000000000000000000000000000000cce8000000000000000000000000000000000000000000000000000000000000cfef7f0000000000000000000000000000000000000000000000000000000d3300069b0000000000000000000000000000000000000000000000000000ffffffc000000000000000000000000000000000000000000000000000000000fc0dc0fc06e00000000000000000000000000000000000000000000000000000fc0ff3fc07fb0000000000000000000000000000000000000000000000000000c38e3cc0e71c
  | 2, 4 => 0xffffffc001000000000000000000000000000000000000000000000000000000334d3333101b0000000000000000000000000000000000000000000000000000f3cf000000000000000000000000000000000000000000000000000000000000fc0ec0fc07600000000000000000000000000000000000000000000000000000334d33ffffff0000000000000000000000000000000000000000000000000000000000cce9640000000000000000000000000000000000000000000000000000fffffffcefff0000000000000000000000000000000000000000000000000000ffffff000018
  | 2, 5 => 0xc38e3c0300000000000000000000000000000000000000000000000000000000030c3c0000000000000000000000000000000000000000000000000000000000fcf3cffcf9e70000000000000000000000000000000000000000000000000000ffffff00069b0000000000000000000000000000000000000000000000000000fc0fc00c00600000000000000000000000000000000000000000000000000000304fff3017ff0000000000000000000000000000000000000000000000000000334d3f33169f0000000000000000000000000000000000000000000000000000000fffffffff
  | 2, 6 => 0xfffd330000000000000000000000000000000000000000000000000000000000fc0fc0ffffff0000000000000000000000000000000000000000000000000000334f3f33179f0000000000000000000000000000000000000000000000000000ffffffffffe00000000000000000000000000000000000000000000000000000fff0ff3ff87f0000000000000000000000000000000000000000000000000000fff0c00c0060000000000000000000000000000000000000000000000000000000003f03f81f0000000000000000000000000000000000000000000000000000300d00300680
  | 2, 7 => 0xffbffffc07e000000000000000000000000000000000000000000000000000000ff0ff0000000000000000000000000000000000000000000000000000000000000fff0007ff0000000000000000000000000000000000000000000000000000ffffff3316180000000000000000000000000000000000000000000000000000f3f000f3f8000000000000000000000000000000000000000000000000000000ffffff0ce87f0000000000000000000000000000000000000000000000000000cff2cccff96400000000000000000000000000000000000000000000000000000000ff0ce87f
  | 2, 8 => 0xffffff0000000000000000000000000000000000000000000000000000000000c38e3cc3ff1f00000000000000000000000000000000000000000000000000000c0cc00c06600000000000000000000000000000000000000000000000000000cfbe3ccfef1c0000000000000000000000000000000000000000000000000000cfb0ffcfe87f0000000000000000000000000000000000000000000000000000fc3fff30069b0000000000000000000000000000000000000000000000000000fc0fc0c007000000000000000000000000000000000000000000000000000000c38fff0007ff
  | 2, 9 => 0xffffff03101b0000000000000000000000000000000000000000000000000000000000fcf9e700000000000000000000000000000000000000000000000000003c71ff0000000000000000000000000000000000000000000000000000000000ffffffcc07600000000000000000000000000000000000000000000000000000fc0fc000000000000000000000000000000000000000000000000000000000000c00fc0ce07c0000000000000000000000000000000000000000000000000000c38fff000000000000000000000000000000000000000000000000000000000000303f000000
  | 2, 10 => 0x33f00033f80000000000000000000000000000000000000000000000000000003c71ff3c18e30000000000000000000000000000000000000000000000000000ccb0000000000000000000000000000000000000000000000000000000000000fff1c33c18e300000000000000000000000000000000000000000000000000000c3000000000000000000000000000000000000000000000000000000000000000000003f8000000000000000000000000000000000000000000000000000000334d3333100000000000000000000000000000000000000000000000000000000c30ff0c0000
  | 2, 11 => 0x303f00e81f000000000000000000000000000000000000000000000000000003c0000310000000000000000000000000000000000000000000000000000000fc7fc3fc1fe300000000000000000000000000000000000000000000000000003c01c03c00e000000000000000000000000000000000000000000000000000003c7fff3c1fff0000000000000000000000000000000000000000000000000000ffffff03f81f00000000000000000000000000000000000000000000000000000c30ff0ce87f0000000000000000000000000000000000000000000000000000fff000cfe800
  | 2, 12 => 0xffffff30069b0000000000000000000000000000000000000000000000000000ffff00ffff800000000000000000000000000000000000000000000000000000f3c000f310000000000000000000000000000000000000000000000000000000000fff000000000000000000000000000000000000000000000000000000000003f03f03101b0000000000000000000000000000000000000000000000000000fff00003000000000000000000000000000000000000000000000000000000000c303f0ce81f00000000000000000000000000000000000000000000000000000ff0ff0ff87f
  | 2, 13 => 0xc3ce3cc3f71c00000000000000000000000000000000000000000000000000000c00c00ce87f0000000000000000000000000000000000000000000000000000ffffff3c00e00000000000000000000000000000000000000000000000000000f3ce3cf3f71c0000000000000000000000000000000000000000000000000000c3f000c3f8000000000000000000000000000000000000000000000000000000fff1c0fff8e00000000000000000000000000000000000000000000000000000334d3333169b0000000000000000000000000000000000000000000000000000000dff0006ff
  | 2, 14 => 0xf3cf00f3178000000000000000000000000000000000000000000000000000003c30003ce8000000000000000000000000000000000000000000000000000000ffffff0c007b00000000000000000000000000000000000000000000000000003f70ff3310000000000000000000000000000000000000000000000000000000fcbfccfc07e00000000000000000000000000000000000000000000000000000cf8efccfe77c0000000000000000000000000000000000000000000000000000c30e3cc3e71c0000000000000000000000000000000000000000000000000000000000cff97f
  | 2, 15 => 0xc0003cc0e01c0000000000000000000000000000000000000000000000000000f3cf00f3ff9f0000000000000000000000000000000000000000000000000000ffffff3f1efb0000000000000000000000000000000000000000000000000000ff7fffff17fb0000000000000000000000000000000000000000000000000000f3c0000000000000000000000000000000000000000000000000000000000000fffffffc07fb00000000000000000000000000000000000000000000000000000c30ff0000000000000000000000000000000000000000000000000000000000fc0fc0ffffe0
  | 3, 0 => 0xcf8efc0c00600000000000000000000000000000000000000000000000000000c38f3cc3e79c0000000000000000000000000000000000000000000000000000000eff00077f00000000000000000000000000000000000000000000000000000c30c00c08600000000000000000000000000000000000000000000000000000ffffffff100000000000000000000000000000000000000000000000000000003c3dff3006800000000000000000000000000000000000000000000000000000ffffff0c08600000000000000000000000000000000000000000000000000000ffffff00007f
  | 3, 1 => 0x3003c03e01c00000000000000000000000000000000000000000000000000003f7d333ffe9b0000000000000000000000000000000000000000000000000000fffd33fc06800000000000000000000000000000000000000000000000000000fff0003c180000000000000000000000000000000000000000000000000000003c71c03c18e000000000000000000000000000000000000000000000000000003c71c3fcf9e700000000000000000000000000000000000000000000000000000c30ff0000000000000000000000000000000000000000000000000000000000fc0fc0ffe7fc
  | 3, 2 => 0xff8e3cfc00000000000000000000000000000000000000000000000000000000fc30fffce87f0000000000000000000000000000000000000000000000000000c38e3cc3e71c000000000000000000000000000000000000000000000000000033fd3f33fe9f000000000000000000000000000000000000000000000000000003403303101b0000000000000000000000000000000000000000000000000000ffffff0c08630000000000000000000000000000000000000000000000000000fffffcfc07e00000000000000000000000000000000000000000000000000000ffffff0007e0
  | 3, 3 => 0xc30ff0ce8600000000000000000000000000000000000000000000000000000ffffff0001640000000000000000000000000000000000000000000000000000f38f3c3006800000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fff0ff33101b00000000000000000000000000000000000000000000000000000300000300000000000000000000000000000000000000000000000000000000fff0c0fff86000000000000000000000000000000000000000000000000000000000003c18e3
  | 3, 4 => 0xfffffff310000000000000000000000000000000000000000000000000000000fc0fc0fc00600000000000000000000000000000000000000000000000000000f3cf3cf317800000000000000000000000000000000000000000000000000000fffffff3179b0000000000000000000000000000000000000000000000000000fffff333169b00000000000000000000000000000000000000000000000000003341033310830000000000000000000000000000000000000000000000000000fc8fc0fc07e00000000000000000000000000000000000000000000000000000ff8fc0fc07e0
  | 3, 5 => 0xfc4fc0fc17e00000000000000000000000000000000000000000000000000000030c30c3e71c0000000000000000000000000000000000000000000000000000000000f3f79f0000000000000000000000000000000000000000000000000000cc32cccce9640000000000000000000000000000000000000000000000000000fff000fff8000000000000000000000000000000000000000000000000000000fffffffff80000000000000000000000000000000000000000000000000000003c3dff3ceeff0000000000000000000000000000000000000000000000000000ccb2cc000000
  | 3, 6 => 0xc3fe3f00000000000000000000000000000000000000000000000000000000000070030018030000000000000000000000000000000000000000000000000000ccb0cccce86400000000000000000000000000000000000000000000000000000001c30000e30000000000000000000000000000000000000000000000000000fffffff007800000000000000000000000000000000000000000000000000000ffffffff17e0000000000000000000000000000000000000000000000000000000003c0000180000000000000000000000000000000000000000000000000000f3c000fff800
  | 3, 7 => 0xffffc0331680000000000000000000000000000000000000000000000000000000000000e81f0000000000000000000000000000000000000000000000000000000000ffffe40000000000000000000000000000000000000000000000000000000000ffff1c0000000000000000000000000000000000000000000000000000ffffff0000e300000000000000000000000000000000000000000000000000003c71c03c18e0000000000000000000000000000000000000000000000000000033400033f0000000000000000000000000000000000000000000000000000000ff8fc0ffe7e0
  | 3, 8 => 0xc38c3cc3e61c0000000000000000000000000000000000000000000000000000ffffff30000000000000000000000000000000000000000000000000000000000c30ff0c08630000000000000000000000000000000000000000000000000000c08e0cc0e7040000000000000000000000000000000000000000000000000000c08fffc007ff0000000000000000000000000000000000000000000000000000cfb0000000000000000000000000000000000000000000000000000000000000ffffff0007800000000000000000000000000000000000000000000000000000f3ff3ff3ff9f
  | 3, 9 => 0xf317800000000000000000000000000000000000000000000000000000fc0fc0fcefff0000000000000000000000000000000000000000000000000000fff0c00000000000000000000000000000000000000000000000000000000000fff03ffff81f000000000000000000000000000000000000000000000000000003f00003f8000000000000000000000000000000000000000000000000000000f3ce3c33100000000000000000000000000000000000000000000000000000000000003ff8ff0000000000000000000000000000000000000000000000000000f3cf3c000000
  | 3, 10 => 0x3c00003f81f00000000000000000000000000000000000000000000000000000ff0ff0ff87f0000000000000000000000000000000000000000000000000000fff000fff8000000000000000000000000000000000000000000000000000000ffcfc0ff17e00000000000000000000000000000000000000000000000000000f00f00f007800000000000000000000000000000000000000000000000000000fffffff007800000000000000000000000000000000000000000000000000000fc0f00fc07800000000000000000000000000000000000000000000000000000fff000000000
  | 3, 11 => 0xc3e0000000000000000000000000000000000000000000000000000000fcbfcc00000000000000000000000000000000000000000000000000000000003ff1ff3ff8ff0000000000000000000000000000000000000000000000000000c3820cc3e10400000000000000000000000000000000000000000000000000003c71ff3cf8ff00000000000000000000000000000000000000000000000000000c30c30c08630000000000000000000000000000000000000000000000000000ccb2c0cce9600000000000000000000000000000000000000000000000000000ccb2cccc0160
  | 3, 12 => 0xe804000000000000000000000000000000000000000000000000000000b00c00e8040000000000000000000000000000000000000000000000000000ff4000ff10000000000000000000000000000000000000000000000000000000fff00030000000000000000000000000000000000000000000000000000000003f700000000000000000000000000000000000000000000000000000000000000c303c0ce81c0000000000000000000000000000000000000000000000000000000000fffe9b0000000000000000000000000000000000000000000000000000fc0fc0fc0000
  | 3, 13 => 0xffffffcfef7f00000000000000000000000000000000000000000000000000000c30ff0ce8000000000000000000000000000000000000000000000000000000fffe3cc3e71c0000000000000000000000000000000000000000000000000000fffe00ffff000000000000000000000000000000000000000000000000000000fc0e00fc07000000000000000000000000000000000000000000000000000000cc3effccef7f0000000000000000000000000000000000000000000000000000ffffffcce9640000000000000000000000000000000000000000000000000000000000fcefff
  | 3, 14 => 0xc30e30c3071800000000000000000000000000000000000000000000000000003041003010800000000000000000000000000000000000000000000000000000334d003316800000000000000000000000000000000000000000000000000000fff0fffff8000000000000000000000000000000000000000000000000000000fc0ffffc07ff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000334d330306180000000000000000000000000000000000000000000000000000cfbeff0ce87f
  | 3, 15 => 0xcfbeffc3e71c0000000000000000000000000000000000000000000000000000fffc30fffe180000000000000000000000000000000000000000000000000000cc02c0cc01600000000000000000000000000000000000000000000000000000334fff3317ff0000000000000000000000000000000000000000000000000000fffeffffff7f0000000000000000000000000000000000000000000000000000fffffffffe9b0000000000000000000000000000000000000000000000000000fffe3cfff8000000000000000000000000000000000000000000000000000000c0820cc0e104
  | 4, 0 => 0x330d303306980000000000000000000000000000000000000000000000000000fc3fff0ce87f00000000000000000000000000000000000000000000000000000000ff00007f0000000000000000000000000000000000000000000000000000000fc00007e00000000000000000000000000000000000000000000000000000ffffffc3e0000000000000000000000000000000000000000000000000000000334d333006800000000000000000000000000000000000000000000000000000ff4ff333169b00000000000000000000000000000000000000000000000000000c30cc0ce864
  | 4, 1 => 0xff7fffffffff0000000000000000000000000000000000000000000000000000c38e00c307000000000000000000000000000000000000000000000000000000000000fc07e00000000000000000000000000000000000000000000000000000f3cd33f3f69b0000000000000000000000000000000000000000000000000000c38fffc3e7ff0000000000000000000000000000000000000000000000000000fff03cfff81c0000000000000000000000000000000000000000000000000000cfbefccfef7c0000000000000000000000000000000000000000000000000000ffffff0ce800
  | 4, 2 => 0xfc0ffcfce7fc0000000000000000000000000000000000000000000000000000f3cf3fc3e71c0000000000000000000000000000000000000000000000000000ffffff3ffeff0000000000000000000000000000000000000000000000000000fcbfccfcefe40000000000000000000000000000000000000000000000000000ffbfffffefff000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000ccb000cce8000000000000000000000000000000000000000000000000000000fff000c3e000
  | 4, 3 => 0xffcffffff7ff0000000000000000000000000000000000000000000000000000c08200c0010000000000000000000000000000000000000000000000000000000c00000c00000000000000000000000000000000000000000000000000000000ccb2ffcce97f0000000000000000000000000000000000000000000000000000ff8000ffe0000000000000000000000000000000000000000000000000000000fff0000ce8000000000000000000000000000000000000000000000000000000f3cf33f3179b0000000000000000000000000000000000000000000000000000ff8ffcc3e71c
  | 4, 4 => 0xc0000060000000000000000000000000000000000000000000000000000000c30330ce81b0000000000000000000000000000000000000000000000000000ff4d33ff169b0000000000000000000000000000000000000000000000000000ffffffffff1c0000000000000000000000000000000000000000000000000000fffffcfffffc0000000000000000000000000000000000000000000000000000fff2ccfff9640000000000000000000000000000000000000000000000000000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5df02a15b8120000000000000000000000000000000000000000000000000000fff82afffc120000000000000000000000000000000000000000000000000000a30c30a2060800000000000000000000000000000000000000000000000000005df7ff5dfbff0000000000000000000000000000000000000000000000000000fff82ab7bc120000000000000000000000000000000000000000000000000000fe0fd5fe47ed0000000000000000000000000000000000000000000000000000a30c30a3261800000000000000000000000000000000000000000000000000005df7ff5dfbff
  | 0, 1 => 0x5df7ff5cc3ed0000000000000000000000000000000000000000000000000000fff82ab7bc120000000000000000000000000000000000000000000000000000ea0e94ea474c0000000000000000000000000000000000000000000000000000b60d51b606a900000000000000000000000000000000000000000000000000005df7ff5dfbff0000000000000000000000000000000000000000000000000000fe0fd5fe47ed0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000b75d73b73ebb
  | 0, 2 => 0xfe0fd5fe47ed0000000000000000000000000000000000000000000000000000ebaebceac74c00000000000000000000000000000000000000000000000000005df02a5df8120000000000000000000000000000000000000000000000000000fffffffec40000000000000000000000000000000000000000000000000000005df7ff5dfbff0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000155573153abb0000000000000000000000000000000000000000000000000000fff82afffc12
  | 0, 3 => 0x5c07d55c43ed0000000000000000000000000000000000000000000000000000fe0fd5fe47ed00000000000000000000000000000000000000000000000000005df7ff15babb0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000ebaebceac74c0000000000000000000000000000000000000000000000000000fff82afec4000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ebaebceac74c
  | 0, 4 => 0xfff82afffc120000000000000000000000000000000000000000000000000000fffffffec4000000000000000000000000000000000000000000000000000000fe0800fe440000000000000000000000000000000000000000000000000000005df7ff5dfbff0000000000000000000000000000000000000000000000000000b75d73b73ebb000000000000000000000000000000000000000000000000000049a6bc49e35c0000000000000000000000000000000000000000000000000000fffffffec7ed0000000000000000000000000000000000000000000000000000fff82ab7bc12
  | 0, 5 => 0x48a28c48c1440000000000000000000000000000000000000000000000000000ebaebceac74c0000000000000000000000000000000000000000000000000000ffffffb7bebb00000000000000000000000000000000000000000000000000001451431418a300000000000000000000000000000000000000000000000000005df7ff0080000000000000000000000000000000000000000000000000000000a20800a20400000000000000000000000000000000000000000000000000000001f02a01b8120000000000000000000000000000000000000000000000000000ffffffb7bebb
  | 0, 6 => 0x138120000000000000000000000000000000000000000000000000000fff82afffc120000000000000000000000000000000000000000000000000000fff82ab7bc120000000000000000000000000000000000000000000000000000fff82afffc120000000000000000000000000000000000000000000000000000ebaebceac74c0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000ffffff008000
  | 0, 7 => 0xebaebcebe75c0000000000000000000000000000000000000000000000000000fff82ab7bc120000000000000000000000000000000000000000000000000000fe0fd5fe47ed0000000000000000000000000000000000000000000000000000b75822b73c12000000000000000000000000000000000000000000000000000000028448414400000000000000000000000000000000000000000000000000005d57f75d7bff0000000000000000000000000000000000000000000000000000fff82a0080000000000000000000000000000000000000000000000000000000b75d73b73ebb
  | 0, 8 => 0xfffffffec7ed0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffb7bebb0000000000000000000000000000000000000000000000000000b75aa6b73d560000000000000000000000000000000000000000000000000000fff82afffc120000000000000000000000000000000000000000000000000000a30c30a326180000000000000000000000000000000000000000000000000000fffffffec7ed0000000000000000000000000000000000000000000000000000b75d73b73ebb
  | 0, 9 => 0xfe0fd5fe47ed0000000000000000000000000000000000000000000000000000fff82afec40000000000000000000000000000000000000000000000000000000007d54843ed00000000000000000000000000000000000000000000000000001451431538b30000000000000000000000000000000000000000000000000000fff82ab7bc120000000000000000000000000000000000000000000000000000ff5ff7ff7fff00000000000000000000000000000000000000000000000000000007d50003ed0000000000000000000000000000000000000000000000000000ebaebcebe75c
  | 0, 10 => 0xffaffdb7a6b90000000000000000000000000000000000000000000000000000fff82afffc120000000000000000000000000000000000000000000000000000b65943b61ca300000000000000000000000000000000000000000000000000000007d50003ed0000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000049a6bc48c34c00000000000000000000000000000000000000000000000000005df7ff5dfbff0000000000000000000000000000000000000000000000000000ffffffffffff
  | 0, 11 => 0xb75d73b73ebb0000000000000000000000000000000000000000000000000000ffffff0080000000000000000000000000000000000000000000000000000000eba828ebe4100000000000000000000000000000000000000000000000000000fe0fd5fe47ed0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffd7b15babb0000000000000000000000000000000000000000000000000000fffffffec7ed0000000000000000000000000000000000000000000000000000ffffffffffff
  | 0, 12 => 0xffffffffffff000000000000000000000000000000000000000000000000000001f02a01b8120000000000000000000000000000000000000000000000000000eaaa8ceac54400000000000000000000000000000000000000000000000000005df7ff5cc3ed0000000000000000000000000000000000000000000000000000fe0fd5fe47ed0000000000000000000000000000000000000000000000000000fffd7bb7bebb0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ebaebcebe75c
  | 0, 13 => 0xffffff5cc3ed00000000000000000000000000000000000000000000000000000007d54843ed0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffffec7ed0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ebaebcebe75c000000000000000000000000000000000000000000000000000001f7ff01bbff0000000000000000000000000000000000000000000000000000fffd7bfffebb
  | 0, 14 => 0xa20fd5a207ed0000000000000000000000000000000000000000000000000000000000ff7fff0000000000000000000000000000000000000000000000000000eaae9ceac74c0000000000000000000000000000000000000000000000000000fff82afffc120000000000000000000000000000000000000000000000000000b6ad59b686a90000000000000000000000000000000000000000000000000000ebaebca3a61800000000000000000000000000000000000000000000000000005df7ff5dfbff0000000000000000000000000000000000000000000000000000fff82afffc12
  | 0, 15 => 0xffaffdfec7ed0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000fffd7bb7bebb0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000fffffffec7ed0000000000000000000000000000000000000000000000000000145696141b4e00000000000000000000000000000000000000000000000000005df7ff5dfbff0000000000000000000000000000000000000000000000000000fffd7bb686a9
  | 1, 0 => 0xfff82a0080000000000000000000000000000000000000000000000000000000ebaebc0080000000000000000000000000000000000000000000000000000000a20800a204000000000000000000000000000000000000000000000000000000fff82ab7bc120000000000000000000000000000000000000000000000000000ebaebc1498a30000000000000000000000000000000000000000000000000000fe0fd5b606a9000000000000000000000000000000000000000000000000000049a6bc00800000000000000000000000000000000000000000000000000000001451431538b3
  | 1, 1 => 0xffffff008000000000000000000000000000000000000000000000000000000048a7dd48c3ed0000000000000000000000000000000000000000000000000000ffffffb7bebb000000000000000000000000000000000000000000000000000048a55948c2a90000000000000000000000000000000000000000000000000000feafddfec7ed0000000000000000000000000000000000000000000000000000b75d73b73ebb0000000000000000000000000000000000000000000000000000b7f82ab7bc120000000000000000000000000000000000000000000000000000b75d73b73ebb
  | 1, 2 => 0xffffffa3a6180000000000000000000000000000000000000000000000000000ffaffdffe7fd0000000000000000000000000000000000000000000000000000fe0fd5fe47ed000000000000000000000000000000000000000000000000000049a6bc49e35c0000000000000000000000000000000000000000000000000000fff82ab7bc120000000000000000000000000000000000000000000000000000ebaebceac74c0000000000000000000000000000000000000000000000000000ffffffb7bebb0000000000000000000000000000000000000000000000000000ffffffb7bebb
  | 1, 3 => 0xfff82ab7bc120000000000000000000000000000000000000000000000000000fff82afffc120000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffa3a61800000000000000000000000000000000000000000000000000005df7ff5dfbff00000000000000000000000000000000000000000000000000005df7ff15babb0000000000000000000000000000000000000000000000000000ffffff0080000000000000000000000000000000000000000000000000000000ebaebcebe75c
  | 1, 4 => 0xffffffffffff0000000000000000000000000000000000000000000000000000fe0800b604000000000000000000000000000000000000000000000000000000fff82ab7bc120000000000000000000000000000000000000000000000000000fff82afffc120000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000005da7fd5cc3ed00000000000000000000000000000000000000000000000000001451431418a3
  | 1, 5 => 0xfff82ab7bc120000000000000000000000000000000000000000000000000000b75d73153abb0000000000000000000000000000000000000000000000000000ebaebca3a6180000000000000000000000000000000000000000000000000000ea0800ea44000000000000000000000000000000000000000000000000000000ffffff0080000000000000000000000000000000000000000000000000000000ebaebceac74c0000000000000000000000000000000000000000000000000000ffffffb7bebb0000000000000000000000000000000000000000000000000000a20800a20400
  | 1, 6 => 0x4952a64979560000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000005df7ffa284000000000000000000000000000000000000000000000000000000fe0fd5fe47ed0000000000000000000000000000000000000000000000000000ffaffdfec7ed0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000fe0fd5fe47ed
  | 1, 7 => 0xebaebcebe75c0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffebeffff5e0000000000000000000000000000000000000000000000000000eba828a3a41000000000000000000000000000000000000000000000000000005df7ff008000000000000000000000000000000000000000000000000000000001f7ff01bbff0000000000000000000000000000000000000000000000000000ebaebceac74c0000000000000000000000000000000000000000000000000000eba969ebe4b1
  | 1, 8 => 0xffffffebe75c0000000000000000000000000000000000000000000000000000ffffff0080000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000fff82ab7bc120000000000000000000000000000000000000000000000000000fe0fd50138120000000000000000000000000000000000000000000000000000a3f82aa3bc120000000000000000000000000000000000000000000000000000155573153abb
  | 1, 9 => 0xffffffffffff0000000000000000000000000000000000000000000000000000ffffff00834c0000000000000000000000000000000000000000000000000000ffaffd0080000000000000000000000000000000000000000000000000000000fff82a0080000000000000000000000000000000000000000000000000000000ebaebca2840000000000000000000000000000000000000000000000000000000000005d7bff0000000000000000000000000000000000000000000000000000fffffffec7ed00000000000000000000000000000000000000000000000000005df7ff008000
  | 1, 10 => 0xffffffffe7fd0000000000000000000000000000000000000000000000000000ffffff0080000000000000000000000000000000000000000000000000000000fffd7bfffebb00000000000000000000000000000000000000000000000000005df7ff5dfbff0000000000000000000000000000000000000000000000000000145002ff7c120000000000000000000000000000000000000000000000000000ffffffb7bc1200000000000000000000000000000000000000000000000000000007d50002a90000000000000000000000000000000000000000000000000000b75d73b73ebb
  | 1, 11 => 0xffaffdffe7fd0000000000000000000000000000000000000000000000000000ffffff0083ed00000000000000000000000000000000000000000000000000000000000138120000000000000000000000000000000000000000000000000000ffffff15babb0000000000000000000000000000000000000000000000000000fff96bfffcb300000000000000000000000000000000000000000000000000001450021418020000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000000000ff7c12
  | 1, 12 => 0xa20800a204000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffff149bef0000000000000000000000000000000000000000000000000000fffebefec74c0000000000000000000000000000000000000000000000000000fffebeffff5e0000000000000000000000000000000000000000000000000000fffffffec7ed0000000000000000000000000000000000000000000000000000b75d73b73ebb000000000000000000000000000000000000000000000000000001f02a01b812
  | 1, 13 => 0xfffaaefffd560000000000000000000000000000000000000000000000000000ffffff008000000000000000000000000000000000000000000000000000000049f2ae49f9560000000000000000000000000000000000000000000000000000000000eb675c0000000000000000000000000000000000000000000000000000ffffffa284000000000000000000000000000000000000000000000000000000fff82afffc120000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000eba828008000
  | 1, 14 => 0xffffffb7bebb00000000000000000000000000000000000000000000000000005c07d55c43ed00000000000000000000000000000000000000000000000000005df7ff0083ed0000000000000000000000000000000000000000000000000000fe0fd5fe47ed0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000a20800ff7fff0000000000000000000000000000000000000000000000000000ffffffa284000000000000000000000000000000000000000000000000000000fff82a5cc000
  | 1, 15 => 0x49635c0000000000000000000000000000000000000000000000000000ffffffffe7fd0000000000000000000000000000000000000000000000000000145143ff7fff0000000000000000000000000000000000000000000000000000fffebe008000000000000000000000000000000000000000000000000000000001f02a01b8120000000000000000000000000000000000000000000000000000fffffffec6a9000000000000000000000000000000000000000000000000000001f02a0080000000000000000000000000000000000000000000000000000000b75d73000000
  | 2, 0 => 0xebac38a3a6180000000000000000000000000000000000000000000000000000ffffffb686a90000000000000000000000000000000000000000000000000000b75d73b73ebb00000000000000000000000000000000000000000000000000001451431418a300000000000000000000000000000000000000000000000000000007d50003ed000000000000000000000000000000000000000000000000000048a28c0080000000000000000000000000000000000000000000000000000000ebfebeebff5e000000000000000000000000000000000000000000000000000001a02801a010
  | 2, 1 => 0xffffffeac74c0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000ffffffa287ed0000000000000000000000000000000000000000000000000000fffffffec7ed0000000000000000000000000000000000000000000000000000ff5ff7ff7fff0000000000000000000000000000000000000000000000000000b7fd7bb7bebb0000000000000000000000000000000000000000000000000000fffffffec4000000000000000000000000000000000000000000000000000000ebaebc00834c
  | 2, 2 => 0xb75822ff7c120000000000000000000000000000000000000000000000000000ffffff1498a30000000000000000000000000000000000000000000000000000fff82aa284000000000000000000000000000000000000000000000000000000fffd7bb7bebb00000000000000000000000000000000000000000000000000005df7ff0083ed0000000000000000000000000000000000000000000000000000ffffffb7bebb0000000000000000000000000000000000000000000000000000ffffffa284000000000000000000000000000000000000000000000000000000000000000000
  | 2, 3 => 0xfffffffedfef00000000000000000000000000000000000000000000000000000000004840000000000000000000000000000000000000000000000000000000000000ff7fff00000000000000000000000000000000000000000000000000000005510002a90000000000000000000000000000000000000000000000000000ffffffeac4000000000000000000000000000000000000000000000000000000fe0fd5fe47ed0000000000000000000000000000000000000000000000000000ff5ff7ff7fff0000000000000000000000000000000000000000000000000000ebaebcebe75c
  | 2, 4 => 0xffffff0080000000000000000000000000000000000000000000000000000000b75d73b73ebb0000000000000000000000000000000000000000000000000000a208000000000000000000000000000000000000000000000000000000000000fe0fd5fe47ed0000000000000000000000000000000000000000000000000000b75d73ff7fff00000000000000000000000000000000000000000000000000000000004841440000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffff01a218
  | 2, 5 => 0xebaebca3a4100000000000000000000000000000000000000000000000000000ebaebc00800000000000000000000000000000000000000000000000000000005cf3cf5cd9e70000000000000000000000000000000000000000000000000000ffffff0082a90000000000000000000000000000000000000000000000000000fe0fd55c43ed00000000000000000000000000000000000000000000000000000007d50003ed0000000000000000000000000000000000000000000000000000b75d73b73ebb00000000000000000000000000000000000000000000000000000007d5ff7fff
  | 2, 6 => 0xfffd7b0080000000000000000000000000000000000000000000000000000000fe0fd5ff7fff0000000000000000000000000000000000000000000000000000b75ff7b73fff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffff5cc3ed00000000000000000000000000000000000000000000000000000000000138120000000000000000000000000000000000000000000000000000fe0fd5fe47ed
  | 2, 7 => 0xfffffffec7ed00000000000000000000000000000000000000000000000000005df7ff00800000000000000000000000000000000000000000000000000000000007d50003ed0000000000000000000000000000000000000000000000000000ffffffb7be1a0000000000000000000000000000000000000000000000000000a3f82aa3bc120000000000000000000000000000000000000000000000000000ffffff5dfbff000000000000000000000000000000000000000000000000000048a28c48c14400000000000000000000000000000000000000000000000000000007d55d7bff
  | 2, 8 => 0xffffff1482a90000000000000000000000000000000000000000000000000000ebaebcebff5e0000000000000000000000000000000000000000000000000000fe0fd5fe47ed0000000000000000000000000000000000000000000000000000fffebeffff5e0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffb7bebb0000000000000000000000000000000000000000000000000000fe0fd5ea474c0000000000000000000000000000000000000000000000000000ebaffd0083ed
  | 2, 9 => 0xffffff01b81200000000000000000000000000000000000000000000000000000000005c59e700000000000000000000000000000000000000000000000000005df7ff0080000000000000000000000000000000000000000000000000000000fffffffec7ed0000000000000000000000000000000000000000000000000000fe0fd500000000000000000000000000000000000000000000000000000000005da7fd5de3fd0000000000000000000000000000000000000000000000000000ebaffd008000000000000000000000000000000000000000000000000000000001f02a008000
  | 2, 10 => 0xb7f82ab7bc1200000000000000000000000000000000000000000000000000005df7ff1498a3000000000000000000000000000000000000000000000000000048a0080080000000000000000000000000000000000000000000000000000000fff96b1498a300000000000000000000000000000000000000000000000000005df02a00800000000000000000000000000000000000000000000000000000000000000138120000000000000000000000000000000000000000000000000000b75d73b73c1200000000000000000000000000000000000000000000000000005df7ff5cc000
  | 2, 11 => 0x1f02a01b81200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe5fd7fe5fef00000000000000000000000000000000000000000000000000001401411400a100000000000000000000000000000000000000000000000000001457d7141bef0000000000000000000000000000000000000000000000000000ffffff01b81200000000000000000000000000000000000000000000000000005df7ff5dfbff0000000000000000000000000000000000000000000000000000fff82afffc12
  | 2, 12 => 0xffffffb7bebb0000000000000000000000000000000000000000000000000000fff82afffc120000000000000000000000000000000000000000000000000000a20800a2040000000000000000000000000000000000000000000000000000000007d5000000000000000000000000000000000000000000000000000000000001f02a01b8120000000000000000000000000000000000000000000000000000fff82aa3a41000000000000000000000000000000000000000000000000000005df7ff5dfbff00000000000000000000000000000000000000000000000000005df7ff5dfbff
  | 2, 13 => 0xebaebcebe75c00000000000000000000000000000000000000000000000000005c07d55d7bff0000000000000000000000000000000000000000000000000000ffffff1480a10000000000000000000000000000000000000000000000000000fffebeffff5e0000000000000000000000000000000000000000000000000000ebf82aebfc120000000000000000000000000000000000000000000000000000fff96bfffcb30000000000000000000000000000000000000000000000000000ff5ff7ff7fff00000000000000000000000000000000000000000000000000000007d50003ed
  | 2, 14 => 0xa20800a204000000000000000000000000000000000000000000000000000000fff82afffc120000000000000000000000000000000000000000000000000000ffffff5dfbff0000000000000000000000000000000000000000000000000000ffffffb7bc120000000000000000000000000000000000000000000000000000feafddfec7ed0000000000000000000000000000000000000000000000000000ffaffdffe7fd0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000000000497956
  | 2, 15 => 0xebaebcebe75c0000000000000000000000000000000000000000000000000000a20800a33c120000000000000000000000000000000000000000000000000000ffffffb7bebb0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fff82a0080000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000005df7ff48c34c0000000000000000000000000000000000000000000000000000fe0fd5ff7fff
  | 3, 0 => 0xffaffd5cc3ed0000000000000000000000000000000000000000000000000000ebaebcebe75c00000000000000000000000000000000000000000000000000000007d50003ed00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffc120000000000000000000000000000000000000000000000000000ffffffb686a90000000000000000000000000000000000000000000000000000ffffff0080000000000000000000000000000000000000000000000000000000ffffff0083ed
  | 3, 1 => 0xebaebcebe75c0000000000000000000000000000000000000000000000000000fffd7bfffebb0000000000000000000000000000000000000000000000000000fffd7bfec6a90000000000000000000000000000000000000000000000000000fff82a14980200000000000000000000000000000000000000000000000000001451431418a300000000000000000000000000000000000000000000000000001451435c59e700000000000000000000000000000000000000000000000000005df7ff1482a90000000000000000000000000000000000000000000000000000fe0fd5ff67fd
  | 3, 2 => 0xffaebcfec4000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffebeffff5e0000000000000000000000000000000000000000000000000000b7fd7bb7bebb00000000000000000000000000000000000000000000000000000150220138120000000000000000000000000000000000000000000000000000ffffff1498a30000000000000000000000000000000000000000000000000000fffffffec7ed0000000000000000000000000000000000000000000000000000ffffff0083ed
  | 3, 3 => 0x5df7ff5dfbff0000000000000000000000000000000000000000000000000000ffffff0081440000000000000000000000000000000000000000000000000000ffaffdb686a90000000000000000000000000000000000000000000000000000ffffff15b8120000000000000000000000000000000000000000000000000000ffffffb7bebb0000000000000000000000000000000000000000000000000000a30820a324100000000000000000000000000000000000000000000000000000fff82afffc1200000000000000000000000000000000000000000000000000000000001418a3
  | 3, 4 => 0xffffffa284000000000000000000000000000000000000000000000000000000fe0fd5fe47ed0000000000000000000000000000000000000000000000000000ebaebca284000000000000000000000000000000000000000000000000000000ffffffb7bebb0000000000000000000000000000000000000000000000000000ffffffb7bebb0000000000000000000000000000000000000000000000000000b75963b73cb30000000000000000000000000000000000000000000000000000fe0fd5fe47ed0000000000000000000000000000000000000000000000000000ffaffdfec7ed
  | 3, 5 => 0xfe0fd5fe47ed0000000000000000000000000000000000000000000000000000a30c30eb675c0000000000000000000000000000000000000000000000000000000000ff7fff000000000000000000000000000000000000000000000000000048a28c48c1440000000000000000000000000000000000000000000000000000fffd7bfffebb0000000000000000000000000000000000000000000000000000fffffffffc120000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000048a28c008000
  | 3, 6 => 0xebfebe0080000000000000000000000000000000000000000000000000000000005002001802000000000000000000000000000000000000000000000000000048a28c48c14400000000000000000000000000000000000000000000000000000001410000a10000000000000000000000000000000000000000000000000000fffffffec7ed0000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000049a6bc01a2180000000000000000000000000000000000000000000000000000a20800ff7c12
  | 3, 7 => 0xffffffb7bebb00000000000000000000000000000000000000000000000000000000000138120000000000000000000000000000000000000000000000000000000000ea45440000000000000000000000000000000000000000000000000000000000ff7f5e0000000000000000000000000000000000000000000000000000ffffff0080a100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff82afffc120000000000000000000000000000000000000000000000000000ffaffdffe7fd
  | 3, 8 => 0xebaebcebe75c0000000000000000000000000000000000000000000000000000ffffffb6840000000000000000000000000000000000000000000000000000005df7ff1498a30000000000000000000000000000000000000000000000000000eaae9ceac74c00000000000000000000000000000000000000000000000000000007d50003ed0000000000000000000000000000000000000000000000000000fff82a0080000000000000000000000000000000000000000000000000000000ffffff0080000000000000000000000000000000000000000000000000000000a3f82aa3bc12
  | 3, 9 => 0xa204000000000000000000000000000000000000000000000000000000fe0fd5ff7fff0000000000000000000000000000000000000000000000000000ffffff0080000000000000000000000000000000000000000000000000000000fff82afffc12000000000000000000000000000000000000000000000000000001f02a01b8120000000000000000000000000000000000000000000000000000fffebeb7bc1200000000000000000000000000000000000000000000000000000000001538b30000000000000000000000000000000000000000000000000000ebaebc008000
  | 3, 10 => 0x13812000000000000000000000000000000000000000000000000000001f02a01b8120000000000000000000000000000000000000000000000000000fff82afffc120000000000000000000000000000000000000000000000000000fe0fd5fe47ed0000000000000000000000000000000000000000000000000000a20800a204000000000000000000000000000000000000000000000000000000ffffffa284000000000000000000000000000000000000000000000000000000fe0fd5fe47ed0000000000000000000000000000000000000000000000000000fff82a15b812
  | 3, 11 => 0xeb64100000000000000000000000000000000000000000000000000000feafdd008000000000000000000000000000000000000000000000000000000015f16b15b8b30000000000000000000000000000000000000000000000000000ebaaacebe55400000000000000000000000000000000000000000000000000005df7ff5dfbff00000000000000000000000000000000000000000000000000001451431418a3000000000000000000000000000000000000000000000000000048a28c48c144000000000000000000000000000000000000000000000000000048a28c48c144
  | 3, 12 => 0xa0080080000000000000000000000000000000000000000000000000000000ff5822ff7c120000000000000000000000000000000000000000000000000000fff82ab684000000000000000000000000000000000000000000000000000000fff82a00800000000000000000000000000000000000000000000000000000005df6be5dfb5e0000000000000000000000000000000000000000000000000000000000ff7ebb0000000000000000000000000000000000000000000000000000fe0fd5fe4400
  | 3, 13 => 0xffffffffffff00000000000000000000000000000000000000000000000000005df7ff5df8120000000000000000000000000000000000000000000000000000fffebeebe75c0000000000000000000000000000000000000000000000000000fffebeffff5e0000000000000000000000000000000000000000000000000000fe0e94fe474c0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffff48c1440000000000000000000000000000000000000000000000000000000000ff7fff
  | 3, 14 => 0xeb0eb4eb675c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a20800a204000000000000000000000000000000000000000000000000000000fffffffffc120000000000000000000000000000000000000000000000000000fe0fd5fe47ed0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000b75d73a326180000000000000000000000000000000000000000000000000000ffffff5dfbff
  | 3, 15 => 0xffffffebe75c0000000000000000000000000000000000000000000000000000fffc3afffe1a00000000000000000000000000000000000000000000000000004802844841440000000000000000000000000000000000000000000000000000b75ff7b73fff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffffffebb0000000000000000000000000000000000000000000000000000fffebefffc12000000000000000000000000000000000000000000000000000048a28c48c144
  | 4, 0 => 0xb70d71b726b90000000000000000000000000000000000000000000000000000ffffff5dfbff00000000000000000000000000000000000000000000000000000007d50003ed00000000000000000000000000000000000000000000000000000007d50003ed0000000000000000000000000000000000000000000000000000ffffffebe4100000000000000000000000000000000000000000000000000000b75d73b606a90000000000000000000000000000000000000000000000000000ff5ff7b73ebb000000000000000000000000000000000000000000000000000048a28c48c144
  | 4, 1 => 0xffffffffffff0000000000000000000000000000000000000000000000000000a20800a204000000000000000000000000000000000000000000000000000000000000fe47ed0000000000000000000000000000000000000000000000000000fffd7bfffebb0000000000000000000000000000000000000000000000000000ebaffdebe7fd0000000000000000000000000000000000000000000000000000fffebeffff5e0000000000000000000000000000000000000000000000000000ebaebcebe75c0000000000000000000000000000000000000000000000000000ffffff5df812
  | 4, 2 => 0xffaffdffe7fd0000000000000000000000000000000000000000000000000000ffffffebe75c0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000feafddfec7ed0000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000049a02849e010000000000000000000000000000000000000000000000000000048a00848c0000000000000000000000000000000000000000000000000000000fff82aebe410
  | 4, 3 => 0xffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c00005c400000000000000000000000000000000000000000000000000000005df7ff5dfbff0000000000000000000000000000000000000000000000000000ffa828ffe4100000000000000000000000000000000000000000000000000000fff82a5df8120000000000000000000000000000000000000000000000000000b75d73b73ebb0000000000000000000000000000000000000000000000000000ffaffdebe75c
  | 4, 4 => 0x1405511402a90000000000000000000000000000000000000000000000000000a20c10a2060800000000000000000000000000000000000000000000000000005df57b5dfabb0000000000000000000000000000000000000000000000000000ff5d73ff7ebb0000000000000000000000000000000000000000000000000000ffffffffff5e0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffaaefffd56000000000000000000000000000000000000000000000000000048069448434c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 552 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 552 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 552 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 552 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 104
  | 7 => 47
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x95fd8d97
  | 6, 0 => 0x7273e6996ff442ca6e37ac586a498d1169f194fb69904ec96892a2e85e09049a5cc5a1765a2cc3f4571cea8354306802533ce8575292b2834e944b3c4ccd68b54bfbcd8a4bd5d5044b83029749ee7a494817ca0d46c1b2c845701e2243b89a5d436dcf80424e8253408a05963ecd8cab3da13db43d4cb9023c3ea685371fff3132dfd22e2da362162bf0eb492a4abc0b2514da0e20f0ba561fbbaa661e8569621dd2e05f1db48e521b30be7f19ae2724170ab8641658ec5615459a9614c746c712d68f330ea7c1f50d7be6840c5be1980c12d1f9092816c2075016a506a5dad80685ff1b05ecc2ee05eb79380330b3530306fda902c59ed501766d8100f8abef
  | 6, 1 => 0xfa609a58f9963cc4f56a71faef8bcdfbee12c54decf00028e6527f1ce64c55b1e579f3cee2ce85b5e0cece21d4855a9ecf2c69f5cf104267ce3e72c4ccd7abf8cc3c097fc4374b3abcd4bababbf07120bb3f33fab9719e2ab9695cedacd99b96a85bc329a70aed3fa62bfff7a5d0888e9e9842f794efa0aa92cfbf9b902d5b0c8a7a9a9d8979cd16828431897e4ebb1d78b9448073fbe2cc73b23fea736c3eab
  | 7, 0 => 0xe3412cc1db4ac3add2b37aa2ca94fea2c87c4895afe37ca7ac584a90a0e1879597941ecf8a713de38319913677d5519e6bee9c076724e6de64f109005eec2d245bcd8fcd59bf3e13563d6c9d55e7a0d6559741d6526f455b4e31041e4cfebf19479295b946d95771443331983f1911403d628f123c05e1c63bbd9fd83b9517d92cbbaac62563fe1925029ba323bebf211e08fcca1c91f0b51957081117948f0e178b0996169ead130f52f7e705a02dba03490f6b0346c6ec0122554d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | 6, 1 => 0x0
  | 6, 2 => 0x0
  | 6, 3 => 0x0
  | 7, 0 => 0x0
  | 7, 1 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 259 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 256 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 259 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 (range_split z5_240 z5_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 909 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 896 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 909 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split z6_336 (range_split z6_352 z6_368)) (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432))))) (range_split (range_split (range_split (range_split z6_448 (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)))) (range_split (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768))) (range_split (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832)) (range_split (range_split z6_848 z6_864) (range_split z6_880 z6_896))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 505 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 496 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 505 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 30 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 30 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (16764834334741407744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [13, 11]⟩, ⟨.and, [12, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_75824__k10_aux

theorem PEqualNP.Outside.V_meta_75824__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764834334741407744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764834334741407744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75824__k10_aux.upper, PEqualNP.Outside.V_meta_75824__k10_aux.lower⟩

end Donor1

open PEqualNP.MetaComplexity
open Elimination.PEqualNP.Outside.L_meta_40007.Base

private def inputBits (n row : ℕ) (i : Fin n) : Bool := row.testBit i.val

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem floor_6_18428975969025916928 (s : ℕ) (h : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428975969025916928 : ℕ).testBit (tableIndex x)) s) : 10 ≤ s := by
  let p : Fin 6 → Fin 6 := ![5, 4, 3, 0, 2, 1]
  let f := (fun x : Fin 6 → Bool => (18428975969025916928 : ℕ).testBit (tableIndex x))
  have relabeled := relabel_size p f s h
  have same : (fun x : Fin 6 → Bool => f (x ∘ p)) = (fun x : Fin 6 → Bool => (16753540701056172160 : ℕ).testBit (tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at relabeled
  exact Donor0.PEqualNP.Outside.V_meta_76760__k10.2 s relabeled

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem floor_6_18432354493380165632 (s : ℕ) (h : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432354493380165632 : ℕ).testBit (tableIndex x)) s) : 10 ≤ s := by
  let p : Fin 6 → Fin 6 := ![5, 1, 4, 2, 3, 0]
  let f := (fun x : Fin 6 → Bool => (18432354493380165632 : ℕ).testBit (tableIndex x))
  have relabeled := relabel_size p f s h
  have same : (fun x : Fin 6 → Bool => f (x ∘ p)) = (fun x : Fin 6 → Bool => (16764834334741407744 : ℕ).testBit (tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at relabeled
  exact Donor1.PEqualNP.Outside.V_meta_75824__k10.2 s relabeled

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem floor_7_340282057691564166942395442958365097984 (s : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => ((18446727310351581184 * 2 ^ 64 + 17293822569102704640) : ℕ).testBit (tableIndex x)) s) : 12 ≤ s := by
  let p : Fin 7 → Fin 7 := ![0, 6, 1, 2, 3, 4, 5]
  let f := (fun x : Fin 7 → Bool => ((18446727310351581184 * 2 ^ 64 + 17293822569102704640) : ℕ).testBit (tableIndex x))
  let g : (Fin 7 → Bool) → Bool := fun x => f (x ∘ p)
  have relabeled : HasCircuitSize 7 g s := relabel_size p f s h
  have dep : ∃ x : Fin 7 → Bool,
      g (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ g x :=
    ⟨inputBits 7 38, by decide +kernel⟩
  have varies : ∀ bit : Bool, ∃ x y : Fin 6 → Bool,
      g (Fin.snoc x bit) ≠ g (Fin.snoc y bit) := by
    intro bit
    cases bit
    · exact ⟨inputBits 6 0, inputBits 6 30, by decide +kernel⟩
    · exact ⟨inputBits 6 0, inputBits 6 30, by decide +kernel⟩
  obtain ⟨bit, smaller, saved, child⟩ := gate_elim_two 6 g s dep varies relabeled
  cases bit
  · have same : (fun x : Fin 6 → Bool => g (Fin.snoc x false)) =
        (fun x : Fin 6 → Bool => (18428975969025916928 : ℕ).testBit (tableIndex x)) := funext (by decide +kernel)
    rw [same] at child
    have lower := floor_6_18428975969025916928 smaller child
    omega
  · have same : (fun x : Fin 6 → Bool => g (Fin.snoc x true)) =
        (fun x : Fin 6 → Bool => (18432354493380165632 : ℕ).testBit (tableIndex x)) := funext (by decide +kernel)
    rw [same] at child
    have lower := floor_6_18432354493380165632 smaller child
    omega

theorem numLower : ∀ s : ℕ, HasCircuitSize 7 (fun x : Fin 7 → Bool => ((18446727310351581184 * 2 ^ 64 + 17293822569102704640) : ℕ).testBit (tableIndex x)) s → 12 ≤ s :=
  floor_7_340282057691564166942395442958365097984

end Lower

namespace Upper

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def upperCircuit : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.and, [2, 15]⟩,
    ⟨.or, [4, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

private def upperTable : ℕ :=
  0xFFFFF0C0FA00C000 * 2 ^ 64 + 0xF000000000000000

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem numUpper : HasCircuitSize 7 (fun x => upperTable.testBit (tableIndex x)) 12 := by
  refine ⟨upperCircuit, by simp [FanInTwo, upperCircuit], by decide, ?_⟩
  have checked : ∀ a b c d e f g : Bool,
      let x : Fin 7 → Bool := ![a, b, c, d, e, f, g]
      upperCircuit.eval (List.ofFn x) = upperTable.testBit (tableIndex x) := by decide +kernel
  intro x
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5, x 6] := by
    funext i
    fin_cases i <;> rfl
  simpa only [← hx] using checked (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

end Upper

end PEqualNP.Outside.V_meta_113693__k12

theorem PEqualNP.Outside.V_meta_113693__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((18446727310351581184 * 2 ^ 64 + 17293822569102704640) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((18446727310351581184 * 2 ^ 64 + 17293822569102704640) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_113693__k12.Upper.numUpper, PEqualNP.Outside.V_meta_113693__k12.Lower.numLower⟩
