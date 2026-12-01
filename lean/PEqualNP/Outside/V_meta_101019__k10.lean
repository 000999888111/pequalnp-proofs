import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_101019__k10
namespace Lift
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
end Lift
namespace Donor0
namespace Seed.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f0 (x : Fin 6 → Bool) : Bool := (17215830820294549696 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 5 → Bool) : Bool := (4294962376 : ℕ).testBit (tableIndex x)
def f2 (x : Fin 4 → Bool) : Bool := (60616 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [10, 12]⟩], 13⟩

def okOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem okOpSound (g : Gate) (ok : okOp g = true) : g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [okOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => okOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using okOpSound g passed.1, passed.2⟩

theorem upperHalf : HasCircuitSize 6 f0 8 :=
  ⟨witness, witnessFit, by decide, by decide +kernel⟩

abbrev WVal := Bool ⊕ ℕ

def evalWVal (w : List Bool) : WVal → Bool
  | .inl b => b
  | .inr idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .inr idx :: rest => idx :: extractWires rest
  | .inl _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .inl c :: rest => (c == b) || hasConst b rest
  | .inr _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.inl false))
  match g.op with
  | .not =>
    match vs.headD (.inl false) with
    | .inl b => (gs', m ++ [.inl (!b)])
    | .inr idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.inr (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.inl false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl true])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.inr (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.inl true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl false])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.inr (n + gs'.length)])
  | _ => (gs', m ++ [.inl false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .inl c else if k < i then .inr k else .inr (k - 1)

def insertBit {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val = i.val then c
    else if h2 : k.val < i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val - 1, by omega⟩

theorem extractWires_length_le (vs : List WVal) : (extractWires vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [extractWires]
  | cons v rest ih =>
    cases v <;> simp only [extractWires, List.length_cons] <;> omega

theorem extractWires_mem {vs : List WVal} {a : ℕ} (h : a ∈ extractWires vs) :
    .inr a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | inl _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | inr idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .inl b ∈ vs) :
    (extractWires vs).length < vs.length := by
  induction vs with
  | nil => simp at hmem
  | cons v r ih =>
    rcases List.mem_cons.1 hmem with rfl | hr
    · simp only [extractWires, List.length_cons]
      have := extractWires_length_le r; omega
    · cases v <;> simp only [extractWires, List.length_cons] <;> have := ih hr <;> omega

theorem hasConst_false_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = true → (vs.map (evalWVal w)).all id = false := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, id_eq, ih h, Bool.and_false]

theorem extractWires_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = false →
    (vs.map (evalWVal w)).all id = ((extractWires vs).map fun idx => w.getD idx false).all id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, id_eq, ih h, Bool.or_true]

theorem extractWires_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = false →
    (vs.map (evalWVal w)).any id = ((extractWires vs).map fun idx => w.getD idx false).any id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, evalWVal, id_eq, extractWires, ih h]

theorem list_getD_append_right {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_of_lt_append {α : Type} (l : List α) (a d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ [a]).getD k d = l.getD k d := by
  rw [list_getD_append_right]
  simp [hk]

theorem evalWVal_append (w : List Bool) (b : Bool) (v : WVal)
    (h : match v with | .inl _ => True | .inr idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | inl c => rfl
  | inr idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .inl _ => True | .inr idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.inl false)))

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ih]
    omega

theorem wires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem validMap_mono {b1 b2 : ℕ} {m : List WVal} (hle : b1 ≤ b2) (h : ValidMap b1 m) : ValidMap b2 m := by
  intro v hv
  have := h v hv
  cases v with
  | inl _ => trivial
  | inr idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.inl false) ∈ m ∨ m.getD k (.inl false) = .inl false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.inl false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.inl false)).map (evalWVal w') := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact heq u

theorem stepGate_len_le (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    (stepGate n acc g).1.length ≤ acc.1.length + 1 := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · cases List.headD _ _ <;> simp
  · simp
  · simp

theorem foldl_stepGate_len_le (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := stepGate_len_le n acc g
    have h2 := ih (stepGate n acc g)
    omega

theorem stepGate_simInv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (w : List Bool) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (hinv : SimInv n x w gs' m) :
    let res := stepGate n (gs', m) g
    SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) res.1 res.2 := by
  rcases hinv with ⟨hfan, hwlen, hvm, heq⟩
  set w' := Circuit.wires ⟨gs', 0⟩ x
  have hw'len : w'.length = n + gs'.length := by rw [wires_length, hx]
  set vs := g.inputs.map (fun u => m.getD u (.inl false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .inl _ => True | .inr idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .inl _ => True | .inr idx => idx < n + gs'.length) →
      (evalWVal w' vnew = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) gs' (m ++ [vnew]) := by
    intro vnew hvnew heval
    refine ⟨hfan, by simp [hwlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact hvm v hm
      · rw [List.mem_singleton.1 hs]; exact hvnew
    · intro k
      rw [list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · exact heq k
      · exact heval.symm
      · rfl
  have hemit : ∀ (gnew : Gate),
      ValidGateOp gnew →
      (gnew.op.eval (gnew.inputs.map fun u => w'.getD u false) = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)])
        (gs' ++ [gnew]) (m ++ [.inr (n + gs'.length)]) := by
    intro gnew hgnew heval
    refine ⟨?_, by simp [hwlen], ?_, ?_⟩
    · intro g0 hg0
      rcases List.mem_append.1 hg0 with h0 | h0
      · exact hfan g0 h0
      · rw [List.mem_singleton.1 h0]; exact hgnew
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact validMap_mono (by simp) hvm v hm
      · rw [List.mem_singleton.1 hs]; simp
    · intro k
      rw [wires_append_singleton, list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · rw [heq k]
        have hvk : match m.getD k (.inl false) with | .inl _ => True | .inr idx => idx < w'.length := by
          rw [hw'len]
          rcases getD_mem_or_const m k with hm | hc
          · exact hvm _ hm
          · rw [hc]; trivial
        exact (evalWVal_append w' _ _ hvk).symm
      · simp only [evalWVal]
        rw [list_getD_append_right, hw'len]
        have hnot : ¬ (n + gs'.length < n + gs'.length) := by omega
        simp only [hnot, ite_false, ite_true]
        exact heval.symm
      · rfl
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs with hcf
    · simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.inl false) with
    | inl b =>
      simpa [hop] using hsame (.inl (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | inr idx =>
      simpa [hop] using hemit ⟨.not, [idx]⟩ ⟨by simp, by simp⟩ (by
        rw [hop, GateOp.eval, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)

theorem stepGate_map_append (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    ∃ v, (stepGate n acc g).2 = acc.2 ++ [v] := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · cases List.headD _ _ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepGate_drops_of_const_in (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.inl false) = .inl b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]

theorem foldl_stepGate_inv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (w : List Bool) (gs' : List Gate) (m : List WVal)
    (hinv : SimInv n x w gs' m) :
    let res := gs.foldl (stepGate n) (gs', m)
    let wf := gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w
    SimInv n x wf res.1 res.2 := by
  induction gs generalizing w gs' m with
  | nil => exact hinv
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    have h1 := stepGate_simInv n x hx w gs' m g hg hinv
    exact ih hrest _ (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 h1

theorem foldl_stepGate_drops (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (u : ℕ) (b : Bool) (gs' : List Gate) (m : List WVal)
    (hu : u < m.length) (hm : m.getD u (.inl false) = .inl b)
    (hused : ∃ g ∈ gs, u ∈ usedInputs g) :
    (gs.foldl (stepGate n) (gs', m)).1.length + 1 ≤ gs'.length + gs.length := by
  induction gs generalizing gs' m with
  | nil => rcases hused with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    obtain ⟨vnew, hvnew⟩ := stepGate_map_append n (gs', m) g
    have hstep_le : (stepGate n (gs', m) g).1.length ≤ gs'.length + 1 := stepGate_len_le n (gs', m) g
    rcases hused with ⟨g0, hg0, hu0⟩
    rcases List.mem_cons.1 hg0 with rfl | hmem
    · have hdrop := stepGate_drops_of_const_in n gs' m g0 hg u hu0 b hm
      have h2 := foldl_stepGate_len_le n rest (stepGate n (gs', m) g0)
      simp only [List.foldl_cons, List.length_cons]
      omega
    · have hu' : u < (stepGate n (gs', m) g).2.length := by rw [hvnew]; simp; omega
      have hm' : (stepGate n (gs', m) g).2.getD u (.inl false) = .inl b := by
        rw [hvnew, getD_of_lt_append _ _ _ u hu, hm]
      have h2 := ih hrest (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 hu' hm' ⟨g0, hmem, hu0⟩
      simp only [Prod.mk.eta] at h2
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem wires_eq_of_unused (i : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hi : i < w1.length)
    (heq : ∀ k, k ≠ i → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · simp; omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem initMap_simInv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    SimInv n (List.ofFn x) (List.ofFn (insertBit i c x)) [] (initMap n i.val c) := by
  refine ⟨by simp, by simp [initMap], ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
    have hkl : k < n + 1 := List.mem_range.1 hk
    dsimp
    split_ifs with h1 h2
    · trivial
    · simp; omega
    · simp at h1; simp; omega
  · intro k
    have hlen_x : (List.ofFn (insertBit i c x)).length = n + 1 := List.length_ofFn
    have hlen_m : (initMap n i.val c).length = n + 1 := by simp [initMap]
    by_cases hk : k < n + 1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_ofFn, initMap, List.getElem_map, List.getElem_range, insertBit]
      by_cases h1 : k = i.val
      · simp [h1, evalWVal]
      · by_cases h2 : k < i.val
        · simp only [h1, h2, dite_false, dite_true, beq_iff_eq, ite_false, ite_true, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · simp only [h1, h2, dite_false, beq_iff_eq, ite_false, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.inl false) = .inl c →
            (l.foldl (stepGate n) a).2.getD i.val (.inl false) = .inl c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.inl false) = .inl c :=
          hpres C.gates ([], initMap n i.val c) (by simp [initMap]; omega) hmi
        rw [← heq_out] at hfin
        rw [hfin] at hout
        cases hout
      rcases hdep with ⟨x0, hne⟩
      have h01 := wires_eq_of_unused i.val C.gates hno
        (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
        (by simp) (by simp; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
        h01 C.output hout_ne
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hdrop : res.1.length + 1 ≤ C.gates.length := by
      have h := foldl_stepGate_drops n C.gates hgs i.val c [] (initMap n i.val c)
        (by simp [initMap]; omega) hmi hused
      simpa [hres_def] using h
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega

noncomputable section

abbrev Cont2 := Trie → Nat → Bool → Nat → Nat → Bool

def findBit (R : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun lo => lo)
    (fun i ih lo =>
      ih (Bool.rec lo (Nat.add lo (Nat.shiftLeft 1 i))
        (Nat.ble (Nat.shiftLeft 1 (Nat.add lo (Nat.shiftLeft 1 i))) R)))
    12 0

def stepRead2 (k : Cont2) (db : Trie) (id C F x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F) (k db id true C C) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F)
    (Nat.beq id (nat_lit 0))

def stepR2 (k : Cont2) (db : Trie) (id C F R : Nat) : Bool :=
  Bool.rec
    (Bool.rec false (k db id true C (setBit F (neg (findBit R))))
      (Nat.beq R (Nat.shiftLeft (nat_lit 1) (findBit R))))
    (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0) true (Nat.beq C (nat_lit 0)))
    (Nat.beq R (nat_lit 0))

def stepHint2 (k : Cont2) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (fun D => stepR2 k db id C F (Nat.xor D (Nat.land D F))) (db.get x)

def tokenStep2 (k : Cont2) (x : Nat) : Cont2 := fun db id mode C F =>
  Bool.rec (stepRead2 k db id C F x) (stepHint2 k db id C F x) mode

def stop2 : Cont2 := fun _ _ _ _ _ => false

def runWord2 (W M fuel w : Nat) (k : Cont2) : Cont2 :=
  Nat.rec (motive := fun _ => Nat → Cont2) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep2 (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

def runW2 (e : Cont2) (W : Nat) (words : List Nat) : Cont2 :=
  List.rec (motive := fun _ => Cont2) e
    (fun w _ k => runWord2 W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

def checkW2 (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW2 stop2 W words (loadF F fk .nil) 0 false 0 0

end

section Soundness

variable (a : Nat → Bool)

def HintInv2 (C F : Nat) : Prop :=
  (∀ x, bit C x = true → litVal a x = false) → BitsFalse a F

def Good2 (Q : Prop) (k : Cont2) : Prop :=
  ∀ db id mode C F, db.All (MaskSat a) → (mode = true → HintInv2 a C F) →
    k db id mode C F = true → Q

theorem stop2_good (Q : Prop) : Good2 a Q stop2 := by
  intro _ _ _ _ _ _ _ h
  exact absurd h (by simp [stop2])

theorem tokenStep2_good {Q : Prop} {k : Cont2} (hk : Good2 a Q k) (x : Nat) :
    Good2 a Q (tokenStep2 k x) := by
  intro db id mode C F hdb hinv h
  change Bool.rec (stepRead2 k db id C F x) (stepHint2 k db id C F x) mode = true at h
  cases mode with
  | false =>
    change Bool.rec
      (Bool.rec (k db id false (setBit C x) F) (k db id true C C) (Nat.beq x 0))
      (k db (Nat.succ x) false C F) (Nat.beq id 0) = true at h
    cases hi : Nat.beq id 0
    · rw [hi] at h
      cases hx : Nat.beq x 0
      · rw [hx] at h
        exact hk db id false _ F hdb (by simp) h
      · rw [hx] at h
        exact hk db id true C C hdb (fun _ hC => hC) h
    · rw [hi] at h
      exact hk db _ false C F hdb (by simp) h
  | true =>
    have hinv := hinv rfl
    change Option.rec false (fun D => stepR2 k db id C F (Nat.xor D (Nat.land D F)))
      (db.get x) = true at h
    cases hg : db.get x with
    | none => rw [hg] at h; exact absurd h (by simp)
    | some D =>
      rw [hg] at h
      have hD : MaskSat a D := Trie.All.get hdb hg
      change Bool.rec
        (Bool.rec false (k db id true C (setBit F (neg (findBit (Nat.xor D (Nat.land D F))))))
          (Nat.beq (Nat.xor D (Nat.land D F))
            (Nat.shiftLeft 1 (findBit (Nat.xor D (Nat.land D F))))))
        (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0) true (Nat.beq C 0))
        (Nat.beq (Nat.xor D (Nat.land D F)) 0) = true at h
      cases hU : Nat.beq (Nat.xor D (Nat.land D F)) 0
      · rw [hU] at h
        cases hu : Nat.beq (Nat.xor D (Nat.land D F))
            (Nat.shiftLeft 1 (findBit (Nat.xor D (Nat.land D F))))
        · rw [hu] at h; exact absurd h (by simp)
        · rw [hu] at h
          refine hk db id true C _ hdb (fun _ hC => ?_) h
          have hF := hinv hC
          obtain ⟨w, hw, hwv⟩ := witness_U a hF hD
          rw [Nat.eq_of_beq_eq_true hu, bit_pow, decide_eq_true_eq] at hw
          intro l hl
          rw [bit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hl
          rcases hl with hl | hl
          · exact hF l hl
          · rw [← hl, hw, litVal_neg, hwv]; rfl
      · rw [hU] at h
        have hCsat : MaskSat a C := by
          apply Classical.byContradiction
          intro hn
          have hC : ∀ y, bit C y = true → litVal a y = false := by
            intro y hy
            cases hv : litVal a y
            · rfl
            · exact absurd ⟨y, hy, hv⟩ hn
          obtain ⟨w, hw, _⟩ := witness_U a (hinv hC) hD
          rw [Nat.eq_of_beq_eq_true hU, bit_zero] at hw
          exact absurd hw (by simp)
        cases hC0 : Nat.beq C 0
        · rw [hC0] at h
          exact hk _ _ false 0 0
            (Trie.All.set 64 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
        · obtain ⟨w, hw, _⟩ := hCsat
          rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
          exact absurd hw (by simp)

theorem runWord2_good {Q : Prop} (W M : Nat) {k : Cont2} (hk : Good2 a Q k) :
    ∀ fuel w, Good2 a Q (runWord2 W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good2 a Q (Bool.rec (tokenStep2 (runWord2 W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep2_good a (runWord2_good W M hk fuel _) _
    · exact hk

theorem runW2_good {Q : Prop} {e : Cont2} (he : Good2 a Q e) (W : Nat) :
    ∀ words : List Nat, Good2 a Q (runW2 e W words)
  | [] => he
  | w :: ws => by
    have h := runWord2_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW2_good he W ws) fuelW w
    exact h

end Soundness

theorem checkW2_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (h : checkW2 F fk W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runW2_good a (stop2_good a False) W words _ _ false 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

def F : List (List Nat) := LinkN.enc2 4 5 (LinkN.rowFun 4 f2) (List.range (2 ^ 4))

def c_Kw : List Nat := [
0x1000000000000000000000051a000b187e67e1ca3b4750571d000000a8451dc5162000518b9541000000000000000000000000150000000000e240033e1e74fc5fc731294f88c800000f88be3e11680007d00000054c0053d8e451508471a783ca9d800000000000000000000000000000000000000b040017118b1c06209b8df4e8478000014e4d2c6e166000000d2000640000005f4b015fb88a714dc8c46d8d80012f0002e01b2358620c2181463e00000012e88c3481c5c380000009400000000a2cb7a33514f7e354698d02f80053631e5b8a223267aaf97caf85124892e386366af4d19a2364684000000000000000000000233d3570a0012d96141e838269dd0000029a2f77bcaf106d337ba000000000000000000000000000384001198e5abb2a519434532001190ee33c242f71ed8bd0014c69852f676421ed2f67b2000000000000000000000000231c62000e0cc71175eace82f800001184f94608be50dec0bc0000029752d7054b0e545e8ba7257a38131a30c420672705edebbd6418680d89f13b60c505d2b000bcd792ba414968f80b78b8e019ca098b6dfd9c2f166edf92cb7d22cdf1782ef00000000000000000002ee462961042880cc8c00045aa54720e3d29a500000000000000000527000ded76ab92daae070526a4a000c65248b228503c5850e3e691d228ae0000000000000000000a428bdbd1424ae7bc6f800a400028f9158ac22e8f00056ef54ed3d4a3af4d432b61064b0668f18aacd92b19f3600d4b0379001470f72ec3da20a8dd1a4aa4ad42a5440c0028cc5456a1c0000000014628b8005088b88a04f00114d75c52226000000000000028b3d245aba8265157a2ad1028de000de28a37740800000000000000559208a2a0c180005d2acce31c5000001e82e879ef38f615f3885059aae75642ecf584479add91602ea2744a88d10a1f141158130640bccf1510160200d91223e00c0300c,
0x112d284f1000300001a70002135e8abd792fe000000000004690c000af0d34000000000000000000000000000000002502170eeff4fb19493f279a600025f5dca40000008f40057600064e4ed750000014a000000c0cf083a5901e84a8ac6972700006d4d44b9a50009362e2ba57315c85a4d349690ff1fda690007351e49968eb1d1da937f52609c9926049a180b00000002b90000000000049758c304000002e800000156724d197f800ae200000000000000000000015c05ad6f370002b70001a72587e56dad95ac003f992abfa4a493ad40000000000000000000ad2e44709b7ad159eb300018124ab28fbac958c003f800000248800000fdc968f424878162b90ac418d0abf692073000000475586b000091f57c003454ce8e5332657ea002af55dab956c00000000000000ad7e86d83f9b50006d0fa80000000000000000000003442aa00000000470001f9c8e000bf5f948d00000000000000001320e942898d490005888de4655a00122df8c8a001565c7bf03e8000003ef71c598005587dcfb5f60000012264448790c0011b00046a35d0988990aa4400000000000000000000024200000000000000000000000002fc0014801c90607800073000002410000000016186971a0a800165000002ab8000000000000000155800000000000000000000000026200120419c800dd5544e000aa8002a9800000bf028552110000b2000aa200000550000000ef81f7d60f1f526100153c0000000000000000000000000000000000000000000000173000d0c0d00005153829800000002a6800000a3c2554c0ca000be80000152c000000000010902d8fe31a3f3e900000000000000001610004c00517d817a9415a3ed4900000000000468065a10187d048c000000011f00000000077814c7b06cf9da0800a9151ea35450011eaa20423e6299c6211680f99f2be47160012f8001fc551471918f31e1f1c7700000000543,
0x182b05261cc262b6f4004c14380000000000000000000000001ce3142d304dae35b626394165bc6b4d66ddb1211ae6d675ba980d62dcdb88256dc004bf8224c588838b6c000ff9fe0f8b34fe9001336d4b413000104137cbe4836d2d98003560013740f00036cb3a9b0000000035797a002d92cc97865c005b10016c2d7daeb5b6b000000b56000000000000000000000000000000976d580015a00103800000000002d5000000c42d4c0d0016a00000000000000000000000005a70000000000000000000000000000005a68180025d000734000000000000000000097200205800b4a002d20000000000000000102ad1b0f0012e00000000168800000000000000000000000000000000000000000000004b7596000a55a196c00000000000002d0000b3f67a0480096a0000000000000000000001022ceb5500101c00000000002ce0000000020329a000470002990012d2cdd9a00000000405b326f0004b3000000000000016600000096565cd5596b2a0000000000000000594000a62c9aca962d5000592b23642c7d8eb1a002580e280861201b996a6d49a8a400000000000000000000000000000000004360f5870af0006edcc4af293008000da72e6580030db18e5ac5800000000000000000000000000000000000001628355891b2000dd4ae306002c4000130e54928004da0014b800000000000c752c566c3cadb0c9b0000000000000000000000000000000000000000007f0238001b0000f29829592ada8000146a54758003c80000023f001614000ff954c32c24a900000164800000000d48376162880011b12e3aa54583000088ca86f94e7ee53000000338000000e878c854a569f292c10000008680026b61460600c00728c258430760c7e90c8803f2738fc1a834ec1400000b02002c0000000000000003ee16a519a6aff288ac57e0006e5ffb04afa8f9c9d7c0000000057b00000000000000000003fe,
0x1404000004319d17b4000000009ec000004f4b6a18000000536f60005b2da4bc36827e4faf58000000000000000000000228bd400043aa535cd9c1f01dbd37a0000001c81d49ece775a000000000000000000000179d6c000000294003660001ac2180085e000000a90b02ea174e6000a90005e61262c4f54e56ca0000000000000000000000001255e500027d5198a9c81181a5e4bc6000000a80b82c1b25e200089c005e11c643d3cde085a626ef8000bc9e0bbce3076080001d3000eb013823092749930003d2002710510f6899d5b258582e6ef5dd1f05b1923632eca8924886856c8c871886c50a800000001384000000000000027785377065baa5aeea43e88ebb70a16b4e027870191000bb40000000000000000000bb2001240000003bc004279be4a03ccde643376ec0dd1943baebcdc84cea19031f23c575d38009b6000000000000000000000000123b1e9b4215d34d95aa4d46ac256c20000012716c434004d89af092eb4d62d69d9d28009aa61d8ecd413c9d500ba40ae1513a14c1eed802284e218b5150dd537e291398f620c6f9afb1cba889539224446c6ee9a2224c122119e80004ec76c2248cc6800000ba4000000000017440011d48ab4cc3000442c64648c2747741d15cf35a880f3dceb9b7300000000000000000000000e8b5e630672e5cd300037082ba1001728000c8274398005c95405a9d05c853e87ee3cd253c0000000000000000000000000ae24448666e10cd1b8c41081cd0b8a000000d414e42ee25c38408000000073ec5ee100083e408e809a43ca749a19a124245388fd2b6b484e85d202e7ae0ccf333338002d126673e66c1e99816cf321d83b700002d0120190001bd00132e65024000002df80000000000000000002df0814843d4004c973a6603c1ac83906e0d0002973220c80026400000000000000000000000018b35d4e131e0c4c698a5d420cc430ab3c0029c1d905e0b000,
0x100000000000000000740000000000000000000000000a0f41800000a0b41325649a0600000447386f02816482a0cc57197a26e000001c2a02abe8044677edc4004ff6e09459832f65cb880044565b3fa2236f77c00170aae55aa092800000191e7ebbdc8c39c290d10000000000000000000000000761704fc77991722643c8400320cfb0019031fe3ec7b3e80063cc778eb1c800c718df1b000c6b8d319800c658c4006300000000000000000000000000cb27cc43c5f8ba7c4f78853db16e2cc573d620e2ac533d279e28c4f89b12e24c4788b10e209e400000000000000000000eca056fb6e6daeeca799d20e3c0bcaac880a01dd43f4ff0f8682ab554000000000000000004b3ae758ea9c14fcb7954bb9c3f0f6788cf6570f0000000000000043b770ede1d24f49cb74592a8155879db43902387410e1c11403c9b1290b25001c8265b862c500161ad86e7801001586b0ce180000030be16c2b85000000c2605400807c249f41f80d004015da94e0aa0240200e9de10009611001840000000000000060f0000000000000000307000000000000009dc00306800c1800000000c16000000000000000060a000000000000000030480000000000000001820000000000000000000000000000000000006070000000000000000303000000000000000018140000000000000604c060000000000180b00e0000000000000bff7f800000000002fedfcbf6002fd000bf275000000bf00000000054eed000000000000000000017defb203000002fa8000000019536c000ca6fa000870ca1d980000000000000be6000000000000013e0000010dc000000017c9d9000762000005f16d70d8000000009340000086b3b6760000000000000000000000000000001150000010d000000000c9dd80006d4000005f0bdf7b800000000a98000008673ae750000009300000075e000000005b692c00229000002193ae9d200000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002873cc79713e270000000000000000000000667ccc00000000000000000000000000000000000000000000000000000000000000000000158ab089acd0000000000000000000000000000cca000000000000000000000000000000000000000000000000000000000000000000f2a263c9000000000000000000000000199331e6200000000000000000000000000000000000000000000000000000000000000044b79000000000000000000000019873065fcbd97400000000000000000000000000000000000000000000000000000000000078e00000000000000000000019732dd0dcb59668600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000375000000000000000000000000000000000000000000000000000000000000000000000000002e65ca94cec800000000000000000032c00089595e85e560000000050a00000000000000000000000000017215e22200000000000000000000000000065500000000000000000000000019500000000000000000198440000000000000000000194f293746e7124000000000000000000000000000000000000000004a80000000000000000000f1999bc5788f0c00000000001e1000000001e0800891424000000000000000000000000000000000000000000000000000000000000000003288006e400000000000000000000000000000000000000000000000000000014232825200000000000000000000000000000000000000000000000000000006646bc0000000193c000000000032764d0000032664b,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_Sw : List Nat := [
0x13d100428b55a02e55d55c55b55a0002926745dd00a2e232c4fd44336e3bd0001be03f2f62f82fa2fc2fe0755a10121f91cd2de36d36c3ba05107f00036c22894a9141f24223363ec6e159b00700118b3a03e02ac28124f0050042cf2380315a146d59f1a359b0d523213a59a00c5973053063073080150fd1431504ef59913f0384784773e24760000aa5b56f95b75b95bf5c75d28df5a91144cf0070012dd28124f0050042cf26500091418440540f03a2c02c22c55a10342700070012a843c24f0050042cf26400091418440540903a2c02c359f4ce0810070013b84f032a0050042cf3f400091418440540703a2c159b0313012673002ff0002ca2c86aa59a22a54532b4f85463083073063050000aa6f93341f559932b54622a54512813f1504ef0580380090000aa1e81ea1ec1ee32c32e3303329155971504ef13505803800900f2bd2f82f728817511e3b536844f0004710aa48e94b59322a54500e12813f00900f35235135023f00094b71644f44f5f92df4fb3bb64464364264166764554600037054761554600033b5456145460001f74ef6135460000a93b519d5f83b50100200895472015fb4453be3701115f34345a16012da59a44f5f961d43861c61b00900f4ef5455935dd5fd00098154619d5f83b563f63b6376346675462015fb3be5933705dd1115f343259b5fe2da5995fd00098136754519d5f83b563e63a6366336316675452015fb3705dd1115f34315975fc3295a94ed00098136559327a38a19d5f83b563d63963563263062f6675fa1115f34305935fb32659f6000009813635dd60f5dd0004c460760e5dd0004c260660d5dd0004c04ed4ed5dd0004bf60560a5dd0004bc6046095dd0004ba6036085dd0004b96026075dd0004b76016065dd0004b26006055dd0004b15ff6045dd0004af5fe6025dd0004ac5fd5ff5dd0004ab5fc5fd5dd0004a95fb5fb5dd0004a75fa6196670003735f961866700022f5f86176670000df5f36106670007aa5dd5f86034ed5f36165fa5dd61260c2d503e5f91e505460b41901100900f4ef61a6016005fe5fc0009b7667,
0x13002f951f00737411010f1293c20009142c93002f91bc1841b34e35d40b62a900a0003ba1783b943d2aa00094a43d2f74cf31d18d1fb4e31702433790e40e814e00a0002e52e42521d82800120146096085f95db07f59921a3661622442571ab11301a00343a2ea4181b30dd41623702e60b51f4cf60a56900b13600d55c0083355244590070f829f1c63a20342700a03a000555b1914ce1e700149713a00047647c48a94a0a59148de3391f345940540740940d40f41541741d4226ab60c42816014e00a0002e52e42521d82800120146096085f95db07f59921a3661622442571ab11301a0033b724e1361c439a23600047648a94a0a59148de3391f34594223ed03f1853d800328f60b31d18d1fb4e317024337902b02f01a0033b624d0b113614e00a0002e52e42521d82800120146096085f95db07f59921a36616224425707707e00047c48a94a0a59148de3391f34594223ed03f18500328d60a00a00019c2e52e42521d82de00094a9141853002fd60900a00010643f2e42521d836d00094a9141853002fb60800a0000ef27f27e2521d836c00094a9141853002f95f91d800a0003ba1783b943d2aa00094a9141853002f75db3a91f60120140025a10003041a61a71f71f85db36100094a4593ed03f41f4546e059901a0034392dc2a70a90008de00828b56902e1b31f414a16516748d29b0002923d23e03e600555c00725811537b2ef2ee4210001864054226ab3ed03955b0312382cf4934925694d100555b00003c1862ca40540740940d41503a2c84ce0072e00f829f1d941f0342700814ce00018640740940d4152c803f55b00725412a2842532050001863ce54953b01a4532b406f00014e14c5305374425465990000aa6f91f54fc01a00337741453b6464fc3bc00b00d35648802e55c53755b38655a3de4ca5dd00828d33c0005b55b75b95bd5c55d28de1f155d3cf4bf01a0033b74fc3bc00b00d3564870008de3cf3d700428a28c28f55c0ba1fc01a0033b624d3bc00b00d3564860008de3cf3d300428a28d55b4bd02d01a0034392dc2a700b00d3564850008de3cf,
0x143a1f35b57166fc0a761046d00d5d40035dd00813604a03100c1d61d51d41c01b200a00000f0090d51a21a11b11a00001851bc59c60c00a45a37e3372f03360001be3ce1bc57f5e11cc23a60800094a9141854052fb4591cc2925f900094a9141854052f943902f4120e837924317018917222960001a0035b55a92b51cf16f1762c124b5fd11e14f3b536420f29f4573142fc02e0084391651675690d51361de24c6011d76675470ba12f00022d18503f0051f33d23b733d35d2ec4c615404b01a0033b724e1360d50ba12f36526127b60311e14f3b53ac3893a245914a1f42c23286051d766754700022d18503f0051f33d228f43902e00843a3b74390008de00828c14d5b538e5b515e02e00824e2dc0008de00800528c3d514b5a924e02e00823729b16516756901a0033d00eb0ba12f0008de0080053d21463e04ca00b4ca0230000065316750083ec46d13600b00d4c90235dd0085d400313804a59a00c00700160e30160a2675183004530042ff60c5973053063073080e10e65931432321a32be46d20f3e03893ac0fd1504ef4fc55d42c3645a93623243255e14e53672bd2f82f728817511e3b536800036e4710aa22a47347547647947b47c48148348948a48e71760f0052ad0ec11508f12a00003c4054222c618360e0052ac0ec37b08f28400003c4054222c418160a0052810ec2ef08f25300003c4054222c217f51800524f0ec2ee08f20500003c4054222c017d45301a5184532b406f00014e5305d408f20500524f0043320073741d811010f1290009144052c02c93002ff1bc1b35244251072ab00a00019c60a5240062c660b2de6090121f91cd5d451f07f00094a91443b43f44344b4222c93ec2f66e160d00737411010f1293c40009142c93002fd1bc1841b360b00244322333722100007243b2fa6c21b760a4d61c943e00a00010643f52400623a59936d60800094a91443b4432c93002f82fb5d400737411010f1293c30009142c93002fb1bc1841b359900236e2232f022100007243b2f86c21b55242730300cf00a0000ef27f27e4e336c5f900094a91443f2c9,
0x10240220bd07a11e3b503a0003393d46fe4724744884771f20aa58c11e14f3b516b16d00003f4054700a41f353011c23016008d05907c04a03100c1d61d51d41c002500018506f3011bb45552900a00053016023011c07d1073a61190c61e91441692862604ec40943460120c3211b80d913c1465cf52916432730f43760504c08d03c58c4f804725843945900f61226a32316d05a53b0012102d92972795fa22a5454414f45461504ef5902270e909611a03a14803d55806005f01f2993ae54702a01c58e1111d348446d0375d40035dd00813604a03100c1d61d51d41c00090d56075f324a0555fd0002271853d448b0a561314e2245e100a0002e52e42521d82800120146096085f95db00f0009141853ce43a3006125a10003f92c61f807f0022712221cc00094a03f3ed4224052f82fa43a06e3014f822a54532b4f84f65460000aa33033233432e1f559024e02e0080e80e407e07756901a00311f1131ab02f02b0008de0080033db3e958f0b102e0e80e415417456901a00311f02b0524332ca03308e60022c04b04009b43640b04211854760300b13604a03100c1d61d51d41c000900d55c0080891223ad5fc16336a6021643276050001852270dd0a51e958e29901f0613ae0555fd5470002270dd0a51f13d45580b11300d502e55838e3ef07b2910e401a3cd1eb15e2cc02f02b0001850033db3d558d0b102e0e80e415417456901a00311f02b0524332ca0450460d405e60022c04b04009b43640b06a06907806754760300b13604a03100c1d61d51d41c000900d55c0080891223ad5fc16336a60216432760500018506f2270dd0a53391b358c1504ef33c2bd2f82f72880003ce1f21f45b554327a5435fa1d766754700047022d51901a1eb2cc2b51cf16f1762c124b5fd22c1131ab2572441621ad17d2024ed04b0402ec35d33d36526127b60300b3b73352701a33ab2332285fc19d5f81c14b03bf2ae5905194cb1434ff58f44558e3be58d37058c1115f327929716b5fa2a62cb2d815304725846d00d5d40035dd0080d513654760704a03100c1d61d51d41c0058000185,
0x151151050f48827a5fa00022a22c3cf4055ea61a11e3b50f726a13e0e100045843b47048f0aa3393ba01201414e19c1060ef17800f3ba00007207444a9142c918330061900215c10761744900a0002e315d11061800f00007207444a9142c91833001ba3ba6143ba36c36d28000094a0741bd61801201465765650a65500a00000094a9142c91b21b41b606f2fc1833001ba1bc61711e3b50920c613e0e100048f48045844b0aa3396120053161d909012b00003c03e40b40c1815560051320811020de00003c03e41140617d4f000700154f3b84f032a43b00091403e2c155300700154f27d12b21d03405c0de19a1b600515a09112300091403e40b4114082c755200539e4900911df00003c03e40b40c2c555003100c04a1d61d51d41c000091403e18554f1115f336a55060224a47c5fd0000e02255111115f33275566053b15536030000e02235101115f33ad47b5fc36b4814ed0000e022150f1115f336a54f6023b15526030000e021f48819d5f833f3e53e43e338a0003ce22822a22c5eb4871d727a5fa66754719d5f80410a500040543b21e2202222242265ea35600b29a3560000080065126563cf48602e48848748600029228a65750e01a51151050f50e00014e5132e414e2a160c00a0002e52e42521d82800121f96096085f95db03e2d507f04725846d00d5d40035dd0081366120090d500003f18543a43c43e45245961600a61420861531a2bb20c1bf03004d0b61050025a100003e3041a61a71f71f846d00d5d40035dd0080d51362d536100003f18543a43c43e4524596e061236107f4f804725846d1665d40035dd00813643945903e27105a2546120090d500003f18543a4593ce6150120140752de00094a0742f62f82fa2fe1bd6140750120143462c62215e100012500094a07443b2f63ce2f82fa06f5cf1504ef2f94d43813e84ea2264074325fe25032f32e32d2e158c4b14305fb4044315fc30f4376055302972795fa03a0360530c22993ae1115f324a0555fd54700033903f06f32c32e33033233443a4052270e01bb3d458e1504ef32b54606106005f05d,
0x102021238b3e62015fb47d2a55fe3e72285fc3e924c6015916352c124b5fd27a5fa1d36070000e122a47748761b48708950119d5f83e53e43e338a27a5fa0000e122a22c2286351111c15f324a0130e611b40554703605d5fd00094a1f40a75ba0dc4404776344350876021115005f30004177410dc36c22963301a2e62b12e91ea00014e52651760e5ac1360001866aa00903f60a00a37e3372f03360001be1bc1ba57f5af5902c80e23950e33ff0f70cd0261504ef16d16b14507411710e02402218f05b11e3b50004054703cf1f047847a4884740a40aa5ae11e3303b516b23113d19000048f4703ec0093cf1f15ad0072ad3012ac26728130024f2ff0001866aa18403f5ac00725811537b2ef2ee04700500421c53b0012cf26661b0635d40030150009142c94054233ed5ab55b00119100513a53e04a4531e738b5530203bf1115f32d95fa3b36072120002292c95eb60859100700160e30160a2675181e730000091440542218417c6aa53e13a59a4ce1e700100c00091442240540740d4094152c846f01a1eb15e31046a17640511b25f24b5fd11324133e1ad4ba15928f2024ed02f31346f1894b61493422296001c154746d1bc5d40035dd0080380003ec1f10a70e122b4ff01a11f31346f18917222c11324133e1ad17d04b35c53e36526146d1bc5d40035dd0080380003ec1f10a75f65fe60422d44511e3b52d813d0007165d20aa48f3be2100da2e40030892d95fa1115015f33b32906070000093ec22737019d5f83bb4fa4f96674ff5ae4455ad3be5ac3705ab1115f32795915fa2a65af0d00111bc6070002fe1ba1843343ec3cf2c81f02266320021794292bc0000720093ec4590701bb63127d05a12a03100c2dd2a83b80009144042c81836300072e028425320505a0001864042c818203f62f0070011362ad3012ac26728130024f2ff0051e541c3442451910009143cf0093ec4044232c961d0e62c926a00094a72e1f46f822a43b50e3b32906071112ae5f30003ec36a0dc22748550e48500029265761c48600d2e400350e0085690003cf8de00861b19d5f80a5210,
0x132d2e100003f47744132c32e3303323340ab32b30f13c0d91613b20681bf2f600a08306609d03910128506101324a04c0ca05911c23007101b36b05e08407615b22e0c31504ef32b54659106005f01f2992da5fd02a01c3553294ed08e0332ca32611e3b50193af60060554700003f43b4051be0e00db18530122b0711bc3390a63e70aa5f960f2df6675192341dd2015fb2332285fc2c124b5fd2112a55fe28e3695ff1722296001de24c6012fb3b06022c232860517d2024ed2351d36076390009143ce7174590aa0e15db53029742f13d1535ab0582e046d00d5d40035dd0080d51362cb2a66071115f32d935648850f5105115db5fa5470001be18503f40533943b3010711bc3e70aa1f30e05915910880002c94225eb22948500a2f61bf0d90e330f3b208306609d03963400e32b54606b10128505524a2992da5fd04c0ca05903c08607d11c23007236b3553294ed05e08407604609e0c415b22e0523af2ca32660011e3b513d1530472584856386672cb2a66071115f33271646055470001be18503f3393010711bc3e70aa1f30e02275db0120146096085f95db00f0009141852fe30063b0022a160c0062235e100028022134600094a1853ce45943b2ff63a2341d36076355010009143ce45922c0e16390070012e008212b1cf0652440de2430052d213a59a00c00091440a41042241e0382c855b0070d508212b1cf0652440de2430052d213a55b00159a00c01500091440a41042241e3ed4058df44528d44522960027b6032024ed1772351d360711e4463b56375192332285fc2112a55fe1de24c6011dd2015fb0000e122d1f155d0635d400319055d32432542c36461b33c1750380004714754794814731f10a563711e3b518946e1752f800047147c0aa1ed63611e3b517628b1752f70004764710aa1eb59f11e3b51763df1752880004764710aa1e95904425465900000aa32e3303321f551800700112a28408f00551859f54f4531e755300091442203a40540903e47d46f21238b3e62015fb47d2a55fe3e72285fc3e924c60159127a5fa1d36070000e191422950146f,
0x143d00a0006183b943d2a900094a0741ba1b42f75d20120141cc5d200231a14e19c1060ef17800a45b61803e37e3372f033600040507243a07457f63518014336f6350005b50ab1f46f86442503ff5431504ef2bd2f82f72880000ab5b51f46f81f263502050163500022a0e122c64311e3b52a417d2024ed1d12332285fc0006fc7130aa0e122d64200a00061803e1a21a110d00213717a0001ba06e0724585840746411115f32d961a5fa24a01619d5f81d766754751151050f4885fd0003cf22640540a22a0e037b00711537b2ef2ee00018618456663f01a45241b4cb0101f227a5fa1c225f24b5fd38c32860522c11324125a2d628f2024ed04b35c46542648027b60346d00d5d40035dd00809f1b210d2341d360700022b0711bb0e15d901a1eb15e31018c45111241a46d4195d40035dd0081b200a1a21a110d13717a2000024d363e00061800094a43b0744584404538de3e64cb5d94cb00040591442254951a00751a54f12a28425320500091440542254903e5d95af3dd5d91250001be43b4531bc3e606f63e2df6670e663500094a1f43380e122822a63d50e2790412d95fa0001f494a6f843b0dd6390072e019e2561ee15b15f0fc0001864084112c803f63802e38e3ef00029228a28c65d60902e1b314a21326235b00029228a3e63da00560822a54550c50b00a0003333c83c73c64f154600094a3011bc3380aa1f43363303321e95f922a5454404f34f25460003380aa3363303321f14fc44054622a54518313e2cb2a660734f0451504ef51814803d0e909603a06005f01f2992da5fd02a01c3553294ed08e0332ca3266005470004223380aa1f20db0a532b4040480210704e801804d19f16716502e0081b31f414a5f95690d500b13616658d00a08306609d03910128506104c0ca05911c23007101b36b05e08407615b22e0c31504ef4fc16d32306005f01f02a01c3553294ed08e0332ca32611e32b2992da01324a5fd3053063073083933b50f726a0193af6005fc54700003f43b4051be3ce0e00db47018542230122b0711bc3395911504ef25d18814f25032f32e,
0x10009140093ec0aa4711ba22d1bc1840a762e00a11606631c04c42805e31d0001be1ba1bc44045444607560c42c00311324125a2d621a2a417d2024ed02f3133824d81fb2a231018c2001a827711e3b561e60c1b200909f21801201414e1f71a71a63043221dd2015fb2332285fc2112a55fe1de24c6011504ef38a3e551826127b60363617222960064359f5904875d91115f32792975fa2a62cb54760700a0006181a21a11b11a010d57300200600e0000090aa47148e06e33907462d01a1eb15e00014e14814651942c5ac19146f2323242be42c20f36447d0ec63f0011431751a33250004711843ec9144224734754794811f30a561e60f1dd2015fb2332285fc4872112a55fe28e3695ff1722296001de24c6012fb3b06022c232860517d2024ed6431c14bb1115f32792975fa2a62cb5476074af0000aa47148e33945957361427357329222149a3492d35af0001b02a012500094a43b43f3d206f5bf11e3b51770fd0ec63f00154f0541e505a5bf2351d36071751431504ef38a55d51826127b60363617222960059f5902c124b5fd4461d766754751900022d03b4045dc11e3b53654721752bd0004714840aa1ef5180354e75fb3e419d5f81d766754751151050f48800022640741822a0e04b064355d00022a1f10e13e506d3b16031115f319d5f81d766754751151050f48800022641822a0dc0e03e403100c61e43c5530009142c803e2c61813e30ce03100c55055300700155601624a5fd0c54e940710e3873572e75475fe0e754f02003800003c0a71f10090db2292c818203e2c614938b5184f762d62e5460000aa1f538a1504ef14355d2bd5dc11e3b536230963d51835035135260f4b02971dd2015fb2332285fc2112a55fe28e3695ff1de24c6012fb3b06022c232860517d2024ed2351d360763617222960059f5904871d766754719d5f838b3e53e43e338a00094a40443a22622a0aa4715eb6460051390a008f20500003c40503e41617d64500505c03408f25300003c40503e40817f53d1504ef28c16f18847547453d2d747322700045540b47747d48548b1f00ab,
0x15470007344772992995470004767354044045470007324755455985470004747334b14b15470007304734ef59654700047273129729754700072e4713b559254700047072f22a22a54500033432c32e33233033833619d19d5f800021e22222a22622822022422c1501504ef0001ea1f01ec1f41e81ee1f21111115f30000e00dc0da11e11e3b50000aa0a40a666b03100c27d2dd2a800700154f53255300091441f03e41c18041417c2c866a4354b805717b5470876021115010585f30002291f30a70dc4176694090b01444eb03b6015470002290db1f30a74156680051390a01020de00003c41103e41617d65700521f1c609012b00003c40b03e41c18153303100c2fd29e2fe1ac00539f0c10650ce55300091441f03e41c2c841417f53200a5335323dc0001be1ba1b641c1b859762e30f0741463b20296055470001f30a70db22941d55d2351d360764300048f22a0e155b19d5f81d766754751151050f48800022622a2280e037e1111c25f327942f0415fa00072f43b07522b33700a33837e3372f03360001be4041ba57f50022a5454414f55460000aa33233832c33032e1f34fb2e400318a0da4980000096c22ff47900a11606605304c08d05e0d40001ba1bc1be44144745506f4456431c100022c36e0e12c164644516f1761701890fd1771621ad0035d406362e6550581504ef55d51826127b60363659f5901255af62d60c0001a82772c124b5fd21a2a417d2024ed1fb2a217222960011e3b555b63d5932351d360738a5004fb2ae3bb1c12df1d76675474790001ba1bc0090aa47122d65654f13600091400918565500a1074252954e41de24c60114242429436328e3695ff0302731941d12332285fc3bd4cf1e23aa1dd2015fb62d2351d36071255af0003093620e61c12df1d766754738a00094a0090aa4711ba22d1bc0a555b1915ac0050040ec63f00155b16f1761701891621ad08f51a0fd1771504ef55d51826127b60363659f5906461255af62d2351d360760c0001a82772c124b5fd21a2a417d2024ed1fb2a21722296000e600f38a3701c12df1d7667547479,
0x11ef5fa62554600032f1ef5f862454600032d1ef5f76235460000aa3311ed5f662254600032f1ed5f562154600032d1ed5f46205460000aa32f1eb5f361f54600032d1eb4f14f15460000aa32d1e91d31d36070006090e15f25f76070000dd74c6082a62a660700074c0db3b33b36070006080db5f15f660600074a0db4ed5f56060006060db2022024ed0006050e15f05f44ed0000dd7486043293294ed0007480db36b36b4ed0006040db3283286050006020e14374376050000dd7473273276050000dd6033b23b26050000db7476035ef5f26040000dd74460027b27b6030005ff0e14364366030000dd7425fe5ee5f16030007420db3b13b16030005fe0db3b03b06020005fc0e15ed5f06020000dd74136a36a6020000dd5fd4354356020000db7415fd24c24c6010005fa0e14344346010000dd73f4ec4ec6010000dd5fb4eb4eb6010000db73f5fb2292296000005f70e14334336000000dd5f673a32632660000073a0db3af3af6000005f60db3693695ff0005f40e15ec5ef5ff0000dd7395b15ee5ff0000dd5f55aa5ed5ff0000db5f57392a52a55fe0005f20e14324325fe0000dd7374ea4ea5fe0000dd5f34e94e95fe0000db7375f324b24b5fd0005f10e13ae3ae5fd0000dd5f07342da2da5fd0007340db24a24a5fd0005f00db2282285fc0005ee0e14314315fc0000dd7333ad3ad5fc0000dd5ef4e84e85fc0000db5ef7332012015fb0005ec0e14304305fb0000dd7314e74e75fb0000dd5ed5a85ec5fb0000db5ed73127a27a5fa0005ea0e12792795fa0000dd72f2d92d95fa0000dd5eb42f42f5fa0000db72f5eb5a65b154700074c48f2cb2cb54700048e74d5a55aa54700048c74b4ba4ba54700074848b35535554700048a74930f30f5470007464895a25a854700048874759e5a654700048674559d5a554700074248540b40b5470004847434b84b854700074048340940954700073e48159c5a254700048073f4b64b654700073a47d2ca2ca54700047c73b59859e54700073847b59659d54700047a73940740754700073647959259c547000478737405405,
0x12a511e3ae2fa3b20291ac2fe0640d30fa40313a2670002c814922940b18417f03b2c547807533971662711132d35025040246d2b45dd32e3516062e123f32f35236f66b13e5a53b362544f54520111e3ae2fa4e807b60940f38d00b00d64b02e64e64d0b12a703f3340ba0002c814922940b18417f5ef2c541d47847a0753397163360086266340611110240220d160618f05b1450745a25ef02955d1862f300a0001b045e1da14b0210263d73600a20a745c4230fe0e240424a00094a22940b0dc0db47441d47847a0753393d43d20a762500515a05c0340c106500700154f3e35520009142c840b41141f18203e17c40862411e1c25f10d60000754580dc22b62302e3f31b54c816516700029228a3e83d200562201a11f37522b40e02f02b00014e3d13db0036210b102e3ee38d40f01a0032e62b11ea26e1b014b0210480241110c305f01f4042da01609008260608e09a0335453ad00b00d6080085691791551e61c70293b200521e0f803100c27d2dd2a855338224604604559832602754700400903b4eb0002290750dd8de1bb03e3390a51f218362001a3d12b22e94c51c408c00014e3e63d83e200561f54336f0b80001f44703363ce0ab60764738a0000751f56064fe26a38a63900094a43b0dd6f860561b5e109f1795af0001be1bc07557f60422433861800094a40443a1bd60300521e0f810214100003c03e41141418354700521e0f866810214100700154f53300405801622855d02736900022903e1f30a717c17e0db1d71d76675470000e022d2df2df66700036f22d3bb3bb66700036b22d60264066700036d22b4fa4fa66700036b22b54663c6670000e022936d4f94f966700036b2294424425460003351f54f74f754600032f1f54f64f654600032d1f54414415460001f30aa3374f54f55460003351f360162c5460003331f360062b5460003311f35ff62a54600032f1f34f44f454600032d1f34404405460000aa1f13355fe6295460003331f15fd6285460003311f14f34f354600032f1f14f24f254600032d1f15fc6275460000aa3331ef5fb626546000331,
0x100f0091f22791c22345f225f3ae13f59e40c38c4371c13e511e2d93b55f73b35a563c11132d32e4f72e132f60100033633233032e32c3350ab64046d00d5d40035dd00803833028d14c5fe00033548f1f163c0e603e4d91493af0193694f70003383350db44663961b6074f70383305fe0003363354701f15f71115fc5f74400001f41ec1e81ea32d62c00a25b1b21a21a11b11a00001be4233ed59c62b02e0082374160dd23639a1c407e07700b2ce0a908004e0000048de3d83e03e914755e5b507e07701a0032b21131ab00b3593581c40000048de3d83e951c48d0ce03100c5590fb0c70fa0d355e2d000700154f02019818b1390871140a606408113203537e36f00022a0e05fc5ec5f403b0053d00b118402e00823723631148d29b01a0030153d02b208c0bf0dd0eb0d200000568e69669e2c95590b135902e00823729b23655931101a0030893d00eb1632b21c408c17c0005fc5ec5f400522736f11132d25032e2e132f36f0001f432c32e3303323343360ab62a0122181f81f71a71a63040003023ed4236e062900b00d5a924d01a2cc42c0030008de0083d514814c14662801a2e62b11ea00014e14851762707b6090082a70b100b09812f0ba0008de0083d53d21495620ec04700003b03f56744f0070012850f344f2ad1232ac1df21d0cc0f010156200003b91445822940b1f43386250070f821e03b4eb5330040293b203405c0174e808a0a60645aa11e5013b31960e600f0d62120ec63f00154f00003b91445822940b1f433803e5620312fd29e03b4eb0fa1cb09c0174e85620d30645aa11e5013b31960e600f0d621213a59a00c00003b9144582291f43382c844f1963b311e3ae2fa0e600f0206256232a144f13a2673b20291ac2fe6060002c814922940b18417f03b2c54780756262a144f13a2670e16270002c814922940b18417f03b2c547807533962546d00d2b45dd0081791b200a00000f00903f3340ba25b1a21a11b11a000014942307559c44f11132d35033032e3516062e123f32f35236f66b13e5a53b362544f5452011301c31fc0ba62601705c034596,
0x144444c4474554410743014c64c615402e0082fc31416516756904b6283775bc00b4c22e10035620008de3e33d50083d23de4c504b04042c2cc00014e3e33d51480032e166b2e103308e05b18f00047d47a32c1e947803100c0b41b61031b70db00515a05c0340ce5530009143e240841941103e17f37400737410f1290009141bc1b317c18218430022a2c91f227964322a2c15190000e147047701a0030110f428322d2e94c504e39c0003e23e800540f0b102e0083ee38d40f56962700326e0008de0083d30034761114774764780001f21f41f01ea5d24b766b0b85434f44f63b52d903d1480260cd5453ad0003360dd3ce48b32f4410b85434403b52d91d362c4415f44f10003360dd3ce48532d41666b64006a1b936840219d4160003361f20dd3ed3e24853e848b33833233032e32c4b50b85434403b52d91d362c4415f44f10003360dd3ce47d32d4b41110240225453ad63c11710e5924ea4f70bd07a4ef4e70f10b059c4ec66b64006a1b919d0003361f20dd3e24853e848b48f33833233032e32c41602e2374160dd23639a1c41f31fd1400003d83e029228a0033d414732e04b04009b5ee39910416c0050a61144b45b142c5621224e82cc0552da29855600405a53b0013532d94064ea32e00b0da2e400308916621042f36f4355a85aa37e4fa0510003361f20e00dd1bc30091422832f01a2e848d3310e058f1031131ab00b0da2e400300d55e36f5a808917c5aa16343507232940d0c106500505c03400754f5474b74ec4f000405a53b00121042f3532d94b532f5944e74b23ad0000dd91436d22718032e0054203905a00c80c066a5a73274b74ec32e00405a53b0013532d940d32907258f00b0da2e400321042f00d08936f4355a85aa0523260000dd91436d22718073a32f0b102e0080e80e415417456901a11f22c04009b5ee3991040df0050a608a4b45b102f02b0523264b56575a436a00b0da2e400321042f00d08936f4355a85aa0000dd03c36d22703e17d32e00516945603b4eb0040a608a0645aa1020de02732611e50100091417d0da73a22932d5e81614cb,
0x142f11e47717514308f12a3af5980330c41030e00001f31832c90393da22b0a566703100c0b45521b70db1730c800515a6675530090008de1493d440b41141941f40818403e3e266c19b0b462416c00700164d5535520091cb09c03405c64e0008de1493d440b41141941f40818403e3e203b6670b419b0df0e70008de1494191843e203b17d64e0f321d08203100c2dd0009143d440b2c02c603b2c218364d04725854f0009143ed42318564b54520101804802104406c08b0001f333922b0a50db3010714096475b53b60008de00814d5f75b50110981651675a00003d80083d214a0055e801a3342e62b11c53591ea0ff0003d83d20095c430f03d03c32901b00033922b0dd0a54545bc66b01c08603c4fb6004405ff4f407d30f32911e32801b07c0590000aa0e01f330122b06f41e58430f08603c4fb26b0925840a72c80e20cd02607d32901b07c0590c10650055c445512e10c00400909f05c03408b1110240225453ad0b211710e5924ea38a18f05b5965b10f10b059c4ec01201414e19c1060ef1780020060100b51f10495aa00017f1bb22b0740dd0aa0a73d95a44fb18104562c5ff4f41110c30335983260192af3332b04b45a418d38a01000091417f1bb3da3e222b0740dd0a50aa1ea5a72b006906a1110be0931180f20424b85ee0320ee09537406c0440184e807608405a2531cc22204142f01201414e19c1060ef1781ca0020060100d400091417f1bb3e258a22b0740dd0a51f41ea4475a401a0030110980ba12f1c408c0003d814a14c3d20055a06042240001be43a1bc0755645980450463260190000dd22b0a53394464b411102a07101c30f32907255e0930424b85ee09b2e132e1630085694785965b14b409a03359832605202b02f01a2511ae0e700754f3e314d49117c56400b0da2e400321042f00d08936f4355a85aa00033669717e18218603e1f20dd1f40a522759e0cf01201423c12600a0006181420b500094a0740713001b21b81ba2f62fc2fe44459418d0d44450001be3da4474554411bc06f4f61db0ed4456180000024dc0dc10800094a3e140f417,
0x114c00018548f3380ab67c13d15332b5a53b366b00042240a0db3380a60aa53c4fc1e81582c80e226b09211102402211710e53c0bd07a0f11440b000041544b4804744784723380a757000b16716526d3eb57000000800629228a3da3d23de3d167b02e3ed3ec26d00b56a00000800629228a3da3de3d128c57002e2fc31421335b00029228a3da3de28c00556a0071af1ee15b15f0fc00018641140818418203f5655a811e1c20281be00058022b0da07551b6093f241549556a07b0f338f00b6080085690da2e400301126f3443f415557039056551b0001846ab17d2c13e267a0a935c04b02e00850550350201a3712511ae0e701126f00018417d2c13e22c851b19851b54f0003d09144061856795472ad00003c4142c64111836780075564f016967200003c18641440640c41118440b17e18267754520101802602100022b3390db0a743f67601201414e4a10ef00a00061804c0ca00094a0714551b80742fc1b22f61b63006dc67559224b02c0e20fe00022b3390db0a74436744ef27a02805007300022b3390db0a743d6735624761302cc2e10031e10ee15101201427e45600030094a44144f8de0712fc2f62fa0031b752201201400f1f508405e4e30003009141bc1844472c90712fc2f62fa3da1b352107909d06601201427e00030094a4410712fc2f62fa3d41b745600752252145600018618218455967261931f63000091430040444a07418367159c22901e0920c600022b3390db0a744b6703b52d911e2790b866d66e00623b5e400e14307d0590001f340459d3e841e22b0a43393010da66f0021c211e42f2211f200007222b6c20da0705eb66e5640006030100022710415842790001f340441e22b3010700aa5ea66d30f08603c66b0b83b52d932901b0ca16000a1216182a110715c01e4eb14203004d0184e80bb0b50495aa11e5f223410d00094a5b459d3e85ce22b0a43396dc0da0715e418d08407661905800a10715c01e4eb1c927502c4e903004d0184e80b61050285a80025640064f60004b45bc4fb5e46004405ff4f40132da40401f06b090082603010041,
0x102c2f92265924ea4e92df5af00022323b35648850f51051168742f01201457936d6185d717a13720034a27425d1884cf28a1e84ef4e70026060065bf13518e0b83b52d925c1d25453ad38a0003d20e00dd4771f543f5af00019c2232c600094a1bc43b0712fd36d00a00036d10643f43e00094a0741b21b42fb5d700a3d628000f00918a1b01f01da35f3490003d207443f0711b21b42ff57901201423b3462c623a2235e100000094a1bc43b2f60712f84043ce5410070f829f21731e33a2604eb4712a359c4ec1c63a23fe4df3dd5415e75a23270652440a03a05795d733b68417a1372d63e142e40936a68646d5d40035dd1e008f53b23b63f00167e0091f63a928c22730f3290726851643b25f732e16300856908900b5c417c09836f4355a85aa4460120143462c623a2230020061255e100021042f61813560618e0b83b52d938a34a49b0003d20dd1f55846c822768700737d54f2072872200cc0f01330052d20009143ed40a40503841e56703e6860072072202564d00cc0f013300567f0012420009143ed40a40503841e1844104181b34182ea02e00824e24d2dc0008de3e600800314b39a1b34182ea01a0031131ab02e00823639a48d07e0770008de3e63d800400328a14c1463e968500a20e20d0001be1bc1b21b41ba59868420d2d628c22730f32907255e36f5a81634356285625f700a2ba4263882d74b85ee09b4c50895c417c5aa2604eb0020061255af00061813560618c18e0b83b52d938a13717a0003d20dd1f55842273d54464466430000ab22a0e16831504885101224e80162da11e50f5112df00040a22a0da7343d30e068201a0035f722d28235a04e39c00b1684760003d38de3e83da00868101a1eb15e31011324102f3130003e83da14e3d400968000714112b1cf0652440de24300018640a41041e18403f67f24425754f0003e891441e18567e00f0090d50e638a67c00018522a48f36e33867d00a19f11606609d11b03004d1bb05e0841490001be1bc07173573b7493d36dc6ce7326c836f4fe28d46d00d5d40035dd0086554b714f54f0090d54fe3e2,
0x103d68c66b68920018c0000711f40aa1bb00841e48b3d51476c44763df4fb6005825ff4a711128b46a2af3df1762b01a827727c1c818c0001f40aa1bb3d54414760a76891a84e23df33311102a60702d4ef4e768a5965b168905901201414e18620018c19c1060ef00f0542d226803d40936a11e47717554361b09f24a40407d01c0000711f40aa1bb00841e48b3d51476c44763360a568c6090080a907e0771600ca03c07b00b00d09f08c1c41f10b50a20af0d12af27c1c818c0000711f41bb0086dc3d51470a571347a1ed68a6090080a907e0771600ca03c07b00b00d09f0eb0dd1db0c90970b90f92b027c1c818c0000711f41bb0086dc3d51470a57134821ef68968900d0384f35fd0000710aa1bb0083d55156c44723360a55cf1f16074006440b86070004701f44043ce0ab68855e1aa02d2f11050731f10b50a20a71db0c90970a81600ca03c08607d4fb11102402268a09f05905b5965b105740936a0cd0265453ad26b0922190502c80e211710e5924ea0bd07a4ef4e70f10b059c4ec66b6880000060dd4771f43011bc1bb0710086c441e48b3d51470aa68b4fc03c0ca1600ae08607155e1aa02d2890b20b30008de1bb07141e6dc48b1470aa0a75b65be5c632e33232c3301f168a55e1aa2f11050732250bd09f1f10b50a20af18f5965b11db0c90970b915240936a1600ca05903c5f900f02511102a6894ef4e702d0e909603a0ae03d05f06001f07d01c0000060dd4771f43011bc1bb0710086c441e48b3d51470aa0a568860900856903807e07707107b00b1aa2f11056884fc0000064721bb0710086c43d55150aa0a55cf3303323361f16892892b92722250730004721bb0716c40a51f133943d6880d91bf2f613c1610004881bb0710a51f13393e73010071c71c621f03405c08113200018618440640841441c03b30000513a42100003c03e5676ab4222670311383012673002ff0002ca3ed6aa68766a5563a104763f0010e765561d0090632b461b0008de4043cf40c41441c14940b41f4236865a513d1532a60880000dd2290a51f34225e71b035f2690174e8150,
0x13f14c12036285625f74c51651675690008de3d53db3e30080053d238e00a1200c90970b90b30eb0dd1420b50a20af0b208c1c462806101f40424a0b102e00868c3ef38e0000105695f700b00d58f0635d400303819013d5a53b30c30335983af07101c30f36b68d0000710a53390db22b1f11ba1bc1b21b468e0492943632a55960000a53390db22b47b68d04f39442d24c4090000a53390db22b4833ef5a25ef06813c0d91bf2bb00a1420b50a20af0b231123616114a1f400b0635d400319013d5a53b300d03807b3ef06101f40424a0000710a51be3390db22b1f11b41bc1ba1b247a28f38e5a25ef06813c0d91bf20c00a1200c90970b90b329b23716114a1b300b0635d400319013d5a53b300d03807b38e06101f40424a0000710a51be3390db22b1f11b41bc1ba1b248229168c02e00823729b0b30b909740924c04f0c90bc2363110b20af0a25962a50490b50bb00b00d58f0c30335983af07101c30f36b5690635d400303819013d5a53b30000710a53390db22b1f128c1b368a5452010180480210000a53390db22b5b943f2d24fc0ae03d0e909603a40424a11146846a46907d01c30f36b11e5a80280e600f0542d21a92970732250001f40aa0a541e43d1ea4720e05b75720732250bd4ef0e61a94e70285a811e4771752883af59803308e0001f40a594a43d1e946a11e4e74ef2250735f901257214e3473fb3fa17861800f0542d218620018c0e90960bd3af59803308e11102a3de03a0ae03d47717554361b09f02d0f546a05f06001f07d01c0000711f40aa1bb3d50a547700841e48b14758260900856907e07707107b00b00d1aa2892250734fc4f35fd5820000aa8de3d50a56ff00841e5cf3360e051543d1f13de1504885100283403de32427a01d32811e4e74ef50f5112df0000a541e0e043d1f147358237e3403de3240281e23aa4fc0e909603a27a4ef60702d0ae03d11102a05f08e0335983af06001f01d32811e68b00d01201414e19c1060ef26861800f0542d218620018c47717554361b09f07d01c0000711f40aa1bb3d50a547700841e48b1476c446a0ae,
0x10ab1f50db22706f1b554200a3823390001be1bc3db1b21b61b858a4ed00a18c1370001be1bc3d51b21b61b85844ba2675d15425ea4ba4ed63f00154f14f68700c0582905f13e433d2d74b83b10fd4b753a28b18840424a14c5a53b311e62a0000e022a0ab1f463c25063c0000ab48f1f153a69562c53a2a359c4ec46b46c2265924ea3073083064000a542f37e6946440b83b52d900022a0e00ab1f40dd62a64062a0000ab32c3303321f432e33669503100c26623826526421c00500408f53b00168855300908914f54321042f0b83b52d90000ab1f40dd22769409a03359832605202b02f11102a01c30f32907255e16301a0035f739a1643b200b00d36f4355a85620be0930424b85ee09b4c55585c417c5aa1224e82604eb46a16e22566b0500730e600f0091a938a4ef4e700022a8de43d0dd4072270aa44644605f06001f4042da0550008de0dd2271f40a51e81f23d45580726851643b25f732e16300856900b5c417c1224e803736f4355a85aa32930f01c02a1115580008de0dd2271f40a51e81f21ec1ee3d44462da05544640443f1224e80000e00dd2275841f569300a1b21a21a11b11a00001be3ed1bc59c4cb4cb1f22791c22345f225f3ae38c43711e5a802800094a8de3e643d0da22b6924ef27a0282250730000a53390db22b5b743d69106609d09400a0006182ab0120145d268f5d700007194a4410743001b21b42f82fe69001201419c17800094a3002f82fa2fe1bb68f32c1cd62b42a00a25b1a21a11b11a02a10000711be45542345907568e46d00d5d40035dd0080d565564b0009144233d318568c2171441e931e2950000710a53391f330158e4807094df1463fe4df13c0d90000710a53391f330159648845368a61801014b68e19f68c03004d2d207038e06101f40424a0be0424b83b100b00d58f0635d400303819013d5a53b30c30335983af07101c30f36b0000710a53390db22b1f13b61c408c0b20af0a20b50bb68d00b00d07707e07101c30f36b01a3b624d0b10635d400319013d5a53b303868a0000710a53390db22b1f11b368c02e0080e841202f,
0x123a2922234cf28a1e84ef4e700260600613512518e0b83b52d937e42602c2f92265924ea4e911e5410000ab1f53e98de0da57e5355351f227968342b4770000ab1f50e15412922235414cf28a1e84ef4e70020061255e100061813560635618e0b83b52d948850f51051142642f11e0000ab1f53ce0da0e05426290140885f137e42601325d18840424a3ae22818700200610d4cb00061813560625e14c5a53b30000ab1f53ed0db37000a5d11f01da54220a2a025c1d254520112238e05522809b3b000b58f05236900200610d4cb00046d00d5d40035dd00808945a61813560625e14c5a53b311e5f03820723700000ab1f52274266851643b200b00d5695f745a55e36f5a808917c5aa1634350002273e90dd38238842646400a0830666931dc2d628c22730f3290020061255af0006181356065d118e0b83b52d92d74b85ee09b4c50552da40443f1224e82604eb11e27933f61b08945a3280000ab1f52276043700315ab26763f68700c23826526421c00500408f53b54161818e0b83b52d955337000126935f1b025c1d25453ad49c4d53813e84e92f92265924ea2163a52c024959832605202b02f00b67e0091f63a928c22730f32907255e36f5a817c5aa1634356285620c26931224e811e27933f3b35a514c25e10d1b246d00d5d40035dd0085f700200638261b09f45a01201414e60619c1060ef1781350000ab1f52271bb5d10071411d941f0342700de24300018640940d41018403f3705d400308906337000022700945a3b52d911e27933f5d10b818e12545a0000ab1f52271bb06f3ce38225c2d326927033554f53868700c0091e03a318c25d18840424a2162d43822c02495983af1f63a825a28c22730f36b2181871b225e14c5a53b301201414e60619c1060ef1781351d254520112238e05522809b3b000b00d58f0635d400309f2905f10523690723280000ab1f52271bb06f0db5d12671e767f63f0010009146ab40a41041e42218453836f24c40942e3e14db3da27a4ef1e828a31b1ef2a55965e25384d73d700b00d58f0635d40030892905f1052369072328000,
0x119c1060ef17813543f37e42601325d18840424a2282235410000ab1f543b0712f001a37741433a31e21703b4eb4712a359c4ec3cf4bf3814d549c0c54e92f92265924ea1132413363bc55a2b92722150355a837e42604142f01201414e60619c1060ef17813528a1e84ef4e711e43f29a61c0082e400361b54254128c0000ab1f543b0710da22318825d2f028a1e84ef4e740468235f01201423b35648850f51051136d23a2923f92230882a637e42604142f11e0ff62711324133648600d2e400361c00828c5423b35a514c25e10d3a90020061255af0006181356065410000ab1f543b1ba43f00a1a21a11b11a00001be1bc1ba59c3a93a53fc31302f01a2511ae1132413362c024959832d0076305560ce03100c61d0635d40031230910053000355a80174e803b4eb0293b25501e50c54e911e55304763f00165502061b54254118a0000ab1f50710da4042292ff40b42335f00a2092592723484bd02d42c3102c727413717a2000001be1bc14e1ba0710091482ff43d4402f001201423b35648850f51051108942f18a36d23a2922230020061255af00061860609f18e0b83b52d94cf13528a1e84ef4e711e5413701bc0110000ab1f58df28c61a2df61d6323492d31b02a00da2e42504f75a63b50b818e5bf25c1d254520101766c1301c301602736906d3b001d32804763f0016550090885f13152e937e4260132285411fc0ba01a28322d04e08046d00d5d40035dd0083702f060600613525d18840424a28c22730f36b25e14c5a53b33a90000ab1f53e98de33625a2d66412000020000740723e944045445806e2f035f2690174e837e42602c2f92265924ea4e901201414e19c5d73362f00ef1781b05af0006185350026060065bf13518e0b83b52d925c1d25453ad11e1fc0ba01a28322d04e08048600d2e400361c0085425410000ab1f53e98de0da3a92a65a514c25e10d1b157920a35f34925c1d25453ad0886860c503b4eb0293b20162da40443f1fc0ba01a28322d04e08048600d2e400361c00854201d32930f22728c3a94a201201423b35648850f51051142f36d618,
0x19143cf1845844550db18e0440b751f00094a0719143002c92f913510d3a90006182080da2e446d00d5d40035dd00828c37031a25e14c5a53b311e5412d93b50b818e22300260600613519c0000ab1f514e5a514c25e1871a73a900061860610613514e3b311e5412d93b50b818e2230000ab1f506f19c3fc6803362c72d433900a00061820e20d1dc19c2c02495983af63224113560634a1e001665561d00961a2df0da2e446d00d5d40035dd00828c3705a60885f137e01305628a22811e2d93b50b818e2235412504f74260000ab1f506f2fa14e14e68f00094a0742fa2f83001bb24165700402736904763f00163340942e3e15d65784c30dd4f922a00a5346181356062ba4de4a035c04b42c1132413103882d74b83b12f42d43fc6802c76321603362504f72c02495983af04c63061d61a2df0da2e45a60885f165500946d00d5d40035dd00828c3701e001637e42601305622811e2d93b50b818e2235410000ab1f506f6c859919c62401601d32863004763f00125101a22c35c4a04de2ba3882d74b83b11132410172015451d225c2a01f000a0006182f419c1401300796321602f01356063362c02495983af02736965561d00961a2df0da2e45a60885f12504f746d00d5d40035dd00828c37013717a3a337e42601325d18840424a22811e2d93b50b818e2235410000ab1f506f2fa6c928a62401601d32863061d61a2df0da2e45a64f000404763f00165500946d00d5d40035dd00828c3700885f102736903527a4ef1e828a31b2590172015451d225c2a01da37e42601305306600a46261813560611622811e2d93b50b818e2235410000ab1f506f1b21b41ba14658b19c2d421601201414e19c0ef17800a1374ed6804ba0006181dc20d20e00094a07414e3e800944641106f2fa5845982f04ed6804ba0006183a31e037b25d18840424a48600d2e400361c0085cf1dc20d20e2d421602736937e01b08d16033628c3282c02495983af11e42f35623b22101201414e19c1060ef17843f48850f5105115414260026060061352f00000ab1f543b2230161e027401201414e606,
0x130730830664414f25d2d74b85ee0320780670120ad23211146c25e25c0b83b52d91e84ef4e746e24959832601944546b5362265924ea1bd0b60285a811e25063c18e14e0940ab05615707c00a08306605304c08d0000ab1ba1be3021bc06f4552f644128a61b0383300000ab3cf1f125e03156e5ca33d5675664201704ce00400100c1430b83b52d92321e84ef4e71a31d25453ad2be2265924ea20f2a359c4ec55305814f0000ab0dd5c05c82c81f325d03100c5240120ad23223826526421c00500408f53b00168842b55300901116614f11146733c46814e2884690000ab3021bc5b55b72f82f62fa2fc1b36c43ce25c44501322801936901b3280001ba1be1bc06f22b0db2501f22796830000ab43a0e122723410d3a90006185f268325c0000ab1ba07494a07119c46d1665d40035dd00801559a0da22325068700c53843d01b32863c4b83b11702495983af16222730f36b0fd54f05814f4b714e53a28b18840424a14c5a53b311e19c0006180000ab1ba07494a0710e025c5122e400051322300a10715c01e4eb1c927502c4e903004d0184e80b61050285a863c5ec5aa14e0000ab1ba1be1bc0710dd19c22247961b01501201437337200715d0cb05916222730f36b0ca04c01b32861815f5c00050cf2aa0415a63b50b814347d0ec1a31d254520101804d03022306608359a00c26700463f0010fd14f4b728b18840424a14c5a53b311e63c18e20019c14e0000ab1ba07494a0711f09143cf1840dc2505a63b50b81434530040fd14c5a53b33f434400700111010f12904122247961b01501201419317f0ee0670323b04e30761702495983af08405e01936954f14f00a0006185d20000ab1ba07494a0719143cf1b61b822b0db1f32c91b422325f3ae6830000ab4410e118e28f5f068311e18e2d668400061817a1370000ab1ba07494a0711f09143cf1840dc58419c14353e0f019912c0790050ec0b83b55a604122249869017a13713503943d5983af4b83b130f36b09d01359a00c26700414f63f0010fd63c3ae2284b714e28b18840424a14c5a53b30000ab07494a0711f0,
0x11bd5b41884b714e53a28b18840424a14c5a53b311e2d93b50b82490000ab0e01f21d263c68314e0000ab22a19c0ec63f00167c30964447d0580fd14c5a52a60d63612c61431a31d25453ad14f2490b83b52d911e25063c2271255af00061800200619c14e0000ab1ba07494a1e803100c4e33c13c044700700154f11010f12900a27f27e0cf0121f925d0285a80184e802c4e901e4eb2321e84ef4e71a31d25453ad2be2265924ea20f2a359c4ec25e1432882bd2c028a55305814f2490b83b52d911e25063c2271255af00061800200619c14e0000ab1ba07494a6e12c60070cb0cc0f013316f1884042da0130560ab00514f00429d67200115d1cc6841dc3a84a145927c05814320f2a359c4ec2490b83b52d911e25063c22722123a14e0000ab1ba1be1bc06f4542fb2bd5d22aa0001ba07494a2f728a0070cb0cc0f013316f1884042da01305609400500429d67200115d1cc1436841dc3a857e54f05814f20f2a359c4ec2490b83b52d911e25063c2272212c614e0000ab1ba1be1bc06f4542fd2880315ab26763f54f68700c1cd23826526421c00500408f53b00125c55300091440503e6e12ff25e00a1073a61191c93a419203010b06c0b61bd0ad0001ba1be1bc06f43c43e44244a40740940d41530125d25e5431112f72f814e2882bd0000ab5b51f22490315ab26763f68700c1cd23826526421c00500408f53b00125c01225d02c4e901e4eb28c0683b25d72490285a80495aa04f4352321e84ef4e71a31d25453ad2be2265924ea20f2a359c4ec16f1884042da01328a1f954f15707c5d204c08d1430b83b52d911e25063c2271255af00061800200619c14e55305814f0000ab1ba07494a6e14551f32c020c32123d00a0002de2ab0001ba07494a06f4521b41b22fd28c00a1073a61191c93a41920001ba1be1bc06f44244a1b440d4151b230125d0635d40031cd61b18a0006e13cf2ff25c1330f000711010f1294ce09900100c5240120ad1bd0b617e0ed0bc23c10c0bb0003021bc06f43c44444c9144052f82f640740940d41540a1842c01b324952440055312869562c,
0x15a53b300b00d58f08945a05236907232837e0885f114f0004581f242222a0db18e0b102e0081b314a1645ef5a20741713f041156901a0035f73cf5b63e824b59210e1171c408c17c2a559605b0d100b00d58f08945a0523690723280000db2270a71ed1880b102e0082fc31426022959c0b00f11f414a1645ef5a20741455696280552285f70dd0eb16324c4090570f900b00d58f08945a0523690723280000db2270a71ef14e11159f3e563617243314c59048751847726143664314e0b80004581f20e114f28d4ff1772cb19666b6374b11bb34143140535447e4324b630e3ea4342971a947a43011159f6362ca14934243314c59029911b25f3ae51847740b4b94804361c10b80004581f20e122b14e38a0b80001f514c11102a5e935515928f5f033046d00d5d40035dd00809f1b222718805f14e18f5e340740854b5ec0605de29911b18e1c119c1d214c0000ab0b814363508504142f1e82080da22346d00d5d40035dd00809f1b22271880b83b52d911e2c12351962cb5eb1532265f10d614f19c0000ab1f314c23b16d42b47766e0855d927911e2a65a514c0fd5f10d614f19c2411e81060ef00f0581880000ab1f342322611e42f04131a2080da22346d00d5d40035dd00809f1b23b35a514c0fd07f42a0020064292272411e81060ef0101881d25f223419c0000ab45914f0315ab23826526421c00508f53b6883b52d911e3b35a514c0fd26700463f00154f68700c14e4860635d40032bc00d22361c00855300909f18814f1d25f223422619c0000ab59d22763f00154f26700414f1d22275cf1784860635d400300d22361c0080ef10668700c00909f62901403e2bc1881870021e808510d0000ab59d4582266883b533756400028001060625e00914f1d21c219c1f846d00d5d40035dd00832c61b09f1791880000ab0751e80fd38556412104142f14c5a52a66230d62a12261d21c21e801019c0000ab1ba18853e4531431881d21c255326700463f00154f2db2e21e825b00a00001019c1a21a11b11a00000ab1ba59c22660300f2db16d1d21c23373b50b819c0000ab075,
0x10d600045842222b0dd0a51eb18e07238232930f01c02a1504885100882a625d66b0b80220242802a35453ad11e18e50f5112df14f0004581f242222a22667928907a0ad1bd0b600a58e5fc4f24f35fd5fe08306605304c08d0730504ef4e70072072870cc10103905603605d0614042da05528822f11c05907c03c08607130f32907238215048851050f5112df0e61962cb17728d00222410d4cb00032f18037f22750e03e08514c0f70a505a53b00142f1d268700c00946d00d5d40035dd0080380da22323116b3b52d966b0b822611e3e518e0004581f242222a1f12a30460d411600a1ca15104c08d03c08607130f3290723820670780690a40be5544b85ee19c09e0c359832605202b02f6285621224e85f700b45a00d36f4355a85aa0001be0dd8de1f10a72273391bc06f3d52882e25e145b63500007243a3ce03f40557f22730f01c0713290723821504885100882a625d50f5112df0004580e042222a0dd1f10a522603309a1110930424b85ee19c59832605202b02f62856255814c1224e85f700b45a00d22642f36f4355a85aa1504885100882a625d50f5112df66b0b82495924ea59c4ec22711e14f18e0004581f242222a1ea1f02800e603e0851960e113e5a514c00045822a0a574d25d11111710e14c0f10b00001f24784801e81ea1f00a72490e113e5a566b0b805b18f5965b10e603e0851962a608815048851045a1e822642f50f5112df14c0004580e042222a0dd1e922726762f63061a16601163f0010d559a00c0541e701500022c42222a5ea8df22602e0e80e40523265984781d315417409b0b101a5f739a1643b232e17c16300b36f4355a85aa19c5ee4b804211866b0b805b18f5965b11504885100a505a53b00161b1d268700c00946d00d5d40035dd00842f50f5112df5690000e042222a0dd1e90088de1e863f00154f3b44972671e70004226ab03e1d24c509b1224e82604eb0000dd5ff0088de3d522719c36f24c40905715227a4ef07a0bd2a55964785983af23f11102407002254520112238e05522809b3b018814e66b0b813e0e10e603e08519614c,
0x10033e918e1110240225453ad11710e5924ea14c18f05b5965b10f10b059c4ec11e14f5f10d622666b0b818e0004581f24221f027b00b5b84a82781175924ea61f30c1e30af0d15965b137a4760635d400313f2550070012b81af0fc06c10b03000a3c90660530670780184e82b71d00951270325ee4b80420935265cb57a5d855527b59d5e653f0120141f80940ab0560132da40401f05f1a618700210d3a928a2af56400004142f3ca14c03e0851d268700c0541e739819d5f45f539513c1715a23275f60b85bc2bd2d618313e5a52a611e14f5f10d62260004581f24221f00a518e00b4c24ac1e90f159c4ec60800856930c13c1455a232722e4760635d400313f25500700119e0fc06c10b03000a08306605305e0d40184e825615b07613401932659803309a0cc0f01010390120141f80940ab0560132da40401f0601a618700210d3a928a2b056400004142f3cb03e0851d268700c0541e739819d62c5f85fb0b85fa11118e14c2c60e118313e5a52a611e14f5f10d62260004581f24221f00a51ec2d600256404142f08510d3a90d405e00a00044d3333c83c73c60e113e5a52a60d614c01001932659803308e00045822b0dd0a51e92c632d0070011d811010f12900a0003333c83c73c65984784010515f90b84ae39744d14c00094a1f291436c0da47a3363381e97122c000a3c90660530132da40401f05f04c08d0670780325ee4b804209300256404142f08510d3a90003ca2af0e113e5a52a60d614c01000045822b0dd0a54551ed2bd00256404142f08510d3a94452b03cb0e113e5a52a60d614c0000100132da40401f06001932659803309a00045822b0dd0a54551ef2a311147414c4734750001f21f01ea5ce28000b0986220085690635d42301fa0480245453ad62100313f6790070012072871ec1980ad1bd0b60285a822f11c0590120141f81f71a718715707c28a1d268700c0541e73981e419d4f15f30b81810455983260190d405e18206a4b85ee03207806700a44b44a04c08d01b32930f01c02a00256404142f08510d3a900044e44c14c0100e118313e5a52a6,
0x100c1230915500162da40401f06113030763030661d0635d400361a0da22342f0c54e955300504763f0043000016550090380355a80174e803b4eb0293b215045a00022c21e2202222244231f10a522a0dd0092f801a00364f3310070010092f81c31400008de1842c81821805183073451e61c63e300091441c2c803e03918130601a3712511ae1c31400008de1842c851817d2f840403a0a12da0162f80c54e963061d0da2230a542f00504763f00430000165512846d00d5d40035dd0080380355a80174e803b4eb0293b215029028d36740300022c21e2202222244231f10a522a0da48e0dd6093372f930f03d0ae32911e50101d0c817303100c1231df0915530009140a50da33718422940640c4142c803e18203940b2f80003a920831a10d03e2710004581bc43a3cf07127b00256404142f50d0e113e14c08532218762901462b0000102f719013d5a52a611e14f5f10d60004581f21f10a522b2264fc0e118313e5a52a611e14f5f10d622666b0b82f84f35fd27b0004581f24222f71ec19800767928907a4ef4e70ad1bd0b62f716008d0285a820728722f11c05907c2d619d5fe0b85fc4f25fd4f307118e0b205b5965b15695f700b55c0700225453ad0b305740936a1610745a232700222410d4cb00003e32f1800f737f2270850410a505a53b00142f1d268700c0541e746d00d5d40035dd0080380da22323116b3b52d911e14f5f10d622627b0004581f24220a72f81ff2b638710e5924ea0072072871ee15b07613422f11c05907c1923a41c900a1160d42f00c302b02f01a00339a5620612d70532e404c08d2d619d5fe0b85fc4f25fd4f318005a53b0f707118e0b205b5965b15695f700b0da22323116b3b52d900d55c0080380700225453ad0b305740936a1610745a232702c4e90001be18622b0dd1f10a703f1bc30106f1b21ba2f759809e04632601900022b0dd0a73395c04462f000a0830660001be1bc1b41b21ba5852e440405d0362da01300022b0dd0a73395ba4402d730f08603c32901b00022b0dd0a73395ce4542d655e6850008de3d83e03e600428a14c,
0x11f10a50dd3390080752290392c917f3bc55e1aa02d28957214c0b81be2f202a33e0380b20af0a23604600b30b90973204630000e01f10a547247a48233907540640e4163e941e1471bd38a0eb0dd55e0b20af0a23604600645aa5965b10b30b909732046308743538a0200cc19912c2fa17a13718c40936a37062856207004802114b37b0174e833618603603a4042da5453ad5f70150001be1f10a50dd3390081840752290392c917c5f03880070012e36543fe0293b239244300a3880001be9140a50dd3391840752290392c917c17e1b21b41ba1bc38a10416c00700144921703b4eb34c4fd06d5ee4b806a0692472ba0009140a50dd3391840752290392c917c17e1bc1b938800a20b18c1f01da13720a0001be4083d558458337b32930f01c07101d0c80c00001f10a50dd2290392c93e837008c1c46285f700b3582e10030008de0083d53d83e314836d02e0081b31f414a48d1c50b12a70008de0083d83e63e914935c2da0160910f340401f0610001f10a50dd2290392c93d433656207004802114b20b5453ad01a0035f733102d3de01c1be2f24ba06101f1dc20d20e27603c03d30f32901d18603603a4042da0165500c54e903100c35c30766a0ce0073060053000010174e803b4eb0293b23365690380355a80874356305530541e537e3304fc0b84f35fd0001be1f20e01f10a522a0dd33600818407503e4042c835f56207004802114b20b39d3f55453ad01a3cd1eb15e02d3de03801c1be2f24cc55f4ba06101f1dc20d20e27603c03d30f32901d18603603a4042da0160911234fc0b84f35fd0001be0e01f10a50dd33600807522903951941e2c735c03100c0fb0e50a00fa3103783080055c91320815530090001f20e08de0a522a0dd33628a18403e4064162c818217d33630f01c0713290723820001f10a50dd22733015048851059e1ec08114c06410a08a5aa50f5112df0001f20e01860a522a0dd33618403e18217d03969731002e00850650464901a3712511ae0e70008de28a1842c817d0392c330807108004e01a1eb15e0e70070ce01c30f32901d0c8173031,
0x15534b83b10e600f0201963b362314c0004581f10a70dc0db18407503e22941936c2c83cf0be4c506163400f1862f340424a0635d40030381902d80e10700220a406924738300a12124833a4700b01f014b0210265452010175520273693d92f53d83a76125a53b359c22903b29e2fd0b862502001622814c4b83b10004581f10a70dc0db07503e22941903b2c738824646100a33b0b30572091be0730504ef27a0354f03db3da3200970a840963365702736920a14b02102654520101709c1cb0050040c817301d32804609e0c302b02f00b00d64802e00850650456901a0035f71ae0e70380070012a83e30ce03100c5530205983af0001be1f10a70dc0db33900818407503e22941936c2c82c42c635f2641df1230910008de18428a03e41940b2c81820392cf54520112202207038e05522809b3b000b00d58f0890523690723280001f10a70db0082272650070013e30ce30803100c5530090008de18428a03e2c81820392c42c626400521c2cf00003c54803e68c4052380312382652640002ca2c02c868d2f903100c5ab23826526421c00500408f53b3382245646050f700232218762901462b00003e08555304763f00164b00946d00d5d40035dd0080380da22323116b3b52d90004584231f10a70dd22638819d5fe0b85fc4f25fd4f335f2f92cb2a664b00232218762901462b00003e08546d5d40035dd05a53b0010094862f82f700d22361c0080380a542f15048851033011e3b325d22650f5112df14f0004581f21f10a53bc58f00b00d0155591ce08110a08a0645aa0e50a00874350c303359832d3cf3bc3700050043000010200355a80174e803b4eb0293b211e0001be0e01f10a50da33900818407503e2292c93880820900075560163880050043000010200355a80174e803b4eb0293b20c54e90001be1f10a50dd33900818407503e2292c917e17c3cf00720728722f00018618417e56238a2690b744802036e00a38a4ef4e75965b140936a41d1ec5c24555c84586285623360621000340174e85f701525a37020e20d1dc27603c03d30f32901d0c10650001be0e0,
0x118762901462b00004763f00164b0093e44f91504885102650635d40030381902d80e10e603e0851960d65f114c5a53b311e2262f766b0b83bc50f5112df14f0004581f21f136e00a2f313718663406136e1212481da1f03e10042141b035f40424a20a14b0210263fc00f0635d40030381902d80e15a53b33cf38862502001622814c0004581f10a70dc0db18407503e22941936c03b3f400b00d38e0be0a40692473834b83b158f0c309e0462464613fe5983af0c01850650070010203f43e802736902f62856235f5f701501d3280001be1f10a70db3390081840752294192c903b1b21b61b81ba1823d536e1f615744836e00a0001be91407541f2c91b21b61b81ba17f1bc3fe57b1b821f1c715d02036e00a3d620b2d119e1f01da20a00045803c0db07503e22903b6905831ba1833e10b30eb0dd00b00d02b0e019a14105740963313918b0070010203f403405c0172015453e802736902f6285623e135f5f701500094a1f10a70dc0db33900818407503e22941936c2c903b2c64753fc05b0b236d0150b419b16c5962a50640a61140001f10a70db0082294192c903b1483d51813f400b09838e0b419b0df02b0e019a0de0008de0084194112c903b3d23d551e17d3e800a0002f333b0b30572091be0730504ef27a0354f03db3200970a840963365700402736900700164d02038f2c412b21d0f301622803405c01720154513717a18663414c06140424a00094a1f10a70dc0db33918407503e22936c2c903b2c64753d43e10e00e40e802e00815417466c0b12a700b09812f0ba19a0de00700164d5530091cb09c12b21d0f356203405c0008de00818403e41940b41141f2c903b2c63d240814938120101709c0625450220700001f10a70db2292c903b3d335f24738300a38138710e52b1da14b02102654520101762402736901d32845d45c4230fe0e20690a40be04004b00b08c1c401a5f715e3076260073e30df19b1b759224b0c55500b205b5962a50640d30fa35f1212483880052cf56901622863023800453b0014860635d40031902d80e15a500d22361c0080382f900c,
0x11dc27603c08602a30f36b0e003100c1b619a0de1b719b0df1cb09c0172015450220241110d105b5962a50640a608a14c1520f90574096336570273690073880003e14f900500422606d3b001d32811e00154f55302000094a1f20e01f00dc22a3390a732c22903e0751822e13fe00002001d32820a1da1f014b0210261793cf0153d74f92e140424a4b83b11330cc4d22b702402254520111e01705c03400094a1f20e01f00dc22a3390a732c22903e07503b17f3e111111710e59224b0c55500041330cc14c1450745a25ef0291ac2fe03100c3bc02402254520101705c0343830ce5530200001f21f00dc0db0a732c22936c03e03b17f2c83d71111710745a25ef0291ac34514c0f90574096330c70fb0001f21f00dc0db0a722936c03b1ea1e82c73bc03100c0200fb0c76334090571520fa0d30642a559605b18f0000dc0db0a732c22936c2c003b2c22c81e93833d024c40905715227a4ef07a0bd2a55964785983af1113bc0035f714c38300856900b00d4761b03fe00000901d32820a1da1f014b0210262e140424a4b83b11330cc4d22b702402254520111e01705c03400094a1f20e01f00dc22a3390a732c22907503b17f0088de2c93cf61f1551ac0295ef5a20741710bf0d30642a559605b0d14652470690a40934b83b12af14c00094a0dc0db0a722907503b14e14c2c91bb0051ed3bc6081551ac0295ef5a20741454ed24604609e09a5983af0001be0db3390a722907503b1b21b61b81bc29228a2c90051ef38311105f1180a406924738306063414c1862f300094a1f21f00dc4774853390a740b4190751ea1bd2e100b00d62200856925a2e10030b419b16c06d3b056201517900a38422028745e20d27603c08602a30f36b3d73600a20a73dc4270d90e30f306209c0172015450220241110d105b14c4785983af5962a50640a61141450745a25ef02921f1c63e302012321d12b0162280001be1f21f00db3390a732c22903e07503b18138800716c0650c10df10400041941f18618418203922600708212b0900162280650c101d3280de1020273690050043f4002322,
0x122809b3b036e18814c14e66b0b825d3b300b00d58f08945a05236907232837e0d65f111e3da14f0004581f20dc25846d09868c5d40035dd0080d565525863f0010200472f73f40004581f20dc2293da0220241110d105b5962a50640a608a1520f905740963365754520101709c1cb03100c1b619a0de0273691b719b0df0073e10162283d736e23f0e10e600f19614c4f955300500422606d3b001d32800154f3db0203da66b0b825d0d62122f73b311e14f0004581f20dc22903e3f412321d12b3e300091440b03e2c803b1813e100728420500018618417e1825492dd03100c27d2dd2a855300091403e2c81833db08209022600040b41941f1861840393885245533db36e66b25d23f0e10120142181f71a71a61873a900000227b61828a2086350853ba3b55a60a561d0da22346d00d5d40035dd0080155a50b80e61963b311e14f0d621214c00f0050040202451912e13882f70004581f20dc22903e2c93da00a1160d404609e08e5983af1510780690a411811105f06063414c0532e400040424a4b83b103010b12d3da0240220210265452010173cf01622802736906d3b001d32854f02000094a1f21f00dc0db3390a732c22903e1bc2c900906f1ba2ff1b203b3db1110d105b4785983af5962a50640d30bf5c406063414c0560791301c362700318a0ff40424a00094a1f21f00dc0db0a732c2292c900906f2ff03b1ea3d23da1301c366c62731560e0030150ff06209c00040b41141941f03e1842c900903b4083cf00210d18762901462b00003e0850004584230743ed2e102b02f62856264d5f70e019a14100b00d62200856901517925a00a12124838401d32820e27603c08602a30f36b3d92f53d83a76125a506209c0172015450220241111710745a25ef02921f1c715205740963313918b4f90f10b059c22903b54702736900500409008201622803100c27d2dd2a82e136e66b0b825d23f0e10e600f1963b311e14f62314c5530200004581f20dc22903e07538800b00d62200856917925a06262100309f2b900a3842091be0730504ef27a0354f03db3da3200970a8,
0x10132da40401f05f0670780325ee4b80420930184e80120142182f71f71a71a61873a900000227b61804142f0da22328a2af5bc2bd66b0b810e1175924ea25814c2dd15048851045a50f5112df14f03e0853f43380004581f22281ed2a30ff6270030111c313007905612d10b03000a0830660530132da40401f06005e0d401932659803309a0184e80120142182f71f71a71a61873a900000227b61804142f0da22328a2b05bc2a366b0b80b00f159c4ec25814c2dd15048851045a50f5112df14f03e0853f43380004581f22281ef3fc11144e3ca0e113e5a52a60d656400001004142f14c2c666b0b83da36e4ef4e75453ad5924ea59c4ec2583fc0004581f222b0752dd2dd0010d52533db2e20153fe2db56450000003e08509f22404142f25837e08900d14f2e12f71bc0004581f22280073383383fe53b00100961b2245640002f903e08514f36e2584052e12f746d5d40035dd0080110004581f22280080063f40930424b85ee3f411102a01c30f32907238214c4785965b130509a03359832605237e04142f66b0b80f76053b52d900094a1f20e01f00dd2280088de3da43b2f92f900c5535ab23800404763f00164b0004239145483ed4053fe2f900c5535ab23800453b61b04763f00164b00933822456400003e08504142f1504885103fe66b0b83da36e4ef4e75453ad5924ea59c4ec25840050f5112df14f2e12f746d5d40035dd0080110004581f22280080063db40502e0e80e415417409b0b101a0035f739a1643b232e17c16300800b36f4355a85aa19c5ee4b804211837e2c666b0b805b18f5965b125814f5690110004581f22280080063db1e940002f02b00b36f4355a85aa62856255814c1224e85f70890001f20dd0a50080063db1e82273fe5bc3cb14c56400001004142f2a366b0b80b00f159c4ec2580004581f20751ef22b3fc55814c19c0001f20dd0a50088de1e85ff2273f411102402211710e14c0bd07a0f10b00001f21f04724744784800a73da36f24c40905715227a4ef07a0bd2a55964785983af23f0e10e603e08519611102402254520112238e055,
0x11cb0002c90082c32a302a01c30f32901d0c81732dd0050043000355a80174e803b4eb0293b208e03359832d66b0b83da4ef4e75453ad5924ea59c4ec0070013db43c0ce0202a30001f20e01f00dd22922a0da18403e2c83fc0311b61030273265984785965b11d31b70db06d5ee4b804211811102a01c30f32901d2c60874353db0a103a05f14c06001f4042da0163380c54e900c66b0b83da4ef4e75453ad5924ea59c4ec0050043000010355a80174e803b4eb0293b25530200001f20e01f00dd22922a0da18403e2c82c22a303100c1b61030273261b70db06d5ee4b80421180ce0076303060050043000355a80174e803b4eb0293b232d5984785965b123f3674b714c3e261d0da2230a542f2a366b0b83da4ef4e75453ad5924ea59c4ec55304763f00165502046d5d40035dd0080111bc0001f20e04231f00dd22922a0da48e3ec3f411105f14c06001f4042da0163380c54e900c5530ce0073db3062dd0050043000010200355a80174e803b4eb0293b266b0b82495924ea59c4ec0001f21f00dd2290da1842c803e1ea1e83e203112309155000040c03c2ca2c803e2c00392c240b3381110930424b85ee06d1040df14c09a03359832d02066b0b82495924ea59c4ec0001f21f00dd2290da0391ea1e817d2dd03100c0fb0e50a00fa3100070013065321730c85530001f20e00dd0a591441441641c22a1842c818203e03933641f2c603100c0fb0e50a00874350fa3104033673e200763030653261d0da2230a542f1730c801d32930f01c02a0050043000355a80174e803b4eb0293b255304763f00165502046d5d40035dd0080111bc0001f20e04230dd0a522922a48e3ec1eb2a30e73c500700165511010f12900900a44b44a04c08d01a00301128322d04e0801a507c01b32930f01c02a0120142182f71f71a71a61873a900000227b61804142f0da22328a44c0e113e5a52a60d61112a314c2c666b0b83da36e4ef4e75453ad5924ea59c4ec2583fc2dd15048851045a50f5112df14f03e0853f43380004581f22282bd0ff60e0030113151e112712d10b03000a3c9066053,
0x13513674b714c02a01c0ae03d30f32901d66b0b83da4ef4e75453ad5924ea59c4ec00094a1f21f00dd22948e3ed0753e941e3110dd0eb0d20e518b00703410006201a24d02e0083ee38d5b46270030150004084161861840392c928a14c17c1800051483d32b21e615514a1f402e0082c35ba1c50b12a70151c700703410006212f0ba00040841c1861840392c90083d917c1800051492361e615514a1b302e0082363110b14050035691c600700102018b0341000625a02b208c5f701540b0174e80a00e50d24070874350293b200094a1f21f00dd2290751840392c90083d840300a20b0174e81b047614b0210480242ba2470692f424604613717a18603603a4042da0160910f307b6090085690153f241540719d1e434f5f311109304214c08e09a03318118206a4b85ee06d0db0b404004b0d70455983260271030e002b02f1c400040300b35866b0b83da4ef4e75453ad5924ea59c4ec00094a1f21f00dd2290750392c90083d800440b11102a01c30f32901d0c80c055e0930424b85ee06d0db0b436d32e00856914c08e09a0335983260271030e002b02f1c400040300b2ce40001566b0b83da4ef4e75453ad5924ea59c4ec00094a1f21f00dd2290750392c90083d83e040700a20b0174e81b047614b0210480242ba24706906a2f42460460455983260271030e00e40e802e00824e24d56913717a18603619d11a4164bc2235f311105f14c1180424b85ee06d0db0b404022c01a00306001f0960e90a103a4042da0160910f36285f701566b0b83da4ef4e75453ad5924ea59c4ec0001be1f21f00dd2290750392c90080031481461c401a2b21c400014e14c14851c40517a18603619d1ba1d31480960e903a0ae03d00a0002f20355a82b940e22b2092591ef1be46a11102a01c30f32901d0c80c048d1c505f14c06001f4042da0160910f356247601500b35866b0b83da4ef4e75453ad5924ea59c4ec00094a1f21f00dd2290750392c90083d80041494030b102e00823729b23631156901a0035f72b208c0dd0eb0008de0083d83e000540000b00d55948e56356b476015214,
0x10c45983260271020de2f766b25d0d621231100225808527b60300f0200a542f3ba3b52d95a54fb0b86004405ff4f425a0da22346d5d40035dd0080111bc3520004582290dd03974d36700a0000c213030708306605303605d06b4042da0163380c54e900400c5530ce04c08d12905907c03c08607d30f32901d66a03b4eb66b25d0d621200225808527b0da22346d5d40035dd0080111bc60300f0a542f3ba3b52d95a54fb0b86004405ff4f425a00700137c3db3060200293b21913522450473193110004582290dd03974d17c2f70e13be1535a52a60884fb0b86004405ff4f42f70004582290dd42231168700c0203513110004582290dd0393ed3524224211d20000396ab4223514b80420f25ee06d2262bd37d64b5470040473191c425a66b0b80f750e14c0d621225800f0200a542f2e13b52d903b4eb0004582290dd0393ed42331130f01c07d32901d0001f32290dd0a541e2bd0c058f23f0c83e31b61030070011410650c10de10200091441441641c03918403e4118de00800341f2ba60400060322400094a40407543a2583e30e01b61030070011410de10200091441441641c03918403e17e3da41123f5980330c43260270001f32290dd0a54101c400a20b14b0210480246200071140650c13111971b502e2c304e08a10a0bf0645aa2ba24706906a4b85ee06d0db0b404004b2f424604613717a18603619d11a34f0455f311105f14c08e0335983260271030e002b02f1c40001c55b906001f0960e90a103a4042da0160910f307b60900856948b2cd40300b0635d400300d01523f03e0853fc00504763f00430000164b0200355a80174e803b4eb0293b22e13f414f3b32cb25d0d62122f72bd66b0b83da36e4ef4e75453ad5924ea59c4ec2580004581f225a55c0d20e518b1551e61c70070650c13116220082b20874355695f72360174e800102011408a10a0bf4030635d40030150645aa0293b200094a1f21f00dd22948e3ed0751840392c900523f00a2f20355a81ef1be46a11117114513c0d942762e00025a20d0293b220e5a23271dc27603c19d40223f148352,
0x114f0004580040e14082c124127349a51f03e0850090152692d365620b2a00b800045847140843f22d2c900906f1962411a71a660d47e4323ea43459a4cf47a4302692d33414315af0006180101251f227962d46d00d5d40035dd00838d68700c53816f17629911b25f3ae1701892ca1493424331621ad35515928f5f00fd17766b3251a336e54f05415a4772cb1961c14fb0b86004405ff4f414f1c20004580e140803e22b2331bb3416434b12c12334310000e147436e24123a2922212692d33414315af00061803e0851251f227962d36e38d14d4540fd17716f17629911b25f3ae1621ad35515928f5f01701892ca1493424334772cb1961c14fb0b86004405ff4f414f1c23ee0004580040e140854d0a73f400a00038017908306631c1a82770302733bd4cf1e24e123241d1ec1dd43062d5bf64653d00719e1af15f2ae6022791943ab1a323343106210000567f15a05c59a00c53865536e38d14d4540fd17716f1764871621ad17d5f017018917243314f0e65934770b855b3bb64314c0004580040e140854d0a722a3ee59a00c0155380d500091442240a41e4108df38d53868700c0235dd0085d400325547600b00d00091400454d42240a41e4100088de36e00b00d58f08945a05236907232837e0d65f111e3520004580040dc0e036703405c31100538806d3b001d32800754766853301622855d65700402736904763f00121208866925a66b0b825d0d65f13b311e5010202f700045800422935254520101702208b0001f32290db0a74093110235dd0085d400364b00b65500d0d500091400442318521225568c0fc63f00104731127b0200355a80174e803b4eb0293b22120004582290dd2f730000154f0053a100091440640841441c03803e27b66a2bd3060293b203b4eb4f00040200473191c466b0b81770fd25a2cb3670355a81913522453110004582290dd03921200a00016008004e01a2511ae0e737c1161510780690a40f24b85ee06d1040df04c08d03c08607d30f32901d0c817303100c1912450fb0e50a00874350fa10a08a0645aa55304731905e0d404609e,
0x14302114321de4346432330004580040e122a43f18e21a42816036616267e18e09f1f14242943631db4dd39442d2f65da3964e60070010f829f20f3641c63a23893ac0342700a03a03e04e525e05814317532c4fb0b86004405ff4f40001f300447140948a47347947b4814834891bb28a14c0030756e10a52cb00a0001074252954e41c94d64a95df0303bd4cf03e0851e23aa66b2613d52734fb0b86004405ff4f425a23200045840947648a47c47347948143f06e1ba2a060c1212481a827721a1fb4fb0b83974012a44ab4aa2a225a00045847648a47c1ba0751bc0a72613a91c864161803e10d00208500045806e1ba0742324c52ec35d33d3652614362b51cf47645729f23800426661b46f2324e11e231b1ef1dd4302be5e04a94d445d21143220f5e52954da2f500a1f01da20a1de4344180235dd0085d400300b00d38d16f17648708f51a0580fd1776462ae6022791621ad17d5f017018917243366b3623091255af3d661827319623b2c12a00e65930b855b3bb64314c47714f0004580040e122a43f06f23300b00d47609f1b00000040085831bb19600712a28425320508f00504763f00122136e48717d5f01724331dd4302114321de4346552ca2411060ef0635d400405814f23328e5ec2c24370ba1fc1b02a062d0e63bb14c00309f65661859355b1960b84776430004580e140922a43f00923b5385ac00147d16f1761701891621ad66b0b861e0580001f347147540947648a47c47347948118440503a3ec4222212ae60264364622123b0b847727900094a0e122a06f3014042ca40545241b63e0006355dc0852080da2233964e66185bb45f4d729436366b1770fd0ec63f00165500903f25a0e65935190b81c13bb2df14c00045848e22d47b48900907406f1bb14814e03b2333d52736561790b800047140922d43f00907519660c00003e08517938031c1a827721a2a41fb2a262d1964771943ab59a46d00d5d40035dd00838d16f1764871621ad17d5f017018917243364368700c26763f00154f05415a0fd17755b2330fc3f466b3251a336e4fb0b86004405ff4f4,
0x14580041ba07423b00a00003e08511615107806906a4b85ee09b04004b04c08d03c03d30f32907238205e0d404604559832605202b02f4fb0b86004405ff4f425a0004580dd1ba1bc06f2270030a51471c208004e01a1eb15e0e70070ce1a507c2d607d0c81733382bf10e5924ea00400c55306b2d705607913030767116d16b3b52d901e4eb30619124527b16e07a4ef4e708b0225453ad1440b059c4ec1460745a232766b13e04763f0012120580122181f71a71a646d5d40035dd0080111bc6290140101533be0e14fb6004405ff4f40b85a52a63672210d625a00045800407406f2f66e022b18e5af00061803e1251f227923218e0851c22cb0004580040e122101a00337741433a4da3ea4342ea41b63e00038c4376180ba1fc5bf3414310dd4c333b4db5515ed48600d22361c00809f5cf1f22791780ef1060100021c25d90000720040e122b1bb18e0ec63f0012211dd4302114321de4346550635d40032c238d16f1761621ad17d5f017018917808f51a0582ca2412331060ef33d23b2c121a6421a82774871fb2a21724330fd17766b1d119418e0e65934770b855b3bb64314c36e14f0004580040e122a2cb61041846d00d5d40035dd0085cf00f00961b16d0e14fb0b86004405ff0cd25a0004586fc0a740a41e4108de06f2f62f82fa0744050380082c261053868700c46d00d5d40035dd00838d05865616f1761701891621ad16d6461255af0006185932cb0fd1772ae60227914f60f3bb4771dd43048721143228e5ec1724331de4342fb5ed2c243717d5f064355b66b0b81d136e0004580e122a6fc06f1ba33d38524826100045847648a47c0a74221ba0752cb38524860c00003e2321964d900045800440943e45442244044606e23b06c0440022412331060ef03e00007200440943e06e1bb19619617914b00000443e1bb07523358d53868700c05816f1761701891621ad0fd17718d31d1fb2a20c231c1a827766b2cb14f28e5ec2fb5ed2c24375695f71f832c0e65934770b855b3bb14c00208510d1b20235dd0085d400300b23b00d09f2a02c148717d5f01724331dd,
0x115023361800f0090004580748de1f236f4355a85aa23337e2f711e0004580da22a0e00d611e2791f22a60d63b300045874c43a22b20d0035d44c90111bc0000053ec1500530c21303073db3062d706b3382bf10e5924ea00c61d0da22346d00d5d40035dd00809f2e15531730c866d16d16b3b52d942f00504763f00430000121205816e07a4ef4e708b0225453ad1440b059c4ec1460745a232766b2100023222181533be0e14fb6004405ff4f40b85a52a63670d637e23235222125a2411501060ef03e08520d00045800423305a53b00161b16d16b3b52d936722166b0b821025a1d22e115068700c0090235dd0085d400300b45a00d08900045800422723203c08d16000215008510d1b229020d03d30f32907238237e0d62a63675a513e0e13522214fb0b86004405ff4f425a0004580040a521003100c0fb0e50a017b0b909732033b16343540936a0fa10a08a66a3060c01a40af0a236045f17c5aa5965b11730c807d01c30f32907238227b4461be2b93405a808b0481441e90c63a733a2604eb59c4ec14613c0d94273dd1643b237e0184e83525a232766b0260212334fb0b86004405ff4f45453ad5531c236722153b00105825a61b09f17920d00045800407515066b13e0e14fb0b86004405ff4f45a52a60d616b16d25803e08504142f15048851021023b35250f5112df25a3b52d93672210004580041ba20d19c5ee4b806a0692474640552da40403a03618613700a12124838407d01c20e20d1dc27603c03d30f32907238266b1770fd3ba25803e0853fe1d268700c1c253b00100961b46d00d5d40035dd00808945a3b52d94fb0b86004405ff4f425a0004580dd1ba07522721060503e0855641212482e232316d53005a3b52d925a0004580dd07554803f1c21d26290145a10003041a61a71f71f800094a0753ed6ab6e018e06b1010cc38a61311c07d01c30f32907238201f4042da0555621224e801a5f739a1643b21c253005a53b0011d262901468700c0580235dd0085d400308900b45a16621042f37e18e28a1873a900061803e0852323523b52d936722125a000,
0x10d633841e3d300c06210055300500405c0340ce00717016238e09b3b00635d40035520c409e0462464ed20b05236920a1da1f05983af14f06b63414c18637b00008b02205522814b0210265452010fd14364b05a2d93b53ba25803e0853fe1533be0e153b00105829a61c0082231505a566b25d3b34fb0b86004405ff4f41f210d23340424a0d616f25a00045822a17209c06263000515a09008200091440403e3d340840b18317009c0623e300515a09012b00091403e3d340840b2c61811622a536f24c40905717b65727a4ef07a16e4f059605b1a40a608a0050041020de0c409e0462464ed00020b08b02205236920a1da1f014b0210265452010fd14364b0472ee2d93b53ba25803e0853fe1533be0e10582051505a51f210d2334fb6004405ff4f45983af25a66b0b825d3b30d616f00045822a17d14f05c0341d76570273696693110050043880162283e401d32837e0010580001f322a0e00db0a718403e0dc22614338e08905522805236909b3b045a1220000050db5ee2270fd1770fd1d268700c15005a53b00105829a61c00822355b66b0b817514316236e48717d5f01724331dd4302114321de4346435d31871f210d23314f47700045822a0e116f4000635d40031501f142429436328e5ec1db4dd39442d2fb5ed1f210d2a01a332525a1941d166b0b81f737f0e603e08514c1251871c13bb2df23300045847547622d48a47c47347948157e4051623ab19427319f2611f210d4fb0b83974012a44ab4aa2a21a32703353b753816f1761701891621ad1d20fd1772355f22df68700c05815023325a00045847547622d48a47c4051bc0a71f73fe3852485640001f253b00105814f29a61c00810d22315023364603e2712ae6026430b847727900045822a0e143a1874122634ee0aa03f1680110000058df10d2692703353b75382d31942c216f1764871621ad17d5f017018917243364366b3623094770d63b320d5a53be0e11531255e105a53b00129a61c0082231d235168700c2e10635d40034fb0b86004405ff4f425a0120141f81f71a71a630418700208510d4cb000,
0x11ed3013371b727766214c00033894a1ed3353011b727366114c0001b794a1ed3383013332701de0001b794a3013381ed3312695f50001b794a3013381ed32f26144a14c0001eb94a3381b725d3c714c0001e994a3381b725a66014c00033894a0a51eb3013371b524865f14c00033894a1eb0713013371b524765e14c0003381eb30194a1b533523b65d14c00033894a1eb3011b533323565c14c00033894a1eb3011b53312341d300033894a1b530132f1eb2333c614c0001e994a3381b523265b14c00033894a0a51e93013371b322365a14c00033894a1e90713013371b322150c14c00033894a1e91b330133521165914c00033894a1e93011b333321065814c00033894a1e93011b333120d50b14c00033894a1e91b330132f0e60e614c00094a22a36e33820a4f50b80001f33371f75fe0b80003351f11f25fb0b80003331ef1f05f60b80001ed3311de5f30b800032f1eb1d31d30b80001e932d1dd2a10d600007559d1da42a0d600059c0716e01d73610d600006f6e01c24290d600059c06f0da0da2230000093ce1c129a2230000053cf6561ad4bc2230003cf0031874bb0d600074c36f17d4af0d60003397161772340d600022b60811111114c0001e81ee1f21ec1f01ea17666b0b80000a60a40e140403a0362da0134454b45bc4fb6004405ff4f466b0b80e10020060850006180285a80184e802c4e901e4eb16f0100009141844040741f317c17f41e3d53d93e13db5c83d722b0dd17266d2411060ef0b51f10495aa0b842f00094a4040741f341e3d922b0dd1bb16f08d04c00a00231f08500061800094a07443c43e44244a4551b21b61b81ba14f00a1200ed15604f4351c93a457401201428c0683b25d715707c28a04c08d2d64fb6004405ff4f407d00200612966d0850000285a80184e802c4e901e4eb5a40b842f6180100009141844040741f317c17f41e3d53d93e13db3d722b0dd0a70e100a10715c1c927503004d0b61050001be1bc43c43e44244a1ba0710853fe1d268700c1c253b00105825a29a61c00822315025803e08504142f6231f210d233172000458,
0x143d40714c55814c0008de0dd0a51f22271e83d40d668e0d60004231be0750714553be46a14c0000a594a1e943d3bd58214c0b800041e0083d50a54771471bb48b0713ba3de0b80008de5150a53d51f13365cf41e0e000843d6ff3b73df14c0b80001471bb00841e48b3d54766c40713ab68914c0b80004413d54760a71bb3a46070b80001bb3d50081f16c44725cf3365150a50713a268b14c0b80000061473d53011bc1bb41e0080dd47748b6c40713a053c0b80000db3384220a640a38d66d0b800041e22b5ea4041f307030138c5840b800022b41e0e01f306f3013855a70b800091417f1ea0740dd22b3e20a51bb3da38462c14c0001ea1ec1e832d37b4fb0b800033032e32c1f33323383775730b80d600033947148e36763d14c00094a2280e122a3383655f90b814c00094a1e93303321bc3363383013644fc0b80003301f133233633832b32b0b80004221f20a50db3383635db0d60b80009143ce0e171736263a0d600094a3ce43b1852ff36163414c0004770dc0a794a4405ba3605ae0b80004744700a43cf1f047847a4884053553be0b800071648f5d23526310d60000721bb3ec00907034150e14c00094a22a72e43b6f833d6160d600043a03f43e43c45218533b6150d600043a3ce18503f33a58c0b80004721f23393d44744884776fe33554314c0003ce1f25b53335970b80001e81ee33033232c32e1ea1ec9153255930b800047148e94b32250d14c0001f194a1bd3383203cb14c00033894a1ef1bd3043ca14c00033894a1bd1ed2fb44e14c0001eb94a3381bd2f744d14c0001e994a3381bd2e166614c0001f194a3383370a51bb3012d366514c00033830194a1bb3371f10712cb5fd0003381bb94a3011f13332ca4f30003381bb94a3011f13312b02b014c00033894a1ef1bb2af2af14c0001ed94a3381bb2c244c14c0001eb94a3381bb2c133314c0001e994a3381bb2ae66414c00033894a1ef3353011b92a25f800030194a1b93381ef32f2a13c914c0001ed94a3381b92a044b14c0001eb94a3381b929a3c814c0001e994a3381b928e66314c00033894a071,
0x13690190840762411060ef18d11e16f3c60731052f13775ff4f444060000094a4040e00741f341e3e93d93d13da4100711bb17837e05202736911e1780000e01f341e3e93da4106fb22a3c60e10504ef4e72bd37e3820000e01f341e3e96fb22a0dd17835e2153ca1783852411060ef00f3c60009141840e00741f317c18241e4063e93d93e13da41006f22a22a00a1210da6182092591ef31b21535e3ca28a00f3d60009141840e00741f317c18241e4063e93d93e13da41006f1ba3c600a0001200ed15604f43514210c14701201428c0683b25d715707c28a0495aa04c08d3cb3775ff4f444060007d11e3c622a6180103850009141840e00741f317c18241e3d93e106f1ba22b3d60e12d65bc0003395ce22b0dd4543cb01201443e14f15707c28a00094a07406f1ba43c3001b244243e44a2fc2fe1b84553c737e05202736911e3c70000e00741f341e3e93da41006f2f694a43c22a3ca0120140761f51931345d70b80a304609e0c459832602704c08d15707c03c08607d30f32901d0e11c437e3823775ff4f444060000094a0e00741f341e3e93da41006f2f643c22a0dd3c70120140951e128c1ca0d90e35a232704c08d06707817f15707c03c08607d30f32901d34d1270690a44b85ee0020063c86180730504ef4e70210265453ad0fe0e25924ea0c609259c4ec0e12bd37e38240f11e3b01723c754f53d3621ad61c1771da62b00000f26715a2ef68708c4051aa02d0eb0dd6285625f70f23745c53901ee4113f002e00834341738e0f31651670621000340313f61231df0910ce32a0585690635d400310d1500c10653775ff4f444060000000503e1f317c17f03940840b3db3c92f11050850001be1bc3d143c43e44244a0713c837e09b06d0000e03e241822a5ff1722f11050850006186736766746703775ff4f44406000e10424b83b10020063c601011e1720009141844040e00741f317c17f41e3d53d93d13e13db5c83d722b3c72411060ef38525000061800094a0e00741f341e22b0db06f3c60021050b60d405e00007207444743c1b30b84460b800022a8de2270dd,
0x106b01f40424a0f20424b83b107d01c30f36b00164b0582905f115313d5a53b30002270db1f30a52ef01201419308405e17f0ee06769006c12d0b70445d219f03004d00200614e1a30210483775ff4f444060000094a0743d34741f30a544144744f4555b918810b06c2410ab05615707c19f44561800000094a0743d344144745540943e06f14e17614e1882650240220000082270db4741e81f20a729b01f05f40424a0e11880002270db1ed1b207f62b18e68700c44400a00000f00910d1b21501a21a11b11a01da0000050752600070011703e10580fc03405c0e706209c10d0000053d31491f341140b18440403b40823703100c0623451ac49039e1cb09c00515a5530009143d340c41c40803803e17800515a05c0343d60070010580000051f340840b18403e18218017c16f00a2bb20c1bf0d90e35a25ef16414a1f402e0081780b116f56910d45a03004d0210265452010fd0001be3390db2270a70051bc1b21ba07122a4ba05522820c1bf0d90e35a25ef16414a1b310715c0c609259c2292603142fc2e403004d0210265452010fd0001be3390db2270a70051bc1b21ba0712911781200c90970a840924c1630eb0dd6285f74ba1420b50a20a75962a517c36d10d45a05522809b3b02e403004d0210265452010fd0001be3390db2270a70051bc1b21ba07114816f37e05202736911e3ca3c66180c417853d1aa02d01a0035f728200200622a54f1da62b00000f26715a2ef68715008209041d1ec5e845029b23702e21326235b16f0c10656220085690621000341030e00313f61231df0910ce32a36205861b10d31335a3c91773775ff4f444060000000503e1f317c17f03940840b3d63c80210265453ad0fe0e25924ea0c609259c4ec0e12bd37e3823775ff4f44406000001be0e01bc1f341e3e93d107143c22a0dd3ca3c80184e802c4e901e4eb11e2f10001be0e01bc3393d15c00711ba43c22b3c60856766746700e10335983af0001be1bc3395c00711ba43c22b0db2f10330c45983af0e167311e5a80283c60733775ff4f44406000000e01f341e3e93da41043d16f,
0x137e0193693ae2283a561800f31d11600043d2260db9140714461b93de02e3ed3ec3eb26d3482722090120142ab00a0002413d661864b4f04cd05a3fe53b0010235dd0085d40034cf00f0095691c118700043d8de0711b41b60742f82fa4234113004060033dd00700111010f1290009141bc30018417c1b33d63690196920100008de3e644643d22b3ca0e10504ef4e701f4042da11e2280000e06fb5ba5f03c90e74e300700111010f12900a1210da3800830660cf0121f91c20390790940ab05628a0c205300f0090008de40418407440a3d414944106f3c60c20534456180000023620b831f00094a07443c43e44244a4553d440a44144739009d03924129316a0b70440c208500061800094a07443c43e44244a3d440a4411b20713620fb0e50a017b05740924c1630eb0dd01a0035f71ae03100c0fa10a08a1a405b5962a517c36d0e712c54f2c41990f036210208f2050de38e05522809b3b000b00d58f08945a05236907232843b0580001f303e22703918217d0a70db23705717b0e50d20a040924c16340023708a26456910d45a1df1230910051e51ad00700122e17005808b0225452012561ee0e12ef11e43354d4e81220001f341003e2274043db5540053d340b36205b1a410a0bf5962a517c0e12ef0001f32270db5530392c93d92372a517c36d45a05522809b3b00e739042008959605b1a40a608a0e12ef0001f34101842273db0db17d03b1ad1aa02d6280552282370051020de5f734027a4ef07a16e4f015a16f54f1703fe1d268700c53b61b08945a1625521ad00105805236911e5f24841504e81220001f30053d30a740822740b41f41131338a22e1ee15b11c0001863db41f41103f1ad19b1b703100c0621cb09c5530df16f1703fe53b1ad61c00810d15016255200504763f15a38800168c0580001f30053d340840b41f41141942329019b1b703100c0621cb09c5530df16f1701625520c403308b18800f26038e05522809b3b05452010fd00b00d58f05236907232803603a0460455983af06906a03c03d3775ff4f444060000505a3fe53b61b08945a004388,
0x167940e22b01a5f722c04000b0e13de59105a2540003b55a611e2f442f0410020061c261818e13846d0f45d40035dd0080d51c103100c1d61d51d41c007f21235d32e3e063b36101033a54f0009143ce18522b3e837c0b11c102e0083f31b51b44c801a00310d28322d39c0003ce3e814600535d00b1c10f439c04e04004b0003ce3e83e314732e57059c22901e11d1191692864c048c54520101804406c0fc25547659224b02c16a1921ff2b64be4894ef27a0280f50ad67926d3eb38d5910003b55a611e2f442f0410020061c261418e13837c42203100c1d61d51d41c007f34d3fd35d2ec63b43945905a25436101033a21210128532e2cd48b4153f200856900b26f40f01a0035f724d0b11c10d53df54f0009143ce18522b3e83e23e024b59257059c22901e11d1191692864c03f154520101804406c0fc2554764ef27a0280f50ad67926d3b90e13de5910003b55a611e2f442f04161434d3fd35d2ec43945905a25402c16a1921ff2b64102e701a0035b524e04e1971b502e0083bf5690d500b1c126f00218e13837c42203100c1d61d51d41c00061c207f21240f63b36101033a54f0009143ce18522b3e83e228c3df13d1533635a53b30004220db3380a53de01a00343a01122d2e94c434304e1973f300b1c126f40f0003ce3e83e22913bf5694ee1c102e5573ed3ec0003ce28c6593b94855ab2e046d00d5d40035dd0080d565535605a53b00133a31d36548850f5105113bf00091403f2262293a567212a05a0a542f16903b4eb11e3bf5f108804763f00100091403f22918436561b0d56550009143cf18531d36736500f50147755b1115f20009140e12f44f000404763f0885f103527a4ef0500730e104504620a1495983af0070011d811010f12900a00061824100f31d49e49d21602737e0193693ae2283a53de2f43394d800043d2260db9140714462e566a5330295ef5a20e30d91bf2bb03b22959c0920c615c1074f023934801201434727220949e49d3b92d003527a4ef0500730e104504620a1495983af00504763f0885f100438801606d3b001d3280012e5216027,
0x10e13de5913b55a65ab03100c1d61d51d41c005a25415004c0ca05911c23037c01b32825563b3610020061255e10006180102600193690323b011e2f442f04133a54f00b1c116639c0009143ce18522b3ec00a0002c125d00094a1bc3381b41b21b81eb3eb19d27300a0002c25f45f509605d05f1de00094a3011bc4773380a73361b41b21b81ed3ea0681bf20c00a0002af5ef5a207414500094a0711bc22b0db3380a71b41b21b81ef3e032b4f35fd0003383361f135b01a0030111663d132e4502820003ce14651e2b602e00834341737a1d00950ee06721326235b22e15b07608405e56910d1360003ce18503f30107144744f0051b32554ef27a0280b800600a2c105034e1aa02d22c4f124936432b2c80e226b09259c22901e2b60323b020359224b02c2550000750193693ce06608309d0391012851fe14001322800094a3ce18503f30107407122b0db3380a71f23361b40051473df1d037a41734302e0083f148c4c156910d1360950ee06700a52e28616911911d15c0001be3ce18503f3010711bc44f1b40055221b61b844a2b615b22e35b21302e00848a4895b756910d13607608405e00a52c2b61ff19216a2750001be3ce18503f3010711bc4471b400551a1b61b844225519d1d324926b0922c80e20003380a71f233632c3341e81f048047822c57059c22901e11d11916928621b20354520101804406c0fc25547659224b02c16a1921ff2b64103ce01a5f71c122c1131ab4ef27a0280f50ad67926d3b907e0770e13de5910003b55a611e2f442f0410020061c261418e13807f5ab03100c1d61d51d41c00235dd0085d40030d557d05911c23037c63b43945905a25436101033a54f0009143ce18522b00339c24b59257059c22901e11d11916928621b51354520101804406c0fc25526e2b102c16a1921ff2b64be48a02e00824e1362dc0d50003ce18503f30107122b0db3380a700328c47214b22c5f703f1c101a51522c04b0003ce14852732e57059c22901e11d11916928621b37654520101804406c0fc25547659224b02c16a1921ff2b64102e74ef27a0280f50ad,
0x13b011e2f42550956710009143e23d440407418340a4183395ba5c80a743c43e44a2850321722f45ee4b80a406925400e0fe0e25924ea0009143e20744183395c80a743c43e44a6d60dd2551ca0ee0850006180025d512700094a3e207443c43e44a6d644244f2542da05537e66763008f12a1c411e18e1021412f405840401f06b0900820003ce3da3e23d40391831f30a523026422e56905a08f53b0013b45612144760111661c118748f0000030391822c66911d655e12503f04302d0b205b5965b10b305740936a3da1d418707a0220b00745a23274ef4e75453ad5924ea59c4ec0000031473e903b0dd0a71d530000122e05816e08b1441460003ce03b5b65b85c45cc1f31d438806b0f20424b83b107d17608e0335983af06005f06101f40424a02a01c30f36b00122e0090110370003ce3d40390a50db18e20321b56a1651672b635a58f62200856947610d1c11870000030051250f50ad14c3ec6793405a835648850f51051142f11e2f412500218e1380061c207f5ab03100c1d61d51d41c005a25446d1665d40035dd0080d51c163b36100f33a54f0009143ce18522e00a19f08306609d36040419c06b03004d02102654525504609e0c45980690a40f21d037a4b83b10e12ef37c67d5a53b34fe0006143f91cc43945900218e1380061c207f24a3af36b38e09b3b005911c23007232807615b22e2010fd03910128563b36100f33a00b58d05236905522837e3ec0885ab03100c1d61d51d41c005a25454f46d1665d40035dd0080d51c15f12f40009143ce1850db12536f24c40905715227a4ef07a0bd2a559647830526a33a29b0e112540424a5983af4b83b130f36b1b203910128505911c23007232838e08909b3b05452010fd00b45a16658d0523690552280001be3ce18503f3010711bc0db2273391f237c04d19f2e404c0ca03c03d25504604506906a09d03603a02104807017611804209a03302a01c0001be3ce18503f3010711bc47747d48548b1ec0056c86dc3d34743391f20a512500a2ae25a1763e03ea40424a35b3eb11608407615b22e35a2b63df5301800f7,
0x10240b610510715c00094a3d407440a1eb0a70db22b07143c44a2300952540285a80184e802c4e903267101e4eb1725ee11e2f418e4b80420930e12300900820db0b45cd39105f1715f45f51de2be41e3d41171da62b00000f2671e505a11513863014d2060f808f12a46d5d40035dd0080110371c10003ce3e23e63d40391831ed28539067367602c24b59210e67019d11a0960a105d01b32836040424a00f0193691723b011e2f43275a20740009143e23d407440a41841c5ba5bd5cd32c32e3301f20a72300560396710023620184e802c4e901e4eb0130b800601932659803309a0285a837e3820162da11e18e18740401f0e12301da62b00000f2672431411151380235dd06f0900820db0b404004b63008f12a0600f15f85fa1f017634007b6090ac0a908004e03f04302d07e07728537b2f40542420000031473e90391834101e81ea1ec36139067367667419d11a0a105d01e22901b32836040424a00f0193691723b011e2f44ec59c0b00009143e23d440407418340a41832c5ba5c532e3303320a72300950db0b42540285a80184e802c4e90325ee4b80420be04004b67101e4eb37e38233611e3af5980330c302b02f0e123007b6090a908004e07e0772f41da62b00000f26700405a11513863000908f12a0235dd00803806f0000031473e903918332c1f128555e1250b205b5965b10b305740936a11e2f400924a40405d0a109008232b4f35fd2850c302b02f0be04004b06107b6090080a908004e03807e0770000031473e903918332c1f10a72300f20db0b463005808f12a2853775ff4f46000c406b0900820e123018702b02f04004b0000031473d403918341032c1f334011e4e74ef05067337e0550160900823c90732f414d2060f834004004b0000031473d40391833395c05ba5c80a72851726763b011e3ad5450260212851da62b00000e2671e505a1151380235dd0085d40030110370900823052f40db0b463014d2060f808f12a0000033e23d40391833395c05ba5c80a743c3401726703b011e4ec59c0920c60000e03e24183390a744b30525400e674032172,
0x111e2f43ad5450260210e12430db0b463005424208f12a3240003ce3e23e93d40391834105c75c832c43c3392971720184e85ee11e2f405431718e4b80420003ce3e23d40394185c843f0a52433901da62b00000e26724314111513846d5d40035dd0080110371c167430501b3280900820132280193691720db0b463008f12a3b011e2f405424236a4090570e12971940003ce3e23e93d40391834105c75c832c43c33943e32409525402c4e903267101e4eb25803e0f604142f1720db0b463005424208f12a5ee11e36e1d118e4b80420003ce3e23e93d40391834105c832c43c43e6fc0a529708407605e2be03904604559832602700200612709537c0210480240363350c45395453ad3ac5404042da01637e06906a4b85ee17220a0285a81a939c38211e2f418e2973244670e13401da62b00000f26724314111513846d5d40035dd0080110371c10811ed0900820db0b463005424208f12a0003ce3da3e23e63e93d40391834101eb3df00a0000ef50a0120140790942be5d74cf2e315d11061800f0009143d40741832c943d43e44130037c3260190b80a314f01b32930f01c02a25d29a2c159804518119d1b91820690d806a4b85ee03225400f0184e809567101e4eb02c4e937c6304f11d30480245453ad0009143e23d440407418341040a4181eb0a50dd22643c39c0c20536172e300237a07915d0940392be0210360b80a304604559832602719d1b909603a4042da01637e1820d806a4b85ee1722f461800f0009143e23d40741832c941040a41832c32e0a50dd2266fc43c22a37c13569000f0009140742c94411b22fe3001b407137a00a0006180c208306609d03004d0020f605600094a3d407443e4411b26c82be07608405e3d622e3eb03004d01820129a6732be0020064f600001936901b3280132281723b011e2f43ad54502202461800f0543170003ce3da3e23d407441017c40a4181eb0a73403eb61803004d0182010b610529a67023000f1723b011e2f43ad5450220240009143e23d407440a4181eb0a707143c2be3eb61867436201322803004d018201545022,
0x10003ce3d40391826932cf40403a0362da0130003390dd0a522b4401d61030e03e218e36537e22e0543172970be0f20424b85ee17227942f0003ce3da3e23d403943c3391ea1e80dd22643e4180a522a1a339067667467003c08630f36b2cf05a08f53b0b40db01301936937e05522801d2261d604004b1da62b00000e35168700c0235dd06f0e118e00122e32811e1a318702b02f07b6090ac0a908004e07e07702433e02a3612f400903f04302d0000031473e903918243c3391eb3420513993b10d85890952546763056740321722f406d3b061800e0009143e207443c3391f20db0a74181d632930f01c3424ef4e75a23273820210480e10225453ad0003ce3da3e93d403918243c3395b95ce1f01f20dd1a31d63f539d1a30240000030391821eb1f33614043351d11940362da0133901da62b00000e26700463f59a56846d5d40035dd00802c4e901e4eb01b0911df2645691c14b411e18e37e01d0c10650075203793e30090110370e015b1b61030de1023615f00003ce3da3d403918243c3391f00a547248822660543e1f234218d08408500002c4e901e4eb0022580f61340760514fa0d71fb02734260300e08f53b00104142f4b411e2f405424218e2970003ce3da3d403943c3391f00a522643e1f24103610120140940ab0cf2aa2850790392be0363353aa1e21d11945a23274042da0160910f33fc0b80f61da62b00000e26736563f00122e68700c46d5d40035dd0080110371c104604559832611e18e02737e2f40542420003ce3d403943c3391f00a522643e1f241022a29700a0006180c208306605300200600f37a0009143d40742c91b24412fe3001b42851720db0b46733b011e2f44e74ef07a0bd0e13bd2971521181dd3246181da62b00000f26705a11513863005439f08f12a0235dd06f0811ed3613df02b02f10214128518704004b13111207b6090ac0a908004e03f04302d07e0770000031473e903941418322311e2f44e74ef07a0bd3af59809e0d708e0e122336420d2103d622e00a0002ae28e25a23200f0542420003ce1bc41017c1e93383241726763b0,
0x12cf18707b6090ac0a908004e07e07722811e2422f400903f04302d0000031473e903918243c33943e1a33900fe0e20c60922d62d72f037e1a31da62b00000e3516870235dd06f06b07d27942f0c41760bd07a4ef4e70f10b059c4ec11710e5924ea37905740936a05b5965b10e129738222600122e1031b603100c0090b404004b1b70db39c0912c438f2cf18707b6090ac0a908004e03f04302d07e0773420000031473e903918243c33943e0dd2423900fe0e25924ea0c609259c4ec03c08630f32901d03605d4042da01604609e59832602700094a3d407440a43c33943e0dd41e4100a75ba5ce5c02291a308f53b00105424225839000e02c4e901e4eb5bc1d64b404142f1a30003ce3d403940a43c33943e0dd22641e4100a529701f0612971c44042da01637e27942f0003ce3d403940a43c33943e0dd22641e4100a522a1a300a0830660530cf4e30d05466010120140940562d737e3ac1e106b1760bd07a4ef4e747211710e37905740936a05b5965b10020f60850fe0e25924ea3aa09517f34d25536130527942f0e11a302b02f04004b07b6090a908004e03f04302d07e3826181da62b00000e35168700c0235dd0ac07706f22e0543171870000031473e903940a43c3391ea43e0dd41839c39c03605d06b4042da0160d00110374426013da4ef4e75453ad5924ea59c4ec3aa2580a542f60500e0f73b52d922e0200003ce3da3d403940a43c33943e0dd2260a72f62fa2fe3001f02293ac0ef24100094a0742fa3001bb3aa0120140942be0cf00e2850b80f604609e0c45983260271030e00009143da3d403907443c33943e0dd0a72f62fa2fe3001f32294412c939c55e1250380b20b30000031473e95c65be1f13793da0f20be4ef4e75453ad5924ea59c4ec0003e20dd4180a75c936108f53b00105431725839000e02c4e901e4eb5bc1d64b404142f3610003ce3da3e23d403940a43c3391ea43e0dd2264180a51a34b80421181a35ee17227942f0003ce3da3e23d403943c3391ea43e0dd2264180a522a36104763f00135159a26422e3b43f65690110371c10f31df123,
0x107e22811e3842f41da62b00035168700c00903f04302d0235dd0ac07706f03e0f60000031473e903918243c43e37937905740936a05b5965b13da2854ef4e75453ad5924ea59c4ec0e138018702b02f04004b07b6090ac0a908004e03f04302d07e0772973820000031473e903918243c43e0dd38406101f2c04042da01337700208561802c4e901e4eb38400700122e16c0df10436c28537e34218e2421da62b00003e0f635168700c00946d5d40035dd0080110371c10912cf27942f0003ce3da3e23d403918243c33843e0dd2260a538000a1c80830660cf0123020790940ab28a03e0f63d638005303905622e0540990003ce3d407418240a43c43e17c1ba06f4413773775ff4f44406000003381f328506101f2c06180104042da0132850009143d407440a43c33843e0dd0a51ea22822b4181f236c0780672e40cf01201407909428a0530325ee4b806a0d832f2f40020f608500061802c4e901e4eb3aa0ab0392990100009143d407440a43c43e0dd0a522822b4181f24412854e336c22e2850cf00f0090150003ce3d40744412fe3002f92c939c1050b62be0020f605600094a3d407443c43e4416c829936400f17606005f01f0e90960512982990a103a0009141bc40a3380dd0a51ea2281f21f04772c019d11a1dd1482c000f4f92f45965b117606006b05f06101f0960e90a103a4042da0160009143d440a3380dd0a50da1ea2293420120140390790940ab05601315707c01b32930f01c02a0020f60850002f702c4e901e4eb37e0162da40403a1a32f428a2c100f0009143d407440a43c33843e0dd2260a51eb24219d11a4f11d30960e90a10003d440a3381eb6ff1a367637e0550162280e118e11e2f400924204004b0912cf18707b6090ac0a908004e03f04302d07e0773420211a30000031473e903918243c3392972430db0b43fc22822e3a505409911817606006b05f06101f4042da01637e3820184e827942f0e10265453ad0003ce3e23e93d403940a1ea43f6fd0dd2423901da62b00000e35168700c0235dd06f6746700e118e01b32801301936937e055016091,
0x127a02837e0550162282f400940424a0e118e38f39c02b02f04004b1311120912cf18707b6090ac0a908004e03f04302d07e0773ec0000031473e90391823f10120140390912cf0790942be5d703e0f614b3ed03004d0b70440003ce3da3e23d40391822f644744144f07143e3ee00716c37456500107606c22e00901126f0df10409501249f1f519308405e17f0ee0670b70003ce3da3e20391822f644744f0716c61b33ed1a94e711e2f420a69200f0090008de3e643d3380da38f37e05567301622811e4e74ef0500730e138f2f40540990003ce3da3e23e63e93d403940a43d33939c08407605e2be0390020061270953791da62b00026763f68700c46d5d40035dd0081c14cf03603a4042da0210480241763bd06005f5453ad0460455983260271030e006906a4b85ee1720db0b43fc06b0613c907301637e38211e2f422e05a08f53b00105409969200e01103718e0003ce3da3e23e63e93d403940a43d3390a538f52100205660b59961822e0090152be03e0f62970003ce3da3d40742f62c944143e44730037939c0123020790940ab0003ce3d40742f62c94413006c92975f437b19d11a0960e90a105d3ac2853241031b60310b41b70db2c438f0df1043e204004b2984b83b10323b00b80024f602b02f01936901b3280136181da62b00035168700c0235dd06f0cd02602402254520101837e0550162283ea0912cf40424a0e118e18707b6090ac0a908004e07e07711e2f400903f04302d38403e0a32973790000031473e903918243c3ec05d0a135b0610003d440a3384770a71f13ea5f437b19d11a0960e905d3ac2322e400000f1ca0ee09509d0390513df2850009143e23d41bc40a33822847736c4850a744144f1b207132e1ea4181f03e217606005f0001f21ea1f01e85bb3ac05d0a10603ac00040a1f24774850a71ea4181f03373df1761180930a40d800040a1f24774850a71ea4181f01ee3373ac20a0184e81bb3ad00094a33843f0dd3840120140790940b70440024f602b02f01936901b32861828a3aa0ab03929901337e0550160912cf18707b6090a908004e,
0x10090235dd0085d400301100b1c11662602e21da0003ce03f0752240613ac29a28e00a2e33c92791091981ed0514fa2853b80a511c2070130532e40003aa5d701011015d14d2060f807f0471151c22a80fc19e0184e802c4e901e4eb22437f2270a304142f18705a12a0000033da3d418343c03f22b0dd3f44f600000e4b43cb07d1d65303b52d932f1831772f407f1c20009143da03f40522842241e22b0dd1bc06f3393b808500003e19612500231f00000343c40943e44244a0741bc06e2a864d3b827d0050042a80009143d403818340b03e3ee5f437b19d11a0cd0260960e90a105d3ac2850240225452010183f42680f50024f601936901b3280132283ea0e13f312c29c32418761819a0e03db1410811ed3f21da62b00003e0a30ec1150235dd0ac07706f37e3ec02b02f22321e0f80051cf08239c40424a11e2f40540993ee0000031473e918343c40a3f62be03e0b80f60393790003ce3da3d443c40a2c90744414472f643e3f417606028505f06101f1a303a0003d440a3381e84770a53f306101f2c06182420e11d52853f24042da01329912c29c0184e803967121c2661873db05412a01e4eb1da62b00003e0a30ec1150235dd0ac07706f37e38222321e0f80051cf08209939c27942f0000031473e918343c40a0dd3ee3626766746700e13f12191e207b6090ac0a908004e03f04302d07e0770b80020a34f600002b02f01936901b32801322811e5f21113ee61800e0000031473e943c40a03b07422b3393f21764785983af68d06006b05f01f40424a3b602a01c30f36b00040a22b33932c0db0710a53f107b6090ac0a908004e03f04302d07e07739000e0184e802c4e901e4eb5bc1d64b40e11d50000031473e943c40a03b07422b3390dd3ee36905211e3820000e03da3e92273ec11e4eb03b2280160000e040a4152292233db00903f04302d29f0f849421b2034d12233f10000031473e903939c19d11a2190500cd0260960e90a105d3ac2850240225452010183ee4cf0323b00020064f601936901b3280136181da62b00000f35168700c0235dd06f3ea0bd07a4ef,
0x10003ce3da3e218203e03b40b41141f4194084071b719b0df62403100c5521cb09c55300091418203e03b40b41141f4194082c840354520101704808b0002290db0a51f36fd4090ef0ef68f6113020ab0d001103744207922e0200003ce3d42262293341f03002c86c940201201465137337200a1c861800f0c208306609d00700122e00901516c0df19b0b434a2970003ce3da3e23d418203b0744114194411b20712f63002c940121d0f362412b00700122e37406c4f00040090110370ad0120140790942995d703e0f614b0b610503004d0b70442680f50003ce3e23d418243c03e03b40b41141f41944107143e3f930000122e0200355a80174e803b4eb0293b20003ce22903b0dd2860a611400700122e0cc0f01330645aa11e2f40202280160003ce18222903b40a2271760bd07a2a20d05464a23913452ad28621b2032a035b29a00a1ca04004b15104c0ca05911c2070670ee0951d02b80514fa1090504ef27a0280e13de0471152853b81981ed0323b00020064f600001b3280132286182243ee37c69200f3ca13111222737e3ec02b02f37f18707b6090ac0a908004e03f04302d07e07739c2f414d2060f80000031473e91833f61763bd06016e69105f01f40424a3b602a01c30f36b0e167300094a43d22b0db4070713393b819d11a2190504ef27a0280cd0260960e90a105d3ac2850240225452010183f43ea0e13f332419a0e03db0541410811ed3b80020064f601b3280132286181da62b0000100ec1150051cf08209946d5d40035dd0080110371c140424a0003ce3da3d403818343d22b0db44740a37c05e0840762be00f03937c3db1cf0820009143d418343d44744140a07441007143e3f43f134f1fb0e167300043d22b0db44740a0713393b82232f43ee21e0f800536522e0040200003ce3d403818322937f07909d2e46905092ad00a3aa5d72e315d0ad0f50024f600001b32801322861803e0b80a322418701936911e3f44b03ec02b02f1981ed1d02b83ee07b6090ac0a908004e03f04302d07e07739c3f62f414d2060f80000031473e918343c2274cb00000f,
0x10000031473e943c03e3394410dd40b00a6182ae28e25a2324120240220cd06e02654520101740702701d3280e141040424a5983af30f36b28540e02b02f04004b07b6090a908004e03f04302d07e06d3b00132fa2273f60b80a31da62b00000f0881110235dd0ac07706f01936911e2f428600536522e18700402039c40b0000031473e943c2294145f437b19d11a0960e905d3ac28535b0003d44773380a71ea32e3361e841217608e09a03305f06101f02a01c0003d447747d48b1f20a541055e1250bf0d30d20c73d70070011140a60642a55964785983af2191e265763340905715217606031105f06136002402254520101740722702736901d3283e40e103a03620a00f11b41004004b07b6090ac0a908004e03f04302d07e0773ec02b02f3f640424a11e28600536522e18700439c4f92f40200000031473e943c22922a40b0020a33f91bb2010174073a522702736901d3283e44f61493af15936b11e2f428620a40b6181da62b00000f0ec63f00122e02046d5d40035dd0080110371c10003ce3da3e23d422618243c22903b22a44141010b06c29728a0d044211a1a807929903000a6180c20830660530670780690a409317608e09a3110c309e0240224b83b10021da62b00000e0ec63f00122e46d5d40035dd0080110371c10a33f90210265452010174073a522702736901d3280e104504640e3e45983af11e2f40202860003ce3da3e23d422618243c22903b22a44133940b06c10b0300120140790940ab2be0cf00a6180c20830660530b834b1340021da62b00000e0ec63f00122e46d5d40035dd0080110371c10a33f90210265452010174073a502009b22702736901d32811e43647f2860e140b0003ce3da3e23d418243c22903b41944133944740e3f90020a34f603c03d6181da62b00000e0ec63f00122e46d5d40035dd0080110371c10210ef17608e0335983af06005f06101f40424a02a01c30f36b4073a502009b22702736901d32811e43647f2860003ce3da3e23d418243c22903b4194413394470a540b00700122e16c19b0b403405c0de19a0e040305415a,
0x112b21d0f329728a0d05461e40450c303359832601940b02b02f04004b0ab0940792993f93f60e11d50c207b6090a908004e07e0530021da62b0003626033fe13a68700c00500439c53b0010235dd0ac07706f04138403e0a33f202c4e90495aa01e4eb04f43537e38241427942f22e00903f04302d1870000031473e943c03e4410dd34f19d34f44130f32901b14f0100184e802c4e901e4eb0b61bd0ad13208118118206a4b85ee03212709519b0df00700122e0251ee4d00d70003ce3e218243c22b03b0743380dd0a506f1b61b81ba7053346a03011804102461f019d1b958714803d1820d806a1762322850930be0424b85ee03212709540707622038a00122e00901126f03405c06c10b03001249f0cf00a46261834b13402a01c30f32901b14f0102460184e802c4e901e4eb05e0660531160d40003ce3da3e218243c22b03e03b3384410dd0a52fa2fc2fe40b06f1ba44740b55e12503f04302d1f11db00a00003e4dc1201420b503004d0bc0c90000031473e943c1bc43e44244444a44c07136200236210f61800700122e0540990cc3770f01333aa0ab03929903e31f0003ce3d418243c03b07444143e44244a40a3f90e11d500500439c1d611e22801337e3ec02b02f4142f400903f04302d3f90000031473e943c03e3393f267700111911d0ad0f519207608418d3aa29316a0850020a322e03405c2a86766746700e141518704004b07b6090a908004e07e3f24f601936901b32811e40b37e3ec02b02f4142f46181da62b00000e13a68700c0235dd0ac07706f00500400903f04302d39c3f60000031473e943c03e3394413f94f601936901b3286180021da62b00000e15313d5a53b346d5d40035dd0080110371c10a33f92d208b4070c403307d01c0f20424b83b141040424a5983af30f36b0003ce3da3e23d418243c22b03e03b33940b4410db0a541555e1251f10b50495aa1db0c904f4350850184e802c4e901e4eb0021da62b0a34f600002b02f4b45bc0e11d560300e3fe13a68700c00500439c53b00100903f04302d1870235dd0ac07706f04137e38241427942f,
0x161838402c4e90495aa01e4eb04f43506107b6090a908004e07e01f4042da0e11d511e22801341837e3ec02b02f4142f43f21da62b00013a68700c00500400903f04302d39c0235dd0ac07706f03e0a30000031473e943c03e41632930f01c02a01b14f38402c4e901e4eb25d3ac2851a361805e11618d0d400094a3da43c22b0743380dd0a55bb06f1f04472c000a00025a23200094a1bc3381b21b81ba1e91a32c02e13f300f1a303a28506101f0009143d422643c2280743380dd0a547740a34f00a2ae28e25a2324120240220cd06e05c03400700122e0811320ad4172680f50265452010184151873fd41604004b3f60024f601b3286180e141007b6090a908004e07e40424a5983af30f36b2853f20b81da62b00003e0a313a68700c00500439c0235dd0ac07706f01936911e34f37e3ec02b02f4142f400903f04302d0000031473e943c03e44141855e1251471565941200c93aa23c12617e0dc04f24c4090a81241390a00492a55960a70ea0a608a00700122e1873f603405c06e0514fa61800f0090e141007b6090ac0a908004e03f04302d07e07740424a5983af30f36b37e3ec02b02f3ae2280000031473e922803b0741f20db1b20712f61806fc30041700700122e00901103703405c06c0811320ad0120140790942995d703e0f60b610503004d0b70442680f50003ce3d418243c03b07444107118043e4150f321d12b3e10009143d403e03b40b1813fd05d11a0d00110374b31e13fd3ac23200a0000c208306609d0394150b419b16c00700122e1870cc0f01333e20540996182984b83b10323b00cd02602402254520101824603e0a31be37e3ae2283ea0b61050e141040424a5983af30f36b2850000033e23d422618243c22803e03b3384410db07140a4161b95880514fa0d054637e2f457947601126f1c13aa5d70cb61800f22e14d51d1d91870000033e22262280741f21b20711f018143f4192c83004150120140390790940ab2990b70442680f500094a3d443c07444107140a43e24655e1250bf0d312e10c0bb0d20c71080ed0bc00a3392d42162460660830b4,
0x104e07e07701f4042da0e10f718005a53b32f28507f04763f00122e1c200236261822418741638403e0a31d502c4e90495aa01e4eb04f4353b52d911e2280132ff37e3ec02b02f4142f400903f04302d0000031473e943c1c007909d2e40d04b339318005a53b3911311122fe2ac0c309e0d715b2560515983af3aa5d70b80cb0ad1982eb0070cc1012f107b6090ac0a908004e07e0773f64fa40424a4b83b10e136304763f0012851d524604004b0f50024f600001936901b32811e1c037e3ec02b02f4142f461803e0a322441622e00903f04302d1870000031473e943c4412ff3df34015b1ee1d02b73ea0510ad1981ec0073d22b512b1cf24628561800f0540992240003ce3da3e23d418222836c03f3384774850a76c440a2f10cf0120140790940ab05628a00a0000c207b6090ac0a908004e07e0770830660533d607f04763f00100903f04302d1c200236261822438403e0a31d502c4e90495aa01e4eb04f43533a04137e38241427942f24618704004b4160000031473e943c4410dd1c01c014d37808167a2ff24f0003ce3e203f17d2463354ef4e753005a53b0011874163b52d91d607b6090ac0a908004e07e0775453ad5a23274042da11e22801337e3ec02b02f4142f400903f04302d0362460000031473e943c3391d52f10c415b2560514fa18304763f1773aa5d70b80cb0ad1982eb00700122e3f60cc0f010128d07b6090ac0a908004e07e0770f50020a34f600001936901b32861800e22418741637e3ec02b02f41411e2f400903f04302d1d50000031473e943c3394412460e16762463f12191e200094a3d443c22b0743394410db07140a28d28d0235dd06f15332f1581696723f62950d054611a1a807929728a07f04763f0010091c20560c207b6090ac0a908004e03f04302d07e0770530020a336261800e2240184e802c4e90495aa01e4eb04f43533a04137e38241427942f1874160000031473e943c3394410dd1d555e1251471560120141e034f3a317a17e0ed0bc23c10c0bb14f25d29a15707c01b32930f41028a2c13ac28508e0335983260192c0002362,
0x111b24a38f1311121c020a1d56181da62b00000f13a68700c00500400903f04302d39c0235dd0ac07706f0000031473e903e22a26d0792be69012964700700122e3fd4f016e69103004d0b70442d208b40718704004b3f606b01f0c403307d01c0f20424b83b141007b6090a908004e07e40424a5983af30f36b0e16730020064f602b02f3ca01b3280132286921311121c02f16181da62b00000e13a68700c00500400903f04302d39c0235dd0ac07706f0000031473e903e3391d50500734ef27a0352150120143483473fb3fa35e4cf37e0e10450460d405e00a6182b926d3b907e2092591ef31b0021da62b00013a68700c0235dd0ac07706f00600e2e55983af1d51871311123ec2f402b02f1c000500400903f04302d39c0000031473e903e33922a2f101201434826d3b907e3472722593dd13a68700c0235dd0ac07706f0273691e02273f603527a4ef0500730e103a03640424a1d518713111200500439c37e3ec02b02f2f400903f04302d5d731c17a13720034a2743624cf00e1c00000031473e903e33922a0712e503c4f62e56181da62b00000e13a68700c0235dd06f2f103d30f36b0e12ff07b6090ac0a908004e07e0770734072273f602736901d32837e17204004b3b01d51871311123ec2f402b02f1c000500400903f04302d39c0000031473e903e33922a0714413620792be69000e14b12906c3d50073fd00522606d3b001d32800122e0162284f000402002736903527a4ef05003004d0b70440210265452010170003ce3d418203e0db3396fb2294090714410a72ff0841f50d044219600612522e05e2be4024a326d3b907306101f3791da62b00013a68700c0235dd06f4cf00e06c0440210ef41007b6090ac0a908004e07e07740424a5983af30f36b4072273f602736901d32837e17204004b3b02e51d51871311123ec2f402b02f1c000500439c00903f04302d0000031473e903e33922a07144106e0a52f128637e69200f11e2f40090114190003ce3e622643d03b0da1d50450d715b2560073f60cc10134f24604004b5983260192c006107b6090ac0a9080,
0x11c037e3ec02b02f3652e522e1872f400903f04302d0000031473e934822e14d0073782eb1ec0003ce18217c54b26d15313d4100003d442247747d48b48f0a51d555e1251e326c19d2191d31760f90570d105b35b2960a840924c04f0dc1081390a023e0a75962a504912612e0a608a1091320810073f63fd34803405c13a0020064f602b02f3ca01b3280132286181da62b0000ec63f00122e1870235dd06f0bd07a00500402534a39c0504ef27a0280e141007b6090ac0a908004e07e07740424a5983af30f36b69201003f04302d1311121c026d2851d50000031473e903e2e54120240220cd06e02654520101804406c0e141040424a5983af30f36b2850003d40db33822b0711e830140913a0120140790940ab2be0b70440182015450264173d622e0811321090504ef27a0514fa2e518704004b3f60283fd3480e141007b6090a908004e07e40424a5983af30f36b2851d50020064f602b02f3ca01b3280132286921311126181da62b00013a68700c00500400903f04302d39c0235dd0ac07706f4cf01026d1c00000031473e903e30034a24c4090a826c55e1251e30a75962a504912612e0a611404f0c90bc00a0c208306609d03923b19d2190501d317614517107439558a1950e35a25ef06813b1b821f1c62f14fa0bd07a4ef27a0282273ea0073f60cc0f01330e141007b6090a908004e07e40424a5983af30f36b2851d50020064f602b02f3ca01b32801322869203f04302d1311121c06181da62b0000100ec63f00122e05418700509939c0235dd0ac07706f26d0000031473e903e40a3483eb0cb10f29a00f3ac05d0a10510540992850003ce1821bc4773380a736c1e822840a1f017c1813002f14120240220cd02654520101740722702736901d32806d3b01093e60500bd07a4ef27a0e141040424a5983af30f36b2850003ce3da3e23d418203e03b0db3385ed2292e50792be69012906c00700122e3fd07b6090a908004e07e4f003527a1a903004d0b70441bb2010174071873f601622802736901d32817204004b3b037e3ec2f40020064f602b02f1493af15936b,
0x107237e1c000122e07e18702b02f04004b34811e2f400903f04302d00000314703e0da22a33932c0712f61b20a534a4ba1fd1f302e0083bf18704004b1b51b419704e34814052223d57c1311121160841f502b02f6902e40006183aa5d700f00903f04302d0000031470740712f61b244744f2f83001b444134000700122e0090111660cc0f00003ce18218054e2e500a0003aa2932bb1bf0d913c14621f1c65a23271c92750cb19216a0fe2782bf3161d95924ea61800e0009140740dd3390711b20a51f303b1811f812309126403f04302d54f1b419704e3483db1f80052861875500042e50c54e911e2f402000000314703e0da22a32c0a52291c02da11e2f402001640403a1c000000314703e0da22a32c0a522940a2e51764785965b109a0335983260270930424b85ee1720db0b404004b3700a93481c41030e002b02f00500428618711e2f402000000314703e0da22a32c0a52292c91f832930f01c07101d2c62230874350293b254f3700ac02b02f0a906b01f4042da01607734800509928618711e2f40200a100000314703e0da22a32c0a52296ff40a1c03260271030e03fc22e0050042865984785965b111e2f40203ac0003ce3da03e0da22a32c2295bb1f21ea1f00ac0c00c801d32930f01c02a0050042863fc3864760110f41c118702411e2f454f0200000033e803e0da22a0a52291f21eb0a900500419a0e03db14d2060f81021410c41764785965b109a0335983260520930424b85ee09b33002a01c30f32907237e07727942f0003ce3da3e23e803e0dd22a32c0a518307e02a01c30f32901d0c80c03ac1c43703db47859832602767803b4eb27d5965b101f4042da0160900820050040202860003ce3e803e0dd32c0a51832290770cd4a526e1ea0d05461f80235dd06f07f2a328118d3e24b83b10323b005e0840763405651010cc1d02b70071af0fc13a0bd07a0514fa28535b3b80020064f60003ca01b32801322861822410919826d3f624604004b0504ef27a0280e11d507b6090ac0a908004e07e07704763f00140424a5983af30f36b5a53b369200f131112,
0x11da0da00509928611e2f40200003ce3da3e23e83d503e0da22a33943c06f0a722940a3001b22550212553613052f40265453ad0009143e20740dd33943c0a76d64183a430f08603c31700e0d90e35a232732901d2263a40c30be07100122e39c0200a542f1da0da00509928611e3e50003ce3da3e23e83d503e0da22a33943c06f0a722940a3001b21f134d0120141a528c5d715707c5d216004c08d00094a3e807406f4523001b245531732d66a01d32930f08603c08d04c0293b222312c1992e56710a542f0cb61800531728659809e0461341930121f91c20cf3a300e0d90e35a232717f1e11510780690a44b85ee06d34d2551da0da0210265453ad3053e45490162f40200003ce3e23d503e0da22a33943c06f0a722940a3001b25c05c85ce4183a427f01201428c00a0006183aa00094a07406f4523001b22f62fa2fe1b61b43a36711f80db0b46300c609259c4ec0009143e203e4040740dd33943c0a703918339c00a61818d1160d415107806906a4b85ee09b04004b04c08d03c03d30f3290723480023620b80a31da62b00000e26700463f00122e18768700c0235dd00806f04604559832611e05202b02f37e1c02191e22f400903f04302d00000314703e0da22a33943c0a520037e07201d32930f3a00f466a16c0df1040b40db1f827b0ad06c04411911d1b813b0d90e35a23273aa29316a1c13a420018c1fd1f302e0083bf18704004b1b51b419704e34814008500061800e1be0210265453ad0fe0e25924ea0c609259c4ec11e0e134a2191e22680b61050f52f400903f04302d00000314703e0da22a33943c0713620212553613052f40950265453ad0009143e20740dd33943c0a73014181f81850c066a14613c0d913b23d5a23271441e90c611d34c59c4ec06500765717b0b90970dc17e0120142c71fd1f302e3bf1b51b419704e14027434004604506906a06c5d703004d0b704402104808b4071332e51f81da62b00000e26763f68700c0235dd00806f0c45453ad40936a0050042260f207d1764785965b109a0335983260520930424b85ee09b33002a01c30f329,
0x107234837e1c02003bd00e5453ad0e105007323f4ef4e711e2f402521900000314703e0da22a33927600a2b967b1c10f41b419704e34826e1ea21b2032092591ef31b00200634a4cf3d64f00c403359832605202b02f32f4a46181da62b00026700463f00122e18768700c0235dd00806f14c37e1c02003bd00e0e10500734ef4e711e2f400903f04302d23f00000314703e0da22a33930021937b4f15f40001e832d20005907c3050d90e359832605203c08607d2551a405b5965b114417b05740936a14639c0051d40745a23271760bd07a4ef4e70f10b059c4ec11710e5924ea2886033fe53b6050f73b52d90240225453ad30f32911e07237e21902b02f1fd1f302e3bf04004b1b51b419704e3481400021da62b00000e26700463f00122e18768700c0090235dd00803f04302d06f0a336255b3681770e120000000314703e0da22a33943c23f09e0460b82d50c423f22e12961805831700e27608d0003ce3da3e803e33943c06f0a74521f347d41441641c0394553003050314960fb0e50a00fa10a08a0072ed2573060c00650c11730c85530543a10003ce3e803e40e41441641c03918241f2553da07d07108603c31700e0d90e35a23271f80670780690a43614b85ee1720db0b430f32901d0c80c026422e5690110f41c139c0a542f1da0da5500c54e91230912550050042864ef4e75453ad5924ea59c4ec11e2f40200003ce3da3e23e83d503e0da22a33943c06f0a722921908603c07c0590710ac2191e206b05d0360560394042da0160240225453ad30f32901d2261f830500122e39c0a542f1da0da00509928611e2f40200003ce3da3e23e83d503e0da22a33943c06f0a722940a25503100c12c0fb0e50a00874350fa10a08a3d622e0645aa2c41992e511010f61800e1da0da25500509928611e2f45530200003ce3da3e23e83d503e0da22a33943c06f0a722940a30030530f08603c3170d90e35a232707d32901d2263a41e10121f91c20940cf00a12161808306605328a3aa0ab05603605d06b3da34d4ef4e75453ad5924ea59c4ec4042da01600e00122e39c0a542f,
0x169200e03f04302d1311120e11dd27600000314703e3390da24127b0ad0f506c04411911d1b813b00091403e43c43e44a45230103807123f13407619a0e03db14100231f11d11921e0f80009143da03e07444a30103b44718321a3db14d0b40db0072ed2ec16c0650c10df1040003ce3e203e3390dd43c0a741941f0392190021da0065e416b3b52d907c0592d60713da66f4ef4e75453ad5924ea59c4ec0e100094a3e840459d3390da0dd22b0a430141e20f3170022000184e802c4e901e4eb0683b20b80a31da62b0000100ec63f00122e46d5d40035dd0081c12f00c32d60713da1d40050040090110f420f07a0220b00745a23274ef4e75453ad5924ea59c4ec0003ce3da3e803e3390dd22b43c0a73001892f01893050b83170020a32000184e802c4e90683b22d607d2551a405b5965b11440b059c4ec17b05740936a1460745a232767105801e4eb25801016d16b3b52d904142f2190003ce3da3e803e3390dd22b43c0a730003920f2550ea2940495aa29d67222e12439404f4351953960683b20ae21a2d60713da4ef4e75453ad5924ea59c4ec0514fa20f67101e4eb25860301008f53b0010090110f404142f0003ce3e803e3390dd22b0a73000391f22193da07d0713cb28f01d2550645aa03b4eb0874350293b24ef4e75453ad5924ea59c4ec0003ce3e803e3390dd22b0a718203922920f24129316a0b704408500061800094a07443c43e44244a3000712002ba1080dc04f43527b0ad0f52a811911d1b813b0683b207608418d1c10590ca1603483aa29316a0856921311120184e802c4e901e4eb0021da62b0064f600002b02f4b45bc1d660300e3fe26700463f22e68700c53b0010091870235dd00803f04302d06f04142f11e5f211127600000314703e3390da0a51dd1dd20000032d07e02104406c3000481d40052260f207d07e22520f11911d0c64df3d859c4ec3891b813b68a3dc34a4cf5a23270021da62b00026700463f00122e18768700c0235dd00806f00635e21514c03f04302d17609a03359832605202b02f0930424b85ee09b04004b33002a01c30f329,
0x102701d32837e05202b02f3691723ae22804004b3b024100000314703e33922a43c27600a18d1160d415107804c08d0001be3da1bc44744f4551b206f2680d105b5962a50640a608a1761520f905740963365700402736900700122e3e12273d707e2864f92f40200003ce03e0db22903b1820a71f21ea2c81f021900700122e0090151871af0651850c034815f2d121426e1ea00000314741941141f03b1824092c920f2c71fd1f302e0083bf1b51b419704e14027434004609e0c35983af0690a40be3bc31102402238328607e4f903100c49421b2034934925c76725534b83b101201434c11d0c609259c22903b20f3483aa5d700e0b603004d0b70440210265452010170e11dd1be10540718900500438800122e00903f04302d18701602701d32837e05202b02f3691723ae22804004b3b02412680f500000314703e33922a43c3000711f81850c066a0295ef5a20e30d91bf20c06500700122e02055639f2270c524b5920e20fe2751c908a0a60642a55960a70a20b514200a6181da62b00000e0885f146d5d40035dd0080110f41c11f801d3280003ce3e803e3390db22903b1820a70711b41b21ba41420f1850c066a06500700122e0205332270295ef5a20e30d91bf2bb65739f0273696334090a80970c91202864f94343e901d3280003ce3e803e3390db22903b1820a70714141b91f80d04421e41f508405e3e81c102736926e1ea1fd1f302e00803f04302d3bf04004b1b51b419704e1403d634028a06906a4b83b10b706c04403004d0020723483281960061250210ef17608e06005f01f0c303302a01c4f600002b02f0460455983af03c03d30f36b03603a40424a61800e22e0201870000031470743390db41922903b1824090a51dd0e019a1413db0009143da03e41103b1831894b80a40690be5ee03207815114f02c4e92d60710b811618d0d42f00c33da1d400507a0220b00745a23274ef4e75453ad5924ea59c4ec00200623f0184e801e4eb0683b22191f804004b1da20f3fe53b62b00026700463f00122e68700c0090235dd00806f18918702b02f34811e5f2111,
0x13ae2281fb00000314703e22a1dd0c00c83db2551870ea0a75965b11240a840936a27b10905006e0261580921950e35a23271c007134835b3da2854ef59538f13111220a00f1f85453ad5924ea59c4ec11e2f400903f04302d0e11dd00000314703e22a0da1fb37e07201d32930f0860ae0000e03e822a0dd0a75ce33741e1c01764785965b109a03359832605202b02f2851f80930424b85ee09b04004b33002a01c30f32911e07234837e1c007e2f400903f04302d00000314703e22a0da0a51dd3161d90073742a84f00ad0f519216a00522609525404004b0590ca16034854707608418d08511911d20067667467000226802b02f6180323b001b3280b80061da62b00000e26700463f00122e18768700c0090235dd00803f04302d06f0193696732882410e11dd00000314703e3391f84664e057f5bd5160d05461e41fb20f05248320234028a1961250323b00b704464703004d2d208b40704004b18900500438800122e00918706b0c407d0f20424b83b10020064f601936901b3286181da62b00000e15313d5a53b317647868d07e06005f01f40424a0c302b02f0335983af02a01c30f36b0235dd00803f04302d06f01322824128800000314703e3390a51dd00200604406c35e2151f802102604609e0c35983af0690a40be4b83b103c08607134821931102402254520101720f30f36b4f003527a4ef0500730e11dd1da62b00000e0885f10235dd00806f40718900500438800122e00903f04302d18701602701d32817204004b3b037e05202b02f3693ae22824127600000314703e33922a2883472722593dd0120142c71fd1f302e3bf18704004b1b51b419704e3481402743405d703004d0b704400226802b02f3d66181da62b0000235dd00803f04302d06f2120544cd1254cf03e0f600000314742341118243e44744f45543d40617c3001f806c0440210261f80022686180690a40be4b83b103c08607134830f36b0b80a304609e0c321931102402254520101720f5983af0e11dd1da62b00000e0885f10235dd00806f40718900500438800122e00903f04302d187016,
0x10020a320038402c4e901e4eb00094a3e207433822b0dd43c0a53001f02f61ea44f2410121f91c23c43c30d05461a50720070011d811010f1296180090110f431715707c01b28a0100003ce3e807422b45230006f3341f01ba60519c0b40db0950d05461e112719c1c10110f41ca0780325ee4b81961481ba0ae03d02a07101c30f32901b07c0590022580a328860301008f53b00104142f0184e802c4e901e4eb67e0252412760003ce3da3e23e83d503e33822b0dd43c0a50392a832b2b02ca2cb1fb2ae2c208500000094a1bc33843c43e44244a3010712884b52850235dd0085d400300b1c140f1810455983260521824410d830f3290720d00110f45461b906a1a51f61fb1180930be0424b85ee03225425801008f53b04142f0184e801e4eb0952260013db0c00c802c4e922e02507e0003ce3da3e23e803e33822b0dd43c0a503930141f2411762af2852c100094a3381e81ec1f01bb1fb0120141a517e0ed0bc04f43523c10c0bb0495aa15707c2a93170683b201b32930f03d0ae0514fa2410020a320025802c4e901e4eb1fb0184e828560301008f53b0010090110f404142f0003ce3e23e83d503e33822b0dd43c0a50393002760d04421e11270b40db06d19c1c10110f41ca0780325ee4b81961481ba0ae03d02a07101c30f32901d67e0200003ce3e23e83d507433822b0dd43c0a503906f41e2292411f019d07e18206a1761182850930420003380a532e3343361ea1f048519630f01c0710d05461ba30d1e112719c1c10110f41ca32901b3170683b20670780325ee4b806a0d82262570514fa1963db14d0c00c86030020f620025801008f53b2ed0c104142f02c4e901e4eb0003ce3e23e83d503e1f222b0dd43c43e0a503930041f1fb2550645aa03b4eb0874350293b20003ce3e803e0dd03918241f2291960354f03d627a1a90b834028a1961254b93b10b706c04403004d1bb20101740718900500438800122e18701602701d32817204004b3b00020064f61493af15936b6181da62b0000885f10235dd00806f11b24a20a00f00903f04302d1f837e05202b02f369,
0x109a03328519d07e1810d718904559832601921a01e4eb0009143da03e07433822b0dd0a503b3011f032e3341ea1e81832d60070012541210da01e4eb04f4350683b21140a612e10c0bb0495aa0651850c00d00110f45461a51f607222e0250811320ad1bd0b628001004c08d01b0003ce3e81bc33822b0dd43c0a503b30106f1f01ba41f3341ea60528b28e1a33ac28501f4042da0130532e400000094a1bc33822b0dd0a506f1f01ba1ea1b41b228000a1073a611921e0f820c3211b821f1c70bc0ed10813918b0001be1bc44a44c45203b30106f1ba1b41832545f519d1e404507e17609a0335983260194451210da0132da40401f3ac3644ae39707501030d36628001b28525432930f0003ce3da3e807433822b0dd43c0a503b30106f1f01ba41f48a2761850c00d00110f45461e40455983260192c028b1a51f607206500700122e02518b1391080ed0bc04f4351140a612e10c0bb0495aa0811320ad1bd0b614f0184e802c4e901e4eb01b25d29a0100003ce3da3e807433822b0dd43c0a503b30106f1f01ba41f6051eb2543001094a367b1c10f406e4a526e1ea15858521b20319558b25410602b02f00200620038402c4e901e4eb2af1da62b00032f2856033fe26763f22e68700c53b0010235dd06f04142f2860050040092761fd1f302e0083bf18704004b1b51b419704e3481401f811e5f211169201003f04302d1311121dd00000314703e0da0a53002b92680006180325ee4b80420be01b32930f01c0710b80a30193265980330c300094a3da3e23e807422b0dd43c0a506f1f11063aa10600094a0743001bb2af1850c066a1581e90f159c4ec0650076711c621f19513c1455a23270a01391240b90f91761180930424b85ee03224128a02a01c40936a0ae03d30f32919c0683b20020a32001da62b0000184e802c4e901e4eb32f2852796030103fe0ec63f22e53b0010235dd0085d400300b1c140f04142f0090110f42860003ce3da3e23e803e33822b0dd43c0a503b3003341f01ba2542da0130560940120140cf40401f3ac2852323a30683b206717f1e1254151078,
0x133822b0db0710a73001b21ea1f044b2a81a328e00094a1bc3381ba1b21e92a434000200626802b02f01b32828a2af0193690323b051f28b15d6181da62b0000102670041151383db0235dd00803f04302d06f14d2060f80132282761dd00000314703e3001b218328f34028a2af0b704403004d00226802b02f6181da62b00003e0f626700463f00122e18768700c0090235dd00803f04302d06f0193690323b001b3280132282761dd00000314703e3001b243e28b08500061838402c4e901e4eb2af00094a07433822b07130043c0dd21a3ac02a01c0c308e03301f0003da1f247747d48b0a520e3db0c00c82550ea0a75965b11240a840936a27b00910905006e0261580921950e35a23270ae08621a00256400004142f00628832002c4e901e4eb1dc18769203f04302d13111238401007134835b3da2851f84ef4e75453ad5924ea59c4ec11e5f21111dd0e120e00000314703e0da27607c05930d2a401b32930f00022b0dd0a733730106f48a21a0120141a517e0ed0bc04f43523c10c0bb3170683b20495aa15707c01b32930f0860ae2550ea0a75965b11240a840936a27b1090504ef4e706e0265453ad15809259c4ec1950e35a23276711280020f620002c4e901e4eb28a2af2581800f73b52d904142f0100003ce3e803e22b0dd43c43e0a75ce3373001dc1fb2ae2c21061dc0050021da62b00026700463f00122e68700c0235dd06f00623f02538401e4eb0683b22b92a802b02f1fd1f302e0083bf18704004b1b51b419704e3481401f811e5f211169201003f04302d1311121dd00000314703e0da0a520e03207806728061803010b06c05c03438a00122e0252200184e85ee4b81961481ba0ae03d02a01c30f32901b07c05921a1060101da0da0003ce3da3e23e803e33822b0dd43c0a503b30106f1ba1dc1de17609a03319d07e1810d72162d433968412104559832601940b2d60251480ab0941a50390560132da40401f3ac2851a31dc20e3a81f628f28b6181ba03d02a01c2761060101da0da0003ce3da3e23e803e33822b0dd43c0a503b30106f1ba41f21a1de176,
0x128540424a5983af30f36b21729d67228f0020064456181da62b26700463f00122e68700c0250235dd0085d400301100b1c10f440f00001001322801936901b3280003ce3da3e23e803e33822b0db3011b21f00391ba23519d27307e2612702692771761a33e02853eb00a00000094a1bc33822b0db0710a73011b21f01ba1b81b423419d23b07e1d32352342473eb00094a1bc3380713011b21b81eb2d60f10b059c22901e1762a42852a029a00a0003d92f531e00094a1bc33822b0db0710a71b21f01ba6d244b2d404c0ca0590c80c03db2e400000f09d0390900820009143e803e1bc4414550713011b20391ba18328f00500450803100c5532641b419704e3485211103c03c10120141f502b02f19308417f0ee0670323b00020060d405e0193692762a93d66180101dd1da1a022e00903f04302d1872ec00000314703e30028b27f3400020064f601b32828a2af1da4cb0000235dd00806f0193690323b00132282d40cb3200102e51334070d709e06e02654520101828b1dd0050042260d80a40be04004b4b83b10ae08607134830f36b0e10330c302b02f5983af27635b1f800122e0090382d618728f00000314703e3001b22ec1450745a25ef06813b3920120140cf1762a40d105b5962a504959428a2af34c11d1a53480ca04c2d410715c2a821b2030020062686181da62b00001026700463f00122e18768700c0090235dd00803f04302d06f0193690323b001b32802402254520101828b1dd0e120e02b02f2851f840424a5983af30f36b27600000314703e3001b21f02d634000200626802b02f01b3285d20193690323b027e00a6182af1da62b00001026700463f00122e18768700c0090235dd00803f04302d06f0132282761dd00000314703e3001b21b81b42d40a70ea0a608a00700122e0cb6181285962a50495942af2aa0101a50ca04c01b3280003ce3e807422b0db0710a73001b218203b1b82fc33717e1b52b901201457731e2f523d13b0685ef5a207417129316a0cf00a0002a01760f10b01c927502c24b59224928559c22901e2a461828a2af00094a3de074,
0x123410715c2610e120e28540424a5983af30f36b00094a3da3e21bc33822b0db07130143d1b21ba1f01b012c1fd1f302e00803f04302d3bf1b51b419704e14029c4073e32fd29e0052350132280b61b026e1ea0590ca00700122e54711911d27337406e02654520101804d0300d80a40be4b83b14f00040250d709e0c30e120e28540424a5983af30f36b35b27018702b02f04004b3481f80ad0f50021be1ef0a308d04c27701b3282761dd28b00000314703e43c28f20101804406c54502606e40754711911d27300500402523503909d2e40b82cb0021da4cb0235dd00803f04302d06f4f600001936901b32801322832003e0a30d709e0c30ae0860710d80a40be4b83b135b27018704004b3481dd28b0e120e02b02f2851f840424a5983af30f36b27600000314703e43c1b427720101804406c54502606e40700522600122e54700402503909d2e42f531e21715809259c22901e0b82cb0021da4cb0235dd00803f04302d06f4f600001936901b32801322832003e0a30d709e0c30ae0860710d80a40be4b83b135b27018704004b3481dd28b0e120e02b02f2851f840424a5983af30f36b27600000314703e43c44b2733db0250c00c82262ed2570c10003ce3e803e4414550713011b21ba41941f0392355ef5a20e319506813b1b83000ad0f506e19d2694b83b107e0cd02654520101804d03023410715c0960e905d3ac2472a411911d2610e120e28540424a5983af30f36b0052350b80020a344523b6181da62b26700463f00122e68700c0250235dd0085d400301100b1c10f440f00001001322801936901b3280003ce3da3e23e803e33822b0db30143c1f027017609a09e1e40930a41b90003da3e21f247d4850a71ea1f01e83352691b90a40934b83b119d07e5f51760f10b026b0e905d3ac2852472a440424a1582172d423b09259c22901e00094a3e21bc33822b0db0710a73011b21f044b2612d629a00094a1bc3380713011b21eb2471fb2ae2c200094a3381f01bb23b1762a409a09e1e40930a41b90d05461a50c00c80590ca04c2340524b83b12d610715c2d40e120e,
0x11f72a461822405d0a11012e520728700f1280003ce3e803f1ba1b236a4772264854550713383370a71f05621b40856736766746700e113d1530514fa1831775a53b30020062502af00061800e00091422842207430022b0db3391060d81d02b738a11c0ae03d06a4b85ee03224110628a02a01c30f32901b0e10f71803b52d90514fa2851b405a53b36504763f0013170020060850006920184e802c4e901e4eb2af0683b211e5f21113d622e0090110f42466180101972240003ce3da3e23e63e803f3000da1b55303b52d95bc0514fa18317700091403f4052284221bc30022b0dd4543391b45a513e0e10f718017d20a17718304763f05135305a53b0011893b52d959832630f32911e36905207237e36522e2f461800f0090110f42240003ce3da3e803f30022a19738a22e1ee15b0c403311c07d01c53005a53b0010580003ce03f47047d48b1f318920f3740310fb0c71240fa0d30ce0071891140a60ea0052590ae0860714f010905032b2091fd1f302e3bf1b51b419704e3481400bd07a4ef27a0281f507608405e0950ee0670323b00d105b23e0a75962a50490b50bb0f90572960a840924c04f0c90bc23504004b28f1b00020064f601936901b3280132286181da62b00001026700463f00122e18768700c0235dd00803f04302d06f1dd0e120e02b02f28540424a5983af30f36b2761f855302528b00000314703e26e54f14d11c0072ed14110216c0650c10df1040003ce41141941f03925940718929c12c0050041030e00d00110f454605222e0250ae19d1ba08602a07e1d306c0440182015450220240e120e40424a5983af30f36b0021da3a90064451fb2f717628500001001322801936901b3280003ce3da3e23e83d503e33822b0db3011e82fe4114191ec3301ee3321f020932b2b02ca2cb23b00094a3380713011bb1b000a0002092591ef2722151090504ef27a0280e120e28540424a5983af30f36b35b1b000094a3da3e21bc33822b0db07130143d1b21ba2350260cd19d2694b83b107e0960e905d3ac2472a41092152721ef0504ef27a02854520101804d030,
0x10111682b400003c03d30f3290721ab11337e03f2f405800e00000303e30022a0dd3393da0710a51491b21f32030e70e019a0de21214d37808135a2820ec2ee0111680003ce3da14941103b17d1b42cf0910003ce3d440b1820391970900823ee00091403e3d440b18313144461800e32f11e47717533300901103702f0003ce03e30022a0da3393da3d40a53361f01f206f0070013db3063311ae33602f03f27b0355a80174e803b4eb0293b237e3823bf11e2f407b60922e00901a0035f72e94c434302e0082132623122b656901126f1c11871f800000303e30022a0da3393da0a53e204b2ba08743527b0355a80174e803b4eb0293b254f0581c40111661c11872bd00000303e0dd0a52291f303f02137928a2af1da62b00026763f00113846d5d40035dd0080110371c100e0363354ef4e75a23270460455983260271030e00480240ac07e01f4042da0160910f33fc22e0050042865453ad11e2f40200003ce03e30022a0da3393da3d40a52291f01f202f0072b81d00950ee0670323b02561ee15b07608405e2350751b03b86923ca1311120f537e19702b02f3484f80235dd00803f04302d06f05a53b3fa3fb0ad1981b53652f400222400600f1c207f04763f00122e0251b424618704004b26e0000031471fd26d1ed0003ce17c54b1b53302f918959832605230f32936522e45a0e10f760500f0090893b52d911e27933f3280720003ce3da3e803f43b22719738a1ee15b0d709e11c0ae08607130f36b0e10330c35983af1b504004b1311120514fa36522e16d05a53b00100903833c1fd61801019702b02f34822418726e0000031473001b465334028a0190323b00132282ac00a0cb0071f310715c2a821b20302a0860ae11c30f36b0651b43d654640424a0523694b83b101b3280020062502af0000514fa2856180100e13de10636504763f00122e00903f04302d2241971b502b02f13111234824618704004b26e0000031473001f01fd00a00000f2e315d0009141bc3001ba1b21b81831f304c0ca1a50d00110f41ba30d2442a31c128100700122f22e00a00029a25d3ac,
0x103605d4042da0161f800000303e3000dd3393d406f0a733440a5ba1f022920f27b10905006e0262550ea0a75965b11581240a840936a1950e31c007168512556932f27942f61800e04b6713fe26700463f22e68700c53b0010090235dd0085d40c60921da0da06101a0035f739a0113581610745a23273da4ef4e75453ad5924ea59c4ec1c11871f800000303e30022a0dd3393d43d806f0a71f220905d0363c60110370a542f22e1da0da4042da0161970050040202860003ce03e0dd3393d406f0a71825ba14922904b4452af61803603a4042da05504604559832605203c03d30f32907237e03f11e20f5624761c11ab11332e04004b2f40021da62b00026700463f00122e18768700c0090235dd0085d400301116800600e20300000303e30022a0da3393da0a502f32930f01c07102f01d2550645aa08743527b0355a80174e803b4eb0293b207707e37e06f0110f411e2f41282090003ce03e30022a0da3393da3d40a53e81f220f2001da62b00000e26700463f00122e18768700c0235dd0085d40030730504ef4e70210265453ad0fe0e25924ea0c609259c4ec11e2f40090111680e121b00000303e30022a0da3393da0712030c44f014c1050b63d66181da62b00000e26700463f00168700c0235dd0085d400322e20303359832605237e03f11e2f400920f5624760111681c11ab11332e18704004b00000303e30022a0da3393da0710a521b0856180734a40355a80214a60174e80fe5830c54e90c658603b4eb37e06f11e2f41282af1da62b00000e18317720946d5d40035dd0080110f41c10003ce03e30022a0da3393da3d40710a53e81f220f4785983260525965b107e0d60008de0dd3da3d40a51f222706f2550645aa08743527b0090110f40355a80174e803b4eb0293b207707e01d32930f01c07137e33011e3e506f0003ce03e30022a0da3393da3d40a53e81f23362090120140790940ab2be03603a0b704402104808b05c0340073fd1b40c403359832605200519713106b01f4042da0555626811c11875453ad28a2af3be26700463f00154f68700c0235dd008,
0x15d464e0f20424b85ee09b22e17415402e2630e80b101a0aa11f02b39a0110371643b21c11f82910e423500500419718713106b01f4042da05507b37e03f11e2f405820300000303e30022a0da3390a521b1970162da40401f06107b07758f1c118707e27b0090380355a80174e803b4eb0293b237e02f11e0e80e42353e521b00000303e30022a0da3390a51f220305629728a2af3fc22e0363354ef4e75453ad5a23274042da01619707758f1c107e27b0355a80174e803b4eb0293b20021da62b0001d268700c00901103707b0235dd2635d40aa02b00600e20337e02f11e0e80e423547717533318700000303e30022a0da3390a51f21f021b17415402e0080b101a0035f739a1643b21fd56945a09b5ee4b80421180d608907b0000030dd2900a51f222702f02f1da62b00000e26763f0011380235dd2630e45d40aa02b0a93fc54f30f32901d2550645aa03b4eb0874350293b200500428607758f0110371c118723511e2f402007e07b00000303e30022a0da3390a51f21f00712292035624760111661c118701a3cd1eb15e2cc1fd0000033d507b1a50ca04c2e40003d661822e32d59841009d29703603a03c03d01201417e0dc0970b915240936a23c1260a20af18f3ac01f4042da0161975965b111e2f413502028a2af00e0003ce0743000da3393e80a51f21f00712291ea1822c903948b3d402f39a16120f60101a5f704b06b1976713fe53b0c60920051d407a4ef4e70225453ad0b059c4ec0745a232737e21b20911e07b6092cd2c302e2132623122b65691c10021da62b00026700463f00122e18768700c0235dd0085d400300600e2030e102f2f40090111681f800000303e30022a0da3393da23508603c3050730500d90e359832605207d2551a405b5965b117b05740936a27b16e07a4ef4e708b0225453ad1440b01460745a232767105816d16b3b52d90c609259c4ec1da0da30f3290723820003ce03e3000dd3393da06f0a71f322721b1ae29728a2993776710c609259c4ec0733c92f40210265453ad2af00e01a0035f71c11873c60110370a542f54f0201da0da,
0x10aa2b637f3fd01637e0553ae2281f85691c100500400901103718e18707b04b00000303e30022a3390a520f02e00824e1c124d2dc0111660003ce29014b2092be0210ef41005c0343d640205211a06107b01f0c048d1252cd2c302e0082132623122b61fd5690111681c11c518506500700122e0201b418717506d3b00020064452af61800000e03603a40424a0460455983af03c03d30f36b02736901d3280000030743000db22918203b1803390a53da1c03d66180de19a0e040104032e28a2af00f0093072b507b2e518742c0030111681fd00000307430041141918203b1804414470713da1481751c00712556851610740b205b1255691c111f0ea0a75965b11240a840936a27b10905006e0261580921950e35a232735b3da2854ef4e75453ad5924ea59c0e12036713fe53b30e4ec11e2f420a2411da62b00000f26700463f00122e68700c0090235dd00801103707b5d40aa2b61871dd00000303e30022a0da04b0e80e406f01103707b02f11e37e04b47717533318728500000303e22a0da3381820a52033822422580a542f2c92d91a94e720a38400f0a928534219707b00500428618711e2f402000000303e22a0da3381820a522904b39a16120f6011c101a11f04b37e2090020062000730500210260fe0e25924ea06b1976713fe53b0011870c60921da62b00000e1d268700c0235dd2630e45d40aa02b23527b00901103707b16e07a4ef4e708b0225453ad1440b059c4ec1460745a232720311e55b3681770e121b1f800000303e30022a0da3392410363c63fe53b0011870235dd0085d42120091251da0da01a0035f739a0891643b245a1fd05d4042da05507b0000034230dd3390a706f40a5ba2272092000730500210260fe0e20c60920021da62b00026700463f00122e68700c0090235dd0080110375d40aa2b61871f800600e20907b0b205b5965b13da4ef4e75453ad5924ea59c4ec00000303e30022a0dd3390a71f220300a27f27e0cf0120140790940ab2be02104808b05c0340073fd5453ad03603a28a2af3d66181da62b00000e26763f00168700c0235dd,
0x101d32837e05507b22804b3e524100000303e30022a3392350260214150732ff0020064f604609e0c35983af03c0860711ab11330f36b03605d06140424a6181da62b00000e0885f10235dd0082b454520101705c03400700122e1313fd0161b423500500400901116825918702736906d3b001d32837e05507b22804b3e52410e120f00000303e30022a3393da1c02974cf40e04609e0c35983af30722e1313fd00500400925902736917204032e1873b001d32801642c1f805603605d06140424a0e120f0021da62b0000885f137e05507b22804b3e52410235dd0085d400301116800600e1c000000303e30022a3393da1482350c058f1850653d71432860e120f07e4f90070011313fd01664e22e17415402e2630b11c101a0aa11f02b2090e81f82910e423500500400901103725918702736906d3b001d32837e05507b3ae22804b00000303e30022a3391f02414480120141f519313417f12728a00a2af1160d404609e08e5983af1510780690a41181761451710745a25ef0291ac15539a01a5f70240225452010174b83b10020061c03d66181da62b00000e0885f10235dd0085d400700115f2d12144761c13073fd42c0031f840704032e21b1430e120f22e28613101600500400901116825918702736906d3b001d32837e05507b3ae22804b00000303e30022a3391f03da2350c01ab1131850653d728607e4f92f400700154f1313fd07b0162281b400500402025918702736906d3b001d32800000303e0db2290a71f21f03da14921b01201430323d13b0d90e35a25ef0291ac15539a01a5f75d73d661815f2d12144761c103004d0210265452010174070e120f13530722e1313fd00500400925902736917204032e1873b001d32801642c1f828a2af1da62b0000885f137e05507b3ae22804b0235dd0085d400301116800e00000303e30022a3393da0711481c040211a06101f0c058f1850650070012be0210ef41066c02736901d32803603a3d661864e06d3b022e17415402e0b101a11f2090e80e41c01da62b00000e1d540424a5983af30f36b5a53b30235dd0085d4,
0x11c51850650073d21b41750f20424b83b10c403307d01c20e40424a5983af30f36b0523b60e123500200644561800001322801936901b3282af00e2b507b2e518700000307430022b3390db18203b1803da24141518707b67301322867600000307422b3390db07118203b1800a72356730e13f107e28d00e07b01322800000307422b3390db07140a1c01ae29728a29937701a11f3c62d706b19767127b16e07a4ef4e708b0225453ad1440b059c4ec1460745a23270e104b6033fe53b04142f2af0020062001da62b00000e26700463f00122e68700c0581c00235dd00801103707b5d40aa2b61870285a80184e802c4e901e4eb20f1f800000303e3003390dd1e24451d64b45bc0001be1bc1ba22b3390dd06f0a504b2da0131a84043354ef4e75453ad5a23270a119727b1091e20285a806e1940184e81582951953960683b20514fa04b67101e4eb1da62b00060300e3fe26700463f22e68700c53b0010090235dd00801103707b5d40aa2b61871f804142f20f00000303e3003390dd1f21c006b2d70e11d63354ef4e75453ad5a23274042da03625f01619718707b27b0200355a80174e803b4eb0293b200000303e22b3390dd18222904b0120140790940ab2be3d664e0050042590b70441bb20101766c01602736906d3b001d32822e17415402e0b11c101a11f2091870e81dd29100200644561811b24a1493af15936b20a23528a2af1da62b0000885f137e0553ae22804b0235dd2630e45d40aa02b1c000f00901103707b00000303e30022a20f54520101702606e05c03400700122e1b435b21b1751313fd00500425918702736906d3b001d3280160020064f614915911b20a6181da62b00000f0090885f137e0553ae2280235dd0085d40030111680e141007b40424a5983af30f36b04b28523500000303e30022a3da1c000a27f27e0cf0120140790940ab2be02102654520101766c01603605d06140424a0e120f28a2af3d66181da62b00000e0885f10235dd5d464e22e17415402e0080b11c101a00311f02b2090e81f82910e41c000500400903825918702736906d3b0,
0x12760285a838401035b3da2852444ef4e75453ad5924ea59c4ec11e5f211120f0e125f00000303e3000da19c0b80193265984102a417606005f02a01c30f32919c58f1c10683b211a30a0514fa28660304142f06101f4042da0132123fd1e202f0e80e424e0052416713fe53b0020062000285a838402c4e901e4eb11e5f21112852442af1da62b00001020f26700463f00122e68700c0090235dd00801103707b5d40aa2b618727600000303e3000da0a525f0e019a0de0d70451ae3d614f01b25d29a3ac4785965b107e01a5f71c548d1252cd2c302e2132623122b65691c119c0683b211a30a32f2796032862af32930f20e5983260192c006101f4042da01321200227104142f2000285a80184e802c4e93fd1e26713fe53b01e4eb1da62b0000100ec63f00122e0091870235dd0085d400306f01116807b28524420f1fd00000303e3000dd0a503b3da24e0e73d600900a6180830660cf0123020790940ab42c0aa2b61fd3070110372b52e529718728a0c207b27c1c805305600000307430018206f1804412122da0133f90184e802c4e901e4eb40434f05409907b0285a822718700000307422b3380dd1820a503b22640a1e240434f3422420285a838401002f2852da11e5f21110133c601103708f53b21214d37d3191251da0da19707b01a0aa11f02b2091870e80e41e21fd00000342322b3380da18206f0a50392410133c608f53b37d31921212532e0403802da40434f3422420090285a838401006f0111682851da0da11e5f211119718707b00000342322b3380da18206f0a50393da1e20d054611a1a80792be2d208b66c0c40333d60c058f18506500764e0f20424b83b117415402e0b101a11f2090e80e42415691c107d01c41040424a5983af30f36b0553b60e12353fd0051971311c000200644561801322801936901b32811e5f21111e220f2af1da62b00000e26700463f00168700c0235dd0085d40aa2b61f822e00901103707b18700000303e3003392440792be2d208b05c0343d60090d054611a1a80c048d1252cd2c302e0082132623122b61fd5690111681c1,
0x16180b704401820154502606e05c03400700122e12818700200621201322828a2af01000000307430022b0db0a718203b18033717c0f42b917e0dc04f24c4090a81241390a01ec00a00061808306609d29718707b28a2af0e725722f0110f40022122eb0132280b800601001936902827a4ef05010913208100000307430022b0db0a718203b3371493e817d21b01201430323d39213b0685ef5a20e31951ac15539a1c101a3d132e13501030701103707b22e12842c0aa2b61871fd0000033002f622b0db0710a718203b18033714818e35b06e02654520101766c0273693d72860e141040424a5983af30f36b28524407e4fa20f0c058f1850650070013fd64e06d3b054f17415402e2630b11c101103701a0aa11f02b2090e81fd2910e418e01d32800500402019718707b01622819c1dc00000303e30022917554520101702606e05c03400700154f1b435b21b17502706d3b00193690020062121da62b00000f0881110235dd0085d40030111683fd0050040201971871dc01601322820f0e141007b40424a5983af30f36b19c28524400000303e3002293da18e2a400f10f0540992f10163ea07b0f02e51871330000031bc3001ba36c3385f14770a718203b40a08f25558f1c11f501201419308405e01936917f0ee0670323b00b704405a08f53b0ea0a75962a50490b50bb29d6720011240a840924c04f0c90bc5cc5273d622e00a00029a25d01003004d0182015450220240ae08602a21a4b83b13ea40424a30f36b0e118e0510090110374fa01619718707b2282850000031bc3001ba2f622b3380db0711820392413d622e0df1043df2a400f1283ac1f705d0a10003ce1bc3001ba3384774850a703940a1f03371ea21a02821a5a800094a07430022b3380710dd1e209d29728a2e415d11000200644523b3ea1310e141040424a5983af30f36b2852446181da62b2670041151383db14d2060f80235dd00801103707b5d40aa2b61871fd00001001322801936901b32819c20f00000303e3001831dc0711dc6851610745a23270b205b5965b112556901103707b1c111f2b6187,
0x13da4ef4e75453ad5924ea59c4ec1c11871f80e10a907711e2f455302520f00000303e3390da22a1f206f05d0362992580a542f60500e0f73b52d90730504ef4e70210265453ad03920f4042da01619718707b07727b0200355a80174e803b4eb0293b200000303e3390dd22a0a75ba14922902f0e80e406f01103707b02f11e37e0ac2f402520f00000303e3390da22a1f20a50a92430db0b417415402e0b101a11f2090e81f82913fc1182991da62b00026763f00154f68700c0235dd2630e45d40aa02b3bd00e3ac0a907101c30f32901d25558f0110371c11750645aa03b4eb0874350293b201f0363354ef4e75453ad5a23274042da01603919707b07700500428618711e2f402020f00000303e3390da22a1f20a52290ac04608407605e2be0210480240ac07e0021da62b00026763f00168700c0235dd0085d400301116800600e05603920f0363354ef4e75453ad5a23270455983260271030e03fc06101f4042da01619707b07754f00500428618711e2f402000000303e3390da22a1f20a52293da1750f41da62b00000e2670041151383db0235dd0080110375d40aa2b61871f803903605d0e101f06b1754042da08f13102520f07b00000303e3390dd22a1830770e80e406f02f37e37f0770e10f41da62b00000e2670041151383db0235dd0080110375d40aa2b61871f80390363354ef4e75453ad5a23274042da08f13102520f07b27942f00000303e3390dd22a1831f217529900e07b0730504ef4e70210265453ad0000030743390dd6c84410a70f405507b37e0163ae00000322a40a5f108f0e40e802f06f01103707b37e08f27942f00000303e0dd22a1831f20390a507701a0aa11f2b639a0151551e61c70293b23db0201c11131ab07718707e1fd00000303e0dd1830390a522908f1ab11321b18e0f43fd08f0e141040424a5983af30f36b00524128a0020064452af01322801936901b32819c1dc0514fa1752852446181da62b00001020f26700463f00122e68700c0090235dd00801103707b5d40aa2b61871fd00000303e30024e0120140790940ab2be07b3d6,
0x10a907a0220b00745a23273da0774ef4e75453ad5924ea59c4ec11e2f402524e0e106f00000303e3390da03f0f425800e16d16b3b52d904142f03924e2d703f06b3da0774ef4e75453ad5924ea59c4ec11e2f40540990e106f00000303e3390da40a0a917415402e0e80e40c32f04456033fe53b04142f0b101a39a0be0a40694b85ee03207806714f02c4e93cb0716851610745a23270b205b5965b11255695f71c11f80660830c205300200623f0285a80184e801e4eb0683b21971310390f41da62b00000e26700463f00122e18768700c0235dd0085d40032d711e2f400903806107b24e03f0e106f00000303e3390da1f10770c20534456033fe53b04142f00200623f0683b21971313901da62b00000e26700463f00122e68700c0235dd0080110375d40aa2b61871f80285a80184e802c4e901e4eb5bc07b1d64b411e2f402524e03f00000303e3390da0a506f05d03629925816d16b60500e0f73b52d907305002102603906b4042da08f19718707b07727b16e07a4ef4e708b0225453ad1440b059c4ec1460745a23270e10ac11e2f402520f06f00000303e3390da22a03f15417409b5ee4b806a06907806700a08306604c08d02e0e80e40523265980450464450c205361803603a03c03d30f3290723820021da62b00026763f00154f68700c0235dd0085d400600e0a920f3fd00500419707706b01f4042da0550b101a0aa11f2b639a1643b237e03f2f40581f856901103707b1c118700000303e3390dd22a1f30a50ac0f50ad14c08913208100700122e05803405c02f5453ad0003ce3013390dd22a1821f30a522703b1800710a902104406c04808b0003013394741f30a507140902f0c018506505907c0310fb0c71080ed0bc0970a840936a0fa0d312e10c0bb0a20a70ce0073fd0811320ad1bd0b614f0fe0e203c08607130f3290726850b205b5965b11255690660830c205300200623f0730500210260c60920d90e30051970390f41da62b00000e26700463f00122e68700c0235dd0085d403605d4042da05537e02f06101a0aa11f2b639a01103707b1610745a2327,
0x147747d1643ea3da2854ef4e75453ad5924ea59c4ec0e103f4042da0132991da62b00026763f00122e68700c0235dd00801103707b5d40aa2b61872760285a83840100f411e2f405409903924e07700000303e0da40a14c3640e90962e13f307b00f0540990a103a0f424e00000303e40a4770a503f30000122e10905006e0261580921950e35a232735b3da2854ef4e75453ad5924ea59c4ec0e12030f400500419718713107b03f11e2f402520f00000303e0da22a07726763f22e68700c3fe53b0010235dd0080110375d40aa2b61871dd25829907b1a94e738411b2da08f03920f2c92d920a00f0540990f400000303e0dd22a40a03f06f0c403307d01c0f20424b83b164741040424a5983af30f36b0e12353fd0051971311c00020060ac6181da62b00000e26700463f00122e68700c02524e0235dd00801103707b5d40aa2b61871f803f07700000303e3390f40c207b0530132282501210da0000031bc0db22b06f0ac0c205344561434b2161571f60ab0791e003603a40424a0460455983af03c03d30f36b0021da62b0000885f10235dd0080110375d40aa2b61871f800600e02f5452010170e13110ac06f08f02736901d32806d3b037e05507b22803f2f402520f00000303e33922a07758f18d00a1160d404609e08e1510780690a411817606005f0c018506500700122e3fd15f2d12144761c12190613602860050041971310530a961434b2161571f60ab0791e003010b0774b83b10240220021da62b0000885f10235dd0080110375d40aa2b61871f800600e04406c02102654520101706f08f02736901d32806d3b037e0552282f402520f0e141007b40424a5983af30f36b03f00000303e33922a1f20ac0c207b00a1c80830660000031bc1b41b25850a902e0080e80e40c31541740b132e0400be17608e09a09e0460d405e0930a406907806756901103707b1c118700000333947d4851f20a71ea06f1b30770b404032e3815524760110371c119b0df00700122e3fd03405c40313105407b00515a25918700000303e40b41141f41940806f1d400500419718713107b,
0x15a83840100f401e4eb0683b211e2f419718713102524e07b14c07716400000303e0da0a544102b5ee4b80420be17415402e0080b101a00311f02b2090e81fd2910e403207806714f0100285a802c4e901e4eb01b32930f01c07158f0381c11870000030740dd43e22b06f0a51b61b81ba1f13db1751b458f1c11ba32e0401b919614803d0d806a02a01c30f32901b4454b85ee03212709506f22038a0761340073fd03405c06c10b03000a6033fe53b04142f23b0830660b80193265981750530021da62b0000ec63f00122e0235dd0080110375d40aa2b627600623f0285a83840100f401e4eb0683b211e2f407700500419718713102524e07b14c00000303e0da0a54411f01641850c058f0110371c11e419d07e1d318104518206a06e05c0340480245453ad03100c0fb0c71080ed0bc04f4350fa0d312e10c0bb0495aa0ce55306500700122e3fd0811320ad1bd05907c01b32930f01c02a17608e09a0332850f40930424b85ee0320780670021da1a000627c1c81050b61640285a811e2f407700500419718713102524e07b14c00000303e0da0a55851f047d17568530c13c1715a23271e31255690110371c111f2b62761ba19d07e14803d1810451de0ea0a608a00700122e3fd03405c06c10b03000a61800200623f0683b200500419718713114c0af0d117608e09a03328502a01c30f32901b14f1860132da4041680285a838427c1c80f402c4e901e4eb0660830c207b0775965b111e2f402524e00000303e0da0a55851f047d1b216419d11a07e2330960e903a2483ac2850611a30f401f00a6033fe53b04142f0c20830660b800627c1da62b1c80ec63f00122e00500419713103f0235dd00801103707b5d40aa2b61872760193265981640285a811e2f402524e07700000303e0da0a55854771684f00d70450ad1bd0b600a0830662480021da3a92f70c200623f0285a838427c1c801e4eb0683b207700700122e3fd03405c06e0480245453ad11e2f419d11a07e1d317608e03306028505f06101f0960e903a0f400500419718713102524e07b03f00000303e0da0a5585,
0x11871fd0f605603924e0132280770e103f40424a02b0f400000303e40a43e0401b821f1c62e51330053ed58f04032e1131ab0e649b6390323b004413b0685ef5a20e330c6851e30a75962a50490b50bb2be1255695f71c11fd1ba08602a3ac6011f21546180f405d11a07b30f36b0e103f40424a0021da62b00003e26709963f00122e18768700c0090235dd0085d400313f0f605603901322802b07724e00000303e40a43e3350e80021da62b0002670041151383db0235dd0080110375d40aa2b61871fd0061542e101014c0f40cd0260240225452010180e80e103f40424a05603913102507b24e01322802b07700000303e1830e619d21107e0e621020d2211a328e2ae00094a1bc3013380711e915405d0a14123ac2853ea0003d43384770a740a32e1ea1e814c1ba58f1c137c08602a30f36b19d07e1d31760bd07a4ef27a0280f90572850d105b3ea29623e0a75962a50490b50bb0f412413918b0051021413f42990193690a840924c04f0c90bc2be0021da62b00003e2670041151383db0235dd0080110375d40aa2b61871fd0f60560390132280770e103f13102524e07b40424a02b00000303e18343e0e80850000285a838402c4e901e4eb1b000094a1bc30133822b0710dd0e40c205344561434b2161571f60ab0791e011b24a1493af15936b0021da62b0000885f10235dd0080110375d40aa2b61871dd00604406c1bb20101706f08f02736901d32806d3b037e05507b22802b2f420a00f02520f0f400000303e22a07730000122e10905006e0261580921950e35a232735b3da2850f44ef4e75453ad5924ea59c4ec11e2f40e10e400500419718713102524e07b14c00000303e0da02b0c32f317a00231c4d32741e014c13716823b0100f406107b01f4042da11e2f402524e01302b07700000303e0da0a50e400a00029a25d2800001bc33822b0dd0a51b21f094a06f1b41ba0c307148d1252cd2c302e0082132623122b62765690381c11c532e04040b0050040ab0940791e001c30f32901b4450193265980330c31750660830530021da3a90003202d335b00623f028,
0x133a0f010106f00227104142f20001022418724e0285a80184e802c4e901e4eb0400000030dd30007740403a0a10514fa36522e2856180e102305a53b0010540993b52d94ef4e75453ad5924ea59c4ec02b2da01321208200227104142f2000102241870285a80184e802c4e901e4eb12b1cf24e0400000030dd30040a06f0d60e102305a53b3b52d94ef4e75453ad5924ea59c4ec28502b37e3651e827942f04763f00122e00903f1c118701103707b0000030dd22a04032b2c80e23da28526b0921800f70004054704724744784803380a702300222400600e2221cc05a53b1c207f04763f00102533a04142f0401870f40230000030dd33902b0514fa18030936533a04142f53005a53b00100901103707b3b52d904b0002af0020062000285a80184e802c4e901e4eb04061800e22418724e0000030dd3393000234f80235dd0085d40aa2b61fd1a61a76050f70e10d61e81c11c207f05135305a53b18304763f00117702b3b52d94042da05530f32907238237e36522e00901103707b27942f61800e2241870f40000030dd33922a04038a22e0cc10106b01f11c07d01c53005a53b00105818703f00000347047748b1f302b06f07608405e01936922038a0950ee0672471760f905740924c04f0dc1081390a00d105b5962a504912612e0a608a35b1090504ef27a0280f50ad1320810073fd03405c0e141040424a5983af30f36b2850323b013a1540f40020060ac6181da62b0000100ec63f00122e0050040251970e80e60235dd00801103707b5d40aa2b61871fd02b07724e00000303e03f0021da62b00026763f00122e68700c0540990235dd0080110375d40aa2b61871fd0061542e101014c07b0f40cd0260240225452010180400e103f40424a05603924e01322802b07700000303e40a0e81140a60ea2e50e613300525907608405e0193690950ee0670323b00ae08602a30f36b19d0e807e1d31761546180f90572850d105b3ea2960a840924c04f0c90bc23e0a75962a50490b50bb2be0021da62b00003e26763f00122e68700c0540990235dd00801103707b5d40aa2b6,
0x133922a0743d40711820a55bb1f24413360391b207b69003004d0792be00030094a0743d40714412f81b243e0771261470120143733720070cb2e400061809d31027942f00104a0bf08c4050035f71c31fe00b1c11660401350090150a20af18f17606005f0610240480212be29728a2af00e5453ad5965b100003e30033922a0743d40dd0711820a55bb1f24413362c90391b23ce06f03609d0790120144491f35d713528a2e400015d1106182af03a0e10920c661900600e3db14d2060f800003e3003390743d448047707118303f37e0550163ae00022a3d440a5f102b02e00864c64a0b101a0aa11f2b63312a328100719e1af15f0fc13a37e05522811e06f3652f415407502b00222400600f1c207f04763f00122e02508f03f1fd56901103707b1c118700000304027f01201407900a45609409d0a901300200625000037e05522836522e11e2f406f28a2af5d70cb10f61800f22400901103707b2e518704010107724e00000330008f09d0790120142ab5d75092ad1f328a0a915d1100130020062502af00061800f2241873e405507b2281d02b824e11e2f414d2060f806f0000033001830403ac23000225000001e22959c0921581696720821cf3ea07b2a42af0b800601936902827a4ef04008f22805d0a105129836528561800f22440424a38d11e2f406f02b04763f00122e05409918724e00000330040a07711c22f26d0821cf1981090500ae08602a3ac1f73ea07b0bd07a05d0a140424a30f36b38d11e2f406f02b04763f00122e12818703f00000333740a4720403b55a635648850f5105110f726a2221cc05a53b1060020060ac61800e22437e0552283650e11d504763f00122e1870f440424a5983af30f36b5a53b311e2f400901103707b06f00000333902b1c200227128861801022402b0285a80184e802c4e901e4eb07f04763f00102533a04142f04018703f0770000030dd06f3c92791091981b50610c32af0130530a904c08d01b32930f03d0ae11c38a0cc0514fa3652850e102305a53b0013b52d94ef4e75453ad5924ea59c4ec02b3d600901103707b618,
0x15983260275475965b107e5453ad37a15d61800e0200d20e518b0874351551e61c70293b200521e0f804000003e3003390743d503c0dd0a50711f22294145bb4411b21f02c918308f1c20020060850006180730504ef4e70210265453ad0fe0e25924ea0c609259c4ec1cd6322af00e3981770635d400323116b3b52d90e108f61b19713126763f00154f59a0c817303100c0f31230915500040a90c54e955327b0350174e803b4eb0293b237e06f5a85aa43511e2f400901103700003e0da30033922a0743d40aa3fc2bd2f82df48850f51051111e00003e0da22a0e01842290092c842341e0a508f00b45a36f0400000065ec5f45fc22706f0910f33fc54f27b0355a80174e803b4eb0293b211e2f402000003e0da22a3d440b1f01f222903f03100c3c23c13c04470120140790940ab29907305002102628a2af3d661854f07b00200600e03f03608f4ef4e75453ad5a23274042da11e2f402b0e106f55305409900003e0da30033922a0743d440a0a906b05d3350003393d447247448840a4770a76fe08f0cf0120140790940ab05628a2e40006182af05300030094a0743d406f1b244107b00a0000830660530cf4e33fc0610512980a106b01f0120140790940ab05603603a4042da11e2f402b00200603f28a2af61800e54f05409900003e0da30033922a0743d440a0a506f0850006180730504ef4e70210265453ad0fe0e25924ea0c609259c4ec11e2f40540990e106f2af00e00003e0da30033922a0743d440a07103f04412d5c40bf00b0375591ce0813100010e50a03d608743504001201460b5991353fc54f28a2af0210480243ac0613bd1050b607b03f59c4ec03627b0355a80174e803b4eb0293b20512980a103a06b61800e01f4042da02b5453ad11e2f405409900003e0da30033922a0743d440a0710a506f1000625c414701201417e0dc23c12628a61b06f0340070010cb00a0002af1200c90970b915240936a1420b50a20af18f32d5984785965b107e17606005f0240480210771353fc06154f5453ad0174e832f11e4874e21a861800e00901103700003e0da300,
0x12290a71f371241e0e608f0380b31610700003d55b85c65cc1f10a90450460d405e59832d3d661854f0e60aa00200600e0a906b01f4042da01637e0ac11e2f405409900003e0da30033922a07440a0a50f42c606b01f08743554f12c1992e525c0121f91c20940ab0560cf28a0cb1f308327b0540990355a80174e803b4eb0293b20a101d32930f03d03c08d04c2e41210da6182af00e05303603a4042da01637e0ac27942f00003e30033922a0743d540a0dd0a506f1b20e606f00d0895a85aa4350000dd2270ac03100c12c0aa0fb0e50a00874350fa10a08a0645aa2c41990f03d661800e54f0f427b0355a80174e82230293b211e2f455302000003e0da30033922a07440a0a50711f22290a95941200c928a2af00e17e0dc0970b90b30eb0dd40936a4991aa0f53b702d01a00356201c30f32901d2c60a10a20af0b25a01eb0700480210e815e00b1303073060e654f0ac5453ad08743503603a4042da01627b0355a80174e82230293b20aa00d0380400a95965b111e2f402000003e0da30033922a07440a0a50711f22291b20f40a21261470af0b25a05f712d69000e03004d0b704400b00d03804000030033907447a0a50714411b21f100814a43e0e802104412d37a03603a4042da0160cb61800e0480700d60150bf10a1140645aa0be0424b85ee06d10416c0070010200cc0f019912c5453ad0003003390743d540a1840dd0a50712290391b21f11822c90e656236d5c40003d58de3d83e33d20d602104412d37a15d61800f04807008f0380d20e518b1551e61c73db00003e3003390743d59144740a507141641c0394411b21f11830ac6270032041840ff00b09855c0080400003d58de3e03e63d208f36d61f0031551e61c600b00d0405620155c40bf10a1140645aa12d0440210480243ac1180424b85ee06d10416c5453ad37a0cb61800e00700108f09901f03603a4042da0160cc0f019912c0aa3fc54f27b0355a80174e82230293b211e2f402000003e0da30033922a07440a0a50711f22291b21f00a96270032041840ff00b00d55c00801512d0440210480243ac478,
0x11b20711f016847859832d0205965b107e2dd0000da1f20dd2290391f01ea17d14d0123733720003003021bc2f69142c92f81b52fe17f0f40070010820905561e50a50c54e90341000625790f42dd27b0355a80174e803b4eb0293b202404802114d0aa11f3fc54f02037e0ac27942f5453ad1136182af00e00003e0da30033922a0740a51f20dd1b20711f01b41640650c101d32930f01c02a1251136182af00e00700104a0820905560040c54e908a10a0bf08c4055f756200b13800312d0440f403004d00d0400645aa27b0090150355a80174e803b4eb0293b237e0ac27942f00003e30033922a0743d540b0a51f20dd1b20711f02c943e14d1c31306270ff0003d514e3d20091381760f90b90970dc1560eb0dd62840936a0d10af0a212614708c4050035f756200b0980405965b10003393d50a51f20dd0711f08de2ff3d21e81ea00812500a00000e1200c90970b915240936a1420b50a20af18f5965b10003391bc1ba0a50dd1b20711b41e911301a0032e82b318400b00d0401c548d55e5591ce0810bf31030a03637a0d20e50a000700104a1f36182ab5560040c54e90650c10874350c00c801d32930f01c02a1761520b90970dc17e40936a14517113c0d913b23d0120145d71355d22af00e5a232727b0090150355a80174e803b4eb0293b237e0ac27942f00003e30033922a07440b0a51f20dd1b20711f02c91b42fe0f409e0460b80060730500c44f00355a82495924ea59c4ec0bd07a4ef4e70240a90225453ad05740936a0745a232759832d3d661800e54f1130aa37e0ac11e2f40540990e10f400003e0da30033922a07440a11f03100c12c1992e525c1c20120140940ab0560cf28a0fb0e50a00874350fa10a08a00700154f6710a542f0cb2e40650c10645aa1730c80e603c14f06608305303605d06b2490bd07a0240a902205740936a0745a23274042da0160020060850006180730504ef4e70210265453ad0fe0e25924ea0c609259c4ec2af00e27b0355a80174e803b4eb0293b255302000003e3003390743d540a0dd2290a71b211330f08607d32901d0000dd,
0x11161010cc04b5ee4b80420931760f90b90970ed1560eb0dd6285625f700b13800318a0980401204ba1372e41210da40936a02a01c30f32901d0c10650003391bc1ba3d540b0a51f20dd2290391b206f1f02c91b42ff3d217f1e80b413c0d932130360800856938e0b40db06d5ee4b806a06907815120c1451760d10af0a210c14708c4055f756200b13800318a0980401425965b15a23270003393d50a51f20dd22903906f1f02c92ff3d21ea1e81b713700a00027f27e00094a1bc1ba1b21b42f912538e0e010337406d5ee4b806a06907815100a1210da2de18c2ab00e13702732600b13800300d01504006210003400700104a32d59804504613419327b0200355a80174e803b4eb0293b200003e0da3390743d50a50dd2291801821b206f2c95842fd0f456913030726454f1250aa5560820905500040c54e912309111f27b0090381680355a80174e803b4eb0293b237e0ac27942f00003e0da30033922a0740a51f20dd1b20710e81471260a20af0b20f401461828a2af0073104a60bf08c4055f756200b13800307004802104d0300e85965b140936a5a232700104a13500e37027b0090355a80174e803b4eb0293b237e0ac3e55453ad00d01504000003e30033922a0743d50a51f20dd1801821b20711f12c912504802107057914d0120141252e40006185d75d22af00e0003003390743d50a547447a4824884064081861841800391821b20711f12c92f83e91b40e85a900b00d04024d0e82742c713800318a12d0440003003390743d50a547a1b20711f12ff43e14d01a0032e82b318400b00d0401c548d55e5591ce08100703410006208f16113c0d913b23d4914950150b20af0a20b514200a0002de18c2ab00e1370b30b90970dc17e0003390743d50a547a4824884064081861841800391821b20711f12c93e95842fd1251aa02d6285625f74990f53bd1250f40142aa0cf00b1380aa00306210003400700115d0cb14d02404802104d0305453ad27b0355a80174e803b4eb0293b200d0153fc25261800e02037e0ac27942f16404000003e0da30033922a0740a51f20dd,
0x10003001bc2f63d59141841b368e69669e4470712fa2c90b45691303075560aa26454f3db0b45500040c54e912309111f27b0090380e00355a80174e803b4eb0293b237e0ac27942f00003e0da30033922a0740a51f20dd1b20e801a0032e82b318400b00d0401c548d55e5591ce0810bf31030d0d20e50a000700104a15d0cb6180650c101d32930f03d03c08d04c13700200600e0e80874353700e027b0090150355a80174e803b4eb0293b237e0ac27942f00003e0da30033922a0740a51f20dd1b22c90b45595605b23b925c0b122b00b00d04031030a0360530e50a000700104a0341000625620635d40031cd1c20b40e00120140f40aa5560040c54e908209011f0020060e82e40005d71256185d22af00e08743527b0090150355a80174e803b4eb0293b237e0ac27942f00003e0da30033922a0740a51f20dd1b22c91b41374ba14210c1470a20af0b208c4050035965b11200ed1560970b90b30eb0dd6285f700b1c125c1c200d18a04040936a2e41210da0003391bc1ba3d50a50dd1b206f1f11b42ff1480b401a0032e82b318400b00d0401c548d55e5591ce0810150bf31030d0d20e50a000700115d0cb0650c10874350c00c801d32930f03d03c08d04c0020060e827b0355a80174e803b4eb0293b23fc25261800e02037e0ac27942f0b400003e0da30033922a0740a51f20dd1b21f00e055900b0635d40031cd1c200d0150401ce08131030a0360530e50a00070010341000620e00120140f40aa5561e50a50c54e908209011f0020060e82e40005d71256185d22af00e08743527b0355a80174e803b4eb0293b23fc54f02037e0ac27942f00003e0da30033922a0740a51f20dd1b21f01b40b44ba14210c1470a20af18f5965b11200ed1560eb0dd6280970b91520b40075560040c54e931000130a03605308209027b0355a80174e803b4eb0293b20bf08c4055f756200b1380030980403fc37e0ac27942f54f00918a40936a2e41210da00003e0da33922a1bc1ba3d540b0a51f20dd1b206f1f01b42ff3d20e01722f437402038e0e010339d2140273265980450460d4,
0x10076190cc3d60f019912c0532d706b1370040012bf10e1a417b11f04a27b00901516e08b1440b01462495924ea59c4ec0bd07a4ef4e70240e80225453ad05b5965b105740936a0745a23270e104b6182af0020062000a90000100285a80184e802c4e901e4eb00003e30033922b0dd2c90f40f455600003e03c1861841f340640840c40e4160392c93d540b13701201407929960b5994e300901507b2d706b0910f32495924ea59c4ec0bd07a4ef4e70240e80225453ad05b5965b105740936a0745a23270e104b6180020062000285a80184e802c4e901e4eb28a2af0a900001000030033922b0dd1840392c93d411f00b5c40b200d55c0080380700b31610400005b85be5c65cc1f10e800b1793a91bc4cb4441da2600400003001be0750a91510780690a40f24b85ee06d1040df00a1160d404c08d03c0e60c81730020850006180210260fe0e22af0b800600e04609e0c467759832d0076710c60920ce33800c0f40645aa08743500154f5561e50a542f0c54e92495924ea59c4ec0bd07a0240a90aa0225453ad05740936a0745a232755327b0200355a80174e803b4eb0293b211f37e0ac0730504ef4e711e0b40e10e800003e0da30033922a0740e001a3cc3752402391ce0810070820900341000621380031c314013000b00d0150e004000003e40640840e4160391861843d540b1801f32c90f45591ce08110a08a0e50a016f08209000003e40640840e41603918440b1801f32c90050e00650c12bd27b0174e80293b200700154f54703b4eb55611f0c54e94f00040581c40e00355a837e0ac11e0b400003e0da30033922a0740a50e836747755b00033922a0e10b436d2f82df54447b54a54e2671e50a563f59a00c0b20af0a20b50bb5965b10be0420e70383fc0b42a90aa1ce08110a08a0645aa0e50a008743517f0ee06706906a4b85ee06d1040df27b0355a80174e803b4eb0293b20020060d405e04604559832d0070011d811010f12961800e02037e0ac27942f0e800003e0da30033922a0740a51f20dd0e001a0033cc2402392b32041840d214013000b00d015559040,
0x10810355a81780090ff6270030150c54e90293b20174e837e45a27942f00003e1f222a0dd1822c90090a533614614817d1642421a920a38400f34200901103703f0e13da2854ef4e75453ad5924ea59c4ec37e0ac27942f00003e0da33807422a0dd1f03d40e011b0532e40cb2da0165330293b20070010e01646190020f60850001a94e73544ea30e4ec2af61b3d661843804a0f40350640870050040093d04355a85aa00b00d01504037e0ac6433bb00003e30007422a0dd36f43e2c900816811b3771a94e72da02b19700007422a0dd0391ba36f43e18206f3ce17c3d41645591ce08110a08a0e50a000040640e4160392c900517d0f44ba14210c14708c4050034085b11200ed1560eb0dd6285620621000340174e85f700b00d0150400121f91c228c40c3275d715707c28a40a36a2e41210da61804c08d15932901d0c10652af4380003000740dd22903936f06f2c90083d51b217f0e05691c125c1c230818a3c70b81931341160d42f00c46773cb07d0c817300700154f3db5560ce3382bf00400c0f455327b3250f123e2940495aa26b29507e0cd19411710e16e08b1440b01462495924ea59c4ec0bd07a4ef4e70240e80225453ad05b5965b105740936a0745a23270e104b0020060856180285a80184e802c4e901e4eb2af16411e5f21110e00a900000e00003e0da30033914d03100c0f40fb0e50a017b0fa10a08a1a42c41990f014d0532d706b27b16e08b1440b01462495924ea59c4ec0bd07a4ef4e70240e80225453ad05b5965b105740936a0745a23270e104b6182af0020062000a90000100285a80184e802c4e901e4eb55305409900003e30033922b0dd40a16407d66a30627b16e08b1461440f43cb14f3d654f3250f10b023e2940495aa26b29507e0cd19411710e0660832495924ea59c4ec0bd07a4ef4e70240e80225453ad05b5965b105740936a0745a23270e104b6182af0020062000100a91c80285a80184e802c4e901e4eb00003e30033922b0dd58517c14d03100c0fb0e50a00fa10a08a30843b00900003e18440e4161820392c88de28a17d11f2e40cb,
0x10745a23273da4ef4e75453ad5924ea59c4ec0001f20dd0a718538e1f51e100b00d04012d10b0300121f91c219313417f1270cf00a1210da6181160d40193265980451510780325ee4b806a28a2af01000030007422b0dd43e06f8de0083d570470c1b20a517d0f40355a80645aa0874350000dd2c903900517d22917a0700480c30e102606e1000625621740495aa04f43501201428c0683b25d712528a0340514fa2fa19912c1682e561b0150130532e40002855453ad3d66181720021e200700161900601e4eb2af00f00030033807422b0dd9141842c903900818017c1754ba14210c14708c4050031200ed1560eb0dd6285f700b00d0402e40001be1bc1ba44444c06f8de0083d51b21b42ff1481740120146523733726180cf2aa00030007494a06f9142c917f1b517236c2420285a83840ac0e10a70ea0514fa6185965b106410a0bf08c4050035f71c31fe00b03704008a5aa1040df13e61900600f01e4eb61b0150910f328500030033807422b0dd9141842c90390083d41683ea3da2854ef4e75453ad5924ea59c4ec0e13f32a43d66184042da0133770285a83842af0020061e200f00030033807422b0dd9141841823ce3d440a17c13e20a32247755b3bb64311e13e14d00003e0da30007422a0e05ad5a517d3b52d90635d40031c156911f0645aa08743527b0355a80174e803b4eb0293b20380e06182af6300a50020062001a94e73843544ea30e4ec20a00f3fc28514d54f02037e0ac27942f17200003e0da30007422a0dd13e2e41210da04c08d15932901d66a3d605311b2da0163380c54e900400c5530ce00700154f30627b0200355a80174e803b4eb0293b200003e3000dd2291bc1ba36f18206f2c817c0e00120141cd1c228c0020062001a935440c3275d71253d60cb61800700104a03410006213827b0355a80174e803b4eb0293b216467130e18361d0a537e0ac27942f13e0e13da2854ef4e75453ad5924ea59c4ec1401c31300e05ad5a517d3b52d90635d40031c116820a38414d28a2af00f00901500003e0da30007422a0dd2c917201a3cc3752402391ce,
0x108a5965b12313231800514fa0a541c3441c100500418642f6183b52d90e118528507b1740683b204a61901e4eb1cd0635d40030150e81c20020061e200f00003e30033807422b0dd9142c91b21870120141931340193265980450d71020de17f1270325ee4b806a0d81040df17465561901e4eb59b4fa0881112451910e11852850cf1680683b21cd0635d40030151c20020061e228a2af00f00030033807422b0dd9142c90091b20391860070010cb1721683d661800030007494a45206f9141842c91822fe17c17401201428c5d71256185d22af00030007494a45206f2fe1b21b41684000b20b31760bd2251091320814ef4e70f90b91241390a040936a0d10af0ea0a608a0514fa28661b00500417561800f5965b10e118528507b04a16800b00d01504000003e30033807422b0dd9142c90080e80120143c50020061e23c43c33c22f714f0285a838402c4e901e4eb01b32930f01c02a0e118528525d29a28a2c100f00030033807422b0dd9141842c917d1eb07b35d35c0b20af0ea0a61145965b116113c19553329c12c0514fa28661b5a23270c30e118528502d22b1740000495aa04f43501201428c0021e20683b25d71250cb00700161900601e4eb07b0050041753d661804a0e828a2af00f00b00d01504000003e30033807422b0dd9142c900817c16856207004806e0514fa01705c0344e85453ad0c30e11852851740000495aa04f43501501201428c0683b25d71256181720020061e228a2af00f00030033807422b0dd9142c900803b1b23d517f07b06101f4042da01307b0c30e11852853d66181720021e20070013fd00500417513e04a61900601e4eb61b0152af00f00003e30033807422b0dd9142c900817c3d40e80120143c53c43c33c217d3840020061e21680d71020de0d81040df0514fa17a00b00d0150406180e11852850e828a2af00f00030033807422b0dd9141842c900803917540403a0a109012b35b0c30e11852852da0130532e40000cb10f6181752af0020061e200f00030033807422b0dd9141842c900803917c0e80e802205b5965b105740936a,
0x117554f0d71020de0d81040df18c0e035b0370e118528514d11e2f400003e0da3000749140081b203913e01201418a17d3840e817554f0d71020de0d81040df0514fa2dd18c0940ab0560132da40401f3ac02a01c30f32901b08d04c2a40cf0c36180e11852850020061e20e014d11e2f428a2af00f00003e0da3000749140081b20391f00373070111ed2eb0811fe00b0370400001842c800817d3d40e840403a0a13e135b0c30e11852da0130532e40000cb00700154f3db13e2852f407b2a46180e80050041742af0020061e200f00003e30033807422b0dd9140081b217c18c18740936a54f5965b107018600400c32a0ce1330cc02404806e0514b201705c0344e85453ad0e118500003e3001f21bc0e00dd9142c80081e803b3d517f13e13e0380004820a52ca1842c02c800803b3d517f2c233747a1f13d21870fb0c71240b90b30eb0dd6285620310fa0d30ea0af0b25a03315f700b00d04000047a4820a52ca1842c02c800803b3d517f2c23371f13d28de13e17614513c1951ac2fe5a232711727830b55003113e5924ea0e118500003e1f20dd03c2ca2c02c81e803b2c240b3371ea1f018617614517113c1951ac3455a23270e11850001f20dd1e803b3371ea1f02c713e3fd13e61b30701154f3db07b1fe00b03704000003e30033807422b0dd91400817c03b3d40e817d3840380e80d71031b63e30d810416c35b0c30cb00700154f3db1866180020061e207b2af00f0e118528500003e30033807422b0dd9140081b217c03917414f1da0da0285a838402c4e901e4eb01b32930f03d0ae0660830530132da40403a0a10514fa1742a400f0c106533841e3d300400c32a0ce0e118528500003e30033822b1bc1ba0dd06f9142c81b203917f18617606005f01f32b0e90960a103a4042da01602a01c30f32901d0e11852850003380dd1e841e40a22917413e19761b01103700030033807422b0dd91418418200817c0393d40e80120143c50020061e23d660b5994e361804a2a900f18700003e30033807422b0dd9142c907b1762a42af0f90b912464540936a0d10af0ea0a6,
0x11e61554c72ea01a1400293b211410a0bf08c4050031c31fe06417a00500400910d3d04355a85aa37e0ac11e0b400003e0da1bc22a3391b22c914c0050a51f21f00711ba3d40d632247755b37e08900951b52a02000f0000a90d600003e0da3000e81d319d13f18104518206a1281764785965b107e09a0335983260190b80285a80930424b85ee03207806707b18a0020061e20100e118528514d11e5f21110e003800913e00003e0da3000740d63ac02a01c30f32901b08d04c2a461801f4042da0130560d601428a2af0cf1680683b20020061e20100e118528500030033807422b0dd2fe1f01b207b03100c3c13c044701201425c1c21c117e0ed0bc04f43523c10c0bb0495aa0020061e228a2af3d661800f0e854f3db07b14d0e011e2f417555300003e0da30007491413e1303070380cb0613ac02a01c30f32901b08d04c2a461801f4042da0130560d601428a2af0cf1680683b225c1c21c10020061e200f0e118528500030033807422b0dd9141842c81820091b20e80120940ab0003003022f62fe2f86c90d60d60e818a14701201417e0ed0bc04f43523c10c0bb0495aa50803100c1b619a1b719b0df5532a90be07017602404806e4031101330f00d722038a0011290d80514fa03513208100500413e07b08a0de0a03d654f4785965b107e04509a0335983260190d405e09304218206a4b85ee0320780671740020061e20e05a861800f5453ad0e118528514d11e2f400003e0da30007491400817556930813f19d07e1d317632b18100752554f51e52345803100c0fb0e50874350fa10a0645aa32f0d710228555300003e3003381bc0e00dd9142c800855355455b1e87051ee1ec33003913e00b00d4000380b20b30372af0020061e20d10af0ea0a608a5965b10f90b91241390a00514fa03513208118c0e000500413e5a861800f40936a0e118528514d11e2f404000003e0da3000749140081b217432930f01c02a0e118501b14f1da0da0285a80184e802c4e901e4eb25d29a1762a428501000033822b1bc1ba0dd06f1b21ec1ee1f003717d3840020061e200f0380e8,
0x143e44244444a44c07103f08f5470040090151c403b4eb2bd03f11337e0ac11e0b400003e0da07422a3391b20082c90a51604ba1420b50a20af0b208c4050035965b11200c90970b90b30eb0dd40936a2e400061804c0ca3a22154ef4e733e0ae02d62856206210003438a3182c53705f700200600e07c05914d03c03d30f32901d08f13e00104a0174e80293b20f40355a80645aa08743500b00d04033600500428661b03811e2f402000003e0da0742293391b20082c90a51f111303d03c07c05914d30f32901d08f13e00104a0174e80870293b217a0050040093d04355a85aa00b00d01504016000200611361800e37e0ac11e0b400003e0da07422a3391b20082c90a51f21f003f3354ef4e75453ad5a23274042da01603605603903f37e0ac11e0b414d00003e0da22a3391f21f006f3d41603ba3ab21503562856206210003438a3182c51600ca05914d03c03d5f730f32901d08f13e00104a0174e80870293b217a0050040093d04355a85aa00b00d0150400d617537e0ac11e0b400003e0da1bc22a3391b20082c90a51f21f00711133354ef4e75453ad5a23274042da01603609d03903f37e0ac11e0b414d0c200003e0da22a3391f21f00711bb3d40d64ba1c92750fe2781175924ea2bb1bf0d913c17117611317459c4ec02a01c5a23272e400000e04c0ca05914d03c03d30f32901d08f13e00104a0174e80870293b217a0050040093d04355a85aa0d65f700b00d01504037e0ac11e0b400003e0da1bc22a3391b20082c90a51f21f00711ba1754ba20c1bf0d913c14510715c0c61e90f10001be4804881bc3391b20a50713d55841ef1744050035f735c1551e61c625503b4eb0293b208c0bf10a11400700104a0650c10f40355a80874350645aa00500402028661b11e5f048200b00d01504000003e0da2290082c918241f08f2364002b25695f71d93d400b00d04008f0150d20e518b1551e61c700018618440841641c0390082c917c3d518313e03c0ca05904c2e400000e09d03914d0363354ef4e75453ad5a23274042da01603f03d30f32901d0c106500700104a1c7,
0x132901d22606d5ee4b804211817606005f01f0240480212be0363354ef4e75a23274042da0160390910f35453ad00104a1376180d633600200600e1c207f0aa5e761d0635d400361a2df1c142f27b0090150355a80174e803b4eb0293b211e37e45a0e60b400003e0da07422a3391b22c90a53d416004d0302e400000e09d03914d03603a0210480243ac47859832602767800427d5965b107e01f4042da01609008227b0355a80174e803b4eb0293b25453ad11e2f402000003e0da1bc2293391b20711f01ba0a51f21831370a40691270950f21854b85ee06d22603f00200611300061800e0730504ef4e70210265453ad0fe0e25924ea0a20a75965b10c609259c4ec0970a840936a00154f3db17427b02514d0355a80174e803b4eb0293b237e0ac11e0b40e113700003e0da07422a3391b20080e603c07c0590e61850003010dd2293390a706f41e03f09f08503f0001be1bc00843c43e44244444a44c07111303d03c07c05900200611361800e30f32901d66a30611f0645aa0874353db27b0355a80174e803b4eb0293b25690383fc0b154f02514d17437e0ac11e0b400003e0da07422a3391b20080a513730627b0174e866a2bd0293b203b4eb4f00041c40355a811e2f405800003e0da2292c80a51f30b102e0081b31f414a3015a23270b101a0035f715e3a01fe30700b00d0402e400000e04c0ca05903c03d09d03903603a4042da0163380c54e900c5530ce00700130f32901d66a3060293b203b4eb11f54f0645aa0874353db00500428661b2150355a811e2f402014d56903800003e0da1bc2293391b20082c80a50711f111305d03605603906b4042da01613700104a1850350174e80c54e906408711314d0050040093d04355a85aa00b00d04000200603f00061800e0150730504ef4e70210265453ad0fe0e25924ea0a20a75965b10c609259c4ec0970a840936a37e0ac11e0b40e116000003e0da07422a3391b20082c917405d03605603906b1854042da02b0910f30003010dd22a0393392c90a706f3d41134001f10b51db0c908500b00d0400001be1bc0088de43c,
0x116027b02514d0355a80174e803b4eb0293b237e0ac11e0b400003e0da07422a3390080b10e600e05966a30611f0645aa0874353db27b0355a80174e803b4eb0293b25690383fc0b154f02516437e0ac11e0b40b60bb0bc16014d00003e0da07422a3390080a51741135316180730504ef4e70210265453ad0fe0e25924ea0a20a75965b10c609259c4ec0970a840936a00200603f0e10e600e05914d08f0aa00104a0174e80293b20f40355a80645aa08743500500428661b11e2f402000b00d01504000003e0da0742293395815895910082c91644000b20b31763bd1050f90b90970c940936a2bd0d10af0a20b500200607c03c03d5965b102a01c30f32901d00b00d04000094a0dd0742293395815895910088de41e6dc0a50e601a0035f72ea4c71551e61c72364001d93d40dd0eb0d20e518b00b00d01504000018618440841641c0390082c917c1830aa0a40691270950f21854b85ee06d22603f0020061370006181c160500e0f73b52d90730504ef4e70210265453ad0fe0e25924ea0c609259c4ec00154f3db27b02514d0355a80174e803b4eb0293b211e37e45a0b40e10d60e60aa00003e0da07422a3391b216020831a0850001be1bc3cf43a43c43e44244a0711373fc0b12f82df48850f5105111d259a00c11e37e45a2f431d0250e81c100003e0da22a0092c80a50d62bc1d70850006180730504ef4e70210265453ad0fe0e25924ea0c609259c4ec0e10d600200600e1c207f61d0090635d400301561a2df1c10e642f11e0b414d00003e0da07422a3391b22c90aa00700104a0aa0341000621781380c54e90293b20174e81641376185ad5a52a60883b52d92bc1d700200600e1c207f14d5e737e45a18361d0090635d400301561a2df1c142f11e0b41771401c31301600e600003e0da07422a3391b22c90a50d604802104d0302e400000e09d03903603a0241761180424b85ee06d10416c1780293b20174e806005f01f40468255600402514d0c54e937e0ac5453ad11e0b400003e0da1bc22a3391b20711f01ba0a51f23d31810aa03d03c0ca05904c2e400009d30f,
0x112e0a608a0d656908f0683b200800b00d04023853b26661b00500403f00104a07613405907c03905614d4451d64b45bc00200611300061800e0285a80184e802c4e90495aa01e4eb04f43511e2f40090150b100003e0da0740082c93390a50c014e03e2d516216716502e00809f1b31f414a12312c0c20530075285ce3912f63211b80c000500403f00102552907613405907c03905600003e30107443e45206f2c928a0051bb44745544118217c0d616716502e00810d1b31f414a1551ac14e00f05c03400700104a5333a100003e91407443e06f2c928a00544745544140b03b18217c41c0c014e03e2d517002555c1db0ed10813918b2f63211b821f1c70051e509008203905600003e30107443e44c45206f2920054041bb44745544118308f00708212b0900650c10de10200018618441141f40b03903f08707f1c20a542f0d60e11851c108f28503f37e0ac0020062880751a94e73843544ea30e4ec11e2f420a00f0250c00e000003e0da07422a0b15d400301506361d0004230094049142c93cf08711f0645aa0874355690383fc00700154f3db30627b0355a80174e85320293b20b103b4eb37e0ac11e2f40250e800003e0da22a1f241f00808f0aa00104a0174e80874350293b200500402028661b01511e5f04820811ed08f00003e0da22941f0082c90b115907c05932901d0003010dd22936f06f41e03f4b80a40690780670f21855ee06d22603f00200600e1050730504ef4e70e10d60013db0e654f0b60bb0bc16027b02514d0355a80174e803b4eb0293b211e37e45a0b10b400003e0da07422a3390c00070010f85c63f841337603b4eb1d95c13f73572e70c54e90650c10811ce23924022b01a28322d04e0800c00c801d32930f01c02a1763bd0f90b90970c940936a5e70d10af0a20b55965b15ad5a52a60883b52d90e105007310500200600e1c207f61d0201c10635d40030150a542f4ef4e70355a80003011840dd0742290393395815895910092c90e64b80a40690780670f21855ee06d22603f00200600e1050730504ef4e70e117400154f3db1640b60bb0bc,
0x14883380a51e81f032e1ea3363340f403f07613401932659803309a0390560132da40401f06003723b0100930424b85ee0321270952262ed0c10e11852850003011840dd1bc22b06f3381820391b21f041f0aa1310f41600e11852850c028661b0050040aa0020060e40750100e80b108f11e2f400901500003e0da0740082c918316432b2b02ca2d323b00f0250003013380a51bb16022510935b28916021e0f80bc0ed10813918b23214803d02a01c30f32901b08d04c0d30bf08c4050030eb0dd2d02391aa02d62856217002521c26661b12a44f11506c10b03025400001e4eb04f4350683b23840020060e407501029c12c5f700b00d0150404ef4e70e11852850003010dd07422b0082c933818303b3d51ba0f40370d10af0ea5965b10f11e915819d13c07e5810f45a23270e659c4ec0e11852850000dd1bc22b06f3384151b21ba1e832e1ea3d940f3d13e14071f01600370d10af1e35965b10f90b926c40936a0e11856010000dd1bc22b06f3381b21ba3d93e11f033513c03711727830b5924ea0f11e915859c4ec0e11851f70000dd1bc22b06f3384151b21ba1f040d33710d19d07e4ad0d634e0e62851090004883380a51e832e1ea3d14071f06fa0f41765fa1de0001f21e81ea1f03310e617113c3951761f019d07e1822850004883380a51e832e1ea1f033433670d0d640434f02512c29c0ac0285a80e11852852da0130560390003010dd07422b06f2c933803b22840a0c006a1b938e3f31e404559832601913407600b00d0401fa0480245453ad19d07e1d31764b85ee0320780670371fb01032461b1021410811ed05f06001f32b0e90960a103a4042da0130560390900820e11852850003010dd1bc22b00806f8de3381830390aa0560392d706b5330070aa04a0650c138c42f23800453b00126661b14d0f41a405b5965b117b05740936a27b16e07a4ef4e708b0225453ad1440b059c4ec1460745a232700b00d0401850e10c000200611300061800e0285a80184e802c4e90495aa01e4eb04f43511e2f40090150b100003e0da0740082c933908f1f14004c665710c,
0x100200611300061800e0285a80184e802c4e90495aa01e4eb04f43511e2f402514d0b100003e0da07400833916412e0d30fa03100c0fb0c70ce00755310c1f15a015e3073e100503f00154f5f714e6243db6570041080ed1db16408f07613405907c0c205303905600b00d09f0404451d64b45bc00200611300061800e0285a80184e802c4e90495aa01e4eb04f43511e2f40250b114d00003e0da0740083390a517801a0035f71ae0e754f6243db14e00f1740dd0eb00b2ce04000003e91407443e00806f2c84474554418de41141f3d540b3e016455900b00d0402d00ad1bd0b60285a80d312e10c0bb0495aa0c71080ed0bc17a18c04f4350020060e40750100050041780e804a11e2f40090150b108f16400003e0da0740082c903706e09c06204807017403803740936a5453ad0e118528535b0000dd0082c933803b1f118c1240c70d20b90b30004822c90a503b1f13373e10370370d10af0ea0d30bf5965b10f90b91240c70d20f45a23272a414803d02a01c30f32901b08d04c13c08c4050035f70ba12f00b00d04017401506209c06c10b0300c323b38401040936a0e11852850003010dd1bc22b00806f2c933803b1b21f017a0dd0eb4ca00b2ce0400000088de3d23e017424202519761b38e1e41b900b00d0150401fa0480245453ad19d1d318104518206a3840ac1764785965b107e09a0335983260190b80285a80930424b85ee03207806717435b1750020060e40750100e11852850003011840dd07422b0082c933818203917832930f03d0ae01b07c0592260d60011280003011840dd22b06f0a51820393371755ee4b806a0d80321270950003010dd22b06f0a53374180d62be1da0da0132da40401f3ac03919761b0150d600102506c10b0300c33840f45a23272a423b01014802a01c0ae03d30f32901b07c0590aa0e11852850003011840dd1bc22b00806f2c93381820391b21f017413c08c4050030eb0dd62856206210003438a3182c51ba5f700b00d13f0400001861840dd1bc22b00806f2c93381ba0391b21f04087133d541e3350d619d07e4ad0d60e6285000,
0x10560392d706b3382bf10e5924ea00400c03707f1c25531730c838527b16e07a4ef4e708b0225453ad1440b059c4ec1460745a23271850e104b08f0da00200613700061800e1c117804142f0285a80184e802c4e901e4eb11e2f402514d0b100003e0da0743391605d400309f0632bc00000959d1bb08f23116b0e13555453ad3b52d904b00000e2bc5ab0da5924ea5965b15a23270871c10009140dd1bc22b00906f4233392c90370ce03100c0fb0c71080ed0bc04f4350fa0d355300700154f3db1140a612e10c0bb0495aa0811320ad1bd0b608f17a0370285a80020060e40750101640b111e2f40050040250e816000003e0da07400817804806e05c03407018700c5531fe30700b00d0400ce0070a01391240b90b317800154f3db3e100903816d0e840936a35b5965b15453ad0e118528511e5f211100003e0da22b00806f2c833803b1f117a03405c06e0480701740070e701a0035f715e3070380dd0eb00b2ce0400001861844740082c81820a503b1f13371803e01782da01305603940403a0a10003010dd22b06f0a533740a16d13c08c4050eb0dd01a3712511ae0e700700154f3db3e103405c00b00d13f0400f45a232714803d18600c5530371cb09c06c10b0303840050041600390560132da40401f3ac2a402a01c30f32901b08d04c0c323b0020060e40750100b10e118528516411e2f40250e800003e0da0740081b21f008f24219761b38e13f1e41b900b0980401fa0480245453ad19d1d318104518206a3840ac1764785965b107e09a0335983260190b80285a80930424b85ee03207806708f35b17554f0020060e40750100b10e118528516411e2f43db0250e803700003e0da07400803916026456913f0f45a232714803d1df1230910390560132da40401f3ac02a01c30f32901b08d04c0c335b17554f3db0372a41600e11852850020060e40750101640b111e2f40250e800003e0da0740080391b208f0560392d706b3382bf10e5924ea00400c08f5531730c838c42f16d16b3b52d927b16e07a4ef4e708b0225453ad1440b059c4ec1460745a23271850e1178,
0x110b0302e404e08007101c30f32901b14f0660830530132da40401f0611303070023410060635d40030381370000750101c104142f0285a80184e802c4e901e4eb0003011840dd07422b0090a52c81821f103b1801b203705940300500417554f3db16d0d70d806e19d0371780480245453ad1d318104518206a0c007c01b32930f01c02a1764785965b107e09a0335983260190b80285a80930424b85ee0320780670aa0e11852850020060e40750101600b111e2f40250e800003e0da0741f00d660e00313f3151b90ff1fa00000970d6fc33503701a3712511ae0e713f00700154f3db3e103405c04e0801ba0f45a232714803d18600c5530c01cb09c06c10b0303840050040370390560132da40401f3ac2a402a01c30f32901b08d04c0c323b0020060e40750100b10e118528516011e2f40250e817800003e0da0741f01b20aa13c3591c518420401a00313f28322d04e0801ba1780f45a23272a423b14803d02a01c30f32901b07c0590aa17554f0020060e40750100b10e118528516011e2f43db0250e80c000003e0da0741f01b203903708707f1c20020060e40750100b10e81803232313b52d90e118528511e2f435b1600370090151c117800003e0da0742c90c019d1fa5c40bf0d31d318104518206a06e53d00700104a25400001e4eb0683b223b1ef0b61140a612e10c0bb0495aa0052451910635d400364500408707f1c21c11781080ed0bc04f4350480241764785965b107e09a0335983260190b80285a80930424b85ee0320780671210020060e40750100e80b15453ad0e118528516011e2f400901500003e0da0742c91f00370f45a23272a414803d02a01c30f32901b08d04c0d664e31560e00700104a03755301e4eb04f4350683b23fd1380c00a542f53d0871c113c5c41842046270ff06209c06c10b0300c30e118528523b3840050042451910635d400307f1c20020060e40750101600b111e2f40090150e817800003e0da0742c91f01b212106c09c0621380f321d08200301510b03025412108f0da0003012c01bc43e44a44c45200906f2c903b40b183037,
0x106a4b83b10ae03d30f36b0f40010820900e403a40424a0000db3001bc9141840a51f20390fe05140d36b01d2260e80013280000db3001bc9141841f20391823360f40513993b106d3b00000db3001bc9141f23364180e805129824a0a10162280000db3001bc9146ff1f240a0e433200500425961b0150273693e401d32801201460b5994e328a2af3d661800f04a0e403737e2ef14d2f400003e07400822a3003399140a52c91f30c00970dc15669003004d0211350020064452af6180000b917b4096330c70d217418800f1d10ef03603a40424a0460455983af06906a4b83b103c03d30f36b08b0c000500425961b01502736906d3b001d32814d4f92f400003e0740080dc3003399140a52c91f32291b20e40a25941200c928a17e1560dc0970b917b4096330c70d21744f92f40020064452af61800000f03603a40424a0460455983af03c03d30f36b0af1a45962a50640d30bf08c4050035f738104a5522900162280885f100b00d04000515a25961b01502736906d3b001d32814d00003e0740080dc3003399140a52c91f32291b24080c003f00154f02736901d3280162280d627b0200355a80174e803b4eb0293b237e0ac27942f00003e22a0dd03720a2c92d90c02df48850f5105110412580c655326700463f00154f25b00a00000f17900b1bc0372600401a21a11b11a01da0aa42f11e2f40250e800003e0da0d64531e753e0009141842c04226aa4050c61763bd1be2f20355a80f11e90c63a752f03b4eb59c4ec5e71172780fe42352d0c54e95924ea5ad5a52a608825b1c102404802114b20b0174e800a00017900b1bc1500401a21a11b11a01da5453ad0e10f733d2580a542f37e0ac0b43b52d900094a22c21e2202222240dd0753ec33922a0c062b00000f1d268700c0250e81da0aa00003e0da3ed0370ce03100c0fb0c71080ed0bc04f4350fa0d312e10c0bb0495aa5530070010811320ad1bd0b60371783e116d0285a800500417554f0020060e40750100b10e118528511e2f43db0250e80c035b1600d600003e0da0740aa01a1eb15e0e700700102503405c06c,
0x140905715227a4ef07a0bd2a559605b18f0000db22a0a700503b1e916e0a80970dc15637a03004d4096330c70d21740151210000740080dc3003399140a72c922936c03b43e0711b244116d05b0d11761520f90574096330c70d21744f92f45962a50640d30bf08c4050035f738101d32855202736906209c00b00d01504000515a14400104a0162280d600003e0080dc9140a72c91f24192291f01ea40816b06f00d08927a4ef07a0bd2a55964785983af07e24c40905715229b5452010fd0000db0080a70051f222714f22606d3b001d3280820900000db18618403940b2291445962a50640af0a21261475a015e3075f700b0401a40d30fa03100c0fb0c70ce0070013db3e16571604f90970dc1561740d00110984426013861881d10ef06906a4b83b108b0fe1440162283e403702736937e2ef2f40020064452af00003603a40424a0460455983af03c03d30f36b5530050040c014d61800f54f14f00003e07400822a3003399140a51644096330b917b0000dc0a51f322936c70b41716001201412d19308405e17f0ee06714606906a0b704402104807038e41020e0be0424b83b154520114b1440050040c054f0e400b00d03817608e03306005f01f02a01c04000200644561800003603a40424a0460455983af03c03d30f36b14d28a2af00f00003e07400822a3003399140a51f214f0270fe3e403713c36937e0fd0d643100003e22a9142c803b40b0055ee14b69003004d0b712d04400007430094a4410713d31b243e14622038a00154f03405c4033db00003e9142c803b40b4194114080fe38806b01f40424a0f20424b83b107d01c30f36b0fe0010000db3001bc9141840a50390c001201412d04460b59912102104807054520113c09c06238e41020e0be0424b83b117608e03306005f01f02a01c00b00d0150400050040fe04a0c013500200644561800003603a40424a0460455983af03c03d30f36b14d28a2af00f00003e07400822a3003399140a52c914437e0fd0174310000db22a0054095ee13c37a12d04403004d0000743009144410712c93d31b243e1212260d8,
0x12a559605b0b25a007a2891aa02d01a0035f715e3070ba12f07000b00d03804014f3db3e10240225452010170fe00500414400154f0162283e418502736937e1570d62f400003e00822a9140a72c81f21520d105b5962a50640a608a1761520f90574096336570273690073d707e0051440162280d64f92f402000003e0dc03c1861840a72c81821f22291801ea1f014f00b00d08914f0400000db0080a71f222715723716f17023853b00126616216b61b00500409c06238e05236909b3b008b0225452010fd00b00d01504012312c0552281431572f404a0370e116414d00003e07400822a3003399142c91720070011f30830cb2e405336040424a06b00200622a0003d66182af00f0cc0f01990000db0740dc3003399141840a73ce0051f322769303940a16b6330c70d24090570b317401535f00500414400104a0162280374f937e2651860e116414d2f400003e07400822a3003399142c91f21570120143323d660b59961817a04c08d0d90e35a25ef0291ac15514a17800856916516715707c03c08602a16b30f36b0020061750970a84096330c70d21744f90a20a75962a50640d30bf08c4050035f738101d32855202736906209c13c2015451723e403716e00500414400104a01622837e14f14d00b00d0150402f40e116428a2af00f00003e07400822a3003399142c91f21f018600a0006182af1200ed15614210c1471680022d517500007430094a3e13d944c4441b44521b217a02e1b31f400029228a28c66e1785940bb0b51200c92af57512617e1560dc00007430094a3e144c4440711750120143323d60940ab4e361816d16b0530560020061754f936e00500414400104a01622802102636040424a14d3ac02402228a2af00f00003e0740080dc3003399140a72c91f24192291e81f04741722d121412d10b0300123020940ab0cf28a15f0070011f30cb17200a1c86182af08306600007430094a9141842c903b43e40906f5856c91b216d0120143323d660b5996180b70442a900f16d0000740080dc3003399141840a72c922936c03b43e4410711753d03ae22824c,
0x105e08407603f0021270953880000741861840721be1bc30140b44744f3d303943e41f07225961b07608405e0460450950ee06700a00061819f08306609d03004d02104807038e05236909b3b017608e0335983af06001f1b202a01c30f36b5452010fd00b00d01504006906a4b83b100200600e05603903603a40424a0e11571863182c507232837e0160b438a00104a0540cc19900509929c12c02b2280b100003e07400822a3391f22c940a17204806e07038e41020e0be04254520113c00b00d0380400fe0050040c054f17261800f0d806a4b83b10d704532b0e917608e0335983af06005f01f02a01c30f36b09603a40424a0e115218e28518c1643ae2280e000003e07400822a30018601201412d04460b5991211bb20113c00b00d04009c06218d03700500414400104a17237e1570e11862852f413500200644561800011b24a1493af15936b0e020a18c28a2af00f00901500003e07400822a3002c918e2a50640d30bf08c4050035f70ba12f00b09804040817540a6330c70d21740154f92f40200020064452af61800011b24a1493af15936b0000db0740080dc94a30036f2c922903b3d218d54520113c04806e09c0620050040c004a00932b0e909603a07038e41020e0be0424b83b100b00d01504017608e0335983af06028505f01f40424a02a01c30f36b0d600003e00822a1bc3003382c90a51860e115737e0163ae22803a0e405409940424a0000db00822a1bc3001f240a17237e0890090200000e022a91516431322022f1ad16f08b0225452010fd3e10050041871863db61b38e05522805236909b3b000b00d0891431521722f414d0e116454f03704000003e07400822a30033991418c02208b16f12b0902375452010fd0d600003e1840a71821f322700540b0391870050991332e510f2373d661822e16b36040424a00f06b14d00003e0740dc3003399140a71821f32273ce0053d340a18612d10b0300210265452011220120140940ab0560cf2e405300200622a00061828a2af00e0000db0743003390a72270053d34411b216b4ef27a3d024c4090570b3174,
0x109b3b008306609d03004d0210265452010fd00b00d04000200605603936000e0e101f06b40424a37e0162280b40000db07400822a0dc3013391f38de40a08d0b90974c60a608a1390a00a217236d0b340924c1630eb0dd01a0035f715e3070e70070013e103405c37e3e718c00e03603a04604503c03d02104807054520114b00500412254f3db56917c18638e41020e0be0424b83b100b00d03817608e0335983af06005f01f40424a02a01c30f36b0b10400e11521640b408d00003e07400822a3391f214e0020f604406c14e00007494a3014414474553d343e40918c2641df12309100003e1842c81828de28a40b03912240924c1630b90970c90bc0b34001720a20b50bb00a00007519f08306609d03004d02104807054520112237e0162283e500200600e05603903603a40424a00b00d0380400000db07400822a3013390a51f13d340a17c5962a517c0af0b20000db0a51f12277033d91722641b70db1b610300003e1842c81828de28a41141903916e17609a09e0460d405e5983af0930a40690780672e403019f10b05336040424a3ac00204406c0210264b83b135f02402254520113c09c06218c03700600061800e18616e00b00d04000500414400104a00901517237e1570b10b40e118d00003e07400822a3391f22c908d08d04c00a1db12014210c12e0a20a70bc0ed03c08602a1760f90d105b5962a50640d30bf08c4050035f70ba12f00b0980400b305730f36b0020dc1080970a84096330c70d21740154f92f40200000db0740080dc0721be1bc3013391f22c90a722903b1e83d218c00200604406c14e00e03603a04604503c03d02104854520113c09c00500418c04a0091861722c507106207038e41020e0be0424b83b100b00d01504017608e0335983af06005f01f40424a02a01c30f36b0b100003e07400822a3391f22c90a518d06c10003438a31804400207c05907200600007500e0460455983af06906a4b83b102104854520112237e1443d20900b403c03d30f36b0000db07422a18430133900540b0a53d36a76915b903918c00a19f1161510ee03004d,
0x106a4b83b10ae03d00154f3db0a132b0e909603a00b00d03817608e0335983af06005f01f40424a02a01c30f36b0b10e115214e28504020a00f02518606f00003e07400822a0731bb18c20113c00b00d04009c0621740dd03718611b24a1493af15936b4f900500414400104a01622837e1570b10e10732852f420a00f00901506f00003e07400822a2c914e44523b0b30574090750000020060dc10840a6330c70d20000740dc94a30133836f4414474552c90a722936c03b3e10dd1bb18c18611b14915920113c09c06238e41020e0be04200b00d04000500425961b0d70450d806a4b83b10ae03d32b0e917608e0335983af06028505f01f02a01c30f36b09603a40424a0b120a00f00901506f00003e07400822a2c90a507302118c00e18603603a40424a0460455983af03c03d30f36b0980110ef0e114314e0fe0730050041440011640d50162283e40370273690b137e0890dd0b400003e07400822a33906f31338e05522809b3b022022f1ad05236916f08b0225452010fd00b00d0401430b40e106f3e100500412254f3db00907356908d0b103718614e00003e07400822a3398de0dd38e1fe3073e14f60006181ca07806906a4b83b10020060440d044260134906c38608b00b00d04018c00e03603a40424a0460455983af03c03d30f36b0210ef0fe00500412254f3db00907356908d1863e403702736937e2ef0b114e0b400003e07400822a3398de0a506f00509c06218717023800453b00126661b38e05522805236909b3b008b0225452010fd1430b40e106f04a00900b00d04008d0b103718614e01500003e07400822a3392c907302118c0ef29000b00d04017402b00600061800e03603a40424a0460455983af03c03d30f36b4f900500414400104a00908d18601501d3280273693e40370885f137e2ef0b114e0b400003e07400822a3392c90a506f1db0ed4450020dc1080971600c70d20000740dc0721be1bc3013391f32c90a544144745522936c03b3e102b06f27a4ef0500731050b62a55960a70a20b50bb24c4090a80970c90bc00a00007519f38e02b052369,
0x114e00154f3db02515e0ec6766746706730730aa00003e0740083390a714b0050043fd3071fe00b04012254f3db56939000f01b32814b0110980132280193690aa07300003e07400891443e44244a43c2c83d214e25961b0150761340951270323b005907c00215200007500500402509c06218c03e0a301322801936901b3280aa07314e00003e07400830143e44244a43c2c915e19f04d0850001be1bc43e44244a43c3d30711520c205325000007500241561b1313fd0050040250910f339003e0a301b32814b0150132280193690730aa00003e07400830143e44244a43c2c93d214e1ca38e26801b3280b80193690780323b02500020a33c80006180101aa02d6285625f700b0980400000db07400822b43e44244a43c8de3d23d514b06209c0fe00500438805907c00154f02503905609512707613418c0ec01322801936901b3282d207038e41020e1ca0780323b000b00d09f25000061800200600e06f0401764785983af68d07307e06005f01f40424a02a01c30f36b0aa00003e0740083391f20a513c03100c0fb0c70fa0d31a40af0a21261475a015e3075f700b04068d0ce0073db3e165717b0b90970dc1561740d00110981881d11942d20132280193690323b001b32808b0fe0f20424b83b154660114b00500403f0010c40335983af07d01c30f36b3f107e2ef3b654f3ef55305806f0020062502af00061800e0e10dd14d18600003e0740083393000ec1d11942d21880132280193690323b001b32808b29000b00d04013c3ef68d3f107e07d01c30f36b0c40335983af0f20424b83b10ec63f00122e00961b01506f0020062502af00061800e0e10dd0000db07400822b33930003b2c914b0af0a21750970b917b0c70d21741a40d30bf08c4050035f70150ba12f00b09804000007400894a3393000710a548247a1f303b2c93d213c0020062006736766746702502af00061800e0000db07422b3393000a70dd02a01c30f36b3ac3b64785983af68d07e01f40424a0000db22b3390711f20a506f1bb18c11b14915938e41020e0be0420fe0d704520114b0050042260d8,
0x103940b3371b51ef0e94ba07909d25d29a1762a41452851711610745a25ef06813b3036900132281250020062502e40006182af0100000db07422b3380a73002c93e13e71b21b40b902202414c12c1992e515d0cb40424a4a70e42a454520101804d0300b90a20510540994fa0162282850020062502af0006180100000db07422b3380a73002c93ce1843e169703940a0be4ba2975d209d25d29a21a40424a4b83b10b305740924c04f0dc1566900131250020062500510540994fa0162282852e40006182af0100000db07422b3380a73002c93ce3e103940a1b21b40b90a70ea10a08a3d65962a50490b50bb0000db22b1bc0a73000719141846970393371b30a206209c0fe0d70450a20b90730050043880a10d806a0ae32b00154f3250e909603a07e14803d07038e41020e0be0424b83b100b00d03804017608e0335983af0602850af05f01f40424a02a01c30f36b0aa00003e0740080a50ec01818c01001322801936901b32820154504806e0000db07422b0a53373d35b93014090a201201412d19308405e01936917f0ee0671460132280323b00b704401820154504806e0fe0a254f0e412803a40424a1f70d806a4b83b10d70455983af0020062500006180aa28a2af01000003e07422b0a53373d303b5b93000b901201412d04460b59912101322801820154504806e09c06213500200625000061812828a2af0100000db07422b0a51843373d303b5b93002c90a200b09838e09f0c20534f61ca0780323b025000061800200664718c00e01322801936901b3282d208b0fe0a207300500438807d01c30f36b00154f0250ec06b01f40424a0f20424b83b10c40335983af0aa13c0e114b04000003e0740083390af2d208b18c09c06214e00e01322801936901b3283ef68d0000db07400822b3393010a51f303b2c90a20a24c60970b917b0c70d21740af1a40d30bf08c4050035f70150ba12f00b09804000007400894a4414474553393010a548247a1f303b2c93d214e0050040fe03905607613418c0132280193692260951270323b005907c01b32800200615200061800e,
0x104009605d3ac40424a1480e62852a40e901428a1350cd06e09c0050041214fa0af61b0620240700221fa02654520101807e0132280020062502af0006180100aa04a0090150401860e10ec00003e0740083002c915e17608e09a09e0d71020de5983af0930a40d81040df00708212b09003410006e0511440010b92854b83b10000db36c1bc3380a73001ba9143ce1846916fc1ea1f003912121a40424a4b83b10510162282850000db36c1bc3380a73001ba9143ce1ea1f003940a0b901201412d60b5990090156181460b704428a2af00007494a4413000712c91843d343e07e17504f24c4090a81240492a55960a70ea0d30bf1214fa0c70d20cd0260e609605d3ac28502402254520101804d0300b91252a40e901428a13500500407e0af61b04a0091742c562214a17800856916516708c4050035f70150ba12f13c09840424a0e10ec0020062502af0006180101860aa00003e0740083002c93d20404096331850510400a826c14800036c1bc3380a73009143e141732e3303323361210123323d660b5990090150003021bc3002f62c91842f803b1b30e92a410f2f140424a2270f02e51330000db94a36c1bc3380a73001ba9143ce1841f003b18240a0be54520101804d0300220241762a40e912128a0b90a20020062502af0000514fa1440013b44960be0bf2856180101250000db07422b3380a73002c93ce1843e16a73e73d903907e3f107e00022b3390a50db07140a14e22c07e0001f23383343361f00a71e848047814b19d07e00033233833032e33633414828500032e3383303321f304047807e00047d47a1e900b00b04000000800400613c17504f24c4090570b30492a559605b0b20020062502af0006180100000db07422b0a73003e13d91f11250120141471260492a559605b0d123d13b0685ef5a207417129316a02c24b59210e1171350101280000db22b1bc0a73002f60712c91846a73d903940b3371b51ed1210120141560dc04f24c4090570f934c11d01e22959c0b00f139213b0685ef5a20741451350101280000db22b1bc0a73002f60712c91843e16a7,
0x11d30ae25907608405e0193690950ee0670323b008602a30f36b1e30a75962a50490b50bb2470100000db22b1bc3380a73013ce3d90710391eb0b91752ce01104f24c4090a81241390a00492a55960a70ea0a608a0070013db3e10a103405c00515a06e0400d50b915e12814809605d3ac40424a0e62850be0af0240700220cd1fa0265452010180a20132280193690323b01600e10ec0020062502af0006180101860aa00003e07400830007a0280b800601936900a0002e128e25a23201027a4ef07a0bd0000db07422b3380a71ba1e90be17609a09e0d74f00044cc48e5983af0930a40d81040df00700112b0900ce03100c1231df0910e405d3ac40424a5530f43db4b83b10d600003e1bc1f20a73002c81ea1f01840399141e804004912614708c4050035f70e713c00d0d05461572a55960a70ea0a608a0070013e10be01054f03405c06e0514fa2190d600500404056961b3db00928500003e00822b1bc3380a73001ba0712c86fc1ea1f03348de0b901201412d19308405e17f0ee0671460b704428a2af00007494a44144744f3000713d343e0a217504f24c4090a81241390a00492a55960a70ea0a608a00703405c06e0265452010180b914a17800816516712105114f1850010a228a1fe3073e10be4fa54f3db00500400904015e56961b12517408c4050035f70110ba12f13c0982850af0e10ec0020062502af0006180101860aa00003e0740083003d21600501091320813d66184ef27a0280b800600f0193690000db07422b0a730091418403b3371b31211762a41452851710745a25ef06813b30369001322803004d0b70440020f62502af0006180100000db07422b3380a73003e13e71f01ea43e1b20b938e0111f51e101201419308405e01936917f0ee06700a0002c129a25d01003004d0323b00b704401820154502202413c0980000db00822b1bc3380a73002f60713d23d51eb0a240924c04f0c90bc0a812411f5c30a23d600a00029a25d01003004d0182015450220240b94fa1220f40d622e2853db00900003e22b1bc3380a73001ba0712c88de28a3ce1f0039,
0x10391b30c20070013061b813b0685ef5a20e330c0650c10590ca04c01b32811f54f12e1260492a55960a71e31080dc04f24c4090a826c1480cd0265452010d601804d0303db00900003e22b3380a73018de28a3e13e73d92c80710393303323361b50bd38e09f0c20534f60000751ca0780020061b013c09800007400894a44144744f4553383013d21bb02d1d31482960a823e0ea1e30a71760f905740924c04f0dc1080c70d21742850d10b205b5962a504912612e0d30bf08c4050035f70ba12f13c09800500402d04a0090150be0af00200625000007501007a0aa0730e10ec00003e0740083d22c91ba0b90c106500700102518b11410a0bf12e1260a00e50d21080dc0590ca04c00a0000101201420b50492a559605b0b208c4050035f70ba12f13c0980bc0c904f24c4090570b31740150bd01b3280000db00822b1bc3380a73011843d22c91ba1e807103902d1760f905740924c04f0c90bc2850d105b5962a50490b50bb02d0b961b08c4050035f70150ba12f13c0980000db00822b1bc3380a73011843d22c91ba1e80710391f00bd17609a09e0d703f5983af0930a40d82260590ca04c23410715c2d421729d67201b3280010250820900a105d3ac28540424a0f44b83b12470100000db00822b1bc3380a73011843d22c91ba1e80710391f01b202d27a0280f50ad1ce23908100712b0650c10590ca04c01b3284ef05034e1aa02d6280f30910ba12f5f701513c09814809605d3ac40424a0e62852470cd02654520101804d03023410715c2d401021729d6720010250820900bd0000db00822b1bc3380a73011843d22c91ba1e80710391f01b23360f400713e00102539d2141080dc04f24c4090a826c1741b813b0685ef5a20e330c14a17800856916516711410a0bf12e1260492a55960a71e308c4050035f70150ba12f13c09814809605d3ac0e62850650c10590ca04c01b3280f019912c14c40424a0cd02654520101804d0302e400009d0390132282470100000db00822b1bc3380a73011843d22c91ba1e80710391f01b233640a0bd1482960a840924c04f0c90bc23e,
0x110715c2d401021729d67201b3280010250820900a105d3ac28540424a0b24b83b10000db22b1bc3380a73011843d31ba1e80710391ea1f01b20b91480e60cd1fa02654520101804d0302340c101009605d3ac28540424a0000db22b1bc3380a73013d31ba1e80711ea1f01b23360b200700102514116c1040950ee0670323b003410018c01322801b3280182015450220240de10207608405e2470750100193690000db07422b3380a73011843d30716910391eb02d0ce03100c0fb0c71080dc04f24c4090570b30fa0d355300700154f3db11408a0a612e1260492a559605b0b207415728517414a17800856916516708c4050035f70110ba12f13c0980050040250bd0be0e10ec0b900200644502d0323b00af07507a00001001322801936901b3280aa07300003e0740083d20e55760ea1482960a840924c04f0c90bc23e1d31470d05461e30a75962a50d60490b50bb2470100f428554f00900003e22b1bc3380a72263018de3e13e73d91ba1e82c807103b1f00741761451710745a25ef0d606813b3030d05460e506554f00900003e22b1f20a72263018de3e13e73d91ba1e82c807103b1f01ea0f40ce03100c0fb0c71080dc04f24c4090a826c0fa0d355300700154f3db02508a0a612e1260492a50d65960a71e300003e22b0a73013e13d92c807103b1803350e51480e62a12a21762852a000094a3383011e81f01ea3323361b90c159c22901e11d11929e2fd3e302524959224b0d602c16a1923161d900003e22b1f20a73011e82c807103b1f01ea1810650070013061b813b0685ef5a20741610650c10590ca04c01b32811f12e1260492a559605b0b21080dc04f24c4090570b30e517414a17800816516708c4050035f70ba12f13c2472e40000100c20193690323b009d03912254f0132280d63db02556901109800003e00822b1bc3380a73013d21ba1e82c80710390bd0bd0e60960a112254f3db00905d3ac28540424a0d600003e22b3380a73018de28a3e13e73d91e82c80710391ea1b51f00e516e54f3db00907608405e0950ee06700003e44744f3018de28a2c8071,
0x103701d32837e45a0b40050040c014d61800e04a00901518600003e07422a3003390a52c906506209c0fe00500402525961b09f05907c01b3280390560132280951270323b00761340193690020061b00720aa0e10ec07a0e52ae0100730af06500003e0740080b924b5920e230b02c16a1923161d900700154f3db08113205b35b0db28503405c0ce0720e50be0af0e10ec0b90050040250c100200625000007501007a0aa07300003e0740081ba06527a0280f50ad4ef0501090000db22b0a730107133740705b1760f905740924c04f0dc1081390a00d105b5962a50d604912612e0a608a00700154f3db02506500003e22b1f20a73011e80712c803b17e1ea1f00db13c40013f1e326c5b334e0504ef27a0281050b61482960a840924c04f0c90bc23e1d30ea0a611400700154f3db03405c0f01330fe0250950ee0670323b007608405e0193690a75962a50d60490b50bb24701000003e00822b1bc3380a73010714082c803b1eb0ce03004d0182015450220702e40c20193690323b009d0391223db56903803f0be0bd0af0e10ec54f5530250e50b901322800200625000007501007a0730aa00003e0740081ba0390c103100c0251b610307608405e0193691b70db0950ee0672470750100323b01cb02d0000db07422b3380a73011842c03d30712c80391eb0bd09c0620720be0050040bd0aa0730af0e10ec07a04a0090e561b01500003e0740081ba2c90b909605d3ac40424a1480e62850240700220cd06e1fa02654520101818c01001322801936901b3280000db07422b3380a73013d31e840907225907608405e0950ee0672e403004d09d0390720323b00b930f36b35b38a00102503410018c01322801936901b32801820154502207003f0be02d0020062500000750100620000db07422b3380a73011843d31ba2c93ce0390bd0712c53180860ae00048b0a72c90391f133756341e0b91760f905740924c04f0c90bc2850d105b5962a50490b50bb0b90000db22b1bc3380a73011843d31ba1e80710391ea1f003f17609a09e0d703f5983af0930a40d82260590ca04c234,
0x124a02a01c30f36b0000db0091f20a50144096330c70fb38b4f90570b31842046270030380ff07014f3db1433e10240225452010170fe03500500414400154f1640162283e403702736914d37e45a1860b40e106100003e07422a3003390120cf01201419313417f12728a00a0006182af1161510780690a41184b83b105e0d404609e08e3ac1430240225ad5a53b30635d400336040424a02925e1c25983af00200602033d00e0f73b55a60a50870885f11c10210265452010173cf0273693e403701d32800500414400104a00901501622814d37e45a1860b40e106100003e07422a3003392c90350123020940ab4e361816d05305628a2af00f00007491418403b3002c940943e06f2fe4410292e83590bf0d30642a559600b5983af17606005f36040401a2b31840d20c76334090a80970dc17e4f90ba1fc0651435ad5a53b33b55a60a50870885f10635d40031c10240225452010173cf0273693e403701d32811241a1551ac0295ef5a20e30d913b23d0125d720a11b6900e90146185d22af03e0f603004d0b704447922224a00500414400104a0162280e037e45a2f400901518600003e07422a3000a72c943a43e0710203da4ef27a0352d023924022b5452010173cf01622802736906d3b001d3283a545a65502059224b0c539e3f73572e759c22903b29e3f84133766270030150ff0000db0090dc22903b0a71f22c91f01ea3d206507004854520101717608e0330600ef0210a206906a4b83b10020064452af00003603a0460455983af03c03d07c3db3e10fe0650050040c061800e54f1640162283e403702736937e45a1860b405f01f40424a02a01c30f36b14d00003e07422a3003390a50612be0210ef4105983af30f36b0363d66180e701109801a2b11ea0796322af00e11a03a0635372e61c10611383340ff01f40424a45a0000db0740099142291843003390a52c81821804093d207c1380770e901428a13507e0020064452af00003603a04604503c03d0210ef17608e0335983af06005f01f40424a1900635d400313d5a53b302a01c30f36b3cf0162280273693e4,
0x15983af00500438806b01f40424a0f20424b83b107d01c30f36b00104a0090150140aa0ec00003e0740a52c901208f0da44507500011b24a1493af15936b00200604406c1bb2010170fe01d00500414400131d1c10163e403702736937e45a0733ae2280b120a00f02502001200003e07422a02944520863507500011b24a1493af15936b0020062221cc0202c95a60a50870885f10b11c137e45a0732f420a00f00901501200003e07422a2c901d4096330c70fb38b4f90570b31842046270030380ff07014f3db1433e10240225452010170fe02b00500414400154f1640162283e40370273690b137e45a0730b40e102900003e07422a33901200a0001161510780690a41184b83b105e0d404609e08e0126181435ad5a53b30635d400302402220863503010b06c0210265452010173cf0273693e403701d32800500414400104a0162285983af0020062221cc02033d00e0f73b55a60a50870885f10b10090151c137e45a0730b40e102900003e07422a3392c902b17609a09e0460d405e5983af0930a40690780672e400005336040424a3ac4b83b10000db0dc94a1bc0a71f23391f01ea06f1ba1b41e801208f0da44507500003603a40424a0460455983af03c03d30f36b00200600f04406c0210ef0fe01200500414400131d0250201c10163e403702736937e45a3ae2282850140b107300003e07422a0a50290ff62700320418402b0060000754f918c00f02003603a40424a0460455983af03c03d30f36b0210ef2850143cf0273693e403701d32800500414400104a0162280b137e45a2f400901507300003e07422a0a52c901235b06e02614f3db3e10240225452010170fe02900500414400131d1641c10163e403702736937e45a3ae2280e10140e018628501200003e07422a3000201bb0200e10142852c95a60a50870885f11c10020064452af61800011b24a1493af15936b2010173cf0273693e403701d32800500414400104a0162280e037e45a1862f420a00f00901501200003e07422a3002c90295d400303806319013d5a53b317608e0335983af06005f01f404,
0x15d40035a53b335b03f19f04d15407503e0f602d0170aa0b90290e101604a00500400901509c06202706c04401d00003e0742c907143e0203ff0f73b55a63562221cc41c3441c154c36948132854847c45a14b28535b05b2d023924022b1540750170e101659c22901e11d11929e3f841337659224b02c16a19239e3f73572e700500400902003e0f60132284832020aa0f31385715be5176270030150ff0b901d02900003e0742c907143e3d20274664e05805d02be03909100007494a44145730107143e3d46926a803902017609a09e0d71020de5983af0930a40d81040df0070010820901620e43f503410000500409c06206e14809605d3ac40424a0e62850be0dd0cd1fa0264b83b107002402254520101807e0132280020062502af0006180100aa04a0090150200290e101600003e0742c930001d17504f24c4090a81240c70d21842046270ff0492a55960a70ea0d30bf5c40050040910f314c41213800340424a0240220cd02654520101801d07a0132280193690323b004a0090150be0dd0e10160020062502af0006180100290aa00003e0742c93003d202052160b28a2af59900961839b2826270ff07713800301507e0b704400007400994a44144744f2c918430007143e01d0020063c824004344509f00301d67667467067361800000e01322801936901b3280000db07400922b0a73390174453410635d401322801936901b3280020a30170006180100000db07400922b43e44244a43c14e01d62722b2403c80ff1520000091be1bc43e44244a43c14e07101708f1d70850021c20000740090721be1bc43e44244a43c6e00120771380b704412902f0020064f600039b2826180073e10e701109801a3342e62b11ea0ff1880101d11940132280193690323b001b3282d228502908b0fe00500422607d01c30f36b00131d1c13db05801206b01f40424a0f20424b83b10c40335983af0140aa0ec00003e0740a501607713512902f0020064f600039b2826270ff6180071313fd13800315f2d12141880101d11940132280193690323b001b3282d228502908b3cf0c4033,
0x10200cc0f013300509902f02b0290b900003e0740711b440a02708004e42c0030ba1fc3070383db12b0900710860ae0c817303100c1231df09102735b30f36b03f1b01540750100bd0170aa0290e101631d1c155302502b02d0200b900003e07407103902f00a00008306609d03901322803004d0182015450220700c20193690323b02dc01a0035073070383db0ba1fc1401303ea40424a03f1b01540750100bd0170aa0290e101602b54f55305409902d0b902000003e07407103940a0276321cd21835159a00c1b026939b28231560e2855983af4b83b12470c20193690323b01540750100635d43ea13812231d1c13db0202a76270030110980ff00500402502b02701702940424a0aa0e101645a0b900003e0740713d202d3fd3ea40424a07445a18420441a4515c41b00070013db03405c13a1381540750100170aa0290e10160e702031d02502b1c16270030110980ff0b900003e0740713d203b02701a5142512b30ba1fc55e0eb1840112ce1471261751a567501b3281420b55941211200c928a17e0dc04f24c4090a81241390a00492a55960a70ea0a608a0070013db3e10a103405c00515a06e04061802031d1c107a12814809605d3ac40424a0e62850be0dd2af0240700220cd1fa0265452010180a20100132280193690323b00aa0270e101602900003e07407130002b03405c06e4120070013db3fd0050040402851251842045c414c40424a0cd02602402254520101801d0132281383d66180be0dd0aa0e10162af0100290e702031d0091c16270030110980ff07a00003e0740713003d20270b704407700007494a4410713003d41b243e01d4453410635d40030150b907501d00001322801936901b3280aa00200601002902b00003e0742c902003f04a1b000500400901509c06207215407501001d6760240700270225452010aa0180200290e101600003e0742c907102b2d023924022b6270ff05b4120050040090910f314c1380030150b940424a0cd02602402254520101815407501001d6760290aa0e101602000003e0742c90713d20271832451912d8190063,
0x161800e37e36502722e16461b00c02901600007422a33902b36516437e45a01613602700022a0090290e115737e36522e3633fe15013c00d05a53b00116461b02728500500c01602900007422a0711bc00802108d0ac12922a00000e19f38e05522805236909b3b004d02102600700115f1012e519e1af0fc08b0225452010fd13c00d1570050e102037e36522e16461b00c01602700007422a0711bc00833902900719e1af0fc18c00e03603a04604503c03d0210480705452010fd0cc0f010117c0515b018317717608e03306015313d05f01f02a01c38e1d53fe15005a53b00140424a5983af30f36b5a53b305236909b3b000537e36522e16461b13c00d00c01602700007422a1bc0083390a502020a32247755b3bb6430b400022a0e101636516402737e0890d500022a8df0e000c37e0ac11e36502722e61b2f400900022a0080da8de00532c1cd62b21800a25b1d259a00c0250a90000100160201a21a11b11a01da00500003e0271762e13042852fb5ad5a53b31c12f726a0f73b53372580c604a5530091910635d40030e10040d625b00a00001001617913c26000d0151a21a11b11a01da00500003e2c902013d1530145a53b30000db0094220a500462b00000f1d268700c1643ae2280d61bc13c0042601da02900003e22a01600a00000f16425b0885f137e45a3ae2280d61791a21a11b11a01da02900003e22a00900408f0b90da2500006180020060100040290aa00003e07400502207002d0db2851540200cc13300509902f2470750100170b902b0b61ef5452010aa01804d0300270310290e101600003e0740710040fe0950ee0670323b007608405e2470db28535b05b13208100700131d1c13db3e102003405c00500402502f01936907202d15407501002b0170aa0b90290e101600003e07407140b03101a65050713f37524034e0504ef27a0280b80060193690ba1fc02d3ce3574a80e214b28535b0ea0a61140a75962a50490b50bb2e40001b009d0390132281540750100170e101659c22901e11d11929e2fd3e359224b0aa02c16a1923161d900700154f3db054,
0x10e10220705453ad1485fd00c00200615200061800f0184e802c4e901e4eb0285a80200344f34f21f20310000740080dd9148de40d02f14740002f10c0bb10d1696720495aa0d05463931800514064ea07f3fe53b15013c00d62f00102b1c23a50272850290ac23b00c00200615200061800f0184e802c4e901e4eb0285a802003422e61b0000740080dd9148de40d1f003117a08c4050035f70ba12f0cb0683b210f02d1ff0315693931800514fa07f3fe53b15062f1c23a50ac28500c0020061130000285a80184e802c4e90495aa01e4eb04f43502061800f02916967200102b22e61b17416516713c0980270000740080dd9148de3d203402e0082fc3144701e915859c4ec3f041138727830b35b5924ea0e118528500c02f0000740dd06f9148de28a0053342c84153e128c40d03110d0bc0ed1560d05a336a04f43502023b0514064ea07f04763f0012e01c23a50270ac28500c61800f0000740dd06f9148de3342c84153e140d1f002f0073d351c00018418618218055102d15617407004806e0fc19e0514fa3a50ac2850c30e102305a12a3b52d94ef4e75453ad5924ea59c4ec00c0ed1201f32af1680683b211015d07f0471150271c20020061130000285a80184e802c4e90495aa01e4eb04f43502061800f0000740080dd9148de18302b17406248f0d256c2ac00722e61907f5ab05a53b00115013c00d1c200200611300061800f0285a80184e802c4e90495aa01e4eb04f4350202812a302161b0270000740080dd9148de2c902956d56f24624f0270003ce2c917d0215300053b52d904b0002af32f1831772f461800e07f04763f00133b04142f0184e80285a80683b20201c23a50270ac0000740dd06f91433900c00700133b04142f0184e80285a80683b202012a28425320505a0270000740dd9143004040050e115737e36522e3633fe15013c00d05a53b00116461b02728500502900c01602b00007422a02006b1012e519e1af36040424a0ac16b38e05522805236909b3b03d607f3fe15005a53b0011c200200602115f0fc08b0225452010fd13c00d1570050e1020,
0x11830084050035f70ba12f08c1250201740080e13de3fe05a53b00102703102911e2f402b61b15002f13c00d0000740089148de30001a0a20132280193690323b00020062502af0006180100182015450220700200000740db0a73001f13d300802e00850550350224f02701a0035f71ae0e70213d661800f22e0305690111661c10000740db9143ce3383001821f003159224b02c2751c900a10e1171763e00cb2e51010e405d3ac2a440424a03110715c01e22959c0921581696720514fa3650020062502af00061800f0200e136304763f00122e0272850000740db9143ce3383001821f01b203004d03000a0002f72c125d0100182015450220240200000740db3380a70711b81b21eb0310b317414601322801820154502606e0fc19e0e81d02b805740924c04f0c91201762a40f10b059c22901e15c1070020062500000200e13de0471150272852a029a02911e2f402b61b15013c00d1f32af11061800f0000740089148de30018302f0e10f726a06f0020061893b55a60414f800e05a53b1a61a71c207f10636504763f00122e0270205983af30f36b0000740db9143ce3ed3390291d314818104518206a12813f17600b5965b109a0335983260190b80930424b85ee03207806707b04b0002db09f18a0020062000100285a80184e802c4e901e4eb0250200e11850580380090290000740080dd02b17600b5983260190b85965b10f11e915816967211727830b1ff02d11010f02404806e0fc15f3d607b18a0514fa07f04763f0010d51c23a50270ac0e13da28500c00200611300061800f0285a80184e802c4e90495aa01e4eb04f4350200380314ef4e75453ad5924ea59c4ec0000740080dd91402907004806e0fc1af0514fa3a50ac2850c30e10233b52d94ef4e75453ad5924ea59c4ec00c10f0cb02d22e1ff02f2af07f3fe53b61b15013c00d62f00102902b0271c200200615200061800f0184e802c4e901e4eb0285a80200340000740080dd9148de0310d81d02b700717d1fe3071d941f0d75653d607f3fe53b15013c00d62f00102902b1c222e61b15f0fc06e048027,
0x107806707b04b0002db09f18a0020062000100285a80184e802c4e901e4eb0250200e118505803800900d0000740dd00517600b5983260190b85965b10f11e915816967211727830b1ff02d11010f02404806e0fc15f3d607b25c23132318032f2852f43a50ac0e102300507f04763f0016550270123b52d94ef4e75453ad5924ea59c4ec00c00200613700061800f1c101b04142f0285a80184e802c4e901e4eb0200000740dd91400d09605d3ac1480e62850be01a0240220380cd0265452010180a20132280193690323b002500200625009f0000102db0980110e100e40424a5983af30f36b11e5f211102002b12813f00900d00007400801b3ac05802a01c03800908e03301f00047747d48b9150a500e06f00200625009f00900061800e0580e10dd11e5f211102b02002500d00007400833901a0b224705e08407663801501936905b1981ec00719e1af15f0fc0720080380be0e13de04763f00100a0d509801100200625000061800f02011e2f402b09f01b02700007400891400d0cc1010e405d3ac02402240424a00719e1af15f0fc06e0265452010180a20132280193690323b00e136304763f0010514fa02036528500a61800f0270000740db9141841f03d30711e83000080e167011d11916967214e1010f00071ed2eb1ec19800810636504763f0010200270000740db9141843d307133900a3b800e0f50ad00022b0db0713393014070080d054626c1740721546185650a840924c04f0c90bc0210072561ee15b07608405e00a11d11916967200834601936915728535b1800f73b55a60414f829223a1cc0200e13de1b002911e2f402b00200600f1c207f3fe15013c00d05a53b00102701a22e61b0000740089148de01b4c52614120b223b4ac09214809605d3ac40424a0e65f51761540f10b059c22911e2f402b01e02028535b24707500f0250000740088de3380a730107133644b1b200a10715c2d40e136304711528521729f0f800a00007523b00f02535b15104c0ca05911c20701b3280670ee0951d02b80270323b00200000740db8de1843382263012fe071336,
0x10160020010000001640020000000e000101000100022b00200f00100091400000000500094a0012080046040013a90030020001be0052240270010003ce0042e20270010001bd0031da00100059d00209605d3ac40424a1480e60be0dd0240220380cd0265452010180a20132280193690323b002500200625009f0000102db0980110e101411e5f211102000501b05812813f0090030000740010b224703805e08407663801501936905b1981ec00719e1af15f0fc0720e100404763f00115400c00a65501b09801100200625009f00b00061800f02011e2f400502700007491400324928559224b02c16a1921ff02d59c22901e11d11916967215424761805e08407656501936900200600f1c207f00c3ea1303071910635d460a1010cc00719e1af15f0fc00800301702040424a0e100411e2f400504763f00165501b0270000749148de00b13813a0721546180170200e100411e2f400500200600f1c207f04763f00165502700c01b00007491414e4090080be1063a545a0e100404763f00102700865501b03809801100b0020062502af00061800f02011e2f400500007491430000c00719e1af0fc06e0260cc10114c40424a35002402254520101801d0132281383d60e719160a6270ff0081900635d40033521830514fa2855a53b30020062500006180be1063a545a0200e100411e2f400504763f0016550272af00f01b0000749143008de00b1d314818104518206a12813f17600b5965b109a0335983260190b80930424b85ee032]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW2_sound F c_K 12 c_Sw (by decide +kernel)

theorem f1_eq : (fun x : Fin 5 → Bool => f0 (insertBit ⟨0, by omega⟩ true x)) = f1 := by
  funext x
  revert x
  decide +kernel
theorem f2_eq : (fun x : Fin 4 → Bool => f1 (insertBit ⟨4, by omega⟩ false x)) = f2 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f2 t → 6 ≤ t :=
  LinkN.size_of_unsat2 4 5 f2 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f1 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f1 ⟨4, by omega⟩ false
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f0 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f0 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 5 => (6 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (3 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f1_eq]; exact lower_1)

end Seed.Helpers

theorem Seed : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830820294549696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830820294549696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨Seed.Helpers.upperHalf, Seed.Helpers.lower_0⟩
end Donor0

namespace Donor1
namespace Seed

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def live : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live k s ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset α, s = insert a (insert b rest) ∧ live k (insert z rest)) ∨
      (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
        ∃ rest : Finset α, s = insert a rest ∧ live k (insert z rest))

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem compress {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ s ⊆ av, live bop uop goal k s := by
  induction k generalizing av with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr (Or.inl ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a rest
        have hs : s ⊆ av := Finset.insert_subset ha hrest
        refine ⟨s, hs, Or.inr (Or.inr ⟨a, by simp [s], z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, _, b, _, _, z, _, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

theorem first_live {k : ℕ} {s : Finset α} (h : live bop uop goal (k + 1) s) :
    s = {goal} ∨
    (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live bop uop goal k (insert z rest)) ∨
    (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
      ∃ rest : Finset α, s = insert a rest ∧ live bop uop goal k (insert z rest)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step | ustep
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩ | ⟨a, ha, z, hz, hn, r, hs, tail⟩
      · exact Or.inl done
      · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩)
      · exact Or.inr (Or.inr ⟨a, ha, z, hz, hn, r, hs, Or.inl tail⟩)
    · exact Or.inr (Or.inl step)
    · exact Or.inr (Or.inr ustep)

theorem live_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, rfl, tail⟩ | ⟨a, ha, z, hz, _, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨a, ha, huop a w hz hD⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem live_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) (hc : s.card = k + 1) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · have := live_card skip; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      have hcard' : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      obtain ⟨w, hw, hD⟩ := ih tail hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

end Live

section Lists

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

theorem ins_perm (w : ℕ) (l : List ℕ) : (ins w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold ins
    by_cases h : Nat.ble w x = true
    · simp [h]
    · simp only [h]
      exact (ih.cons x).trans (.swap _ _ _)

theorem ins_toFinset (w : ℕ) (l : List ℕ) : (ins w l).toFinset = insert w l.toFinset := by
  ext x; simp [(ins_perm w l).mem_iff]

theorem ins_nodup {w : ℕ} {l : List ℕ} (hw : w ∉ l) (hn : l.Nodup) : (ins w l).Nodup :=
  (ins_perm w l).nodup_iff.mpr (List.nodup_cons.mpr ⟨hw, hn⟩)

theorem mem_ins {w x : ℕ} {l : List ℕ} : x ∈ ins w l ↔ x = w ∨ x ∈ l := by
  simpa using (ins_perm w l).mem_iff (a := x)

theorem ins_length (w : ℕ) (l : List ℕ) : (ins w l).length = l.length + 1 := by
  simpa using (ins_perm w l).length_eq

def sortL : List ℕ → List ℕ
  | [] => []
  | x :: xs => ins x (sortL xs)

theorem sortL_perm (l : List ℕ) : (sortL l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (ins_perm x (sortL xs)).trans (ih.cons x)

theorem sortL_toFinset (l : List ℕ) : (sortL l).toFinset = l.toFinset := by
  ext x; simp [(sortL_perm l).mem_iff]

theorem sortL_nodup {l : List ℕ} (hn : l.Nodup) : (sortL l).Nodup :=
  (sortL_perm l).nodup_iff.mpr hn

theorem singleton_list {goal : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

end Lists

section FastP

def P : ℕ := 999
def M60 : ℕ := 5357543035931336604742125245300009052807024058527668037218751941851755255624680612465991894078479290637973364587765734125935726428461570217992288787349287401967283887412115492710537302531185570938977091076523237491790970633699383779582771973038531457285598238843271083830214915826312193418602834034687
def P60 : ℕ := 5357543035931336604742125245300009052807024058527668037218751941851755255624680612465991894078479290637973364587765734125935726428461570217992288787349287401967283887412115492710537302531185570938977091076523237491790970633699383779582771973038531457285598238843271083830214915826312193418602834034688
def M2 : ℕ := 28703267381856363105820830029442049600557942552217380011941068420644156534809257846416487157912656747961149115974686569336177974021576383285648283904166329634782497286328070000172194787060011217857231747515871561195403865911597090986829256510116588492726249139540599702236157401405827912384041055492583170336042227246114626400594871201978514725233694125107250679176656457630502033059070322940316970829301649748849104531755444964601010539963295812885222358475522980138739445897418009790020489304157645688845106395931503882087196604858013627228818945970656293858882200205710692704491363440546212787257343
def NGOAL : ℕ := 28703267381856363105820830029442049600557942552217380011941068420644156534809257846416487157912656747961149115974686569336177974021576383285648283904166329634782497286328070000172194787060011217857231747515871561195403865911597090986829256510116588492726249139540599702236157401405827912384041055492577812793006295909509884275349571192925707701175166457070031927234804702374877352446604331046238491538663676384261338797629509238172548969745303524097873071073555696251327330404707472487489303733218668597768583158439712911453497221078430855255780414513370695620038929121880477788665051247127609953222656
def NT : Bool := true

lemma hM60_def : M60 = 2 ^ P - 1 := by decide +kernel
lemma hP60_def : P60 = 2 ^ P := by decide +kernel
lemma hM2_def : M2 = 2 ^ (2 * P) - 1 := by decide +kernel
lemma hNGOAL_def : M2 ^^^ M60 = NGOAL := by decide +kernel
lemma hM60_proper : M60 ≠ 0 ∧ M60 ≠ M2 := by decide +kernel

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

lemma testBit_M60 (r : ℕ) : M60.testBit r = decide (r < P) := by
  rw [hM60_def, Nat.testBit_two_pow_sub_one]

lemma testBit_M2 (r : ℕ) : M2.testBit r = decide (r < 2 * P) := by
  rw [hM2_def, Nat.testBit_two_pow_sub_one]

def bopP (a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2)
def uopP (a : ℕ) : Finset ℕ := if NT then ({M2 ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2) else ∅

theorem bopP_comm (a b : ℕ) : bopP a b = bopP b a := by
  simp [bopP, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def nneg (x : ℕ) : ℕ := Nat.xor M2 x

def nsep0 (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.xor M60 (Nat.mod (Nat.shiftRight x P) P60))

def nsepA (x : ℕ) : ℕ :=
  Nat.land (Nat.xor M60 (Nat.mod x P60)) (Nat.mod (Nat.shiftRight x P) P60)

def nsep1 (x : ℕ) : ℕ :=
  Nat.xor (Nat.mod x P60) (Nat.mod (Nat.shiftRight x P) P60)

def nsep (d : Bool) (x : ℕ) : ℕ := Bool.rec (nsep0 x) (nsep1 x) d

def ncuts (d : Bool) (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : ℕ) (ws : List ℕ) : ncuts d (w :: ws) = (nsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List ℕ) :
    ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_nsep0 (x r : ℕ) :
    (nsep0 x).testBit r = (decide (r < P) && (x.testBit r && !(x.testBit (P + r)))) := by
  unfold nsep0
  rw [land_eq, mod_eq, xor_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_mod_two_pow, Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsepA (x r : ℕ) :
    (nsepA x).testBit r = (decide (r < P) && (!(x.testBit r) && x.testBit (P + r))) := by
  unfold nsepA
  rw [land_eq, xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsep1 (x r : ℕ) :
    (nsep1 x).testBit r = (decide (r < P) && (x.testBit r != x.testBit (P + r))) := by
  unfold nsep1
  rw [xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_ncuts (d : Bool) (ws : List ℕ) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (nsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def len (ws : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem len_eq (ws : List ℕ) : len ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change len _ + 1 = _ + 1; rw [ih]

def memN (w : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => Bool.rec ih true (Nat.beq w x)) ws

theorem memN_eq (w : ℕ) (ws : List ℕ) : memN w ws = ws.contains w := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memN w xs) true (Nat.beq w x) = _
    rw [brec, ih, List.contains_cons]
    have hq : Nat.beq w x = (w == x) := rfl
    rw [hq]; cases w == x <;> simp

def isFresh (w : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec (Bool.rec (Bool.rec true false (memN w ws)) false (Nat.beq w M2)) false (Nat.beq w 0)

def orB (x y : Bool) : Bool := Bool.rec y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by cases w <;> rfl

def frcT {α : Type} (w : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frcT_eq {α : Type} (w : ℕ) (k : ℕ → α) : frcT w k = k w := by cases w <;> rfl

def disjPairGo (ws : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) M60)
    (fun w tl ih =>
      frcT (nsep0 w) (fun w0 =>
      frcT (nsepA w) (fun wA =>
      frcT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec
          (frc (Nat.lor r0 w0) (fun r1 =>
           frc (Nat.lor sA wA) (fun s1 =>
             Bool.rec
               (Bool.rec
                 (orB
                   (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                   (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
                 (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                 (Nat.beq s1 sA))
               (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) M60)))))
    ws

def disjPair (ws : List ℕ) : Bool :=
  Bool.rec (disjPairGo ws 0 0) true (Nat.beq (ncuts false ws) M60)

def isGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a M60) (fun _ _ _ => false) t) ws

theorem isGoal_eq (ws : List ℕ) : isGoal ws = (ws == [M60]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoal]; rfl
    | cons _ _ => simp [isGoal]

def reach1 (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a M60) (Bool.rec false (Nat.beq a NGOAL) NT))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a b) M60) (Nat.beq (Nat.lor a b) M60))
        (fun _ _ _ => false) t2)
      t)
    ws

def revK (xs acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs : List ℕ) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k
theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro k
    change Bool.rec (motive := fun _ => Bool) (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) = _
    rw [brec, ih]; by_cases h : Nat.ble w x = true <;> simp [ins, h]

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)
theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call; cases next c <;> rfl

def callChk (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (call next c) (Bool.rec false (call next c) (disjPair c)) chkS)
    (Bool.rec false (call next c) (Nat.beq (ncuts false c) M60))
    chkT

def uOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) : Bool :=
  frc (nneg a) (fun w2 =>
    Bool.rec false
      (revK pre post (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c)))
            (Nat.ble (Nat.succ sz) maxNext))))
      (isFresh w2 ws))

def uAux (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (rest pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post))
    rest pre preCut

def uScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  uAux d maxNext (len ws) next ws ws [] 0

def bOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (revK mid post (fun m => revK pre m (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk false (Bool.rec false (Nat.beq sz maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble (Nat.sub sz 1) maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sa) M60))
            (Nat.ble sz maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sb) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c))))
            (Nat.ble (Nat.succ sz) maxNext)))))))
      (isFresh w2 ws))

def bPair (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.land a b))
      (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.lor a b))

def innerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep d b))) true
        (P a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post))
    rest mid midCut

def outerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (ws pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (innerAux d P a (nsep d a) pre preCut rest [] 0))
    ws pre preCut

def bScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  outerAux d (bPair d maxNext (len ws) next ws) ws [] 0

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  let tight := Bool.rec true (Nat.beq sz cap) NT
  orB (isGoal ws)
    (Bool.rec
      (orB (bScan true (Nat.succ k1) next ws)
           (uScan true (Nat.succ k1) next ws))
      (Bool.rec false (bScan false (Nat.succ k1) next ws)
        (Nat.beq (ncuts false ws) M60))
      tight)

def nopt1 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    reach1
    (fun k ih ws => stepF (Nat.succ k) ih ws)

def nopt : ℕ → List ℕ → Bool
  | 0, ws => isGoal ws
  | k + 1, ws => nopt1 k ws

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def keepChk (chkT chkS : Bool) (c : List ℕ) : List (List ℕ) :=
  if chkT then (if Nat.beq (ncuts false c) M60 then [c] else [])
  else if chkS then (if disjPair c then [c] else [])
  else [c]

theorem callChk_eq (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) :
    callChk chkT chkS next c = (keepChk chkT chkS c).any next := by
  unfold callChk keepChk; simp only [brec, call_eq]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) M60 <;> cases disjPair c <;> simp

def kidsBOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if isFresh w ws then
    (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk false (d && Nat.beq sz maxNext) (ins w r) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins a r)) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins b r)) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a (ins b r))) else [])
  else []

def innerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | b :: post, mid, midCut =>
      let sb := nsep d b
      let base := Nat.lor (Nat.lor preCut midCut) (ncuts d post)
      let r := rOf pre mid post
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.land a b) ++
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.lor a b) ++
      innerKids d maxNext sz ws a sa pre preCut post (b :: mid) (Nat.lor midCut sb)

def outerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: rest, pre, preCut =>
      let sa := nsep d a
      innerKids d maxNext sz ws a sa pre preCut rest [] 0 ++
      outerKids d maxNext sz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a base : ℕ) (r : List ℕ) : List (List ℕ) :=
  let w := nneg a
  if isFresh w ws then
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w r) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a r)) else [])
  else []

def uKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: post, pre, preCut =>
      kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post) ++
      uKids d maxNext sz ws post (a :: pre) (Nat.lor preCut (nsep d a))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  if !NT || Nat.beq sz cap then
    if Nat.beq (ncuts false ws) M60 then outerKids false (Nat.succ k1) sz ws ws [] 0 else []
  else
    outerKids true (Nat.succ k1) sz ws ws [] 0 ++ uKids true (Nat.succ k1) sz ws ws [] 0

def expand (k1 : ℕ) (L : List (List ℕ)) : List (List ℕ) := L.flatMap (kidsL k1)

theorem bOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOne d maxNext sz next ws a b sa sb base pre mid post w =
      (kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) w).any next := by
  unfold bOne kidsBOne rOf
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh w ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble (Nat.sub sz 1) maxNext <;> cases Nat.beq (Nat.lor (nsep _ w) base) M60 <;>
     cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sa) M60 <;>
     cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sb) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp [Bool.or_assoc])

theorem innerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    ∀ rest mid midCut,
      innerAux d (bPair d maxNext sz next ws) a sa pre preCut rest mid midCut =
        (innerKids d maxNext sz ws a sa pre preCut rest mid midCut).any next := by
  intro rest; induction rest with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid midCut
    change Bool.rec (motive := fun _ => Bool)
      (innerAux d (bPair d maxNext sz next ws) a sa pre preCut post (b :: mid) (Nat.lor midCut (nsep d b))) true
      (bPair d maxNext sz next ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post) = _
    rw [brec, ih]; simp only [innerKids, bPair, orB_eq, bOne_eq, List.any_append]
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.land a b)).any next <;>
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.lor a b)).any next <;> simp

theorem outerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      outerAux d (bPair d maxNext sz next ws) rem pre preCut =
        (outerKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (outerAux d (bPair d maxNext sz next ws) rest (a :: pre) (Nat.lor preCut (nsep d a))) true
      (innerAux d (bPair d maxNext sz next ws) a (nsep d a) pre preCut rest [] 0) = _
    rw [brec, ih, innerAux_eq]; simp only [outerKids, List.any_append]
    cases (innerKids d maxNext sz ws a (nsep d a) pre preCut rest [] 0).any next <;> simp

theorem uOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) :
    uOne d maxNext sz next ws a base pre post =
      (kidsUOne d maxNext sz ws a base (pre.reverse ++ post)).any next := by
  unfold uOne kidsUOne
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh (nneg a) ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (nsep _ (nneg a)) base) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp)

theorem uAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      uAux d maxNext sz next ws rem pre preCut =
        (uKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux d maxNext sz next ws post (a :: pre) (Nat.lor preCut (nsep d a))) true
      (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post) = _
    rw [brec, ih, uOne_eq]; simp only [uKids, List.any_append]
    cases (kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post)).any next <;> simp

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = ((ws == [M60]) || (kidsL k1 ws).any next) := by
  unfold stepF kidsL bScan uScan
  rw [orB_eq, isGoal_eq]
  congr 1
  simp only [brec, orB_eq, outerAux_eq, uAux_eq]
  cases NT <;> cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;>
    cases Nat.beq (ncuts false ws) M60 <;> simp

theorem expand_refute (k : ℕ) (L : List (List ℕ))
    (h1 : L.all (fun ws => !(ws == [M60])) = true)
    (h2 : (expand (k + 1) L).all (fun c => !nopt (k + 1) c) = true) :
    L.all (fun ws => !nopt (k + 2) ws) = true := by
  rw [List.all_eq_true]; intro ws hws
  change !stepF (k + 1) (nopt (k + 1)) ws = true
  rw [stepF_eq]
  have hng : (ws == [M60]) = false := by simpa using List.all_eq_true.mp h1 ws hws
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL (k + 1) ws).any (nopt (k + 1))
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ expand (k + 1) L := List.mem_flatMap.mpr ⟨ws, hws, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

lemma bopP_sep (r : ℕ) (_hr : r < P) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r ≠ z.testBit (P + r)) :
    a.testBit r ≠ a.testBit (P + r) ∨ b.testBit r ≠ b.testBit (P + r) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma uopP_sep (r : ℕ) (hr : r < P) (a z : ℕ) (hz : z ∈ uopP a)
    (hd : z.testBit r ≠ z.testBit (P + r)) : a.testBit r ≠ a.testBit (P + r) := by
  unfold uopP at hz; split at hz
  · simp only [Finset.mem_filter, Finset.mem_singleton] at hz
    rcases hz with ⟨rfl, _⟩
    have hr1 : r < 2 * P := by omega
    have hr2 : P + r < 2 * P := by omega
    revert hd; simp only [Nat.testBit_xor, testBit_M2, hr1, hr2, decide_true]
    cases a.testBit r <;> cases a.testBit (P + r) <;> simp
  · simp at hz

lemma bopP_mon (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = true ∧ z.testBit (P + r) = false) :
    (a.testBit r = true ∧ a.testBit (P + r) = false) ∨ (b.testBit r = true ∧ b.testBit (P + r) = false) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma bopP_anti (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = false ∧ z.testBit (P + r) = true) :
    (a.testBit r = false ∧ a.testBit (P + r) = true) ∨ (b.testBit r = false ∧ b.testBit (P + r) = true) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma ncuts1_of_live {k : ℕ} {ws : List ℕ} (h : live bopP uopP M60 k ws.toFinset) :
    ncuts true ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r ≠ M60.testBit (P + r) := by rw [testBit_M60, testBit_M60]; simp [hr]
    obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r ≠ w.testBit (P + r)) hgd
      (bopP_sep r hr) (uopP_sep r hr) h
    refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
    change (nsep1 w).testBit r = true; rw [testBit_nsep1]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep1 w).testBit r = true at hw; rw [testBit_nsep1] at hw; simp [hr] at hw

lemma ncuts0_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : NT = false ∨ ws.length = k + 1) :
    ncuts false ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r = true ∧ M60.testBit (P + r) = false := by rw [testBit_M60, testBit_M60]; simp [hr]
    rcases hc with hnt | hc
    · obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) (by intro a z hz; simp [uopP, hnt] at hz) h
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
    · obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) h (by rw [List.toFinset_card_of_nodup hn, hc])
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep0 w).testBit r = true at hw; rw [testBit_nsep0] at hw; simp [hr] at hw

theorem live_slack1_split : ∀ k (s : Finset ℕ), live bopP uopP M60 k s → s.card = k →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r < P, (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true) := by
  intro k; induction k with
  | zero => intro s h hc; change s = {M60} at h; simp [h] at hc
  | succ k ih =>
    intro s h hc
    have hgd : ∀ r < P, M60.testBit r = true ∧ M60.testBit (P + r) = false := fun r hr => by
      rw [testBit_M60, testBit_M60]; simp [hr]
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ | ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) skip hc
      exact Or.inl ⟨w, hw, by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ k := by
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨insert a (insert b rest), ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopP_mon r a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
          · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
        · exact Or.inl ⟨w, by simp [hw'], by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : (insert a (insert b rest)).card = rest.card + 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = k := by rw [Finset.card_insert_of_notMem hzr]; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) tail ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz; rw [testBit_nsep0] at hw0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hw0
                rcases bopP_mon r a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
                · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => by simp [hu]),
              Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz; rw [testBit_nsepA] at hwA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hwA
                  rcases bopP_anti r a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, by rw [testBit_nsepA]; simp [hr, h1.1, h1.2]⟩
                  · exact Or.inr ⟨b, by simp, by rw [testBit_nsepA]; simp [hr, h2.1, h2.2]⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => by simp [hu]), hSrest.trans (fun u hu => by simp [hu]), hdisj, hcov⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      have ha_nr : a ∉ rest := by
        intro hm; rw [Finset.insert_eq_of_mem hm] at hc; omega
      have hsc : (insert a rest).card = rest.card + 1 := Finset.card_insert_of_notMem ha_nr
      have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      have hzeq : z = M2 ^^^ a := by
        unfold uopP at hz; split at hz
        · exact (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
        · simp at hz
      refine ⟨rest, {a}, fun u hu => by simp [hu], Finset.singleton_subset_iff.mpr (by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq] at hd
        have hr1 : r < 2 * P := by omega
        have hr2 : P + r < 2 * P := by omega
        rw [Nat.testBit_xor, testBit_M2, Nat.testBit_xor, testBit_M2] at hd
        simp only [hr1, hr2, decide_true] at hd
        rw [testBit_nsepA]; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
        cases ha1 : a.testBit r <;> cases ha2 : a.testBit (P + r) <;> simp_all
      · exact Or.inl ⟨w, hw', by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩

lemma suf_eq_M60 (rest : List ℕ) (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ rest.toFinset) (hS : S ⊆ rest.toFinset)
    (hcov : ∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true))
    (hhi : ∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) M60 = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hR hu), ?_⟩
      rw [testBit_nsep0] at hu0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hu0
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, hu0.1, hu0.2]
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hS hu), ?_⟩
      rw [testBit_nsepA] at huA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at huA
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, huA.1, huA.2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (nsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (nsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨u, _, hu⟩ := List.any_eq_true.mp hq
        change (nsep1 u).testBit r = true at hu; rw [testBit_nsep1] at hu; simp [hr] at hu
    simp [h1, h2, h3]

lemma disjPairGo_of_split : ∀ (ws : List ℕ), ws.Nodup →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ ws.toFinset → S ⊆ ws.toFinset → Disjoint R S →
      (∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true)) →
      (∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) M60 = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, testBit_M60]
    by_cases hr : r < P
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd R S r0 sA hR hS hdisj hcov hhi
    obtain ⟨hw_nr, hrest_nd⟩ := List.nodup_cons.mp hnd
    change (frcT (nsep0 w) (fun w0 => frcT (nsepA w) (fun wA => frcT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (frc (Nat.lor r0 w0) (fun r1 => frc (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) M60))))) r0 sA = true
    simp only [frcT_eq, frc_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) M60 = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ (w :: rest).toFinset → A.erase w ⊆ rest.toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, P ≤ r → (Nat.lor r0 (nsep0 w)).testBit r = false ∧ sA.testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsep0]
        simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, P ≤ r → r0.testBit r = false ∧ (Nat.lor sA (nsepA w)).testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsepA]
        simp [h1, h2, hlt]
      have hcov_R : w ∉ S → ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S, (nsepA u).testBit r = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
        · right; right; right; exact ⟨u, hu, huA⟩
      have hcov_S : w ∉ R → ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
          (∃ u ∈ R, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu0⟩
        · by_cases huw : u = w
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 (nsep0 w)) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 (nsep0 w) = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
            (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, hu0]; simp
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
          · by_cases huw : u = w
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
        have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hrest_nd (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (nsepA w)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (nsepA w) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
            · by_cases huw : u = w
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, huA]; simp
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
          have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hrest_nd (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w ∈ S
          · right
            have hwR : w ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_M60 rest R (S.erase w) r0 (Nat.lor sA (nsepA w)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd R (S.erase w) r0 (Nat.lor sA (nsepA w))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_M60 rest (R.erase w) S (Nat.lor r0 (nsep0 w)) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd (R.erase w) S (Nat.lor r0 (nsep0 w)) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : ws.length = k) : disjPair ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) M60 = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨R, S, hR, hS, hdisj, hcov⟩ := live_slack1_split k ws.toFinset h (by rw [List.toFinset_card_of_nodup hn, hc])
    exact disjPairGo_of_split ws hn R S 0 0 hR hS hdisj (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma hNGOAL_inv (x : ℕ) (hx : M2 ^^^ x = M60) : x = NGOAL := by
  rw [← hNGOAL_def, ← hx, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

lemma reach1_complete {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 1 ws.toFinset) : reach1 ws = true := by
  rcases h with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · have := singleton_list hn h0; subst this; simp [reach1, orB_eq]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a, b} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    have hlen : ws.length = 2 := by rw [← List.toFinset_card_of_nodup hn, hs', Finset.card_pair hab]
    match ws, hlen, hs' with
    | [x, y], _, hs' =>
      have hxy_fs : ({x, y} : Finset ℕ) = {a, b} := by simpa using hs'
      have hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        have hx : x ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        have hy : y ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        have hne : x ≠ y := by simpa using (List.nodup_cons.mp hn).1
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact absurd rfl hne | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
      simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hz.1 with he | he <;> simp [reach1, orB_eq, ← he]
      · rcases hz.1 with he | he
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [Nat.and_comm, ← he]
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [Nat.or_comm, ← he]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    unfold uopP at hz; split at hz
    · rename_i hnt
      simp only [Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = NGOAL := hNGOAL_inv a hz.1.symm
      subst hae
      have := singleton_list hn hs'; subst this; simp [reach1, orB_eq, hnt]
    · simp at hz

lemma mem_innerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws pre : List ℕ} {preCut : ℕ} :
    ∀ (l1 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.lor a b)) →
      c ∈ innerKids d maxNext sz ws a (nsep d a) pre preCut (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, innerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, innerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_outerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (l1 post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.lor a b)) →
      c ∈ outerKids d maxNext sz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, outerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_innerKids_app l1 [] 0 post c (by simpa [lor_eq, Nat.zero_or] using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, outerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_uKids_app {d : Bool} {maxNext sz a : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      c ∈ kidsUOne d maxNext sz ws a (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d post))
            ((l0.reverse ++ acc).reverse ++ post) →
      c ∈ uKids d maxNext sz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, uKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    exact Or.inl hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, uKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma split_two {ws : List ℕ} {a b : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post,
      ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      obtain ⟨l1, post, hxs⟩ := List.append_of_mem hb'
      exact ⟨[], l1, post, Or.inl (by simp [hxs])⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨l1, post, hxs⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr (by simp [hxs])⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

lemma isFresh_true {w : ℕ} {ws : List ℕ} (h0 : w ≠ 0) (h1 : w ≠ M2) (hm : w ∉ ws) :
    isFresh w ws = true := by
  unfold isFresh; simp only [brec, memN_eq]
  have hb0 : Nat.beq w 0 = false := by
    cases h : Nat.beq w 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have hb1 : Nat.beq w M2 = false := by
    cases h : Nat.beq w M2
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  simp [hb0, hb1, hm]

lemma ncuts_ins (d : Bool) (w : ℕ) (l : List ℕ) : ncuts d (ins w l) = nsep d w ||| ncuts d l := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_lor, testBit_ncuts]
  cases h : (nsep d w).testBit r
  · simp only [Bool.false_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]
  · simp only [Bool.true_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]

theorem step_kidsL {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (h : live bopP uopP M60 (k + 2) ws.toFinset)
    (hng : ws ≠ [M60]) :
    ∃ c ∈ kidsL (k + 1) ws, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ |
      ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · exact absurd (singleton_list hn done) hng
  · have hcard := live_card h; rw [List.toFinset_card_of_nodup hn] at hcard
    have htcard := live_card tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hzp : z ≠ 0 ∧ z ≠ M2 := (Finset.mem_filter.mp hz).2
    have hfr : isFresh z ws = true := isFresh_true hzp.1 hzp.2 (fun hm => hout (List.mem_toFinset.mpr hm))
    have go : ∀ {d : Bool} {a b : ℕ} {l0 l1 post : List ℕ},
        ws = l0 ++ (a :: (l1 ++ (b :: post))) →
        ws.toFinset = insert a (insert b rest) →
        z ∈ bopP a b →
        (∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts d c = M60) →
        ∃ c ∈ outerKids d (k + 2) ws.length ws ws [] 0, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset := by
      intro d a b l0 l1 post hws hset hz' hcut_c
      let r := l0 ++ (l1 ++ post)
      have hperm : ws.Perm (a :: b :: r) := by
        rw [hws]
        have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
        have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ (l1 ++ post))) := by
          simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
        exact p1.trans (p2.cons a)
      have habr := hperm.nodup_iff.mp hn
      have hr_nd : r.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2
      have ha_nr : a ∉ r := fun hm => (List.nodup_cons.mp habr).1 (List.mem_cons_of_mem _ hm)
      have hb_nr : b ∉ r := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
      have hab' : a ≠ b := fun he => (List.nodup_cons.mp habr).1 (by simp [he])
      have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
      have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
        simp [r, ncuts_append, Nat.or_assoc]
      have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a ∧ v ≠ b := by
        intro v
        have hbase : ws.toFinset = insert a (insert b r.toFinset) := by ext x; simp [hperm.mem_iff]
        have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b rest) := by rw [← hbase, ← hset]
        simp only [Finset.mem_insert, List.mem_toFinset] at he
        constructor
        · intro hv
          have hne1 : v ≠ a := fun h => ha_nr (h ▸ hv)
          have hne2 : v ≠ b := fun h => hb_nr (h ▸ hv)
          rcases he.mp (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact ⟨hr, hne1, hne2⟩
        · rintro ⟨hv, hne1, hne2⟩
          rcases he.mpr (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact hr
      have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
          ((kept = r ∧ ws.length - 1 ≤ k + 2) ∨
           (kept = ins a r ∧ ws.length ≤ k + 2) ∨
           (kept = ins b r ∧ ws.length ≤ k + 2) ∨
           (kept = ins a (ins b r) ∧ ws.length + 1 ≤ k + 2)) := by
        by_cases ha' : a ∈ rest <;> by_cases hb' : b ∈ rest
        · have hnd : (ins a (ins b r)).Nodup := ins_nodup (by simp [mem_ins, hab', ha_nr]) (ins_nodup hb_nr hr_nd)
          have hfs : (ins a (ins b r)).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 2 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length, ins_length]
          exact ⟨ins a (ins b r), hnd, hfs, Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))⟩
        · have hnd : (ins a r).Nodup := ins_nodup ha_nr hr_nd
          have hfs : (ins a r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins a r, hnd, hfs, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
        · have hnd : (ins b r).Nodup := ins_nodup hb_nr hr_nd
          have hfs : (ins b r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins b r, hnd, hfs, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
        · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all,
            Or.inl ⟨rfl, by omega⟩⟩
      obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
      have hz_nk : z ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
      let c := ins z kept
      have hnc : c.Nodup := ins_nodup hz_nk hnk
      have hfc : c.toFinset = insert z rest := by rw [ins_toFinset, hfk]
      have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
      have hcut : ncuts d c = M60 := hcut_c c hnc hfc
      have hmem_chk : ∀ chkT chkS : Bool,
          (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
          c ∈ keepChk chkT chkS c := by
        intro chkT chkS hT hS; unfold keepChk; cases chkT
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases chkS
          · simp
          · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
        · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
      have hbin : c ∈ kidsBOne d (k + 2) ws.length ws a b (nsep d a) (nsep d b) (ncuts d r) r z := by
        unfold kidsBOne
        simp only [hfr, ↓reduceIte, List.mem_append]
        rcases hform with ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩
        · have hq : nsep d z ||| ncuts d r = M60 := by simpa [c, ncuts_ins] using hcut
          left; left; left
          have hcond : (Nat.ble (Nat.sub ws.length 1) (k + 2) && Nat.beq (Nat.lor (nsep d z) (ncuts d r)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk false (d && Nat.beq ws.length (k + 2)) (by simp) (fun h => by
            have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2
            simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d a = M60 := by
            have hc' : nsep d z ||| (nsep d a ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d a).testBit i <;> rfl
          left; left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d a)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d b = M60 := by
            have hc' : nsep d z ||| (nsep d b ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d b).testBit i <;> rfl
          left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d b)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · right
          have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hle
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 2)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      have hmem : c ∈ outerKids d (k + 2) ws.length ws ws [] 0 := by
        have htmp : c ∈ outerKids d (k + 2) ws.length ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
          apply mem_outerKids_app l0 [] 0 l1 post c
          have hrEq : rOf (l0.reverse ++ []) l1.reverse post = r := by simp [rOf, r]
          rw [hrEq, hbase_cut, land_eq, lor_eq]
          have hzop := (Finset.mem_filter.mp hz').1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzop
          rcases hzop with rfl | rfl
          · exact Or.inl hbin
          · exact Or.inr hbin
        rwa [← hws] at htmp
      exact ⟨c, hmem, hnc, hlive_c⟩
    unfold kidsL; simp only [len_eq]
    split_ifs with htight hcut0
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have hcut_child : ∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts false c = M60 := by
        intro c hnc hfc
        have hlc : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
        rcases htight with hnt | hlen
        · exact ncuts0_of_live hnc hlc (Or.inl hnt)
        · have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.toFinset_card_of_nodup hn, hs]
            have h1 := Finset.card_insert_le a (insert b rest)
            have h2 := Finset.card_insert_le b rest; omega
          have hclen : c.length = k + 2 := by
            rw [← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hnc hlc (Or.inr hclen)
      obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · exact go hws hs hz hcut_child
      · exact go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) hcut_child
    · exfalso
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have h0 := ncuts0_of_live hn h htight; simp [h0] at hcut0
    · obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · obtain ⟨c, hc, hnc, hlc⟩ := go hws hs hz (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hnc, hlc⟩
      · obtain ⟨c, hc, hnc, hlc⟩ := go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hnc, hlc⟩
  · have hnt : NT = true := by
      unfold uopP at hz; split at hz
      · assumption
      · simp at hz
    have hz_eq : z = M2 ^^^ a ∧ z ≠ 0 ∧ z ≠ M2 := by
      unfold uopP at hz; simp only [hnt, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton] at hz; exact hz
    rcases hz_eq with ⟨rfl, hz0, hz1⟩
    have htcard := live_card tail
    have hzr : M2 ^^^ a ∉ rest := fun hm => hout (by rw [hs]; exact Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hws_le : ws.length ≤ k + 2 := by
      rw [← List.toFinset_card_of_nodup hn, hs]; have := Finset.card_insert_le a rest; omega
    have hfr : isFresh (M2 ^^^ a) ws = true := isFresh_true hz0 hz1 (fun hm => hout (List.mem_toFinset.mpr hm))
    obtain ⟨l0, post, hws⟩ := List.append_of_mem (List.mem_toFinset.mp ha)
    let r := l0 ++ post
    have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
    have har := hperm.nodup_iff.mp hn
    have ha_nr : a ∉ r := (List.nodup_cons.mp har).1
    have hr_nd : r.Nodup := (List.nodup_cons.mp har).2
    have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
    have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by simp [r, ncuts_append]
    have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a := by
      intro v
      have hbase : ws.toFinset = insert a r.toFinset := by ext x; simp [hperm.mem_iff]
      have he : (v ∈ insert a r.toFinset) ↔ v ∈ insert a rest := by rw [← hbase, ← hs]
      simp only [Finset.mem_insert, List.mem_toFinset] at he
      constructor
      · intro hv; have hne : v ≠ a := fun h => ha_nr (h ▸ hv)
        rcases he.mp (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact ⟨hr, hne⟩
      · rintro ⟨hv, hne⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact hr
    have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
        (kept = r ∨ (ws.length + 1 ≤ k + 2 ∧ kept = ins a r)) := by
      by_cases ha' : a ∈ rest
      · have hnd := ins_nodup ha_nr hr_nd
        have hfs : (ins a r).toFinset = rest := by
          ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> simp_all
        have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
        exact ⟨ins a r, hnd, hfs, Or.inr ⟨by omega, rfl⟩⟩
      · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> simp_all, Or.inl rfl⟩
    obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
    have hz_nk : M2 ^^^ a ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
    let c := ins (M2 ^^^ a) kept
    have hnc : c.Nodup := ins_nodup hz_nk hnk
    have hfc : c.toFinset = insert (M2 ^^^ a) rest := by rw [ins_toFinset, hfk]
    have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
    have hcut : ncuts true c = M60 := ncuts1_of_live hlive_c
    have hmem_chk : ∀ chkT chkS : Bool,
        (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
        c ∈ keepChk chkT chkS c := by
      intro chkT chkS hT hS; unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
      · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
    have hun : c ∈ kidsUOne true (k + 2) ws.length ws a (ncuts true r) r := by
      unfold kidsUOne; rw [nneg, xor_eq]
      simp only [hfr, ↓reduceIte, List.mem_append]
      rcases hform with rfl | ⟨hkeep, rfl⟩
      · have hq : nsep true (M2 ^^^ a) ||| ncuts true r = M60 := by simpa [c, ncuts_ins] using hcut
        left
        have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (nsep true (M2 ^^^ a)) (ncuts true r)) M60) = true := by
          simp [Nat.ble_eq, hws_le, hq]
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq ws.length (k + 2)) (true && Nat.beq (Nat.succ ws.length) (k + 2))
          (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      · right
        have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hkeep
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 2)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
    have hmem_un : c ∈ uKids true (k + 2) ws.length ws ws [] 0 := by
      have htmp : c ∈ uKids true (k + 2) ws.length ws (l0 ++ (a :: post)) [] 0 := by
        apply mem_uKids_app l0 [] 0 post c; rw [hbase_cut]; simpa [r] using hun
      rwa [← hws] at htmp
    unfold kidsL; simp only [len_eq, hnt, Bool.not_true, Bool.false_or]
    have hne_cap : Nat.beq ws.length (k + 3) = false := by
      cases hb : Nat.beq ws.length (k + 3)
      · rfl
      · have := Nat.beq_eq.mp hb; omega
    simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
    exact ⟨c, List.mem_append_right _ hmem_un, hnc, hlive_c⟩

theorem nopt_complete : ∀ k (ws : List ℕ), ws.Nodup → live bopP uopP M60 k ws.toFinset →
    nopt k ws = true := by
  intro k; induction k with
  | zero => intro ws hn h; simp [nopt, isGoal_eq, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact fun ws hn h => reach1_complete hn h
    | succ k =>
      intro ws hn h
      change stepF (k + 1) (nopt (k + 1)) ws = true
      rw [stepF_eq, Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · left; simp [hg]
      · right; rw [List.any_eq_true]
        obtain ⟨c, hc, hnc, hlc⟩ := step_kidsL hn h hg
        exact ⟨c, hc, ih c hnc hlc⟩

end FastP

section CircP

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def pt (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
def rows2P : List (Fin 6 → Bool) := [pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 6, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 7, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 9, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 11, pt 13, pt 13, pt 13, pt 13, pt 13, pt 13, pt 13, pt 13, pt 13, pt 13, pt 13, pt 13, pt 13, pt 13, pt 13, pt 13, pt 13, pt 13, pt 13, pt 13, pt 13, pt 13, pt 13, pt 13, pt 13, pt 13, pt 13, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 14, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 15, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 21, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 22, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 23, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 25, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 26, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 27, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 29, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 30, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 31, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 33, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 35, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 37, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 38, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 39, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 41, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 43, pt 45, pt 45, pt 45, pt 45, pt 45, pt 45, pt 45, pt 45, pt 45, pt 45, pt 45, pt 45, pt 45, pt 45, pt 45, pt 45, pt 45, pt 45, pt 45, pt 45, pt 45, pt 45, pt 45, pt 45, pt 45, pt 45, pt 45, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 46, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 47, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 49, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 51, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 53, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 54, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 55, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 57, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 58, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 59, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 61, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 62, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 63, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60, pt 0, pt 1, pt 2, pt 3, pt 4, pt 5, pt 8, pt 10, pt 12, pt 16, pt 17, pt 18, pt 19, pt 20, pt 24, pt 28, pt 32, pt 34, pt 36, pt 40, pt 42, pt 44, pt 48, pt 50, pt 52, pt 56, pt 60]
def oneRow (p : Fin 6 → Bool) : List Bool := List.ofFn p
def X2P : List (List Bool) := rows2P.map oneRow

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_lt2P {W : List (List Bool)} (hN : W.length = 2 * P) (i r : ℕ) (hr : 2 * P ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x &&& M2 = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x ||| M2 = M2 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 ∧
  (NT = false → g.op ≠ GateOp.not)

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < 2 * P → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (2 * P ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

def inAvail (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M2 ∨ x ∈ av

theorem gate_stepP {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (av : Finset ℕ) (hinv : ∀ i, inAvail av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvail av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopP a b) ∨
        (∃ a ∈ av, z ∈ uopP a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen, hnt_g⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen hnt_g
  have hi := beh_lt2P hN
  have hmk : ∀ r, 2 * P ≤ r → M2.testBit r = false := fun r hr => by rw [testBit_M2]; simp; omega
  have hmk' : ∀ r, r < 2 * P → M2.testBit r = true := fun r hr => by rw [testBit_M2]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_M2 (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_M2 (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_M2 (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_M2 (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr, hi j r hr]⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildP (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = 2 * P →
      (∀ i, inAvail av (beh W i)) → ∀ o, beh (stepAll gs W) o = M60 →
      build bopP uopP M60 gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 hM60_proper.1
    · exact absurd h1 hM60_proper.2
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepP hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = 2 * P := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvail av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

def f (x : Fin 6 → Bool) : Bool := (17215830820328106688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def INP2P : List ℕ := [0xa15000142a000285400050a8000a15000142a000285400050a8000a15000142a000285400050a8000a15000142a000285400050a8000a15000142a000285400050a8000a15000142a000285400050a8000a15000142a000285400050a8000a15000142a000285400050a8000a15000142a000285400050a8000a157ffffff0000001fffffffffffff8000000fffffffffffffc0000007ffffffffffffffffffffffffff8000000fffffffffffffffffffffffffff0000001ffffffffffffffffffffffffffe0000003fffffffffffff0000001fffffffffffff8000000fffffffffffffc0000007ffffffffffffffffffffffffff8000000, 0x490c46092188c12431182486230490c46092188c12431182486230490c46092188c12431182486230490c46092188c12431182486230490c46092188c12431182486230490c46092188c12431182486230490c46092188c12431182486230490c46092188c12431182486230490c46092188c12431182486230490c467ffffffffffffe0000003fffffffffffff0000001fffffffffffff8000000ffffffe0000003fffffffffffff0000001ffffffc0000007ffffffffffffe0000003ffffff8000000fffffffffffffc0000007ffffffffffffe0000003fffffffffffff0000001fffffffffffff8000000ffffffe0000003fffffffffffff, 0x2925098524a130a49426149284c2925098524a130a49426149284c2925098524a130a49426149284c2925098524a130a49426149284c2925098524a130a49426149284c2925098524a130a49426149284c2925098524a130a49426149284c2925098524a130a49426149284c2925098524a130a49426149284c29250987fffffffffffffffffffc00000000000000000001ffffffffffffffffffff00000000000003fffffffffffffffffffe00000000000007fffffffffffffffffffc0000000000000ffffffffffffffffffff800000000000000000003ffffffffffffffffffffffffffffffffffffffff00000000000003fffffffffffff, 0x31c60e0638c1c0c7183818e307031c60e0638c1c0c7183818e307031c60e0638c1c0c7183818e307031c60e0638c1c0c7183818e307031c60e0638c1c0c7183818e307031c60e0638c1c0c7183818e307031c60e0638c1c0c7183818e307031c60e0638c1c0c7183818e307031c60e0638c1c0c7183818e307031c60e07fffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000003fffffffffffffffffffffffffffffffff8000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffc00000000000000000001fffffffffffffffffffffffffffffffffc0000000000000, 0x3e07f007c0fe00f81fc01f03f803e07f007c0fe00f81fc01f03f803e07f007c0fe00f81fc01f03f803e07f007c0fe00f81fc01f03f803e07f007c0fe00f81fc01f03f803e07f007c0fe00f81fc01f03f803e07f007c0fe00f81fc01f03f803e07f007c0fe00f81fc01f03f803e07f007c0fe00f81fc01f03f803e07f007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000, 0x3ff80007ff0000ffe0001ffc0003ff80007ff0000ffe0001ffc0003ff80007ff0000ffe0001ffc0003ff80007ff0000ffe0001ffc0003ff80007ff0000ffe0001ffc0003ff80007ff0000ffe0001ffc0003ff80007ff0000ffe0001ffc0003ff80007ff0000ffe0001ffc0003ff80007ff0000ffe0001ffc0003ff80007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (8) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (8)) l) M60 &&
    (if NT && Nat.beq l.length 7 then disjPair l else true)
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 6 := by simp [X2P, oneRow]
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
lemma hINP2P_cov : (List.range 6).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (rows2P.map f) = M60 := by decide +kernel

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma roots_ok : ROOTS.all (fun l => !nopt 7 l) = true := by decide +kernel
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP M60 7 l.toFinset := by
  intro l hl hnd hlive; have h1 := nopt_complete 7 l hnd hlive
  have h2 := List.all_eq_true.mp roots_ok l hl; rw [h1] at h2; exact Bool.noConfusion h2

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 7)
    (hrep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = f x) : False := by
  have hinv : ∀ i, inAvail INP2P.toFinset (beh X2P i) := by
    intro i; by_cases h : i < 6
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X2P) C.output = M60 := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X2P; rw [List.map_map]
    apply List.map_congr_left; intro p _
    exact hrep p
  have hb := build_mono (to_buildP C.gates hF 6 X2P INP2P.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := INP2P.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ INP2P.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 7 l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ 7 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : okRoot l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hnt : NT
      · simp only [Bool.false_and]; exact ncuts0_of_live hl_nd hlive' (Or.inl hnt)
      · cases hlen : Nat.beq l.length (8)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ ROOTS := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_no_live l hl_root hl_nd hlive'

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 12]⟩], 13⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 f 8 :=
  ⟨wit, fint, by decide, by decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 f t → 8 ≤ t := by
  intro t h
  by_contra hlt
  obtain ⟨C, hfan, hsz, hev⟩ := h
  have hF : ∀ g ∈ C.gates, okGateN g := fun g hg =>
    ⟨(hfan g hg).1, (hfan g hg).2, by simp [Seed.NT]⟩
  exact refute_core C hF (by omega) hev

end CircP
end Seed

theorem Seed :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830820328106688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830820328106688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨Seed.upper, Seed.lower⟩
end Donor1

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target (x : Fin 7 → Bool) : Bool := (((4294967264 * 2^48 + 281462085582847) * 2^48 + 211930866253824) : ℕ).testBit (tableIndex x)
def order (i : Fin 7) : Fin 7 := ([6, 0, 1, 2, 3, 4, 5] : List (Fin 7)).getD i.val 0
def renamed (x : Fin 7 → Bool) := target (x ∘ order)
def row (n a : ℕ) (i : Fin n) := a.testBit i.val
def witness : Circuit := ⟨[⟨.or, [1,2]⟩, ⟨.and, [4,7]⟩, ⟨.and, [0,2]⟩, ⟨.or, [3,9]⟩, ⟨.or, [8,10]⟩, ⟨.and, [6,11]⟩, ⟨.and, [1,2]⟩, ⟨.or, [4,13]⟩, ⟨.and, [5,14]⟩, ⟨.or, [12,15]⟩],16⟩
theorem upper : HasCircuitSize 7 target 10 := by
  exact ⟨witness,by simp [witness,FanInTwo],by decide,by decide +kernel⟩

def index0 (i : Fin 6) : Fin 6 := ([3, 4, 5, 2, 1, 0] : List (Fin 6)).getD i.val 0
theorem floor0 (s : ℕ) (build : HasCircuitSize 6 (fun x => renamed (Fin.snoc x false)) s) : 8 ≤ s := by
  have moved:=Lift.relabel_size index0 (fun x => renamed (Fin.snoc x false)) s build
  have agrees : ∀ x : Fin 6 → Bool, renamed (Fin.snoc (x ∘ index0) false) = (17215830820294549696 : ℕ).testBit (tableIndex x) := by decide +kernel
  rw [show (fun x => renamed (Fin.snoc (x ∘ index0) false)) = (fun x => (17215830820294549696 : ℕ).testBit (tableIndex x)) from funext agrees] at moved
  exact Donor0.Seed.2 s moved

def index1 (i : Fin 6) : Fin 6 := ([4, 3, 5, 2, 1, 0] : List (Fin 6)).getD i.val 0
theorem floor1 (s : ℕ) (build : HasCircuitSize 6 (fun x => renamed (Fin.snoc x true)) s) : 8 ≤ s := by
  have moved:=Lift.relabel_size index1 (fun x => renamed (Fin.snoc x true)) s build
  have agrees : ∀ x : Fin 6 → Bool, renamed (Fin.snoc (x ∘ index1) true) = (17215830820328106688 : ℕ).testBit (tableIndex x) := by decide +kernel
  rw [show (fun x => renamed (Fin.snoc (x ∘ index1) true)) = (fun x => (17215830820328106688 : ℕ).testBit (tableIndex x)) from funext agrees] at moved
  exact Donor1.Seed.2 s moved

theorem lower (s : ℕ) (build : HasCircuitSize 7 target s) : 10 ≤ s := by
  have permuted:=Lift.relabel_size order target s build

  have changes : ∀ b : Bool, ∃ y z : Fin 6 → Bool, renamed (Fin.snoc y b) ≠ renamed (Fin.snoc z b) := by
    intro b;cases b with
    | false => exact ⟨row 6 0,row 6 19,by decide +kernel⟩
    | true => exact ⟨row 6 0,row 6 19,by decide +kernel⟩
  obtain ⟨b,t,smaller,sub⟩:=Lift.gate_elim_two 6 renamed s ⟨row 7 34,by decide +kernel⟩ changes permuted
  cases b with
  | false => have floor:=floor0 t sub;omega
  | true => have floor:=floor1 t sub;omega

end PEqualNP.Outside.V_meta_101019__k10

open PEqualNP.Outside.V_meta_101019__k10 in
theorem PEqualNP.Outside.V_meta_101019__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282364464861796991280541597863772160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282364464861796991280541597863772160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨upper,lower⟩
