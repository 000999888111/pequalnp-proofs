import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_98647__k9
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
namespace Seed

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 256

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 128 := ((x >>> 128) ^^^ x).setWidth 128
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 128) ++ (0 : BitVec 128)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD (128+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 128+i.val < 256 := by omega
  have hi' : i.val < 256 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 128) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 128)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 256 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 256)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 256) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#256)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩

def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (16909548241260431496) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 6)
    (nd : inputs.Nodup) (reject : search 6 inputs = false)
    (sample : ∀ k : Fin 256,
      target (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    6 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 256) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 6) : Bool := bit k (inputs.getD i.val 0)
    have same : List.ofFn x = inputs.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < inputs.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (inputs.map (bit k)) = bit k (~~~goal)
    rw [← same, he]
    exact sample k
  obtain ⟨t, ht, run⟩ := compile gs o hg inputs inputs.toFinset init evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t b inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (search_complete ht 6 inputs nd (lift low run)))

def rows : List W := [(0x0c3238084c843876#64 ++ 0x8881ebc101738092#64 ++ 0xded37afefded7df3#64 ++ 0xfde5fbdb3f77a6ff#64 : BitVec 256), (0xa2450607826b0109#64 ++ 0x237e141e46881a6d#64 ++ 0xbbffff07aaffb3cf#64 ++ 0xbe7f1ebec7ab5bef#64 : BitVec 256), (0x05b98080939bea9f#64 ++ 0x62e27dacaf1c4502#64 ++ 0xadbd9fe1d3daea9d#64 ++ 0x625a7decef9c5d12#64 : BitVec 256), (0x7fba05df55308106#64 ++ 0x411d81a0d897db5b#64 ++ 0x3faea55597ba833e#64 ++ 0x831f85a4d89fdb5b#64 : BitVec 256), (0xe3c792f5601f0429#64 ++ 0xed1214603a46feb5#64 ++ 0xc7cc96f97f2b7c39#64 ++ 0xef8ef5613a56feb5#64 : BitVec 256), (0xefd5a42cba01428c#64 ++ 0x71e5de2bb898282b#64 ++ 0xe895a43dbe03cfe5#64 ++ 0x59a5de2bb8d8a82b#64 : BitVec 256)]
def witness : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [9, 11]⟩], 12⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject : search 6 rows = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 6 → Bool, Circuit.eval witness (List.ofFn x) = target x := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok : ∀ k : Fin 256, target (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
  decide +kernel

theorem checked : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909548241260431496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909548241260431496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t := by
  constructor
  · exact ⟨witness, by simp [FanInTwo,witness], by decide, witness_ok⟩
  · intro s hs
    obtain ⟨C,fan,size,computes⟩ := hs
    have low := bound_from_search rows rfl (by decide) reject sample_ok C.gates C.output fan computes
    have cap : binaryCost C.gates ≤ C.gates.length := List.length_filter_le _ _
    change C.gates.length ≤ s at size
    omega
end Seed
theorem Seed : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909548241260431496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909548241260431496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t := Seed.checked
end Donor0

namespace Donor1
namespace Seed
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn (x : Fin 4 → Bool) : Bool := (60136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def F : List (List ℕ) := enc2 4 4 (rowFun 4 fn) rows

def c_Kw_0 : List Nat := [
0x8360000d41a03306400000000000000000000000000000006200000000000000000000000001800005e0000002e05a0b0000000560a814828000000000000000000002704c094000240460881080004007c0f01d0000700d81a0320000c01702c054000140260480880002003c0700d01802c0500901001c0300500800c01001,
0x8000c00000000000017c2f05d0b800000000000000000000000000005b000168000000000002c8580ae1580000000015400000000000000000000000000000000000054000000298000a41442804f09c134000000000002604b00000025000092120238460000000004508810c210410001001f83e07a0f00003b0740e41c037,
0x80000000000000000000000000000000000000000045089110000000870002180008510820c41081000000000800fe1f80007d0000000007c0001ec3d0790f01dc3b0000001d43a07300000039000000000388700de1b83686c0d6000350690d019c330650c818c00062000000000000c2000000000000000000000000000000,
0x8ae000000000ad1582ac550001522a0538a6000000528a4146288508a013e2784e8001380004d8000000000000000000000000000000000001340000000000000000000000000000000002644c09712c0000000000000000000000000000000000000009500025000093000000490001222404788e11a000000000000004608b,
0x8d61aa00000000000000000d400034c690001a200000000000000000d019e3380000019a00000000000000000000000000000000000000000198000658ca00032400000000320000c7000318628c4186308608c017e000000be17a2f05d8000002e8000000002e4000b816e2d85a8b4166000000000002c8588b015e00000000,
0x8f1000000780001de000770000003b476000000000758ea1d2000000e800039c000001cc000000e5000390718e21c2000700001be378000dd0000000000000000000000000000000000000006e000000000000db00000000000000000000000003686c8d800000000000000000000000000000000000000000000000000000d7,
0x8000000000011400000089912000444000000004408790e0000000000021a430858000000008510921041c000000004180000020a00082000206408809001fe3f8000fd1f83ec7d00000000000000000000000000000007c8f800000000000000000000001ee0007b0000003d47a0f3000000790000000000000000000000000,
0x8000004e0001370000000013626a0009a1332644c49812f25c4b40012c0004ac9512925049c9300024a00092123244484000000000000000000000000000000000000000004808f91e23a00000000000000000000000000011c236468001190000008c1170004588a80000000000000000000000000000000000000000000000,
0x800000558000002aa000aa0002a6548000000000000000000000000000000000a88002a0000a78000000000000029c000a680029852c00000294000a48000000000000000000000000000000000000000000014800051ca30000000000000028a000a214300050800000282000a00000004fc000000004f89e93c2764e89c800,
0x800000000be8002f85ec0017a000000000002f25e0001772ec5d400000000000ba000000000b99720005c4000002e05bc000000005b8b696c000000000000005ac000002d45a4b4000000000b39662ca590001632c4584000002c057caf15d2b800000000000000ad95a2b256000000000000000000000000000000055c00000,
0x98f0000000000000000000000000000c7000000000000000000000000031a630c580000000000000000000000000000000000000000000000000000c5189310000000000000000000000061cc300030a000000000000000000030860cc1000000000c0800000000000000000000000000000000000000000c017f0005f800000,
0x9ba000000dc8000000000000000000000000000000000003706dc001b6000000001b53686ccd91b1360000d780035c6b4d61ab000000d51a9000000001a834e698d280034868cd11a134067c0000033c67400000000670cd99a000664cc0000000000019732c65400000000650c9800324644001900000000000000000000000,
0x9db3b4764ec0003ae758ea800000000ea1d3000748e89d039e000e71cd39872ce51c9000000e41c70000000000038c000e280000000000000000000000000000000000000000000000000000001c4000000001c300000000000000000000000000000000000000000000000708e0800000000e00000006fcdf0000006f4de1bb,
0x800000000001fa3f27e0001f73ec7d400000000000000000000000000000000000000000000fa1f3000000001f23e2000f80003de7b8f69ec3d6000000000007a800000000000000000000000000000000000000000000000000007a4f41e7000000f30003ca000f21e3000000001e23c2780000003be778000003ba000ee000,
0x8000000000000000000000000456001150004520011422744c8940022400088c002224428810f8000008790ea1c00086d0d2190008610ba160008550a2134240000021142083c0020e41a8300020b4148250420740c81502203404805000003fe7f8fe800000000fe0003f600000000000000000000000000000000000000000,
0x8000000012580000092924a480000000024748c00122a4448600000242000000002414808fc00000000000000000000000000047c000000000000000000047a000000000000011e23b4740011c80000000000000000000000004700000000046e8d91a8000008d000000466001190004628c00000000000117a2e45a00116000,
0xa6e4da9b0000000000000000000000000000000001358000009a934a680000013380000099800000000995320004c6000002624c298000000000000000000000000000000097c000004bc000000004ba9712d800000968000000009652c0004ae000002564aa950000004a600000252000000002514a00012780000093926a4c,
0x8000000000028700000000000000a18000000000000000000000000000000a140000000000000000508000000000000014180000000000282502000000005009fd3f0000000013ea7c0000000027b4f49e53c2774ec9d400000000000000004e89cc00000000000000000009c93880000000138000000000000000009bc00000,
0xabc576ae95cab856e000000000000015b2b5568acd592b1560abd572ad558aad552a9550a9d5300054aa9151aa2542a814fa9e53aa7000000536a694ca980000014ba9652aa5000293524a454828f0000014728d000a3000000000001458000000000000051400000000000a24000000000000000000000000000000a2000000,
0x80000000000000000000002f25e2bc177aee5da0000000000000000000000bb175aea5d2ba173ae6000b95722e35c4b8400000000000000005c0b7d6f0005bab70002db00000000000000000000005b4b656c2d75acb556a2d35a4b45682cf59cb35662cb594b25642c758c00000000000000002c5588b0d612c1580afd5f2bd,
0x80000000000000000000003090000000000000000000000000000000000000000000000000000000000c2000000000000000000000000000000000000000000000000000000018380000000000000000000000000000000030660a0000030400000000303604c05802ff5fc000002fd5f8bed7d2f95f00017baf65eabd0002f3,
0x800000000000000000000030b000000000000000000000000000000000000000000000000018500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000c558a31362400000000000000000006220000000000000000000000000000000000000000000000000000620c3d8700000000000000000000000000000000000000000000000000000000000000000000000000186b0c,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x100000000000000000000000000000000000000000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
0xb1e5018a18b000760c753ee2862c001d7b1c4f78a18b00075ac6d3ce2862c001d5b1a53beed8a80056ac654e7bb62a000d8b18537eed8a800146c5d467bb62a003143164ed8893ab0e32b8953b80651ad08e56274f1c794f03a522dd9016294f3d494f86e52cea922f865402894d61b4f58753e61f4fd8853fe2b502003ddb15,
0x9a75b66956d5bf2f96d0b19af5546b5541ab54dc794f75253eead8d0a362e6c58c3b6640eb58dfbb62a003c3aa7650a2f14316000f2193a8ac50c58003c664ca2714316000f1192a88c50c58003c3648a1f14316000efd91a86c50c58003bc644a1714316000eed90a84c50c58003b6640a0f14316000ed18fa82c50c58003b3,
0x96e35eaa8d6aa8356a9b8f29eea4a7d53b28552ca4d8b18756c6851b17766c79d831df76c5400787556ca8039a513a68d7bcae48c2900189f4b0285269a95bc69d6e5bd2f16d8b51af5546b5541ab54dc794f75253ea9d941b1630ead8d0a362eed18fbaf639eed8a800f0eaa594a4695e2705200334401c4fa5c142924d4add,
0xb2e531e1d958002f6cb54bf8765600037b2c00e6a44f9a75f26957c1a35ef2b9230a40062853089f4a1708c05b92deab005aab654aa594aa7650abd539ab54cac5549ad551c794f2b35566bd5575253e6c58c3ab63428d8bbbb642ec18eab5632003c3b2b00e69c4f1a55f068d7bcae48c290018a14aa27d281a95bf6e8b9db9,
0xa0b666021088fc41e3ed068fa4163e400212a68cc80527d5b29ed6c27324a9d49327724e9e49427f65de1d958000e15fcbcb315b29f00517800c9ed52177547e1d95a7f65c5ed968000e05b8b81722e89c93a2764f1c7d9800b562ba957ae955aba155ae7552b9953ae535cbb95ab19f76c57c3b2b000ac997a99f0ecac0027f,
0x8706f2dedbfb877296759b00421607883aef212bc20d9ab0100000199321aad28b8e200ea3887a8f001c7987b170088290620f66a0108481520ebbe0b99f0100000199321aacc85ab0a2e38403a8e21ea3c0071e61ec4c0220a41acd0cdc140200200010600800cc990d56442d5790955b45c7000751c43d47800e3cc3d88804,
0x80421a0a883aef212bc085af18466e80400000664e8b8e342002107b3541acd105b3300a7169a33265a2698f08b62c1f5890726201b9870662ec018bcb31426a4087a8f00ea3b8fb304f24a13b9274ea499399252ea194b98642e218cb78629328fa4522b90486a3f20d8f8816bf1fe8f47f4350020da900bdb2d0decb000377,
0x907019048ca10d56a0100000966e00cc9b0e0cc01d4710f51f45c7180035fc7908c7b2eece00106b4561b50ac8b1172003d31f374c50d34220550640d90c00841d779095e042d78871604df45c4b54a4e1867cbe4c429175a0b1c946472a0d1cd46c73a0f1d747c7606f658eed90ab265feed8abb063a000d790e4225dc04b37,
0xf1e422cf80106d4621acfec8c11d1ec3286f658001bb8707105d59e8020da888359fd9082063d8640decb0003770e0e00b9b3c0041b50a86b3fb2003b47b0c61bd960006ee1c1be17167600836a150d67f6400758f618837b2c000ddc3837c2dece80527d5b29ed6c27f65de1d958000e09c93a2764f05e59c8042160388480d,
0x97600c5d59eb891a730533173678e04634b94b45c59d96f674df45c4b54a45e59ca792b49dcaca752b09ccabd9d66ce546fccd4e8e1867cbe4c4df85ecb64acde858cb249cde0564b04941c5810a45d601d4710f51f4d1992135201bd9617b65aac997fbb62aeb58dbaf638ecd8f3bb642f2193bb063aed18fbbc644000d7b77,
0xa0d56082d57c1301c84d48000e3c8418710b682000019c401265a1803282603403a8e00a7169a332426a400071e61ccb084b4000000ce200932d0c018c1301801d4700538b4d1992135200038f30e65841d9f8042160cc8483220e0c6189c4004000029bd65a269908909328fe46a310d8008359fd21aad63db38012cde940f4,
0xb0e0cd1f906c7a3fa1a80106d42b2003d314689470745171c201d4706f658001bb8706f6df0bbf1e8250640420a41ad1400003344014d180000d0640451d628d100106b40a1b51447d0dd21844b11336c68db41402107c1206f658000383797045dc8380968602107ab441aacd05ab2426a400071e420435a12b141c02004996,
0x8e14163800021242145da40020d67f436a3f8f619a4c09a61e651961c500800001b46a2e3890700841ad1505aac012d0e0c01882603003a8ea68cc909a900decb0003770e0de5bdb7c704e50bbf1e42041da38020d67f436a3f8f619a4c09a61e649961c4826032180310decb0003770e0e50bbd3520e00da333400a65189072,
0x80035ca99542aa558abadc8a5698d21088e300084a8bb4b0084340790b01c4240680020c43a09b4a00842c0710901b048ca517690c383347a3fa1a80110d6841b51fa1167ce546fb761493353a4ae48c2917590f51f2604d32c38b4d199213521c7d5186f658f2193bab635eed8aab265e000831770e0014d7b4901083c7120d,
0x95a4ee5653a9584e655cbc006b3acd8bab3d2e6cf0b8b3b2dece838b4d2f6cb4003436f8dddbcb7b6fee01c3b88716e50bb34e00c5bc351730f85d4499710e25e434c7d41920d0fc8f46f1fd0947b4085ed96800686dddbcb7b6fee2cbb07169a5c1582fc6922dcd6007356becd4afa34ebe4d2af8346bde5aa52362c61d831d,
0xa90e3ea8c04afe564cbcd8b1876cc81da31f146c5de4327756c68005b32ee1c4352ae6f6de5bfb8b728d400210702042c0f10d05e4240ac1532f06cd442738105cce3110dec5c3f323128c4c39c7d41920d0fc8f46f1fd090700041b51fc98134cb0e290f51f4d1992135201bd96000e3cde5bdb7f716e50bb86a00ad3d9ca79,
0xa90001c780430e658d440420b1de83476d22369480d6b1a110c6041a111d483c74c864552111251c342e0cbfb812f6c503cdbf2fb6f4bcc80430ac17e34f194d3462b7d2e46b003db96986ad7d9a95f469d7c9a55f068d7b9af6052ed2f4b94b42900180200027d3980569f744c82a72b6aa4ae2ab2baab4af0a148801d47213,
0x9a35ee6bd814c24d52d92b4b249d2c1250a400627d39dd1320e5520c98134cb1a8aaf2bec3c3386b3fb1ed020095fca9cadaa92b8aacaeaad2bc285225b22c5c7d51ab265e6c58c3bf646ecd8f3af638eb58d8a362ef2193bab634001bb9770e2d480210d06842c19c313880080010968041d9f80538a01d4710f51f4d199213,
0xb7e6f05d9c737a0e01b5aa80420e0908581a83c6d60c1a421aad6918f0a3a3a887a8f001c7804315636014842116a8010838242120848681b21606a0f1b38386b20c1a00004398ab1963600da996c6f6d42db16b6f05a2da1676fc5d5c5188b745d2e3187560bf1ab0d56942eda30af6882a8d6007356becd4afa34ebe4d2af8,
0xbad636002da1ad14ad6404a4724891491a4324490490a3f2400012432dad0d600106d4101acfec7c0d51ec3106f658001bc0706ee5bdabb394f2b5d3bad64eab5539ad4f0ecac000702f2d599c97800c9e4a917512c9d49a9710e29cc9616f0d49dc9f1730f965d1dc9347560d0847f41f60504c7d41161d0ec834385ed96800,
0xc1301800187b1500c00a8b1076ba01cd18a535628658a4895e90cd38b23522ccd7aeb14a948d8b1875ac6dd5b1a564cbfddb15760c74001ac96a691878a16b8014a085827e138a184927a11a2c9f18a279a269dd000511a4b4d6aac549d03d6b60252390148a401218ff4823f91f8fd0009218754b6b459da20aa560bf25824a,
0x804010d7c0210d05a42c11109033094dfc1d365064d3808000014ca41369441daed1769600da9a1352043d4780751cc806831a190c6061314169c7d531aa00e68c63cc04c72e92d89e006285ae1a71646a4599af5d6295291a517e6c58c3bc644ed9900a362eac997fbb62aec18e8003592d65cb0f6bc000049a700a6520c018,
0xcc04c72e12b89e006285264b215cc48ce20d55c82d56c2505707410c1602a84d4800932d04db010f51fc7d4680732aef1913b463e28d8bbaf638001870a435601484b6169441c0600021d04db02ac41402083004212085068ed21a06c8581a4223a9078e98386b2901ad8306828e1a100400087a8f426a438fa8d0000198ab19,
0x86d42e5d566d85270e00bd5bc4b05bc3a9710ec1ad09b7c2e36e12806f6585ed96f87656ac997bb063aed18f80013e5da401784eed94031755965cd6417b65be1d958002ec5b8b81784e6d91a121156a0038f00821ad8c7551c348841a0c19035c7d4680732a0018731500a42db100841e3cd088eea506fa901af6403418c0c2,
0xb4c6fa6b1c0ab06f05da40b680020dcf383d3ba0e4e7c530a513022c480760001d34969ed109db6700c5bc4317110121914c844461b00106b42962ca2d892856149cb802f56f12c3822fd6f92e1730ee5d43c1796ac1c50cb7c2e36e12817b65a1bd962b265eec18ebb6640ed18f80013e5da40a796cc896420810e0008b9006,
0xb6b00e6ac681a717268c52cc04cb2dd2a4b1490280019af5d62952d1a91826945f9b1630ef1913b363ceb58d8a362feed8aab265eed18f80035827ae2320972da804a475888fd6024952a003a903c484911201436d2018b786a2e22023ea0890888c360020d6886c49444f8bb4bcb560e2864ba8782e61dcbdb2d0decb000752,
0x8c134a2fe5c36c00ea3a09b6021ea3cd8b18766c79d6b1b756c6851b17f76c555932f768c7c001ace3cc5556381632279b6807352be8d2af814800c50b6b35630cd78c634e300d18be5525e2de17b362c6051b17564cbc001ac558e058c89e970db0039a919869456cbf4c12cd261b1630eed90baf638000d61a234c6b8d50a1,
0x93d09b550f1c503c4d30a231810762110c84441d4d4971f546ab4b7db82e44fc239410900f4eec4c3b290c85245217540ed3482796110a3b6640ac9978002880dcd617762a9f435b7d702db808106009054cb90b6c4425b08046be435b180932cc4454b0f1426a8039a717268c52cb74a92c5244af486280019af5d62952d1a9,
0xb17768c7d5932f75ac6c001ac3552c4bb3806e201083810212d860a997216d880235f00ea3886b6301265a09b6021ea3f8faa6000c64521ab61cc418ab700ccc3cca47a406011afb776a40257f00751d04db010f51f45da5a13521c7d518006325dd8a8716de9704f36db7e5f9c1a27b1651da79e78a61489d005286da520910,
0xb2f75ac6c001ac3552c45237300e6bc631a31392e52d4ae48c694531a714e6a4541b1630ed18fbab634000d61aa962e0452b7200c5d59e9736785bd9d1716765e5ab3891a6dd85237d1701c5811ae00e68d7bcc14cd2d5294ae48c2900189f4b0a9cbbdbd2f4694531a714e6a4540a14905ed969b1630ef1913b063aead8d0a3,
0xbb363cec18ebaf638ead8d0003586aa58b760084241090b035070d8c1834c0008710c20cc518c0096ea02107b3541acd105b3361c1998b07d6201b9890728f47f64121a8f88163f20d426a438faa30005ddbdb796feddd080040d6dd06dcca4e06880389e0066bd759a514c69c539a9150285243c664c6c58c0a362feed8aab2,
0x8086ee6480100061cd4404b756322118a87a65a26a42a229028564ca3f0d800835b7400ad2483b4721ad0a09b60422cf887a8f00ea39bb0a470632dbe8b86fc2f5bc0ac6f42c5ca8df0e2c0b8faa335c01cbb371346271c0b7299a9d25da5e96c95a5aa5296493a57246148dccd48a834e29cd28a60decb0d8b18790c9ddb320,
0xab05f86b0039ab1406bc6fdd0322c3cc93946ee0080000751d04db010f51fc7d51cae48d3353a1a75f2aacae9a35eea9cad9a55f0aa4ae1a95f4ab4af5b22c46c58c2b265ef2193bab634000bb8706ee010528086f08fc36002930268359fd658d463d86661e6480100000ea3a09b6021ea3f8faa30decb0001770e0ddc02394,
0xb21766c79d7b1c75ac6dd5b1a146c5d5932ff76c54001ac61edf000003324014ca51769704db021352043d4780751cc3850009601c7d531aa6ed2c1254ae48ceb58dbab634000d60a56f6d7a5c25796893dda31f760c740030f35827dbd00313e92c52a529642c25a0b7146c5dd7b1c760c74000a0b6ed1da49ad6f263db08de,
0x8bf3522ccd38b297095e5a24f13c00c50b7d34629658b7635ebac52b7b362c61da31f760c7451b17564cbfddb150006b0d537e172699b5cb74a86bd758a56f668c52cb16ececd8f2b265feed8a8003586a850b7d00e6a4661a7172694569a314a6ac50cbf4c12dd2a4b34992c5244af4862800189f6f46bd758a56f66c58c3bb,
0x937b084f5be171b70940bdb2d564cbdd831d00027d8ab19626de9a4b474fae040316f1325cc3b9751045c44049647b20109c844401a8011796acdf0b8db84a0e00bd5bc4b0e48c75ce4e25ed9686f658ac997bc664ced18fbb063a0004f86c2ec1c1c00020d683838b6f8fc1cc36a100decb000315632c4dbd5832eedfc039a5,
0xa7b708e093eb815625afa9a9ee3ea340399561edf18a0b496893d8c0c297095dbd96db6e92e590ae354df95932f75ec71da31f760c74001ac13ec4da4b47706ce438af64f2b5d3bad64eab5539ad42f0bb7c3b2b0006b3a92b04f8e08031790f65c43b1755e85cd7996f5e52050c8707005ddbf86d4209cc9a2792729dc9c582,
0xb2f756c68000712f05d8b9b8800c5d4329730c85c43196f0c45ed968002f05da3db8700c5c44616f0d52311947d4101b1c01735945dd6897559b644a5b8830b711321796ac5ed96f87656ac997bbc6440004fb780e09ddc33642eeb3cb8ac62deb14bcb56f0ecac000704e6e150486c701600989775a7e1d9580062227dbc070,
0xb590016d052b8a698abd721af6046b1bd8a400627d325c530b6e0b9389466df10c48c11d2043c2a72b6aa4ae2ab2baab4af0a1489eed8a8a362eef1912b265eead8d0000e36ccbab89698abd721af6046b1bd8a40076e0b909f6cadf10c2765e72043baa72b6aa4ae2ab2baab4af0a14896c8b13764071edc3fbb62a28d8bab2,
0xb8c0001c4bc38d2f2ac17e34d18a6b1bdcb94b42900189f4a16f0bddb92e2e011237d433214404800ec5c00316f7165d5c4973710285225b22c4dd901c7b70eed18f8a362eec18eab265e5ed96bab634000389782ece31c50a400627d285b92e36d4b437d432de5064800eb1f0350a362eec18eab265e000388a02dee2dbd9ad,
0x9df89c12c1c00127c0141b9d927a1181da9328aa5000752694500a13492740f2263912c0d08512b05f92b9233ab634002d91ad14ae400527b5a69e5692775a29d56827370a1c5c727f65de1d958004f85ddc7b8d2f2bd80027c0e2e3800003324014ca30e0cd45da5c136c11e901a1352043d4780751c0257f3776a5c7d51976,
0xb541a24340f90903a41c0e34816d30132c1a3552d128dc530ac5c9fdb92e2e2517d87436df50994362650587c8d11b2083e4810ee5e5ab07171c43d4783b5265154a75353dc7d523451572c5243471612cd2634b1792dd2a37f2ed6ed2abb6640ed18fab265eef1913b063aecd8f3af638eb58d8004f89ecd68090d6284b9b92,
0xa7b35a024358a12eae542393e00b131c8945528003a934a284d249d03c278501ca00106e7881c9d48a2136250420000e9a334d0784f5c980106e7881c9d48a2136250422780149f847898e441eb5b276d9da70c96983125d25d970966df97eb7a5e9c1a27702886c5946b1250d8d9b76326c98a1a683c09a0e02283206885004,
0x82769c325a60c46902da111b99749765c2599689458f948b7e5fade97ab725c6c7a2c706899c0a206fa84ca1b1491422a4388790a20a408782f2d5838b8e21ea3c1da9328aa5124a95ea6a7b8faa468a2ae58a4868e2c259a4c6962f25ba5470e60ee1a61778c895932f76cc81da31f760c75ddb21766c79d7b1c75ac6c0027c,
0x835b7e5f89d005706898a1b11282c349fb0b27ac26438862f2d5838b8e076a4ca2a9468628e57a4368a2ae58a4876cc815932f75ac6dd5b1a0009f3a91ad0d6284b7b9601291d8824557e90d5f24157a8fd5e1407284f5c983d6b6d5068cc04cb714c2b89461644a632137ec50d342405b0640d90c0084edb390b05242414107,
0xa4c96292257a4314000c52b9013ee003500201000036a0000664802994afc4a8d637c2f2d5838b8e2eee3c03a8e826d8087a8fa2ed2d09a90076a4ca2a94ea6a7b8faa4b66585db320760c755932f768c7cbdb2d75ec71d6b1b756c6851b170decb00027c4f6dd987b973ce0d800b4e1920e4e783d3972e92ec530a51201dc47,
0x9ad1480f49eb983960f1c9c4706c4f00293b6ced3864b4816d2e92ecb44a36fcbf5b92e2e0d13b7d42962ca3585274c6cdbb1534f07812c180324200234c1884340b90b02c41c0a4b84b3058cf5bd2f4c4c9b38144160d071436245058713f6192144047e0e25c00316f72c5d5ca973724decb6b47160d1455b431476dd26cb3,
0x87171c5ddc797b65a0013e752286e6c0189f4c628521cc11a32b851b553e2d08e5c580b111c1c0a362eef1913ab634000d68a407a505cd00313e95c50a43972312570a369a799a11cb8a013a23837146c5dda31f756c68001ad1480f49fb9900627d278a14872d45b4ae146d24eeb423971302344706c28d8bbb063aead8d000,
0xf1e284c389dd5e00a42dcf2ac414020830042160b1078f3212085088ee41a3b6121bba506f20e1aca406b487a8f426a4086b63001c780431964200dce80313e93c50a4396a2da570a3692775a11cb89811623835274014a0b9a27ee649eb98146c5dd831d756c68001442846b45203d738018bab142e6c4cb8b122dec44bcb56,
0x80373b57cf9b571ad53ceacc34ced1dbcdc6312c80a63182876d8b6b8a46b64119588446de907c8e125234464851011f83880751c435b180932d04db010f51fc7d5234816d2d127b802f56f12c38830b711323bf646ac997bbc644ed18fbb063a0013d94261c6b49d8a013e1b41cb102e2e7ce0b232374a87b24660e841a0800,
0xdb84a0e20c2dc44c8f0d922b265eef1913b063a0013d94261c6b49d89f0da0e5881737423e108008a5e709078f364e47e941be48cc1906aae84a0ac8400441639083810a326620a997216d8909a9021ad8c04996826d8087a8f001c78a130e276c418ab21ac4015d01096246712330682c0548400420e04085b9e82a65c02000,
0x85277ec8d5932f2f6cb5d6b1b76cc81da31f760c7451b170009f13db0e35a2909d8a0744ab0830044140208482b41a3c88581a4223a9078e98486ee941bc8306828e1a100400002ba0ac67d5ad8d998e9aee518c6405318a13a71c8eac8232b0885e4909591a2364087700ea3909a9021ad8c04996826d8087a8fe3ea91be171,
0x8046bf718c4b18286c509d38a46b62111d8442f23849c851052043c17400c5cdd097173e5bc3547d410c45c23792d36d5238380032c0558373ced11b3b4e192e00bd37c2e2d205b06c7012e92ddbc4b16e1284b449e278019796ac1c5c717771e01d4703b526435b180932d04db010f51e0f5ce1437365154a75353dc7d52453,
0x94261c6b49d8a106e1ac0290b748021088f841e3ae979c2a3e6a59395362e4fecba39b0e86e490959041f0b90062e21c63fa0eb044d98919c41aab905aad82c054bcb560e2e38bbb8f426a438faa42f6cb40027c4f6021bd37e71c1acb717400a425d191b6447012330684c0b884004abe7cc838106ae35a0a997216d8a61a67,
0xa556f25a6daa490e2e39da31f564cbcbdb2d760c7437b2c75ac6dd9b1e75ec71e1b2476cc800027c4f6c38d693b47c2841b80574e0252290b4864280024847c9192055174c02107b0441ac0d09a90001c78a113b00a41d05246420905d2a5196a2dadc971692769bea14aa2432c293a48cc1d8ab62e3ea91d831d564cbc0027b,
0xcb516cd24ed55174c905d2a116a891c82b14346c40cba0b5590600c4140204180210b748425d19796ac84d4824952a50dcd90d6c6024cb4136c043d47d4d39d1201db451572c52416f72dd4d4f71f5485d443c8644cc68a358a44ee08bf5be4bb2ec64b4f3cf14c2906a0041b5aab8f31972d36b7b2db6dd2697771edfcbb5bb,
0xc530a51201d87171c5ddc780751c0ed4990d6c6024cb4136c043d4783d73850dcd945529d4d4f71f548ed18fab265eed99006f658f0d923b363cebd8e3ad6360013e27b61c6b45213b75002522911486c16aa1e341c021a60c441a39a5c259a36676de97a6264d9c0a20b0683a428808fc1c4b80062e61de402136f85c6dc251,
0x9796ac1c5c714552850dcd8004f9d489d16f7529665c8c4b7a5e9a69e3702886aa912b1250d8c9ac48cc1a0e82121001085b414223c083824a446d20f1b300400002ba763451ac52277045fadf25d976325a79e70d40081b0010dad541c9cf71e631bf9766f65b5bc96968a2aee5a6db76956dba4db6a92658a48140e891fab6,
0x8a413ec61d58094864352391248a446a99e0aa87941c00106e78920ab847eade2884d278e51a58bc96e94edd1766fc870a0b0f9041f0b90062deea4bcb56076a4d24a95286e6c363800e2e38bbb8f6902da5a24f6983125c257766c795932f2f6cb5da31f760c740027cea46b41e09f6305c0ba13a754014a0b0d27ec2c9eb09,
0x8216f25a60e1b1b6a91c040009602adbb39700664802994688d9d873a8274ea8ba8822e220242223b1250cbcb5600ea3a09b6021ea3e8bb4b426a401da9307ae70a1b9b28aa53a9a9ee3ea90363800e2e38bbb8f6902da5a24f6f85c6dc2507005eade25869c3265d25b2f6cb55932f75ac6ddb320768c7dd831d0009f13d9ad,
0xb446cf6d0b493a752de1ab87171c0ed49b4816d2d127b4e1932e92dbad636ac997bb6640ec18e8004f9d48d6b7713e5bdd680421a0b48481984a6fe0c9a76405318a13ab208cac221791a2364087721ea3f8faa40009ec0486d6fae248310a2e6eb1aeb142744180258442e42c094810ef050cd17200cc45c216f6ae43411909,
0x90d05a4f5c9c2537ed1dbcb202996d8b6d90464de90794161c4fd8648d1191f83883b5265154a143737d4d4f1ac6f802000003324014ca51769684d484136c043d4780751dc7d520a14896c8b106c0041acfeb7672f1edc397771e5e5ab07171cac99786f658ead8d0004f89ed8783c692d35a7b896844188517175c2ae58a47,
0x86c0042852206b3fb6c8b10080000f5ce37672e00cc90053286b1be47b70e5ddc79796ac1c5c700751d04db010f51f45da5a135200ed4994552850dcdf5353dc7d523b363cac997bad636eed9097b65aead8d3bc644ed9903b463eec18e8a362e1bd960004f89ec5230f75e7201c001a944081b9e748cc1a298522100109d005,
0x976b6c5b658a476fc875bd210b685a6c313fb044d9bc38462c6a98919e62066a0d81f82e05e0a813218011a98ce2120665fa5f83269ee11836284e9c322db0885e4508a9021e0ba0062e2eb8b7bad2e6eb08582220e081a18a383a6c9c418569c325a60c46f85c5a40b695e9098c3abb889925d25b97095edc25096893c4f003,
0xa6bb94631c723a924258363802eeb4c38b8d2f2b61e1b24564cbfc3b2b77ec8dddb21768c7dd831d0009ed3e0a413e5d4d6bb20020e4fa0373b31782ec4d08e0001d03c692d689fbb10020e4f48373b31582a44d0900001d03c692d48a0bb00020e4f48373b31582a44d090501ca34b1784f5c993b6cf2dd29b476f2d1455dba,
0x9775a61c5c69795b0df0b8db84a0e00bd5bc4b0ac997bad636ed18fbb063be1d958004f69f05209f2eaecc008393e40dcf145a0b31442693c00a4fdd8941760d6c6cb571acd4c6734c188d205b13b7500f5ce03b5265154a143737d4d4f71f548c3dd7cb449f2e12bcbf4bf708c1b8645b228454c34cf718c4b8a46b23849cc7,
0xad8564cbdd831df0ecac37b2c75ac6dd9b1e75ec71e1b240006ad3d8a1628ed4b4db548ede1c24b0152c41b8318184c505a4b84af2d127b0f6f86a9bf07171a5e56c2b265eeb58dbb463eec18ef87656000521ac4f627dda169b6a91dbc3849602a588370354df8d6bb263050d8a13ab1088ec221790a20a4087861eebc36380,
0x86d6aae3cc637f2ecdecb6b792d2c4454dcb4db6ed2adb749b6d524cb14902800189f7685dd6987171a5e56c30f6f86a9bf2b265eed18f86f658f0d923b363cebd8e3ad63628d8bf87656000521ac4f6ed8b8db84a2df50a4b51696149d06a0041b5aab8f31972d36b7b2db6dd269775a6dfcbb5bb4aade4b4db54921c5c6979,
0xa93001d498c34d692d29ad13a078ee9b4a4558690d61241582509ca0006924f09d34aea40f0a03b90020e4fa0373b31782f44d0900001d3496b40f0a0bb801290c8e24722491488d633eb550f28380020dcf12415708fd5bc5109a0ed49a4952a003a931869ad681e13d76e5eade2597028865c8c2b1250d8cb70628ed435002,
0xdb84a32d45a3156e0c4454b0f6f86a9bf1ad156d10e7c480772c5240a0006ac99797b65a1bd963b063a28d8bbad636ebd8e3bf6460018c8a413c0e49da4777c2bcd637b964939d7b1c000d1852bbd44121441b802f45d9c05bc4b0ac997bb463e000358700d8c604fbbc0e91f90897871a001bd3460e2eeddc9417704f5db83b,
0x804216e7a0a997212d8402000006e759036ab8a615c4a2f91a230b80062ee1e4ba8782e61dcb786a90084e3ea070d4008bcb560e2eeda39d6a9e422af91a6f65b6dba4d8961040399564635261a6897030d898ae966930a183f0da826c01334f8e0958967ea6a48a28406f25a6daa4921ad8c04996826d8087a8fe3ea99be171,
0x86d41250c1fb156e084d4810f51f60099cb8186c4454f1f54c01ccaa7c7046a9bf30f6f88fd5b24952aac4b39ad1560f4e9f53524d10e794508112c20c480772c5243792d36d524b7b2db6dd268a00065ed9686f658ac997bb063aebd8e0a362eeb58d8006322904f039276f0004a4520e90c830004908f923240a9eefc08106,
0x9730ef2191348c45f2010997b65a000bc314712df5c186b782018b888c2ee1e4ba8782e61dcb786a9188be402138fa81c350022f2d5838bbb68e75aa7bbf482c11c418541c022e236a4223b990b9da406b40100041a3a28eb4400a65d05aac8300620a01020c01085b07212c1923bbe6f85c486b63b709440499696a2d209b60,
0x8020d6f05c117e6f85c5c4185b7c976dc251b88daa5d8c896a2d25c0c3354df9bc969b6a925bf976b76955c3983b86985c798cb969b41e9d72f2d5838bbb6f65b6dba4d27a10a259d40decb15932f76cc81d831d75ec71e1b24776c85d9b1e75ac6c0031913c2841c93aea4d198a3206346b1e10062de218b888c2ee1e4ba878,
0x9ac21ad8c04996826d8087a8f000c678f30e20c00de2bc26366cd90b9d004000029970126ca0f8248380820a01000ea3ba9a9e6222a4d537e962921d6b1b000c644f0a10724eb8f346358c5083bc400a5042f13f0ba0009d14427850a2f3c37725042a34827915cf4d8442ed4ca4b4b2812043ca7c71f63d1758743a5d9aa86c,
0xa489669325ba5498e9b05000328aa5124a95482f1fa9a9e276f01e1b24146c5dd9b1e75ec71d6b1b000c645209e073c789e140284f20029435824fd5d1455280009d75227850120bc703c4280241b350425b080400000de280751c435b180932d04db010f51e0018c8a4e3cc38d5b1620cf19a090a00884477109043480d6c1c,
0xa4c96e9525fa6014000c9dbc0492a57a9a9e776c8451b17766c79d7b1c75ac6c003191482781cf1e282f28f234d3cd1402883c6d291561a43584509e424178e4ede075353c0018c8a413c0e78f13c280f25dfa47211538eb346788419e33156e0c4c57317174c44549aa6fcc3dbe1ad1b28fd5cc4b086d68fa13e00b179e1cb1,
0xb453a35748ad4d2081bd960006f00e6244584fa1b1c4a437981fe4121e2f0e34380020d68c2c894d6aa7bda59e1aba45aa990f0decb00037e07313a2c27d62c1b19038948ef2ceb34678953c8410678cc55b8246012c4c57317174c4454a4557e6a9bf30f6f80f4f51ad19cd48f4a4357c9055ea3f5791582a44b0892c5244b3,
0x8598b215a2784a89410a2483c278f24a0bca492a5609b60ea6a7887a8f00ea3a58a48966932dba4d96e951bc969b6a925bf976b76955c5989b8e9a4500030decb15932f76cc81d831d77ec8c51b17766c79d6b1b75ec70003191482781cf1e79c1fe4121e2f0e340037e6941c5e68708f882cbc38d0e000835a30b22535aa9ef,
0xb24146c5dd7b1c000c645209e072f3de086a0045e5ab07179ad2cf0d5321c91004a4379891de5b822fd6f92eb8830b2ec645c46d4c6cd9b2173a0080037c2e2014cbdb84a307c124140212d45a10678cc55b806d46d2e061b17174c445480932d648a82415706a9bf30f6f89f1c103d3b06b4582b12d6d58f93463a88fd5bc5a,
0xa55b6e936daa4906c00520ab814000c1eb9c076a4ca2a94492a562784a8c217d1fab748ea88bbaa34f6a913fb2e564cbc37b2c760c75e2325786c91d9b1e75ec71d6b1b146c5c00038ea44f4d6942e3e278523d00844f1e1c4b3a917cfa145528d1c5835b1b3d4d541ac6fc6ad53143543c79e713b7812cd264c74d828001bc3,
0x8b0966931bd96db6e934bdb2d564cbdd7b1c778c880075235ad5050b810d6f48e3036002d085103d6032b9233ab6340001c03a88c6b452bd10149e49ca772709f4ab2752ab6110a598478df0b886a004e40c6db84a21b5aaa7370b73137cb516c1c5e6cc91b4d24ed38f318dfcbb37b2dade4b4b4b3bcd74fcd5174d72d36dbb,
0x90f51e01d470a0007c7de809f4af30468cb9188d54f5b4d3c40d80083d73850c2894552914426c590ac295e8c4706c0ed4986f658ac997bbc644ed18fbc3648ecd8f3af638eb58dbab63428d8b800071d489e9ad632f4c0316f72c5ddc79751049f4a697311a5c4464844416411848c45ee20c2dc44cb304689796ac1c5ddb47,
0x800071d489e9ad7a80108581e212054838108366a20b99c82a65c02000006e759008f9188c886b63b22534049964f8e3d8b87e6261cd8886f61e19cbb3559068723fa0f8fa8223d9ff0d800835bd20e2eedc41857005e9c798c6fe5d9bd96d68e2c1bc9696ee58a09b60b88996de259b969b6dda55b6e93659a4cb6a926d9a44,
0x8a362eeb58d800358278bb86db20c65eaa23b12512428834f8e3cbb3550d800835bd20e2eedc017a71e631bf9766f65b5a38b06f25a6de259b969b6dda55b6e93659a4cb6a9245000313e95e5c8c46aa7ada69e206c0041eb98632f4c52bd1076a4e238368a21362c8560decb15932f768c7de1b24766c79d7b1c75ac6c51b17,
0x89e06e9f4bb86d8b0f5c04a435768fd5c93e00a91c8924522250c2824178f550f1c503c44f5c983b5265154a24952a003a903768c4e8a003c630d35eb2327106164688fb88da990b9d00400002997828040833c697030c0399501265a09b6021ea3f8faa661edf1888a99629218b8ba96e9505000314adecd537e564cbdd9b1e,
0xbd814aded87b7c6222a658a48354df95932f768c7dd6b1b0006b0509770d6f64b8b7d4276e128c810f32d45a2b265eec18e800356284bb86b628f6111b802f5624a25bc4b2d35eb4851072e4613197ab644a683d3e0d54f59410b04ec2a9aa6fcd1c9bd83420decb6db749a280018a56f6ac997bb463eebd8e0a362e003a91ac,
0x93b099118e5c513ccc3dbe145529d4d4f71f54c6a9bf000358d09a683d7b802106aae416ab509a9001265a09b6021ea3f8faa6354df987b7c41e3a5088ea0006b28e9097b601083820216d8884b6183a6b852b7b21ad8c04996826d8087a8f61edf38faa6354df8001ac630c5402bda2f4e05105bc4b321441cb9184c65b8314,
0x80732ac3dbe0a000627d2bcb91846a9bf0a56f61bd962b265eed9900a362eed18fbc3648ecd8f3af638eb58dbab634000d631862a5ddef84f280f5a281e206c0041cbdd692ee8a2a9427ae4c1da93001d498c31568cd29ad34d0784e9ef049284f0e269db8be7d00014462ad689e13a6900e5ee8052860e4a083827a0d89f84e,
0x92b69c51ec4223b2e8eec3a1db06842c0a09afe802c52290d800a4388890a20c35bd94f8e3c38af54f6ed81da93ea6a79bb962b66911bc969b6a925bd96db6e935bf976b76955c798cb969b5c017ab78965c117eb7c9765d8c86366ce0f82420c01084bdba386848581a83068086b6300400002bda01265a09b6021ea3f8faa6,
0xa5b6902da5a24f698310d637e35630a5c257768c7dd831d76cc800031813e0ddf18062e6234b888c2f6cb4001782ec5b8ba48d7c400c50a4814a96a580ab97031451b1775ac6dda31f000d35a289e35af8448c8d4665e1c68006aae2438be00020dcf383939f14c294480764e9ef03d7b8d30a235b2a8d2ca034726ed1499b43,
0xb170001c18c31513c1b41ebe66026b1bd80007a295f2b5571e631bf9766f65b5bc9692eef7ee5a6db76956dba4db6a924d6b9c14000ca2a94ea6a7b8fa8d00e6c15932f786c91d9b1e75ec71d6b1b146c5c00070630c544f06d07a508523e474c8fc89a47224904885503b5558f45543c69254af5353dc7d46807360d3864cba,
0x97a70288ede259b125125c8c4564cbdda31f00028436a7d9086b5a63e86d291561a4358490560800ea40f0a1be739711c1cb43256c3c339766ab5fd0047b3fee3cc637f2ecdecb6b792d2ddcb127c73772d36dbb4ab6dd26db54936cd221427c8280018a57cbd4d4f71f51a01cd82b265ef0d923b363cebd8e3ad636ead8d0a3,
0xb1f564cbc37b2c75ec71e1b24766c79d6b1b756c680031862a2905086c2eefb0e7c480760e00093a7bc0ed49f5353dc7d468073600018c315688d19a535a69a0d81e3eb7ac4ec2903d3cc50427c523cf140f175353dc7d468073600018c34669ad3c1bbea2fd6f92eb8344f2ec64d8b28eac997bb664000050a7d35a1ada73e9,
0xa135205154a75353dc7d4680000c290d6b4207afb400003324014ca30e0720257ec46396509ce03c7d60ddf534e7d2d30624b84b36f4bd3814401a801071776d6c6cb4b178d1c58345156d0c519ac7bf21441a7c71f04db010f51f45da5a135205154a75353dc7d468073612bd21cb14912cd264b74a931d3637b2db6dd26bb4,
0xa7d2889e4a12752825d44117110162110c84440e00bd5bc4b32e46275353dc7d468073605e5ab27370a1c5ddb471612cd2637b2db6dd2697b65be1d95a7f65cac997bb463eebd8e000630284bb1ad0d6d31f7beb06efa80031862ad11a334a6b40f1a7b4d7dc0000199200a65187039012bf6231cb284e7209b6021ea3e8bb4b,
0xa472249f5f4d543c66ac6134f7dc0d9f593a7bd2e062b4c7de50df383d7da1a801071776d6c6cb4b178d1c58345156d0c51aaf5c9d4d4f71f51a01cd84af4872c5244b34992dd2a4c74d8decb6db749a5ddf606f659eed8aab265eebd8e3c3648ecd8f3ad636ead8d000630c54520a10d86b5f80062e6b28b7b964ec0293d943,
0xd1c3436f12c90d6c6008004b9184024cb54b6b4015ed1aa6fcc3dbe1ad7e05ddf621352104db010f51e0ed499455289254af5353dc7d46807360ddcb15b3488ac997bbc644ed9903b463eead8d000630c54520a10d8fc9f116f10c5d44148c45f219134844401a8011796ac1bd960000d85d9c0b837121c1f8ba861eebd3d2ec,
0xbc3648ecd8f3af638eb58dbab63428d8b8006302798a8a47e60149e8362821609f84e276132231c98b27ba289e40700041b9c7286f9da106807abfda688590a8963d2036aaf80bc38d0e0fc5c4185b88996608d07045f9909bcb7c976948f2976321060086366cd05aac83e0908300421606884bdb4223a9078e97005ea0c1a0,
0x947976326aa1e321ad8da7bee06cfac9d3de012659a63e86b6551a594068e4dda29336221bd87867358f7e428834f8e3ca1be72ecd541ebe60e280ecba3bb0e876c1a108fa822c0a098f67fc363f271e631bf9766f65b5bc9696ee58ae5a6db76956dba4db6a926d9a4414000fa9a9e826d8087a8fe3ea34039b0564cbddb320,
0xb4916ed085134677b6c9c81ac6f76d1c54cd4e9309354c14cd2f9314b94b52d92b4b54a52b9230a47e704db010f51f45da5a13521c7d468073601bd962b265ef2193bbf646ef1913bb642ed18fbb363cec18ebab6340018c09e62afd000003366014cbb1a11107c1241402121914906008e08bf10b60e425835be4ba91c8958b,
0xaf08366ae0e1b120ed7506b34416ccc043780066480299461c199890726201b98b07d8f47f63f20d8f88164121a0d400836a159001e838b522ecd39be9727025edc498672a645c518870c609bf1756f45b2dc970b7a5e6e2984ba263ee3187b84606dd174b6c5adbb161560bf1bc1686c2379ab0d56aa349a90cd69a315a50bb,
0x986b8a611aa8d2982999c3182b84605a90cd97c989c097bb7a5e5a68c5972969bf175b745d1a50bb96c959bd16cb6c5ada33bd6f05a2da38a68428a5724672a646e898f560bf1b08de99a9d1bb161b64e40d637b564cbde4327756c69d9b1e768c7dddb21778c89dfb23760c75db320000c618a0a5012fd40210b03c43411909,
0xccd4e9309354c14cd2f9314b94b52d92b4b54a52b9234136c043d47d1769684d4871f51a01cd82b265ef2193bbf646ef1913bb642ed18fbb363cec18ebab6340018c31414afd9ba90d04641da1c1c36243d47f1f51a01cd83832ff6fcbeb4f1952ed2f0716a45d9a737d2e56e4b834916f2d52938a311718c3b561ab30935389,
0xc19347074d710f51fc7d468073600018c314218015fb9fd8f61983534f61e65002378012fd438b522ecd39be9727025edc498672a645c518870c609bf1756f45b2dc970b7a5e6e2984ba263ee3187b84606dd174b6c5adbb161560bf1bc1686c2379ab0d56aa349a90cd69a315a50bb6922dda10a268cef6d9390358deeda38a,
0xc851072043cb157e81bd963c364828d8bbaf638eb58dbab6340018c09e2ee1c0d6bfb7864ec1dc5f3e9124e7800288d11ad1422780e5fd1716fa85edc251b0a4f25a8b6564cbdd831d0002853ec8035a1b5a43f9440e00bd06a0056f12c86d7d12e4622b265e1bd963b463e00050a7d9081c0d6b4c7f00108481921608883820,
0xbb463e1bd963c364828d8bbb363cebd8e3ad636ead8d000630278bb8707f876aa8ba6690fe51fab60d80089d3d60d6fa523912482440a084f69efaaaa1e38a07881b001072fe89eb93286f9c1ebed698fe1ad8d968e2c1a28ab68628c1da9328aa5124a95ea6a7b8fa8d00e6c257a4396292259a4c98e9b05000314afd93e38f,
0x944b0885ec42236b6551a594068e4dda29336864adbe1717005eacba3bb0e876c1a10b02826bfa00b70946de2590d800a5a8b497230835bd9354df8d6bfb076a4ca2a94492a57a9a9ee3ea34039b06ee58ad9a446f25a6daa496f65b6dba4d6fe5dadda5571e632e5a6d14000c52bf64f8e3e428839021e58abf4564cbdd831d,
0x93b06b118e48380020dce3d4b6b4c3dbe1437ced08341ad1600f57fc7a406d19dd97871a0ed499455289254acb3498ddcb15b3488decb6db749aac997baf638ead8d000ea428438bfe5b09e97a97871a1c1fe7876560018c09e2eeff5d3247224904885503b5550f18360020e5fd23f56c4f5c99437ce4e9dd03d7b8d209e34c,
0x83ba9a742249cf492a54a1be7001d498a3786fc1b18b27d69ad25a23207120f01cc0174c91c865503b913423a4178e4f8029455289254a800ea4c51a49420724e91f13c28100004a4522290de6247797550f2a415711642b45109b13c2524952a003a93786fc1b18b27d69ac81c483c0731211f13d7fe014a083827e0dc9e836,
0xa59972308d537e0d400836b556f65b6dba4d71e632e5a6d6fe5dadda552eeff5bc969b6a92438bfe14000c52bf662afd3a9a9ee3ea34039b04fecb851b170decb15932f75ac6dd9b1e786c91d7b1c768c7dd831d778c89db3202f6cb40031813c6b01e40221891804d503b89155fa4357c9055ec4d0905020013d7fe8fc8193b,
0xd8140f1f03535429b6411838830b71132cc11a0c84ddc250564200210b6828447852236841c1241e366c68644ba4bb6fcbf38344d21c4316e00c5cc3bc804265c440175105211101796ac008000057ee435b180932cc3dbe4136c043d47a7c0149dc9c584428df0b8db84a32d45a27370a9eddb2752829e4a1588442e00bd5bc,
0xa4d71e632e5a6d6fe5dadda552eeff5bc969b6a92438bfe14000c52bf662afd3a9a9ee3ea34039b04fecb8bdb2d564cbdd831d768c7c51b170decb1d6b1b766c79e1b2475ec700031813c6b201805276c189f85748e448a084f27a1362c1ebaa878e281e206c0041cc01286f9c1da9328aa518b8ba96e951a61446904f1a2933,
0xb1c75ac6dd5b1a146c5c0031813d0100293b09850c1f94107c4fc1e93d079144f34483a40f20134526760503b4c2891f03527c0145b8032772705cc3ba792849d4a09751045c44058442920109d884432111037c2e2e00bd5b84a36f12ccb5168c4454cb91849eddb1aa6fc5154a4b14905e5ab27370a1a80106d6aadecb6db7,
0xb4f7d5550f1c503c40d8009ab1840e5fd1437cf2e06293d7260f5f6b4c7ded6c6cb47160d1455b43146abd721ac8061a80106d6aa1c5ff1777fae3cc637f2ecdecb6b792d372d36cc74d96ed2adb749b2cd265b54932c5244af486280018a57ecc55fa03b5265154a75353dc7d46807361eed8a86f658ac997bc3648ecd8f3af,
0x96d564cbc005b66f7038b62b265e001bd5b781a5a55932f0016d1bcc0c2d0ac997800b6ade205962564cbc005b26ef028b0ab265e001bb5b38120293fb2e0009e13a27a4e49d93e40800c5ed968002f05d0bb1702dc5ca03803146c5c0009e148282030020decb0000700d81aa02ba861eebd3d2ec274f593ebe948e448a084f,
0xb8b8386215932f000e2ae3c1b30cac997800b88e260d185564cbc00388b8b064c1ab265e002e13878306095932f000e1ae1c172feac997800b7ce0e0b17e564cbc00382b7f054bdab265e002de3818285e95932f000e02dec132ecac997800b74dfe09175564cbc0037eb77044b92b265e002dc37d8205c55932f000df2dcc0f,
0xdb785292dd7b1c00027edbcb3850929d6b1b0012c052c27492eb58d8001436d61324875ac6c000a196309523bad6360004fdb5963091233ab634002570a5846911d5b1a000286d9c22486ead8d0001432be10991564cbc005d072b080c82b265e001ca5d183e6315932f001729c7c1e316ac99780071d72e0e989564cbc005c6,
0xc364b4ed18f8009722961aa59768c7c000a19716f21a258768c7c005bc13f0cd2bbb463e0025c09f864959d9b1e0012d852c314aaecd8f0001436ee18254766c78000a196f0bd29bb363c0004fdbb96f0b9293b063a0025a8a585a945d831d0002865a5b8858941d831d0016e04fc2b49eec18e80096827e1524d75ec70000a1,
0xa6977ec8c000a1b8f10933bbf6460004fcc3b8f105333bc644002608a5880995de322000286605c487e991de3220017104fc3e4c6ef19100098027e1ea62776c84004be14b0f130bbb64200050dc3876981ddb210002865fc3a4bced9900009762961ca5d76cc80000a1b7d2ea1c25c76cc80005be13f0dd2dbb66400025d09f,
0xf876560013b97589eb33c3b2b0009d4bac4e595e1d958000e09dcb9c4d593e1d958004ea5ce262c7f0ecac000704ea5c625a74790c9c004cd14b12939bc864e002e809f8929c9e43270013304fc484dcf0d9200098c29623a6d786c90000a1b97119363c364800050cc788a9ade1b2400027ee5cc78889a9dfb2300130852c43,
0xb8f14b0b65a42a2f2d5939b854eee1838be06a8344d637e35630a5c4329810f5c4419b890f84f404000c61bc27c8ae85e40b66b0a4e5be40fb710ac0009f2ec1b53cc565c9eed8a80055e6b62aae3f76c54002ad35b151717bb62a001559ad8a6b87ddb15000aa4d6c525c1eed8a80054e6b628acef0ecac000704f25d6282cd,
0xc320d9160a1be70700041da93ea6a7b8fa8d00e6c01bbe313d01000318078de22d41e71c8eee5c44b2c552630d9358df8d58c29710c84f4040d9160003184fad6e2cbbc0d501438be06a8344d637e35630a5c4329810f5c4419b890f84f404000c60364587c52311917589d644a52748109e62b16f0d51f50406c7009edd5977,
0xc2a69c3265d4364e6e1438be06a8344d637e35630a5c4329810f5c4419b890f84f4040d916000318079171fd13d76e5154a34c18850df38380020ed49f5353dc7d468073600ddf1b451572c6125b4818de22d1ac6fc6ac614b886427a020006300f1ad45b7f44f5dbb5b8b2d1499d814129f22b945528d30621ac6fc6ac614b8,
0xb2d0c311ce60095fb194fe3427da509ce03c8b8d806e9ac6fc6ac610a585b332244b88652d21509e8085154a75353dc7d468073600018c45d8969d2041707549dca897512d65d1dc934749e62b38f83c9edd597771f72e2227d8b33186cb5a8b64edb3b451572c6125b4818de22d03b527d4d4f71f51a01cd80a585ad205b4b4,
0x9770de1c505c7d410de6065b58bcd34f34500a2295f2b188ba0013e83d286c4436c603bad209e44c0936110bb14169205b41aa6fcac4bcb808266b46237c81f6f219cb88656e215cb4855d4d52b4d3cd14028b188ba0013e83d286de03697613f17dbf1ab1526b4624b18492e21909e80c28613000148c45a65b58bcd458783a,
0xaff2f0e34384050d6885c0413b790cc4f40614318436c60b12511a69e600ea398803f8a01478faa12840149d85b2820f89f83d27a0f22f1f789074852be528aa53a9aa56311740027d688d681ec62146d09f69ac6fc6ac54cb184b2be108a57ca0001eb1100c28630b5571f079bfc126f703ae5c46b770c2dbc291410184fc5f,
0x9950d689cd537e61edf2c59475625f4d68c948e415a79e7a9a7391fab68c81822985206c0049d00507273ca083e27e0f49e83c076a4ca2a94492a54a1be7ea6a965a42a9750da664486f903edc42b70104ede433705056df437711066e243e72907ee84496311740027d6880f04fb118931904dc994825e1c680072ad8438c63,
0x8004fad681e09f6221b4bc03727f1948aa42013570f6245222d50a6d543c76411934c6d1235f11770de5d44396f10d2010bc7d4112191486c80a5e5ab0718c76149e3493b5545d324174a845aa0046be82d5600932cd80fd379818418024136c15a1ac5b58484258310b60e4358410f51ecb06e31a190c505a4b0153c7d53007,
0x9766d0de60648042f6d62f2b12e16149e1ad16cd34f13497711442783b527d4d528a585b2d21537c81f6e215b808276f2198004fad681e09f6221b41b9418ccf88bb86f2de1aa3ea086f3032dac242ea1e2580a99188ca40217354dfac894db0a4f0d68b66aa7ada4bb18b215c1da93ea6a965a42a6f903edc42b711066e243e,
0xa4323891c82a3f2064f1fd5633eb534e81455289254a9437ce003a93446b40f1888398d0f88bb86f2de1aa3ea082ea20a462326f303242223b22536dac5eb12511aa9eb69a78a2c8568a21349e0052831989fc6528aa50a1be7ea6a9452c2d9690a9c0413b790cdc4419b890f80027d6b40f04fb112741b4bc0378ce1be3ea08,
0xdbc866e0a0adbe86ee220cdc487c0013eb446b427d88c6c0e11f10597871a001a23780e31ac42c8544a5e1c687080ad322f06b40d6d2060a585b2d2153808276f219800b0027d8886c6f31a9053784171f4380706ac5e233d812644ec1dc498c80d8008398d00ed49f5354a0f6310004fad11ad09f6221b634809482ae12291d,
0xc5d000c418a8026251b80210902a41c08417339054cb90b6c4011af90d6c6024cb4136c043d47f1f51a01cccb188ba00188315624c3a3680527af50a0bb827eec4d636e6904f18a3c1b08850bb3800d5014bcb560e31adbcc6a0db1a41b0010731a09d83b8931901da9328aa52c0932286f9c1ec62ea6a95be40fb710adc0413,
0x94490c89ac5227628f06c2214b10884bb3800d5014bcb56076a4ca2a94286f9c1ec62ea6a95be40fb710adc0413b790cdc1415b7d0ddc4419b890f887a8fe3ea34039996231b18c45d0009f5a235a13e1b03846f0084340b90b02c4240cc1633d064d38086be41dae805328c3a36c136c043d47d1769684d4871f51a01cccb18,
0xb67282ee09fbb16a8345a70c96902d9a60c43591c188c6c711066e243e9810f65d4369710ca5a42a076a4ca2a94286f9c1ec62ea6a940027d688d684fc716e0c505a1aa6fcc3dbe0a585ac622e80096ac40d64708516da074b2160de9bf9ac706c4a3758226ed19c993c00a00da993b6ce505dc13f762c684434e28ed209e34c,
0x93a00b540ed1417705154a24952a50df393d7a81c5ff3778156ce113798196d61337b81d6de14b7f8256ee1838f83d72e230a080c4fc2bc583d69048a24322b570f60360020e5e78a584f2c45509f8e20ed49f5354a0f6313188ba0013eb446b4c40d6b556931ca075b7850de9084b21616089bb467261b23793c00a1c5f013b,
0x9996311740027d688d69881ad8e91b58a0796261cd878672ecd563fa0f8f67fe403f90d901435a146f903edc42cb0a4f25a8b60e2ffba9aa56ef02ad9c226f3032dac266f703adbc296ff04addc3071f07ae5c460009f5881ad142d2239c6d6261cd878672ecd563fa0f8f67fc3640562843035be948c025a7b6747ead92290b,
0xb130e6c3c33c8c4645d9aac7f41f1ecff86c80ae220c86b7d3574f6dc487ed3db3c580ab644a6cc11a24e802b558e4505dc13f762d2239b8f83cdfe0937b81cde6063778141c5ff5cb88d6ee185b78536d6135b38444f5ea0360022820303979e29613cb11540ed4994552850df383d8c5d4d5289f8e304db010f51fc7d46807,
0xb7b81cde60637c81e1c5ff5cb88d6ee184b785f6de14db584c0d800db88592e061b1516a024cb0a080c0e5e7cb58e06a9bf30f6f8295bd9ad8e904db010f51fc7d468073320ed4994552850df383d8c5d4d5289f8e2c622e8004fad11ad3108ea0620c9a320c01002000212c1885b07006e7486b6348e45d8ac6d0126599008f,
0xa7d688d6a3c06f2ecd563ea08000c44383786f4df9c706d8ef096580a9141018d537e14adec0009e6226b23b005276d9ca0bb869c51da413cb148a6c221727e15c9e85690e222408798b0f5cbb3550d901435bc1705056df4387110665d8c8b88da98d9b3642e740100000a65e0f824828040833c62f2d59c7c1e6ff0498b8ba,
0x8004fad10d609f0e08343647a6fc6b46c9ab15331e22cb184a001adb111431e607b7d4296e2165852792d45b3497725042993b0a5148f3b4e7d21aa0286d8eee3e0f37f824d2c5e37b81cde6060717fd72e235bb8612de17db78536d6130a080c2961393d7a92c4551ac8ec0d8008398d0c423a89f8e20f63103b527d4d52800,
0x9446904f2c1b7f91c2501bb6eb208c2c5227b10886c22142ece0035405076a4ca2a94492a57a9aa56f903edc42b70104ede433705056df437711066e243e6f703adbc289642b98919da34399c5c1cb8f106610d4644706950f500800001b536282d25a42a6343225d43601265a09b6021ea3f8faa600e65587b7c354df98c45d,
0x9f206e7662d05a89a1200003a6acd241e1418f8e9923905aa0772a69d00700041b9d947eae626847482f1c9f005076a4ca2a94492a54a1be7001d49a23116920f09d13c2811ed5d93e00a908049410b48fc81a472369148ca4123116cf954d3a157cf983800250df393d726d5ca803d6b64edb3b4726f64d1a35429ad38a3b4c,
0xf5354ad6a3c37c81f6e215b888337121f00400000da9b141692d21531a1912ea1b00932d04db010f51fc7d5300732ac3dbe1796ac1c635b798196d6124b01526a9bf09e8ecc622e8004fad11889ac41b1f8008373d60e4ea4590ad1282113c8f65063e13b0771263203b527d4d528004fad118889f68cd59aab490791f400839,
0x9aa6fcc3dbe0a56f7658aa35a8f0c622e8004fad11889ac8fef0c9d84527a0f0a1c6089a7762f9f88907481e47d6904f2c22176a853640877b208c8b940791af89ab95068e4dcba8932e21c4bb86f2de1aac9a36b0684247a358fe83e3ea080d91e9c5c1c6f703ae3c41b6f0a2610d49642b9911c1624676950f5a34398a2a94,
0x8373b29155fa4357c9055ea3f5791342403b5269254a800ea4d1188b49078506400989268e4bb3800d501436a3b71f07ae5c4498c35d931c2a5c3dd0700841b1f905aac422d5083004212d8485b6221ad8c020000e31ac04996006d4dbcc0c826d818d0c86282d2dac24426a4087a8f9750da5a42a9602a78faa600e6544f476,
0xc6464e2601eb5b9268e58a3c12ece00354056f31a8bcb560da8ec38be0276d9dc7c1e711065aa0d1705055a70c9698311be40f6902dae5c44b890fa6043db7d0de5d4369710cadc42b9690a84f40614b09e630d99622a8d647f1431e41da9328aa5124a95ea6a96c0932b2c551ad4780009f5a2311902742a610507000523009,
0xb188ba0013eb4462a6b6423a648e426a81dca9e7541c00106e7651fab989a11d20bc727c0141da9328aa5124a95286f9c007526924e81e31368c4f0a048381cde9c0db76f2d205b4b4854c622e8004fac54d68a013ec4da3c8201291488a4723d550f2d623ec90de60387a89055c23f56f17c2e4590ad1442693c8f650640449,
0xabf486af920abd47eaf22684828120c9eb9368f2098946e006d4d8d08890c898bb3800d50141eb5b0da8ec38be0276d9dc7c1e711065aa0d1705055a70c9698311a40b6b97112e243e9810f6df4379750da5c4329690a84f40614311452c2798c366588aa076a4ca2a94492a57a9aa5b2c551ad47821ea3f8fa8d00e66588c81,
0xb2173a0080000532e1aa02c1f0490500806d476419e337c81e5e5ab38f83cc5c5d5b88581c5ff5cb88d2de178a080c27e154b8186024cb4b58e06a9bf30f6f8295bdc136c043d47f1f51a01cccb188ba003a9597620c50d64866e06a9bf30f6f8295bd9ad908c4640b188ba0013eb4462b214ead4e2120e000a460120dceca45,
0xb88832d5068b8282adf207db58497121f4c087b6fa1bdb8856002c0b1435b2c44fc887821aa029796ac1b51d8717c0e3e0f388832d5068b8282adf207dcb8897121f4c087b6fa1bdb885627a030a188a29613cc61b32c4551ac90cc5642b11903658aa35a8f1d4d528004fad1243c15706f06df4387110665d8c8b88da98d9b3,
0xb81828dea06dd131f718c3dc5309708c0dba2e96e4b85bd2f36d8b5b76812de205b611bcd586ab551a4d4866b4a176d245bb42144ac17e5b2720d19dedb4715336254c2887306204be8792da18cb585b2ba11b4d7c22920309f91028612cb015760099b4490ec622e8004fac51881ad912f04354052f2d5836a090e2f81bcc0c,
0xa132eef663ea078280403540520cf1836a096f903cbcb5662e2e9bcc0cb710b038bfe96f0bedac261410184fc2a97030c0499696b1c0d537e61edf052b7b35b227a9aa5b004cda2487826d8087a8fe3ea34039a56311740027d628c42454050d681436a228fa1ba420840e2d48bb34e72b081c541b713069c34176fd045bec10,
0x8b7684289582fcb64e41a33bdb68e2a66c4a98510e60c4097d0f25dc3996d0c65ac2d95d08da6be11490184fc88143096580ab35922d8848aa2ed2e09b60426a4087a8fe3ea34039a5b004cda24876311740027d629232154b516827a3b1aa6fc0018a31135922e0cdc46d4e2517b2173b235f10020005d43c16f0d4014cbc80,
0x9ad13d2340210d03642c0d1095e041da1c1834c8359a20b666021bb805328c483930e0cd1f906c7a3fa1aa0286d445210420716a45d9a7395840e2a0db89834e1a0bb8382cdfa08b7d820e060a37a81b744c7dc630f714c25c23036fcbedba2e96e4b85bd2f36d8b5b76812de205b611bcd586ab551a4d4866b4f194d285db49,
0xc1b713069c34176fd045bec1071d075c0c146f5036e898fb8c61ee2984b84606dd174b725c2e518ab7a5e6db16b6ed025bc40b6c2379ad0d86ac355aa8d26a4335a50bb6922dda10a2560bf2d939068cef6da38a99b12a6344798510e60c4097d0f25b43196b0b65742369af845240662923050c259602ada24876311740027d,
0x90b0444240cc14335074d941934e021af9076ba014ca4136c0c622e80062a01887310a2c00987c8e0084341810b0444257842b387074d920d66882d998086be41dae803324014ca3120e4c38333100dcc984bc7e41b1e8fec7c40b2491c06a80b45da5c136c01b51121352043d4780751d210420716a5c7d5197669ce561038a,
0x90800882c72107021464cc41532e42db10046be435b180932cc3e470036a745da5c136c0c8047b1a110c4437a1352043d4780751d23117c8644d1f503f1f5461aa029767e21b5048717c0de606388832d5068b8282ae0209db58497121f4c087b6fa1bdbc86627a46cb015760099b4490ec52463188ba0013e9ad91e01086813,
0xdb584974224ccc8912c05489e8ecc41b81aa6fcc3dbe0a56f66b647b1491960099b4490e9254a9455280ed49f5354ac622e8004fb2450386a80b1f0378716de1b504b798196d61209e8ed2c054b106e0c3dbe314918295bd9aa6fc6b647d80266d1243b188ba0013e977920021078f34223ba941bea406bd06aae84a0ae0e821,
0xa01afe4a4d64974fb2463dc960001b53d93b61d261db0a56f60013d9ac92ee1cbbc932f32500047b92ce1438c920009ce4ab560e324800179928e3d3ec910005de49b8e4fb244000719240149d8602820f89f83d27a0f2329fa8907341b001286f9c1c9fb07abfdb0c632f0e34383802ef24036a09ad0d61bcc0c72907d960dc,
0x9aa6fc6b64d5b4818df10ab784112003a96e80e5c4359750da5cc361799285de498006231f436c9b6ced1455b4e192d205b4b18492ea1b4b485427a030a59324e9d483b527d4d542a92c8aacb2aad2cc2861327d922000b7b7db6a6b64d0b835cd325ac2db7104153c5155f1540037d550aa9561ad14b265c80a47516ce04b77,
0xc9e750c3dcba7a8109e4a913a00b65d1c94161e9de26a758992484a94552850dcdf53550ddcfea7d9229ce4a9799281c64947b92c000d686b1484f1c713e2e7276030a172c295c87535516ce049ac8ecddcfe89f7001aa0286d9365ba039750da5cc361710d69f648c7b92c5de498719245e64a0006231f64e4249602a44f476,
0xc480776f60993a00ae051014161d2144017080e5ce4ea4322a9048a13f0af570f64583d6d5068cc087f7160cb8945f235f116f0d49254a93d7a80d80083979e0ed4983d73850dcd945529d4d543451572c612b8f83d72e230a080c295c55b5816de50286a80b1f64e09f7005e64a27d9225de49871924c622e8006226b436174,
0xbb86902d89dba89690b187b97b7303d3d4086fa84d3cc504ef13d3ac4e9021e0ba49e6962f09ebd46b71e65bc2f072f3c1eb9c14101852b8ab6b02dbb9fd6f28144fb800d50163ec9c076a4ca2a94286e6fa9aa84fb24539c950e32498c45d8f7258bbc93000c44d686c93e44522009aa878d23905698312a69ce9710d11fab6,
0x92e4ea4b6c020a6f128939c954fb2440047c0db2313d4a329564119274810e220ca798ac9ddc35c487c27a030a1942295c55b58169ce4aa7d9225de4987192400036c8c4f4de25135571f079bfc126f703ae5c46b770c2dbc292ef24c38c920001b5bc0a19430213cc504ef13d3ac4e4e72553ec910e32480027a2eb281dc941,
0x9ad94a0252291148645523905aa8796ae1efa9a7401c3d4482ae11fab78b215a2884d2791eca0c8068a2adaa0d16902da58c249810f65a42a13d0189dc9814309987baf6991781eb9cb6903052c996f0825be216b004c6c213b55314955c5355b150a2a94492a54a1b9bea6aa03649f4fb244003156226b53dca48109e497a77,
0x807332c465327d922c622e80062a2918706d8f92a5f148c9465d65016f0d45de4997992800036c7c4f52a1b81aa6fcc3dbe0a56f6c46533188ba0018a9ac94ef8a464a32eb280363804f725c4f47635b294b786a8fb270bbc932f325038c92000c5588ca67c5232519759409ee5206c93e5bc3547d9385de499799280018ab11,
0xc2e98710659c2813d01add412b8d072db40e143285bf21d7148d9bd2106f282ac313fb2453ec1136276ea2c09304f52a01da9307ae70a1b9b35929ca2a94ea6a798946d6447021302e62c6a68f0eb41c021088eea406be0e8214163928c99841aab88400420e0420a997216d8886b63426a400235f01265a09b6021ea3f8fa8d,
0xc296ff04addc3071f07ae5c462ef24d3ec912f32518c45d000c54d50082121ac508372e92b2039750da5cc361710d65de49979928000b747d956855bec9a9001d6da40c2dd01dbc2082ea1b4b986c2e21ae3e4a935929cbbc932f325000315148c3836caa7725063e13d726d306234816cd2c5e3571acd1c584b88652d2154b7,
0x90f51e0ed4983d73850dcd9ac94e5154a75353dc7d46807332c46533188ba5de498719249f64880062a291874ad1a2d54f64c087f5748b5c58329197638945e9edd1c8d7c450dcdaaf8aac84df5291e6838042111dd480d7c1d04282c7251933083557213521094158046be5bdcb75353dc7d46807332c46531ac94edee075b7,
0x80932cc3e571ac94e9254a83b52704db075353c43d47f1f51a01cccb1194c0018acaf91c00cc94136c043d47d1769684d4871f51a01cccb1194c0018ab0f95c53ec9a344f5282470932e92b1c5c1c06c006e3c42072f3c5040613ee00354050db2a9911c084c0b88400420e0420a997216d880235f21ad8c04996356dc209b60,
0x8a5976e6d3ec91ea72d000143974a57a9cb40009265ca94ea72d000145970a4fa9cb40000ee5bb4b4272cc0051796cd8087cb200104e5aa9ee3f2c400753968a438fcb100084e59a8fe3f2c40010f964a3403cb0001c7e589a562b2bc000079600041c9fb06e71db08de68428ab435807af9666c4a95d08d963511492b6a5b5a,
0xc0c2dd2adbc2080001b4d6b7d8fb2f1a7395840e2a0db89834e1a0bb81828dfa08b7a81adf64cdd131f718c3dc5309708c0dbd2f36e8ba5b62d6dda04b78816ab4b32ab2caaa4b23611bcd586ab551a4d4866b4d18ad285db42144ac17e5b2720d19de9ac6f76d1c54cd89530a21cc18812fa1e4b986b2da18cae8465de49800,
0x83b96ec622e90f96504e5a80061cc400297497cde5a3393b6d0389e0056f483ca0b0e27ec323f0712e101cb987790085c9dba8b0a4e93d4a82de1aa3ecbc07ae71a60c46f903da40b63591c0363809710cadc42b9690a84f4060772dca1cba28b2e3a9cb42f32513ec912ef24c52cbb62b2bc38c92000c39881741412f64d5b4,
0x8578b07adaa0d19810fee2c197128bc1b00127af5246be2072f3cb7b9607ae704fb800d5014d637e0db285c7c1e717070d58ba6f3032e5c46b8f10a5bc2fb6b098504bd62c6a20d01e644706950f6420d04850042120648381883268c86b630126598acaf4e72553ec91e3f2c4a1cba28b2e3a9cb42f325038c922ef24c52cbb,
0xb87830de6065c38776d6130a080c27dd9d8e2909ea5048a1145d25f31e37149878a106824280210903241c0c419346435b180932c1c6490a59769f648f1f96243e5931595f04e5a80061cc4002cbf8596e607cb516cdf50a3493b56149c5512189da0424660e9eca7a7929c4e802d93468505872758972384917080e5ce4e93f,
0x977927c7e589439745e64a03b96e9f648f539682965d9459700019006b1420e13d1ad982ee4a0bb06902da5a42cb7303da98ce6962f09ebd407ae71bea14276ea0d6497b0a4e835405072f3e5bc2f97f0e85040613ee03a9cb40772dca1cba14b2eca2cb84fb2458acaf0e3248bbc936311740030e0d89ee604050d68b036ca1,
0xc196f903edf438b88daadc42c9763225c0c396b1c0d537e35b3053dcc0072f3c5040613ee0035405642e758d9b383e090833c500400002cbf012658bcc9462b2bd8c45d14b2ecbbc930e324803cb08272d78fcb1000c398806c984459232ecab87b0d58d06a83466043fb8b065c4a2f91af881b0012dee581eb9c55f154baca0,
0x931b0a4e93d4a82de1a81eb9c0d927e3ec9c35922d884c44932e7a9cb42f32513ec912ef24d8acaf14b2eca1cba28b2e00030e98aeccba4bd13d01850ca16f282a3ecab2deea49dba835925ec09304f530c364c2ea72d13ec9114b2ec0030e621312065b584cde1040a097b1f2541759401b26100061cc413d4c3782e0a0ab88,
0x8a5976c3a628004f7324c941396ac3a62800007320ca41396b45e5b30e98a00002cc76f8c3a6280035931804a4522290c8aa47615550f2d5c3de5c2038387a89055c23f56f1642b45109a5cc3b93c8f72010b941900d1455b541a2df207b4816d2c6441757673021edb88572d21509e80cd322f0a184d6d2063784124edd4580,
0x86c9a91f6698009ab27cd64c66213480006c9a9271884d20011f66999a01132a0acd1000c4269011211340004159a201087cb221b33883ccf217334001089a00820eccc00041e6781b83132c0010d99c06a0c4cb00042e669b2631174044ca001076661a662b2bc044ca0010626580000f2c002cc700732000008994ebd3ec91,
13590846665]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem sub_lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (60136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    5 ≤ t :=
  size_of_unsat2 4 4 fn rows (by decide) unsat

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

inductive WVal where
  | const (b : Bool)
  | wire (idx : ℕ)

def evalWVal (w : List Bool) : WVal → Bool
  | .const b => b
  | .wire idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .wire idx :: rest => idx :: extractWires rest
  | .const _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .const c :: rest => (c == b) || hasConst b rest
  | .wire _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.const false))
  match g.op with
  | .not =>
    match vs.headD (.const false) with
    | .const b => (gs', m ++ [.const (!b)])
    | .wire idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.wire (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.const false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.const true])
      | [idx] => (gs', m ++ [.wire idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.wire (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.const true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.const false])
      | [idx] => (gs', m ++ [.wire idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.wire (n + gs'.length)])
  | _ => (gs', m ++ [.const false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .const c else if k < i then .wire k else .wire (k - 1)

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
    .wire a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | const _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | wire idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .const b ∈ vs) :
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
    | const b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | wire idx =>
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
    | const b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | wire idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | const b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | wire idx =>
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
    | const b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | wire idx =>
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
    (h : match v with | .const _ => True | .wire idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | const c => rfl
  | wire idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .const _ => True | .wire idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.const false)))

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
  | const _ => trivial
  | wire idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.const false) ∈ m ∨ m.getD k (.const false) = .const false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.const false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.const false)).map (evalWVal w') := by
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
  set vs := g.inputs.map (fun u => m.getD u (.const false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .const _ => True | .wire idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .const _ => True | .wire idx => idx < n + gs'.length) →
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
        (gs' ++ [gnew]) (m ++ [.wire (n + gs'.length)]) := by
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
        have hvk : match m.getD k (.const false) with | .const _ => True | .wire idx => idx < w'.length := by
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
    · simpa [hop] using hsame (.const false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.const true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .wire a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.wire a) ha
          simpa [hop] using hsame (.wire a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.const true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.const false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .wire a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.wire a) ha
          simpa [hop] using hsame (.wire a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.const false) with
    | const b =>
      simpa [hop] using hsame (.const (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | wire idx =>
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
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.const false) = .const b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .const b ∈ g.inputs.map (fun v => m.getD v (.const false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.const false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.const false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.const false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .const b ∈ g.inputs.map (fun v => m.getD v (.const false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.const false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.const false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.const false)) with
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
    (hu : u < m.length) (hm : m.getD u (.const false) = .const b)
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
      have hm' : (stepGate n (gs', m) g).2.getD u (.const false) = .const b := by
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
  cases hout : res.2.getD C.output (.const false) with
  | const b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | wire out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.const false) = .const c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.const false) = .const c →
            (l.foldl (stepGate n) a).2.getD i.val (.const false) = .const c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.const false) = .const c :=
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
    have hmi : (initMap n i.val c).getD i.val (.const false) = .const c := by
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

def f0 (x : Fin 6 → Bool) : Bool := (16909583563071482024 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 5 → Bool) : Bool := (3941132520 : ℕ).testBit (tableIndex x)

theorem f1_eq : (fun x : Fin 5 → Bool => f0 (insertBit ⟨3, by omega⟩ true x)) = f1 := by
  funext x
  revert x
  decide +kernel

theorem f2_eq : (fun x : Fin 4 → Bool => f1 (insertBit ⟨3, by omega⟩ true x)) = fn := by
  funext x
  revert x
  decide +kernel

theorem lower1 : ∀ t : ℕ, HasCircuitSize 5 f1 t → 6 ≤ t := by
  have h := size_ge_add_one_of_restrict f1 ⟨3, by omega⟩ true
    ⟨(fun k : Fin 4 => (9 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f2_eq]; exact sub_lower)
  exact h

theorem lower : ∀ t : ℕ, HasCircuitSize 6 f0 t → 7 ≤ t := by
  have h := size_ge_add_one_of_restrict f0 ⟨3, by omega⟩ true
    ⟨(fun k : Fin 5 => (6 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (3 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f1_eq]; exact lower1)
  exact h

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [4, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [2, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [2, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [8, 11]] 12

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 f0 7 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end Seed

theorem Seed :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909583563071482024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909583563071482024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨Seed.upper, Seed.lower⟩
end Donor1

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target (x : Fin 7 → Bool) : Bool := (((4294967295 * 2^48 + 275954882641664) * 2^48 + 0) : ℕ).testBit (tableIndex x)
def order (i : Fin 7) : Fin 7 := ([6, 0, 1, 2, 3, 4, 5] : List (Fin 7)).getD i.val 0
def renamed (x : Fin 7 → Bool) := target (x ∘ order)
def row (n a : ℕ) (i : Fin n) := a.testBit i.val
def witness : Circuit := ⟨[⟨.or, [0,2]⟩, ⟨.and, [4,7]⟩, ⟨.and, [1,2]⟩, ⟨.or, [5,9]⟩, ⟨.or, [8,10]⟩, ⟨.and, [6,11]⟩, ⟨.and, [4,3]⟩, ⟨.and, [5,13]⟩, ⟨.or, [12,14]⟩],15⟩
theorem upper : HasCircuitSize 7 target 9 := by
  exact ⟨witness,by simp [witness,FanInTwo],by decide,by decide +kernel⟩

def index0 (i : Fin 6) : Fin 6 := ([5, 4, 3, 2, 1, 0] : List (Fin 6)).getD i.val 0
theorem floor0 (s : ℕ) (build : HasCircuitSize 6 (fun x => renamed (Fin.snoc x false)) s) : 7 ≤ s := by
  have moved:=Lift.relabel_size index0 (fun x => renamed (Fin.snoc x false)) s build
  have agrees : ∀ x : Fin 6 → Bool, renamed (Fin.snoc (x ∘ index0) false) = (16909548241260431496 : ℕ).testBit (tableIndex x) := by decide +kernel
  rw [show (fun x => renamed (Fin.snoc (x ∘ index0) false)) = (fun x => (16909548241260431496 : ℕ).testBit (tableIndex x)) from funext agrees] at moved
  exact Donor0.Seed.2 s moved

def index1 (i : Fin 6) : Fin 6 := ([4, 5, 3, 1, 2, 0] : List (Fin 6)).getD i.val 0
theorem floor1 (s : ℕ) (build : HasCircuitSize 6 (fun x => renamed (Fin.snoc x true)) s) : 7 ≤ s := by
  have moved:=Lift.relabel_size index1 (fun x => renamed (Fin.snoc x true)) s build
  have agrees : ∀ x : Fin 6 → Bool, renamed (Fin.snoc (x ∘ index1) true) = (16909583563071482024 : ℕ).testBit (tableIndex x) := by decide +kernel
  rw [show (fun x => renamed (Fin.snoc (x ∘ index1) true)) = (fun x => (16909583563071482024 : ℕ).testBit (tableIndex x)) from funext agrees] at moved
  exact Donor1.Seed.2 s moved

theorem lower (s : ℕ) (build : HasCircuitSize 7 target s) : 9 ≤ s := by
  have permuted:=Lift.relabel_size order target s build
  have changes : ∀ b : Bool, ∃ y z : Fin 6 → Bool, renamed (Fin.snoc y b) ≠ renamed (Fin.snoc z b) := by
    intro b;cases b with
    | false => exact ⟨row 6 0,row 6 28,by decide +kernel⟩
    | true => exact ⟨row 6 0,row 6 28,by decide +kernel⟩
  obtain ⟨b,t,smaller,sub⟩:=Lift.gate_elim_two 6 renamed s ⟨row 7 40,by decide +kernel⟩ changes permuted
  cases b with
  | false => have floor:=floor0 t sub;omega
  | true => have floor:=floor1 t sub;omega

end PEqualNP.Outside.V_meta_98647__k9

open PEqualNP.Outside.V_meta_98647__k9 in
theorem PEqualNP.Outside.V_meta_98647__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919384695113864453916882632704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919384695113864453916882632704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) := by
  exact ⟨upper,lower⟩
