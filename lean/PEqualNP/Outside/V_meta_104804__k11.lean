import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104804__k11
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
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)

private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _

private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]

theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩

theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩

theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)

theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))

theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]

theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]

theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩

theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r

theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _

theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl

theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl

theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]

theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)

theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]

theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl

theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]

theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h

def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S

def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv

theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega

theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))

theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w

def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2

def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws

theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]

theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]

theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp

def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p

def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))

theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h

theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))

theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h

def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,if_neg h0,if_neg h1,if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_zero : W 0 = zero := rfl
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this

def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R

def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))

abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2

theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl

theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega

def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))

theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL

def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d

abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,if_pos c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [←rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]
    exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
    exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [←Nat.eq_of_beq_eq_true h]
    exact hP x hx
  · have e := hP x hx
    rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := avail_inv hu e
    rwa [inv_inv'] at e'
theorem rf_nb (f : Row → Row) (o a b : Nat) : RF f (nb o a b) = comb o (RF f a) (RF f b) := by
  unfold RF
  rw [W_nb,obs_bin,restrict_comb]
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩

abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  rest.all (av u c.1 c.2.2.2) && keepB u c.1 c.2.2.2 ka a && keepB u c.1 c.2.2.2 kb b &&
  (bif av u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b))))
  else av u c.1 c.2.2.2 a && av u c.1 c.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b)))))
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)

def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,if_pos rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]

def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p

theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
    cases hz : av u c.1 c.2.2.2 (nb o a b)
    · rw [hz,cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at h4
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP h4.1.1) (av_ok dom hP h4.1.2)
      refine ⟨_,next,n1,n2,n3,?_⟩
      have := h4.2
      exact this
    · rw [hz,cond_true,Nat.blt_eq] at h4
      exact ⟨_,bank,hr,hP,av_ok dom hP hz,h4⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  omega

theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,cond_true,beq_iff_eq] using hx

def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [if_pos h] at e2 ⊢
        exact e2
      · rw [if_neg h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3

def hiM : Nat → Nat
  | 0 => 0x22222222222222222222222222222222
  | 1 => 0x0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 2 => 0x00f000f000f000f000f000f000f000f0
  | 3 => 0x0000ff000000ff000000ff000000ff00
  | _ => 0x00000000ffff000000000000ffff0000
def loM : Nat → Nat
  | 0 => 0x44444444444444444444444444444444
  | 1 => 0x30303030303030303030303030303030
  | 2 => 0x0f000f000f000f000f000f000f000f00
  | 3 => 0x00ff000000ff000000ff000000ff0000
  | _ => 0x0000ffff000000000000ffff00000000
def keM : Nat → Nat
  | 0 => 0x99999999999999999999999999999999
  | 1 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
  | 2 => 0xf00ff00ff00ff00ff00ff00ff00ff00f
  | 3 => 0xff0000ffff0000ffff0000ffff0000ff
  | _ => 0xffff00000000ffffffff00000000ffff
def shM : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.shiftLeft (Nat.land v (hiM i)) (shM i))) (Nat.shiftRight (Nat.land v (loM i)) (shM i))
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 128 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 128 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts
  decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext
  intro r
  rw [bit_W,bit_rename,bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : (Nat.shiftLeft (Nat.land v (hiM i)) (shM i)).testBit r.val = (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      exact Nat.testBit_shiftLeft ..
    have s2 : (Nat.shiftRight (Nat.land v (loM i)) (shM i)).testBit r.val = (Nat.land v (loM i)).testBit (shM i + r.val) := by
      exact Nat.testBit_shiftRight ..
    unfold swapN
    rw [tb_lor,tb_lor,s1,s2,tb_land,tb_land,tb_land]
  rw [e]
  rcases (swap_facts ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val = r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
  · change (sig i r).val = r.val - shM i at h3
    rw [h3]
    simp only [] at h1 h2 h4 h5
    rw [h1,h4,h5,decide_eq_true h2]
    simp
  · change (sig i r).val = shM i + r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
def symOK (T : Nat) (l : List Nat) : Bool := l.all fun i => Nat.blt i 5 && Nat.beq (swapN i T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  induction l generalizing s with
  | nil =>
    simpa [show (permN [] : Nat → Nat) = id from rfl] using h
  | cons i l ih =>
    simp only [symOK,List.all_cons,Bool.and_eq_true,Nat.blt_eq] at hT
    obtain ⟨⟨hi,hs⟩,hl⟩ := hT
    have h' : Impossible u (W T) k ((s.map (swapN i)).map W).toFinset := by
      apply ih hl
      have : (s.map (swapN i)).map (permN l) = s.map (permN (i::l)) := by
        rw [List.map_map]
        rfl
      rw [this]
      exact h
    intro k' hk run
    have onto : Function.Surjective (sig i) := fun r => ⟨sig i r,(swap_facts ⟨i,hi⟩ r).2⟩
    have r2 := live_rename run (sig i) onto
    rw [←swap_ok i hi T,Nat.eq_of_beq_eq_true hs] at r2
    apply h' k' hk
    have : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
      ext v
      simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,swap_ok i hi]
    rw [this]
    exact r2

abbrev StD := List Nat × List (List Nat)
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))

def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop

def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
abbrev Tabs := List CutV × List (Nat × Nat) × List KwD × List (List Nat)
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.seps (t : Tabs) : List (Nat × Nat) := t.2.1
def Tabs.kws (t : Tabs) : List KwD := t.2.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.2
def sortN (l : List Nat) : List Nat := l.foldr ins []
theorem mem_sortN {v : Nat} {l : List Nat} : v ∈ sortN l ↔ v ∈ l := by
  induction l with
  | nil => simp [sortN]
  | cons x xs ih =>
    change v ∈ ins x (sortN xs) ↔ _
    rw [mem_ins,ih]
    simp
def hintOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 10000 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 20000 then (match t.seps[i-10000]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 30000 then (match t.kws[i-20000]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else (match t.perms[i-30000]? with
    | some l => next.any (beqL (sortN ((kidN rest a b z ka kb).map (permN l))))
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def allZip (f : Nat × Nat × List Nat → List Nat → Bool) : List (Nat × Nat × List Nat) → List (List Nat) → Bool
  | [],_ => true
  | p::ps,[] => f p [] && allZip f ps []
  | p::ps,h::hs => f p h && allZip f ps hs
theorem allZip_ok {f ps hs} (h : allZip f ps hs = true) : ∀ p ∈ ps, ∃ x, f p x = true := by
  induction ps generalizing hs with
  | nil => intro p hp; cases hp
  | cons q ps ih =>
    intro p hp
    cases hs with
    | nil =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
    | cons x hs =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (List Nat)) (st : StD) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  allZip (pairOK u k next t st.1) (pairs st.1) st.2
def levelOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (List Nat)) (D : List StD) : Bool :=
  D.all (stOK u T t k next)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.seps.all (sepOK T) = true ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true
theorem TabsP.c {u R T t} (h : TabsP u R T t) : ∀ c ∈ t.cuts, CutP u R T c := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.all (sepOK T) = true := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.all (kwOK T) = true := h.2.2.1
theorem TabsP.p {u R T t} (h : TabsP u R T t) : t.perms.all (symOK T) = true := h.2.2.2
def LevelN (u : Bool) (T k : Nat) (D : List StD) : Prop :=
  ∀ st ∈ D, Impossible u (W T) k (st.1.map W).toFinset
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1

theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  obtain ⟨x,hx⟩ := allZip_ok hz p hp

  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,if_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [cond_true,cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h1 : Nat.blt i 10000
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 20000
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 30000
          · rw [h3,cond_false] at hi
            cases hg : t.perms[i-30000]? with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some l =>
              rw [hg] at hi
              obtain ⟨s,hs',e⟩ := List.any_eq_true.mp hi
              rw [←kid_fin]
              apply perm_sound l (List.all_eq_true.mp ht.p l (List.mem_of_getElem? hg))
              have : (((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map (permN l)).map W).toFinset = (s.map W).toFinset := by
                rw [←beqL_ok e]
                ext v
                simp only [List.mem_toFinset,List.mem_map,mem_sortN]
              rw [this]
              exact hn s hs'
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-20000]? with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (List.all_eq_true.mp ht.k q (List.mem_of_getElem? hg)) hkw
        · rw [h2,cond_true] at hi
          cases hg : t.seps[i-10000]? with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (List.all_eq_true.mp ht.s q (List.mem_of_getElem? hg)) hi
      · rw [h1,cond_true] at hi
        cases hg : t.cuts[i]? with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some q =>
          rw [hg] at hi
          exact cut_sound (ht.c q (List.mem_of_getElem? hg)) (opk ho4) nk hi
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r

theorem levelStep {u R T E t k D' D} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelN u T k D') (h : levelOK u T t k (D'.map Prod.fst) D = true) : LevelN u T (k+1) D := by
  intro st hst
  refine stStep hB ht ?_ (List.all_eq_true.mp h st hst)
  intro s hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  exact hI q hq
theorem chunks {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {next : List (List Nat)} (c : Nat) (D : List StD) (n : Nat) (hc : 0 < c)
    (hl : Nat.ble D.length (n*c) = true)
    (h : ∀ i, i < n → levelOK u T t k next ((D.drop (i*c)).take c) = true) : levelOK u T t k next D = true := by
  rw [levelOK,List.all_eq_true]
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
  have hl' := Nat.le_of_ble_eq_true hl
  have hi : j / c < n := by
    rw [Nat.div_lt_iff_lt_mul hc]
    omega
  refine List.all_eq_true.mp (h _ hi) _ ?_
  have hm : j / c * c + j % c = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j c
  have hmod := Nat.mod_lt j hc
  refine List.mem_of_getElem? (i := j % c) ?_
  rw [List.getElem?_take_of_lt hmod,List.getElem?_drop,hm]
  exact List.getElem?_eq_getElem hj
theorem lowSearch {u R T E K D} (hB : baseOK T R E = true) (hI : LevelN u T K D)
    (h : (D.map Prod.fst).contains (R.map xN) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨q,hq,e⟩ := List.mem_map.mp h
  have := hI q hq
  rw [e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this

def sw0 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def sw1 : Nat := 0xcccccccccccccccccccccccccccccccc
def sw2 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def sw3 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def sw4 : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def sw5 : Nat := 0xffaaffaaffaaffaaffaaffaaffaaffaa
def sw6 : Nat := 0xffccffccffccffccffccffccffccffcc
def sw7 : Nat := 0xfefefefefefefefefefefefefefefefe
def sw8 : Nat := 0xee00ee00ee00ee00ee00ee00ee00ee
def sw9 : Nat := 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def sw10 : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0
def sw11 : Nat := 0xfe00fe00fe00fe00fe00fe00fe00fe
def sw12 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def sw13 : Nat := 0xffffaaaaffffaaaaffffaaaaffffaaaa
def sw14 : Nat := 0xffffccccffffccccffffccccffffcccc
def sw15 : Nat := 0xeeee0000eeee0000eeee0000eeee
def sw16 : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0
def sw17 : Nat := 0xffffff00ffffff00ffffff00ffffff00
def sw18 : Nat := 0xfffffafafffffafafffffafafffffafa
def sw19 : Nat := 0xfffffcfcfffffcfcfffffcfcfffffcfc
def sw20 : Nat := 0xffeeffeeffeeffeeffeeffeeffeeffee
def sw21 : Nat := 0xffffeeeeffffeeeeffffeeeeffffeeee
def sw22 : Nat := 0xfffefffefffefffefffefffefffefffe
def sw23 : Nat := 0xfefe0000fefe0000fefe0000fefe
def sw24 : Nat := 0xaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8
def sw25 : Nat := 0xfffcfffcfffcfffcfffcfffcfffcfffc
def sw26 : Nat := 0xa0000000a0000000a0000000a
def sw27 : Nat := 0xfffffff0fffffff0fffffff0fffffff0
def sw28 : Nat := 0x88888888888888888888888888888888
def sw29 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa
def sw30 : Nat := 0xaaaafefeaaaafefeaaaafefeaaaafefe
def sw31 : Nat := 0xf000f000f000f000f000f000f000f000
def sw32 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc
def sw33 : Nat := 0xee000000ee000000ee000000ee
def sw34 : Nat := 0xfffafffafffafffafffafffafffafffa
def sw35 : Nat := 0xffffffaaffffffaaffffffaaffffffaa
def sw36 : Nat := 0xfafafafafafafafafafafafafafafafa
def sw37 : Nat := 0xfffffffcfffffffcfffffffcfffffffc
def sw38 : Nat := 0xffffffccffffffccffffffccffffffcc
def sw39 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa
def sw40 : Nat := 0xfffe0000fffe0000fffe0000fffe
def sw41 : Nat := 0xfffffe00fffffe00fffffe00fffffe00
def sw42 : Nat := 0x2aaaa0002aaaa0002aaaa0002aaaa
def sw43 : Nat := 0xfffffefefffffefefffffefefffffefe
def sw44 : Nat := 0xaaaaaaa8aaaaaaa8aaaaaaa8aaaaaaa8
def sw45 : Nat := 0xfffffffefffffffefffffffefffffffe
def sw46 : Nat := 0xaaaafffeaaaafffeaaaafffeaaaafffe
def sw47 : Nat := 0xfe000000fe000000fe000000fe
def sw48 : Nat := 0xfffc0000fffc0000fffc0000fffc
def sw49 : Nat := 0xffff000affff000affff000affff000a
def sw50 : Nat := 0x55555550555555505555555055555550
def sw51 : Nat := 0xffff8888ffff8888ffff8888ffff8888
def sw52 : Nat := 0xfffefefefffefefefffefefefffefefe
def sw53 : Nat := 0xfefefe00fefefe00fefefe00fefefe
def sw54 : Nat := 0xff000000ff000000ff000000ff000000
def sw55 : Nat := 0xffff00aaffff00aaffff00aaffff00aa
def sw56 : Nat := 0xfefefffefefefffefefefffefefefffe
def sw57 : Nat := 0xaaa8fffcaaa8fffcaaa8fffcaaa8fffc
def sw58 : Nat := 0xffff00eeffff00eeffff00eeffff00ee
def sw59 : Nat := 0xaafeaafeaafeaafeaafeaafeaafeaafe
def sw60 : Nat := 0xeeeefffeeeeefffeeeeefffeeeeefffe
def sw61 : Nat := 0xaafe0000aafe0000aafe0000aafe
def sw62 : Nat := 0x8888fff88888fff88888fff88888fff8
def sw63 : Nat := 0xfcccfcccfcccfcccfcccfcccfcccfccc
def sw64 : Nat := 0xfffff000fffff000fffff000fffff000
def sw65 : Nat := 0xfff00000fff00000fff00000fff0
def sw66 : Nat := 0xaafcfe00aafcfe00aafcfe00aafcfe
def sw67 : Nat := 0xccfcccfcccfcccfcccfcccfcccfcccfc
def sw68 : Nat := 0xffffffeeffffffeeffffffeeffffffee
def sw69 : Nat := 0xf3f2f3f2f3f2f3f2f3f2f3f2f3f2f3f2
def sw70 : Nat := 0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def sw71 : Nat := 0xaafaaafaaafaaafaaafaaafaaafaaafa
def sw72 : Nat := 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def sw73 : Nat := 0xfffffffafffffffafffffffafffffffa
def sw74 : Nat := 0xffffee00ffffee00ffffee00ffffee
def sw75 : Nat := 0xffa00000ffa00000ffa00000ffa
def sw76 : Nat := 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def sw77 : Nat := 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def sw78 : Nat := 0xffffc0c0ffffc0c0ffffc0c0ffffc0c0
def sw79 : Nat := 0x3fffc0003fffc0003fffc0003fffc
def sw80 : Nat := 0xfffeff00fffeff00fffeff00fffeff00
def sw81 : Nat := 0xff00fe00ff00fe00ff00fe00ff00fe00
def sw82 : Nat := 0xaaaafffcaaaafffcaaaafffcaaaafffc
def sw83 : Nat := 0x99989998999899989998999899989998
def sw84 : Nat := 0xffccccccffccccccffccccccffcccccc
def sw85 : Nat := 0xffe00000ffe00000ffe00000ffe
def sw86 : Nat := 0xffffffff00000000ffffffff00000000

def c_and2_T : Nat := 0x88888888888888888888888888888888
def c_and2_R : List Nat := [0, 1]
def c_and2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3)]
theorem c_and2_B : baseOK c_and2_T c_and2_R c_and2_E = true := by decide +kernel
theorem c_and2_L : LowN true c_and2_R c_and2_T 1 := lowCount c_and2_B (by decide +kernel)

def c_or2_T : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def c_or2_R : List Nat := [0, 1]
def c_or2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem c_or2_B : baseOK c_or2_T c_or2_R c_or2_E = true := by decide +kernel
theorem c_or2_L : LowN true c_or2_R c_or2_T 1 := lowCount c_or2_B (by decide +kernel)

def c_or3_T : Nat := 0xfefefefefefefefefefefefefefefefe
def c_or3_R : List Nat := [0, 1, 2]
def c_or3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem c_or3_B : baseOK c_or3_T c_or3_R c_or3_E = true := by decide +kernel
theorem c_or3_L : LowN true c_or3_R c_or3_T 2 := lowCount c_or3_B (by decide +kernel)

def c_and3_T : Nat := 0x80808080808080808080808080808080
def c_and3_R : List Nat := [0, 1, 2]
def c_and3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7)]
theorem c_and3_B : baseOK c_and3_T c_and3_R c_and3_E = true := by decide +kernel
theorem c_and3_L : LowN true c_and3_R c_and3_T 2 := lowCount c_and3_B (by decide +kernel)

def c_a_or_T : Nat := 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def c_a_or_R : List Nat := [0, 1, 2]
def c_a_or_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem c_a_or_B : baseOK c_a_or_T c_a_or_R c_a_or_E = true := by decide +kernel
theorem c_a_or_L : LowN true c_a_or_R c_a_or_T 2 := lowCount c_a_or_B (by decide +kernel)

def c_o_an_T : Nat := 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def c_o_an_R : List Nat := [0, 1, 2]
def c_o_an_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem c_o_an_B : baseOK c_o_an_T c_o_an_R c_o_an_E = true := by decide +kernel
theorem c_o_an_L : LowN true c_o_an_R c_o_an_T 2 := lowCount c_o_an_B (by decide +kernel)

def c_and4_T : Nat := 0x80008000800080008000800080008000
def c_and4_R : List Nat := [0, 1, 2, 3]
def c_and4_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15)]
theorem c_and4_B : baseOK c_and4_T c_and4_R c_and4_E = true := by decide +kernel
theorem c_and4_L : LowN true c_and4_R c_and4_T 3 := lowCount c_and4_B (by decide +kernel)

def c_a2o2_T : Nat := 0x88808880888088808880888088808880
def c_a2o2_R : List Nat := [0, 1, 2, 3]
def c_a2o2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem c_a2o2_B : baseOK c_a2o2_T c_a2o2_R c_a2o2_E = true := by decide +kernel
theorem c_a2o2_L : LowN true c_a2o2_R c_a2o2_T 3 := lowCount c_a2o2_B (by decide +kernel)

theorem c_and2_mL : LowN false c_and2_R c_and2_T 1 := lower_down c_and2_L

abbrev c_and2_m_B := c_and2_B

abbrev c_and2_m_L := c_and2_mL

theorem c_or2_mL : LowN false c_or2_R c_or2_T 1 := lower_down c_or2_L

abbrev c_or2_m_B := c_or2_B

abbrev c_or2_m_L := c_or2_mL

theorem c_or3_mL : LowN false c_or3_R c_or3_T 2 := lower_down c_or3_L

abbrev c_or3_m_B := c_or3_B

abbrev c_or3_m_L := c_or3_mL

theorem c_and3_mL : LowN false c_and3_R c_and3_T 2 := lower_down c_and3_L

abbrev c_and3_m_B := c_and3_B

abbrev c_and3_m_L := c_and3_mL

theorem c_a_or_mL : LowN false c_a_or_R c_a_or_T 2 := lower_down c_a_or_L

abbrev c_a_or_m_B := c_a_or_B

abbrev c_a_or_m_L := c_a_or_mL

theorem c_o_an_mL : LowN false c_o_an_R c_o_an_T 2 := lower_down c_o_an_L

abbrev c_o_an_m_B := c_o_an_B

abbrev c_o_an_m_L := c_o_an_mL

theorem c_and4_mL : LowN false c_and4_R c_and4_T 3 := lower_down c_and4_L

abbrev c_and4_m_B := c_and4_B

abbrev c_and4_m_L := c_and4_mL

theorem c_a2o2_mL : LowN false c_a2o2_R c_a2o2_T 3 := lower_down c_a2o2_L

abbrev c_a2o2_m_B := c_a2o2_B

abbrev c_a2o2_m_L := c_a2o2_mL

def maj3_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def maj3_R : List Nat := [0, 1, 2]
def maj3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem maj3_B : baseOK maj3_T maj3_R maj3_E = true := by decide +kernel
theorem maj3_S0 : SliceN true maj3_R maj3_T (0x55555555555555555555555555555555,1,[1, 2]) := mkSlice (w:=0) maj3_B c_and2_B c_and2_L (by decide +kernel)
theorem maj3_S1 : SliceN true maj3_R maj3_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,1,[1, 2]) := mkSlice (w:=1) maj3_B c_or2_B c_or2_L (by decide +kernel)
theorem maj3_S2 : SliceN true maj3_R maj3_T (0x33333333333333333333333333333333,1,[0, 2]) := mkSlice (w:=0) maj3_B c_and2_B c_and2_L (by decide +kernel)
theorem maj3_S3 : SliceN true maj3_R maj3_T (0xcccccccccccccccccccccccccccccccc,1,[0, 2]) := mkSlice (w:=2) maj3_B c_or2_B c_or2_L (by decide +kernel)
theorem maj3_S4 : SliceN true maj3_R maj3_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,1,[0, 1]) := mkSlice (w:=0) maj3_B c_and2_B c_and2_L (by decide +kernel)
theorem maj3_S5 : SliceN true maj3_R maj3_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,1,[0, 1]) := mkSlice (w:=4) maj3_B c_or2_B c_or2_L (by decide +kernel)
def maj3_Z : List SliceD := [(0x55555555555555555555555555555555,1,[1, 2]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,1,[1, 2]),(0x33333333333333333333333333333333,1,[0, 2]),(0xcccccccccccccccccccccccccccccccc,1,[0, 2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,1,[0, 1]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,1,[0, 1])]
theorem maj3_Y : ∀ s ∈ maj3_Z, SliceN true maj3_R maj3_T s := by
  unfold maj3_Z
  simp only [List.forall_mem_cons]
  exact ⟨maj3_S0,maj3_S1,maj3_S2,maj3_S3,maj3_S4,maj3_S5,by simp⟩
def maj3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def maj3_t : Tabs := (maj3_C.map (mkCut true maj3_Z),[(5,4),(3,2),(3,1),(6,4),(5,1)],[],[])
theorem maj3_W : TabsP true maj3_R maj3_T maj3_t := ⟨cutsGood maj3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def maj3_D2 : List StD := []
theorem maj3_I2 : LevelN true maj3_T 2 maj3_D2 := by intro s h; cases h
def maj3_w0 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def maj3_w1 : Nat := 0xcccccccccccccccccccccccccccccccc
def maj3_w2 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def maj3_D3 : List StD := [([maj3_w0,maj3_w1,maj3_w2],[[0,2,10000,1,3,10001,10002],[0,4,10001,1,5,10000],[2,4,10002,3,5,10003,10004]])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem maj3_C3x0 : levelOK true maj3_T maj3_t 2 (maj3_D2.map Prod.fst) ((maj3_D3.drop (0*16)).take 16) = true := by decide +kernel
theorem maj3_I3 : LevelN true maj3_T 3 maj3_D3 := levelStep maj3_B maj3_W maj3_I2 (chunks 16 maj3_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact maj3_C3x0
  ))
theorem maj3_L : LowN true maj3_R maj3_T 4 := lowSearch maj3_B maj3_I3 (by decide +kernel)

theorem maj3_m_L : LowN false maj3_R maj3_T 4 := lower_down maj3_L

abbrev maj3_m_B := maj3_B

def th3_T : Nat := 0xe880e880e880e880e880e880e880e880
def th3_R : List Nat := [0, 1, 2, 3]
def th3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem th3_B : baseOK th3_T th3_R th3_E = true := by decide +kernel
theorem th3_S0 : SliceN true th3_R th3_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) th3_B maj3_B maj3_L (by decide +kernel)
theorem th3_S1 : SliceN true th3_R th3_T (0xcccccccccccccccccccccccccccccccc,4,[0, 2, 3]) := mkSlice (w:=2) th3_B maj3_B maj3_L (by decide +kernel)
theorem th3_S2 : SliceN true th3_R th3_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0, 1, 3]) := mkSlice (w:=4) th3_B maj3_B maj3_L (by decide +kernel)
theorem th3_S3 : SliceN true th3_R th3_T (0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) th3_B maj3_B maj3_L (by decide +kernel)
theorem th3_S4 : SliceN true th3_R th3_T (0x55555555555555555555555555555555,2,[1, 2, 3]) := mkSlice (w:=0) th3_B c_and3_B c_and3_L (by decide +kernel)
theorem th3_S5 : SliceN true th3_R th3_T (0x33333333333333333333333333333333,2,[0, 2, 3]) := mkSlice (w:=0) th3_B c_and3_B c_and3_L (by decide +kernel)
theorem th3_S6 : SliceN true th3_R th3_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,2,[0, 1, 3]) := mkSlice (w:=0) th3_B c_and3_B c_and3_L (by decide +kernel)
theorem th3_S7 : SliceN true th3_R th3_T (0xff00ff00ff00ff00ff00ff00ff00ff,2,[0, 1, 2]) := mkSlice (w:=0) th3_B c_and3_B c_and3_L (by decide +kernel)
theorem th3_S8 : SliceN true th3_R th3_T (0x88888888888888888888888888888888,1,[2, 3]) := mkSlice (w:=3) th3_B c_or2_B c_or2_L (by decide +kernel)
theorem th3_S9 : SliceN true th3_R th3_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,1,[1, 3]) := mkSlice (w:=5) th3_B c_or2_B c_or2_L (by decide +kernel)
theorem th3_S10 : SliceN true th3_R th3_T (0xaa00aa00aa00aa00aa00aa00aa00aa00,1,[1, 2]) := mkSlice (w:=9) th3_B c_or2_B c_or2_L (by decide +kernel)
theorem th3_S11 : SliceN true th3_R th3_T (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,1,[0, 3]) := mkSlice (w:=6) th3_B c_or2_B c_or2_L (by decide +kernel)
theorem th3_S12 : SliceN true th3_R th3_T (0xcc00cc00cc00cc00cc00cc00cc00cc00,1,[0, 2]) := mkSlice (w:=10) th3_B c_or2_B c_or2_L (by decide +kernel)
theorem th3_S13 : SliceN true th3_R th3_T (0xf000f000f000f000f000f000f000f000,1,[0, 1]) := mkSlice (w:=12) th3_B c_or2_B c_or2_L (by decide +kernel)
def th3_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3]),(0xcccccccccccccccccccccccccccccccc,4,[0, 2, 3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0, 1, 3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0, 1, 2]),(0x55555555555555555555555555555555,2,[1, 2, 3]),(0x33333333333333333333333333333333,2,[0, 2, 3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,2,[0, 1, 3]),(0xff00ff00ff00ff00ff00ff00ff00ff,2,[0, 1, 2]),(0x88888888888888888888888888888888,1,[2, 3]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,1,[1, 3]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,1,[1, 2]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,1,[0, 3]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,1,[0, 2]),(0xf000f000f000f000f000f000f000f000,1,[0, 1])]
theorem th3_Y : ∀ s ∈ th3_Z, SliceN true th3_R th3_T s := by
  unfold th3_Z
  simp only [List.forall_mem_cons]
  exact ⟨th3_S0,th3_S1,th3_S2,th3_S3,th3_S4,th3_S5,th3_S6,th3_S7,th3_S8,th3_S9,th3_S10,th3_S11,th3_S12,th3_S13,by simp⟩
def th3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(2,[(0,0,1)]),(3,[(0,0,1)]),(1,[(0,0,1)]),(3,[(0,0,2)]),(1,[(0,0,2)]),(2,[(0,0,2)]),(0,[(0,0,1)]),(3,[(0,1,2)]),(0,[(0,0,2)]),(2,[(0,1,2)]),(0,[(0,1,2)]),(1,[(0,1,2)]),(0,[(3,0,1)]),(1,[(3,0,1)]),(0,[(3,0,2)]),(1,[(3,0,2)]),(0,[(2,0,1)]),(2,[(3,0,1)]),(0,[(3,1,2)]),(2,[(3,0,2)]),(0,[(2,0,2)]),(3,[(3,0,1)]),(0,[(2,1,2)]),(3,[(3,0,2)]),(1,[(2,0,1)]),(2,[(2,0,1)]),(1,[(3,1,2)]),(2,[(3,1,2)]),(1,[(2,0,2)]),(3,[(2,0,1)]),(1,[(2,1,2)]),(3,[(3,1,2)]),(2,[(2,0,2)]),(3,[(2,0,2)]),(2,[(2,1,2)]),(3,[(2,1,2)]),(4,[(0,0,1)]),(5,[(0,0,1)]),(4,[(0,0,2)]),(5,[(0,0,2)]),(4,[(0,1,2)]),(6,[(0,0,2)]),(5,[(0,1,2)]),(6,[(0,1,2)])]
def th3_t : Tabs := (th3_C.map (mkCut true th3_Z),[(14,12),(13,12),(7,6),(7,5),(14,10),(11,10),(7,3),(14,6),(13,9),(11,9),(13,5),(11,3)],[],[[]])
theorem th3_W : TabsP true th3_R th3_T th3_t := ⟨cutsGood th3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def th3_D2 : List StD := []
theorem th3_I2 : LevelN true th3_T 2 th3_D2 := by intro s h; cases h
def th3_w0 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def th3_w1 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def th3_w2 : Nat := 0x22aa22aa22aa22aa22aa22aa22aa22aa
def th3_w3 : Nat := 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def th3_w4 : Nat := 0x2aaa2aaa2aaa2aaa2aaa2aaa2aaa2aaa
def th3_w5 : Nat := 0x30f030f030f030f030f030f030f030f0
def th3_w6 : Nat := 0x3f003f003f003f003f003f003f003f00
def th3_w7 : Nat := 0x44cc44cc44cc44cc44cc44cc44cc44cc
def th3_w8 : Nat := 0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def th3_w9 : Nat := 0x4ccc4ccc4ccc4ccc4ccc4ccc4ccc4ccc
def th3_w10 : Nat := 0x50f050f050f050f050f050f050f050f0
def th3_w11 : Nat := 0x5f005f005f005f005f005f005f005f00
def th3_w12 : Nat := 0x70707070707070707070707070707070
def th3_w13 : Nat := 0x70f070f070f070f070f070f070f070f0
def th3_w14 : Nat := 0x77007700770077007700770077007700
def th3_w15 : Nat := 0x7f007f007f007f007f007f007f007f00
def th3_w16 : Nat := 0x80808080808080808080808080808080
def th3_w17 : Nat := 0x88008800880088008800880088008800
def th3_w18 : Nat := 0x88888888888888888888888888888888
def th3_w19 : Nat := 0xa000a000a000a000a000a000a000a000
def th3_w20 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def th3_w21 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def th3_w22 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def th3_w23 : Nat := 0xc000c000c000c000c000c000c000c000
def th3_w24 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def th3_w25 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def th3_w26 : Nat := 0xcccccccccccccccccccccccccccccccc
def th3_w27 : Nat := 0xf000f000f000f000f000f000f000f000
def th3_w28 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def th3_w29 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def th3_D3 : List StD := [([th3_w15,th3_w22,th3_w26,th3_w28],[[4,0],[5,1],[6,2],[4,10002,5],[4,10002,6],[5,10003,6]]),
  ([th3_w13,th3_w22,th3_w26,th3_w29],[[4,0],[5,1],[6,2,7],[4,10002,5],[4,10005,7],[5,10009,7]]),
  ([th3_w18,th3_w20,th3_w24,th3_w29],[[5,1,2],[4,0,2],[50,10005,10011],[4,0,1],[50,10001,10010],[51,10000,10007]]),
  ([th3_w18,th3_w21,th3_w25,th3_w28],[[5,1,3],[4,0,3],[52,10002,10006],[4,0,1],[52,10001,10008],[53,10000,10004]]),
  ([th3_w9,th3_w22,th3_w28,th3_w29],[[4,0],[5,1,6],[5,1,7],[4,10002,6],[4,10005,7],[6,10008,7]]),
  ([th3_w20,th3_w21,th3_w26,th3_w27],[[6,2,3],[54,10002,10003],[4,0,3],[54,10005,10009],[4,0,2],[55,10000]]),
  ([th3_w4,th3_w26,th3_w28,th3_w29],[[4,0,5],[4,0,6],[4,0,7],[5,10003,6],[5,10009,7],[6,10008,7]]),
  ([th3_w22,th3_w24,th3_w25,th3_w27],[[56,10002],[56,10005],[57,10001],[6,2,3],[5,1,3],[5,1,2]])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem th3_C3x0 : levelOK true th3_T th3_t 2 (th3_D2.map Prod.fst) ((th3_D3.drop (0*16)).take 16) = true := by decide +kernel
theorem th3_I3 : LevelN true th3_T 3 th3_D3 := levelStep th3_B th3_W th3_I2 (chunks 16 th3_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact th3_C3x0
  ))
def th3_D4 : List StD := [([th3_w16,th3_w22,th3_w26,th3_w28,th3_w29],[[11],[9],[8],[4,3,30000],[4,16,5],[4,14,6],[4,20],[5,14,6],[5,16],[6,14]]),
  ([th3_w12,th3_w22,th3_w26,th3_w28,th3_w29],[[1,0],[0,1],[4],[6,3,10010],[14,26,27],[6,8,14],[10007,8,10005],[6,8,14],[10010,8,10009],[6,14]]),
  ([th3_w17,th3_w22,th3_w26,th3_w28,th3_w29],[[12],[10],[4,2,30000],[8],[4,18,5],[4,22],[4,15,7],[5,18],[5,15,7],[7,15]]),
  ([th3_w14,th3_w22,th3_w26,th3_w28,th3_w29],[[1,0],[0,1],[7,2,10008],[4],[15,28,29],[10004,8,10002],[7,8,15],[10008,8,10003],[7,8,15],[7,15]]),
  ([th3_w18,th3_w20,th3_w26,th3_w28,th3_w29],[[5,1,2],[0],[4,2,6],[4,17,10011],[4,1,5],[0],[4,15,10010],[30000,14,16],[10010,16],[10011,14]]),
  ([th3_w18,th3_w21,th3_w26,th3_w28,th3_w29],[[5,1,3],[0],[4,19,10006],[4,3,7],[4,1,5],[4,14,10008],[0],[10008,18],[30000,15,18],[10006,15]]),
  ([th3_w18,th3_w22,th3_w24,th3_w28,th3_w29],[[1],[4,0,2],[5,2,6],[5,21,10011],[4,0],[30000,14,20],[10007,20,10001],[1],[5,15,10007],[10011,14]]),
  ([th3_w18,th3_w22,th3_w25,th3_w28,th3_w29],[[1],[4,0,3],[5,23,10006],[5,3,7],[4,0],[10004,22,10001],[30000,15,22],[5,14,10004],[1],[10006,15]]),
  ([th3_w8,th3_w22,th3_w26,th3_w28,th3_w29],[[2,0],[4],[0,1],[5,3,10011],[5,9,16],[16,30,31],[10007,9,10005],[5,9,16],[5,16],[10011,9]]),
  ([th3_w19,th3_w22,th3_w26,th3_w28,th3_w29],[[13],[4,1,30000],[10],[9],[4,24],[4,19,6],[4,17,7],[6,19],[7,17],[6,17,7]]),
  ([th3_w11,th3_w22,th3_w26,th3_w28,th3_w29],[[2,0],[7,1,10009],[0,2],[4],[10000,9,10002],[17,32,33],[7,9,17],[10009,9,10006],[7,17],[7,9,17]]),
  ([th3_w20,th3_w21,th3_w26,th3_w28,th3_w29],[[6,2,3],[4,18,10003],[0],[4,3,7],[4,16,10009],[4,2,6],[0],[10009,19],[10003,17],[30000,17,19]]),
  ([th3_w20,th3_w22,th3_w24,th3_w26,th3_w29],[[2],[4,0,1],[5,1],[6,21,10010],[4,0],[30000,16,20],[10007,20,10005],[2],[6,17,10007],[10010,16,10009]]),
  ([th3_w20,th3_w22,th3_w26,th3_w27,th3_w29],[[2],[6,25,10003],[4,0,3],[6,3,7],[10000,24,10005],[4,0],[30000,17,24],[6,16,10000],[10003,17],[2]]),
  ([th3_w7,th3_w22,th3_w26,th3_w28,th3_w29],[[3,0],[4],[5,2,10006],[0,1],[5,10,18],[10004,10,10002],[18,34,35],[5,18],[5,10,18],[10006,10]]),
  ([th3_w10,th3_w22,th3_w26,th3_w28,th3_w29],[[3,0],[6,1,10003],[4],[0,2],[10000,10,10002],[6,10,19],[19,36,37],[6,19],[10003,10],[6,10,19]]),
  ([th3_w21,th3_w22,th3_w25,th3_w26,th3_w28],[[3],[4,0,1],[5,1],[7,23,10008],[4,0],[30000,18,22],[10004,22,10002],[3],[7,19,10004],[10008,18,10003]]),
  ([th3_w21,th3_w22,th3_w26,th3_w27,th3_w28],[[3],[7,25,10009],[4,0,2],[6,2],[10000,24,10002],[4,0],[30000,19,24],[7,18,10000],[10009,19,10006],[3]]),
  ([th3_w3,th3_w22,th3_w26,th3_w28,th3_w29],[[5],[2,0],[1,0],[4,3,10011],[4,11,20],[4,11,20],[4,20],[20,38,39],[10010,11,10009],[10011,11]]),
  ([th3_w22,th3_w23,th3_w26,th3_w28,th3_w29],[[5,0,30000],[5,25],[6,23],[7,21],[13],[12],[11],[5,23,6],[5,21,7],[6,21,7]]),
  ([th3_w6,th3_w22,th3_w26,th3_w28,th3_w29],[[7,0,10005],[2,1],[1,2],[5],[10001,11,10003],[10005,11,10006],[7,21],[21,40,41],[7,11,21],[7,11,21]]),
  ([th3_w22,th3_w24,th3_w25,th3_w28,th3_w29],[[5,22,10002],[5,20,10005],[10005,23],[10002,21],[6,2,3],[1],[5,3,7],[5,2,6],[1],[30000,21,23]]),
  ([th3_w22,th3_w24,th3_w26,th3_w27,th3_w29],[[6,24,10002],[10001,25,10009],[6,20,10001],[10002,21],[2],[5,1,3],[6,3,7],[5,1],[30000,21,25],[2]]),
  ([th3_w2,th3_w22,th3_w26,th3_w28,th3_w29],[[5],[3,0],[4,2,10006],[1,0],[4,12,22],[4,22],[4,12,22],[10008,12,10003],[22,42,43],[10006,12]]),
  ([th3_w5,th3_w22,th3_w26,th3_w28,th3_w29],[[6,0,10002],[3,1],[5],[1,2],[10001,12,10003],[6,23],[10002,12],[6,12,23],[23,44,45],[6,12,23]]),
  ([th3_w22,th3_w25,th3_w26,th3_w27,th3_w28],[[7,24,10005],[10001,25,10003],[7,22,10001],[10005,23,10006],[3],[5,1,2],[6,2],[5,1],[30000,23,25],[3]]),
  ([th3_w0,th3_w22,th3_w26,th3_w28,th3_w29],[[6],[4,1,10003],[3,0],[2,0],[4,24],[4,13,24],[4,13,24],[10009,13,10006],[10003,13],[24,46,47]]),
  ([th3_w1,th3_w22,th3_w26,th3_w28,th3_w29],[[5,0,10002],[6],[3,1],[2,1],[5,25],[10005,13,10006],[10002,13],[5,13,25],[5,13,25],[25,48,49]])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem th3_C4x0 : levelOK true th3_T th3_t 3 (th3_D3.map Prod.fst) ((th3_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem th3_C4x1 : levelOK true th3_T th3_t 3 (th3_D3.map Prod.fst) ((th3_D4.drop (1*16)).take 16) = true := by decide +kernel
theorem th3_I4 : LevelN true th3_T 4 th3_D4 := levelStep th3_B th3_W th3_I3 (chunks 16 th3_D4 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact th3_C4x0
  · exact th3_C4x1
  ))
def th3_D5 : List StD := [([th3_w18,th3_w22,th3_w26,th3_w28,th3_w29],[[1,0],[0],[4,30000,10008,8,2,10006],[4,30000,10010,8,3,10011],[0,1],[0,30000,10004,14,10001],[0,30000,10007,15,10001],[1,30000,10008,14],[1,30000,10010,15],[10011,10006,14,15,10008]]),
  ([th3_w20,th3_w22,th3_w26,th3_w28,th3_w29],[[2,0],[4,30000,10009,9,1,10003],[0],[4,30000,10011,9,3,10010],[0,30000,10000,16,10005],[0,2],[0,30000,10007,17,10005],[30000,2,10009,16],[10010,10003,16,17,10009],[2,30000,10011,17]]),
  ([th3_w21,th3_w22,th3_w26,th3_w28,th3_w29],[[3,0],[4,30000,10003,10,1,10009],[4,30000,10006,10,2,10008],[0],[0,30000,10000,18,10002],[0,30000,10004,19,10002],[0,3],[10008,10009,18,19,10003,10006],[30000,3,10003,18],[30000,3,10006,19]]),
  ([th3_w22,th3_w24,th3_w26,th3_w28,th3_w29],[[30000,5,10005,0,11,10002],[30000,1,10001,20,10009],[30000,2,10005,20],[10007,10002,20,21,10005],[2,1],[1],[5,30000,10011,11,3,10007],[1,2],[1,30000,10010,21,10009],[2,30000,10011,21]]),
  ([th3_w22,th3_w25,th3_w26,th3_w28,th3_w29],[[30000,5,10002,0,12,10005],[30000,1,10001,22,10003],[10004,10005,22,23,10002,10006],[30000,3,10002,22],[3,1],[5,30000,10006,12,2,10004],[1],[1,30000,10008,23,10003],[1,3],[30000,3,10006,23]]),
  ([th3_w22,th3_w26,th3_w27,th3_w28,th3_w29],[[10000,10001,24,25,10002,10003],[30000,6,10002,0,13,10001],[30000,2,10005,24,10006],[30000,3,10002,24],[30000,6,10003,1,13,10000],[30000,2,10009,25,10006],[30000,3,10003,25],[3,2],[2],[2,3]])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem th3_C5x0 : levelOK true th3_T th3_t 4 (th3_D4.map Prod.fst) ((th3_D5.drop (0*16)).take 16) = true := by decide +kernel
theorem th3_I5 : LevelN true th3_T 5 th3_D5 := levelStep th3_B th3_W th3_I4 (chunks 16 th3_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact th3_C5x0
  ))
def th3_D6 : List StD := [([th3_w22,th3_w26,th3_w28,th3_w29],[[30000,10000,10001,0,1,10002,10003],[30000,10004,10005,0,2,10002,10006],[30000,10007,10002,0,3,10005],[30000,10008,10009,1,2,10003,10006],[30000,10010,10003,1,3,10009],[30000,10011,10006,2,3,10008]])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem th3_C6x0 : levelOK true th3_T th3_t 5 (th3_D5.map Prod.fst) ((th3_D6.drop (0*16)).take 16) = true := by decide +kernel
theorem th3_I6 : LevelN true th3_T 6 th3_D6 := levelStep th3_B th3_W th3_I5 (chunks 16 th3_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact th3_C6x0
  ))
theorem th3_L : LowN true th3_R th3_T 7 := lowSearch th3_B th3_I6 (by decide +kernel)

def t50_T : Nat := 0xe880a880e880a880e880a880e880a880
def t50_R : List Nat := [0, 1, 2, 3, 4]
def t50_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,14,30)]
theorem t50_B : baseOK t50_T t50_R t50_E = true := by decide +kernel
theorem t50_S0 : SliceN true t50_R t50_T (0xffff0000ffff0000ffff0000ffff0000,7,[0, 1, 2, 3]) := mkSlice (w:=16) t50_B th3_B th3_L (by decide +kernel)
def t50_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,7,[0, 1, 2, 3])]
theorem t50_Y : ∀ s ∈ t50_Z, SliceN true t50_R t50_T s := by
  unfold t50_Z
  simp only [List.forall_mem_cons]
  exact ⟨t50_S0,by simp⟩
def t50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def t50_t : Tabs := (t50_C.map (mkCut true t50_Z),[],[],[])
theorem t50_W : TabsP true t50_R t50_T t50_t := ⟨cutsGood t50_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def t50_D6 : List StD := []
theorem t50_I6 : LevelN true t50_T 6 t50_D6 := by intro s h; cases h
def t50_w0 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def t50_w1 : Nat := 0xcccccccccccccccccccccccccccccccc
def t50_w2 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def t50_w3 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def t50_w4 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def t50_D7 : List StD := [([t50_w0,t50_w1,t50_w2,t50_w3,t50_w4],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t50_C7x0 : levelOK true t50_T t50_t 6 (t50_D6.map Prod.fst) ((t50_D7.drop (0*16)).take 16) = true := by decide +kernel
theorem t50_I7 : LevelN true t50_T 7 t50_D7 := levelStep t50_B t50_W t50_I6 (chunks 16 t50_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact t50_C7x0
  ))
theorem t50_L : LowN true t50_R t50_T 8 := lowSearch t50_B t50_I7 (by decide +kernel)

theorem t50_m_L : LowN false t50_R t50_T 8 := lower_down t50_L

abbrev t50_m_B := t50_B

def stop_T : Nat := 0xe888a880e880a880e888a880e880a880
def stop_R : List Nat := [0, 1, 2, 3, 4, 5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,14,30),(5,19,51)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
theorem stop_S0 : SliceN true stop_R stop_T (0xffffffff00000000ffffffff,8,[0, 1, 2, 3, 4]) := mkSlice (w:=0) stop_B t50_B t50_L (by decide +kernel)
def stop_Z : List SliceD := [(0xffffffff00000000ffffffff,8,[0, 1, 2, 3, 4])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_S0,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[])
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGood stop_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def stop_D7 : List StD := []
theorem stop_I7 : LevelN true stop_T 7 stop_D7 := by intro s h; cases h
def stop_w0 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def stop_w1 : Nat := 0xcccccccccccccccccccccccccccccccc
def stop_w2 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def stop_w3 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def stop_w4 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def stop_w5 : Nat := 0xffffffff00000000ffffffff00000000
def stop_D8 : List StD := [([stop_w0,stop_w1,stop_w2,stop_w3,stop_w4,stop_w5],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_C8x0 : levelOK true stop_T stop_t 7 (stop_D7.map Prod.fst) ((stop_D8.drop (0*16)).take 16) = true := by decide +kernel
theorem stop_I8 : LevelN true stop_T 8 stop_D8 := levelStep stop_B stop_W stop_I7 (chunks 16 stop_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stop_C8x0
  ))
theorem stop_L : LowN true stop_R stop_T 9 := lowSearch stop_B stop_I8 (by decide +kernel)

def f_eaa8_T : Nat := 0xeaa8eaa8eaa8eaa8eaa8eaa8eaa8eaa8
def f_eaa8_R : List Nat := [0, 1, 2, 3]
def f_eaa8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem f_eaa8_B : baseOK f_eaa8_T f_eaa8_R f_eaa8_E = true := by decide +kernel
theorem f_eaa8_S0 : SliceN false f_eaa8_R f_eaa8_T (0x55555555555555555555555555555555,2,[1, 2, 3]) := mkSlice (w:=0) f_eaa8_B c_and3_m_B c_and3_m_L (by decide +kernel)
theorem f_eaa8_S1 : SliceN false f_eaa8_R f_eaa8_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,2,[1, 2, 3]) := mkSlice (w:=1) f_eaa8_B c_or3_m_B c_or3_m_L (by decide +kernel)
theorem f_eaa8_S2 : SliceN false f_eaa8_R f_eaa8_T (0x33333333333333333333333333333333,2,[0, 2, 3]) := mkSlice (w:=0) f_eaa8_B c_a_or_m_B c_a_or_m_L (by decide +kernel)
theorem f_eaa8_S3 : SliceN false f_eaa8_R f_eaa8_T (0xcccccccccccccccccccccccccccccccc,2,[0, 2, 3]) := mkSlice (w:=2) f_eaa8_B c_o_an_m_B c_o_an_m_L (by decide +kernel)
theorem f_eaa8_S4 : SliceN false f_eaa8_R f_eaa8_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,2,[0, 1, 3]) := mkSlice (w:=0) f_eaa8_B c_a_or_m_B c_a_or_m_L (by decide +kernel)
theorem f_eaa8_S5 : SliceN false f_eaa8_R f_eaa8_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,2,[0, 1, 3]) := mkSlice (w:=4) f_eaa8_B c_o_an_m_B c_o_an_m_L (by decide +kernel)
theorem f_eaa8_S6 : SliceN false f_eaa8_R f_eaa8_T (0xff00ff00ff00ff00ff00ff00ff00ff,2,[0, 1, 2]) := mkSlice (w:=0) f_eaa8_B c_a_or_m_B c_a_or_m_L (by decide +kernel)
theorem f_eaa8_S7 : SliceN false f_eaa8_R f_eaa8_T (0xff00ff00ff00ff00ff00ff00ff00ff00,2,[0, 1, 2]) := mkSlice (w:=8) f_eaa8_B c_o_an_m_B c_o_an_m_L (by decide +kernel)
def f_eaa8_Z : List SliceD := [(0x55555555555555555555555555555555,2,[1, 2, 3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,2,[1, 2, 3]),(0x33333333333333333333333333333333,2,[0, 2, 3]),(0xcccccccccccccccccccccccccccccccc,2,[0, 2, 3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,2,[0, 1, 3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,2,[0, 1, 3]),(0xff00ff00ff00ff00ff00ff00ff00ff,2,[0, 1, 2]),(0xff00ff00ff00ff00ff00ff00ff00ff00,2,[0, 1, 2])]
theorem f_eaa8_Y : ∀ s ∈ f_eaa8_Z, SliceN false f_eaa8_R f_eaa8_T s := by
  unfold f_eaa8_Z
  simp only [List.forall_mem_cons]
  exact ⟨f_eaa8_S0,f_eaa8_S1,f_eaa8_S2,f_eaa8_S3,f_eaa8_S4,f_eaa8_S5,f_eaa8_S6,f_eaa8_S7,by simp⟩
def f_eaa8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def f_eaa8_t : Tabs := (f_eaa8_C.map (mkCut false f_eaa8_Z),[(14,12),(5,4),(3,1),(3,2),(14,10),(5,1),(14,6),(9,1),(9,8),(5,6),(3,6),(3,10),(7,6),(11,10),(13,12)],[],[[]])
theorem f_eaa8_W : TabsP false f_eaa8_R f_eaa8_T f_eaa8_t := ⟨cutsGood f_eaa8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def f_eaa8_D2 : List StD := []
theorem f_eaa8_I2 : LevelN false f_eaa8_T 2 f_eaa8_D2 := by intro s h; cases h
def f_eaa8_w0 : Nat := 0x88888888888888888888888888888888
def f_eaa8_w1 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def f_eaa8_w2 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def f_eaa8_w3 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def f_eaa8_w4 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def f_eaa8_w5 : Nat := 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def f_eaa8_w6 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def f_eaa8_w7 : Nat := 0xcc88cc88cc88cc88cc88cc88cc88cc88
def f_eaa8_w8 : Nat := 0xcccccccccccccccccccccccccccccccc
def f_eaa8_w9 : Nat := 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def f_eaa8_w10 : Nat := 0xecececececececececececececececec
def f_eaa8_w11 : Nat := 0xee00ee00ee00ee00ee00ee00ee00ee00
def f_eaa8_w12 : Nat := 0xeecceecceecceecceecceecceecceecc
def f_eaa8_w13 : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def f_eaa8_w14 : Nat := 0xf000f000f000f000f000f000f000f000
def f_eaa8_w15 : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def f_eaa8_w16 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def f_eaa8_w17 : Nat := 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def f_eaa8_w18 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa00
def f_eaa8_w19 : Nat := 0xfaf0faf0faf0faf0faf0faf0faf0faf0
def f_eaa8_w20 : Nat := 0xfafafafafafafafafafafafafafafafa
def f_eaa8_w21 : Nat := 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def f_eaa8_w22 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def f_eaa8_w23 : Nat := 0xff88ff88ff88ff88ff88ff88ff88ff88
def f_eaa8_w24 : Nat := 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def f_eaa8_w25 : Nat := 0xffaaffaaffaaffaaffaaffaaffaaffaa
def f_eaa8_w26 : Nat := 0xffccffccffccffccffccffccffccffcc
def f_eaa8_w27 : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0
def f_eaa8_D3 : List StD := [([f_eaa8_w3,f_eaa8_w8,f_eaa8_w17,f_eaa8_w22],[[0,10012],[0,1],[0,10008],[1,3],[2,10000],[6,5]]),
  ([f_eaa8_w3,f_eaa8_w8,f_eaa8_w16,f_eaa8_w23],[[0,10013],[0,10001],[0,1],[2,10000],[1,3],[4,5]]),
  ([f_eaa8_w3,f_eaa8_w8,f_eaa8_w9,f_eaa8_w22],[[10008,1],[0,1],[10003,1],[2,0],[10002,3],[4,7]]),
  ([f_eaa8_w3,f_eaa8_w8,f_eaa8_w11,f_eaa8_w16],[[10001,1],[0,1],[10003,1],[2,0],[10002,3],[4,5]]),
  ([f_eaa8_w3,f_eaa8_w10,f_eaa8_w16,f_eaa8_w22],[[0,1],[0,10012],[0,10008],[1,3],[6,3],[4,10004]]),
  ([f_eaa8_w3,f_eaa8_w8,f_eaa8_w16,f_eaa8_w24],[[0,10003],[0,10014],[0,1],[4,10000],[2,3],[1,5]]),
  ([f_eaa8_w3,f_eaa8_w5,f_eaa8_w16,f_eaa8_w22],[[0,1],[10008,1],[10001,1],[2,0],[2,7],[10005,5]]),
  ([f_eaa8_w3,f_eaa8_w8,f_eaa8_w16,f_eaa8_w18],[[10001,1],[10003,1],[0,1],[10002,5],[2,3],[4,0]]),
  ([f_eaa8_w3,f_eaa8_w12,f_eaa8_w16,f_eaa8_w22],[[0,1],[0,10001],[0,10013],[4,3],[1,3],[6,10004]]),
  ([f_eaa8_w3,f_eaa8_w8,f_eaa8_w19,f_eaa8_w22],[[0,10003],[0,1],[0,10014],[2,3],[6,10000],[1,5]]),
  ([f_eaa8_w3,f_eaa8_w7,f_eaa8_w16,f_eaa8_w22],[[0,1],[10008,1],[10001,1],[2,5],[2,0],[10005,7]]),
  ([f_eaa8_w3,f_eaa8_w8,f_eaa8_w15,f_eaa8_w22],[[10008,1],[0,1],[10003,1],[2,3],[10002,7],[4,0]]),
  ([f_eaa8_w3,f_eaa8_w4,f_eaa8_w21,f_eaa8_w22],[[2,10012],[10008,3],[10003,10008],[],[2,10000],[10002,3]]),
  ([f_eaa8_w3,f_eaa8_w6,f_eaa8_w16,f_eaa8_w26],[[2,10013],[10003,10001],[10001,3],[2,10000],[],[10002,3]]),
  ([f_eaa8_w3,f_eaa8_w8,f_eaa8_w14,f_eaa8_w27],[[10001,10003],[4,10014],[10003,5],[4,10000],[10002,5],[]])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem f_eaa8_C3x0 : levelOK false f_eaa8_T f_eaa8_t 2 (f_eaa8_D2.map Prod.fst) ((f_eaa8_D3.drop (0*16)).take 16) = true := by decide +kernel
theorem f_eaa8_I3 : LevelN false f_eaa8_T 3 f_eaa8_D3 := levelStep f_eaa8_B f_eaa8_W f_eaa8_I2 (chunks 16 f_eaa8_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact f_eaa8_C3x0
  ))
def f_eaa8_D4 : List StD := [([f_eaa8_w0,f_eaa8_w3,f_eaa8_w8,f_eaa8_w16,f_eaa8_w22],[[],[],[0,30000],[0,30000],[10009],[0,10001],[0,10008],[2,10000],[2,10000],[10005,10004]]),
  ([f_eaa8_w3,f_eaa8_w8,f_eaa8_w13,f_eaa8_w16,f_eaa8_w22],[[10009],[],[10003,1],[10003,1],[],[10002,3],[10002,3],[30000,1],[30000,1],[10005,10004]]),
  ([f_eaa8_w1,f_eaa8_w3,f_eaa8_w8,f_eaa8_w16,f_eaa8_w22],[[],[0,30000],[],[0,30000],[0,10003],[10010],[0,10008],[4,10000],[10002,10000],[4,10004]]),
  ([f_eaa8_w3,f_eaa8_w8,f_eaa8_w16,f_eaa8_w20,f_eaa8_w22],[[10001,1],[10010],[],[10001,1],[10002,5],[30000,1],[10002,10000],[],[10005,5],[30000,1]]),
  ([f_eaa8_w2,f_eaa8_w3,f_eaa8_w8,f_eaa8_w16,f_eaa8_w22],[[],[0,30000],[0,30000],[],[0,10003],[0,10001],[10011],[10002,10000],[6,10000],[6,10004]]),
  ([f_eaa8_w3,f_eaa8_w8,f_eaa8_w16,f_eaa8_w22,f_eaa8_w25],[[10008,1],[10008,1],[10011],[],[10002,10000],[10002,7],[30000,1],[10005,7],[30000,1],[]]),
  ([f_eaa8_w3,f_eaa8_w4,f_eaa8_w8,f_eaa8_w16,f_eaa8_w22],[[2,10012],[2,10003],[4,10001],[10003,10008],[],[],[2,10006],[30000],[2,10006],[4,10006]]),
  ([f_eaa8_w3,f_eaa8_w8,f_eaa8_w16,f_eaa8_w21,f_eaa8_w22],[[10001,3],[10003,5],[10008,3],[10003,10008],[30000],[],[10007,3],[],[10007,5],[10007,3]]),
  ([f_eaa8_w3,f_eaa8_w6,f_eaa8_w8,f_eaa8_w16,f_eaa8_w22],[[2,10013],[2,10003],[10003,10001],[6,10008],[],[2,10004],[],[2,10004],[30000],[6,10004]]),
  ([f_eaa8_w3,f_eaa8_w8,f_eaa8_w16,f_eaa8_w22,f_eaa8_w26],[[10001,3],[10003,10001],[10003,7],[10001,3],[10005,3],[30000],[],[10005,7],[10005,3],[]]),
  ([f_eaa8_w3,f_eaa8_w8,f_eaa8_w14,f_eaa8_w16,f_eaa8_w22],[[10001,10003],[4,10014],[4,10001],[6,10008],[4,10000],[4,10000],[6,10000],[],[],[30000]]),
  ([f_eaa8_w3,f_eaa8_w8,f_eaa8_w16,f_eaa8_w22,f_eaa8_w27],[[10001,10003],[10003,5],[10003,7],[10003,5],[10002,5],[10002,7],[10002,5],[30000],[],[]])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem f_eaa8_C4x0 : levelOK false f_eaa8_T f_eaa8_t 3 (f_eaa8_D3.map Prod.fst) ((f_eaa8_D4.drop (0*16)).take 16) = true := by decide +kernel
theorem f_eaa8_I4 : LevelN false f_eaa8_T 4 f_eaa8_D4 := levelStep f_eaa8_B f_eaa8_W f_eaa8_I3 (chunks 16 f_eaa8_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact f_eaa8_C4x0
  ))
def f_eaa8_D5 : List StD := [([f_eaa8_w3,f_eaa8_w8,f_eaa8_w16,f_eaa8_w22],[[30000,10000,10001,10002,10003],[30000,10004,10003,10005,10001],[30000,10006,10003,10007,10008],[30000,10005,10002,10004,10000],[30000,10007,10002,10006,10000],[30000,10007,10005,10006,10004]])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem f_eaa8_C5x0 : levelOK false f_eaa8_T f_eaa8_t 4 (f_eaa8_D4.map Prod.fst) ((f_eaa8_D5.drop (0*16)).take 16) = true := by decide +kernel
theorem f_eaa8_I5 : LevelN false f_eaa8_T 5 f_eaa8_D5 := levelStep f_eaa8_B f_eaa8_W f_eaa8_I4 (chunks 16 f_eaa8_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact f_eaa8_C5x0
  ))
theorem f_eaa8_L : LowN false f_eaa8_R f_eaa8_T 6 := lowSearch f_eaa8_B f_eaa8_I5 (by decide +kernel)

def f_a880_T : Nat := 0xa880a880a880a880a880a880a880a880
def f_a880_R : List Nat := [0, 1, 2, 3]
def f_a880_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem f_a880_B : baseOK f_a880_T f_a880_R f_a880_E = true := by decide +kernel
theorem f_a880_S0 : SliceN false f_a880_R f_a880_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) f_a880_B maj3_m_B maj3_m_L (by decide +kernel)
theorem f_a880_S1 : SliceN false f_a880_R f_a880_T (0x33333333333333333333333333333333,2,[0, 2, 3]) := mkSlice (w:=0) f_a880_B c_and3_m_B c_and3_m_L (by decide +kernel)
theorem f_a880_S2 : SliceN false f_a880_R f_a880_T (0xcccccccccccccccccccccccccccccccc,2,[0, 2, 3]) := mkSlice (w:=2) f_a880_B c_a_or_m_B c_a_or_m_L (by decide +kernel)
theorem f_a880_S3 : SliceN false f_a880_R f_a880_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,2,[0, 1, 3]) := mkSlice (w:=0) f_a880_B c_and3_m_B c_and3_m_L (by decide +kernel)
theorem f_a880_S4 : SliceN false f_a880_R f_a880_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,2,[0, 1, 3]) := mkSlice (w:=4) f_a880_B c_a_or_m_B c_a_or_m_L (by decide +kernel)
theorem f_a880_S5 : SliceN false f_a880_R f_a880_T (0xff00ff00ff00ff00ff00ff00ff00ff,2,[0, 1, 2]) := mkSlice (w:=0) f_a880_B c_and3_m_B c_and3_m_L (by decide +kernel)
theorem f_a880_S6 : SliceN false f_a880_R f_a880_T (0xff00ff00ff00ff00ff00ff00ff00ff00,2,[0, 1, 2]) := mkSlice (w:=8) f_a880_B c_a_or_m_B c_a_or_m_L (by decide +kernel)
def f_a880_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3]),(0x33333333333333333333333333333333,2,[0, 2, 3]),(0xcccccccccccccccccccccccccccccccc,2,[0, 2, 3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,2,[0, 1, 3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,2,[0, 1, 3]),(0xff00ff00ff00ff00ff00ff00ff00ff,2,[0, 1, 2]),(0xff00ff00ff00ff00ff00ff00ff00ff00,2,[0, 1, 2])]
theorem f_a880_Y : ∀ s ∈ f_a880_Z, SliceN false f_a880_R f_a880_T s := by
  unfold f_a880_Z
  simp only [List.forall_mem_cons]
  exact ⟨f_a880_S0,f_a880_S1,f_a880_S2,f_a880_S3,f_a880_S4,f_a880_S5,f_a880_S6,by simp⟩
def f_a880_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def f_a880_t : Tabs := (f_a880_C.map (mkCut false f_a880_Z),[],[],[])
theorem f_a880_W : TabsP false f_a880_R f_a880_T f_a880_t := ⟨cutsGood f_a880_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def f_a880_D3 : List StD := []
theorem f_a880_I3 : LevelN false f_a880_T 3 f_a880_D3 := by intro s h; cases h
def f_a880_w0 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def f_a880_w1 : Nat := 0xcccccccccccccccccccccccccccccccc
def f_a880_w2 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def f_a880_w3 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def f_a880_D4 : List StD := [([f_a880_w0,f_a880_w1,f_a880_w2,f_a880_w3],[[0],[0],[0],[0],[0],[0]])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem f_a880_C4x0 : levelOK false f_a880_T f_a880_t 3 (f_a880_D3.map Prod.fst) ((f_a880_D4.drop (0*16)).take 16) = true := by decide +kernel
theorem f_a880_I4 : LevelN false f_a880_T 4 f_a880_D4 := levelStep f_a880_B f_a880_W f_a880_I3 (chunks 16 f_a880_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact f_a880_C4x0
  ))
theorem f_a880_L : LowN false f_a880_R f_a880_T 5 := lowSearch f_a880_B f_a880_I4 (by decide +kernel)

def f_e888_T : Nat := 0xe888e888e888e888e888e888e888e888
def f_e888_R : List Nat := [0, 1, 2, 3]
def f_e888_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem f_e888_B : baseOK f_e888_T f_e888_R f_e888_E = true := by decide +kernel
theorem f_e888_S0 : SliceN false f_e888_R f_e888_T (0x55555555555555555555555555555555,2,[1, 2, 3]) := mkSlice (w:=0) f_e888_B c_and3_m_B c_and3_m_L (by decide +kernel)
theorem f_e888_S1 : SliceN false f_e888_R f_e888_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,2,[1, 2, 3]) := mkSlice (w:=1) f_e888_B c_o_an_m_B c_o_an_m_L (by decide +kernel)
theorem f_e888_S2 : SliceN false f_e888_R f_e888_T (0x33333333333333333333333333333333,2,[0, 2, 3]) := mkSlice (w:=0) f_e888_B c_and3_m_B c_and3_m_L (by decide +kernel)
theorem f_e888_S3 : SliceN false f_e888_R f_e888_T (0xcccccccccccccccccccccccccccccccc,2,[0, 2, 3]) := mkSlice (w:=2) f_e888_B c_o_an_m_B c_o_an_m_L (by decide +kernel)
theorem f_e888_S4 : SliceN false f_e888_R f_e888_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,1,[0, 1]) := mkSlice (w:=0) f_e888_B c_and2_m_B c_and2_m_L (by decide +kernel)
theorem f_e888_S5 : SliceN false f_e888_R f_e888_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0, 1, 3]) := mkSlice (w:=4) f_e888_B maj3_m_B maj3_m_L (by decide +kernel)
theorem f_e888_S6 : SliceN false f_e888_R f_e888_T (0xff00ff00ff00ff00ff00ff00ff00ff,1,[0, 1]) := mkSlice (w:=0) f_e888_B c_and2_m_B c_and2_m_L (by decide +kernel)
theorem f_e888_S7 : SliceN false f_e888_R f_e888_T (0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) f_e888_B maj3_m_B maj3_m_L (by decide +kernel)
def f_e888_Z : List SliceD := [(0x55555555555555555555555555555555,2,[1, 2, 3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,2,[1, 2, 3]),(0x33333333333333333333333333333333,2,[0, 2, 3]),(0xcccccccccccccccccccccccccccccccc,2,[0, 2, 3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,1,[0, 1]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0, 1, 3]),(0xff00ff00ff00ff00ff00ff00ff00ff,1,[0, 1]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0, 1, 2])]
theorem f_e888_Y : ∀ s ∈ f_e888_Z, SliceN false f_e888_R f_e888_T s := by
  unfold f_e888_Z
  simp only [List.forall_mem_cons]
  exact ⟨f_e888_S0,f_e888_S1,f_e888_S2,f_e888_S3,f_e888_S4,f_e888_S5,f_e888_S6,f_e888_S7,by simp⟩
def f_e888_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def f_e888_t : Tabs := (f_e888_C.map (mkCut false f_e888_Z),[],[],[])
theorem f_e888_W : TabsP false f_e888_R f_e888_T f_e888_t := ⟨cutsGood f_e888_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def f_e888_D3 : List StD := []
theorem f_e888_I3 : LevelN false f_e888_T 3 f_e888_D3 := by intro s h; cases h
def f_e888_w0 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def f_e888_w1 : Nat := 0xcccccccccccccccccccccccccccccccc
def f_e888_w2 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def f_e888_w3 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def f_e888_D4 : List StD := [([f_e888_w0,f_e888_w1,f_e888_w2,f_e888_w3],[[0,2,5,1,3],[0,5,1],[0,5,1],[2,5,3],[2,5,3],[5]])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem f_e888_C4x0 : levelOK false f_e888_T f_e888_t 3 (f_e888_D3.map Prod.fst) ((f_e888_D4.drop (0*16)).take 16) = true := by decide +kernel
theorem f_e888_I4 : LevelN false f_e888_T 4 f_e888_D4 := levelStep f_e888_B f_e888_W f_e888_I3 (chunks 16 f_e888_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact f_e888_C4x0
  ))
theorem f_e888_L : LowN false f_e888_R f_e888_T 5 := lowSearch f_e888_B f_e888_I4 (by decide +kernel)

def f_eae8_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def f_eae8_R : List Nat := [0, 1, 2, 3]
def f_eae8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem f_eae8_B : baseOK f_eae8_T f_eae8_R f_eae8_E = true := by decide +kernel
theorem f_eae8_S0 : SliceN false f_eae8_R f_eae8_T (0x55555555555555555555555555555555,1,[1, 2]) := mkSlice (w:=0) f_eae8_B c_and2_m_B c_and2_m_L (by decide +kernel)
theorem f_eae8_S1 : SliceN false f_eae8_R f_eae8_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,2,[1, 2, 3]) := mkSlice (w:=1) f_eae8_B c_or3_m_B c_or3_m_L (by decide +kernel)
theorem f_eae8_S2 : SliceN false f_eae8_R f_eae8_T (0x33333333333333333333333333333333,2,[0, 2, 3]) := mkSlice (w:=0) f_eae8_B c_a_or_m_B c_a_or_m_L (by decide +kernel)
theorem f_eae8_S3 : SliceN false f_eae8_R f_eae8_T (0xcccccccccccccccccccccccccccccccc,1,[0, 2]) := mkSlice (w:=2) f_eae8_B c_or2_m_B c_or2_m_L (by decide +kernel)
theorem f_eae8_S4 : SliceN false f_eae8_R f_eae8_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,2,[0, 1, 3]) := mkSlice (w:=0) f_eae8_B c_a_or_m_B c_a_or_m_L (by decide +kernel)
theorem f_eae8_S5 : SliceN false f_eae8_R f_eae8_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,1,[0, 1]) := mkSlice (w:=4) f_eae8_B c_or2_m_B c_or2_m_L (by decide +kernel)
theorem f_eae8_S6 : SliceN false f_eae8_R f_eae8_T (0xff00ff00ff00ff00ff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) f_eae8_B maj3_m_B maj3_m_L (by decide +kernel)
theorem f_eae8_S7 : SliceN false f_eae8_R f_eae8_T (0xff00ff00ff00ff00ff00ff00ff00ff00,2,[0, 1, 2]) := mkSlice (w:=8) f_eae8_B c_o_an_m_B c_o_an_m_L (by decide +kernel)
def f_eae8_Z : List SliceD := [(0x55555555555555555555555555555555,1,[1, 2]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,2,[1, 2, 3]),(0x33333333333333333333333333333333,2,[0, 2, 3]),(0xcccccccccccccccccccccccccccccccc,1,[0, 2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,2,[0, 1, 3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,1,[0, 1]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0, 1, 2]),(0xff00ff00ff00ff00ff00ff00ff00ff00,2,[0, 1, 2])]
theorem f_eae8_Y : ∀ s ∈ f_eae8_Z, SliceN false f_eae8_R f_eae8_T s := by
  unfold f_eae8_Z
  simp only [List.forall_mem_cons]
  exact ⟨f_eae8_S0,f_eae8_S1,f_eae8_S2,f_eae8_S3,f_eae8_S4,f_eae8_S5,f_eae8_S6,f_eae8_S7,by simp⟩
def f_eae8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def f_eae8_t : Tabs := (f_eae8_C.map (mkCut false f_eae8_Z),[],[],[])
theorem f_eae8_W : TabsP false f_eae8_R f_eae8_T f_eae8_t := ⟨cutsGood f_eae8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def f_eae8_D3 : List StD := []
theorem f_eae8_I3 : LevelN false f_eae8_T 3 f_eae8_D3 := by intro s h; cases h
def f_eae8_w0 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def f_eae8_w1 : Nat := 0xcccccccccccccccccccccccccccccccc
def f_eae8_w2 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def f_eae8_w3 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def f_eae8_D4 : List StD := [([f_eae8_w0,f_eae8_w1,f_eae8_w2,f_eae8_w3],[[6,2,1],[6,4,1],[6,1],[2,4,6],[2,6],[4,6]])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem f_eae8_C4x0 : levelOK false f_eae8_T f_eae8_t 3 (f_eae8_D3.map Prod.fst) ((f_eae8_D4.drop (0*16)).take 16) = true := by decide +kernel
theorem f_eae8_I4 : LevelN false f_eae8_T 4 f_eae8_D4 := levelStep f_eae8_B f_eae8_W f_eae8_I3 (chunks 16 f_eae8_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact f_eae8_C4x0
  ))
theorem f_eae8_L : LowN false f_eae8_R f_eae8_T 5 := lowSearch f_eae8_B f_eae8_I4 (by decide +kernel)

def f_e8a8_T : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def f_e8a8_R : List Nat := [0, 1, 2, 3]
def f_e8a8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem f_e8a8_B : baseOK f_e8a8_T f_e8a8_R f_e8a8_E = true := by decide +kernel
theorem f_e8a8_S0 : SliceN false f_e8a8_R f_e8a8_T (0x55555555555555555555555555555555,2,[1, 2, 3]) := mkSlice (w:=0) f_e8a8_B c_and3_m_B c_and3_m_L (by decide +kernel)
theorem f_e8a8_S1 : SliceN false f_e8a8_R f_e8a8_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,1,[1, 2]) := mkSlice (w:=1) f_e8a8_B c_or2_m_B c_or2_m_L (by decide +kernel)
theorem f_e8a8_S2 : SliceN false f_e8a8_R f_e8a8_T (0x33333333333333333333333333333333,1,[0, 2]) := mkSlice (w:=0) f_e8a8_B c_and2_m_B c_and2_m_L (by decide +kernel)
theorem f_e8a8_S3 : SliceN false f_e8a8_R f_e8a8_T (0xcccccccccccccccccccccccccccccccc,2,[0, 2, 3]) := mkSlice (w:=2) f_e8a8_B c_o_an_m_B c_o_an_m_L (by decide +kernel)
theorem f_e8a8_S4 : SliceN false f_e8a8_R f_e8a8_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,1,[0, 1]) := mkSlice (w:=0) f_e8a8_B c_and2_m_B c_and2_m_L (by decide +kernel)
theorem f_e8a8_S5 : SliceN false f_e8a8_R f_e8a8_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,2,[0, 1, 3]) := mkSlice (w:=4) f_e8a8_B c_o_an_m_B c_o_an_m_L (by decide +kernel)
theorem f_e8a8_S6 : SliceN false f_e8a8_R f_e8a8_T (0xff00ff00ff00ff00ff00ff00ff00ff,2,[0, 1, 2]) := mkSlice (w:=0) f_e8a8_B c_a_or_m_B c_a_or_m_L (by decide +kernel)
theorem f_e8a8_S7 : SliceN false f_e8a8_R f_e8a8_T (0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) f_e8a8_B maj3_m_B maj3_m_L (by decide +kernel)
def f_e8a8_Z : List SliceD := [(0x55555555555555555555555555555555,2,[1, 2, 3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,1,[1, 2]),(0x33333333333333333333333333333333,1,[0, 2]),(0xcccccccccccccccccccccccccccccccc,2,[0, 2, 3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,1,[0, 1]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,2,[0, 1, 3]),(0xff00ff00ff00ff00ff00ff00ff00ff,2,[0, 1, 2]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0, 1, 2])]
theorem f_e8a8_Y : ∀ s ∈ f_e8a8_Z, SliceN false f_e8a8_R f_e8a8_T s := by
  unfold f_e8a8_Z
  simp only [List.forall_mem_cons]
  exact ⟨f_e8a8_S0,f_e8a8_S1,f_e8a8_S2,f_e8a8_S3,f_e8a8_S4,f_e8a8_S5,f_e8a8_S6,f_e8a8_S7,by simp⟩
def f_e8a8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def f_e8a8_t : Tabs := (f_e8a8_C.map (mkCut false f_e8a8_Z),[],[],[])
theorem f_e8a8_W : TabsP false f_e8a8_R f_e8a8_T f_e8a8_t := ⟨cutsGood f_e8a8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def f_e8a8_D3 : List StD := []
theorem f_e8a8_I3 : LevelN false f_e8a8_T 3 f_e8a8_D3 := by intro s h; cases h
def f_e8a8_w0 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def f_e8a8_w1 : Nat := 0xcccccccccccccccccccccccccccccccc
def f_e8a8_w2 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def f_e8a8_w3 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def f_e8a8_D4 : List StD := [([f_e8a8_w0,f_e8a8_w1,f_e8a8_w2,f_e8a8_w3],[[0,7,3],[0,7,5],[0,6,7],[7,3,5],[7,6,3],[7,6,5]])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem f_e8a8_C4x0 : levelOK false f_e8a8_T f_e8a8_t 3 (f_e8a8_D3.map Prod.fst) ((f_e8a8_D4.drop (0*16)).take 16) = true := by decide +kernel
theorem f_e8a8_I4 : LevelN false f_e8a8_T 4 f_e8a8_D4 := levelStep f_e8a8_B f_e8a8_W f_e8a8_I3 (chunks 16 f_e8a8_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact f_e8a8_C4x0
  ))
theorem f_e8a8_L : LowN false f_e8a8_R f_e8a8_T 5 := lowSearch f_e8a8_B f_e8a8_I4 (by decide +kernel)

def t51_T : Nat := 0xe888a880e888a880e888a880e888a880
def t51_R : List Nat := [0, 1, 2, 3, 4]
def t51_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem t51_B : baseOK t51_T t51_R t51_E = true := by decide +kernel
theorem t51_S0 : SliceN false t51_R t51_T (0xcccccccccccccccccccccccccccccccc,6,[0, 2, 3, 4]) := mkSlice (w:=2) t51_B f_eaa8_B f_eaa8_L (by decide +kernel)
theorem t51_S1 : SliceN false t51_R t51_T (0xffff0000ffff0000ffff0000ffff,5,[0, 1, 2, 3]) := mkSlice (w:=0) t51_B f_a880_B f_a880_L (by decide +kernel)
theorem t51_S2 : SliceN false t51_R t51_T (0xffff0000ffff0000ffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) t51_B f_e888_B f_e888_L (by decide +kernel)
theorem t51_S3 : SliceN false t51_R t51_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) t51_B f_eae8_B f_eae8_L (by decide +kernel)
theorem t51_S4 : SliceN false t51_R t51_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) t51_B f_e8a8_B f_e8a8_L (by decide +kernel)
theorem t51_S5 : SliceN false t51_R t51_T (0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) t51_B f_e8a8_B f_e8a8_L (by decide +kernel)
theorem t51_S6 : SliceN false t51_R t51_T (0x55555555555555555555555555555555,3,[1, 2, 3, 4]) := mkSlice (w:=0) t51_B c_and4_m_B c_and4_m_L (by decide +kernel)
theorem t51_S7 : SliceN false t51_R t51_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0, 1, 3, 4]) := mkSlice (w:=0) t51_B c_a2o2_m_B c_a2o2_m_L (by decide +kernel)
theorem t51_S8 : SliceN false t51_R t51_T (0xff00ff00ff00ff00ff00ff00ff00ff,3,[0, 1, 2, 4]) := mkSlice (w:=0) t51_B c_a2o2_m_B c_a2o2_m_L (by decide +kernel)
theorem t51_S9 : SliceN false t51_R t51_T (0x33333333333333333333333333333333,2,[0, 2, 3]) := mkSlice (w:=0) t51_B c_and3_m_B c_and3_m_L (by decide +kernel)
def t51_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,6,[0, 2, 3, 4]),(0xffff0000ffff0000ffff0000ffff,5,[0, 1, 2, 3]),(0xffff0000ffff0000ffff0000ffff0000,5,[0, 1, 2, 3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4]),(0x55555555555555555555555555555555,3,[1, 2, 3, 4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0, 1, 3, 4]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[0, 1, 2, 4]),(0x33333333333333333333333333333333,2,[0, 2, 3])]
theorem t51_Y : ∀ s ∈ t51_Z, SliceN false t51_R t51_T s := by
  unfold t51_Z
  simp only [List.forall_mem_cons]
  exact ⟨t51_S0,t51_S1,t51_S2,t51_S3,t51_S4,t51_S5,t51_S6,t51_S7,t51_S8,t51_S9,by simp⟩
def t51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[])]
def t51_t : Tabs := (t51_C.map (mkCut false t51_Z),[(30,28),(13,12),(30,26),(11,10),(7,6),(30,22),(30,14),(19,18),(11,9),(7,5),(11,3),(7,3),(13,9),(19,3),(29,25),(29,21),(13,5),(19,17),(11,14),(29,28),(23,21),(7,14),(27,25),(23,22),(27,26)],[],[[]])
theorem t51_W : TabsP false t51_R t51_T t51_t := ⟨cutsGood t51_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def t51_D2 : List StD := []
theorem t51_I2 : LevelN false t51_T 2 t51_D2 := by intro s h; cases h
def t51_w0 : Nat := 0x80808080808080808080808080808080
def t51_w1 : Nat := 0x88008800880088008800880088008800
def t51_w2 : Nat := 0x88888888888888888888888888888888
def t51_w3 : Nat := 0xa000a000a000a000a000a000a000a000
def t51_w4 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def t51_w5 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def t51_w6 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def t51_w7 : Nat := 0xc000c000c000c000c000c000c000c000
def t51_w8 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def t51_w9 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def t51_w10 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def t51_w11 : Nat := 0xcccc0000cccc0000cccc0000cccc0000
def t51_w12 : Nat := 0xcccccccccccccccccccccccccccccccc
def t51_w13 : Nat := 0xececa0a0ececa0a0ececa0a0ececa0a0
def t51_w14 : Nat := 0xeeccaa00eeccaa00eeccaa00eeccaa00
def t51_w15 : Nat := 0xf000f000f000f000f000f000f000f000
def t51_w16 : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def t51_w17 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def t51_w18 : Nat := 0xff000000ff000000ff000000ff000000
def t51_w19 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def t51_w20 : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0
def t51_w21 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def t51_w22 : Nat := 0xffffa0a0ffffa0a0ffffa0a0ffffa0a0
def t51_w23 : Nat := 0xffffaa00ffffaa00ffffaa00ffffaa00
def t51_D3 : List StD := [([t51_w2,t51_w13,t51_w17,t51_w19],[[6,10009],[10003,10009],[10009,10003],[3,9],[10010,10001],[10010,10016]]),
  ([t51_w2,t51_w14,t51_w17,t51_w19],[[6,10008],[10008,10004],[10004,10008],[10011,10001],[3,9],[10011,10012]]),
  ([t51_w6,t51_w10,t51_w11,t51_w15],[[10001,10004],[10004,10007],[10004,10001],[10009,4],[9,10002],[9,10002]])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t51_C3x0 : levelOK false t51_T t51_t 2 (t51_D2.map Prod.fst) ((t51_D3.drop (0*16)).take 16) = true := by decide +kernel
theorem t51_I3 : LevelN false t51_T 3 t51_D3 := levelStep t51_B t51_W t51_I2 (chunks 16 t51_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact t51_C3x0
  ))
def t51_D4 : List StD := [([t51_w2,t51_w4,t51_w8,t51_w19,t51_w21],[[7,0],[6,3],[10016,10003],[10003,10007],[6,0],[10010,10001],[10001,10019],[10010,10000],[10013,10000],[10010,10015]]),
  ([t51_w2,t51_w4,t51_w11,t51_w17,t51_w19],[[9,0],[6,3],[10003,10009],[10009,10003],[6,30000],[],[10010,10001],[10013,10000],[10010,10000],[10010,10016]]),
  ([t51_w6,t51_w12,t51_w13,t51_w17,t51_w19],[[30000,10009],[4,1],[10003,10023],[10007,10003],[2,0],[10008,10009],[10009,10008],[3,1],[8,5],[10010,10016]]),
  ([t51_w6,t51_w12,t51_w15,t51_w19,t51_w22],[[10019,10009],[6,10019],[10007,10003],[4,10011],[7,10000],[10009,10008],[10008,10009],[],[7,2],[8,5]]),
  ([t51_w2,t51_w5,t51_w9,t51_w17,t51_w21],[[8,0],[6,3],[10012,10004],[10004,10007],[6,0],[10011,10001],[10001,10019],[10011,10000],[10013,10000],[10011,10014]]),
  ([t51_w2,t51_w5,t51_w11,t51_w17,t51_w19],[[9,0],[6,3],[10008,10004],[10004,10008],[6,30000],[10011,10001],[],[10011,10000],[10013,10000],[10011,10012]]),
  ([t51_w6,t51_w12,t51_w14,t51_w17,t51_w19],[[30000,10004],[5,1],[10007,10004],[10004,10024],[2,0],[10008,10009],[10009,10008],[7,4],[3,1],[10011,10012]]),
  ([t51_w6,t51_w12,t51_w15,t51_w17,t51_w23],[[10019,10004],[6,10019],[10007,10004],[5,10010],[8,10000],[10008,10009],[10009,10008],[],[7,2],[7,4]]),
  ([t51_w6,t51_w11,t51_w12,t51_w15,t51_w20],[[10004,10007],[10001,10004],[10004,10001],[10007,10004],[],[7,10002],[10011,4],[10009,10002],[30000,10009],[]])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t51_C4x0 : levelOK false t51_T t51_t 3 (t51_D3.map Prod.fst) ((t51_D4.drop (0*16)).take 16) = true := by decide +kernel
theorem t51_I4 : LevelN false t51_T 4 t51_D4 := levelStep t51_B t51_W t51_I3 (chunks 16 t51_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact t51_C4x0
  ))
def t51_D5 : List StD := [([t51_w0,t51_w6,t51_w12,t51_w17,t51_w19,t51_w21],[[],[],[],[6,5],[1,2],[6,10003],[6,10001],[6,10003],[6,10007],[7,10000],[10016,10008],[10008,10017],[7,10012],[7,10014],[10010,10015]]),
  ([t51_w3,t51_w6,t51_w12,t51_w17,t51_w19,t51_w21],[[],[6,0],[],[],[1,2],[6,10004],[6,10004],[6,10003],[6,10007],[7,10009],[8,10008],[10009,10017],[7,10002],[7,10002],[8,10005]]),
  ([t51_w4,t51_w6,t51_w12,t51_w17,t51_w19,t51_w22],[[],[6,10009],[],[6,10016],[],[6,10009],[10018],[6,10003],[4,3],[7,10009],[10009,10008],[10008,10009],[7,10016],[3,4],[10010,10016]]),
  ([t51_w2,t51_w4,t51_w12,t51_w17,t51_w19,t51_w21],[[7,0],[],[6,4],[6,10003],[6,10007],[6,0],[],[6,10001],[6,10019],[30000,10000],[10016,10010],[30000,10013],[10010,10016],[10013,10002],[10010,10015]]),
  ([t51_w4,t51_w6,t51_w8,t51_w12,t51_w19,t51_w21],[[],[6,0],[7,0],[7,10012],[7,10014],[6,3],[30000,10003],[10007,10003],[10003,10007],[],[7,10002],[7,10002],[10016,10008],[10008,10017],[10010,10015]]),
  ([t51_w4,t51_w6,t51_w11,t51_w12,t51_w17,t51_w19],[[],[1,30000],[10008,0],[],[10010,10016],[6,3],[30000,10009],[10018],[10007,10003],[],[7,4],[10010,10005],[10008,10009],[10009,10008],[10010,10016]]),
  ([t51_w4,t51_w6,t51_w12,t51_w15,t51_w19,t51_w21],[[],[7,10009],[6,3],[7,5],[7,30000],[10000,10009],[6,3],[10007,10003],[10003,10007],[7,10000],[10009,10008],[10009,10017],[],[7,10002],[10010,10006]]),
  ([t51_w4,t51_w6,t51_w12,t51_w16,t51_w19,t51_w21],[[],[7,10009],[1,2],[7,10012],[1,2],[10000,10009],[6,3],[10007,10003],[10003,10007],[7,10020],[10009,10008],[10009,10017],[7,10015],[],[10010,10015]]),
  ([t51_w1,t51_w6,t51_w12,t51_w17,t51_w19,t51_w21],[[],[],[6,4],[],[1,2],[6,10004],[6,10004],[6,10001],[6,10007],[10012,10009],[8,10000],[10009,10017],[8,10012],[10011,10014],[8,10015]]),
  ([t51_w5,t51_w6,t51_w12,t51_w17,t51_w19,t51_w23],[[],[6,10008],[6,10012],[],[],[6,10004],[6,10004],[10021],[5,3],[10008,10009],[8,10008],[10009,10008],[8,10012],[10011,10012],[3,5]]),
  ([t51_w2,t51_w5,t51_w12,t51_w17,t51_w19,t51_w21],[[8,0],[],[6,10004],[6,5],[6,10007],[6,0],[6,10001],[],[6,10019],[10012,10011],[30000,10000],[30000,10013],[10011,10012],[10011,10014],[10013,10005]]),
  ([t51_w5,t51_w6,t51_w9,t51_w12,t51_w17,t51_w21],[[],[6,0],[8,0],[8,10012],[8,10015],[6,3],[30000,10004],[10007,10004],[10004,10007],[],[8,10002],[8,10005],[10012,10009],[10009,10017],[10011,10014]]),
  ([t51_w5,t51_w6,t51_w11,t51_w12,t51_w17,t51_w19],[[],[1,30000],[10009,0],[10011,10012],[],[6,3],[30000,10004],[10007,10004],[10021],[],[10011,10002],[8,5],[10008,10009],[10009,10008],[10011,10012]]),
  ([t51_w5,t51_w6,t51_w12,t51_w15,t51_w17,t51_w21],[[],[8,10008],[6,3],[7,4],[8,30000],[10000,10004],[6,3],[10007,10004],[10004,10007],[8,10000],[10008,10009],[10009,10017],[],[8,10005],[10011,10006]]),
  ([t51_w5,t51_w6,t51_w12,t51_w17,t51_w18,t51_w21],[[],[8,10008],[8,10012],[1,2],[1,2],[10000,10004],[10007,10004],[6,3],[10004,10007],[10008,10009],[8,10022],[10009,10017],[8,10014],[10011,10014],[]]),
  ([t51_w6,t51_w7,t51_w12,t51_w17,t51_w19,t51_w21],[[7,3],[10001,10004],[7,10004],[8,10003],[10004,10007],[],[],[],[1,2],[7,10009],[8,10008],[10009,10017],[7,10012],[7,10014],[8,10015]]),
  ([t51_w6,t51_w8,t51_w12,t51_w15,t51_w19,t51_w21],[[7,10004],[10001,10004],[7,10001],[10004,10003],[10004,10007],[],[8,0],[7,5],[7,10006],[7,0],[10017,10008],[10008,10017],[],[7,10014],[10010,10006]]),
  ([t51_w6,t51_w9,t51_w12,t51_w15,t51_w17,t51_w21],[[8,10003],[10001,10004],[8,10001],[10003,10004],[10004,10007],[],[7,0],[7,4],[8,10006],[8,0],[10017,10009],[10009,10017],[],[8,10015],[10011,10006]]),
  ([t51_w6,t51_w11,t51_w12,t51_w15,t51_w17,t51_w19],[[10004,10007],[10001,10004],[10004,10001],[10003,10004],[10004,10003],[],[1,10006],[7,4],[8,5],[10009,0],[10008,10009],[10009,10008],[],[],[30000]])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t51_C5x0 : levelOK false t51_T t51_t 4 (t51_D4.map Prod.fst) ((t51_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t51_C5x1 : levelOK false t51_T t51_t 4 (t51_D4.map Prod.fst) ((t51_D5.drop (1*16)).take 16) = true := by decide +kernel
theorem t51_I5 : LevelN false t51_T 5 t51_D5 := levelStep t51_B t51_W t51_I4 (chunks 16 t51_D5 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact t51_C5x0
  · exact t51_C5x1
  ))
def t51_D6 : List StD := [([t51_w4,t51_w6,t51_w12,t51_w17,t51_w19,t51_w21],[[],[6,30000,10008,10009,0],[],[6,30000,10010,10016,5],[6,1,30000,2],[3,30000,10000],[3],[3,10007],[3,10003],[30000,4,10008],[10016,10009,10010,10008],[30000,10009,10013,10017],[4,30000,10010],[4,30000,10013],[10013,10010,10006,10015]]),
  ([t51_w5,t51_w6,t51_w12,t51_w17,t51_w19,t51_w21],[[],[6,30000,10009,10008,0],[6,30000,10011,10012,4],[],[6,1,30000,2],[3,30000,10000],[3,10007],[3],[3,10004],[10012,10008,10011,10009],[30000,5,10009],[30000,10009,10013,10017],[30000,5,10011],[10013,10011,10006,10014],[5,30000,10013]]),
  ([t51_w6,t51_w12,t51_w15,t51_w17,t51_w19,t51_w21],[[10000,10001,10009,10004],[30000,7,10004,3,10001],[30000,4,10003],[30000,5,10004],[10006,10004,10013,10007],[30000,7,10009,0,10000],[30000,4,10008],[30000,5,10009],[30000,10009,10013,10017],[],[],[7,1,10006,2],[4],[4,10011],[5,10010]])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t51_C6x0 : levelOK false t51_T t51_t 5 (t51_D5.map Prod.fst) ((t51_D6.drop (0*16)).take 16) = true := by decide +kernel
theorem t51_I6 : LevelN false t51_T 6 t51_D6 := levelStep t51_B t51_W t51_I5 (chunks 16 t51_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact t51_C6x0
  ))
def t51_D7 : List StD := [([t51_w6,t51_w12,t51_w17,t51_w19,t51_w21],[[0,10000,10001],[30000,10002,10003,3,4,10004],[30000,10005,10004,3,5,10003],[1,10006,10004,2,3,10007],[0,10008],[0,10009],[0,1,10009],[30000,10010,10011,4,5,10012],[1,10013,10011,2,4,10014],[1,10013,10010,2,5,10015]])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem t51_C7x0 : levelOK false t51_T t51_t 6 (t51_D6.map Prod.fst) ((t51_D7.drop (0*16)).take 16) = true := by decide +kernel
theorem t51_I7 : LevelN false t51_T 7 t51_D7 := levelStep t51_B t51_W t51_I6 (chunks 16 t51_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact t51_C7x0
  ))
theorem t51_L : LowN false t51_R t51_T 8 := lowSearch t51_B t51_I7 (by decide +kernel)

theorem two_gate_elim {R : Type} {goal a : Wire R} {f0 f1 : Row → R}
    {roots0 roots1 : List (Wire Row)} {L0 L1 : Nat}
    (ha0 : restrictRows f0 a = fun _ => false)
    (ha1 : restrictRows f1 a = fun _ => true)
    (nc0 : ¬Constant (restrictRows f0 goal))
    (nc1 : ¬Constant (restrictRows f1 goal))
    (hl0 : ∀ q bs, Reach false roots0 q bs → Available false bs (restrictRows f0 goal) → L0 ≤ q)
    (hl1 : ∀ q bs, Reach false roots1 q bs → Available false bs (restrictRows f1 goal) → L1 ≤ q)
    {s ws} (h : Run false goal s ws) (ha : a ∈ ws)
    {p0 bank0 p1 bank1}
    (hp0 : Reach false roots0 p0 bank0) (hs0 : supply false bank0 (ws.map (restrictRows f0)))
    (hp1 : Reach false roots1 p1 bank1) (hs1 : supply false bank1 (ws.map (restrictRows f1))) :
    min L0 L1 + 2 ≤ max p0 p1 + s := by
  induction h using Run.ind generalizing p0 bank0 p1 bank1 with
  | stop =>
    simp only [List.mem_singleton] at ha
    subst ha
    exact False.elim (nc0 ⟨false, ha0⟩)
  | perm eq _ ih =>
    have ha' : a ∈ _ := eq.mem_iff.mpr ha
    have hs0' : supply false bank0 _ := fun v hv => hs0 v ((eq.map _).mem_iff.mp hv)
    have hs1' : supply false bank1 _ := fun v hv => hs1 v ((eq.map _).mem_iff.mp hv)
    exact ih ha' hp0 hs0' hp1 hs1'
  | @two s c d rest op hd ka kb htail ih =>
    have hop : op = 0 ∨ op = 1 := by
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    have hc0 : Available false bank0 (restrictRows f0 c) := hs0 _ (by simp)
    have hd0 : Available false bank0 (restrictRows f0 d) := hs0 _ (by simp)
    have hc1 : Available false bank1 (restrictRows f1 c) := hs1 _ (by simp)
    have hd1 : Available false bank1 (restrictRows f1 d) := hs1 _ (by simp)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | rfl | ha_rest
    · rcases hop with rfl | rfl
      · have hz0 : restrictRows f0 (comb 0 a d) = fun _ => false := by
          funext r; have hr := congrFun ha0 r; simp only [restrictRows] at hr; simp [restrictRows, comb, combine, hr]
        have hsup : supply false bank0 ((comb 0 a d :: kept ka a (kept kb d rest)).map (restrictRows f0)) := by
          intro v hv
          simp only [List.map_cons, List.mem_cons] at hv
          rcases hv with rfl | hv
          · exact Or.inr (Or.inl ⟨false, hz0⟩)
          · rw [restrict_kept, restrict_kept] at hv
            rcases mem_kept hv with rfl | hv
            · exact hc0
            · rcases mem_kept hv with rfl | hv
              · exact hd0
              · exact hs0 v (by simp [hv])
        have hbd := projected_bound f0 htail nc0 hp0 hsup hl0
        rw [List.map_cons, mass_cons] at hbd
        have hcz : cost (restrictRows f0 (comb 0 a d)) = 1 := by
          rw [cost, if_pos ⟨false, hz0⟩]
        omega
      · have hz1 : restrictRows f1 (comb 1 a d) = fun _ => true := by
          funext r; have hr := congrFun ha1 r; simp only [restrictRows] at hr; simp [restrictRows, comb, combine, hr]
        have hsup : supply false bank1 ((comb 1 a d :: kept ka a (kept kb d rest)).map (restrictRows f1)) := by
          intro v hv
          simp only [List.map_cons, List.mem_cons] at hv
          rcases hv with rfl | hv
          · exact Or.inr (Or.inl ⟨true, hz1⟩)
          · rw [restrict_kept, restrict_kept] at hv
            rcases mem_kept hv with rfl | hv
            · exact hc1
            · rcases mem_kept hv with rfl | hv
              · exact hd1
              · exact hs1 v (by simp [hv])
        have hbd := projected_bound f1 htail nc1 hp1 hsup hl1
        rw [List.map_cons, mass_cons] at hbd
        have hcz : cost (restrictRows f1 (comb 1 a d)) = 1 := by
          rw [cost, if_pos ⟨true, hz1⟩]
        omega
    · rcases hop with rfl | rfl
      · have hz0 : restrictRows f0 (comb 0 c a) = fun _ => false := by
          funext r; have hr := congrFun ha0 r; simp only [restrictRows] at hr; simp [restrictRows, comb, combine, hr]
        have hsup : supply false bank0 ((comb 0 c a :: kept ka c (kept kb a rest)).map (restrictRows f0)) := by
          intro v hv
          simp only [List.map_cons, List.mem_cons] at hv
          rcases hv with rfl | hv
          · exact Or.inr (Or.inl ⟨false, hz0⟩)
          · rw [restrict_kept, restrict_kept] at hv
            rcases mem_kept hv with rfl | hv
            · exact hc0
            · rcases mem_kept hv with rfl | hv
              · exact hd0
              · exact hs0 v (by simp [hv])
        have hbd := projected_bound f0 htail nc0 hp0 hsup hl0
        rw [List.map_cons, mass_cons] at hbd
        have hcz : cost (restrictRows f0 (comb 0 c a)) = 1 := by
          rw [cost, if_pos ⟨false, hz0⟩]
        omega
      · have hz1 : restrictRows f1 (comb 1 c a) = fun _ => true := by
          funext r; have hr := congrFun ha1 r; simp only [restrictRows] at hr; simp [restrictRows, comb, combine, hr]
        have hsup : supply false bank1 ((comb 1 c a :: kept ka c (kept kb a rest)).map (restrictRows f1)) := by
          intro v hv
          simp only [List.map_cons, List.mem_cons] at hv
          rcases hv with rfl | hv
          · exact Or.inr (Or.inl ⟨true, hz1⟩)
          · rw [restrict_kept, restrict_kept] at hv
            rcases mem_kept hv with rfl | hv
            · exact hc1
            · rcases mem_kept hv with rfl | hv
              · exact hd1
              · exact hs1 v (by simp [hv])
        have hbd := projected_bound f1 htail nc1 hp1 hsup hl1
        rw [List.map_cons, mass_cons] at hbd
        have hcz : cost (restrictRows f1 (comb 1 c a)) = 1 := by
          rw [cost, if_pos ⟨true, hz1⟩]
        omega
    · have ha_next : a ∈ comb op c d :: kept ka c (kept kb d rest) := by
        apply List.mem_cons_of_mem
        cases ka <;> cases kb <;> simp [kept, ha_rest]
      let isOr : Bool := decide (op = 1)
      have heq0 : comb op (restrictRows f0 c) (restrictRows f0 d) = combine isOr (restrictRows f0 c) (restrictRows f0 d) := by
        rcases hop with rfl | rfl <;> rfl
      have heq1 : comb op (restrictRows f1 c) (restrictRows f1 d) = combine isOr (restrictRows f1 c) (restrictRows f1 d) := by
        rcases hop with rfl | rfl <;> rfl
      have hq0 : Reach false roots0 (p0 + 1) (combine isOr (restrictRows f0 c) (restrictRows f0 d) :: bank0) :=
        Reach.two isOr hp0 hc0 hd0
      have hq1 : Reach false roots1 (p1 + 1) (combine isOr (restrictRows f1 c) (restrictRows f1 d) :: bank1) :=
        Reach.two isOr hp1 hc1 hd1
      have hsup0 : supply false (combine isOr (restrictRows f0 c) (restrictRows f0 d) :: bank0)
          ((comb op c d :: kept ka c (kept kb d rest)).map (restrictRows f0)) := by
        intro v hv
        simp only [List.map_cons, List.mem_cons] at hv
        rcases hv with rfl | hv
        · rw [restrict_comb, heq0]; exact Or.inl (by simp)
        · rw [restrict_kept, restrict_kept] at hv
          rcases mem_kept hv with rfl | hv
          · exact available_cons _ hc0
          · rcases mem_kept hv with rfl | hv
            · exact available_cons _ hd0
            · exact available_cons _ (hs0 v (by simp [hv]))
      have hsup1 : supply false (combine isOr (restrictRows f1 c) (restrictRows f1 d) :: bank1)
          ((comb op c d :: kept ka c (kept kb d rest)).map (restrictRows f1)) := by
        intro v hv
        simp only [List.map_cons, List.mem_cons] at hv
        rcases hv with rfl | hv
        · rw [restrict_comb, heq1]; exact Or.inl (by simp)
        · rw [restrict_kept, restrict_kept] at hv
          rcases mem_kept hv with rfl | hv
          · exact available_cons _ hc1
          · rcases mem_kept hv with rfl | hv
            · exact available_cons _ hd1
            · exact available_cons _ (hs1 v (by simp [hv]))
      have hih := ih ha_next hq0 hsup0 hq1 hsup1
      omega

theorem mtop_S0 : SliceN false stop_R stop_T (0xffffffff00000000ffffffff, 8, [0, 1, 2, 3, 4]) :=
  mkSlice (w:=0) stop_B t50_m_B t50_m_L (by decide +kernel)
theorem mtop_S1 : SliceN false stop_R stop_T (0xffffffff00000000ffffffff00000000, 8, [0, 1, 2, 3, 4]) :=
  mkSlice (w:=32) stop_B t51_B t51_L (by decide +kernel)

def target : (Fin 6 → Bool) → Bool :=
  fun x : Fin 6 → Bool => (16755827685241956480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def graph : Sig := W stop_T
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList, List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = target (sample r) := by
  unfold target
  decide +kernel

theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graph := by
  apply bit_ext
  intro r
  rw [theTable r, ←correct (sample r), Circuit.eval, Circuit.wires, sampled r]
  have e : (execute C.gates theInputs).map (bit r) =
      C.gates.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)])
        (theInputs.map (bit r)) :=
    execute_bits C.gates r theInputs (fun g hg => (h g hg).1)
  rw [←e]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (execute C.gates theInputs)[C.output]? with
  | none => exact bit_zero r
  | some a => rfl

theorem physical (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have goalEq := theEval C legal correct
  have out := get_rep (u:=u) (execute C.gates theInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W stop_T) = false
    have := b.plain
    unfold plainWord at this
    simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=u) C.gates theInputs legal mono graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩

theorem excludes {u : Bool} {L : Nat} (low : LowN u [0, 1, 2, 3, 4, 5] stop_T L) :
    ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega

theorem excludes_mono : ∀ k, k < 10 → ¬Live false graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨⟨f0, roots0, dom0, cov0, nc0, hl0⟩, _⟩ := mtop_S0
  obtain ⟨⟨f1, roots1, dom1, cov1, nc1, hl1⟩, _⟩ := mtop_S1
  have ha0 : restrictRows f0 (observe (W (xN 5))) = fun _ => false := by
    apply masked_zero dom0
    decide +kernel
  have ha1 : restrictRows f1 (observe (W (xN 5))) = fun _ => true := by
    apply masked_one dom1
    decide +kernel
  have hmem : observe (W (xN 5)) ∈ theInputs.map observe := by
    apply List.mem_map_of_mem
    unfold theInputs rootsW
    simp
  have hsup0 : supply false (roots0.map observe) ((theInputs.map observe).map (restrictRows f0)) := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
    exact cov0 a ha
  have hsup1 : supply false (roots1.map observe) ((theInputs.map observe).map (restrictRows f1)) := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
    exact cov1 a ha
  have hbd := two_gate_elim ha0 ha1 nc0 nc1 hl0 hl1 steps hmem Reach.start hsup0 Reach.start hsup1
  dsimp at hbd
  omega

theorem tooSmall (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target 9) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  have hs' : C.gates.length ≤ 9 := hs
  by_cases mono : ∀ g ∈ C.gates, isNot g = false
  · obtain ⟨k, hk, run⟩ := physical false C legal (fun _ => mono) correct
    have le := List.countP_le_length (p := fun g => !isNot g) (l := C.gates)
    exact excludes_mono k (by omega) run
  · push Not at mono
    obtain ⟨g, hg, hop⟩ := mono
    have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
      rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
      · exact h
      · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
        simp [hop] at eq
    obtain ⟨k, hk, run⟩ := physical true C legal (by simp) correct
    exact excludes (u:=true) (L:=9) stop_L k (by omega) run

def tableWitness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [4, 5]⟩,
    ⟨.or, [6, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 12]⟩,
    ⟨.and, [7, 13]⟩, ⟨.or, [11, 14]⟩], 15⟩

set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 := by
  refine ⟨tableWitness, by simp [PEqualNP.MetaComplexity.FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 10 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  exact tooSmall ⟨C, legal, by omega, eval⟩

end Seed

theorem Seed : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16755827685241956480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16755827685241956480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨Seed.upper, Seed.lower⟩
end Donor0

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target (x : Fin 7 → Bool) : Bool := (((4294963200 * 2^48 + 263884938202112) * 2^48 + 0) : ℕ).testBit (tableIndex x)
def order (i : Fin 7) : Fin 7 := ([0, 1, 6, 2, 3, 4, 5] : List (Fin 7)).getD i.val 0
def renamed (x : Fin 7 → Bool) := target (x ∘ order)
def row (n a : ℕ) (i : Fin n) := a.testBit i.val
def witness : Circuit := ⟨[⟨.and, [3,6]⟩, ⟨.and, [0,1]⟩, ⟨.or, [5,4]⟩, ⟨.or, [8,9]⟩, ⟨.and, [7,10]⟩, ⟨.and, [2,11]⟩, ⟨.and, [4,5]⟩, ⟨.and, [3,1]⟩, ⟨.or, [14,6]⟩, ⟨.and, [13,15]⟩, ⟨.or, [12,16]⟩],17⟩
theorem upper : HasCircuitSize 7 target 11 := by
  exact ⟨witness,by simp [witness,FanInTwo],by decide,by decide +kernel⟩

def index1 (i : Fin 6) : Fin 6 := ([5, 4, 1, 2, 3, 0] : List (Fin 6)).getD i.val 0
theorem floor1 (s : ℕ) (build : HasCircuitSize 6 (fun x => renamed (Fin.snoc x true)) s) : 10 ≤ s := by
  have moved:=Lift.relabel_size index1 (fun x => renamed (Fin.snoc x true)) s build
  have agrees : ∀ x : Fin 6 → Bool, renamed (Fin.snoc (x ∘ index1) true) = (16755827685241956480 : ℕ).testBit (tableIndex x) := by decide +kernel
  rw [show (fun x => renamed (Fin.snoc (x ∘ index1) true)) = (fun x => (16755827685241956480 : ℕ).testBit (tableIndex x)) from funext agrees] at moved
  exact Donor0.Seed.2 s moved

theorem lower (s : ℕ) (build : HasCircuitSize 7 target s) : 11 ≤ s := by
  have permuted:=Lift.relabel_size order target s build

  obtain ⟨t,smaller,sub⟩:=Lift.gate_elim_one 6 renamed true s ⟨row 7 39,by decide +kernel⟩
    ⟨row 6 0,row 6 30,by decide +kernel⟩ permuted
  have floor:=floor1 t sub
  omega

end PEqualNP.Outside.V_meta_104804__k11

open PEqualNP.Outside.V_meta_104804__k11 in
theorem PEqualNP.Outside.V_meta_104804__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282042476661811871380197268019740672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282042476661811871380197268019740672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  exact ⟨upper,lower⟩
