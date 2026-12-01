import PEqualNP.Defs
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.V_meta_97396__k11
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x333577757775777) 64) 0x33f57ff5f7f5fff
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

def rowVec (n r : Nat) : Fin n → Bool :=
  fun j => r.testBit j.val

def insertBit {n : Nat} (i : Fin (n + 1)) (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun j =>
    if h1 : j.val < i.val then x ⟨j.val, by omega⟩
    else if h2 : j.val = i.val then b
    else x ⟨j.val - 1, by omega⟩

inductive SVal where
  | c (b : Bool)
  | w (idx : Nat)

def SVal.eval (ws : List Bool) : SVal → Bool
  | SVal.c b => b
  | SVal.w idx => ws.getD idx false

def svGet (mp : List SVal) (k : Nat) : SVal :=
  mp.getD k (SVal.c false)

def initMap (n : Nat) (i : Fin (n + 1)) (b : Bool) : List SVal :=
  List.ofFn fun j : Fin (n + 1) =>
    if j.val < i.val then SVal.w j.val
    else if j.val = i.val then SVal.c b
    else SVal.w (j.val - 1)

def stepAnd2 (a1 a2 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1, a2 with
  | SVal.c false, _ => (SVal.c false, none)
  | _, SVal.c false => (SVal.c false, none)
  | SVal.c true, v => (v, none)
  | v, SVal.c true => (v, none)
  | SVal.w i1, SVal.w i2 => (SVal.w nextW, some ⟨GateOp.and, [i1, i2]⟩)

def stepOr2 (a1 a2 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1, a2 with
  | SVal.c true, _ => (SVal.c true, none)
  | _, SVal.c true => (SVal.c true, none)
  | SVal.c false, v => (v, none)
  | v, SVal.c false => (v, none)
  | SVal.w i1, SVal.w i2 => (SVal.w nextW, some ⟨GateOp.or, [i1, i2]⟩)

def stepNot1 (a1 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1 with
  | SVal.c v => (SVal.c (!v), none)
  | SVal.w i1 => (SVal.w nextW, some ⟨GateOp.not, [i1]⟩)

def stepGate (g : Gate) (mp : List SVal) (nextW : Nat) : SVal × Option Gate :=
  match g.op, g.inputs with
  | GateOp.and, [] => (SVal.c true, none)
  | GateOp.and, [k1] => (svGet mp k1, none)
  | GateOp.and, [k1, k2] => stepAnd2 (svGet mp k1) (svGet mp k2) nextW
  | GateOp.or, [] => (SVal.c false, none)
  | GateOp.or, [k1] => (svGet mp k1, none)
  | GateOp.or, [k1, k2] => stepOr2 (svGet mp k1) (svGet mp k2) nextW
  | GateOp.not, [] => (SVal.c true, none)
  | GateOp.not, k1 :: _ => stepNot1 (svGet mp k1) nextW
  | _, _ => (SVal.c false, none)

def reduceGates : Nat → List Gate → List SVal → List SVal × List Gate
  | _, [], mp => (mp, [])
  | nextW, g :: gs, mp =>
    let res := stepGate g mp nextW
    match res.2 with
    | none => reduceGates nextW gs (mp ++ [res.1])
    | some g' =>
      let recRes := reduceGates (nextW + 1) gs (mp ++ [res.1])
      (recRes.1, g' :: recRes.2)

def foldWires (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private theorem getD_append_lt {α : Type} (xs : List α) (y d : α) (k : Nat) (hk : k < xs.length) :
    (xs ++ [y]).getD k d = xs.getD k d := by
  induction xs generalizing k with
  | nil => contradiction
  | cons a xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k (Nat.succ_lt_succ_iff.mp hk)

private theorem getD_append_eq {α : Type} (xs : List α) (y d : α) :
    (xs ++ [y]).getD xs.length d = y := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

private theorem getD_append_gt {α : Type} (xs : List α) (y d : α) (k : Nat) (hk : xs.length < k) :
    (xs ++ [y]).getD k d = d := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => contradiction
    | succ k => rfl
  | cons a xs ih =>
    cases k with
    | zero => contradiction
    | succ k => exact ih k (Nat.succ_lt_succ_iff.mp hk)

private theorem svGet_append_lt (mp : List SVal) (sv : SVal) (k : Nat) (hk : k < mp.length) :
    svGet (mp ++ [sv]) k = svGet mp k := getD_append_lt mp sv (SVal.c false) k hk

private theorem svGet_append_eq (mp : List SVal) (sv : SVal) :
    svGet (mp ++ [sv]) mp.length = sv := getD_append_eq mp sv (SVal.c false)

private theorem svGet_append_gt (mp : List SVal) (sv : SVal) (k : Nat) (hk : mp.length < k) :
    svGet (mp ++ [sv]) k = SVal.c false := getD_append_gt mp sv (SVal.c false) k hk

private theorem eval_sval_append (ws : List Bool) (v : Bool) (sv : SVal)
    (hlt : ∀ idx, sv = SVal.w idx → idx < ws.length) :
    SVal.eval (ws ++ [v]) sv = SVal.eval ws sv := by
  cases sv with
  | c b => rfl
  | w idx => exact getD_append_lt ws v false idx (hlt idx rfl)

private theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (d : α) (k : Nat) (hk : k < n) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

private theorem getD_ofFn_ge {α : Type} {n : Nat} (f : Fin n → α) (d : α) (k : Nat) (hk : n ≤ k) :
    (List.ofFn f).getD k d = d := by
  rw [List.getD_eq_default]
  simpa using hk

private theorem stepAnd2_spec (a1 a2 : SVal) (nextW : Nat) (wSmall : List Bool)
    (h1 : ∀ idx, a1 = SVal.w idx → idx < nextW)
    (h2 : ∀ idx, a2 = SVal.w idx → idx < nextW) :
    match (stepAnd2 a1 a2 nextW).2 with
    | none => (SVal.eval wSmall a1 && SVal.eval wSmall a2) = SVal.eval wSmall (stepAnd2 a1 a2 nextW).1 ∧
              (∀ idx, (stepAnd2 a1 a2 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepAnd2 a1 a2 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (SVal.eval wSmall a1 && SVal.eval wSmall a2) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 =>
    cases b1 with
    | false => simp [stepAnd2, SVal.eval]
    | true =>
      cases a2 with
      | c b2 => cases b2 <;> simp [stepAnd2, SVal.eval]
      | w i2 => exact ⟨by simp [stepAnd2, SVal.eval], fun idx hx => by simp [stepAnd2] at hx; subst hx; exact h2 i2 rfl⟩
  | w i1 =>
    cases a2 with
    | c b2 =>
      cases b2 with
      | false => simp [stepAnd2, SVal.eval]
      | true => exact ⟨by simp [stepAnd2, SVal.eval], fun idx hx => by simp [stepAnd2] at hx; subst hx; exact h1 i1 rfl⟩
    | w i2 => simp [stepAnd2, SVal.eval, GateOp.eval]

private theorem stepOr2_spec (a1 a2 : SVal) (nextW : Nat) (wSmall : List Bool)
    (h1 : ∀ idx, a1 = SVal.w idx → idx < nextW)
    (h2 : ∀ idx, a2 = SVal.w idx → idx < nextW) :
    match (stepOr2 a1 a2 nextW).2 with
    | none => (SVal.eval wSmall a1 || SVal.eval wSmall a2) = SVal.eval wSmall (stepOr2 a1 a2 nextW).1 ∧
              (∀ idx, (stepOr2 a1 a2 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepOr2 a1 a2 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (SVal.eval wSmall a1 || SVal.eval wSmall a2) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 =>
    cases b1 with
    | true => simp [stepOr2, SVal.eval]
    | false =>
      cases a2 with
      | c b2 => cases b2 <;> simp [stepOr2, SVal.eval]
      | w i2 => exact ⟨by simp [stepOr2, SVal.eval], fun idx hx => by simp [stepOr2] at hx; subst hx; exact h2 i2 rfl⟩
  | w i1 =>
    cases a2 with
    | c b2 =>
      cases b2 with
      | true => simp [stepOr2, SVal.eval]
      | false => exact ⟨by simp [stepOr2, SVal.eval], fun idx hx => by simp [stepOr2] at hx; subst hx; exact h1 i1 rfl⟩
    | w i2 => simp [stepOr2, SVal.eval, GateOp.eval]

private theorem stepNot1_spec (a1 : SVal) (nextW : Nat) (wSmall : List Bool) :
    match (stepNot1 a1 nextW).2 with
    | none => (!(SVal.eval wSmall a1)) = SVal.eval wSmall (stepNot1 a1 nextW).1 ∧
              (∀ idx, (stepNot1 a1 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepNot1 a1 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (!(SVal.eval wSmall a1)) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 => simp [stepNot1, SVal.eval]
  | w i1 => simp [stepNot1, SVal.eval, GateOp.eval]

private theorem stepGate_spec (g : Gate) (mp : List SVal) (nextW : Nat) (wBig wSmall : List Bool)
    (hwS : wSmall.length = nextW)
    (hlt : ∀ sv ∈ mp, ∀ idx, sv = SVal.w idx → idx < nextW)
    (hmap : ∀ k, wBig.getD k false = SVal.eval wSmall (svGet mp k))
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (match (stepGate g mp nextW).2 with
    | none =>
      g.op.eval (g.inputs.map fun i => wBig.getD i false) = SVal.eval wSmall (stepGate g mp nextW).1 ∧
      (∀ idx, (stepGate g mp nextW).1 = SVal.w idx → idx < nextW)
    | some g' =>
      (stepGate g mp nextW).1 = SVal.w nextW ∧
      (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
      g.op.eval (g.inputs.map fun i => wBig.getD i false) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false)) := by
  have hlt_svGet : ∀ k idx, svGet mp k = SVal.w idx → idx < nextW := by
    intro k idx hk
    unfold svGet at hk
    by_cases hkl : k < mp.length
    · rw [List.getD_eq_getElem _ _ hkl] at hk
      exact hlt _ (List.getElem_mem hkl) idx hk
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hkl)] at hk
      cases hk
  rcases g with ⟨op, inputs⟩
  rcases hop with ⟨hop_mem, hin_len⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_mem
  rcases hop_mem with rfl | rfl | rfl
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
      exact ⟨hmap k1, hlt_svGet k1⟩
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
      rw [hmap k1, hmap k2]
      exact stepAnd2_spec (svGet mp k1) (svGet mp k2) nextW wSmall (hlt_svGet k1) (hlt_svGet k2)
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
      exact ⟨hmap k1, hlt_svGet k1⟩
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
      rw [hmap k1, hmap k2]
      exact stepOr2_spec (svGet mp k1) (svGet mp k2) nextW wSmall (hlt_svGet k1) (hlt_svGet k2)
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, rest⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · change (match (stepNot1 (svGet mp k1) nextW).2 with
        | none => (!(wBig.getD k1 false)) = SVal.eval wSmall (stepNot1 (svGet mp k1) nextW).1 ∧
                  ∀ (idx : ℕ), (stepNot1 (svGet mp k1) nextW).1 = SVal.w idx → idx < nextW
        | some g' => (stepNot1 (svGet mp k1) nextW).1 = SVal.w nextW ∧
                  (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                  (!(wBig.getD k1 false)) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false))
      rw [hmap k1]
      exact stepNot1_spec (svGet mp k1) nextW wSmall

private theorem reduceGates_inv (gs : List Gate) (nextW : Nat) (mp : List SVal) (wBig wSmall : List Bool)
    (hwB : wBig.length = mp.length)
    (hwS : wSmall.length = nextW)
    (hlt : ∀ sv ∈ mp, ∀ idx, sv = SVal.w idx → idx < nextW)
    (hmap : ∀ k, wBig.getD k false = SVal.eval wSmall (svGet mp k))
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    let res := reduceGates nextW gs mp
    res.2.length ≤ gs.length ∧
    (∀ g' ∈ res.2, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
    (∀ k, (foldWires gs wBig).getD k false = SVal.eval (foldWires res.2 wSmall) (svGet res.1 k)) := by
  induction gs generalizing nextW mp wBig wSmall with
  | nil =>
    exact ⟨Nat.le_refl 0, fun _ h => False.elim (List.not_mem_nil h), hmap⟩
  | cons g gs ih =>
    have hg := hfan g List.mem_cons_self
    have hgs : ∀ g0 ∈ gs, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 :=
      fun g0 h0 => hfan g0 (List.mem_cons_of_mem _ h0)
    have hspec := stepGate_spec g mp nextW wBig wSmall hwS hlt hmap hg
    set vBig := g.op.eval (g.inputs.map fun i => wBig.getD i false)
    have hwB' : (wBig ++ [vBig]).length = (mp ++ [(stepGate g mp nextW).1]).length := by
      simp [hwB]
    simp only [reduceGates, foldWires, List.foldl_cons]
    cases hopt : (stepGate g mp nextW).2 with
    | none =>
      rw [hopt] at hspec
      have hres1 : ∀ idx, (stepGate g mp nextW).1 = SVal.w idx → idx < nextW := hspec.2
      have hlt' : ∀ sv ∈ mp ++ [(stepGate g mp nextW).1], ∀ idx, sv = SVal.w idx → idx < nextW := by
        intro sv hsv idx hidx
        rcases List.mem_append.mp hsv with h | h
        · exact hlt sv h idx hidx
        · simp only [List.mem_singleton] at h
          subst h
          exact hres1 idx hidx
      have hmap' : ∀ k, (wBig ++ [vBig]).getD k false = SVal.eval wSmall (svGet (mp ++ [(stepGate g mp nextW).1]) k) := by
        intro k
        by_cases hk1 : k < wBig.length
        · have hk1m : k < mp.length := hwB ▸ hk1
          rw [getD_append_lt wBig vBig false k hk1, svGet_append_lt mp _ k hk1m]
          exact hmap k
        · by_cases hk2 : k = wBig.length
          · subst hk2
            rw [getD_append_eq, hwB, svGet_append_eq]
            exact hspec.1
          · have hkgt : wBig.length < k := by omega
            have hkmgt : mp.length < k := hwB ▸ hkgt
            rw [getD_append_gt wBig vBig false k hkgt, svGet_append_gt mp _ k hkmgt]
            rfl
      have hrec := ih nextW (mp ++ [(stepGate g mp nextW).1]) (wBig ++ [vBig]) wSmall hwB' hwS hlt' hmap' hgs
      refine ⟨Nat.le_trans hrec.1 (Nat.le_succ _), hrec.2.1, hrec.2.2⟩
    | some g' =>
      rw [hopt] at hspec
      have hres1 : (stepGate g mp nextW).1 = SVal.w nextW := hspec.1
      have hg' : g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2 := hspec.2.1
      have hev : vBig = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := hspec.2.2
      set vSmall := g'.op.eval (g'.inputs.map fun i => wSmall.getD i false)
      have hwS' : (wSmall ++ [vSmall]).length = nextW + 1 := by simp [hwS]
      have hlt' : ∀ sv ∈ mp ++ [(stepGate g mp nextW).1], ∀ idx, sv = SVal.w idx → idx < nextW + 1 := by
        intro sv hsv idx hidx
        rcases List.mem_append.mp hsv with h | h
        · exact Nat.lt_trans (hlt sv h idx hidx) (Nat.lt_succ_self _)
        · simp only [List.mem_singleton] at h
          rw [h, hres1] at hidx
          injection hidx with heq
          omega
      have hmap' : ∀ k, (wBig ++ [vBig]).getD k false = SVal.eval (wSmall ++ [vSmall]) (svGet (mp ++ [(stepGate g mp nextW).1]) k) := by
        intro k
        by_cases hk1 : k < wBig.length
        · have hk1m : k < mp.length := hwB ▸ hk1
          rw [getD_append_lt wBig vBig false k hk1, svGet_append_lt mp _ k hk1m]
          have hsub : ∀ idx, svGet mp k = SVal.w idx → idx < wSmall.length := by
            intro idx hidx
            unfold svGet at hidx
            rw [List.getD_eq_getElem _ _ hk1m] at hidx
            exact hwS ▸ hlt _ (List.getElem_mem hk1m) idx hidx
          rw [eval_sval_append wSmall vSmall (svGet mp k) hsub]
          exact hmap k
        · by_cases hk2 : k = wBig.length
          · subst hk2
            rw [getD_append_eq, hwB, svGet_append_eq, hres1, SVal.eval, ← hwS, getD_append_eq]
            exact hev
          · have hkgt : wBig.length < k := by omega
            have hkmgt : mp.length < k := hwB ▸ hkgt
            rw [getD_append_gt wBig vBig false k hkgt, svGet_append_gt mp _ k hkmgt]
            rfl
      have hrec := ih (nextW + 1) (mp ++ [(stepGate g mp nextW).1]) (wBig ++ [vBig]) (wSmall ++ [vSmall]) hwB' hwS' hlt' hmap' hgs
      refine ⟨Nat.succ_le_succ hrec.1, ?_, ?_⟩
      · intro g0 hg0
        rcases List.mem_cons.mp hg0 with rfl | hmem
        · exact hg'
        · exact hrec.2.1 g0 hmem
      · intro k
        have hk_eq := hrec.2.2 k
        simp only [foldWires, List.foldl_cons, vBig, vSmall] at hk_eq ⊢
        exact hk_eq

private theorem stepGate_eq_indep (g : Gate) (mp : List SVal) (nextW : Nat) (w0 w1 : List Bool) (g' : Gate)
    (hsome : (stepGate g mp nextW).2 = some g')
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (heq : ∀ k, (∃ idx, svGet mp k = SVal.w idx) → w0.getD k false = w1.getD k false) :
    g.op.eval (g.inputs.map fun i => w0.getD i false) = g.op.eval (g.inputs.map fun i => w1.getD i false) := by
  rcases g with ⟨op, inputs⟩
  rcases hop with ⟨hop_mem, hin_len⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_mem
  rcases hop_mem with rfl | rfl | rfl
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate] at hsome
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 =>
        cases b1 with
        | false => simp [stepAnd2, hsv1] at hsome
        | true => cases hsv2 : svGet mp k2 with
          | c b2 => cases b2 <;> simp [stepAnd2, hsv1, hsv2] at hsome
          | w i2 => simp [stepAnd2, hsv1, hsv2] at hsome
      | w i1 =>
        cases hsv2 : svGet mp k2 with
        | c b2 => cases b2 <;> simp [stepAnd2, hsv1, hsv2] at hsome
        | w i2 =>
          have e1 := heq k1 ⟨i1, hsv1⟩
          have e2 := heq k2 ⟨i2, hsv2⟩
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
          rw [e1, e2]
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate] at hsome
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 =>
        cases b1 with
        | true => simp [stepOr2, hsv1] at hsome
        | false => cases hsv2 : svGet mp k2 with
          | c b2 => cases b2 <;> simp [stepOr2, hsv1, hsv2] at hsome
          | w i2 => simp [stepOr2, hsv1, hsv2] at hsome
      | w i1 =>
        cases hsv2 : svGet mp k2 with
        | c b2 => cases b2 <;> simp [stepOr2, hsv1, hsv2] at hsome
        | w i2 =>
          have e1 := heq k1 ⟨i1, hsv1⟩
          have e2 := heq k2 ⟨i2, hsv2⟩
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
          rw [e1, e2]
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, rest⟩
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 => simp [stepNot1, hsv1] at hsome
      | w i1 =>
        have e1 := heq k1 ⟨i1, hsv1⟩
        change (!(w0.getD k1 false)) = (!(w1.getD k1 false))
        rw [e1]

private theorem reduceGates_len_le (nextW : Nat) (gs : List Gate) (mp : List SVal) :
    (reduceGates nextW gs mp).2.length ≤ gs.length := by
  induction gs generalizing nextW mp with
  | nil => exact Nat.le_refl 0
  | cons g gs ih =>
    simp only [reduceGates]
    cases (stepGate g mp nextW).2 with
    | none => exact Nat.le_trans (ih _ _) (Nat.le_succ _)
    | some _ => exact Nat.succ_le_succ (ih _ _)

private theorem reduceGates_eq_len_indep (gs : List Gate) (nextW : Nat) (mp : List SVal) (w0 w1 : List Bool)
    (hlen : (reduceGates nextW gs mp).2.length = gs.length)
    (hw0 : w0.length = mp.length)
    (hw1 : w1.length = mp.length)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (heq : ∀ k, (∃ idx, svGet mp k = SVal.w idx) → w0.getD k false = w1.getD k false) :
    (∀ k, (∃ idx, svGet (reduceGates nextW gs mp).1 k = SVal.w idx) →
      (foldWires gs w0).getD k false = (foldWires gs w1).getD k false) := by
  induction gs generalizing nextW mp w0 w1 with
  | nil => exact heq
  | cons g gs ih =>
    have hg := hfan g List.mem_cons_self
    have hgs : ∀ g0 ∈ gs, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 :=
      fun g0 h0 => hfan g0 (List.mem_cons_of_mem _ h0)
    simp only [reduceGates] at hlen ⊢
    cases hopt : (stepGate g mp nextW).2 with
    | none =>
      exfalso
      simp only [hopt] at hlen
      have hle := reduceGates_len_le nextW gs (mp ++ [(stepGate g mp nextW).1])
      simp only [List.length_cons] at hlen
      omega
    | some g' =>
      simp only [hopt, List.length_cons, Nat.succ.injEq] at hlen
      have hv : g.op.eval (g.inputs.map fun i => w0.getD i false) =
          g.op.eval (g.inputs.map fun i => w1.getD i false) :=
        stepGate_eq_indep g mp nextW w0 w1 g' hopt hg heq
      set v0 := g.op.eval (g.inputs.map fun i => w0.getD i false)
      have hw0' : (w0 ++ [v0]).length = (mp ++ [(stepGate g mp nextW).1]).length := by simp [hw0]
      have hw1' : (w1 ++ [v0]).length = (mp ++ [(stepGate g mp nextW).1]).length := by simp [hw1]
      have heq' : ∀ k, (∃ idx, svGet (mp ++ [(stepGate g mp nextW).1]) k = SVal.w idx) →
          (w0 ++ [v0]).getD k false = (w1 ++ [v0]).getD k false := by
        intro k ⟨idx, hidx⟩
        by_cases hk1 : k < mp.length
        · have hk10 : k < w0.length := hw0 ▸ hk1
          have hk11 : k < w1.length := hw1 ▸ hk1
          rw [svGet_append_lt mp _ k hk1] at hidx
          rw [getD_append_lt w0 v0 false k hk10, getD_append_lt w1 v0 false k hk11]
          exact heq k ⟨idx, hidx⟩
        · by_cases hk2 : k = mp.length
          · subst hk2
            rw [← hw0, getD_append_eq, hw0, ← hw1, getD_append_eq]
          · have hkgt : mp.length < k := by omega
            rw [svGet_append_gt mp _ k hkgt] at hidx
            cases hidx
      have hrec := ih (nextW + 1) (mp ++ [(stepGate g mp nextW).1]) (w0 ++ [v0]) (w1 ++ [v0]) hlen hw0' hw1' hgs heq'
      intro k hk
      have hk_eq := hrec k hk
      simp only [foldWires, List.foldl_cons, v0, hv] at hk_eq ⊢
      exact hk_eq

theorem essential_drop {n : Nat} (i : Fin (n + 1)) (b : Bool)
    (f : (Fin (n + 1) → Bool) → Bool) (g : (Fin n → Bool) → Bool)
    (h_eq : ∀ x : Fin n → Bool, f (insertBit i b x) = g x)
    (x0 x1 : Fin (n + 1) → Bool)
    (h_diff : ∀ j : Fin (n + 1), j ≠ i → x0 j = x1 j)
    (h_ess : f x0 ≠ f x1)
    (y0 y1 : Fin n → Bool) (h_nc : g y0 ≠ g y1)
    (m : Nat) (h_sub : ∀ t : Nat, HasCircuitSize n g t → m ≤ t) :
    ∀ t : Nat, HasCircuitSize (n + 1) f t → m + 1 ≤ t := by
  rintro t ⟨C, hC, hsz, hev⟩
  set res := reduceGates n C.gates (initMap n i b)
  have hfan : ∀ g0 ∈ C.gates, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 := hC
  have hinit_hlt : ∀ sv ∈ initMap n i b, ∀ idx, sv = SVal.w idx → idx < n := by
    intro sv hsv idx hidx
    simp only [initMap, List.mem_ofFn] at hsv
    rcases hsv with ⟨j, rfl⟩
    by_cases h1 : j.val < i.val <;> by_cases h2 : j.val = i.val <;> simp_all <;> omega
  have hinit_map : ∀ x : Fin n → Bool, ∀ k,
      (List.ofFn (insertBit i b x)).getD k false = SVal.eval (List.ofFn x) (svGet (initMap n i b) k) := by
    intro x k
    by_cases hk : k < n + 1
    · rw [getD_ofFn (insertBit i b x) false k hk]
      unfold svGet initMap
      rw [getD_ofFn _ (SVal.c false) k hk]
      unfold insertBit
      dsimp only
      by_cases h1 : k < i.val
      · simp only [h1, ↓reduceDIte, ↓reduceIte, SVal.eval]
        exact (getD_ofFn x false k (by omega)).symm
      · by_cases h2 : k = i.val
        · simp only [h2, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, SVal.eval]
        · simp only [h1, ↓reduceDIte, h2, ↓reduceIte, SVal.eval]
          exact (getD_ofFn x false (k - 1) (by omega)).symm
    · have hkge : n + 1 ≤ k := Nat.le_of_not_lt hk
      rw [getD_ofFn_ge (insertBit i b x) false k hkge]
      unfold svGet
      have hkge2 : (initMap n i b).length ≤ k := by simp [initMap, hkge]
      rw [List.getD_eq_default _ _ hkge2]
      rfl
  have hinv : ∀ x : Fin n → Bool,
      res.2.length ≤ C.gates.length ∧
      (∀ g' ∈ res.2, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
      (∀ k, (foldWires C.gates (List.ofFn (insertBit i b x))).getD k false =
        SVal.eval (foldWires res.2 (List.ofFn x)) (svGet res.1 k)) :=
    fun x => reduceGates_inv C.gates n (initMap n i b) (List.ofFn (insertBit i b x)) (List.ofFn x)
      (by simp [initMap]) (by simp) hinit_hlt (hinit_map x) hfan
  cases hsvOut : svGet res.1 C.output with
  | c bv =>
    exfalso
    have hy0 : g y0 = bv := by
      have h0 := (hinv y0).2.2 C.output
      rw [hsvOut, SVal.eval] at h0
      rw [← h_eq y0, ← hev (insertBit i b y0)]
      exact h0
    have hy1 : g y1 = bv := by
      have h1 := (hinv y1).2.2 C.output
      rw [hsvOut, SVal.eval] at h1
      rw [← h_eq y1, ← hev (insertBit i b y1)]
      exact h1
    exact h_nc (hy0.trans hy1.symm)
  | w outIdx =>
    have hlt_len : res.2.length < C.gates.length := by
      by_contra hnot
      have hle := (hinv y0).1
      have heq_len : res.2.length = C.gates.length := Nat.le_antisymm hle (Nat.le_of_not_lt hnot)
      have heq01 : ∀ k, (∃ idx, svGet (initMap n i b) k = SVal.w idx) →
          (List.ofFn x0).getD k false = (List.ofFn x1).getD k false := by
        intro k ⟨idx, hidx⟩
        by_cases hk : k < n + 1
        · rw [getD_ofFn x0 false k hk, getD_ofFn x1 false k hk]
          have hne : (⟨k, hk⟩ : Fin (n + 1)) ≠ i := by
            intro heq_fin
            have hki : k = i.val := congrArg Fin.val heq_fin
            unfold svGet initMap at hidx
            rw [getD_ofFn _ (SVal.c false) k hk] at hidx
            dsimp only at hidx
            by_cases h1 : k < i.val <;> simp_all
          exact h_diff ⟨k, hk⟩ hne
        · have hkge : n + 1 ≤ k := Nat.le_of_not_lt hk
          rw [getD_ofFn_ge x0 false k hkge, getD_ofFn_ge x1 false k hkge]
      have h_eq_out := reduceGates_eq_len_indep C.gates n (initMap n i b) (List.ofFn x0) (List.ofFn x1)
        heq_len (by simp [initMap]) (by simp [initMap]) hfan heq01 C.output ⟨outIdx, hsvOut⟩
      have hf0 : f x0 = (foldWires C.gates (List.ofFn x0)).getD C.output false := (hev x0).symm
      have hf1 : f x1 = (foldWires C.gates (List.ofFn x1)).getD C.output false := (hev x1).symm
      exact h_ess (hf0.trans (h_eq_out.trans hf1.symm))
    let C' : Circuit := ⟨res.2, outIdx⟩
    have hC' : FanInTwo C' := (hinv y0).2.1
    have hev' : ∀ x : Fin n → Bool, C'.eval (List.ofFn x) = g x := by
      intro x
      change SVal.eval (foldWires res.2 (List.ofFn x)) (SVal.w outIdx) = g x
      rw [← hsvOut, ← (hinv x).2.2 C.output, ← h_eq x]
      exact hev (insertBit i b x)
    have hm : m ≤ res.2.length := h_sub res.2.length ⟨C', hC', Nat.le_refl _, hev'⟩
    have hszC : C.gates.length ≤ t := hsz
    omega

def fw (c : List Nat) : Nat := List.foldl (fun a x => Nat.lor (Nat.shiftLeft a 64) x) 0 c
def fT : BFn 7 := fun x => (bigNat_0 : ℕ).testBit (tableIndex x)
def f6 : BFn 6 := fun x => (234002459977015295 : ℕ).testBit (tableIndex x)
set_option maxRecDepth 1000000 in
def rowsT : List ℕ := [13, 15, 23, 29, 31, 43, 45, 47, 23, 43, 54, 55, 58, 59, 13, 15, 23, 29, 31, 45, 54, 55, 60, 61, 13, 15, 29, 43, 45, 47, 58, 59, 60, 61, 23, 54, 55, 58, 60, 62, 43, 54, 58, 59, 60, 62, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 12, 14, 22, 28, 30, 42, 44, 46, 21, 41, 52, 53, 56, 57, 9, 11, 19, 25, 27, 41, 50, 51, 56, 57, 5, 7, 21, 35, 37, 39, 50, 51, 52, 53, 7, 38, 39, 42, 44, 46, 11, 22, 26, 27, 28, 30, 0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 14, 16, 17, 18, 19, 20, 21, 22]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x54928916bfafeb00, 0xffffc916bfafebff], fw [0x99db2fbcea3580b6, 0x2fbcea35bfb6], fw [0xe11c32df37000ddf, 0xfffff2df37ffcddf], fw [0x1e03de000cef2fb, 0xfffffde3ffcef2fb], fw [0xfe003e03c4f73d1c, 0x3effc4f73d1c], fw [0xfbf8f83ee0, 0x3ffbf8f83ee0]]
def NN : ℕ → ℕ
  | 4 => 1
  | 5 => 134
  | 6 => 854
  | 7 => 790
  | 8 => 49
  | 9 => 1
  | _ => 0
set_option maxRecDepth 1000000 in
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff04efc9]]
set_option maxRecDepth 1000000 in
def HTl5 : List ℕ := [fw [0x692d43f66701b027, 0x666bbbc1659d4936, 0x6269f89161e1bafa, 0x60c5a7915ff9912e, 0x5e4176f65e34c7b7, 0x5d86fdb25cd93c1d, 0x59ba03cb57a6ae62, 0x5659cabd54780073, 0x52e3953352cc2634, 0x50dfe7914eca1a3a, 0x4998d06f498ac474, 0x466f05a243edef68, 0x43ac682c41dad8d3, 0x41aa3aa74108cd45, 0x40efd9e53f4afffd, 0x3b1c631e3abd7b0e, 0x38c94ce337b5750d, 0x367d4d3832f76039, 0x31c98d59305cdae8, 0x2d4426782c6b7dbb, 0x2b88ae412a9596e1, 0x2a6779432983e2e2, 0x25c1b9bf24b35d94, 0x244eaa18208973ac, 0x1f8b4e711e90a14d, 0x1d36e5021d283e0f, 0x171ceced1707e06e, 0x135503bb105937c6, 0xee5bb4c0df6535a, 0xd7bf90c09a56bb5, 0x92089f206d61490, 0x619734f05d7e612], fw [0xf0cc6a1beefb7d9b, 0xeb42cc14e9f0c0eb, 0xe485294edfc6a76e, 0xdc3db691da9b3c7e, 0xd8b5b4f4d782d45e, 0xd744dadbd5be6daf, 0xd4a1059bd2bd1525, 0xd2342470d0a6b08d, 0xcd49f194cc3da3c5, 0xcbb75e1dca75d492, 0xc6cde255c38d9d0c, 0xc23dc61bc036101b, 0xbf6e9d7cbf0255d8, 0xbacfc9eeb97901b5, 0xb880de3bb86690ed, 0xb5ab7c12b52ed905, 0xb2fcac0ab14a43c2, 0xa860e445a7854667, 0xa76c4beca691ae9a, 0xa3c2c3389e276fbd, 0x966d28f79469bbde, 0x93021d9c909c363b, 0x8f51b14285e317ec, 0x82b0efcb823c5928, 0x822580ec8215118e, 0x811b349f7fe4840d, 0x7f0b285e7e57fb49, 0x7caa7b067c28b9ea, 0x78b0f5c277d7c662, 0x751142ed72e10c9a, 0x6f394efc6e273f7c, 0x6bb6896a696aced9], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff2ebe30f9be09f7, 0xf8a54eeaf61bf57d, 0xf365fdc6f0d5a8d2]]
set_option maxRecDepth 1000000 in
def HTl6 : List ℕ := [fw [0x159de31714b11174, 0x14a81eef14180645, 0x13e0f77213d142fd, 0x13892b6f12cfcde7, 0x12784365121fd87a, 0x11b42be6118a7790, 0x115f1e7010f75c3b, 0x10a03a19105ad280, 0x10409ca60fd631c2, 0xf548cc00ee2b412, 0xed648a30ecdc02b, 0xeb88b100e499688, 0xdf18a8f0dea4089, 0xdd2f3130d901033, 0xcc79edd0cc06a9b, 0xbcfc7460b4f3243, 0xab877680a9b5e48, 0xa40b4e90a1ea50b, 0x9f6f6ff09a73430, 0x9a0e7d9097e23f9, 0x96db79208f039d5, 0x84ffd64077308a2, 0x7514d2d06acf4d0, 0x5e901c005c4be38, 0x58f4ee405691344, 0x4c89cc504643ca5, 0x40934f104080197, 0x3a5619f031a2433, 0x2d0cb2f02a615b9, 0x17d308d016b05f2, 0x111afb000f3e37e, 0xa92772002cbdd7], fw [0x27cb69692759901d, 0x27542d35272d3991, 0x2712c3b127117668, 0x26abd59d267e33b9, 0x2656d6d0261d8ecb, 0x25608dcd2553d865, 0x24ea675e246bfeb3, 0x244f0fc0242e824d, 0x242e5f5623780394, 0x2376a0882358eb10, 0x22d9289d22a9348c, 0x22a20a182284ae75, 0x224ef296223e20ec, 0x2145ed2620ecf4ae, 0x208d7b992056fdc3, 0x204c20a6202146d4, 0x1ea884d41e90468b, 0x1e7ef24f1e1603b3, 0x1d8ba4f21d23bb75, 0x1b4aafba1ab2fde1, 0x1a938c0d1a4a653c, 0x1a39bda419bd88f0, 0x199bd81f19678ef9, 0x192bcd4d19274b37, 0x1909bf9e190966ae, 0x187c1a4f187508f9, 0x1823f98517f42fe6, 0x1772f07617408780, 0x165f884a16566959, 0x1625b1641609d6ee, 0x1606cb6f15f29605, 0x15c3cc1715b49ac4], fw [0x3c989b013c888c7b, 0x3c6ee49e3c688d9f, 0x3c0f61ef3b538fc7, 0x3b2646ad39c77caa, 0x39b926b339b0f803, 0x393d1ba438cb155e, 0x389e80ca389831a5, 0x383e988d383a78df, 0x37bc02c037080b79, 0x36bbed8135f62468, 0x35d8b69035c87b04, 0x349a6fb2345e4f3e, 0x344cc29e33f4a7f3, 0x33efe95533cdc815, 0x3353dbfd332be1d8, 0x325b644b31ec5163, 0x31c4698531b57bf4, 0x31856acf31741e08, 0x310127b0305b2658, 0x30268585302263b2, 0x2fe7ff7a2f5a3939, 0x2ef9e7732eeb26f8, 0x2eb1ef9d2eade8c3, 0x2de83fe42dd95253, 0x2d9449b12d8be58b, 0x2d148cb02cc00d6e, 0x2c9caa4c2c682405, 0x2ba1062f2b59a909, 0x2b3d0eec2b1ca1b1, 0x2b0963322af97314, 0x2ad5c5fc2a8aa1a3, 0x29e3a25428c690ff], fw [0x4c9c5b784c914c57, 0x4c0572054bc7c508, 0x4b9e65d84b516528, 0x4b4eeab94b4c7673, 0x4ae6b9414a95598a, 0x4a8a4e9f4a28e8e9, 0x4a1a99c34a103f84, 0x49ef4b36498ac474, 0x494d0855490c2e55, 0x48fd876248d1a54a, 0x48b9acec48294864, 0x47dbe1f547bc3652, 0x4761b5e44720a510, 0x463e702246232305, 0x46132195458d81d5, 0x4512a3ca45113f4b, 0x44f9ea1d445cd001, 0x445cae4a444ac297, 0x4445c16243e00cb1, 0x438c7dae4341aff5, 0x42f4f27142b93bc1, 0x42982d924226494e, 0x4121671a40f3129d, 0x40cfb21a4082d9db, 0x4047b3a33fb39177, 0x3f9fd5aa3f831789, 0x3f4afffd3ef01d46, 0x3ed840de3e1b1b06, 0x3db4b2123d8e51b3, 0x3d83be703d402072, 0x3d30ca3a3cc0e2cf, 0x3cbcb30a3cb7017b], fw [0x6438065963a2aa52, 0x6338ddfa6313ca83, 0x62cffb9562850466, 0x621253c161e8e76f, 0x610f129560a3f4a3, 0x605418c45fc680b1, 0x5f7f3b4e5f320074, 0x5ea209a55e8308c6, 0x5dcea4fb5d85a2c1, 0x5d3c29085d1001fe, 0x5cd93c1d5c993235, 0x5c39cc885bee2deb, 0x5bc001c05aeaa3df, 0x5aab25bf5a5c0b95, 0x5a27fe8d5a1e815c, 0x59493b2c592958b1, 0x5882217c586318fc, 0x5830690c58239230, 0x57978f155729f548, 0x570ca91b569aad23, 0x5682913d5659cabd, 0x5655482355f4bf9a, 0x55c5494255be8df8, 0x557b6e7b55592c35, 0x55251eb654f6824c, 0x5339116152b36c9f, 0x511c7bd050d98e3e, 0x502418184fdd4d4e, 0x4fda5a2e4fa3eea9, 0x4f1eeacb4e667840, 0x4e4df2714e07f3c1, 0x4d24a01c4ce9b178], fw [0x78b233b778ac5aeb, 0x788e0d56783ec77a, 0x7811cf7077ad3b4e, 0x7796fe4b7783e6be, 0x7768cdfe771e76fa, 0x762bc1a775ad1106, 0x759a1a4d7470c49e, 0x73f85fba73e99f1c, 0x73a91451737b592d, 0x736f48ba72630972, 0x723e66cc71c36bef, 0x713c5c2070f18644, 0x70ed8f6e70dcdbbd, 0x70d8a90f6fc58f15, 0x6fadd38a6ef029b4, 0x6eb088746ea9e168, 0x6e40948a6e26a350, 0x6da523d56cd161ba, 0x6c6903786c489fff, 0x6c088fb46be9228d, 0x6be5a2796b8b60ff, 0x6b4decbf6afde13b, 0x6a2801406a11e57c, 0x6a02295769c8fa34, 0x694f01ab68e26806, 0x68deca2b68cf9e8a, 0x6898f4d4688cd9d7, 0x67737a8d676d9ca9, 0x6700129a66aa8be2, 0x65872342657543fc, 0x654e1394650b32c6, 0x64ee001c644b5acd], fw [0x8c1a003e8bd9ce9d, 0x8b382a6b8b2dd6a3, 0x8b2b32e78aefcc6b, 0x8adc152c8ac736c1, 0x8a7cb86089f0ea09, 0x89b0b48b89aac17b, 0x899c67e98979d3b4, 0x8955a4c689251324, 0x8910b700890be6dc, 0x883aee82881470b4, 0x87f2a5be879804ee, 0x8782aa5987280100, 0x86e1556386b31549, 0x867ebfd5867a5f02, 0x8570ce57852997b9, 0x84f2e628848f446a, 0x847e032183bbdb4d, 0x8354423b830a1ce3, 0x82a443a382a01639, 0x82561610822f1410, 0x81b5750d8155fa44, 0x7f9c89e27f5ca372, 0x7f28a3187eed7022, 0x7e42cbf97e41ff33, 0x7e2b76cb7d81c686, 0x7d0a8c247cc0ce3a, 0x7c4f1b017bf3fd77, 0x7bd987977bc9ba40, 0x7b7ae3e87aaa7c2f, 0x79f4304079eb5d95, 0x79cdc8d479b20a3c, 0x79893aa778b4a437], fw [0x9df2bfd49de3566f, 0x9cf00c4a9ceadf92, 0x9c994daa9c018843, 0x9b9af9299b80b759, 0x9b5972e19b4246d5, 0x9b0534089ade90d1, 0x9ad9e57b9ad1ed13, 0x9a9cdfdc9a77583c, 0x99f688af99f4cfbc, 0x99eff91999dc12cf, 0x9960191798b580e8, 0x98b0c7fc98a9b2b4, 0x98a6d0979885e320, 0x98426a9c9810b5b8, 0x97b3b67c976489a5, 0x9738e96296e27857, 0x966b6e3296012e91, 0x95c53e3795c0596b, 0x956b5936952f0aab, 0x951bd9a394dc2d11, 0x93f6983993bd0ecc, 0x93072b9d91e7e0d2, 0x91324de8911fc875, 0x90c91bc390bece57, 0x90a5260f9095efb4, 0x909532e4905b81f6, 0x905455458eed98a6, 0x8e72b17f8e58e201, 0x8e271e958e19a25b, 0x8db809568da71277, 0x8d17506b8ce98200, 0x8cb057918c5214a3], fw [0xb09a5aacaf5a90ec, 0xaf4f559eaf34d920, 0xaf1dc703aec68a3e, 0xaeae21a5ae7b5585, 0xae703d06ae549556, 0xae228208ae0b8371, 0xadd7ade8adab1d8c, 0xaca0d568ac901f62, 0xabc50528ab617109, 0xab06a524aa94d521, 0xaa047106a9c4b303, 0xa94bf3a2a926e3af, 0xa91170a2a8ee5cf9, 0xa8dd25c5a886e949, 0xa853847aa8191f8b, 0xa7d68754a76943d7, 0xa70d155ca6376533, 0xa5de441da4f50bb0, 0xa44f420aa439cefd, 0xa3fcc0fca38d1a36, 0xa376efdaa343722a, 0xa2b3bc87a29f3a5b, 0xa29bc5b8a26621ea, 0xa21056d9a20052f9, 0xa1eadfeca0e68c40, 0xa0b18f02a08e88ee, 0x9f7d28629f1a2f7f, 0x9ec7bcd59eb655ed, 0x9eb3fc6d9e673d9e, 0x9e48333e9e33ac38, 0x9e140ae29e13cc3b, 0x9dfcb5b49df2cadd], fw [0xc0645105c05f8c66, 0xc00cc1f1bfe63344, 0xbfe4a1f7bfdea7ae, 0xbfbcf4edbf91a339, 0xbf5b39e5bf375f33, 0xbea1ac83be911426, 0xbe8fbe1abda388f6, 0xbd59148fbd539dbd, 0xbd3e90a6bcd90f76, 0xbcc1c30cbc3f7198, 0xbc36249ebc309850, 0xbc165773bc11220b, 0xbbe09078bbd1a2e7, 0xbaf67cd2baf29782, 0xba9ec251b9cd024b, 0xb907bf40b8f3ae42, 0xb8dc70b3b8ce1690, 0xb88af8c1b88206e5, 0xb8708578b7dc8eba, 0xb769cc94b71a5331, 0xb6fac7f2b6a95bcf, 0xb670e075b6630580, 0xb5f21eb1b55a64ee, 0xb5258a25b50b1445, 0xb4a14a71b45b3461, 0xb427a6d8b3de5c86, 0xb3cfc391b3bc981f, 0xb38e4db5b35f1fb2, 0xb2f7f979b2e2b7f2, 0xb28a8942b24c66a7, 0xb2226e3db1ee1f99, 0xb1705428b1577936], fw [0xd2ecbdcdd2c75c1a, 0xd2b3f6dbd28fcfcf, 0xd25ef85ed1d85d45, 0xd1419311d0e2cdea, 0xd0921496d05bf3af, 0xd009fae9cee73fdb, 0xcee15373ceae21fb, 0xce108d03cdec422a, 0xcd7b681dcd7724f5, 0xcd5b9c58ccce641a, 0xcc721451cc5dc231, 0xcc5b4e95cc3c7546, 0xcb13f907cad46903, 0xcaaedbe5ca73d4ec, 0xca6b85abca63da96, 0xca3e4c0bca1b0581, 0xc9d68056c99f3e7c, 0xc963fc41c924d61c, 0xc85cf78ac84ae8e8, 0xc824c363c7cc4e30, 0xc792b0f3c7650376, 0xc6582ba2c64d7fde, 0xc630890cc5fdb3e8, 0xc58e3906c502c3d3, 0xc4a7aa04c4174af4, 0xc314b113c2e0cdc5, 0xc2d89500c2569fd2, 0xc245f766c1e195c2, 0xc1cc22b5c1b17d24, 0xc19a08a5c187329f, 0xc16de9f9c1353e30, 0xc1269a32c124326c], fw [0xe74856cee6de672d, 0xe6d16876e584517a, 0xe523a5d0e4e1c886, 0xe494617ce492fdb7, 0xe456278ee452b3ac, 0xe4400a32e419f2fb, 0xe3d95a0fe23b8fe5, 0xe236e5f9e2192307, 0xe1ed6adfe1c870f0, 0xe1470a68e0f57155, 0xe02288fadfd832eb, 0xdfb5e0e0df437c46, 0xdea151afde48eb19, 0xde103f1bdd9d9060, 0xdd844253dc924952, 0xdbb1cf61dba2e1d0, 0xdb42dc50daa6b32e, 0xd9c0159cd89f5579, 0xd8829f33d7cf8d83, 0xd7b84a1dd7634910, 0xd75f6dfed74558e9, 0xd7405841d706ec18, 0xd6c5208dd6ba4370, 0xd62198f8d5ed610e, 0xd5b66a14d55ed12e, 0xd5576eefd51fff81, 0xd51a0ac0d517579d, 0xd4fffdc6d4f6c90e, 0xd4f5f12fd4dc532e, 0xd4cc504ed46d0bfa, 0xd436c0b6d40b7229, 0xd3292b35d2f79aea], fw [0xf960e0d8f95ef518, 0xf93ee6aff92e7be3, 0xf853de1cf812ed18, 0xf7e6cfe6f7c14ac8, 0xf71697d2f6daee17, 0xf6ae0969f6a477f2, 0xf685b288f6852a6b, 0xf6505ce5f5d71393, 0xf57b4f4bf4d83c52, 0xf4b84185f488106c, 0xf4398124f426a501, 0xf40f4fd3f3a83008, 0xf3990fd7f38e80bb, 0xf30d4f97f2fe8ef9, 0xf28e6f74f1d89f8c, 0xf1ad9348f1a99c2e, 0xf0d0e549f0c8f8e4, 0xf0b7c5acf0a87cd7, 0xeef39803ee7c4d46, 0xedd169a7edbed145, 0xed908017ed7d3774, 0xed4ca706ed44f61b, 0xed36979eecf39fd2, 0xecd46bcdeb7df355, 0xeb446965eb15dc71, 0xeb085292ea604d69, 0xea35197fe9707d65, 0xe96edcbde94388cd, 0xe89a0443e87a4980, 0xe8766024e8223fd4, 0xe815cd6ae7a1c9b4, 0xe768d40ee750e715], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffd35473ff8c16ac, 0xff6f93f0ff43064e, 0xff397dceff2ddc17, 0xff1686e9feefbfe4, 0xfee1d628fddabe23, 0xfdbd58a4fdb33e06, 0xfd46077efcb4ca5e, 0xfc106cf6fb139643, 0xfafc373ffaf88f70, 0xf9d5cc4ef9cba3bf, 0xf99fb455f992f1b1]]
set_option maxRecDepth 1000000 in
def HTl7 : List ℕ := [fw [0x187508f9185d43f0, 0x17d4013417380473, 0x16bc84e916813568, 0x1676584b166bc25b, 0x1660e53e15f79ef9, 0x1589d708152a6e18, 0x14b54098141c7fba, 0x13bed0ea139a3d8c, 0x1377134b13290670, 0x11b42be611a2cfcb, 0x109dfccd10467c63, 0xfb09cb70ec1b8cf, 0xebac0eb0e811139, 0xdfd28130de7b506, 0xd1c53c00c8509fa, 0xc13ffa90bd1aabd, 0xbcc33cf0b00b263, 0xae58f2e0a757e10, 0x9f1848f09b55778, 0x9b0e1f609400204, 0x893067607e8bed0, 0x7cba56a07598977, 0x719e62106b1ca4c, 0x6acf4d0058f4ee4, 0x4dd299604b6dcd5, 0x4a965a103fc6010, 0x3c790d703a5619f, 0x38dc4c703753806, 0x2d0cb2f0284dc60, 0x24b9fff01f72fd7, 0x1da5f7501723e93, 0xcd3c0000456c3a], fw [0x2c839c712c2d651b, 0x2ba2e9a62b757dd9, 0x2b41dc6d2ad1a4ac, 0x2a9c380d2a6a1dc0, 0x2a0a41ce2996f47a, 0x2913045d28db1749, 0x2864fa0c2863ec5e, 0x27f6fb8f27d71192, 0x27c3cc3f27b36d2e, 0x27a3840927968ba1, 0x2768d2c726ddfc66, 0x268df41f267e33b9, 0x267ac66625e9eb1c, 0x25512ad0240dcecf, 0x23ba62002398a14f, 0x2301d2c522faa6e0, 0x22a20a1821b2ae2c, 0x21262e05209e6ecb, 0x201263f81fc7d5ea, 0x1f9c875d1f8d8cac, 0x1f8af6141f77d6e8, 0x1eaabbd31df1bab8, 0x1d4a04641caf3db1, 0x1ca140091c52904e, 0x1bfcaec91b72c025, 0x1aa932941a9d985e, 0x1a6505491a037f59, 0x19f42cdd19c8efe5, 0x194d44c5191a3f73, 0x1909bf9e190697b9, 0x1900b27018ec7352, 0x18d456ab18916a39], fw [0x4512a3ca44dad170, 0x44904b0e447d519e, 0x44754f7443a17db7, 0x439670334393fb82, 0x4387547643525ffc, 0x42e26ea442cbe5c9, 0x42bdba4c4231f821, 0x420327a04082d9db, 0x3fb8a2973ea0fa03, 0x3e9b1d7a3d9017e4, 0x3d058f3a3c727ef2, 0x3c688d9f3a983ef7, 0x3a84412139cc4514, 0x3993b7b6397f98c4, 0x38abbdcc38333aed, 0x36d6e1e336a1c19b, 0x365fcf2836349636, 0x35d8340a357154d6, 0x353a5619348c907f, 0x3310327332e88abf, 0x32ddada232b33c64, 0x329dc2b731e5337c, 0x31a7888831856acf, 0x315d4d6f3148fa70, 0x3126a06f30de0252, 0x309734023095ab39, 0x303078a1302e191f, 0x2fcffbc92fa55b03, 0x2eedd2602e7861ae, 0x2e4cb9ad2d9570a0, 0x2d7bc1532d0a72bb, 0x2cc00d6e2caecd4f], fw [0x55193b63550826b7, 0x54e1b57154c2b92c, 0x5482107d53dabf42, 0x534837e35345f870, 0x52674f44523e09ff, 0x5205e35951c5cf5b, 0x51a89689518ed09e, 0x51724cc550f7df58, 0x5057a5b24f69cecf, 0x4f1eeacb4efb9045, 0x4ec8c4634ebf1149, 0x4e8d33674e61e05e, 0x4e21dc4b4e0957ae, 0x4d9c0bb24d2767c9, 0x4ca9aa264c6fb4aa, 0x4c62c4ec4c4f44e5, 0x4beb4c584bc13132, 0x4b7e4c8b4b516528, 0x4b46bcc24b32e662, 0x4affa1ad4afefd3f, 0x4aec9ac24ad45c79, 0x4a45b2aa4a28e8e9, 0x49c3725549c322f7, 0x49aaf406498686d0, 0x48c5010548ac5632, 0x48768b6648683f8f, 0x482e702f47bdc2a4, 0x47b29de7477ef71b, 0x47158f9546e3534a, 0x46be984546a4f85f, 0x45f0168645db849e, 0x4535d01b452b6c31], fw [0x6b5292c26aa59b62, 0x6a2a91bb6a135f92, 0x69f131fe69cc3a16, 0x697c047e68b7a5e6, 0x68acc8c9689f679d, 0x6821acf46818ebe5, 0x67ad7f3e6783dcd0, 0x677fc649677e465b, 0x674c8bd166f1a055, 0x66ad4e01666acac7, 0x663cfd466602ae1b, 0x65c04ddc64fcab1a, 0x649ad4cd64910b48, 0x6413e1e0640fc232, 0x64061e2863657134, 0x62f3b6fb62b3ad8d, 0x6244910b618bd0b3, 0x613a9e3560d80e43, 0x6064d19160339891, 0x5fac53145e4d2f86, 0x5e0b9b7d5d454115, 0x5d435dd75c6c1bc0, 0x5b332db95a0a5f35, 0x59cffb79597da0bb, 0x59291361591b6313, 0x58bf195a585e3a1e, 0x57f7191757978f15, 0x5733aeca56730084, 0x56690aa456554823, 0x56536e7855b34297, 0x5593ffe6555c7b09, 0x555c72a65522fb83], fw [0x7dd95a247daede4c, 0x7d2fdd427d167ffe, 0x7cb50b697c9167a0, 0x7c721ef17c6f0a7b, 0x7bfa461d7bc9ba40, 0x7b7ed67e7b54b805, 0x7b1f4bcd7b0865cc, 0x7ad5f6e57a469aaa, 0x79a13a6279050484, 0x78b4a43778905843, 0x788125e677c896ab, 0x779b069d77902980, 0x77802bf37768cdfe, 0x77592ac37647dbdb, 0x75e588d7759a1a4d, 0x74f590a0741d53b3, 0x73abfe2b73968b1e, 0x7335497b7210c84a, 0x720f48e871ffb53e, 0x71d7224271600f87, 0x70ed8f6e70d12cac, 0x7096a4b770779f68, 0x7063cd78700d4b0c, 0x6f65f2946f16f948, 0x6f09c0b86e331f47, 0x6ddd9cfe6dda9697, 0x6d96ff7d6d95c6a6, 0x6d5db1506d4cae00, 0x6ced0af76c9b75c7, 0x6c93cf876c88f26a, 0x6c088fb46be81a4a, 0x6b7341476b668b30], fw [0x9540f5ea95072909, 0x95025647949e3820, 0x9484b853940dab82, 0x93bd0ecc9377e07f, 0x936d036292af2d69, 0x9285191190c91bc3, 0x90a3b8f990135382, 0x8fb2ecaa8fb0f91d, 0x8edaffa18ec58c94, 0x8eb6ed188ea8ef70, 0x8e2edb0d8d683e66, 0x8cebadeb8cbcbadb, 0x8ca7aa798bc03edd, 0x8b470c1d8ae17a5d, 0x8a9cba898a00122f, 0x8955a4c68926371a, 0x890be6dc87f3bd36, 0x879804ee877e8fb6, 0x874f854487365edb, 0x87171bc086cdc573, 0x867e8cea866919dd, 0x865916a785a14158, 0x847e0321846f1b4c, 0x8415da9f83bbdb4d, 0x82dc80b48276e311, 0x822f14108215cff4, 0x820b885a81b583c5, 0x8199cc3d80ef4f52, 0x80b083c980558b99, 0x7ff05c627f7d91fd, 0x7f62fbf37e4b4f24, 0x7e42cbf97e2b76cb], fw [0xa948d463a8a97102, 0xa7f7cffda7502d3b, 0xa7318214a72cd378, 0xa70a7977a617e35d, 0xa5f9eb4ba59a41c6, 0xa4d1ab68a43092b5, 0xa3e5b6fea343722a, 0xa32e4fd6a328a444, 0xa322beaca2df7e7a, 0xa2adbf9da2ad912c, 0xa2656051a21056d9, 0xa1e65d52a19687b7, 0xa16b0b26a15956e1, 0xa0f581c7a0c08e3b, 0xa09744c79fb35ea8, 0x9f64d7619f0c7690, 0x9edccad69e755040, 0x9e47c5669e2546ec, 0x9db1c9739d99f0a0, 0x9d8c50279d7d2d40, 0x9d65872b9d55516a, 0x9bda2e379bd1d2cb, 0x9b64ab4b9a7d5a8e, 0x9a5de9339a1247dc, 0x9957433d98de7fe8, 0x98dddfc298b0c7fc, 0x97c84d1197c0d9fc, 0x97a9328a970ebb85, 0x96e27a5796ad38cd, 0x9683b11e95cb21e3, 0x95b9fe1895827dc4, 0x956ecf1c956b5936], fw [0xbbd1a2e7bb48284f, 0xbaf77bf1ba8f9914, 0xba1e528eb9f5836b, 0xb9ba4d4eb99a879b, 0xb911d83bb8ce1690, 0xb8c647acb8bc8209, 0xb8af1eabb89488a1, 0xb7ff3ebbb78f450e, 0xb78cd1b9b789540f, 0xb67b595db5abbdc2, 0xb54b2b25b5258a25, 0xb50b1445b4fa5c77, 0xb4ea1e0bb48644b3, 0xb46478aeb43b568f, 0xb2e2b7f2b2806c52, 0xb211b08db1c051fe, 0xb1b2b294b1705428, 0xb15fbf0fb12111a4, 0xb11e16a8b118235c, 0xb0ff32e3b0fa2359, 0xb09a5aacb08bf356, 0xb06a16ffb02e1f1b, 0xb01316d4afd8e27e, 0xaf7753c0ae96cb7d, 0xadfa8381ad052a5d, 0xacf27016aca0d568, 0xac859aa3ac608df7, 0xac5a4c90ac496fff, 0xac22bb25ac11c38b, 0xabe00acfab4254f8, 0xaa67e2cdaa3aea54, 0xaa39641ba9b9229e], fw [0xce1b5652cdb61850, 0xcd7b681dccd1970d, 0xcc8aeb54cbd7aae0, 0xcbbf6c97cb1393e1, 0xcaf8fdd7cac6c8c1, 0xca63da96ca2779c0, 0xc9dbc3b7c9be984a, 0xc99f3e7cc967483b, 0xc8ed18d1c89dae05, 0xc7e9bc61c78c6f91, 0xc772a9a6c74b5f9b, 0xc7179028c6e964d8, 0xc659f41dc5e26ea9, 0xc5c1bf37c5b9e83c, 0xc5b434afc4f0747b, 0xc40d92c0c3f55477, 0xc3cd7ec2c3968005, 0xc35415a4c3319edd, 0xc2f9e32dc2f3fd95, 0xc2ee37bec27ed015, 0xc2569fd2c240b785, 0xc2331dedc16239ad, 0xc12b2f7cc124326c, 0xc0b83581c067b130, 0xbfe4a1f7bfc25620, 0xbfa6fbffbeeeda23, 0xbe546f6ebe3d1a40, 0xbdf09a26bdb5e9e0, 0xbd9676efbd7e69cc, 0xbd738cafbd5d78a2, 0xbd0f01c8bcdc0be0, 0xbbe09078bbdb7c19], fw [0xe0e44f12e0976332, 0xe0630ec2dfecfe20, 0xdf91e172df64c4e5, 0xdd75bd19dd621f63, 0xdd2c2adadc912709, 0xdc5a30f2dc447977, 0xdc110b28db80f504, 0xdb7617e7db31f647, 0xdabb0b97da509ed8, 0xd9c0159cd9b1d08a, 0xd9aa2978d985f5c2, 0xd92b36f6d8e4eb56, 0xd8b4fd68d8a95a5a, 0xd8829f33d865c78a, 0xd850547dd841bb03, 0xd83e033ed8286a13, 0xd77ed764d74558e9, 0xd73e7e96d6ac61d6, 0xd62198f8d5902c1c, 0xd51c6a0ed4e893f0, 0xd4dba3ded4c5cf60, 0xd457839cd44c4072, 0xd436c0b6d4340229, 0xd40b7229d3424d9c, 0xd2fce7afd2f0f377, 0xd2a01e0ad279e0bc, 0xd24a9722d1d85d45, 0xd1b4027bd183f17d, 0xd0dabf38d0cb6242, 0xcfb3d481cea2f262, 0xce9ce565ce9bfc2f, 0xce901b96ce824573], fw [0xf7c14ac8f77da545, 0xf6d3285af6b9bdd3, 0xf6aff67af6a5195d, 0xf6852a6bf60cae49, 0xf5d39544f5bc45ad, 0xf4e4301bf4cd78cf, 0xf4cd1ce1f42f8685, 0xf3a17ba4f39c3d97, 0xf370bc79f2fe8ef9, 0xf2f6feb9f243f126, 0xf10ff6bbf0abfe21, 0xf0a2a942eff4d0d6, 0xef78bd55eec56edc, 0xee80d6c4ee6506f3, 0xee2be925edee4479, 0xedec953bedbed145, 0xeda78742ecb85e69, 0xeca2d5f6eba7f7a6, 0xeba48b05eb9e4325, 0xeb923e40eb7df355, 0xeb6fcb95eab859a5, 0xea2c266ce9c91a2d, 0xe9bd8004e9ae281b, 0xe96a2ad2e95fabc9, 0xe8fd7989e8695679, 0xe7a1c9b4e7985e1f, 0xe74d85fbe6464a35, 0xe4ed99c0e492fdb7, 0xe391fc0ce36fb356, 0xe355159fe32fa129, 0xe27a6111e1592dfd, 0xe111701fe0fc6e65], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffb3854dfe39b149, 0xfe0ec21efded05d6, 0xfdd89b6afd7034e8, 0xfd4159b8fd335e4c, 0xfcfd69c3fc2b6fdb, 0xfa93c65bfa32406b, 0xfa1df984fa1d55a9, 0xf94b5aeef9298e7a, 0xf8c059bcf8b62a3f, 0xf88550f3f80f4227, 0xf802c246f7f513bc]]
set_option maxRecDepth 1000000 in
def HTl8 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffc2b6fdb, 0xfa93c65bf6aff67a, 0xf6a5195dee2be925, 0xe27a6111dd621f63, 0xdc5a30f2d8e4eb56, 0xd83e033ed0dabf38, 0xb89488a1b48644b3, 0xb1b2b294b0fa2359, 0xb09a5aacab4254f8, 0xa322beaca2ad912c, 0x98dddfc290c91bc3, 0x8ec58c9482dc80b4, 0x8199cc3d80ef4f52, 0x759a1a4d6f09c0b8, 0x677e465b66ad4e01, 0x6244910b5fac5314, 0x59cffb7958bf195a, 0x57978f1553dabf42, 0x5205e359518ed09e, 0x4ad45c7947b29de7, 0x42e26ea436a1c19b, 0x3126a06f2eedd260, 0x22faa6e01ca14009, 0x11b42be60bd1aabd, 0x6acf4d002d0cb2f]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 3
  | 6 => 14
  | 7 => 13
  | 8 => 1
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0xff04efc9
  | 5 => fw [0xf0d5a8d2, 0x696aced905d7e612]
  | 6 => fw [0xf992f1b1e750e715, 0xd2f79aeac124326c, 0xb15779369df2cadd, 0x8c5214a378b4a437, 0x644b5acd4ce9b178, 0x3cb7017b28c690ff, 0x15b49ac4002cbdd7]
  | 7 => fw [0xf7f513bc, 0xe0fc6e65ce824573, 0xbbdb7c19a9b9229e, 0x956b59367e2b76cb, 0x6b668b305522fb83, 0x452b6c312caecd4f, 0x18916a3900456c3a]
  | 8 => 0x2d0cb2f
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
set_option maxRecDepth 1000000 in
def PTl4 : List ℕ := [0x41210]
set_option maxRecDepth 1000000 in
def PTl5 : List ℕ := [fw [0x5131002b423100, 0xc3203007622502f6, 0x2320165201006522, 0x5018731002a12230, 0x32b2140055214026, 0x7213018c21503422, 0x20028a2130087204, 0x1e2224016820401, 0xcf25102762230028, 0x2140241221023622, 0x1005821302152130, 0x233213012b10300c, 0x725001a3225018f2, 0x1500f010002d9223, 0x29521300c824000, 0xcb10000c420502a0, 0x32501e5221000b22, 0x40196205002d2150, 0x30e215027622502e, 0xd21400c825000253, 0x10014c224007e220, 0x24e21401bf20501, 0x1610001b02140100, 0x221012f250023320, 0x1017c22101bd2310, 0x1cd2010255301029, 0x521400c823001132, 0x2500df2250295215], fw [0x32821002be21400, 0x28215032b215005c, 0x21502ce215001520, 0x402b320102782400, 0x7e24000d8214017, 0xa24101ff205009f2, 0x13029820500b3210, 0x4721000b021302, 0x8734000a1221032f, 0x2200055213034d21, 0x4034f225007d2210, 0x272250087203027, 0xa25002f723102383, 0x3002682400329215, 0x227340010d24000, 0xc3204027a23001bd, 0x21402eb215023421, 0x502d922500872050, 0x10b21402be251010, 0xb21502f431000582, 0x1400e720401c7310, 0x1e8204017a21502, 0xeb213012b1000002, 0x23200c9225012b10, 0x4001e20102d92240, 0x1f421500f221400b, 0x1213000b22500453, 0x1000a32501e8203], fw [0x30830100b, 0x3215029432000e72, 0x3034225001bb215]]
set_option maxRecDepth 1000000 in
def PTl6 : List ℕ := [fw [0x1de204024fa2101, 0xf205007920502d2, 0x22101c322100cf22, 0x502ee105024fa510, 0x28d21601b4102013, 0x130301a736001ff3, 0x1601a730501e0230, 0x26522100d331200, 0xd46500291100014d, 0x2150315306012120, 0x4019fa0302f42500, 0xaa21025d22102e, 0x105010820102a62, 0x6007436002d8105, 0x1340004510000, 0xa42050244250000b, 0x350027421600e720, 0x5006d205024c2320, 0x30620402bf33002c, 0xd105013920301b41, 0x18162300d5205, 0x6020300a420402, 0x7e21602c81050309, 0x340031135001ec24, 0x15020501b41010, 0x2802310000303014, 0xa330026c25000472, 0x61012a305001c206], fw [0x1b023202e071002, 0xfd260017f2140261, 0x20401be204010f20, 0x3001110502112060, 0x101204001010500b, 0x1040239205028aa, 0x41030d221010f240, 0xb062502ed26000, 0xa10503092250223, 0x1000240205000710, 0x5026d25000b01000, 0x1c32310101203021, 0x6330025761200383, 0x4000373400213204, 0x261250020c62101, 0x292030241a130114, 0x22601e0221019420, 0x40293a12016e3600, 0xa23060081a12025, 0x8201002934001c32, 0x4001a722100e7230, 0x188221022910000, 0x1010000f5206002b, 0x204008620501de26, 0x16421402521000, 0x2f9105028222102e, 0xe100012f20402dd2, 0x2100d92150247203], fw [0x307215019fa0500, 0x3d221010a10402a4, 0x20100a7306024322, 0x10275a0502361020, 0x1e823201bc205030, 0x72160180100007d2, 0x101252120124221, 0x2620502fe22102, 0x5250028e2030102, 0x33000e726001e322, 0x4011a221014d2160, 0x1a733002e9215026, 0xe205010020402f12, 0x21000326000d5260, 0x26d221004025000, 0x2d105001f2600185, 0x21601c234000a121, 0x2e921602ca2210, 0x2e4306026a31602e, 0xb35001ce25000352, 0x5102612210033250, 0xd9214028e25001, 0xfd2060020221003f, 0x100024d22100ce36, 0xcf224024fb410, 0x12a303018a204000, 0x933001bd25000262, 0x3002ba2210247205], fw [0x35216008110500, 0x8620600332060098, 0x3300020206027934, 0x183203015a3400, 0x121206019010302c, 0x3306024722101632, 0x1201ce206021e221, 0x239204018d10002, 0x2820501ca216014c, 0x221007920602da30, 0x500e724000ed7200, 0x2132060239221002, 0xb22101bd20600502, 0x24030b2210181104, 0x180104009b33000, 0x4340028d210012f, 0x20600d52400241a1, 0x5015022100082260, 0x29e1000026260014, 0x222102cf340019a2, 0x21010f26001ec203, 0x251340024320301, 0x56204016d1030180, 0x2150280206010120, 0x5004233100133300, 0x29b1000306205000, 0xa720004931201b72, 0x2400622500164216], fw [0x17a23001ce20400, 0x7434002e921300e2, 0x20601ca214017d24, 0x211204002f2040, 0x2ae33000b010501b, 0xd204010334002692, 0x210313204019a203, 0x1a0330016d10400, 0xd523002023500241, 0x21301b120600a910, 0x5009621500cd2210, 0x2eb221006220602d, 0x4201013633002d33, 0x300106a140102306, 0x25022101be20502, 0x6e203011e22101b4, 0x10302de30600a420, 0x602c810201043060, 0x25721302a122101c, 0x326002f4230007f2, 0x501bf3300023205, 0x26822101f321600, 0xdc710002e2310081, 0xa130143104018320, 0x4017720600d13500, 0x402060020205019, 0xd103001e22502442, 0x4019c2100280250], fw [0x2e4304022f21602, 0x4320600ca2600282, 0x30601cc63001bd20, 0x30205204010a1050, 0x209224017a250003, 0x324001b4104001c2, 0x400c2350028e204, 0x1b9100008a21500, 0x4125001de20501ba, 0x2500016231007b20, 0x600c333000c92040, 0x12e3400293100015, 0x1240008a21600ed1, 0x500f320601f3214, 0x1625001d721402, 0xb20600b9204019d, 0x10401bc240010d22, 0x10215225007b2050, 0x27e21400d4a04012, 0xa340015620501e02, 0x40008620301fe206, 0x1d7213026d20401, 0x8320502d6232000a, 0x1000190104004320, 0x502e4350028f2040, 0x2812310311326022, 0x5226030922600d33, 0x602602240143740], fw [0x97330014310500, 0xd462000f325000ba, 0x21300e2221018061, 0x502fc36002612060, 0x1772050309224011, 0xa203021ea2100f72, 0x1602322040228221, 0x20c100018f35001, 0x8b33002432400252, 0x1040011102005022, 0x5014820401d72150, 0x1e0260015d23201f, 0x3213001423200152, 0x1001482500037330, 0x232203000710201, 0x7610000ce34000e9, 0x206013925002e533, 0x2e320401cca050, 0x1823030236104024, 0xa226022522402632, 0x6000202030244260, 0xa0221015e33002, 0x8214019fa020016, 0x206022a104004120, 0x300c926001fc2210, 0x2242160131350023, 0x9203015120601eb2, 0x300402400011101], fw [0x26f330009621601, 0x83206024161301ea, 0x1000194206013226, 0x28a62101ce2030, 0x2692310026221019, 0xfa0402d421601806, 0x14021c2150240204, 0x2e9214000322101, 0x562060229104028e, 0x206028022101ae33, 0x10933101e02500, 0x16d1050250260024, 0xfa31007f20600472, 0x3201b12040277223, 0x257613007f20302, 0x8215018e2210162, 0x10500ed100021e62, 0x1010122601f21000, 0x2a12050070215031, 0x4350002c34000dc1, 0x1b40000132204, 0xd461000f135001, 0x610000663060196, 0x33002fd221006220, 0x3026d20602f82210, 0x23f6210016204017, 0xd206010720602e62, 0x2100c42210202306], fw [0x1b4105005a22301, 0x78221027510402c8, 0x10000b920501d322, 0x102ae23102711040, 0x21e1000170203027, 0x5a03025710000811, 0x300f525002eb306, 0x27510002c810302, 0xe433002eb330028a, 0xa31024233000ba20, 0x601a110501a16250, 0x1f6260019f10502f, 0xc340030120300932, 0x40102350019d105, 0x30320602d621502, 0xf4226000c2240193, 0x1050193625021320, 0x5019010502073300, 0x2a12300241100030, 0x7214012f20501c23, 0x602322050025204, 0x24224016320502, 0x411040139206023f, 0x6250303204008110, 0x2012520402361000, 0x9a231026c221016, 0xe331018110500262, 0x4018010502c8b05], fw [0x306260031320501, 0xc30602a222102a1, 0x26000ed71502d923, 0x102f732102062210, 0x9623202f0240019, 0xc216031021601a82, 0x10017f21602a5104, 0xa420302e010001, 0x21250017b21302eb, 0x34000fb316007f20, 0x401c732100f52210, 0x1ec250015422101d, 0x7216001c25000412, 0x4007f221028a100, 0x15216006025000, 0x530102103300043, 0x206014921201ab21, 0x4014622100b42010, 0x24325001c2221000, 0xd33002c233000432, 0x4002020400f5203, 0x24f1000293a1300, 0x6d21202402060181, 0x1000257a13030220, 0x5003521401023400, 0xc92050033203027, 0xd10401c233001c32, 0x501882600133301], fw [0x1b722600d463001, 0x3220502e010402d6, 0x26102a124001e426, 0x14d21401db2120, 0x22022101a8215028, 0x126000bf100021c2, 0x1603032500157100, 0x11103015125002, 0x112050121212020c, 0x1050010103004233, 0x1a821601223160, 0x18622101fd205013, 0x9240000c22600d63, 0x4002577200198205, 0x208216000710302, 0xc8104002f26000d5, 0x221008b232003d20, 0x3024f72002ad1000, 0x2c86150198213019, 0x820602fc35001752, 0x2102f3224018a205, 0x313260015920103, 0x223000d02210014, 0x21602e3221009621, 0x401ea10501ea6250, 0x12a36001cc100007, 0x92030062204018a2, 0x6017f2150189221], fw [0x81a15007b20402, 0x4720402526140180, 0xa1500a6206026c20, 0x6021f22102d92400, 0x2d6241023c330012, 0xa22101c235002a33, 0x40013130600e2204, 0x10020501bc26000, 0x2323102521050241, 0xa1200ca221030226, 0x41206026d2030, 0x2f3225027622101a, 0x7340002b206004e2, 0x160241105023f105, 0x2f026000b735001, 0xec2060236105002d, 0x10302ee104014d23, 0x200d410000a73400, 0xc9203010f22100b, 0xd20601b822501b72, 0x250232206000a621, 0x17720401cc64000, 0x1f250012e330002f, 0x20500c6221006d20, 0x4022a10501fd2040, 0x2291050047215001, 0xf24000c922100602, 0x600b920301b8226], fw [0x17d25001ab21501, 0x98204014820602a5, 0x1050124204014310, 0xa020601322030, 0x1282210193100013, 0x13400079204002d1, 0x40293a1401f2a41, 0x24173002f836002, 0x121201002060275, 0x640018a203020b22, 0x1008110001df2210, 0x81104026235000f, 0x52040104340026e2, 0x402472600302240, 0x31133000c122102, 0x2a100003833002ff, 0x1000198326023926, 0x60204017f2100, 0x2c7330027d105004, 0x621202f025002ab2, 0x21020e2060011104, 0x2c23400081a1400, 0xa235000101040275, 0x105027110501fc34, 0x20022101653030, 0x40230000a104001, 0xb250002720500071, 0x40273216000a625], fw [0x7622102c, 0xb35001be20601a11, 0x862040181103, 0x180103030535001, 0xbe22101292210280, 0x204006d26000a121, 0x6026e26000d92160, 0x2f53500261203019, 0xf10000cf226019f7, 0x25016d102023f100]]
set_option maxRecDepth 1000000 in
def PTl7 : List ℕ := [fw [0xd206000c10400, 0x21f04001e603001f, 0x100002e106002d10, 0x6002e626002d6260, 0x17e15001e640000, 0x9614000971400236, 0x30017e450011610, 0xd706002db4000, 0x1c1020012a410003, 0xf40000e7100003e4, 0x50001403001a1000, 0xff350030b61002, 0xc621002e7060000e, 0x400020b50001cf40, 0x107060002a2100, 0x403000bb400001, 0xf200018603000910, 0x40019621002aa010, 0x137040005105002, 0x76600024a510004a, 0x21001c1000005203, 0xeb20000961000, 0x1e45000da210003, 0xe13001e2400022a5, 0x10002621001c1010, 0x11b51002b106002, 0xe6060003f2500041, 0x50000e45002ba52], fw [0x17f350003e4300, 0x2106002a7010019, 0x7050027a510000f4, 0x30001e150007b500, 0xf200013104003, 0x6050017e04002aa, 0x500012705000aa04, 0x1f706000910500, 0x24b40002ab310013, 0xb500001e25000961, 0x60001105000f4000, 0x12602001e606000, 0x3e2300231030003f, 0x230000e25001cf21, 0x105002560600, 0x1e4300111040004, 0x606000a621000560, 0x60012b21002a6060, 0x12703000ca50001, 0x17060000e4300096, 0x6001cf10000aa21, 0x21400000810200, 0xf504000bb500030, 0xb510021e010027a4, 0x340300276400, 0x24b600018221000, 0x1e130002706001a6, 0x160012b410001f13], fw [0x2f221001310000, 0x20b4000121050013, 0x604000cb500027b4, 0x1000e605000c6040, 0x8606001c501000, 0x51060010a210020b, 0x300011704001e203, 0x9702001110500, 0x2d7030010105001b, 0xb400004106000f10, 0x4002fa400017e300, 0x2e7040017e10000, 0x3f43001740000096, 0x2000d105001cf41, 0xc105000460400, 0xf4040003e25000c, 0x6260013614000d60, 0x4002e625002d6250, 0xa6600023102001, 0x1616000b10000031, 0x5000bb30002aa30, 0x1ce050010a4000, 0x2d605002c6060018, 0xa400002a040017e0, 0x5000b105001ce350, 0x1f430015104001, 0x410000141050027a, 0x2100022210023a21], fw [0x1fa41001060600, 0x9706000ea20002b, 0x103001c504000860, 0x50001400001ea030, 0x1405001cf23002, 0x6103002a702001ce, 0x10002e6050030a21, 0x4a30002a10200, 0x22050017e200001, 0x4020030a510001f0, 0x30000405002a7160, 0x307060022100002, 0xfa210018605000ff, 0x5002c6030015105, 0x2e100001ea4000, 0x1410200022060030, 0xb010000e03000565, 0xe60600004020, 0x1ce230000f15002, 0xb306002ba50002ab, 0x500012a210000f40, 0x5a510021e0400, 0x1470500191050001, 0xe03000ff25001cf2, 0x5000ff0100131050, 0xf030001401000, 0x3f2000136160003e, 0x100017f050030703], fw [0x14b40000b10600, 0xea300001e010012, 0xa31000aa050012b3, 0x10000e420009a510, 0x2e6150014606002, 0x3604001a1050030b, 0x41001e100001c400, 0x1ab500024a6100, 0x1ce4000191020005, 0xa0600271000017f2, 0x50021f0200186210, 0x2c6050007b60000, 0x1f45000d606002b1, 0x2001fb400009106, 0x1ce210001f0500, 0x9a300003e20000e, 0x7060000f45001c50, 0x3002a103001fb300, 0x34050007b30000, 0x8a210025603000aa, 0x60001c5020012a01, 0x3f150018a2100, 0x1cf03002aa310013, 0x606001c103000260, 0x50008106001fb500, 0x272210011604000, 0xea40000fe4500251, 0x27250005b50], fw [0x2103001d10500, 0x47040003505002b, 0xb500002716002fa3, 0x231000023b500, 0xa2600003f35000, 0xfe25001a7500003e, 0x50004a50001b100, 0x11106001a60600, 0x110100101060023, 0x104000fe350011a5, 0x1002d104000e6100, 0xf105000ca52000, 0xda030006b60001c1, 0x4001e6210010621, 0xe106000e61600, 0x10a500012a510001, 0x5050020606000d10, 0x6000c106000a2040, 0x4b500007b40000, 0x1f350003f1000207, 0x6001bb300003f45, 0x1c404000050500, 0xd6500021f050030, 0x6040011a500022b5, 0x4b30000c6140, 0xf350001e42000, 0x1e4100102210017f, 0x20001bb600007100], fw [0x1aa51002e70500, 0x9b3100047060023, 0x606002ab30002720, 0x5000262400026230, 0x2a601002ab21001, 0xc000002f62100201, 0x20011b500018a60, 0x16106001ce4500, 0xe050004102000a, 0xa030021e03002b60, 0x60002104000a1000, 0xd6030008706000, 0xda50000c100000ff, 0x300252040024a41, 0x1a350001f10500, 0x1102001e1050015, 0x1060017f30000eb3, 0x2bb5100141060, 0x14626001e626001, 0x27060025203000b7, 0x4000196060000102, 0x1ce03000c70400, 0x2c20400131060014, 0x615002ab51001cf4, 0x2001cf1500127020, 0x1a7060005a04001, 0x21060012b51002d6, 0x2400022030008221], fw [0x2b1040009b5100, 0x25706002c100000f, 0xe030001e20002a61, 0x6002410000196050, 0x6b400001e35002, 0xa104000510200272, 0x300000e15000f405, 0x1ce13000fe0400, 0x1a106001cf13000e, 0xb400025205002762, 0x1001866000191060, 0x2ab010000e35003, 0xb31002ca2100281, 0x40019a21000ff15, 0x3f050006b5000, 0x1e400027a60000c, 0xb300008a06000410, 0x3000971000251020, 0x4621002bb06002, 0x760500101000009a, 0x500024b30001ea50, 0x17e250001f2100, 0x1c403001b3300008, 0x6030005a03002610, 0x40005a5000026060, 0x1b7300023105001, 0x7e35002b70600021, 0x1e050017105], fw [0x1e250002362100, 0xa605002b6260019, 0x60300086040000f2, 0x500201000006b300, 0x52500001501000, 0x6100001d106001cf, 0x43000c6060009b30, 0x8104002fa6000, 0x1960400261050030, 0x6060002204000d20, 0x3000ff4500004000, 0x1ce150005a21000, 0xda04000a2050030a, 0x10003e150000f01, 0x1cf20001826000, 0x22b300025a04001b, 0xb50002d100000a60, 0x4001ce25001c1050, 0xfe050027a31000, 0xfe0200027050003e, 0x3500197060030a61, 0xa603002b10000, 0x1ea21000d2500001, 0xf410011710000562, 0x10025a03002b6160, 0x2b7040005704001, 0xce43001ab300000e, 0x10024b500019100], fw [0x30603001e65000, 0x11030030704000c, 0xa310000502001161, 0x400201060025a210, 0xf13000b340000, 0x2a050025a0500015, 0x400001030025604, 0x2d615001171600, 0x1f230001f01002a, 0xa21002b105002d70, 0x60000f050002a060, 0x504000b706001, 0x1b300022b400011a, 0x200000f23000d621, 0x9103000c10200, 0x2f1000012704000f, 0x505001f1060003f0, 0x3001e106002c2210, 0x2c604002a105001, 0x2716001740500192, 0x210001e230013706, 0x27260002bb3000, 0x1f40002fa500002, 0x6030008621001ab4, 0x281050001f250, 0x2e105002d105001, 0xe7060017f150000e, 0x23000d2210008705], fw [0xb616000350300, 0x126040011a30002c, 0xa040017f450010a3, 0x1c50000307020, 0x2aa51001c405000, 0x56030012605002e1, 0x2002d1020027a05, 0x3400002d61600, 0x1e206000da060003, 0xf130015102000960, 0x4001c40200141030, 0x2a7040003103002, 0x510600256260017f, 0x4001cf050001e21, 0x9b50000a20300, 0x3e030023a500025, 0x20600015030021e0, 0x5000410000097040, 0x35040030a31000, 0x9a31000a22100136, 0x2400052060000e20, 0xe716001171400, 0x2105000c103002a, 0x6040027240000050, 0x30023106001c4010, 0x30a410001502002, 0xa714002e70300081, 0xc706002d705], fw [0x82060001f4200, 0x1f15002b604001c, 0xe42001ce41000310, 0x4001810000056040, 0x126160000e13000, 0x57140025621002a6, 0x20000f42001a726, 0xe705000d20400, 0x97160012b01000d, 0x1000026106000210, 0x200034040011b200, 0xff040003e40000, 0x5100001cf4500137, 0x30021e020005204, 0x14605000fe0100, 0x21f03002a706001e, 0xa060013a50001470, 0x600011040022b600, 0x276300025605000, 0x510400126060017f, 0x100014b300012603, 0x2d606001510300, 0x1040014104001f, 0x606000ff02000140, 0x400232210007a610, 0x41040027a30001, 0x3102001ce200006a, 0x6100004040017505], fw [0xca30000, 0xb60600057060025a, 0x6002b6140008105, 0x2604002a10600, 0x21f01001c505001c, 0xf350030602000aa6, 0x100116060002a030, 0x23706002a614002, 0x810600237040030b, 0x210030705000fe15]]
set_option maxRecDepth 1000000 in
def PTl8 : List ℕ := [fw [0x505, 0xf350000e4200, 0xe410000f450000, 0xe200000500000040, 0x500004020000f050, 0x4010000f43000, 0xe150000f200000e, 0x2500001050000e43, 0xe130000f1300, 0x40300000000000, 0xe450000e030000f4, 0x20000f1500001040, 0x4040000400000, 0xe400000e2100005, 0x300005020000f03, 0x103000050400, 0xf230000e100000, 0xe230000f25000050, 0x10000f410000e050, 0xe350000f21000, 0xf1000001020000f, 0x4000001000000101]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 64 (Sgen 64 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_1 : span (Z 4) 1 0 = true := by decide +kernel
theorem z_4 : span (Z 4) 1 0 = true := h_4_0_1
set_option maxRecDepth 1000000 in
theorem h_5_0_16 : span (Z 5) 16 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_16_16 : span (Z 5) 16 16 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_32_16 : span (Z 5) 16 32 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_48_16 : span (Z 5) 16 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_64_16 : span (Z 5) 16 64 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_80_16 : span (Z 5) 16 80 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_96_16 : span (Z 5) 16 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_112_16 : span (Z 5) 16 112 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_128_6 : span (Z 5) 6 128 = true := by decide +kernel
theorem j_5_0_32 : span (Z 5) 32 0 = true := @span_join (Z 5) 16 0 16 h_5_0_16 h_5_16_16
theorem j_5_32_32 : span (Z 5) 32 32 = true := @span_join (Z 5) 16 32 16 h_5_32_16 h_5_48_16
theorem j_5_64_32 : span (Z 5) 32 64 = true := @span_join (Z 5) 16 64 16 h_5_64_16 h_5_80_16
theorem j_5_96_32 : span (Z 5) 32 96 = true := @span_join (Z 5) 16 96 16 h_5_96_16 h_5_112_16
theorem j_5_0_64 : span (Z 5) 64 0 = true := @span_join (Z 5) 32 0 32 j_5_0_32 j_5_32_32
theorem j_5_64_64 : span (Z 5) 64 64 = true := @span_join (Z 5) 32 64 32 j_5_64_32 j_5_96_32
theorem j_5_0_128 : span (Z 5) 128 0 = true := @span_join (Z 5) 64 0 64 j_5_0_64 j_5_64_64
theorem j_5_0_134 : span (Z 5) 134 0 = true := @span_join (Z 5) 128 0 6 j_5_0_128 h_5_128_6
theorem z_5 : span (Z 5) 134 0 = true := j_5_0_134
set_option maxRecDepth 1000000 in
theorem h_6_0_16 : span (Z 6) 16 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_16_16 : span (Z 6) 16 16 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_32_16 : span (Z 6) 16 32 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_48_16 : span (Z 6) 16 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_64_16 : span (Z 6) 16 64 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_80_16 : span (Z 6) 16 80 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_96_16 : span (Z 6) 16 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_112_16 : span (Z 6) 16 112 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_128_16 : span (Z 6) 16 128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_144_16 : span (Z 6) 16 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_160_16 : span (Z 6) 16 160 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_176_16 : span (Z 6) 16 176 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_192_16 : span (Z 6) 16 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_208_16 : span (Z 6) 16 208 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_224_16 : span (Z 6) 16 224 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_240_16 : span (Z 6) 16 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_256_16 : span (Z 6) 16 256 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_272_16 : span (Z 6) 16 272 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_288_16 : span (Z 6) 16 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_304_16 : span (Z 6) 16 304 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_320_16 : span (Z 6) 16 320 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_336_16 : span (Z 6) 16 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_352_16 : span (Z 6) 16 352 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_368_16 : span (Z 6) 16 368 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_384_16 : span (Z 6) 16 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_400_16 : span (Z 6) 16 400 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_416_16 : span (Z 6) 16 416 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_432_16 : span (Z 6) 16 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_448_16 : span (Z 6) 16 448 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_464_16 : span (Z 6) 16 464 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_480_16 : span (Z 6) 16 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_496_16 : span (Z 6) 16 496 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_512_16 : span (Z 6) 16 512 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_528_16 : span (Z 6) 16 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_544_16 : span (Z 6) 16 544 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_560_16 : span (Z 6) 16 560 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_576_16 : span (Z 6) 16 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_592_16 : span (Z 6) 16 592 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_608_16 : span (Z 6) 16 608 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_624_16 : span (Z 6) 16 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_640_16 : span (Z 6) 16 640 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_656_16 : span (Z 6) 16 656 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_672_16 : span (Z 6) 16 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_688_16 : span (Z 6) 16 688 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_704_16 : span (Z 6) 16 704 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_720_16 : span (Z 6) 16 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_736_16 : span (Z 6) 16 736 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_752_16 : span (Z 6) 16 752 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_768_16 : span (Z 6) 16 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_784_16 : span (Z 6) 16 784 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_800_16 : span (Z 6) 16 800 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_816_16 : span (Z 6) 16 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_832_16 : span (Z 6) 16 832 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_848_6 : span (Z 6) 6 848 = true := by decide +kernel
theorem j_6_0_32 : span (Z 6) 32 0 = true := @span_join (Z 6) 16 0 16 h_6_0_16 h_6_16_16
theorem j_6_32_32 : span (Z 6) 32 32 = true := @span_join (Z 6) 16 32 16 h_6_32_16 h_6_48_16
theorem j_6_64_32 : span (Z 6) 32 64 = true := @span_join (Z 6) 16 64 16 h_6_64_16 h_6_80_16
theorem j_6_96_32 : span (Z 6) 32 96 = true := @span_join (Z 6) 16 96 16 h_6_96_16 h_6_112_16
theorem j_6_128_32 : span (Z 6) 32 128 = true := @span_join (Z 6) 16 128 16 h_6_128_16 h_6_144_16
theorem j_6_160_32 : span (Z 6) 32 160 = true := @span_join (Z 6) 16 160 16 h_6_160_16 h_6_176_16
theorem j_6_192_32 : span (Z 6) 32 192 = true := @span_join (Z 6) 16 192 16 h_6_192_16 h_6_208_16
theorem j_6_224_32 : span (Z 6) 32 224 = true := @span_join (Z 6) 16 224 16 h_6_224_16 h_6_240_16
theorem j_6_256_32 : span (Z 6) 32 256 = true := @span_join (Z 6) 16 256 16 h_6_256_16 h_6_272_16
theorem j_6_288_32 : span (Z 6) 32 288 = true := @span_join (Z 6) 16 288 16 h_6_288_16 h_6_304_16
theorem j_6_320_32 : span (Z 6) 32 320 = true := @span_join (Z 6) 16 320 16 h_6_320_16 h_6_336_16
theorem j_6_352_32 : span (Z 6) 32 352 = true := @span_join (Z 6) 16 352 16 h_6_352_16 h_6_368_16
theorem j_6_384_32 : span (Z 6) 32 384 = true := @span_join (Z 6) 16 384 16 h_6_384_16 h_6_400_16
theorem j_6_416_32 : span (Z 6) 32 416 = true := @span_join (Z 6) 16 416 16 h_6_416_16 h_6_432_16
theorem j_6_448_32 : span (Z 6) 32 448 = true := @span_join (Z 6) 16 448 16 h_6_448_16 h_6_464_16
theorem j_6_480_32 : span (Z 6) 32 480 = true := @span_join (Z 6) 16 480 16 h_6_480_16 h_6_496_16
theorem j_6_512_32 : span (Z 6) 32 512 = true := @span_join (Z 6) 16 512 16 h_6_512_16 h_6_528_16
theorem j_6_544_32 : span (Z 6) 32 544 = true := @span_join (Z 6) 16 544 16 h_6_544_16 h_6_560_16
theorem j_6_576_32 : span (Z 6) 32 576 = true := @span_join (Z 6) 16 576 16 h_6_576_16 h_6_592_16
theorem j_6_608_32 : span (Z 6) 32 608 = true := @span_join (Z 6) 16 608 16 h_6_608_16 h_6_624_16
theorem j_6_640_32 : span (Z 6) 32 640 = true := @span_join (Z 6) 16 640 16 h_6_640_16 h_6_656_16
theorem j_6_672_32 : span (Z 6) 32 672 = true := @span_join (Z 6) 16 672 16 h_6_672_16 h_6_688_16
theorem j_6_704_32 : span (Z 6) 32 704 = true := @span_join (Z 6) 16 704 16 h_6_704_16 h_6_720_16
theorem j_6_736_32 : span (Z 6) 32 736 = true := @span_join (Z 6) 16 736 16 h_6_736_16 h_6_752_16
theorem j_6_768_32 : span (Z 6) 32 768 = true := @span_join (Z 6) 16 768 16 h_6_768_16 h_6_784_16
theorem j_6_800_32 : span (Z 6) 32 800 = true := @span_join (Z 6) 16 800 16 h_6_800_16 h_6_816_16
theorem j_6_832_22 : span (Z 6) 22 832 = true := @span_join (Z 6) 16 832 6 h_6_832_16 h_6_848_6
theorem j_6_0_64 : span (Z 6) 64 0 = true := @span_join (Z 6) 32 0 32 j_6_0_32 j_6_32_32
theorem j_6_64_64 : span (Z 6) 64 64 = true := @span_join (Z 6) 32 64 32 j_6_64_32 j_6_96_32
theorem j_6_128_64 : span (Z 6) 64 128 = true := @span_join (Z 6) 32 128 32 j_6_128_32 j_6_160_32
theorem j_6_192_64 : span (Z 6) 64 192 = true := @span_join (Z 6) 32 192 32 j_6_192_32 j_6_224_32
theorem j_6_256_64 : span (Z 6) 64 256 = true := @span_join (Z 6) 32 256 32 j_6_256_32 j_6_288_32
theorem j_6_320_64 : span (Z 6) 64 320 = true := @span_join (Z 6) 32 320 32 j_6_320_32 j_6_352_32
theorem j_6_384_64 : span (Z 6) 64 384 = true := @span_join (Z 6) 32 384 32 j_6_384_32 j_6_416_32
theorem j_6_448_64 : span (Z 6) 64 448 = true := @span_join (Z 6) 32 448 32 j_6_448_32 j_6_480_32
theorem j_6_512_64 : span (Z 6) 64 512 = true := @span_join (Z 6) 32 512 32 j_6_512_32 j_6_544_32
theorem j_6_576_64 : span (Z 6) 64 576 = true := @span_join (Z 6) 32 576 32 j_6_576_32 j_6_608_32
theorem j_6_640_64 : span (Z 6) 64 640 = true := @span_join (Z 6) 32 640 32 j_6_640_32 j_6_672_32
theorem j_6_704_64 : span (Z 6) 64 704 = true := @span_join (Z 6) 32 704 32 j_6_704_32 j_6_736_32
theorem j_6_768_64 : span (Z 6) 64 768 = true := @span_join (Z 6) 32 768 32 j_6_768_32 j_6_800_32
theorem j_6_0_128 : span (Z 6) 128 0 = true := @span_join (Z 6) 64 0 64 j_6_0_64 j_6_64_64
theorem j_6_128_128 : span (Z 6) 128 128 = true := @span_join (Z 6) 64 128 64 j_6_128_64 j_6_192_64
theorem j_6_256_128 : span (Z 6) 128 256 = true := @span_join (Z 6) 64 256 64 j_6_256_64 j_6_320_64
theorem j_6_384_128 : span (Z 6) 128 384 = true := @span_join (Z 6) 64 384 64 j_6_384_64 j_6_448_64
theorem j_6_512_128 : span (Z 6) 128 512 = true := @span_join (Z 6) 64 512 64 j_6_512_64 j_6_576_64
theorem j_6_640_128 : span (Z 6) 128 640 = true := @span_join (Z 6) 64 640 64 j_6_640_64 j_6_704_64
theorem j_6_768_86 : span (Z 6) 86 768 = true := @span_join (Z 6) 64 768 22 j_6_768_64 j_6_832_22
theorem j_6_0_256 : span (Z 6) 256 0 = true := @span_join (Z 6) 128 0 128 j_6_0_128 j_6_128_128
theorem j_6_256_256 : span (Z 6) 256 256 = true := @span_join (Z 6) 128 256 128 j_6_256_128 j_6_384_128
theorem j_6_512_256 : span (Z 6) 256 512 = true := @span_join (Z 6) 128 512 128 j_6_512_128 j_6_640_128
theorem j_6_0_512 : span (Z 6) 512 0 = true := @span_join (Z 6) 256 0 256 j_6_0_256 j_6_256_256
theorem j_6_512_342 : span (Z 6) 342 512 = true := @span_join (Z 6) 256 512 86 j_6_512_256 j_6_768_86
theorem j_6_0_854 : span (Z 6) 854 0 = true := @span_join (Z 6) 512 0 342 j_6_0_512 j_6_512_342
theorem z_6 : span (Z 6) 854 0 = true := j_6_0_854
set_option maxRecDepth 1000000 in
theorem h_7_0_16 : span (Z 7) 16 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_16_16 : span (Z 7) 16 16 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_32_16 : span (Z 7) 16 32 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_48_16 : span (Z 7) 16 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_64_16 : span (Z 7) 16 64 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_80_16 : span (Z 7) 16 80 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_96_16 : span (Z 7) 16 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_112_16 : span (Z 7) 16 112 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_128_16 : span (Z 7) 16 128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_144_16 : span (Z 7) 16 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_160_16 : span (Z 7) 16 160 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_176_16 : span (Z 7) 16 176 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_192_16 : span (Z 7) 16 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_208_16 : span (Z 7) 16 208 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_224_16 : span (Z 7) 16 224 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_240_16 : span (Z 7) 16 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_256_16 : span (Z 7) 16 256 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_272_16 : span (Z 7) 16 272 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_288_16 : span (Z 7) 16 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_304_16 : span (Z 7) 16 304 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_320_16 : span (Z 7) 16 320 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_336_16 : span (Z 7) 16 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_352_16 : span (Z 7) 16 352 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_368_16 : span (Z 7) 16 368 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_384_16 : span (Z 7) 16 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_400_16 : span (Z 7) 16 400 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_416_16 : span (Z 7) 16 416 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_432_16 : span (Z 7) 16 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_448_16 : span (Z 7) 16 448 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_464_16 : span (Z 7) 16 464 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_480_16 : span (Z 7) 16 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_496_16 : span (Z 7) 16 496 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_512_16 : span (Z 7) 16 512 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_528_16 : span (Z 7) 16 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_544_16 : span (Z 7) 16 544 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_560_16 : span (Z 7) 16 560 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_576_16 : span (Z 7) 16 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_592_16 : span (Z 7) 16 592 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_608_16 : span (Z 7) 16 608 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_624_16 : span (Z 7) 16 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_640_16 : span (Z 7) 16 640 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_656_16 : span (Z 7) 16 656 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_672_16 : span (Z 7) 16 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_688_16 : span (Z 7) 16 688 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_704_16 : span (Z 7) 16 704 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_720_16 : span (Z 7) 16 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_736_16 : span (Z 7) 16 736 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_752_16 : span (Z 7) 16 752 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_768_16 : span (Z 7) 16 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_784_6 : span (Z 7) 6 784 = true := by decide +kernel
theorem j_7_0_32 : span (Z 7) 32 0 = true := @span_join (Z 7) 16 0 16 h_7_0_16 h_7_16_16
theorem j_7_32_32 : span (Z 7) 32 32 = true := @span_join (Z 7) 16 32 16 h_7_32_16 h_7_48_16
theorem j_7_64_32 : span (Z 7) 32 64 = true := @span_join (Z 7) 16 64 16 h_7_64_16 h_7_80_16
theorem j_7_96_32 : span (Z 7) 32 96 = true := @span_join (Z 7) 16 96 16 h_7_96_16 h_7_112_16
theorem j_7_128_32 : span (Z 7) 32 128 = true := @span_join (Z 7) 16 128 16 h_7_128_16 h_7_144_16
theorem j_7_160_32 : span (Z 7) 32 160 = true := @span_join (Z 7) 16 160 16 h_7_160_16 h_7_176_16
theorem j_7_192_32 : span (Z 7) 32 192 = true := @span_join (Z 7) 16 192 16 h_7_192_16 h_7_208_16
theorem j_7_224_32 : span (Z 7) 32 224 = true := @span_join (Z 7) 16 224 16 h_7_224_16 h_7_240_16
theorem j_7_256_32 : span (Z 7) 32 256 = true := @span_join (Z 7) 16 256 16 h_7_256_16 h_7_272_16
theorem j_7_288_32 : span (Z 7) 32 288 = true := @span_join (Z 7) 16 288 16 h_7_288_16 h_7_304_16
theorem j_7_320_32 : span (Z 7) 32 320 = true := @span_join (Z 7) 16 320 16 h_7_320_16 h_7_336_16
theorem j_7_352_32 : span (Z 7) 32 352 = true := @span_join (Z 7) 16 352 16 h_7_352_16 h_7_368_16
theorem j_7_384_32 : span (Z 7) 32 384 = true := @span_join (Z 7) 16 384 16 h_7_384_16 h_7_400_16
theorem j_7_416_32 : span (Z 7) 32 416 = true := @span_join (Z 7) 16 416 16 h_7_416_16 h_7_432_16
theorem j_7_448_32 : span (Z 7) 32 448 = true := @span_join (Z 7) 16 448 16 h_7_448_16 h_7_464_16
theorem j_7_480_32 : span (Z 7) 32 480 = true := @span_join (Z 7) 16 480 16 h_7_480_16 h_7_496_16
theorem j_7_512_32 : span (Z 7) 32 512 = true := @span_join (Z 7) 16 512 16 h_7_512_16 h_7_528_16
theorem j_7_544_32 : span (Z 7) 32 544 = true := @span_join (Z 7) 16 544 16 h_7_544_16 h_7_560_16
theorem j_7_576_32 : span (Z 7) 32 576 = true := @span_join (Z 7) 16 576 16 h_7_576_16 h_7_592_16
theorem j_7_608_32 : span (Z 7) 32 608 = true := @span_join (Z 7) 16 608 16 h_7_608_16 h_7_624_16
theorem j_7_640_32 : span (Z 7) 32 640 = true := @span_join (Z 7) 16 640 16 h_7_640_16 h_7_656_16
theorem j_7_672_32 : span (Z 7) 32 672 = true := @span_join (Z 7) 16 672 16 h_7_672_16 h_7_688_16
theorem j_7_704_32 : span (Z 7) 32 704 = true := @span_join (Z 7) 16 704 16 h_7_704_16 h_7_720_16
theorem j_7_736_32 : span (Z 7) 32 736 = true := @span_join (Z 7) 16 736 16 h_7_736_16 h_7_752_16
theorem j_7_768_22 : span (Z 7) 22 768 = true := @span_join (Z 7) 16 768 6 h_7_768_16 h_7_784_6
theorem j_7_0_64 : span (Z 7) 64 0 = true := @span_join (Z 7) 32 0 32 j_7_0_32 j_7_32_32
theorem j_7_64_64 : span (Z 7) 64 64 = true := @span_join (Z 7) 32 64 32 j_7_64_32 j_7_96_32
theorem j_7_128_64 : span (Z 7) 64 128 = true := @span_join (Z 7) 32 128 32 j_7_128_32 j_7_160_32
theorem j_7_192_64 : span (Z 7) 64 192 = true := @span_join (Z 7) 32 192 32 j_7_192_32 j_7_224_32
theorem j_7_256_64 : span (Z 7) 64 256 = true := @span_join (Z 7) 32 256 32 j_7_256_32 j_7_288_32
theorem j_7_320_64 : span (Z 7) 64 320 = true := @span_join (Z 7) 32 320 32 j_7_320_32 j_7_352_32
theorem j_7_384_64 : span (Z 7) 64 384 = true := @span_join (Z 7) 32 384 32 j_7_384_32 j_7_416_32
theorem j_7_448_64 : span (Z 7) 64 448 = true := @span_join (Z 7) 32 448 32 j_7_448_32 j_7_480_32
theorem j_7_512_64 : span (Z 7) 64 512 = true := @span_join (Z 7) 32 512 32 j_7_512_32 j_7_544_32
theorem j_7_576_64 : span (Z 7) 64 576 = true := @span_join (Z 7) 32 576 32 j_7_576_32 j_7_608_32
theorem j_7_640_64 : span (Z 7) 64 640 = true := @span_join (Z 7) 32 640 32 j_7_640_32 j_7_672_32
theorem j_7_704_64 : span (Z 7) 64 704 = true := @span_join (Z 7) 32 704 32 j_7_704_32 j_7_736_32
theorem j_7_0_128 : span (Z 7) 128 0 = true := @span_join (Z 7) 64 0 64 j_7_0_64 j_7_64_64
theorem j_7_128_128 : span (Z 7) 128 128 = true := @span_join (Z 7) 64 128 64 j_7_128_64 j_7_192_64
theorem j_7_256_128 : span (Z 7) 128 256 = true := @span_join (Z 7) 64 256 64 j_7_256_64 j_7_320_64
theorem j_7_384_128 : span (Z 7) 128 384 = true := @span_join (Z 7) 64 384 64 j_7_384_64 j_7_448_64
theorem j_7_512_128 : span (Z 7) 128 512 = true := @span_join (Z 7) 64 512 64 j_7_512_64 j_7_576_64
theorem j_7_640_128 : span (Z 7) 128 640 = true := @span_join (Z 7) 64 640 64 j_7_640_64 j_7_704_64
theorem j_7_0_256 : span (Z 7) 256 0 = true := @span_join (Z 7) 128 0 128 j_7_0_128 j_7_128_128
theorem j_7_256_256 : span (Z 7) 256 256 = true := @span_join (Z 7) 128 256 128 j_7_256_128 j_7_384_128
theorem j_7_512_256 : span (Z 7) 256 512 = true := @span_join (Z 7) 128 512 128 j_7_512_128 j_7_640_128
theorem j_7_0_512 : span (Z 7) 512 0 = true := @span_join (Z 7) 256 0 256 j_7_0_256 j_7_256_256
theorem j_7_512_278 : span (Z 7) 278 512 = true := @span_join (Z 7) 256 512 22 j_7_512_256 j_7_768_22
theorem j_7_0_790 : span (Z 7) 790 0 = true := @span_join (Z 7) 512 0 278 j_7_0_512 j_7_512_278
theorem z_7 : span (Z 7) 790 0 = true := j_7_0_790
set_option maxRecDepth 1000000 in
theorem h_8_0_16 : span (Z 8) 16 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_16_16 : span (Z 8) 16 16 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_32_16 : span (Z 8) 16 32 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_48_1 : span (Z 8) 1 48 = true := by decide +kernel
theorem j_8_0_32 : span (Z 8) 32 0 = true := @span_join (Z 8) 16 0 16 h_8_0_16 h_8_16_16
theorem j_8_32_17 : span (Z 8) 17 32 = true := @span_join (Z 8) 16 32 1 h_8_32_16 h_8_48_1
theorem j_8_0_49 : span (Z 8) 49 0 = true := @span_join (Z 8) 32 0 17 j_8_0_32 j_8_32_17
theorem z_8 : span (Z 8) 49 0 = true := j_8_0_49
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower6 : ∀ t : ℕ, HasCircuitSize 6 f6 t → 10 ≤ t := by
  refine prove_base 6 64 9 f6 rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (13 : ℕ).testBit i.val, by decide +kernel⟩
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

theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 11 ≤ t :=
  essential_drop ⟨6, by decide⟩ false fT f6
    (by decide +kernel)
    (rowVec 7 3) (rowVec 7 67) (by decide) (by decide +kernel)
    (rowVec 6 0) (rowVec 6 13) (by decide +kernel)
    10 lower6

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [16]⟩], 17⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_97396__k11

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_97396__k11 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4254265151996351788821252277616467967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4254265151996351788821252277616467967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97396__k11.upper, PEqualNP.Outside.V_meta_97396__k11.lower⟩
