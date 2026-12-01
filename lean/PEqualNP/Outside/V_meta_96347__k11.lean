import PEqualNP.Defs
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.V_meta_96347__k11
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x500371115113f) 64) 0x50505371515153f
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
def f6 : BFn 6 := fun x => (1407611393347903 : ℕ).testBit (tableIndex x)
set_option maxRecDepth 1000000 in
def rowsT : List ℕ := [9, 13, 17, 19, 21, 25, 29, 35, 49, 51, 6, 7, 10, 14, 22, 26, 30, 35, 38, 39, 6, 7, 22, 38, 52, 54, 9, 10, 11, 13, 26, 40, 41, 42, 44, 45, 56, 58, 17, 19, 21, 49, 52, 53, 35, 40, 44, 52, 56, 60, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 8, 12, 16, 18, 20, 24, 28, 34, 48, 50, 4, 5, 8, 12, 20, 24, 28, 33, 36, 37, 2, 3, 18, 34, 48, 50, 1, 2, 3, 5, 18, 32, 33, 34, 36, 37, 48, 50, 1, 3, 5, 33, 36, 37, 3, 8, 12, 20, 24, 28, 0, 1, 3, 5, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 48, 50, 0, 1, 2, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 48, 50, 0, 2, 3, 4, 5, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 48, 50, 0, 1, 3, 4, 5, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 37, 48, 50, 0, 1, 2, 4, 5, 8]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x4890162405090022, 0x40381bc9342a0800, 0xfc0000fffffffff0, 0x1bc9342a0bff], fw [0x1220848821a20848, 0x821010a25af00288, 0xffffff00003fffff, 0xfffc10a25afffe88], fw [0x60c538314e0c5283, 0x14a2cd0c200d6c52, 0x3fffff, 0xfffecd0c23fd6c52], fw [0x8006200188006300, 0x18c360000001b063, 0xffffffffffc00000, 0x3603ffc01b063], fw [0x307c0c1f0307c0c, 0x1f0380304341c37c, 0x0, 0x38ff04341c37c], fw [0x3f800fe003f800f, 0xe0000e3f838e0380, 0x0, 0x3fe3f838e0380]]
def NN : ℕ → ℕ
  | 3 => 1
  | 4 => 9
  | 5 => 147
  | 6 => 964
  | 7 => 885
  | 8 => 51
  | 9 => 1
  | _ => 0
set_option maxRecDepth 1000000 in
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff6e2f7b74]]
set_option maxRecDepth 1000000 in
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff29b5be, 0xdbf2865ec910df1a, 0xb65289ad8d5be112, 0x6cce37876a151063, 0x5913d8884bc43f3c]]
set_option maxRecDepth 1000000 in
def HTl5 : List ℕ := [fw [0x544c531d53c854e0, 0x52701a79513333e4, 0x5081cd0e4c1c9264, 0x4bdcc018497befd6, 0x47a9d42b4284dca5, 0x42579dfe422d69dd, 0x42295965419a66f6, 0x3fb695ec3d495ad0, 0x3a1ef13937a243ff, 0x3659433c3631dfe5, 0x34b8babc349fd61d, 0x32cafeaf32713cf1, 0x31a8fadd2cf749f7, 0x2c15e08a2be4b81d, 0x2882146a274a0698, 0x26522382255cf6dc, 0x24fc09472204889c, 0x216e433d2074c9d6, 0x1d86497b1d056170, 0x1cd1bcb51cbe9457, 0x19e7f187197507c1, 0x1798463814a6c6bc, 0x1392e77312119ecc, 0x11216dd711026cbf, 0x10f6cfa310ec46b7, 0x10aae553109fe5e9, 0x106d0b620e79745d, 0xe32aacd0b245a5b, 0xaed81be08ecb688, 0x8c76cf402c44a7b, 0x24dc1ea01594bf0, 0x13f3b18010f3ed1], fw [0xe20abdcfdf45afc1, 0xdec81a30dcc4c98a, 0xdc419242dad509ba, 0xda1525ded76f11f1, 0xd41d8dffd2af2739, 0xd1ff456ed0a6feb1, 0xcf0ab712cee448e4, 0xce7fd3c2ccd9b84f, 0xcb9b6c51c6cbbd97, 0xc4fe474cc434e532, 0xc255c269c000f897, 0xbc2a3fbdbabbc6cb, 0xb6e44b78b3cc4a70, 0xb336a5f8b2381e9c, 0xb194e61bae15a13d, 0xadbdf035ac37dc2b, 0xac2f1ac8ab4724f8, 0xa9417c2aa8f012fe, 0xa655a324a5702a00, 0x9e7409a59e4fe6ac, 0x9e452f3f9aa643af, 0x978b2d1d90ea4894, 0x8de774878a3a1dbe, 0x89417601871d0177, 0x863ff99b843983fa, 0x83440e6180072dcf, 0x7ea8d13c77afffe8, 0x773ef32176977b24, 0x74c6bc4164a245e3, 0x6021da23598f9801, 0x5911493f57364a2f, 0x56dd2ec256a5497c], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff23285, 0xffbccb1ffebbef16, 0xfddebde5fd4f9003, 0xfc50de5ffb5a2c2f, 0xf93ded75f8335690, 0xf2edd894f29dbb56, 0xf05d8e76eebf27f6, 0xeda7e44feb40efc0, 0xeaf432d0eaec3214, 0xea98cfbfe647ca01]]
set_option maxRecDepth 1000000 in
def HTl6 : List ℕ := [fw [0x110af18110e8cadb, 0x10d4283f10a0c521, 0x109fe5e910934f03, 0x105c766610305310, 0x101d290310169d9a, 0xfdfeb680eaf9f18, 0xe9b63010e8f7d09, 0xe70f4370e36619c, 0xe32aacd0dfe7c56, 0xdc8e5f30d9603a2, 0xd7f9d340d6f21d9, 0xd4856e10d07d3ce, 0xd0723f20cd1ce5d, 0xcb674550c1a5d04, 0xc0a24a10bebc4f3, 0xb7f66f10b42b232, 0xae0a4390abe9ec3, 0xaa88fec0aa05d67, 0xa8e9e110a5993d7, 0x9796eb508cddeef, 0x88a54f3085e9f8c, 0x814213a080e2f4f, 0x7adc34807609ba7, 0x7146ac806f9a254, 0x6dc342105e3c0a8, 0x5cee0c0056b12a6, 0x5612732054e0435, 0x481cbb00430c904, 0x42ae3c302be84b0, 0x2676fa101bfd30c, 0x16aad4e015389ab, 0xd522b0008c4cba], fw [0x2122f25120f9b85f, 0x20f5b1132058b89a, 0x1ee96c7a1eb0dab5, 0x1e2b71a61d4b5b4c, 0x1d3297bb1cdfcfff, 0x1ccb07c11cc5a402, 0x1cc5273f1caafd3f, 0x1c578ee61c46aa05, 0x1c3f97cf1bfb8c2b, 0x1bc46bc21ba1b988, 0x1b95d3b11b8c53bd, 0x1b81bfb31af43658, 0x1aee4fa01ac350c6, 0x1a36918219fcc108, 0x19fb43cf19f21ac1, 0x19ad328518f8a5bf, 0x181018f517f9f01f, 0x17c4e5ac175dedc8, 0x172c714216c0a746, 0x1690627f168d3eed, 0x16716167165b3b5f, 0x1627aa591619d9fb, 0x160edc7215d8e773, 0x15ae8117145e2a89, 0x1453a9cc13e86905, 0x13a19f751368973c, 0x132e8ff412f857ae, 0x12bbd4b8128bc0be, 0x127c60241270d5fd, 0x1259ca62124dc813, 0x120d916711a6ab2a, 0x1185631311812359], fw [0x3258c8ef31ab02a4, 0x315b926f312c26dd, 0x2ff25b052f5ab7dd, 0x2f0932c22ebbaf7c, 0x2eb053682e44f862, 0x2e246b1f2e1d6674, 0x2dfe12502df5a07a, 0x2de0d4f22d929a47, 0x2cf71c682cc7cee1, 0x2cb254902c849fd8, 0x2c4fc3b52c38b7ca, 0x2c323d1e2bd7511d, 0x2bd689162b61fb37, 0x2b5b6fce2af98f4f, 0x2af5236c2acbeb84, 0x2ac649c12a75c570, 0x2a577c0a2a4cea8c, 0x299ff10a29529aa6, 0x288d29152866eac4, 0x27737d44268ea2bf, 0x26436cf225f308dd, 0x25eab4b225b7b5ec, 0x254ddb8a250e5e65, 0x24e9c526246dc85d, 0x242272eb23e14348, 0x23cf272723a371c0, 0x23934204239337e2, 0x232e2f1e22f53e23, 0x22f0ac2c2240b15d, 0x223db5fd221e149d, 0x220703ff2204889c, 0x2183dfe621323b6e], fw [0x4432becf43fa04b6, 0x43d0bd3543cb4c32, 0x438bf6cd42ddf5db, 0x42b84f7842696e8b, 0x425b8fa241647816, 0x409aa8db407cb92a, 0x3fd873973f2d4d9d, 0x3e4804713e357e60, 0x3e27f2f23e0eee54, 0x3d3a8a5d3d1138a7, 0x3cc8b21a3c3e8a93, 0x3bc837e43ba0d48d, 0x3b9a2b2b3b3a96cf, 0x3a43964839d8f310, 0x39b83c5839acd563, 0x39a2a2b739992297, 0x398f5801397043da, 0x38dbab0e38cb362c, 0x385cde363814c134, 0x37f44f6b37eba812, 0x37e186cb37a104f6, 0x37754f8f3743cbac, 0x372687b7371e1e3d, 0x36f9ac0536e68bbc, 0x36e465dc365649ae, 0x35f4a28a35972de5, 0x3530b0be351f5cbb, 0x34f204b934df5623, 0x34cb0df7347ca01e, 0x340e6c8d33f5381a, 0x33c92d09331eda48, 0x3311ee9332663e9f], fw [0x54926d415368d6a2, 0x533eaa6753285304, 0x5312cf8752ff84e7, 0x52eccda552cc3286, 0x52a732d152880499, 0x526b59eb52075c2f, 0x51ff768951b57ddd, 0x518b870c516c481e, 0x50cb9685509598aa, 0x5024285750106862, 0x4f806f1c4f7cf2f3, 0x4f76461c4f369204, 0x4f0dff3d4eeae47e, 0x4ee45ff74ec4548f, 0x4eadec314e06acbf, 0x4d86b0444d4e3726, 0x4d3460374d18c8d3, 0x4be4d8584b922941, 0x4b730b5c4b510292, 0x4b3e68904b151d89, 0x4b140ff34ab8698b, 0x4aa303c04a756fb0, 0x4a173fa6493ff8fb, 0x490fc17048c3e288, 0x48104e0247984e0d, 0x477d1f97475332a7, 0x47396473471c2351, 0x471bbcac4638637e, 0x4631e7fc45c3bd15, 0x45a2d8e044ed60cb, 0x44d366464484e7d4, 0x4482a26d445a196d], fw [0x635be03b6340892b, 0x62e994c562dfdd0c, 0x62a8222b61f209e6, 0x61c6585e61b0737f, 0x6196ff18617d35b2, 0x6178b36f6150d2ea, 0x613654c360e7ab14, 0x60b7049260a38dc7, 0x609aaf0460930825, 0x606389e15fd58afc, 0x5f9106f65f696f2f, 0x5f17521e5f158f69, 0x5f0663db5efe8ca9, 0x5ed32c425e725d73, 0x5e47c1035e38cf56, 0x5dbc47d95d3d91d5, 0x5d073f3d5cd8fc74, 0x5c90fa765c48c32d, 0x5c2cb0435c218355, 0x5c053daf5bff9265, 0x5b8b49fa5b4a5b4b, 0x5aee01205ac79477, 0x5a9707ca5a7de950, 0x5a66e6d759f97401, 0x59d5501d598a39e7, 0x596cb7b458364d6c, 0x57cbdeb3571b7e43, 0x56f4742356ab867d, 0x567f690355d30a46, 0x55b6810b559e6219, 0x5596921855282997, 0x55033af154d5a2e8], fw [0x7662afcd764a69a1, 0x75d42d7575ce5ec0, 0x75b5b3f175b35369, 0x754f1381750370f9, 0x7500851d74b988e3, 0x744ab0227439da74, 0x73e45fb773d6e8f2, 0x73c1d2c8737b1fa0, 0x7370c97073251cf8, 0x72dc55ae72605077, 0x72306e9e7214f9a5, 0x71c1646870911193, 0x6fb949656f896471, 0x6f84c6966f2c145b, 0x6ee8639c6e97a587, 0x6e837c9b6d65dde9, 0x6d5416766d1f8d8b, 0x6cac74d06c888850, 0x6c3c04556be81bed, 0x6b553a966b257d4a, 0x6ac0bf0d6ab86ae2, 0x6a9c54196a5146d2, 0x6a11cf4369d09ece, 0x69c188d8699d1862, 0x6995d05368aef978, 0x6825d11e67b4f09b, 0x67024d9b66f667c4, 0x6689ba44663d37ba, 0x65ae23c56590cecb, 0x656ed4176484cb2f, 0x641fd83463c5f4ee, 0x63c0c5dd63910f05], fw [0x876892dc874cfd6f, 0x872d8466872d3ea3, 0x86b88a298663e9ec, 0x863d7bbe86322e46, 0x8630811086134250, 0x86090d4685fd3d16, 0x85db3f148556e389, 0x852e320584fd395d, 0x84e07e8e84cd310e, 0x84cc60a28417c5e4, 0x83fa4e4683f3cbac, 0x82cebe4e82b7dcbf, 0x8265685a82555a6a, 0x8202006f81b3ef25, 0x810c621d80feecde, 0x8067e15b802fb04c, 0x7ffd23ba7fcba24c, 0x7f7c1b437f5047f0, 0x7e415e227debca98, 0x7d650d4e7d36dc1a, 0x7ce875727ccb7e35, 0x7ccb36b27cbd85a3, 0x7c577a267c4e5337, 0x7c380d827be193ba, 0x7ba85c157b46c32f, 0x7b24efb77ad5d92a, 0x7a67b29579be946b, 0x78c6342c7856a8fe, 0x781d5a3a77f41842, 0x778e70ef7787cf9c, 0x773ef321771d3996, 0x769a9a3e7677b0d7], fw [0x99a04a7f997fc795, 0x9963f0a998f035cd, 0x98e8199398bcd3c0, 0x986c8485981008e6, 0x97c5a97b979b00b9, 0x97467ba6972b9674, 0x96cd2cb9968d66db, 0x9640ca029639fe4e, 0x96114cca955f9122, 0x94f6c9bb94854a6f, 0x9430e456941dfc64, 0x93b1d454939ac51c, 0x935daa2b9301ed89, 0x929e7c1b9244c279, 0x91dd4f2391bc9ab2, 0x91b15c5191a4d430, 0x911330f49112cb11, 0x90eac97390ea4894, 0x908f637290759004, 0x8ff443bc8f7a39e4, 0x8f74c8228f2478e7, 0x8efcbfc98ea7b6f9, 0x8e9cac4c8e882fd8, 0x8dd9d71b8dabd832, 0x8ce509568ce41a73, 0x8be034a48b954371, 0x8af768cc8a1351d4, 0x89afecf9898a9c86, 0x8958784889406215, 0x890074ff88cb6127, 0x88b3030988b16797, 0x8871d54e879b77c7], fw [0xa876482da83d0220, 0xa829966ba7b6c150, 0xa769f284a750a2d6, 0xa7102fb9a6aed894, 0xa67e29afa63c32b5, 0xa62cf51ba62a6fb1, 0xa6185ad0a5a51e12, 0xa5943b3ba57188f2, 0xa57143f7a5686534, 0xa5011729a4c59315, 0xa457b0e6a4454733, 0xa405f4a2a3e5084e, 0xa39191a5a3616025, 0xa2d3a620a2ce1ccf, 0xa2b7e21ea2abfc47, 0xa272569aa20814d0, 0xa1f20299a177007a, 0xa171e45ea0c6b6ed, 0xa09fa563a057e2e7, 0xa0513dc3a03538fc, 0xa01538579fc18a77, 0x9f81d60e9f595868, 0x9f2d44579f1018b5, 0x9e930f789e5c4f4e, 0x9e27f1ff9dc8241b, 0x9db472659da0fcdb, 0x9d4a24749d081f14, 0x9c2932499bfbf4ba, 0x9bcfe9a99bacb38f, 0x9b7b8f9e9ae1032f, 0x9adf2a019a6c1849, 0x9a5ad6af99cf1ae5], fw [0xb55b20f8b537f0bf, 0xb4f1ef17b4a8c2dd, 0xb49d0c2cb455b1f3, 0xb43029bdb3fd637a, 0xb39afce3b38f170c, 0xb31bda29b2985d8b, 0xb28eba78b26e272c, 0xb2519fadb24cd817, 0xb211feedb19c444e, 0xb17ed082b1561efe, 0xb0b619a0b0aa6af6, 0xb02a0ff1aff3337a, 0xafdf27dcafd74edb, 0xaf8c896aaf7e915e, 0xaeb070d2aeb02d6e, 0xae638683ae4e33a8, 0xae4922c7ada99580, 0xad7bf040ad5c3cd8, 0xacfdd4f3acf248fe, 0xac8ba474ac579d45, 0xac25f969abf4205e, 0xabe1e6b5abd779d5, 0xabc41df4ab9fb0a7, 0xab00523daab99a56, 0xaa76278aaa694b1b, 0xaa624c42aa470b6e, 0xaa0bc31ea9f1123c, 0xa9ea16c5a9d35092, 0xa9b3ef09a99fee85, 0xa9963a9da9457578, 0xa944b04fa8f558fe, 0xa8f012fea8e94cc8], fw [0xc771309bc7293f8a, 0xc722ee1bc708f028, 0xc63e3bbdc61eb4d3, 0xc5e3dcbcc5da184d, 0xc58bdda2c550ae51, 0xc527fccdc4e4c0b9, 0xc465d20ec3c04fb0, 0xc3bc9ebec36e689f, 0xc317c020c2f7c1cd, 0xc2f2a6a1c2c8d61c, 0xc1993465c159bede, 0xc1253056c1096fa3, 0xc0ad3768c045e95d, 0xc03d0a0cc02abb73, 0xc0297b14bf71fd79, 0xbf3d10b5bf29da82, 0xbeddf884be8f863f, 0xbe8b7825be3b28ea, 0xbdffc976bdca6570, 0xbdbd3dabbd95ee68, 0xbcf6f986bce30881, 0xbc2a3fbdbc22bca0, 0xbc03bfeabc038a88, 0xbb9cb51bbb456707, 0xbb1e129dba1d7d50, 0xb9cd7637b93b3f18, 0xb9127b22b90cf64f, 0xb891e76cb8379c20, 0xb8172502b74b655f, 0xb703dac3b7020c51, 0xb6e2afd5b6443469, 0xb61521f0b5f6a521], fw [0xd8a16beed85eb25e, 0xd845728ad74d5bf0, 0xd740466ed6e60de5, 0xd6d94870d6bbdbdd, 0xd68a393bd675a23f, 0xd6615cd8d657fcdf, 0xd629fda5d60439d0, 0xd5716d9fd4ec5404, 0xd4df7c50d4645fbc, 0xd4533d8cd417c72c, 0xd38bdeb8d2fbb851, 0xd2d4a926d2c7012a, 0xd2bf2782d2b5c0f8, 0xd248acf7d23cd9a3, 0xd2278209d18b9846, 0xd17f0613d141245c, 0xd112089ad0b5b618, 0xcfad1ad7cf86475b, 0xcf6e92eacef1790d, 0xcedfcf17ced3e940, 0xce8c5881ce262e78, 0xcd911383ccded41e, 0xccd448c2cc3cd169, 0xcc3ab23fcc228d28, 0xcbe953fccb859c24, 0xcb622574cb48e765, 0xcb27dc2bcb0b31ee, 0xcaf7ca90caf053c9, 0xc9f4c7d4c9762b44, 0xc9171621c8b97d3f, 0xc8b22375c87aa0ac, 0xc7f64386c797c396], fw [0xea5c170ae9ffbd5b, 0xe9085c6ae8c7a691, 0xe88fe7b0e869a8fb, 0xe85e05fde7efa4d7, 0xe781a39de779b277, 0xe73c68f6e7099ae8, 0xe6bfb8c9e6b69b8b, 0xe6500422e624c9fd, 0xe5f95fd8e5ae67dd, 0xe57ff39fe54d22fa, 0xe5477a81e50c4e4d, 0xe503f430e4d1f352, 0xe3b6a2bce36cf61a, 0xe2b1ace6e2a5c70f, 0xe276fe8ae26eb30b, 0xe20abdcfe1d82a36, 0xe1b72810e186eeaa, 0xe1830df1e1721827, 0xe11eea81e075e195, 0xe000acbddf841a86, 0xdf814ac5df09e37d, 0xdea3396dde31a6d9, 0xddbb9ba3ddafefcd, 0xdd4e44d9dd1a7261, 0xdcde0699dcb629b1, 0xdc68b6e9dc553c1c, 0xdc5085e0dc41938f, 0xdc2c022adb0a06f2, 0xdadacdf7dabe5f59, 0xda02f63bd9f6a676, 0xd994c850d95dbb71, 0xd8ca9f0cd8b69e88], fw [0xfe40baeefe18096a, 0xfcf028aafc191b8f, 0xfb26cb62faf5d57b, 0xfae2d820fa21e1f1, 0xfa2053c4f976790d, 0xf93d26d0f91987b1, 0xf8c562b4f877c769, 0xf86496d0f85ccd3c, 0xf8233279f7ad891d, 0xf7a73a29f77b84c2, 0xf7794bc2f770d45e, 0xf72b3587f6e5fa24, 0xf5d66ba6f5b76e9f, 0xf554ebc0f53bdd30, 0xf53b78aaf536d530, 0xf513de79f4f0c850, 0xf4a28da5f43bffe4, 0xf42e1c9ef2edd894, 0xf258d182f23797ef, 0xf21b8b66f1d4978c, 0xf178240ef0e967ee, 0xf0afe468ef946426, 0xef344106ef14c19e, 0xef0e1c61eefb76d4, 0xee9829a7ee8f861f, 0xee7d9561eda7e44f, 0xed81abd7eccdc8d7, 0xec847780ec11ed91, 0xebb6bea9eb3600ca, 0xeaf8c842eae61100, 0xeacd485ceabe995f, 0xeab3651eea6c1572], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff030700fed3e959, 0xfe9e0e52fe4e8e8c]]
set_option maxRecDepth 1000000 in
def HTl7 : List ℕ := [fw [0x17a8a8bd172b932b, 0x16f01801169bc77b, 0x168dfb4715cb904d, 0x14607217140ccd8b, 0x1404f48a13cd80c2, 0x13a19f751348ae59, 0x126190be124dc813, 0x1197876e10169d9a, 0x10123a260ff1c3a3, 0xfbcabe70f701c3b, 0xf68f4940f664130, 0xe49a94e0e00f641, 0xda80c630d4856e1, 0xca733ed0c3fa57d, 0xbdc67c60b52b550, 0xb363dda0a714990, 0xa5993d709e13773, 0x9a7a35209709bc3, 0x88a54f3085e9f8c, 0x824c95f08028641, 0x7d6644907bd07b6, 0x78f05d406d9a1f6, 0x66a922905a75aa9, 0x59f8a0d05343f88, 0x4f4c7f904e5afdd, 0x47c0ee60447ee10, 0x40d02ff039c4b70, 0x327d2a402c0b527, 0x27d7c1e026d42cd, 0x2163e5b0179a757, 0xa2eb0700992bd5, 0x95f3750064ca28], fw [0x29916793296b3c25, 0x2952bc992930fe5b, 0x291a97422901b546, 0x28ecde97288efa0a, 0x28366918281bf758, 0x27737d44271d9fb3, 0x26f053a426c53cc2, 0x269662c8264c9089, 0x26336e8d25c7ad42, 0x255dfeb9251cc155, 0x24bf10c324b26842, 0x23b2946123475875, 0x22ffbc3022f0ac2c, 0x22dfca0522bd2bee, 0x22a749452219f1e7, 0x21b4ba752197c9f8, 0x2183dfe62174c494, 0x2133606a211abbb2, 0x2104c85920f9b85f, 0x20f0b45b207911bc, 0x20495bf52011834c, 0x200edc3c1f9e29f7, 0x1f408f0d1f2b6ebb, 0x1f2b65181e4f9a9e, 0x1e2b71a61e0aedd2, 0x1d551e9d1c7fa1a4, 0x1c2c38b41ba1b988, 0x19f421ad19d32adf, 0x19ad3285199502b9, 0x1909a6591862786e, 0x17fcc0a117f492da, 0x17eb54cc17bcbcbb], fw [0x3dcbd2de3db00824, 0x3cf3b2913cbf4eed, 0x3cbebc663c8c580d, 0x3c566c373c3e8a93, 0x3bf23a2b3b8e2e29, 0x3b64501f3b55927f, 0x3b3a96cf3a69b3f4, 0x3a4e4acb3a3a029f, 0x3a35d75e39bd1756, 0x399d3b49397043da, 0x38e7a6ee3789a956, 0x372687b736d54e1d, 0x36ca871736a97aca, 0x36356b7a35ffdc1a, 0x35a17c12354d2252, 0x3483c740341f4810, 0x33c92d093391405c, 0x330bc7fc33018eef, 0x32bad750327e2291, 0x30f1f70130ec85fe, 0x30734f672fc670b2, 0x2f2d39932e8c58c9, 0x2dbbe2a72da508ae, 0x2cf237a72ce62596, 0x2caab54c2c9d6fa3, 0x2c1c1f712c1097cc, 0x2bd7511d2ba3e2fc, 0x2b9ed64a2b49135f, 0x2ad73c722ac9fc4a, 0x2a6f85f02a5bc429, 0x2a4c5a822a0918c6, 0x29e0a32d29d6fde3], fw [0x5144ae4e50cb6a78, 0x504968a750106862, 0x500f6c284f600bf8, 0x4ef433934ee7922a, 0x4edbeeb14eaeeda3, 0x4e21eaff4e21493a, 0x4db2a4b74cbd8d5f, 0x4ca9e4314c8c7130, 0x4c4c2fe54c36c935, 0x4bfd19cb4b8a1730, 0x4b32b1bd49f19715, 0x49e9107149b62bb8, 0x49b2344249a1b377, 0x499df553493ff8fb, 0x490a8f2b48ccea04, 0x48ac83c648abb2bc, 0x48751c7b484b0d82, 0x47fabe4746ffbc01, 0x46d36cbe465a4020, 0x4638637e461c0ea6, 0x45e162b245a2d8e0, 0x458379544566e205, 0x45050b0c44be0a18, 0x43d0bd3543c3edaf, 0x437de2fc41eaa61f, 0x41a04ac1419aeea9, 0x41091fd340a98b77, 0x40a2d0ed404432aa, 0x402494014003c9c6, 0x3faecccc3f8d031f, 0x3f47e7b83f1b66a4, 0x3f11975f3e244c25], fw [0x65168c1d64639fb2, 0x63e1521b636139a3, 0x631d50ce62d6edbd, 0x627633e561ea18e0, 0x6178b36f612c836c, 0x60f9215f60abb439, 0x606389e16008a704, 0x5ffe7fc85fecddf8, 0x5f9106f65f8e7e67, 0x5f8446765f237b2a, 0x5edc75555ec3255e, 0x5e6716315dd75c89, 0x5d8627f55d529673, 0x5d49322f5d41592e, 0x5d317d725d0532ad, 0x5cca76d15cbc332e, 0x5bee5dab5aba92ff, 0x5a99467d5a443e13, 0x59edec7559d5386b, 0x59691e59592e2847, 0x59018fe958e36e94, 0x58cb173858364d6c, 0x5825bb9757f6f941, 0x57d3b767573d5ae5, 0x571b7e43569e697b, 0x55ec425255ba3f1e, 0x55b6810b55931cff, 0x557aa9925505571d, 0x54aee78754735714, 0x538084ed5367449a, 0x533eaa67523a3609, 0x522e52b1518b85b3], fw [0x78c5f77d774bd8c1, 0x77348ba077305910, 0x76f6a10775e8b919, 0x75de18b175aec903, 0x7533f2c775283e0d, 0x7523984a74ff611d, 0x74f8591974f0ad29, 0x74db3aee747d9208, 0x7472fa7b74674ee9, 0x7449cbcb741fa49e, 0x74196edc740f2f6c, 0x73fda2d97388bf26, 0x737bef7a735971f0, 0x728e823372605077, 0x711b88127071992c, 0x6fe8b86c6fc03b7a, 0x6f307d806ec41ffd, 0x6de84d726dc827d3, 0x6d673eb16c714243, 0x6c6c4bce6c655c6c, 0x6c1ace1a6bf99092, 0x6b05c2e26ae849e6, 0x6abfe9886ab86ae2, 0x69f3bfd7694c8761, 0x6934e996691c6168, 0x68fe33de68babf4b, 0x68af7dd368aef978, 0x6838a77a67e4d2d6, 0x67385ab6673081b5, 0x6705f3c066ec8249, 0x66a059596695154b, 0x6668bdfc65e871e2], fw [0x89d6ddbd89aff680, 0x8939d828892d1fa6, 0x890074ff88a75e3e, 0x8891b0d4887af9fb, 0x885018958844d84a, 0x8760b0c9872d8466, 0x866de18686322e46, 0x85d908af85c8bcb1, 0x857bb029850a78de, 0x84f24a3184eb0feb, 0x845fc0e084340412, 0x840afe3e83a61898, 0x837d79ae82f44bcc, 0x82decefe8233d623, 0x81f0a9ec813236c8, 0x812d441681250c9e, 0x8124226780c39993, 0x8093e45f8067e15b, 0x8057df95804308c1, 0x7fc3795b7fbe0e35, 0x7f74b29b7f480cb3, 0x7f14811d7eca6375, 0x7e7f7d327e622302, 0x7e11a22e7dc59da6, 0x7d8890be7d77e7ad, 0x7d75f31d7d25d5e8, 0x7cf52a967ccb36b2, 0x7cbf904b7c3fafae, 0x7be6a57f7ba3044d, 0x7b7730fa7af35f65, 0x79cbfe1d79b9db02, 0x79b9a4ca798f3db8], fw [0x9b1b1d209ab9f882, 0x9a44281d9a1cf2ed, 0x99c44f66999fd8fe, 0x9963f0a998f8b3a1, 0x97cd689e97b3b721, 0x972050f99707ec39, 0x96fc015c96e7d681, 0x96cd2cb99666af44, 0x9639fe4e96114cca, 0x9603324c95fd9b2c, 0x95f9f20395633864, 0x9542dba595171ed7, 0x9502478a94ff21e5, 0x94fead3693f72480, 0x93c1e9c393a1af6f, 0x92ddf9129290aaf5, 0x926339cc923400d1, 0x91dfe968914fd950, 0x9112cb1190edfb2a, 0x9057cd6090521343, 0x8fb7e5388f74c822, 0x8f2478e78ea52e6a, 0x8e6bab838e3a55cf, 0x8e1ab2ff8dd8455b, 0x8d78a8198d0a6850, 0x8d0a12d08cfd2cee, 0x8cb5b2a38c7e3d39, 0x8bd67a2a8bb66b60, 0x8b53195f8b379867, 0x8b131f038ab98907, 0x8aaf18e28a08f231, 0x8a018c9789f3c092], fw [0xaab9b450aa6643cd, 0xaa470b6ea9d35484, 0xa9b07db7a99fee85, 0xa990cac9a966e3ea, 0xa930cf7da91d178f, 0xa9011ccaa8d054cd, 0xa8b04817a85fdfce, 0xa8429ac8a829966b, 0xa7eb06fea6e0d906, 0xa6c8bb7da66288c4, 0xa6063ed6a5fa399c, 0xa5f3eb16a5eb19bc, 0xa59d4e15a5686534, 0xa5200752a5011729, 0xa4020420a3e5084e, 0xa3576327a2e0b76f, 0xa2a582fda2568fe8, 0xa25158bba23df48d, 0xa23c93fea1fd3fb9, 0xa0fa5364a057e2e7, 0xa0371c659fe91a8a, 0x9fcd442e9fb738d7, 0x9f88492f9efdcdc4, 0x9efb6c0b9ed2e551, 0x9e5f2a759e28ead1, 0x9e1dbfe19e0698ba, 0x9dc8b2f99dc8241b, 0x9d98cd689d09f561, 0x9cfefd759ceb0d21, 0x9c9a8b1c9be7ecfa, 0x9b9174ff9b5e8172, 0x9b494fe79b22f621], fw [0xbb456707bb421b03, 0xbaeac496badcdeeb, 0xbacd1b63bab66f49, 0xba5ff0b7b9d06961, 0xb9c5c8e5b9c0a276, 0xb9be936bb9ac6d66, 0xb91e7b31b8fe0bb4, 0xb8edccc0b8dd9f9c, 0xb870b63db86593c7, 0xb6e2afd5b6d740ed, 0xb6b5aa43b659b0c8, 0xb5fecab6b5e32758, 0xb5cef9d2b54e1c84, 0xb5464383b492602c, 0xb408fa34b3bd2850, 0xb39afce3b38f170c, 0xb2b4fee0b24f0855, 0xb1f28f6bb1db645d, 0xb1628318b133129c, 0xb09659aab05bf10b, 0xaff3337aafd179ef, 0xafbd5357afb60016, 0xaf9050d4af42453a, 0xaf06bbf7aeb8c348, 0xaeb1760fae886dce, 0xae6c36c0adea3cb3, 0xad87fb09ad6d9ea5, 0xac94ab84ac0610e6, 0xabfe37e5abc41df4, 0xab9c9f94ab996459, 0xab96e577ab39d9ec, 0xab0c32e5aabacc1c], fw [0xc9fd957cc9d4c6b6, 0xc9d0a885c9c9a4ad, 0xc97780edc8ffddff, 0xc8da562ec81f3798, 0xc77ae29ec77226e3, 0xc74ae31ac7430a19, 0xc72b8d6dc6fc1593, 0xc6c9e1fec66db5cd, 0xc63e3bbdc5da184d, 0xc5a6e07fc58bdda2, 0xc53a74bbc52d94be, 0xc4e09c55c42dceda, 0xc3fe7ae7c3fbaff4, 0xc3e2a33dc3a280a3, 0xc39819a5c3712c3a, 0xc32fd932c2efff35, 0xc2d899c6c2a0031d, 0xc2459dddc23cc41c, 0xc1993465c17fdc8a, 0xc13f0bd0c134e4e7, 0xc10a8b44c0ffcd2b, 0xc050a23fc02711c4, 0xbfbd3c17bfa1541f, 0xbf6e7d63bf6cca82, 0xbf0119dabeef5f0c, 0xbeeb2da7becd5778, 0xbe4cf587bdf68d92, 0xbd825b86bd1a04f9, 0xbceef55ebce4a8f0, 0xbc940f9ebbc5f9ed, 0xbbbf4329bb9cb51b, 0xbb8dd2b3bb83f63e], fw [0xdc4c9ca2dc42f7fb, 0xdc2c022adc1a5db6, 0xdc1803abdbc6f187, 0xdbba0ba5db98f24d, 0xdb7ba5c0db1cc0e9, 0xdb14e7e8da8761f3, 0xda22e2e8d9e0d069, 0xd9cffdbad97af746, 0xd95dbb71d87855cc, 0xd83d7605d7ee8228, 0xd7df3058d701b701, 0xd61d8f80d5fb417d, 0xd5ef0a12d5d32102, 0xd5c3b71ad5bbb15a, 0xd546a908d510e99f, 0xd501c9bfd4c5be02, 0xd4859b68d477fee3, 0xd3d3b5f5d30247c2, 0xd2ef0686d262f74f, 0xd250e6afd23cd9a3, 0xd2311b8ad21f98be, 0xd1eedee2d18c7d39, 0xd16d3febd1231e08, 0xd092aa7ecfada9b5, 0xcf7dc424cf6e92ea, 0xcf41a734cf0cb060, 0xce9ef932cdef2e82, 0xcd91d021cce02543, 0xccaf7d6bcc9eef3e, 0xcb8da97bcb240d6e, 0xcb0b31eecafad24a, 0xca73ae72ca3b79d7], fw [0xf13225e5f11ac56f, 0xf0fad344f031ec43, 0xefca6d9cef14c19e, 0xeec31b1eee775112, 0xedfedc58edb84ac2, 0xedab3de1eda7c983, 0xed46f17eecf906d1, 0xeca77163ec9b6605, 0xec8c1eb0ec788f90, 0xec5db7cbec2440cc, 0xec1fc65deb900b8f, 0xeb78f8a2eafb086c, 0xeae61100eac574b3, 0xeaaea502e9cd1f4c, 0xe8d6a255e779b277, 0xe74ec953e742fd5e, 0xe67d81ade639a3c0, 0xe609863de5477a81, 0xe4b6d0bae484ef07, 0xe4504f3de3e6068c, 0xe3a9c0ede2c00377, 0xe26eb30be2351845, 0xe19af6d2e1093f6e, 0xe07f46efe04c3f3e, 0xe017b87fdf659b1e, 0xdf529561df2dec5f, 0xdf03bcf8df00aa17, 0xdedcebd9deccb019, 0xde31a6d9ddeb07a2, 0xdde32ea1ddcda706, 0xdd9f59bbdd8a7011, 0xdca70e5fdc68b6e9], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffba2ee, 0xfff20ee7fef45070, 0xfe8e58a6fe7bb6cd, 0xfddb879ffd1ddb77, 0xfcc4f199fc8850d9, 0xfc191b8ffbdbd542, 0xfbc8a663fbb34c42, 0xfae2d820fab6352e, 0xfaaa6d52faa8fdc1, 0xfaa2122afa69f66c, 0xfa3728b0fa240f9f, 0xf9923405f976790d, 0xf8e42beff85e8a00, 0xf85ccd3cf8188253, 0xf7d5ebfff71cbe85, 0xf6aa0349f6726823, 0xf6370097f6197e45, 0xf5df01fbf57d1061, 0xf5682129f5640fda, 0xf53d3c22f4b4bc20, 0xf44fb3b7f42a9499, 0xf410dc2af347a964, 0xf33898eaf2edd894, 0xf2b5d582f2aec9a8, 0xf28119f0f1ecacbb, 0xf1b82e31f19a6154, 0xf16261b4f15c4de0]]
set_option maxRecDepth 1000000 in
def HTl8 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffe8e58a6, 0xf85ccd3cf71cbe85, 0xf16261b4ef14c19e, 0xe4b6d0bade31a6d9, 0xd61d8f80d4859b68, 0xc39819a5c2459ddd, 0xbab66f49afb60016, 0xac0610e6abfe37e5, 0xaa470b6ea7eb06fe, 0xa5fa399ca057e2e7, 0x9f88492f9d98cd68, 0x9ab9f88295171ed7, 0x93c1e9c39057cd60, 0x8e6bab838dd8455b, 0x8aaf18e284f24a31, 0x7ba3044d774bd8c1, 0x7071992c6de84d72, 0x65e871e2631d50ce, 0x5a99467d592e2847, 0x571b7e434eaeeda3, 0x4566e20540a98b77, 0x3a35d75e35ffdc1a, 0x30f1f7012ad73c72, 0x20f9b85f20495bf5, 0x1e2b71a617bcbcbb, 0xda80c630a5993d7]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 1
  | 5 => 3
  | 6 => 16
  | 7 => 14
  | 8 => 1
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0x6e2f7b74
  | 4 => 0x4bc43f3c
  | 5 => fw [0xe647ca01, 0x56a5497c010f3ed1]
  | 6 => fw [0xfe4e8e8cea6c1572, 0xd8b69e88c797c396, 0xb5f6a521a8e94cc8, 0x99cf1ae5879b77c7, 0x7677b0d763910f05, 0x54d5a2e8445a196d, 0x32663e9f21323b6e, 0x11812359008c4cba]
  | 7 => fw [0xf15c4de0dc68b6e9, 0xca3b79d7bb83f63e, 0xaabacc1c9b22f621, 0x89f3c092798f3db8, 0x65e871e2518b85b3, 0x3e244c2529d6fde3, 0x17bcbcbb0064ca28]
  | 8 => 0xa5993d7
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
set_option maxRecDepth 1000000 in
def PTl3 : List ℕ := [0x320]
set_option maxRecDepth 1000000 in
def PTl4 : List ℕ := [fw [0x2531000213400, 0x4d214003c340003, 0xc320003d21300373, 0x30002f2240033221]]
set_option maxRecDepth 1000000 in
def PTl5 : List ℕ := [fw [0x11f312024f35003, 0x78340010e221003b, 0x100017f320019333, 0x131500ee2210, 0x3af34001ae350014, 0xd34000ee23001e93, 0x3003a5340039f314, 0x397324037b32500, 0xe931303333500209, 0x30401bd33003bb35, 0x1e3350021c1000, 0xe43300033224035, 0xd34001c234003553, 0x1401c363002fa340, 0x34c335034231403, 0xc3320002c3210221, 0x35000df330007c35, 0x32c31401822300, 0x2ba33002de230016, 0x7350025c2010281a, 0x1400821040212202, 0x29434001a734002, 0x7435002fb3400397, 0x215033334002f731, 0x401a735001822040, 0x2e6314003031302c, 0xe3150378213002d3, 0x4003a6240003bb01], fw [0x39c10400b134002, 0x81100038c104021a, 0x34001bb340037431, 0x4002f10001903400, 0x11b22001f020502b, 0xa310011734001f93, 0x150203215012d304, 0x6533001e220501, 0x7021501683300306, 0x312033b340039c10, 0x22b350038c1000, 0x53500065310011, 0xe35000c830401853, 0x14024331300b7240, 0x2f034002d510400, 0x4034000fd33003a0, 0x330010734000fc34, 0xf135001dc2150, 0x1333150117350027, 0xd340021cb0200f33, 0x40011e3300250341, 0x193350032933001, 0xe2221021c104004c, 0x34000b933402f833, 0xf133002713500, 0x1d03400106204004, 0x350003434000c73, 0x4000303140093340], fw [0x2c63, 0x14003b10402c1314, 0x2be312002f10401, 0x8220501c310001eb, 0x20102a5314028c31, 0x4010733003b53150, 0x273314026d314008, 0x210000df34003533, 0x30025f3340221340]]
set_option maxRecDepth 1000000 in
def PTl6 : List ℕ := [fw [0x30320602b935000, 0xed350025b33002af, 0x3400176360014f20, 0x4034721500b13040, 0x5a10501a9361000, 0x92400129340032c3, 0x3002db2050231330, 0x2ac314030134002, 0xd21201f0350024f, 0x3400178330004f10, 0x5001a61001a23610, 0x21d3500073351029, 0xb71002a6341027f1, 0x29f31502ef104, 0x2bc204004a10502, 0x9435002d934002cc, 0x221033a101032920, 0x6029433500273600, 0x218103022b240035, 0xa360008222102712, 0x60130204028d350, 0x2c1360003270302, 0xa10202e3204036b, 0xb34020436002ba20, 0x500f13600367b240, 0x3510500e4a51014, 0xf206003210502ce1, 0x400d6b420236340], fw [0xf360033a10402, 0xbc2030348e03035c, 0x3600156230033a10, 0x2e320502e73300, 0xe206032710401d, 0xf204027836002143, 0x3001cb301008bb04, 0x2e6206015210403, 0x48500010fa0302db, 0x31500aa2030246a0, 0x2008b10501eeb310, 0x10d3500042221026, 0x33300022204014a1, 0x201d0360004c360, 0x1b1304014235002, 0xfe21501f23300293, 0x3400152100007510, 0x502b730601e42020, 0x1763400270330024, 0x4350008b10000953, 0x6003492030287340, 0x29333002f834000, 0x1fb3403512060054, 0x35000f4350005235, 0x34920400e41000, 0x1361016c350023, 0xd101006610502ba3, 0x1502873300260615], fw [0x2d936000c235000, 0x9a20301233600198, 0x3400137100004320, 0x400943400348f340, 0x642500189340035, 0xf350036b10400e22, 0x5008922102ac101, 0x319312036710401, 0x7635000d0350035d, 0x2060066b14001236, 0x186340007f2030, 0x10a30400b8105008, 0xd221003b36002c53, 0x50005f10000dc330, 0xb310502aa34001, 0xbb601016e20300ac, 0x1050129360004fb3, 0x401b4100006c3600, 0x348e100152b24008, 0xe3600348e1401141, 0x2fe325027e360, 0xe4b31014ab4200, 0x79360028210300ad, 0x360031730102f431, 0x50047b5102187030, 0x6e3600255205009, 0x5340014720302ef3, 0x14029d3300143206], fw [0x32104022471400, 0xaf22100632030318, 0x203019d32100acb3, 0x401ec33001031050, 0x2ef10100d1b40035, 0x9335014a62000fc1, 0x50300a020282703, 0x3543400348f2400, 0x8432103373260302, 0x340001f104000b35, 0x2f836000e33400, 0xca324001a104034, 0x8e3402af10002043, 0x5000c1314006a304, 0x19ca51004f10101, 0xba341007336100e4, 0x105020a10001d122, 0x100a730502783400, 0xbb36002ce103016, 0xe20500a436003383, 0x1503671000164a03, 0x2fb34002a930600, 0xb3100001936000cd, 0x350032e315023636, 0x2492210348e240, 0x1ae2050257100012, 0xa205031b30602a63, 0x5102c310200c3330], fw [0x1b100034c34000, 0x40205009535000c4, 0x33002cc205032710, 0x2005e34001ba3610, 0x34840000ff36002c, 0xe70301f1b2400672, 0x210230b4001efb24, 0x19315013710502, 0xaca21004f1040133, 0x1050080206000f35, 0x15330103743160, 0xd6b450006350014, 0xd350012f10503723, 0x6004a1040353350, 0xc634000cf22102, 0xe320302933600129, 0x350036830502a930, 0x5014e20500a02400, 0x1b2a030143203035, 0x33400197301023d7, 0x14024b3010287360, 0x1f110400cf23001, 0xef104007d20602e5, 0x30601f234000c631, 0x2010f105008b6250, 0x348f04018636000e, 0xf351036d340014e2, 0x6036a3150368315], fw [0xd722502fda0203, 0x67102003630602b1, 0x22102c930600d1b3, 0x4532500327040, 0x164105015d35000a, 0xd350025635001f23, 0x6000fb3600043335, 0x2b9340002936000, 0x40315036634001fe, 0x350034033002fd70, 0x2010922102576400, 0x3d35002fc230001, 0xe22102aeb3002dd3, 0x1008b1040362205, 0x3931502c630103, 0x6020300ce2040206, 0x36002e5305024030, 0x602c733001063310, 0x14c350023f340035, 0x9230031cb3100b37, 0x14002935000fb350, 0x152105008534000, 0xb721500af206014a, 0x105033a10302c310, 0x28d340011f3140, 0xd5350002734000a, 0x6206004e20502d87, 0x4034a3400066104], fw [0xb0340004924001, 0x1120303032050157, 0x22101ba35101b210, 0x5006b30502461000, 0x23f360008a315004, 0x8330014f20501212, 0x401a23510109206, 0x86315022020602, 0x3a100001f10300d2, 0x36100ec360007b33, 0x1017836003512400, 0x276340019c105016, 0xd36100d536002cf3, 0x1009c205006b315, 0x24e34000b310402, 0xbc206001aa04024c, 0x221036d35000ac10, 0x4027636002466100, 0x1ad3500130205016, 0x32400b3a02014b3, 0x5024672502c8221, 0x43205018635000, 0xcc360012f1000032, 0xa100050325019e35, 0x1013f360003c3160, 0xeb204001933002a, 0xc714036b1030348f, 0x30016360031d230], fw [0x35a350015020600, 0x8724002fb35002ae, 0x730000634002c3b2, 0x4004f10302f83500, 0x3d36002d0221015, 0x2103014430601ef1, 0x500553400348f14, 0x27835000bb34003, 0x622040114b5000d1, 0x10001f23500047a0, 0x10022205026e3610, 0xdb2050166204035, 0x336001942210348f, 0x201d035001db105, 0x349206004aa1400, 0xa831500a633501d5, 0x10500c2330019cb0, 0x4032330602d93500, 0x260100002735001b, 0xc350004320602c31, 0x4009e3250129225, 0x9c315034a35000, 0x9a33102693500086, 0x30500ef36100f022, 0x102ef71401bb1050, 0x195312008820500d, 0x610502ae33001712, 0x2101a93510032a04], fw [0x2b8350008536002, 0x3d10503485040047, 0x100023a105013d35, 0x79350023f3500, 0xf9315023010500e, 0xc34001ad36000df2, 0x302023610209350, 0x9934001d510001, 0x26360036d33000e4, 0xa41022410500c234, 0x1b4b4002153500, 0x222105019e361026, 0x715004e203018b3, 0x100e4a31026c301, 0x35d20501ad34001, 0x6a30102303400207, 0x35000a026000b372, 0x500db31502181050, 0x11d3500047b3102b, 0xd35000ad34000d73, 0x15035433000d3335, 0x20a105019e34101, 0xc4360009835002ba, 0x321017d313030061, 0x8334000b92050, 0x243221010f10400c, 0x731501b3221026d1, 0x2e624000c4350], fw [0xa910000cd33001, 0xc32050259306012a, 0x3250157230020ab2, 0x4016320401283250, 0x7c3210300725034, 0x8e040327b2303001, 0x5fa05026e351, 0x121315002733002, 0x3d10001db100024f, 0x3600164104032710, 0x5a704004e2060, 0x11e3150231314007, 0x7305026110502601, 0x500d82400238351, 0x29434000ac10301, 0x1531502ae10002af, 0x740033a102023074, 0x2bf22101f1b250, 0x286340036b10000b, 0x360020c36002571, 0x2010d3150230720, 0x1f3250020934000, 0x8e34000e335002f3, 0x221031c100032710, 0x302b120500f23160, 0x2363500172360024, 0x6105017d35001852, 0x601dbb240263350], fw [0x2af105031935001, 0xed30602ac1050016, 0x3400240221018a10, 0x5334000402040, 0x23db1402d2205034, 0xa360023f33003422, 0x21028d3300293350, 0x1f110300f536002, 0x7035000ee340029b, 0x1050288350024f35, 0x37134001473150, 0x1463150368304028, 0x7350003d34000c43, 0x6001212050262324, 0x224b1400d610402, 0xe6250036b10202bc, 0x20500d1a1502d220, 0x601db10303671030, 0x636000bb350021, 0xb221013b32500d61, 0x513610282105, 0x35a340017935002, 0x7f105033ab3200ab, 0x221009f100026a35, 0x34840401443050, 0x218b34023834101f, 0x321014a100004e2, 0x400d1330019ca41], fw [0xe4b51028636001, 0x842210192325027a, 0x2400246625026336, 0x2a3221001fb320, 0x2c73500132340028, 0x2b34033f34001673, 0x502b93600229215, 0xbb33001db10401, 0x8c2060116205035b, 0x10002d8105012120, 0x601ca35000793400, 0x2ac100021b206026, 0xdb51026334000163, 0x50034f36100b8704, 0x2a636100e4b4102, 0xce10501be3500206, 0x34002c5340017834, 0x23633002e32060, 0x261b140348100016, 0x7315025c306027c3, 0x60001f102010fa04, 0x204340023136002, 0x8d36000173500120, 0x2500270340020635, 0x33c22101b21040, 0x36bb3200b1305016, 0xe20601d9360011b2, 0x400367b2300a5301], fw [0x1a234101d731502, 0x2610000c43400277, 0x2050224104023836, 0x100ab3310164a040, 0x114730019c100003, 0x93210348e0200293, 0x4000d534001e2206, 0xe3360031c10502, 0xc3b2502ef1000105, 0x22100fc70402d121, 0x2016833001521020, 0x349205010a305021, 0x8104024536003151, 0x5007933002afb40, 0x224710014a10402, 0xa10402afb41004f, 0x102017a230009c20, 0x402acb1401f11000, 0x19f205004b34002c, 0x7340014833002c93, 0x3001b32060053360, 0x1ee100030010502, 0xc036002fd10500b4, 0x221020936001a035, 0xc236002301000, 0x195350035333002b, 0x836001f110502ef1, 0x5013a350012f102], fw [0x1b2a04036710503, 0x38314029c3600216, 0x3150320360021433, 0x100eb22103233300, 0x35b1050370350008, 0xbb02000f34001cd2, 0x21027036002fb360, 0x291360015b30602, 0x6110401b473001d0, 0x34001eb316008125, 0x17835003151000, 0x16d35100db20402e, 0xfb14004d35001d03, 0x3003481040097340, 0x53350002333002, 0xe824001a43300309, 0x2210285201000d20, 0x6032e305019a3300, 0x923400086304033, 0xa10500d662003122, 0x2102b8340008b102, 0x35100018e34001, 0xe3325029436002ff, 0x35001dd350023d10, 0x401df32501de3250, 0x2d2221032710501d, 0xc31501da331004fb, 0x3201ed30502ceb34], fw [0x1ef10201f835002, 0xc310501863300326, 0x203025e331020933, 0x2c7360026a3300, 0x1f105025933501d, 0xb10201ef10001302, 0x600dc340033ab34, 0x330240025133503, 0x6d360001a1050314, 0x33002ac104029e35, 0xd6102016e2040, 0x19cb31032424001e, 0xc340024931501df2, 0x503292210346221, 0xacb32010b10003, 0x27b24023d314033f, 0x360010371000aa20, 0x6008b62400a62210, 0x2313150075100008, 0xe35001e1250033a0, 0xfb3400216326, 0x85350031cb4102, 0x8635002243140282, 0x1040217301035030, 0x600e33300315b410, 0x36b105014520501a, 0xd33000d173001662, 0x500ac10202f0204], fw [0x35122101f11, 0x2000b31300f7301]]
set_option maxRecDepth 1000000 in
def PTl7 : List ℕ := [fw [0xc605000e71600, 0x31e15002d1050030, 0x6040023e14000eb4, 0x1002510400241040, 0x1fa310000b34000, 0x6b510000f2400231, 0x1000de040005105, 0x2a621002210400, 0xe70300277260011, 0x60600041060018a6, 0xd405002ee350, 0x31050000400002, 0xfa010020e3400027, 0x3001d7500020400, 0x2e1010023f1400, 0xe60200147020001, 0x3600020103000aa2, 0x1002b105000ca610, 0x2d603001f104000, 0x2106002a1050027a, 0x21001e1020003401, 0x10604000810000, 0x1b7060014b010017, 0xa40001f7120018b3, 0x1001d102001c7030, 0x6a500010725001, 0xfb01001db6000234, 0x400167500030b51], fw [0x4b51002db0600, 0x1cb2100176030010, 0x6150014b410000e3, 0x5002050400171000, 0x5e050003b34000, 0x176000167400001b, 0x300030a500029a50, 0x3f240031e0300, 0x2f605001ca310020, 0xe030006100002a60, 0x6002f1050005f020, 0x207030014a01000, 0xdf240009b510012b, 0x5000131030003e04, 0x28330001060600, 0x3150000107160002, 0xb15002e1040031e0, 0x40003501002ef040, 0x1fa01001ca21003, 0xa210024a50000e6, 0x1500187500023400, 0x2e100000110000, 0x4a50000c6040029, 0x621000da03001cb3, 0x10000e5400183600, 0x1f6060023500000, 0x5e030023f0200291, 0xc100002e503], fw [0xc106000462100, 0x1c6030001b400003, 0xe35002a1040023f0, 0x5000010400171020, 0xf14000e702000, 0x5f01000a32400027, 0x10002f6040031e25, 0x2ef050028b6000, 0x2d60500031010027, 0xb61001f702000836, 0x15b4200146050, 0x23f030016104002, 0xee150001b5000196, 0x5000b1060031f35, 0x2d306001b10000, 0x12b300000503001b, 0x7250023504002ee0, 0x500196030014a610, 0xa1060016a60000, 0xa6210007b500003e, 0x540003e020015102, 0x167600015a5000, 0x5f04002ce020015, 0x3400013b43000df5, 0x4001d100002ef150, 0x3e03001ea50001, 0x7606000de350020f, 0x50027706001a100], fw [0x2f616001f10300, 0x2350500031040016, 0xa30001f715001bb2, 0x40007b40001e1040, 0x2ef340011a50001, 0x6210016b60002d1, 0x4002a6050020f04, 0x1e7400000e1500, 0xea410023e340031, 0xf05000ab250016b4, 0xf10600116030, 0x21050023f15002, 0x37140023e24000f1, 0x177260003e05, 0x29b42000e10600, 0xfb500018a610003, 0x5030020505000d10, 0x5002f7160017b420, 0x153600015a60002, 0xe404001b104001e7, 0x5000092210017a05, 0x31f25000c70600, 0x156250020e240018, 0xb50002ef310000e0, 0x4000de050016b240, 0x6a400020f35000, 0x5e450031e350020e, 0x14002ab41002b104], fw [0x3e15001c70500, 0xca210032b30002e, 0xf320005e15000eb4, 0x50008b4000123500, 0x234050020403000, 0x4040002315001f6, 0x16001db30000a705, 0x1d350001310600, 0x24100000df340001, 0xb600002704001762, 0x30010100001b7160, 0x116040025102002, 0x41030029a6000121, 0x60017b400005f25, 0x2fb41001fb4300, 0x2ee340020e020003, 0xf150025603002f10, 0x4002e50200026100, 0x12100001eb24000, 0x9206001a76000314, 0x29b320020405, 0x2e103001eb4000, 0x10a210028b400001, 0x3400000e030000f1, 0x5001cb410007b600, 0x17716002cf04000, 0x4606000220500101, 0x60014b210025a21], fw [0xe706002e50400, 0x29a300012b510004, 0xa400023f340000e3, 0x400026160012b600, 0x9a500028b50002, 0x4b600032b6000276, 0x210020f540003404, 0x502001810000, 0x1740000a6040025, 0x7050016106002d60, 0x6000e616000e6040, 0xdf02000a105000, 0x1030007100002e4, 0x2a1000003f31, 0x31f45002f70400, 0x2ee24001ab600030, 0x60300026040027b4, 0x10010b250005f150, 0x20f240030606002, 0x3401001510600163, 0x500000f34001f716, 0x31f03000270600, 0x1b6210004a210005, 0xe040015350002f70, 0x30005e250025b420, 0x24b430002705001, 0xf6020003f01000de, 0x540014106002ef25], fw [0x1d1060003e3400, 0x2ce030000e24000d, 0x1040015730001ab3, 0x14602000df140, 0x3502002b103000, 0x62400031f0200031, 0x30027100002a103, 0x1f704000a70600, 0x2ee300015b45002c, 0xe05002c400001874, 0xeb010000f020, 0x2603001b106001, 0x1a21001eb6000187, 0x300000f250025a40, 0x10706001673000, 0x14b5100183500032, 0xb500011621000d40, 0x25621001a1060, 0x26020027a40002, 0x3f54002f6060000f, 0x3200087600003f34, 0x1cb51001061600, 0x15b30001b7050018, 0x10600013500029a2, 0x1001eb300002a050, 0x2ee210025b40002, 0xcf030017106002f6, 0x30013b45001e760], fw [0x24106002ee3200, 0x2d703001c6040000, 0xe05001ab51002310, 0x5000de150005f350, 0x31f150018b51002, 0x21060032b40002fa, 0x310016360001b606, 0x1e350000734000, 0x3e010015626002d, 0x102000a716001c60, 0x6002e50500101050, 0x3f250000e02001, 0x7b45002ef30002d1, 0xdf250000504, 0x27020003f3200, 0x27640002bb430016, 0x3400023f04002ee1, 0x4002f705002ab430, 0x20105000f350001, 0xf106002ef350016b, 0x25002cf05002ee04, 0x8b60001460300, 0x20f030020e04001e, 0x1060014a51001c70, 0x40013102001da500, 0xa605000e105000, 0x6621002ef200000f, 0x300301000007b30], fw [0x3e21002aa2100, 0x2eb3200271060000, 0xf350020b34000260, 0x5001e73000054000, 0xe14000e603001, 0xfb45000a102000e7, 0x15001ba210017205, 0x2e402001eb2500, 0x1ab400003504002a, 0x705002e405001710, 0x3001f703001aa600, 0x13300004706002, 0x3100001db2500057, 0x40009a060028b30, 0x2f103001310500, 0xc606000ea01000d, 0xf150025100000fb6, 0x2e10200161030, 0x2db420014a41002, 0x3e04002e500001c7, 0x60020e050026106, 0x31505000410000, 0x18b40000de250014, 0x704001e340002ee3, 0x1001bb250003e240, 0x12a60001ab50001, 0xea60002d70500017, 0x50000e7050025106], fw [0xda04001960400, 0x20e010006a21001f, 0x102002ef140005e0, 0x10015a40001fb310, 0x23e540011100000, 0xfb40002a7150026b, 0x50017706002fa41, 0x18760001574000, 0x1a36000161050002, 0x7150018a410000e3, 0x2001db500007b310, 0x25b450024b45000, 0x3f03001fa41000a1, 0x22040023b14, 0x29102001071500, 0x1f705002aa30001c, 0xa410022b450023e0, 0x2000050500323400, 0x20e540017703002, 0xe403002570600314, 0x5001b103002f706, 0x2da40000960600, 0x19100002cf010015, 0x105000d404002fb4, 0x3002ef21002ee010, 0x10325002f615003, 0x1e050000f040024b, 0x50001f7060009100], fw [0xf050008b5000, 0x3e3200151000018, 0xb3000205030023e1, 0x50024a6000176210, 0x27a30002fb31002, 0xfa210009a4000055, 0x5000df03000fb30, 0x27240002922100, 0x1b1050000b32002b, 0x1060009a21002ce0, 0x400035050027b510, 0x1730002ce01002, 0xa106002ef54001db, 0x4000004020006640, 0x1fb41000261500, 0x2ee250014a310031, 0x100001cb01000040, 0x5000e1040016b500, 0x20f020005f45002, 0x3e030014a210024b, 0x300003e140032740, 0x15b500005e0200, 0x20e35001c7020014, 0x706001b6030003f3, 0x50030621001f6150, 0xfa600017105001, 0x9606001b70300001, 0x20012b400029a40], fw [0x1b6050002a0400, 0x231040020f25001d, 0xa60000e704000e60, 0x50031e020023f240, 0x3f21001f612002, 0xdb400003f0500177, 0x2500221050032100, 0x3b32001310400, 0x260600077400005, 0x4050003402002e40, 0x1002f715000de340, 0x2a706001c605001, 0x705001610000034, 0x50003f02001c602, 0x2ef01000de0300, 0x2d10600096030023, 0x501001f701000c60, 0x3002010400157600, 0x307060016b30002, 0xf14001f105000df, 0x50018b600005f03, 0x1e105000310200, 0x6606000df040003, 0x400000df35002f60, 0x2000cb610003e310, 0x1d1050031e45001, 0x102001e36000004, 0x3000a6060009a31], fw [0x23e35001470300, 0x1f6010005f05002f, 0xb21002e000001771, 0x30024b40002db450, 0xe6060032102002, 0xfb01001b60400161, 0x20020f010014b31, 0x1eb500015b4000, 0x196210023e250008, 0xb3000256060020f1, 0x5000de0200163300, 0x6b41002d706000, 0x3f140000e0100311, 0x5000de010020e25, 0x14604003010600, 0x23f350018340002e, 0xe2000106050027a5, 0x2810000151040, 0x276060018330002, 0xe1500261050003f, 0x4002f1060012750, 0x1ca01002bb4500, 0xd50400177050031, 0xf0400046030000f5, 0x40003403002e1050, 0x251050024105002, 0xab45002f7020000e, 0x250023e05001b325], fw [0x2, 0xd1030020f340017a, 0x21002ee540017605, 0x1f603000d50500, 0x1ca510015b600015, 0x330000ab24001b10, 0x2001f604001e3300, 0x9621002fb45000, 0xf7500025605000df, 0x100147050009b41, 0xc621000010500, 0xf01000de24002e, 0xb34002aa40001b71, 0x3002ef2400204040, 0x27160014606001, 0x9a21000de140014b, 0x610023f250010603, 0x15750002873000, 0x6a300005e35000a, 0x7240016a50001e10, 0x2331400171040, 0x3f54001f605000, 0xa104000a603002cf, 0x2002e5010003e25]]
set_option maxRecDepth 1000000 in
def PTl8 : List ℕ := [fw [0xe, 0x540000b340000f24, 0x501000000000, 0xe2000001050000, 0x4010000f010000f5, 0x40000e250000f140, 0x4030000f21000, 0xe010000b3200004, 0x200004050000102, 0x5000000e3100, 0xe3200005050000, 0xf300000e140000f3, 0x50000e040000f200, 0xe300000e21000, 0x50400004000000e, 0x240000f250000f32, 0xe34000050200, 0x1030000f340000, 0x4040000f310000f0, 0x50000e150000e050, 0xf150000104000, 0xf04000010000005, 0x30000e350000101]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 128 (Sgen 128 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_3_0_1 : span (Z 3) 1 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 1 0 = true := h_3_0_1
set_option maxRecDepth 1000000 in
theorem h_4_0_9 : span (Z 4) 9 0 = true := by decide +kernel
theorem z_4 : span (Z 4) 9 0 = true := h_4_0_9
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
theorem h_5_128_16 : span (Z 5) 16 128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_144_3 : span (Z 5) 3 144 = true := by decide +kernel
theorem j_5_0_32 : span (Z 5) 32 0 = true := @span_join (Z 5) 16 0 16 h_5_0_16 h_5_16_16
theorem j_5_32_32 : span (Z 5) 32 32 = true := @span_join (Z 5) 16 32 16 h_5_32_16 h_5_48_16
theorem j_5_64_32 : span (Z 5) 32 64 = true := @span_join (Z 5) 16 64 16 h_5_64_16 h_5_80_16
theorem j_5_96_32 : span (Z 5) 32 96 = true := @span_join (Z 5) 16 96 16 h_5_96_16 h_5_112_16
theorem j_5_128_19 : span (Z 5) 19 128 = true := @span_join (Z 5) 16 128 3 h_5_128_16 h_5_144_3
theorem j_5_0_64 : span (Z 5) 64 0 = true := @span_join (Z 5) 32 0 32 j_5_0_32 j_5_32_32
theorem j_5_64_64 : span (Z 5) 64 64 = true := @span_join (Z 5) 32 64 32 j_5_64_32 j_5_96_32
theorem j_5_0_128 : span (Z 5) 128 0 = true := @span_join (Z 5) 64 0 64 j_5_0_64 j_5_64_64
theorem j_5_0_147 : span (Z 5) 147 0 = true := @span_join (Z 5) 128 0 19 j_5_0_128 j_5_128_19
theorem z_5 : span (Z 5) 147 0 = true := j_5_0_147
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
theorem h_6_848_16 : span (Z 6) 16 848 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_864_16 : span (Z 6) 16 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_880_16 : span (Z 6) 16 880 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_896_16 : span (Z 6) 16 896 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_912_16 : span (Z 6) 16 912 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_928_16 : span (Z 6) 16 928 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_944_16 : span (Z 6) 16 944 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_960_4 : span (Z 6) 4 960 = true := by decide +kernel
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
theorem j_6_832_32 : span (Z 6) 32 832 = true := @span_join (Z 6) 16 832 16 h_6_832_16 h_6_848_16
theorem j_6_864_32 : span (Z 6) 32 864 = true := @span_join (Z 6) 16 864 16 h_6_864_16 h_6_880_16
theorem j_6_896_32 : span (Z 6) 32 896 = true := @span_join (Z 6) 16 896 16 h_6_896_16 h_6_912_16
theorem j_6_928_32 : span (Z 6) 32 928 = true := @span_join (Z 6) 16 928 16 h_6_928_16 h_6_944_16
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
theorem j_6_832_64 : span (Z 6) 64 832 = true := @span_join (Z 6) 32 832 32 j_6_832_32 j_6_864_32
theorem j_6_896_64 : span (Z 6) 64 896 = true := @span_join (Z 6) 32 896 32 j_6_896_32 j_6_928_32
theorem j_6_0_128 : span (Z 6) 128 0 = true := @span_join (Z 6) 64 0 64 j_6_0_64 j_6_64_64
theorem j_6_128_128 : span (Z 6) 128 128 = true := @span_join (Z 6) 64 128 64 j_6_128_64 j_6_192_64
theorem j_6_256_128 : span (Z 6) 128 256 = true := @span_join (Z 6) 64 256 64 j_6_256_64 j_6_320_64
theorem j_6_384_128 : span (Z 6) 128 384 = true := @span_join (Z 6) 64 384 64 j_6_384_64 j_6_448_64
theorem j_6_512_128 : span (Z 6) 128 512 = true := @span_join (Z 6) 64 512 64 j_6_512_64 j_6_576_64
theorem j_6_640_128 : span (Z 6) 128 640 = true := @span_join (Z 6) 64 640 64 j_6_640_64 j_6_704_64
theorem j_6_768_128 : span (Z 6) 128 768 = true := @span_join (Z 6) 64 768 64 j_6_768_64 j_6_832_64
theorem j_6_896_68 : span (Z 6) 68 896 = true := @span_join (Z 6) 64 896 4 j_6_896_64 h_6_960_4
theorem j_6_0_256 : span (Z 6) 256 0 = true := @span_join (Z 6) 128 0 128 j_6_0_128 j_6_128_128
theorem j_6_256_256 : span (Z 6) 256 256 = true := @span_join (Z 6) 128 256 128 j_6_256_128 j_6_384_128
theorem j_6_512_256 : span (Z 6) 256 512 = true := @span_join (Z 6) 128 512 128 j_6_512_128 j_6_640_128
theorem j_6_768_196 : span (Z 6) 196 768 = true := @span_join (Z 6) 128 768 68 j_6_768_128 j_6_896_68
theorem j_6_0_512 : span (Z 6) 512 0 = true := @span_join (Z 6) 256 0 256 j_6_0_256 j_6_256_256
theorem j_6_512_452 : span (Z 6) 452 512 = true := @span_join (Z 6) 256 512 196 j_6_512_256 j_6_768_196
theorem j_6_0_964 : span (Z 6) 964 0 = true := @span_join (Z 6) 512 0 452 j_6_0_512 j_6_512_452
theorem z_6 : span (Z 6) 964 0 = true := j_6_0_964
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
theorem h_7_784_16 : span (Z 7) 16 784 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_800_16 : span (Z 7) 16 800 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_816_16 : span (Z 7) 16 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_832_16 : span (Z 7) 16 832 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_848_16 : span (Z 7) 16 848 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_864_16 : span (Z 7) 16 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_880_5 : span (Z 7) 5 880 = true := by decide +kernel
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
theorem j_7_768_32 : span (Z 7) 32 768 = true := @span_join (Z 7) 16 768 16 h_7_768_16 h_7_784_16
theorem j_7_800_32 : span (Z 7) 32 800 = true := @span_join (Z 7) 16 800 16 h_7_800_16 h_7_816_16
theorem j_7_832_32 : span (Z 7) 32 832 = true := @span_join (Z 7) 16 832 16 h_7_832_16 h_7_848_16
theorem j_7_864_21 : span (Z 7) 21 864 = true := @span_join (Z 7) 16 864 5 h_7_864_16 h_7_880_5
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
theorem j_7_768_64 : span (Z 7) 64 768 = true := @span_join (Z 7) 32 768 32 j_7_768_32 j_7_800_32
theorem j_7_832_53 : span (Z 7) 53 832 = true := @span_join (Z 7) 32 832 21 j_7_832_32 j_7_864_21
theorem j_7_0_128 : span (Z 7) 128 0 = true := @span_join (Z 7) 64 0 64 j_7_0_64 j_7_64_64
theorem j_7_128_128 : span (Z 7) 128 128 = true := @span_join (Z 7) 64 128 64 j_7_128_64 j_7_192_64
theorem j_7_256_128 : span (Z 7) 128 256 = true := @span_join (Z 7) 64 256 64 j_7_256_64 j_7_320_64
theorem j_7_384_128 : span (Z 7) 128 384 = true := @span_join (Z 7) 64 384 64 j_7_384_64 j_7_448_64
theorem j_7_512_128 : span (Z 7) 128 512 = true := @span_join (Z 7) 64 512 64 j_7_512_64 j_7_576_64
theorem j_7_640_128 : span (Z 7) 128 640 = true := @span_join (Z 7) 64 640 64 j_7_640_64 j_7_704_64
theorem j_7_768_117 : span (Z 7) 117 768 = true := @span_join (Z 7) 64 768 53 j_7_768_64 j_7_832_53
theorem j_7_0_256 : span (Z 7) 256 0 = true := @span_join (Z 7) 128 0 128 j_7_0_128 j_7_128_128
theorem j_7_256_256 : span (Z 7) 256 256 = true := @span_join (Z 7) 128 256 128 j_7_256_128 j_7_384_128
theorem j_7_512_256 : span (Z 7) 256 512 = true := @span_join (Z 7) 128 512 128 j_7_512_128 j_7_640_128
theorem j_7_0_512 : span (Z 7) 512 0 = true := @span_join (Z 7) 256 0 256 j_7_0_256 j_7_256_256
theorem j_7_512_373 : span (Z 7) 373 512 = true := @span_join (Z 7) 256 512 117 j_7_512_256 j_7_768_117
theorem j_7_0_885 : span (Z 7) 885 0 = true := @span_join (Z 7) 512 0 373 j_7_0_512 j_7_512_373
theorem z_7 : span (Z 7) 885 0 = true := j_7_0_885
set_option maxRecDepth 1000000 in
theorem h_8_0_16 : span (Z 8) 16 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_16_16 : span (Z 8) 16 16 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_32_16 : span (Z 8) 16 32 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_48_3 : span (Z 8) 3 48 = true := by decide +kernel
theorem j_8_0_32 : span (Z 8) 32 0 = true := @span_join (Z 8) 16 0 16 h_8_0_16 h_8_16_16
theorem j_8_32_19 : span (Z 8) 19 32 = true := @span_join (Z 8) 16 32 3 h_8_32_16 h_8_48_3
theorem j_8_0_51 : span (Z 8) 51 0 = true := @span_join (Z 8) 32 0 19 j_8_0_32 j_8_32_19
theorem z_8 : span (Z 8) 51 0 = true := j_8_0_51
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower6 : ∀ t : ℕ, HasCircuitSize 6 f6 t → 10 ≤ t := by
  refine prove_base 6 128 9 f6 rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (6 : ℕ).testBit i.val, by decide +kernel⟩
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
  essential_drop ⟨6, by decide⟩ true fT f6
    (by decide +kernel)
    (rowVec 7 10) (rowVec 7 74) (by decide) (by decide +kernel)
    (rowVec 6 0) (rowVec 6 6) (by decide +kernel)
    10 lower6

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [16]⟩], 17⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_96347__k11

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_96347__k11 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25965847128326474592780014432097599 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25965847128326474592780014432097599 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96347__k11.upper, PEqualNP.Outside.V_meta_96347__k11.lower⟩
