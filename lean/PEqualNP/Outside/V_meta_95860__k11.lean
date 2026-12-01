import PEqualNP.Defs
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.V_meta_95860__k11
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x111013305150537) 64) 0x515053715153737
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
def f6 : BFn 6 := fun x => (72344588131833143 : ℕ).testBit (tableIndex x)
set_option maxRecDepth 1000000 in
def rowsT : List ℕ := [3, 9, 11, 13, 17, 19, 25, 27, 33, 35, 41, 43, 49, 57, 3, 6, 7, 14, 50, 58, 6, 14, 20, 22, 28, 30, 36, 38, 44, 46, 52, 60, 9, 13, 17, 20, 21, 28, 50, 58, 33, 36, 37, 44, 50, 58, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 2, 8, 10, 12, 16, 18, 24, 26, 32, 34, 40, 42, 48, 56, 1, 4, 5, 12, 48, 56, 2, 10, 16, 18, 24, 26, 32, 34, 40, 42, 48, 56, 1, 5, 1, 4, 5, 12, 34, 42, 1, 4, 5, 12, 18, 26, 0, 4, 5, 8, 10, 12, 16, 18, 24, 26, 32, 34, 40, 42, 48, 56, 0, 1, 5, 8, 10, 12, 16, 18, 24, 26, 32, 34, 40, 42, 48, 56, 0, 1, 2, 4, 8, 10, 12, 16, 18, 24, 26, 32, 34, 40, 42, 48, 56, 0, 2, 4, 5, 10, 12, 16, 18, 24, 26, 32, 34, 40, 42, 48, 56, 0, 1, 2, 4, 5, 8, 12, 16, 18, 24, 26, 32, 34, 40, 42, 48, 56]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x9000400008001, 0x8001051700014000, 0xffffffffffffc000, 0x3fffc51700017fff], fw [0x2a82154915490aa4, 0xaa430c02ab00aa5, 0xffff80007fffffff, 0xfffff0c02abfcaa5], fw [0x2c001600120009, 0x98e3a00038008, 0x7fffffff, 0xc0000e3afff38008], fw [0xb3305998599c2cce, 0x2cce28a0b32a2cce, 0xffffffff80000000, 0x28a3b32a2cce], fw [0xc3c061e061e030f0, 0x30f03000c3cc30f0, 0x0, 0x30fcc3cc30f0], fw [0xfc007e007e003f00, 0x3f0000c0fc0c3f00, 0x0, 0x3fc0fc0c3f00]]
def NN : ℕ → ℕ
  | 4 => 248
  | 5 => 906
  | 6 => 1918
  | 7 => 1086
  | 8 => 54
  | 9 => 1
  | _ => 0
set_option maxRecDepth 1000000 in
def HTl4 : List ℕ := [fw [0x4852a45e47cf8889, 0x46a354cc44fbd593, 0x42cd6b46429d8e01, 0x41e0a62f3fb19737, 0x3f840fe13ef38347, 0x3ede282f3e4d0137, 0x3d96d6503c265df4, 0x3a78502b36dd5d44, 0x35b30964347d1abf, 0x33d2480132d19971, 0x31fe6e362fad7f92, 0x2fa69bc22ee2e28f, 0x2da54b3a29f65995, 0x27c5736127202358, 0x26d1242325a4f0f6, 0x2574a20a25636a39, 0x23b7e8eb224503eb, 0x21b43945218c5450, 0x212dc25f1fcd15cd, 0x1fcc76d21fc1ed55, 0x1f5f5fc01d10abc3, 0x1b8e29f01b46d6cc, 0x18d9ac6c12acafa5, 0x11abeecd111acd25, 0x103d02cb100434cd, 0xe6d41a10e4e2174, 0xe0c03b90b9b29eb, 0xb5038aa0a660fc1, 0x9d73806098dfd7b, 0x8087672064987af, 0x34081900308e8e6, 0x1d4ca73013370cb], fw [0x8a3a6e9889f57dff, 0x895a3f2788dca917, 0x88c56cb088b6a1ec, 0x87ec5ee783bafd1a, 0x82565fb780a089bd, 0x807a78497f5aa7e6, 0x7c7306537b3cefca, 0x7b2ba0da7b1f6f4f, 0x7ad92c6d7973ee01, 0x792dab1f78f1fc4c, 0x784321e9774cedfd, 0x77333cdd7622c440, 0x74c0095c74655748, 0x744e9b2c736b9bb5, 0x7249f7b071e3cfb7, 0x71bd191370bf1aa9, 0x6f97709b6c9ad3a9, 0x6b8fdfa96903585a, 0x6891604c667686a4, 0x65d1194e61af7ece, 0x607ffea760445435, 0x5ff471285f33ce30, 0x5d4a86545d0eccef, 0x5c3fffae5a947e60, 0x599195fe58689da7, 0x58421bbf57fb29bc, 0x57e614b0576edc96, 0x57515c1b572cc441, 0x558142f354750eb5, 0x52ffa6b852346356, 0x51b1c3ac4c0058e5, 0x4a9f3757490449ba], fw [0xc6a7cf34c6594014, 0xc577031cc43c061f, 0xc3d60b4bc3a9e66a, 0xc31da4e4c2c5c18a, 0xc212962dc1efda77, 0xc11a403cbf2226a6, 0xbf0042d3bec51e26, 0xbd3d851ebc665b97, 0xbc647755ba93018f, 0xb9a00407b8de6441, 0xb861d9a8b008eca2, 0xafa3b948af5a3495, 0xad28525bab7cd10d, 0xaa0df3d1a920bcf9, 0xa8dd6fb6a8c6b39a, 0xa81ffad3a7eaa670, 0xa7cd25f5a7aca39e, 0xa73f0243a6c8ec68, 0xa621a4a7a54c41fd, 0xa5373317a51bb07c, 0xa14ab60fa13d8ab6, 0xa02b97879ef7ae56, 0x9b18ec90985e27bf, 0x9829416297d68e6a, 0x97d183b996180ae4, 0x955fca8a946c8996, 0x924d3741922fb6c6, 0x91a2867390a46df4, 0x90978ae190843578, 0x8fb8a4f18f5df2dd, 0x8e65b57b8de54ae9, 0x8c73422a8ba0ff4d], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff87ef78fecc77ad, 0xfea1165dfe7d2dff, 0xfde7436ffcf5950f, 0xfbd06882fb87e126, 0xfb628941f9413ea0, 0xf8b41e8df8b0b240, 0xf8137433f63b6f3c, 0xf5c87e0ff5b2c976, 0xf57e4122f537c42c, 0xf41cfcc1f3f09c3b, 0xf38c42def298620f, 0xf2451aedf083c1f1, 0xf062f518f00f6b0c, 0xee857364edfe1541, 0xec981c77ec6fe4b5, 0xec5293f3ebb3f76c, 0xeb68ba8fe5e0a961, 0xe40724aae1a06ac9, 0xe0e82a6fe05d8fa5, 0xdf232c53dea281ff, 0xde06b73adcec8624, 0xdbc4ea58db6fdbb9, 0xdb56a5bfdae652c2, 0xd56a5983d429fdbb, 0xd3d6ffd6d314267c, 0xce90d073cc8b31e1, 0xcc75711ac7ca2b36, 0xc7c6202fc6c54faf]]
set_option maxRecDepth 1000000 in
def HTl5 : List ℕ := [fw [0x13d3a43113404ae6, 0x12bccc84128039a1, 0x127b21ae122822e3, 0x1225e7841190dabc, 0x113b9d9711114b36, 0x10cfa0601067e265, 0x1003e9770fc73f4c, 0xfafe7500f78d4f6, 0xf50a0d90f47adaa, 0xf2c08ff0efab97c, 0xeccbdca0e586829, 0xdcd53a80d4720ad, 0xc97c0820c49c4e0, 0xafed6f10aaf1cf9, 0x9b1086a09039bab, 0x854151e083ce6a0, 0x728ed6b06f91026, 0x691655206709784, 0x63c285406299c5e, 0x512c2290500f015, 0x4d495fb04d2cdae, 0x4a7d5d604a087f5, 0x48ca454047b1d5d, 0x47049e304312de0, 0x3df920603cdccc8, 0x3a103470393b4c0, 0x34f056c0339aa54, 0x2a8835c022bbe5c, 0x2224b7a02023f7d, 0x1f2587501cb9ff2, 0x1992c0b017e42b7, 0x11b07d00081e019], fw [0x24db80cc24d5c029, 0x24a89627244ff34d, 0x23faff81238f5055, 0x2335823522fd14d9, 0x22c2d5cc22c05b48, 0x229d2ec8224f7e33, 0x21b71028218a00e7, 0x216a4f14209b81d3, 0x204511a120214cb0, 0x1f9ad8ae1f8c91e3, 0x1f80465b1f185574, 0x1ef000851e44aff2, 0x1e0a37f91ded1823, 0x1dd05e0c1d6cd426, 0x1cfadb121cc41fcc, 0x1c992ea41c5a0c63, 0x1c4196d51c318877, 0x1bf177081bea7e33, 0x1bca5ebb1b9ad650, 0x1b8a13611b884666, 0x1aeb88981a3efce5, 0x19ef550219e1de25, 0x19dcc51819d807e5, 0x1940074a18d090da, 0x1840bd031825cb1e, 0x175b22f616997260, 0x168fe57b168bcb67, 0x167041a1163a18c7, 0x161c984c160d45d1, 0x147116fe143f446c, 0x14335c8214135f4b, 0x13f768a613ecdf29], fw [0x38e8625138a9464e, 0x3883ff7e38518b35, 0x37fc8d4c37ef39ae, 0x37c71dda3771ffa5, 0x375e8c5b36a579d5, 0x3643b86036189b38, 0x351a9cce34a5c660, 0x340b228933dfd02a, 0x33d24801331eb40d, 0x32e09dba32d8712b, 0x31e1622931c1c824, 0x31b8c043319b3fc8, 0x311533e13102adc0, 0x2fefbe7a2feb61ce, 0x2fafa92e2f69b293, 0x2f0b4f7a2ebef262, 0x2eb9c7e92e46e2b1, 0x2dc8b8432da54b3a, 0x2d5e9e172d4d3380, 0x2d1661c12cece271, 0x2bc338bf2b95d2e7, 0x2b67df1f2af900ad, 0x2ad208c92ab5cdee, 0x2a5b1bda2a493c6e, 0x2a43c0da2a2c9b73, 0x2a0b261b29d16d05, 0x294d7f5f294647fd, 0x290893f028c5c829, 0x2855bdfa283e5d17, 0x282a7b0f275d12a2, 0x260b00f325b84e16, 0x25b4ab82251c791d], fw [0x48167f3f4813259b, 0x4803e7d746f8520f, 0x46c4a4ab46b1e1dc, 0x469dfff2468e6e7c, 0x4679fa0a4664fa39, 0x4634756a461e0836, 0x4602f41545d9c356, 0x453e3e07453c5c6f, 0x44fc0be244fbd593, 0x44d5fa6e444ccc84, 0x4408d99c43f60b2e, 0x43cbded743b62a0b, 0x43a0440b436e9c64, 0x434e598f42fb0f9c, 0x42f28a0342a0d7d1, 0x42446d6a421523cb, 0x41e9bb5641bdd9f0, 0x41b4477a4165555b, 0x415983e540ce8878, 0x40898efe4064f7bf, 0x40477744400b69e5, 0x3f9871ef3f8722ff, 0x3f784b083f34ae92, 0x3e20581f3d892d44, 0x3d7eccd03d4d7e71, 0x3c9ea40e3c374f5f, 0x3c265df43ba87022, 0x3b8ebf023ac421b1, 0x3a93e39f3a7e4665, 0x3a54c79c39dee39d, 0x39c6600339a80e9a, 0x397d5ba83918a063], fw [0x5b4c8e165b4012d9, 0x5a738d095a62bc8d, 0x5a2cc3f059b2be23, 0x5994918b58c80bbb, 0x580290e057751cf9, 0x5721dc0856f6f314, 0x56a8b96655fe0898, 0x55b02b9f54fff019, 0x54f30d0654d2cb62, 0x54cac98f5485fad2, 0x541427165404aa51, 0x53b9750253a27a5a, 0x533438be53304e89, 0x52f9862652b04f37, 0x525522335240cd0e, 0x520cd81f50a9a0e5, 0x509636854ffba1a1, 0x4ee5300f4e502053, 0x4e4964da4e174fa2, 0x4dd9394f4db5c14c, 0x4da6c5064d382b3c, 0x4d218bf04d122411, 0x4c9de38c4c93db5d, 0x4c645cc74c47e10c, 0x4bff85b14bc801a2, 0x4b6d360a4b2bae36, 0x4ae85a0f4ad8e4b8, 0x4a9f37574a2efb84, 0x49a891b84991b29e, 0x48c58ef348a3d35d, 0x4849814048497c22, 0x4842209248257b58], fw [0x6a2ebc4569cda0d0, 0x69a7c4226992b53c, 0x697732a1694e7f54, 0x6921b7f1691ddece, 0x69043776688609b0, 0x68833af768597886, 0x6804fbe56758b628, 0x66c09d3766b8b880, 0x6684980d66597a97, 0x6627ea1065d342ea, 0x65b3bacf65990cdb, 0x652ee93665279719, 0x64dd61a5648f0429, 0x6445a2ba643d5adc, 0x6427c19c63a422d4, 0x638efce6638367e8, 0x6353307b6331e057, 0x63079cdd628835c2, 0x627179a66252abe7, 0x61f8a1866193ff46, 0x61798add602ebfd7, 0x5ff471285fcc6ab3, 0x5fb41ad45f746eb5, 0x5f0f0fe85ee1f923, 0x5ed4d61a5ed33448, 0x5e61f6d35e089986, 0x5dc2ea875da84301, 0x5d9eb5f35cf02ed0, 0x5cb9a9e45cb67585, 0x5c84c3875c3847dc, 0x5c2d05de5c176939, 0x5bfa09bb5bd8453e], fw [0x7892ed8b78467a33, 0x7843f745784321e9, 0x77e5eeee77cd7022, 0x77aa81c1779610b5, 0x7788ef17777d1da1, 0x76ff879176e84b2a, 0x76ad28ba7661d3c4, 0x762f03a1760f3d61, 0x75f7f03175dd6dc9, 0x75518a037501a76c, 0x74a5de2474838253, 0x74646ec7746449b9, 0x74449869740ea771, 0x73ff3b6d73c6bcfc, 0x73b5b6ba73a608b5, 0x73839ac473509414, 0x733c2522730a5132, 0x72505a507249f7b0, 0x71ea131571d7e009, 0x71c0ccfb7183d480, 0x7129a74271115d01, 0x70d214d46ffc1035, 0x6fd853326fa0f564, 0x6ed428d36ec172dc, 0x6e6975f66e28ea1e, 0x6df574166de27fab, 0x6d7c3f1e6c9409f6, 0x6c7b7cf86c462895, 0x6c0825c36be4a334, 0x6bc350236b9a8468, 0x6b246e8d6ac9601c, 0x6a7b1c756a5be987], fw [0x89d2854189b8a5f6, 0x89a8d99189a8b804, 0x89642c2b8957d27a, 0x88fe134088e82780, 0x88d3e8f388425912, 0x88318d7088207abe, 0x87edc97f87ac512c, 0x87957ba0872867a5, 0x872143af86bf560d, 0x86b9d041866e1852, 0x864b5c9c8575c261, 0x8540cf7884ddebf9, 0x83fcd30b83d44fc4, 0x83ca5ec2837da8cb, 0x835bc4f88320a04b, 0x82f1c2e482dc49a0, 0x825151bd821edd74, 0x80d3166680c1ddbc, 0x80bff97a807015bb, 0x805295407fc564ed, 0x7eee83b47ea713f2, 0x7e57c66b7e36bf57, 0x7dfb862c7dd0e4ae, 0x7d9d6d187d80d157, 0x7d42bb047cbd5bcd, 0x7c9d93c67c8b3e09, 0x7bcbfa587b3cefca, 0x7b1f6f4f7ac50648, 0x7a51dbc479ef7893, 0x799faafc7973ee01, 0x7941920378dfeeef, 0x78aab81578a0de96], fw [0x9cdc523c9cd190f4, 0x9ca831c99c5116ef, 0x9be01d3a9b4b30d5, 0x9b30d0ee9b0d1a82, 0x9afcb07b9ae14d5e, 0x9a60f4989a0e513c, 0x99e67f2a999faf87, 0x9961993498b5734a, 0x988feefc98857fe0, 0x983281fb981c3b42, 0x976fa8a1962a1eec, 0x96180ae495d7831a, 0x951e527894f86fd6, 0x94ebcae2949e1e43, 0x949118ce946c8996, 0x942c334294114a37, 0x936f2077936e53dd, 0x934cee889313c88c, 0x92f1cc2892ec5298, 0x925be19891f67c37, 0x9168473e90edadc2, 0x90e6b40690b0604a, 0x909f09638fb8a4f1, 0x8facc85b8f8ee48e, 0x8f5df2dd8e492fa9, 0x8d9bb4048d98d8f2, 0x8cb2fa7a8c25ad5b, 0x8c21a2548c1ff73a, 0x8c0cb2588b89a635, 0x8b81f6508b601e15, 0x8b20d1d48aa9948e, 0x8a52d04f8a3c9e96], fw [0xafc43cb4afadd28c, 0xaf743afbaf6b51b7, 0xaeff0863ae9f01e1, 0xadc7c2cdad3708ea, 0xad28525bacb8806d, 0xabefe0f9ab7cd10d, 0xaa87e375aa878023, 0xaa3c2b86aa2e87fd, 0xaa02139fa9ea56b8, 0xa9740507a8e432a6, 0xa8dc6227a8ae8e3b, 0xa873f40ca862a6cf, 0xa83ed56aa80a604b, 0xa6ec6deea6dec591, 0xa6c872bea697e06a, 0xa684b822a6227c15, 0xa60e1561a5fd59ff, 0xa5fbeceea5ea64c5, 0xa5597720a556f349, 0xa54e953ca5266c5f, 0xa4e7efe2a4b911ca, 0xa4287d82a3cdcb6e, 0xa38af0c5a37eae78, 0xa30433f3a2fe0424, 0xa262395fa2083cf0, 0xa1a32ed8a1480849, 0xa0d65b8da05cbba2, 0xa0412365a0206c7d, 0x9ff13a8c9fcb5dde, 0x9fb227e49f41d4e7, 0x9ef327379e7d1242, 0x9e70a5fa9e6e83a1], fw [0xc145df87c11a403c, 0xc0c8ca35c0bfd3b8, 0xc045ed32c001bea3, 0xbffac210bffa0ebe, 0xbfeca99ebfe3634b, 0xbfcc734dbfbe0b66, 0xbf540a0bbe2d56e6, 0xbe20f1ffbdb2b15e, 0xbd737e58bd5fe7cd, 0xbd0c3465bd0535b9, 0xbcb3aeedbc6ef658, 0xbc0e7a35baf6e64f, 0xbaeaf87eba96f161, 0xba0e4b9bb9d9c347, 0xb94542ddb932b584, 0xb8ffe35cb8ace107, 0xb874811ab86731cf, 0xb84c1e60b7d48c97, 0xb754620eb7017a0a, 0xb6f3e434b6b4349e, 0xb6a09d12b6a05b1b, 0xb5e6882db5c05ab5, 0xb4df4416b4be773d, 0xb46aed31b3390296, 0xb2e0f589b25ee499, 0xb25b784cb2599766, 0xb1ef9414b1bad372, 0xb17ed3e6b1493a60, 0xb140835eb0f39e9c, 0xb0cb66dab0aff6fe, 0xb0ae1618b0aa89b1, 0xb04412c6b012b8f1], fw [0xd2e8be68d2c8c3c1, 0xd2a9a394d274b0ab, 0xd26785d9d2194cdf, 0xd1e822f1d10a7de0, 0xd00a18e6cff6ac0b, 0xcfabbacacf9e537d, 0xcf8532f0cecf70f9, 0xcec191e1ce5e9798, 0xce32ba26cdaa3307, 0xcd408641cc874a26, 0xcc63f892cc54d5dd, 0xcaa509cfca0c922c, 0xc9e7c8d2c9954b57, 0xc97bcb51c909313c, 0xc8ced7b8c8a27432, 0xc7f8e77bc79c03b0, 0xc7646b06c748a6d0, 0xc711477ec7069904, 0xc6c2a31fc64d662d, 0xc6304c93c5fabeb5, 0xc58ef2ebc565c630, 0xc51721d1c46cc965, 0xc4293e7bc3e3719d, 0xc3e28d8ec3d60b4b, 0xc3cd6b37c3bf4dc0, 0xc322e50ec2fc9882, 0xc2d8b024c2c5c18a, 0xc2c14817c26ea46c, 0xc242c594c21e7d6f, 0xc213cc72c1bbc7fd, 0xc1ad3ff1c1a5900c, 0xc1982aecc1511734], fw [0xe8136b0be6d390ba, 0xe6a09071e6a0860b, 0xe60fbb65e5e7d670, 0xe5c6e472e59c604f, 0xe5773c8fe4c7eed7, 0xe48de6ece4894c93, 0xe427f8f2e4211bae, 0xe41d6f75e3bae1e0, 0xe3a11f9ce322cfd7, 0xe2e2768ee1a06ac9, 0xe16c2de3e0eadf91, 0xe03113aedff8fe8b, 0xdfe9ac10dfa258ec, 0xdf5549c5df1f6811, 0xdea281ffde7a2c0d, 0xde47bd3fddcb18d2, 0xddb00a70dd62aef2, 0xdc9932c3dc5787ed, 0xdc4cc6cadc4615d1, 0xdc3c0734db7d10dc, 0xdacf9537da9a9483, 0xd9e04fb6d9d18f8e, 0xd98b9909d9553b35, 0xd92413e9d845e3dc, 0xd7359a1bd72386ec, 0xd70715cad686a3cb, 0xd664bd21d5c7f94a, 0xd58ae914d58a18cd, 0xd5764f45d4b93bd3, 0xd4a8e906d49884eb, 0xd4943fb6d48b8338, 0xd45fb6edd3d6ffd6], fw [0xfc62875cfbf9ed2c, 0xfbc0bf3efb7eb172, 0xfb77a607faf19a20, 0xfa0e8b84f9467eca, 0xf92cc7d9f8fa4ff1, 0xf8e97bb2f8d89cdf, 0xf888ee36f842172b, 0xf82dca21f7b0dbf0, 0xf79afd7cf72d1b91, 0xf69695ddf659f056, 0xf610435af5f759ca, 0xf5ee658df577a3c7, 0xf4d566ecf40901b2, 0xf3cc2279f38d0fbd, 0xf33e64aff3125a90, 0xf30931c4f2e4fa2f, 0xf2a22e68f200cd5a, 0xf17d4e27f11a800b, 0xf10e9975f06d0466, 0xf062f518f00b16c4, 0xef6efebdeec18318, 0xeeb22668ee981ad6, 0xee84fc66ee51dbb5, 0xedd765c0ed11e874, 0xecec9988ec7c5f78, 0xec742d62ec20f581, 0xeb93b417eb2ca643, 0xeaf47bc6ea7b92e2, 0xea4e1875ea007316, 0xe9beec59e9bab668, 0xe8f4bbb3e8d3dcbb, 0xe846d867e8211631], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffe1d3a2ffcecd42, 0xff9f650dff0887d6, 0xfed3d24bfec1bde1, 0xfe199f96fdf3e3bf, 0xfd6c408cfd2a32c0]]
set_option maxRecDepth 1000000 in
def HTl6 : List ℕ := [fw [0x8645bc108566ff7, 0x7fae65f07becf53, 0x7a9dbb407907d3d, 0x75691c1074e0c28, 0x735188a0724513f, 0x724317b06fc59f6, 0x6ef687306d28331, 0x6bfe27e068d6e35, 0x67d92a20654b902, 0x648a998060fc99f, 0x5f5bc8d05b5060a, 0x58e4899055bd450, 0x53feb1d04e51123, 0x4c079e404ae58ab, 0x493201b045509c8, 0x404176f03f56817, 0x3e99ab203e01304, 0x3d4f98803d3cd2d, 0x3d1a32603a1e117, 0x39d3307039933cc, 0x37aa76b02dac51b, 0x2d5448f02cb72a0, 0x2b43fd70279887a, 0x22e895f01fcbe55, 0x1da4ef501bdc634, 0x1992c0b01880cd5, 0x15f227f015176c4, 0x12f9c8a00fd2841, 0xa3181b0092d184, 0x91d1000081e019, 0x7bdb79006501c8, 0x48c5fe0024c016], fw [0x1234bb741202472b, 0x11e528ac11e05554, 0x11bbe35211b17ee7, 0x117d0e151156781d, 0x115391da1152c715, 0x11508247112052cc, 0x110f0a9c10f965b1, 0x10ef5d8210bfdeec, 0xfd9eff10f87305b, 0xf7e9e010f43dc34, 0xf423dfe0f3466dd, 0xefab97c0eed8435, 0xee1d34d0e8d47d7, 0xe0413dd0ded201f, 0xdcbdb520daf705d, 0xd9df2d80d8f5cfe, 0xd86485e0d3a8b59, 0xd2111180d071623, 0xcc708080cc0addb, 0xcbec6a50ca4fe47, 0xc8ee76c0c5f69fc, 0xbef1d7e0bb49b6d, 0xba617060b86f7f5, 0xb2cc7cc0b281e5c, 0xb2026d00b02dcc1, 0xae9f0a10adfa339, 0xa5e763a0a5466f1, 0xa4b4b140a3a5686, 0xa2cc3a60a16b154, 0x9dba3b109b89c6c, 0x997de9409272c9e, 0x8a84ea908766184], fw [0x1969c7cd194114ae, 0x192e4d8719264bb4, 0x18f410b218e17cf7, 0x18be3c0618a5fbc2, 0x18a47654187dfa54, 0x1863e9e9185d93b4, 0x182e18f1182e0495, 0x17eb01fb17b72d7c, 0x17b35f9217af895a, 0x179e6b0f178fbae3, 0x1765856d175b22f6, 0x1755084b1743c858, 0x172e53871723543a, 0x1721c2ac16eac842, 0x16c2373716b0a458, 0x16af564c167041a1, 0x16662dbd16613b91, 0x165f182b165ba3af, 0x1609049c160270f7, 0x15f8170e15c22f45, 0x15a81eda15a4b334, 0x1509a9ae1505230a, 0x144cdb7d142ee008, 0x13d789fc13a34d1c, 0x139e07931351f085, 0x1340b234133f5797, 0x133f28cd133245fe, 0x132e38cc131b019f, 0x12f2678d12cd4dc0, 0x12b6e38d12a4e6ff, 0x128039a11272d1c7, 0x126d5f76123529cd], fw [0x222e010321fa3818, 0x2179a8af214021b5, 0x2111f7aa21037c34, 0x20e0e2e320d70348, 0x2093ca01207b5c9d, 0x20558be02033c763, 0x20193ff720160a4a, 0x200e87d02009ed7c, 0x200440a31fcb27e5, 0x1fb3bfcd1f9b94fe, 0x1f89f0521f5b07ef, 0x1f2d26d81ef9fc08, 0x1ee7a64b1ed7b2a9, 0x1ec3724b1eb47f5e, 0x1e8846151e8456a6, 0x1e4a758d1e0e4048, 0x1df013b01dda7340, 0x1dd360b01dd287a8, 0x1da8f2801d77fb47, 0x1d5a3f3b1d4e7aba, 0x1d3c6db01d2e2df4, 0x1d0f5cd61cfadb12, 0x1cdca6631cc02648, 0x1c5e13051c37e1cc, 0x1bf91df21bd09f1e, 0x1bb8811f1bafdbc1, 0x1ba367921b98fbbd, 0x1b5275391b37dc58, 0x1af1d8d31aa05f87, 0x1a6deb3e1a2a9238, 0x1a045b3919cac1fb, 0x19bf25fc196aa422], fw [0x2a836c352a822b5a, 0x2a6853f92a675ae0, 0x2a5b81692a493c6e, 0x2a3bbe332a2ec50f, 0x2a1ecd9b2a0f3cf4, 0x29fbc08129ee9ef3, 0x29ac25322983193e, 0x297b2e94294658a6, 0x2938e3ca28ea864e, 0x28a124df2898dd01, 0x288959e6288343c1, 0x2841579d27ea7f0b, 0x27d22aa327bfa385, 0x27b971d327a03a22, 0x279fb65a279c1862, 0x278d627c276ab735, 0x273842ec27256756, 0x2713694c26fff3ec, 0x26ae2e0c25ef816b, 0x25cad18925ad8f2d, 0x24df9a1724a55601, 0x248a41fc24824955, 0x244ff34d2444c552, 0x242cb665240cabec, 0x23f56f8523da37a3, 0x23a1d53b2363a6a4, 0x234df57a233d7b48, 0x2332e9952330583f, 0x231c61bc230d42db, 0x22e9ed7322c8a4da, 0x22bd78f822a95ef9, 0x226f8adc2245bb61], fw [0x316ab3a33140d6c1, 0x313321b6311533e1, 0x30ef8c1b30e5d41d, 0x30c5e5133082aa67, 0x30710996306b5584, 0x3065bdd230402559, 0x301ed248300c99d0, 0x2ffadef52feb8c7a, 0x2f8c06752f8833d5, 0x2f69b2932f61f67d, 0x2f406ee72f3c6b26, 0x2f24e2412f1caf0f, 0x2ed69e9a2eb76bac, 0x2eac6d782e8d56e9, 0x2e8a3e6a2e3af908, 0x2e2e485f2e0cd925, 0x2ddd53302dd4b2c8, 0x2db1eada2daa0179, 0x2d7d3a162d7960f3, 0x2d65cd162d50cec1, 0x2d440c222d2c5e56, 0x2ce18bd52cdebd1c, 0x2cd289482cb4faab, 0x2c607e0a2c29d1d8, 0x2bd50b1a2bd3064c, 0x2bcafb872bad418c, 0x2b960f052b8ce287, 0x2b1c1f5c2af803ed, 0x2ae01a322adaf8df, 0x2abd7ba72ab4fcbc, 0x2a941b1d2a92b7e0, 0x2a8df5b22a8da803], fw [0x3822f69b38223f21, 0x381f35a73797a747, 0x3765d357375897d8, 0x3709ece236fc4c00, 0x36bf783f36abdc75, 0x36a579d5368db330, 0x36889b8436665312, 0x364859d23645953a, 0x3636041536313e56, 0x361c4f20360dafcc, 0x35e8ccbd3585f3f8, 0x358529673562002c, 0x354a70533530883d, 0x352d96f935209ebe, 0x3507ae0f34f7ca4e, 0x34ef4e9134dd1dd0, 0x34dd1a36349cd884, 0x347336a3346f46a3, 0x3457925a34546c83, 0x3440c25a3429431e, 0x3423a57933fca1d0, 0x33fc778933f0e5fc, 0x33c18424339d1f19, 0x336d9924335c5531, 0x3342c747332b4948, 0x33212496331eb40d, 0x32846c43325588ef, 0x32528d053250f63b, 0x323ed6ec323e01d0, 0x323bff3f320f856a, 0x31eebd5131dd660d, 0x319536f431768e00], fw [0x41dc537c41c0c431, 0x419e3d294164a438, 0x41581f9b41571738, 0x415130054132b06e, 0x40d4f82240d32db1, 0x40c0df0140a22180, 0x40a18fbe407c44d2, 0x4075fc9c406fad37, 0x3fc8b8453f9871ef, 0x3f20886d3f1d8dcd, 0x3f134f023eb914ff, 0x3eb21e653ea48e8a, 0x3e9013b13e8ceb23, 0x3e8863cc3e1530eb, 0x3e007dbb3df6c98c, 0x3d9ca0f33d9a2bff, 0x3d8d39303d6afaff, 0x3d5ac4e73d3b7114, 0x3cfc60bb3ce180b7, 0x3cb9ce703c9ea40e, 0x3c4171133c2ba6e8, 0x3c28f2473c0603e6, 0x3bfc17c93bd89fc6, 0x3bc9a3803b5b09b6, 0x3b11db8c3b08aadf, 0x3adf67433aa2aab8, 0x3a78a3843a6abf86, 0x3a53725639ebd094, 0x3995536039812bf0, 0x395d299139016049, 0x38cd223638b5c888, 0x38a01a8e3845c953], fw [0x4b130d4a4b065620, 0x4af37a8a4ae85a0f, 0x4ac50a3b4aa21dee, 0x4a9b3dac4a8829e6, 0x4a8117564a5b2656, 0x4a2942ff4a09e13c, 0x499c519d49396e1e, 0x4924db0048a3d35d, 0x4873693548585530, 0x485165d2482fd1e9, 0x4825e0e74812d886, 0x47e6bc0d47bb8608, 0x4762971d474e162d, 0x474d450947477744, 0x4731b9d847190b0f, 0x46f8520f46f3ff1c, 0x46c2f66246bd9c08, 0x46adfb9746acd3e2, 0x468e6e7c467a5f99, 0x458b5375453c5c6f, 0x450e34e9450265d2, 0x44ea7eff44d74756, 0x44cb97e044c50022, 0x4474bf27445592a6, 0x4420e712440cd868, 0x440ae21c43a576df, 0x434e598f43291b23, 0x42f0901842d54a15, 0x42a8d94c42848354, 0x4271c6ab425269da, 0x422c66d3420d1605, 0x41f8ef3d41eaf66c], fw [0x530c5f40530a7e5a, 0x52eac5ab52d80a11, 0x52cd285952a4b1ce, 0x52a07b0852603956, 0x525b45d3524628eb, 0x520057cd51f45b17, 0x51e050d851c7014e, 0x51a2632f519d2c10, 0x519b8e7451823373, 0x5165cd305115a180, 0x5109a87a50fa718a, 0x50d0681450ba6292, 0x5083c07e507b795f, 0x506aafee5068347d, 0x5041572d501b8000, 0x50115d4a4fe4de52, 0x4fca18624fb5b1d9, 0x4f3e13b94f26262c, 0x4f0516b34ef64354, 0x4ec617214eafd049, 0x4e275f554e174fa2, 0x4e14281b4e045bb6, 0x4dd9394f4dd6f94e, 0x4dbfae504db3549f, 0x4d9694054d599565, 0x4d3ce2654cf7b494, 0x4cd034cf4c9ddb37, 0x4c93db5d4c494ba4, 0x4c2b78004c07d351, 0x4bf2a9484bf1ed7f, 0x4ba163814ba00ecd, 0x4b3c0a414b38ca69], fw [0x5c95e00b5c45b2af, 0x5c27fa635c0d07c7, 0x5bd40d775b4012d9, 0x5b2260b75afe470d, 0x5ade37335ad4e728, 0x5ac795085a97a324, 0x5a85a1115a738d09, 0x5a442d455a33053f, 0x5a26fd5c5a0781ae, 0x59ad66e759ac3500, 0x5953f1fb59474d07, 0x58fd055458f9a068, 0x58ec9af358dadb20, 0x58c80bbb585337fd, 0x583a992d580d7867, 0x57f36d3b57f07f4a, 0x57caa29c57c9d602, 0x57be322057a870ad, 0x576b324d574d4e4d, 0x573bac585709380f, 0x57059a1756d438ea, 0x56b763bd56a2654a, 0x567c57005651fe5c, 0x55faf5e255921ac3, 0x550be26f54db96fa, 0x54a7768754a5655e, 0x547e753954224935, 0x54186ddb5415ce16, 0x5414271653b97502, 0x53a4a6ac5391dc7d, 0x53762da1535a19a9, 0x534a75935326d9f9], fw [0x647034b4643dc06b, 0x64067bcd63bbd5e0, 0x63ad7f7663aa02a6, 0x638a076d634ea95c, 0x634499d4632f580b, 0x632c8f3a62f3ac88, 0x62d8946762ce3344, 0x62ca05c662c1383f, 0x62ad72c162872833, 0x62821a06625e26e5, 0x62567700624911e0, 0x622bb29c6227c7e9, 0x622402b7621421b0, 0x61e99b7661671d81, 0x613af110612fcb59, 0x612d131961117a25, 0x6103b3ee60ebf202, 0x60ac9914607338ca, 0x602abb5b60169dff, 0x5ff471285fa6b2fa, 0x5f6c08f45f689ca7, 0x5f5832a05f3ccf83, 0x5f2b4fc25ed51936, 0x5ebc76bd5e69d361, 0x5e4da7b95e42014f, 0x5e3c4f0d5dfb31ac, 0x5dbd1b595d600cf0, 0x5d5aa6bc5d4f3f24, 0x5d478d4f5d1fdd4c, 0x5d1ec03c5d1ac377, 0x5d10f56f5ced6903, 0x5ccd70625cb67585], fw [0x6cf6bae56ce030c3, 0x6ccf76316cca43f2, 0x6c9a59e56c9a578f, 0x6c65e2706c3368dc, 0x6b95289d6b941e27, 0x6b7aee966b6b6f2d, 0x6b65997e6b4e1aa2, 0x6b47f0136b3c2145, 0x6b23f4e36af3628f, 0x6ae03a476a910996, 0x6a7dfe3a6a7b5d41, 0x6a6997866a58dc24, 0x6a5487016a3aefd6, 0x69eed8d269ea2645, 0x69d9e84a69c0d348, 0x69b4f94569b2756e, 0x69aa17616981ee84, 0x6943720768eb449c, 0x68d95d8e68a9ce6f, 0x67e672ea67bf9232, 0x67738a13675fb618, 0x674feacf674115ca, 0x670a13f166f40ca3, 0x66c09d3766ada562, 0x66a1c0196685a6bd, 0x666c500b6665cdb5, 0x6663bf15663fd9df, 0x660d659665feb0fd, 0x65fc5cc265db2939, 0x65b909a065804d9b, 0x6527971964d88b3e, 0x64b83dc7647de156], fw [0x762660347620900e, 0x7618b42e76165597, 0x75bb709f755046a7, 0x750b792375060bd6, 0x74e2de5574ce8f3b, 0x74cd174274c08f2c, 0x746e3b16746449b9, 0x7451d3b274506635, 0x744d08267435b158, 0x742102587413a0b6, 0x73f667f073df707e, 0x7377fd10735c65ca, 0x735a8a887330b828, 0x72fa840672e39f4b, 0x72c03fc172929cd8, 0x72518ed372043ec7, 0x71bbeb8f7183d480, 0x71264e1671140292, 0x70ff281a70f59c6b, 0x70dc3df470baa632, 0x70a5d06c704b631e, 0x702b2aab7019f1c7, 0x700ba3356fe54c8b, 0x6fdb32e86fd8b7ea, 0x6fd853326fd6d1c9, 0x6fd65c616fafeb6a, 0x6f29a7976ee9ac9d, 0x6e8a0a226e728840, 0x6e5d95c46e45d8dd, 0x6e2bcd246e05d641, 0x6dcf872c6d8abd91, 0x6d4fd8266d0a1060], fw [0x7d3a01bb7d317724, 0x7d2759c37d08632c, 0x7ced70a47cde661c, 0x7cd6b6377cd0033f, 0x7cc6c25b7c9846e5, 0x7c787ddb7c6c0e23, 0x7c66c2567c37b969, 0x7c300ebc7c2df7d0, 0x7bbe927e7ba138f3, 0x7b807c2b7b5fa723, 0x7b3075c87b0fb6c3, 0x7afbdd407ad1d213, 0x7ac506487aa24c1e, 0x7a9e87cc7a9c42fe, 0x7a6fd7d57a5cfc3f, 0x7a420a527a26b12c, 0x7a1bdcda79e947af, 0x79c9091679c71b07, 0x79ae6cfb79ac84af, 0x79a4d4ca79976faa, 0x796178b1793ea464, 0x78b5ba8a78a0de96, 0x77e6810f77cbb80b, 0x77b40cc677b07579, 0x77a1313077a01c83, 0x779484bb777c5a3b, 0x775ebe327715a415, 0x7705514877017903, 0x76f4ed2d76c278e4, 0x76b6fa71769b3b8d, 0x76864c10766693d7, 0x7640f5c6763a34f8], fw [0x85a90ed285a161ac, 0x8593141d8591e056, 0x8575c26185244c5a, 0x851b55dd84a16f57, 0x8497725284564435, 0x843ca42d8427f572, 0x841379b2840bdcc1, 0x84047c9b83fcd30b, 0x83ec203e83af8c30, 0x838bcaea837d9875, 0x831fd65682c39b5e, 0x82ad0b7b82a32c6a, 0x8298c2af8288d90b, 0x827c74248274000f, 0x825151bd820e3383, 0x81f7061d81f3c94a, 0x81c7ff5d81b19125, 0x817b3260810f3112, 0x8105e5f480ea2bc6, 0x80c01916808b3cdb, 0x806cd873806828da, 0x8063f33f804fd910, 0x804ce22b80380e86, 0x8007d04f7ff7e7e5, 0x7fed42337f8b0fe9, 0x7f5268747f467aa3, 0x7f108c3c7ef073eb, 0x7ec1e7dd7ebba84e, 0x7eac5e397e84382e, 0x7e44ddb87da82830, 0x7da0c5027d8e37a9, 0x7d80d1577d73ebbf], fw [0x8d9bb4048d82e643, 0x8d64b3618d5fd398, 0x8d586ca38d2a59dd, 0x8d10b7278cb9c5fa, 0x8cb8c0d98caf675b, 0x8c9384748c895f01, 0x8c830cf48c682273, 0x8c5469a08c3ffd54, 0x8c301e5e8c2c8c6c, 0x8c1e27998b7e99bf, 0x8b621b298aa8e852, 0x8a8d6f818a8026ca, 0x8a6fd34d8a5db861, 0x8a5640da8a3d5f04, 0x89ff28ff89fe423b, 0x89fcf5ca89ec742b, 0x89e580d489cd93f2, 0x89cd3e88899a7f0b, 0x89548c768954742e, 0x894e60cf892ff8fc, 0x88eab69888e755b5, 0x88c84b8a889d876c, 0x8884c0a0883c3c0b, 0x88318d708828ed5c, 0x88095da487dc832a, 0x878477ae877e6733, 0x875ceef08731292c, 0x8723be95872143af, 0x871f2167871cca3c, 0x8710a26c86d4b402, 0x8698bd648679ff94, 0x865c1e9886174a22], fw [0x9496399e946c8996, 0x946ad34a9467e013, 0x94659b0b94455a8f, 0x942140b994093c5e, 0x93f9d5a293e0b515, 0x93d9b66993cdbf3c, 0x93b31b9793acd643, 0x93a7422093932ff5, 0x937c559a933d718f, 0x9331f59993010365, 0x92ff6c0792df624e, 0x92d855dc92ced9f5, 0x92ba19bd9266c046, 0x925d2e3d923e9781, 0x9221e3cc921352e8, 0x920ca5d191f0a9e8, 0x91c7a89a91bff8b5, 0x919c08669185907f, 0x91752c64911deb5a, 0x90eb771190e2cc4b, 0x90b677ec90b05802, 0x90ae43f7907bcfae, 0x90686d19905f2a03, 0x8fed7fff8f4901ca, 0x8f3982618f34ded9, 0x8f168d818f0bdd8b, 0x8f042da68eb184ab, 0x8e6401df8e582719, 0x8e56a24f8e492fa9, 0x8e434af78e1a1b15, 0x8df5beed8dd74d76, 0x8da73f5b8da18f9c], fw [0x9ef616a89e8d0939, 0x9e576a7c9e3bd1db, 0x9e2d11b39e1d2780, 0x9de71b2e9dbba3ee, 0x9db0bd5a9da53522, 0x9d63054f9d6073c3, 0x9d4dd8409d3ca6b3, 0x9d3a0ba19d2f8be5, 0x9c9655039c49c171, 0x9c4699169c393287, 0x9c0dead69bec0e01, 0x9b6297ef9b4b30d5, 0x9b2783ad9b206bb1, 0x9b0f25809b0b99af, 0x9b09b7659ae225f0, 0x9adc94519ad4f0e2, 0x9ac7d42e9aa5a2fa, 0x99fa8b4b99e66b39, 0x999faf87998983d3, 0x997fb7f499570f8a, 0x98e7055d98a57cf7, 0x986cab9c983281fb, 0x98272ef2981925d3, 0x976c82ad97578f6d, 0x97461044973ec03c, 0x972ad06c97265671, 0x96dd0bc896d032d0, 0x96c12a4e961ea4c4, 0x96180ae495cced0b, 0x95b3159195a95b94, 0x9573438d95660005, 0x95228b5594d8a33e], fw [0xa5aabf10a5972ca0, 0xa5961291a577679f, 0xa5639e48a54661b6, 0xa52a9848a5248472, 0xa4f01284a4c3921d, 0xa4be004ba4b9c85c, 0xa4a7fbc6a47eb3b7, 0xa3fadf73a3ee6b6f, 0xa3cf7f17a3bb5567, 0xa3b81245a3b0cbea, 0xa3a2a3d3a36e7015, 0xa35d95d4a34be9e2, 0xa348f233a31ed4c6, 0xa2fe0424a2d5ae32, 0xa2cceca7a2ca14e2, 0xa2b9083aa2b14105, 0xa2a33f64a297187d, 0xa2866e59a2269af7, 0xa212f0eca1fe43a2, 0xa1fdfd4da1ee315e, 0xa1dc5da0a1c52cbf, 0xa1be3117a17f293a, 0xa140d030a10ec7f6, 0xa0ff8a58a0f1fa56, 0xa0b30a12a0a848ef, 0xa0a197f6a09816ea, 0xa0978959a08193ef, 0xa0480cb7a02a3832, 0x9fddffc79fd89301, 0x9fc4ecff9f92b617, 0x9f88a27f9f334c29, 0x9f17c4359f0ffde8], fw [0xaebd2eceae7ae693, 0xae75f26fae6b6cc0, 0xae63bcdbae59f5a0, 0xae0f8818adf8079c, 0xadc59353ad76e885, 0xad639590ad503dd8, 0xad36ea07ad3433b8, 0xad11a9e5ace0281a, 0xacdbf19dacaac67f, 0xac74dbdaac0b64a3, 0xab9e2a91ab5a88dc, 0xab2f12dfab2e832e, 0xab281433aaebfd41, 0xaab617abaa87e375, 0xaa6bde89aa226697, 0xaa0e63f9a9d2beb4, 0xa9c94101a9ae3238, 0xa99667aea952c964, 0xa9328acba92d2327, 0xa9267b14a919c4c9, 0xa903231ea8ffafd1, 0xa8e96911a8e4ceb8, 0xa8dc6227a86c4924, 0xa85695d2a82af25f, 0xa816b44da80ab761, 0xa7fca1c1a7dbd468, 0xa781e3e4a7800b35, 0xa77f88b9a77e51fc, 0xa75572b3a75002c4, 0xa6975f94a676bfbc, 0xa6511020a6482172, 0xa60d6601a5fbecee], fw [0xb814fc7fb7f8040a, 0xb7e891e2b7d90615, 0xb79ea9cbb787e07f, 0xb7781ac2b764b3e9, 0xb6cd7f3bb6be2cc0, 0xb6ba98e5b69b0af2, 0xb6912417b68bb877, 0xb654304bb5e1661c, 0xb5760230b56b854a, 0xb56a1b9ab529777e, 0xb505e7a9b4feb4d1, 0xb4be773db4a6f041, 0xb49f7300b4848b20, 0xb47d873fb45216d7, 0xb43f3b41b409c30a, 0xb3ca80e2b3bc67c3, 0xb380cfeeb3731846, 0xb350c223b34acd53, 0xb32e3e68b31e67e3, 0xb30802f4b304508c, 0xb2f39cfbb295a184, 0xb2847e3cb267c10c, 0xb2584beeb24d1fba, 0xb232e7e5b1a415e7, 0xb16d6a99b15e993d, 0xb1481badb145c388, 0xb0d7e19db0cfaf87, 0xb0ae57d4b09bcf72, 0xb087d92eb07d7a8f, 0xb0415be9aff89499, 0xafdf5c6fafbb0966, 0xaf16aa4daf00f263], fw [0xc213cc72c1f006a0, 0xc185b4e5c14c68c2, 0xc0b6f304c0876d0f, 0xc0556f51c03c2b59, 0xc01651c8bfda3397, 0xbfd1eecebf96b6db, 0xbf79b215bf4d1c45, 0xbef596e1bedeeae5, 0xbedc2cd5bec32298, 0xbeb2837fbea30416, 0xbe9dff12bdfac4b1, 0xbddc6b70bdd64355, 0xbda200efbd973d49, 0xbd8849febd7506bb, 0xbd66d3cfbd5bfa9d, 0xbd55d216bd1623bf, 0xbd116a48bd0f65ec, 0xbce4705bbca5da60, 0xbc9d9950bc563f11, 0xbc392d55bbf6b870, 0xbbf67fa1bbf07285, 0xbbe73907bbcd1181, 0xbb90c4afbb7fc599, 0xbb6f07c9bb67c3ae, 0xbb21e362baf21802, 0xbaeb592dbaa56002, 0xba73287bba463241, 0xba339e50ba0234be, 0xb9d95502b9d325ec, 0xb9cf8135b9c3b75e, 0xb911ea4db8dd3e06, 0xb8cbde3fb827a49e], fw [0xc95c7235c90357f6, 0xc8fc0a15c8f30588, 0xc8f273b1c8d69f7d, 0xc8cbcc03c8c3ecb5, 0xc8b79ba1c891a551, 0xc88cb000c87846d3, 0xc8032e30c7fc8567, 0xc7ef36e0c7853c18, 0xc77819afc74f0f39, 0xc74e2f68c746f263, 0xc71cb77dc71a5ac2, 0xc719fd16c7094399, 0xc7034d03c6af9ef1, 0xc6af91f9c69affdb, 0xc687407cc66b9e03, 0xc6543db1c634e67a, 0xc60643b5c5f4ae2b, 0xc586a718c57b6b02, 0xc5649d13c5466566, 0xc5447a07c52c54fb, 0xc51e9041c4ebddf1, 0xc488f20cc47923da, 0xc4662a1ec459cff6, 0xc40c4ebcc3fae732, 0xc3f84b66c3f3c6ea, 0xc3efa72bc3dc2b23, 0xc3bf4dc0c3ac12fb, 0xc36409fbc327833d, 0xc3023308c2de111c, 0xc2ae61b2c2942211, 0xc27521bbc271bbc2, 0xc24f65e4c24a4e49], fw [0xd2cd3657d2b3ea49, 0xd2928bcdd272af13, 0xd2617c46d25875b6, 0xd244e346d243c937, 0xd228d5c8d1c61ad0, 0xd193a687d14dbe72, 0xd14a9acad13e6bf7, 0xd0ae3b4ed07849ab, 0xd0690c0dcfc1cab6, 0xcf8b9a96cf86a386, 0xcf549dd0cf37f5ee, 0xcf0e2673cf0a9f19, 0xcf04ca57ced38cdd, 0xce97fb5cce849c88, 0xce4a5a97ce1bdd05, 0xce0c8a8ace0553c0, 0xcdd6f36acd8a681c, 0xcd5f1dcbcd2e7106, 0xcd03cea4ccde755c, 0xccaf973eccaad3d9, 0xcc9392f7cc7156ce, 0xcc3f6d3fcc37de0f, 0xcbe4c781cbd2e8ea, 0xcbc9c03bcba9e79c, 0xcba237b7cb777353, 0xcb4e1e69cb2385e7, 0xcadd8262cacc19a4, 0xcabc113dcaab0e19, 0xca7a6667ca13c567, 0xc9dd5f82c9ccd364, 0xc99c7ac6c988915a, 0xc97de07fc96e4449], fw [0xdbfa443adbb6a516, 0xdb8b869adb86eae2, 0xdb83d6b5db5647a5, 0xdb3fb337db34c6ee, 0xdb1d7aeddaf4f480, 0xdae74d87dacbc3c1, 0xdaa5be42da8429b9, 0xda7746f2da7671d3, 0xda238617d9898959, 0xd975d618d8e05283, 0xd8b52796d8a0209d, 0xd89ac68cd8750375, 0xd85fdbd5d85a01bd, 0xd852eac6d8486149, 0xd8428f2cd80d6d8d, 0xd7947414d7743916, 0xd75660c4d723ec7b, 0xd7179a2dd70715ca, 0xd6d6a3ced6a141f1, 0xd688181cd67d1928, 0xd64d3d01d643f4ab, 0xd5ec5cdcd5971fb7, 0xd5674b11d53b896e, 0xd52bf833d52b2280, 0xd4c36485d4b86e07, 0xd4b72fe4d45f6b97, 0xd422c16cd4185ff4, 0xd3e9c2ecd3dcca4d, 0xd3d45716d39a1b09, 0xd3878b1fd37d60c7, 0xd376ab86d34eb9ee, 0xd2fec6c6d2eacd51], fw [0xe47c69bee449b255, 0xe3f65acee3ee0cd5, 0xe3dbc87be37b35e1, 0xe373d794e36be366, 0xe3606d78e3221086, 0xe314c9cde2f84566, 0xe2ba43d8e28f1cc2, 0xe22be02ce1ea1020, 0xe1c85646e1c03560, 0xe18b9774e1565d32, 0xe13241c6e107d8a9, 0xe0c50ce2e0c29a63, 0xe0c13e04e0aa7ee9, 0xe0a0e9c8e08d0a97, 0xe07cc385e04d39ba, 0xe0460053e040ade4, 0xe0398567dff65870, 0xdfe6fc44dfe59581, 0xdfb20732df85f5af, 0xdf6d3994df4dd8cd, 0xdf20b80ddf09ddb1, 0xdebff869de9c075e, 0xde9a7f05de4b8287, 0xde4ad722de26f030, 0xde1187bbddd1f9eb, 0xdda2b9a1dd9d9469, 0xdd9ca880dd83841f, 0xdd7c1a65dd618951, 0xdd2b3135dcd504e2, 0xdcbb89d2dca7dae0, 0xdc9c3f23dc814d3e, 0xdc7dab09dc210c3d], fw [0xefc3613fefbb5e5f, 0xef8bc7c2ef7df42d, 0xef0d500deea4be8e, 0xee66a83bee5f1896, 0xed6a8dfaed56a48e, 0xec99df37ec85fd2f, 0xec78e7a1ec465a07, 0xec11efc7eba34d87, 0xeb9df663eb76ee5b, 0xea95acffea7db225, 0xea365c26ea1b10ff, 0xea13d036ea102da2, 0xe9f3450fe9ed651a, 0xe9bca872e9afb3f6, 0xe99dda3fe99a8481, 0xe977fb3de954ba4c, 0xe9224603e914789a, 0xe8fa682fe8d66247, 0xe8c7f3e6e85681a1, 0xe847370ee7f46de8, 0xe7e717c5e7ddced0, 0xe7910455e755ae03, 0xe71bdd68e6f59671, 0xe6ab0053e63700f0, 0xe62a26d3e627ae75, 0xe62044d4e6129248, 0xe5e58307e5c52d61, 0xe5bfa0f3e596c9ae, 0xe55dc199e55d40ac, 0xe54ae7d1e53839b8, 0xe4fb34c7e4909331, 0xe48de6ece47cced0], fw [0xf75c6b34f74b8440, 0xf733f34bf6d24c4e, 0xf6837ecbf661128e, 0xf63d3bd1f63ce449, 0xf61d4a44f6048190, 0xf5c5dac7f5c4bb81, 0xf5aa68fdf571a35b, 0xf570b601f55e2fe0, 0xf53f5bf7f4adfbbc, 0xf40b2b4ef3cfabd3, 0xf3c7b3bcf3c534b3, 0xf3c1a3cef3bb9404, 0xf3721e8ff361cd1b, 0xf348b681f32b2c8c, 0xf3154a09f3060922, 0xf2f937c5f2f542ac, 0xf2e49171f2dc39a7, 0xf2d394d9f2c3666a, 0xf2a264d1f2981a84, 0xf2932858f2540c55, 0xf24792d1f200cd5a, 0xf1dab05bf1d69ffb, 0xf1c81241f1a8b5a0, 0xf1a3586cf171e3e1, 0xf16d7850f15111c4, 0xf14c4646f113e0c4, 0xf0b65ed0f0ad6861, 0xf0ac8890f0a6020c, 0xf083ea87f07a1447, 0xf061a62bf05e83b7, 0xf0224ce2f00bc302, 0xefff8e18efee7e67], fw [0xffffffffffffffff, 0xff4e4e83ff3bc3b1, 0xff1fa3d1feef65bf, 0xfed1774efeb049bc, 0xfe9b79d8fe73d176, 0xfe415d2dfe3a65bd, 0xfe32052ffe0fb3bd, 0xfe09ccb8fe0390ba, 0xfdd8ddc8fdba9d4e, 0xfd742283fd43e471, 0xfd0a3ef0fd04c86e, 0xfcf9db40fcdf819e, 0xfcb952e8fcad0d55, 0xfca4b45bfc580f6c, 0xfc2b8f7ffbe07992, 0xfbcd81c5fbc9a9d9, 0xfbb82ce3fba87ac7, 0xfb4e4936fb2a9963, 0xfb2473f8fb136951, 0xfaf1ffaffaf19a20, 0xfaae52bffa971658, 0xfa8d079cfa470417, 0xfa0c9bb8fa054d77, 0xf9fa04aef9ca2a03, 0xf9be088ff9b42dd0, 0xf9014880f8fdbf7d, 0xf8927e27f8854318, 0xf866a4a9f8579e42, 0xf83b524af82dca21, 0xf81f0dcdf7fb2706, 0xf7d13c8df7c0792a, 0xf7b39e7df78b3908]]
set_option maxRecDepth 1000000 in
def HTl7 : List ℕ := [fw [0xf7c03730f7ba5c7, 0xf4efcaf0ef6bfd1, 0xef072e80eb6a87b, 0xe3a370a0e0d287e, 0xddc2b630d805d25, 0xcf1f4320c59c1cd, 0xbb828d70b231388, 0xb2060540ae9f0a1, 0xa363cde0a34c3ad, 0x997de9408ec0d6f, 0x8e47aca089141c0, 0x8685a8d08674879, 0x7a9dbb40775e1b8, 0x714a60907045b71, 0x6e231c006c9c1fb, 0x6bfe27e05b2995d, 0x5ab1f4a058e4899, 0x4c7221a04a1c9c2, 0x493201b0416e032, 0x404176f03d09d5f, 0x3897b5b036ed127, 0x36a245f03570712, 0x2bf576f02b201a1, 0x270b3100234c84f, 0x1b49ae2019c8283, 0x1822699016f4b03, 0x15b1523012f9c8a, 0x10c0b1d010ac932, 0xffc9c600e6b2c4, 0xa3181b00a1f326, 0x5799ee00255b54, 0x2525a5001ad956], fw [0x1f1f7f5c1e6303d3, 0x1e47050c1e09ba92, 0x1dd360b01dcdbd48, 0x1db5a88a1db07d40, 0x1d846bb61d25bb6a, 0x1cf38dfd1ca18eaa, 0x1c960dd11c63b44d, 0x1c34da191be30f10, 0x1bdcddcc1b11f239, 0x1aec052d1ad7d925, 0x1aa05f8719fe212a, 0x19ed9ce819ae8e87, 0x1971aaae191eaad9, 0x1902f8ac1900e783, 0x18d9f75e18d24779, 0x18cdac6d18a243ce, 0x1872bdd918404990, 0x17f425c217a5f7b8, 0x1767e16516bbbb7b, 0x164dc0ca15f71099, 0x15c2ac4915b6f2ca, 0x15a4b334158e5aa6, 0x15847e8114d6e2f7, 0x148518261439e122, 0x1382b658131b019f, 0x12f0c01f1272d1c7, 0x1234bb7411e889e8, 0x11d0288511b9c518, 0x119db43c115336b9, 0x1152c71511486ecb, 0x10f904c31060d25e, 0x10424fa70ffb90f2], fw [0x2d0550942cc88ffc, 0x2cba20a32c832da8, 0x2c7407582c1b1457, 0x2bcde83f2b8ce287, 0x2b3d98772b1c1f5c, 0x2aed93da2ae128e2, 0x2acda42b2abd7ba7, 0x2a8df5b22a7fef89, 0x2a668b262a5b8169, 0x2a53b4322a462ac7, 0x2a306f0e2a106f0f, 0x29ddfac629b83c49, 0x29983ca92983193e, 0x297e2c5f2979327e, 0x296e5aa42946be35, 0x28f6fcc728d9637b, 0x27e5899227d22aa3, 0x27c6d7ae279fb65a, 0x2790c7bf276ab735, 0x26d1cc6626b28f95, 0x26451d9b2569c93b, 0x24e1142724d8dc66, 0x24cebaef24c1b4e9, 0x24a6681d249691ef, 0x247f5cab244ff34d, 0x24160157240cabec, 0x2363a6a42325c6aa, 0x231c61bc2194e540, 0x2192dea52130866c, 0x2111f7aa20fe3590, 0x20baa45820ad4c03, 0x1fea1fa11f9b94fe], fw [0x3cfc60bb3c9bbfa1, 0x3c2ba6e83c273a30, 0x3c1cf5223bfc17c9, 0x3bc361363bc34382, 0x3b4d74fe3b3adceb, 0x3b11db8c3b07f84d, 0x3adcd3cd3a84d4af, 0x3a81e2593a71816e, 0x3a120e0c39806d10, 0x3979dba7394fd98e, 0x392189ec391d9290, 0x38eb1e4738d842b1, 0x386f7d9c36fc4c00, 0x367e27be365d25b5, 0x36358df235f7a0ad, 0x35ed918935dcb0f2, 0x351681ff34f48ebb, 0x34e40db63436b50d, 0x3430a3cf33f0271c, 0x33c25caf33b55b1c, 0x3379072e33358b75, 0x32f6ef6232f2fd10, 0x3258d5f0319dc572, 0x311e1c97310de34a, 0x308eeb0130373201, 0x300f3f9f2fd670bb, 0x2fc11ba32f97a36a, 0x2f74037e2f63ff4c, 0x2ed6df662eb3d87e, 0x2e87001a2e6f4e03, 0x2e6251882e17f74e, 0x2dd5c1e82da34d9f], fw [0x4af3d1334af37a8a, 0x4ace63344ab7a0bd, 0x4a9beeeb4a192f5b, 0x4917cb7e490328ea, 0x48d79ebd486efbd7, 0x485855304812d886, 0x47be6a654794d7ce, 0x477ca11d4731b9d8, 0x46acd3e2465d2ce5, 0x463ec4b346121eca, 0x45c4d243458bfb34, 0x45616819454ffa74, 0x450e34e94505528a, 0x44a1215d4490ae46, 0x446e43b343f971b5, 0x43eaf68c4375908c, 0x43291b2343172a73, 0x4298f54a425269da, 0x41dc537c41c08307, 0x416cbfb6415e47c1, 0x415cdcad41527eea, 0x413ee1d041200aa1, 0x40ddbaf240c79048, 0x40a22180408979f5, 0x4067881e3fca5413, 0x3fb743153f5b206b, 0x3f591b9d3f38c7f5, 0x3f20886d3f170456, 0x3edf39b13e7891ff, 0x3e6888a53e67f263, 0x3df91f343dd0a5fa, 0x3d8d39303d1cfd72], fw [0x5901be5e58e2b433, 0x58d2c72b58c80bbb, 0x58a0dcb4589a3887, 0x5875d1bd57d7d7bf, 0x57affc4a576b324d, 0x5748e63c573bac58, 0x5728fc7556999884, 0x566827f65626e924, 0x55f474db55d64bec, 0x5588378454e6f188, 0x54425e1b53b9778e, 0x53a483ef539dd1c7, 0x538b257853720fa6, 0x535a19a95321ebe4, 0x530a7e5a52a4b1ce, 0x5254fcdb52228892, 0x51e6a53551c8f14e, 0x519b6fd55186930c, 0x51423f5750fa718a, 0x50b72ad65083c07e, 0x506bf05a4f96c136, 0x4f81b41d4ebba70e, 0x4e6adc704e29319a, 0x4e174fa24ddabe32, 0x4dca62614dc1e0bd, 0x4d8b7b214d1edc0f, 0x4c64dfc94c56b5f1, 0x4c1d7a834bed72d9, 0x4bdff9d34bb1f963, 0x4b7aa38c4b744844, 0x4b38ca694b34074b, 0x4b26e4e24b065620], fw [0x67b917f967add13d, 0x679205d267919b48, 0x67738a13672517ae, 0x66a71099669b6de0, 0x6656465a663fd9df, 0x65fd903465b909a0, 0x6539556164b6a3dc, 0x64abce26648003b4, 0x647959dd6473d815, 0x647034b4643dc06b, 0x635099a663350ece, 0x62f3ac8862872833, 0x625e26e562567700, 0x62369bd962042790, 0x61c438a5619828d8, 0x612aaa0260b40b68, 0x60696cfb6056ab54, 0x6056a61360566083, 0x601c7c2b5fa90f6d, 0x5fa6b2fa5f8a1c90, 0x5f01251f5ee39221, 0x5e80a6135e52e7e3, 0x5e20739a5dfb31ac, 0x5d4f3f245d4e8044, 0x5d1fdd4c5d1c0bfb, 0x5cd92c305cbcf645, 0x5c98262d5bd2be21, 0x5bbf21075b81d896, 0x5ac665605a989dbe, 0x5a840ce05a738d09, 0x5a5e26ec59b53d07, 0x59503754590db866], fw [0x77c9359877878ac2, 0x7755167976f4ed2d, 0x769b3b8d7641f38b, 0x75b4b86975a145ad, 0x758678597571675a, 0x755046a77510528b, 0x74ed32d274ddde42, 0x749cde0e74853e0a, 0x747a9b207452c9c1, 0x7451d3b2743ade94, 0x73df707e73b78c62, 0x736dfbb0733238a4, 0x725389c1723b28f9, 0x71fab2bf71d26aaa, 0x71128bfc70e62241, 0x70bc009f70a7285b, 0x7095aa66706066c0, 0x704371416fbb860d, 0x6f8911c46f31097b, 0x6f1199d06e48bb66, 0x6e46a90c6e24c326, 0x6e0035906d81fd39, 0x6d7546ee6d54f0ac, 0x6d494fb46cd53c12, 0x6cc343cd6c0b1826, 0x6b6b6f2d6b62eb02, 0x6b2ce2eb6b005b99, 0x6af2e1b96aeeeba3, 0x6abe1a866a910996, 0x6a7e5ca06a0d52a2, 0x69a35aa569037deb, 0x68e35d5c68b91e68], fw [0x85bff0ce85906ad9, 0x852ad86b84fc049e, 0x8424be8883f24a3f, 0x83ea8f5f83bb441d, 0x830e05a482e51f39, 0x82d49fca825cc8e1, 0x8242d3cd8231c57a, 0x8225b81581da83b9, 0x81bea175816cec6d, 0x815f3cdb8123c7da, 0x80f6e74780bf2e44, 0x80a73f648074cb1b, 0x8063f33f80523a95, 0x804205be7ff7f1ac, 0x7fbf17b27f640e46, 0x7f2c0d5d7f0818af, 0x7ef073eb7e83a46f, 0x7e65a2097e4d3540, 0x7e17162e7dc7d886, 0x7dc546837db54e05, 0x7d1e4a887cb6db10, 0x7c806f197bfa2bf0, 0x7bd2397f7bbe927e, 0x7ba55b567ae1fa97, 0x7ae067837ad4c95a, 0x7aa24c1e7a8c8cf9, 0x7a741bdf7a1ea1a9, 0x79c90916798d88ea, 0x7984f9a3790b5333, 0x78d3271a789abd66, 0x7821feea7817e9e8, 0x77e6810f77cebf7b], fw [0x97e130ef97d8e2ec, 0x9786552a97461044, 0x96ee22c596ce3138, 0x96a8447496219cf5, 0x95ef7f8895ef28ac, 0x957b3f6d94949860, 0x94154fdb93e16448, 0x93d9b66993937813, 0x93276e5192c4f335, 0x9207c9f991a01d8e, 0x919f8d219166d556, 0x915984cc91486b09, 0x911deb5a90ae43f7, 0x90686d19901ecef8, 0x8f9091c28f87baba, 0x8f4901ca8f398261, 0x8f057d418ee4527f, 0x8ed5e88c8e7bc08d, 0x8e249d1d8e14fd04, 0x8e03321f8dd2313d, 0x8dbc69988d5fc4c5, 0x8cb801f98c5eb055, 0x8bd39bd48bc488f0, 0x8ba9b18d8b368aca, 0x8b009e898a6fd34d, 0x8a6981148a3bc544, 0x89fc36ea89f774c6, 0x8957261089476016, 0x8907689588d4f44c, 0x8841eb49880f7700, 0x87ce571d8709e3d7, 0x868693bc86134ae0], fw [0xa655d15aa63b3f90, 0xa61bb785a5961291, 0xa564acdaa4c167c2, 0xa4831798a479d440, 0xa4354168a409ccdf, 0xa3eebfbfa3c62e43, 0xa3bb5567a3b8da5b, 0xa3b30bd1a393b9fa, 0xa387a7cca34de839, 0xa2c22a80a2a69233, 0xa2342effa1dcb7a0, 0xa1be0931a195ebba, 0xa132f4b0a0ff8a58, 0xa0dcf922a08b7191, 0xa055c65f9fd08ac5, 0x9fb1c9ca9fa04cb3, 0x9f9b355c9f904913, 0x9f8ab4b79f7638a8, 0x9f6dd86a9f6130b0, 0x9f41d8fc9f2507c2, 0x9eae7ab79ea4fdbf, 0x9e6242b69e0bd478, 0x9e063c1b9dc4e163, 0x9d9d0b6a9d169b1e, 0x9d0450b59c7e68b9, 0x9c7d2bc99c693cb3, 0x9b731c529b6297ef, 0x9b277e9b9af8df19, 0x9a1006bf998983d3, 0x993c78c899388947, 0x98a5b8eb98454511, 0x980008de97f59d2e], fw [0xb62af3b5b5e1661c, 0xb5c2976ab5b51f3b, 0xb57ccc95b4fec53d, 0xb4efa1efb4c02492, 0xb4848b20b47fc802, 0xb3d97652b38e403d, 0xb355cdeeb33ee184, 0xb336ff03b32359a5, 0xb25b38a6b24af245, 0xb1dd138db1b4b62d, 0xb1a04471b16dd028, 0xb12883abb0df4b44, 0xb0d2752eb0c2d943, 0xb0b91401b0a1dc2c, 0xb09064fab07d7a8f, 0xb06d71ecb010c119, 0xb0091ba1afb67e1b, 0xaee65a5caec8af88, 0xae673e4fae43e1b4, 0xadf8079cade3df31, 0xad6ffabfad62d6b0, 0xad54f60aad00d863, 0xace69a3dac4299ea, 0xac07b5fcab4f0550, 0xaaf297feaa9e3fa1, 0xaa602dbeaa269293, 0xa9b8c2d1a981d99b, 0xa95bc61fa94351c5, 0xa8ec1556a8e96911, 0xa8c6f8e1a80ab761, 0xa7853e44a73ced54, 0xa6f10c77a6777008], fw [0xc69affdbc69a40fb, 0xc6584075c657a47a, 0xc5f4ae2bc58b1eaa, 0xc56817c2c54ada38, 0xc53b28ebc524a8f7, 0xc508b4a2c505e266, 0xc4999476c481f8df, 0xc4662a1ec3f84b66, 0xc394d09dc36ebd93, 0xc36e5fe7c33beb9e, 0xc2de111cc2dc69ae, 0xc2cf539bc11d9866, 0xc110c867c0e4ae52, 0xc0b23a09c09283e5, 0xc04c7bedc01a07a4, 0xbfcfdc79bfb3e8ad, 0xbfaae2f7bf786eae, 0xbf72a9dbbef596e1, 0xbeb595d3be54f312, 0xbe486ed4be25e099, 0xbcf044a6bcd6e62f, 0xbc409f7fbc0a190d, 0xbbc8cbe8bb6cfb52, 0xbaa49675ba7fde9f, 0xba26755fba208bea, 0xb9c98fa8b9084e0e, 0xb8c491ceb870ea4a, 0xb7eb7e9ab7ab6cfe, 0xb7618b47b72f16fe, 0xb71ee88fb6eeaa7d, 0xb6cd7f3bb6be2cc0, 0xb6af8e7ab6766d78], fw [0xd1e1ca7ed1c61ad0, 0xd193a687d138716c, 0xd11c2ffbd1132311, 0xd0f4a54ad0c23101, 0xd0bb95d0d0a67fc2, 0xd0730bacd0320463, 0xcfd5c930cfa354e7, 0xcf5448d9cf3b2559, 0xcf09ce68cf083eaa, 0xcec1d878ceafe911, 0xce32ae9bce141e8c, 0xce09f184cdf78edd, 0xcdd60d25cd177a39, 0xcd1164f9ccdef0b0, 0xccd1e3a4ccc96869, 0xccb4853fcc9ef3f0, 0xcc4e0359cc21789f, 0xcc2083a8cbe7ea6e, 0xcbe4c781cbc8875b, 0xcba9e79ccb825c90, 0xcb33ab87cb2385e7, 0xcaec0393cae91fc6, 0xcadfabfecadd8262, 0xcac8cf8acaa42bb8, 0xca96285aca5a7b1b, 0xca3b524ac9e9cab9, 0xc9b75670c99b6d3d, 0xc931b030c8eea23b, 0xc891a551c7f3f11d, 0xc7de4254c79ea89a, 0xc79be12ec781179a, 0xc719fd16c6cdaccc], fw [0xe0038494dff47ddd, 0xdfced6e3dfbb6822, 0xdf3b0e86df1fffd0, 0xde72a9a9de5c1342, 0xde4dfb17de466e52, 0xddee9f1edde687a9, 0xddd92ddbddd0fec1, 0xddb64cdcdd9d9469, 0xdd869f4bdd20d6e4, 0xdc95582bdc8986b5, 0xdc626e83dbb991ce, 0xdbb6a516db9f4a78, 0xdb871d85db64ed89, 0xdb63fb8edb3b6cb5, 0xdaccbb24dabcbdb1, 0xda2b222ed99cb2ff, 0xd93c726ad91bbf01, 0xd90746c4d8a4a592, 0xd88a6228d8750375, 0xd85cc4a7d85641b5, 0xd8330c1cd79ad9b7, 0xd7804798d75660c4, 0xd72dd1b4d723ec7b, 0xd713b7f3d6f940c1, 0xd6cdb46ed67bdff9, 0xd67acf05d636c5b6, 0xd60f0484d514ae70, 0xd4da5e98d4ad5e78, 0xd4933478d47aea2f, 0xd44f3124d43e43ac, 0xd43914f4d41453b1, 0xd39a3778d248a23f], fw [0xefb5fda2efb4a31f, 0xef838959ef40246a, 0xef3c2535ef2d9daf, 0xef1373afeea4be8e, 0xee87e03dee643b8e, 0xee3db240ee31c745, 0xede05207edb29dbf, 0xed9264f8ed85569a, 0xed707f3fed56a48e, 0xed2c8c17ecfa3293, 0xec5697d6ec465a07, 0xebfbbc42ebad928e, 0xeb5b760ceb0bff52, 0xeab8ad24ea560867, 0xea2653a9e9f3001b, 0xe954ba4ce914789a, 0xe9093c1fe8fa682f, 0xe8ee5625e8e8e5c2, 0xe8d6c7d6e8a4538d, 0xe84469ace8292c4c, 0xe791a430e749a7a0, 0xe72426fae6f59671, 0xe6cb0cfce6898323, 0xe6752b4be635f361, 0xe5328568e46a09f0, 0xe45fc2c3e40f41ed, 0xe34692d0e2bf4fa3, 0xe22ee2d0e22e09c8, 0xe21e10ade1565d32, 0xe14310dbe1382883, 0xe109c626e0d34b79, 0xe0c101cee06ec05a], fw [0xffffffffffffffff, 0xff6dc081ff6d5dac, 0xff6313c9ff3f4ae5, 0xff3ae963ff0ac57a, 0xfec92525feae7594, 0xfe73d176fe503bce, 0xfdad8a4cfd604837, 0xfd521e3dfd0a859e, 0xfc837fd6fc7ae6ae, 0xfc7ab7c7fb7a8339, 0xfb2473f8faf1ffaf, 0xfac1d532fa8a2ca8, 0xfa04d8eaf9e17618, 0xf9d49f19f9d264a1, 0xf9bf1b9ff9534c6e, 0xf94caa96f8cf2f45, 0xf8ceb8c3f89c447a, 0xf89b31e5f88eb6ee, 0xf82031a0f77ca6b6, 0xf7684aacf74475e3, 0xf735d663f697815f, 0xf639d105f6090c34, 0xf5d697ebf58ea3d6, 0xf55f79d6f5567eab, 0xf4adf348f307ef98, 0xf3060922f2dc39a7, 0xf2d7e19cf277e83d, 0xf253294cf2460dba, 0xf1d69ffbf18dac00, 0xf0c18905f0b4ea77, 0xf0ac8890f061a62b, 0xf04e3007f01c168d]]
set_option maxRecDepth 1000000 in
def HTl8 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff6d5dacfb2473f8, 0xfaf1ffaffa04d8ea, 0xf7684aacefb5fda2, 0xee643b8ee9093c1f, 0xe8d6c7d6dbb991ce, 0xd75660c4d4ad5e78, 0xd1c61ad0cfd5c930, 0xcd1164f9c9e9cab9, 0xc36e5fe7c0e4ae52, 0xc04c7bedb7618b47, 0xb355cdeeb1a04471, 0x9fa04cb396219cf5, 0x890768958841eb49, 0x8424be8880a73f64, 0x77878ac27510528b, 0x74853e0a7451d3b2, 0x6fbb860d64abce26, 0x647034b462369bd9, 0x5e52e7e35d4e8044, 0x5626e92453a483ef, 0x4b38ca694731b9d8, 0x41527eea351681ff, 0x2a8df5b22979327e, 0x27d22aa324d8dc66, 0x15a4b3341272d1c7, 0x714a60903897b5b, 0x1b49ae2005799ee]]
def NB : ℕ → ℕ
  | 4 => 4
  | 5 => 15
  | 6 => 30
  | 7 => 17
  | 8 => 1
  | _ => 0
def HB : ℕ → ℕ
  | 4 => fw [0xc6c54faf8ba0ff4d, 0x490449ba013370cb]
  | 5 => fw [0xfd2a32c0, 0xe8211631d3d6ffd6, 0xc1511734b012b8f1, 0x9e6e83a18a3c9e96, 0x78a0de966a5be987, 0x5bd8453e48257b58, 0x3918a063251c791d, 0x13ecdf290081e019]
  | 6 => fw [0xf78b3908efee7e67, 0xe47cced0dc210c3d, 0xd2eacd51c96e4449, 0xc24a4e49b827a49e, 0xaf00f263a5fbecee, 0x9f0ffde894d8a33e, 0x8da18f9c86174a22, 0x7d73ebbf763a34f8, 0x6d0a1060647de156, 0x5cb675855326d9f9, 0x4b38ca6941eaf66c, 0x3845c95331768e00, 0x2a8da8032245bb61, 0x196aa422123529cd, 0x87661840024c016]
  | 7 => fw [0xf01c168d, 0xe06ec05ad248a23f, 0xc6cdacccb6766d78, 0xa677700897f59d2e, 0x86134ae077cebf7b, 0x68b91e68590db866, 0x4b0656203d1cfd72, 0x2da34d9f1f9b94fe, 0xffb90f2001ad956]
  | 8 => 0x5799ee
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
def PTl4 : List ℕ := [fw [0x388310038834003, 0x1632000ae320010a, 0x330007b320008234, 0x37034002953020, 0xb12140074340007, 0x432000aa34001551, 0x2026f22101f8340, 0xf334001b333001, 0xc034001ac340006e, 0x3310065330009634, 0x10910001551000, 0x64340018a340008, 0x9214010910300f33, 0x3000842130030340, 0x2933000a333000, 0x8233001b630200ee, 0x102015b310004134, 0x4034102d33300, 0x37340035133002f, 0xc221014a34000ee1, 0x38833000af100, 0x2e7340012e34000, 0x85330032c1030323, 0x10301bb330019f33, 0x351340009c1020, 0x370330010a340004, 0xc340030010302ab3, 0x41035b340006a340], fw [0x37031000e733002, 0x7710300d934001b4, 0x340034d212031234, 0x1bb34000853400, 0x195330003032002d, 0x3340019934002291, 0x2b334000ae340, 0xac34100ae33000, 0xac33103591000335, 0x330019f340030934, 0x31522101c41000, 0xee103015b330017, 0x5214022910300362, 0x10016e2210223302, 0x344320031d21000, 0xcb10301b43100125, 0x340006e341006534, 0x14934002593400, 0x1c9100011a32000b, 0xb22102e6330009c1, 0x3017f2130175213, 0x38341003434100, 0xf634000f43400038, 0x33101ca10301c910, 0x300c533000be3400, 0x1bc103028e310019, 0x7340007b340024b3, 0x4000f8340024b330], fw [0x1d6341036021000, 0xaa330028e3300222, 0x1030096330031d21, 0x4022910202ed3300, 0x2603400222102021, 0x210301b3340000c3, 0x4101b43300212102, 0x29340024033002, 0xa7330014a3300010, 0x340012e330036534, 0x2b233001683410, 0x1683310195340024, 0x34001c4103015b3, 0x40018c34001ca102, 0x1c9102004133000, 0x95302027410001c4, 0x10200b121302e430, 0x200fd33001f83300, 0x15834000e731002c, 0xa103016530203123, 0x2002a73400375301, 0x2b2340011a34000, 0xf4310011a3300277, 0x100010834101d833, 0x101e921201bc1000, 0x1083310222100015, 0x510300f633001993, 0x3000f433000e7340], fw [0x643300, 0xf631002e1302021, 0xb212021922102da3, 0x202793100386340, 0xcf340003d21402, 0x8e3400284341031a, 0x340004c330027933, 0x14933003433400, 0x3d2130279340027, 0x53410036214023c2, 0x21036533002be103, 0x33534000e234000, 0xc5340031a33000fd, 0x3400322221031634, 0x1fc33000db3020, 0x35b3300260320023, 0x234101fc340031b3, 0x41032310000f8330, 0x2ed340022534102, 0xe7330017f21400cf, 0x330027410302e634, 0x15833001c03300, 0x30010000a334000c, 0x22210344330018a3, 0x3001d8341032c100]]
set_option maxRecDepth 1000000 in
def PTl5 : List ℕ := [fw [0x5cb10303ce34006, 0x933001323310231, 0x21205bf103053434, 0x649330038f2040, 0x60935003e3a4100d, 0xc34002ba714021bb, 0x4002322030249a42, 0x18c10305ec35107, 0x18340004d3500270, 0x35002c0b41008a21, 0x3017c10402bc3300, 0x36e34004bf330007, 0xb313067f340023cb, 0x4200aab4005b8350, 0x6a34006da33005, 0xb8340065c10406e9, 0x350012531206c220, 0x5000d70304643400, 0x74c35000d4702071, 0xc331000335103382, 0x202d95020303a41, 0x3a1302059435104, 0x87e0303947300749, 0x21506d135006d133, 0x394b3005943410, 0x18c100073735003e, 0xe340072220405023, 0x30076b3500113103], fw [0x31f350023010405, 0x24a0200823200249, 0xa320764221067835, 0x513a0206043230, 0x21b103018c710023, 0xca32030e35006783, 0x4007161040163213, 0x5ee323064935004, 0x87e020083100020b, 0x104017ca41015421, 0x301ce34000803500, 0x65535104d4241074, 0x12120256100064f3, 0x5101c53500173203, 0x6553410758b3106, 0x64341064935101ee, 0x10401cb213025310, 0x77833006403500, 0x64934101c321300f, 0xe330076a34004b73, 0x40064034001d8104, 0x65cb30002231304, 0x50204020720201a9, 0x3400401214002333, 0x17c10006223500, 0x6da350062234000f, 0xf203012531305f13, 0x4103a221306c1730], fw [0x2c0101049ba4101, 0x9d3500199350047e, 0xf300700351015421, 0x502ba10400d46010, 0x2b21040580340014, 0x422102a730202123, 0x1300ff33100f1203, 0x394340057723100, 0xfa33003031000446, 0xb41017ca01024910, 0x6e235006de3500, 0xd10406e2340000, 0x4104046f22106de3, 0x4000d633004a3340, 0x72333200ed21402, 0x3010002d9100050b, 0x330039410000ff20, 0x500a935002186020, 0x57420300ef22105c, 0xba1306c0351016d1, 0x7581040256103, 0x66231406b135002, 0x53103018032305bf, 0xa13013133006aa35, 0x24910403703140, 0x2d940200a0a0206a, 0xa33000fe350023ca, 0x20253a3102d9403], fw [0x1d735005f534002, 0x49a02000734105ad, 0x21406f435006af34, 0x63520300003410, 0x606253023c100060, 0x425303c1a0100a01, 0x4057e2020722314, 0x1a5340018c32006, 0x47330020b7040598, 0x21400db210037270, 0x2041335005ee2430, 0x52a3400450314071, 0xd220031110303c72, 0x402211000716102, 0x83104018cb3006, 0xfc321016e3300303, 0x10301ad3500758a4, 0x102ba100018cb400, 0x16133002b210003e, 0xe350023cb02073d3, 0x5101f6301073d341, 0xc2203056910005, 0x1533003db35002d9, 0x10201bc350049c34, 0x71c35104875030, 0x4bc22102dc221054, 0x530307373400487f, 0x30124330071c341], fw [0x43f1000256b4000, 0x8235002b43300239, 0x212013a104047e40, 0x3008234002c01000, 0x242350039533003a, 0x7103035e10005223, 0x4000623510233212, 0x1d810005f421302, 0x49b0202d950302a5, 0x1000062341011310, 0x4023f30101fa3300, 0x713203043320401f, 0x6340017cb4101ad3, 0x400376350016db01, 0x372103064734003, 0xc820306e933001cb, 0x313063623101d333, 0x35e104065ca020, 0x2635003e3a01054, 0xa21201c331300233, 0x5000d410404b7350, 0x3e340031110000, 0x20201048c3140023, 0x34003dd202021b34, 0x18c72000d41020, 0x2703400525340000, 0x735106b9350021b7, 0x4004393500000351], fw [0xff351043f10307, 0x49214043d3020056, 0x340053635003f010, 0x23cb3200fa3500, 0x52533000ff341025, 0x3b3102ba71300fa3, 0x400149331032b340, 0xa0102047ef3206, 0x3c34000dc351067f, 0x320011a35000d635, 0x25672000d33500, 0x3f0a0105f3221027, 0x833000dc34100cb3, 0x51039474000d6340, 0x40810400d334003, 0xf7312018c10406cd, 0x24300d4a0300cb34, 0x1031161005023500, 0x3f01040256320018, 0xc10200af351012d3, 0x2006910303c1701, 0x446a41016d10404, 0x8740300af341017c, 0x10306342030758a0, 0x1023f34004b73300, 0x256b3003cc350044, 0x6b3103e6350016d1, 0x3044610003f0a41], fw [0x3d2323036e35005, 0x1370206c13300692, 0x202021b100056034, 0x23c103016e3500, 0x4a81040165350075, 0x6253073921202211, 0x4016135005ef350, 0x21b104016e34002, 0x30103016da410218, 0x104016134000bd33, 0x11310203f32400, 0x5823510580350030, 0x3b3103e634002211, 0x30376340018cb20, 0x77520302d950003, 0x3b41048710300ed, 0x3240640301051820, 0x2013235104c22040, 0x3f731305a6203059, 0x8324013234101243, 0x50008f3400382313, 0x1a5350005a20301, 0x24340006120402f1, 0x350069f202018635, 0x1ee10206653300, 0x2ae330011c30406f, 0xf302034f1000249b, 0x32044610300d4703], fw [0x73733001c730302, 0xd9e32047ee0102c0, 0x10301fa350047e50, 0x302d9e0101f63500, 0x24a33102a5104065, 0xc60102ba10301fa3, 0x40023b21001f6330, 0x2b2102019420105, 0x24104045d330032b, 0x35002a51020446b4, 0x4ab30401d33500, 0xaa10003f0713028, 0x710401ce35005f13, 0x5102181000520303, 0x1d334003e371302, 0xbc34002871020637, 0x35004a8100018c74, 0x64934002f13400, 0x18c73000d4a01077, 0x834003cc34002033, 0x3203e31000256104, 0x25310405f535001, 0x9e351076a3500468, 0x3310487100018c34, 0x256102023c1040, 0x52470206ad340018, 0xc3300249103037f2, 0x5020b60206f2203], fw [0x5633003e3b0102, 0x4910202d9f300197, 0x301025674004bf34, 0x27f351023c1020, 0x20b100027835002d, 0x342025310102567, 0x30027f3410278340, 0x3341011a34001, 0xdb33002623510494, 0x1000311104025634, 0x560330076b3400, 0x2ba613049b100047, 0xee30030310402563, 0x3002473510412351, 0xff204031110204, 0x7ee32023f3300446, 0xb30072d3500487f3, 0x2065cb40023f3500, 0x43f712077022102c, 0x71306f4330047e1, 0x1ee103018cb10, 0x2d91030256b2003, 0xaf3200487500074c, 0x340017b330020f35, 0x102c010406c17400, 0x12c223039933003c, 0xe350050010002ba1, 0x10168340050b340], fw [0x2a302075e31400, 0xff202052a35003e3, 0x1030392303018024, 0x3060921403033410, 0x6793320536340030, 0x333102b210305b83, 0x10056d33003a7104, 0x2d9f2002e535100, 0xaa70305cb10002a5, 0x103044d220048740, 0x32b330047e4000, 0x394104021bb3004a, 0x3350049bb4106c1b, 0x30071835000a0a42, 0x47a320047a34002, 0xcc351008033002d9, 0x40004e921400bb20, 0x4000db4004f33050, 0x4ce3510287103037, 0x2104047e50004e51, 0xa0b02004d340, 0x45d35002ae35005, 0xef32002aa3510487, 0xe0102ae340074921, 0x3044533005cb1040, 0x163215000f340034, 0xf104065c10003f0b, 0x41014720303a7a01], fw [0x3fe342047e10202, 0xd9e3006c11040560, 0x35002c322406c110, 0x399340034f1030, 0x5c935002ba614000, 0xf3500303a3106012, 0x302c0a410446104, 0x26930105bf10003, 0x79351043f10400dc, 0x35004cd35006ed33, 0x2044610106c42020, 0x67633000fe340053, 0x43500027321065d3, 0x40069e30306c1b40, 0x758b41062232003, 0x5635100d47040691, 0x30301f930102dd22, 0x106e530305803300, 0x3a7701023622102f, 0x931403fb10405153, 0x500034350065c103, 0x77835001ac24303, 0x374104cd3400325, 0x35103e3104043e20, 0x102a431306092150, 0x5635004e4221030, 0x373104bf35003f01, 0x30325341047a350], fw [0x2d520306f434005, 0x1030487f0204e5, 0x10405b8330046435, 0x6d830303f01010, 0x1d733001bc340001, 0x1303040d351008f3, 0x50055135003e3101, 0x716103072d33001, 0x3aa01019d340006a, 0x3500199340067635, 0x1e340024f2410, 0x17120300a0b32049, 0xb104024c30307581, 0x4a81030494104, 0x3dc351039830205, 0xcb7130253b4106da, 0x340049b103056d35, 0xd10006b93400, 0x5bf71306d1340048, 0x7402016da0106af3, 0x3003eb301047e103, 0x54130303af35003, 0xb02210431302029a, 0x2120487102047e40, 0x2060632302952210, 0x446a3103af340030, 0xe34002d122403993, 0x50035e103042a302], fw [0x637340049b74106, 0x62204072d34006e9, 0x34001d2302064933, 0x106ad35000222130, 0x640330023d203047, 0xee02066535000a01, 0x6643510413330, 0x65d35000d4a0204, 0x20323049b3410654, 0x35006c6240073d33, 0x1062233005513400, 0x48a221024234006a, 0xa214021b330047ef, 0x2063c350062a214, 0x43f10205ef34006, 0x93400253a41021b, 0x730007b21303db34, 0x46f35104683510, 0x23ca4202d9f32046, 0xf341013a70100a0a, 0x3204683410513104, 0x408103075810300, 0x29332051f2200163, 0x214066c310024420, 0x403fb10307461000, 0x1542140413340044, 0x535002df20300a0b, 0x4200bd3500394330], fw [0x37020400d4a0405, 0x3930203e3b4106e2, 0x33006de330004b35, 0x3f061300d41030, 0x394b4003b623201c, 0xe330067f3500487e, 0x3201db35003ac243, 0x3e361301c534002, 0xc061305223500500, 0x104077233004ed31, 0x40536351043fa120, 0x6b133002e522100a, 0xa104006910004e51, 0x3052535006aa340, 0xa0103011310005, 0xbf10404875020719, 0x20205cb10206c134, 0x4b2202047e5020, 0x5bf1020083103017, 0xcb010372a0206af3, 0x5002122130678330, 0x16db41016534002, 0xc0b40017b35002bc, 0x350006910400c420, 0x404bd34001683500, 0x4b3300647350004, 0x72200758a3107423, 0x3004393400026340], fw [0x39021, 0x3ec2430249b420, 0x862040347221034, 0x521002d9e20008a3, 0x13054230203f0b01]]
set_option maxRecDepth 1000000 in
def PTl6 : List ℕ := [fw [0x2262150027a0202, 0x5334000b81050169, 0x3250204221030622, 0xb610402fa3120, 0x172340043620602c, 0x460300b2104039e3, 0x5003941050392105, 0x144260036636004, 0xa31302f533102fe, 0x10400a6104034c33, 0x1001e73202616040, 0x8ee41008010000d, 0x63410245241040a3, 0x40009e10401a9100, 0x18fb05043720503, 0xe1b42017cf03009c, 0x104010f350024eb5, 0x4034535003deb240, 0x3031030126330030, 0x210400ec30504053, 0x4000e822102d9a02, 0x11f60300b673104, 0xd204009c71200be, 0x20400a1305037e10, 0x5037d105004c7300, 0x12936002f7103008, 0xe1030030730005b3, 0x41028b35003e0730], fw [0x3330028aa0104, 0x1036101db204001b, 0xb500091303012fa0, 0x2033e35000db2600, 0x1f4221022e20401f, 0x22210312360012f7, 0x24018440303c6105, 0x1a9740018832502, 0x24360017c4030005, 0xb41039b250003035, 0x19c36104093600, 0x2de25003c6102024, 0xa2030005b5100051, 0x37635003f0205, 0x40db14033930501, 0xd935003b01010402, 0xb50012130203eeb3, 0x3075004053600, 0x184e0300cb301008, 0x910000e530102523, 0x30403b240359730, 0x237215031c10404, 0x2a60200fa100011b, 0xa0103e0b410267b5, 0x302bb34004372120, 0x275350016e31600b, 0xe2030307325026b2, 0x500277050261b14], fw [0x18b340036635004, 0x76120184f030435, 0xb43008e50403e110, 0x501f330601c43610, 0x3e010503de10500f, 0xd101020a35100fa1, 0x4036e3600359103, 0xa673103ed34000, 0x69221002033002c3, 0x360026120402fe60, 0x300f5104027cb400, 0x2f43010281350035, 0x210401637400184f, 0x4102f7b13001b330, 0x29b220015140303, 0xd410501853600026, 0x21503e110300a531, 0x303e010303de1030, 0x42bb430241350017, 0xcf01039a740036d3, 0x3000faa4102a7350, 0x3ea60301f510001, 0x1e20201514040054, 0x221001bb4000e610, 0x50017221032b1030, 0x37db400286b24013, 0x572400a6331042b6, 0x3003192210204203], fw [0x151500008ee0103, 0xd82050407105004c, 0xb400303a3102bc10, 0xde3040162b410, 0x15ab500162100013, 0x5a5202f7a1004031, 0x5001eb430409350, 0x151f42040210504, 0xd103004cb5002fc, 0x340011f10501acb5, 0x390360029a3500, 0x21520301c7315018, 0x7350003c213011c1, 0x103af20303f8105, 0x17c404036020403, 0x7e1030151e20039a, 0x100033232302a734, 0x39035000b6b310, 0x2a522301eb602015, 0x110002a424103ee1, 0x50085100002f220, 0x331100004036002, 0x7235003ea105001b, 0x7300152304010910, 0x4035610303521030, 0x143701014070300f, 0xdb5003ee103005d3, 0x5001011050077301], fw [0x27a340025026002, 0xa66020191704042a, 0x105015110301a970, 0x303c836100ad3400, 0x2a333003ea10002e, 0x3302005d340004c7, 0x2003c6a0103e0b30, 0x3c43600135a0202, 0x54221005a330039a, 0x10303c8351012634, 0xff750042b1010, 0x9d30102aa34002d, 0x2410170341033c2, 0x5003c43500143104, 0x140104013e10501, 0x91705040d71303c6, 0xa04001124001fa20, 0x3010230501dd3500, 0x1322500135105039, 0xa104004c32001341, 0x201e320303aa360, 0x25a260008c75304, 0x1d22101301040054, 0x204011b701007d22, 0x10162a5101f03600, 0x41035101ee360001, 0xbb32018440403753, 0x13040d105040c105], fw [0x3c6103001b10302, 0x6171403e0350002d, 0x6020153204009f35, 0x22434000b2b500, 0x22235002e2b40007, 0xe33003e730500051, 0x50303b530302b54, 0x8b61002f124303, 0xe034001b53050082, 0x20501631050184f2, 0x302ad20301621040, 0x3c670403e0a5101f, 0xc10003d2361041d2, 0x500330a020435a03, 0x4351050359b1302, 0xf7b5301e43600135, 0x100017cf2302cc34, 0x510300f56300, 0x35c26001d933003d, 0x2351022b350004bb, 0x42008071301ac100, 0x10c331026322102, 0xb2215005734003af, 0x30401a5221034c24, 0x1cd703008e5020, 0x24c2210170204017, 0xcf4200ae6100303b, 0x3042b10501fcb04], fw [0x31cb2400a6b4100, 0x7bb02009c602008e, 0x5000052221033335, 0x42735002ec2060, 0xa6b51018410400c, 0x220603f73610435a, 0x203e075003cc335, 0x301350018234001, 0xd320202f126001e5, 0x3510426342034760, 0x303e1102014f3500, 0x3b010003d4603006, 0xbb4303de104001e1, 0x5015320603bb360, 0x3f735103e074003, 0x1e20401de3400226, 0x335018b350037da0, 0x301de350027f2210, 0x1b10503e9360038, 0xb324005d36001761, 0x4001910502bcb04, 0x11f100020326004, 0xd7140303231037b, 0x20401d7341021c31, 0x203e935003cb3010, 0xe6603001e10201d, 0x735101a8702025b3, 0x6032bb40036d340], fw [0x4c10500e422100, 0x4b105010c30600ec, 0x360033422100e122, 0x1007b70301783410, 0x332253033333001a, 0xd10402a121003702, 0x5027c60201ac104, 0xce221018410000, 0x4c1020028301040d, 0x10401a8104034b20, 0x302f235001a71040, 0x3eb31601a6104001, 0xe61002a922103ba2, 0x500089b25029d351, 0x11633003ee10201, 0x1435000f12060055, 0x6020187340040310, 0x402c633000276020, 0x42ab400030100020, 0x2350037ea3101991, 0x500fa713040e360, 0x43c331008061200, 0xf57320063340040a, 0x3600253360003010, 0x5040310003692210, 0x191104017ce41002, 0xd105040a35002f12, 0x40013625002ec204], fw [0x36d253042a10303, 0x7eb53001b340004e, 0x10002e2b1000fab4, 0x42120404351030, 0x151f320266b05006, 0xb1050162b50019f3, 0x500fab500005351, 0x1cc250000336003, 0x2bb5003a91000135, 0x723023b350027231, 0x5035bb5001673050, 0x201702002d10001b, 0x2205042b10300733, 0x4000053410391361, 0x1c6104014f33103, 0x8f3610003350037d, 0x203012f723012130, 0x4040d31400551050, 0x3172050165710035, 0x9b530199100001bb, 0x3002fd35001e3221, 0x282350026171503, 0x52b5401bb1040261, 0x3140116350039e34, 0x33fa0301515040, 0x4e10501b6102009, 0xeb4300b672002d96, 0x40012f10001b4101], fw [0xfa730011634003, 0x9a7030114340008b, 0x105004cb2001c334, 0x38b24101c53050, 0x3ef340006ba03018, 0x45000324301001b7, 0x5002913150101640, 0x1e10301f510202, 0x630501dd340028f, 0x31303ff250011522, 0x1008c10301ed1050, 0x8510502ef35002c, 0x675003b2350001b7, 0x4001eb1040227b50, 0x2a7360019b22102, 0x1934102b53010080, 0x1010165602026070, 0x3003934000522050, 0x37e23101a9702008, 0xee4300fa33000057, 0x5100851030020360, 0x1fc731017c50400, 0x7b1050151e4202c4, 0xb5000b6100001b35, 0x8010300057410, 0x2035000c836003e, 0xab500127610013ea, 0x303e6206042b102], fw [0x21650025d30304, 0x9340001e6200341, 0xb500151b40021f10, 0x1003010301373600, 0x41b340021620303d, 0x220200b6105004c3, 0x5001ff2040202330, 0xb210503b124103, 0x3f10000263350080, 0x6130192100018534, 0x17ce4000a61050, 0x132221004c340033, 0xb40025e2210101b, 0x5403ed3600212104, 0x3d220500b610202, 0xb2335017ce42009e, 0xa030162b40009e10, 0x5009c105000a6400, 0x9a1050184f42040, 0x624000fab41028ab, 0x50020910500f5b43, 0x85713017b34000, 0x1b102006434200f5, 0x6100436204020110, 0x403fc341017c1000, 0x8e1040040350029, 0xa360008c10200551, 0x15140001fc105], fw [0x42b10001ad73100, 0x4931302b370200bf, 0x3010098350040d10, 0x28a10000c22210, 0x16822103f4203041, 0x92210135b5201b22, 0x40109a010417221, 0xc9350004c10303, 0xe1b52043c2030025, 0x330004b103043922, 0x403deb5401a67320, 0x3ad2400151f30033, 0x622103c730601253, 0x61012fb020141340, 0x18450302d331300, 0x8ef400151f40035b, 0x6020048206015132, 0x4c75003ad2600, 0x5b361017c503002, 0x71000410341033d3, 0x40005a36000b6b50, 0x1ff206004b10203, 0x7f203004c740005b, 0x3510328221020a34, 0x1043c30403c6a030, 0x1163600176b5000c, 0x8350005a35001143, 0x60008c1000151b30], fw [0x101102026610201, 0x8440001ba3310265, 0x105017c40000ff10, 0x5040db5400fd1050, 0x2c33400261105039, 0x464000fa10502c33, 0x500030b40033c203, 0x192b5102c6b3003, 0x13600130702008e, 0xe4200f5105017b33, 0x17b35004372320, 0x1d5340021273002c, 0x53400403b5403533, 0x60008e40001bf205, 0x11c603033bb5001, 0xc2306000e340009c, 0xb4000fa103017c50, 0xf510202473300, 0x8ef020187360024, 0x6340007bb5001af2, 0x400b6331006b103, 0x24e10203a120403, 0x6320300e6102007e, 0x360023b330027435, 0x1025333003e62030, 0x1fa2500143b4300b, 0x5250015172001011, 0x7e350027d304], fw [0x40db50035a30504, 0x2b40012f1050286, 0x1050055b5000a674, 0x1013510301203100, 0x4036400163100013, 0x4103017b360008e1, 0x2042bb530303b51, 0x241340043920300, 0x8c10403273500188, 0x350009e103027c10, 0x40352100012f1030, 0x33336000fc303008, 0x2315010a205011f1, 0x201e923002a4343, 0x11c10500a635100, 0x85104029f3420280, 0x303031731503b0a2, 0x102f0203025a2050, 0x1e434002ef340008, 0xc105011110502d83, 0x600261a040224313, 0xa634101d535000, 0x230600801040089, 0x10501d1304010910, 0x500c9360008ef300, 0x9736100b810001b, 0x536003a97030163b, 0x5402671040166220], fw [0x39c30602a610501, 0x3410002c6b50021d, 0x35001a7b4301a6b4, 0x3008ef4100e61000, 0x2f12210285340015, 0x140201d0221019a3, 0x6003c670500fab30, 0x43c24102ee22101, 0xc3330017235000b6, 0x103004e702010970, 0x102be21401511020, 0x14310503b822103e, 0x52040140105013e1, 0x1003a221021d340, 0x9f32500ca34003, 0xaa350009b31503e5, 0x221005a22401a663, 0x100a6103021a2500, 0x24e740037222103e, 0xa203009e1020151e, 0x43009c1030045100, 0x435b53009631602, 0x8a10401341050142, 0x204037020400b435, 0x2ba34000253600, 0x1fc74200a6751013, 0x10500c63050330b, 0x50001835102ba341], fw [0x2c233000b6b4001, 0x8b3600238351017c, 0x102008ee4002c610, 0x5020236002aa3500, 0x2c610002c4102008, 0x61500da304026b2, 0x403ba22100fa350, 0x35910000a6a4100, 0xc220402f1250030d, 0x2210165105037d60, 0x203e334000862040, 0x40c6030085a51016, 0x310200fa34001621, 0x502a733001bbb43, 0x2bc10503eeb4003, 0x30b5203c836003ea, 0xa03021fa2101b6b2, 0x4022236003f02030, 0x26b20600b1640013, 0xe60202aa312036d3, 0x50011c10001c4341, 0x2b3105013e60301, 0x6210102512500212, 0x71301adb4302a334, 0x1eb5300da3500, 0x1e53610132260007, 0x2250034a331028b3, 0x40015110400b7315], fw [0x212320031434301, 0x92105019a3500126, 0x360004630301b460, 0x3020f30401911050, 0x2e21040065203018, 0xf102037db5003b23, 0x60019910300fd104, 0x274350025a20401, 0x442050045b15004b, 0xb52019210300a922, 0x103f522101f03400, 0x212b40033b10001e, 0xe34001b610003d41, 0xba3140332350, 0x35b71001d536000, 0x482050101104035b, 0xb3001c8360015425, 0xfa750040cb500, 0x212b500184402030, 0x2b04017ce0102c67, 0x40017c104039a702, 0xfa101007920300, 0xfa74001102310073, 0x3600352b04001621, 0x18410200f51030, 0x17c40200e6104017, 0x610503ac3010162a, 0x41013c34200b4340], fw [0x2c5350015133001, 0x6430100d62400135, 0x102001ba5202fc33, 0x31d20400b87020, 0x14736101ad105006, 0xbb53033f70403f02, 0x401ac1050117313, 0x151f20026a35003, 0x9ab1402032210303, 0x104018235003b233, 0x212720012f1020, 0x201b4301a910501b, 0xb63003e620402fe1, 0x500f561301a8105, 0x1a710501a610503, 0xf8a01012935001fc, 0xb5401ad101031d34, 0x1041f35002f71040, 0x41e350023b360026, 0x67530130b50033f7, 0x5031c100037eb51, 0x2a0250010910302, 0x6174300ba21301a6, 0x10202f236003d220, 0x4018236002aa3130, 0x151b2001fc641016, 0x5b3002ec203008ef, 0x3200fd100026a330], fw [0x17ce43014a31500, 0x2da02008ef430178, 0x351015730103f870, 0x1007bb40008ee320, 0x292230024e100021, 0xa221022a36100f5b, 0x13008cb2502a8250, 0x25920503d931601, 0xba35000db2210261, 0x7130058201034c34, 0x20151740031c1050, 0x2832030284351043, 0x7213000c20301d62, 0x20039135101cd105, 0x2c9301000aa0201, 0xc610501f56030151, 0x73003aa330037d10, 0x345351008ef420, 0x2d8331013510400f, 0xf330013410400196, 0x400045704026b203, 0x143103017610003, 0x47100026110001bb, 0x1050184f02012f10, 0x400f333001513400, 0x30a301006631001b, 0x6105023834100457, 0x201b41050358221], fw [0x36a33003d820602, 0x4736001acb400246, 0x36002cb250039730, 0x30249361024eb240, 0x8306022435001f, 0x5101040db5103533, 0x4001a9b140231340, 0x11d35001ed10100, 0x9b330004034001fc, 0x10201b410001bf34, 0x2034110101eb1050, 0x26a3400030340017, 0xcf02033f1040402b, 0x2001621030183361, 0x27a36003de10001, 0x3e100027021501cc, 0x2600286740011cb5, 0x11fb5001a77300, 0x3567310253350035, 0x273101bb100010e2, 0x50009eb530407702, 0x4ba52003074000, 0x8061403311050129, 0x34001b822101ab35, 0x33010401cdb500, 0x17836103eeb50027, 0xf2600238361042c3, 0x60163104032b104], fw [0x356b50000e36002, 0x2a35101a710301a6, 0x103021f105019210, 0x4037e104037d1040, 0x151e300155314008, 0xee310302100026a3, 0x60017464001b8206, 0x3ad250026560202, 0xce35002442020267, 0xb43028a602019275, 0x10266b2502121050, 0xe6b5000ac221018, 0x410301dd36000a6a, 0x310414313004b623, 0x261b54000c20204, 0x1b35001973400209, 0x102018f105001eb5, 0x20151502007b6010, 0x12124101ed602017, 0xce02017c10302121, 0x200c93400240360, 0x35b105019035002, 0x8b360035910401a9, 0xa50020f3600201a1, 0x303c6a0203561040, 0x20110503e0b51020, 0x910300cd20400692, 0x303d4b500192351], fw [0x2ca20503e010003, 0xa91050209b50001b, 0xb42039e3300356b4, 0x1d9360037e1000, 0x2473500101b24030, 0x3732035610002463, 0x5001b6103042ab50, 0x18450201a870103, 0x420200fab510284, 0x36101ec20302c635, 0x39a1050134b500, 0x1ad102032736001a, 0xc10300f5b530286b, 0x54017c5020259221, 0x1bb103043d31501, 0x5ab3003f335003fc, 0x351004820301a910, 0x300b2b400184f010, 0x2223400382331001, 0x836100ac20501b61, 0x4016261301c3360, 0x29e34003ef35001, 0x7cf4100fa613040e, 0x3400085b50031630, 0x5024136002973040, 0x1ad1030151e3201c, 0x335000f571201991, 0x402b122101a9104], fw [0x212340007920501, 0x35b0203702030267, 0xa03026710503c6a0, 0x5012124202bcb540, 0x12fb520265101013, 0xb221010d30302d73, 0x3003aa34003c0313, 0x114330031c74302, 0x611010260105022b, 0x34002f2340038a30, 0x1040da0401356230, 0x14135003c6104035, 0x3350007920602661, 0x300ffb5001ebb50, 0xf5715024035002, 0xa3360021f1000184, 0xe4202ce340029a34, 0x261103012f6230, 0x212b20035f25003c, 0x83400409330009a6, 0x40011d34002fd313, 0x2d8350008561303, 0x30100027c70303ab, 0x221017f25002ce33, 0x2d2204024e1050, 0x1e436103b0105015, 0x320501e020200ff7, 0x4002032050097221], fw [0x33b70303c670200, 0xa6b3102861020212, 0x75000cf202008e50, 0x3010230602861000, 0x9430600a6a5103e, 0xa1010151f430184e, 0x400ff7300212710, 0x1ba42033234003, 0x323300212740036d, 0x32300092210130b4, 0x1fc103007b6020, 0x1b8204027c10501a, 0xdb0300ffb3002ce3, 0x60021d360006f305, 0x2cc360030720503, 0xe1104034e22101b4, 0xb5003e0104001d25, 0x3de102039c3310, 0x1eb3201b9314031, 0x23500143b5300573, 0x6000a53060184f43, 0x37e630020110303, 0x8235002563010212, 0x3500260b5000fd60, 0x303d410201fc1040, 0x42a100001bb5201d, 0x2250008ee30020a3, 0x61008571401ec304], fw [0x3ea6020085b5101, 0x3735000e82040385, 0x2010429330005220, 0x602fc36000856140, 0x42b720037e732030, 0x3b4302fe10002203, 0x15024d206020d640, 0x2a61010165b5003, 0xef33003d23410407, 0xa10040d101040c10, 0x4008071402f7b430, 0x34160203c731301d, 0x5330043420503036, 0x3102a33500089b05, 0x12b20502c536001, 0x7cf43022b360040c, 0xb40040310203a9b5, 0x32734004021040, 0x1cb22101a0221016, 0x3b2401ed10002121, 0x3030930101ada02, 0x1de33001aca2302, 0x9736000253400025, 0x350028a105015325, 0x3035274200faa510, 0x36d3600209104033, 0x2360015861003ee1, 0x4019a34002c7206], fw [0x1ba32016920501, 0xa7b5303ee72001a6, 0xb530261104029f33, 0x1019624200482040, 0x24202013c205008, 0xe402043510403333, 0x40027a35000b5221, 0x3702060191a0303, 0x1cb5401d2221008a, 0x306018535003d220, 0x30365221014f3600, 0xb930102b361202c, 0x673003642210303b, 0x4102fb36002c4105, 0x42b104042a10403, 0xe0a41001e3320036, 0x21301c8340040c10, 0x24e104018fb250, 0x40e350028234002a, 0x6603012c301029f3, 0x40266100012fa52, 0x3c8350024b35001, 0x1164000807150030, 0xb500084203001b62, 0x2e27020184e430, 0x40a2130301340001, 0xeb42001b10004027, 0x30018c2040172243], fw [0x7920403ee10001, 0x84e0202f71050027, 0x10503031020184e4, 0x102fc3500330b300, 0x1ff2050126350021, 0x2a130227b30009cb, 0x500352641001d260, 0x85612001e10403, 0x7d603004c1000267, 0x10201b2253001b10, 0x40266104008cb050, 0x2f620401bbb53008, 0xef31027cb5000383, 0x40028236101de360, 0x259325013562402, 0xe2105004b1000176, 0xb40003834101b6b5, 0x403fe25001a61000, 0x14f3400045b05021, 0xfb50028235100ac3, 0x25012f62401d7361, 0x3b634002d834002, 0xaa36001adb53037a, 0x36100a5316021e22, 0x102d910502671030, 0x5104026610501a, 0x8a02028ab40004b7, 0x2301c435101a9b54], fw [0x3cd221011d36001, 0xeba10040d60400f4, 0x312004c104004b10, 0x4031c10200612200, 0x245240008e403008, 0xee0202fb350037eb, 0x430033303031c103, 0x2b0221028a10300, 0x1e100024d2040281, 0x315009c610017ce0, 0x3004ba4201ee3300, 0x20910003a1221027, 0x1640028610301d12, 0x41008e4040003340, 0x3e1723037e63102, 0x3b340039034003de, 0x7430184e2303bb35, 0x14622100f57140, 0x29d361029e36001e, 0x2303003010401f03, 0x50017ce230303105, 0x359b43030210501, 0x7236000b4360029e, 0x35001c8350011c60, 0x20286104026f3150, 0x37630402fe101033, 0xb420137340042c3, 0x4013e2030282360], fw [0x1b330101b674000, 0xa6100006b1040341, 0x10503e110003e0b5, 0x162b510184e010, 0x33f105011a31502e, 0xc205039e36001c53, 0x602d7360033b105, 0x15c30600db25001, 0x78221033110101eb, 0xb4002d735003c035, 0x3b2340041b3600, 0x3301050267b1303f, 0x33600426330037eb, 0x4101c6602039ab54, 0x2b3a10024734004, 0xd743001b72003cc, 0x2150392610015150, 0x30151e40032b1050, 0x8e100032bb01005, 0x51010303b0100ff1, 0x2bc10403d2206, 0x2c4100032b60203, 0xe62050201b53041f, 0x34003f334001f033, 0x330103041e3400, 0x1ee3500130601017, 0x330100fb31502182, 0x2102cc35001e4350], fw [0x89102018f1000305, 0x3610184504034925, 0x9322103183400, 0x37e10200be34101f, 0x130300e1250028aa, 0x202e73010184f04, 0x3e9340037120203, 0x535100851010244, 0x2030192a51037430, 0x1041f360000e3500, 0x41e36003f0206017, 0xcf4002ad20203663, 0x40008010503fc361, 0x2ca315043d33001, 0xfb61003fd220042b, 0x359105042b73, 0x103e033002ef3600, 0x1b22600356105035, 0x21050383301007b1, 0x403ef360012b315, 0x14136002e2b5001, 0x62713033160302a6, 0x100002c25003d233, 0x10267a1203ce2020, 0xff35002c4104016, 0xb3160356102001e6, 0x3003e0b400352102]]
set_option maxRecDepth 1000000 in
def PTl7 : List ℕ := [fw [0xce40000c40400, 0x1eb640000b500010, 0xb620004f42000de0, 0x20013e0100307100, 0xb60000aa51000, 0xc4050029503002c1, 0x2000fb010033602, 0x5505001075000, 0x223250013504002f, 0xb520012606000e72, 0x6002c103000e3250, 0x221040034e10000, 0x4505000374200276, 0x21002b105002f621, 0x8105002633100, 0x30b30002c760001c, 0x241002a106000710, 0x400177400034f430, 0x221050001b41002, 0xdb52003570300151, 0x1db30001db64, 0x345020003a5000, 0x33503001cb64002a, 0x1030029105000cf4, 0x1fa6100026210, 0x10b610004730000, 0x9e030034e300031a, 0x6000007230029402], fw [0x9400000364100, 0xdf0500054000029, 0x103002f106000310, 0x2da21000b1060, 0x271040016f03001, 0x3f320009e5000075, 0x50001b540028104, 0xde05002f10300, 0x134020000b52000d, 0x70100261030035b5, 0x4001b76000126210, 0x271050004503002, 0x6a4000356030003b, 0x300016505000f604, 0x2e106002d10600, 0x1ca6200044000000, 0x73000356410014b6, 0x2002610400146210, 0x74030034b43001, 0x3f04000fb410007f, 0x500032b650019b60, 0xd404000222100, 0xde0300346300000, 0x3300031b25002da5, 0x171000033e400, 0x4e520018221000, 0xa105000de43000d4, 0x500016020016e02], fw [0x103002950200, 0x134040021b620030, 0x6100035102002c10, 0x400122210031a210, 0x26240002bf01000, 0x26030020b64000f2, 0x40034105000a710, 0x11704003310500, 0xce010029f510013, 0xe43002db500033f4, 0xfa0100134050, 0x47200014a60003, 0x4401003210200087, 0x4000016050024703, 0x22100003410100, 0x2c105000f3410014, 0xa21000d104003110, 0x6000fa610004f400, 0xbb600032b50003, 0x4e540004f50002a1, 0x20033e540010704, 0x15726000432000, 0xfb51002c360000c, 0x1040027606001736, 0x3b540024b600, 0xdf010004b40000, 0x1704002a1040035b, 0x510001b310004b50], fw [0x5602001640500, 0x33b400004e540003, 0xb600029a310030b5, 0xc505001cb520, 0x2f6040035331000, 0x2a600026a2100111, 0x50022b60002f102, 0x24b61001010200, 0x16401000f6050013, 0xf12000d403002d10, 0x40029f530031b050, 0x323500003106001, 0x3f51000a603001bb, 0x5000271000032750, 0x345030029e3200, 0x2d102000ea050009, 0xf200029e42000310, 0x2001f650001d7600, 0x35b210016500000, 0x2106000f10500276, 0x260001106000bb50, 0x22b650007f4300, 0xf702000e1060000, 0x1060030602001860, 0x3002862100351060, 0x13e040001b01000, 0x170500075020009f, 0x50002d7040033f03], fw [0x216210029b5300, 0x26b400026b500033, 0xf020032104000a61, 0x28b64001ba600, 0x107030000360001, 0xb3500035b01002bf, 0x200311040034103, 0x350001cb6200, 0x27b250032105001c, 0xb6100306500005e0, 0x20007e0300051050, 0x35a61001d750000, 0x5f0300197050008b, 0x5400295000031105, 0xb3500026b6400, 0x2aa500007b430004, 0x105002ab60000ce5, 0x32b600021a500, 0x34e520002100003, 0x3e53001410200044, 0x200131040000b30, 0x15604000d50500, 0xa604000e6060005, 0xe510032100000410, 0x200316050030a500, 0x2f1040012106002, 0x66030035a31000fa, 0x60000b3300031704], fw [0x13505000810600, 0x31a6200043400004, 0xe53002fa21000a70, 0x30004f200035b410, 0x7a03001ca42000, 0x710500031030029e, 0x2000356040034501, 0xf741001bb6000, 0x5e50002cb250006, 0x10200191060034f5, 0xdf4300356060, 0xe7530005100000, 0x3104000b3400004b, 0x2000134030013f31, 0x2be03000d40000, 0x21b600007e54001f, 0xb610030250001710, 0x2001610500001040, 0xab510035103001, 0xf7020029f500029e, 0x530029231002ab64, 0x27604000110400, 0x7600001a010000, 0x102002ab50001260, 0x4001510600007500, 0x29f540035104000, 0xf705003410200357, 0x4001ca520033103], fw [0x26b60002cb5000, 0x19704002fb62001d, 0x33000226030035a0, 0x3002bf500035a010, 0x1b3300007e04000, 0xdb43001d1050029f, 0x400034f42000a106, 0x33f43001c10500, 0x3410000137310013, 0xe510002b60003122, 0x1000410300352030, 0x33300034f53002, 0xdb6200075030035b, 0x4001ab500013f41, 0xe723001b10200, 0xde010017750002b, 0xf40001ca32000475, 0x277040009e010, 0x29400001ab60003, 0x4e31002d62100047, 0x4000353040034e41, 0xb3600033e4100, 0x1a1050007f010017, 0xa60000bb65000550, 0xe1000029e410, 0x286030000a50000, 0x4350002c750002aa, 0x60002be40002a100], fw [0x1cb600034e5300, 0x2da620003360000c, 0x1050029504001f60, 0x4000062300081040, 0x2cb400005b50003, 0x4f54000de540033f, 0x540004e420034e42, 0x327040033e4300, 0x34b5300357020007, 0x1030016e04002771, 0x40032b25001e1050, 0xa704001b740000, 0x4e40000df03000ce, 0x54000b102000fb54, 0x31b650035a2100, 0x186050034f520033, 0xf530011a60000e62, 0x10009e4000037300, 0xeb650007e52002, 0x6b62000450200311, 0x1c1000013f43, 0x1e7300013f0200, 0x2b640001f7030009, 0xf4000135020004f5, 0x10011604001db600, 0xc7020007e50001, 0x77300035a410022b, 0x6200165010013400], fw [0xfa04000f10600, 0xd5030011b600034, 0xe40001b753001fb5, 0xb730000e1020, 0x37600007400002, 0x1a21000ce020022a, 0x50013e02002f603, 0x16e05003570600, 0xbb40000c400002a, 0xa40001d7400034e3, 0x2002d62400096400, 0xe1030003b64001, 0xca3000141000003a, 0x300014b25001db50, 0x13b43000df0400, 0x27603000ab60002f, 0xb60002bf03002ab3, 0x5f50001fa500, 0x2b610027724000, 0x4f43002b40000352, 0x4100067040001b64, 0x2be50000170300, 0xd105001a100001c, 0x640002c730002c35, 0x81030000b620, 0xde040011b52003, 0x5b640007f0400226, 0x2100071020010b25], fw [0x181000026b5200, 0x29e43000d1030029, 0x4050012603000260, 0x400344000010b500, 0x1e7420014604001, 0xbb3000141060028a, 0x6000131050022102, 0x3b50001340100, 0x2a610012102000b, 0x1000001a610007f4, 0x2003162100131010, 0x1b360000cb50001, 0x46050005f5100211, 0x50029b51001f250, 0x17b250007f5300, 0xa6200281000013, 0xe54001cb500029f4, 0x1002010500111060, 0xb1050010106000, 0x4f540004e43000ce, 0x30017b300006100, 0xfa41001734000, 0x1fb600015b65000f, 0xa51001cb42000b75, 0x26b420034e120, 0x33e130034f20001, 0xc7430027b050004f, 0x530003a600030a30], fw [0x11b50000f10300, 0x26105001d3600022, 0xa210035602000cf0, 0x200181020007e530, 0x247040017106002, 0xdb600016101000e1, 0x40029f520033f50, 0x1db54000b76000, 0x1cb540008b64000f, 0x1040010a600007f5, 0x4001f7040007e420, 0x7b530029f30002, 0x67310004e230000b, 0x40000e1050034504, 0x26100001c64100, 0x2c740001bb400033, 0x5040000a60002160, 0x40015102001fa600, 0x1bb250013503002, 0x11000016e1500317, 0x140027a210024102, 0x2fa60002b40500, 0x177600007f520004, 0xe410026342001ab5, 0x2002260400294040, 0x2c330000ea21000, 0xb74000317240004e, 0x300028a500000624], fw [0x14b600033b5000, 0x26a50000f6130009, 0xe20000ab50001c10, 0x30001b5100131020, 0x13f030022605001, 0xb1060034f32001aa, 0x600029f20002d724, 0x29e51000df5300, 0x29e30001d1000034, 0x40200334030005e0, 0x3002a105001b1030, 0x2d1000014105001, 0xeb54003350000131, 0x3000a702001a106, 0x10b60003070200, 0x11a5000327260011, 0x104000ab61002910, 0x40031604001e6400, 0x101040007e32000, 0x26050021a6000357, 0x50028105001c621, 0x67050013e5200, 0x11102001aa500032, 0x703001cb51001010, 0x5002710600067030, 0x166020031603001, 0x35000266210028a, 0x210019102001cb32], fw [0x13b030013e4100, 0x2be0100295050022, 0x205001e106003560, 0x50016e03002e1050, 0xdf54002d105002, 0x9f310001a510029e, 0x40000db530029630, 0xaa61000aa5000, 0x3440400334040033, 0x1000001604001e10, 0x2000cf5400326040, 0x34e43002da52001, 0x7105003440500334, 0x50001b610013e03, 0x294030029f3200, 0x13501002c3400014, 0x603000e604000cf0, 0x300016030035b610, 0x13e05000f704002, 0x6b310015105002be, 0x2001f710000bb25, 0x19100000550100, 0x121000003b400017, 0xb40001d106002c10, 0x6001c1060034f400, 0x227530004f30000, 0x45040029100001d3, 0x500004e500006706], fw [0x22b25003472000, 0x2973200306040001, 0x702001b750002d60, 0x40033e030001a410, 0x29e52002fa50001, 0xb1050034f120033f, 0x13000fb640000100, 0x1f106001860400, 0x29e500004f410001, 0x706000f6020029f4, 0x20013f420021b520, 0x106040034f51003, 0x3f51000eb250021b, 0x50001a102000f703, 0x7504000f60300, 0x20b54002b5050016, 0x10000016060013a0, 0x20013f5300156030, 0x3340002f100000, 0xdf020003a4000033, 0x500016f040000724, 0x2f105000cf5000, 0x1cb400034f100026, 0x742000e605003070, 0x4000440300063060, 0x31a61002cb30001, 0x3e31000de530005e, 0x4000cb40001ca21], fw [0x7f32001970300, 0x186060002102001f, 0x6030009f01003570, 0x10013f5400074020, 0xa6020005401000, 0x11050014b650013e, 0x4200037310013b53, 0x13f01001560500, 0x2670300001050016, 0xf050034e50000e20, 0x50035105002c7530, 0x2a210016400001, 0xca40000540500044, 0x40029f430018621, 0x1f6100001a3100, 0x13f520015606000b, 0xb3000272210024a6, 0x1c1020000a520, 0x44050011b62003, 0x4104002470500331, 0x400037400029e31, 0x37500010b6500, 0x18a2100321060035, 0x731001d1040017b5, 0x34e20002fb500, 0x2a743001c104002, 0xab40001b104000e6, 0x300311020021603], fw [0x34505000d50400, 0x33505001b7300018, 0xb06002ab540005f0, 0x2000410400007400, 0x34f300016f15002, 0xf723001ca500017b, 0x650007e43002c100, 0x35a51001c24000, 0x30a600007405002c, 0xb600029b43002a64, 0x1000c50400227230, 0x1b1000013f05002, 0x8b54001f6020013e, 0x3200003400029631, 0x34403001b34000, 0x7f030015b250034, 0xf3100334000017b6, 0xfb600027b650, 0x5f040004f23001, 0x7350002210600045, 0x11100001e103, 0x117030026b5400, 0x4f5200221030003, 0x1050021106001e10, 0x40004e200022a600, 0x41000027605002, 0x664100201060013e, 0x53001db400026a60], fw [0x15a2100345000021, 0x1020028106003574, 0x20028a400031b600, 0x30b600029102001, 0x1000020104001ab, 0x40001bb650035601, 0xf713002710200, 0xcf010029e540034, 0x347310007e0, 0x100126050034e510, 0x26640001ab62003, 0x3e51000fb6100261, 0x60007f020007e02, 0x2d6030033e0200, 0x9f030024100001c, 0xa6000227250034f4, 0x10016f020033f410, 0x26102002cb65002, 0xda600033e50000e7, 0x25000aa60001d730, 0x1a7030004e5100, 0x29b41001d3400025, 0x106001ca410013e1, 0x20006b0600051010, 0x35b310015621001, 0x2a210017330000c6, 0x100241060007404]]
set_option maxRecDepth 1000000 in
def PTl8 : List ℕ := [fw [0x500000, 0x7310000e, 0x510000f410000505, 0xf30000040300, 0xf310000e500000, 0x1040000e20000072, 0xf120000f510, 0xf100000404000, 0xe4300004050000f, 0x400000f320000402, 0x504000040000, 0xe120000f200000, 0xe400000e320000e5, 0x30000f540000e420, 0xb530000f52000, 0xf4200001000000f, 0x530000e310000e41, 0x5010000f5000, 0x10200001030000, 0xe520000503000010, 0x5000040100001010, 0xe540000b43000, 0x6300000e100000f, 0x4300005020000e30]]
def PT (s b : ℕ) : ℕ :=
  match s with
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
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_16 : span (Z 4) 16 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_16_16 : span (Z 4) 16 16 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_32_16 : span (Z 4) 16 32 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_48_16 : span (Z 4) 16 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_64_16 : span (Z 4) 16 64 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_80_16 : span (Z 4) 16 80 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_96_16 : span (Z 4) 16 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_112_16 : span (Z 4) 16 112 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_128_16 : span (Z 4) 16 128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_144_16 : span (Z 4) 16 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_160_16 : span (Z 4) 16 160 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_176_16 : span (Z 4) 16 176 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_192_16 : span (Z 4) 16 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_208_16 : span (Z 4) 16 208 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_224_16 : span (Z 4) 16 224 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_240_8 : span (Z 4) 8 240 = true := by decide +kernel
theorem j_4_0_32 : span (Z 4) 32 0 = true := @span_join (Z 4) 16 0 16 h_4_0_16 h_4_16_16
theorem j_4_32_32 : span (Z 4) 32 32 = true := @span_join (Z 4) 16 32 16 h_4_32_16 h_4_48_16
theorem j_4_64_32 : span (Z 4) 32 64 = true := @span_join (Z 4) 16 64 16 h_4_64_16 h_4_80_16
theorem j_4_96_32 : span (Z 4) 32 96 = true := @span_join (Z 4) 16 96 16 h_4_96_16 h_4_112_16
theorem j_4_128_32 : span (Z 4) 32 128 = true := @span_join (Z 4) 16 128 16 h_4_128_16 h_4_144_16
theorem j_4_160_32 : span (Z 4) 32 160 = true := @span_join (Z 4) 16 160 16 h_4_160_16 h_4_176_16
theorem j_4_192_32 : span (Z 4) 32 192 = true := @span_join (Z 4) 16 192 16 h_4_192_16 h_4_208_16
theorem j_4_224_24 : span (Z 4) 24 224 = true := @span_join (Z 4) 16 224 8 h_4_224_16 h_4_240_8
theorem j_4_0_64 : span (Z 4) 64 0 = true := @span_join (Z 4) 32 0 32 j_4_0_32 j_4_32_32
theorem j_4_64_64 : span (Z 4) 64 64 = true := @span_join (Z 4) 32 64 32 j_4_64_32 j_4_96_32
theorem j_4_128_64 : span (Z 4) 64 128 = true := @span_join (Z 4) 32 128 32 j_4_128_32 j_4_160_32
theorem j_4_192_56 : span (Z 4) 56 192 = true := @span_join (Z 4) 32 192 24 j_4_192_32 j_4_224_24
theorem j_4_0_128 : span (Z 4) 128 0 = true := @span_join (Z 4) 64 0 64 j_4_0_64 j_4_64_64
theorem j_4_128_120 : span (Z 4) 120 128 = true := @span_join (Z 4) 64 128 56 j_4_128_64 j_4_192_56
theorem j_4_0_248 : span (Z 4) 248 0 = true := @span_join (Z 4) 128 0 120 j_4_0_128 j_4_128_120
theorem z_4 : span (Z 4) 248 0 = true := j_4_0_248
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
theorem h_5_144_16 : span (Z 5) 16 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_160_16 : span (Z 5) 16 160 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_176_16 : span (Z 5) 16 176 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_192_16 : span (Z 5) 16 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_208_16 : span (Z 5) 16 208 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_224_16 : span (Z 5) 16 224 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_240_16 : span (Z 5) 16 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_256_16 : span (Z 5) 16 256 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_272_16 : span (Z 5) 16 272 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_288_16 : span (Z 5) 16 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_304_16 : span (Z 5) 16 304 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_320_16 : span (Z 5) 16 320 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_336_16 : span (Z 5) 16 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_352_16 : span (Z 5) 16 352 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_368_16 : span (Z 5) 16 368 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_384_16 : span (Z 5) 16 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_400_16 : span (Z 5) 16 400 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_416_16 : span (Z 5) 16 416 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_432_16 : span (Z 5) 16 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_448_16 : span (Z 5) 16 448 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_464_16 : span (Z 5) 16 464 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_480_16 : span (Z 5) 16 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_496_16 : span (Z 5) 16 496 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_512_16 : span (Z 5) 16 512 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_528_16 : span (Z 5) 16 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_544_16 : span (Z 5) 16 544 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_560_16 : span (Z 5) 16 560 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_576_16 : span (Z 5) 16 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_592_16 : span (Z 5) 16 592 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_608_16 : span (Z 5) 16 608 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_624_16 : span (Z 5) 16 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_640_16 : span (Z 5) 16 640 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_656_16 : span (Z 5) 16 656 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_672_16 : span (Z 5) 16 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_688_16 : span (Z 5) 16 688 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_704_16 : span (Z 5) 16 704 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_720_16 : span (Z 5) 16 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_736_16 : span (Z 5) 16 736 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_752_16 : span (Z 5) 16 752 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_768_16 : span (Z 5) 16 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_784_16 : span (Z 5) 16 784 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_800_16 : span (Z 5) 16 800 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_816_16 : span (Z 5) 16 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_832_16 : span (Z 5) 16 832 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_848_16 : span (Z 5) 16 848 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_864_16 : span (Z 5) 16 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_880_16 : span (Z 5) 16 880 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_896_10 : span (Z 5) 10 896 = true := by decide +kernel
theorem j_5_0_32 : span (Z 5) 32 0 = true := @span_join (Z 5) 16 0 16 h_5_0_16 h_5_16_16
theorem j_5_32_32 : span (Z 5) 32 32 = true := @span_join (Z 5) 16 32 16 h_5_32_16 h_5_48_16
theorem j_5_64_32 : span (Z 5) 32 64 = true := @span_join (Z 5) 16 64 16 h_5_64_16 h_5_80_16
theorem j_5_96_32 : span (Z 5) 32 96 = true := @span_join (Z 5) 16 96 16 h_5_96_16 h_5_112_16
theorem j_5_128_32 : span (Z 5) 32 128 = true := @span_join (Z 5) 16 128 16 h_5_128_16 h_5_144_16
theorem j_5_160_32 : span (Z 5) 32 160 = true := @span_join (Z 5) 16 160 16 h_5_160_16 h_5_176_16
theorem j_5_192_32 : span (Z 5) 32 192 = true := @span_join (Z 5) 16 192 16 h_5_192_16 h_5_208_16
theorem j_5_224_32 : span (Z 5) 32 224 = true := @span_join (Z 5) 16 224 16 h_5_224_16 h_5_240_16
theorem j_5_256_32 : span (Z 5) 32 256 = true := @span_join (Z 5) 16 256 16 h_5_256_16 h_5_272_16
theorem j_5_288_32 : span (Z 5) 32 288 = true := @span_join (Z 5) 16 288 16 h_5_288_16 h_5_304_16
theorem j_5_320_32 : span (Z 5) 32 320 = true := @span_join (Z 5) 16 320 16 h_5_320_16 h_5_336_16
theorem j_5_352_32 : span (Z 5) 32 352 = true := @span_join (Z 5) 16 352 16 h_5_352_16 h_5_368_16
theorem j_5_384_32 : span (Z 5) 32 384 = true := @span_join (Z 5) 16 384 16 h_5_384_16 h_5_400_16
theorem j_5_416_32 : span (Z 5) 32 416 = true := @span_join (Z 5) 16 416 16 h_5_416_16 h_5_432_16
theorem j_5_448_32 : span (Z 5) 32 448 = true := @span_join (Z 5) 16 448 16 h_5_448_16 h_5_464_16
theorem j_5_480_32 : span (Z 5) 32 480 = true := @span_join (Z 5) 16 480 16 h_5_480_16 h_5_496_16
theorem j_5_512_32 : span (Z 5) 32 512 = true := @span_join (Z 5) 16 512 16 h_5_512_16 h_5_528_16
theorem j_5_544_32 : span (Z 5) 32 544 = true := @span_join (Z 5) 16 544 16 h_5_544_16 h_5_560_16
theorem j_5_576_32 : span (Z 5) 32 576 = true := @span_join (Z 5) 16 576 16 h_5_576_16 h_5_592_16
theorem j_5_608_32 : span (Z 5) 32 608 = true := @span_join (Z 5) 16 608 16 h_5_608_16 h_5_624_16
theorem j_5_640_32 : span (Z 5) 32 640 = true := @span_join (Z 5) 16 640 16 h_5_640_16 h_5_656_16
theorem j_5_672_32 : span (Z 5) 32 672 = true := @span_join (Z 5) 16 672 16 h_5_672_16 h_5_688_16
theorem j_5_704_32 : span (Z 5) 32 704 = true := @span_join (Z 5) 16 704 16 h_5_704_16 h_5_720_16
theorem j_5_736_32 : span (Z 5) 32 736 = true := @span_join (Z 5) 16 736 16 h_5_736_16 h_5_752_16
theorem j_5_768_32 : span (Z 5) 32 768 = true := @span_join (Z 5) 16 768 16 h_5_768_16 h_5_784_16
theorem j_5_800_32 : span (Z 5) 32 800 = true := @span_join (Z 5) 16 800 16 h_5_800_16 h_5_816_16
theorem j_5_832_32 : span (Z 5) 32 832 = true := @span_join (Z 5) 16 832 16 h_5_832_16 h_5_848_16
theorem j_5_864_32 : span (Z 5) 32 864 = true := @span_join (Z 5) 16 864 16 h_5_864_16 h_5_880_16
theorem j_5_0_64 : span (Z 5) 64 0 = true := @span_join (Z 5) 32 0 32 j_5_0_32 j_5_32_32
theorem j_5_64_64 : span (Z 5) 64 64 = true := @span_join (Z 5) 32 64 32 j_5_64_32 j_5_96_32
theorem j_5_128_64 : span (Z 5) 64 128 = true := @span_join (Z 5) 32 128 32 j_5_128_32 j_5_160_32
theorem j_5_192_64 : span (Z 5) 64 192 = true := @span_join (Z 5) 32 192 32 j_5_192_32 j_5_224_32
theorem j_5_256_64 : span (Z 5) 64 256 = true := @span_join (Z 5) 32 256 32 j_5_256_32 j_5_288_32
theorem j_5_320_64 : span (Z 5) 64 320 = true := @span_join (Z 5) 32 320 32 j_5_320_32 j_5_352_32
theorem j_5_384_64 : span (Z 5) 64 384 = true := @span_join (Z 5) 32 384 32 j_5_384_32 j_5_416_32
theorem j_5_448_64 : span (Z 5) 64 448 = true := @span_join (Z 5) 32 448 32 j_5_448_32 j_5_480_32
theorem j_5_512_64 : span (Z 5) 64 512 = true := @span_join (Z 5) 32 512 32 j_5_512_32 j_5_544_32
theorem j_5_576_64 : span (Z 5) 64 576 = true := @span_join (Z 5) 32 576 32 j_5_576_32 j_5_608_32
theorem j_5_640_64 : span (Z 5) 64 640 = true := @span_join (Z 5) 32 640 32 j_5_640_32 j_5_672_32
theorem j_5_704_64 : span (Z 5) 64 704 = true := @span_join (Z 5) 32 704 32 j_5_704_32 j_5_736_32
theorem j_5_768_64 : span (Z 5) 64 768 = true := @span_join (Z 5) 32 768 32 j_5_768_32 j_5_800_32
theorem j_5_832_64 : span (Z 5) 64 832 = true := @span_join (Z 5) 32 832 32 j_5_832_32 j_5_864_32
theorem j_5_0_128 : span (Z 5) 128 0 = true := @span_join (Z 5) 64 0 64 j_5_0_64 j_5_64_64
theorem j_5_128_128 : span (Z 5) 128 128 = true := @span_join (Z 5) 64 128 64 j_5_128_64 j_5_192_64
theorem j_5_256_128 : span (Z 5) 128 256 = true := @span_join (Z 5) 64 256 64 j_5_256_64 j_5_320_64
theorem j_5_384_128 : span (Z 5) 128 384 = true := @span_join (Z 5) 64 384 64 j_5_384_64 j_5_448_64
theorem j_5_512_128 : span (Z 5) 128 512 = true := @span_join (Z 5) 64 512 64 j_5_512_64 j_5_576_64
theorem j_5_640_128 : span (Z 5) 128 640 = true := @span_join (Z 5) 64 640 64 j_5_640_64 j_5_704_64
theorem j_5_768_128 : span (Z 5) 128 768 = true := @span_join (Z 5) 64 768 64 j_5_768_64 j_5_832_64
theorem j_5_0_256 : span (Z 5) 256 0 = true := @span_join (Z 5) 128 0 128 j_5_0_128 j_5_128_128
theorem j_5_256_256 : span (Z 5) 256 256 = true := @span_join (Z 5) 128 256 128 j_5_256_128 j_5_384_128
theorem j_5_512_256 : span (Z 5) 256 512 = true := @span_join (Z 5) 128 512 128 j_5_512_128 j_5_640_128
theorem j_5_768_138 : span (Z 5) 138 768 = true := @span_join (Z 5) 128 768 10 j_5_768_128 h_5_896_10
theorem j_5_0_512 : span (Z 5) 512 0 = true := @span_join (Z 5) 256 0 256 j_5_0_256 j_5_256_256
theorem j_5_512_394 : span (Z 5) 394 512 = true := @span_join (Z 5) 256 512 138 j_5_512_256 j_5_768_138
theorem j_5_0_906 : span (Z 5) 906 0 = true := @span_join (Z 5) 512 0 394 j_5_0_512 j_5_512_394
theorem z_5 : span (Z 5) 906 0 = true := j_5_0_906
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
theorem h_6_960_16 : span (Z 6) 16 960 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_976_16 : span (Z 6) 16 976 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_992_16 : span (Z 6) 16 992 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1008_16 : span (Z 6) 16 1008 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1024_16 : span (Z 6) 16 1024 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1040_16 : span (Z 6) 16 1040 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1056_16 : span (Z 6) 16 1056 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1072_16 : span (Z 6) 16 1072 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1088_16 : span (Z 6) 16 1088 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1104_16 : span (Z 6) 16 1104 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1120_16 : span (Z 6) 16 1120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1136_16 : span (Z 6) 16 1136 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1152_16 : span (Z 6) 16 1152 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1168_16 : span (Z 6) 16 1168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1184_16 : span (Z 6) 16 1184 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1200_16 : span (Z 6) 16 1200 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1216_16 : span (Z 6) 16 1216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1232_16 : span (Z 6) 16 1232 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1248_16 : span (Z 6) 16 1248 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1264_16 : span (Z 6) 16 1264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1280_16 : span (Z 6) 16 1280 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1296_16 : span (Z 6) 16 1296 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1312_16 : span (Z 6) 16 1312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1328_16 : span (Z 6) 16 1328 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1344_16 : span (Z 6) 16 1344 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1360_16 : span (Z 6) 16 1360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1376_16 : span (Z 6) 16 1376 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1392_16 : span (Z 6) 16 1392 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1408_16 : span (Z 6) 16 1408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1424_16 : span (Z 6) 16 1424 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1440_16 : span (Z 6) 16 1440 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1456_16 : span (Z 6) 16 1456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1472_16 : span (Z 6) 16 1472 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1488_16 : span (Z 6) 16 1488 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1504_16 : span (Z 6) 16 1504 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1520_16 : span (Z 6) 16 1520 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1536_16 : span (Z 6) 16 1536 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1552_16 : span (Z 6) 16 1552 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1568_16 : span (Z 6) 16 1568 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1584_16 : span (Z 6) 16 1584 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1600_16 : span (Z 6) 16 1600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1616_16 : span (Z 6) 16 1616 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1632_16 : span (Z 6) 16 1632 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1648_16 : span (Z 6) 16 1648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1664_16 : span (Z 6) 16 1664 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1680_16 : span (Z 6) 16 1680 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1696_16 : span (Z 6) 16 1696 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1712_16 : span (Z 6) 16 1712 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1728_16 : span (Z 6) 16 1728 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1744_16 : span (Z 6) 16 1744 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1760_16 : span (Z 6) 16 1760 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1776_16 : span (Z 6) 16 1776 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1792_16 : span (Z 6) 16 1792 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1808_16 : span (Z 6) 16 1808 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1824_16 : span (Z 6) 16 1824 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1840_16 : span (Z 6) 16 1840 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1856_16 : span (Z 6) 16 1856 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1872_16 : span (Z 6) 16 1872 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1888_16 : span (Z 6) 16 1888 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1904_14 : span (Z 6) 14 1904 = true := by decide +kernel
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
theorem j_6_960_32 : span (Z 6) 32 960 = true := @span_join (Z 6) 16 960 16 h_6_960_16 h_6_976_16
theorem j_6_992_32 : span (Z 6) 32 992 = true := @span_join (Z 6) 16 992 16 h_6_992_16 h_6_1008_16
theorem j_6_1024_32 : span (Z 6) 32 1024 = true := @span_join (Z 6) 16 1024 16 h_6_1024_16 h_6_1040_16
theorem j_6_1056_32 : span (Z 6) 32 1056 = true := @span_join (Z 6) 16 1056 16 h_6_1056_16 h_6_1072_16
theorem j_6_1088_32 : span (Z 6) 32 1088 = true := @span_join (Z 6) 16 1088 16 h_6_1088_16 h_6_1104_16
theorem j_6_1120_32 : span (Z 6) 32 1120 = true := @span_join (Z 6) 16 1120 16 h_6_1120_16 h_6_1136_16
theorem j_6_1152_32 : span (Z 6) 32 1152 = true := @span_join (Z 6) 16 1152 16 h_6_1152_16 h_6_1168_16
theorem j_6_1184_32 : span (Z 6) 32 1184 = true := @span_join (Z 6) 16 1184 16 h_6_1184_16 h_6_1200_16
theorem j_6_1216_32 : span (Z 6) 32 1216 = true := @span_join (Z 6) 16 1216 16 h_6_1216_16 h_6_1232_16
theorem j_6_1248_32 : span (Z 6) 32 1248 = true := @span_join (Z 6) 16 1248 16 h_6_1248_16 h_6_1264_16
theorem j_6_1280_32 : span (Z 6) 32 1280 = true := @span_join (Z 6) 16 1280 16 h_6_1280_16 h_6_1296_16
theorem j_6_1312_32 : span (Z 6) 32 1312 = true := @span_join (Z 6) 16 1312 16 h_6_1312_16 h_6_1328_16
theorem j_6_1344_32 : span (Z 6) 32 1344 = true := @span_join (Z 6) 16 1344 16 h_6_1344_16 h_6_1360_16
theorem j_6_1376_32 : span (Z 6) 32 1376 = true := @span_join (Z 6) 16 1376 16 h_6_1376_16 h_6_1392_16
theorem j_6_1408_32 : span (Z 6) 32 1408 = true := @span_join (Z 6) 16 1408 16 h_6_1408_16 h_6_1424_16
theorem j_6_1440_32 : span (Z 6) 32 1440 = true := @span_join (Z 6) 16 1440 16 h_6_1440_16 h_6_1456_16
theorem j_6_1472_32 : span (Z 6) 32 1472 = true := @span_join (Z 6) 16 1472 16 h_6_1472_16 h_6_1488_16
theorem j_6_1504_32 : span (Z 6) 32 1504 = true := @span_join (Z 6) 16 1504 16 h_6_1504_16 h_6_1520_16
theorem j_6_1536_32 : span (Z 6) 32 1536 = true := @span_join (Z 6) 16 1536 16 h_6_1536_16 h_6_1552_16
theorem j_6_1568_32 : span (Z 6) 32 1568 = true := @span_join (Z 6) 16 1568 16 h_6_1568_16 h_6_1584_16
theorem j_6_1600_32 : span (Z 6) 32 1600 = true := @span_join (Z 6) 16 1600 16 h_6_1600_16 h_6_1616_16
theorem j_6_1632_32 : span (Z 6) 32 1632 = true := @span_join (Z 6) 16 1632 16 h_6_1632_16 h_6_1648_16
theorem j_6_1664_32 : span (Z 6) 32 1664 = true := @span_join (Z 6) 16 1664 16 h_6_1664_16 h_6_1680_16
theorem j_6_1696_32 : span (Z 6) 32 1696 = true := @span_join (Z 6) 16 1696 16 h_6_1696_16 h_6_1712_16
theorem j_6_1728_32 : span (Z 6) 32 1728 = true := @span_join (Z 6) 16 1728 16 h_6_1728_16 h_6_1744_16
theorem j_6_1760_32 : span (Z 6) 32 1760 = true := @span_join (Z 6) 16 1760 16 h_6_1760_16 h_6_1776_16
theorem j_6_1792_32 : span (Z 6) 32 1792 = true := @span_join (Z 6) 16 1792 16 h_6_1792_16 h_6_1808_16
theorem j_6_1824_32 : span (Z 6) 32 1824 = true := @span_join (Z 6) 16 1824 16 h_6_1824_16 h_6_1840_16
theorem j_6_1856_32 : span (Z 6) 32 1856 = true := @span_join (Z 6) 16 1856 16 h_6_1856_16 h_6_1872_16
theorem j_6_1888_30 : span (Z 6) 30 1888 = true := @span_join (Z 6) 16 1888 14 h_6_1888_16 h_6_1904_14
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
theorem j_6_960_64 : span (Z 6) 64 960 = true := @span_join (Z 6) 32 960 32 j_6_960_32 j_6_992_32
theorem j_6_1024_64 : span (Z 6) 64 1024 = true := @span_join (Z 6) 32 1024 32 j_6_1024_32 j_6_1056_32
theorem j_6_1088_64 : span (Z 6) 64 1088 = true := @span_join (Z 6) 32 1088 32 j_6_1088_32 j_6_1120_32
theorem j_6_1152_64 : span (Z 6) 64 1152 = true := @span_join (Z 6) 32 1152 32 j_6_1152_32 j_6_1184_32
theorem j_6_1216_64 : span (Z 6) 64 1216 = true := @span_join (Z 6) 32 1216 32 j_6_1216_32 j_6_1248_32
theorem j_6_1280_64 : span (Z 6) 64 1280 = true := @span_join (Z 6) 32 1280 32 j_6_1280_32 j_6_1312_32
theorem j_6_1344_64 : span (Z 6) 64 1344 = true := @span_join (Z 6) 32 1344 32 j_6_1344_32 j_6_1376_32
theorem j_6_1408_64 : span (Z 6) 64 1408 = true := @span_join (Z 6) 32 1408 32 j_6_1408_32 j_6_1440_32
theorem j_6_1472_64 : span (Z 6) 64 1472 = true := @span_join (Z 6) 32 1472 32 j_6_1472_32 j_6_1504_32
theorem j_6_1536_64 : span (Z 6) 64 1536 = true := @span_join (Z 6) 32 1536 32 j_6_1536_32 j_6_1568_32
theorem j_6_1600_64 : span (Z 6) 64 1600 = true := @span_join (Z 6) 32 1600 32 j_6_1600_32 j_6_1632_32
theorem j_6_1664_64 : span (Z 6) 64 1664 = true := @span_join (Z 6) 32 1664 32 j_6_1664_32 j_6_1696_32
theorem j_6_1728_64 : span (Z 6) 64 1728 = true := @span_join (Z 6) 32 1728 32 j_6_1728_32 j_6_1760_32
theorem j_6_1792_64 : span (Z 6) 64 1792 = true := @span_join (Z 6) 32 1792 32 j_6_1792_32 j_6_1824_32
theorem j_6_1856_62 : span (Z 6) 62 1856 = true := @span_join (Z 6) 32 1856 30 j_6_1856_32 j_6_1888_30
theorem j_6_0_128 : span (Z 6) 128 0 = true := @span_join (Z 6) 64 0 64 j_6_0_64 j_6_64_64
theorem j_6_128_128 : span (Z 6) 128 128 = true := @span_join (Z 6) 64 128 64 j_6_128_64 j_6_192_64
theorem j_6_256_128 : span (Z 6) 128 256 = true := @span_join (Z 6) 64 256 64 j_6_256_64 j_6_320_64
theorem j_6_384_128 : span (Z 6) 128 384 = true := @span_join (Z 6) 64 384 64 j_6_384_64 j_6_448_64
theorem j_6_512_128 : span (Z 6) 128 512 = true := @span_join (Z 6) 64 512 64 j_6_512_64 j_6_576_64
theorem j_6_640_128 : span (Z 6) 128 640 = true := @span_join (Z 6) 64 640 64 j_6_640_64 j_6_704_64
theorem j_6_768_128 : span (Z 6) 128 768 = true := @span_join (Z 6) 64 768 64 j_6_768_64 j_6_832_64
theorem j_6_896_128 : span (Z 6) 128 896 = true := @span_join (Z 6) 64 896 64 j_6_896_64 j_6_960_64
theorem j_6_1024_128 : span (Z 6) 128 1024 = true := @span_join (Z 6) 64 1024 64 j_6_1024_64 j_6_1088_64
theorem j_6_1152_128 : span (Z 6) 128 1152 = true := @span_join (Z 6) 64 1152 64 j_6_1152_64 j_6_1216_64
theorem j_6_1280_128 : span (Z 6) 128 1280 = true := @span_join (Z 6) 64 1280 64 j_6_1280_64 j_6_1344_64
theorem j_6_1408_128 : span (Z 6) 128 1408 = true := @span_join (Z 6) 64 1408 64 j_6_1408_64 j_6_1472_64
theorem j_6_1536_128 : span (Z 6) 128 1536 = true := @span_join (Z 6) 64 1536 64 j_6_1536_64 j_6_1600_64
theorem j_6_1664_128 : span (Z 6) 128 1664 = true := @span_join (Z 6) 64 1664 64 j_6_1664_64 j_6_1728_64
theorem j_6_1792_126 : span (Z 6) 126 1792 = true := @span_join (Z 6) 64 1792 62 j_6_1792_64 j_6_1856_62
theorem j_6_0_256 : span (Z 6) 256 0 = true := @span_join (Z 6) 128 0 128 j_6_0_128 j_6_128_128
theorem j_6_256_256 : span (Z 6) 256 256 = true := @span_join (Z 6) 128 256 128 j_6_256_128 j_6_384_128
theorem j_6_512_256 : span (Z 6) 256 512 = true := @span_join (Z 6) 128 512 128 j_6_512_128 j_6_640_128
theorem j_6_768_256 : span (Z 6) 256 768 = true := @span_join (Z 6) 128 768 128 j_6_768_128 j_6_896_128
theorem j_6_1024_256 : span (Z 6) 256 1024 = true := @span_join (Z 6) 128 1024 128 j_6_1024_128 j_6_1152_128
theorem j_6_1280_256 : span (Z 6) 256 1280 = true := @span_join (Z 6) 128 1280 128 j_6_1280_128 j_6_1408_128
theorem j_6_1536_256 : span (Z 6) 256 1536 = true := @span_join (Z 6) 128 1536 128 j_6_1536_128 j_6_1664_128
theorem j_6_0_512 : span (Z 6) 512 0 = true := @span_join (Z 6) 256 0 256 j_6_0_256 j_6_256_256
theorem j_6_512_512 : span (Z 6) 512 512 = true := @span_join (Z 6) 256 512 256 j_6_512_256 j_6_768_256
theorem j_6_1024_512 : span (Z 6) 512 1024 = true := @span_join (Z 6) 256 1024 256 j_6_1024_256 j_6_1280_256
theorem j_6_1536_382 : span (Z 6) 382 1536 = true := @span_join (Z 6) 256 1536 126 j_6_1536_256 j_6_1792_126
theorem j_6_0_1024 : span (Z 6) 1024 0 = true := @span_join (Z 6) 512 0 512 j_6_0_512 j_6_512_512
theorem j_6_1024_894 : span (Z 6) 894 1024 = true := @span_join (Z 6) 512 1024 382 j_6_1024_512 j_6_1536_382
theorem j_6_0_1918 : span (Z 6) 1918 0 = true := @span_join (Z 6) 1024 0 894 j_6_0_1024 j_6_1024_894
theorem z_6 : span (Z 6) 1918 0 = true := j_6_0_1918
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
theorem h_7_880_16 : span (Z 7) 16 880 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_896_16 : span (Z 7) 16 896 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_912_16 : span (Z 7) 16 912 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_928_16 : span (Z 7) 16 928 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_944_16 : span (Z 7) 16 944 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_960_16 : span (Z 7) 16 960 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_976_16 : span (Z 7) 16 976 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_992_16 : span (Z 7) 16 992 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1008_16 : span (Z 7) 16 1008 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1024_16 : span (Z 7) 16 1024 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1040_16 : span (Z 7) 16 1040 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1056_16 : span (Z 7) 16 1056 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1072_14 : span (Z 7) 14 1072 = true := by decide +kernel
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
theorem j_7_864_32 : span (Z 7) 32 864 = true := @span_join (Z 7) 16 864 16 h_7_864_16 h_7_880_16
theorem j_7_896_32 : span (Z 7) 32 896 = true := @span_join (Z 7) 16 896 16 h_7_896_16 h_7_912_16
theorem j_7_928_32 : span (Z 7) 32 928 = true := @span_join (Z 7) 16 928 16 h_7_928_16 h_7_944_16
theorem j_7_960_32 : span (Z 7) 32 960 = true := @span_join (Z 7) 16 960 16 h_7_960_16 h_7_976_16
theorem j_7_992_32 : span (Z 7) 32 992 = true := @span_join (Z 7) 16 992 16 h_7_992_16 h_7_1008_16
theorem j_7_1024_32 : span (Z 7) 32 1024 = true := @span_join (Z 7) 16 1024 16 h_7_1024_16 h_7_1040_16
theorem j_7_1056_30 : span (Z 7) 30 1056 = true := @span_join (Z 7) 16 1056 14 h_7_1056_16 h_7_1072_14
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
theorem j_7_832_64 : span (Z 7) 64 832 = true := @span_join (Z 7) 32 832 32 j_7_832_32 j_7_864_32
theorem j_7_896_64 : span (Z 7) 64 896 = true := @span_join (Z 7) 32 896 32 j_7_896_32 j_7_928_32
theorem j_7_960_64 : span (Z 7) 64 960 = true := @span_join (Z 7) 32 960 32 j_7_960_32 j_7_992_32
theorem j_7_1024_62 : span (Z 7) 62 1024 = true := @span_join (Z 7) 32 1024 30 j_7_1024_32 j_7_1056_30
theorem j_7_0_128 : span (Z 7) 128 0 = true := @span_join (Z 7) 64 0 64 j_7_0_64 j_7_64_64
theorem j_7_128_128 : span (Z 7) 128 128 = true := @span_join (Z 7) 64 128 64 j_7_128_64 j_7_192_64
theorem j_7_256_128 : span (Z 7) 128 256 = true := @span_join (Z 7) 64 256 64 j_7_256_64 j_7_320_64
theorem j_7_384_128 : span (Z 7) 128 384 = true := @span_join (Z 7) 64 384 64 j_7_384_64 j_7_448_64
theorem j_7_512_128 : span (Z 7) 128 512 = true := @span_join (Z 7) 64 512 64 j_7_512_64 j_7_576_64
theorem j_7_640_128 : span (Z 7) 128 640 = true := @span_join (Z 7) 64 640 64 j_7_640_64 j_7_704_64
theorem j_7_768_128 : span (Z 7) 128 768 = true := @span_join (Z 7) 64 768 64 j_7_768_64 j_7_832_64
theorem j_7_896_128 : span (Z 7) 128 896 = true := @span_join (Z 7) 64 896 64 j_7_896_64 j_7_960_64
theorem j_7_0_256 : span (Z 7) 256 0 = true := @span_join (Z 7) 128 0 128 j_7_0_128 j_7_128_128
theorem j_7_256_256 : span (Z 7) 256 256 = true := @span_join (Z 7) 128 256 128 j_7_256_128 j_7_384_128
theorem j_7_512_256 : span (Z 7) 256 512 = true := @span_join (Z 7) 128 512 128 j_7_512_128 j_7_640_128
theorem j_7_768_256 : span (Z 7) 256 768 = true := @span_join (Z 7) 128 768 128 j_7_768_128 j_7_896_128
theorem j_7_0_512 : span (Z 7) 512 0 = true := @span_join (Z 7) 256 0 256 j_7_0_256 j_7_256_256
theorem j_7_512_512 : span (Z 7) 512 512 = true := @span_join (Z 7) 256 512 256 j_7_512_256 j_7_768_256
theorem j_7_0_1024 : span (Z 7) 1024 0 = true := @span_join (Z 7) 512 0 512 j_7_0_512 j_7_512_512
theorem j_7_0_1086 : span (Z 7) 1086 0 = true := @span_join (Z 7) 1024 0 62 j_7_0_1024 j_7_1024_62
theorem z_7 : span (Z 7) 1086 0 = true := j_7_0_1086
set_option maxRecDepth 1000000 in
theorem h_8_0_16 : span (Z 8) 16 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_16_16 : span (Z 8) 16 16 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_32_16 : span (Z 8) 16 32 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_48_6 : span (Z 8) 6 48 = true := by decide +kernel
theorem j_8_0_32 : span (Z 8) 32 0 = true := @span_join (Z 8) 16 0 16 h_8_0_16 h_8_16_16
theorem j_8_32_22 : span (Z 8) 22 32 = true := @span_join (Z 8) 16 32 6 h_8_32_16 h_8_48_6
theorem j_8_0_54 : span (Z 8) 54 0 = true := @span_join (Z 8) 32 0 22 j_8_0_32 j_8_32_22
theorem z_8 : span (Z 8) 54 0 = true := j_8_0_54
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower6 : ∀ t : ℕ, HasCircuitSize 6 f6 t → 10 ≤ t := by
  refine prove_base 6 128 9 f6 rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (3 : ℕ).testBit i.val, by decide +kernel⟩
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
  essential_drop ⟨3, by decide⟩ true fT f6
    (by decide +kernel)
    (rowVec 7 33) (rowVec 7 41) (by decide) (by decide +kernel)
    (rowVec 6 0) (rowVec 6 3) (by decide +kernel)
    10 lower6

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [16]⟩], 17⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_95860__k11

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_95860__k11 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1417521366998736939828642353249597239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1417521366998736939828642353249597239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95860__k11.upper, PEqualNP.Outside.V_meta_95860__k11.lower⟩
