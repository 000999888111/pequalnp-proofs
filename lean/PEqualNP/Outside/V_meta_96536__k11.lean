import PEqualNP.Defs
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.V_meta_96536__k11
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x1113555713575757) 64) 0x111f555f135f575f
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
def f6 : BFn 6 := fun x => (1230348387872609119 : ℕ).testBit (tableIndex x)
set_option maxRecDepth 1000000 in
def rowsT : List ℕ := [5, 7, 13, 21, 25, 29, 35, 37, 39, 45, 53, 57, 61, 10, 11, 14, 22, 26, 30, 35, 42, 43, 46, 50, 51, 54, 58, 62, 5, 7, 13, 21, 22, 23, 37, 45, 53, 10, 11, 14, 25, 26, 27, 42, 46, 57, 22, 25, 50, 54, 57, 35, 50, 51, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 4, 6, 12, 20, 24, 28, 34, 36, 38, 44, 52, 56, 60, 8, 9, 12, 20, 24, 28, 33, 40, 41, 44, 48, 49, 52, 56, 60, 1, 3, 9, 17, 18, 19, 33, 41, 49, 2, 3, 6, 17, 18, 19, 34, 38, 49, 6, 9, 34, 38, 41, 3, 18, 19, 0, 2, 3, 6, 8, 9, 12, 16, 17, 18, 19, 20, 24, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 52, 56, 60, 0, 1, 2, 4, 8, 9, 12, 16, 17, 18, 19, 20, 24, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 52, 56, 60, 0, 1, 3, 4, 6, 9, 12, 16, 17, 18, 19, 20, 24, 28, 32, 33, 34, 36, 38, 40]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x85261210a442421, 0x492ca55ef1284000, 0xfffffffffff, 0xffeca55ef1285fff], fw [0x5061400a0c080141, 0x83bb5ee320000142, 0xfffffffffffe0000, 0x3b5ee32fffe142], fw [0x62858a4c5091498a, 0x120250800a4597af, 0xfffffffffff, 0xffc2509ffa4597af], fw [0x83060c7060e18e0c, 0x1c0480084c76fa34, 0xfffff00000000000, 0x4bfe84c76fa34], fw [0x3f80f807f01f00f, 0xe03027138f871c38, 0x0, 0x37e7138f871c38], fw [0xfc000fff8001fff0, 0x7381c0ff81fc0, 0x0, 0x3f381c0ff81fc0]]
def NN : ℕ → ℕ
  | 4 => 3
  | 5 => 123
  | 6 => 1060
  | 7 => 936
  | 8 => 52
  | 9 => 1
  | _ => 0
set_option maxRecDepth 1000000 in
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffe8239307, 0xdb19262c220c28a9]]
set_option maxRecDepth 1000000 in
def HTl5 : List ℕ := [fw [0x80620dc67dd6f052, 0x7d2806437cc2b238, 0x7cb78e3b7bfccf57, 0x7ae5990f77d6402d, 0x7750a9a87628135f, 0x75eaf44975db4474, 0x75d47c31747d73e9, 0x72a27e8270806c4e, 0x6b7432216a42629f, 0x662614ec6485afcf, 0x64016c5b61dbdef4, 0x5e08d1aa5cb556a1, 0x5293e1024a5d97c5, 0x49db380d4888227c, 0x47ad98a945832b27, 0x4527f1c6447fa696, 0x447f2aa94340bdf3, 0x3fbbbc933e9add6c, 0x35616e0f31ed9ed1, 0x2fd244402f5b544b, 0x2e8139d02dd1af4b, 0x2c5c913f2c029363, 0x2bbb69a92b78dc2e, 0x28842469229a7bc2, 0x1aebad7a16c2744a, 0x143e504f14183abd, 0x10e347601009176a, 0xf2763340f20b75e, 0xddaf79f0bb64f0e, 0xb988a6b074e1801, 0x1f0ce9901ef96e8, 0x193767b00a5a020], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffd4dbb05, 0xfced9bcffa0333c3, 0xf7ee3b55f509f185, 0xf4b45db2f4168e88, 0xf2df7571f03d052a, 0xee6ac7b7ed19681d, 0xe87bade0e82182d1, 0xe7b79756e410cce1, 0xe26ac3f0e18bb9e6, 0xe15ad1b3e13455d8, 0xe06fc837df726c69, 0xddad38c1dc723e07, 0xd9aa7925d93b13d3, 0xd8643c49d806c42b, 0xd74acb16d7166b42, 0xd6cca1a4d5732390, 0xd4ed8d0bd2f2e554, 0xd0464cbdcf56a3e3, 0xcd78fadcccb61912, 0xbf36b095b9e6c3ce, 0xb7bdfa18b6bbff33, 0xb653eef7b0713849, 0xafc0aa09a7d4d01b, 0xa3ce756fa0bc08c1, 0x9f35f8bb9dce4874, 0x92f2384392bb2237, 0x92b5beb18fc773a8, 0x8a38bc1e8882f577, 0x882f680f87547605, 0x851719b683983a50]]
set_option maxRecDepth 1000000 in
def HTl6 : List ℕ := [fw [0x1166dc4911284f1b, 0x112226da1118629a, 0x10ba1387103a17fa, 0x1009176a0fe01e3b, 0xf487de30f2c2a8b, 0xe288a320e142ca9, 0xd7696300d000c3c, 0xc9a9c500be3eb9f, 0xbe1574d0b965859, 0xb94f4ef0b6d674d, 0xb1567340ae3a1d9, 0xa9714af0a894e40, 0xa894b720a748724, 0xa470e840a0b7f42, 0xa09090b09bb9d22, 0x9b7867f09941ffb, 0x97a05ad08ec8b0d, 0x8b4b5b7086b93be, 0x8675c82084620ff, 0x734b57006e56bfe, 0x6b6ae7d06b33f80, 0x67d1ee70643383e, 0x61b5bbb056b65c3, 0x55d3069053c97e7, 0x537855c052f1515, 0x4f8f47404e13934, 0x4b90fd503f2e45b, 0x387bb20033c89a3, 0x2d5412302ad314d, 0x247b1c101dcb32b, 0x1b7962101839b37, 0x103aea60082c3cb], fw [0x2004b6ee1ff3edce, 0x1fb249a91f528455, 0x1f2aaade1f198fe8, 0x1ed165ee1e81bab1, 0x1e51170b1e46e846, 0x1e2918751de970a9, 0x1ddec0a21d919795, 0x1d74dfd31d49f45a, 0x1d01fb711cff62c5, 0x1cfea6451cdb7798, 0x1c8c32251c7a6581, 0x1c79a84a1c6aea50, 0x1bb719481badfe8c, 0x1b213fd41afd132c, 0x1a4ac2871a260faf, 0x1a0cf3e519d540be, 0x19bd09511973cc5e, 0x1939c3d91924ba76, 0x18b98778187f9c1c, 0x1771041016d2d403, 0x1672688a16645484, 0x164cf5cb1602276f, 0x15cc2ee615c737f4, 0x15b6f675153a5a41, 0x150709d114a012ea, 0x1491a0e413fab52f, 0x13ad06ec1395cbf1, 0x1363522b13436cb3, 0x13223130130ae3c0, 0x12cdb895128a34de, 0x12752560123b4d74, 0x1217b35011ba3f36], fw [0x2fd529412eec9d2e, 0x2e6816562e1b6c61, 0x2dd4c55a2dc46585, 0x2d6d4e252cd9c90d, 0x2cc9294b2c642398, 0x2c38fe7d2b2f8da3, 0x2afedbf62afca686, 0x2ad6b2972ad1df5d, 0x2aaf4b3c2aadab4e, 0x29b8d15029a55de2, 0x2992cd3e2949f821, 0x28efaa2128b359a4, 0x2864ca1f2855f00a, 0x283f576027eb5060, 0x27bc04de27af8f8e, 0x27a6fb7b279a15bf, 0x275578ef26de7163, 0x26cfe52226c06e77, 0x268e422b2602d2e5, 0x25d015c925ca6f7e, 0x25a442912597fb17, 0x2535ce48251492c5, 0x24bd2271248a4e06, 0x2428b1ea23f22138, 0x23c285ce23b94e2b, 0x22e7fbfb22570245, 0x2253ad342247d165, 0x221d86be21f7ec89, 0x21e5933021b367d1, 0x215f7de22125ad90, 0x20bd8e7920b464ca, 0x2078f03120344187], fw [0x4392a71243805f30, 0x436a1f7c436861ee, 0x42c045ab428bd561, 0x41c6a45a41b89d62, 0x41af07b44160783e, 0x415b52954143b95d, 0x4089d0373fe223c9, 0x3fb54afb3f31fdd8, 0x3ef3377b3e576a46, 0x3de46d713da63c78, 0x3d9c57993d9362c3, 0x3d651f523d0be11a, 0x3cd3f0313bef8f2a, 0x3be9d1a83b9ce0f4, 0x3b61a66a3ac7ea0c, 0x3abb3f823a3217b5, 0x39b36eb33999a535, 0x39811cfb395fc9a9, 0x3958f39c38983bf5, 0x385a7e7138279ee7, 0x377f05a2373c0ff4, 0x36e75489366bc59b, 0x365d38a635b8d517, 0x34db7add336a2156, 0x3313cd5732f5bdfc, 0x32d5d8d132b27957, 0x325fa02b31f598df, 0x31bea4cb316319c9, 0x315612303133be61, 0x313309f63127ac03, 0x30dadd1830750f1d, 0x3026abcd2fd77ba7], fw [0x50ccedfe50afd9cb, 0x50aae44150857182, 0x4fc1bfa54f8f2c22, 0x4f7cefd64f70c1ba, 0x4f6655174f2d71eb, 0x4f1a3f2c4ee65dbf, 0x4ecf54ca4ebc35d3, 0x4eb038124e7b078b, 0x4e1743a64e092fa0, 0x4df1d0e74de06793, 0x4ddbeb074dd95bde, 0x4d7be86a4d6f6b7c, 0x4cc0e33e4cada725, 0x4cabe4ed4c8a8f9e, 0x4c77a29a4c41c5e3, 0x4c3f03294c2075a7, 0x4be812404ba2e8b7, 0x4b7752974b6257f5, 0x4ae847cf4ac70c4c, 0x4a6c12ad49e02890, 0x49d1efc0495533f6, 0x4951c80248e0c616, 0x4888227c4877e18d, 0x486360a54862470f, 0x484d3dac4835afb8, 0x47f2b21347a27a47, 0x479664bf473f6912, 0x46efee5946d105a7, 0x4669cd5e45740754, 0x4568490b4544e00a, 0x452d088444eb6e80, 0x446f3f7c442c349b], fw [0x608d6d97605bb76c, 0x605b8d2c600dd158, 0x5fc1b69e5f4f2f03, 0x5efdac775ec4238e, 0x5e83ae705e7d748e, 0x5e4baa725deef684, 0x5dcb71245d71fbbc, 0x5d4ef68a5d323fbc, 0x5d2cbb955c95d15b, 0x5c7b11335bfad4c8, 0x5ba6de615b939bfb, 0x5b2e25f25aed9212, 0x5aa2b6ac5a6a5345, 0x5a676fbc5a5ee43b, 0x5a527c425a275f2c, 0x59ff35cd59b0e5db, 0x598d73b95987c06f, 0x5978bfe659768ce8, 0x58cde11858c895b1, 0x58b3eb825885a437, 0x5866e14858626995, 0x5850f4c657a9920a, 0x575724c557467307, 0x572fe86455ca2d86, 0x559b09ee550a3ff0, 0x54a3339554a11d7a, 0x53e208475376cf9b, 0x5361cc32535bf464, 0x5352d9a85310a37f, 0x52adf47c527eb999, 0x5212c14951ef9da3, 0x51df33e95115a7c6], fw [0x70925b6b70621c2f, 0x6ff4ba536fdc2faa, 0x6f1373e26f013f4b, 0x6eb83a706e383664, 0x6e2c9b956e0213c2, 0x6dc9b1bc6da68550, 0x6d635f946d5fb215, 0x6d2894eb6cfefbbf, 0x6caf74f76bf559a1, 0x6bc244c76b89d833, 0x6b893e996b85ebcd, 0x6b7598916b01d6fa, 0x6ac042ad6a7f15c4, 0x6a56b057698ffea4, 0x69637fe769619882, 0x6944e1ca6908b942, 0x68e1254068dbf1e9, 0x68cb8d93686df039, 0x6842adfc67f80c8d, 0x677b09206723d852, 0x66457128662614ec, 0x65b229696593077b, 0x658df2a96576cd27, 0x65287de66522287e, 0x651581ad644b14b3, 0x64299ba164016c5b, 0x638c80f5632dd8ee, 0x63063b7b62e1e544, 0x62d468bf6264494c, 0x62542658620d31ec, 0x61799c856137a85a, 0x6105e25960b70a3a], fw [0x804b149c8007222b, 0x7ff218c87feca2be, 0x7fab167b7e890ce6, 0x7e2d938f7dac1396, 0x7d53ed2d7d280643, 0x7cbeb9117cbe46d2, 0x7c37f0ee7bd480f4, 0x7bd468237ba7e2d0, 0x7ba139ae7b812f43, 0x7b48f8dd7b109576, 0x7ae5990f7ab5ddae, 0x7a30b07d7a082cd2, 0x79dfb62f79a4819e, 0x796f369e796ed7e2, 0x7962d8c27908abc6, 0x78f27ae778722f50, 0x786710b9783d4903, 0x782eab53782e7b4c, 0x77fcd6ab77a5dad7, 0x774acce4773b2985, 0x76fa2560765d7120, 0x7621551075df6267, 0x75c23034759ce3a2, 0x7503b6b174cddad4, 0x7448a9cf743598d5, 0x7419008173b9e378, 0x739f9c8d7397c2b2, 0x7311752272c4cb8b, 0x72a02a9a72631eb8, 0x71fe8e91718b0c7f, 0x715346137141e576, 0x7104a4c570c3a4e2], fw [0x9072bc3490281ba1, 0x8ff4173b8ff210f8, 0x8ff0ee408fa74850, 0x8f8f6e048f60583e, 0x8f417a558efec802, 0x8e6197528e363ebb, 0x8e2d57808dd6cb7b, 0x8d91906c8d8d39cc, 0x8d7a221a8d742e8e, 0x8d5fc16e8d3b5a72, 0x8d2d77da8c87e030, 0x8c75ff218befe867, 0x8bcfcc2b8b07d6c0, 0x8afb0d5b8a72df8b, 0x8a38bc1e89876771, 0x89603737895bfb5e, 0x8913228e8871c91a, 0x882cdc3487e0cf25, 0x87cc8cfe87540550, 0x867f17b0865a2572, 0x86586b9a861fe2a7, 0x85d6900285ba771d, 0x85abc338852cb237, 0x851446988461a36c, 0x843d4e028432c326, 0x84209afc83501bd9, 0x8347c3d38329ac6a, 0x830f336d830a8b7d, 0x82e40b3082b3741d, 0x82a6612b82614035, 0x80f554fb80b8fce7, 0x80b39b028060abb0], fw [0xa062288ea0502944, 0x9fc135919f8a865f, 0x9f5580c59e8fd212, 0x9e10189c9dce4874, 0x9cc2e84a9cba5cc9, 0x9c9148559c5ef708, 0x9c5e72939c04a908, 0x9bdfd2f69b682a1a, 0x9b4a06069b38e44d, 0x9b1062789ab299d6, 0x9aae6f039a66291a, 0x9a2e11a299b56574, 0x995f70ef99448a28, 0x9936282e99255d75, 0x991566bf98f671e4, 0x98f04b4098e563c1, 0x98acd165989cb210, 0x984ed92798006848, 0x97fc05a7970cbf9a, 0x9702cb6e96f40a1f, 0x96a37d2896a28793, 0x96203bc2961021c0, 0x94fced12945fdae3, 0x943aac77942b1e12, 0x9403112193f2c257, 0x936022a493065ccf, 0x92cd17b9921cfef3, 0x91ff7fdb91dfe789, 0x91cc3a4891c637c8, 0x91a410e991a24409, 0x9197f0bf916615f2, 0x9135b522911d9b02], fw [0xb113b2feb0c33d91, 0xb0ad86e2b0a86139, 0xb0098a29b0034225, 0xafa50a33af7f4f3f, 0xaf751b29af453fdf, 0xaf260cf0af040862, 0xaed399b1ae8d5f4a, 0xae0bc280adff3170, 0xad322b14ad1844ca, 0xacbe3c1faca8563f, 0xac84b78eac760e5c, 0xac3d8569abed84eb, 0xabd4312babbc6702, 0xab775dd2ab5ebe94, 0xab3c9dceaafdb3de, 0xaaa9d8c8aa940489, 0xaa6213fbaa39c1af, 0xa9e84a7aa9d58918, 0xa9937784a8b91f5e, 0xa8a859fba7da039d, 0xa7c7b863a72559e1, 0xa6237f21a5c192cc, 0xa56388a9a507e59d, 0xa48a2076a47c1371, 0xa46b1117a41cfc3f, 0xa3f65e0aa3efdbff, 0xa3bdd517a38a0e04, 0xa2f67a03a2b72ffa, 0xa234d3d0a1db4072, 0xa14f58bea0f5bc66, 0xa0ee0068a0bdd598, 0xa0b30989a080cd05], fw [0xbe5ef6c7be4ae34a, 0xbe2b3281be274b38, 0xbe0b49c7bdfd46b6, 0xbddc0b33bd22bce3, 0xbd018160bcf52777, 0xbc3f6cb1bc2ba376, 0xbbd79e42bb532d68, 0xbb2dbaa9bb07d405, 0xbaf84f61babfc66e, 0xbabafb4ebaaf6699, 0xba6bb830ba584f39, 0xb9fce978b9602823, 0xb92368b9b8eee335, 0xb85dd803b8243191, 0xb802f60eb79a4c50, 0xb78a28cab783b8b4, 0xb7437e5db73efd7d, 0xb73cbc59b62fb7b3, 0xb623e50eb5b66a1e, 0xb5a4cb4cb58dd41e, 0xb55d406eb4757725, 0xb453e17db421ddb8, 0xb41001a6b3c7387d, 0xb3afd49cb3a75399, 0xb390250ab38b6bb3, 0xb37d6430b379433f, 0xb36e2129b341277d, 0xb3260a5fb31977a2, 0xb2edd3f9b2b57092, 0xb26d3112b24bf75d, 0xb20f0314b20704f6, 0xb200facab1906ffa], fw [0xcba8fc11cb9ddab1, 0xcb77687ccb0ef266, 0xcaeb47e7cae78170, 0xcabe90f1ca914cde, 0xca88b3d9ca6c23ac, 0xca17510cca0d7ec1, 0xca088fe2c9e4071e, 0xc9bc1958c98cade5, 0xc8da903ec8aad5ec, 0xc8a7d7cfc8467b38, 0xc83b9c1cc670f34b, 0xc667d88fc609cada, 0xc605f9b9c5d072f2, 0xc5b4adaec53a281f, 0xc52fbd6fc52255a2, 0xc50ca045c5098f1f, 0xc5049c8ac388ca28, 0xc301b7d6c2f1faa8, 0xc2d62282c27c99ca, 0xc259799dc2224bca, 0xc2090387c1ffa535, 0xc1f59aefc1a6ba8c, 0xc1a0d3f7c18dce6f, 0xc15ab4a5c155f835, 0xc12c428dc1280074, 0xc1086abfc106cfce, 0xc06a65edc051b8ba, 0xc03b781ac01b7ab5, 0xbfd2bbffbfc0e3d4, 0xbf8b5257bf5cad38, 0xbf244d88bf02b772, 0xbeca7edfbe7b21a5], fw [0xdb671949db66089f, 0xdb1d20c2daf17e78, 0xdaf067a2dae07e0a, 0xdacb68a7da9319e7, 0xda8be88dda8abb7f, 0xda7977dfd9fedf9e, 0xd98373fad90af4de, 0xd8d1cd88d8a806e6, 0xd88fbfc6d881486e, 0xd838a601d829f1cb, 0xd7fc2c6fd7c49e6f, 0xd74b7ef0d6e2ac00, 0xd6b44ef0d5e967a6, 0xd5d423e9d5732390, 0xd44ca741d39334ee, 0xd33df9b0d3289ea7, 0xd308cca5d2f2398e, 0xd2534a1fd1f37492, 0xd1e1e861d1d66f94, 0xd18b9fd7d162be67, 0xd15a4090d1586514, 0xd14e7dacd0fedacf, 0xd0e64b19d0a48ccf, 0xd0932b63d04454d7, 0xcfa4ea8acf8646d2, 0xcf3b4e8bcf28dd49, 0xcf100c4ececcd688, 0xcebca000ce1cd9d4, 0xce1c1208ce019222, 0xcdb85548cd9214c7, 0xcd804cdacd77321e, 0xcc087a7acbe2dfff], fw [0xeaea9ab3ead9f798, 0xea90de2de996f568, 0xe980d26fe9727007, 0xe9155aece8797622, 0xe86818ade85c8361, 0xe8266c38e80cd08c, 0xe80a161ce749e54f, 0xe7247290e6dcdf90, 0xe6d52096e6ac3bea, 0xe67874cde64aec08, 0xe63cf52ee5dcf636, 0xe41ae978e419a3ac, 0xe40ee5bbe405caff, 0xe3f9adf5e3f73b4d, 0xe38f0dbae389fba1, 0xe37c64b3e2d8b6df, 0xe2c5ca9de2a28efa, 0xe28102a9e272b89c, 0xe1e8e6f8e19f6196, 0xe14e87e3e11712a9, 0xe0dd68aee0d51bf0, 0xe0a5309be05cbc2b, 0xe0019684dfc7bb66, 0xdfaebb4cdf79931d, 0xdf4bfa37df0aa755, 0xdeca34fddea4c23e, 0xde8a9778de37a28d, 0xdd71beffdd5ed644, 0xdcf6b7b8dcacc0b9, 0xdc86ed7bdc787ece, 0xdc77f31bdc2a43ee, 0xdb9b3926db74c9b7], fw [0xf8d033fcf8ad45db, 0xf8aafde4f829457f, 0xf7c055d1f7bf45a4, 0xf7b56738f7a5885f, 0xf7793c9df6c93143, 0xf6c7bbc9f69ca409, 0xf65cc2baf623fd81, 0xf5cc2654f58a8f57, 0xf56ec648f4ff8f8e, 0xf4ac146cf480b224, 0xf460c79bf45fcff3, 0xf45eeebef31c2112, 0xf30717aff2cf9280, 0xf29d2a7df28e2aba, 0xf27beefaf21ef6cb, 0xf20082c1f1ea99b1, 0xf1d2c807f1a51d00, 0xf1950b3ef168bb22, 0xf14acf00f11ec583, 0xf0eb042df0dc33b3, 0xf098a580f07a603e, 0xf06106aef001764e, 0xefff2e2bef3f276c, 0xef1b365aef0f3fa7, 0xeebfd4a7eea77115, 0xee7f6485ee443d3a, 0xee1eb00cee19968a, 0xed4b6467ed45af64, 0xed0bbc64ec8e960d, 0xec857b51ec1daaad, 0xeba07aa0eb5068ae, 0xeb223f4ceaf17759], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffe2addbffb28cb7, 0xff9f64c8ff5e74b8, 0xff4e1fccff2d318c, 0xff0c0773fedc7ca8, 0xfeb50519fe6b6836, 0xfddcd0bdfdaea5f6, 0xfcc730befc070a68, 0xfb86c801fb77629c, 0xfb733404fb632df2, 0xfb30fdb0fb10d712, 0xfb07bc56fb063b78, 0xfae18be5fabb5532, 0xfaa5e2f7fa963768, 0xfa6a4a03fa16713e, 0xf9c91937f9c00f40, 0xf9ba415df9b1370f, 0xf9a48051f99a760b, 0xf95cc9b9f8e947ab]]
set_option maxRecDepth 1000000 in
def HTl7 : List ℕ := [fw [0x11d0b1d811946b56, 0x117c03e811284f1b, 0x11198f9711123601, 0x10dd4e5910ceec16, 0x10c9c62a10bf2a45, 0x109aa2920fdb4d59, 0xfa2cc390f479d3e, 0xefae9df0e7153bb, 0xe656f7f0e4e30a9, 0xe4cb6050e1339eb, 0xdb75c1f0d8e2aad, 0xcf393930cd88a0e, 0xc18a1670b7d7d4d, 0xb3ddc570ad6d788, 0xab7080e0aad3bce, 0xa9714af0a3edb7e, 0x8f24cd508876fbf, 0x82f89ef08246ba3, 0x7d0694f07773b3e, 0x6e7aae406e66518, 0x6c6781c06a07372, 0x676eb3b064d3d91, 0x6413d6606184ea4, 0x60c42af056dccc6, 0x56c7e81055d3069, 0x5396e9b04c8e680, 0x473e34103aa37bd, 0x387bb2002f853e9, 0x2e952cd02ad314d, 0x1f2701901a325d6, 0x110dc430082c3cb, 0x74286c0042a19c], fw [0x229549b42266d8f0, 0x223fcdae221ae138, 0x21d8c8df213038c9, 0x2125ad9021243749, 0x20d3e2d31f1d8239, 0x1eff9bbd1ec2e7a2, 0x1e51170b1dc0e6a2, 0x1d71701f1d5e0ae5, 0x1d3e29d71d16657e, 0x1d0eabc21cb19409, 0x1c8702c91c6dd66e, 0x1c4b08c81c11a92f, 0x1c10386a1c0591bb, 0x1b75d4981b5038db, 0x1b2334a71b213fd4, 0x1b02ad2d1b01b016, 0x1a8c07101a6c612a, 0x1a62ae9d1a4ac287, 0x19fe3ab01999dc7c, 0x1944adfb193eda97, 0x18e374d6185750c3, 0x17ba8398169dd1e7, 0x1672688a166ae0a5, 0x162fc80315ed2ab6, 0x158a0c351569ebe9, 0x1543667d15344a8a, 0x152f2c3314c37e6b, 0x140c4a3013ee261c, 0x13bd8ca913951d18, 0x135687da13436cb3, 0x130ae3c0130a4930, 0x12a4cd5b120e8e0a], fw [0x32153f4a31657957, 0x31561230310490d8, 0x30fcc07330dadd18, 0x30d56d4030750f1d, 0x305c7e4030217085, 0x2fdd96e72f51321a, 0x2ef83f5b2eb97c1c, 0x2dd136fa2d9fc33e, 0x2d0407da2cfe2735, 0x2c8aa5232c6ae053, 0x2c0f462b2be3b72c, 0x2b8b6f882b70363d, 0x2b5990a82b5280ac, 0x2b4e04492b2c1d1d, 0x2af017732ae68942, 0x2ae4e9aa2ab3232a, 0x2a6899bd2a16e774, 0x29ee31ef29cc94de, 0x29a55de2298bfa2c, 0x2949f82128f20300, 0x28efaa2128c94a60, 0x28b17059282a94d1, 0x27dccdee27c11b9c, 0x2784275327227592, 0x26b1b5e925bdda29, 0x25a2028a2573e905, 0x255b629125396b29, 0x248457882463188b, 0x245079ee240a83d7, 0x2402deaa23eb3001, 0x23c285ce230bbf36, 0x22feb28722af6f47], fw [0x4311378242ec565d, 0x42e60fdf427f0b10, 0x422e0e7442216f7c, 0x41ddaae74160783e, 0x40dfbc3240abddb1, 0x40606c2640333c24, 0x402c4adb3f9f373a, 0x3f7609c33edebf45, 0x3e75e3663e0f6e79, 0x3db0c05b3c9d8e2d, 0x3c70f4da3c5ebff4, 0x3c23cef53c1c16c9, 0x3c11bfee3ba6a8a6, 0x3b8648df3b5c81bd, 0x3b02c51d3aed2158, 0x3a81c4843a7b7eaa, 0x3a0db08d39ba338d, 0x3981fed8396d042b, 0x3968ca4738abac3a, 0x38833b1c3858e655, 0x382f726d38279ee7, 0x37c86d9e37aac47e, 0x375d9b713716a1a9, 0x3714cd1f36102e1a, 0x35bf292f35952d52, 0x35941e0135932f0b, 0x3569c09c35007696, 0x349971c7348ef67d, 0x346bdbaf34401b2e, 0x3425953b33abcd6f, 0x331c254f32d5d8d1, 0x32d31c4d325d64ac], fw [0x53750825535bf464, 0x5352d9a8531a842b, 0x51ef9da351a315cc, 0x519f682d5175ed9e, 0x50fd059350dcc617, 0x50b75358504530ee, 0x4ffd554c4fa99cee, 0x4f6eb3a14f586f06, 0x4f19e5354ef446ca, 0x4ef25afb4e973a0a, 0x4e46f1c74e46056f, 0x4e1743a64df1d0e7, 0x4dda8dec4dc1d90b, 0x4dadca404daa6343, 0x4d8c8ebd4d3c8be6, 0x4d38f1e34cdfd133, 0x4cabe4ed4c8592b7, 0x4c29732f4bf3582d, 0x4b9659a44b273722, 0x4ae847cf4ac70c4c, 0x4a2fbfed49e02890, 0x49707327494b6054, 0x4904150e48b2ec76, 0x4873c73248675dcd, 0x482ed4da47e60aa6, 0x479586a44729ec9c, 0x4700c41646da00d8, 0x46a5cce946a0109d, 0x45e020b5451d3e7f, 0x44e49ab3449de339, 0x43f18c5d438f67fd, 0x4369f53e43191037], fw [0x64b497c363b779b3, 0x63740c1a62d69fb4, 0x62d468bf62d450a5, 0x6254265862252069, 0x61b0261c6137a85a, 0x612864e260671589, 0x5fbbb0825f9fa19a, 0x5f8501765f7acdab, 0x5ec94efc5e88f5a5, 0x5e6de93b5e3be704, 0x5e2bddf35e139b3b, 0x5dca3d4b5d4ed31e, 0x5cddf5a25c7ca3d4, 0x5c693bcb5c2c8b10, 0x5bf5550a5b936389, 0x5b3115d55b14809a, 0x5ab3f2be5a0f0c78, 0x59f638b659d80ea2, 0x59c14e7a595737c6, 0x5900dc4158fe01b4, 0x58e676e858e3c1c3, 0x58cde11858626995, 0x5853b791581db333, 0x57fde9a857a9920a, 0x575724c5573b1fd2, 0x57352d7b571ff148, 0x56ba9e5c5667c2be, 0x56499eaa55d1e06a, 0x5565c1be55164b3b, 0x54eeb75c54e65d5f, 0x54ce640454a519ad, 0x53efe3e4539f7f84], fw [0x785312ae77db6fac, 0x76a28d6c76846958, 0x76763b9875a08c6c, 0x74df82b074cc2ea2, 0x74b995ee7445c1b5, 0x742aae92741b82b2, 0x73f574f173c0f1e5, 0x736d633c7210faef, 0x7209316f71dde07a, 0x718d37337154c967, 0x7104a4c570ec86db, 0x6fa09ee06f9ea512, 0x6f9631626f7a688c, 0x6f670dca6eb9a83b, 0x6e8808eb6e6f3771, 0x6e21e29f6e0213c2, 0x6db509366d4b9001, 0x6d4695636d380a27, 0x6d24d23a6d0e9bb8, 0x6cf929096b05d48c, 0x6ac042ad69f5d663, 0x69e1232169914a9d, 0x698f244369637fe7, 0x68f5ea1f68f1f7d3, 0x68ae91e068ac3684, 0x672e465b66f42b5c, 0x667a034a6660286c, 0x665e57386649ed9d, 0x6643a67665c812e4, 0x65b4161c65823085, 0x6543567364eff8b8, 0x64ea3c8464daf757], fw [0x8a70434b8a1568d3, 0x887fe57e8876cac2, 0x8871c91a8795b598, 0x878cd78a874607a4, 0x87138ebd86ddfd06, 0x869921e6865e4351, 0x861fe2a78602dd92, 0x85eae08b85144698, 0x84a0675b847b6adf, 0x8411875e84004123, 0x83dec51183afa179, 0x8347c3d3833b34c0, 0x8337afc6832f83c3, 0x82b7cb208250a02f, 0x81cfd60781cca4cc, 0x8189d40180e28b87, 0x80933bf480421d34, 0x801f266f800c38e9, 0x8007222b7ff218c8, 0x7f0419aa7ee9c853, 0x7ed220247ecc6d68, 0x7ec657527ea8b3e9, 0x7dadd1167cf16f11, 0x7cad48667c964bd4, 0x7c7ebec87c301fb8, 0x7bd616837b6bcadc, 0x7b657e047aa13820, 0x7a8aeafb7a30b07d, 0x7a23e62c79fca9cb, 0x79d5a279798bea22, 0x7908abc678ba21e3, 0x78a2cafe786bcc34], fw [0x9bde49479b9c3f10, 0x9b5c54cf9af20757, 0x9ac5b5a99a792bc1, 0x9a5eb0da9a5c2d31, 0x9a07eaec988c3150, 0x9800684897d1b27e, 0x979a9c3b97781772, 0x9729dc92971fa8c7, 0x96f40a1f96a28793, 0x9682e0b3965b9974, 0x963e836995c848a9, 0x957270d3952fe01f, 0x945cdd3b943aac77, 0x93d1662c93643825, 0x9353e4dc93494591, 0x93383ea593065ccf, 0x9267a58e92594eb4, 0x9258cdda91e03549, 0x91cc3a4891b3e794, 0x91a410e990750255, 0x9072bc348fe354fd, 0x8f60fadd8ec824d0, 0x8ebd70d48e560000, 0x8df1d2328defd3e4, 0x8deec91f8d865aaf, 0x8d85e7548d496666, 0x8d2da2b08ccd8324, 0x8c9572fb8c8b387b, 0x8c7b15df8c6c2e76, 0x8c46fdcd8bca926d, 0x8b57105b8ae487d3, 0x8abbd3618aa80565], fw [0xb0ad86e2b06f8104, 0xaf804ac8af54a197, 0xae9c8d92ae2c9ce0, 0xae2bcde9adbec633, 0xad1bf186acf4abdd, 0xacc60329abea9cd1, 0xabb7ed68ab3c9dce, 0xaa503381a9fc67d3, 0xa9cd443ba8d56de2, 0xa888f191a7650282, 0xa764d268a740326a, 0xa6a01344a62895df, 0xa625ab39a537e0a7, 0xa4cc06b0a445b042, 0xa375ff6ea32604dc, 0xa2b72ffaa1e6792a, 0xa1e64d83a1ce7b03, 0xa17cb781a14d93e9, 0xa14938fca1397e25, 0xa0bb8a3aa0b4c225, 0xa080cd05a055bd90, 0xa0470397a0416037, 0xa01a4c8da013261c, 0x9fd19d189fa98ce4, 0x9ef8b6139ef3d923, 0x9ee2682e9e877101, 0x9e65bddc9e0d1f11, 0x9dc894e19dbda0e2, 0x9d8e06b89d842254, 0x9d0602c09ce81314, 0x9cba5cc99c51b144, 0x9c4c52009c10e131], fw [0xc0e75854c0d461dc, 0xc0cb3b4ec0c9d62f, 0xc002146ebfb12015, 0xbf6c6d73beda3756, 0xbe64bfb6be5b6470, 0xbe52b495be031e6d, 0xbdfd46b6bde4aab1, 0xbdb1188cbd95ba34, 0xbd74e90abcf57bd8, 0xbc315430bbd79e42, 0xbbcf07f0bb971f7d, 0xbb88c619bb43d3c1, 0xbac1c042bab3f66f, 0xbaaf6699ba584f39, 0xba3837b2b97c3bb7, 0xb8d1b426b8bd81cb, 0xb87ea8d8b86bb4ed, 0xb84f8540b7d61de9, 0xb79a4c50b764a740, 0xb757aee7b676fb40, 0xb66e8adab5e435b2, 0xb5db2417b5342df6, 0xb52b1345b51609e2, 0xb4c8b1dbb4b45918, 0xb4a72212b4322cf6, 0xb40c30dab379433f, 0xb3730953b35da6dc, 0xb34149c2b2edd3f9, 0xb2bc4f1cb2b57092, 0xb20018e3b1eeb242, 0xb189f26cb12ab98b, 0xb1246d60b113b2fe], fw [0xd4c8c8e2d4b309e3, 0xd3b6e829d2534a1f, 0xd15a4090d0df3c32, 0xd07e2d0ed0494352, 0xcfbb1576cf768d9a, 0xcf42cfc3cf0a53f1, 0xced2101ace6e4d97, 0xce3f29ffcd4753a6, 0xcd245962cd174bef, 0xcce7642acc81746e, 0xcc25677fcc17fb39, 0xcbe2dfffcbdb06f0, 0xcbc678adcb3f51c0, 0xcb102e28ca1857cf, 0xca0c80aaca0001aa, 0xc97cc1a5c8e51b77, 0xc8da903ec87ac0a5, 0xc7ec1dc5c799b159, 0xc753132ec704e2cb, 0xc6d264e7c6c80203, 0xc68d89fcc66cffec, 0xc630c8dec5d5631d, 0xc5c8f310c596ad4e, 0xc52ac270c4d88692, 0xc4b814b3c499b349, 0xc48c3251c423108b, 0xc41dda75c41b72a8, 0xc3f22851c2c47262, 0xc28cbb5bc275d396, 0xc1fbec09c18403aa, 0xc17bf838c15d367a, 0xc12c428dc0ec76d1], fw [0xe618b315e5d177fc, 0xe5c80c42e5a55652, 0xe4bd907ce4b74bc3, 0xe4a2d53be4921b1a, 0xe41ae978e3a566e8, 0xe33ed5f6e3313430, 0xe2f322b2e25e6fd3, 0xe2560723e2079ff8, 0xe1a668dbe19d07d2, 0xe0ca081de0c9ef3a, 0xe067b85ae0239a9f, 0xe020f258e01fd63f, 0xdf84d467ded8a421, 0xdeca34fdddedec19, 0xdcacc0b9dbb4f540, 0xdb9b3926daf0f2f8, 0xda956457da5a1adf, 0xda097dc0d973561f, 0xd9631042d95eec84, 0xd9575633d926b889, 0xd924eb09d8f5c771, 0xd8f05164d8de5941, 0xd8d897c1d8c4843e, 0xd8a67f9bd898cc4c, 0xd8913034d85a9585, 0xd7fdf118d7699622, 0xd6b1c5eed6890b01, 0xd66e5ecad65ce671, 0xd63ae290d5a4be1f, 0xd5732390d554a5ec, 0xd54e1eccd533aeed, 0xd4f860c4d4cf3f29], fw [0xf5a2ea0ff57bd100, 0xf5594c14f527f6b3, 0xf4aa0d1bf32137d0, 0xf2a82166f29dd164, 0xf29d2a7df289d96f, 0xf284be6af2530839, 0xf204a9ddf20082c1, 0xf1896167f1246f3f, 0xf0fb8f5cf08052cc, 0xf0365d86f028a9e0, 0xefd357b3ef9a6467, 0xef3f276cee986367, 0xee75bd78ee6a9c18, 0xee1365f6ed9fe9e2, 0xed5f2410ed52169d, 0xed38e513ed22858d, 0xed0a06f7ecbe3d6a, 0xeca84661eca6b196, 0xec5e0389eb724c09, 0xeb57a3b3eb444aab, 0xead5b775eaa2aea2, 0xea72711be9f1230e, 0xe980d26fe92f07b2, 0xe8ff7ee2e8f28bb6, 0xe89d3459e8573253, 0xe8154ed4e812685a, 0xe7e12d89e7d961ac, 0xe7b9a02de7a02152, 0xe773b2cbe75419e8, 0xe749e54fe71ab415, 0xe6d5f0cce6a7ca9a, 0xe67874cde66dd1cd], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc903d7ffa03762, 0xff90f8e1feced89c, 0xfe8689eefe67fa8d, 0xfe6717f3fe1ca56c, 0xfe0d9900fdef42e0, 0xfdd0d248fdc18d0f, 0xfdaea5f6fd1aa46c, 0xfcc730befc22bde7, 0xfc052701fba4c692, 0xfad554bbfaa1d671, 0xfa844007fa319677, 0xfa28c007f99a760b, 0xf957f87af94596f9, 0xf91923eff8ffdf72, 0xf8ad45dbf7f0d5a0, 0xf75ebafaf714a0fb, 0xf711488ff6d44b8a, 0xf67d1921f65033a7, 0xf6079d7cf5fae81d, 0xf5f647caf5cc2654]]
set_option maxRecDepth 1000000 in
def HTl8 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfa319677ef3f276c, 0xee1365f6e5d177fc, 0xd8de5941cd174bef, 0xc66cffecc596ad4e, 0xb676fb40b0ad86e2, 0xaf804ac8abea9cd1, 0x9b5c54cf9a792bc1, 0x9729dc9293d1662c, 0x93383ea591b3e794, 0x9072bc348c8b387b, 0x85eae08b833b34c0, 0x800c38e97a8aeafb, 0x7a23e62c6db50936, 0x6d0e9bb8665e5738, 0x5bf5550a58cde118, 0x5667c2be5565c1be, 0x53efe3e451a315cc, 0x4e1743a64ae847cf, 0x4873c732402c4adb, 0x38279ee72eb97c1c, 0x2d9fc33e2cfe2735, 0x29a55de228c94a60, 0x2463188b2125ad90, 0x10c9c62a109aa292, 0xfa2cc3906e7aae4, 0x676eb3b0387bb20]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 2
  | 6 => 17
  | 7 => 15
  | 8 => 1
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x220c28a9
  | 5 => 0x83983a5000a5a020
  | 6 => fw [0xf8e947ab, 0xeaf17759db74c9b7, 0xcbe2dfffbe7b21a5, 0xb1906ffaa080cd05, 0x911d9b028060abb0, 0x70c3a4e260b70a3a, 0x5115a7c6442c349b, 0x2fd77ba720344187, 0x11ba3f360082c3cb]
  | 7 => fw [0xf5cc2654, 0xe66dd1cdd4cf3f29, 0xc0ec76d1b113b2fe, 0x9c10e1318aa80565, 0x786bcc3464daf757, 0x539f7f8443191037, 0x325d64ac22af6f47, 0x120e8e0a0042a19c]
  | 8 => 0x387bb20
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
def PTl4 : List ℕ := [fw [0x4f2, 0x240079214003a302]]
set_option maxRecDepth 1000000 in
def PTl5 : List ℕ := [fw [0x407340010622502, 0x5833002d935002f7, 0x340035520400aa20, 0x400f833000396010, 0x1c43500160205023, 0xa340018c10002c32, 0x3001e6350005e330, 0x1f520302ce33103, 0x641040218205025c, 0x34001c4340010a30, 0x3009e22502231030, 0x25734003a4215018, 0x5330041425001f61, 0x300391000150204, 0xf235003de21400, 0x7235001573400072, 0x34001f6100039033, 0x26734002781040, 0x3ef225017d340013, 0x3352010834003673, 0x5003753400354204, 0x223104037020501, 0xb215031a2040113, 0x10300cd352033531, 0x203d431001f61040, 0xf134001eb104026, 0x340026035003302, 0x25012a33000ae214], fw [0x113100021822, 0x1039135003052250, 0x370203018c104003, 0x6340009e34000233, 0x3003e23500018330, 0x73340024620202, 0x7035001c5203000f, 0x353014a35101eb10, 0x12720100083530, 0x232214040735000d, 0x1350037020401131, 0x4003910303df340, 0x82213002b34002, 0x8422503d23300038, 0x302016a330006b34, 0x1e634002322150, 0x25d312034c34002a, 0xd3300376351029b3, 0x30027c3030361353, 0x330340031334003, 0xf520400391040035, 0x350036410302ad34, 0x6b33000a53310, 0x29b3500364100011, 0x421501ae20500d22, 0x403d135001eb710]]
set_option maxRecDepth 1000000 in
def PTl6 : List ℕ := [fw [0x118724039222102, 0x95360022f73001db, 0x105019036000c235, 0x2028065200273400, 0x29ba0100bd604023, 0x626001b920503103, 0x120052202003c100, 0x18d260012810500, 0x6434000216240174, 0x2030325b40008834, 0x6740007b3500, 0x1fba01009e26001b, 0xb221034b26101c31, 0x5022e102017b100, 0x59231029936000, 0x4635001181050128, 0x753013535101a010, 0x3033b231021b7100, 0x3417520013230030, 0x3206022010203103, 0x60013a3300118754, 0x6b35100d120502, 0xe022102f42150219, 0x1030197103021710, 0x1005f351008d3620, 0x29825000d4340026, 0x635001ab10502943, 0x60016c35000d6103], fw [0x1d7260031132001, 0x4f10401f310301b9, 0x204031d312032e36, 0x2e32600129a200, 0x132600192100039, 0xb7520305e2401926, 0x130236205017b752, 0x20c26001f0b4001, 0x9330100ad3400235, 0x6150116100034c33, 0x10212360013e1040, 0x13d10401c9260038, 0x9221015565002622, 0x4012b2030390754, 0x39b100012520303, 0x45a1001fb10500e5, 0x362013eb4002d420, 0x501f310501551050, 0x5c7040128102029, 0x433002e1350039c2, 0x60022f10001d4204, 0x11f104019922101, 0x2872301e9105016c, 0x34002c1b40011f10, 0x11910401181020, 0xf33600220750002, 0x4301007d22102dd3, 0x6100aa3400319226], fw [0x22e10302e136002, 0x8810001e12210272, 0x7500014360024310, 0x40305400004a2600, 0x1aba020220103017, 0xb104037c21501541, 0x2191040021724, 0x179104002222101, 0x1e36302171020176, 0x10400ae360014122, 0x1023510501971050, 0x1083500197720000, 0x13610377100000eb, 0x31022f1050041204, 0x22e10501ce20401, 0xa0703008b36001c6, 0x2600364205009020, 0x20179b3002191000, 0x1ae3500197753019, 0x774001ec30503203, 0x600280102012d231, 0x9753022010403, 0xb240021910500f2, 0x30400c4330017bb4, 0x202493600380b300, 0x323100039f360021, 0x71040309361033d2, 0x21017b10501a8260], fw [0xd5301035d20100, 0x912300286105021f, 0x2210053b40028010, 0x400c26500150b400, 0x27f1050184360023, 0x5b4000d120402782, 0x2101546030158340, 0x261100000a26002, 0xa82210303205000d, 0x21603a3305022010, 0x28075001a42050, 0x272104036a350006, 0x4350029134002653, 0x50000a2400150100, 0x345b4000f230500, 0xa20501ab1040140, 0x360020f20401ec36, 0x217100007c3050, 0x32c3600099a05039, 0x974001a010400dc3, 0x6003832600344350, 0x120340000e63001, 0xc733003493610203, 0x3500041260019210, 0x4003c753023a3600, 0x325b50011660400a, 0xd36001c7340023a3, 0x50022f10302a5100], fw [0x1fb10402a636002, 0x201050220710000c, 0x3600059205036e33, 0x21b105013c3600, 0xd33500399750016, 0x736000c2100038b6, 0x302b310501f3104, 0x217105013b70402, 0x21330000836002b0, 0x3010006a21022075, 0x300cb26000971000, 0x1a6363009b650034, 0x43600192b4100522, 0x2602e02050047215, 0x2861010053a1003, 0x540402a51050217, 0x752022135003a035, 0x9b75301f0b500, 0x1d120600bb331009, 0x9a04017933001ad2, 0x6000d334001db104, 0x29b1050380b4002, 0x2b260030e2050244, 0x221012f260004930, 0x1020d20200f23600, 0x23b2030179b40036, 0xe36000c2b5202283, 0x600272102028c105], fw [0x28c704026110501, 0xc3603038e330014f, 0x603022f104022e10, 0x401d53010286b400, 0xb875001a7204017, 0x3360003d35001e9a, 0x3002db350020c230, 0x3936002e910403, 0x9b65103613010266, 0x34002e8250027b26, 0x192713007d2050, 0x22fb300389240024, 0x310501c024000872, 0x15021910201bd330, 0xc35000d336000, 0x4461002be2210217, 0x103000a2300150b5, 0x5720603906520, 0xd675302f8221029, 0x826001c73620073b, 0x4001c63610305f34, 0x21625036a36001, 0xa233003a420602a5, 0x1040280720016c36, 0x22526001196030, 0xc27530025201001, 0xd36101b936200b22, 0x6002261050017361], fw [0x28810501ce20200, 0x3c652032a240021c, 0x36101a0704028010, 0x5028010001287520, 0x3691000286715006, 0x836000ca22603231, 0x50167340022eb40, 0x390102026175003, 0x8b10303032040212, 0x36102fc104007c34, 0x11875201c92210, 0x572050043a01024, 0x42060369730024b3, 0x50006d2500118100, 0x272105005c10002, 0xf20502f82600156, 0x26000c5206028610, 0x37b36002aa2030, 0x305104027275203a, 0x3360006830301971, 0x1813040108340, 0x24310303a120602, 0x7e340023534003a0, 0x360037c20102fc10, 0x500e626001c73500, 0xe236000f326102f, 0xb104004d26000333, 0x600329360021b100], fw [0x13db40011910003, 0x69105019122100a2, 0x3500023302018136, 0x23234000991000, 0x22f33002fc715019, 0x5360013630101673, 0x50028c1040203340, 0x33c35001f430500, 0xfd21502861040099, 0x20401262040129b3, 0x22fb4002b63600, 0x2e823001ab602028, 0x103003c75000b23, 0x61000520402cf330, 0x1b920301ad20401, 0xa4204013536102a4, 0x105000675000ba75, 0x23736100b81000, 0x4370401bf22100a, 0x2360009a25000052, 0x201233610337105, 0x17036001ec22103, 0x36350030550300ac, 0x3010272103030735, 0x1b920602063400, 0x2283610286b41019, 0x261500fa26001852, 0x202253620014340], fw [0x217000032360402, 0x33600126260025f, 0x25000ba653014236, 0x40260038e3600, 0x2fb105039b104036, 0x426000db3500099a, 0x303762600341100, 0x39c240026a34002, 0xe96500197a140084, 0x30101a9320014f10, 0x1e9b40027b3610, 0x38b10000f6361000, 0xe100030510002e91, 0x5038b1050390650, 0x39e221036910301, 0x80360025f2600043, 0x70300cf36002df10, 0x50305f0202b31040, 0x97500073b30025, 0x76030395260024f3, 0x40019a26000db360, 0x3c102007436001, 0x242210377105027f, 0x10002b2360017b75, 0x402a510201b42100, 0x3721040205304023, 0x8203010836000d12, 0x60020f2060126205], fw [0x7b36000a136000, 0xba100026c26001a6, 0x2600357340016d20, 0x6030510300de2400, 0x91020006100025, 0x2360033d20402da2, 0x2101322500286615, 0x21105005926000, 0x6b361018130302fc, 0x101028e350004634, 0x2fb103000ea410, 0x1c8603016e26102e, 0xf350005f36101152, 0x2100217250305e02, 0x291360037622103, 0x10350027f6030178, 0x2160003350008b35, 0xd66510305e140, 0x163260008d360033, 0x13300197750016e2, 0x15000910401cd331, 0x285350019271501, 0xc25001632400390, 0x10300b3360039333, 0x38b10201632050, 0x39b750027436001a, 0x6261017c33001f31, 0x21040352220], fw [0x163230030226002, 0x177530300360016d, 0x20502ac100037210, 0x502bc20300572040, 0x30e260017c350032, 0x5a30034110201cf2, 0x2103563100055304, 0x74330015335001, 0x2865101fb70100a0, 0x2100337104004310, 0x3023036000621050, 0x1a336001f0100030, 0x540300d6101005c1, 0x500e62500228305, 0x16b250021e36002, 0x9135001032060118, 0x6510266360008b34, 0x31360021e3500, 0x35310501ab100013, 0x735000e234003231, 0x2007a205004a240, 0x2a360034110500, 0x4410500ba1030043, 0x105002a350039910, 0x14a35002d02210, 0x3c104022a35002a, 0x73400341751009f2, 0x502357400129b40], fw [0x1dba3001d420601, 0xc026000021050395, 0x2400009752001435, 0x1aa26001186200, 0x2437530181305032, 0x2360014a360039b1, 0x501353410234221, 0x377104034b36002, 0x22102213600399, 0x105009b104009910, 0x50363350022eb300, 0x22222101a4260032, 0x361000135103691, 0x400996040345a30, 0x1d0261039010500, 0x91240030b23000fc, 0x301022e1000305e3, 0x33771300043300, 0x83105006210400e, 0xf2600390753005a2, 0x1002fc10001d0241, 0x308361003c72003, 0x72650001926001ab, 0x613019036102b430, 0x500ce20501c92050, 0x369b3001d021502e, 0xa3400305f2401ce2, 0x26013d100003c730], fw [0x367331036636102, 0x72753011e361033a, 0x340028a360009a26, 0x1de33100c43600, 0x14f103031d35000b, 0xa102034630400952, 0x6101e4206026b261, 0xd610401aa23002, 0x1c350017c3600021, 0x1020018260039420, 0x3039b1020380a200, 0x28cb0101cb361006, 0x210001dbb4000cb2, 0x5001aba0101c2350, 0x25e26000c210400, 0xe10501bd340007d, 0x26002d5360013821, 0x36022100a43600, 0x2650039010401d, 0xb710017b65300ba1, 0x4028e34002f0310, 0x910500a435003, 0x8b10400143300355, 0x2050006105028d20, 0x2039e26000273500, 0x2436500319350002, 0x1100031534001166, 0x201142060145330], fw [0x130301004310400, 0xe6240033830400d7, 0x2100105350021636, 0x11610500b52030, 0x7b3300219603006, 0x4360003c10300fb3, 0x60014b3030305f30, 0x7b340033636003, 0x7335000fb3500197, 0x7300086330028536, 0x173600286a410, 0x17b1030215203036, 0x933001e536000ad3, 0x50006b341023b226, 0x24b360002110403, 0x69b4002853400328, 0x260007c360034a23, 0x1013b71000d61020, 0xe0361028075302f, 0xe36000d122103962, 0x21017610001d4205, 0x2cb350037436100, 0xd2260017b62002ba, 0x260003c105037136, 0x10328250018e3610, 0x38f330005b340013, 0xe100013eb020305e, 0x100c21020009103], fw [0x145340035c36003, 0xa4205030f3400155, 0x10401f3704015410, 0x5000720300282600, 0x10c260000534101a, 0xe340014f105009b1, 0x50128103021f260, 0x2ac6040053a3002, 0x1a35001a533002db, 0x33001d7230001936, 0x10018361013e1050, 0x13d105011810403a, 0x12210235100003c7, 0x400062102010d205, 0x31d360013b10503, 0x15302004120500a6, 0x2040305500034630, 0x502c1b10001f3600, 0x1ad2050022205039, 0x134000ce206026b2, 0x250305e040305e34, 0x301206030e20400, 0x7910501281040228, 0x3400165221021e34, 0x11f10500e93400, 0x21a3600062704017, 0x973002c635003055, 0x401191050051360], fw [0x17a35001c736002, 0xd0206032a26000cd, 0x260005f36301a0a0, 0x3007e30100463600, 0x20f2030305f04015, 0x2301008310000782, 0x3100d61050337612, 0xd232016d20401, 0xdd360002d34002fb, 0x65001a0a01015a26, 0x2b310001791050, 0x33634000d675201e, 0x971000e235000c2b, 0x32009b1030176105, 0x220652009910202, 0xfb753031b2610069, 0x2210087201002335, 0x13226002a72260, 0xc2105030f350006, 0x221025f20402176, 0x5100bc2210359303, 0x1e4205032821200, 0xba10503901000346, 0x36000b810500c275, 0x202c1b30021c3600, 0x13e1020337603025, 0xe361010922100ba7, 0x5202dd26001e7221], fw [0x8036101281, 0x236204016b260, 0x7c361037333000, 0x7b36102c936001a0, 0x10501c0205020420, 0x40221340019a2400, 0x17b1020179103030, 0x5f14019710400ca2, 0x200c210300e5260, 0x37760300e233001, 0xf3703030f3600061, 0x360000e650017610, 0x201921050192a410, 0x11f704006b363017, 0xa360030926003653, 0x5000bd1000055360]]
set_option maxRecDepth 1000000 in
def PTl7 : List ℕ := [fw [0x22b60001310200, 0x862100332210011, 0xe20002fb500010e1, 0x5000f1050021f340, 0x1d1060021e54001, 0x47640021e2100121, 0x6002d606000eb61, 0x1d726003176400, 0x29623000d4030026, 0xb500000e340002b0, 0x1000c7030010e350, 0x13606001c105001, 0xb1050028663002af, 0x500073400000504, 0x8a50000e10400, 0x31b40001ea400017, 0x6050007b50002150, 0x2000eb31001bb400, 0x336210021404000, 0xea410009f14000f1, 0x2002a400000ea01, 0x32e30001233000, 0x1c6600000e320025, 0xb01000bb21002110, 0x10000e03000f7240, 0x2b2500032500002, 0xba210019a51000d1, 0x300237400000f01], fw [0x29103002210500, 0xdf31000e603000b, 0xa31000b704002110, 0x4002970600104040, 0x1f1030028103001, 0x6e340011a2000141, 0x20016e04000f605, 0x20106000510000, 0x19b310002603001b, 0x73000095050016f5, 0x4001b6230008a600, 0x14724000bb01002, 0x3a500006e01001c2, 0x600033a400013100, 0x1b740003376400, 0xf60600166500016, 0xe2400171060028b3, 0x2b610010f040, 0x26020019100001, 0xf105001610500177, 0x63000b6030007703, 0x10e02000d40200, 0x32f150004b500029, 0xb50000b715001510, 0x60006505001c1040, 0x32e40001b102001, 0x104000e36000141, 0x60017b400015b40], fw [0x12b40001e71000, 0x26360002af15001d, 0x606001b340003062, 0x6002635000095040, 0x257060003764002, 0x2b30000560500215, 0x3001bb600021500, 0x241020021f3200, 0x760600231040027, 0x106002e6600002a0, 0x10017b41001a1060, 0x1d706001e606002, 0x5a51000d5050002a, 0x41000a6030019106, 0xf706003370500, 0x266000081000021, 0x102000e715000a36, 0x1c60500132210, 0x21f24002b650001, 0xa7600006400000df, 0x520010f250002764, 0x2a4050002a6100, 0x241000028b500028, 0xa500007625002410, 0x50021e5100171040, 0x2fa310018106002, 0x310500007530025a, 0x100026050017b32], fw [0xdf510010e0300, 0x1c102001b104000d, 0xe34001c7050006e0, 0x2002a10500114000, 0x1ca21001f763002, 0x91060021501000b6, 0x40019a21000d504, 0x22b40000e70400, 0x1d10200281050011, 0xe400024b60000560, 0x4000c710000de010, 0x17705000df21002, 0x6760002b621000de, 0x3100104000026750, 0xba01001eb2000, 0xe53001bb42000d, 0xe320000405002d70, 0x4002d705001c1060, 0x21100001b106003, 0x2e250032e0200027, 0x40016f01001a104, 0x24621002210000, 0xc7040016e020016, 0xf14001c764001b76, 0x2002710400041000, 0xde520025703000, 0x9e340008b51001b3, 0x300005603000f621], fw [0x1ea30002426000, 0x106030024b42000c, 0x2600021e14001050, 0x50024106000aa210, 0x231060023730001, 0xca60001e6100009f, 0x240016e500022106, 0xdf01000c76100, 0x770600037030024, 0x762001f104002110, 0x50023330000b7640, 0x24b400023764000, 0xf0400237500020b, 0x50000a7620031662, 0x9650001b75000, 0x227610000e140016, 0x5050028a60002175, 0x2002335000201020, 0x97530006f03002, 0x8100002af4500291, 0x40021f50001d105, 0xeb60001410000, 0x311000025b31001d, 0x6210031a500032f3, 0x36050030a210, 0x281040005621000, 0x77250033b60001f1, 0x60023b300017715], fw [0x8603002710500, 0xe703001b625001b, 0x350000c615000e26, 0x1001766000196600, 0x33600031102000, 0xe7640000e040009e, 0x5300165040016e03, 0x9405001764000, 0xab60001ba50000d, 0xf140013a21002e10, 0x50017a050031a400, 0x22b50000df50002, 0x41040021f1000231, 0x20010e04001d603, 0xc610002210200, 0x11e1000237240020, 0x7030002705002710, 0x200336630000f530, 0x9f010021103000, 0xd753000a62100261, 0x60012b60002b260, 0x1b362003175000, 0xba61002d1060024, 0x6600021e24000640, 0x500277240021f300, 0xc6050010e45002, 0x10500251060006e, 0x30021f54000ba41], fw [0x6f01002910500, 0x2ae4500301060011, 0xf200014762001b10, 0xd4010032f020, 0x281020030726002, 0xb1060012b41000b7, 0x100291000009e14, 0xfa21002ae3500, 0x9f0200246050024, 0x3620010f35001050, 0x31b500032f450, 0x1bb300007626000, 0xc702000e60200036, 0x61000de530032100, 0x21402000d40500, 0x33103000c6030029, 0x1020021f040011f3, 0xe50001c2210, 0x297240022a50002, 0x5a21002810600327, 0x3000331000017a40, 0xf725001575000, 0xa100000f6030026, 0xb600028764002140, 0x3002e1030032f400, 0x306050032503000, 0x6e04003240500256, 0x600171000002604], fw [0x256020014b6000, 0x24a60001d6040032, 0x1030032f35002e76, 0x30031103000ca600, 0x207060018760001, 0x6e010000750002ae, 0x400214000019260, 0x2d703001360500, 0x2d102001c1000000, 0xf340000e54002a10, 0x215050006f040, 0x32400000ea31002, 0x61000009e5000157, 0x600009f50001d625, 0xb615002760500, 0x19a500021f520010, 0x10000321050009f5, 0x3002fb600016f240, 0x1ea500031105002, 0xaf04002b66000176, 0x21001cb600017630, 0x11f05001776400, 0x30606000de040014, 0xa210015b300021f3, 0x10011b300021e200, 0x5020027603000, 0x404000c3610008a, 0x210015b500017b30], fw [0xf24000f10000, 0x21f510014621001c, 0x7620021e34001b76, 0x40012100000df020, 0x14705002a603001, 0x6f500002105000ea, 0x610021504000c604, 0xd651001726000, 0x2f1060003b600003, 0x100000ba21002e10, 0x40000e02000b6020, 0x1040021f21003, 0x31020010e250011f, 0x400021e310017240, 0x16f04001ba4000, 0xb60100146040017, 0x2050021e32002836, 0x2760600210000, 0xe6040019b41000, 0xca61002d1000017a, 0x300016405001a764, 0x23100000df5300, 0x32504002af25000e, 0x702002ba600005a6, 0x21e52001bb620, 0xb662000de50003, 0x2f430032e0500331, 0x5002e106000df04], fw [0x217530032e1500, 0x21e50001eb40000d, 0x502000cb61000d40, 0x40032f0500287600, 0x296060020725002, 0x1e300031106000d1, 0x1002af020009f34, 0x9e54000310200, 0x31763000b702001c, 0x621000f6230003a6, 0x24b62001f7640, 0x31a300005a21002, 0xfb40003010200071, 0x15350000bb31, 0x24705000050300, 0x25b510025a610030, 0x6030016e14001d60, 0x5000b1020011b400, 0x3105001d725003, 0x3b4000094000000f, 0x3200271000009404, 0xe661001362100, 0x1da2100077400024, 0xa400004b600003b4, 0x12b500004b300, 0x2f100001ca05002, 0xaf030000102001ea, 0x200029b40002ae05], fw [0x276040006f0500, 0x23b50002bb510019, 0x6210002702000c10, 0x5001e706001c6030, 0x28b40000b105000, 0xc6020000752000de, 0x2000a1050007104, 0x23760000860400, 0x9e040015360000a, 0xa600027725000f10, 0x30000f5000176620, 0x2ae150023360000, 0x91040019a600025b, 0x41001eb300025704, 0xdf34003010000, 0xde5400331060032, 0x104002a505000de2, 0x10021f1400311040, 0x9e02000a605003, 0x2e35001d10000071, 0x60023a60000bb60, 0x33762001466300, 0x2476400022600023, 0x7620020606000040, 0x1c20500077260, 0x32b30001ba60002, 0x27620009e0100256, 0x30000f030017230], fw [0x14605000df3200, 0xb6050032b40000d, 0x102000e105000df2, 0x40009f0300297250, 0xcb600002104001, 0x7102001640400051, 0x600041020003106, 0x30604002140100, 0x2070400324030028, 0x762000de51000010, 0x30032f250017a600, 0x10f45001d626000, 0x3762000c70500136, 0x30000e24000df03, 0xd104001410300, 0x950300336050023, 0x6250000f54000b10, 0x30028b6000127300, 0x21e530002b41000, 0xa7600011e3000214, 0x500324040006f02, 0xe615000370500, 0x21060004b400017, 0xa210001106002560, 0x4000e76000331040, 0x146030002715002, 0xae02001360400027, 0x6100001050010405], fw [0x141050021f5300, 0x10f050012a510029, 0xb30001f6620025b6, 0x1000ba6000023610, 0x3a400010f15002, 0xfb51000b705001b7, 0x600025a310007102, 0xf1040000e0100, 0x402002ba400003, 0x7600000f14001c60, 0x4002fb30002b6030, 0x77240006105002, 0x27600022360000a6, 0x400101050023b40, 0xe7050019a3000, 0x19a4000004030019, 0x640000e103001c66, 0x1000f106000c7150, 0x16e54001b663002, 0x1e04001bb5000286, 0x23002a500002ba50, 0x31a60000270300, 0x3104000a725002a, 0xf350000f02000d50, 0x30024a2100246030, 0x1eb500032330000, 0xd4000017b600016f, 0x200277060025605], fw [0x6e050026b3000, 0xa10200171030022, 0xa600000f520027a2, 0x10024661000d7520, 0x9f040025705000, 0xb703002366100091, 0x30031b300016f34, 0x15b600032e4300, 0xc660000bb610023, 0xb600002615002165, 0x10014104000f6040, 0x33a210021e10000, 0xeb41002ae03002e7, 0x64001b1030009f54, 0x14a60000710500, 0x17105000e605000c, 0x1060010e05000762, 0x4000b1060009e240, 0xa1060030706003, 0x3603001610400105, 0x40031b600011e05, 0x2a600002b6000, 0xb763000a715000d, 0x5010007b40002275, 0x25702000a7610, 0xde030009105002, 0x5a41000eb0100306, 0x2100223500008106], fw [0x201000, 0xe520009403001, 0x5100002b100001a1, 0x50010f02000de24, 0x9e030016f0300, 0xe1060025b210023, 0x340000bb41001924, 0xa7050033a600, 0xdf540012b30000, 0xe76300296260021f, 0x2000276210031350, 0xde140032e4500, 0x2ae25001f102001b, 0x360000ea600011f1, 0x1640000181050, 0x10f03002d706000, 0x5050026b40000b1, 0x40032505000d105]]
set_option maxRecDepth 1000000 in
def PTl8 : List ℕ := [fw [0xf2000006, 0x510000e100000f53, 0xe04000040100, 0xe5300004050000, 0xf1400007530000e5, 0xe300000f510, 0xe340000504000, 0xf210000e310000e, 0x3200000000000e52, 0x400000050500, 0xf520000f310000, 0xe2000004020000f0, 0x400004030000f100, 0x1030000e24000, 0xf300000f540000e, 0x1400001050000752, 0xf50000050100, 0x10000005030000, 0x5000000f32000010, 0x20000f240000e510, 0x1040000f34000, 0xe540000e2100005, 0x200004040000101]]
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
theorem h_4_0_3 : span (Z 4) 3 0 = true := by decide +kernel
theorem z_4 : span (Z 4) 3 0 = true := h_4_0_3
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
theorem h_5_112_11 : span (Z 5) 11 112 = true := by decide +kernel
theorem j_5_0_32 : span (Z 5) 32 0 = true := @span_join (Z 5) 16 0 16 h_5_0_16 h_5_16_16
theorem j_5_32_32 : span (Z 5) 32 32 = true := @span_join (Z 5) 16 32 16 h_5_32_16 h_5_48_16
theorem j_5_64_32 : span (Z 5) 32 64 = true := @span_join (Z 5) 16 64 16 h_5_64_16 h_5_80_16
theorem j_5_96_27 : span (Z 5) 27 96 = true := @span_join (Z 5) 16 96 11 h_5_96_16 h_5_112_11
theorem j_5_0_64 : span (Z 5) 64 0 = true := @span_join (Z 5) 32 0 32 j_5_0_32 j_5_32_32
theorem j_5_64_59 : span (Z 5) 59 64 = true := @span_join (Z 5) 32 64 27 j_5_64_32 j_5_96_27
theorem j_5_0_123 : span (Z 5) 123 0 = true := @span_join (Z 5) 64 0 59 j_5_0_64 j_5_64_59
theorem z_5 : span (Z 5) 123 0 = true := j_5_0_123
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
theorem h_6_1056_4 : span (Z 6) 4 1056 = true := by decide +kernel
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
theorem j_6_1024_36 : span (Z 6) 36 1024 = true := @span_join (Z 6) 32 1024 4 j_6_1024_32 h_6_1056_4
theorem j_6_0_128 : span (Z 6) 128 0 = true := @span_join (Z 6) 64 0 64 j_6_0_64 j_6_64_64
theorem j_6_128_128 : span (Z 6) 128 128 = true := @span_join (Z 6) 64 128 64 j_6_128_64 j_6_192_64
theorem j_6_256_128 : span (Z 6) 128 256 = true := @span_join (Z 6) 64 256 64 j_6_256_64 j_6_320_64
theorem j_6_384_128 : span (Z 6) 128 384 = true := @span_join (Z 6) 64 384 64 j_6_384_64 j_6_448_64
theorem j_6_512_128 : span (Z 6) 128 512 = true := @span_join (Z 6) 64 512 64 j_6_512_64 j_6_576_64
theorem j_6_640_128 : span (Z 6) 128 640 = true := @span_join (Z 6) 64 640 64 j_6_640_64 j_6_704_64
theorem j_6_768_128 : span (Z 6) 128 768 = true := @span_join (Z 6) 64 768 64 j_6_768_64 j_6_832_64
theorem j_6_896_128 : span (Z 6) 128 896 = true := @span_join (Z 6) 64 896 64 j_6_896_64 j_6_960_64
theorem j_6_0_256 : span (Z 6) 256 0 = true := @span_join (Z 6) 128 0 128 j_6_0_128 j_6_128_128
theorem j_6_256_256 : span (Z 6) 256 256 = true := @span_join (Z 6) 128 256 128 j_6_256_128 j_6_384_128
theorem j_6_512_256 : span (Z 6) 256 512 = true := @span_join (Z 6) 128 512 128 j_6_512_128 j_6_640_128
theorem j_6_768_256 : span (Z 6) 256 768 = true := @span_join (Z 6) 128 768 128 j_6_768_128 j_6_896_128
theorem j_6_0_512 : span (Z 6) 512 0 = true := @span_join (Z 6) 256 0 256 j_6_0_256 j_6_256_256
theorem j_6_512_512 : span (Z 6) 512 512 = true := @span_join (Z 6) 256 512 256 j_6_512_256 j_6_768_256
theorem j_6_0_1024 : span (Z 6) 1024 0 = true := @span_join (Z 6) 512 0 512 j_6_0_512 j_6_512_512
theorem j_6_0_1060 : span (Z 6) 1060 0 = true := @span_join (Z 6) 1024 0 36 j_6_0_1024 j_6_1024_36
theorem z_6 : span (Z 6) 1060 0 = true := j_6_0_1060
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
theorem h_7_928_8 : span (Z 7) 8 928 = true := by decide +kernel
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
theorem j_7_896_40 : span (Z 7) 40 896 = true := @span_join (Z 7) 32 896 8 j_7_896_32 h_7_928_8
theorem j_7_0_128 : span (Z 7) 128 0 = true := @span_join (Z 7) 64 0 64 j_7_0_64 j_7_64_64
theorem j_7_128_128 : span (Z 7) 128 128 = true := @span_join (Z 7) 64 128 64 j_7_128_64 j_7_192_64
theorem j_7_256_128 : span (Z 7) 128 256 = true := @span_join (Z 7) 64 256 64 j_7_256_64 j_7_320_64
theorem j_7_384_128 : span (Z 7) 128 384 = true := @span_join (Z 7) 64 384 64 j_7_384_64 j_7_448_64
theorem j_7_512_128 : span (Z 7) 128 512 = true := @span_join (Z 7) 64 512 64 j_7_512_64 j_7_576_64
theorem j_7_640_128 : span (Z 7) 128 640 = true := @span_join (Z 7) 64 640 64 j_7_640_64 j_7_704_64
theorem j_7_768_128 : span (Z 7) 128 768 = true := @span_join (Z 7) 64 768 64 j_7_768_64 j_7_832_64
theorem j_7_0_256 : span (Z 7) 256 0 = true := @span_join (Z 7) 128 0 128 j_7_0_128 j_7_128_128
theorem j_7_256_256 : span (Z 7) 256 256 = true := @span_join (Z 7) 128 256 128 j_7_256_128 j_7_384_128
theorem j_7_512_256 : span (Z 7) 256 512 = true := @span_join (Z 7) 128 512 128 j_7_512_128 j_7_640_128
theorem j_7_768_168 : span (Z 7) 168 768 = true := @span_join (Z 7) 128 768 40 j_7_768_128 j_7_896_40
theorem j_7_0_512 : span (Z 7) 512 0 = true := @span_join (Z 7) 256 0 256 j_7_0_256 j_7_256_256
theorem j_7_512_424 : span (Z 7) 424 512 = true := @span_join (Z 7) 256 512 168 j_7_512_256 j_7_768_168
theorem j_7_0_936 : span (Z 7) 936 0 = true := @span_join (Z 7) 512 0 424 j_7_0_512 j_7_512_424
theorem z_7 : span (Z 7) 936 0 = true := j_7_0_936
set_option maxRecDepth 1000000 in
theorem h_8_0_16 : span (Z 8) 16 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_16_16 : span (Z 8) 16 16 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_32_16 : span (Z 8) 16 32 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_48_4 : span (Z 8) 4 48 = true := by decide +kernel
theorem j_8_0_32 : span (Z 8) 32 0 = true := @span_join (Z 8) 16 0 16 h_8_0_16 h_8_16_16
theorem j_8_32_20 : span (Z 8) 20 32 = true := @span_join (Z 8) 16 32 4 h_8_32_16 h_8_48_4
theorem j_8_0_52 : span (Z 8) 52 0 = true := @span_join (Z 8) 32 0 20 j_8_0_32 j_8_32_20
theorem z_8 : span (Z 8) 52 0 = true := j_8_0_52
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower6 : ∀ t : ℕ, HasCircuitSize 6 f6 t → 10 ≤ t := by
  refine prove_base 6 128 9 f6 rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (5 : ℕ).testBit i.val, by decide +kernel⟩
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
  essential_drop ⟨4, by decide⟩ true fT f6
    (by decide +kernel)
    (rowVec 7 10) (rowVec 7 26) (by decide) (by decide +kernel)
    (rowVec 6 0) (rowVec 6 5) (by decide +kernel)
    10 lower6

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [16]⟩], 17⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_96536__k11

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_96536__k11 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22697260472307984882186777415296964447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22697260472307984882186777415296964447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96536__k11.upper, PEqualNP.Outside.V_meta_96536__k11.lower⟩
