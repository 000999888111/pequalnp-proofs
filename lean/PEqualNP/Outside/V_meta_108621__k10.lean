import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_108621__k10
open PEqualNP.MetaComplexity

namespace GateElim

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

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

theorem final_gates (v : List Bool) (k o0 o1 : ℕ) (hk : k < v.length) (h0 : o0 < v.length)
    (h1 : o1 < v.length) :
    (wiresFrom [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [v.length, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [v.length + 1, v.length + 2]⟩] v).getD (v.length + 3) false
      = ((!(v.getD k false) && v.getD o0 false) || (v.getD k false && v.getD o1 false)) := by
  have A : ∀ (t : List Bool) (i : ℕ), i < v.length → (v ++ t)[i]?.getD false = v[i]?.getD false := by
    intro t i h; rw [List.getElem?_append_left h]
  simp [wiresFrom, GateOp.eval, A _ _ hk, A _ _ h0, A _ _ h1]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem shannon (k : ℕ) : ∀ (f : (Fin k → Bool) → Bool) (m : ℕ), k ≤ m →
    ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length + 4 ≤ 5 * 2 ^ k ∧
      out < m + gs.length ∧
      ∀ w : List Bool, w.length = m →
        (wiresFrom gs w).getD out false = f (fun i : Fin k => w.getD i false) := by
  induction k with
  | zero =>
    intro f m _
    refine ⟨[⟨if f (fun i => i.elim0) = true then GateOp.and else GateOp.or, []⟩], m, ?_, by simp,
      by simp, ?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      refine ⟨?_, by simp⟩
      by_cases h : f (fun i => i.elim0) = true <;> simp [h]
    · intro w hw
      have hf : (fun i : Fin 0 => w.getD i false) = (fun i => i.elim0) := Subsingleton.elim _ _
      rw [hf]
      by_cases h : f (fun i => i.elim0) = true <;>
        simp [wiresFrom, h, ← hw, GateOp.eval]
  | succ k ih =>
    intro f m hm
    obtain ⟨gs0, o0, ok0, len0, ho0, ev0⟩ :=
      ih (fun y => f (Fin.snoc y false)) m (by omega)
    obtain ⟨gs1, o1, ok1, len1, ho1, ev1⟩ :=
      ih (fun y => f (Fin.snoc y true)) (m + gs0.length) (by omega)
    let M := m + gs0.length + gs1.length
    refine ⟨gs0 ++ gs1 ++ [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [M, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [M + 1, M + 2]⟩], M + 3, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hg | hg) | hg | hg | hg | hg
      · exact ok0 g hg
      · exact ok1 g hg
      all_goals (subst hg; simp [Ok])
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rw [pow_succ]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · intro w hw
      rw [wiresFrom_append, wiresFrom_append]
      set w1 := wiresFrom gs0 w with hw1
      set w2 := wiresFrom gs1 w1 with hw2
      have l1 : w1.length = m + gs0.length := by rw [hw1, length_wiresFrom, hw]
      have l2 : w2.length = M := by rw [hw2, length_wiresFrom, l1]
      have e0 : w2.getD o0 false = f (Fin.snoc (fun i : Fin k => w.getD i false) false) := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega)]; exact ev0 w hw
      have e1 : w2.getD o1 false = f (Fin.snoc (fun i : Fin k => w.getD i false) true) := by
        rw [ev1 w1 l1]
        congr 2; funext i
        exact getD_wiresFrom _ _ _ (by have := i.isLt; omega)
      have ek : w2.getD k false = w.getD k false := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega), hw1, getD_wiresFrom _ _ _ (by omega)]
      have hx : (fun i : Fin (k + 1) => w.getD i false)
          = Fin.snoc (fun i : Fin k => w.getD i false) (w.getD k false) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hx]
      have hk2 : k < w2.length := by omega
      have h02 : o0 < w2.length := by omega
      have h12 : o1 < w2.length := by omega
      rw [show M = w2.length from l2.symm, final_gates w2 k o0 o1 hk2 h02 h12, ek, e0, e1]
      cases w.getD k false <;> simp

end GateElim

namespace GateElim

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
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

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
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

theorem cnt_suppsFrom (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hdep : ∀ i : Fin n, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : n ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : ∀ i : Fin n, i ∈ S := by
    intro i
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hcard : S.card = n := by
    rw [Finset.eq_univ_of_forall hall]; simp
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS, hcard] at hc
  omega

end GateElim

namespace GateElim

open PEqualNP.CircuitLowerBounds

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

inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)

def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c => c
  | Stat.wire j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Stat.const c :: _ => (none, Stat.const (!c))
  | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Stat.const false)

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

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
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
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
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
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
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
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false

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
    set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Stat.wire i) ++ [Stat.const b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => Stat.wire i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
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

theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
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
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Stat.const false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hlen : acc.2.length ≤ s := by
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
          have hb : (initStats n b).getD n (Stat.const false) = Stat.const b :=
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
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

end GateElim

namespace Six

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
  let x := ((w ^^^ seed) * 0x9E3779B97F4A7C15) &&& 0xffffffffffffffff
  let x := ((x ^^^ (x >>> 29)) * 0xBF58476D1CE4E5B9) &&& 0xffffffffffffffff
  ((x ^^^ (x >>> 32)) &&& 4294967295)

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

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfffffffefff0e000fffffffefff0e000fffffffefff0e000fffffffefff0e000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(1, 33), (2, 34), (3, 35), (4, 20), (4, 36), (5, 13), (5, 21), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 24), (8, 40), (9, 13), (9, 25), (9, 41), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 13), (12, 14), (12, 28), (12, 44), (16, 20), (16, 24), (16, 48), (17, 21), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (32, 33), (32, 34), (32, 36), (32, 40), (32, 48)]
def r1sG : List Nat := [1, 2, 3, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 32, 32, 32, 32, 32]
def r2sG : List Nat := [33, 34, 35, 20, 36, 13, 21, 37, 14, 22, 38, 15, 23, 39, 24, 40, 13, 25, 41, 14, 26, 42, 15, 27, 43, 13, 14, 28, 44, 20, 24, 48, 21, 25, 49, 22, 26, 50, 23, 27, 51, 33, 34, 36, 40, 48]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 1
  | 3 => 78
  | 4 => 547
  | 5 => 1343
  | 6 => 728
  | 7 => 48
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x8b6fe60c
  | 3, 0 => 0xd6ed44c0d6469a60d335d71bd052dd1eccb547cacb686c90ca0aa314c2def5fec2016994b65b7488b5c57248b265df49ad0c6598acc0f0aaa88c29e4a4fe9267a2aacb699da3a7df9d1469839841fd7d954074f190b9619b8fc8f3f98c6d892c8b87f794895e77138421f51f7e0647e67a435912769cfc6d75bee5256e1511ac6d62bf2b625eb83657e304cb51db98434cd835144ab681bc4281c5544239d0b142111a4040dcbe8d3d9667773bf569bb39002e4435e0d71d340bc6bb2fd6421c2e4313f42e1ed1d52c978dc12a89c2fb27a881d02530c8fd219ba6511efceff51d6326241b911150181c185b15abd1af10af1c2a0f6c422e0517b52a026b0e55
  | 3, 1 => 0xff29966cfb0c66c7f9d14c88f8bea2a1f6676020f407b353f026094de77b07e7e58b811be47971d5dfc28287dbe0d881da699e02d70db01c
  | 4, 0 => 0x1fcacef91f1abc971f171fa51f00fa511e1b0f021dc4fa3f1cf129281c8c2e361beb2e0f1b9111501b78ce1b1b6edf471b28ef5b1a2cd06b1a04df9c19c795251989795918f0270318e6568a185bdf58185b89551825a7a117bd65e31699883a160217dd15a2af3e15726ef01523be9d15067a4914ebcd8912e45e6012b6d5f2110c81bc10c46c620f8d9c1d0f582fd00dc6b7020daf13240d03b4540cd952850c908cb80bfc9ec60bbcbba10b9a3a7c0a6d7e070a67153f091ceacc082c9b32080183ed073c3389061927e50614de500591fa9a0558760504c544ba047289040456522203ecf3d303c8ee4f0297944b0254576e01aed27400da57b700a69cbd
  | 4, 1 => 0x3ec40e713df7251b3d961b713d538e583c1768da3beb05fc3b376d603b10ce443ab9ab2f3aa1d5bc3a3116bb38f68a8b38f1d9f0389811ca38269dd43824e4ea37db673a3748513b3709d556366cd49e362b392a35c51ce834e1035c33ec06ed33745df03367418c3365aa7633234fe9326c67d431f99ea6312546f23072f4712ec4d1b62eb9e13d2e4964322e34c3e22e1d2e1a2d588d9a2d3557cf2bcfe59d2b4f4d3b2a8ac50f2a51a5ab298816cd297dd4942969c83d2947f67d28c33cb8280cdc3e26868e41259c2a8e257edb3a25332d30251d5aaf24aca92424ab5fe124961eac248c9a202439ab3c22b8a7b7223ff06921d3161f219ba65121153758
  | 4, 2 => 0x6091c63d60071fc05f4e0d8d5ed8e78e5e4831d25e11d1d25daf3a855d8508695d84d9215d5e8a0c5b207ceb5a6a6e375a5709cb5990b28d596204c75927943b581441c75813c1705784e1b056f1336d566c2e3056217bb755fd3b7955a1f1ff54bf2e7d53c996e153c1e5f153c04bd9532ea1a351d0c8fe51525a8850c16c7350bcab544d7a22bb4d260d7b4cd48bfe4c8d8e094c6eac594c6a15b64c5789c04c3d2a104c0a7d254b6b634749cca106487cb9934828d31f4814d9ac4770f2ed46e23d3d467107e145ce4ade457275aa452bf24d44cbf2eb44b7f8aa43c088a74264d422419dbe664047b8564027610a4001095c3f832a6f3f7dd1b93f156999
  | 4, 3 => 0x7dc838b37d4e5cca7d25982e7c26f7ff7bda0d087bcf98257bb929ae7b7eae9e7aec9e627a532f9d79fb468e793fd4c078d5a78e77fe660177abfcaf77231dba76c66b177652dfce762a64797565eff67490397574451508740f1f1172fabdda713b8d477139ceda71323b8e7126147f7073c1fe704ca9f6702a85c670101ca8700d18096efbd1ee6d4922446ce23fc26ce055c96ca8f4ea6c2f850b6c2879cc6bca127c6b56f85e6b386ea96a96724e69f2b7b869d3048e6933b4eb691c1fde69045f4968c2d61f68b1366b680ec7ad680716bd668936e7664c24de65c88ecb654c635d642a23626247567161ef5f4761e533ad61d76a6861a6487f60b3dd25
  | 4, 4 => 0x96bd9d0f96bc64789693872196460c619593b9e09576934a95364be3951637ec9471d3c99432f87f9342618f9339996b92f3a12f92e4fe2892c1f55b92b94ea092833fbf92120d60919a462a912de1e08feeba238fdcf22c8f5a48038e78a1d68de3a0ef8d1ad85a8cb953198c3d17618c1a4aeb8bcc6c4d8ba6bb408b9707fd8aa81fae8aa358b58a3645c789e9281589dd356c89acf0f989a5d64d8945cce28931f9ae8897fa6387d90bee87437521869a8cae864e361085ef2b4485b0bbc885776c5a8491dac2843681658329734b82c4179a827f280181da2d26818034ff7fba8d6d7f7d9f757e3536107e3297927e18355a7e16ad497e0612dc7dd24f1e
  | 4, 5 => 0xb4f79a0cb491b55ab43d37a9b3363e93b330073eb31009a7b2f1ac83b28c165fb148bfcfb0f4af25b092e643b07a8a26afc1cc78af73b942ae15097dadf66799ad3c5c54acbf8468ac9acaa2ac62cd8fac40e52aac1a0a43ac035a76abf22b26ab9f27d7ab45d6c8ab3f1031aa8b3d2da9d2abf8a9ca14f1a9646c5aa933c056a8e8b701a723ab84a67bc641a610ed0ca60d1541a597844ca4bdd9cea42222f8a32a2a15a2ddebdaa2c2497ca24ed86ea22932f3a07e908ba02941499f6930ad9f50d3879f12563f9ef10dc79d20f70f9cf62fec9cbc0bb59c6c22809bb7019f9b80f1769b0a6a909a9ad07f9a737f36991e535d98a46b72987a539c97b2447e
  | 4, 6 => 0xce9bf037cdce13b7cdc13233cd0cdaaccc7c7c7fcc3e26abcba6d7d4cb95ceb4cb4ff939cb27845fcab4e614caaceaadca88019fc9edd058c928fffbc8d1d0b6c7ce1594c78c4be9c6c17a1ec671e77ec623fd4cc5833220c539dff1c4a79da0c45106bcc3f828f4c308c644c2016994c1c6d95ec158c1fac0e147c6c0a7fe5bc0584e7abfa15c7dbf8be3b5bf8b0794bf892d44bf7a3732bea973e5be9aeb72be72e73fbd40b63ebcf0cd09bb440694bb3dd895badb5f5dbac71793baa918e2ba47ccaaba1b0e39b996c77cb9155f5ab8fc4184b8a2fe77b85abd78b7ffe274b7d063b9b79a7e5ab749bda7b7231ca6b6e25393b6b32cc8b5a89f8cb53986d0
  | 4, 7 => 0xec574a95ebc81444eba1083ceb16a4b7ea0e9618e9df8eebe96ddbfae86013bfe835b79ae82637aae7cbbdcbe714327ae7019790e6ea18eee6110dd0e5d72b01e54d0a6be5342f0ee4c599b0e4abdb97e4a650c6e47971d5e43a9927e3c0bf2ee3597717e21d9acae20eb36ae20d253be20ab5cee1fd4f8ae12921d2e0d058eae03f4ee2dfc28287df60d508dbd933d4dbd020dada5d6d82da55f6b8d9ab1b01d8fc97acd8e3f85dd8c223f5d8b0f68cd896ad5bd7996a11d6cc055bd6496778d646a90ad6415120d5e5f376d591be84d5464ea1d335d71bd319c920d27c7774d20f375cd1b662e6d1b1bafbd185e70ad135fdd5d08068e4d05c9a7dcebc2379
  | 4, 8 => 0xffbe1feaff80c455ff047324febe0e63fe2d5422fe0dc089fda37058fd68f87efd30968bfd0724eefcabbe9ffc6b6876fb8f3cfffb46c85cfaf10699facc4280f8f10c63f7c2e33ef79cd3fff612444df5a671b1f35ddd79f2477bf1f1d3f719f17a1215f1377f62efe77cc9efa7c307ef8ae48aef64dacbee9b2784ee18a950edfbb802edcb1d04ed433ec3
  | 5, 0 => 0x95cae8a094735c209447f5109308a8509196fb208f2a80008d010fd08c11f900892d6c1088fc13e0883171b0864c5f20854beec084de90c0846483307d8baba07ad452907856f10076544d3073d06f2070d108606fc084b06f9162106bdf7ef06b905de06ac1f1606aa83e806aa428206a973f706859ddc04f432e404c24e3a045dd3cc045a31c5044bdab80413b4fd0413870c04031eb703bc4e1f03b9e4ca03b633bb03521989033d4fa7031c72af0300d051029909dc028e06ff0276de4e0270f0a70267b9c80265b7de02620266025e5084024b661801f5d5e301bb348101339fc101050fb4009da5a0007f68e7006e7ed500668cc1003b41460037c2b0
  | 5, 1 => 0x15ec7f3215e7266115c7d8c515828bbb156585c315056b7a14ea855a14b3dabc147ca217144353ac14148b19139bfebd137f9474137d0ed8135ab4b5133dc03b12e4520812e1e07c12a2e18d128f11a5128e153d128d22c312572066117c6c9f1112772f10db8f9d10b4450410abd70010a964f91094c6c3107ccc2b106adeb6105b8025103642c10fe4c1440f3e842d0f37f1ba0f25e6780f093a8b0eb797cf0e842a880e7a64700e62efad0e04b1830d97b6bc0d5989820d4d0ee80cfb57fe0ce8d9c20ce0e7820cc609db0ca154640bf5a1cd0bdc7fa30bbcbba10b845d9d0b3908650a857b820a67153f0a585d900a1e6f4a0a0fcb2e09b9bdbc0992cf73
  | 5, 2 => 0x2251ff68224712a0221dc49d220256a921f09a2a21d9f9f721ad4121214f135720f6fdc920ee334f20bed2b120875768203cf2842021b06f2012dee12001fb171ffca32d1f75dcc81f64287e1f01a0ae1dfc60fb1de9dcf51d7f3d131d7078ef1d6f3fd21d2f53de1cf129281c8a61981c827abb1c37c9811c1311bc1b88b9dd1b83dfc61b3e46ed1b2d80241b24770d1ae79fb71a697de21a3bbaf119807552195ba19d1939724f18f0270318cdf4fa17febdff17f3474717b577ad178dd16617805254177c84401768039c173a1fc5172c9edc1720da6816f4bd9116d21b3716c82cb9169e361f169cf492168272041669472d1620ab9c161944d715f978b8
  | 5, 3 => 0x2e81f2c72e672da42e61a2d32e34c3e22e0d17b62df5eb342da6a7942d7c113b2d77f2592d5acd8c2d588d9a2c534b512be9b8532bd43f8b2bc607db2b8e800e2b7f50912b7395ee2b174c032b0586a02ae09e972abb43152a97bfe12a5e4fbe2a31affe29faa0ef29b13d062988b0dc297dd4942947f67d2938c7a7291e187f29136dc028b2c6c8289db7bc28525c1a284744fa280cdc3e27e2d517278c8ba3273d8d5f272c99c127271148271c0af9262c23dc262903e825e26893259485e125826ef325449d5a250324b124aca92424961eac247d35e9242390d32418bf8f241148c523714564235d44952331aafa232a4e3122b78503227d76022253b8b0
  | 5, 4 => 0x3ad0183e3abdc85a3a947d8d3a477b043a3ec4f93a3e870d3a3116bb3a1201cd39f7657e39816622396315143961e96c38ca47683882791f3824e4ea37866f113751054e36a75b373692e320367ff6ad3650b6d63649c639355c5a49353c2e95351d184935171bf5349cce1f3460a2d1344a0420343649c5343038db33bb8756339ae0f8338ce9aa3383f74433292e07331d4d4f3317e3ce3315412c32b55ace32931cd83257749e31fe0d0531f109a731e189b7317fab923174cb8a31445117312fa3cc312679f530cf848730cbe07c30beefb930a56afb3082e2d33058c065300587042fdaeecf2fcdeaa92f927d0e2f8040142f323d9e2f2a78ea2f085c78
  | 5, 5 => 0x4864be7f48554a5847e8a62f47d7061a47d145eb47abf32c479c8220479bd697476781d1476695b346e23d3d46c276fb469df156466e751a466710ac4651017e45aa01d445849e59455665ca454a8f0c44ea626c44d3bb3143d9018d4397fdec436fa9b6435b29ca42decf6042a671fb4271953f426e31ad41a393f941a338c2417e354b4158260c413998344126e28f40d85b2b4074900e402ee91f3ffc979e3fdfb5703fb1f4b13fa14d473f658c073f349da03e5889e93dd6e1d83d36f8e03d192f863cd498913cc863823c998df33c56390a3c0eb80e3bc7d2223bc650883b7827413b616c933b4da7f03b1828e53af8e8843aee34a93ae911df3ae7d0a7
  | 5, 6 => 0x5412ab5253da7399539b2a7153888bf4530e998452d83cd9529fba645295d8ff5290449e51e7ed3f51c85018518c985251585e4450fd65c150f3d63550f19bae50d24404502fe9645013ceaf500d02ee4fe6b6ea4fbd580d4fa0289b4f8e79ec4f77bb1e4f6cd6a04f5a5bb44f4d4ca74f4337e44f05ade74ed554144ed1996f4e5732994e42eec64e11a42f4def34be4dd43a164dbec2084da31faa4d6d785c4d1c1b924d0a09214d093abf4ce7223f4c422ef44b9a50bd4b6b2a514b6a24814b3e30e04b3c5ae14b35336e4b0e66dc4ad813ec4a6883bb4a1d127b4a03053e49cca10649aa6efd497971f7494b8cf4494836734910922648ee2f9648b8d410
  | 5, 7 => 0x608975ba600baa4f5fbd69ea5f9c3d365f7e42475f634dc05f5e014b5f5397a85f5243e45f3efd5b5ed8e78e5e5a3ae25e11d1d25df0df425dc0b3195dba53a35b8cab0a5b5180e65b419de15b1c856a5b0f21b05adff01e5a82c9205a7fbe6f59ddaddf598f40cb597fed665948ee2a592e0344591381dd58cc3dc558a952bb5886c8905870b7cf586d6b1157981f095784e1b05782090f576df88e5743a3bd56f7c4d656d28a0656bf0661569a469a5694a492564bdec55626acf655ecdc9755e8c4c5559cf362558c69a5557ec900557ba2615545d1d355203926550758cb54d6aa0e54c6fa2254bf2e7d54a151715485cacc546e324854526b095451683c
  | 5, 8 => 0x6d8fec2b6c73f9c46bdd55766b8e682c6b56f85e6b386ea96aa59c146a9ec9ab6a7b3a8569d3048e69d19a716991b6eb697bff896933b4eb692d3cc668d60ea468d3848068bc4c5e6857dc1e684f997568218c6c6814245667e1041767d1a33767b8c618679aee0e67804c4c6753ca50674c24b86663650c6654e5d36646987f662d86e865edf46965c88ecb65a6801c6589ef10654c635d65342028652973c364e441686486675a64678459642654726403955063c71e9c638d3de963767e4c6361f6766344cb6662d0424562ab791062aab4a06269df1162697a546216db6262167bf361f2a93861e533ad61c634c661c329c1610f3f5c60fcd2e260dfe11a
  | 5, 9 => 0x79da817f7995a453792eadd87928344578c8c1117875334a785bace47848c61c7845aa9b77e9886277e7b0be77bc3d627763c6a8776215b87713dfa776d5ebe576921639765bacbf7630cf6775c9bd8f7562b30b75547028754203ae750ac3d8750a9f4874c1541f7450db1b740cf7b87404e46b73f8924373c37313737be103737a88ff736c96ae7362fa85734368da727e8ec5727230fc72600510723f6ec07207a96e71ff846f71c4d2a971b691eb7157192271323b8e70be493a7094df4c70778bd6704ca9f6704b9525701275936ffbabf06ff6330b6fde726c6f9d1de26f96b1b26efdca066ef4b46e6ea524106e67fb316e34e1f06db828076da4fc4c
  | 5, 10 => 0x88a54dd5888d19cd884b6313884a153788418f1a87cf462a87bb583487b2772887a82b518799548b878a07b987613c028759805b87516d7e87085e3a85f012f585baf51a85a6dfa285972e5d8587a68e8558e5ff853821a18536cce685266f5f84f622e584eb2ff984d4a5818474fd3c83dbee6383c726c483be585883b2c97182b1dc98829c18fb825fcbe281f8d22381e036f7818f83b581831c858138630280f330877f86d2dd7f6bc54d7f64d16b7eff31c87e8958137e7129a27e5c28fa7e3297927dfe098b7dce46727d92c6597d7559a37d5801f07d2293997c1be95c7c0d23d87c0c76ca7bb4f0b37b8c09027b613f127b10ef017ae098ff7a9a169f
  | 5, 11 => 0x95f60e6695f2c4f69593b9e095687061952d84f89526b554949861fc945f04c89445a31494279a9f93ff338893a8539f93984f599387f31393070dd892f8097f92eefa8692b72fbd92aa26149271bf4691f1649d91d02bb991ba8a6f9193c3f3917e448691412379912de1e0912be68e90fcb8e990f4a3c28fdcf22c8f8cb1c58f6eaea38f561fcd8f2514528ef934e88ee7445a8e5fd7478e3a4d458e24b6c48e03bf888d9c7ce88d97146f8d827fa68d7d9de38c6f8f308c6bdf208c4b73028c17a3398c0609688be34d9f8bcca44d8b8670258b4b25398b263dd18ae4e4b78a579df08a3645c78a0d662289e2b31789867d528921a23c891f5a358910ab35
  | 5, 12 => 0xa2eb1af9a2ddebdaa2cbfee0a2c2497ca2845312a22932f3a188d53da14033bda1226c62a07da0d49fcba0f19f5d440c9f4e51a19f3d0c1d9f28829d9f15bd259ed8210b9eccec0a9eb5cfe19e7a808a9e5296ee9de4668c9dc09a5c9d961f619d7d37fe9d6fc8f59d204a039cf62fec9ce8810a9c8f88b89c2b36049c0d54c89c03bd259bfdc6b89b947de49b5960639b349b979b0878569b0058059ab61b029aafbc649a9316049a6f9d909a6137be9a3543c19a11fa269979738a9970388c996f2f4d9941429c98c2252c987a539c98636bbf98594b8497eb23e597c23ce7979dde0e974fb823974c2a1a973574c8970ee745969ade5896460c619629fe66
  | 5, 13 => 0xaebf4213ae92b1f9ae1a0d34ade5756fadd09876adbea456adb1b80dad7dd02fad0896e6ace77e6dac7324b9ac62cd8fac425f7eac3dd80eabda6907aba6a522aba085baab45ece0ab45d6c8ab31f666aacff31eaa0b27dba9e9dfe3a9c271cda9a1f8a8a9348e2ea903b9cba8e76047a8dcee9ba8d7a505a8c1ce90a8860ce2a86ccb6ba86b4551a85e13bca85cfc8da8446454a7af5e17a7465b91a7402b2ea72ab8daa720c412a719dc19a712740ea6d91a4fa6cf7934a688a08aa675d4e4a6478dcca62ca264a5e78c65a5cab584a5c37552a5894032a4d755d0a4bd820da491c302a47080cba46cdf88a43a1c3ba405b46ea3c564fca37fa95fa34c049a
  | 5, 14 => 0xbc0d4457bb6ad10abb3aff1fbaf6df54baed8d9bbae1668cbadbcd1abaa96c26baa918e2ba5e10acba544cd8ba12b838ba07fc03b9e5d7d3b9cb3344b9829e9cb8d98466b8b723fbb8b6a6f7b8749894b7e9bb8ab7c36885b78872f4b7177cb5b7112facb7040821b6e25393b678cda6b658326cb6149ba4b5a89f8cb547eb6db5058be7b4fdb552b4f3c0b6b4e42c5fb48fef3cb42661c8b41ceda0b3d2d00eb3b0f299b38e569bb3823ce9b367b997b33c7d7db321e34fb2f9fbd7b2d771ebb2ac420db2240c85b19c4d5cb184f7d2b0e408f7b0be4a35b057b1efb050c236b048edf1b04713a1b043c4f8b01d5eb6b00776ebafe7dc87af606eeeaf14b8df
  | 5, 15 => 0xc7f0881dc7af3e81c7a76919c7838ac0c7530b09c71c2625c709aed7c6e0ea3bc6d21beec6c34accc6b88296c6a9041ac60715a0c5cbebe2c59c8622c5938cacc52939c3c51487c6c4bce472c4684ca5c4573584c4310020c4300942c3d57869c3d0fd31c38f6332c341454ac315be7ac2f71cb6c2b25f50c290f99bc263bbf3c223ba82c215c942c20278d9c183ea12c1212a29c107291bc0a8c041c088d1e1c009e08fc003e921bfd040cabf8278e6bf2582a5bf17dff2bf176e63bf0941aabee3e1bebe934fb4be5058a7be4b8b82be0f36eabd83bb92bd40b63ebd1e8435bcf0cd09bcd035f3bcc6e9c0bcbad3a3bcb08486bcb0761dbc42098bbc2a6125
  | 5, 16 => 0xd3b30d2cd3988779d369c5ffd350b339d329128ad3011eefd2edb26cd2ed4bbbd2a19f05d28e64c0d28779c3d2534c70d1f93d7fd1f07087d170c263d1348cf6d103f68dd0fec72ed0fd980cd0d10b43d08b30cbd08068e4d01d21abcfeff665cf8d7f52cf85801dcf76f4dacf3c2a5fcf257720ceef3b3ece9abd74ce2d2e4bcd4d26edcd380d04cd02d997ccee41b1ccd0570bcc9b7c2ecc679555cc3a7a0ecbf93cb1cbd6fda2cbcb2035cb76f57ecb4ff939cb222afccafefe2acabd5f0aca28ab72ca118b63c9f908a1c9bf36f0c9723bc0c95da465c9295d2bc90bced1c8d6c0e0c8d52008c8ab33dbc896380dc857506ec83637e1c801446dc7f3b449
  | 5, 17 => 0xe0015e6edfebb1c3dfde4527dfb2d70adf8e6396df7f6183df3e982ddf31e557defb1a20de890361de711e67de3924a1ddee4a8cddecb329ddc8565add7a362cdc94a494dc509933dc078996dbbfc9c3db8c67d2db8b834bdb23374cdb174cbadb0ba4e8db087b98daee34e6da9d7548da6c1550da61fc46da55f6b8da45ffc3d9fc28ebd9ecb7c5d9984439d8c924fbd8af0c8ed8997d34d884918bd83963c8d833f3e3d7a7ff4bd794942dd7867616d7806947d73c4d82d7091c67d6a68302d695115ed6871de9d681da97d62dfe99d62a9b16d61aff2cd617b895d5f18e7cd5c70b38d5620d4dd5218509d4b4dbd7d46b393dd428ccabd40922fdd3db3681
  | 5, 18 => 0xeacc4eb5ea74cc9cea5ce961ea58f01aea1769f3ea1491f6e9eff5dce9c08290e9814875e970e734e90e92ede8ee5800e8d128a0e8ac5fd4e8863f7ee87c7247e82637aae8194f49e7d46da2e7bcde6ae79a75afe754bd06e7395fb1e7250ec4e6dc491ce6ae5d5de6a3e1f4e6742d63e63bd0bee5c296c6e5bf5f27e59f57d4e54b2cabe511ece9e4c5bc9de4abdb97e4ab34e7e37aaf6be35a60bbe3597717e305bb18e2bf38f0e29091b2e2732dc8e25fbd7fe257233ae235a5a9e2044deee1f565bfe1a55fc4e19ee6d7e1971ddfe17507c2e16d968be12d3c39e12b4448e11ef245e0f0fd7ae0d52f85e0b4b003e077b685e0580566e04faf61e03dd0ed
  | 5, 19 => 0xf58488e9f55b3fc5f55a79e4f54d9ea7f51b0d51f50128d5f4ad7734f485e610f47beec4f44a1176f4289207f38dfe05f38cd58bf38566fef3404aecf32be446f32330cff2ef1263f2ecd598f2d60a2cf2cc031ff2a9ca3cf20eb813f1f93bbbf1c8d2f0f1c3136bf18fefa8f16c68b5f10f06fef0fdf4d9f0defd91f0b9d819f037184ef0310809f01b7901f006a9ecf0026914efeca372efcc3f19ef924ed6ef5b5839ef4a3ae5ef324156eeafbebbee484ac1ee4595b0edaed38ded6d0efeed6b54d6ed0e55c7ecf0a546ece57c22ecbb064bec993de7ec48cb62ec1fc9b0ec04062debedbbdfeb873186eb735b7feb60b92eeb4e4d33eb15121beaead4af
  | 5, 20 => 0xffef6679ffeae9d9ffcc6252ffa004abff995fd2ff6b3f2fff63f199ff549f7cff37de0cfee8feb7fe954d16fe8c1ab1fe59c2c2fe3526a8fe182bdcfe11f7aefe08e54afdf889b6fdc28486fdae5dfbfd34b6c1fd2716bcfcd77fedfccee7e3fccb5bb4fc9d3e49fc662db1fc24eccafc020f36fb9f9078fb7326b3fb3bb51ffb0411dcfab00132fa81018afa667169fa4e3850fa2bfcc5f9c84bc8f9bf80b7f97d1e85f95d7ec7f95285f0f95062c4f945cee0f91bf32bf8b8da71f7e8d76ff7b07101f7142d35f70f7feff70469bcf6d32e34f6849336f6561caff633852ff61e1f9cf61a6ac5f609a54af60545d0f5d4f9ecf5d240b5f5ba388e
  | 6, 0 => 0x16f4bd9116be2ba416a993be15ec7f3214d5f4d614ba503714b33fef13d2224a13b45aae137a88fd1318f67212e1e07c12718a3412518a1a11f189ee11bc967a1162bb261135bc0111228fcc110e5d16108d6dfb107e9cd91073d4a3106456270f1d4f220f13f97e0ee46b7e0e239eb20cfc97570cf752210cb26ec30c6db15d0c1f0e000bf5a1cd0bdda9100bdc7fa30bbdcae60b8506bb0b657f9e0ac395b80a5f18750a4423ee08f2a80008a9cc26089f33cb084bb7c307ca88f706fc084b06ac1f16068b880005fd5b9805c16e2804971f27040f9ee503ce0a4503b9e4ca030a85b50143c50100d2cec200bf5a2e00ab1040009da5a0006d3fd300472e26
  | 6, 1 => 0x2b832bec2b7f50912b60b1d12b5fcebb2b5a38e42b3059cf2b2bdc5c2ada44522aac4f872a9081922a7002102a0b016e29c0cf4729a703d029999734293ab39028f9ea3a28b66c2d28562fd12844556e27f476ae2783a8672769a896271c0af92710a2c326e78aef25f1c52f25449d5a24de89592458c755243361de2427675d241d4e53241148c5233e2fb22335a38b22e70b5822847708224712a0216e0155216351582151742e20c46e742061d50f2050636b20426ff6203d2ca42012dee11fe5ed231fd30aa21face0891f75dcc81f2268931e268b4a1dc4750a1d96888e1d2c03951babc2941abf489a1ab8ea191a8c5d501a3bbaf1184038d5173a1fc5
  | 6, 2 => 0x40cf7f4240cad1fc3fcbe0843faa0f863f904bf93f3fdaf63f39a0f53f08f0b43f0870cd3ee009b63e3740d13e1787fc3e0563833c87552c3bca0a203bb48dc83b4b41b53ae7d0a73aca590b3a90ed8d3a2c9a133a1201cd3907abd038ed93633882791f3800e7bd37f376e33751054e3747a33c3728610b3726a6e3369da7503692e3203542839334ee3c5033cfe40333ab47e9337bd49d33645858331a168c3317e3ce32f0feb832dbd398328c7aad3237c45431e189b731d4a156317830773155c7bc30da0ebd30d0e92330cbe07c3058c065302f7f702ff722cb2f7ab1342f3f17542f2a78ea2e672da42e5ce8c32d15b2c82c7a8afd2c224c902be9b853
  | 6, 3 => 0x54d31b0054ba75995404d90853d9c15753cb1d3b534c1b7f52d4c1bf5283cb5c51940cc750c8629350b4682e507949fc5040efe94f161cee4eaf84f14e81372a4def34be4dbd02604dacd50e4c2c42b44c06b8254bc5b85b4b4314be4b0e66dc4a9d762e4a5318cb4a3abaf44a1de24b49f6935349f314bd49cca10649aa6efd49a63be64926913c490ff18948f3301948509f2348476cbe4844a42a47fb653f47cd49bb4769b00847262b3a470a126f46e4935346e268c9468a39f0467a5793455ae285453133a9445a49b84421c37643839dd5437ad2c4435117054318d0d442fdbfc542d74538425fb333425f623e41b38e9741a393f9416bc30e41399834
  | 6, 4 => 0x6a154a5669c4b7ec69312ed568d3848067e78b16672bcafc6654e5d36645b3a5662d86e866077b5565440bea648dba396424cfef6403955063f86b9f62ab791062167bf361ae995461959945613ba4616104fc9760fcd2e260f571d260e091e0608d6d446059882c6058469f605073745fa7d13f5f7e42475f7664e15f634dc05ea5d7675e32b7215e23e5ff5e11d1d25e099f4d5d1606c25cf912485c9d32895c5e339a5c49674a5bde174d5bc4df255b419de15b1c856a5acdc93c5aa1e07d5a9fccc95a57b7e95a2630c359fe078c598f40cb58f343c758c48c9857eef7d656b6aa0b56a42bcf565c8c9456447cf15637f07a5597d1b0558c69a554ebfe09
  | 6, 5 => 0x8402cd1183cd53da83a9fb29831d3b79831a15d582859975823479d081e9f29581e036f781752d298115ff06804e352d800c08e37fb4639d7f29db1a7f1d799d7ed86a567df19bd27d9c6bf17d7559a37d483bb77c88d2687c70acdb7c4e6ee57c12c6ab7b3afd9f7b301d977b10ef017ae1cc027a3e34e0793b922178ed8fab78e5caf778d5a2f578247a4177c869c37778a69a7733446677161f99765bb553762b060775a50a60758f919875033b5d734110bf73206751720dae277202970771b2f21c7189da487147ddb06fde726c6fbc80dc6efccbdb6e69b79a6e67fb316dd7f2e46d2c97716c72d7106c3428a26c1b06786bdd55766bd916aa6a7a24be
  | 6, 6 => 0x99cf20bc99a208f79979738a9949cbf999330d2b98c0fff49831b2f1978f8c2396d76d9f96d169f596a2744c966807b495fd810195267c5e94f982ed94f7acee94f5682494f0857b94c9b8e9945f04c894279a9f93ff338893dd017f93d864889387f31393566aa39306df0193002bab929db4989274261d91201bea911ca6ec900c538b8f68ffbf8da00f1e8d5e72bd8c60d3658c55ddf08c2ce74c8c2983ba8c283f288bbdd7668bbcd1228b5ee6068b5e8acf8af4ea418a0d662289dbf04e89b7e9ab899b077d896d46be88a54dd587d0b47b879233e5871a62ca868fea9e8654e00085f012f58583242f8533794e851cbea084b43a9184a986b684941f58
  | 6, 7 => 0xb5caf07ab4f3c0b6b4368c92b3f83c3eb38e569bb17d5d6cb0e408f7b07b80feb01eb719b01037e0afa94676ae9abaf8adeb8e97adbee75dad8192d2ad78ba00ad4d1a65abd1ce00abadfb45aba085baab4cedb1aaca9169aab824efaa427bafaa18b43aaa0b27dba98c50e3a9578f43a9399454a86b4551a68066a6a659fc6ba5e78c65a547fd17a50cd2f3a4a056e5a49b422ba33d1ad6a33b3f73a2daddbea2cbfee0a291472fa264a4c8a2421a9da228bd1ea1e21acea1781f09a1537116a05598a79fa82ea49f5cc4f29f58456f9f47bbb29f3d0c1d9f15bd259e7a808a9e0dbd169dcdfd5f9d6fc8f59cc9eb919c03bd259b13b0519ab8b7ce9a5088a2
  | 6, 8 => 0xcd974070cd5739facd44cd80cc576b08cbc63ce5cb222afccaf3b50fcaae8294ca56b2f6c927175ac9202378c74e1866c730abb0c71353fdc6d21beec6a9041ac6936ca8c5475b0fc4cc410ec4421c25c34a5386c2f71cb6c25502c8c21af5f3c216fef1c200fca8c1d46443c13b59b7c11f18b5c0cd5560c0913df2c003e921bfbcc91cbf8b44f0bf569422bf1e0518bee3e1bebe5058a7bdc2b6aabdc03678bdb3e450bd27e8bbbd1e4c92bc2d8309bc1b571dbb8024b6bb1d02e4baed8d9bba07fc03b9cdc7a0b9586fefb917a88ab8bf053ab8b91c13b8b0067bb7f033fdb7604e59b756617ab74b3e38b74203acb6d677fbb6bd55d1b645ef01b6149ba4
  | 6, 9 => 0xe2bf38f0e27d7739e26f020fe235a5a9e1933521e17d8ef4e17507c2e173b94ee12d3c39e1077c27e0015e6edefb1a20deee27ecde00f521ddf8b9fcdde2ecacddba8595ddb835e9ddb3e078dd53a166dcaa4c93dc657821dc2d1153dbacb6aadb8b834bdb4f75d6db44c7a0db399693db0cbae0dafbf2fedab80af6da0b4f18d9984439d9042f2cd8e0665fd8d80e0bd8c924fbd8b486f5d8af0c8ed89a3367d7091c67d6ca8e81d66026bfd62ae13dd541c232d5067746d4d32304d4a036c4d4823c91d3c8b82fd2d8c274d2cbfd42d29ce071d1fce127d1f93d7fd1729d00d14559c6d04b8feecfab6502cf764727cf3c2a5fcf14380cce5e7691cdf37e53
  | 6, 10 => 0xf78bea83f76d0a1af6dedd7af6a2d07af65560c0f62e76c6f5ef3d0af5013eedf50128d5f4ad7734f48b452bf47beec4f4662174f43dba5df2efe03bf2bf0bd8f2a2b254f226975ef2184e9af101ad9ef0e60ae7f0cdc61bf03126f1f002dfd9f0026914efe7f471efa6e514ef860791ee4d150fee2bd2d8edf56e48ed80b709eced04d8ec993de7ec8750edec846a27ec1a6e62ebedbbdfeb873186eb734685eaddbe6fea4becf7ea1491f6e9bd5441e909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e7bcde6ae758e99fe6cbbc2ce6a3e1f4e64adac5e63bd0bee62e99cae5e68811e5c8a6d5e5bf0f32e4f2d7fbe4bbaa12e4716d0fe3b4f0e8e334c597
  | 6, 11 => 0xffe9bb3bffc22430ff7b92f2ff63f199ff37de0cfdb58106fcf7cf8afcd77fedfc4243fafbdf5e92fb9f9078fb643083fb579f69fa9f5b04fa2bfcc5fa0265aef9bf80b7f9b7fa5ff9771726f91bc0fbf8d00aecf85d6e15f7d55f41f7b07101
  | 7, 0 => 0xfa9f5b04f4ad7734f226975eec8750ede8f85e2ae5bf0f32e334c597e12d3c39ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efaa0b27dba93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe0949cca106455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 8, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000000000000011111111000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 1 => 0x11110000111100000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000eeeeeeee
  | 0, 2 => 0xcccccccccccc0000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000000044440000444400000000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000222200002222
  | 0, 3 => 0xffff0000ffff0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000eeeeeeeeeeee0000000000000000000000000000000000000000000000000000eeee0000eeee
  | 0, 4 => 0xaaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aa00aaaaaaaaaa00000000000000000000000000000000000000000000000000aa00aa00aa00aa000000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000011001100110011000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000000ffffffffffff
  | 0, 5 => 0xf000f0f0f0f0f000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000eeeeee00eeeeee00000000000000000000000000000000000000000000000000ee00eeeeeeeeee00000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000cc00cccccccccc00000000000000000000000000000000000000000000000000cc00cc00cc00cc
  | 0, 6 => 0xffffff00ffffff00000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000ff00ffffffffff00000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff0000ffff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f0f000f0f0f0
  | 0, 7 => 0xc0c0c0ccccccccc0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000a0aaaaa0a0aaaaa0000000000000000000000000000000000000000000000000a0a0a0aaaaaaaaa0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000050505050505050500000000000000000000000000000000000000000000000003030303030303030000000000000000000000000000000000000000000000000101010101010101
  | 0, 8 => 0xf0f00000f0f00000000000000000000000000000000000000000000000000000f00ff000f00ff000000000000000000000000000000000000000000000000000f000f00ff00ff000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000e0eeeee0e0eeeee0000000000000000000000000000000000000000000000000e0e0e0eeeeeeeee0000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000c0ccccc0c0ccccc
  | 0, 9 => 0x10101010101010100000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000f0fffff0f0fffff0000000000000000000000000000000000000000000000000f0fffff000000000000000000000000000000000000000000000000000000000f0f0f0fffffffff0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0000ffff0000
  | 0, 10 => 0x11111111ffffffff0000000000000000000000000000000000000000000000001111111111111111000000000000000000000000000000000000000000000000111111110000000000000000000000000000000000000000000000000000000011110000ffff0000000000000000000000000000000000000000000000000000111100001111000000000000000000000000000000000000000000000000000011001100ff00ff00000000000000000000000000000000000000000000000000110011001100110000000000000000000000000000000000000000000000000010101010f0f0f0f0
  | 0, 11 => 0x22aa22aa22aa22aa0000000000000000000000000000000000000000000000002222eeee2222eeee0000000000000000000000000000000000000000000000002222aaaa2222aaaa00000000000000000000000000000000000000000000000022222222aaaaaaaa00000000000000000000000000000000000000000000000022222222222222220000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f00000000000000000000000000000000000000000000000011ff11ff11ff11ff0000000000000000000000000000000000000000000000001111ffff1111ffff
  | 0, 12 => 0x333322223333222200000000000000000000000000000000000000000000000033330000ffff0000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000000033003300ff00ff00000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000030303030f0f0f0f000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000002a2a2a2a2a2a2a2a
  | 0, 13 => 0x44444444cccccccc00000000000000000000000000000000000000000000000044444444444444440000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f00000000000000000000000000000000000000000000000033ff33ff33ff33ff0000000000000000000000000000000000000000000000003333ffff3333ffff00000000000000000000000000000000000000000000000033333333ffffffff00000000000000000000000000000000000000000000000033333333333333330000000000000000000000000000000000000000000000003333333300000000
  | 0, 14 => 0x55005500ff00ff00000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000050505050f0f0f0f000000000000000000000000000000000000000000000000050505050505050500000000000000000000000000000000000000000000000004c4c4c4c4c4c4c4c00000000000000000000000000000000000000000000000044cc44cc44cc44cc0000000000000000000000000000000000000000000000004444eeee4444eeee0000000000000000000000000000000000000000000000004444cccc4444cccc
  | 0, 15 => 0x55ff55ff55ff55ff0000000000000000000000000000000000000000000000005555ffff5555ffff00000000000000000000000000000000000000000000000055555555ffffffff00000000000000000000000000000000000000000000000055555555555555550000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000555544445555444400000000000000000000000000000000000000000000000055550000ffff00000000000000000000000000000000000000000000000000005555000055550000
  | 1, 0 => 0x88888888888888880000000000000000000000000000000000000000000000008888888800000000000000000000000000000000000000000000000000000000888800008888000000000000000000000000000000000000000000000000000088008800880088000000000000000000000000000000000000000000000000008080808080808080000000000000000000000000000000000000000000000000777777777777777700000000000000000000000000000000000000000000000066666666666666660000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f
  | 1, 1 => 0xa0aaa0aaa0aaa0aa000000000000000000000000000000000000000000000000a0a0aaaaa0a0aaaa000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000a000a000a000a0000000000000000000000000000000000000000000000000008888cccc8888cccc0000000000000000000000000000000000000000000000008888aaaa8888aaaa
  | 1, 2 => 0xaa22aa22aa22aa22000000000000000000000000000000000000000000000000aa0aaa0aaa0aaa0a000000000000000000000000000000000000000000000000aa00aaaaaa00aaaa000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000a2a2a2a2a2a2a2a2
  | 1, 3 => 0xaaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000aaaa2222aaaa2222000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000aa88aa88aa88aa88
  | 1, 4 => 0xaaaaaaaaaa00aa00000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000aaaaaaaaa000a000000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000aaaaaaaa22222222000000000000000000000000000000000000000000000000aaaaaaaa0000aaaa000000000000000000000000000000000000000000000000aaaaaaaa00000000
  | 1, 5 => 0xaaaaaaaaafafafaf000000000000000000000000000000000000000000000000aaaaaaaaaaffaaff000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000aaaaaaaaaa88aa88
  | 1, 6 => 0xaaeeaaeeeeeeeeee000000000000000000000000000000000000000000000000aaeeaaeeaaeeaaee000000000000000000000000000000000000000000000000aaaaffffaaaaffff000000000000000000000000000000000000000000000000aaaaeeeeeeeeeeee000000000000000000000000000000000000000000000000aaaaeeeeaaaaeeee000000000000000000000000000000000000000000000000aaaaaaaaffffffff000000000000000000000000000000000000000000000000aaaaaaaaffffaaaa000000000000000000000000000000000000000000000000aaaaaaaaeeeeeeee
  | 1, 7 => 0xafaaafaaafaaafaa000000000000000000000000000000000000000000000000aeaeeeeeaeaeeeee000000000000000000000000000000000000000000000000aeaeaeaeeeeeeeee000000000000000000000000000000000000000000000000aeaeaeaeaeaeaeae000000000000000000000000000000000000000000000000aaffaaffaaffaaff000000000000000000000000000000000000000000000000aaffaaaaaaffaaaa000000000000000000000000000000000000000000000000aafaaafaaafaaafa000000000000000000000000000000000000000000000000aaeeeeeeaaeeeeee
  | 1, 8 => 0xc0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000bbbbaaaabbbbaaaa000000000000000000000000000000000000000000000000afafafafafafafaf000000000000000000000000000000000000000000000000afafaaaaafafaaaa
  | 1, 9 => 0xcc00cccccc00cccc000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000c4c4c4c4c4c4c4c4000000000000000000000000000000000000000000000000c0ccc0ccc0ccc0cc000000000000000000000000000000000000000000000000c0c0ccccc0c0cccc
  | 1, 10 => 0xcccc8888cccc8888000000000000000000000000000000000000000000000000cccc4444cccc4444000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000cc44cc44cc44cc44000000000000000000000000000000000000000000000000cc0ccc0ccc0ccc0c
  | 1, 11 => 0xccccccccc0c0c0c0000000000000000000000000000000000000000000000000ccccccccc000c000000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000cccccccc44444444000000000000000000000000000000000000000000000000cccccccc0000cccc000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0
  | 1, 12 => 0xcccccccccccccccc000000000000000000000000000000000000000000000000cccccccccccccc00000000000000000000000000000000000000000000000000ccccccccccccc0c0000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000ccccccccccc0ccc0000000000000000000000000000000000000000000000000cccccccccc88cc88000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000ccccccccc8c8c8c8
  | 1, 13 => 0xccccffffccccffff000000000000000000000000000000000000000000000000cccceeeeeeeeeeee000000000000000000000000000000000000000000000000cccceeeecccceeee000000000000000000000000000000000000000000000000ccccccccffffffff000000000000000000000000000000000000000000000000ccccccccffffcccc000000000000000000000000000000000000000000000000cccccccceeeeeeee000000000000000000000000000000000000000000000000cccccccccfcfcfcf000000000000000000000000000000000000000000000000ccccccccccffccff
  | 1, 14 => 0xcecececeeeeeeeee000000000000000000000000000000000000000000000000cececececececece000000000000000000000000000000000000000000000000ccffccffccffccff000000000000000000000000000000000000000000000000ccffccccccffcccc000000000000000000000000000000000000000000000000ccfcccfcccfcccfc000000000000000000000000000000000000000000000000cceeeeeecceeeeee000000000000000000000000000000000000000000000000cceecceeeeeeeeee000000000000000000000000000000000000000000000000cceecceecceeccee
  | 1, 15 => 0xe0e00000e0e00000000000000000000000000000000000000000000000000000e000e000e000e000000000000000000000000000000000000000000000000000dddddddddddddddd000000000000000000000000000000000000000000000000ddddccccddddcccc000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf000000000000000000000000000000000000000000000000cfcfcccccfcfcccc000000000000000000000000000000000000000000000000cfcccfcccfcccfcc000000000000000000000000000000000000000000000000ceceeeeececeeeee
  | 2, 0 => 0xeaeaeaeaaaaaaaaa000000000000000000000000000000000000000000000000eaeaaaaaeaeaaaaa000000000000000000000000000000000000000000000000eaaaeaaaeaaaeaaa000000000000000000000000000000000000000000000000e0f0e0f0e0f0e0f0000000000000000000000000000000000000000000000000e0eee0eee0eee0ee000000000000000000000000000000000000000000000000e0e0eeeee0e0eeee000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000e0e0e0e000000000
  | 2, 1 => 0xececeeeeececeeee000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000ececececcccccccc000000000000000000000000000000000000000000000000ececccccececcccc000000000000000000000000000000000000000000000000eccceccceccceccc000000000000000000000000000000000000000000000000eaeeeaeeeaeeeaee000000000000000000000000000000000000000000000000eaeaeeeeeaeaeeee000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea
  | 2, 2 => 0xeeaaeeaaaaaaaaaa000000000000000000000000000000000000000000000000eeaaaaaaeeaaaaaa000000000000000000000000000000000000000000000000ee0eee0eee0eee0e000000000000000000000000000000000000000000000000ee00eeeeee00eeee000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000ee00ee0000000000000000000000000000000000000000000000000000000000ee000000ee000000000000000000000000000000000000000000000000000000eceeeceeeceeecee
  | 2, 3 => 0xeeceeeceeeceeece000000000000000000000000000000000000000000000000eecceeeeeecceeee000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000eecceecccccccccc000000000000000000000000000000000000000000000000eecccccceecccccc000000000000000000000000000000000000000000000000eeaeeeaeeeaeeeae000000000000000000000000000000000000000000000000eeaaeeeeeeaaeeee000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa
  | 2, 4 => 0xeeeecccccccccccc000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000eeeeaaaaaaaaaaaa000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000eeee000000000000000000000000000000000000000000000000000000000000eeeceeeceeeceeec000000000000000000000000000000000000000000000000eeeaeeeaeeeaeeea000000000000000000000000000000000000000000000000eee0eee0eee0eee0
  | 2, 5 => 0xeeeeeeee00000000000000000000000000000000000000000000000000000000eeeeeecceeeeeecc000000000000000000000000000000000000000000000000eeeeeeaaeeeeeeaa000000000000000000000000000000000000000000000000eeeeee00eeeeee00000000000000000000000000000000000000000000000000eeeeececeeeeecec000000000000000000000000000000000000000000000000eeeeeaeaeeeeeaea000000000000000000000000000000000000000000000000eeeee0e0eeeee0e0000000000000000000000000000000000000000000000000eeeecccceeeecccc
  | 2, 6 => 0xeeeeeeeeeaaaeaaa000000000000000000000000000000000000000000000000eeeeeeeee0e0e0e0000000000000000000000000000000000000000000000000eeeeeeeee000e000000000000000000000000000000000000000000000000000eeeeeeeecccceeee000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000eeeeeeeeaaaaeeee000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000eeeeeeee0000eeee
  | 2, 7 => 0xeeeeeeeeeeeaeeea000000000000000000000000000000000000000000000000eeeeeeeeeee0eee0000000000000000000000000000000000000000000000000eeeeeeeeeecceecc000000000000000000000000000000000000000000000000eeeeeeeeeeaaeeaa000000000000000000000000000000000000000000000000eeeeeeeeee00ee00000000000000000000000000000000000000000000000000eeeeeeeeecececec000000000000000000000000000000000000000000000000eeeeeeeeeccceccc000000000000000000000000000000000000000000000000eeeeeeeeeaeaeaea
  | 2, 8 => 0xeeeeeeeeeeeeee00000000000000000000000000000000000000000000000000eeeeeeeeeeeeecec000000000000000000000000000000000000000000000000eeeeeeeeeeeeeaea000000000000000000000000000000000000000000000000eeeeeeeeeeeee0e0000000000000000000000000000000000000000000000000eeeeeeeeeeeecccc000000000000000000000000000000000000000000000000eeeeeeeeeeeeaaaa000000000000000000000000000000000000000000000000eeeeeeeeeeee0000000000000000000000000000000000000000000000000000eeeeeeeeeeeceeec
  | 2, 9 => 0xeeeeffffeeeeffff000000000000000000000000000000000000000000000000eeeeeeeeffffffff000000000000000000000000000000000000000000000000eeeeeeeeffffeeee000000000000000000000000000000000000000000000000eeeeeeeeefefefef000000000000000000000000000000000000000000000000eeeeeeeeeeffeeff000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000eeeeeeeeeeeeeecc000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeaa
  | 2, 10 => 0xf0000000f0000000000000000000000000000000000000000000000000000000efefefefefefefef000000000000000000000000000000000000000000000000efefeeeeefefeeee000000000000000000000000000000000000000000000000efeeefeeefeeefee000000000000000000000000000000000000000000000000ef00ef00ef00ef00000000000000000000000000000000000000000000000000eeffeeffeeffeeff000000000000000000000000000000000000000000000000eeffeeeeeeffeeee000000000000000000000000000000000000000000000000eefeeefeeefeeefe
  | 2, 11 => 0xf0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e0000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f000f00000000000
  | 2, 12 => 0xf0f0f0f0f000f000000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e0000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0
  | 2, 13 => 0xf1f0f1f0f1f0f1f0000000000000000000000000000000000000000000000000f0fff0fff0fff0ff000000000000000000000000000000000000000000000000f0f0fffff0f0ffff000000000000000000000000000000000000000000000000f0f0f0f0ffffffff000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000f0f0f0f0f0f0e0e0000000000000000000000000000000000000000000000000f0f0f0f0f0f00000
  | 2, 14 => 0xfaaafaaaaaaaaaaa000000000000000000000000000000000000000000000000faaaaaaafaaaaaaa000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000f8f8f8f8f0f0f0f0000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f1
  | 2, 15 => 0xfafaeaeafafaeaea000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000fafaaaaaaaaaaaaa000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000faf0faf0f0f0f0f0000000000000000000000000000000000000000000000000faf0f0f0faf0f0f0000000000000000000000000000000000000000000000000faaafaaafaaafaaa
  | 3, 0 => 0xfafafafafafafafa000000000000000000000000000000000000000000000000fafafafafafaaaaa000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000fafafafaeaeaeaea000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fafaf0f0f0f0f0f0
  | 3, 1 => 0xfcfc0000fcfc0000000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000fcf0fcf0f0f0f0f0000000000000000000000000000000000000000000000000fcf0f0f0fcf0f0f0000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000fcccfccccccccccc000000000000000000000000000000000000000000000000fcccccccfccccccc000000000000000000000000000000000000000000000000fc00fc00fc00fc00
  | 3, 2 => 0xfcfcfcfcecececec000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000fcfcf0f0f0f0f0f0000000000000000000000000000000000000000000000000fcfcececfcfcecec000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000fcfccccccccccccc
  | 3, 3 => 0xfef0f0f0fef0f0f0000000000000000000000000000000000000000000000000feeefeeefeeefeee000000000000000000000000000000000000000000000000feeefeeeeeeeeeee000000000000000000000000000000000000000000000000feeeeeeefeeeeeee000000000000000000000000000000000000000000000000fe00fe00fe00fe00000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000fcfcfcfcfcfccccc000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0
  | 3, 4 => 0xfefef0f0f0f0f0f0000000000000000000000000000000000000000000000000fefeeeeefefeeeee000000000000000000000000000000000000000000000000fefeeeeeeeeeeeee000000000000000000000000000000000000000000000000fefeccccfefecccc000000000000000000000000000000000000000000000000fefeaaaafefeaaaa000000000000000000000000000000000000000000000000fefe0000fefe0000000000000000000000000000000000000000000000000000fef0fef0fef0fef0000000000000000000000000000000000000000000000000fef0fef0f0f0f0f0
  | 3, 5 => 0xfefefefefefefefe000000000000000000000000000000000000000000000000fefefefefefeeeee000000000000000000000000000000000000000000000000fefefefef0f0f0f0000000000000000000000000000000000000000000000000fefefefeeeeeeeee000000000000000000000000000000000000000000000000fefefefecccccccc000000000000000000000000000000000000000000000000fefefefeaaaaaaaa000000000000000000000000000000000000000000000000fefefefe00000000000000000000000000000000000000000000000000000000fefef0f0fefef0f0
  | 3, 6 => 0xff00ff00aa00aa00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ff00ee00ff00ee00000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ff00000000000000
  | 3, 7 => 0xff00ff00ffffffff000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00ff00f000000000000000000000000000000000000000000000000000ff00ff00ff00ee00000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000ff00ff00ee00ee00000000000000000000000000000000000000000000000000ff00ff00cc00cc00
  | 3, 8 => 0xff88ff88ff88ff88000000000000000000000000000000000000000000000000ff88ff88ff00ff00000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000ff11ff11ff11ff11000000000000000000000000000000000000000000000000ff10ff10ff10ff10000000000000000000000000000000000000000000000000ff0fff0fff0fff0f000000000000000000000000000000000000000000000000ff00ffffff00ffff
  | 3, 9 => 0xffaaff00ff00ff00000000000000000000000000000000000000000000000000ffaaeeaaffaaeeaa000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ffa0ffa0ff00ff00000000000000000000000000000000000000000000000000ffa0ff00ffa0ff00
  | 3, 10 => 0xffc0ff00ffc0ff00000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffaaffaaffaaaaaa000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000ffaaffaaeeaaeeaa000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffaaff00ffaaff00
  | 3, 11 => 0xffccff00ffccff00000000000000000000000000000000000000000000000000ffccff00ff00ff00000000000000000000000000000000000000000000000000ffcceeccffcceecc000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000ffcccccccccccccc000000000000000000000000000000000000000000000000ffcc0000ffcc0000000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffc0ffc0ff00ff00
  | 3, 12 => 0xffe0ffe0ff00ff00000000000000000000000000000000000000000000000000ffe0ff00ffe0ff00000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000ffccffccffcccccc000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000ffccffcceecceecc000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffccffcc00000000
  | 3, 13 => 0xffeeff00ffeeff00000000000000000000000000000000000000000000000000ffeeff00ff00ff00000000000000000000000000000000000000000000000000ffeeeeeeffeeeeee000000000000000000000000000000000000000000000000ffeeeeeeeeeeeeee000000000000000000000000000000000000000000000000ffeeccccffeecccc000000000000000000000000000000000000000000000000ffeeaaaaffeeaaaa000000000000000000000000000000000000000000000000ffee0000ffee0000000000000000000000000000000000000000000000000000ffe0ffe0ffe0ffe0
  | 3, 14 => 0xfff00000fff00000000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffeeffeeffeeeeee000000000000000000000000000000000000000000000000ffeeffeeff00ff00000000000000000000000000000000000000000000000000ffeeffeeeeeeeeee000000000000000000000000000000000000000000000000ffeeffeecccccccc000000000000000000000000000000000000000000000000ffeeffeeaaaaaaaa000000000000000000000000000000000000000000000000ffeeffee00000000
  | 3, 15 => 0xfff0fff0fff0f0f0000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000fff0ff00ff00ff00000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000fff0f0f0f0f0f0f0
  | 4, 0 => 0xfffcccccfffccccc000000000000000000000000000000000000000000000000fffafffafffafffa000000000000000000000000000000000000000000000000fffafffaff00ff00000000000000000000000000000000000000000000000000fffafffaf0f0f0f0000000000000000000000000000000000000000000000000fffafffaaaaaaaaa000000000000000000000000000000000000000000000000fffaaaaafffaaaaa000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0fff0fff0ff00
  | 4, 1 => 0xfffefffeff00ff00000000000000000000000000000000000000000000000000fffefffef0f0f0f0000000000000000000000000000000000000000000000000fffefffeeeeeeeee000000000000000000000000000000000000000000000000fffeeeeefffeeeee000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000fffcfffcff00ff00000000000000000000000000000000000000000000000000fffcfffcf0f0f0f0000000000000000000000000000000000000000000000000fffcfffccccccccc
  | 4, 2 => 0xffff0000fff00000000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000ffff0000eeee0000000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fffefffefffefffe
  | 4, 3 => 0xffff4444ffff4444000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000ffff2222ffff2222000000000000000000000000000000000000000000000000ffff1111ffff1111000000000000000000000000000000000000000000000000ffff0f0fffff0f0f000000000000000000000000000000000000000000000000ffff00ffffff00ff000000000000000000000000000000000000000000000000ffff0000ffffffff000000000000000000000000000000000000000000000000ffff0000ffff0000
  | 4, 4 => 0xffffaa00ffffaa00000000000000000000000000000000000000000000000000ffffaa00ffff0000000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffffa0a0ffff0000000000000000000000000000000000000000000000000000ffffa000ffffa000000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000ffff8888ffff0000000000000000000000000000000000000000000000000000ffff5555ffff5555
  | 4, 5 => 0xffffaaaaffff0000000000000000000000000000000000000000000000000000ffffaaaaffaaaaaa000000000000000000000000000000000000000000000000ffffaaaaff00aa00000000000000000000000000000000000000000000000000ffffaaaafafaaaaa000000000000000000000000000000000000000000000000ffffaaaaf0f0a0a0000000000000000000000000000000000000000000000000ffffaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffffaaaa00000000
  | 4, 6 => 0xffffcc00ffff0000000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffc0c0ffff0000000000000000000000000000000000000000000000000000ffffc000ffffc000000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffaaaaffffaa00000000000000000000000000000000000000000000000000ffffaaaaffffa0a0000000000000000000000000000000000000000000000000ffffaaaaffffa000
  | 4, 7 => 0xffffccccffcccccc000000000000000000000000000000000000000000000000ffffccccff00cc00000000000000000000000000000000000000000000000000ffffccccfcfccccc000000000000000000000000000000000000000000000000ffffccccf0f0c0c0000000000000000000000000000000000000000000000000ffffcccceeeecccc000000000000000000000000000000000000000000000000ffffcccccccccccc000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffffcc00ffffcc00
  | 4, 8 => 0xffffe0e0ffffe0e0000000000000000000000000000000000000000000000000ffffe0e0ffff0000000000000000000000000000000000000000000000000000ffffe000ffffe000000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000ffffccccffffcc00000000000000000000000000000000000000000000000000ffffccccffffc0c0000000000000000000000000000000000000000000000000ffffccccffffc000000000000000000000000000000000000000000000000000ffffccccffff0000
  | 4, 9 => 0xffffeeeeaaaaaaaa000000000000000000000000000000000000000000000000ffffeeee00000000000000000000000000000000000000000000000000000000ffffeeccffffeecc000000000000000000000000000000000000000000000000ffffeeaaffffeeaa000000000000000000000000000000000000000000000000ffffee00ffffee00000000000000000000000000000000000000000000000000ffffee00ffff0000000000000000000000000000000000000000000000000000ffffececffffecec000000000000000000000000000000000000000000000000ffffeaeaffffeaea
  | 4, 10 => 0xffffeeeeffaaeeaa000000000000000000000000000000000000000000000000ffffeeeeff00ee00000000000000000000000000000000000000000000000000ffffeeeefefeeeee000000000000000000000000000000000000000000000000ffffeeeefcfcecec000000000000000000000000000000000000000000000000ffffeeeefafaeaea000000000000000000000000000000000000000000000000ffffeeeef0f0e0e0000000000000000000000000000000000000000000000000ffffeeeeeeeeeeee000000000000000000000000000000000000000000000000ffffeeeecccccccc
  | 4, 11 => 0xffffeeeeffffeaea000000000000000000000000000000000000000000000000ffffeeeeffffe0e0000000000000000000000000000000000000000000000000ffffeeeeffffe000000000000000000000000000000000000000000000000000ffffeeeeffffcccc000000000000000000000000000000000000000000000000ffffeeeeffffaaaa000000000000000000000000000000000000000000000000ffffeeeeffff0000000000000000000000000000000000000000000000000000ffffeeeeffeeeeee000000000000000000000000000000000000000000000000ffffeeeeffcceecc
  | 4, 12 => 0xfffff0f000000000000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000fffff000ffff0000000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000ffffeeeeffffeecc000000000000000000000000000000000000000000000000ffffeeeeffffeeaa000000000000000000000000000000000000000000000000ffffeeeeffffee00000000000000000000000000000000000000000000000000ffffeeeeffffecec
  | 4, 13 => 0xfffffafaffffaaaa000000000000000000000000000000000000000000000000fffffafaffff0000000000000000000000000000000000000000000000000000fffffafaf0f0f0f0000000000000000000000000000000000000000000000000fffffafaaaaaaaaa000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000fffff0f0fff0f0f0000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0
  | 4, 14 => 0xfffffefef0f0f0f0000000000000000000000000000000000000000000000000fffffefeeeeeeeee000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000fffffcfcffffcccc000000000000000000000000000000000000000000000000fffffcfcffff0000000000000000000000000000000000000000000000000000fffffcfcf0f0f0f0000000000000000000000000000000000000000000000000fffffcfccccccccc000000000000000000000000000000000000000000000000fffffafafffffafa
  | 4, 15 => 0xffffff00ffffff00000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000ffffff00fff0ff00000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fffffefefffffefe000000000000000000000000000000000000000000000000fffffefeffffeeee000000000000000000000000000000000000000000000000fffffefeffff0000
  | 5, 0 => 0xffffffccffff0000000000000000000000000000000000000000000000000000ffffffccff00ff00000000000000000000000000000000000000000000000000ffffffcccccccccc000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffffffaaffffaaaa000000000000000000000000000000000000000000000000ffffffaaffff0000000000000000000000000000000000000000000000000000ffffffaaff00ff00000000000000000000000000000000000000000000000000ffffffaaaaaaaaaa
  | 5, 1 => 0xfffffff0f0f0f0f0000000000000000000000000000000000000000000000000ffffffeeffffffee000000000000000000000000000000000000000000000000ffffffeeffffeeee000000000000000000000000000000000000000000000000ffffffeeffff0000000000000000000000000000000000000000000000000000ffffffeeff00ff00000000000000000000000000000000000000000000000000ffffffeeeeeeeeee000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000ffffffccffffcccc
  | 5, 2 => 0xffffffff11111111000000000000000000000000000000000000000000000000ffffffff0f0f0f0f000000000000000000000000000000000000000000000000ffffffff00ff00ff000000000000000000000000000000000000000000000000ffffffff0000ffff000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffff0ffff0000000000000000000000000000000000000000000000000000fffffff0ff00ff00
  | 5, 3 => 0xffffffffaa00aa00000000000000000000000000000000000000000000000000ffffffffaa000000000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000ffffffffa0a00000000000000000000000000000000000000000000000000000ffffffffa000a000000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000ffffffff33333333
  | 5, 4 => 0xffffffffcccc0000000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffffffffcc000000000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffffffffc0c00000000000000000000000000000000000000000000000000000ffffffffc000c000000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffffffaaaa0000
  | 5, 5 => 0xffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffffeeee0000000000000000000000000000000000000000000000000000ffffffffee00ee00000000000000000000000000000000000000000000000000ffffffffee000000000000000000000000000000000000000000000000000000ffffffffe0e0e0e0000000000000000000000000000000000000000000000000ffffffffe0e00000000000000000000000000000000000000000000000000000ffffffffe000e000000000000000000000000000000000000000000000000000ffffffffcccccccc
  | 5, 6 => 0xffffffffff000000000000000000000000000000000000000000000000000000fffffffffefefefe000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000fffffffff0000000
  | 5, 7 => 0xffffffffffffaaaa000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000fffffffffff00000000000000000000000000000000000000000000000000000ffffffffffeeffee000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000ffffffffff00ff00
  | 5, 8 => 0xffffffffffffff00000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000ffffffffffffeeee000000000000000000000000000000000000000000000000ffffffffffffcccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x293976013
  | 3, 0, 0 => 0xaf26b6f94a4a4e18805354afa726f94a4ade7f7e54a4ace799a9be4aae5a6f96b4afa7c5ad4a4afa68945be4a4e7f991f94ae27e5ad4a4ace916f94a4a4e5d6f96b4ace6a7f94a4afa905ad4a4ab6186f9ad4ace6a6f9ac4
  | 3, 0, 1 => 0xafa7c9456b4ae2915ad4a4abe187d1ad4afa77991be4aca6b7ed4a4afa7d5ad4a4afa696f94a4ace786f94a4ae27e7f54a4afa72991be4afa776f94a4ace6e6f94a4ace187f9ac4afa7c9916b4ae28d9f96b4ae27e9916b4
  | 3, 0, 2 => 0xa4e7f7e5ed4afa819916b4ae27e5ad3d4af27f5ad4a4af2646f96b4afa8b5ad4a4a4e66992014ae27e7cd6b4ae2187f5f34afa815ad4a4ab65a6f96b4ade7f7b56b4afa526f96b4ae2875ad4a4ace736f94a4afa7c9a14a4
  | 3, 0, 3 => 0xabe5a7d16b4ace6a991be4afa686f94a4aae187d16b4a4e458054a4afa8f6f94a4afa869916b4afa566f96b4ace6a6f94a4ae28c5ad4a4afa865ad4a4ace6a6f9384aa6188054a4abe5a6f9ad4ae2825ad4a4afa8b9916b4
  | 3, 0, 4 => 0xaca6b6f9a64ae27e5ad3c4ae27e5ad3b4ade7f9916b4ace6a6f93a4aca6b991be4afa6d991be4afa68991be4a4e6b7eda64ade7f5ad4a4aca6b6f94a4afa6d6f94a4a4e6b991fb4ace6a6f9364
  | 4, 0, 0 => 0xa4e186f96b535693991be5ac0b5afa64939be5ad693861be5ac2c5a4e69861be5296af969be5ad2f5ade187b5be5ad693861be5ad095ace187f9635296939ca64861be5a4e186f96b0b56c193a186f96b5a4e186f16b5296936f96b528665ade7f7356b39d6939de186f94a5
  | 4, 0, 1 => 0xa86187518539d693862015894a5a7a186f96b5296a5861be5ad4a5a4e7d8616b529693861be6b5135ace186f9825296939fdbb5ad4a5ace6a6f96b529693a31be5ad4a5ace6a6f8e72b5693861be528505a4e186f985475693991be5ad245ac2186f96b5296938bdbe6154a5
  | 4, 0, 2 => 0xa4e6686201529693861d45ad4a5a4e186f96b2e16bc911be5acad5a4e6b7ed5e5296aba4e186f9af5a4e186f99f529693992186f16b5a4e1878d985296939cdbe5ad4a5a4e186f96b5016bea3dbe39cad5a4dbe5ad4a1516939de64861be5a4e66912012b56be9f2295ace75
  | 4, 0, 3 => 0xa4e186f96b205693861cf5ad4a5a4e64851be5ad6bc861be5ad4a5afa2b6f96b39d6be9a1be5ad4a5afa686f8e72b5693861be6153a5a8a186f96b529400ae27e5ad4a4afa156f96b5296b89f96b39ca75afa7b6f96b529693861be6b96b5a4e66991be5ad6939adfb5f8e75
  | 4, 0, 4 => 0xa4e186f96b4ed693991f76f96b5afa6d6f8e72b56939fdf9734e75a4e186f96b3e1693861f45ad015afa116f96b5296938620e6f94a5a4e186f96b2cd693861f56f96b5a4e186f96b3b96b8a4e7e5ad4a5ace6a6f94a39d6b8a4e187f54a5002be9f16b529293861e65ad4a5
  | 4, 0, 5 => 0xa4e187d9b95ad693861be528625ace6a8cdbe39d6b79fd6b39cad5ae2187cdb65ad693861be6b54a5a4e64861d45ad693861d65ad3b5a4e216f96b529693919be5ad4a5aca6b6f96b5296939fdf75ad4a5aca6b6f8e72b5693861f97b5be5a4e186f96b4f16bea4e7c5ad4a5
  | 4, 0, 6 => 0xa4e187d16b44d6a9861be5ad4a5a4e186f96b40969386201528fe5a4e18841be405693861f45ad3b5a9a406f96b2b5693861be5ac5e5afa686f94a39d693901be6614a5aca6b6f97e39d6be8f9be5acad5a4e6b8cdfb39d6b29adbe5794a5a4e7c9a2185296939f2518616b5
  | 4, 0, 7 => 0xae2186d96b4f56b8861bb5ad4a5aca187ed6b52969394a186f96b5a4e186f96b4416939121d6f96b5a4e187516b475693861f46b54a5ace186f968529693861ec6f96b5a4e186f96b4e16938bdd45ad4a5afa64845be5ad6a8861e3660ad5a4e62861be5ad6939fdb15ad4a5
  | 4, 0, 8 => 0xa4e187d96b44d69398e186f96b5a4e186f96b4f96ada4e187d96b5a4e656f96b529693861f65ad3b5ade7f5ad4a39d69394e186f96b5a4e186f9ad4d9693992186f9ad5a4e2f6f96b439693861d85ad4a5aca6b6f94a39d693861be5ad145afa688cdbe39d6938620d6f96b5
  | 4, 0, 9 => 0xa4e60861be5ad693901e35ad4a5afa869116b2b56beace646f96b5a921878d6b2b5693a06185ad4a5a4e7f991b15ad693861be5ad445a4e186f94a4116b29ae336f8e75861be5ad4a131693861be5ad4a5a4e18831be5ad6be9b6336f8e75a4e185ad4a0756b39a9be658ad5
  | 4, 0, 10 => 0xafa3c6f96b2b5693861be5ad3f5a4e187d16b529693915be5ad4a5a4e186f96b5316b39be6a6f8e75aa2406f9982b5693861de5ad4a5a4e1880559529693a2e185ad4a5afa286f96b5296b39a9be37cad5a4e186f96b3dd693861be5ad325abe93861be6b56b79fe335ace75
  | 4, 0, 11 => 0xa4e186f96b1c56b39aa186f94a5aba93991be5ad693861be5ad365a4e186f96b4e5693992186f96b5ab6186f96b4bd6939ae447ecad5a4e186f9935296938620159d4a5a76187516b39d6b39a9fe39cad5a4e61861be5ad6b79fdb15ad4a5ace6a911be2b56bea416b39cad5
  | 4, 0, 12 => 0xa4e6486201565693861be5acb45a4e186f998421693a2e648616b5afa648a1be5ad6b8861f05ad4a5a4e185ad4a119693861be6bd015ae27e5ace72b56939ae187ed4a5a4e8d861be5ad6a18bdbe614e75a4e6a6f96b5296b3a45be39cad5a4e186f998461693a06648616b5
  | 4, 0, 13 => 0xafa688e9be2b56936f96b528325a4e18805be4d96b39a9be528ad5a4e8a861be5ad693861be5acf15ae293861f35ad693929be5ad4a5a4e64861f45ad6be9f16b39cad5ade186f96b5296be9a2446f8ad5a92406f96b2b56938bdbe5ad4a5a4e186f9a65ad693861be5cd4a5
  | 4, 0, 14 => 0xae2187f5d239d6be9c9be39cad5a4e6a991be5ad6939fe337e4e75a4e185ad4a1dd6b79fdf939cad5a4e187b96b529693861be5ac195afa68861be5296be8b5be5ace75a4e7e6f96b5296be9a2116f94a5afa51845be5ad693861fd6f94a5a4e18805b55296a8901e35acad5
  | 4, 0, 15 => 0xaca6b861be5296938d1be5ad4a5ade7f6f96b529693861e55ad3b5ade7f9116b2b56b89f96b528e75a4e1878d6b4616afa4e187d16b5a4e5f861be5ad693991e96f96b5a4e5a6f96b405693861be5ad375a4e868616b5296bc9adbe39cad5ae27e7496b39d6b29ae446f8ad5
  | 4, 1, 0 => 0xa4e7e991be5ad693992187f5be5a4e186f96b3c96aa861be5ad4a5a4e1878d6b4216b79fe185ad4a5afa7c5ad4a39d693861be5ad555a7e2f6f96b39d6b7992186f96b5a4e7f7e5b1529693861be5ad3a5a4e648bdbe5ad6be9a1be528ad5ace187f9962b5693861be5ad345
  | 4, 1, 1 => 0xa4e186f96b2f56b29adbe528ad5a4e186f9ac5ad693861be6956b5a4e186f98d529693a367e6f96b5a4e185ad53529693861be5a94a5afa166f96b5296b89ee185ad4a5ae27e8cd6b39d693861be6314a5ade7f7716b2b56af861be6b52f5a4e56861be5ad6b39b9be39cad5
  | 4, 1, 2 => 0xa4e186f96b51d693861be5ad495a4e186f96b10d693861be5aced5a4e5a6f9ad529693861f96f94a5ade7f5ad4a2b5693a3e186f94a5afa7c8cd6b39d693a1a648616b5a4e5a6f96b44d6be9a5be39cad5a4e2f6f96b4756b89f9fd39cad5a4e186f980529693861be5acb75
  | 4, 1, 3 => 0xa4e186f96b541693862096f94a5aca6b7ece72b56939a2186f94a5a4e51861be5ad6be99dbe5ad4a5a4e186f96b4c1693861be5ad155afa7d5ace72b569388dbe5ad4a5a4e186f9984e1693952186f96b5a4e186f9a0529693861be5ad195a4e646f9a25ad6a18bdd45ace75
  | 4, 1, 4 => 0xace6a6f98339d693861be5ad545a4e6d861be529693861c85ad4a5a4e186f96b0616b8861b65ad3c5a4e1878d6b4f1693861be6bd665ae2186d96b4ed6b3861fc6f94a5a4e186f96b47d693861d45ad3d5a4e406f96b4616b8861e05ad4a5a4e187f96b5296939f9fd6f94a5
  | 4, 1, 5 => 0xa4e59861be5ad6939fe187e54a5a4e188296b529693861be528755ace186f9634e1693861c25ad4a5a4e1883d6b529693992187e5be5a4dbe5ad4a1e5693861be6614a5abe186f96b4bd6939a9be6b16b5afa93991be5ad6939fe447e4ad5a4e406f96b421693861be5ad465
  | 4, 1, 6 => 0xa4e186f9af4d9693992187f96b5a4e186f94a06d693969be5ad4a5abe186f9a95ad6b8a456b39cad5a762f6f96b39d693861be61d365a4e376f96b5296939adbe5794a5a4e7f7e5dc2b56939a264861be5861be5ad4a0d96b8861d15ad4a5ace749a9be2b5693861fa5ad4a5
  | 4, 1, 7 => 0xa4e57861be5ad693861be669365ae27e6f96b5296939b664861be5a4e8e861b45ad693861be528305ae27e9116b2b5693861be5ad485ade187e5be5296be8e5be5ad4a5a4e6a7f96b5296af861f45ad2f5a4e18811be5296939e6186f96b5ae2889f96b2b5693861be6bd615
  | 4, 1, 8 => 0xafa7c6f96b529693969f45ad4a5ae27e8616b529693861f66d16b5afa7c9116b2b56b399e186f94a5a4e186f96b4d5693a45be5ad4a5afa7c9a0e72b5693861be69d4a5a4e1875185529693992186f9985a4e187ed6b529693862005ad4a5ace186f963529693861be6756b5
  | 4, 1, 9 => 0xae2875ace72b56be9f2185ad4a5afa7c8456b5296939ae646f95e5a4e6b7ddbe5296b39cdbe39cad5a4e188156b529693861be6150e5afa7c8e96b2b56b8861b65ad4a5a4e1878d6b529693861be5ad455a4e7a861be5856938616b528525a4e186f96b40d693861f36f96b5
  | 4, 1, 10 => 0xae2839f96b39d6939e66a6f96b5a4e18805ba5296b89f96b528ad5ace6a6f8e72956939fe165ad4a5afa648e5be5ad693861f86f94a5afa688a5be39d6be9ca446f8ad5a4e186f96b545400ace6a6f94a4ae27e7856b2b5693861e75ad4a5ae2187f5e12b56939925a6f96b5
  | 4, 1, 11 => 0xae27e5ace12b56ac861be5ad4a5ace6a6f963529693899be5ad4a5afa7c5ad4a2b5693a1dbe5ad4a5a4e186f96f529693861be5ad1e5a4e186f96b4f5693992187ed6b5ace186f9634d96939adbe6995e5a72186f96b5296b3992186f9635ace939a9be529693861ff6f94a5
  | 4, 1, 12 => 0xa4e246f96b529693861bd5ad4a5ace187f98339d693991be5ad415a4e356f96b529400afa686f94a4afa815ace72b5693a42185ad4a5a4e186f96b4296af93a186f96b5a4e7f7b5b15ad6b8992186d96b5a4e64861e35ad6b2861be5ad4a5abe93969be5ad693861be5acbe5
  | 4, 1, 13 => 0xac69386201529400aca6b6f94a4a4e76861be5ad6939b9be5ad4a5a4e55861be5ad6bea4e686f94a5a4e406f96b5296bea4e516f96b5abe187c1be5ad693861fe6b16b5a4e186f97a52969397a186f96b5a4e186f94a0bd6939adfb644ad5a4e185ad4a115693861fb6996b5
  | 4, 1, 14 => 0xae2187f16b5296beae2646f96b5aca64861be5ad6939f2185ad4a5ae27e6d96b529400ade7f5ad4a4a8e186f96b5296b8861fd6d94a5a4e187b5be5ad6939e1be5ad4a5a4e7e7cdbe5ad6939a251861be5a4e1875d6b5296bc9fd6b39cad5a4e187f5f36f9693861be6716b5
  | 4, 1, 15 => 0xa4e58861be5ad693861be5ad1a5ade939fd6b529693861be5ad0f5ace186f9634e96939adbe5a14a5a4e187256b529693862015ad3b5afab89fd6b529693861be6154a5a4e668ce0139d693861be5e54a5a4e186f9695296b2a4e6b6f94a5a4e186f96b1096beace6b6f94a5
  | 4, 2, 0 => 0xace186f9ac58d6bea06335ace75a4e185ad4a1916b8a096b39cad5afa4e6f96b5296b3a4e186f9ac5aca6b6f9912b56b2861be6996b5a4e72861be5296b3861be6a54a5a4e187516b439693992406f96b5a4e3387dbe5ad6939921c6f96b5a4e6b855be5296bc8cdbe5ace75
  | 4, 2, 1 => 0xaae186f96b4bd693a09be5ad4a5a7e186f98539d693861be5ad4b5a9a186f9982b56938c1be5ace75a4e176f96b5296b3861be6554a5a4e64861be61569b861be5ad4a5a4e64861be5a5693861be6b5015a4e188416b44d6939f2648616b5a4dbe5ad4a121693861c65ad4a5
  | 4, 2, 2 => 0x2b3a4e187f94a5afa865ace72b5693905be5acad5
  | 5, 0, 0 => 0xa4e18771be5ad4a6afa93991be5ace76a4e187d16b528ad6a4e18785d26f96b6ace67861be39cad6ad693861be5ad4a6a4e186f96b528386a4e916f96b39cad6a4e448bdbe5acad6a4e187518539cad6a4e187ed6b39cad6a4e186f96b528836a4e188016b39cad6a4e186f96b4c4ce6a4e186f96b528146ace186f96b58d4a6
  | 5, 0, 1 => 0xaa2186f96b4c4da6a4e18795b35acad6a4e7a992186f96b6a4e187a5be5ad4a6aa293901be5acad6afa7c6f96b39cad6a4e186f9875ad1d6a4e448ce186f96b6a4e889f9be5acad6ae27e8616b39cad6a4e18791be5acad6a4e186f998528e76abe186f96b4bce76ade44861be5acad6a4e688ce186f8e76a4e186f99a580ad6
  | 5, 0, 2 => 0xa4e44861fd6f8ad6a4e186f96b5714a6a4e186f96b39cb66a4e186f96b4a8e76a4e18749be5ad4a6ae2186d96b39cad6a4e186f96b57d4a6a4e186f96b528016abe93861be6bd6b6a4e1878d6b39cad6a4e186f96b39cbc6a86186f9825ace76a4e186f96b2b43f6a4e18785be5ad4a6a4e187e5be6c54a6a4e33861fe5ace76
  | 5, 0, 3 => 0xafa7c8616b39cad6afa7c8456b39cad6a4e6b7ddbe39cad6a4e3a8ce186f96b6a4e187ed6b5794a6a4e64861be5acad6a4e186f96b39cba6a4e64861be5ac566a4e7e911be5acad6a4e186f98a5acad6a4e18759be5ad1d6a4e188156b39cad6a4e186f96b4acad6a4e85861be5acad6a4e187d96b529136a4e2f861be5ad4a6
  | 5, 0, 4 => 0xa4e186f96b5281a6a4e186f96b494e76a4e6a6f96b528ad6a4e5a6f96b528e76a4e64912186f96b6a8693861be5ad4a6002b39a9be39cad5a4e6b6f95e528e76a4e6d8ce186f8e76a4e187ed7e5ace7600293991be5ad245002936f96b3b41f5a4e186f96b5288c6ace93862016f94a6a4e186f96b4d8ad6a4e64861be6c96b6
  | 5, 0, 5 => 0xa4e186f99e5ad4a6a4e86912185acad6ace93992186f96b6a4e7f8596b39cad6a4e7e861be5ad4a6a4e33861be660e76a4e186f96b528bb6a4e186f96b5994a6a4e186f96b528086a4e33861dc6f96b6a4e187e1be39cad6a4e7f992186f96b6a4e8e992186f96b6ade18771be5acad6a4e186f96b4cc8d6a4e186f96b528d96
  | 5, 0, 6 => 0xace939a9be39cad6a4e186f9b65ad4a6a4e186f96b528fd6a4e33861e16f96b6a4e36861be5ad4a6a4e187fdbe39cad6a4e186f96b3a0ad6a4e186f96b39c906a4e186f98e5ad4a6aa218781be5acad6a4e186f96b418e76ace93861be5ad366a4e186f9af404ad6a4e186f96b3d8ad6a4e18805ba39cad6a4e186f96b5287b6
  | 5, 0, 7 => 0xa4e186f96b528da6ace186f963528e76afa29845be5ace76ae293861be5ad3d6a4e186f96b3e8ad6a4e186f96b39c106a4e186f96b528286a4e2f6f96b528ad6a4e186f96b39c3d6a72186f96b39cad6a4e186f9a65acad6a4e186f96b50cad6a4e406f96b31cad6a4e64861f66f96b6a4e186f96b528e16b0e93861be5ad4a6
  | 5, 0, 8 => 0xa4e186f97c5ad4a6ace6a6f96339cad6a4e7e785be5acad6a4e33861be5ad4a6a4e186f96b39c886a4e187ed6b528e76a4e186f96b474ad6a4e28861be5ad4a6a4e266f96b39cad6a5a93861be5ad4a6a4e27861be5ad4a6a4e187f5e16f8ad6a4e187516b39c8d6002936f96b07c185ade186f96b528ad6a4e876f96b39cad6
  | 5, 0, 9 => 0xa4e49861be5acad6a4e64861be5ad5f6a4e187f5be528ad6a4e3c861be5acad6a4e187cdbe5ace76a4e186f96b56d4a6aca186f96b39cad6a4e336f96b39caa6ae218749b65ace76a76186f96b39ca0600293861d45ad4a5a4e187516b39ca76a4e186f99a404ad6a4e186f96b528076a4e186f96b39c8e6a4e6b8cdbe578e76
  | 5, 0, 10 => 0xa4e186f56b39cad6a4e64861be5ad4a6a4e33861be5ace16a4e356f96b39cad6a4e186f9a65f96b6a4e187f9965acad6ae2186d96b528e76a4e186f96b5283b6a4e839f9be5ace76a4e1878d6b528e76002be9a1be39cad5a4e25861be5ad4a6a4e186f9a25ad4a6a4e908616b39cad6a4e7e6f96b528ad6a4e84861be5ad4a6
  | 5, 0, 11 => 0xa4e186f8e72b42f6a4e186f96b4a0ad6a4e186f96b5286c6a4e18759b75ace76ace33861be58ce76a4e89861b35acad6a9e93911be5acad6a4e186f96b5284f6a4e186f96b5854a6a4e186f96b46cad6a4e186f96b5286d6a4e185ace72b4456a4e186f96b529366a8693992186f96b6a4e187596b39c946a4e246f96b39cad6
  | 5, 0, 12 => 0xa4e186f96b39ca16afa93911be5acad6a4e186f96b39caf6002be845be5ad4a500293861be5acb35a4e186f96b39cc26aca186f97e5ace76afa939a1be39cad6a4e406f96b39cad6a6293861be5ad4a6002186f96b1580c5abe93861f66f96b6a4e33861fb5ace76aca186f96b5794a6a4e186f97a39cad6a4e186f96b3ccad6
  | 5, 0, 13 => 0xa4e186f96b4e8ad6a4e187516b4ccad6a4e186f96b2cc166a9e93861be5ad4a6a5693861be5ad4a600293861be5ad3b5a4e186f96b529296a4e186f96b528866a4e44861f96f8ad6a4e186f9af529016a4e64861be6d96b6a4e186f9835ace76a4e186f96b39ca96a4e186f9ac6596b6a4e186f987529016a4e6e6f96b39cad6
  | 5, 0, 14 => 0xa4e648ce186f96b6a4e186f96b528226a4e648a2186f96b6a4e186f9a35ace76a4e186f96b39cc06afa938e9be5acad6a4e186f9a65ad4a6a4e2a861be5ace76a4e64861be5acda6ac6938620139cad6a4e186f96b39c9c6ae233861b65ace76002b29adbe39cad500293861be5ad3c5a4e33861e35ace76a4e187956b44cad6
  | 5, 0, 15 => 0xa4e186f99a529016a4e7c8616b39cad6ae27e6d96b39cad6002b79fd6b39cad5a4e186f96b528cc6a8e186f96b39cad6a4e68912186f8ad6ae2187f5b639cad6a4e186f96b5291d6a4e186f96b528c4600293861be6b54a5a4e186f96b4f4a76afa93861be5ad4a6afa93845be5ad4a6a4e1875d6b39cad6a4e186f96b4f4e76
  | 5, 1, 0 => 0xa4e74861be5acad6a4e187f9be5ad4a6a4e186f97939cad6a86186f96b39ca06aca186f96b528e76aca939adbe39cad6a4e186f98b5ad4a6a4e336f96b39c9b6ace93861be5ad3a6a4e44861fe5acad6a4e84992186f96b6afab39adbe39cad6a8293861be5ad4a6a4e186f96b5283a6abe93861be5ad4a6ae2187f16b39cad6
  | 5, 1, 1 => 0xa4e6b6f96839cad6a4e186f96b5281c6a4e51862116f96b6a4e187256b39cad6a4e688ea186f8ad600293861be5ac565a4e186f96b529126a4e186f9855ad4a6a4e186f96b528846a4e186f96b5289a6a4e187e5dc6f8ad6afab89fd6b39cad6a4e186f98539cad6a4e186f96b5286a6a4e186f96b528986a4e186f99a37cad6
  | 5, 1, 2 => 0xa4e186f96b2b4166a4e186f96b49cad6a4e18795be5ad4a6ace93861be658ad6a4e186f96b5288b6a9293861be668ad6ade939fd6b39cad6a4e64861be5ad616a4e186f96b528ec6a4e186f9ac5acad6a4e186f99837cad6a4e186f96b484e76a4e2d861be5ace76a4e68862116f94a6a4e3372dbe5ace76a4e1880dbe5ace76
  | 5, 1, 3 => 0xafe28861be5ace76a4e187e5be528ad6a4e406f96b528e76a4e7e6f9b65ad4a6a4e186f96b39c5d6a4e44861be660ad600293861be5ad385002186f96b5280c5a4e186f96b370ad6a4e33861be5ad1d6a4e72861be39cad6a4e187f5be6d94a6a4e186f96b529286aa2186f96b368ad6002939fdb15ad4a5a4e6b855be39cad6
  | 5, 1, 4 => 0xa4e185ace72b4646a4e186f96b528686aca33861be5ace76a4e186f96b528826a4e2f6f96b39c946a4e186f96b3b4ad6afa93911be5ad4a6a4e186f96b2cc1f6a4e75861be5ad4a6a4e186f96b5284d6a4e5b861be5ace76ace186f99658cad6a4e1b861be5ad4a6a4e187f1be5ad4a6a4e18731be5ace76a4e29861be5ace76
  | 5, 1, 5 => 0xa4dbe5ace72b4486a4e187196b39cad6a4e186f96b5280c6a4e68861be528ad6a86186f96b5292f6a4e51861be5acad6afa93992186f96b6002935ad4a0d01f5a4e186f96b528056a4e1877dbe5ad4a6a4e187956b529136aa293861be5ad316a4e6a6f9835ace76a4e186f96b2b4406afa939fdbe5ad4a6afab88cdbe5ace76
  | 5, 1, 6 => 0xa4e186f96b2b4726a4e186f96b528556a4e186f96b470ad6a6e186f96b39cad6a4e7c8616b528e76a4e33861be5ad286a4e186f96b5494a6a4e187b5be5ace76abe93992186f96b6a4e187f96b528ad6a4e186f96b058146a4e6b911be578ad6a4e186f96b5614a6a4e186f96b528256a4e6b861be5ad4a6a4e186f96b528356
  | 5, 1, 7 => 0xa4e186f985528e76afa448e5be5acad6a4e826f96b39cad6a4e186f96b2b4186afa93912336f96b6a4e187c5be5ace76a4e186f96b3b4146a4e4c861be5ace76ace186f96337cad6a4e3d861be5acad600293861f65ad135a4e176f96b39cad6a4e408cdbe5ace76a4e186f96b3a8ad6ace186f99539cad6a4e186f96b5754a6
  | 5, 1, 8 => 0xa4e186f96b528aa6a4e186f96b528376a4e38861be5ad4a6a4e186f96b528ce6a4e64861e56f96b6a4e5a861be5ad4a6a4e186f96b528636ace93861be6bd4a600293861be5ad4a5a4e186f96b39ca76ace93861fe39cad6a4e6b861be5794a6a4e749a9be5acad6a8693861be614e76a4e518ea186f96b6ace93861be61d4a6
  | 5, 1, 9 => 0x264861be5ac0c5a4e44861fb5acad6ace187f96339cad6a4e186f96b39ca56a4e186f96b528166a4e186f998528ad6abe186f96b4bcad6a4e187596b39ca76a4e186f96b528066afa93991be5acad6ace44861be58cad6a4e1882dbe5ad4a6a4e18859be5ad4a6a4e186f9ac5ad4a6a4e19861be5ad4a6a4dbe5ace72b4666
  | 5, 1, 10 => 0xa862f6f96b39ca06a4e186f96b3a4ad6a4e6b862016f94a6afa93992446f96b6a4e186f9b85ad4a6a4e75992186f96b600293861be1584a5a4e187edbe5ad4a6a4e186f96b528c66a4e186f96b39ca86a4e186f96b3e4ad6a4e69861be39cad6a4e18739be5ace76aa2186f96b528da6a4e186f9995acad6a4e186f96b4c4c76
  | 5, 1, 11 => 0xa4e89861be5ad4a6a4e75861be580ad6a4e33881be5ace76a4e186f96b4bd016a4e70861be5ad4a6ac2186f96b39cad6a4e186f96b4b4e76a4e186f96b2b42a6a4e186f96b42cad6a4e2f6f98539cad6a4e44769be5acad6a4e186f96b39c606ace93861be6694a6a4e186f9ba5ad4a6a4e7c8ce185ace76a4e187956b384ad6
  | 5, 1, 12 => 0xa4e6b992186f96b6a4e1878dbe5ad4a6a4e186f96b58d4a6a4e64861be5ac0c6a4e186f96b39c276a4e186f97f5ace76a4e186f9705ad4a6a4e186f96b5394a6a4e18755be5ace76a4e186f96b53d4a600293862015654a5ae244861b65acad6a4e7f735b15ace76a4e33861be614e76ae293862015ad4a6a4e44861e35acad6
  | 5, 1, 13 => 0xa4e67861be5ad4a6a4e187b5be6c56b6a4e18769be5ad4a6a4e186f96b528d3600293861f45ad4a5a4e7d8616b39cad6ae293861d25ace76a4e5a6f96b528ad6a4e51861be5ad4a6a4e186f96b508e76ace186f98239cad6002186f94a1280c5a4e7f6ed6b39cad6ace6a6f96b39cad6a4e6b6f95e528ad6ae2186f9b65ad4a6
  | 5, 1, 14 => 0xa4e186f96b528dd6afa938cdbe5ad4a6a4e186f9915acad6a4e186f96b39c5b6aa233861be5acda6a4e186f9785ad4a6a4e186f96b39cb96a4e188056239cad6a4e33861be5ac166a4e186f96b4ccad6a4e186f9885ad4a6a7a186f96b39cad6a8618745be5ace76a96186f96b39cad6a4e186f96b528516a4e186f96b528236
  | 5, 1, 15 => 0xace186f963528ad6b0693861be5ad4a6a4e1878d9839cad6a4e186f96b528fb6a4e186f96b528346a4e186f96b4c4e76a4e736f96b39cad6a4e64861be5acce6a4e186f96b529416a4e336f96b39c0b600293861be5ad365a4e186f96b52818600293992186f96b5a4e187956b460ce6a4e186f9765ace76a4e186f9b45ad4a6
  | 5, 2, 0 => 0xa4e80861be5ace76a4e668620139cad6a4e186f99660d6b6a4e187516b39cad6a4e44861be5ac106a4e336f96b490e76a4e50861be5acad6a4e6b7ed5e39cad6a4e186f96b5289b6a4e18819be5ad4a6002939a9be5ad4a5a4e186f96b528416a4e187ed6b528ad6a4e186f96b528136a4e186f96b5281f6a4e187b5cd6f96b6
  | 5, 2, 1 => 0xa4e18735be5ace76a4e1872dbe5ad4a600293861be6bd015a8a186f96b39cad6a4e187cdbe5acad6002b89f96b39cad5afa156f96b39cad6a4e186f9915f96b6afa7b6f96b39cad6a4e70861be57ce76a4e2e861be5ace76abe186f96b5292f6a4e186f96b528876a4e1870dbe5ad4a6afa93991be5ad4a6ae218785b65acad6
  | 5, 2, 2 => 0xa4e186f96b460e76af2186f96b39cad6a4e89992186f96b6afab8911be5acad6ae2186d96b528ad6a4e186f96b380ad6aca44861be5acad6a4e1878d6b528ad6a4e4b861be5ad4a6a4e186f96b394ad6afa686f96b39cad6a4e70992186f96b6a4e2f6f96b39c8d6a4e186f96b52899600293861be5284a5a4e186f96b4bd136
  | 5, 2, 3 => 0xa4e186f9815ad4a6ae2939f96b39cad6a4e186f96b498e76ae293861fd39cad6002be9f16b39cad5002b7861be5ad4a5a4e646f96b490e76a7e93861d65ace76ac693861be5ad4a6002938bdbe5ad4a5a4e64861be5ad636a4e1f861be5acad6a4e186f9ad5292f600293861be6996b5a4e186f96b3d0ad6a4e1873d6b39cad6
  | 5, 2, 4 => 0xa9a186f96b368ad600293861fd6f94a5ae2186d96b384ad6a4e186f96b529336a4e1878d6b384ad6a4e186f9975acad6a4e186f96b420e76a4e18715be5ad4a6afa93992336f96b6a4e186f998528da6afab8861be5ad4a6a4e187a9be5ace76afa116f96b39cad6a4e186f96b55d4a6a4e44861d65ac946a4e6a6f96b58d4a6
  | 5, 2, 5 => 0xae293861be5ad3c6a4e186f96b528026a4e186f96b5289d6a4e7f7dd6b39cad6afa939f16b39cad6a4e186f96b528926ade93861be5ad4a6ae293861be5ad3b6a4e668cdbe5ace76a4e64861be6d16b6a4e186f9915ad4a6a4e44901be5acad6a4e186f9a45acad6002939f9be5ad4a5a8693861be5ad336a8628861be5ace76
  | 5, 2, 6 => 0xa4e186f96b2b4896a4e64861be5ac9b6a4e186f96b4f4ad6a4e187f9835ace76a4e186f985528a06a4e64861be5ac136a4e64861be5ac1f6a4e71861be5acad6a4e216f96b39cad6a4e44861be60d6b6b0693992186f96b6aca6b6f96b39cad6a4e39861be5ad4a6a4e186f96b5280d6a4e64861be5ac346a4e4f861be5ace76
  | 5, 2, 7 => 0xa8693861d45ace76a4e2f6f96b4ccad6a4e187516b528e76a4e186f96b358ad6a4e18809be5ace76a4e186f8e72b4626a4e40861be5ad4a6a4e64861be5ac876a4e186f96b5281e6a4e187cdd26f96b6a4e186f9ad5ad4a6a4e1c861be5ad4a6a4e186f96b528c36a4e187cde16f96b6a4e186f9ad39cad6a4e186f96b5282e6
  | 5, 2, 8 => 0x293861be5ad3a5a4e448cdbe5ac9b6a4e33861be6456b6a6a93861be5ad4a6a4e186f96b528946a4e7c861be5ad4a6a4e406f99839cad6a4e33861be5ad336a4e187cdbe5ad4a6a4e7c912185acad6aca6b6f95e39cad6aea93861be5ad4a6aca186f96b528ad6a4e186f96b528696a4e7c9a21839cad600293992186f84a5
  | 5, 2, 9 => 0xa4e2f7516b39cad6a4e7c862115ad4a6a4e187a1be5ad4a6a4e186f96b458e76a4e7f6c56b39cad6a4e186f96b3c0ad6a4e7c8ea185acad6a4e187596b528946a4e186f96b528766a4e44861be614ad6a4e186f9755ad4a6a4e186f9b75ad4a6afa938a5be5ace76a4e337ddbe5ace76a8644861be5aca06a4e186f96b36cad6
  | 5, 2, 10 => 0xafa939adbe5ad4a6a4e186f97d5ace76a4e186f96b45ce76a4e186f9905acad6a4e20861be5ad4a6a4e33861d45ace76a4e406f96b528ad6a4e186f96b2b4706a4e508ce186f96b6afa116f96b528e76a4e186f96b39cb36ace186f96839cad6a4e186f96b5286b6a4e186f96b5282b6a4e187cdbe6d96b6a4e186f96b2b4736
  | 5, 2, 11 => 0xa4e187956b338ad6a4e448a6186f96b6a4e186f96b4ece76a4e648e6186f96b6a4e186f9835ad4a6a4e4d861be5acad6a4e186f96b39c5f6ae2186ed6b39cad6a4e64861be5ac9d6ade18735be5ace76a4e186f96b5280a6a4e688a6186f8e76a4e186f96b33cad6aca187ed6b39cad6a4e72912186f8ad6a4e186f96b5292f6
  | 5, 2, 12 => 0xa4e186f96b488ad6a4e186f96b2b4126a4e186f96b39c676a4e4484dbe5acad6a4e186f96b528116a4e186f96b528b26aae93861be5ad4a6ad293861be5ad4a6a4e446f96b2b40b600293861be6b16b5aa293861be5ad4a6a4e187616b39cad6a4e186f96b4f0e76a4e186f96b39cae6a5e93861be5ad4a6a4e1878d6b528da6
  | 5, 2, 13 => 0xa4e186f9a95ad4a6a4e64861be5ac696a4e186f96b528316a4e186f96b528a36a4e656f96b39cad6ace93861be60ce76a4e187b5be5acad6a4e187596b44ce76a4e3a8a6186f96b6a4e186f998338ad6a4e186f9ad528e76a4e446f96b490ad6a4e18795b85acad6a4e186f96b528446a4e186f96b328ad6a4e1d861be5ace76
  | 5, 2, 14 => 0xa4e186f96b5287e6a4e18789be5acad6a4e186f96b528046a4e1884dbe5ad4a6a86186f96b528a06a4e185ace72b41d6a4e64861be5ac946aa2186f998368ad6a4e336f96b5289b6a4e187bdbe5ad4a600293861be5aced5a4e186f9a66456b6a4e186f96b5280b6afa33845be5ace7600293861f96f94a5a4e7c8616b528ad6
  | 5, 2, 15 => 0xa4e186f9ac5ad636a4e186f96b37ca5600293946186f96b5a4e186f96b39cb16a4e186f9775ace76861be5ace72b44c6a4e1876dbe5acad6a4e186f98739c8d6a4e186f96b5287d6a4e186f96b529246ae293861be5ad4a6a4e187d16b5292f6a4e186f9bb5ad4a6a4e186f96b39cad6a4e186f985528ad6ace186f98358ce76
  | 5, 3, 0 => 0xa4e186f96b430ad6a4e33849be5ace76a4e186f96b52839600293861fe5ad4a5a4e7f6c56b528e76a4e446f96b498d56a4e18759b25ace76ae293861d65ad4a6a4e1874dbe5ace76a4e44861be5aca76a4e186f96b528246a4e4078d6b39cad6a4e186f96b39ca26aa239861be5acad6002939a2186f94a5a4e818616b39cad6
  | 5, 3, 1 => 0xa4e186f96b5794a6a4e187b5dc6f96b6a4e44861be5aca56a4e187adbe5acad6a4e5c861be5acad6a4e186f98739ca56a4e186f96b5894a6a4e186f9945ad4a6a4e1881dbe5acad6aee93861be5ad4a6a4e186f96b4e0e76a4e186f96b39c8f6a4e64861be5ad2f6a4e186f96b320ad6a4e186f96b528c76a4e186f96b39c266
  | 5, 3, 2 => 0xa4e186f96b528c56a4e186f96b3acad6a4e186f96b39c976a4e188055939cad6aa293992186f96b6a4e48861be5ace76002936f96b2cc1f5a4e186f99b5ad4a6afa286f96b39cad6a4e186f97e5ace76a4e66911be5acad600293861be5ac185a4e44861ce6f96b6a4e186f9955ad4a6a4e1a861be5ad4a6a4e29861be5ad4a6
  | 5, 3, 3 => 0xa4e44861be5fd6b600293861be6614a5a4e18805be5ad4a6002af861be5ad2f5a4e186f96b2b4296002bea4e646f96b5ae293861e15acad6a4e187d16b39cad6a4e186f96b5954a6a4e186f96b5285a6a4e64861be5ac116a4e187796b39cad6a4e188056b5654a6a4e186f96b5287c6a4e187956b528ce6a4e186f96b39c146
  | 5, 3, 4 => 0xa4e186f96b528806a4e187516b528a06a4e18749be5ace76a4e186f96b528d86a4e648cdbe5ac9b6a92186f96b368ad6afab38cdbe5ace76a4e187b5be5ad4a6a4e186f96e5ad4a6a4e186f96b528c16a4e7f8cdb15ace76a4e187f96b58d4a6a4e446f96b529246a4e66861be5ad4a6a4e187596b474946ade7f6c56b39cad6
  | 5, 3, 5 => 0xa4e64861be5ad246a4e186f96b5288d6a4e186f96b3b41f6af693861be5ad4a6ae293992186f96b6a4e1878d6b338ad6a4e186f96c5ad4a6a4e186f99339cad6a4e186f96d5ad4a6a4e187d96b44ce76a4e188056739cad6a4e186f96b5289e6a4e186f96b41ce76a4e186f96b378ad6a4e186f9845ace76a4e406f96b528da6
  | 5, 3, 6 => 0xa4e6a6f96b39cad6ae2939fe185ad4a6002939adbe5794a5a4e33861e55acce6a4e186f96b528a76a4e186f96b528e76abe93861be5ad2f6ace6a861be39cad6a4e447ddbe5acad6a4e186f96b528616a4e186f96b528656ace939ae186f94a6a4e186f99a5ad186a4e18851be5ad4a6a4e44861be5ac5b6aa2186f96b4bcad6
  | 5, 3, 7 => 0xa4e186f9865ace76a4e33861be5ac126a4e186f96b5283e6a4e6b861fb39cad6b0293861be5ad4a6a4e64861be5acc76a4e1871dbe5ad4a6a4e186f96b438a06a4e44861be5ad316a4e186f9825ad4a6a4e186f96b528f5600293969be5ad4a5002936f96b1581f5a4e187e5cd6f8e76a4e188056b529136aa21878d6b368ad6
  | 5, 3, 8 => 0xa4e186f987590e76a4e186f96b5280e6a4e18751be5ad4a6a4e2c861be5ace76a4e186f96b5284a6ae293861f65ad4a6a4e186f9af5ad016a4e44861d45acad6a4e64861be5ad5e6a4e187ddbe5ad4a6a4e186f96b38cad6002938616b158345a4e185ace72b4466a4e186f99a5ad086a4e186f97b5ad4a6a4e186f96b528a56
  | 5, 3, 9 => 0xa4e186f99a420c76a4e1880559528e76ade186f96b39cad6a4e4e861be5ad4a6a4e186f96b5280f6a4e186f96b07c186a4e186f96b4b8ad6a4e44861cd6f96b6a4e186f96b2b47a6a4e2f6f96b39cad6a4e64861be5ac7c6a4e186f96b528586001be5ad4a07c0c5a4e18841be5ad4a6a4e186f96b384a76a4e186f97339cad6
  | 5, 3, 10 => 0xa4e186f96b2b4176a4dbe5ace72b4326a4e818ce185ace76a4e186f9984c4e76a4e186f9875ad0e6a4e187d16b528e76a4e186f96b5284b6002185ad4a0d00c5a4e64862016f96b6a4e186f96b5694a600293861fb5ad4a5a4e44861be5ad18600293872186f96b5a4e33861be5ace76002b3861be58d4a5a4e646f96b490ad6
  | 5, 3, 11 => 0xafa44845be5acad6a4e186f9a65ad5e6a4e5c8bdbe5acad6afa68861be39cad6a4e7e6f96b39cad6afa68845be39cad6a4e187f5be5ad4a6a4e186f98539c94600293861f36f96b5b0239861be5acad6a6693861be5ad4a6a4e7f862015ad4a6a4e187f5be39cad6a4e18805b539cad6ace186f96339ca56a4e44861be5ad266
  | 5, 3, 12 => 0xa4e186f9b15ad4a6a4e18771cd6f96b6a4e64861be5ace76a4e185ace72b4776a4e186f96b528496a4e44861be5ad086002b8861b65ad4a5ae2186d96b39ca7600293861e35ad4a5ace93861be58d4a6a4e186f96b528536a4e6b6f991578ad6a4e18759be5ad0e6a4e64861be5ac8d6a4e186f96b5285b6a4e187c1be5ad4a6
  | 5, 3, 13 => 0xa4e6a6f96b528e76b0293992186f96b6a9a93861be5ad4a6afa3a845be5acad6a4e4f912186f96b6a4e3386201564e76a4e186f96b528fe6a4e186f96b529316afa338a1be5ace76a4e446f96b354ad6a4e186f96b2b46f6a4e186f9a15ad4a6aa2186f9955acad6a4e336f96b4a09b6a4e186f96b4d8e76aa2186f96b5292f6
  | 5, 3, 14 => 0xa4e64861be5ac4a6a4e406f96b338ad6a4e186f987404e76ae293861b65ad4a6a4e186f96b39cac6a4e186f96b5292c6a4e18821be5acad6a4e32861be5ace76a4e187516b528ad6a4e336f96b529246a4e186f96b5814a6a4e186f9af5ad136002936f96b5281f5afa18845be5ad4a6a4e868616b39cad6a4e186f96b528476
  | 5, 3, 15 => 0xa4e7f7e5b139cad6a4e186f96b39cab6a4e22861be5ad4a6aca6b861be39cad6a4e18735be5ad4a6a4e186f9895acad6a4e346f96b39cad6ade7f6f96b39cad6002938616b528345a4e186f9b35ad4a6a4e186f96b5914a6a4e186f96b528d56a4e186f9af404e76a4e186f96b3f0ad6a4e186f96b39ca46a4e186f96b39c156
  | 5, 4, 0 => 0xa4e186f96b528576a4e2f6f96b528e76a4e186f96b529186a4e186f96b528b56a4e186f9a65ace76a4e186f96b5288a6a4e6493a186f96b6aa2406f96b368ad6a4e186f96b434ad6a4e64861be5ac0f6a4e186f9ac60d6b6a4e186f96b528216a4e187ed915acad6a4e186f96b528916a7e93861be5ad4a6a4e186f96b39cb06
  | 5, 4, 1 => 0xa4e7e749be5ace76a4e84861b25ace76a4e186f96b529266a4e186f96b528d46a4e187d9be5ad016aa293861be660ad6a4e187f5d26f8e76ade7f8616b39cad6a4e186f9874388d6a4e5b901be5ace76a4e646f96b529246ade186f96b528e7600293861be5ad3d5a4e186f96b438ad6a4e18849be5ad4a6a86938bdbe5ace76
  | 5, 4, 2 => 0xa4e186f96b529086a4e186f98c39cad6a4e186f9b05ad4a6a4e7f6f9b15ad4a6a4e187f5be528e76002b2861be5ad4a5a4e186f9925acad6afab3911be5acad6afa116f96b528ad6a4e7f911b15acad6a4e186f96b2ccad6a4e186f9965acad6a86186f98539ca06a4e186f96b528596a4e3b861be5acad6a4e6a8cdbe5ace76
  | 5, 4, 3 => 0xa4e6c861be5ace76a4e186f98d39cad6a4e186f9b95ad4a6a4e186f9a85ad4a6a4e64861be6c56b6a4e186f96a39cad6a4e186f96b4ecad6afa166f96b39cad6a4e186f96b39ca66a4e18775be5acad6a4e1878d6b4c4e76ae27b8616b39cad6a4e186f96b2b46e6a4e186f96b5289f6a4e7e6f96b528e76a4e3f861be5acad6
  | 5, 4, 4 => 0xafab3861be5ad4a6a4e446f96b528d56a4e186f96b528936a4e186f96b39c5c6a4e7f861b15ad4a6a4e338bdbe5ace76afe93861be5ad4a6a4e186f96b528786a4e7c8a6185ace76a4e186f98039cad6a4e186f96b39c3c6a4e186f96b460da6a4e186f96b528096a4e186f96b4f0ad6a4e186f96b5284e6a4e186f9725ad4a6
  | 5, 4, 5 => 0xa4e186f96b39c966a4e186f96b529116a4e187e5be39cad6a4e186f96b529016a4e186f99a31cad6a4e446f98f5acad6a4e186f9ab5acad6a4e186f9ad528ad6a4e8f861be39cad6aca93861be5ad4a6a4e186f96b324ad6a4e64861be5ad606ade33861be5ace7600293991be5ac1f5a4e186f96b528a06a4e186fdbe5ad4a6
  | 5, 4, 6 => 0xa4e33861fd6f8e76a4e88861be5acad6a4e186f99831cad6a4e186f96b420da6a4e187c9be5acad6a4e186f96b37cad6a4e18701be5ad4a600293992185ac345a4e43861be5acad6a4e64861be6cd6b6a4e64861be5acd56a4e186f96b5a14a6a4e187e5be5ad4a6a4e18741be5ad4a600293901be5ad4a5a4e7f771b15acad6
  | 5, 4, 7 => 0xa4e68861be39cad6a4e18729be5ad4a6a5293861be5ad4a6a86186f96b4bce76a4e187d9be5ad136002936f94a1281f5a4e186f98f5ad4a6afa676f96b39cad6a4e186f96b5654a6a4e18855be5ad4a6a4e186f96b4e8e76a4e7b861be5ad4a6a4e236f96b39cad6a4e6f861be5ace76a4e92861be5ad4a6a4e7e8cdbe5ace76
  | 5, 4, 8 => 0xaca186f9915acad6a4e186f96b5290e6a4e186f96b528856ada93861be5ad4a6a4e186f9875ad4a6a4e7e7f5be39cad6a4e44861be5acad6a4e2b861be5ace76a4e186f96b528cb6a4e18711be5ad4a6a4e68861be5ad4a6a4e186f9715ad4a6a4e18825be39cad6a4e186f99a594ad6ade186f9b15ad4a6a7693861be61ce76
  | 5, 4, 9 => 0xa4e186f96b528ff6a4e186f96b4e0ad6ace187f1be39cad6002939f2185ad4a5a4e186f96b5594a6a4e186f96b4e8a56002938614a12834500293861ed6f96b5a4e7f6c56b528ad6a4e186f9af5ad4a6a4e448cdbe5acd56a4e186f96b4e0df6ae2187816b39cad6a4e186f96b4cc946a4e187f96b39cad6a4e44861be61c8d6
  | 5, 4, 10 => 0x293861be6154a5ae293861e55ad4a6a4e518a6186f96b6a4e18845be5ad4a6a4e186f96b59d4a6a4e6a6f9965acad6a4e18805be529016a4e186f96b529236a4e187216b39cad6aa293861e35acad6a4e3a861be5acad6a4e186f96b528d26a4e18759be5ad4a6a4e336f97c5ace76a4e186f9965ad4a6a4e186f98539c8d6
  | 5, 4, 11 => 0xa4e64911be5acd56a4e186f9ac5ace76afe93992186f96b6a4e186f96b344ad6ab693861be5ad4a6a4e186f99a5ad4a6a4e186f96b528d76a4e18705be5ad4a6a4e186f96b529206a4e186f96b5293b6aba93861be5ad4a6a4e186f96b388ad6a4e18765be5ad4a6a4e6d861be39cad6a4e5a6f96b5292f6a4e186f96b5286e6
  | 5, 4, 12 => 0xa4e18805be5654a6a4e64861be5ad016a7e186f96b39ca06a4dbe5ace72b4796a4e44861be5ac146a4e186f99839cad6a4e186f98539ca56a4e4486201564ad6ace93861be5ad386a4e18771be5acad6a4e186f96b529136a4e187516b39c946a4e186f96b39cbf6a4e64861be5aca06a4e44861be5f96b6a4e44879be5acad6
  | 5, 4, 13 => 0xa4e188296b39cad6a4e187d1be5ad4a6a4e187e5be528e76a4e7a861be5ad4a6a4e18785be5acad6a4e406f96b4c4e76a4e186f8e72b4756a4e186f96b414e76a4e47861be5ad4a6a4e187596b529136a4e186f99a528c76a4e186f96b529006a4e31861be5ace76a4e18781be5ad4a6a4e33861be5ad0e6a4e186f9985ad4a6
  | 5, 4, 14 => 0xa4e446f96b390ad6a4e187e96b39cad6a4e186f98757ce76a4e186f96b4f0e16a4e186f96b5287f6a4e33861be6496b6a4e186f96b528df6b0a93861be5ad4a6a4e33861be6596b6a4e187d96b44cad6a4e1e861be5ad4a6a4e186f96b3b4e76a4e186f96b528cd6a4e42861be5acad6a4e7f861f939cad6a4e186f96b528036
  | 5, 4, 15 => 0xa4e186f9875288d6a4e18795be5ad186a4e376f96b39cad6a4e186f9b25ad4a6a4e33861dd6f96b6a4e6b6f95e39cad6a4e186f96b528ad6a4e33861be5ac6e6a4e186f96b528566a7693861be5ad4a6a4e186f96b340ad6861be5ace72b4366a4e44861d26f96b6ae2187456b39cad6a4e64861be5ad59600293861be5ac0f5
  | 5, 5, 0 => 0xa4e186f9854ccad6a4e44861be5ad4a6a9293861be5ad4a6a4e2f6f96b528a06a4e64861be6bd6b6a86186f96b4cca06a4e68861be528e76a4e186f8e72b41b6a4e3e861be5acad6a4e5a6f96b39cad6a4e1878d6b31cad6a4e83861be5ace76a4e6f9a9be5ace76a4e6b6f96b5794a6a4e51861be5ace76a4e64861be61d6b6
  | 5, 5, 1 => 0xa4e33861be668c76ade187e5be39cad6afa396f96b39cad6a4e64861d66f96b6a4e186f9b55ad4a6a4e6a7f96b39cad6afa938cdbe5ace76a4e186f96b528e46a4e7f861be5ad4a6a4e18811be39cad6a4e186f96b528ef6a4e8e861be5ad4a6a4e186f96b474a06a4e6a911be5acad6a4e186f96b528746a4e187f96b528e76
  | 5, 5, 2 => 0xa4e186f96b528206a4e186f96b398ad6ae27e6f96b39cad6a82938cdbe5ace76ae693861be5ad4a6a4e186f96b39c186a4e3a861be5ad4a6a4e186f96b384ad6a4e186f96b528006a4e186f8e72b4306a4e186f9aa5ace76a4e18795be5ad086a4e33861f96f8e76a4e64862116f96b6ace93861be5ad4a6a4e186f96b39c956
  | 5, 5, 3 => 0xa86187516b39ca06a4e6a861be5ad4a6a4e64861be5ad136a4e1880559528ad6a9a93861e55acad6a4e18745be5ad4a6ace186f96339cad6a4e186f9745ad4a6a4e187d9be5ad4a6a4e6b6f97e578e76a4e186f97e5ad4a6a4e186f96b528336a4e64861be6696b6a4e64861be5acd76a4e33861be5acdf6
  | 6, 0, 0 => 0x293861e35ace72b5ab3a4e186f96339cad7a4e186f96b39cad16de938ce186f96b39cc77a4e187f5be5ace72b5e99a4e186f96b39cad7a4e7f862015ace72b5c00a4e448ce186f96b6a4e18805be5ad4a39de93861be5ace72b44b7002185ace72b434031a93861be5ad5a39cad7a4e186f96b368ce2b5c00a4e187ed6b39cad6a4e186f96b58d4a2b5eb8a4e33861be5ace77
  | 6, 0, 1 => 0xa4e186f96b39cad11dc00a4e64912186f96b6a4e186f96b528ad07dc00a8693861be5ad4a6a9a93861be5ace72b5e938ce186f96b39c7c7a4e448e6186f96b2b5e93912186f96b2b49d7a4e186f96b528ad0d1e93861be5ad3139cad700293992186f96b2b5a93861be5ad4a39c8d7a4e186f9b15ace72b5e938ce186f96b578e77a4e186f96b39cad125c00ae2186d96b39cad6
  | 6, 0, 2 => 0xa4e22861be5ace72b5c00a4e186f94a2b44a6a4e186f96b528e7129e93861cd6f96b39cad7002938616b39cad0d1a93861be6cd6b39cad7a4e186f96b590e72b5e93861be5ace7354ad700293861be5ac7c1a5a938ce18805be5ace77a4e186f96b528ad21deb8a4e186d96b39cad7a4e186f96b580e72b5e93861be5ad4a2b49b7002936f96b39cad07dabe862116f96b39cad7
  | 6, 0, 3 => 0x293861be5ad1d2b5a93861be5ad2639cad7a4e186f96b39cd42b5c00a4e186f96b528da6a4e44861be5acad251e93862126f96b39cad7a4e33861be5ace7235ea8a4e186f99a5acad7a4e186f96b460e72b5e93861be5ace72d4ad7a4e186f96b39cad229c00a4e186f9b65ad4a6a4e44861be5acad1a5e93861be5ace72b4217a4e186f96b39cad245e9fa4e186f96b39cad7
  | 6, 0, 4 => 0xa4e7f861b15ace72b5ebfa4e186f96b39cad7a4e186f96b39cad1e1c00a4e64861be5ad4a6a4e186f9b15ad4a39de93861be5ace72b4097a4e186f96b39cad139e93861be5c96b39cad7a4e33861be5ace7129e93861be5ace72b49f7a4e186f96b420e72b5e93861be6c16b39cad7a4e7f6f9b15ace72b5c00aca186f96b39cad6002936f96b39c1f051800a4e33861be5ad4a6
  | 6, 0, 5 => 0xa4e18741be5ace72b5c00a4e406f96b39cad6a4e186f99a5acc72b5c00a4dbe5ad4a39c1f6a4e44861be5acad045e93861be5ad0139cad700293861be5ad282b5aa8a4e44861be5acad7aca93861be5ace72b5e93861e56f96b338ad7a4e186f96b39cad281e93861bf6f96b39cad7afab3861be5ace72b5e93911be5ace7354ad7a4e186f96b39cad24dc00a4e187596b39c946
  | 6, 0, 6 => 0xa4e186f98f5ace72b5e93861be5ad5939cad7a4e186f96b528ad251e93862156f96b39cad7a4e7b861be5ace72b5e93a4a186f96b39cad7a4e186f96b2b47c1b9c00a4e186f9835ace76002938616b528e70d1a93861be5ad4a39cd57a4e186f96b528ad1a5c00afa93911be5acad6a4e18701be5ace72b5e93861be5ad6839cad700293882186f96b39da93861f96f96b39cad7
  | 6, 0, 7 => 0xa4e186f96b4c4e7369c00a4e648ce186f96b6a4e186f96b438e72b5eb8a4e44861be5acad7a4e186f96b39cad215e93861be61d6b39cad7a4e33861be6c56b39de93861be5ace732cad7a4e18711be5ace72b5e939a2186f96b39cad7a4e186f9715ace72b5eb7861be6c56b39cad7a4e186f96b438ad235e93861ca6f96b39cad7a5293861be5ace72b5c00a4dbe39cad1281f6
  | 6, 0, 8 => 0xa4e186f96b59ce72b5e93912186f96b31cad7a4e186f96b5292f2b5c00a86186f96b39ca06002938cdbe5ace726da93861be5ace7348ad7a4e18759be5ace72b5e93861be6596b39cad7002938cdbe5ace707d800abe93861be5ad4a6002939f2185ace72b5800861be5ace71f00c600293860e72b44a0d1a93861be6bd6b39cad700293861be5ac6916d800afa93861be5ad4a6
  | 6, 0, 9 => 0x293861e56f96b529a93861be5ad1339cad7aa293861be5ad4a2b5e93861be6696b39cad7a4e186f96b39cd72b5e93861c16f96b39cad7a4e44861be5ad5e2b5c00a4e338616b39c34600000a4e186f96b1596938ce186f96b39cd57a4e186f9835ad6339de93861d96f96b39cad7a4e186f96b39cad1b9c00a4e186f98539cad6ae293861e55ace72b5e93862116f96b39cad7
  | 6, 0, 10 => 0xa4e1e861be5ace72b5c00a4e29861be5ace76a4e186f96b39ccd2b5e93861be5ad282b49b7a4e44862016f96b2b5c00002186f96b5280c5a4e186f96b5290139de93861be668e731cad7002a8861be5acda2b5a93861e06f96b39cad7a8693861be5ace7281c00a4e186f96b2b4166a4e186f96b528e7281e93861be6616b39cad7a4e18805be564e72b5e93912186f96b2b47c7
  | 6, 0, 11 => 0xa9293861be5ace72b5e938bdbe5ace72b4a07a4e44861be5acad235ea8a4e186f96b368ad7a4e6b6f96b578e72b5e93861be61ce72b48d7a4e186f96b5654a39de93861be6c96b39cad7a4e186f96b529242b5eb8a4e186f96b528ad7a4e186f96b39cad159c00a4e186f96b39c7c6a7693861be5ace72b5e93861be5ace72b47f7a4e186f96b39cdf2b5ec2a4e186f96b39cad7
  | 6, 0, 12 => 0xace93861be5ace72b5ec0a4e44861be5acad7a4e186f96b528c72b5e93861be6d56b39cad7a4e186f96b39ce42b5e939fe186f96b39cad7a4e33861be5ace7281e93861be5acef39cad7a4e186f9af5ad4a39de93861be5ace72b4747afe938ce186f96b39dea1a4e186f9875ace77a4e186f9875ad4a39dc00a4e6b861be5ad4a6a4e44861be5ace72b5c00a4e186f96b5280c6
  | 6, 0, 13 => 0xa4e6a861be5ace72b5e93861d16f96b39cad7a4e186f9745ace72b5e93861f66f96b39cad7a4e186f97e5ace72b5e93861be5ace72b4337a4e44861be5acad129e93862116f96b528e77a4e186f96b39cad081eb9a4e186f96b39cad7a8693861d66f96b39deb8a4e186f96b384ad7a4e186f96b5794a2b5e938ea186f96b39cad7a4e186f96b39cad001e93861d66f96b528e77
  | 6, 0, 14 => 0x293861be5ace7295a938ce186f9875ace77a4e18805be5ad4a2b5e93861dc6f96b39cad7ad693861be5ace72b5e93861be5ad4a44ce77a4e33861be5ad5939dc00a4e186f96b528ce6a4e186f96b474ad251e93861be6696b528e77a4e186f96b39cad20de93861be5ad4a2b47c7a4e186f96b39cad051eb3861be5ad6339cad700000a4e186f96b529400a4e186f96b39ca76
  | 6, 0, 15 => 0x2186f96b2b469031a93861be5ad4a39c567a4e33862116f96b39de93861be5ace72b48c7ace93862016f8e72b5e93861be5ad4a2b48d7a4e187ed6b578e72b5e938ce18759be5ace77a4e2f861be5ace72b5e93861d26f96b39cad7a4e186f96b57ce72b5e93861be5ace72b4017a4e18785be5ace72b5e93861be5acda31cad7a4e187e5be6c4e72b5e93861be5acad07c167
  | 6, 1, 0 => 0x293861be39c7c129800a4e446f96b2b41f6a4e186f96b39cad1ede939fe186f96b528e7700293861be5ad332b5a939fa186f96b39cad7a4e186f96b39cbb2b5e93912186f96b528e77a4e186f96b39cd92b5e93861be5ace72b41a7a4e33861be6696b39de93912186f9b15acad7a4e33861be5ace735dea1a4e186f96b39cad700293861be5ad63529a93861be5ad4a39cad7
  | 6, 1, 1 => 0xa4e186f96b39cad0a1c00a4e448616b2b4346a4e44861be6cd6b2b5c0000293992186f96b5a4e44861be5acd52b5e93861be5ace7384ad7b0e93861be5ace72b5e93861be6d96b39cad7a4e186f96b3f4e72b5e938da186f96b39cad7ace93861be5ad4a39de93861be5ad4a2b44a700293861be6456b2b5800a4e186f96b39c5b6a4e186f98e5ace72b5e93912186f96b580ad7
  | 6, 1, 2 => 0x293861be5ad4a26da93861be5ace72b4077a4e33861be6c96b39de93861be5f16b39cad7a4e18771be6c56b2b5c00a4e186f96b5281f6a4e33861be5ace72b5c00a4e186f96b30cad6a4e28861be5ace72b5e96a4e186f96b39cad7a4e27861be5ace72b5ea8a4e18795be5acad7a4e186f96b39cda2b5c00a4e186f96b528346a4e187d9be5ad4a39dc00a4e186f96b4c4e76
  | 6, 1, 3 => 0xa4e186f96b460e7339e93861be6c56b528ad7a4e64861be5ace72b5c00a4e186f96b460e76ace938ce186f96b39de93861be5ace72b43b700000a4e186f94a129693896186f96b39cad700293861cd6f96b39da939fe33861be5ace77a4e84861be5ace72b5c00a4e186f96b2b4696a4e186f96b56ce72b5c00a4e186f96b528876a4e448ce186f96b39dc00a4e187516b39cad6
  | 6, 1, 4 => 0x2938616b528ad0d1a93861be5ad4a354ad7a4e186f96b39cad219c00a4e186f96b420e76a4e18795be5acc72b5e93861d26f9b65ace77a4e44861be5acad281c00afa116f96b39cad6002936f96b528ad07da98a4e186f96b39cad7aca186f96b578e72b5e9399244861be5ace77a8693861be5ad4a39dc00a4e186f96b498e76a4e186f96b39cad1b1e93861be5ace72b46d7
  | 6, 1, 5 => 0xabe93861be5ace72b5e93912186f9875acad7a86938ce186f96b39de93861be5ace7330ad7a4e33861be5ad4a39de93861be5ad1d39cad7a4e186f96b39cc42b5e93912186f96b564ad7a4e186f96b528e7369ebea4e186f96b39cad7afa93845be5ace72b5c00a4e186f96b2b4116a4e33861be5ad5f39de93861be6d96b528e77a9e93861be5ace72b5e95a4e186f96b39cad7
  | 6, 1, 6 => 0xa4e186f96b3b0e72b5e939a218845be39cad7a4e44861d66f96b2b5c00a4e186f96b528946a4e186f96b39cad071c00a4e186f96b1f06e6a4e186f9855ace72b5e93861be5ace72b4847a4e186f96b39cad269e93861be5ace72b46a7a4e186f96b39cad261c00a4e186f96b528696a4e187f9be5ace72b5e93861be62d6b39cad7a8293861be5ace72b5e93861be5ace72b43a7
  | 6, 1, 7 => 0xa4e7e6f9b65ace72b5c00861be5ace72b40c6a4e186f96b529012b5e93861fd6f9b639cad7a4e338a2186f96b39de93861be5ad2839cad7a4e33861be5ace7369e93861be5ad4a2b4a07002939fdb15ace72b5a93912186f99a5acad700293861be2b469129a93861e56f96b39cad7a4e186f96b39cad22de93992186f96b528e77a4e33861be6d96b39de9391218845be5acad7
  | 6, 1, 8 => 0x2935ace72b43407da93861be5ace72b4057a4e1877dbe5ace72b5c00a4e187956b338ad6a4e848ce186f96b39debea4e7f6f96b39cad7002938ce186f96b1a5a93861be5ace72b4687a4e186f96b39cad209c00a4e186f96b5292f6afa93911be5ace72b5e939d6186f96b39cad7a4e186f96b39cad135e9386e186f96b39cad7a4e187f1be5ace72b5e938ea18845be5acad7
  | 6, 1, 9 => 0xa4e186f96b574e72b5eafa4e186f96b528e77a4e186f9af5ad4a2b5eb3a4e186f96b37cad7a4e186f96b39c6916de93861be61d6b528ad7a4e186f96b560e72b5e93861be5ace72b4257afa93861be5ad4a39de9399233861be5ace7700293912186f96b1f1a939ae186f96b39cad7a4e186f96b39cad0d5e93861be5ace72b40c7002a8a4e186f96b529a93861be5ad59528ad7
  | 6, 1, 10 => 0xa4e186f99a5ad4a2b5e938e2186f96b39cad7a4e186f96b39cce2b5c00a4e186f98739c8d600293861be5ad4a491800ae293861be5ad4a6ae293861be5ace729de93861be5ace72b463700293861be5ace72b5800a4e186f96b39c566a4e6b861be578e72b5eb3a4e44861be5acad7a4e18845be5ad4a2b5eb3a4e186f98739cad7a4e7f912186f96b2b5e93861d66f96b528ad7
  | 6, 1, 11 => 0xa4e6b862016f8e72b5e93861be6e16b39cad700293861be5ad4a31da93861fb6f96b39cad7a4e186f96b39cc62b5ea8861be5ace7368ad7afa938ce186f96b39de93861be5ace72b4167a4e186f96b39cad019e93861e56f96b528e77a4e1882dbe5ace72b5e93861be5ad4a44cad7a4e18859be5ace72b5e93866186f96b39cad7a4e186f96b39cad2a9e93861be5ace72b4377
  | 6, 1, 12 => 0x2186f8e72b44a031ab8861be6d96b39cad7a4e186f96b528ad159e93861e36f96b39cad7a4e186f96b58ce72b5c00a4e186f96b5287c600293861be5ace7051800a4e188055939cad6ae293862015ace72b5e93a26186f96b39cad700293861be5f96b39da939c2186f96b39cad700293861be5ad5e529ab3a4e186f99a39cad7a4e186f9ba5ace72b5c00861be5ad4a39c0c6
  | 6, 1, 13 => 0x293861d26f96b39da93861be5ace7374ad7afa938cdbe5ace72b5e939fe186f96b528ad7a4e186f9785ace72b5ea1a4e44861be5acad7a4e186f9885ace72b5e938ce18795be5ace7700293862016f96b529a93912186f96b528ad7a4e186f96b39cad08de9399e186f96b39cad7a4e18769be5ace72b5e939ae186f96b528e77a4e186f96b528e7031e93861be5ace734cad7
  | 6, 1, 14 => 0xa4e44861be5acda2b5e93861be5ace72b49b7a4e18819be5ace72b5c00a4e6a6f96b39cad6a4e186f96b528e7339e93861be5ace72b4137a4e186f96b39cad07de93912186f9b65acad7a4e187d9be5ad4a2b5c00a4e186f96b528e76a4e186f96b39ca0251e93861be5acfb39cad7a4e186f96b39cad0d1c00a4e186f96b5288d6ace93861be5ad4a2b5c008ce186f96b39c0c6
  | 6, 1, 15 => 0xa4e186f96b58d4a39dc00ade186f96b39cad6ac693861be5ace72b5e93861be61d6b39c947002938bdbe5ace72b5800a4e186f96b3f4e7600293861be5ad4a129800a4dbe5acad07c166a4e186f96b39cad265c00a4e186f8e72b44a6a4e1872dbe5ace72b5e9391233861be5acad7a4e6b8ce186f96b39de93861be5ace72b4877a4e33861be5ace7031e93861be6456b578ad7
  | 6, 2, 0 => 0x293861fd6f8e72b5a93861be5ad3339cad7a4e18715be5ace72b5e93861e16f9b65acad7a4e18759be5ace7251e93861be660e7368ad7afab8861be5ace72b5e93861be5ad5739cad7a4e6a6f96b58ce72b5e938ce186f96b39cce7a4e186f9815ace72b5c00a4dbe5ace71f01f6a4e64912186f96b2b5ea1a4e186f96b528ad7a4e186f96b39c1f051c00a4e33861be5ace76
  | 6, 2, 1 => 0xa4e186f96b528e70d1e93861be5ad0839cc77a4e708ce186f96b39de93861be614e72b4a0700293861be6c56b529800a4e64861be5ace76a4e186f9b65ad4a2b5e938e6186f96b39cad7a4e186f96b39cad035e93861be5ace72b4027a4e186f96b39cad275e93861be5ace72b4927ade93861be5ace72b5e93861be6456b39cad7002938616b39c7c0d1800a4e7e6f96b39cad6
  | 6, 2, 2 => 0x293861be528e7129abaa4e186f96b39cad7a4e186f96b39cad1a5e93861be5ad4a39c877afa93912186f96b2b5c00002936f96b5281f5a4e186f96b528e726de938ce186f96b528ad7a4e40861be5ace72b5e93861be5ace72b41e7a4e33861be5ad6339de93861be5ad4a39c1f7a4e186f96b39cc32b5e93861be5ad4a368ad7a4e186f96b39cad0b9c00a4e446f96b354ad6
  | 6, 2, 3 => 0xa4e186f96b39cad1ade938ce186f96b39c137a4e33861be5ace707de939f2188456b39cad7a4e33861be5ace70d1c00a4e186f96b438ad6a4e187596b39cad251e93861be5ace72b4767a4e64861be5ad4a2b5e93861be5d56b39cad7a4e186f9b75ace72b5e9aa4e186f96b39cad7a4e186f96b39cad251e939f2186f96b39cad700000a4e185ad4a0d1400a4e186f96b528d56
  | 6, 2, 4 => 0xa4e186f96b39ca0235ea8a4e186f96b39cad7a4e75912186f96b2b5e93861e35ace7368ad7002938ce186f8e7129a93861be60d6b39cad700293861be5acad1b9800912186f96b2b40c6a4e186f96b39cad029e938ce186f96b39c877a4e186f96b4bce72b5ebea4e6b6f96b39cad700293861be6596b2b5a93882186f96b39cad7a4e33861be5ace726de9391218795be5acad7
  | 6, 2, 5 => 0x293861f96f8e72b5a939ae44861be5acad7a4e186f96b39cad0c5e938a618845be5ace7700293861be5ad4a405a93861be5ace72b4a3700293861be668c72b5a93912186f96b2b40c700293861be5ad4a281abea4e186f96b528ad7a4e648ce186f96b2b5e93861be5ace72b4447a4e186f96b39cad045e93861be5ace72c8ad7a4e186f99a5acce2b5eb4a4e186f96b39cad7
  | 6, 2, 6 => 0xae293861be5ace72b5c00a4dbe5acad1a41f6a4e186f96b528e7251e93861be6ed6b39cad7a4e186f96b39cad1f9e93861be5ace72b4047a4e1884dbe5ace72b5ea1861be5ace72b4a0700293861be5acdf2b5a93861be5ad4a39c697a4e18735be6c56b39de938cdbe5ace72b49b70029387a186f96b2b5a93861be6596b58cad7a4e186f96b39cad02deafa4e186f96b528ad7
  | 6, 2, 7 => 0x293861be6bd6b529a93861be5ace72b4397a4e44861be5acce2b5c00a4e187f96b39cad6002938616b2b4690d1ab8a4e187596b39cad700293861be61d6b529a93861e56f96b528ad700293912186f96b2b5a93861be5ace72b4247002939a2186f8e72b5800a4e186f96b5654a6a4e186f9875ace7235e93861be5ace72b47d700293861be5acad159a93861be5ad2439cad7
  | 6, 2, 8 => 0xa4e186f96b39cc52b5c00a4e18845be5ad4a6a4e33861be5ace71a5e93861be5ad332b4a07002938ea186f96b2b5a93861be6556b39cad700293861d66f96b529a93861be5ad4a4bce77a4e1a861be5ace72b5e938a6186f96b39cad7a4e186f96b578e72b5c00861be5ad4a2b40c6a4e186f96b588e72b5e93861be6516b39cad7a4e18759be5ace7235e93861be5ace731cad7
  | 6, 2, 9 => 0xa4e44861be5ad632b5c00a4e186f99839cad6a4e18805be5ace72b5e939ae186f96b528ad7a4e186f96b528ad031c00a4e18771be5acad600293861be5ad4a44da93a2644861be5acad7a4e186f96b594e72b5ea8a4e186f96b528e7700293861be6696b529a938ce186f96b39c947a4e188056b564e72b5e93861be5ace72b47c7a4e187956b39cce2b5e93861be5ad2639cd57
  | 6, 2, 10 => 0xace939ae186f8e72b5e93861be5ace72b48d7af693861be5ace72b5e93861be5b16b39cad7a4e186f96d5ace72b5e93861be5ace72b49e7a4e406f96b39cda2b5e93861be5ace72b480700293861e16f96b2b5a93861d45ace72b4a07a4e186f97e5ad5e39de93861be5ace7360ad7a4e186f96e5ace72b5e93861be5ace7304ad7a4e187f96b58ce72b5e9399a186f96b39cad7
  | 6, 2, 11 => 0xb0293861be5ace72b5e93861c76f96b39cad7a4e44861be5acad0d1e93861be6096b39cad7aa2938ce186f96b39de93861be5acf539cad7a4e186f96b528ce2b5eb8a4e7f8616b39cad7002939adbe578e72b5800a4e186f96b528ad6a4e186f96b39cad29dc00a4e186f96b528566a4e186f96b5292439deb8a4e186f96b528e77a4e186f96b39cad185e93861be5ace72b4657
  | 6, 2, 12 => 0xa4e186f96b5794a39de93861be5ace72b40e7002b3a4e186f96b529a93912186f96b2b4877a4e18751be5ace72b5e93861be5ace72b44a7002bea4e336f96b39da93861f76f96b39cad7002939fe186f96b529a93861be5ad4a39cc77a4e44861be5acad26de93861be5ed6b39cad7a4e186f96b39cad295e93912186f96b2b41f7a4e186f96b39cad0f9c00a4e44861be5ad4a6
  | 6, 2, 13 => 0x293861be5ace704dab3a4e186f96b39ca57a4e186f96b528e71f1c00ace186f96339cad600293861f66f96b529800a4e44861be2b44a6001be5ace72b41f031800a4e186f96b384ad6
  | 7, 0, 0 => 0xa4e186f96b528e72b5c0000293861be5ad4a5ace93861be5ace72b5e939fe186f96b39cad7a4e44861be5ace72b5c00a4e186f96b39c7c6a4e186f99a5ace72b5e93862116f96b39cad7a4e18759be5ace72b5e93861be61d6b39cad7a4e186f96b564e72b5e93861be5ace72b4a07002938616b39cad0d1a93861be5ace7354ad7002936f96b39cad07da93861be6c56b39cad7
  | 7, 0, 1 => 0xa4e186f96b39cad07dc00a4e186f96b528e76a4e186f96b39cad0d1e93861be5ad6339cad7a4e186f96b39cce2b5c00a4e186f96b39cad6a4e6b861be5ace72b5e93861be5ace72b40c7002186f96b39cad031a93861e56f96b39cad7afa93861be5ace72b5c00a4e186f96b2b4696a4e33861be5ace72b5e93861be5ace7368ad7a4e186f9b65ace72b5ea1a4e186f96b39cad7
  | 7, 0, 2 => 0xa4e186f96b39cad129c00a4e186f96b528ad6a4e186f96b39cad235e93862016f96b39cad7a4e186f96b39cad1f1e93861be5ad5e39cad7a4e186f96b39cc72b5c00a4e44861be5acad6ae293861be5ace72b5ea8a4e186f96b39cad7a4e186f96b39cad251e93861be5ace72b4697002938ce186f96b39d800a4e186f8e72b44a6a4e186f96b39cad21de93861be5ace72b49b7
  | 8, 0, 0 => 0xa4e186f96b39cad6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 34
  | 3 => 44
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 74
  | 8 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7e007e0fc181c701c738e500e3f8e31c68007fe07c0f90003f80300601ffe1ffc00707ff8000fffc0001fffffff
  | 0, 1 => 0xf80078030063e0001ffc007f8000000fffc1ffffffffff07ff800000000001fffc00000007800ffe01ff01ff3fe7
  | 0, 2 => 0x7e007e0fc1800001f83f06071c071ce39400001c738e5f80078e31c6800000380702f800781f03e4000000700e1
  | 0, 3 => 0xf8007fffffffe000000000000007fff00000001fffc00000007800ffe00001e003ff807fc07fcff9c00001ff3fe7
  | 0, 4 => 0x71c071ce3941c701c738e5071c0000e397e38e000071af81f800003e7e00e0000018ffff8000001ffffffffffff
  | 0, 5 => 0x7800ffe000000003ff807fc07fcff9c1ff01ff3fe707fc0000ff9c1f801f83f0607e007e0fc181f800003f06
  | 0, 6 => 0xffffffffffffe0000000000fffffffffffffffe0003ffff800000000001ffe000000007ff800000000001e003ff8
  | 0, 7 => 0x7e007e0fc181f801f80006071c071ce3941c701c738e5071c071c0017e38e038c002f81f801f0007e00e000c000
  | 0, 8 => 0x7ff800000000001fffc00000007fff000000001ffc00007fc07fcff9c1ff01ff3fe707fc07fc001c1f801f83f06
  | 0, 9 => 0x78000063fffe1ffffffffffffffffffe0000000000fffffffffffffffe1ffc007f800000000001ffe0000000
  | 0, 10 => 0xffffffffffffe00fe00c018f800000000001ffe00000000003800000000001fffc0000000780300000001e003ff8
  | 0, 11 => 0x71c001ce39400701ff3fe7001c071ce3941c701c738e5001c001c0387fffffffc01ffffff803ffffe00ffffffff
  | 0, 12 => 0x1f801c03841ffe0000000001f800000000001fffc0000000781f00000001e003ff80000780003e01c701c700e5
  | 0, 13 => 0x7e007e0fc1803800380702ffffffff03ffffffe07fffff81fffffffffffffffffffff81ff81f03e7e0000000000
  | 0, 14 => 0x7fff00000001e38c00000007800ffe00001e00071807e007e01c181f800383f0600e007fcff9c03801f83f06
  | 0, 15 => 0xfffff8e3ffffe38ffffffffffffffffffffe38fe38c71af80000000000038e038070207ff80000000038e0000000
  | 1, 0 => 0x7000700e0100000000000007000000000000001c0000000000000e003e3ffe3fc7fb00fc00fc1f8ffffffffc71f
  | 1, 1 => 0x71c0000e39400001c738e500000000e3800000000000000000000000000000000000070007e0fc181c001c738e5
  | 1, 2 => 0x1c071c03841c701c700050000071ce39400001c700000000000000000000000000007000700e390007000738e1
  | 1, 3 => 0x71c071c00001c7000038e0071c0700e0101c7000700e1071c00000000000000000000000071ce3801c001c73804
  | 1, 4 => 0x71c00001c001c038e400000000e3800000000000007000700e010007000700e10000071ce39400000000000
  | 1, 5 => 0x7ff87ffe39c1ffe1c73fff071c071ce3941c701c70000071c0000e3801c7000000000000071ce3801c001c73804
  | 1, 6 => 0x7fc07fcff9c1ff01c73fe7ff1c7ffffffc1ff01ff3fe7071c07fcff9c1ffffffffff07ff871ce3941ff01ff3fe7
  | 1, 7 => 0x71c07ffe3941ff01ff3fe707fc07fcff9c1ff01ff38e7ffff871cfffc1ffe1c738e5071c071cfff41ff01ff3fe7
  | 1, 8 => 0xfc000000000000000000000000000000000000ff1fff1fe3f41c7e1c738e5ffff87ffe39c1ffe1c738e5
  | 1, 9 => 0x7e0fc1800001f800000000000000000000000000007000700fc1003800383f0207e00000fc1800001f83f06
  | 1, 10 => 0x7e00700e0101f80038070207e00000000000000000000000007e0fc001c001f8380400e007e01c081f801f80006
  | 1, 11 => 0xfc000000000000007000700e01003800380702000007e0fc180000000000007e007e000001f800003f00
  | 1, 12 => 0x7e007e0fc181f801f8000007e00000fc001f800000000000007e0fc001c001f83804000007e000001c001c03f04
  | 1, 13 => 0xffe07ffffffc1ff01ff3fe707e007fcff9c1ffffffffff07ff87e0fc181ff01ff3fe707ff87fffc1c1ffe1f83fff
  | 1, 14 => 0x7fc07fcff9c1ff01ff3f07ffff87e0fffc1ffe1f83f0607e007e0fff81ff01ff3fe707fc07fcff9c1ff01f83fe7
  | 1, 15 => 0xffe3ffe3fc781f8e1f83f06ffff87fffc1c1ffe1f83f0607e007fffc181ff01ff3fe7
  | 2, 0 => 0x71c071ce3941c701c738e5071c071ce39400000003ff807fc0000ff9c00001ff3fe700000000ff8000000000000
  | 2, 1 => 0x7e007fcff9c1f801f83fe607e007e0fc181f801f83f0607e007e0fc181ff01c73fe7071c07fcff9c1c701c73fe5
  | 2, 2 => 0x71c071ce3941c701c738e507fc07fc001c00001ff3fe7000007fc0000000000000000000000000001ff01f83fe7
  | 2, 3 => 0x7fc07fcfc1c1f801ff3fe707e007fcfc181f801f83f0607e007e0fc181ff01ff38e7071c07fcff9c1c701ff38e5
  | 2, 4 => 0x7e007e0fc181ff01c738e5071c071ce3941ff000000000000000000001f801ff3fe6071c07fcff9400001ff3fe0
  | 2, 5 => 0x1ff01ff3f0607fc07fce3941ff01ff000007fc07e0ff981ff01c73fe507fc0000ff801ff01f83f06
  | 2, 6 => 0x71c071ce39400000003fe00000000000001f801ff3fe707e007e0fc181c701ff3fe7071c071ce39400001ff3fe7
  | 2, 7 => 0x71c07fcff9400001ff3fe007e007fcfc181c701ff38e5000007fc00001f801f83fe607e007e0fc181c701c73fe5
  | 2, 8 => 0x7fc07fc00001ff01f83fe607fc071cff941ff00003fe007fc07e0fc181ff01c738e507fc000000001f801ff3fe6
  | 2, 9 => 0xfffc7ffffffc1ffffffffff07ff87fcff9c1ffe1ffffe707ff87fcfffc1ff01ff3fe707fc07fcfc181ff01ff38e5
  | 2, 10 => 0x3fffe1ffffe707ff87fcff9c1ff01ffffe7000007ff0003fffe1ff3fff07ff87fcff9c1ff01ff3fff
  | 2, 11 => 0xe380000000000000000000000000001e003fe000007800fc000001e0038e000007800000000000000000
  | 2, 12 => 0x7800000000000003fe000000000fc00000000038e00000000000000001e00000000000000ff8000000003f00
  | 2, 13 => 0x7803ffe3ffffe003ffff8007ffffffc1ffffffffff00007800ffe00001e00000000000000ff8000000000000
  | 2, 14 => 0x71c071ce3941c701c738e500007f1c00001c01fc03ffc00007800ffe3e38fe38fffaf81ff81fffe7e00fe00fff8
  | 2, 15 => 0x71c071cff941c701c738e5071c071ce3941c70000000000007f1cffe00001e003ff800007800ffe01c71fc738e5
  | 3, 0 => 0x71c7f1cfff41c701c738e500007800ffe01c701c73fe5071c071ce39400000000000071c7800ffe00001e003ff8
  | 3, 1 => 0x7e0000000000001ff83ff800007800ffe00001e003ff807e07fe0fc181f801f83f0607e007e0fc180001ff80000
  | 3, 2 => 0x7e007e0ff981f801f83f060000000000001f81e003ff800007800ffe01f801f83fe607e007e0fc181f801f83f06
  | 3, 3 => 0x7800ffe01ff1fff3fe707fc07fcff9c1ff01ff3fe700007ffc00001f81ff83ffe07e007e0fc180001e003ff8
  | 3, 4 => 0x7800ffe01ff01ff3fe707fc07fcff9c1ff01f83f0607fc071ce3941ff0000000000007ffcffe00001e003ff8
  | 3, 5 => 0x7fc7ffcfffc1ff01ff3fe700007800ffe01ff01ff3fe707e007e0fc181c701c738e50000000000001ff1e003ff8
  | 3, 6 => 0x71c00000000000000000007800000000001ff0000000007e0000000001c7000000000000000000000000000
  | 3, 7 => 0x7fffffffffc0001fffc00000007800000000001ff00000000000000000001e000000000007fc000000001f80000
  | 3, 8 => 0x7007fffe0100001fffc000f8e3ffff1c6be07ffffc0f9f803ffff00600001fffc018ffffffff001fe001fffffff
  | 3, 9 => 0x7fff00001c701ff38e5071c071ce3941c701c738e5071c000000000001ffff8e000007fff00000001fffc000
  | 3, 10 => 0x7fff00001c71ffff8e5071c071ce3940001fffc000071c07fce3941c701c738e50000000000001c71fffc000
  | 3, 11 => 0x7e07fff00000001fffc00007e007fcfc181f801f83f0607e007e0fc181f80000000000007ffffc000001fffc000
  | 3, 12 => 0x7fff00000001fffc00007e07ffffc181f801f83f0600007fff00001f801ff3f0607e007e0fc1800000000000
  | 3, 13 => 0x7fc7fff00000001fffc00007fc07fcff9c1ff01ff3fe707fc07e0fc181ff01c738e507fc000000000001fffffe0
  | 3, 14 => 0x1ff1fffffe707fc07fcff9c0001fffc00007fc07fcff9c1f801f83f06071c071ce39400000000000
  | 3, 15 => 0x7800ffe00001fffc00000007800ffe00000000000000007fff00000001fffc00000007800ffe00001e003ff8
  | 4, 0 => 0x7e007e0fc181c71ffffffd00007fff00000001e003ff8071c071ce3941c701c738e500007fffffe00001fffc000
  | 4, 1 => 0x7fff00000001e003ff807fc07fcff9c1ff01ff3fe707e07ffffff80001fffc00000007800ffe01f801f83f06
  | 4, 2 => 0x1ff0000000007e0000000001c7000000000000000000001ff1fffffff
  | 4, 3 => 0x7ff80e01c0bffffe07c0f907ff801c0387ffffe00c018ffff87ff001ffffe0003fff07fffffffffc1ffe0000000
  | 4, 4 => 0x7ff871c00001ffe000000007ff8000e3801ffe000000007ff800000001ffe1c0380407ff80000003ffffe38c71a
  | 4, 5 => 0x7ff800000001c701c738e50000071c00001c701c738e500000000e3801ff01c738e5071c071ce39400000000000
  | 4, 6 => 0x7ff800000001ffe0003f0007ff800000001ffe000000007ff871ce3941ffe1c7000007ff8000e3801ffe0000000
  | 4, 7 => 0x7e007e0fc1800001f8000007e007e0fc1800000003f0007fc07e0fc181f801f83f060000000000001ffe1f80000
  | 4, 8 => 0x7ff8000ff801ffe000000007ff800000001ffe1f83f0607ff87e000001ffe0003f0007ff800000001ffe0000000
  | 4, 9 => 0x71c071ce3940000000000007ff87fcfc181ffe1ff38e507ff87fc00001ffe000000007ff87e0ff981ffe1c73fe5
  | 4, 10 => 0x71c07fce39400001ff000007fc07fcff9c1f801f83fe6071c071cff9400000003fe007fc07fcff9c1f801f83f06
  | 4, 11 => 0x7ff871cff941ffe0003fe007ff800000001ffe1f83f0607ff871ce3941ffe000000007fc07fcff9c1f801ff3f06
  | 4, 12 => 0x1fffe00000007ff800000001ffe1ff3fe707ff87fcfc181ffe1ff38e507ff87fc00001ffe1f83fe6
  | 4, 13 => 0x7ff871ce3941ffe000000000007800ffe01c701c738e507fff800ffe01ffe000000000007800ffe00001e003ff8
  | 4, 14 => 0x7800ffe01ff01ff3fe707ffffe0fff81ffe1f83f0607ff800000000001e003ff807e007e0fc181ffffc73ffd
  | 4, 15 => 0x7ffffff00001ffe000000000007fff00000001fffc0000000000000001ffffff3fff07ff87fcff9c1ffe0000000
  | 5, 0 => 0x7ff800000000001fffc00007e007e0fc181fffffff8e507ff871ce3941ffe000000000007fff00001c701c738e5
  | 5, 1 => 0x7800ffe01ffffffffe707ff87fcff9c1ffe000000000007fff00001ff01ff3fe707fffffffc181ffe1f83f06
  | 5, 2 => 0xf803f8030063fffe1ffc007ffff8000ffffe001ffffffff800000000001fffffffff807ff800000000001fffc000
  | 5, 3 => 0xf800071c0003e0000000000f8000000e383e0000000000f80000000003fc001c03804f8e3f8e31c6be07fe07c0f9
  | 5, 4 => 0xffe000000003e0001f80000f80000000003e0000003f00f80000000003e0000000000ff1c071ce397fc700000000
  | 5, 5 => 0xfffc07fcff9ffff00000000f80007fc0003e0000000000f8000000ff83e0000000000f80000000003ff801f83f06
  | 5, 6 => 0xf80000000003fff1fff3fffffe07fe0fffbfc71fc73ffdf8007800ffe3e0000000000f80078000003e0000000000
  | 5, 7 => 0xffff871ce397fffe0000000f8007fffffe3e0000000000fffc7fffff9fff81fffff06ff1c7fffe397e001fffc000
  | 5, 8 => 0xffffffff0003ffffe003ff8ffff87fcff9ffffe1f83f06
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x36013606c000c302c318600061b0610c200036a0340680001a00100200924092400001248000492000006490920
  | 0, 1 => 0x6000400200416000124800738000000925c0db6edb5b68036da24949200924edb49200124b9246da00db06db1b60
  | 0, 2 => 0x136017e0fc1840005682d060b0c0f1ce394200034528a5700050a21448400042805026800481602c4200020500a1
  | 0, 3 => 0x78005db6b6dde001124a49742497fff2481000176d89202124f924ffe080016492db01b6c1ffcff9c600076d2da7
  | 0, 4 => 0xd140d14e3943c702c338e50d140000c316c28a000061aa81680000366800a00000189c920000001dedb7fffffff
  | 0, 5 => 0x2124b924ffe0849200036d81db41db4ff9c7ff06db3fe71db40000db1c56805683f0617e01360fc1856800003606
  | 0, 6 => 0xfdb6ddb6fffff249124a497bfffbb6dfffef6da00036dfbc920000925e1ffe892524885b68000492084936493ff8
  | 0, 7 => 0x17e017e06c185b001b000060e180f1ca2943c703c718650e1806180017430c030c002c81b001b0007000c000c000
  | 0, 8 => 0x86db0249000109257ffc92042493fff248109241b6c0001ed81ffcb69c7ff07ff1b671ed806d8001c5b005f82d06
  | 0, 9 => 0x2000e0000063fffe1b6f6dffedb5fffb6dff249124a497dfffbfff6dbf7b6c1b6c007dc920492001e1ffe8925248
  | 0, 10 => 0xe36ffb6f6de3800f800c018e002400200420dbe89252488003a00100210925edbc9204001600300008493e491b78
  | 0, 11 => 0xd1c081cc394607076f2de7081c0d1ca3942c702c718e1081c081c0387fb6f9b6c01ffdb7e003db7fe00ff6dedbf
  | 0, 12 => 0x881fa81d03a60dfe8925248801fa00901210925edfc9204009681f00808493e491bf82004e80403e0387038700e5
  | 0, 13 => 0x13e013e07c0843804380702fedfeedf03fff6ffa07f6fff81ffdbfb7ffadffedfdbf9e81fe81f03e7a0490048091
  | 0, 14 => 0x42497bef24810105c38c1002124f9247de08083c08071816e016e01c185780438370618e01df4be9c43805782f06
  | 0, 15 => 0xfdf7f0e3df7fe38ff7defbff3effbef7debc38fc38c71af0824082104a438ec38470a83efa2494922038e8104208
  | 1, 0 => 0x7000700e0101000100200407000200400008001c0080001000100e003e3ffe3fc7fb18fc18fc1f8ffbefdbec71f
  | 1, 1 => 0xd140904e394241034538e501040904e3800000000208001040000410000002410820170017a0f4183c003c538a5
  | 1, 2 => 0xa1c0f1c238438603c708250a080f1ca29408203c708200000041000000820082000007040f04e390247024738e1
  | 1, 3 => 0x71c0f1c61801c702c338e0071c0708e1103c7028710e1071c0208410010400000000030c0f1ce3801c203c73824
  | 1, 4 => 0xe180f1ca2943c503c538e50d140d14e394304034528a50f100710e214307030720e50c100d14a29430401042085
  | 1, 5 => 0xf5d0f5de3943cf23c73aed0f1c0f1ce3943c703c738e50f1c0f1ce3943c7018630c50f1c0f1ce3943c603c738a5
  | 1, 6 => 0x1ffc1f7cff9c7ef03c73ee77f1c5fbef7dc7df07ff3fe71f1c1fbcf79c3df6fdf7bed0f7daf5debb43df07df3be5
  | 1, 7 => 0x4f5d0fdfe3947f707ff3de71ffc1ffcef9c7f703f738e7bfbe8f1cfbfe3efa3c73aed2f3c8f1cfbf47ef07ef3fe7
  | 1, 8 => 0x1201120fc000000000240001200000480000004480900ef1fef1fe3f63c7ebc778eddfdf0fdfe39e3f7c3d778e5
  | 1, 9 => 0x124017e0b41809005f809000000048000000900090000007201720fc1047804783f0215a01120fc1844805683f06
  | 1, 10 => 0x7e00740e8105f804b8170207e00240480012000000000036017e0fc001d005f8390412e017e03c085b005f80906
  | 1, 11 => 0x15a015a0fc1852005682d0617800780f01853805382706148015a0b4185200120240607e017e06c001f804d83f00
  | 1, 12 => 0x17e017e0fc185f805f83f0617e017e0fc185f801b0360617e017e0fc185f005f83d0616c017e0b4185e805e83f06
  | 1, 13 => 0x7fe05ff6fedc7fb07ff3fe71fe01ff4fe9c5fb6ffb7f6e17edb7e9fd385fb07fb3f6617e917e9fc185f925f83f4e
  | 1, 14 => 0x1ffc1ffcfd9c7fe05fe3f07bff697e0ff7e5fda5f83f4e37e497e0ff787fd07fd3fe71ffc1fecff9c7fd05f83fc7
  | 1, 15 => 0x1240000490000006490920f7e3f7e3fc7a5f8edf87f0edffb17fbfc1e5fec5fa7f0657e917fbfc187fe07ff3fa7
  | 2, 0 => 0xf1c0f1cf3943cf03c73ae50f1c1f3ce79484926493ff81db41924ff9c649076d3fe701241924ff8000000002480
  | 2, 1 => 0x1fe41ff4ff9c5f907f93fe617e017e0fe185f905f83f4617e01fe4fc987ef07cf3fe71f3c1fbcff9c3cf07cf3fe5
  | 2, 2 => 0xf1c0f9ce3943d703d738e51ed81ffc249c69207ff2da702481ffc2480000012400000248024800007fd07f93fe7
  | 2, 3 => 0x1ff81ffcfc9c7fa07ff3fa717e81ffcfc985f805fc3f0617e817e8fc187f707ff39e71f5c1ffcf79c3d707ff39e5
  | 2, 4 => 0x17f017e0fc183ff03d73ae50f9c0f1ce3941ff009212400490000000005fb07ff3fe60f7c1ffcff940db07ff3fe0
  | 2, 5 => 0x1c900490921c5ff07ff3f660ffc1ffcef941ff07ff1b6017fc1fecff983ff07df3fe507fc1b6cff805ff05fa3f46
  | 2, 6 => 0x1f9c1fbcf79c76d076d3fe71c901db4b69c7fc07fd3fa71ff017f0fe1c7e707ef3de71f9c0f9cf39c724076d2da7
  | 2, 7 => 0x1ffc1ffcff9c7ff07ff3fe71ff81ffcfe9c7f707ff3de71ed81ffcb69c7fd07fd3fe71ff01ff4fe9c7ef07ef3fe7
  | 2, 8 => 0x1ffc1ffcff9c7ff07ff3fe71ffc1ffcff9c7ff07ff3fe71ffc17f8ff1c7ff03f73ee71ffc06d8db1c7ff07ff3fe7
  | 2, 9 => 0x7ffc5ffeffdc7ff6fff7fef1ffdbffdffbc7ff47ff7fe71ffc9ffcffbc7ff07ff3fe71ffc1ffcff9c7ff07ff3fe7
  | 2, 10 => 0x200000037ffc7ffffe79fff1ffdff9d7ff47ffffe742491fff2482fffa7ff3fff9ffe9ffcffbcfff27ff3fff
  | 2, 11 => 0x124a904eba0049280012480000000000000491e493fe001207924fc800411e4939e000007924248000010000000
  | 2, 12 => 0x20007924b6c084916493ff021205120fe4084112413cf02000400092400493e491b680124b924ffa00492c483f48
  | 2, 13 => 0x6125f927ffe2f6dbe493fff7924fdb6fffc8db7edb7ff82124f924ffe08493e493ff82124f924ffe0849380036d8
  | 2, 14 => 0xf1c4f1ce3943c70bc738e502087f3c24809c93fc93ffc2524fd24fff3c79fe79fffae93ff93fffe7849fe49fff8
  | 2, 15 => 0xf3cbf3cffb43cf2bc73aed0f1c0f1ce3941cf28821248232cff3cffe08493f4d3ff8232cfb2cffe03c71fcf39e5
  | 3, 0 => 0x2f3cff3cfff4bcf3bc73efd2d34fd34fff4bcf17cf3ff52f1c4f1cf3d4b0411042495273cfb2cffe094d3e493ff8
  | 3, 1 => 0x7e4a24049208d93ff93ff82124fda4ffe08d93ed93ff817e07fe4fc985f815f83f0617e037e0fc180901ff90920
  | 3, 2 => 0x37e45fe4ffd8df815f83f963480448092589f93ed93ff825a4f924ffe05f92ff93fee17e4b7e0fd385f805f83f06
  | 3, 3 => 0x236cfb6cffe07ff1fff3fe71ffc5ffcff9c7ff0fff3fe702487ffc2480df93ff93ffe37e4f7e0ff78d693f693ffe
  | 3, 4 => 0x25b4f924ffe07ff2fff3fef1ffc1ffcff9c5ff2dfa3f4e0ffcaf5cebb41ff28921248236cfffcffe08493f6d3ff8
  | 3, 5 => 0x3ffcfffcfffcfff3fff3fff3db4fdb4fffcfff17ff3ff73ff057f0fe5cfe713e73cf73c904490925c9ff3edb3ff8
  | 3, 6 => 0x42084f9e20810001124800002497b6d24800924fff4920024937e924000924bd7482002492249000000000000000
  | 3, 7 => 0x436dffff6da10925fffc92042497fff24810925fffc920424966db00010001f6d892042485ffe248109015fc8900
  | 3, 8 => 0x47497fffe4911925fffe924f2ebffff3ceba97ffffc9f9e24bffff24e18927fffc938dedb7fff249de925fffedb7
  | 3, 9 => 0x46597fff24803d74fff79e50f5d2f5de3943c703c738e5075d224941010d35ffff9e042497fffa6810d35fffd960
  | 3, 10 => 0x43697fff6c813d75ffff9e54f5d6fdfe3953965fffe9a54f5c5ffee7953c713e7b8e54c10449282151d75fffd960
  | 3, 11 => 0x47e97fff6c811b25fffc92017e93ffdfc985fa4dfa7f0617e017e0fc181fa4892520043697ffffc810925fffed20
  | 3, 12 => 0x42497fffb6810db5fffdb6057e97ffffc995fa5dfeff0656c97fffb4995fa17ffbf2657e057f2fc195201124a406
  | 3, 13 => 0x47fd7fff6d811b65fffc9201ffd3ffdff9c7ff07ff3fe717fd37e9fd183ff4bd77ae507fd224949010db5fffffe0
  | 3, 14 => 0x36da24949217ff5fffffe75ffd7fffff9d7b65fffeda75ffc5ffeff9d7fc15fcbf875f9c4f9ef39d7241124a487
  | 3, 15 => 0x636dffffffe18925fffedb06124fdb6ffe18001124a490436dffff6da10925fffc920236dfb6dffe08493e493ff8
  | 4, 0 => 0x17edb7e9fd39bdf7ffffffd6e597fffb6d5b4d3f6dbffd6f1c4f9ef3d43df6bd77aed636dffffffe18db7ffffff8
  | 4, 1 => 0x7ed97fffb6ddf6d3f6dbfff7ffc5ffeffdc7ff6fff7fef77edfffffff9db25fffedb675a4fdb6fff9df815fcbf96
  | 4, 2 => 0x87ffa24949221b6c892400085b6a00049221ff8092124087f2024048021e780821040849200000001fff7fffffff
  | 4, 3 => 0x97ffb2e95d2bbfffa97d2f98fffaa5d4ba79fff892d258dfffa6db493efffe89276df87ffbb6d6da21ffe8925248
  | 4, 4 => 0x87ffaf5d69a21ffe996524887ffab4deba21ffe89272c887ffab4d69a21ffe9d27a4c87ffa649c933dfffcbad75a
  | 4, 5 => 0x8fffa659cb363f7cbd778e58edb2f5da2963efabc73aed8db6ad14ebb63ff83d73ae58f9e0f1ce39632481042085
  | 4, 6 => 0x87ffa6c949221ffecda7f4887ffa249d9221ffecda5b488fffaf5debb63ffebd77aed8fffaf5debb63ffebd77aed
  | 4, 7 => 0x97fb37e9fc1a5b6cdfa6d0697f6b7e0fd3a56dad683f4e97fe17e8fd1a5fc85f83f0694920480901a1ffedfa5b48
  | 4, 8 => 0x87ffbb6dffa21ffe89276c887ffbb6d6da25ffedfa7f4e97ffb7e9fd3a5ffedfa7f4e97ffb7e9fd3a5ffe9b2764e
  | 4, 9 => 0x9f9e0f9cf39e7248124248797ffbffdfdba3ffefff7bed87ffbffd6da21ffe9b6524897ffbfedffba3ffefdf7fed
  | 4, 10 => 0x9fdf3ffdf79e7b6cfff6da79ffebffcffbe7fdaffd3fef9fbebfbcffbe76daf6d3fef9ffe1ffcff9e7fc85fc3f87
  | 4, 11 => 0x9fffbffdffbe7ffefff7fef9fffbffdffbe7ffedfe7fcf9fffafddfbbe7ffe9b676cf9fff3ffdff9e7fecfff7fa7
  | 4, 12 => 0xa492400092421fffedb5b6887ffe24949227ffefff7fef9fffbffdffbe7ffefff7fef9fffbffdffbe7ffefff7fef
  | 4, 13 => 0xafffef5dfbf6bfff99676ddadb6fd34fff6be793c73cf5a7fffb6dffe29fff89276d8a7fffb6dffe296dbe493ff8
  | 4, 14 => 0xbdb6fdb4fffefff97ff3ff7b7ffffedfffadfffdfa7fdeb7ffe6c9db7ad6dbf693ffeb7f257e0fe5abffffdf7ffd
  | 4, 15 => 0xc7ffffff6da31fff9b6d248c7ffffff6da31b6dfffc920c49244920002fffffff7fffbffffffdfffeffff9b676df
  | 5, 0 => 0xd7ffe6dbd93b5b6dfffed26d7f257f2fc1b3fffffffbedcfffefdfebb73fff9b6f2cdcedb7fffa6973e793e7b8e5
  | 5, 1 => 0xe5b6fdb6ffe37ffffffffefdfffffffffbf7fff9b6f6cfdedb7fffb69f7ff97ffbfe7d7fffffffdbb5fffdfeff4e
  | 5, 2 => 0xfc93e493927ffb6d1b6e497fdb6c492db7ff24976dadb7fc924492925f9fffffffff8e7ffe6dbdb639b6dfffedb0
  | 5, 3 => 0xfe9a4f9eb2dffa691a6a497fd964d96f3dff659124b4d7fc924d96b2dffe491e4bc97fcf3f4f39e7ff27fb27e4ff
  | 5, 4 => 0xfff246d2da5ffb495fcad97fed246d2925ff6c956cbf97fdb24492da5ff24956cad97ff9e4f9ef3dffe791a6b4d7
  | 5, 5 => 0xfffe5ffeffdffff91b6b6d7feda5ffeb6dffb691b6a497fdb65db6ffdff6d9124b6d7fc925db6b6dfffc95fcbf97
  | 5, 6 => 0xfedb66db925ffffbfffbffffff6fff6fffffefbfefbffffdb6fdb6fffff6db924b6dffc927db6b6dff249924a497
  | 5, 7 => 0xffffefdffbffffff9b6f6dfffffffffffffffff9b6f6dfffff7fffffdfffedfffffb7ffdf7ffff7dffb6dfffedb7
  | 5, 8 => 0xfffffffffffffffffffffffffffffffffffffffdfeffdf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 708 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 708 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 708 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 708 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_c0 : span (Z 2) 1 0 = true := by decide +kernel
private theorem z2_b0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok z2_c0
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c0 : span (Z 3) 32 0 = true := by decide +kernel
private theorem z3_b0 : ∀ i, 0 ≤ i → i < 32 → Z 3 i = true := span_ok z3_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c1 : span (Z 3) 32 32 = true := by decide +kernel
private theorem z3_b1 : ∀ i, 32 ≤ i → i < 64 → Z 3 i = true := span_ok z3_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c2 : span (Z 3) 14 64 = true := by decide +kernel
private theorem z3_b2 : ∀ i, 64 ≤ i → i < 78 → Z 3 i = true := span_ok z3_c2
private theorem z3_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 3 i = true := range_split z3_b0 z3_b1
private theorem z3_m1_0 : ∀ i, 0 ≤ i → i < 78 → Z 3 i = true := range_split z3_m0_0 z3_b2
private theorem z3 : ∀ i, 0 ≤ i → i < 78 → Z 3 i = true := z3_m1_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 32 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := span_ok z4_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c1 : span (Z 4) 32 32 = true := by decide +kernel
private theorem z4_b1 : ∀ i, 32 ≤ i → i < 64 → Z 4 i = true := span_ok z4_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c2 : span (Z 4) 32 64 = true := by decide +kernel
private theorem z4_b2 : ∀ i, 64 ≤ i → i < 96 → Z 4 i = true := span_ok z4_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c3 : span (Z 4) 32 96 = true := by decide +kernel
private theorem z4_b3 : ∀ i, 96 ≤ i → i < 128 → Z 4 i = true := span_ok z4_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c4 : span (Z 4) 32 128 = true := by decide +kernel
private theorem z4_b4 : ∀ i, 128 ≤ i → i < 160 → Z 4 i = true := span_ok z4_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c5 : span (Z 4) 32 160 = true := by decide +kernel
private theorem z4_b5 : ∀ i, 160 ≤ i → i < 192 → Z 4 i = true := span_ok z4_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c6 : span (Z 4) 32 192 = true := by decide +kernel
private theorem z4_b6 : ∀ i, 192 ≤ i → i < 224 → Z 4 i = true := span_ok z4_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c7 : span (Z 4) 32 224 = true := by decide +kernel
private theorem z4_b7 : ∀ i, 224 ≤ i → i < 256 → Z 4 i = true := span_ok z4_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c8 : span (Z 4) 32 256 = true := by decide +kernel
private theorem z4_b8 : ∀ i, 256 ≤ i → i < 288 → Z 4 i = true := span_ok z4_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c9 : span (Z 4) 32 288 = true := by decide +kernel
private theorem z4_b9 : ∀ i, 288 ≤ i → i < 320 → Z 4 i = true := span_ok z4_c9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c10 : span (Z 4) 32 320 = true := by decide +kernel
private theorem z4_b10 : ∀ i, 320 ≤ i → i < 352 → Z 4 i = true := span_ok z4_c10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c11 : span (Z 4) 32 352 = true := by decide +kernel
private theorem z4_b11 : ∀ i, 352 ≤ i → i < 384 → Z 4 i = true := span_ok z4_c11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c12 : span (Z 4) 32 384 = true := by decide +kernel
private theorem z4_b12 : ∀ i, 384 ≤ i → i < 416 → Z 4 i = true := span_ok z4_c12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c13 : span (Z 4) 32 416 = true := by decide +kernel
private theorem z4_b13 : ∀ i, 416 ≤ i → i < 448 → Z 4 i = true := span_ok z4_c13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c14 : span (Z 4) 32 448 = true := by decide +kernel
private theorem z4_b14 : ∀ i, 448 ≤ i → i < 480 → Z 4 i = true := span_ok z4_c14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c15 : span (Z 4) 32 480 = true := by decide +kernel
private theorem z4_b15 : ∀ i, 480 ≤ i → i < 512 → Z 4 i = true := span_ok z4_c15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c16 : span (Z 4) 32 512 = true := by decide +kernel
private theorem z4_b16 : ∀ i, 512 ≤ i → i < 544 → Z 4 i = true := span_ok z4_c16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c17 : span (Z 4) 3 544 = true := by decide +kernel
private theorem z4_b17 : ∀ i, 544 ≤ i → i < 547 → Z 4 i = true := span_ok z4_c17
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := range_split z4_b0 z4_b1
private theorem z4_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 4 i = true := range_split z4_b2 z4_b3
private theorem z4_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 4 i = true := range_split z4_b4 z4_b5
private theorem z4_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 4 i = true := range_split z4_b6 z4_b7
private theorem z4_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 4 i = true := range_split z4_b8 z4_b9
private theorem z4_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 4 i = true := range_split z4_b10 z4_b11
private theorem z4_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 4 i = true := range_split z4_b12 z4_b13
private theorem z4_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 4 i = true := range_split z4_b14 z4_b15
private theorem z4_m0_8 : ∀ i, 512 ≤ i → i < 547 → Z 4 i = true := range_split z4_b16 z4_b17
private theorem z4_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 4 i = true := range_split z4_m0_0 z4_m0_1
private theorem z4_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 4 i = true := range_split z4_m0_2 z4_m0_3
private theorem z4_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 4 i = true := range_split z4_m0_4 z4_m0_5
private theorem z4_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 4 i = true := range_split z4_m0_6 z4_m0_7
private theorem z4_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 4 i = true := range_split z4_m1_0 z4_m1_1
private theorem z4_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 4 i = true := range_split z4_m1_2 z4_m1_3
private theorem z4_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 4 i = true := range_split z4_m2_0 z4_m2_1
private theorem z4_m4_0 : ∀ i, 0 ≤ i → i < 547 → Z 4 i = true := range_split z4_m3_0 z4_m0_8
private theorem z4 : ∀ i, 0 ≤ i → i < 547 → Z 4 i = true := z4_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c0 : span (Z 5) 32 0 = true := by decide +kernel
private theorem z5_b0 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := span_ok z5_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c1 : span (Z 5) 32 32 = true := by decide +kernel
private theorem z5_b1 : ∀ i, 32 ≤ i → i < 64 → Z 5 i = true := span_ok z5_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c2 : span (Z 5) 32 64 = true := by decide +kernel
private theorem z5_b2 : ∀ i, 64 ≤ i → i < 96 → Z 5 i = true := span_ok z5_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c3 : span (Z 5) 32 96 = true := by decide +kernel
private theorem z5_b3 : ∀ i, 96 ≤ i → i < 128 → Z 5 i = true := span_ok z5_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c4 : span (Z 5) 32 128 = true := by decide +kernel
private theorem z5_b4 : ∀ i, 128 ≤ i → i < 160 → Z 5 i = true := span_ok z5_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c5 : span (Z 5) 32 160 = true := by decide +kernel
private theorem z5_b5 : ∀ i, 160 ≤ i → i < 192 → Z 5 i = true := span_ok z5_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c6 : span (Z 5) 32 192 = true := by decide +kernel
private theorem z5_b6 : ∀ i, 192 ≤ i → i < 224 → Z 5 i = true := span_ok z5_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c7 : span (Z 5) 32 224 = true := by decide +kernel
private theorem z5_b7 : ∀ i, 224 ≤ i → i < 256 → Z 5 i = true := span_ok z5_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c8 : span (Z 5) 32 256 = true := by decide +kernel
private theorem z5_b8 : ∀ i, 256 ≤ i → i < 288 → Z 5 i = true := span_ok z5_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c9 : span (Z 5) 32 288 = true := by decide +kernel
private theorem z5_b9 : ∀ i, 288 ≤ i → i < 320 → Z 5 i = true := span_ok z5_c9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c10 : span (Z 5) 32 320 = true := by decide +kernel
private theorem z5_b10 : ∀ i, 320 ≤ i → i < 352 → Z 5 i = true := span_ok z5_c10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c11 : span (Z 5) 32 352 = true := by decide +kernel
private theorem z5_b11 : ∀ i, 352 ≤ i → i < 384 → Z 5 i = true := span_ok z5_c11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c12 : span (Z 5) 32 384 = true := by decide +kernel
private theorem z5_b12 : ∀ i, 384 ≤ i → i < 416 → Z 5 i = true := span_ok z5_c12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c13 : span (Z 5) 32 416 = true := by decide +kernel
private theorem z5_b13 : ∀ i, 416 ≤ i → i < 448 → Z 5 i = true := span_ok z5_c13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c14 : span (Z 5) 32 448 = true := by decide +kernel
private theorem z5_b14 : ∀ i, 448 ≤ i → i < 480 → Z 5 i = true := span_ok z5_c14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c15 : span (Z 5) 32 480 = true := by decide +kernel
private theorem z5_b15 : ∀ i, 480 ≤ i → i < 512 → Z 5 i = true := span_ok z5_c15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c16 : span (Z 5) 32 512 = true := by decide +kernel
private theorem z5_b16 : ∀ i, 512 ≤ i → i < 544 → Z 5 i = true := span_ok z5_c16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c17 : span (Z 5) 32 544 = true := by decide +kernel
private theorem z5_b17 : ∀ i, 544 ≤ i → i < 576 → Z 5 i = true := span_ok z5_c17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c18 : span (Z 5) 32 576 = true := by decide +kernel
private theorem z5_b18 : ∀ i, 576 ≤ i → i < 608 → Z 5 i = true := span_ok z5_c18
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c19 : span (Z 5) 32 608 = true := by decide +kernel
private theorem z5_b19 : ∀ i, 608 ≤ i → i < 640 → Z 5 i = true := span_ok z5_c19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c20 : span (Z 5) 32 640 = true := by decide +kernel
private theorem z5_b20 : ∀ i, 640 ≤ i → i < 672 → Z 5 i = true := span_ok z5_c20
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c21 : span (Z 5) 32 672 = true := by decide +kernel
private theorem z5_b21 : ∀ i, 672 ≤ i → i < 704 → Z 5 i = true := span_ok z5_c21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c22 : span (Z 5) 32 704 = true := by decide +kernel
private theorem z5_b22 : ∀ i, 704 ≤ i → i < 736 → Z 5 i = true := span_ok z5_c22
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c23 : span (Z 5) 32 736 = true := by decide +kernel
private theorem z5_b23 : ∀ i, 736 ≤ i → i < 768 → Z 5 i = true := span_ok z5_c23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c24 : span (Z 5) 32 768 = true := by decide +kernel
private theorem z5_b24 : ∀ i, 768 ≤ i → i < 800 → Z 5 i = true := span_ok z5_c24
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c25 : span (Z 5) 32 800 = true := by decide +kernel
private theorem z5_b25 : ∀ i, 800 ≤ i → i < 832 → Z 5 i = true := span_ok z5_c25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c26 : span (Z 5) 32 832 = true := by decide +kernel
private theorem z5_b26 : ∀ i, 832 ≤ i → i < 864 → Z 5 i = true := span_ok z5_c26
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c27 : span (Z 5) 32 864 = true := by decide +kernel
private theorem z5_b27 : ∀ i, 864 ≤ i → i < 896 → Z 5 i = true := span_ok z5_c27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c28 : span (Z 5) 32 896 = true := by decide +kernel
private theorem z5_b28 : ∀ i, 896 ≤ i → i < 928 → Z 5 i = true := span_ok z5_c28
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c29 : span (Z 5) 32 928 = true := by decide +kernel
private theorem z5_b29 : ∀ i, 928 ≤ i → i < 960 → Z 5 i = true := span_ok z5_c29
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c30 : span (Z 5) 32 960 = true := by decide +kernel
private theorem z5_b30 : ∀ i, 960 ≤ i → i < 992 → Z 5 i = true := span_ok z5_c30
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c31 : span (Z 5) 32 992 = true := by decide +kernel
private theorem z5_b31 : ∀ i, 992 ≤ i → i < 1024 → Z 5 i = true := span_ok z5_c31
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c32 : span (Z 5) 32 1024 = true := by decide +kernel
private theorem z5_b32 : ∀ i, 1024 ≤ i → i < 1056 → Z 5 i = true := span_ok z5_c32
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c33 : span (Z 5) 32 1056 = true := by decide +kernel
private theorem z5_b33 : ∀ i, 1056 ≤ i → i < 1088 → Z 5 i = true := span_ok z5_c33
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c34 : span (Z 5) 32 1088 = true := by decide +kernel
private theorem z5_b34 : ∀ i, 1088 ≤ i → i < 1120 → Z 5 i = true := span_ok z5_c34
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c35 : span (Z 5) 32 1120 = true := by decide +kernel
private theorem z5_b35 : ∀ i, 1120 ≤ i → i < 1152 → Z 5 i = true := span_ok z5_c35
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c36 : span (Z 5) 32 1152 = true := by decide +kernel
private theorem z5_b36 : ∀ i, 1152 ≤ i → i < 1184 → Z 5 i = true := span_ok z5_c36
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c37 : span (Z 5) 32 1184 = true := by decide +kernel
private theorem z5_b37 : ∀ i, 1184 ≤ i → i < 1216 → Z 5 i = true := span_ok z5_c37
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c38 : span (Z 5) 32 1216 = true := by decide +kernel
private theorem z5_b38 : ∀ i, 1216 ≤ i → i < 1248 → Z 5 i = true := span_ok z5_c38
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c39 : span (Z 5) 32 1248 = true := by decide +kernel
private theorem z5_b39 : ∀ i, 1248 ≤ i → i < 1280 → Z 5 i = true := span_ok z5_c39
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c40 : span (Z 5) 32 1280 = true := by decide +kernel
private theorem z5_b40 : ∀ i, 1280 ≤ i → i < 1312 → Z 5 i = true := span_ok z5_c40
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c41 : span (Z 5) 31 1312 = true := by decide +kernel
private theorem z5_b41 : ∀ i, 1312 ≤ i → i < 1343 → Z 5 i = true := span_ok z5_c41
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 5 i = true := range_split z5_b10 z5_b11
private theorem z5_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 5 i = true := range_split z5_b12 z5_b13
private theorem z5_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 5 i = true := range_split z5_b14 z5_b15
private theorem z5_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 5 i = true := range_split z5_b16 z5_b17
private theorem z5_m0_9 : ∀ i, 576 ≤ i → i < 640 → Z 5 i = true := range_split z5_b18 z5_b19
private theorem z5_m0_10 : ∀ i, 640 ≤ i → i < 704 → Z 5 i = true := range_split z5_b20 z5_b21
private theorem z5_m0_11 : ∀ i, 704 ≤ i → i < 768 → Z 5 i = true := range_split z5_b22 z5_b23
private theorem z5_m0_12 : ∀ i, 768 ≤ i → i < 832 → Z 5 i = true := range_split z5_b24 z5_b25
private theorem z5_m0_13 : ∀ i, 832 ≤ i → i < 896 → Z 5 i = true := range_split z5_b26 z5_b27
private theorem z5_m0_14 : ∀ i, 896 ≤ i → i < 960 → Z 5 i = true := range_split z5_b28 z5_b29
private theorem z5_m0_15 : ∀ i, 960 ≤ i → i < 1024 → Z 5 i = true := range_split z5_b30 z5_b31
private theorem z5_m0_16 : ∀ i, 1024 ≤ i → i < 1088 → Z 5 i = true := range_split z5_b32 z5_b33
private theorem z5_m0_17 : ∀ i, 1088 ≤ i → i < 1152 → Z 5 i = true := range_split z5_b34 z5_b35
private theorem z5_m0_18 : ∀ i, 1152 ≤ i → i < 1216 → Z 5 i = true := range_split z5_b36 z5_b37
private theorem z5_m0_19 : ∀ i, 1216 ≤ i → i < 1280 → Z 5 i = true := range_split z5_b38 z5_b39
private theorem z5_m0_20 : ∀ i, 1280 ≤ i → i < 1343 → Z 5 i = true := range_split z5_b40 z5_b41
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 5 i = true := range_split z5_m0_6 z5_m0_7
private theorem z5_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 5 i = true := range_split z5_m0_8 z5_m0_9
private theorem z5_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 5 i = true := range_split z5_m0_10 z5_m0_11
private theorem z5_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 5 i = true := range_split z5_m0_12 z5_m0_13
private theorem z5_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m0_14 z5_m0_15
private theorem z5_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 5 i = true := range_split z5_m0_16 z5_m0_17
private theorem z5_m1_9 : ∀ i, 1152 ≤ i → i < 1280 → Z 5 i = true := range_split z5_m0_18 z5_m0_19
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 5 i = true := range_split z5_m1_4 z5_m1_5
private theorem z5_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m1_6 z5_m1_7
private theorem z5_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 5 i = true := range_split z5_m1_8 z5_m1_9
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m2_2 z5_m2_3
private theorem z5_m3_2 : ∀ i, 1024 ≤ i → i < 1343 → Z 5 i = true := range_split z5_m2_4 z5_m0_20
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m3_0 z5_m3_1
private theorem z5_m5_0 : ∀ i, 0 ≤ i → i < 1343 → Z 5 i = true := range_split z5_m4_0 z5_m3_2
private theorem z5 : ∀ i, 0 ≤ i → i < 1343 → Z 5 i = true := z5_m5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c0 : span (Z 6) 32 0 = true := by decide +kernel
private theorem z6_b0 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := span_ok z6_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c1 : span (Z 6) 32 32 = true := by decide +kernel
private theorem z6_b1 : ∀ i, 32 ≤ i → i < 64 → Z 6 i = true := span_ok z6_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c2 : span (Z 6) 32 64 = true := by decide +kernel
private theorem z6_b2 : ∀ i, 64 ≤ i → i < 96 → Z 6 i = true := span_ok z6_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c3 : span (Z 6) 32 96 = true := by decide +kernel
private theorem z6_b3 : ∀ i, 96 ≤ i → i < 128 → Z 6 i = true := span_ok z6_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c4 : span (Z 6) 32 128 = true := by decide +kernel
private theorem z6_b4 : ∀ i, 128 ≤ i → i < 160 → Z 6 i = true := span_ok z6_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c5 : span (Z 6) 32 160 = true := by decide +kernel
private theorem z6_b5 : ∀ i, 160 ≤ i → i < 192 → Z 6 i = true := span_ok z6_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c6 : span (Z 6) 32 192 = true := by decide +kernel
private theorem z6_b6 : ∀ i, 192 ≤ i → i < 224 → Z 6 i = true := span_ok z6_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c7 : span (Z 6) 32 224 = true := by decide +kernel
private theorem z6_b7 : ∀ i, 224 ≤ i → i < 256 → Z 6 i = true := span_ok z6_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c8 : span (Z 6) 32 256 = true := by decide +kernel
private theorem z6_b8 : ∀ i, 256 ≤ i → i < 288 → Z 6 i = true := span_ok z6_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c9 : span (Z 6) 32 288 = true := by decide +kernel
private theorem z6_b9 : ∀ i, 288 ≤ i → i < 320 → Z 6 i = true := span_ok z6_c9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c10 : span (Z 6) 32 320 = true := by decide +kernel
private theorem z6_b10 : ∀ i, 320 ≤ i → i < 352 → Z 6 i = true := span_ok z6_c10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c11 : span (Z 6) 32 352 = true := by decide +kernel
private theorem z6_b11 : ∀ i, 352 ≤ i → i < 384 → Z 6 i = true := span_ok z6_c11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c12 : span (Z 6) 32 384 = true := by decide +kernel
private theorem z6_b12 : ∀ i, 384 ≤ i → i < 416 → Z 6 i = true := span_ok z6_c12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c13 : span (Z 6) 32 416 = true := by decide +kernel
private theorem z6_b13 : ∀ i, 416 ≤ i → i < 448 → Z 6 i = true := span_ok z6_c13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c14 : span (Z 6) 32 448 = true := by decide +kernel
private theorem z6_b14 : ∀ i, 448 ≤ i → i < 480 → Z 6 i = true := span_ok z6_c14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c15 : span (Z 6) 32 480 = true := by decide +kernel
private theorem z6_b15 : ∀ i, 480 ≤ i → i < 512 → Z 6 i = true := span_ok z6_c15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c16 : span (Z 6) 32 512 = true := by decide +kernel
private theorem z6_b16 : ∀ i, 512 ≤ i → i < 544 → Z 6 i = true := span_ok z6_c16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c17 : span (Z 6) 32 544 = true := by decide +kernel
private theorem z6_b17 : ∀ i, 544 ≤ i → i < 576 → Z 6 i = true := span_ok z6_c17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c18 : span (Z 6) 32 576 = true := by decide +kernel
private theorem z6_b18 : ∀ i, 576 ≤ i → i < 608 → Z 6 i = true := span_ok z6_c18
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c19 : span (Z 6) 32 608 = true := by decide +kernel
private theorem z6_b19 : ∀ i, 608 ≤ i → i < 640 → Z 6 i = true := span_ok z6_c19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c20 : span (Z 6) 32 640 = true := by decide +kernel
private theorem z6_b20 : ∀ i, 640 ≤ i → i < 672 → Z 6 i = true := span_ok z6_c20
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c21 : span (Z 6) 32 672 = true := by decide +kernel
private theorem z6_b21 : ∀ i, 672 ≤ i → i < 704 → Z 6 i = true := span_ok z6_c21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c22 : span (Z 6) 24 704 = true := by decide +kernel
private theorem z6_b22 : ∀ i, 704 ≤ i → i < 728 → Z 6 i = true := span_ok z6_c22
private theorem z6_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := range_split z6_b0 z6_b1
private theorem z6_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 6 i = true := range_split z6_b2 z6_b3
private theorem z6_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 6 i = true := range_split z6_b4 z6_b5
private theorem z6_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 6 i = true := range_split z6_b6 z6_b7
private theorem z6_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 6 i = true := range_split z6_b8 z6_b9
private theorem z6_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 6 i = true := range_split z6_b10 z6_b11
private theorem z6_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 6 i = true := range_split z6_b12 z6_b13
private theorem z6_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 6 i = true := range_split z6_b14 z6_b15
private theorem z6_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 6 i = true := range_split z6_b16 z6_b17
private theorem z6_m0_9 : ∀ i, 576 ≤ i → i < 640 → Z 6 i = true := range_split z6_b18 z6_b19
private theorem z6_m0_10 : ∀ i, 640 ≤ i → i < 704 → Z 6 i = true := range_split z6_b20 z6_b21
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 728 → Z 6 i = true := range_split z6_m0_10 z6_b22
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 728 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 728 → Z 6 i = true := range_split z6_m3_0 z6_m2_2
private theorem z6 : ∀ i, 0 ≤ i → i < 728 → Z 6 i = true := z6_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c0 : span (Z 7) 32 0 = true := by decide +kernel
private theorem z7_b0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok z7_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c1 : span (Z 7) 16 32 = true := by decide +kernel
private theorem z7_b1 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok z7_c1
private theorem z7_m0_0 : ∀ i, 0 ≤ i → i < 48 → Z 7 i = true := range_split z7_b0 z7_b1
private theorem z7 : ∀ i, 0 ≤ i → i < 48 → Z 7 i = true := z7_m0_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 1 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok z8_c0
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := z8_b0
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 9 := by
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

end S_full

theorem low_full : Lower dom_63 roots_63 goal_63 9 := S_full.noCircuit

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_63_bits : ∀ r : Fin 64, roots_63.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_63_lt : ∀ r : Fin 64, dom_63.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_63 T)
    (hlow : Lower dom_63 roots_63 T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = T &&& dom_63 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [dom_63_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_63_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_63.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_63 < 2 ^ 64 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = T &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744069413593088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069413593088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744069413593088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 9 hT6 (by unfold IsConst; decide) low_full

end Six
namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [6, 15]⟩], 16⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841692015946088598571956830208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩

theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841692015946088598571956830208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 10 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841692015946088598571956830208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have dep : ∃ x : Fin 7 → Bool, (fun x : Fin 7 → Bool => (340282366841692015946088598571956830208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ (fun x : Fin 7 → Bool => (340282366841692015946088598571956830208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x :=
    ⟨fun i => (13 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340282366841692015946088598571956830208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true) ≠ (fun x : Fin 7 → Bool => (340282366841692015946088598571956830208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y' true) :=
    ⟨fun i => (13 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_108621__k10.GateElim.gate_elim 6 (fun x : Fin 7 → Bool => (340282366841692015946088598571956830208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) true u dep nc hu
  have heq : (fun y : Fin 6 → Bool => (fun x : Fin 7 → Bool => (340282366841692015946088598571956830208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446744069413593088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340282366841692015946088598571956830208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446744069413593088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_108621__k10.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_108621__k10

theorem PEqualNP.Outside.V_meta_108621__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841692015946088598571956830208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841692015946088598571956830208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_108621__k10.Seven.upper, PEqualNP.Outside.V_meta_108621__k10.Seven.lower⟩
