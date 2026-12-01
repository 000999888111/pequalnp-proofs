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

namespace PEqualNP.Outside.V_meta_109262__k10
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
def goal_63 : Nat := 0xfffffffefffefc00fffffffefffefc00fffffffefffefc00fffffffefffefc00
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(1, 17), (1, 33), (2, 10), (2, 18), (2, 34), (3, 11), (3, 19), (3, 35), (4, 12), (4, 20), (4, 36), (5, 13), (5, 21), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 10), (8, 12), (8, 24), (8, 40), (9, 11), (9, 13), (9, 25), (9, 41), (16, 17), (16, 18), (16, 20), (16, 24), (16, 48), (32, 33), (32, 34), (32, 36), (32, 40), (32, 48)]
def r1sG : List Nat := [1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 16, 16, 16, 16, 16, 32, 32, 32, 32, 32]
def r2sG : List Nat := [17, 33, 10, 18, 34, 11, 19, 35, 12, 20, 36, 13, 21, 37, 14, 22, 38, 15, 23, 39, 10, 12, 24, 40, 11, 13, 25, 41, 17, 18, 20, 24, 48, 33, 34, 36, 40, 48]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 19
  | 3 => 314
  | 4 => 1375
  | 5 => 1986
  | 6 => 822
  | 7 => 49
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xddb01dc4dc3ceb6bd7f815b0d5b91d6fd1a5f050cc1c3b9dc2392dafc0ae0785c089194d9eab9e6d901b712a7ef5d5fc50ccf6ba47fe1a4b2c034cb129f97ef11e3a77e916e047b505b5937a
  | 3, 0 => 0x343088783262718931f898563178899e315aa5d631211558302b53532f4fc7052d1d86972d14002a2c43a8e72c07b7dd2b163ee02a30342b29f97ef1283c52662692221c267b031124dcaf56241dfbc923f5447523af0ad92330db522306e3282277b484225632e220e3008920743345202f73ed1f937e691eedd1e21e35db3c1d6277951d039f5d19a81e8b19231b601767779c16cb40de16576a9e153d64631524ce5b1380646c121b3e9c11c0cc951151e48810769b670d43d1c80d2b3a2e0cc850d30b3678150b0758a30a61e4b60a0c500908311ce907d19c5507b9e0470715441206df42cd066faf19061d1edd03ce9a63035f512a006e839000291065
  | 3, 1 => 0x6110afc660d13f55603ee3db602ded995fd5e8365eda6a1a5ea85d675d719c455cc8616f5cb155cb5c7e0d885be174e75b67249d5b52afc35b4e06c15b3566235b2bc5995ae554085ac6aa5458de4b905864ed245804534c57a7a9975775df8754fef29b547f78c753faf5f753f947b952f4e88352b5fd7052af168b525f98df5257b45b50e1cda14ee301114ea1db324d98cfe34d877c3c4d6a5f2e4c5503de4ad5e12a48e2939248d86c10478e3ae2473f51f6465d16ac454e27a34512e57e43ebb525423859e9410db913410d12ef4106aa3f408a2dda3f3c3d863cbe78d73c8e07923a323fa13a02e68739accb51392621923908cbaf36e7399935dd680a
  | 3, 2 => 0xa107cb2f9d9f44899d061b999a1de31496d1960a95d045e895cc0827959b0c0e92cf8ca4928c13f38e45b3088d6085fe8ce246b28c77b0e88bdbb2338bd0f2808bb2e78b8a82a9a98a3805c689ec1ac0884e965a88339597881b4d6786fbf602859d4b5d8522c8d783dc1f848168e255801ed9db7e060a727c6abac57b1217b27a8972a4793f4176791235ca77d41f5a7754741d74c1dd767488a2157347543672ad89f27149df1c71181c9a70a961cf6f8c40886e9f940f6e18e6e86d6c1c116d51e2586d2643a66d1a03dd6ccbd1266c9531026c6a7f616a85f14c69f23f48690bdfb2681822a667cbd4546619500d65e785fd637d4f8962811e9f61692c4d
  | 3, 3 => 0xd6b2df56d4da551fd4c18648d1ec7a0fd14f3874d1487a6dcefcd133ceb0a0deca416fe1c9823a30c8941017c87a44b3c7e2258bc668aea9c553aee8c4fdace5c3b37bb7c39beb1ac38b74dac2ec16dbc2b8c0fdc2b368c9c2a5a54ac296ab38c29261b4c2392dafc0a9047fc09e9cd2be001948bdd14646bd08ec89bb68ced7babc12dab9100f9ab761f901b5e505f6b5d29571b493c07cb420bb3eb296326cb292777bb26fe4ffb111fc23b0a42370af9ec9caaf949455af59f242aefec264aedeb969ae97195caddf44f2ad647d19acd36049aa1ea3f4a9917efea9563c89a81e7dfea6ab772aa5f999bea5e5f2b4a5a387efa4866765a2fae5b0a194513a
  | 3, 4 => 0xff652b10fd5b5d50fcea85f0fc469200fb9fd89bf86d9c57f857b8ccf6c09d00f6549eaef610fc4bf606044af5e35e11f51a9efaf502b08df4fb0b4cf4f10489f44cc8abf3a6d35bf242faebf2245ea4f13f85f7efcb9d30eeef18dced6f1ff1ec153516e9eb4ec8e84ef68ae7c1c2e8e6e87596e6e5a193e63a5689e5e44805e4d25ebce4404098e3fe69fde3ef0983e3882d8ee385fe83e3147249df1d8bc0df12d11ddeb5190cde9dbfaade9cc56add52943cdcb3d00bdb79a852db091883db07a578daf41a95d9501c72d915967cd90d5979d876cf20d7fd1084d7947785d7779681d6ebeb29
  | 4, 0 => 0xc3251090c1404440c0502460bbcbba10b8a882e0b8630340b73bfaf0b5798840b421fbc0b3a715f0b19e9460a9b1c580a93c6e90a5411670a4e596209f6e90e09bd9aa309b8b9b609612aa609388c5508bbb60c087316ef07e1165907d65d6607b4ea17079d51780781ffcf075d6ab5074d3b48074bba680735d3b5070c80a306f6b39606df42cd06b4b1480653204a062f76ed062e8bfb0628bd19062591a40608dda105adae4f05487f5504b8cb240482f3b7046fbdb1045f100303ed3c29039f32be0357943f02fc304302e84b0e0293fe27025b2e79021b9b5b01f6474b01d11486019aa03f016e18cd0149990301445b7200da57b70096b55400291065
  | 4, 1 => 0x15d0f83615bfd316158d25d8157c420e156fce251547adef153ec9e4153dc6ed1523be9d15220638149a638f147be7a514616412145f11c3145ac5a01457997614115d5413f0bf9013dec51d13a8fbe413a7ed5b13a14386136f256d12f9840a12b6d5f212aa16c712a99ad512a47245126fc727122ea07511f3365711b21078110c81bc10e4074110d123a510a9052910a2d7e61093b03e1061e6ae105b3d3c101983c80ff2ea230fdfbf430fb601e80fb098780f9a9b160f8c0c610f64f58a0f15f2de0efabc490ef4fe330ee784ff0ed5e8940e9723040e7f82b20e2457b00dbaf2d60d8e25660d2184d80d1b3ecf0d0ea9b00c9b215f0c8ef2320c4273b0
  | 4, 2 => 0x2482a36f23e1749b23dbe9ca23af0ad92393acae2370322b2355003722d30a8822d0e8892289acbc223ff06921ea9f6021e9a80f21c0eb7a217b0e4d215333ce21505c7521486fd821404ed221353584211c958a20e95a9b20e0019220cfb4f22081d18b207fcd971fd896b51fc31d6c1fa1d3ee1f2b83fd1ee220071eca8dfa1e6490991e3dbeae1e35db3c1dbc3c431d25d8a61cf129281c9651f01b27e1791b0eccd81b0c2e1e1afc54701ad07f1f1a8acb3a1a85aaba19c7952519a81e8b199dd7ca198b8fbc194e966f190b4b1b1832b886181de900181be99a17c851a717839182177c9da01711577c16aa0d5716928f2d1671a2511645652216019e5f
  | 4, 3 => 0x306358d63062179e30507bd2301c8a5b300ec4842fb90bf02f8774562f1d25022f196c1e2ef146b02ecf63bc2e4732672e34c3e22df919ea2d8c9c312d4527fa2d02748e2cbfa1d82c837d352c677b532c16ffbd2b718e242b383a4c2adcf0a52ad6a1402aca9a992ac51b3d2ac073082a9c57aa2a7d67142a4b6d1429e6304729dae9c829c0c10529aa7fd22980696b297dd49429738aeb2935ce4d2909c6c528a374fe289ee6b028885fd528736df4281bc93327c41fd7276b509e2755f81226b84294267806a82662f40b26462773263936b02616b72125fe81c325d7fbde25d3075c259c2a8e2580bd46257edb3a2523d74124cf4a2424c2f785249f3165
  | 4, 4 => 0x3ae454a03ac4d6033a9972f73a91d4873a64a9633a16e176397b25b039563f50394f41c9391244e338ba38d038b5c11a38b0b1f2389811ca3838a92b3811b12837d452e037d19b0737ca9624379fca523792982f37919577372a71fe36f87c4236d26d0336c961f036a4583a368d6fa93683a15e362986e93627ef2135bdbf3835adeb96359bf7e9356bfae135637fd7353f94c234beb5fe34b3fb5b34aee497347a71ec34550339343ee9e833e0375533e0351a33a0c23a33745df03365aa763335c4be330ad20b3307099032eb0e9032dc776a32cbc6f632c20b6f3293767d3284473e31f33ef931bcd86231798b3631555bac31291c2e3117db253108df82
  | 4, 5 => 0x474431e0472461e84706df4946eb0c2b4689c26f4687b518466b89784666a1cc464f2cfc464c8afb4643417d463781c345fa510145c3d7304555bfb7453db3c645130d0b44f547d444ed509544bd7edb44b7f8aa4490431a447ec76d4467a0ef44599ffc43abda9b439b30ad43901ad9430e4b5742ea09fe42e7bf5342857ef24251db90419fd8d0414fc02440e46b7840b4b04b407f3207407be23c407a2893402eebcc40044df84001095c3fcc5dc03fa0d7f33f5b51643f0649a73e2c76643e22129b3d919aab3d7540c03d6cea213d62ed263d263a233cd21e0f3cbaece23cb8d8dd3cb5bceb3c6dbe113c60f6c63c1768da3bfe42a73b8ad79d3b1a26d2
  | 4, 6 => 0x512e625350edb21650b22e2650a9d2b65096cc61509194c35070bb445055425550534e355001720b4ffd10174fe9295e4fa380e84f4763954f3c4acd4f3941874ec6aa7b4ec335214ec31cd14eb265274ea84a3b4e8dc8d44e7220734e4dcaec4e2a97374d27ef454d10a4714cfc50064ce83f854ca70dd54c53bbeb4c4cd0fd4c0eeb894c032be14bfa45b24bc625bc4bbca9b94bb6d0324b92cbf84b2b82ad4afe646b4af5e9584ac018ca4abbc9384ab833894a7590224a72788b4a50f1054a4a71ae4a29d59d4a0011c349e9e7e449c1f68f49b41991498384b2491d172d48b973d2485283d0481a015b47ea80744776a6254770f2ed474f825447473136
  | 4, 7 => 0x5ce551e85cc676455c9a741c5c10d9575bd4a5a75ba7cddf5b896f915b787c9c5b20c7135ac6aa545aae671f5a6a6e375a5e885f59e1cb50599af0335927943b591c9c3b59161b1058dc3d6d58d51058582fc8f25825c007581e88ec57f0183757e426085715c5c656ff23d556dabce756c153ba56bd189556bc969955fd3b7955f52b4f55e9aaad55a0046d55709bb255488c675535a1b1552097f054dd94b754d8484254d3ba15548edc6e5473bd36546a49e45455d33f53892384533c0da5533afa105311292b52ec5fb552d9476552d7ef8c52a4be71528181c0522436e45213f3eb51f64f9951f403e451eeb84151d983d4516e65f1516df8df51375092
  | 4, 8 => 0x66c422b2667efd0e664b7eb8660f264365eb38c165e785fd65bb1f2c658cbc30656c3faa6558b963654c635d6543911b65302e72652ebf0b64f8a63d64cc61a06466d1c5643741af64220e7c641f6b07641af26163f0e5c863e242286347142462dc74a362dbf05a62da52a461ef5f4761ee40bb61d76a6861579c6d6132a06c6122c9a9610a388660d7a25360d13f55609817e0608ab4bc60829f186067973a60605eb7601fe30b601910a260030ef45fad7a475f9b340c5f7777985f35cbf45f0531d05ebd5f7d5e7c4aec5e7741cc5e50559b5e4dcb775e3693555daae7fd5d99e4255d810bf85d7357b25d5b0a855d3bb6795d2e185a5cfa93435ceead98
  | 4, 9 => 0x72ee873772df33b372a4c99b729ddbaf7279c87b72784c56726a278872558f1572310fbd720c243c71e362e270dbdb5770976556703e788670272bea70101ca8700d18096fac6ae66f9eede16f9811826f54c8766f4948c96efd30ad6ea8f4cf6ea4c9946e9f940f6e8edf046e4308086e3e2dfd6db2ff7f6da7726a6d5a98666d51e2586d4e92156d0f1c646ca344d96c9526476c6c6b1c6be5b4236b5b7d0a6b56f85e6b4404866a84e63f6a4050ce6a083cbc69ca2b2069bbac7069873eaf695c7c2d694fa3dd68f627fa68e8d77868cfea0e68c4fe6068bdafd168bb288f6880fbd967f8d5bc678e42b1678b5f73677d1740674e1a78672a62a5671dc9a2
  | 4, 10 => 0x7d139b827cec66f17cd9e5637ccbb4757c7e52d37c53ff687be541fe7bcf98257bb1f3d37b9dd5a37b2cee8d7b2126997b1175547aea068d7a9a3ab87a9093947a6576f07a4eec787a24665a7a1adb9d79e6a56079bc0035797a378c795f2522794c7a7a78ba1c0d78b615c2789a4451786d0543782c238f782b293f77fe660177f1d51a77d79b6177bed80c77b7fa9a77abfcaf7779971e7773191a775a7dee7733dc197730f0847713fbc676e3937f76c66b177652dfce761f1d7175ecd76a75c9ca9875c72a76757c83d375305a8575287c7074f1a15574ca3de874a92b40747978bf7463105e7445150874376315742e1cc5741131a273b458b67381e2d4
  | 4, 11 => 0x8ab74a9f8ab0af1d8aa7cbef8aa0fc4b8a82a9a98a333fb88a1aeb42899d165b898828968905837289023a0a88c18c1787f104f487e2929e874a72b08728cf648702142086a50768869a8cae86255c5d85f324e485eb3d9485ddfa5085cc7d9185c8f64385b0bbc885a296fa85621d65855a0dac84be0a368495a25284618b518456606d83ed91ae839efdbb83058ed48292c9a5825b45ab8259d86381da2d2681ceca1281a8e21b8153da3280f3cf4880eb6ef1803e04eb8026b7f67ffdbb357ffcf2bb7f98ba177f5d45ef7f5cfa0e7f39e6fc7f16b5a07f1313787f00c4497ee9e8707e7462117e52e06f7e1177797e0612dc7d4cbbe37d359f2b7d2cbe1f
  | 4, 12 => 0x933f1dcc933a69fc92f77ef592edd3ce92ea0fec92e2b18092bebc8892b94ea092a9263b92a10670928c13f3928aebdb92696f66922d915a91ef0ce991df3e6e91d74cec914900519140baad91200a7d90fecae390f3b34290d2f49e909e1065909afede905eac70905cb8509023046690183c8c8fe9e4878fdb7eb58f903aca8f6cc3598f50cdb08f4acfe88f2c8e6d8f2116c68eea7f838ebb89938e1df1398df176f78de25d3f8dddb2b68da8cb208d98e0458d656adc8d3a73448d310b138d2843ed8d1825058cc996428cafbbbf8c892e3c8c77b0e88c54094c8c3d17618bef98608bce25ef8bcc6c4d8ba4455d8b7e92488b4388ad8b3172548ad68c47
  | 4, 13 => 0xa11accb1a0ef7458a0710155a060b35fa051c130a020c5179f9709649f8b69269f856ed29f6930ad9f59450e9f50d3879eb739ec9e79964e9e2674709e11e0ff9e044fdb9d2f65209d23d1199d11ccfc9c9b0b099c5361469c25cbc29c02e7819bfc61379b6ba17b9b61d35c9aae6e129aa4accb9a96f71c9a7b3bec9a613ed69a3f61409a35f6099a07417999c0217398da3b7098c64b91987fc969976ea3b9976c9ffa9735983b971a5f4e97088df096f60b4496e969ff96ba7ab496aee351969387219656ab899642e14a9638a094960783a995d02e20959b0c0e95847ceb956a4dd194d78b03948447109471d3c9943016d8941796ac93fda3cd938ca0e2
  | 4, 14 => 0xae4c19bcae316af2adcc52bdadb1f4d0ad9c2569ad48d3d5ad3daf7cad2f7d42ad161decaccf6c34acc0d828ac1a0a43ab6221a3ab606279ab558c70ab3f1031ab27c0beab09e693aaf2236faad35a3aaa8e8bf2aa8d2c56aa6e07ada9f5d6d9a9c5dffca94ac580a9089d92a8bcec5da83c337ea7cdd837a7bcb682a72733bda6ff3ec9a6fa45e8a6d28eb7a6bb0a37a6979f84a69633c9a682f7dfa62e3942a5f77596a58a62e2a581bde2a555cd78a54e586ea521b198a4e4f8f9a4b8fceba4b042fba4a6742da47dd057a4792a1fa4703be0a439890aa3dbf447a3cc002ba3781782a2da7814a2893d22a21a05c8a1f62e1ca1b566bba1574f13a136af52
  | 4, 15 => 0xbc5b3132bc381b75bbba7a4bbb6cbe61bb0dd3a3bb053129bafc5ee7baef854cbae78cd7bae34e59badae272baa50af4ba8a861bba72fbd4b9f00f7bb9d17c7bb963c9e5b92eb733b9100f9ab90c71eab90b904bb8aa6dafb8a0a7d5b864fdfbb83b4468b8378672b80b4092b7e1057cb7d063b9b7c7d319b79e0179b7287326b6e3e827b6e20195b6d3a504b6cd6ec4b54b0213b5088364b4daf91db4c57c58b4a45cfdb46657ebb437ea75b3c5d279b2dd0d99b2acbeceb25444e4b206a5c8b1fa8e92b1c53bc5b1876d7db110947fb0ef30ffb0e4739eb076a921b06babbdb067d492b02940f8b01de4b4af4c4f97aefb8eecaee21482aeb4c0c7ae7cc134
  | 4, 16 => 0xc801c0bac7cd9367c774f802c752d6c5c72b9385c6eb095ac6b06b3dc683540bc6260cd2c5e16257c5c1ae5cc58ec4c6c5505b79c53f153ac50eb80fc4a36d62c4777d2ec45106bcc395c8a3c36069dac2fb3659c2c76de4c29261b4c284bf09c223cad7c1ec0769c1e7b20ac1c6d95ec1b4c105c1b0a7b3c184892ec15fb63dc10fc62ac0f13c75c0e147c6c0c68cf6c0584e7ac037a601c011f5a8bff60beebfe51e66bfe3d20cbf8bd25abf7a3732beec82b7bea92ed6be99a0debe90c9bfbe7dcc2cbe73f65bbe72e73fbe2ed525be1efc5dbded9378bde09db5bd998c09bd824ca3bd6dfb40bd298578bd183084bd02a643bcf59e08bcebf885bc83f5ce
  | 4, 17 => 0xd5eeae0dd5e5f376d5bf1e8dd52d1e01d511cccdd4b9d4d1d4ac2c4ed4725457d44d2918d3c6e028d3c32101d3689183d319c920d302f7ead278efd3d255cc03d220e1edd205348ed1d80295d1d21050d1152080cfff8a51cfdc3966cfd45f21cfcf1620cfc5050bcf766fe2cf6cf9f2cf5c0ce3cf4401c3cef8c77ccede1ae4ce9f28e7ce112de3ce0b0336cdc5471ecdbd5ad8cd90692dcd6a20e3ccf0a93fcc4e5784cba84590cba4b5dfcb8797f9cb4bdb2acb41522fcafbfe9bcaf38a42caf3285ecaa82b53ca9bcc00c9e48b96c9b9f81bc9823a30c976b193c93e462ac92d5423c928d6a3c916b16ac911c02ec8c74b52c88e4fd3c8779111c86792b2
  | 4, 18 => 0xe2df7d25e2bd5e01e25fc319e24627b2e1fd4f8ae1e1a86ee17cdc71e1140263e0db0025e07ba2e4e03f0624e02a2f32dfef1393dfb38562df9ad570df92f3b6df86c6f6df7e5024df33db71df136f37dec61852deabb9afde62b901ddf36fd0dd976a95dd70fd51dd6e2e68dd1b3717dcb3738ddc569013dc54bdc5dc4d3967dbc24a02db642e75db41e18ddb3e759bdb3cddbddae62133dab9d744da8e077fda76d802da64ba96d99bf005d974fa44d92ca6d4d919d1c9d9166525d8d9aa48d7da0476d7d64839d7c9c0e6d7afeca0d7996a11d78df4c9d73fb8cfd70767a3d706d40cd6ebeb29d6c2f483d6c258c8d6aead87d66259d6d6611b61d61214eb
  | 4, 19 => 0xee74c28cee332168ee260effee04a8ccedb4bf97ed3cfdf6ecd45f77ecb637bdec6a0b39ec651646ec153516eba889b3eb9ed500eb986693eb4c87acead4c0dbeac6643beac1307eeabaa55ceaa69d77ea8810feea426095ea3827c9ea0121c3ea0022f5e9eb4ec8e9b38133e9a344c9e9a25762e99f32cce976ff50e93ddfd0e92c4260e90844fce8ffadf5e8f7eb98e8edf69be869595ae8554518e8223d32e7ece49ce7a64621e782fc76e74ffafae7398914e6d80c04e6b87bebe67f5736e646d759e63b675ce5b15f45e57d1cfbe57bfc44e579d39ee566ea69e53959f9e50c95cde49fb00be4404098e429ae53e3f372d2e3d5d57be33e1329e3140ecf
  | 4, 20 => 0xfb18c2c6faa65650fa458cacfa107b76f97d65aef975812af971eb02f96a9152f8fd124ef8cc6080f89345e0f8844c2ff87b1748f871c96bf770dd6cf7357b78f6c09d00f6a8f56df69aee1ff6476c0ef61af79cf619812bf617ec97f609fbbef5e8c5ccf5d992e3f569ad70f550cb13f5180ef0f509a0a3f4c8b208f49e3d2af3a706baf38acdfaf372d0adf33ccb7df2fd9f75f2e1a475f2db0d1df2ca9ac8f2477bf1f242faebf2178540f1efe227f1c51655f1b36e47f197b99bf1856e14f1377f62f117c66ff112e52ff0b2bbacf03c14f7f02a4829f01a0ca2f0132040efc87f47ef9d0691ef85a8d9ef34b2f4eed42098eec5f9a1ee842306ee7a4a2f
  | 4, 21 => 0xffffc279ffa05803ff99573eff83a14dff80c455ff6227f8fed6f581fec17cb9fe599fd5fde83367fddf0ce9fdc7c3a4fdc0afdffd833fd9fd5b5d50fd4b152bfd27b49afd0c105efcebf0a5fcdf8bcafcbe9c24fcb74de9fca74fd1fc7d9276fc764f42fc34940dfc26660dfc24cadffc248979fbc53f00fb80da4a
  | 5, 0 => 0x736dd7107034b7f06fc084b06dd021d06c73e9906ac1f1606aa83e806aa428206a973f7069cd6c30688a40d06859ddc065d3d5906563d050607b4f205f8e3d005ee1b9a05de9d1e055c00da0547585f04b7b0f404acf97404a2b7d3049ea0660496347f049607cc045dd3cc045a31c5045077270413870c04031eb703f7a40b03f1e0b8039de5a903521989033d4fa7033475370323e14a031c72af030645f90300d05102c7c3f70276de4e0270f0a702620266025e5084024b6618022cb5ba01f6967501e7f85401ccffa201bb3481019954f701680dfd01595386013811dd01050fb400d31b4700cd251700a0b0a5009f3a34009da5a0006e7ed5001677df
  | 5, 1 => 0x103ea61810398f91103331101006a44710028abb0fdfbf430fce385e0fbf0cae0fb601e80f9139b90f3e842d0f0ea32e0ee4c90c0ede789f0ebc62820e62efad0d6e04170d5989820d1c1bd70cfb57fe0ce0e7820ca154640c85f2ed0c4dfb410c4274e00c38729b0c23dab50bf094f70bca147b0bbfb28e0bbcbba10b8e07950b845d9d0b3bc1bf0b38ebe60af843b20ab969410aaf49360aac8e820a857b820a34972e0a1f1047099d9a86098ce866095cae8a094735c20947246709447f51092ea1a508f4cff408df58de08933d69088fc13e08896db0087e210f0864c5f20854beec084de90c07cd0ef507cbd111076bd0e5076544d30744552d073d06f2
  | 5, 2 => 0x17f34747177c84401768039c17381ff11720da6816dd984f16c82cb9168abb4f168272041675075a164f379e163eb56b15f978b815f95d8f15e7266115dd518d15dc1c0615cb7d6615caaa6215c7d8c515bcb6ed15b7739b159fa24f158d25d81560341a154d5199152727801504392a1504032d14de507114d9ca70149caf8a147ca217144353ac13d56c2a13ba07fc13a0d241139bfebd13832b7e135ab4b513416f15133ebc011310cf85131023e81306b43512e4520812a2e18d128d22c3125c166f123aa3201238fa501203c29a11e323be119239ac117c6c9f1143c83e11304a0f1126098b1112772f10db8f9d10d8d95310b4450410a65b67107ccc2b
  | 5, 3 => 0x2012dee1200ac8892001fb171ff5872e1fea49071fcd66f81fc37ff61faaa9621f8548651f214ac71f13de2b1f01a0ae1ea91a451e7431311e647e261e30b3241e2da6641def05ad1de9dcf51dbe9c651d7f3d131d6ebda51d4e04ac1d3d16731d2f53de1d2a2b4e1cfdef5e1cf129281cab25791c9651f01c8ae9ba1c76a24a1c7680021c61d1e61c6133741c5e45b51c37c9811b69c04a1b612e6a1b2ebe321b1969471ae79fb71a85aaba1a78a32c1a58d0501a3bbaf11a30478719ffae0b19d30e4c19b839e519a1ae541997954a198b8fbc19807552195ba19d191cdc0d18ff53d018dca3b618d06e0f18afea821880d0f8183b6e941813de6f17febdff
  | 5, 4 => 0x27f52e0727b20b4b279cba0a276be6b8274ee84d271c0af92706db7726f2776e26d00eb326c1dae026462773262903e82607998d25ea87ea25d3075c25c18efc25bcaa4925a9c667259485e1257169c2254a09ad24f7cbc124f4f82b24f23b8224775dce242390d32418bf8f241148c523e1749b23d72fba23ad9a9323a8f4ed2393acae2392d45e239104242375690e236fe34122d30a8822b8718f22a98a4322a1a2a3229cf3d0227d76022253b8b02251ff68224712a0223f0fc422094a8b220256a921f4d1f421ad412121971085215217a720fd72e320f75b5a20ee334f20daf8c820d47fdb20ccb6e320aaa0c620875768207fcd9720548b492026967e
  | 5, 5 => 0x3082e2d33062179e3058c0653044a00230408269302f31bd2ffbd09a2f92c0d82f927d0e2f8774562f3d30a32f3c42f02f085c782ee1849e2e81f2c72e7250892e672da42e61a2d32e524b002e488faa2e34c3e22df5eb342d9753702d8482472d7c113b2d7b2eb42d6dbdda2d06d4eb2cc1ea332ca2a8022c6383062c16ffbd2c02459f2bce28e12bc607db2ba24e932ba0ecf02b51c90e2b0586a02abcca8a2abb43152a9e4c0a2a8373452a5e4fbe2a278cf72a2216da2a10d2a929faa0ef29b13d06297dd494293e26ca29258ee029136dc028f61b9428ea49a228e6eb3828b617e628b2c6c8287874442874638f286fe8c128561a8f2841f54c2806c1a4
  | 5, 6 => 0x37ee737537d9a93537b7b63c37afcd4037866f113763829b375e2d90372dd58e37017b5836f4396a36ed345c36e60a0536dce18836a75b37369cb8c6368d6fa9367ff6ad3649c639364518f335f0aea235bdf35535adb6fc356bfae1355c5a493540e7df353bbe08350a92f034f765f934b4997534b3e7ec348337ab3460a2d1343038db33bb875633b187c8339ae0f83391cef3338a09663386b123337faa7a33292e07331d4d4f330f58a6330d652f32931cd83274341f3210972532019c2331fe0d0531f109a731e189b731b120433152429931445117312ed4bf310e7a5a30cf848730cbe07c30ca8a8030c588ac30beefb930a56afb309c702a30843acc
  | 5, 7 => 0x3f446f073f3ac0b63f349da03f2082dd3f1598ec3edf0a0e3ea0d8333e8a38803e6d77103e66698b3e65f05e3e5889e93dcae61a3dc1b3b53db506103da3276c3d75ac363d4790b23d192f863cf125383ce3f6ff3cb8d8dd3cb8231a3ca6a8643ca072313c5cafc03c42916b3c26dcbf3c0480e73bf49e8a3bc7d2223b9222443b7827413b1828e53ae911df3ae7d0a73ad5297c3ac82fe03aa243643a947d8d3a3ec4f93a2ba6163a14cbfd3a0d2d5f39c3d618399c0a6d3976ffb9396315143958589e3923da63390cd9b838fde4cc38fd0cb038f519bb38ca476838b0b1f2389317cb3882791f387ed2f3387806bc387446f7385e883f38518c2f383c03dd
  | 5, 8 => 0x47abf32c4776a625476695b3473e91e64734817f470e53be4705726646bdde0b46b5893146b071c04679ee31466710ac4656d1594643417d4642a98a462eaf2545f390f345efe61a45bb36e04573acdd456a0da9455665ca454a8f0c45178d9044f547d444ea626c44da6cf244d3bb31449f9e9a44817a854461a85d4400deb943a5d30a4397fdec438696ef437d7be6433b7a23433749574333d9f242976a314251db9042504f2d4225835b41e9a8c441a689ab4180ff1c417e354b4158260c413fff52412b6ee7411328b241095a6740d68f3240a70fbb40293b3c4022c6b93ff1b3ea3fd17a8b3fc54dcb3fb501eb3f847cf53f70da4a3f6d5bb43f658c07
  | 5, 9 => 0x504ca948504810334fe6b6ea4fc42fae4fa077ba4f98c6144f7b00dd4f784e834f7339c94f73099e4f4d4ca74f4763954f46c9e84f4337e44f17c0474f05ade74edf59054ed554144e6d8abe4e6253334e3ed38f4e3302084e11a42f4dd43a164d9404604d6d785c4d693ecd4d12e64c4ccff76b4ca39d1b4c6c253d4c4cac6b4c30f1024c1e72c64b6c7b0d4b6a24814b4823bb4b35336e4b1d9a554b1218a74b0e66dc4b04eb104affe19c4ad83fdc4ab798c44a923ef74a91275e4a6645004a3935a94a34bc9049c9d57b497971f74954084e4910922648ee2f9648d3338a4864be7f484f08b6481eb31148092e6f47fe125347faf9c947f2a32a47e8a62f
  | 5, 10 => 0x58b050405825c00758105370580433e457e6e1e557ada84e57981f095782090f576df88e5728e04b56d28a0656bf066156b5eb585694a4925685f2e3566fb8c9566ef9fc5656736c564bdec55607b43b55d3cf2355d28d9655b13bb6557ba2615545d1d3554182415535a1b15522183654f0abd854dd94b754d8484254d6aa0e54d02ab75485cacc546fa0ed5439d29a54201e5e53c86f6b53b4286f52d9476552d83cd9529fba645295d8ff52904db95290449e5273593f52560c155217798051fc5f2e51e7ed3f51d87a9151d6407051d53b5d51c8501851c3ae4151aa1af1518c98525170c5345166948f51585e4450f19bae50d244045096cc6150800a0a
  | 5, 11 => 0x619bf316619b7ecf61954d6f61579c6d61535da160fce68160605eb7601c48fc5ff654bb5ff46bb55fbd69ea5fa652865f98a71c5f8f914d5f634dc05f5e014b5edb8c485eab75cc5e8d1c6a5e5dcc0f5e4dcb775e4a749e5e1ea9b05df0df425deb3b935dc0b3195daae7fd5d454e925d2a777a5cb4d6175cadaae15ca611f35c74714a5c712aef5c64ece25bbffa9c5bb813bf5ba7cddf5b8cab0a5b419de15b2f8bbf5b2f67305b1c856a5b0306465acd30e45abe52e15a82c9205a7fbe6f5a6ee2675a6d8e545a6682315a4f024b5a45250c599f16e6598f40cb5983aba2597fed665948ee2a5948d5da59311313592e0344591381dd5908bdeb58d383f5
  | 5, 12 => 0x6a9ec9ab6a2cb8696a068ca269fd30a16909d438690203f568fcfad568d60ea468d3848068bf820168bc4c5e68bb288f689aae48682ff9576810f1656806c50167f910bb678e42b16787f51e6781314767804c4c677cddfe677550d367595c8d6756d5ae672575146718f1a366c224a7662d86e8660f2b5f65fe35a565bbb8a065a6801c6558b963654c635d65342028652ebf0b652973c36502e70864e4416864a54ffb647712d2646784596466d1c5641ab2e06403955063e2422863da3de063a25544639bd41963767e4c6361f6766344cb666317ca7062dbf05a62d0424562ab791062a6de6862900cb26269df1162697a546216db6261ed1e0761d93b0d
  | 5, 13 => 0x71c5f82271c4d2a971b01bae71aeb491718d0da271642a397157192271406e9870d54a9770be493a70b5449670aa648e7094df4c707dbe047071a95d70622a80705c12f9701275936ff6330b6ff54f6e6ff488bd6fde726c6fd7c67c6fb87bd76fb5e77b6f9c06236f4948c96eeaeeb96eb5d9186ea7c7856ea524106e8bc8f06e80f2f46e769ed16e7097bf6e67fb316e67d6a26e6011ee6dcccd2d6da0bd8b6d9ec1386d622dac6d5a98666d42b0ba6d36c1c66cf2ed916cc336cd6cbc1b146cad8b5d6c9066906c73f9c46c3c19cf6bdd55766ba54cfe6b8e682c6b56f85e6b1f51576b0ef0bb6b09d88f6af087916ae617c06ae2d1656ad5f45b6aa59c14
  | 5, 14 => 0x7aadc0457a9705977a9093947a33a75f7a3223ef7a2e81887a2e7cff7a23cdad7a16977a79da817f79ca16917995a453798905f9797d140879479ad1792eadd878ef740f78e44bd178c8c1117875334a7855c19c78456df87838b8887832ed4f77ffe06c77fe3e4377d79b61776215b8775a7dee771adf507713fbc67713dfa7770b906e76a622e1766b6d2c75cbacad75c9ca9875c9bd8f75c87c2475864fda756cde63752eaa94750ac3d8750a9f48748df5c57452b14d740cf7b873a18254737be103737aa6b2736e90817362fa857358673f734368da72fcbc2a72c282ae727e8ec5726786877237ac4e721a01407213fbba71fd8ac271eaf3d271c8b5dc
  | 5, 15 => 0x83d2338383b2c97183a7ba2a83728a94835f41dd833fd516833f4fdc831ffd5a82d3c46582b1dc9881f8d22381e036f781db1a5c81a72e4381a3cab181a2861f8199b4cf818f83b58189933781831c8581694c88814ce784811c92cd80eb6ef180d92cfd80d8d1c680be546c8077fc4b806f31388052e2fc804f83a1803226f57ffb1e057fd81d9e7fb6138e7f4ff6f17f3230a27f2ee4497f154e747f0bc3167eff31c87ee78db57e5d859e7e1498327de025977dab14cd7d92c6597d7440407d2293997d0c7adc7cff81847cd4d8c57cc2243a7c7ba70d7c0a31957bd2596a7bcf26f77bb98aea7bb4f0b37b34dd437afd6b267af13ac27ae098ff7ac4318f
  | 5, 16 => 0x8cc59d078c9ae9ca8c5586928c51b4968c4bb0ec8c1cbb438bcca44d8b7b6bd98b77c7f88b7127fa8b70a3758b4211188aa0c3558a73c9e48a71f3e58a6acc728a43ffe08a43dff48a0d662289e2b31789bfa00589867d528952ab7f892531f689023a0a88d0b19a88cc1a6788a54dd58897308287bb583487b277288799548b87613c02875f9e6c87516d7e8747fc0186f4177c86e1e76186c7482686a9da798684ae4886707ac786505c3386118e3185b2a79685a6dfa285a296fa85972e5d8587a68e85869a82857d16f885266f5f85164c9d8509f90a84eb2ff984e346b684d4a581848bfb378474fd3c84632c0e84617f07845e68fa8441b93e841ffb70
  | 5, 17 => 0x93484456932fb4ad9306338592f8097f92f14ddd92ea0fec92e4946792da6e8192c6568292b69bc692a4389f924432889205c94991d74cec91d02bb991c0c5709193c3f39171fda391602d64914af0109144d80e9130f50d912be68e911defc490d264a190a09e7390858279904234d59032fec59008da149000bee28fcd99c98fcacf998fc5fb2b8fb924738fa72c858f846af88f5dd6b38f4acfe88f48c3a58f1c4fee8f1b5b5b8ef934e88ee9a2c18ee7445a8ec412f08ead54228e5fd7478e442da28e3b46eb8e24b6c48e13a5858e03bf888defd2ca8d97146f8d827fa68d7d9de38d1c50678d0f357c8d09d31a8cf9fc748ce7b9ed8ce618818ce0feb4
  | 5, 18 => 0x9c9444759c788fc99c64f7779c5d05f59bfdc6b89b61d35c9b5960639b25ef859b0878569af3f66e9af1a6d19ac2440e9aafbc649a8719ea9a6f9d909a613ed69a6137be9a15892299ef16a199e249eb99d686b99970388c996f2f4d9941429c993549de98b5866a9868164898636bbf98594b8497eb23e597deebbf97bc619497a30415979dde0e9796d86c97620dce975c61c5973574c89716d45f970ee74596f2660096cdb80d96cbf67e96b1e6f7969ade58964a98b99629fe6695b72b5d95aa81b695a935f6952d84f895284da59526b5549522759b94e837db94d28c6694c787de94c202a994a0a44b949861fc945f04c8938ca0e29388040d9387f313
  | 5, 19 => 0xa6821a40a681c852a636f103a5e78c65a598fe10a55a74b0a534271ba533cea9a5238d6da51cb025a500f4f5a4792a1fa4538f65a438800ca405b46ea363749ba34c049aa3392e54a2f7c798a2b4e32ba29ff00ba2893d22a2845312a1f45cc2a1bb5144a188d53da17bc44da14c14f7a14033bda128423ca11accb1a0c89a53a0c734a8a060b35fa055e729a044d860a0326be6a00a35f49fc4c4d59f856ed29f6cb7db9f676b669f5d440c9f4a8e769f28829d9f0a00199ed1d63a9eb5cfe19eb3db4b9e9d4fb59e835cd69e7a808a9e1259eb9dc023059d8c520f9d7d37fe9d6fc8f59d686a899d4475919d2edf449d11ccfc9cf85b6e9cf75fb29cc6615d
  | 5, 20 => 0xaf35fc04aefee328aef5f4e9aed2b6e6aebf4213ae71654cae714318ae394c31ae2a4d72ae1a0d34ae14f4e6adfdd08bade5756fadd09876ad6b137ead6a7af4ad2f7d42ad0ef62bacda9550accb79afacc5852facbc4aa3ac7be725ac7324b9ac3dd80eac3b1fc4abe6bf91abd4e18faba6a522aba0c086aba085baab96558dab68eedfab453771ab3a9b2aaaef81dbaac1c22eaabcb463aa6e07adaa0b27dba9c271cda9b0d389a9728335a9089d92a8dcee9ba88be59ca88b5d8da88a08e4a8860ce2a860bd17a85849c1a84d55d3a83a0b21a7b52cfaa7b51e29a79b2ff4a7402b2ea720c412a719dc19a70e1893a6f7a463a6d91a4fa6cf8c91a688a08a
  | 5, 21 => 0xb7e3dd83b7cf49bfb7c36885b79145e8b77b439fb777f82db755253db754c0e2b6e20e49b6d032a5b6b5a0aeb6995facb60b84e9b60a8fb4b5f1c4beb5db4579b5b62cdab5ad79c7b5742886b5591343b55163dcb5371013b51c1b8cb516cf17b51444fbb5058be7b4fdb552b4f3c0b6b4c57c58b4b54828b44b9905b42c767fb429f758b3c4be86b38e569bb342a566b33a7d6fb32e2b47b2d771ebb2ac420db2a22fb2b2989389b2539140b2426f8bb21d65d5b1c53bc5b1a7ca00b1959e14b19242abb184f7d2b17ffef1b0fa6badb0da48f0b0d55336b0b3f24bb09749dbb067d492b0657eb3b0101bebb00776ebafe7dc87afa76aa1af480e97af38bb32
  | 5, 22 => 0xc1962342c183ea12c1468e48c0d262bac0ca83e9c09ee58cc06dfc06c05ef8b4c059da27c058edbcc028c98bc003e921bffc5d1abfd040cabfcef5f8bf2582a5bf17dff2bf0941aabefa3302bee3f1dfbec52166bebda37ebea15e51be9a6a6fbe934fb4be8c524cbe4b8b82bde96ed2bd62c6a2bcc85f5dbcbad3a3bcb60963bcb08486bcaaf2a7bc8d9af4bc51f8d3bc4af4cebc381b75bc1ca848bc03baedbbe654b4bb7f30e1baf6df54baed8d9bbae1668cbadae272bad158b0bac1a206ba468805ba07fc03b9e5d7d3b9d86bedb9bc631cb9b82f03b9829e9cb93a79d0b8d98466b8b723fbb8ad7f39b88b60e6b8749894b86446dcb80183a2b7e9bb8a
  | 5, 23 => 0xc88cb24ac8779111c857506ec8464439c83637e1c81f4512c8101ca8c807276ac800e6b7c7f3b449c7f0881dc7ccc986c7c519e1c7af3e81c7a76919c7838ac0c777281ec71c2625c709aed7c6f8458ac6e0ea3bc6c34accc6c0ce4ac6bfa0bdc69540f7c683540bc65fd4c7c65e3ff9c6097fecc60715a0c5f2776ac5974038c5938cacc5769d1cc56d45e0c54c2219c53f153ac525abf9c51fb6b8c4f8b4ddc4f08e1ec4c32616c4bf4ebec4bce472c48e7f03c4573584c4300942c420c8fdc3d8bd88c395c8a3c3922af3c3870074c31a772fc3118767c2bd3f7bc290f99bc288d0d5c223ba82c20278d9c1e9a112c1d1b1ffc1b00b03c1a31eeac19962da
  | 5, 24 => 0xd01359a0d000feabcfd61482cf87cf9ecf7e45bacf503e2ecf3efdf5cf3c2a5fcf257720cefd3637cefc70a2cec92872cea447a7ce9abd74ce5aad56ce525502ce2ecdeccd991f3bcd537b46cd4d26edcd1ac15ccd18623dccc8eefcccc7afb3cc9b7c2ecc8466ddcc679555cc3a7a0ecc390ac5cc3660bccbff66d0cbf93cb1cbb986c1cba52834cb8a1c1fcb7a9215cb76f57ecb60a3c5cb3a35afcb269dc3cb222afccaeed997cadd7a21cabd5f0acabc0929caaf2155ca80be3dca6ad76fca3d6618ca1a7dbbca118b63c9d6e378c9b844c8c9a7798bc98617bac9723bc0c94b17e5c942ff26c91682c8c90bced1c8f9af64c8d6c0e0c8ce6585c8a4b566
  | 5, 25 => 0xd86e62a1d833f3e3d8323b7ed7fd3040d7f7be30d7efd9ecd7afeca0d79904c3d7766248d752829bd6f7d5ebd6c2f483d6aead87d6871de9d681c31ed6306b5ad62dfe99d62a6ee8d60d5102d608516dd5f2bbd5d5c70b38d5b2a011d581b7a4d5620d4dd539e455d5218509d4686ee3d3c3ff33d3b30d2cd3988779d3915d2ed38ff16ed38e3526d37b3c18d36b7282d35d33a3d334cc8cd32e276fd3011eefd2ed4bbbd2cde85dd2c228b5d28779c3d27ce222d2534c70d230378dd224938ad1dfbf18d1d21050d1a7584ad18fb7f8d170c263d1348cf6d126fda1d0fec72ed0c9bccdd0bf0e97d0b3dd8ad08b30cbd03251edd031ba1ed01d21abd0147dcf
  | 5, 26 => 0xe129f5c6e11ef245e077b685e0746716e0693e0fe05874dde0580566e04cd10fe03dd0ede0015e6edfc633eedfb2d70adf92f3b6df86c6f6df31e557de83eaa5de72a521de5e1ba1de4c9931de33ff81de2b63b7de279771de1bc406de0dba0fddee4a8cddecfb32dd88b0f3dd80508edd7c1569dd793310dd3cc1cbdce13289dccbb865dcc9f9a2dc667010dbc521bcdba8e0c1db8c67d2db60cf08db42edccdb395629dafe01e9dacf1a69dabe8f09daa5791eda85435ada7b5f73da684a84da45ffc3da35f109da23c0eed9fc28ebd9ebb406d9e1c5ecd9d9f30cd9984439d960ce75d92f37dfd919d1c9d8e4a7ffd8b54c6dd8af0c8ed8997d34d884918b
  | 5, 27 => 0xe83952cfe7e1c67de7c7faafe7a0de55e7934fefe7929591e7879311e77744a5e754bd06e74fbb2ce6ea2a8fe6dc491ce6ae5d5de6a3e1f4e68f825fe68b326de67f5736e67bf495e6742d63e66051dee65a30e0e6480d12e63b675ce5f0f680e5e9e77ee5e11dcfe5c42ea4e5c296c6e5bf5f27e5b15f45e5ab6de8e58a3785e57d26d0e5623b68e5212c0be513c088e50916fee5004e88e4c5bc9de475dcafe4198e17e3fab34de3e5d5dde3c75c06e3b25fdde3a619cfe39f8ad2e3918820e38b8ae0e36fb53fe2fafe00e25fbd7fe24f79efe23f6229e235a5a9e20197e4e1f565bfe1c8b963e1a7fb85e1a55fc4e190c29ee16d968be148ad8ce14811d1
  | 5, 28 => 0xf0132040f00f27eff0026914efeca372efcc3f19efa7d44cef924ed6ef8956bdef85a8d9ef7caca5ef34b2f4ef324156ef084d43eef44648ee9607f2ee7af2f8ee4a5c47ee4a51e3ee3f258fedd55083eda6dc1ced65362eed4fa638ed186046ed06317aece75111ece57c22ecd45f77eccfa22bec993de7ec7495c4ec651646ec604ec8ec2b8227ec2b3c7eec1d1771ec082a11ebedbbdfebb7a311eba9efd5eba8bdbdeb856dbeeb60b92eeb485ef3eb0b780feae10b50eac6643bea7b85e4ea74cc9cea58f01aea208e79ea18acbfea1491f6ea058c22ea04092de9eff5dce9e0686be9b80154e940c0dfe90016eae8dd811de8ac5fd4e87928d9e86a2732
  | 5, 29 => 0xf6d32e34f6be0bf8f69aee1ff6849336f6561caff64d15b9f6476c0ef639a125f62e42bcf6248e09f61e1f9cf617ec97f5d240b5f57d92a1f55a79e4f52c5680f503743ff50128d5f4fd2ad1f4f5d9e9f486daccf4336173f4289207f428106bf41976aef3fdc3b5f3fbf5def3f05edaf3cb27b7f3c398d9f3bb0f44f397c0b6f38dfe05f38566fef373afa4f32896c1f32330cff2ef1263f2ecd598f2ddfe6ef2cf4580f2a62dacf2721681f2577c53f2485684f22bff2af2178540f215d3c1f1bc8af1f1b36e47f197b99bf184b01af15dc50df159a589f0f24b23f0defd91f0d1e660f0cc9062f0c12065f05841cff03e7776f037184ef01b7901f019a1fb
  | 5, 30 => 0xffd6b05fffc3f5a7ffbe6ae5ff995fd2ff982a3aff63f199ff549f7cfee8feb7fe80ce65fe2cbfc3fe29f2fdfe24131dfe216f82fe197ac2fe08e54afdf889b6fdf2d8edfddae564fdc28486fd8f1d0ffd44cfeefd2716bcfd12f81efd0636a6fcebf0a5fccb5bb4fc9d3e49fc764f42fc545ee9fc26660dfc1d72a4fc0b271dfba05a31fb8816b3fb7b3aa1fb77a28ffb52414cfb0411dcfaf6f7b6fac1ce00fab00132fa9fc5abfa4e3850fa2839c3fa11661efa107b76f9ba6bfdf9b38f41f989e5dcf97d1e85f948513cf8fa2a6ff8dc9939f8b8da71f88a61d5f884ccacf871c96bf83a78a0f7e8d76ff7b07101f7960e7cf76cf6a8f71b773df6eacf4f
  | 5, 31 => 0xffef6679ffe1985e
  | 6, 0 => 0x16d3b44a16beacff16be2ba416a993be163eb56b157dfcbb14ba503713d2224a13b45aae137a88fd1318f6721252c7fe12518a1a11f189ee11bc967a11806bee1162bb2611228fcc110e5d16108d6dfb107e9cd91073d4a310645627103ea6180f1d4f220ee46b7e0e7799c10e239eb20d8bff020cfc97570cb26ec30c6db15d0c1f0e000bbdcae60a4423ee08a9cc26089f33cb07ca88f7076bd0e5073a15cb06fc084b06ac1f16068b88000607b4f205fd5b9805de9d1e05d7fa5504d5ab2904971f270496347f040f9ee503ce0a450377b529030a85b5022cb5ba021bc78501f2afb1018a9bcc0143c50100d2cec200cd251700bf5a2e009da5a00070f2bb
  | 6, 1 => 0x2901c84528f9ea3a28b66c2d2844556e27f476ae2783a867271c0af92710a2c326f2776e26e78aef265444e025c8794d257169c2255e3d8d24de89592458c7552427675d241d4e53241148c523625cbf233e2fb22335a38b23068a012286e15422847708224712a021f4d1f421e1a5bf21bdd8fa216e0155216351582151742e20c46e7420aaa0c6209774912061d50f2050636b20426ff6203d2ca42012dee11fe5ed231fd30aa21face0891f2268931e7431311e3fc1051e30b3241e268b4a1dc4750a1dc3efb01d96888e1ce9797c1cbeb3591babc2941abf489a1ab8ea191a8c5d501a850eda1a44c5b71a3bbaf119ffae0b19421b8b18b7c2af17a1d4e0
  | 6, 2 => 0x3a8189a33907abd038f8099238f519bb38ed93633882791f383645053800e7bd37f376e337afcd403747a33c3728610b3726a6e336e93c0f36e60a05369cb8c63626a5f93542839335092c4e34ee3c5033cfe40333ab47e93391cef3337bd49d3373536132fa1c9832dbd398328c7aad3237c454323001793222731331e189b731d4a156317830773155c7bc30cbe07c308d52963058c06530426352302f7f702ff722cb2f7ab1342e672da42e5ce8c32e33539c2d9753702d15b2c82c90bb082c7a8afd2c224c902b832bec2b60b1d12b5a38e42b3059cf2ada44522aac4f872a9081922a7002102a0b016e29c0cf4729a703d029999734298185fb293ab390
  | 6, 3 => 0x4c6f61cd4c2c42b44c06b8254bc5b85b4b1218a74b0e66dc4a6645004a5318cb4a3abaf449f6935349f314bd49a63be64964c3174926913c490ff18948f3301948a89de648509f2348476cbe47fb653f47df652a47cd49bb4769b008473ddc2347262b3a46e268c9468a39f0467a5793455ae2854421c37643839dd5437ad2c44318d0d442fdbfc542d74538425f623e42401eb9423d6f4541b38e974180ff1c416bc30e40cf7f4240cad1fc3faa0f863f904bf93f3fdaf63f39a0f53f08f0b43eb12bf63e3740d13e1787fc3e0563833c87552c3c03a8913bca0a203bb48dc83b77dcfe3b4b41b53ae7d0a73ad5297c3aca590b3ab4eac63aa8c51f3a90ed8d
  | 6, 4 => 0x60f571d260cdd88f608d6d446059882c6058469f605073745fa7d13f5f7664e15f634dc05ec86c1f5ea5d7675e5801975e4e28745e099f4d5d1606c25cf912485c9d32895c5e339a5c49674a5bde174d5b419de15b1c856a5acdc93c5a9fccc95a2630c359fe078c59cc82f1598f40cb58f343c758c48c9857eef7d656d2657456b6aa0b56a42bcf566fb8c9561c13c35597d1b05522183654ebfe0954d31b0054ba759953d9c15753cb1d3b5358ec9352d4c1bf5283cb5c5217798051faf40951940cc751554ac751362ac950c8629350b4682e5096d816507949fc506dc042505828d05040efe94f7b00dd4eaf84f14e2b8c134e0334ef4dbd02604cbbd8de
  | 6, 5 => 0x78247a4177c869c377bc7acf7778a69a7733446677161f997713fbc6767d3c40762b060775cfafc575c9ca9875c87c2475a50a60758f9198755bad647320675172b5b2607213fbba720dae277202970771dc8eb771819a927147ddb07094e46870008ce66fde726c6efccbdb6e67fb316d9d83796d2c97716d15c5bb6cbc1b146c83f5186c72d7106c1b06786bdd55766bd916aa6b39c3ea6b1f51576ae617c06a7a24be6a154a5669312ed56903545568d3848068bfd64867aa57ba673363ea672bcafc66463bc76645b3a5662d86e8661d23f365b5203965440bea648dba396424cfef6403955062ab7910626c9aee626b3c8f61ae9954613ba4616104fc97
  | 6, 6 => 0x899b077d89917c1f896d46be89023a0a88a54dd58865dea0879233e58730fe43868fea9e865812738654e00085aff0978583242f85644ca08533794e851cbea085164c9d8505f60184b43a9184a986b684941f588402cd1183cd53da83843cdf831d3b7982859975823ef064823358c981e036f78199b4cf8191497781752d298115ff0680e9279b80d92cfd806f3138804f83a1804e352d800c08e37fb4639d7ed86a567eb2b8067e6f39f97e20f2177df19bd27d483bb77ced3f907c8343cb7c70acdb7c4e6ee57c12c6ab7b3afd9f7b301d977b10ef017ae1cc027aadc0457a9093947a3e34e07966843d79479ad1793b922178ed8fab78e5caf778267694
  | 6, 7 => 0x9c5d05f59c467e799b13b0519ac7edde9ab8b7ce9a8677eb9a5088a299e249eb99cf20bc99a208f79949cbf99933a09099330d2b98c0fff498b5866a98995e8e98758bd397ee54159796d86c9794ee85978f8c23977fb57d972490da96d76d9f96d169f596a2744c960124e295fd810195a13bcb95267c5e94f982ed94f7acee94f5682494f0857b94c9b8e994c202a9945f04c893d8648893d055c89387f31393566aa39306df019274261d90d6153c900c538b8f68ffbf8ee8e5178e2d73338c60d3658c2ce74c8c2983ba8c283f288c1cbb438c1022408c0f4c408b7127fa8b5ee6068b5e8acf8af4ea418ad89c058a5dd6a78a43ffe08a0d662289b7e9ab
  | 6, 8 => 0xb3f83c3eb38e569bb2560055b193d19cb17d5d6cb01eb719b01037e0afa94676af2e2725aebe3915adbee75dad78ba00ad0ef62babd1ce00abadfb45aba085baab509f7cab4cedb1aaca9169aab824efaaa4cbd5aa0b27dba9578f43a9399454a860bd17a5e78c65a547fd17a50cd2f3a49b422ba3bb02e7a33b3f73a3392e54a291472fa264a4c8a2421a9da228bd1ea1e21acea1bf85f1a19e916aa1781f09a1537116a14c14f7a137a000a0fedbeda05598a7a0326be69fb13b5a9fa82ea49f856ed29f58456f9f4d40e79f47bbb29eb3db4b9e7a808a9e1259eb9e0dbd169dcdfd5f9d6fc8f59d60278a9d4c0f8b9d3c54cf9cd7c86e9cc9eb919ca69ca4
  | 6, 9 => 0xcaae8294ca821623ca317b3bc942ff26c927175ac9202378c74e1866c730abb0c71353fdc6936ca8c55711b9c5475b0fc53ce369c51fb6b8c4cc410ec4421c25c3d6bdf5c25502c8c216fef1c200fca8c1a31eeac167c752c13b59b7c11f18b5c0913df2c09048bdc058edbcc0579f48c003e921bfbcc91cbf8b44f0bf1e0518bdc03678bdb3e450bd27e8bbbd1e4c92bcaaf2a7bc4af4cebc2d8309bc1b571dbb8024b6bb1d02e4baed8d9bba468805ba07fc03b9cdc7a0b9586fefb917a88ab8bf053ab8b91c13b8b0067bb7f033fdb7604e59b74b3e38b74203acb6ae3f9eb65a9a98b5eea7e8b5caf07ab5ae747bb5609f0bb4f3c0b6b4368c92b41f1d39
  | 6, 10 => 0xdd53a166dcaa4c93dc657821dc2d1153dbc521bcdbacb6aadb4f75d6db44c7a0db399693db395629dafbf2fedaec471adacf1a69dab80af6da86b7b4d9a50b12d9984439d98621a6d94ee17bd8e0665fd8d80e0bd8d3399bd8b486f5d8af0c8ed878299ed7f7be30d752829bd74d68bcd6abde67d62ae13dd608516dd60702f9d5bfeeb8d541c232d5067746d4d32304d4c31f21d4a036c4d3c8b82fd3915d2ed334cc8cd2cbfd42d295d5b1d2869fc0d1fce127d14559c6cffc5625cfab6502cf764727cf48df1fcf3c2a5fcf14380cce5e7691ce0cb97dcdf37e53cd974070cc576b08cc35c40ccb685021cb5dd82ccb222afccafe545ccaf3b50fcaeed997
  | 6, 11 => 0xefe7f471efa6e514ef860791ee4d150fee2bd2d8edf56e48edc85178ed80b709ec993de7ec8750edec5b4218ec2db48eebedbbdfebdb381beaddbe6feac18f0aea8286b5ea4becf7ea18acbfea1491f6e942fe6fe940c0dfe909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e7c27ad4e7a0de55e7934fefe766eb92e6cbbc2ce6a3e1f4e64adac5e62e99cae5e68811e5c8a6d5e5bf0f32e4bbaa12e4a979f7e4716d0fe3b4f0e8e36a6108e344a98ee334c597e27d7739e235a5a9e20197e4e1933521e17d8ef4e148ad8ce117b3d2e1077c27e0adb80de0015e6edf5125cddeee27ecde72a521de15aa77de00f521dde2ecacddba8595ddb835e9ddb3e078
  | 6, 12 => 0xffc3f5a7ff7b92f2ff63f199fef26220feae405dfe80ce65fe40c84dfe197ac2fd54fe89fd2be6b5fcf7cf8afc4243fafbdf5e92fb579f69fa9f5b04fa2d8d55fa0265aef9ba6bfdf9b7fa5ff979ff51f91bc0fbf8f40d3ff8d00aecf82c9525f7d55f41f7b07101f78bea83f76d0a1af6fa4ecdf6eacf4ff6a2d07af62e76c6f5ef3d0af566c459f5013eedf50128d5f500897ef48b452bf4662174f43dba5df2efe03bf2bf0bd8f2a2b254f24db3b8f226975ef2184e9af101ad9ef0e60ae7f0cdc61bf0c12065f03126f1f019a1fbf002dfd9f0026914
  | 7, 0 => 0xfa9f5b04f226975eec8750ede940c0dfe8f85e2ae5bf0f32e334c597ddba8595d3c8b82fd3915d2ec730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaa0b27dba93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4189023a0a85164c9d83cd53da804f83a1804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 8, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000f0f0f0f00000000000000000000000000000000000000000000000000000000030303030000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 1 => 0xf0f00000f0f0000000000000000000000000000000000000000000000000000030300000303000000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000f0f0f0f0
  | 0, 2 => 0xf0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaa0000aaaa00000000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000333300003333
  | 0, 3 => 0x20002000200020000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000fcfcfcfcfcfc0000000000000000000000000000000000000000000000000000fcfc0000fcfc
  | 0, 4 => 0xaa00aaaaaaaaaa00000000000000000000000000000000000000000000000000aa00aa00aa00aa000000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000022002200220022000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000a000a000a000a0000000000000000000000000000000000000000000000000003000300030003
  | 0, 5 => 0xf0f0f000f0f0f000000000000000000000000000000000000000000000000000f000f0f0f0f0f000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000cc00cccccccccc00000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aaaaaa00aaaaaa
  | 0, 6 => 0xff00ff0000000000000000000000000000000000000000000000000000000000ff0000ffff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000fe00fe00fe00fe00000000000000000000000000000000000000000000000000fcfcfc00fcfcfc00000000000000000000000000000000000000000000000000fc00fcfcfcfcfc00000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000fa00fa00fa00fa
  | 0, 7 => 0x202aaaa0202aaaa00000000000000000000000000000000000000000000000002020202aaaaaaaa0000000000000000000000000000000000000000000000000202020202020202000000000000000000000000000000000000000000000000010101010101010100000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000ff00ffffffffff00000000000000000000000000000000000000000000000000ff00ff00ff00ff
  | 0, 8 => 0x30303030000000000000000000000000000000000000000000000000000000003030000ffff0000000000000000000000000000000000000000000000000000030300000303000000000000000000000000000000000000000000000000000003020302030203020000000000000000000000000000000000000000000000000300ff000300ff0000000000000000000000000000000000000000000000000003000300ff00ff00000000000000000000000000000000000000000000000000030003000300030000000000000000000000000000000000000000000000000002aa02aa02aa02aa
  | 0, 9 => 0x50505050505050500000000000000000000000000000000000000000000000003ff03ff03ff03ff00000000000000000000000000000000000000000000000003ff03ff0000000000000000000000000000000000000000000000000000000003ff000003ff00000000000000000000000000000000000000000000000000000303ffff0303ffff0000000000000000000000000000000000000000000000000303ffff0000000000000000000000000000000000000000000000000000000003030303ffffffff0000000000000000000000000000000000000000000000000303030303030303
  | 0, 10 => 0xccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000c0ccccc0c0ccccc0000000000000000000000000000000000000000000000000c0c0c0ccccccccc0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000a0aaaaa0a0aaaaa0000000000000000000000000000000000000000000000000a0a0a0aaaaaaaaa0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a
  | 0, 11 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000f0f0000ffff00000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000f00ff000f00ff000000000000000000000000000000000000000000000000000f000f00ff00ff000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e
  | 0, 12 => 0x11111111111111110000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000f0fffff0f0fffff0000000000000000000000000000000000000000000000000f0fffff000000000000000000000000000000000000000000000000000000000f0f0f0fffffffff0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f
  | 0, 13 => 0x3030f0f03030f0f000000000000000000000000000000000000000000000000030303030f0f0f0f000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000002a2a2a2a2a2a2a2a00000000000000000000000000000000000000000000000022aa22aa22aa22aa0000000000000000000000000000000000000000000000002222aaaa2222aaaa00000000000000000000000000000000000000000000000022222222aaaaaaaa0000000000000000000000000000000000000000000000002222222222222222
  | 0, 14 => 0x33330000ffff0000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000000033223322332233220000000000000000000000000000000000000000000000003300ff003300ff0000000000000000000000000000000000000000000000000033003300ff00ff000000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000323232323232323200000000000000000000000000000000000000000000000030f030f030f030f0
  | 0, 15 => 0x33ff33ff33ff33ff00000000000000000000000000000000000000000000000033ff33ff0000000000000000000000000000000000000000000000000000000033ff000033ff00000000000000000000000000000000000000000000000000003333ffff3333ffff0000000000000000000000000000000000000000000000003333ffff0000000000000000000000000000000000000000000000000000000033333333ffffffff00000000000000000000000000000000000000000000000033333333333333330000000000000000000000000000000000000000000000003333333300000000
  | 1, 0 => 0x50505050f0f0f0f000000000000000000000000000000000000000000000000050505050505050500000000000000000000000000000000000000000000000004c4c4c4c4c4c4c4c0000000000000000000000000000000000000000000000004444cccc4444cccc00000000000000000000000000000000000000000000000044444444cccccccc00000000000000000000000000000000000000000000000044444444444444440000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f0000000000000000000000000000000000000000000000003c3c3c3c3c3c3c3c
  | 1, 1 => 0x55550000555500000000000000000000000000000000000000000000000000005500ff005500ff0000000000000000000000000000000000000000000000000055005500ff00ff0000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000005454fcfc5454fcfc00000000000000000000000000000000000000000000000054545454fcfcfcfc00000000000000000000000000000000000000000000000054545454545454540000000000000000000000000000000000000000000000005050f0f05050f0f0
  | 1, 2 => 0x575757575757575700000000000000000000000000000000000000000000000055ff55ff55ff55ff0000000000000000000000000000000000000000000000005555ffff5555ffff0000000000000000000000000000000000000000000000005555ffff0000000000000000000000000000000000000000000000000000000055555555ffffffff0000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000055550000ffff0000
  | 1, 3 => 0x88888888888888880000000000000000000000000000000000000000000000008888888800000000000000000000000000000000000000000000000000000000888800008888000000000000000000000000000000000000000000000000000088008800880088000000000000000000000000000000000000000000000000008080808080808080000000000000000000000000000000000000000000000000777777777777777700000000000000000000000000000000000000000000000070707070707070700000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f
  | 1, 4 => 0xa0aaa0aaa0aaa0aa000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000a000a000a000a0000000000000000000000000000000000000000000000000008c8c8c8c8c8c8c8c0000000000000000000000000000000000000000000000008a8a8a8a8a8a8a8a00000000000000000000000000000000000000000000000088aa88aa88aa88aa
  | 1, 5 => 0xaa00aa0000000000000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000a8aaa8aaa8aaa8aa000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000a8a8a8a800000000000000000000000000000000000000000000000000000000a8a80000a8a80000000000000000000000000000000000000000000000000000a800a800a800a800000000000000000000000000000000000000000000000000a2a2a2a2a2a2a2a2
  | 1, 6 => 0xaaaa000000000000000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000aa22aa22aa22aa22000000000000000000000000000000000000000000000000aa0aaa0aaa0aaa0a000000000000000000000000000000000000000000000000aa02aa02aa02aa02000000000000000000000000000000000000000000000000aa00aa00aa00aa00
  | 1, 7 => 0xaaaaa8a8aaaaa8a8000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000aaaa2222aaaa2222000000000000000000000000000000000000000000000000aaaa0a0aaaaa0a0a000000000000000000000000000000000000000000000000aaaa0202aaaa0202000000000000000000000000000000000000000000000000aaaa00aaaaaa00aa000000000000000000000000000000000000000000000000aaaa0000aaaa0000
  | 1, 8 => 0xaaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000aaaaaaaa22222222000000000000000000000000000000000000000000000000aaaaaaaa0a0a0a0a000000000000000000000000000000000000000000000000aaaaaaaa02020202000000000000000000000000000000000000000000000000aaaaaaaa00aa00aa000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00
  | 1, 9 => 0xaaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000aaaaaaaaaaaaa8a8000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8
  | 1, 10 => 0xaaaafafaaaaafafa000000000000000000000000000000000000000000000000aaaaeeeeaaaaeeee000000000000000000000000000000000000000000000000aaaaaaaaffffffff000000000000000000000000000000000000000000000000aaaaaaaaffaaffaa000000000000000000000000000000000000000000000000aaaaaaaafefefefe000000000000000000000000000000000000000000000000aaaaaaaafafafafa000000000000000000000000000000000000000000000000aaaaaaaaeeeeeeee000000000000000000000000000000000000000000000000aaaaaaaaaaaaffff
  | 1, 11 => 0xabaaabaaabaaabaa000000000000000000000000000000000000000000000000aaffaaffaaffaaff000000000000000000000000000000000000000000000000aafeaafeaafeaafe000000000000000000000000000000000000000000000000aafaaafaaafaaafa000000000000000000000000000000000000000000000000aaeeaaeeaaeeaaee000000000000000000000000000000000000000000000000aaaaffffaaaaffff000000000000000000000000000000000000000000000000aaaaffaaaaaaffaa000000000000000000000000000000000000000000000000aaaafefeaaaafefe
  | 1, 12 => 0xbbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000bbaabbaabbaabbaa000000000000000000000000000000000000000000000000babababababababa000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0000000000000000000000000000000000000000000000000afafafafafafafaf000000000000000000000000000000000000000000000000afaaafaaafaaafaa000000000000000000000000000000000000000000000000aeaeaeaeaeaeaeae000000000000000000000000000000000000000000000000abababababababab
  | 1, 13 => 0xcc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000c000c000c000c000
  | 1, 14 => 0xcccc8888cccc8888000000000000000000000000000000000000000000000000cccc0c0ccccc0c0c000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000cc44cc44cc44cc44000000000000000000000000000000000000000000000000cc0ccc0ccc0ccc0c
  | 1, 15 => 0xcccccccccccc0000000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000cccccccc0c0c0c0c000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0
  | 2, 0 => 0xccceccceccceccce000000000000000000000000000000000000000000000000ccccffffccccffff000000000000000000000000000000000000000000000000ccccfcfcfcfcfcfc000000000000000000000000000000000000000000000000ccccfcfcccccfcfc000000000000000000000000000000000000000000000000ccccccccffffffff000000000000000000000000000000000000000000000000ccccccccfcfcfcfc000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000cccccccccccccc00
  | 2, 1 => 0xcfcfcfcfcfcfcfcf000000000000000000000000000000000000000000000000cececececececece000000000000000000000000000000000000000000000000ccffccffccffccff000000000000000000000000000000000000000000000000ccfeccfeccfeccfe000000000000000000000000000000000000000000000000ccfcfcfcccfcfcfc000000000000000000000000000000000000000000000000ccfcccfcfcfcfcfc000000000000000000000000000000000000000000000000ccfcccfcccfcccfc000000000000000000000000000000000000000000000000cceecceecceeccee
  | 2, 2 => 0xeaeaeaeaaaaaaaaa000000000000000000000000000000000000000000000000eaeaaaaaeaeaaaaa000000000000000000000000000000000000000000000000eaaaeaaaeaaaeaaa000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000dddddddddddddddd000000000000000000000000000000000000000000000000dcdcfcfcdcdcfcfc000000000000000000000000000000000000000000000000dcdcdcdcfcfcfcfc000000000000000000000000000000000000000000000000dcdcdcdcdcdcdcdc
  | 2, 3 => 0xeeaaaaaaeeaaaaaa000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000eceeeceeeceeecee000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000ececececcccccccc000000000000000000000000000000000000000000000000ececccccececcccc000000000000000000000000000000000000000000000000eccceccceccceccc000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea
  | 2, 4 => 0xeeeeaaaaaaaaaaaa000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000eeeaeeeaeeeaeeea000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000eecceecccccccccc000000000000000000000000000000000000000000000000eecccccceecccccc000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000eeaaeeaaaaaaaaaa
  | 2, 5 => 0xeeeeeeee00000000000000000000000000000000000000000000000000000000eeeeeeaaeeeeeeaa000000000000000000000000000000000000000000000000eeeeececeeeeecec000000000000000000000000000000000000000000000000eeeeeaeaeeeeeaea000000000000000000000000000000000000000000000000eeeecceeeeeeccee000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000eeeecccccccccccc000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa
  | 2, 6 => 0xeeeeeeeeeeeeaaaa000000000000000000000000000000000000000000000000eeeeeeeeeeee0000000000000000000000000000000000000000000000000000eeeeeeeeeeaaeeaa000000000000000000000000000000000000000000000000eeeeeeeeecececec000000000000000000000000000000000000000000000000eeeeeeeeeaeaeaea000000000000000000000000000000000000000000000000eeeeeeeecceeccee000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa
  | 2, 7 => 0xf050f050f050f050000000000000000000000000000000000000000000000000f030f030f030f030000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000eeeeeeeeeeeeecec000000000000000000000000000000000000000000000000eeeeeeeeeeeecccc
  | 2, 8 => 0xf0f0f000f0f0f000000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000f0f03030f0f03030000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0
  | 2, 9 => 0xf0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f030303030000000000000000000000000000000000000000000000000f0f0f0f000000000
  | 2, 10 => 0xf0fcf0fcf0fcf0fc000000000000000000000000000000000000000000000000f0faf0faf0faf0fa000000000000000000000000000000000000000000000000f0f2f0f2f0f2f0f2000000000000000000000000000000000000000000000000f0f0fffff0f0ffff000000000000000000000000000000000000000000000000f0f0fcfcfcfcfcfc000000000000000000000000000000000000000000000000f0f0fcfcf0f0fcfc000000000000000000000000000000000000000000000000f0f0f0f0ffffffff000000000000000000000000000000000000000000000000f0f0f0f0fcfcfcfc
  | 2, 11 => 0xf4f4f4f4fcfcfcfc000000000000000000000000000000000000000000000000f4f4f4f4f4f4f4f4000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000f2f2f2f2f2f2f2f2000000000000000000000000000000000000000000000000f0fff0fff0fff0ff000000000000000000000000000000000000000000000000f0fef0fef0fef0fe000000000000000000000000000000000000000000000000f0fcfcfcf0fcfcfc000000000000000000000000000000000000000000000000f0fcf0fcfcfcfcfc
  | 2, 12 => 0xfa00fa00fa00fa00000000000000000000000000000000000000000000000000f8faf8faf8faf8fa000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000f8f8f8f8f0f0f0f0000000000000000000000000000000000000000000000000f8f8f0f0f8f8f0f0000000000000000000000000000000000000000000000000f8f0f8f0f8f0f8f0000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000f4f4fcfcf4f4fcfc
  | 2, 13 => 0xfafa0000fafa0000000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000faf0faf0f0f0f0f0000000000000000000000000000000000000000000000000faf0f0f0faf0f0f0000000000000000000000000000000000000000000000000faeafaeafaeafaea000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000faaafaaaaaaaaaaa000000000000000000000000000000000000000000000000faaaaaaafaaaaaaa
  | 2, 14 => 0xfafafaaafafafaaa000000000000000000000000000000000000000000000000fafaf8f8fafaf8f8000000000000000000000000000000000000000000000000fafaf0fafafaf0fa000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fafaf0f0f0f0f0f0000000000000000000000000000000000000000000000000fafaeaeafafaeaea000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000fafaaaaaaaaaaaaa
  | 2, 15 => 0xfafafafafafa0000000000000000000000000000000000000000000000000000fafafafafaaafaaa000000000000000000000000000000000000000000000000fafafafaf8f8f8f8000000000000000000000000000000000000000000000000fafafafaf0faf0fa000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000fafafafaeaeaeaea000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fafafafa00000000
  | 3, 0 => 0xfc54fc54fc54fc54000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000fc00fc0000000000000000000000000000000000000000000000000000000000fc000000fc000000000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000fafafafafafaf8f8000000000000000000000000000000000000000000000000fafafafafafaf0f0000000000000000000000000000000000000000000000000fafafafafafaaaaa
  | 3, 1 => 0xfcf0fcf0f0f0f0f0000000000000000000000000000000000000000000000000fcf0f0f0fcf0f0f0000000000000000000000000000000000000000000000000fcecfcecfcecfcec000000000000000000000000000000000000000000000000fcdcfcdcfcdcfcdc000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000fcccfccccccccccc000000000000000000000000000000000000000000000000fcccccccfccccccc000000000000000000000000000000000000000000000000fca8fca8fca8fca8
  | 3, 2 => 0xfcfcccccfcfccccc000000000000000000000000000000000000000000000000fcfccccccccccccc000000000000000000000000000000000000000000000000fcfca8a8fcfca8a8000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000fcfc000000000000000000000000000000000000000000000000000000000000fcf8fcf8fcf8fcf8000000000000000000000000000000000000000000000000fcf4fcf4fcf4fcf4000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0
  | 3, 3 => 0xfcfcfcfc00000000000000000000000000000000000000000000000000000000fcfcfcf0fcfcfcf0000000000000000000000000000000000000000000000000fcfcfcccfcfcfccc000000000000000000000000000000000000000000000000fcfcfc00fcfcfc00000000000000000000000000000000000000000000000000fcfcf8f8fcfcf8f8000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000fcfcf0f0f0f0f0f0000000000000000000000000000000000000000000000000fcfcececfcfcecec
  | 3, 4 => 0xfcfcfcfcfcf0fcf0000000000000000000000000000000000000000000000000fcfcfcfcfcccfccc000000000000000000000000000000000000000000000000fcfcfcfcfc00fc00000000000000000000000000000000000000000000000000fcfcfcfcf8f8f8f8000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000fcfcfcfcecececec000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000fcfcfcfca8a8a8a8
  | 3, 5 => 0xfcfcfcfcffffffff000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcf0000000000000000000000000000000000000000000000000fcfcfcfcfcfcfccc000000000000000000000000000000000000000000000000fcfcfcfcfcfcfc00000000000000000000000000000000000000000000000000fcfcfcfcfcfcf0f0000000000000000000000000000000000000000000000000fcfcfcfcfcfccccc000000000000000000000000000000000000000000000000fcfcfcfcfcfc0000
  | 3, 6 => 0xfeaafeaaaaaaaaaa000000000000000000000000000000000000000000000000feaaaaaafeaaaaaa000000000000000000000000000000000000000000000000fe00fe00fe00fe00000000000000000000000000000000000000000000000000fdfdfdfdfdfdfdfd000000000000000000000000000000000000000000000000fd00fd00fd00fd00000000000000000000000000000000000000000000000000fcfffcfffcfffcff000000000000000000000000000000000000000000000000fcfefcfefcfefcfe000000000000000000000000000000000000000000000000fcfcfffffcfcffff
  | 3, 7 => 0xfefeaaaaaaaaaaaa000000000000000000000000000000000000000000000000fefe0000fefe0000000000000000000000000000000000000000000000000000fefcfefcfefcfefc000000000000000000000000000000000000000000000000fefcfefcfcfcfcfc000000000000000000000000000000000000000000000000fefcfcfcfefcfcfc000000000000000000000000000000000000000000000000fefafefafefafefa000000000000000000000000000000000000000000000000feeefeeefeeefeee000000000000000000000000000000000000000000000000feaafeaafeaafeaa
  | 3, 8 => 0xfefefcfefefefcfe000000000000000000000000000000000000000000000000fefefcfcfefefcfc000000000000000000000000000000000000000000000000fefefcfcfcfcfcfc000000000000000000000000000000000000000000000000fefefafafefefafa000000000000000000000000000000000000000000000000fefef0f0fefef0f0000000000000000000000000000000000000000000000000fefeeeeefefeeeee000000000000000000000000000000000000000000000000fefeccccfefecccc000000000000000000000000000000000000000000000000fefeaaaafefeaaaa
  | 3, 9 => 0xfefefefefcfcfcfc000000000000000000000000000000000000000000000000fefefefefafafafa000000000000000000000000000000000000000000000000fefefefef0f0f0f0000000000000000000000000000000000000000000000000fefefefeeeeeeeee000000000000000000000000000000000000000000000000fefefefecccccccc000000000000000000000000000000000000000000000000fefefefeaaaaaaaa000000000000000000000000000000000000000000000000fefefefe00000000000000000000000000000000000000000000000000000000fefefeaafefefeaa
  | 3, 10 => 0xfefefefefefefefe000000000000000000000000000000000000000000000000fefefefefefefcfc000000000000000000000000000000000000000000000000fefefefefefef0f0000000000000000000000000000000000000000000000000fefefefefefecccc000000000000000000000000000000000000000000000000fefefefefefeaaaa000000000000000000000000000000000000000000000000fefefefefefe0000000000000000000000000000000000000000000000000000fefefefefeaafeaa000000000000000000000000000000000000000000000000fefefefefcfefcfe
  | 3, 11 => 0xff00ff00aa00aa00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00fc00ff00fc00000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ff00000000000000
  | 3, 12 => 0xff00ffffff00ffff000000000000000000000000000000000000000000000000ff00ff00ffffffff000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00ff00fc00000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff00fc00fc00000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000ff00ff00cc00cc00
  | 3, 13 => 0xff88ff00ff88ff00000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000ff22ff22ff22ff22000000000000000000000000000000000000000000000000ff0fff0fff0fff0f000000000000000000000000000000000000000000000000ff0aff0aff0aff0a000000000000000000000000000000000000000000000000ff03ff03ff03ff03000000000000000000000000000000000000000000000000ff02ff02ff02ff02
  | 3, 14 => 0xffa8ffa8ffa8ffa8000000000000000000000000000000000000000000000000ffa8ffa8ff00ff00000000000000000000000000000000000000000000000000ffa8ff00ffa8ff00000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ffa0ffa0ff00ff00000000000000000000000000000000000000000000000000ffa0ff00ffa0ff00000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000ff88ff88ff00ff00
  | 3, 15 => 0xffaaff00ffaaff00000000000000000000000000000000000000000000000000ffaaff00ff00ff00000000000000000000000000000000000000000000000000ffaafeaaffaafeaa000000000000000000000000000000000000000000000000ffaafaaaffaafaaa000000000000000000000000000000000000000000000000ffaaeeaaffaaeeaa000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffaa0000ffaa0000
  | 4, 0 => 0xffaaffaaff02ff02000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000ffaaffaafeaafeaa000000000000000000000000000000000000000000000000ffaaffaafaaafaaa000000000000000000000000000000000000000000000000ffaaffaaeeaaeeaa000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffaaff02ffaaff02
  | 4, 1 => 0xffcc0000ffcc0000000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffc0ffc0ff00ff00000000000000000000000000000000000000000000000000ffc0ff00ffc0ff00000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffaaffaaffaaff00000000000000000000000000000000000000000000000000ffaaffaaffaaaaaa000000000000000000000000000000000000000000000000ffaaffaaffaa0000
  | 4, 2 => 0xffccffccfcccfccc000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffccff00ff00ff00000000000000000000000000000000000000000000000000ffccfcccffccfccc000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000ffcccccccccccccc
  | 4, 3 => 0xffeeeeeeffeeeeee000000000000000000000000000000000000000000000000ffeeccccffeecccc000000000000000000000000000000000000000000000000ffeeaaaaffeeaaaa000000000000000000000000000000000000000000000000ffeaffeaffeaffea000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000ffccffccffccff00000000000000000000000000000000000000000000000000ffccffccffcccccc000000000000000000000000000000000000000000000000ffccffccff00ff00
  | 4, 4 => 0xffeeffeeffeecccc000000000000000000000000000000000000000000000000ffeeffeeffaaffaa000000000000000000000000000000000000000000000000ffeeffeeff00ff00000000000000000000000000000000000000000000000000ffeeffeeeeeeeeee000000000000000000000000000000000000000000000000ffeeffeecccccccc000000000000000000000000000000000000000000000000ffeeffeeaaaaaaaa000000000000000000000000000000000000000000000000ffeeffaaffeeffaa000000000000000000000000000000000000000000000000ffeeff00ffeeff00
  | 4, 5 => 0xfff0ff00fff0ff00000000000000000000000000000000000000000000000000fff0ff00ff00ff00000000000000000000000000000000000000000000000000fff0fcf0fff0fcf0000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000fff0f0f0f0f0f0f0000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffeeffeeffeeff00
  | 4, 6 => 0xfffaaaaafffaaaaa000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0fff0fff0ff00000000000000000000000000000000000000000000000000fff0fff0fff0f0f0000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000fff0fff0fcf0fcf0000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000fff0fff000000000
  | 4, 7 => 0xfffafffaff00ff00000000000000000000000000000000000000000000000000fffafffafafafafa000000000000000000000000000000000000000000000000fffafffaf0f0f0f0000000000000000000000000000000000000000000000000fffafffaaaaaaaaa000000000000000000000000000000000000000000000000fffaffaafffaffaa000000000000000000000000000000000000000000000000fffaff00fffaff00000000000000000000000000000000000000000000000000fffafafafffafafa000000000000000000000000000000000000000000000000fffaf0f0fffaf0f0
  | 4, 8 => 0xfffcfcfcfcfcfcfc000000000000000000000000000000000000000000000000fffcf0f0fffcf0f0000000000000000000000000000000000000000000000000fffcccccfffccccc000000000000000000000000000000000000000000000000fffc0000fffc0000000000000000000000000000000000000000000000000000fffafffafffafffa000000000000000000000000000000000000000000000000fffafffafffaff00000000000000000000000000000000000000000000000000fffafffafffaf0f0000000000000000000000000000000000000000000000000fffafffaffaaffaa
  | 4, 9 => 0xfffcfffcff00ff00000000000000000000000000000000000000000000000000fffcfffcfcfcfcfc000000000000000000000000000000000000000000000000fffcfffcf0f0f0f0000000000000000000000000000000000000000000000000fffcfffccccccccc000000000000000000000000000000000000000000000000fffcfffc00000000000000000000000000000000000000000000000000000000fffcff00fffcff00000000000000000000000000000000000000000000000000fffcff00ff00ff00000000000000000000000000000000000000000000000000fffcfcfcfffcfcfc
  | 4, 10 => 0xfffeffaafffeffaa000000000000000000000000000000000000000000000000fffeff00fffeff00000000000000000000000000000000000000000000000000fffefefefffefefe000000000000000000000000000000000000000000000000fffefcfcfffefcfc000000000000000000000000000000000000000000000000fffeaaaafffeaaaa000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000fffcfffcfffcff00000000000000000000000000000000000000000000000000fffcfffcfffcfcfc
  | 4, 11 => 0xfffefffefffefffe000000000000000000000000000000000000000000000000fffefffefffeff00000000000000000000000000000000000000000000000000fffefffefffefcfc000000000000000000000000000000000000000000000000fffefffeffaaffaa000000000000000000000000000000000000000000000000fffefffeff00ff00000000000000000000000000000000000000000000000000fffefffefefefefe000000000000000000000000000000000000000000000000fffefffefcfcfcfc000000000000000000000000000000000000000000000000fffefffeaaaaaaaa
  | 4, 12 => 0xffff0000ffffffff000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000ffff0000fcfc0000000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffff000000000000
  | 4, 13 => 0xffff8888ffff8888000000000000000000000000000000000000000000000000ffff8888ffff0000000000000000000000000000000000000000000000000000ffff8800ffff8800000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000ffff0f0fffff0f0f000000000000000000000000000000000000000000000000ffff0303ffff0303000000000000000000000000000000000000000000000000ffff00ffffff00ff
  | 4, 14 => 0xffffaa00ffffaa00000000000000000000000000000000000000000000000000ffffaa00ffff0000000000000000000000000000000000000000000000000000ffffa8a8ffffa8a8000000000000000000000000000000000000000000000000ffffa8a8ffff0000000000000000000000000000000000000000000000000000ffffa800ffffa800000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffffa0a0ffff0000000000000000000000000000000000000000000000000000ffffa000ffffa000
  | 4, 15 => 0xffffaaaaffff0000000000000000000000000000000000000000000000000000ffffaaaaffaaaaaa000000000000000000000000000000000000000000000000ffffaaaafefeaaaa000000000000000000000000000000000000000000000000ffffaaaafafaaaaa000000000000000000000000000000000000000000000000ffffaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffffaaaaaaaa0000000000000000000000000000000000000000000000000000ffffaaaa00000000
  | 5, 0 => 0xffffcccccccccccc000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000ffffcc00ffff0000000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffc0c0ffff0000000000000000000000000000000000000000000000000000ffffc000ffffc000000000000000000000000000000000000000000000000000ffffaaaaffffaaaa
  | 5, 1 => 0xffffeeeecccccccc000000000000000000000000000000000000000000000000ffffeeeeaaaaaaaa000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000ffffccccffffcc00000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffccccffcccccc000000000000000000000000000000000000000000000000ffffccccfcfccccc000000000000000000000000000000000000000000000000ffffcccceeeecccc
  | 5, 2 => 0xfffff0f0f0f0f0f0000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000fffff000ffff0000000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000ffffeeeeffff0000000000000000000000000000000000000000000000000000ffffeeeeeeeeeeee000000000000000000000000000000000000000000000000ffffeeeeeeeecccc
  | 5, 3 => 0xfffffafaf0f0f0f0000000000000000000000000000000000000000000000000fffffafaaaaaaaaa000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000fffff0f0fffff000000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000fffff0f0fff0f0f0000000000000000000000000000000000000000000000000fffff0f0fcfcf0f0000000000000000000000000000000000000000000000000fffff0f0fafaf0f0
  | 5, 4 => 0xfffffcfccccccccc000000000000000000000000000000000000000000000000fffffcfc00000000000000000000000000000000000000000000000000000000fffffc00fffffc00000000000000000000000000000000000000000000000000fffffc00ffff0000000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000fffffafaffff0000000000000000000000000000000000000000000000000000fffffafafafafafa000000000000000000000000000000000000000000000000fffffafafafaf0f0
  | 5, 5 => 0xfffffefeaaaaaaaa000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000fffffcfcfffffc00000000000000000000000000000000000000000000000000fffffcfcffff0000000000000000000000000000000000000000000000000000fffffcfcfffcfcfc000000000000000000000000000000000000000000000000fffffcfcfefefcfc000000000000000000000000000000000000000000000000fffffcfcfcfcfcfc000000000000000000000000000000000000000000000000fffffcfcf0f0f0f0
  | 5, 6 => 0xffffff00ffaaff00000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fffffefefffffefe000000000000000000000000000000000000000000000000fffffefeffff0000000000000000000000000000000000000000000000000000fffffefefefefefe000000000000000000000000000000000000000000000000fffffefefefefcfc000000000000000000000000000000000000000000000000fffffefefcfcfcfc
  | 5, 7 => 0xffffff00ffffff00000000000000000000000000000000000000000000000000ffffff00fffffc00000000000000000000000000000000000000000000000000ffffff00fffff000000000000000000000000000000000000000000000000000ffffff00ffffcc00000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000ffffff00fffcff00000000000000000000000000000000000000000000000000ffffff00fff0ff00000000000000000000000000000000000000000000000000ffffff00ffccff00
  | 5, 8 => 0xffffffccff00ff00000000000000000000000000000000000000000000000000ffffffcccccccccc000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffffffaaffff0000000000000000000000000000000000000000000000000000ffffffaaffaaffaa000000000000000000000000000000000000000000000000ffffffaaffaaff00000000000000000000000000000000000000000000000000ffffffaaff00ff00000000000000000000000000000000000000000000000000ffffffaaaaaaaaaa
  | 5, 9 => 0xfffffffcff00ff00000000000000000000000000000000000000000000000000fffffffcfcfcfcfc000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffff0ffff0000000000000000000000000000000000000000000000000000fffffff0ff00ff00000000000000000000000000000000000000000000000000fffffff0f0f0f0f0000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000ffffffccffff0000
  | 5, 10 => 0xffffffff33333333000000000000000000000000000000000000000000000000ffffffff0f0f0f0f000000000000000000000000000000000000000000000000ffffffff03030303000000000000000000000000000000000000000000000000ffffffff00ff00ff000000000000000000000000000000000000000000000000ffffffff0000ffff000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000fffffffcfffffffc000000000000000000000000000000000000000000000000fffffffcffff0000
  | 5, 11 => 0xffffffffa800a800000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000ffffffffa0a00000000000000000000000000000000000000000000000000000ffffffffa000a000000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ffffffff88880000000000000000000000000000000000000000000000000000ffffffff88008800000000000000000000000000000000000000000000000000ffffffff55555555
  | 5, 12 => 0xffffffffc0c00000000000000000000000000000000000000000000000000000ffffffffc000c000000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000ffffffffaa000000000000000000000000000000000000000000000000000000ffffffffa8a8a8a8000000000000000000000000000000000000000000000000ffffffffa8a80000
  | 5, 13 => 0xffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffffeeee0000000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000ffffffffcccccc00000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffffffffcc000000000000000000000000000000000000000000000000000000ffffffffc0c0c0c0
  | 5, 14 => 0xfffffffffc000000000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000fffffffffafa0000000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000fffffffff0f0f000000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000fffffffff0000000
  | 5, 15 => 0xffffffffff00cc00000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000fffffffffefefefe000000000000000000000000000000000000000000000000fffffffffefe0000000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000fffffffffcfcfc00000000000000000000000000000000000000000000000000fffffffffcfc0000000000000000000000000000000000000000000000000000fffffffffc00fc00
  | 6, 0 => 0xfffffffffff00000000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000ffffffffffcc0000000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000ffffffffffaa0000000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ffffffffff00fc00000000000000000000000000000000000000000000000000ffffffffff00f000
  | 6, 1 => 0xfffffffffffffcfc000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffffffffcfffc000000000000000000000000000000000000000000000000fffffffffffc0000000000000000000000000000000000000000000000000000fffffffffff0fff0
  | 6, 2 => 0xffffffffffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xc2eb1794f01afdd73c2ea9828ed2a965f3beead82ced2aba5e3c0abe75cf0199a5f3bea6697cf0bb09ae3c0a66974ed2afa5f3be26697cefb99a5e3b4abf974efaaba0b3
  | 2, 0, 1 => 0x2f8a965f3b4aad97cf0bad9d63
  | 3, 0, 0 => 0xb4aa597d4f4c0a6693a0b4b4a9d909014c0a6693a3e4c0afb99a5f4c2eb69e9ae4b4aae958cf4c0a66939d74bf6b3795ae4b4aa5948cf4c0a66939834c2e9e795ae4b4abaab8cf4b4aae944cf4be6ae7953a4b4a66795d64
  | 3, 0, 1 => 0xb4aa59493a4c0ace998cf4c0a66938cf4c2ea9794ca4b4abf8b53a4c0a6696a4e4be2668a5ae4bfabf82dae4be266949b84bfebf53d3a4b4abfaba5f4bfabf75dae4b4aa590dae4bfabf6b9834bee6693d3a4b4a66979ae4
  | 3, 0, 2 => 0xc2ec3ad9ae4c2e97829014c2ea9a45e54bf280795ae4b4aae929c04bfabf6b8cf4b9266795cf4c0ebf82dae4b4aa597d014be2a5948cf4b4aad948cf4beeb3795d74b4a7f795d64b967f795cf4bbe92795ae4b4a6697d864
  | 3, 0, 3 => 0xb4abf922394beeb3794cf4bee6682da54c0ebf6b8cf4b96b3795ae4be2d299a5f4c0a669393a4b4a6681dae4c2e878294f4be26697e524bd680795ae4c0a6693a024b96a2795ae4b4abf940cf4002f899a5f3c2e91795ae4
  | 3, 0, 4 => 0xbee66795d24beecf998cf4c0abb938cf4c0ec5795ae4bf2ae795d74c2eb653d384c12c4795ae4c0e80795ae4b4a667fdcf4bfabf6b93a4be6ae928cf4be26697d864c02bf6b8cf4be26690d014bee669724f4c0a668c93a4
  | 3, 0, 5 => 0xbea6682dae4c0abe6b8cf4c2eb675dae4c2ecb6b8cf4c2eb66b9834b4a6697da54b96c4795ae4c0abb82dae4b4aa58d9d74b7e66795d74c0abb75dae4c0abb6b9834bea66795d74be26686dd74beed0794cf4be26686d834
  | 3, 0, 6 => 0xb4aa597dd74b4aa597de54c0abb6b8cf4b4aa58a54f4c0666795d74b4aae95e4a4c0a669660b4beeac82de54b4a66795c74b4abf821ae4b7e6682dae4beeac795d74bf2ae794cf4bfebf6b8cf4beeac795834c2eb682dae4
  | 3, 0, 7 => 0xbee66944cf4c2eb66b8cf4b4aa599a5f4be26694a0b4bee6693dca4c2e7d795ae4b4aa597e0b4c2eb6aa4cf4c2e7b795ae4be266949d74b4a66801ae4bd266909014be266949834c2ec253d014c0a66940cf4c2e79795ae4
  | 3, 0, 8 => 0xc2e7a795ae4c0abb809ae4b4aa597ccf4b4abf956484b4a8d8a14f4b4a6697de24b4a66819c64c2ea99e9e54b4a6697d9c4bd6a3795ae4beead794cf4c0a66964cf4beeac794cf4c066682dae4b4aa597dae4c2ea0795014
  | 3, 0, 9 => 0xb4aae929d74b4aae929834be26690dae4c2eb86b8cf4c2eb66b93a4c26bf6b8cf4be26697d4f4b4aa58d93a4c2eab794cf4c0abb6b93a4b9266829ae4b4abe948cf4b4a6682d874be266948cf4c2ecf6b8cf4c2e60829ae4
  | 3, 0, 10 => 0xc2ec3795ae4b4aa5795d74be26697d014c2eb96b8cf4c2e907954f4b967f819ae4c2eb76b8cf4b4abf9221f4c0a66821ae4be2669493a4c06bf6b8cf4be6ae795c04c2e87795814b4aae92a0b4beeac7953a4b4abf849834
  | 3, 0, 11 => 0xc0a6693a244b4a66975e54b4a73795d74c2eaf795ae4c2e7e795ae4bb6668a14f4c2ec0795ae4b4aa582dae4b4a66795d04b4a66829ae4b4aa582dd74c2eba6b8cf4b4abf89d4f4b4aae928cf4c0abd60d014b9266819ae4
  | 3, 0, 12 => 0xc26ae794cf4b4aa58a5ae4bba93795ae4b4aa5949b84beaae794cf4bdaa2795ae4b4abf921fa4b9280795c64b4a7382dae4c2eaa794cf4be2a5795d74c2e8e795ae4bba80795ae4b4aad795d74b4aae9293a4c0acc6b8cf4
  | 3, 0, 13 => 0xb4a6697ddd4b967f795ae4c2eb66b8ca4c0abc53d3a4c0ac86b8cf4b4a66829d64c2ea982de54be2668d9d74b4a7f829ae4b4a668a1ae4be2a582dae4c2ea9795d74b4aad82dae4c2ece794cf4c2ea9795834b4abfaaccf4
  | 3, 0, 14 => 0xb4abf921834bea66948cf4c16bf6b8cf4be26697dd74c2eb0794cf4b4a807fdc64be26697de54beeac93ccf4c2ea9794cf4002d2a965f3b4a66791d74be2668a54f4c0a6689d4f4b4abf905014c0a6685d834b4a7f795c64
  | 3, 0, 15 => 0xbe6ae795834be26697ccf4c0666948cf4b4aa597d864b4a6682dab4b4aa590d014beeac795ca4b9666819cf4be26697dae4b4a66795b14c2ec16b8cf4b4abf9220b4c2eb6605014be26697e0b4b4aa597e524b4abf921d74
  | 3, 1, 0 => 0xc0ad06b8cf4b4aa586dd74b4aa586d834b927f795ae4be6ae82de54c2e60795d64be2668d93a4c2ea1795ae4c0ac482dae4c2ea97953a4b4a6675db34b4abf9520b4be6ae795d74c2ea9a85e54c1ebf6b8cf4b4abf920cf4
  | 3, 1, 1 => 0xbee6693e0b4c0ac46b8cf4b4abf950cf4c2eb2795ae4b4aae795d24c02bf60d014bee6693dd74b4a667a1ae4b92807fdae4c2e7c795ae4bee6693d834c2eb2aa5e54bee6696dd74c0abd6b8cf4c0a66789d74b9266795d64
  | 3, 1, 2 => 0xbe26682dd74b4aae959d74c0abc6b8cf4bee6696ccf4c2ec76b8cf4b4aa5949d74b4abe795d74b4aa5949834be266795d74c2e97795384b4a66909ae4b4aae82d9c4c0a66905014b4abf9213a4b9280795ae4be6ae794cf4
  | 3, 1, 3 => 0xb4abe82dae4be26682dae4bf2b4795ae4b4abf775d74b9692795ae4b4aa594a0b4bfabf920cf4bee6693ccf4bfabf7e9ae4b4a7f7fdae4
  | 4, 0, 0 => 0xb967f795ae53d6fb999e567d3a5baa668a61b53d6d2a15e56b93a5b4a6697db56b96d2999e56b9275b4a92795ae4e96f8999e575d865b4a66849e560d6d2999e5758ca5b4a9d8be0b4056d2a161b53d3a5bca6682de56b96feafdfa53d015b4a7f7fd4f405400b4a66795d64
  | 4, 0, 1 => 0xb4a66795ae2a1400b4aa5948cf4b96d2999e573d6d2a2de56b9835beeac795ae33d6d2999e56b9165b4abf87a0b53d6e5a49e553d015b4a66795cf4e96d2999e575c095b4a958d9ae33d6d2afe656b8cf5be2d299a0b6b9705a35e553ccf5b9280795ae2e16fbab266794cf5
  | 4, 0, 2 => 0xb7666795ae33d70ba5de560d015b4a66949b86196d299a05795ae5bc666795ae5a96d2a362053d3a5be26682d4f4056d2a89e56b9835b4a6682dee6b96d2a2de575dae5b4a66795d72fd6d2999e56b8d95bae8d7958353d6f899a52794cf5999e56b8cf13570bc0a6682dae5
  | 4, 0, 3 => 0xb4abf911ae33d6eba360b7954f5b4a66795ce6b96f4a6de5404cf5c2e887954f33d6d2af1e553d3a5b4ac8795ae33d70b9ea66795ae5c2e7a981e56b96f1a55e560d015b4a8b82de56b9701999e56b8cf5b4a668a5ae6196d2999e56b96b5beed2999e57296d2999e56b8525
  | 4, 0, 4 => 0xb4aae795be33d6d2a01e56b8ca5baa6686d4f4e96f899a526b8cf5c0a66809de6b970b989e56b8cf5c2e9782de540570ba29e553ccf5b4a669221f7956d2afe6690dae5c2ea97954f33d6d2999e5635835be26682dae6196d299a2f6b93a5c2ed2ab9e575d6d29d9e56b8cf5
  | 4, 0, 5 => 0xb96668197b4056d2afe0f6b8cf5b4a66795d453d6d2ada666b9835c2e9e7954f4056ea999e56b93a5b4a66891e56b970ba1de560d4f5b4a7f795814056d2afe0b7e1ae5b4a9d8bd0133d6f2999e56b8cf5b4a9d8d50133d6f199a3660d015b4a7f795cf33d6d2acde575dae5
  | 4, 0, 6 => 0xb4a66795b153d6d2afe4553ccf5b4a667bdae33d6ec99a1b53ccf5b4a6d795ae33d6d299a277954f5bb68b7954f4e9702999de6b93a5c2eb69e94f4056d299a17795835b4a66861ae4e96d2999ea795ae5c0af499a434056d2999e5689835b4ab6999d76b96d2b2e666b8cf5
  | 4, 0, 7 => 0xb4a66795d76956d2999e55ed2a5b4a6682dae2c16d29c5e56b8cf5b4ab699a0b6b96ec999e56b8cf5b4abf87e1153d6d2999e56b85c5c2eca7950133d70ba1e0b7954f5b4abf8794f33d6d2a09e56b8cf5bc6668da0b40570fb4a66795d75b4aae795a833d6d299a58795ae5
  | 4, 0, 8 => 0xbca66795ae5c56d2a2de56b8cf5b967f795ae4056d2999e56b8e65c2e7a795ae33d6d2999e569d3a5b4a66795ae0b16d2999e56c5085b4a6682dae59d6d299a0b77dae5b4aa3795ae5bd6d2999e561ccf5b4aa59498633d6d29fde56b8b85bca9d795834056d2999ae33c5a5
  | 4, 0, 9 => 0xb4abf7e1ae33d6eaa15e553d3a5002d299a5f6192d2a01ff6b8b85b4a668294f4e170ba5de5404cf5b4a66795ae5e56d2999e560d045b4aa2795ae33d6f2a760b795015bfabf60d4f40570299a1753ccf5b4a667955f33d6eba35e553ccf5b4a9d8bd71405400c0a66938cf4
  | 4, 0, 10 => 0xb4a6697e526196d2999e56b8d45b4a66831ae33d6d2999e55f53a5bba66795ae33d6d299a0b6b9a55bae8d7959a33d702b4a66938cf5b4ab6aa66633d6d2999e5701ae5b4a7b999e56b96feafe0b53d015b4a6682dae0296d2999e56b8bc5b4a66955e56b96ed99a4f6b8cf5
  | 4, 0, 11 => 0xc0a668c1ae33d6d2ada666b8cf5c0abb779ae33d400bfabf6b8cf4c2e877954f33d6e7999e56b8cf5be666795ae60d6f199a36404cf5c2ea97950133d6d299a0b7a5ae5bd29b7953a4056d29f666795ae5b4aae9299433d70299a248594f5b4abf9214f33d6d2acde56b8cf5
  | 4, 0, 12 => 0xb4a66795564216f399a36404cf5b4a9d8bd3a4056e5999e56b8c15bca66795ae4e96d2999e56b8b95b4a66795ae5f96d299a5c93dae5b4a80795ae2e170ba7de5404cf5b4a668a5e56496d2afe2c7e9015b4aae929e533d6e4999e5718cf5be2668d90133d6f9999e575dae5
  | 4, 0, 13 => 0xb4a66795ae4956d2999e56c5015b4a807e1e56b96d2a95e56b9835bca9d7950133d6efa49e553d015b4a668f1e56b96d2999e56b8dd5b4a667cdae33d6d2999e5718c15b4aa5999e575d702bb6668a54f5be66682de56b96d2999e56d9ae5c2f02afdae33d6d2afe9d90d015
  | 4, 0, 14 => 0xb4aa99ea667956d2aba4a6b8cf5b4a74795ae33d6d2999e56b9085c0ad299a0b6b96d2a56365a9015b4a66829e56b96d2999e56b83f5bfad2afdae33d6d2a95e575dae5c2e987950133d6d2999ae33c425b4a66795ae1116d2aba66928cf5bb66689a1853d6d2a15e56413a5
  | 4, 0, 15 => 0xb4a667e5e56b96d29ea66795ae5b4a66921fa7956d2999e56b9815b4a8b795ae4e96d2999e56b86a5b4a66795b86b96d2999e542ccf5bd2668cd834056d2b120b795ae5b4a667a1ae53d6d2a960b795ae5bfabf53d0133d6d2b15f8795ae5c0ebf82d4f4056d299a43619015
  | 4, 1, 0 => 0xb4a667a1ae1216d2999e5719835b4a95795d76b96d2a764a6b8cf5b4a66795d26b96d2999fd795ae5c2e917954f4056d2999ae33c735b4a9590e3640570ba8697795015b4a95795ae60d6d2999e56493a5b4a66795d76716d2b3e666b8cf5c2ec3ad94f4056eba35e553d3a5
  | 4, 1, 1 => 0xb4a6682db56b96e5a89e553d015b4a66795ae0f56d2a95e575ccf5bb666861ae33d6d2af5e56b8cf5b4a66795e275d6d2a6de56b9795be6ae7954f33d6d2999e575dc65b4ad0795ae33d6d2999e56b95c5bd2668ce0b4056d2a966682dae5c2e977953a4056f2a75e55c5015
  | 4, 1, 2 => 0xb4abf845fa53d6d299a0b795c65b4a66881ae33d6ee999e56b93a5bd2667957f4056ea999e56413a5b4abf9210133d6d2795ae33c5e5b4a667c1ae33d6f5a01e553d015b9280795ae53d6f9999e56b8cf5b4a9582de56b96f499a408cd015b4a66795ae3616d2aae66794cf5
  | 4, 1, 3 => 0xb4ab8999ae33d6dc999e56b8cf5b4a6686dd7619702999e16b8cf5b4ab6999ae4e970ba1de553d3a5c0a66781ae33d6f199a364e9015b4a6686d8660d6d299a1f795ae5b96668194f4c56eb999e56b9285b4a66795564056ed99a1868ccf5bb6ac7954f33d6d299a3b8bdae5
  | 4, 1, 4 => 0xb4a66795d76816d2999e5644cf5b4a66885e56b96d299a0a6b8cf5b4ac4795ae33d6d299a22795ae5be266795d753d6d2999e533c8a5b4aa5795ae33d6d299a437958b5b4a6682dae6716d2999e533c8b5b4a667954f475703afd4f404cf5b4a667a1ae0f56d2a961b53ccf5
  | 4, 1, 5 => 0xbd2668cd0133d6d2ab1e56b9835bee6693d4f33d6d2795ae33c775b8266795ae33d6d2a161b6b8cf5b4aa582dae33d70499a01795ae5c02668d90133d6d2afddb53d3a5bca9d7953a4056d299a0b789ae5b4abf8b1834056d2999e5721ae5b4a66795ae2b56d2999ff718cf5
  | 4, 1, 6 => 0xc0ad299a296b96d2a55e56b8cf5b4a66819ae60d6d2999fb795ae5bfabf53d3a4056d299a41795015b4a667a1ae4056d2afe2c82d015b4a9c795ae33d700afd4f404cf5c2e607954f4e16d2999e5755015b4a66795ae14d6d2ab1e575dae5b4a6682dae3256d299a5675dae5
  | 4, 1, 7 => 0xc0e807954f40570b985e56b8cf5b4a66795ae1b16d299a26861ae5b4a668194f4a9400b4a666c4384be68d795ae33d6d2ab20b795ae5b4aae911e533d6e59fde56b8c15b4a66795c633d6d299a0675dae5999e56b8cf1ed6fb99a4b794cf5b49e56b8cf13170bb19e553ccf5
  | 4, 1, 8 => 0xc1666795ae33d6f9ab9e5404cf5b4abf7e9d96b96e4999e56b8c15c12c47954f4056d299a0b819ae5bee6693d9f33d6d2af21b53ccf5b4a66795554056f0999e56b8cf5b4a66795ae4b96f899a0b6b94f5b4a6697de56b96f4a6de5684cf5b49e56b8cf1916e4999e553d385
  | 4, 1, 9 => 0xb4abf78dae33d6d2afe48764cf5b4a66795ae1016f4a6de56b8cf5b4a66921e575d6d2a563662ccf5c0ec57954f4056d2ade666b8cf5be266795b86b96d2999e56b8285b4a66795ae5c96d2af1e56b8cf5b4a66795d653d6d2afe8a53ccf5b4a66921e560d6d299a09795ae5
  | 4, 1, 10 => 0xb4a6693dca6b96e2999e56b8cf5b4ac3999e56b9702bee66948cf5b9666805e56b96e9999e56b8cf5bae66795d76b96d299a206b93a5baa6686dae33d6eb999e56b9835be666795ae4e96d2ae6666b8cf5c0ad299a026b96d2999e56b8345b9280795ae4056d2999e56b9375
  | 4, 1, 11 => 0xc0a668c5834056d299a5275d865b4a667951133d70b981e56b9835b4a66795ae1a16f1999e575d015b4aba999ae33d6f9a75e5404cf5bd26693d0133d6d299a516b8cf5b4a66795ae3716d2a762f6b8cf5b4a669498660d6f1999e560d015b4a73795ae33d6d299a4882de55
  | 4, 1, 12 => 0xb4a66795ae5a16d2999e575db45bce66795834056d2afe2c404cf5b4a66795ae2c56eda2de56b8cf5be266795d74056d2999e5759815c0abb60d4f4056d2afe1160d4f5c2e60795d76b96eb99a0b795ae5b4a9d8ee2f4056d2a965253ccf5b4a66795ae0f96f8999e560d015
  | 4, 1, 13 => 0xc0a668c60b4056fb999e57299f5b9266795d76b970b9820b795ae5bd2668fd834056d2999e575cac5c0a668fa314056d2999e56b9305b4aac795ae33d6d2a36218514f5b4a6695de56b96d299a566b8cf5b4a6694a0b6196e4999e56b9835b4a8c7954f4e96d2a95e56b93a5
  | 4, 1, 14 => 0xb926682de56b9666795ae33c945b4ac0999e56b96f499a334e9015be2a5795ae33d6d299a066b8cf5c2eb660d4f4056e5b11e553d015b4a80795ae4996e59fe66795ae5bee6693d0133d702aee0b53d015b4abfaba5233d6d2afe1182d4f5b4aad795ae33d6eda2de568ccf5
  | 4, 1, 15 => 0xc2eb682d4f4056d2999e57193a5c2e997950133d6d299a4e795835baa8586d4f33d6d2999fa795ae5b4a66795754056d2a55e56b93a5b9a66795ae33d400c0abb6b8cf4c2e63795ae33d6f4a6e33404cf5c2eb5795ae33d6d29fa66795ae5c2ea9a5de533d70bb2d4f404cf5
  | 4, 2, 0 => 0xb4abf8214f4056d2afe6697dae5bc695795ae33d666795ae33c7e5b4a667f9ae33d6d2999e56b9215c1e66795ae33d6d299a48794cf5be26682dae4056d2999e56b9775baa85795ae33d6d299a4e795d75bfebf53d0133d6d2abe66795ae5c2e97795ae33d6d2999e573cb85
  | 4, 2, 1 => 0xb4abf8b50133d6d2999e553d0c5b4a6693a0b795400c2eb66b8cf4c2ea9999e533d6f499a35404cf5c2ea9981e533d6d2999e5759015bae66795ae33d6d2a4de56b9265b8ed299a0b6b96d299a4e8f9e55beed299a5f7956d2afddc60d015b92667fdae33d6d299a5482de55
  | 4, 2, 2 => 0xc0a668c50133d70299a4e53ccf5b4abf765ae60d6d299a1d795ae5b4a66795b15596e59fde56b8cf5c2e60795ae33d6d2999ff6b8c15bc6668d9ae33d6d299a52618cf5c2ea9795ae33d6e59fde55ed015c0ad2aedae33d6f4b31e5404cf5b4a66795ae4a16d2999e5675835
  | 4, 2, 3 => 0xb4ab9a750133d6d299a47794cf5b4a66795ae37d6e59e266795ae5b4a667956033d400beeac794cf4c2e797954f4056e4999e55ed015b4abf765d76b96d2999e56b9185c0abb53d0133d6f8999e553d3a5c0aed99a0b6b96d2afe1153ccf5b4abfa362953d6f899a366b8cf5
  | 4, 2, 4 => 0xb4abf8b13a4056d2ab9e5701945b4a8e999e56b96d2afe0b765ae5b4a80999e57196d299a5f6194f5b4abf8a9ae33d6d2999e553d385bd2668fd0133d70bb4ab66b8cf5b9266795ae33d6d2afe488b0cf5b4a8586d9033d70b9ede553d015b4a66795ae1d56d2a9652404cf5
  | 4, 2, 5 => 0x30b9e9e56b92d299a436b9865beed2ab1e533d700999e560d015b4a66795ae2ed6d299a5a939e55b6a66795ae33d6d2ab1e56b93a5c2eb653d0133d6d299a336b9795b4a6e795ae33d70bbee66795d75b4a6682dae3016d2999e56c5ae5b4aaa999e533d6f2a75e56b8cf5
  | 4, 2, 6 => 0xc2e97a1de533d6d2999e56b8d25b4a667958c33d6d2afe48794cf5b96d299a066b96d299a4e794cf5b4a667fdd76b96d299a066b93a5b4a66795d7471400be266948cf4c0a669314f33d6d299a37795ae5bfabf6b94f33d6d2999ff6b9835b4a66951e533d6d2999e560d1c5
  | 4, 2, 7 => 0xb4abf999fa6b96d2999e46b8cf5b4ace999e533d6f5a8de553d015b4a6682dff6b96f4a89e560d015b4aa9999e560d6d2999e5661835b4a9590de54056fb999e56a0cf5b4aae999e57016d2999e574dae5b4a66929c06b96eba35e56b8cf5b4a66795814e16eda2e1853ccf5
  | 4, 2, 8 => 0xb4a66795ae60d6f8b4a66948cf5b4a667950a33d6d2999fc795ae5baa6686d9033d6d2afe66920cf5b4a667b1e56b970bb4a66829ae5c2ed29e9e56b96d2999e56c4cf5bfabf8b10133d6d2999e5599015b4a66921e54e96d2999e56b8ba5b4aa9999e575d70ba5de5404ca5
  | 4, 2, 9 => 0xc2e608294f40570b9e9e553d015bae8d8514f33d70b991e56b8cf5c0abb8094f40570299a2382d4f5b4a66795ae47d6d2afdd96b8cf5b4abf921ae33d6d2aa66682de55b4a66795d76b96eb999e56b93a5c0a668c60240570baa1e5404cf5bb68c7954f33d70baa687794cf5
  | 4, 2, 10 => 0xc2e60795ae4e96d2999e56b8d65c2e877954f3296ed99a2553ccf5c0a669390133d6d299a3e795ae5b4a667d9ae33d6d299a526193a5c2e87795ae33d6d2999e56b9565b4a8d8514f4a16d2999e56e9ae5b4a66795ab33d6d29fe066b8cf5b4a957958b60d707a75e5404cf5
  | 4, 2, 11 => 0xbfa667e9e56b96d2999e8795ae5b4a66901e56b96f299a2f6b8cf5b4abf8654f33d6f4b2e66404cf5b4a66795b76b9702aed4f4e9015b4abf8454f4e96e499a0a53d015bda66795ae5e16d2999e56b9705b4a66795ae48170299a314e9015b4a66795824056d299a0b795ae5
  | 4, 2, 12 => 0xb4a66795764e970299a32404cf5be6ae7959433d6d299a0d6b8cf5b4abf76dae33d6fe99a48794cf5b4a66795624e96d2999e56b9355b4a667fd7b4056d299a5f619015be2669498633d6e4999e56b93a5bd2668cda133d6d2999e5414cf5b4a66795ae1ad702999e36b8cf5
  | 4, 2, 13 => 0xc2e897954f33d6feafdae404cf5b4a6682dae4796d2999e5775d75c0aca9990133d6f499a336b8cf5c2eb853d0133d70bad94f4e9015b4a667959b4e96d299a4e809e55b4a66795d70616d2999e55493a5b4a667fdae33d6d2999e575d955b4a70795834056d2999e56eccf5
  | 4, 2, 14 => 0xb4a66795bf6b96f999a4a6b8cf5bfabf8454f33d6d299a5a795ae5b4a666b8cf10d70299a2353ccf5c2e91a1de553d6d299a4e7953a5b4ab0999e533d6f4a89e5404cf5b4aa9999e533d6d2999e553d325b92807954f4a96d2a15e575d4f5999e56b8cf1956d2a51e56b8cf5
  | 4, 2, 15 => 0xc0a6693a3133d6d2999e56b81f5b4a66795ae5a5666795ae33c625002d2a95e575d2f9ab9e56b8cf5b9280999e56b96e59fde553d315b4a66795a660d6f199a365a9015b4a66795ae33d6d29fde553d385be6ae999e533d6d2999e55d1315b4a666b8cf06d70299a1660d4f5
  | 4, 3, 0 => 0xb4a8d8518353d6d299a03795ae5b9666795cf3056d2a2e186b8cf5b4a66795ae315400b4aae928cf4b4a66795d759570ba69e5404cf5c0a6685a0b53d6d2afe34404cf5c0abb8c50133d6d2b06666b8cf5b4a668c9e54e96d2999b36b8cf5b4a666b8cf23970299a4d404cf5
  | 4, 3, 1 => 0xbee6693de533d6f1999e56b9835beed2999e575d6d2a6de575dae5b4a667a1ae33d6d2999e56b8275b4a80985e56b96d299a0b775ae5bb6ac795ae33d6d2a6de56b9835b4abf765ae4e96fc999e575dae5b4a6690de56356d299a0b769ae5b92667954f4c56d2999e5560cf5
  | 4, 3, 2 => 0xb4abf99a0b6b9702999e26b8cf5be266795ae60d6d2a321b53ccf5b4a66819744056d2999e56b8cd5b4aa586dae33d6ed99a2553d3a5bc666795d76b96f9a75e56b8cf5bd26693dae33d70299a0853d015bc66690e364056d2999e56b9335b4a66795ae29d6d2afe48844cf5
  | 4, 3, 3 => 0xb4a8d9294f33d6d299a436b9675c2e78795ae33d400b4a667a0484b4a66795ae5c56d2afe2c6b8cf5b4a8c795ae33d6e59fe0653d015b4a9b82de56b970badd4f404cf5002d299a0a6b92f8999e575dae5baa66795d753d6d299a52694cf5b4a8d8520b53d6d2999e56b8cb5
  | 4, 3, 4 => 0xbca9d8bd0133d6e499a0653d015b4a66795ae31170bb0de553d015be26682de56b96d29fde56b9835002d2a960b6b92d299a3a6b9835c0a668f60b4056d299a136b8cf5bd666795ae60d70bae54f404cf5b4a66795ae2cd6f199a0b795ae5b4a66829ae3296d299a29795ae5
  | 4, 3, 5 => 0xbfe667954f4e96d2a95e575d865b4a66795d16b96d2a361a53ccf5b4aae99a5f7956feafdd96b8cf5bfa66795d76b96d2999ff6b93a5b4a7f7954f4a96fe999e56b9835b4a7f795d76b96fb99a4f6b8cf5b9280795ae33d6d2ab9e5670cf5b4a66895ae33d6d2aee4e794cf5
  | 4, 3, 6 => 0xb4aa1999e56b96d2aede56b9835be266795d733d6d299a0a53d015b4a668a5ae4796d2999e56b9175b4aa9999e54e96d2999e56b97a5bfa6682de56b96edb1e6653ccf5b4a66809e56b96d299a21851ae5b4aa9a86667956d29fe0b795ae5b9666795ae32970299a1653ccf5
  | 4, 3, 7 => 0xb4a9b795ae33d6d299a53795ae5b4a66795d66b96d2a361453ccf5c2ec07954f4056d2a960b53d015bf266795ae33d6d2a9652794cf5b4a66795ae4e96d2999e553d395c2e8f7954f33d6f4a6de55e5015b4a807fd4f4a96d2aede575dae5b4a668b5e54e96d2999e575d905
  | 4, 3, 8 => 0xb4a66795b96b96d299a57929ae5b4a66829814056f8999e56b8cf5c0a668c5ae33d6d2999e56b9805c0a668f50133d6d2999e56b0cf5b4a80999ff6b96f899a1b53ccf5bc666795ae33d6d2999e560d025b4abb82de56b96d2afe8d82dae5c2e7e7954f4056d2a16297954f5
  | 4, 3, 9 => 0xb4a7c999e56b96d2999ae33c745b4a668d9d76196d2a3614668cf5b4a667fd4f4c56d2acaa9999e55b4abe795ae33d6f3999e56b8cf5beea6999e533d6d2999e56b8215b4a666b8cf16d702aedae53ccf5b4aa582dae6196d2795ae33c7d5b4aa599a5233d666795ae33c4a5
  | 4, 3, 10 => 0xb4a95795ae5a96d2999e5758cf5b4abf8e20b4056d2afe668a5ae5c2ee5a01e56b96d2999e560d2d5bfa66795ae33d6d2aca66795ae5c0e6682de56b96f199a3662ccf5b4a7f795ae33d6d299a3a6b8cf5be26682dae33d702b4a6690dae5bd666795ae33d6d2a96526b8cf5
  | 4, 3, 11 => 0xbd69d795834056d2795ae33c365b4a8d7954f4d96d299a52670cf5c0a668654f33d6d299a5982de55b4a66895ae4e96d2a15e553d3a5b4a6697de56216d2999e56b8a15c0a6685a0253d702b314f404cf5bb6668614f4c170bad9ae53ccf5c42d299a0b6b96d2afe2c844cf5
  | 4, 3, 12 => 0xc2ea77954f33d6d2999e56b8505b4aac93dae33d6d299a52788cf5b4a66941e533d70299a1653d3a5beeac7954f33d70ba39e553d015b4abb795ae33d6eea01e553d015b4abf8e62c4056d2a763a60d015bd29c7950133d6ea99a297954f5b4a7799a0b6b96d2afddd6b8cf5
  | 4, 3, 13 => 0xb4a8d8514f4e96d299a5f795865b4a66795d72a56d2a563682d015b86d2999e575d6d2af636404cf5b4a668a58653d6d2999e55953a5bdaa27954f4056fd999e5725ae5b4a66795ae0c16d2999ae33c8d5b4abf771ae33d702b1a6653ccf5c0a66939e533d6d2a563660d015
  | 4, 3, 14 => 0xb4abf8e10133d6f899a5253ccf5002e59fde56b92f1999e56b93a5b4ab4795be6b96fbab1e567ccf5b4a667957c4056eea4de553d015b66667954f4e9703999e56b8cf5b4ac7999ae33d70b9e9e56b94f5c2eb6a5d0133d6d2999e56b8c35b4a9b795ae4e96d299a5f75d865
  | 4, 3, 15 => 0xbfabf795ae33d6d2999e562d835b4a66965e533d6d2999e56b90e5b4a66795ae04d702aedae404cf5be266795ae4e96d299a488e5e55b4abf845ae33d6d2999e55413a5baa667954f4e96d299a5f82d865b4a668a5e564170b981e56b8ca5c0a66939ae33d6d2999e56b8ce5
  | 4, 4, 0 => 0xb4a6697dae6196d2999e56b9385c2eb6a1d4f33d6d2999e56b8d35b9266795ae3296d2ab1e5729ae5b4a667951233d6eb99a146b8cf5b4a66795d762d6d2999e56b8d15b4a66795ae3316d29fe0a53d015b4aa58d90133d6d299a2853d015c0a668d10133d6d2a05e56b8cf5
  | 4, 4, 1 => 0xc2eb66b90133d6fe999e56b93a5c0a668c61633d6d2999e575cc85c0ac853d0133d6e5b4a7f795ae5b4a8586d4f4856f3a75e5404cf5c0266795ae33d6d2ab9e575d945b4a7f795ae4e96f4ab1e5404cf5b4a66795c26b96d299a0673ccf5b4aae7959460d6d299a146b9285
  | 4, 4, 2 => 0xb4a668cdae60d70ba5e7a795015b967f7954f4056d2aba0b795945bb6668694f33d6d2aee02795ae50030baa5e533d2d2a763a404cf5b4a66795b10996d299a0b6b8a95c2eb653d01329702aee1653ccf5bfabf999ae33d6d2a15e56b9215bd69d7950133d6d2afe46404cf5
  | 4, 4, 3 => 0xb4a66861ae4c1702ad6666b8cf5b4a667959e4e96d29d666795d75b4a66929d76b96d2aede56b93a5b4a667955933d6d2999e56413a5beeac7950133d6d299a4a6b9835b4a668cdd76b96d299a066b8b85b4a66795c46b96d2a5636404cf5b4a66794cf2016d2a7236404cf5
  | 4, 4, 4 => 0xc2e60795814056d299a4a82dae5b4a66795ae1456d2999e56b4cf5c2ed2aa5e533d400b4a66795b14b4a66795c533d6d299a3382dae5b4a9e999e56b96d299a5c795ae5b4a6697d8633d6ed99a4f53ccf5bb68b7954f4c16d2afe9a404cf5b4aae999e575d70b995e56b8cf5
  | 4, 4, 5 => 0xb926679581405705afd4f404cf5be666795c06b96fb999e575dc95baa6686d4f48570b9e9e56b9015b4a66795ae08d6d2999e56b97f5bb6668618353d6d2999e56b8695b4a6682dae0696d299a408cdae5b4a66795834d16d2ada7a999ae5b4a668ede56b970ba1e7a7954f5
  | 4, 4, 6 => 0xb4a66794cf0cd6d299a5b75dae5c2ea6795ae33d6d2ab9e5650cf5bb6668620b53d6d2999e56b8a05b4a667954f4ad70bbeeae794cf5b9280795744056f199a43795015b4a66795ae2c96eca35e553ccf5baa66795ae4856d299a366193a5bb6927954f33d6f899a52404cf5
  | 4, 4, 7 => 0xc2ed2afe0b6b96f499a335e5015bc6667958b60d6e5999e56b92f5b4aa5795d753d6d2a91e56b8cf5c2e96795ae33d6d29b5e553d3a5b4a66851d76b96d299a26795ae5b4a6693dd76b96d29c1e56b8cf5c2ec153d0133d6d299a146b9835b4a6693dae60d702bee66795d75
  | 4, 4, 8 => 0xc0a66855ae33d6ff99a1b53ccf5b4a668520b6b96d299a336b8cf5b4a9d8bd9733d6d2a161b60d4f5b4a6693e0b6b96ed999e553d365b4aae9294f33d400b4abf920cf4b4a66795ae099702bd26682dae5b4a667954f4216d2999e533c195c0a6693a1633d6ec999e553d3a5
  | 4, 4, 9 => 0xb4a958d93a4056d2999e56b8715bba8d7954f33d6d299a08795ae5b4a80795ae5bd6fb999e575d9f5b4a667954f41d70299a0b805ae5b4a85795d76b96d2afeae795d75bee667959f60d6ff999e56b8cf5b4a85795ae60d6d299a4a6b8cf5bee66795a533d6d2afe1253ccf5
  | 4, 4, 10 => 0xbb6668614f33d6d299a04795ae5b4a66795b10e170299a4b6b8cf5bc6958d90133d6e5999e5725ae5bee6682de567d6d2a160b795ae5b4a66795d773d6d2999e575db25c0afb99a0b6b96d299a0a6b94f5b4a66795d76216d2999f26b8cf5b4a8586e0b53d6d2999e573d835
  | 4, 4, 11 => 0xb4a668bdae60d70299a4e778cf5b49e56b8cf24170bb4a66795d65c1ebf53d0133d6d29fde55d1015b4abd795834056d299a0b795cf5b4a66795ae3896d2999e5759385b4a80795be6b96d2a960b6b94f5b4a66795cc6b96fb999e5724cf5b4a66869ae33d6d2999e56b8ca5
  | 4, 4, 12 => 0xb4a668e5e56b96d299a146b8cf5b4a6693dae33d6d2afeae82dae5bb6927954f4e970ba85e553d015b4a8b795ae4c16ea99a1b60d4f5b4a66795ae4556d2795ae33c465002d2999e86b92d299a2f75dae5b4a6696dae33d702b120b53d015b4aa5795b86b96d2a01e5718b85
  | 4, 4, 13 => 0xb4a807fd74405666795ae33c3a5c0a66805ae33d6d2a364a6b8cf5b4a66861ae60d6d299a2e6b8cf5b4aae795944e96ea999e575dae5b4aa9a46667956d299a2f82dae5b726679583405702999e160d015b927f7954f4056ea999e56b9835b4a9d7957f4056d2999e575d865
  | 4, 4, 14 => 0xb4a8586d4f33d6d2a95e575d015bde66795ae33d6d299a3f6b9835c0a66779d76b96d299a0b75d865b4a66861d76b96d2999e56b8d75baa6686e0b53d400be6ae794cf4bb68b7958353d702af54f404cf5b4ac3ada666b96d2999e554ccf5b4aa579583405702999de6b9835
  | 4, 4, 15 => 0xc2e7c7954f4056d299a336b93a5b4aae991e533d70299a0b779ae5b4a668620b6b96d2999e533c325bee667959f33d6d2aba4a404cf5b4a667d5ae33d6d2a15e56b8cf5002e4a01e56b92d2afe9d82dae5baa6682de56b96d2a49e56b8cf5b4a91999e56b96d2a11e56b8cf5
  | 4, 5, 0 => 0xbca9d7959733d6d2a71e560d015be6d2ab9e533d6f9a35e553ccf5b4a66795ae34170ba19e56b8cf5c0a66859ae33d6d2999e5605015b4a9b8cdae33d6d299a4a6b93a5b4a66795cf33d6d2999e56b96a5bb6c87954f33d6d2999e853d015b92807fd4f4056eda2e0b7954f5
  | 4, 5, 1 => 0xb4a66795ae4d96d299a55921e55c0abb795ae33d6e4b4a80795ae5b4a95795d74056d2a764a404cf5bae8d7954f4a16d299a0a6b9015c0ac453d0133d400be266795d74b4a66795ca6b96d2a362053ccf5bba8d7954f4e96d2a55e560d015b4a6682dae6196d299a1c795ae5
  | 4, 5, 2 => 0x2fb99a4f33d2d299a4e891e55b92807954f4056d299a43795ae5b4a66795ae1616d2a36146b8cf5b4a668bdae33d6ed99a1853d3a5b4a668d5ae33d6d2a960b6b9015b9666819ae3056d2a162986d4f5b4a66795bc33d6d2ae28d53ccf5b4a66795834656d2999e5569015
  | 4, 5, 3 => 0xb7e66795ae33d6d2999e56913a5c0a667814f4e96ea999e56b8cf5c2eb6795ae33d6fa999e56b8cf5b4a66795ae3956f8b4a66795d75c0ad299a5f6b9702aee666b8cf5be26686dae33d6f4a6de560d015bbe66795ae4bd6ea99a1b53ccf5b6666795ae33d6d2b31e56b8cf5
  | 4, 5, 4 => 0xbd29b82de54056d2ab9e575dbe5b4aa58d9ae33d6eda2de553ccf5b4a66795ae36d6d299a146b93a5b4a66795ae4b16d2a762f60d015bca66795ae60d702999de6b8cf5b4a6693dae4e96d299a186b8cf5b4a66795ae3856e5999e56b9785b4a669094f405709999e56b8cf5
  | 4, 5, 5 => 0x2d299a2f6b9715c0abc53d0133d6d29fde56b8ca5bd2ac795ae33d70bb1d4f404cf5b4a66949dd33d70bada666b8cf5c2eb6981ae33d6d2999e56b8c25beed299a4f33d6d299a3f6b8cf5bca66795d76b96d299a496b8cf5b4aa57954f4e9400be26682dae4
  | 5, 0, 0 => 0xb66667954f404cf6c2e66981e56b8cf6b4a6682de5641016b4acc7954f404cf6b4a66795ae33c5d6c2ad2999e56b8cf6b4a9b795ae404cf6baad2999e56b8cf6b4a668197b404cf6b92667954f4a8cf6b4a6690de553d016b4a667954f404586b4a8d8514f404cf6b4a668bd4f404cf6b4a668d54f404cf6b4a66795d733cac6
  | 5, 0, 1 => 0x2d2999ee795ae5c0ad2999de6b8cf6c0abb9994f404cf6b4a66865e553ccf6b4abf99a1153ccf6b4a66949ae618cf6b4a66795a34e9016b4a66795ae60cc16bbe667954f4bd016bc666795ae404cf6b4a66795ae518cf6b4a66845e553d3a6b4a6685a027954f6bd296999e5404cf6beed2999e553d3a6002d2795ae33c1d5
  | 5, 0, 2 => 0xb4a66795ae528cf6b4a66795ae3d4cf6b4a6686d903bccf6b4a66795b46b8cf6be266795ae404cf6b4a668d96a4f5016b4a667954f4a8c16b4a6679550404cf6baa667954f404cf6b4a66795ae33c456bb6667954f4c0fa6b4a6686ddb53ccf6b4a66795d76b8c16bb6d2a2de553ccf6c2eb67954f404cf6b4a667954f404e56
  | 5, 0, 3 => 0xb8ed2999e56b8cf6bca667958353d016c0a667794f404cf6b4a6f999e56b8cf6b4a667958b60d4f6b4a668614f404cf6b4a667954f404e16b96667957853d016b4a667954f33c556b4a66795ae4e8606b4a667e9e56b8cf6b4a66859e553d3a6b4a6679583505016b4a8d7954f3e4cf6002d2999ae33c385b4a66795db6b8cf6
  | 5, 0, 4 => 0xb4a66795ae484cf6b4a66795ae368cf6b4a667954f404c26b4a66795ae33ca36b4a667958a53ccf6b4a9d999e565ccf6b4a72999e560d016b4a668fd4f404cf6b4a667954f4b4cf6b4ac6999e553ccf6b4a6682de56b8c16b4a66795ae33c226b4a66795ae33cac6b4a667954f404db6b4a668514f4e9016b4a667954f4b1016
  | 5, 0, 5 => 0xb4a9d795434e9016b4a66795ae651836b4a6679563404cf6b4a66795ae60d3d6b4a667954f384546c0aed99a1b53ccf6bfa66795ae404cf6b4a668bd7153d016b4a66985e56b8cf6b4a7f7954f404ca6b4abfa35e553d3a6b4a8079574404b86c2eb69994f404cf6c2eb69814f404cf6b4a7f795ae404cf6b4a9d8a9e5404cf6
  | 5, 0, 6 => 0xb4a857954f4e9016bfa66845e553ccf6b4a66795ae60cec6b4a667954f4e8f96b4a667954f49d016b4a927954f4e9016b4a66795d76b9946c0aed999e56b8cf6b4a66795d76b93d6b4a66795ae4a0cf6b4a66795ae3d0cf6b4a66795ae33c976bca6682de553d016b4a6690e364f5016002f4a6de5404cf5b4a6682de562d4f6
  | 5, 0, 7 => 0xb4a6679590404cf6b4a66795ae460cf6b4a66795d86b8cf6b4abf795d96b8cf6b4a6682de56b9946002d2a762f404cf5b4a958d94f404cf6b4a6682de56b93d6002f2999e56b8cf5b4a66939e56b8cf6b4abf9954f404cf6b4a667958353d2a6b92807954f404b86bf6d2999e575dae6b4a66795d76b9836b4a668ade5404cf6
  | 5, 0, 8 => 0xb4aa27958353d016b4a6682dee53d016b4a6682de56b9836b4a66795ae404506b4a667954f404d96c2f0299a0b53d016b4a667954f404a86b4a66795ae33cb66b4a667959e404cf6b4a66795ae33cc06b4a667959053d3a6bb666855e553ccf6b4a8b7958353d016b4a667954f459016b4abb795ae404cf6b4a668d9e1404cf6
  | 5, 0, 9 => 0xb4a667954f404526b76667954f404cf6b4a6682de553d2a6b4a66981e56b9836b4a66795ae33c086b4a667954f4e0cf6b4a6682de575dae6b4a667954f4e8fe6bc6667956a53d016b4a66795ae33c666b4a66795ae584cf6b4abfa7636404cf6b4aae999e575d4f6bd2d2a6de5404cf6b4a667954f4e9136b4a668d1e5404cf6
  | 5, 0, 10 => 0xb4a66799e56b8cf6b4a66795cf4c4cf6c2ef4999e56b8cf6c2e7a981e553d016b4a8d795ae3d4cf6b4a66795ae33caf6b4a8b82de553d016002d299a0b6b8b05b4abf999d96b8cf6c32d2999e56b8cf6b4a66795ae33c8f6b4a66981e575dae6b4a66795654e9016bb666795ae67ccf6b4a667956b53d016b4a66795d96b93a6
  | 5, 0, 11 => 0xb4a667954f4e8076bd29b79548404cf6b4abb859e553ccf6b4a6682de56b8f26b4a668bd4f4e9016bcad2999e56b8cf6b4a767954f404cf6b4a66795ce53d016b4a668c616794cf6b4a66795ae33c026b4a6692211794cf6b4a66795ae33cc16b4ac87954f404cf6b4a66795ae64ccf6bd266795484e9016c2e7a999e553d016
  | 5, 0, 12 => 0xb4a66795ae534cf6b4a66795af6b8cf6b4a668b1e56b8cf6b4a667fde56b8cf6002d2a2de56b8cf5b4a807954f404ca6c0a66809de53d016c2e627954f404cf6b4a668d986404cf6b4a66795ae180506b4a66795013946d6002d2795ae4e81d5b4a669820b795ae6b4a6679583470cf6b4abf99a4353d016b4a66795ae450cf6
  | 5, 0, 13 => 0xc2efb999e56b8cf6b4a66795ae4e8f56b4aae7959453ccf6bb6667954f3fccf6b4acb9994f404cf6b4abf83d4f404cf6b4a66795bd6b8cf6b4ab69998353d016baa667954f4e9016b4a66891e553d016002eba35e553ccf5b4abf82df853d016b4a6679de56b8cf6bca667954f404cf6b4a667fd4f4a8cf6b4a667958b53ccf6
  | 5, 0, 14 => 0xb4a6d7954f404cf6b4a66795ae4e8ac6b4a668cda153ccf6b4a6698de56b8cf6c0a667794f4e9016b4ab5999e56b8cf6b4ab4999e575dae6b4a8d8514f3d4cf6b4a668614f4e9016b4a667a9e553d016b4acd999e56b8cf60030ba5de5404cf5b4aa9a5e66794cf6002d2999e56b9795002d2999ae4e8385b4a667958b60d016
  | 5, 0, 15 => 0xb4a6682d4f404b06b4a97999e56b8cf6b4a717954f404cf6b4ab699a0b53d016b4a66795ae574cf6bb2667954f404cf6b4a667954f4045c6b4a99999e5404cf6bfa66795d96b8cf6b4a667d1e56b8cf6b4ed2999e56b8cf6b4a827954f404cf6b4a66795835ed016b4a66795ae650cf6b4a667bd4f404cf6b4a66795ae4f4cf6
  | 5, 1, 0 => 0xb4a6682ddf53d016b4a66795d76b8cf6baed2a35e553ccf6b4aa37956f53d016b4a66795ae53c266b4a66795ae4c0fa6b4a7f7954f404b86b4a667954f488cf6b4a66795ae470cf6b4a66795ae33c9d6bf6d2999e56b8cf6b4a66795ae60ccf6b4a6653d0133c5a6002d2999e5701ae5b4a66795ae3b0cf6b4a667b5e56b8cf6
  | 5, 1, 1 => 0x30ba1de553ccf5b4aa999a60794cf6b4a667954f404e66b4a6690de5501016b4a6682de55ed016002f199a36404cf5c2e7a7954f404cf6b4a667953f404cf6b4a667954f4042c6b4a66795d753cef6b4a667956d404cf6b4a667954f424cf6b4a667950133c2e6b4a667954f4a8cf6b4a668cdae53ccf6b4a6682d6753d016
  | 5, 1, 2 => 0xb4abf999e56b9836b4a66795ae3c8cf6b4aa27954f404cf6b4a6682de56b8cf6bb6667958353cfa6b4a8d999e575dae6b4a66795ae684cf6b4a668d98b4f4cf6002d2999e560c485bca667957153d016c2ed2a5de5404cf6b4a8b7954f404cf6002d2ada666b8cf500266795ae2480c5b4a8d999e56b9836b4a66929ae53ccf6
  | 5, 1, 3 => 0x266794cf1200c5b4a66795ae33c826bd2d2999e56b9836b4aae999e560d016c0ad299a1b6b8cf6b4a667957953d016b4abf999e575dae6b4a66981e56b8cf6b4a66795ae530cf6b4a66795904e9016002e5999e56b8c15b4a66795cc6854f6c2ee5999e56b8cf6b4aa9999e56b8cf6002d2a01e56b8b85002d2999e575c485
  | 5, 1, 4 => 0xb4a667954f404bc6002f2a75e5404cf5002d299a0b794485b4a66795ae3dccf6b4a667954f4d0cf6b4a667ade56b8cf6b4abf7e14f404cf6bd2d2999e575dae6b4aae999e575d016b4a668194f4c4cf6b4a667950133c886b4a8d99a0b795ae6b4a668d9e562ccf6b4a66795ae5e5486b4a807fd4f404b86b4a66839e56b8cf6
  | 5, 1, 5 => 0xb4a6693a16794cf6b4a667954f404d46b4a668314f404cf6bba667954f404cf6002d2999e56b8255b4a66795ae60d656b4a66795c053d016b4a66795ae478cf6c2ed2a1de553ccf6c0af4999e560d016b4abf99a0b795ae6b4a7b999e553d016b4a6682d4f4040a6b4a66795ae53cca6bb66682de553cfa6bc6d299a36404cf6
  | 5, 1, 6 => 0xb4ab69994f404cf6c0abb7794f404cf6b4a8d795ae650cf6beed2999e56b9836002feafd4f404cf5b9e667954f404cf6b4a9d999e560d016b4a66795ae614cf6c0a668c5de404cf6b4a66855e56b8cf6b96d2999e56b8c16b4a6679557404cf6b4a66795ae4e8c16b4a66795ae68ccf6bd2d299a0b795ae600302b4a6682dae5
  | 5, 1, 7 => 0xb4a667958b53d3a6002d29ea66795ae5b4a807954f404b86b4a66795ae3b8cf6b4a6693dae53ccf6b4a6682e01795ae6b4a668a60b795ae6beed2999e575dae6c2ef4a75e5404cf6002d2999e56e1ae5b4a66795d76b83c6b4ab4999e56b8cf6c0a668c14f404cf6b4a9d999e575d016b4a66795ae4e9146c12d299a0b795ae6
  | 5, 1, 8 => 0xb4a668b211794cf6c2f02afd4f404cf6b4a667957b404cf6b4a668e20b795016b4a6679556404266b4a66795ae3f4cf6c3ad2999e56b8cf6b4a66795d76194f6b4a667956c404cf6b96667954f404c16b4a66851ae53ccf6b4a6b999e56b8cf6bca667954f4e9016bcad2a75e5404cf6b4a667954f404b96b4a667957e53d016
  | 5, 1, 9 => 0xb4a807e1e553d016b4a668f1e553d016b4a66795ae33c676b4a9d7954d404cf6002d2999e56b8925b4a66795ae33c186bc6667958b53ccf6b7ad2999e56b8cf6b4a667cd4f404cf6b4a97a1e66794cf6beed299a0b795ae6c0a66859e553ccf6b4a667954f4e89c6b4a66795ae654cf6b4aae79594404cf6b4a66795ae33c966
  | 5, 1, 10 => 0xbd2d2999e5684cf6ba2d2999e56b8cf6b4a7f795ae33cc16bb6667954f3f8cf6b4a66829e553d016b4a66795b962d4f6002d2999e56b83d5bfad2afd4f404cf6b4a66795c64a8cf6b4a66795dd6b8cf6b4a9d795ae50ccf6b4a66795ae6513a6b4a6692de56b8cf6b4a66795ae4f53a6b4a66795da6b8cf6b4a667954f495016
  | 5, 1, 11 => 0xb4a668cdae404cf6b96d2999e56b9836bc666795ae4f4cf6002d2999e533c485b4a9d98de5404cf6bee667959f53ccf6b4a66795ae4e91c6b4a66795ae60d3a6b4a66795ae404266b4a85795ae53ccf6b4a667954f421016b4a8d999e56b8cf6b4a668e62c795016b4a667954f4a4cf6c0ad299a0b53d016002f9999e56b8cf5
  | 5, 1, 12 => 0xb4a66929ae404cf6b96d2999e575dae6b4a8d851e553ccf6b4a66795ae3fccf6b4aa9a1e66794cf6b4abf999e56b8cf6b4a667954f4e92a6002d2999e5559015b4a66795ae418cf6bb6667954f3e8cf6b4ac57e1e553d016b4a66795d76b93a6b4a6693dae67ccf6b4a66939e5778cf6b4a66795ae33c866b4a9d79594404cf6
  | 5, 1, 13 => 0xb4aae999e553d3a6bd266795a1520cf6b4a667e5e553d016b4a7a999e553d016bd2d2999e56b8cf6b4a66991e56b8cf6b4a667958153d016b4a8b7954f4e9016b4a667954f4046a6beed2999e575ccf6b4a66795cf53ccf6b4a66795b853d016b4a66795ae5a94f6b4a66795dc6b8cf6b4ac482de553d016b4aa8999e5404cf6
  | 5, 1, 14 => 0xb4a66981e56b93a6b4a66795ae33c1e6b4a6653d0133c736b4a66795e160d016c12d2999e56b8cf6002d2a95e56b8cf5b4abf99a0b6b8cf6b4a66795ca6b94f6b96d299a0b795ae6b4a87999e56b8cf6b4a957958353d016b4a6682dae6194f6b4a66795ae33c006b4a6682de56b93a6c2ed2a35e553d3a6b4a66795d753c9f6
  | 5, 1, 15 => 0xb4abd7954f404cf6b4a66795b86b9866b4a9b7957953d016b4a9b999e56b8cf6b4a668a5e553cef6b4a66795de6b9836b4a66805e56b8cf6b4a66795ae594cf6b4a668a5e56b8cf6b4a8d99a1453ccf6b4a667955c53d016b4a667954f33c566b4a66795ae5c4cf6b4a66795ae33c376be6d2999e56b8cf6c0ad299a526b8cf6
  | 5, 2, 0 => 0xb4a66795ae4e91e6b4a66795ae33c3c6be6667954f404cf6b4a9582de553d016b4a6690de56b94f6b4a668bdae53ccf6b4a66795de75dae6b4a668e1e5404cf6b4a667954f4043d6b4a66795ae404ca6bb6668614f404cf6b4a66795ae33c9b6b4abfa75e560d016b4a66795ae33c126bd266795ae520cf6bb6d2999e553d306
  | 5, 2, 1 => 0xb4a6682de5779ae6b4a6687de553d016bd266795835e1016b4a66795ae60d6f6bae667954f4a1016b4a80999e56b9836b4a66795d76b8fa6b4a668ee2f53d016002f499a33404cf5b4a668814f404cf6bba667954f4e9016b4a66795ae60cfa6b4a66845e56b8cf6beed2999e56b8cf6b49e553d0133c5e6b4a667c14f404cf6
  | 5, 2, 2 => 0xb4a66795ae33c016b4a6693dae404cf6b4a66859e56b8cf6b4a667958660d016b4ab89994f404cf6b4a667954f48ccf6b72667954f404cf6c0a667854f404cf6002d2a55e56b8cf5b4ab69994f4e9016b4a66795ca6b99f6b4a80999e553d2a6baa66795ae53ccf6b4a80999e575dae6b4a66795a4404cf6c0a667814f404cf6
  | 5, 2, 3 => 0xb4a66889e553d016002d299a5f795ae5b4a89999e553ccf6b4aa57954f404cf6b4abfa361b53ccf6b4a7f999e56b8cf6c0a66779ae53ccf6b4a66795d7619016b4a66861ae53ccf6b4a6682de56b8fa6b4a66851ae404cf6bd2667959f404cf6b4a667958353d316002d2999e5718cf5b4a66809e56b8cf6b4a66795ae514cf6
  | 5, 2, 4 => 0xb4ad1999e56b8cf6b4a66795ae4e8676b4a66795d76f9ae6bd2d299a33404cf6b4a66795ae33ca56b96d2999e55ed016b4a91a1e667954f6b4abfa35e56b8cf6b4a667957b4e9016b4a668bdae50ccf6b4a66919e5404cf6b4a667959760d4f6b4a8099a0b795ae6b4a66885e553d016b4a668294f404cf6b4ac47954f404cf6
  | 5, 2, 5 => 0xb4a66795ae3e4cf6b4a66795ae33c166b4a6690de54f5016b49e553d0133c776b926679574404cf6b4a85999e553d3a6b4a6682de553d316b96d2999e56b8cf6b4a667954f4e8ef6b4a8586d4f404cf6c1266805e553d016c2ed2999e553d386b4a9d999e55c5016b4a6686d4f3e4cf6b4a6697e52795ae6b4a66795ae4e8cf6
  | 5, 2, 6 => 0xb4a9c7954f404cf6b4a66795a953ccf6b4abb999e56b8cf6b4a6679556404386b4a66795ae378cf6002d2999e54e8485bd2668cd48404cf6b4a667954f4e8146b4a667954f404536b4a6682d4f404c96b4a8d999e56b93a6bee667959f404cf6b4a6682de565d4f6b4a85795ae404cf6b4aa5795ae618cf6b4ac599a0b795ae6
  | 5, 2, 7 => 0xb4a66795ae380cf6b4a66795ae640cf6b4a66795e053d3a6b4a66795cf404cf6b4a66795ae33c916c0ad299a2953d016b4a957954f404cf6b4abf999e56b93a6b4a66795ae5a9016b4a668198353d016b4a9a999e5404cf6002f1999e560d015b4a6690e36795ae6b4a667ede553d016b4a6679574404c16bb6667954f4e8fa6
  | 5, 2, 8 => 0xb4a6697de553d016b4a7f7957b404cf6b4a66795ae44ccf6b4a6682dae619016b49e553d0133c646b4a8d83de553ccf6b4a83999e56b8cf6c2e617954f404cf6b4a667954f4046c6b4a6689a1853d016b4a667958b60d3d6bd2d2999e56b93a6b4a6686d4f3f8cf6b967f7954f404c16002d2999e56b8685999e553d0133c7b6
  | 5, 2, 9 => 0xc16667954f404cf6b4abf7e9d953d016b92667954f404c16b4a6682e0653d016b4a66795ae33c296002d2999ae0e0265002d29994f420385002d2afe2c404cf5bc2667954f404cf6b4a667954f4b9016b4a667954f33c2b6b4a66795ae3f8cf6b4a667954f464cf6c42d2999e56b8cf6b4a66795ca6b9016b4a66795de6b8cf6
  | 5, 2, 10 => 0xbc6d2999e560d016b4a668bdae404cf6bd29b7954f404cf6b4a78999e56b8cf6b5ad2999e56b8cf6b4a77999e56b8cf6b4ab79994f404cf6b4a667954f404286b4a667957253d016b4abc7954f404cf6002d2999e575cac5b4a66795ae3e8cf6b4a668a5e56b93a6002d2999e56b9305002d2ab1e56b8cf5b4a66825e553d016
  | 5, 2, 11 => 0xbaa6686d4f404cf6002d299a066b8cf5b4a857954f4e8cf6beed2999e56b93a6c2ed2999e56b9836bae667958353d016b4a667954f4e8f36b4ab99994f404cf6c0ad299a0253d016b4a66795ae33c076b4a667954f4dd016bd26679578404cf6b4a66795ae5bccf6b4abf78d4f404cf6b4a6690de56b9016b4a80999e56b8cf6
  | 5, 2, 12 => 0xb4a9d8bd4f404cf6b4a958d93d404cf6002d2999e56d1ae5baa66795ae404cf6bca66795ae53ccf6b4a66795ae504cf6b4a667954f4c4cf6b4a66795835d1016b4a667958653d3a6b8a667954f404cf6b4ac3999e553d016c2ed2999e575dae6b9666805e553d016ba6667954f404cf6b4a668d9ae618cf6b4a668814f4e9016
  | 5, 2, 13 => 0xbae6682de553d016b4a6682de56354f6b4a66861ae404cf6b4a72999e56b8cf6b4a66795be6b8cf6002d2999fa795ae5b4a667954f4e8fc6b4a667959753ccf6c2e607958353d016b4a66795ae60c4f6b4a667954f404686b4a667955e404cf6b4a66795ae33c896b4ac5999e56b8cf6b4a667954f404dc6b4a668d947404cf6
  | 5, 2, 14 => 0xb92667958353d016b4a93999e56b8cf6b4a66795c633cb86c2eeda35e553ccf6002d2999e56b9215b4a6682de55d1016b4a66795c160d4f6b4a6686d4f484ef6b4a958d9e5404cf6b4a667956853d016002d299a48794cf5b4a9d795835bd016bb68b7954f404cf6c0a66779ae404cf6c2ed299a0b795ae6b4a66795ae33c506
  | 5, 2, 15 => 0xbb6d2999e575d4f6b967f999e553d016b96d2999e56b93a6002d2999e56b9285b4a66795ae33c7f6b4a66795ae6a0cf6002eb999e56b8cf5b4a6682dae53cb06c2e6082de553d016b4a66795ae33c816b4a66861a3404cf6b4a66795654e8cf6b4a66849e553ccf6b4a66795ae484ef6b4a667954f4c1016b4aac7954f404cf6
  | 5, 3, 0 => 0xb926682de553d016999e553d0133c946c0a66859de53ccf6b4ac0999e553d016b4a9599a36404cf6b4a66851ae3d4cf6002d299a52618cf5b4a66795a15e54f6b4a668194f404cf6b5ed2999e56b8cf6b4a6686de56b9836b4a807954f499016b4a8f999e553ccf6b4a9d8bd43404cf6bca66795ae50ccf6b4a66795a7404cf6
  | 5, 3, 1 => 0xb9a667954f404cf6002d2999e56b918500302aed4f404cf5c2e637954f404cf6002d2afe1153ccf5b4a66795975c54f6c2eed999e553d3a6c2eb57954f404cf6b4a667fd74404cf6b4a66809e5779ae6b4a7e999e553d0160030299a31404cf5b4a8b795ae53ccf6b4a667954f4e89f60030b981e56b8cf5b4a6686de575dae6
  | 5, 3, 2 => 0xbaa857954f404cf6002e4999e56b8cf5baed2999e56b8cf6b86d2999e56b8cf6c2e977954f404cf6b52d2999e56b8cf6b4aae999e56b983600266795d76b80c5b4a6686e0b795ae6b4a66795ae5e54f6b4a667958b60ccf6b4a66795ae33c9e6b4a667e9e553d01600266795ae60c0c5b4a957954f4e9016baa667954f4e8cf6
  | 5, 3, 3 => 0xb8ed299a0b53d016b4a667954f4e0ca6b4a66795c65d0cf6b92667fd4f404cf6b4a66795ae33ca96bc6957954f404cf6999e553d0133c7e6b4a667f94f404cf6b4a667954f485016b4aae999e575dae6c1e667954f404cf6002d2999e553d385b4a66795de6b93a6002d2999e56b9615bd2d299a43795016b4a667957753d016
  | 5, 3, 4 => 0xb4a66795ae490cf6b4a66795ae3a0cf6c0ad2aed4f404cf6b4aae99a0b795ae6b4a667954f4a1016b4a66795ae4e8fa6c0ad299a31404cf60030bad94f404cf5c2ed2999e56b8cf6b4a66795c06b94f6c2ed2981e56b8cf6b4a667957d404cf6bae667954f404cf6b4a667958d53ccf60026682de56b80c5b4a937954f499016
  | 5, 3, 5 => 0xb4a66795d76b80c6b967f7954f404cf6b4ab6999ae53ccf6c2e607954f404cf6b4a66795ae33c4f6bbed2999e56b8cf6b4a667fd4f404c16b4a9d999e56b9836b96d2a0266795ae6bc6668d94f404cf6002d2999e560d1c5b4a66795ae3b4cf6b4a66795ae60c0c6b4a80999e56b93a6b4a6682de5649016b4a6679574404cf6
  | 5, 3, 6 => 0xb4a668cde56b8cf6b4a667954f4e9316b4a66795a253ccf6b4a66795011b4686bca66795ae404cf6b4a667954f461016b4aae999e5650cf6b4a66795ae62ccf6c0aed99a0b53d016b4a66795ce68d016002d299a4e794cf5b4a9d999e575dae6b92d2999e56b8cf6b4abf7658353d016b4a66875e553d016b4a66929ae650cf6
  | 5, 3, 7 => 0xb4a66929e56b8cf6b4a667959753d3a6b4a667954f404756c2ed2a75e560d016b4a66795ae33cb76b4a66795904e8cf6b4a66795c153ccf6bae667959a404cf6b9666795ae53cc16b96d2999e553d316b4a66795ae33c7a6b4a66795ae33cb46b9678999e553d016b4a9d7956f404cf6b4a6685de553ccf6b4a80795ae53cb86
  | 5, 3, 8 => 0xb4a8e999e553d016b4a66795ae33c496b4abf82dd953d016b4a667954f4e8bd6b4aae999e575ccf6b4abf8a94f404cf6b4a66795ae33cc86b4a66795ae33c1a6c2ed2ad94f404cf6b4a9d99a0b795ae6b4a667959a4a1016b4aae795ae650cf6b92667954f404cf6b4a6682de56b80c6b4a66795ae5eccf6b4a66795ae33c9c6
  | 5, 3, 9 => 0xb4a66795ae60cef6c0ad299a0b6b94f6b6a667954f404cf6b4a6682dae404b06002d2999e56b9835b4a668cd7953d016b4a6686de56b8cf6b4a66795ae33ca46b4a6686d8353cef6b4a93999e56b93a6b4aa7999e553ccf6b4a6e7954f404cf6b4a6682d4f404c06b4a66795ae40ccf6bca9d7954f404cf6b4a8579590404cf6
  | 5, 3, 10 => 0xb4a667954f410cf6b4a66949e56b9836b4a668dde553d016b4a667950133c6e6b4a66795d76b8ef6b4a9d795ae650cf6b4a667fd8353d016bb666861e553ccf6b4a66795ae4a8cf6b4a66795ae33cab60030b9e9e553d015b4a66892167954f6002d2afdd96b8cf5b4a667954f404bb6002d2999e575dae5b4a66795cd404cf6
  | 5, 3, 11 => 0xb4aae999e56b8cf6b4a66795ae33c636002d299a0b795ae5b4a6686e0b53cef6b4a667954f404d26b4a6a999e56b8cf6b4a66949e575dae6b4a668c1e56b8cf6b4a66795b86b94f6b96d299a0653d016b4a8b795ae404cf6b4a7f7954f4c4cf6b4a75999e56b8cf6b4abb795de6b8cf600266795ae33c0c5b4a668194f4e9016
  | 5, 3, 12 => 0xb4a8b795a3404cf6c2ed2afde56b8cf6b4a6682dff53d016b4a66795ae5e5016b4a66795cf33cc16b4a667950133c996b4a66795ae33c786b4a6682de56b8ef6b4a66795ae33c9a6b4a66795ae33c416bca9d79543404cf6b4a6679592404cf6c2ed2a35e56b8cf6b4a7a999e56b94f6b4ab6a5e66404cf6bae8d7954f404cf6
  | 5, 3, 13 => 0xb4a66795ae53c3d6b9266795ae33cb86b4a667f1e553d016b4a667b1e553d016002d26b8cf0e01d5c2ed299a0a53d016b4a66795ae33c056b4aa3999e56b9836c2ed29e9e553d016b4a66851e56b8cf6b4a6693de56b8cf6bb6d299a297954f6c0af4999e56b8cf6b4a6694a0b795ae6b6ed2999e553d3a6b4abf999fa53d016
  | 5, 3, 14 => 0xb4a66795d753d016b4a667954f420cf6b4a66795ae60d486b4ab6a1e6653ccf6bae667954f4e9016baa6679590404cf6be666795ae53ccf6002d2999ff6b8cf5b4a9d999e56b8cf6b4a66795ae33c396b4a66795c06b9016b4a6682de56b9886b4a66795ae33c0c6b4a668a61b795ae6b4a667958353d016b4a667958b5a94f6
  | 5, 3, 15 => 0xc2e877954f404cf6b4a667954f33c856b4a66795ae304b86b4a8586de553ccf6b4a69999e56b8cf6b4a667955653d016b4a66795744e9016b4a66795ba53d016b4a66795d76b9486b4a7f8194f404cf6b4a667954f47d016b4abf7654f404cf6b4a66795ae1e4686b4a66795ae4f0cf6b4a66795ae33c266c2ed2999e56b93a6
  | 5, 4, 0 => 0xb4a667959653ccf6b4a66795ae508cf6b4a66795ae619836b4a667954f33c846b4a6682de553d016b4a667dde56b8cf6c2e607954f4e9016bbed2999e56b93a6b4a667954f404d66c0afb999e56b8cf6bd2667954d404cf6b4a66795ae5a93d6b4a66795ae1203d6b4a667958353c546b4a668f9e553d016b4ab6999ae404cf6
  | 5, 4, 1 => 0xb4a979ea66795016b4a66901e553d016bca668bd4f404cf6b4aa5795ae53ccf6b4a667958351d016b4a95795834f5016b4a66795d76b9866b4a667959a60d016b9666795ae404c16bd266795ae67ccf6b4a6682de56b9486b4a80795ae404b86bda667957853d016b4a667957053d016002d2aa666794cf5b4a667954f481016
  | 5, 4, 2 => 0xb4a66795ae3bccf6b4a6682de56b9866bb6d2999e553d3a6b4a668354f404cf6b4abf76d4f404cf6b4a667954f4d5016b4a66795ae33c726b4a6682de553c546002d2999e56b8cf5002d2999e56b8675b4a8599a1b53ccf6b4a6686d4f3bccf6b92667954f4e9016b4a667954f4046b6c0a6678d4f404cf6bfa667e9e553d016
  | 5, 4, 3 => 0xb4a66795d76b8386b4abfab9e56b8cf6c0ad299a0b6b9016b4a66795ae33c066b4a6686de56b93a6b4a66949e56b8cf6b4a8d989e553ccf6b4a66795ae60c386b4a66995e56b8cf6b4a667fd4f404cf6b4a6682de5669016b4a668d9834f5016b4a67999e56b8cf6b4a66795ae33cca6b4a66795ae33c3b6b4a85999e56b8cf6
  | 5, 4, 4 => 0xb4a66795d76b81d6bb666795ae3e8cf6b4a6682d4f479016b4a66795ae60cb86b4a879ea667954f6b4a6690de56b9836b4a66795cd4e9016b4a8d7954f498cf6b4a6686de053ccf6bee66795ae67ccf6b4abf99a1b6b8cf6b4a66795ae33c146b4a66795ae60c1d6b4a6687a0b7954f6b4a66795ae33c4e6bd2668cd4f404cf6
  | 5, 4, 5 => 0x266795ae4e80c5b4a66795b86b9016b4a95999e560d016b4a66795b26b8cf6b4a95795ae53ccf6b4a66795d76b8b86002fbb4a66795d75b4a80999e55d1016b4a66795e06b8cf6999e553d0133c656b4a667954f4e8c66b4a66795ae620cf6b4a947954f404cf6b4a668bde56b8cf6b4a66795ae3a8cf6bd2d2999e55e5016
  | 5, 4, 6 => 0xbb666795a33e8cf6bd2667954c404cf6b4a66795d7618cf6b4a66795d76b89f6b4a6679549404cf6b4aae999e56b93a6b4a66795c265d4f6baa6686de553ccf6b4a66795c653ccf6b4a7a999e56b9016b4a667958356d016b4a6682de56b8386b4a66795e16b8cf6b4a668da0b4f5016b4a66795ae60c9f6b4a66795cf6b8cf6
  | 5, 4, 7 => 0xb4ac9999e56b8cf6b4a668a61b53cef6b4a6679583404be6bd26679579521016b4a66911e56b8cf6002d2999e56b9715beed2aba66794cf6b4a6682de56b8b86b4abfa75e56b8cf6b4a6690e0b795ae6b4a66795ae33c4b6b4aa3999e56b8cf6b4a6697de56b94f6002d2afe6682dae5b4a6653d0133c1b6b4a6682de56b81d6
  | 5, 4, 8 => 0xb4a66795ae4043d6b4a66795d7404a66b4a667956953d016b4a66795834046d6999e553d0133c626c0a66795de6b8cf6b4aa6999e56b8cf6b4a66861e56b8cf6b4a6682de56b89f6b4a66795ae520cf6b9280999e553d016b4a66841e553ccf6b4a6679583404a66002d299a29795ae5c0ad299a366b8cf6b4a667954f404cf6
  | 5, 4, 9 => 0xb4a6683de56b8cf6b4a6680de553d016b4a667954f33c546bae8d7954f3d4cf6b4a9d999e56b93a6b4a8b8614f404cf6b4a6686d8653ccf6b4a667954f404c56b4a66795ae4e80c6b4a66795ae3cccf6be666795ae404cf6b4a6682df8795ae6bb686999e553ccf6002d2999e56b83c5b4ac19994f404cf6b4a6653d0133c8e6
  | 5, 4, 10 => 0xb4a667954f404a76b4a66795ae5a8cf6b4a6682de54046d6b4a667959a404cf6bc6667958353d016b4a667954f404276b4a667954f468cf6b4a80985e553d016b4a667fdae33cb86b4a66795ae618cf6b4a9b7958353d016b4abf7654f4e9016b4a8d7954f4a0f56b4a6682dda53d016b4a66795ae33c246b4a96999e56b8cf6
  | 5, 4, 11 => 0xb4a9579583404cf6b4a6682dae618cf6b4a667954f404cb6b4abf99a0b53d016b4a6687e117954f6002d299a02795ae5b4a66879e553ccf6b4a66795ae53c686b4a6679583404c76b4a6679581404cf6bb68b999e553ccf6b4a66795ae3f0cf6b4a66915e553ccf6c2ed2a01e56b8cf6b4a667954f4cd0160030299a1653ccf5
  | 5, 4, 12 => 0xb4a66795ae33c386bc66682de553d016b4a668294f404ca6b4a668d93d404cf6b4a668a5e553d016b4a6690d6753d016b4a667950133c706c2e787954f404cf6b4a667957153d016b4abf8b14f404cf6b4a8c7954f404cf6b4a9b82de553d016002d299a0a53d015b4a66795ca6b8cf6b4aa5795ae404cf6b4a6686de5640cf6
  | 5, 4, 13 => 0xb4a66795ae4e8ef6002d2a361453ccf5b4a7f7958353d016b4a66795ae33c116b4a66795ae33c1d6b4a668e98353d016b4a66795d753cac6002d2999e56b93a5b4a66795ae53d306b4aac795ae53ccf6b4a6684d4f404cf6b4a667957b404b86b4a6686d4f4e8ef6bd6667958353d016b4a66795ae43ccf6b4a667954f404b36
  | 5, 4, 14 => 0xbfabf7654f404cf6b4a66795ae33c9f6b4a6679583501016b4a66819ae53ccf6b4a66949e56b93a6002f1999e56b8cf5b4a667954f33c2a6b4a667fd4f4e9016bfa667958353d016c0ad299a1653ccf6b92807954f404cf6b4a66795ae33cb86b4a668954f404cf6b4a6690de56b8cf6002d2a6de56b8cf5b4a667954f404c46
  | 5, 4, 15 => 0xbfa6682de553d016b4a66795c6404cf6b4a667e9e56b94f6b4a66809e553d016b4a66795ae33cb56b4a667953e404cf6b4a668861453d016b4a95795ae404cf6b4a667e1e56b8cf6b4a7f82de553d016b96667954f404ca6002f8999e56b8cf5beed299a52794cf6c2eed999e56b8cf6b4a8d7954f4e9266b4abf99a526b8cf6
  | 5, 5, 0 => 0xbb6667954f4bccf6b4a667950133c6d6b4a66795d76b8796b4a66795ae33caa6b4a66921e553ccf6b4a6697de56b9016b4abb7958353d016b4aac795ae67ccf6b4a6679599404cf6b4a668a54f479016b4a668d94c404cf6b4a66795ae60c796002d2999e56b9135b4a667954f45d016b4a668c5e560d016b4a667957a53d016
  | 5, 5, 1 => 0xb4a66795ae60d676b4a66795ae5213a6b4a667954f33ca26bae66795ae53ccf6b4a668fa31795016b4a66795d76b8b06002fe999e56b8cf5b4a667954f4e9016bd29b999e5404cf6bc6d2999e56b8cf6b4a66795ae60cb06002d29fde56b8cf5b4a66795ae53d216b4a9d8bde5404cf6b56d2999e56b8cf6b4aa1999e553d016
  | 5, 5, 2 => 0x2d2a15e553d3a5bc6667954f404cf6b4a9b795ae520cf6b4a8d7958353cf56b4a66795ae5d0cf6002d2795ae2481d5b4abb82de553d016b4a667954f4e90d6b4a668b1fa795016b4abfa360b53d016b4a66795ae53d286b4a6682de56b8796bb6668614f3e8cf6be2d2999e56b8cf6b4a9b7954f404cf6b4a668c60b795016
  | 5, 5, 3 => 0xb4a66795b953d016be2667954f404cf6c0a668c54f404cf6b4a667b9e56b8cf6b4a667958053d016c2e60795ae53ccf6b4a857954f4e8ef6b4a6682de56b8b06c2f02999e56b8cf6b4a667954f4e8546b4a9d99a43795016b4a80999ff53d016b4a9d99a2f404cf6c36d2999e553d3a6b4a669498653ccf6b4a66795ae4eccf6
  | 5, 5, 4 => 0xb4a8d82de553cf56b4a7c999e553d016b4a6653d0133c746b4a66795ae65ccf6002d2794cf1201d5b4a66795ae404686bce667954f404cf6002d2999ae248385002d2aede56b8cf5b4a667959a4e9016b4a667954f404216b4a6653d0133c5b6b4a66795ae53d186b49e553d0133c7d6b4a66795ae4c4cf6b4a66795ae6193a6
  | 5, 5, 5 => 0xb4a6679583404ac6b4a66795b06b8cf6b4a7f7954f404cf6b4a668e94f404cf6b4a86999e56b8cf6b4a66795ae33c0d6b4a6679564404cf6b4a6679583529016b4a66795ae33c036b4a66795ae33cbd6c0ad299a4353d016bd6667954f404cf6b9266795ae53ccf6002d2999e56b8505b4a66795ae33cae6bfad2999e56b8cf6
  | 5, 5, 6 => 0x2d299956404385b4a957956a53d016b4a66795d7404ac6b4abf99a2953d016b4a6679583404a36b4a66795ae4e8386b4a66795ae4c1016b4aac795ae404cf6c2ee5a01e553d016b4a66795ae460eb6b4a668d93d4e9016bfa667954f404cf6002d2999e55953a5002d2998cf120385c0e6682de553d016be266795ae618cf6
  | 5, 5, 7 => 0xb4a66795ae33c096b4a66795ae4e8b86b4a668954f4e9016b4a8b999e56b8cf6b4a66795ae33c1c6b4a66795ae610cf6b4a667954f404a16bb6d2999e575dae6bdad2999e56b9836b4a6679544404cf6b4a66795ae4e81d6b4a66795ae39ccf6b4a66795ae33c2d6bb6d2999e56b9836b4a66795c06b9946c42d299a0b53d016
  | 5, 5, 8 => 0xb4a66795ae33c796b4a668c5e5404cf6b4a668d9dc404cf6b4a66939e553ccf6b4a66795ae4e89f6b4a66795ae33cbf6b4a8d999e553d286b4a7799a0b53d016b4a667954f33c156b49e553d0133c366b4a66795d753cec6bae8d999e553ccf6b4a66795a34c1016b4a66819ae404cf6bc6668d93d404cf6b4a667958353d1c6
  | 5, 5, 9 => 0xb4a6682de553d1c6b4a66795ae33cb06b4ab6999e56b8cf6b4a667954f3eccf6b4a667954f404506002d2999e562d835baa667954f4e8ef6b4a66795a160d4f6b4a667e9e56b9016bc6668d9e5404cf6c2e97999e5404cf6b4abb7954f404cf6c2e97981e5404cf6002ea999e553d3a5bb6d299a0b795ae6c1ad2999e56b8cf6
  | 5, 5, 10 => 0xb4a807954f4a8b86bb6667954f4e92f6b4a667959d53ccf6b4a667953a4046d6c2ed2ab9e56b8cf6b4a667954f404306b4a66795ae59ccf6b4a66795df6b8cf6b4a66845fa7954f6b4a66795ae485016b4a6653d0133c8d6b4a66921e5404cf6b4abf7714f404cf6b6ed2999e56b8cf6b4a9d7959750ccf6b4a66795d7725ae6
  | 5, 5, 11 => 0xb4a66795ae4a1016c2e87981e553ccf6c0ad2999e575dae6b4a66795aa404cf6b4a6682de56854f6bae66795ae404cf6b4a6682dae33cb06b4a6679583404086b4a667954f150506b4a66795ae60d4f6b4a66795ae33c8c6b4a8d7954f3d4cf6c0ad2999e56b9836b4a667954f33c836b4a6679583585016bb6667959f53ccf6
  | 5, 5, 12 => 0xb4a80999e56b8b86002e59fde553d015bc6667954f4e9016002d2999e56b84f5b4a6694986404cf6b4a66795ae33c7c6c0e667954f404cf6b4ac79994f404cf6c2ef4999e560d016b4a9b7954f4e9016baad2999e553d3a6b4abf765ae53ccf6b4ab699a606b8cf6c2ed2999e56b8ca6b4a66795d76b94f6c2e87999e553ccf6
  | 5, 5, 13 => 0xb4a667954f404136b4a66795ae60ceb6b4abf8454f404cf6b4a66795cb60d4f6002d2a5636404cf5b4a66795ae4bccf6b4a6682de56b94f6c2e607954f404ca6c2ed2a75e56b8cf6c0ad299a0b795ae6b4a66795ae60c486b4a6679583451016b4a6c999e56b8cf6b4a667954f404ce6b4a66931e553ccf6c2e60795ae404cf6
  | 5, 5, 14 => 0xb4a66795ae5e4cf6b4a667958953ccf6b4a817954f404cf6b4a667954f4c4b86bfabf7954f404cf6b4a66795db53d3a6b4a66795d76b8eb6b4a66795ae33c0a6c3ed2999e56b8cf6002d2999e56413a5b4a668b1e560d016b4a8d7959a3d4cf6b4a66795d76b8486b4a66795d7451016b4a667954f439016b4a66795ae461016
  | 5, 5, 15 => 0xb4a66795ae67d836002d2aba66795d75b4a668bd9753ccf6b4a66861ae3e8cf6b4a667954f4e8ac6bae668514f404cf6b4a6682de56b8256b4a66795ae694cf6b4a66795ae60d436b4a667954f404d16b4abf8b1d9404cf6b9266795ae404cf6b4a66795904e8ef6b4a667954f404cc6b4a6f999e553d3a6bca9d999e5404cf6
  | 5, 6, 0 => 0xb4a6682de56b8eb6bdad2999e56b8cf6b4a7f7954f4e9016b4a66795d76b99f6b4a6679576404cf6b4a667a5e56b8cf6b4a6682de56b8486b4a66795c253d016b4a66795d76b9436bb6d2999e56b8cf6b4a668514f4a1016bb68b7954f3e8cf6b4a667954f4e1016b4a667954f46ccf6b4a6679562404cf6b92667954f404ca6
  | 5, 6, 1 => 0xb4a66795ae33c206b4a66795ae33c596b4a667959b404cf6b4a667fdae53ccf6bfa667954f4e9016b4a66795c06b8cf6b4a66795ae60c926b4a668b20b795016b4a667954f470cf6b4a66795834f5016b4a66795d76d5ae6b96d29fde553d016b4a66795ae33c106b4a6679552404cf6b4a66795ae354cf6c02667954f404cf6
  | 5, 6, 2 => 0xb4a66795ae33cc66b4a6679583471016b4a6682de56b99f6b4abb809e553d016b4a6688e0b7954f6c0aed999e553d3a6b4a97999e560d016b4a6682de56b9436bb6d2999e568ccf6b4a66795d76b8926b4a668c602795016bfabf9994f404cf6b4a66795d74f5016b4a857954f485016be666795ae650cf6b4a6679583470a66
  | 5, 6, 3 => 0xb4a668d9e575dae6b4a6682de56b8926b4a66795c453d016b4a66939e5404cf6b4a667954f33c576b4a667954f420266b4a8d999e575d4f6b4a66795a153ccf6b96667957b404c16b4a668cd8353d016b4a66795654e89f6b4a668d9e56b9836b4a66795c96b8cf6b4a88999e553ccf6b4a66795ae33c356b4a7a99a60795ae6
  | 5, 6, 4 => 0xb4a66795ae33c046002d2ab9e5650cf5b4a66989e56b8cf6b4a9799a0b795016b4abb7954f4e9016b4a8a999e553ccf6b9666795ae33cc16b4a667958e404cf6b4a66795ae4e8796b4a667e9e5765ae6b4a80795ae33cb86b4a668c5e54e9016b4a66795ae33c0b6b4aa9999e553ccf6b4a667959853ccf6b4a668194f404b86
  | 5, 6, 5 => 0xb4a668da0b795ae6b4a6679583531016b4a66795ae33c936b4a87999e560d4f6b4a66795ae498cf6c0ad2999e56b8cf6b4a66795ae4e8b06b4a667954e404cf6c2e657954f404cf6b4a66795e36b8cf6b4a66921e5764cf6b4a668614f4c1016b4a66795c3404cf6c0ab59994f404cf6c2ed2999e5605016b4a66795ae33c956
  | 5, 6, 6 => 0xb4a667954f404696b4a6682d4f4041a6b4a669023353d016b4a66795ae60d016b4a957958b53ccf6b4ab69ea6653d016b4a66795d76b8a66b4a668ede553d016b4a6679573404cf6b4a668c9e5404cf6b4a667954f404516b4a66795ae60ca66b4a668ce0b53d016b4a9e999e553d016b4a667958f404cf6b4a66795ae53ccf6
  | 5, 6, 7 => 0xb4a66795cf5eccf6b4aca999e5404cf6b4a8799a0b7954f6b4a66795ae33c316b4a66795ae33c486b4a667954f404236002d299a336b8cf5b4abf765ae404cf6b4a667957f53d016b4a66795d76b9016c0ad299a0b6b8cf6002d2999e56b8265002d2999e553d085b4a8d7954f4e8f56b4a66795ae33c256b4a66795c4669016
  | 5, 6, 8 => 0xb4abf845d953ccf6b4a66795ae51ccf6b4a95795ae4f4cf6b4a667954f404b26b4a66795ae668cf6baa667954f485016beed2999e575d4f6b4a668b1e5404cf6b4a66795a360d016b4a6682de56b8a66002d299a4a6b8cf5b4a66795ae60d786b4a66845e560d4f6b4a66795ae3accf6b4a8d7959453ccf6b4a66795cb53ccf6
  | 5, 6, 9 => 0xb4a66795b56b8cf6b4a66859e560d4f6b4abf99a0b6b94f6b4a66795ae67ccf6b4a66795ae4e92f6b4a6688de553ccf6b4a68999e56b8cf6b4a7a999e56b8cf6b4a66795ae50ccf6bd2668cde5404cf6b4a6682de56b9016b4aa5999e56b8cf6b4a66795ae33c476b4a667954f404a06b4a668a5e553cf26b4a66795b86b8cf6
  | 5, 6, 10 => 0xb4a66795ae33c926b4a6686dae3bccf6b4a66899e553d016b4a66795ae4a0f56b4a66795d76b8606b4a6682de568d016b4a668a5e56b94f6b4a66795ae3a4cf6b4a707954f404cf6c3ad2999e560d016b4a668518353d016b4aae99a52794cf6b4a668460b7954f6b4a66795ae5c54f6bae66795ae3d4cf6b4a66795ae60c606
  | 5, 6, 11 => 0xb4a667fdae404cf6b4a667954f4e8ec6b4a66935e5404cf6c2ed2afe0b53d016b4a6697de575dae6b4a6693a31794cf6b4a66795ae52ccf6b4a66795ae33c3d6b7ad2999e560d016b4a97999e5404cf6bb6d2999e56b93a6b96667954f4bd016002d2999e56b8ca5002ed99a1853ccf5c2e967954f404cf6b4a668d9ae4f4cf6
  | 5, 6, 12 => 0xb4a66795ae670cf6b4a668cdae520cf6b4a95999e56b8cf6c0a668554f404cf6b4a668520b53d016002d2999e5248485b4a668cd4f404cf6b4a668d9e56b8cf6bca667959753ccf6b4a9d7958350d016b4a6682de56b8606b4a667954f4e91c6b4a6685a0b7954f6b4abb8c5e5404cf6b4a667954f404266c0af499a0b53d016
  | 5, 6, 13 => 0xb4a66795ae33c986b4a66819ae33cc16b4a66795ae5c5436c0a6682e0153d016b4a667954f3d8cf6b4a66795ae3e0cf6bd2668c1e5404cf6bc666795834f5016002d2999e51203d5bfe667954f404cf6b4a6697e0b795ae6b4a66795ae56ccf6b4a857958353d016b4a66795ae38ccf6b4a669294f404cf6b4a6679556404cf6
  | 5, 6, 14 => 0x2d2999e575d865b4a66795ae544cf6b4a667954f4e8f26b4a66795ae550cf6b4a66795dc60d016b4a66795ae33cbe6002d299a146b8cf5b4a66809e56b94f6b4a667954f404716b4aa9999e5404cf6b4a66821e553d016b4a807956f53d016b4a66795a153d3a6002d299a4f6b8cf5b4a8b795ae3e8cf6b4a6679590485016
  | 5, 6, 15 => 0xb4a66795ae33c766b4a668b5e5404cf6b4a6682de56b9406b4a66795ae33ca66bd2d2999e560d016c22d2999e56b8cf6b4a8d999e5668cf6b4a667954f440cf6b4a9b795a153ccf6b4a66795a653ccf6b4a66795e26b8cf6b4a667c94f404cf6bb6d299a1853ccf6b4a87999e553ccf6b4a9d82de550d016b4a66795c66b8cf6
  | 5, 7, 0 => 0xb4a66795cc53d016b4a667954f3c4cf6b4a668694f404cf6b4a667954f404ca6b4a66795ae53d3a6b4a66795ae33cc96b4a66811e553d016b4a667954f4e8f76b4a66795ae4e9266c0ad2999e56b93a6b4a66795ae404cf6b4a66795c34e9016bd2d2999e575d016b4a9f999e5404cf6b4a8582de553d016b4a66795ae33c6d6
  | 5, 7, 1 => 0xb4a667954f420386bd26679583521016b4a66795d975dae6b4a66795ae5e0cf6b4a8586d4f3bccf6b4a66845e553ccf6b4a8d99a297954f6b4a9b795ae53ccf6b4a66795ae434cf6b4abf8b1e5404cf6b4a667954f404e26b4a6679583595016b4a668f60b795016b4a66795d96b9836002d2a161b53ccf5c0ad2afe666b8cf6
  | 5, 7, 2 => 0xb4a669222c794cf6b4a66795ae33cc76beed2999e560d016b4a98999e5404cf6b4a85795ae3bccf6b4a668bd8353d016b4a66795ae33c546bc666795ae53ccf6c36d2999e56b8cf6b4a667c5e56b8cf6b49e553d0133c906002fb999e567ccf5b4a6686dae618cf6b4a66795a3404cf6b4a66795ae0e0266002d2a15e56b8cf5
  | 5, 7, 3 => 0x2d2999e5605015b4a6682de5595016b4a66859e553ccf6b4a8b7954f4c1016b4a667950133c876b4a6682de5765ae6b4a667954f455016beed2999e575d016002d2999e573ccf5b4a668a9e56b8cf6002d2999e56b96a5b4a66795ae4e8eb6be266795ae53ccf6002d2795ae60c1d5b4a66795ae5b8cf6b4a66795ae4e8486
  | 5, 7, 4 => 0xb4a66795ae50d3a6002d2a55e560d015002d299a0b6b9865b4a6679581404ca6baa667958353d016b4a66795ae33c0f6bd26682de5521016b4abf99a2c404cf6b4a66819e56b8cf6b4a668e5e553d016b4a668514f404cf6b4a66795ae680cf6002d2795d76b81d5b4a6693d4f404cf6b4a668b1e54e9016b4a66795ae33c606
  | 5, 7, 5 => 0x999e553d0133c3a6c0a668054f404cf6b4a668618353d016b4a66795ae5c5016b4a8d7954f3fccf6b4a668b94f404cf6b4a6679583515016b4aac999e56b8cf6002d2999ae60c385b4a66795ae60cf56001e56b8cf0740c5b4a6697de56b8cf6b4a66795ae67d3a6b4a668be0b53d016002d2999e5729ae5b4abf99a0b6b9016
  | 5, 7, 6 => 0xb4aa1a5e66795016b4a9d79543404cf6bfa66795ae53ccf6b4a66795ae4e8926b4a667954f404d76b4a66795ae60cac6b4a667954f3c0cf6b4ac3ada6653d016002d2999d76b8385b4a9d79547404cf6beed2999e567ccf6b4a66795d76b8f56b4a668a5e56b9016c0a667798353d016002d282de56b81d5b4a7f795ae53ccf6
  | 5, 7, 7 => 0xb96667954f4c4c16b4a66795ae33c616002e4a01e553d015b4a97999e54e9016b4a667950133c176002666b8cf0e00c5002d299a43795ae5b4a66795ae500cf6b4abfa760b53d016baa6682de553d016b4a927954f404cf6002d299a2f6b8cf5b4a91999e553d016b4a66795d76b8ac6b4a847954f404cf6b4a668fd8353d016
  | 5, 7, 8 => 0xb62d2999e56b8cf6b4a668f5e5404cf6b4abf99a366b8cf6b4a6682de56b8ac6b4a6679583404166b4a668cd4f4e9016c0a6682dde53d016b4a668d9e56b93a6002ea99a1b53ccf5b4a668620b53d016b4a667957b4c4cf6b4a8d999e553d3a6002d299a0b6b8385b4a6682de56b8f56b4a668519a404cf6b4a857954f404cf6
  | 5, 7, 9 => 0xb4a66809e56b9016b4a66949e5618cf6b4a66795744a8cf6b4a66795ae33c686baa66795ae3bccf6bfa668b1e5404cf6b4abb795ae53ccf6b4a667954f404d06c2e867954f404cf6c0a668594f404cf6b4a9b8cd4f404cf6bc66679583404cf6b4a668c5e56b8cf6002ea999e56b8cf5b4a667956a53d016baa6686d4f3bccf6
  | 5, 7, 10 => 0xb4a66921e56b8cf6b4abf845e553ccf6b92d2a01e553d016b4a66795ae33c0e6b4a66795ae33c5f6b4a87999e553d3a6c0a668c5e5404cf6b4a667959060d016002eda2de553ccf5b4a667950133c2f6b4a66795ca53d01600302999de6b8cf5b4a66795ae53c506002d299a186b8cf5b4a6682d8653d016b4a66871e553d016
  | 5, 7, 11 => 0xb4a66795ba641016b4a66795ae4e9016b4a66795ae4c0cf6baad299a1b53ccf6b4a667950133c6f6bd26679548404cf6b4a667956553d3a6b4a9d7957150d016b4a6679565404cf6b4a667954f4d9016c0af499a36404cf6b4a66795ae4e8a66b4a6679501390cf6b4a66795d96b8cf6b4a667954f400cf6c0abb7954f404cf6
  | 5, 7, 12 => 0xb96668194f404c16b4a667954f408cf6
  | 6, 0, 0 => 0xb4a668c5e553d0133dc00baa667954f404cf6b62d2999e553d0133ded2afe668d94f404cf7b4a66795ae404cf27ded299a367954f4e901700000b49e56b8cf075400b4a6682d4f404386b4a6682de553d013d5ed2999e56b90133cb87b4a667954f404cf185c009994f404cf0e00c6002d299a437954f405ad2999e553d40404cf7002d299a2f53d0133dad2999e56b90133c1d7
  | 6, 0, 1 => 0xb4a667954f404cf175eeab4a667954f404cf7b4a667954f4c10133ded2999e553d3a404a67b4a66795d953d0133ded2999e553d0133c5f7002d2999e56b8cf2b1ad2999e56b94f33cb0700302999de53d0133d800b4a668614f404cf6bd2d2999e55210133dc00002d2999ae33c385b4a667954f404cf1a1c00b4a66795ae3d4cf6baa667954f404ef33ded2999e56b94f33c797
  | 6, 0, 2 => 0xb4a6f999e553d0133ded2999e553d3a404607b4a667e9e553d0133dc00b4a6653d0133c386b4a66795db53d0133ded2999e553d4a404cf7b4a667954f404f533dc00b4a6679590404cf6002d2999e553c921e5ad2999e553d3a33c9f7002d2999ee7954f405b02b4a667794f404cf7b4a667958353d01305ed2999e553d46404cf7002d27954f404cf075b0b99a607954f404cf7
  | 6, 0, 3 => 0xc0aed999e553d0133ded2999e5669013d4cf7b4a667954f4a10133ded2999e553d013d0cf7002d2999e56b8cf305ad2999e560d4f4f5017b4a66985e553d0133deedb4a66795ae53ccf7b4a667954f4850133ded2999e553d01368cf7b4a667954f404cf28ded299a0b7954f404c17b4a667954f404cf089ed2999e553d0133cac7b8ed2999e553d0133ded2999e5641013bccf7
  | 6, 0, 4 => 0xb4a667954f404cf199f02b4a66795ae53ccf7b4a667956153d0133ded2999e56b90133cb07b4a6682de560d4f405ed2999e553d0133cc07b4a667954f4610133ded2999e57614f404cf7b4abf795d953d0133ded2999e56b90133c797b4a6682de553d3d405c00bca667954f404cf6002d2999e562d4f33dad2999e575d8353d017b4a6679565404cf27ded2999e560d4f404ec7
  | 6, 0, 5 => 0xb4a667954f404cf305c00b4a66795ae60ccf6b4a66795ae60d4f405ed2999e67954f404cf7c2ef4999e553d0133ded2a35e553d013d4cf7b4a667954f404cf2bdc00b4a6682d4f404b06b4abf999d953d0133df0cb4a667954f404cf7b4a667954f404cf23ded2999e57654f4e9017002d2999e56b99433dad299a607958353d017002d2999e56b93d33dad2999e553d0133c087
  | 6, 0, 6 => 0xb4a668b1e553d0133ded2999ff7954f404cf7002d2a2de553d0133dad2999e553d01180507b4a66795ae53ceb33dc00b49e553d3a4041d6b4a669820b7954f405ed2999e56b94f33c487b4a667954f4510133dc00b4a667954f4a8cf6002d2999e575dae33dad2999e575dae53d017b4a6682de553d013c9eedb4a8d999e553ccf7bcad2999e553d0133ded299a1b7954f3bccf7
  | 6, 0, 7 => 0xb4a66795ae53ccf249ed2999e56514f404cf7b4a667954f4f50133ded299a637954f404cf7b4ab5999e553d0133ded2b36667954f404cf7002d2999e55e54f405800b4a6653d3a404386002d299a60795ae33dad2999e553d3a404f57b4a66795ae67d4f33ded2999e56b94f50ccf7002d299a0b795ae33dad299a0b795ae53d017b4a6679de553d0133ded2999e553d4d404cf7
  | 6, 0, 8 => 0xb4a66795d753d0133dc00b4a667954f1e4686b4a667954f4c1013e9ed2999e553d1c404cf7b4a667954f404cf275ed2999e560d4f404cf7b4a667954f404ec33ded2999ed7954f404cf7b4a97999e553d0133ded2999e55754f404cf7bfa66795d953d0133ded2999e553d1c33ca67b4a667d1e553d0133ded3b4a667954f404cf7bb6d2999e56b90133dc00b49e5404cf1801d6
  | 6, 0, 9 => 0xc0ad299a1b53d0133ded299a607954f404cf7b4a667954f5310133dc00b96667954f404c16c2ee5999e553d0133dc00b4a807954f404b86b4abf999e560d4f405ed2999e553d013c8cf7b4a6682de553d0133ded2999e56854f404cf7002d2ada6653d0133d800999e553d012480c6b4a8d999e560d4f405c00b4a9d999e560d016002d29990133c600e1ad299a36795ae53ccf7
  | 6, 0, 10 => 0x2d2999e553d01095ad2999e553d1e404cf7b4abf99a0b7954f405eedb4a667954f4e8cf7b4a66795ae53d0133ded2999e553d013dccf700000b4a66795ae2496d2999eb7954f404cf7c0ad2999e56b90133ded2a366682de553d017b4a667957953d48405ed299a0e7954f404cf7b4a667954f404cf209ed2999e56b94f33ca67bd2d2999e560d4f405c00b4a667957b404cf6
  | 6, 0, 11 => 0xb4a668a60b7954f405ed2999e553d3a451017c12d299a0b7954f405c00b4abf999e56b8cf6b4a66795ae404eb33dc00bb6667954f3e8cf6b4a66795ae404cf121ed299a157954f404cf7b96d2999e553d01305c00002d2999e533c485b4a667954f4e901305ed2999e568d4f404cf7b4a668d9e54f50133def4b4a6682de553d017002d2a3666795ae33d800c0ad299a0b53d016
  | 6, 0, 12 => 0xb4a66795ae404cf249ed2999e553d0133c677002d2999e553d01249adeb4a667954f404cf7b4a667954f404cf259ed2999e56b99f404cf7b4a667954f404fd33df0eb4a667954f404cf7b4a66795ae50d0133ded29ae667954f404cf7002d29ea667954f405800bd2d2999e56b8cf6b4a667954f404ee33ded299a0b805e553d017b4a66795ae53ccf181ed2999e553d2a33cb87
  | 6, 0, 13 => 0xb4a667954f4190133ded2999e575d4f4e9017b4a667954f404cf219ee5b4a667958353d017b4a668d9e56b90133def1999e553d3d404cf7b4a667958353d3a405c00beed2999e56b8cf6b4a8d999e553d0133dee8b4a667954f404cf7b4a7f7954f404cf305eedb4a667954f3e8cf7b4a9d7954f50d0133ded2999e560d0133ca67b4a667954f4f53a405ed2999e57694f404cf7
  | 6, 0, 14 => 0xb4a66795d96b94f33ded2999e55c54f404cf7b4a667954f404cf0dded299a607954f4e9017b4a66795ae404cf299ed2999e553d0133c1e7c12d2999e553d0133ded2afe6682d4f404cf7b96d299a0b7954f405ed2a1e667954f404cf7b4a667954f404cf001ed299a0b7954f4e9017bd2d2999e553d0133ded2999e57714f404cf7b4a667954f404ff33ded2afe667954f404cf7
  | 6, 0, 15 => 0xb4a667958353d013e9ed299a117954f404cf7beed2999e553d0133ded2999e553d3a479017002e5b4a66795ae33d800b4a667954f4e8ef6002d2999e56b93a33dad2999e56b94f4e9017b4a667954f404cf26ded2999e553d0133c127bd2667954f5210133ded2a6e667954f404cf7b4a66795de60d4f405ed299a017954f404cf7b4a667956553d0133ded299a297954f404cf7
  | 6, 1, 0 => 0xb4a7f999e553d0133dc00b4a667958353c796b4a6682de553d013e9ed299a027954f404cf7b4a667954f5150133dc00b4a666b94f33c386b4a667954f404cf005ed2999e56b94f3d4cf7b4a66795ae404cf181ed299a167954f404cf7002d2a55e553d0133dad299a2c795d9404cf7b4a6682de57794f405ed2999e560d6f53d017b4a80999e560d4f405c00b49e56b94f33c1d6
  | 6, 1, 1 => 0xb4a667954f404f933ded2999e553d0133c167002d2a0266795ae33d800b4a6682de553c796b96d2999e553d0133dc00b4a66795ae3e8cf6b4a667954f4e90133dc00999e553ccf1e40c6b4a667954f4e90119ded2999e553d0133ca57bd2d299a367950133ded2afe8d7954f404cf7b4a668bd4f50d0133ded2a026682de553d017002d2999e5779ae33dad2999e56b94f33cac7
  | 6, 1, 2 => 0xb4a66795de53d0133ded2999e553d13404cf7b4a83999e553d0133def4b4a667954f4e9017002d2999e565d4f33d800b4a667954f404686b4a667959053d0133dc00b4a6679501248606b4a667954f404cf245ed2afe667954f4e9017b4a6690e367954f405c00b4a667954f4c4cf6b4abb999e553d0133ded2999e553d01378cf7b4a8d999e553d3a405ed2b166682de553d017
  | 6, 1, 3 => 0xb4a80999e553d0133ded2999e56b94f33cc17b4a78999e553d0133ded6b4a667954f404cf7b4a77999e553d0133deedb4a6686de553ccf7b4a667954f404fa33ded299a297954f4e9017002d2999e553d30405800b4a667950f404cf6b4a667954f404cf0a5ed2999e5765ae404cf7002d29994f40438099ad2a36667954f3d4cf7b4a667954f404fe33df10b4a667954f404cf7
  | 6, 1, 4 => 0xb4a667954f404cf141c00b4a666b90133c386b4a72999e553d0133dc00b4a667e9e553d016b4a66795ae404f533ded2999e560d4f4044f7b4ac5999e553d0133dc00b4a667954f33c796b4a667954f5050133dc00b4a667954f4e89f6002d299a0653d0133db0bb4a667958353d017002d2795ae404cf075ad2999e553d0133c077b4a667956f53d0133ded299a11795d953ccf7
  | 6, 1, 5 => 0xb4a66795d76b94f33def2999e553d43404cf7b96d2999e553d3a405c00b4a667954f4a1016b4a667954f404cf1fded2999e56b98353ccf70030bb4a66795ae33d800bae667954f404cf6b4a667954f404cf205ed2999e553d21404ef7b4a93999e553d0133ded2999e56b99453ccf7002d2999e553d21405ad2999e56b94f4f4cf7b4a66795ae404cf2b1f0bb4a6682de553d017
  | 6, 1, 6 => 0x2d2999e55854f405800b92667954f404cf6baed2999e553d0133ded4b4a667954f404cf7b4a6686e0b7954f405ed299a60795ae53ccf7b4a667954f404cf279c00999e560d4f4040c6b4a6682de56b94f33dc00b4a667954f461016b4a66809e57794f405c00c2e607954f404cf6b4a668514f404f533ded7b4a667954f404cf7b4a6686de560d4f405c00b4a6679574404cf6
  | 6, 1, 7 => 0xb96d2a02667954f405ed2999e553d013b4cf7b4a667958353d01031ed2a02667954f4e9017b4a667954f4910133ded2999e553d013a0cf700000b4a66795d76b96d2999e56b90133cc17b4a667954f4e9013e9ed2999e560d3d404cf700000b4a66795ae60d400b4a6686de56b8cf6c2ed2999e553d0133df0bb4a607954f404cf70026682de553d01031ad2999e57794f4e9017
  | 6, 1, 8 => 0xb4a667957b53d0133ded2999e553d0133c9c7b4a667954f404cf2dded2999e553d0133c7a7b4a667954f404cf2d1c00b4a667954f4e8796b4a668cde553d0133dc00b4aae999e56b8cf600000b4a6682de56b96d2999e562d4f404cf7002d2999e533c791b580000266795ae33c0c5b92d2999e553d0133ded2999e553d0133c4f7bbed2999e553d0133ded2a76667958353d017
  | 6, 1, 9 => 0x2d2999e533c79181ad2999e56b983404cf7002d2a7666795ae33d800b4a66795ae33c0c6002d2999e560d4f405ad299a1b7954f404cf7b4a667954f404cf291ed2a4e667954f4e9017b4a667954f40d0133ded2999e56b994404cf7b4a66795ae4f50133dc00b4a66795ae53c926b4a9799a607950133ded2999e553d0133c1a7b4a9d99a0b7954f405ed299a0b7954f4040c7
  | 6, 1, 10 => 0x2d299a0b7954f405ad2999e55d10133cb87b4a6a999e553d0133ded299a307954f404cf7b4a8799a607954f33ded2aede57794f404cf7002667954f404cf031ad2afe66795ae53ccf7b4a668c5e57790133ded2999e553d2a404cf7002d2999e553ccf121ad2999e575dae404cf7002d2afdd953d0133d800b4a66795d753d016b4a667958353d013bded2a3666795ae53ccf7
  | 6, 1, 11 => 0xb4a667954f404cf015ed2a8e667958353d017b4a66851e553d0133dc00002d2999e56b8cf5002d299a1b53cef33db02bd2667954f404cf7c2ed2afde553d0133ded299a60795ae404cf7b4a667954f404cf1e1ed299a0b7954f404ef7b4a667954f404cf269ed299a0b795ae404cf7c2ed2a35e553d0133def4b4a66795ae53ccf7b4aae999e553d0133ded2999e553d0133c637
  | 6, 1, 12 => 0xb4a667954f404791a1ed2999e553d3c404cf7b4a667954f404cf099f0bb4a667954f4e9017002d299a52795ae33dafbb4a66795ae53ccf7b4a667958353d48405c00b4a667fd4f404cf6b4a9d999e553d0133ded2999e553d0133c397b4a667954f404cf031ed299a2986de553d017b92667954f404cf2e1c00b4a66795ae3bccf6002edb4a667954f4e9800b494f404cf0e01d6
  | 6, 1, 13 => 0xb4a66795ae53d3a33ded2a16667954f404cf7b4a667954f404ef33dc00b4a66795ae520cf6002d2999e560d01299ad2999e553d0133c727002d2999e56b901249800b4a667954f404cf6002d2999e553d0119dad2a766679543404cf7bd2d2999e560d0133ded299a0b7954f521017b4a667954f5090133deefb4a667954f4e9017b4a667956a53d3d405ed2999e553d01304b87
  | 6, 1, 14 => 0xb4a6690de560d4f405c00b4a667950133c486002d2999e553ccf151ad2afe6686d4f404cf7b4a667954f404cf051ed2999e560d4f4041d7b4a8d999e56b90133ded2999e553d0133c067b4a6686de553d3a405ed299a527954f404cf7b4a667958353d010e1ed299a657954f404cf7b96d2999e56b94f33ded299e667954f404cf7b4a667954f404cf329ed2999e553d0133c3b7
  | 6, 1, 15 => 0x2d2afe6682d4f405ad299a0b7954f4041d7bd2d2999e56b90133ded299a0b7954f404387b4a66795e153d0133ded2999e560d4f4049f7002667954f4e901031800b4a667959a404cf6b4a9d99a367950133ded2999e57814f404cf7b4a668bde553d0133ded2afe66795ae404cf7b4a667954f404ea33deed999e553d013e8cf7002d2999e56b98633dad2999e560d4f404b87
  | 6, 2, 0 => 0xb4a66795ae4e96d299a187954f404cf7b4a6682de553d0127ded2999e553d48404cf7002d2999e56b8cf0e1800b4a668d93d404cf6002d299a297954f405b02b4a668d94f404cf7b4ac9999e553d0133dc00b4a667957153d016b4a6682de553d012e1ed2afe9d7954f404cf7b4a6690e0b7954f405c00b4a6679583404606b4aa3999e553d0133ded2999e5779ae53ccf7
  | 6, 2, 1 => 0xb4a8d999e553d3a33ded2999e553d0133c247b4a96999e553d0133ded299a0f7954f404cf7b4a9d999e553d3a405efbb4a66795ae404cf7002d299a0b79501181ad2999e553d3a4040c7b4a667954f404f333dc00b4a66795ae33cb86b4a6682df87954f405ed2a0266795ae53ccf7002667950133c60031800b4a66795ae33c1d6b4a66795ae53cfa33df02999e57794f404cf7
  | 6, 2, 2 => 0xb96d2999e56b90133ded2999e553d3a404ef7b4a667954f404cf045ed2999e553d0133c1d7b4a66795ae4e90133dc00b4a667954f4e9016b4a667954f43d0133ded2999e553d0133c387002d2999e5404cf1b5800b4a66809e553d016b4a667954f404fc33df0bb4a807954f404cf7b4a667956a53d0133ded2999ff53d0133cb87b4a667958653d0133dc00b4a66795ae33c9f6
  | 6, 2, 3 => 0xb4a667958353d012c1c00b4a7f7954f404cf6b4a66795de6b90133ded2999e560d4f404797002d2999e553d13405ad2999e553d0133cb57002d2999e5404cf181ad2999f87954f404cf7b4a667958b53d3d33df0bbb6667954f404cf7b4a667954f404cf27ded2999e565d4f50ccf7002f1999e553d0133dad2999e553d0133cb87b4a6690de553d0133dc00b4a9b7954f404cf6
  | 6, 2, 4 => 0xb4a6682de553d012c1ed2999e568d013e8cf7c2f02999e553d0133ded2999e553d3b404cf7b4a9b7954f5210133ded2999e55d14f404cf7002d27954f40492075ad2a0266795ae404cf7b4a6682de553d011e5ed2999e560d6753d017b4a667954f5213a405f0bb4a66795ae53ccf7b4a66795ae404fa33dc00bfa667954f404cf6bc6d2999e553d0133dc00b4a66794cf180546
  | 6, 2, 5 => 0xb4a86999e553d0133ded2999e553d0133c0d7b4a667954f404cf00ded2999e553d0133cbd7002d2999e56b8cf2c1800b4a667954f404506b4a667954f404cf2b9efeb4a667954f404cf7b4a667959753d0133dc00b4a6653d01248386002d2aede553d0133d800b4a66795ae33c796002d299a317950133dad2999e553d31404cf7b4a667b9e553d0133ded299a16795de53ccf7
  | 6, 2, 6 => 0x266795ae53ccf031ad2999e553d3a404b87b4a8b999e553d0133ded2999e553d0133c1c7002d2999e575dae53daf6b4a667958353d017b4a667954f4e901075ed2999e553d0139ccf7b4a667954f404cf0b5eedb4a667958353d017002d2999e56b98353dad299a1b795ae53ccf7002d2a35e553cf533dad2999e553d3a404387b4a667954f461013aded2999e55ed0133cc17
  | 6, 2, 7 => 0xb4a667954f404cf231f02b4a667958353d017002d2999e55754f33d800bb6d2999e56b8cf6b4a667956753d0133ded2999e577d4f404cf7b6ed2999e553d0133ded2999e553d0133cb07b4ab6999e553d0133dc00b4a667953a404606bb6d299a0b7954f405f06b4a667954f404cf7b4aae999e56b94f33dc00b4a6682de56b94f6b4a667954f404cf1e5ed2999e553d3a4049f7
  | 6, 2, 8 => 0xc2ed2a75e553d0133df02b4a6682de553d017002d2999e56854f33dad29b2667954f404cf7b4a80999e553d012e1c00b4a667954f4044f6b4a8d99a1b7954f33ded2999e553d0133c7c7b4ab699a6053d0133df0bb4a667954f404ca7b4a9d999e56b94f33df0bb4a66795ae404cf7002d2999e553d1c33dad2999e56b94f33c0c7b4a6682d4f404cf2c1c00b4a66795834f5016
  | 6, 2, 9 => 0xb4a667958353d01249ed2999e553d0133c107b4a667954f404d533ded2999e56b94f3bccf7b4a6682de553d013adef6b4a667954f404cf7bb6d2999e553d0133dc00b4a66795ae53ccf600302b4a66795ae33dad299a1853d013e8cf7b4a6682de553d01095ed2999e560d4f50d017b4a667957953d0133ded2999e553d0133c0a7b4a667958353d013aded2999e553d2f404cf7
  | 6, 2, 10 => 0x2d299a2c7950133d800999e56b90133c0c6b4a668d9e560d4f405ed2999e553d0133c357b4a7a99a607954f405c00b4a6679501180506b4a667954f404cf319c00b4a66795ae3accf6b4a9d999e560d0133dc00b4a66795ae33c486002d2999e575dae405ad299a0b7954f50d017b4a66949e56b94f33ded2999e553d0133c597002d2999e56b983405ad299a1b795ae404cf7
  | 6, 2, 11 => 0xb4a66795e353d0133ded2999e553d0133c957b4a667954f404cf011ed299a627954f404cf7002d2999e56b99f33dae5999e553d0133cc17b4a667954f4e9011e5ed2999fa795d953d017b4a807954f404cf2e1c00b4a66795ae50ccf6b4a66795a153d4833ded2aba66795ae404cf7002d299a0b795ae405ad2999e553d0133c0b7b4a6682de553d01249ed2999e5404cf1e46d7
  | 6, 2, 12 => 0x2d29994f33c790e1b02b4a6682d4f404cf7002d2999e553d01099ad2a7666795ae404cf7b4a667954f404cf095ed2999e56b90133c0c7002d2a5e667950133dad2999e56b94f520cf7b4a667958353d01299c00b4a66795ae33c926b4a668da0b7954f405ed2999e553d0133c937b4a667954f4990133df02b4a667954f404cf7002d27954f33c79075ad2999e553d3a404b07
  | 6, 2, 13 => 0x2d2a1e667954f33dad2999e567d4f404cf7b4a667954f4e92f405ed29a2667954f404cf7b4a7a999e553d0133ded2999e553d43404cf7b4a667954f51d0133ded2a55e553d3d404cf7b4a667959a53d0133ded299a0b7954f404a67b4a66795835e14f405ed2999e56b98653ccf7b4a667954f404eb33ded2999e553d0133c487002d299a3353d0133d800b4a668d9e56b8cf6
  | 6, 2, 14 => 0xb4a66795ae404ef33deedb4a667954f4e9017002d2999e553d01329800b4a66795ae53d3a6b4a66795ae53ccf0e1c00b4a66795ae404cf6b4a668d94f4f50133ded2999e553d0133c927b4a6686d4f404ef33ded2999e553d28404f57b4a667954f404e933deeb999e553d013d4cf7002d2999e56b8cf299800bd2d2999e560d016b4a667958353d01181ed2999e553d3133cc17
  | 6, 2, 15 => 0xb4a668194f404cf305ed2999e55c54f50d017b4a667954f404f833ded2999e556d4f404cf7b4a667954f404e333ded299a3353d48404cf7b4a66795ae53ccf27ded2a56667954f404cf7002d2999e568d0133dad299a367954f404cf7b4a66949e56b90133ded299a0b7954f404607002d299a117954f33dad2999e56b94f33cb87b4a667954f52d0133ded2999e56b94f33c1d7
  | 6, 3, 0 => 0xb4a667954f4e926405f02b4a667954f4e9017b4a667954f404cf1b5ed2999e553d0133c767bd2d2a76667950133ded299a0b7954f501017b4a667954f404cf299f08b4a667954f404cf7b4a667955153d0133ded2999e55514f404cf7b4a667954f404cf2f9c00b4a668514f404cf6b4a8b7954f404fa33dc00b4a66795ae33c606b4a667954f404cf261c00b4a66859e553ccf6
  | 6, 3, 1 => 0xb4a667954f404cf31ded2a15e553d013bccf7b4a667954f404cf151c00b4a8d999e553d3a6c36d2999e553d0133ded2999f17954f404cf7b4a667954f40438099c00b4a857954f404cf6b4a667957853d0133ded2999e553d0d404cf7b4a667954f4e8ef33ded2999e57658353d017c0ad2afe6653d0133dc00b4a9d79543404cf6b4a66795ae5210133ded2999e553d0133cc97
  | 6, 3, 2 => 0x2d282de553d01075800b4a66795d96b8cf6002d29998353d010e1ad2999e560d4f404f57001e553d0133c1d031ad2999e553d434e9017b4a667954f404cf03ded299a067954f404cf7b4a667954f404cf181ed299a0b795d953d017b4a668a9e553d0133dc00b4a667956a53d016b4a667954f4e9013adc00b49e560d4f4041d6b4a667956e53d0133ded2999e56b986404cf7
  | 6, 3, 3 => 0x2d2999e56b93a405ad2999e553d3a404927002f4999e55210133dad2999e56b90133c387b4a667954f33c60151c00b4a6679565404cf6
  | 7, 0, 0 => 0xb96d2999e553d0133ded2999e553d3a404cf7bd2d2999e553d0133ded2afe667954f404cf7b4a8d999e553d0133dc00b4a667954f404926b4a66795ae53d0133ded299a607954f404cf7b4a6682de553d0133ded2999e560d4f404cf7b4a667954f4f50133ded2999e553d0133cc17002d29994f404cf0e1ad2999e553d013d4cf7002d27954f404cf075ad2999e57654f404cf7
  | 7, 0, 1 => 0xb4a667954f404cf0e1ed2999e553d48404cf7b4a667954f404ef33dc00b4a667954f404cf6b4a9d999e553d0133ded2999e553d0133c0c700000b4a66795ae33d400b4a6682de553d016002667954f404cf031800b4a667958353d016b4a6686de553d0133df0bb4a667954f404cf7002d2999e553ccf1e5ad2a02667954f404cf7b4a667954f404fa33ded2999e57794f404cf7
  | 7, 0, 2 => 0xb4a667954f404cf299ed299a367954f404cf7002d2999e56b90133dad2999e553d0133c927b4a667954f50d0133ded2999e553d013accf7c0ad2999e553d0133deedb4a667954f404cf7002d2999e56b94f33dad2999e553d0133cb07b4a667954f404cf1e5c00b4a667950133c606b4a667954f404cf27ded2999e553d0133cb87b4a667954f404cf075c00b4a667954f4e9016
  | 7, 0, 3 => 0x2d2999e553d0133c607
  | 8, 0, 0 => 0xb4a667954f404cf6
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
  | 0, 0 => 0x3f03f000f0e38e307c3c71c701fff03f0307ffc003fc1fff0000307c03ffffc00fffffff
  | 0, 1 => 0xf83fc003ffe0ff00003f8003ffffc1ffffffff07c000000000ff0000000003ffff00000fff00
  | 0, 2 => 0x3ffc000000fff0000003f03f00000fc0fc003c38e38c00f0e38e3f803c71c73e0ff03f03
  | 0, 3 => 0xfffffffffff83fffffffe00000000003fc0000000ff0000000003ffff00000ffffc
  | 0, 4 => 0x3c38e38c0000e38e3ffc0071c73ff0003f03000000e00fff00000ff000000038fff0000003
  | 0, 5 => 0x3ffc000000fff0000003ffc000000ff8ff00003f03f00000fc0fc00003f03f000f0e38e3
  | 0, 6 => 0xf8000000001f000000007c00000000000fffff00003ffff00000ffffc00003ffff00000fffe3
  | 0, 7 => 0x3c38e38c00f0e38e3003c00000fff0f00000ffffffffffe00000000ffffffffffff00fffff
  | 0, 8 => 0xf8000000001f000000007c000000000ff00003003fc0000000ff00000003fc0000000f0e38e3
  | 0, 9 => 0xffc3c00073ffffffffff8000000001f0000000ffffffffffe00000000ffffffffffffff00003
  | 0, 10 => 0x3f03f00000fc0fc00003f03f00000000fc003c38e38c00f0e38e3003c38e38c00f0000e3
  | 0, 11 => 0xf8000000001f000000007c000000000ff000e3003fc0000000ff00000003fc0000000f0000ff
  | 0, 12 => 0xffc3c01c03ffffffffff8000000001f0000000ffffffffffe00000000ffffffffffffff000ff
  | 0, 13 => 0x3ffc000000fff00000000fc0000f0038e3003c38e38c00f0e38e3003c38e38c00f003803
  | 0, 14 => 0x7c00000001f0000000003fc0e00c00ff00000003fc0000000ff00000003c00fc0c0000fff00
  | 0, 15 => 0xffffffffffe0000000007c0000003ffffffffff800000003fffffffffffffc0fc0fe00000000
  | 1, 0 => 0x3ffc0000001c70000000703f00000fc0fc00003f03f000001c01cffffc0fffc000003ffc
  | 1, 1 => 0x7c000000000ff00000003fc00000000f0000000003ffff00000ffffc0000071c700000fff00
  | 1, 2 => 0xffffc71c7fff0ffffffffffffffffe00000000ffffffffffff0f1c71cf8000000001f0000000
  | 1, 3 => 0x38038000000000000000000000000000000000380003ffff1ff1f000007fc03ffff1c7ff
  | 1, 4 => 0x38e38c0000e3800000000000000000000000000000000000e00fc003c38038c0000e38e3
  | 1, 5 => 0x38e38c0000e38e00000000000000000000000000000000f0e3803
  | 1, 6 => 0xf0e38e0003c38e00000f0e00e0003c00e00c00f0000e3003c00000c00f000000
  | 1, 7 => 0x38e3800000e3800000038038000f003803003c00038c00f000003000038e38c000000000
  | 1, 8 => 0x38e0000000e00e0003c00e00c00f0000e3003c00000c0000e38e3000000000000f000000
  | 1, 9 => 0x3c38e38c00f000000000038e3800000e38000000380380000000000003c0000000000e38e0
  | 1, 10 => 0x3c3fff8c00f0ff8ff07fffffffc00ffe38e3003c3ffffc00f0fffe3003c3fe3fc00fffffff
  | 1, 11 => 0x3ff8e38ffff0fffff003c3ffffc00f0fffe3003c3fe3ffe0fffffff003ff8e38c00f0fffff
  | 1, 12 => 0xfffff8ff8c00ffe38e3003c38ff8c0000e3f00fffff8e3fc00ffe38e3003c38e3ffffffe38e3
  | 1, 13 => 0xfc0e000003f00000000000000000000000000000000
  | 1, 14 => 0x3803800000000fc000000000000000000000003f00000000e00e000000700700000000fc
  | 1, 15 => 0x3f00000000e00e000000003f000000000000000000000000fc000
  | 2, 0 => 0x3f03ffe0fffffff00003ffff00000ffffc07fffffffc0000ffffc00003f03f0000000000
  | 2, 1 => 0xffffff03fc00f0fc0ffffc03ffffc0000fffff00003ffff00000ffffc00003ffff00000ff8ff
  | 2, 2 => 0x3c38e38c00f0e38e3003c38e38c0000ff800ffc3ff1ff00000ffffc00003ffff00000fc7fc
  | 2, 3 => 0x3c38e38c00f00000000003fe3fc0000ff8fc00003f03f00000fc0fc00003f03f000f0ff8e3
  | 2, 4 => 0x3c38e38c000000000003c3fe38c00f0fc0fc00003f03f00000fc0fc003c38e38c00f0e38e3
  | 2, 5 => 0xf0e38e300003fe3f000f0ff8e300003fe3fc0000fc0fc00003f03f000f0e38e3
  | 2, 6 => 0x3c38e38c000000000003c38e38c0000ff8fc003c3fe38c0000ff8ff00003f03f000f0e38e3
  | 2, 7 => 0x71c00000003f000000000000000000000000000000000f0ff8ff00003fe3f00000fc0fc
  | 2, 8 => 0xfc000000038e000000003f00000000000000000000000003f00000000e3800
  | 2, 9 => 0x3ffc00000000000000000000000000000000003f00000000e3800000000fc00000000000
  | 2, 10 => 0x3ffff00000fffe300003ffc0fe0fffffff00003ffff00000ffffc07fffffffc0000ffffc
  | 2, 11 => 0x3ffff00000fff1cfffffffc0c00f0fff03ffc03ffffc0000fffff00003ffff00000ffffc
  | 2, 12 => 0x3c0000000000fffe300003fff800000fff0000003ffc000000fff00ffc3fffc700000ffffc
  | 2, 13 => 0xf0fff0000003ffc000000fff00003c3fe38c00f0e38e3003c38e38c00f0e38e3
  | 2, 14 => 0x3c38e38c0000fffe000003fff8c0000fff0000003ffc0000f0ff8e3003c38e38c00f0e38e3
  | 2, 15 => 0xf0e38e300003fff800000fffe300003ffc0000f0ff8e3003c38e38c000000000
  | 3, 0 => 0x71c700000000000000000000000000000003c3fff8c0000fffe000003ffc0000f0e38e3
  | 3, 1 => 0x3ffc000000fff0000003fe3f00000fc7fc00003f03f00000fc0fc00003f03f00000e38e0
  | 3, 2 => 0x3f03f00000fc0fc000038e38000000000000000000000000fffe000003ffc700000fff00
  | 3, 3 => 0xfff0000003f03f000000000000003fff800000fff0000003ffc000000ff8fc
  | 3, 4 => 0x3ffc000000fc0fc00000000000000fffe000003ffc000000ff8fc00003f03f00000e38e0
  | 3, 5 => 0x7fffffffc0000ffffc00003ffc000000fc0fc00000000000000fff0000003f03f0000000000
  | 3, 6 => 0x3c38e38c00f0e38e3003c000003ff0fffffc0003c00003ff00fffff00003fffffe0fffffff
  | 3, 7 => 0x3c38e38c000000000003c3ffff00000ffffc00003ffff000f0fffe3003c3fe3fc00f0e38e3
  | 3, 8 => 0x3ffffc0000ffffc00003ffff000f0fffe300003ffc0000f0ff8ff00003f03f000f0e38e3
  | 3, 9 => 0x3ffff000f0fffe300003ffc0000f0ff8ff00003f03f000f0e38e3000000000000f0e38e3
  | 3, 10 => 0x3c3ffffc0000ffffc00003ffc000000fc0fc003c38e38c000000000003c38e38c0000fffff
  | 3, 11 => 0x3c0000000000000000000000000000000000000000000000f0000000000000000000000000
  | 3, 12 => 0xf83ffffffc1ffffffff003fc0000000000000000000000000000000000000000000000000000
  | 3, 13 => 0x3fc00003ffff1c71cffffc0fc0c00ff03803ffffc003fc00ff000e3ffffc0000c00ff00003
  | 3, 14 => 0x3ff8e38000ff00000003fc0000000ffe3800003fc0000000ff00000003ff8038000ff00000
  | 3, 15 => 0x3fc0000000ff00000003c38e38c00f0e38e3003c38e38c00f0e38e3003c38e38c000000000
  | 4, 0 => 0x3fc0000c00ff00000003c38e38c00f0e38e3003c38e38c00f0e38e3000000000000ff00003
  | 4, 1 => 0xfffc000003fc0000000ff00000003ff8e38c00ff00000003c38e38c000000000
  | 4, 2 => 0x3f03f00000fc0fc000000000000ff00000003fc000000000fc0fc00003f03f00000fc0fc
  | 4, 3 => 0x3c3fe3fc0000fc0fc003c38e38c00ffff8e3003fff03f000ff0000000003f03f000ff00000
  | 4, 4 => 0x3f03f000ffe38e3003fc0000000f0ff8ff00003f03f000f0e38e3003ff8e38c00ff00000
  | 4, 5 => 0x3fc0000000ff0000000003ffc000000fff0000003ffc00000000000003fffe3fc00ff00000
  | 4, 6 => 0x3c38e38c00fffff00003fc000000000fff00003fc000000000fff0000003ffc00000000000
  | 4, 7 => 0x3fc0000000f0fffe300003ffc0000f0e38e3003ff8e38c00ff00000003c3fff8c0000fff00
  | 4, 8 => 0x3ffff00000fff0000003f03f0000000000003fffff8c00ff0000000003ffc0000ffe38e3
  | 4, 9 => 0x3fc000000000ffffc00003ffc000000fc0fc000000000000ff00000003fc000000000ffffc
  | 4, 10 => 0x3ff8e38c00ff00000003c3ffffc0000ffffc003c38e38c00ffffffc003fc000000000ffffc
  | 4, 11 => 0x3ffffffc00ff0000000003ffff000ffe38e3003fc0000000f0fffff00003ffff000f0e38e3
  | 4, 12 => 0x7fffffffc1f0000000000000000000000000000000000000000000000000000000000000000
  | 4, 13 => 0x7c03803801f000000007c0000003ff0f1c71cffffc0fc0fffff000ffffffc0000fff00fffff
  | 4, 14 => 0x7fc0000001f000000007c038e3801f000000007c00000001f00e380007c00000001f0000000
  | 4, 15 => 0x7c000000000f0e38e3003c38e38c00f0e38e3003c38e38c00f0e38e30000000000000000000
  | 5, 0 => 0x3f03f000000000007c00000001f000000007c03f00001f000000007c00000001ff0e38e3
  | 5, 1 => 0x3f03f000f0e38e307c03f03f01f000000007c00000000000fc0fc00003f03f00000fc0fc
  | 5, 2 => 0x3ffc0000000000007c00000001f000000007fc3fe3fc1f0000000003c3fe3fc0000fc0fc
  | 5, 3 => 0x3ffc0000f0e38e307c03ffc001f000000007c00000000000fff0000003ffc000000fff00
  | 5, 4 => 0x3f03f000000000007c00000001f000000007fc3fff8c1f0000000003c3fff8c0000fff00
  | 5, 5 => 0x3c38e38c1f00ffffc07c00000001f000000000003ffff00000ffffc00003ffff00000fff00
  | 5, 6 => 0x3fc0000000ff0000000000000001ff0fffff07c000000000f0fffff00003ffff00000ffffc
  | 5, 7 => 0x7ffc000001f000000007c00000001f000000007c000000000ff00000003fc0000000ff00000
  | 5, 8 => 0x3fc000000000fc0fc07fff8e38c1f0000000003ff8e38c00ff00000003fc0000000f0e38e3
  | 5, 9 => 0x3fc000000000ffffc07fffffc001f0000000003fc000000000fff0007ffff03f01f0000000
  | 5, 10 => 0xffffc0fc0fffff000ffffffc0000fff00ffffff83fffffffe0000000007fffffff01f0000000
  | 5, 11 => 0xf800000003e000e3800f800000003e00000000f800380383e00000000f800000003ff0f1c71c
  | 5, 12 => 0xf800000003e00000000f83c38e38fe00000000f83c000003e00000000f80038e383e00000000
  | 5, 13 => 0xf83c3fe3ffe00000000f8003f03f3e00000000f800000003e00000000f800000003e000fc000
  | 5, 14 => 0xf800000003e0f0fffe3f800000003e000fff00f800000003e00000000f800000003e00000000
  | 5, 15 => 0xf800000003e00000000f83c3fffffe00000000f8003ffff3e00000000f800000003e00000000
  | 6, 0 => 0xf800000003e0fffc0fcf800000003e0ffe38e3f800000003e0ff00000f800000003e00000000
  | 6, 1 => 0xffc03ffff3ff00fff00ffc03f03f3fff0e38e3ffc0000003e0ffffffcf800000003e0fffff00
  | 6, 2 => 0x3ffff00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x845b01b00170618610381c30c300d6601b0102d54001b409440000101c0124924003324924
  | 0, 1 => 0x58264002d920880000238002492480f776db6d03d1124924087724924018cdb6db004226db00
  | 0, 2 => 0x2108bffc008022b6d0010847f03f04011b40b4087c38e38c20b0a28a27002c51451a0aa02d02
  | 0, 3 => 0x84000000deffffffff782eedb6d9e08892492423fc9249100bb24924318cfffff0c033b6db4
  | 0, 4 => 0x85c38e38c2100c30c3b580061862b50003603084000c00e7300000db084000030e310000003
  | 0, 5 => 0x2108bffc008422fff00210036d8006300db0db10847f03f04211fc0fc108036036021b0e38e3
  | 0, 6 => 0xbc0024924a1f444924985c0124924e700db6db318cfffff0c633ffffc318036db60a500db6c3
  | 0, 7 => 0x87c28a28c21f061863087000000f180c00000fdeefffffff08892492bfddfffffef700db6db
  | 0, 8 => 0xcc2200000a1f4449249865100000529cc00003423fc9249108ff24924423300000021c0c30c3
  | 0, 9 => 0xd683400073ffccdb6dbfc2224924a1f4449249fe7fedb6dff08892492cfffdb6dbf39cc00003
  | 0, 10 => 0x10847603f04211b40fc10845b03f04211000fc087430c38c21f0a28e3087c18638c21d0000e3
  | 0, 11 => 0xdc2200024a1f444924986d100012529dd000e7423fc9249108ff24924423740009063d1000ff
  | 0, 12 => 0xe703801c03ffdddb6fffc2224924a1f4449249feffedb7fff08892492dfffdb6fff7bdd000ff
  | 0, 13 => 0x2108adfc0084226ff00210880fc0021f0038e3087830e30c21f0a38a3087c18e18c21e003803
  | 0, 14 => 0x87d11249261d44012014a7b80e40d08ff24924423fc9249108ee00900297880fc0c8422dbf00
  | 0, 15 => 0xfffbb6ff6ff0889249287d1124927fdffb7fb7fc2224924bbfff6ff6fef7b80fc0fb08802402
  | 1, 0 => 0x21089f7c0084021c70010844703f04211bc0bc10845f01f042011c01cffffc0fffcc63303ffc
  | 1, 1 => 0x878102082108bf24924421fc92491080f04104318cefbef0c6337df7c3180c71c708422bef00
  | 1, 2 => 0xfff3c71c7fff0fdf7dfffafefbefbf08892492f7dfdf7df7de0f1c71cf4020410421f4449249
  | 1, 3 => 0x438038000008008000001001000010200200000380003ffef1ff1f210887fc03ffdf1c7ff
  | 1, 4 => 0x84838e30c0020e3800000020800000004100000080820004211e00fc087438038c2110e30e3
  | 1, 5 => 0x20000000004000000084c38e38c0030e38e00000208200000041040000c08208021e0e3803
  | 1, 6 => 0xf0e38e0003c38e08000f0e08e0087c08e08c21f0208e3087c08208c00f020820
  | 1, 7 => 0x5c38e3840160e3841005438438421e043843087410438c21c041043085030c30c014041041
  | 1, 8 => 0x82838e2082090e20e2087820e20c21d0820e3087020820c2180c30c3082020820801f061861
  | 1, 9 => 0x87c38e38c21f0e38e3087c38e38c21e0e38c3087438c38c21c0c30c3083c28a28820b0e38e2
  | 1, 10 => 0x287cbdf78c61f1f78f70bfdfbefbc29f7e79e709fcfbefbc25f2efbe308fc7be3bc21f3e79e7
  | 1, 11 => 0x4a7f38e38ef7f0fbefb39fc3efbeca5f0fbee318fc3ee3ede1fbf7df7487ef9e79ce1f3f7df7
  | 1, 12 => 0xef7fb8ff8d29fee39e3297cb8ff8c8422e3f00deff78e3fd29fde38e718fc78e3ff39fce38e3
  | 1, 13 => 0x449009000000000000000000000010fc0e000003f00000000900000000120000000024000
  | 1, 14 => 0x843a03a04211480fc008012012000000000000047f00900011e40e410844f00f04211240fc
  | 1, 15 => 0x10803603604011b40b410003f02404010f00f010846403f040009009000845b01b00200fc048
  | 2, 0 => 0x18c47f03fde2bbfedfe318cfffff0c233fedfc13ddff6ff44633fdbfc10847f03f04211fc0fc
  | 2, 1 => 0xdef77f03fc63d1fc0ffbdc47fdbfce711ff6ff318cfffff0c633ffffc31847fdbf06311ff0ff
  | 2, 2 => 0x87c3ce38c21f0eb8e3087c39e38c0020ff800f787ff1ff0c633feffc318cff7ff0c613fc7fc
  | 2, 3 => 0x87c38e38c00f12482418cc7fe3fc4231ff8fc10847f83f04211fd0fc108c7f23f021f0ff8e3
  | 2, 4 => 0x87c38e38c034049049087c7fe39c42f1fc8fc10a47f03f04251fc0fc087c79e39c21f0e38e3
  | 2, 5 => 0x182024824823f1ef8ef10dc7fe3f423f0ff8eb18d47fc3fc4351fd0fd10847f03f023f0eb8eb
  | 2, 6 => 0x18fc3ee3ec63c0db0db187c7de3dc62b1ff8fe187c3fe3cc6391ff0ff18a47f83f861f0f38f3
  | 2, 7 => 0x21088f3c00842227f000008892400000000000000000000063f1ff8ff18fc7fe3fc63d1ff0ff
  | 2, 8 => 0x1089b6c000400fd20001083ae80084224bf0001001248000000000000008bf24000022e7900
  | 2, 9 => 0x2108bffc008422fff00210036d8008022b6d0020003f90008020f3c002108a4fc00800092400
  | 2, 10 => 0x3188bfff60a522fffc32948bffc0de4bbfffb6318cfffff0c433fffb423ddfffdb48633fff6c
  | 2, 11 => 0x318cfffdf0c623fff1cef7bbffc0ca5e2fff03bdc8bfff6ce722fffdb318cfffff0c633ffffc
  | 2, 12 => 0x3c892480a532fffe3210cbfff808422fff802108bffd008432fff20f78bfffc70c633fffbc
  | 2, 13 => 0x15012490484f2fff202128bffc008462fff00087cbfe78c21f2e79e3087c38e38c21f0e38e3
  | 2, 14 => 0x97cbbef8c8572fffe12958bfff0c8562fff412108bffc0025f0ffae3097c3aeb8c21f0e38e3
  | 2, 15 => 0x297036db0ca1f2f7de3292cbfff88a5a2fffc32928bffe08a1f0ffce3287c3cf38ca08092482
  | 3, 0 => 0x318ccf3cf00033249240000000000000000000297cbfff8ca5f2fffe32978bfff0ca5f0fbee3
  | 3, 1 => 0x2108bffc008422fff00108cffe7f0c633fcffc108cff27f04211fc0fc10847f03f00033e79e4
  | 3, 2 => 0x11847f4bf04211fc0fc018c3aeba006004924800000000008433fffe4318cfffcf08433fff24
  | 3, 3 => 0x30002492408633fff6c118cff6ff006336db6c218cbfffa08622fff482108bffc004631ffafc
  | 3, 4 => 0x310cfffed0c233fedfc300cedb6d0c432ffff03108bffe40c231ffcfc30847f93f0c030f3cf0
  | 3, 5 => 0x33ddfffff4c633ffffc318cfffff0c633ffffc318cfffff0c622fffd831847fdbf0c600db6d8
  | 3, 6 => 0x87c38e38c21f0e38e3003cc92493de3fffffc420fc92492f733fffff39ccfffffde6bbffffe
  | 3, 7 => 0x87c38e38c07404924931bcfffff0c6b3ffffc319cfffff0a5f3fffe718fcffe7fc21f3e79e7
  | 3, 8 => 0x39dcfffffcc773ffffd318cfffff0a7f2fffeb21d8bffd2467f1ffaff11d47f4bf427f0ebaeb
  | 3, 9 => 0x39acfffff8e5f2ffff33928bffe48e3f1ffcff38a47f93f8e1f0f3cf3382024924827f3efbef
  | 3, 10 => 0x39fcfffffce7f3fffff39f8bfff6ce7d1ff6ff39fc3efbece7c0db6db387cfdf7dce7b3fffff
  | 3, 11 => 0x403e082081008800000021dc92490086624900021549009008f4208200211000000000000000
  | 3, 12 => 0x7a3fedb6d90fff6db6d423fc9249108ff24924423300000100bb24924402a892401009924024
  | 3, 13 => 0x423fd92593deff3cf3cef7fc9fc9d29ff27927deffc927fd29ff249e7ce7fc9249d29ff24927
  | 3, 14 => 0x423ff9e79108ffa69a4423fd9659108ffe7924423fe9a49108ff65924423ff9279108ffa49a4
  | 3, 15 => 0x427fd9659508ff249240a7df9e79c29f6e79e30a7d79e39c29f4e38e3087c38e38c094441041
  | 4, 0 => 0x4a7fe9a69d28ffa69a6487ef9e79d21fae79e3487e79e39d21f8e38e3482220820929ff65967
  | 4, 1 => 0x29112012108fffc924423fed249108ff6c9244a7ff9e79d29ffe79e74a7f38e38d29ccc30c3
  | 4, 2 => 0x50aeff27f14299fc0fc50222402410aff6c96c423fc924904a77fc9fc12957f03f04211fc0fc
  | 4, 3 => 0x1afd7fe3fc4b55fd0fd0afd3ae3ad29ffff9e752bfff27f14afffc9fc52b77f03f148ffb49b4
  | 4, 4 => 0x5af77fc3fd69fff79f75a3feda6d963f9ff8ff58a67f83f961f8f38f34afffbe7bd0bff6d96d
  | 4, 5 => 0x433fdb6c9108ff24924231dfffc908c66fff002108bffc000c44492005affffe7fd6bffff9ff
  | 4, 6 => 0xb7d3aeb8d8cfffff24633ffffc918ceefff00623fedb49184bbfff24612abffc01808892400
  | 4, 7 => 0x6a3fedb699a5fafffe3692abffe09a1f8f3ce34b7ffbef9d0dff6db652b7dbfff8c8d66fff41
  | 4, 8 => 0x318cfffff08e66fff4813957f4bf00e44492486b7fffff9dadfffffe76b7bbfff0da9fff7de7
  | 4, 9 => 0x723fedb6d1c6bbffffc712abffe41c299fe4fc70222492410eff6db6c423fc92490ce77ffffc
  | 4, 10 => 0x4bfffbefbd0fff6db6d3bfdfffffccf77ffffd0bfd3aebadceffffffc73bffffff1ceffffffc
  | 4, 11 => 0x7bfffffffdeffffffff7bfffffffde9fff7df77a3fedb6d9e7fbfffff79aefffff9e1f8f3cf3
  | 4, 12 => 0x87dddb6db61f4449249861100000216004924885001248021200480488450104106100000000
  | 4, 13 => 0x87d53a4ba61f44c92c987d51a49a7df4f5d75deffb92fd2f7fdd492ffcff312492eff44db6db
  | 4, 14 => 0x87fd1a69a61fc44924987dd3aeba61f44cb2c987dd1a69a61f64eba4987d132c9261f6469a49
  | 4, 15 => 0x8ff132cb2e39f4e38e38dfc3aebae35f0ebae38cfc3ae3ae31f0e38e38c7030c30e308082082
  | 5, 0 => 0x94847f03f250009009087d55b49b61f444924987d13f49261f44d924987d11b49263ff4ebaeb
  | 5, 1 => 0x9ca47f83fa71f0f38f397d57f4bf65f55fd2fd97d1364b665a55fc0fc95847f4bf25351fd0fd
  | 5, 2 => 0xa508bffc0290009240087d99b6d261f44492499ffd7febfe7fc4db2db9cfc7fe3fe73d1ff0ff
  | 5, 3 => 0xad28bffe0ab1f0f3ce3a7d9bffd269f66fff49a7d136d9269c66fff00a588bffd229562fff41
  | 5, 4 => 0xb4847f93f2d0009249087dddb6db61f4449249affdbfffaebfc4db6cbad7cbfff8eb5e2fffc3
  | 5, 5 => 0xbc7c3cf3cedf77ffffdb7ddfffff6df44db6d9b79dfffff2d773ffffdb58cfffff2d422fff90
  | 5, 6 => 0xc67fd9659718ff24924c422000002fff7fffffbff136db6ef7f3fffffbdfcfffffef6b3ffffe
  | 5, 7 => 0xc7ffdb6db71fff6db6dc7fb9b6d271fdd6d26dc7f31249271eff6db6cc73fdb6c931aff6c96c
  | 5, 8 => 0xd63fed26d35299fc0fccffffbefbf3fcccb2cbce7ff9e79f39ffe79e7ce3fe9a69b31f8e38e3
  | 5, 9 => 0xf63fedb6d3d6bbffffce7fffffdb79fccdb649e63fedb49394aafff00d7ffff6ff75fccd92d9
  | 5, 10 => 0xff7ba4fe4ffbdd924fffe7324924ff788db6dbfc2eedb6dbf08892492f7fffffff7dfccdb6d9
  | 5, 11 => 0xfc2e2cb2cbf0a8f3c92fc2234d24bf0a8b2c92fc263c93cbf088d24d2fc262c92cbfe8f9e79e
  | 5, 12 => 0xfc2236924bf088b6492fc7e3cf3cff1c8d34d3fc3e2cb2cbf0c892492fc2e3cf3cbf088d34d2
  | 5, 13 => 0xfcfe7ff3fff3c8db4dbfca67f93fbf299fe4fefca236936bf099b64b6fc2224924bf088fe492
  | 5, 14 => 0xfc2224924bf5faffff3fd7236db4ff4aafff92fd2abffe4bf488db692fc2aadb64bf08892492
  | 5, 15 => 0xfe376d92dbf8cc92492fdfefffffff7c8db6dbfdaefffffbf6bbffffefda236db6bf0bbb6db6
  | 6, 0 => 0xff3336da4bfafffedfefeb336936bf9fff7df7fe7334d34ff8ffb6db6fe3fedb6dbf8eeb6d92
  | 6, 1 => 0xffffffffffffeefffdbfff77fdbfffffcfbefbfff336db6ffeffffffeffb336db6bfcfffffb6
  | 6, 2 => 0x3fffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 785 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 785 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 785 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 785 then wireAt i else 0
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
private theorem z2_c0 : span (Z 2) 19 0 = true := by decide +kernel
private theorem z2_b0 : ∀ i, 0 ≤ i → i < 19 → Z 2 i = true := span_ok z2_c0
private theorem z2 : ∀ i, 0 ≤ i → i < 19 → Z 2 i = true := z2_b0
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
private theorem z3_c2 : span (Z 3) 32 64 = true := by decide +kernel
private theorem z3_b2 : ∀ i, 64 ≤ i → i < 96 → Z 3 i = true := span_ok z3_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c3 : span (Z 3) 32 96 = true := by decide +kernel
private theorem z3_b3 : ∀ i, 96 ≤ i → i < 128 → Z 3 i = true := span_ok z3_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c4 : span (Z 3) 32 128 = true := by decide +kernel
private theorem z3_b4 : ∀ i, 128 ≤ i → i < 160 → Z 3 i = true := span_ok z3_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c5 : span (Z 3) 32 160 = true := by decide +kernel
private theorem z3_b5 : ∀ i, 160 ≤ i → i < 192 → Z 3 i = true := span_ok z3_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c6 : span (Z 3) 32 192 = true := by decide +kernel
private theorem z3_b6 : ∀ i, 192 ≤ i → i < 224 → Z 3 i = true := span_ok z3_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c7 : span (Z 3) 32 224 = true := by decide +kernel
private theorem z3_b7 : ∀ i, 224 ≤ i → i < 256 → Z 3 i = true := span_ok z3_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c8 : span (Z 3) 32 256 = true := by decide +kernel
private theorem z3_b8 : ∀ i, 256 ≤ i → i < 288 → Z 3 i = true := span_ok z3_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c9 : span (Z 3) 26 288 = true := by decide +kernel
private theorem z3_b9 : ∀ i, 288 ≤ i → i < 314 → Z 3 i = true := span_ok z3_c9
private theorem z3_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 3 i = true := range_split z3_b0 z3_b1
private theorem z3_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 3 i = true := range_split z3_b2 z3_b3
private theorem z3_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 3 i = true := range_split z3_b4 z3_b5
private theorem z3_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 3 i = true := range_split z3_b6 z3_b7
private theorem z3_m0_4 : ∀ i, 256 ≤ i → i < 314 → Z 3 i = true := range_split z3_b8 z3_b9
private theorem z3_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 3 i = true := range_split z3_m0_0 z3_m0_1
private theorem z3_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 3 i = true := range_split z3_m0_2 z3_m0_3
private theorem z3_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 3 i = true := range_split z3_m1_0 z3_m1_1
private theorem z3_m3_0 : ∀ i, 0 ≤ i → i < 314 → Z 3 i = true := range_split z3_m2_0 z3_m0_4
private theorem z3 : ∀ i, 0 ≤ i → i < 314 → Z 3 i = true := z3_m3_0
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
private theorem z4_c17 : span (Z 4) 32 544 = true := by decide +kernel
private theorem z4_b17 : ∀ i, 544 ≤ i → i < 576 → Z 4 i = true := span_ok z4_c17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c18 : span (Z 4) 32 576 = true := by decide +kernel
private theorem z4_b18 : ∀ i, 576 ≤ i → i < 608 → Z 4 i = true := span_ok z4_c18
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c19 : span (Z 4) 32 608 = true := by decide +kernel
private theorem z4_b19 : ∀ i, 608 ≤ i → i < 640 → Z 4 i = true := span_ok z4_c19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c20 : span (Z 4) 32 640 = true := by decide +kernel
private theorem z4_b20 : ∀ i, 640 ≤ i → i < 672 → Z 4 i = true := span_ok z4_c20
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c21 : span (Z 4) 32 672 = true := by decide +kernel
private theorem z4_b21 : ∀ i, 672 ≤ i → i < 704 → Z 4 i = true := span_ok z4_c21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c22 : span (Z 4) 32 704 = true := by decide +kernel
private theorem z4_b22 : ∀ i, 704 ≤ i → i < 736 → Z 4 i = true := span_ok z4_c22
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c23 : span (Z 4) 32 736 = true := by decide +kernel
private theorem z4_b23 : ∀ i, 736 ≤ i → i < 768 → Z 4 i = true := span_ok z4_c23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c24 : span (Z 4) 32 768 = true := by decide +kernel
private theorem z4_b24 : ∀ i, 768 ≤ i → i < 800 → Z 4 i = true := span_ok z4_c24
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c25 : span (Z 4) 32 800 = true := by decide +kernel
private theorem z4_b25 : ∀ i, 800 ≤ i → i < 832 → Z 4 i = true := span_ok z4_c25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c26 : span (Z 4) 32 832 = true := by decide +kernel
private theorem z4_b26 : ∀ i, 832 ≤ i → i < 864 → Z 4 i = true := span_ok z4_c26
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c27 : span (Z 4) 32 864 = true := by decide +kernel
private theorem z4_b27 : ∀ i, 864 ≤ i → i < 896 → Z 4 i = true := span_ok z4_c27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c28 : span (Z 4) 32 896 = true := by decide +kernel
private theorem z4_b28 : ∀ i, 896 ≤ i → i < 928 → Z 4 i = true := span_ok z4_c28
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c29 : span (Z 4) 32 928 = true := by decide +kernel
private theorem z4_b29 : ∀ i, 928 ≤ i → i < 960 → Z 4 i = true := span_ok z4_c29
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c30 : span (Z 4) 32 960 = true := by decide +kernel
private theorem z4_b30 : ∀ i, 960 ≤ i → i < 992 → Z 4 i = true := span_ok z4_c30
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c31 : span (Z 4) 32 992 = true := by decide +kernel
private theorem z4_b31 : ∀ i, 992 ≤ i → i < 1024 → Z 4 i = true := span_ok z4_c31
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c32 : span (Z 4) 32 1024 = true := by decide +kernel
private theorem z4_b32 : ∀ i, 1024 ≤ i → i < 1056 → Z 4 i = true := span_ok z4_c32
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c33 : span (Z 4) 32 1056 = true := by decide +kernel
private theorem z4_b33 : ∀ i, 1056 ≤ i → i < 1088 → Z 4 i = true := span_ok z4_c33
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c34 : span (Z 4) 32 1088 = true := by decide +kernel
private theorem z4_b34 : ∀ i, 1088 ≤ i → i < 1120 → Z 4 i = true := span_ok z4_c34
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c35 : span (Z 4) 32 1120 = true := by decide +kernel
private theorem z4_b35 : ∀ i, 1120 ≤ i → i < 1152 → Z 4 i = true := span_ok z4_c35
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c36 : span (Z 4) 32 1152 = true := by decide +kernel
private theorem z4_b36 : ∀ i, 1152 ≤ i → i < 1184 → Z 4 i = true := span_ok z4_c36
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c37 : span (Z 4) 32 1184 = true := by decide +kernel
private theorem z4_b37 : ∀ i, 1184 ≤ i → i < 1216 → Z 4 i = true := span_ok z4_c37
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c38 : span (Z 4) 32 1216 = true := by decide +kernel
private theorem z4_b38 : ∀ i, 1216 ≤ i → i < 1248 → Z 4 i = true := span_ok z4_c38
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c39 : span (Z 4) 32 1248 = true := by decide +kernel
private theorem z4_b39 : ∀ i, 1248 ≤ i → i < 1280 → Z 4 i = true := span_ok z4_c39
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c40 : span (Z 4) 32 1280 = true := by decide +kernel
private theorem z4_b40 : ∀ i, 1280 ≤ i → i < 1312 → Z 4 i = true := span_ok z4_c40
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c41 : span (Z 4) 32 1312 = true := by decide +kernel
private theorem z4_b41 : ∀ i, 1312 ≤ i → i < 1344 → Z 4 i = true := span_ok z4_c41
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c42 : span (Z 4) 31 1344 = true := by decide +kernel
private theorem z4_b42 : ∀ i, 1344 ≤ i → i < 1375 → Z 4 i = true := span_ok z4_c42
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := range_split z4_b0 z4_b1
private theorem z4_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 4 i = true := range_split z4_b2 z4_b3
private theorem z4_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 4 i = true := range_split z4_b4 z4_b5
private theorem z4_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 4 i = true := range_split z4_b6 z4_b7
private theorem z4_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 4 i = true := range_split z4_b8 z4_b9
private theorem z4_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 4 i = true := range_split z4_b10 z4_b11
private theorem z4_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 4 i = true := range_split z4_b12 z4_b13
private theorem z4_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 4 i = true := range_split z4_b14 z4_b15
private theorem z4_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 4 i = true := range_split z4_b16 z4_b17
private theorem z4_m0_9 : ∀ i, 576 ≤ i → i < 640 → Z 4 i = true := range_split z4_b18 z4_b19
private theorem z4_m0_10 : ∀ i, 640 ≤ i → i < 704 → Z 4 i = true := range_split z4_b20 z4_b21
private theorem z4_m0_11 : ∀ i, 704 ≤ i → i < 768 → Z 4 i = true := range_split z4_b22 z4_b23
private theorem z4_m0_12 : ∀ i, 768 ≤ i → i < 832 → Z 4 i = true := range_split z4_b24 z4_b25
private theorem z4_m0_13 : ∀ i, 832 ≤ i → i < 896 → Z 4 i = true := range_split z4_b26 z4_b27
private theorem z4_m0_14 : ∀ i, 896 ≤ i → i < 960 → Z 4 i = true := range_split z4_b28 z4_b29
private theorem z4_m0_15 : ∀ i, 960 ≤ i → i < 1024 → Z 4 i = true := range_split z4_b30 z4_b31
private theorem z4_m0_16 : ∀ i, 1024 ≤ i → i < 1088 → Z 4 i = true := range_split z4_b32 z4_b33
private theorem z4_m0_17 : ∀ i, 1088 ≤ i → i < 1152 → Z 4 i = true := range_split z4_b34 z4_b35
private theorem z4_m0_18 : ∀ i, 1152 ≤ i → i < 1216 → Z 4 i = true := range_split z4_b36 z4_b37
private theorem z4_m0_19 : ∀ i, 1216 ≤ i → i < 1280 → Z 4 i = true := range_split z4_b38 z4_b39
private theorem z4_m0_20 : ∀ i, 1280 ≤ i → i < 1344 → Z 4 i = true := range_split z4_b40 z4_b41
private theorem z4_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 4 i = true := range_split z4_m0_0 z4_m0_1
private theorem z4_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 4 i = true := range_split z4_m0_2 z4_m0_3
private theorem z4_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 4 i = true := range_split z4_m0_4 z4_m0_5
private theorem z4_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 4 i = true := range_split z4_m0_6 z4_m0_7
private theorem z4_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 4 i = true := range_split z4_m0_8 z4_m0_9
private theorem z4_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 4 i = true := range_split z4_m0_10 z4_m0_11
private theorem z4_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 4 i = true := range_split z4_m0_12 z4_m0_13
private theorem z4_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 4 i = true := range_split z4_m0_14 z4_m0_15
private theorem z4_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 4 i = true := range_split z4_m0_16 z4_m0_17
private theorem z4_m1_9 : ∀ i, 1152 ≤ i → i < 1280 → Z 4 i = true := range_split z4_m0_18 z4_m0_19
private theorem z4_m1_10 : ∀ i, 1280 ≤ i → i < 1375 → Z 4 i = true := range_split z4_m0_20 z4_b42
private theorem z4_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 4 i = true := range_split z4_m1_0 z4_m1_1
private theorem z4_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 4 i = true := range_split z4_m1_2 z4_m1_3
private theorem z4_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 4 i = true := range_split z4_m1_4 z4_m1_5
private theorem z4_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 4 i = true := range_split z4_m1_6 z4_m1_7
private theorem z4_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 4 i = true := range_split z4_m1_8 z4_m1_9
private theorem z4_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 4 i = true := range_split z4_m2_0 z4_m2_1
private theorem z4_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 4 i = true := range_split z4_m2_2 z4_m2_3
private theorem z4_m3_2 : ∀ i, 1024 ≤ i → i < 1375 → Z 4 i = true := range_split z4_m2_4 z4_m1_10
private theorem z4_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 4 i = true := range_split z4_m3_0 z4_m3_1
private theorem z4_m5_0 : ∀ i, 0 ≤ i → i < 1375 → Z 4 i = true := range_split z4_m4_0 z4_m3_2
private theorem z4 : ∀ i, 0 ≤ i → i < 1375 → Z 4 i = true := z4_m5_0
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
private theorem z5_c41 : span (Z 5) 32 1312 = true := by decide +kernel
private theorem z5_b41 : ∀ i, 1312 ≤ i → i < 1344 → Z 5 i = true := span_ok z5_c41
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c42 : span (Z 5) 32 1344 = true := by decide +kernel
private theorem z5_b42 : ∀ i, 1344 ≤ i → i < 1376 → Z 5 i = true := span_ok z5_c42
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c43 : span (Z 5) 32 1376 = true := by decide +kernel
private theorem z5_b43 : ∀ i, 1376 ≤ i → i < 1408 → Z 5 i = true := span_ok z5_c43
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c44 : span (Z 5) 32 1408 = true := by decide +kernel
private theorem z5_b44 : ∀ i, 1408 ≤ i → i < 1440 → Z 5 i = true := span_ok z5_c44
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c45 : span (Z 5) 32 1440 = true := by decide +kernel
private theorem z5_b45 : ∀ i, 1440 ≤ i → i < 1472 → Z 5 i = true := span_ok z5_c45
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c46 : span (Z 5) 32 1472 = true := by decide +kernel
private theorem z5_b46 : ∀ i, 1472 ≤ i → i < 1504 → Z 5 i = true := span_ok z5_c46
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c47 : span (Z 5) 32 1504 = true := by decide +kernel
private theorem z5_b47 : ∀ i, 1504 ≤ i → i < 1536 → Z 5 i = true := span_ok z5_c47
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c48 : span (Z 5) 32 1536 = true := by decide +kernel
private theorem z5_b48 : ∀ i, 1536 ≤ i → i < 1568 → Z 5 i = true := span_ok z5_c48
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c49 : span (Z 5) 32 1568 = true := by decide +kernel
private theorem z5_b49 : ∀ i, 1568 ≤ i → i < 1600 → Z 5 i = true := span_ok z5_c49
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c50 : span (Z 5) 32 1600 = true := by decide +kernel
private theorem z5_b50 : ∀ i, 1600 ≤ i → i < 1632 → Z 5 i = true := span_ok z5_c50
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c51 : span (Z 5) 32 1632 = true := by decide +kernel
private theorem z5_b51 : ∀ i, 1632 ≤ i → i < 1664 → Z 5 i = true := span_ok z5_c51
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c52 : span (Z 5) 32 1664 = true := by decide +kernel
private theorem z5_b52 : ∀ i, 1664 ≤ i → i < 1696 → Z 5 i = true := span_ok z5_c52
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c53 : span (Z 5) 32 1696 = true := by decide +kernel
private theorem z5_b53 : ∀ i, 1696 ≤ i → i < 1728 → Z 5 i = true := span_ok z5_c53
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c54 : span (Z 5) 32 1728 = true := by decide +kernel
private theorem z5_b54 : ∀ i, 1728 ≤ i → i < 1760 → Z 5 i = true := span_ok z5_c54
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c55 : span (Z 5) 32 1760 = true := by decide +kernel
private theorem z5_b55 : ∀ i, 1760 ≤ i → i < 1792 → Z 5 i = true := span_ok z5_c55
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c56 : span (Z 5) 32 1792 = true := by decide +kernel
private theorem z5_b56 : ∀ i, 1792 ≤ i → i < 1824 → Z 5 i = true := span_ok z5_c56
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c57 : span (Z 5) 32 1824 = true := by decide +kernel
private theorem z5_b57 : ∀ i, 1824 ≤ i → i < 1856 → Z 5 i = true := span_ok z5_c57
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c58 : span (Z 5) 32 1856 = true := by decide +kernel
private theorem z5_b58 : ∀ i, 1856 ≤ i → i < 1888 → Z 5 i = true := span_ok z5_c58
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c59 : span (Z 5) 32 1888 = true := by decide +kernel
private theorem z5_b59 : ∀ i, 1888 ≤ i → i < 1920 → Z 5 i = true := span_ok z5_c59
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c60 : span (Z 5) 32 1920 = true := by decide +kernel
private theorem z5_b60 : ∀ i, 1920 ≤ i → i < 1952 → Z 5 i = true := span_ok z5_c60
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c61 : span (Z 5) 32 1952 = true := by decide +kernel
private theorem z5_b61 : ∀ i, 1952 ≤ i → i < 1984 → Z 5 i = true := span_ok z5_c61
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c62 : span (Z 5) 2 1984 = true := by decide +kernel
private theorem z5_b62 : ∀ i, 1984 ≤ i → i < 1986 → Z 5 i = true := span_ok z5_c62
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
private theorem z5_m0_20 : ∀ i, 1280 ≤ i → i < 1344 → Z 5 i = true := range_split z5_b40 z5_b41
private theorem z5_m0_21 : ∀ i, 1344 ≤ i → i < 1408 → Z 5 i = true := range_split z5_b42 z5_b43
private theorem z5_m0_22 : ∀ i, 1408 ≤ i → i < 1472 → Z 5 i = true := range_split z5_b44 z5_b45
private theorem z5_m0_23 : ∀ i, 1472 ≤ i → i < 1536 → Z 5 i = true := range_split z5_b46 z5_b47
private theorem z5_m0_24 : ∀ i, 1536 ≤ i → i < 1600 → Z 5 i = true := range_split z5_b48 z5_b49
private theorem z5_m0_25 : ∀ i, 1600 ≤ i → i < 1664 → Z 5 i = true := range_split z5_b50 z5_b51
private theorem z5_m0_26 : ∀ i, 1664 ≤ i → i < 1728 → Z 5 i = true := range_split z5_b52 z5_b53
private theorem z5_m0_27 : ∀ i, 1728 ≤ i → i < 1792 → Z 5 i = true := range_split z5_b54 z5_b55
private theorem z5_m0_28 : ∀ i, 1792 ≤ i → i < 1856 → Z 5 i = true := range_split z5_b56 z5_b57
private theorem z5_m0_29 : ∀ i, 1856 ≤ i → i < 1920 → Z 5 i = true := range_split z5_b58 z5_b59
private theorem z5_m0_30 : ∀ i, 1920 ≤ i → i < 1984 → Z 5 i = true := range_split z5_b60 z5_b61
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
private theorem z5_m1_10 : ∀ i, 1280 ≤ i → i < 1408 → Z 5 i = true := range_split z5_m0_20 z5_m0_21
private theorem z5_m1_11 : ∀ i, 1408 ≤ i → i < 1536 → Z 5 i = true := range_split z5_m0_22 z5_m0_23
private theorem z5_m1_12 : ∀ i, 1536 ≤ i → i < 1664 → Z 5 i = true := range_split z5_m0_24 z5_m0_25
private theorem z5_m1_13 : ∀ i, 1664 ≤ i → i < 1792 → Z 5 i = true := range_split z5_m0_26 z5_m0_27
private theorem z5_m1_14 : ∀ i, 1792 ≤ i → i < 1920 → Z 5 i = true := range_split z5_m0_28 z5_m0_29
private theorem z5_m1_15 : ∀ i, 1920 ≤ i → i < 1986 → Z 5 i = true := range_split z5_m0_30 z5_b62
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 5 i = true := range_split z5_m1_4 z5_m1_5
private theorem z5_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m1_6 z5_m1_7
private theorem z5_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 5 i = true := range_split z5_m1_8 z5_m1_9
private theorem z5_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 5 i = true := range_split z5_m1_10 z5_m1_11
private theorem z5_m2_6 : ∀ i, 1536 ≤ i → i < 1792 → Z 5 i = true := range_split z5_m1_12 z5_m1_13
private theorem z5_m2_7 : ∀ i, 1792 ≤ i → i < 1986 → Z 5 i = true := range_split z5_m1_14 z5_m1_15
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m2_2 z5_m2_3
private theorem z5_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 5 i = true := range_split z5_m2_4 z5_m2_5
private theorem z5_m3_3 : ∀ i, 1536 ≤ i → i < 1986 → Z 5 i = true := range_split z5_m2_6 z5_m2_7
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m3_0 z5_m3_1
private theorem z5_m4_1 : ∀ i, 1024 ≤ i → i < 1986 → Z 5 i = true := range_split z5_m3_2 z5_m3_3
private theorem z5_m5_0 : ∀ i, 0 ≤ i → i < 1986 → Z 5 i = true := range_split z5_m4_0 z5_m4_1
private theorem z5 : ∀ i, 0 ≤ i → i < 1986 → Z 5 i = true := z5_m5_0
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
private theorem z6_c22 : span (Z 6) 32 704 = true := by decide +kernel
private theorem z6_b22 : ∀ i, 704 ≤ i → i < 736 → Z 6 i = true := span_ok z6_c22
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c23 : span (Z 6) 32 736 = true := by decide +kernel
private theorem z6_b23 : ∀ i, 736 ≤ i → i < 768 → Z 6 i = true := span_ok z6_c23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c24 : span (Z 6) 32 768 = true := by decide +kernel
private theorem z6_b24 : ∀ i, 768 ≤ i → i < 800 → Z 6 i = true := span_ok z6_c24
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c25 : span (Z 6) 22 800 = true := by decide +kernel
private theorem z6_b25 : ∀ i, 800 ≤ i → i < 822 → Z 6 i = true := span_ok z6_c25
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
private theorem z6_m0_11 : ∀ i, 704 ≤ i → i < 768 → Z 6 i = true := range_split z6_b22 z6_b23
private theorem z6_m0_12 : ∀ i, 768 ≤ i → i < 822 → Z 6 i = true := range_split z6_b24 z6_b25
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 822 → Z 6 i = true := range_split z6_m2_2 z6_m0_12
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 822 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6 : ∀ i, 0 ≤ i → i < 822 → Z 6 i = true := z6_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c0 : span (Z 7) 32 0 = true := by decide +kernel
private theorem z7_b0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok z7_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c1 : span (Z 7) 17 32 = true := by decide +kernel
private theorem z7_b1 : ∀ i, 32 ≤ i → i < 49 → Z 7 i = true := span_ok z7_c1
private theorem z7_m0_0 : ∀ i, 0 ≤ i → i < 49 → Z 7 i = true := range_split z7_b0 z7_b1
private theorem z7 : ∀ i, 0 ≤ i → i < 49 → Z 7 i = true := z7_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744069414517760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414517760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744069414517760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 9 hT6 (by unfold IsConst; decide) low_full

end Six
namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [13, 8]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [6, 15]⟩], 16⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427473177600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩

theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427473177600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 10 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427473177600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have dep : ∃ x : Fin 7 → Bool, (fun x : Fin 7 → Bool => (340282366920938463463374607427473177600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ (fun x : Fin 7 → Bool => (340282366920938463463374607427473177600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x :=
    ⟨fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340282366920938463463374607427473177600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y false) ≠ (fun x : Fin 7 → Bool => (340282366920938463463374607427473177600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y' false) :=
    ⟨fun i => (10 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_109262__k10.GateElim.gate_elim 6 (fun x : Fin 7 → Bool => (340282366920938463463374607427473177600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) false u dep nc hu
  have heq : (fun y : Fin 6 → Bool => (fun x : Fin 7 → Bool => (340282366920938463463374607427473177600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y false)) = (fun x : Fin 6 → Bool => (18446744069414517760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340282366920938463463374607427473177600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc z false) = (fun x : Fin 6 → Bool => (18446744069414517760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_109262__k10.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_109262__k10

theorem PEqualNP.Outside.V_meta_109262__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427473177600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427473177600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109262__k10.Seven.upper, PEqualNP.Outside.V_meta_109262__k10.Seven.lower⟩
