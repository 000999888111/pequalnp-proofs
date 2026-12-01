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

namespace PEqualNP.Outside.V_meta_107320__k10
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
def goal_63 : Nat := 0xfff0fee0fee00000fff0fee0fee00000fff0fee0fee00000fff0fee0fee00000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(5, 21), (5, 37), (6, 22), (6, 38), (7, 23), (7, 39), (9, 25), (9, 41), (10, 26), (10, 42), (11, 27), (11, 43), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (17, 21), (17, 25), (18, 22), (18, 26), (19, 23), (19, 27), (20, 21), (20, 22), (20, 28), (20, 52), (24, 25), (24, 26), (24, 28), (24, 56), (33, 37), (33, 41), (34, 38), (34, 42), (35, 39), (35, 43), (36, 37), (36, 38), (36, 44), (36, 52), (40, 41), (40, 42), (40, 44), (40, 56), (48, 52), (48, 56), (49, 53), (49, 57), (50, 54), (50, 58), (51, 55), (51, 59)]
def r1sG : List Nat := [5, 5, 6, 6, 7, 7, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 17, 17, 18, 18, 19, 19, 20, 20, 20, 20, 24, 24, 24, 24, 33, 33, 34, 34, 35, 35, 36, 36, 36, 36, 40, 40, 40, 40, 48, 48, 49, 49, 50, 50, 51, 51]
def r2sG : List Nat := [21, 37, 22, 38, 23, 39, 25, 41, 26, 42, 27, 43, 28, 44, 29, 45, 30, 46, 31, 47, 21, 25, 22, 26, 23, 27, 21, 22, 28, 52, 25, 26, 28, 56, 37, 41, 38, 42, 39, 43, 37, 38, 44, 52, 41, 42, 44, 56, 52, 56, 53, 57, 54, 58, 55, 59]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 6
  | 3 => 28
  | 4 => 344
  | 5 => 916
  | 6 => 584
  | 7 => 46
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe7c7a665b79fc8535bb91d143a33dc47227d9f2f1e2ae55d
  | 3, 0 => 0xe9331e39dcf2daddd283849ad04e6179cabe7db2c9350416c8eddc2bc4bb898cc40a6a58c346972eb4cf2592aeb586c8ae2e8a4ea285298b8d3045fb8d1bbd2c884e965a83a30c9483191e1976b30f5958267726537b2e8253764f4f47d0b1b939f0caef38d7ce7918c535b810f57477
  | 4, 0 => 0x2be046de2b4f4d3b2a8ac50f29738aeb28f7235b28e93e8d28e80a1e2858a9ad281d3d7f24fa106124c4385c24bb4cc424aca9242439ab3c2393acae2193e587212ac5b321153758209bbbb71fcacef91f171fa51d33eaec1d0b77881add849d1a9d6fcc1a85aaba19e0820c19dab089198a821c17eb9cc217bd65e31790db0015726ef0150c9b6915067a49136f256d135a33be12415d7512173abb114ec51910db2c980f8d9c1d0f5f35b20f582fd00f4aacb00eed5eec0b8a882e0a67153f091ceacc07eec8e407891e07076ed10806c4b7fd062591a405af934e05587605041a3b0403074d5402f111da0254576e01aed2740179b040011eb20d00846577
  | 4, 1 => 0x64d14bca5f4e0d8d5f122ddf5d67afe55ca6637f5a67fcab59ea02a659d3ac5559787d9658d68124589cb62f5855a3f958387ed7582677265813c17057c0724054bf2e7d53d1000253c1e5f15343f23b51b794a650d8cf01502502474f0dc0e84ef7752f4df3f8ee4d9d55ed4c8a7f5d4c5789c04b38dcca49cca10647dd07a947473136473f8b6a46e23d3d45ce4ade452bf24d44dc542c440e581f439b30ad428bcec1412dda1e4027610a3f6c73553eb92bb93cd5b44f3b45ff923aa1d5bc3a16e1763824e4ea38171a4f37f33cc936cce9213608946e3559bc3233c69e4233334ae1330fcaf632c20b6f3108df82308ce84e2cc81c7e2cb01b1f2c364419
  | 4, 2 => 0x8c569e9c8adb9b868a9ddecd8a990f0c89e9281589dd356c899d165b8945cce288c18c1788a6701687437521871d58e3861f9482860699af85ddfa50855a0dac83ac1cfc8329734b805f74707f5f1e237f1313787dd60b4b7d645ac87d49836d7c5685af7c3759407c247a6b7b2f37a77a24665a79bdbfa478ce410c78b65f2177d79b6176b30f597680b2457536811774f355c274e4dc2e7415da4472fabdda7208f1f970893ac67073c1fe6f9c5fba6f7e805a6eb5be896c2879cc6bebd2d86bb11aa46aee5a426acd82ca69d55dcc69d3048e698d2ca86986d1c768fa87d268c2d61f68bb288f68945529674e1a78674b15c5673aba4265c88ecb65bb1f2c
  | 4, 3 => 0xc158c1fac142327dc115dbb2be1c1938be194c7fbd40b63ebb440694b94cbfbab864fdfbb6588084b5b5feadb5a89f8cb53986d0b28c165fb28a3cbbb0f4af25b06bd50fb06babbdb02940f8afd141bcaf3332adaefcd9adadcc52bdad109d2bac62cd8fab9f27d7ab71cb59ab45d6c8a9ab897aa933c056a7b38b2ba646f730a5ddd013a32a2a15a2c2497ca28170bfa06044f29f6930ad9f59450e9dee38ee9ddb5ad69d20f70f9c96d86b9c2824539ba187c69b30e69d9782ebfd976c9ffa95c303609593b9e09484d8e09458cf0293e78f9092f3a12f92833fbf92120d6091b26c6f91b10e5f902d923f900e52248fc3c2688f5a9b4b8df3de1f8d3a7344
  | 4, 4 => 0xe714327ae7019790e5c76fbfe57bfc44e43a9927e42fea0ce20ab5cee1e6fc86e136cd0be0d058eae0a6e5c2df14a973dea9b76fde9c9c8edb41e18dda7a7d3dda55f6b8d9ab1b01d965cc71d8fd1f82d8c223f5d7a09b3dd70767a3d6f1962ed682eb98d646a90ad6415120d5ced8a4d5cc311ed5a76500d591be84d5464ea1d4b334a8d4221bfcd283849ad1b662e6d1740b4fd0a4047bd05c9a7dd04e6179cf618a00cf4401c3cef8c77ccdf227decdce13b7cd684a45cd560181cd0cdaaccb67cd4dcb30ca47caf38a42ca88019fca0a2b13c9350416c90d7183c8c74b52c8044202c7b33e3ac7a76b5ec794bf4ec683540bc4bb898cc4a79da0c395c8a3
  | 4, 5 => 0xffdbe22ffd0724eefcebf0a5fc3b77cffc3b5ab1fb66d982faec2900f8f12b18f7e9dc5bf69aee1ff6940331f62c2d52f5f63b52f52fd9aaf2db0d1df1d3f719f1c51655f091f9eeee576a0aec295a82ea887f32e9b3a589e96ddbfae7398914
  | 5, 0 => 0x116e90471162bd6b1112772f10e1b16d10b4450410a964f91094c6c3106adeb6105b8025103ea61810306e620fb221f80f37f1ba0f093a8b0ee701980ee4c90c0eb797cf0e842a880e62efad0cfb57fe0ce8d9c20ce0e7820ca154640bdc7fa30b845d9d0a67153f0a1ff9d00a1f10470a1e6f4a0989a6b00900ea4a088fc13e0883171b0854beec08464833082aa6b307d8baba07856f10076ed108076544d3073d06f2070d108606fc084b06f9162106bdf7ef06aa83e806859ddc055c00da053de0eb04acf97404a2b7d3045dd3cc041a3b040413b4fd0413870c0300d05102b0cb4f0270f0a7024b661801f5d5e300d31b47007f68e7003b41460037c2b0
  | 5, 1 => 0x224712a0221dc49d22094a8b21ad4121215bed4a214f1357212ac5b320f75b5a20f6fdc920ee334f20bed2b120428baf203cf2842012dee12001fb171ffca32d1fd42bf01f87832b1f75dcc81f01a0ae1d7f3d131d7078ef1c8a61981c827abb1c5e45b51b88b9dd1a85aaba1a697de21a5f568819ffae0b19c2bfe619807552191cdc0d18ff53d017febdff17f3474717805254177a12b4173a1fc517239c5216f4bd9116d21b3716c82cb916ade642169e361f169cf49215ec7f3215e7266115dd518d15c7d8c515231f5a14ea855a14d9ca7014b3dabc144353ac139bfebd135ab4b5133dc03b12e25bb912e1e07c12a2e18d128e153d12415d75117c6c9f
  | 5, 2 => 0x33c69e42338ce9aa3383f744336ef79633334ae133292e073317e3ce3315412c32b55ace32931cd83257749e31f96855317fab923174cb8a312679f530cf848730cbe07c3082e2d3305a5ddd3058c0652f8040142f323d9e2f2a78ea2e81f2c72e0d17b62df5eb342d77f2592d5acd8c2d2179d62c41f61f2be9b8532bd43f8b2bc607db2ba24e932b7395ee2b0ee77d2abb43152a97bfe12a5e4fbe29b13d062986c81e291e187f29136dc0286fe8c12858a9ad2857ee9b28525c1a284744fa281d3d7f2806c1a427e2d517278c8ba3272c99c126c1dae0262c23dc25e2689324f23b8224aca924241148c52393acae23714564235d449522b8718f227d7602
  | 5, 3 => 0x476d4b82473f8b6a46e23d3d46c276fb466e751a4651017e45f6acbe45aa01d445849e59455665ca44d3bb3144a77b0d43d9018d436fa9b6433b7a234271953f426e31ad4225835b41a393f941a338c2417553e0413998344114ea4140d85b2b40af250440a2849a4074900e3ffc979e3fdfb5703fb1f4b13fa14d473f658c073eeb2bb73cd498913c998df33c0eb80e3bc7d2223b7827413b616c933b1789a53af8e8843aef28523aee34a93ae911df3ae7d0a73ae393553a947d8d3a3ec4f93a362ae53a1201cd3a0d2d5f39f7657e39d5d0ac38ca47683882791f3824e4ea3812bc1736a75b373692e3203650b6d6361bb3a535adb6fc351d18493460a2d1
  | 5, 4 => 0x58cc3dc558a952bb5886c890586d6b115841d02f57981f095743a3bd56f7c4d656d28a06569a469a5626acf655ecdc97559cf362558c69a555203926550758cb54c6fa2254bf2e7d546fa0ed5412ab5253ea0d6b530e998452d83cd9529fba645290449e5257248351fdf42c51aa1af1518c985250fd65c150d2440450800a0a502502474fe6b6ea4fbb12c84fa0289b4f8e79ec4f77bb1e4f05ade74ef7752f4ea95e284dd43a164da31faa4d9404604d1c1b924ce7223f4c90df3d4c422ef44c0777b84b9a50bd4b6b2a514b6a24814b3e30e04b3c5ae14b35336e4b0e66dc4ad83fdc4a6883bb4a1d127b49f22c5e49cca106494b8cf448ee2f9648cf0f1c
  | 5, 5 => 0x6e769ed16e67fb316e34e1f06d8fec2b6bdd55766b40bb4f6ae617c06ae2d1656aa59c146a7b3a856a2cb86969d3048e68d3848068bb288f68218c6c67b8c618679aee0e66ef3cf96663650c6654e5d365edf46965c88ecb6502e70864d14bca6458c1d9642654726403955063c71e9c639bd419638d3de96269df1162697a54624a6bf462167bf361f2a93861c634c6619b7ecf610f3f5c60fcd2e2608975ba600baa4f600ac4475f9c3d365f7e42475f634dc05f5243e45e5dcc0f5e5a3ae25df0df425dc0b3195dba53a35d3462a05d2a777a5bfcaf825b8cab0a5b5180e65b2aafd55b1c856a5adff01e599f16e6598f40cb597fed665948ee2a591381dd
  | 5, 6 => 0x83c726c483b2c971825fcbe281f8d22381e036f7818f83b581694c8881386302811c9b5980f33087803226f5800b503b7f6bc54d7f64d16b7f02f22a7eff31c87dc26e057d92c6597d81f04f7d7559a37d5801f07c0d23d87c0129ff7b8c09027b10ef017ac4318f7995a4537928344578b0297e785bace47845aa9b77e7b0be77d79b6177bc3d627763c6a876d5ebe576836e8b766b6d2c7636d3ad7630cf6775f19626750a9f4874f355c27404e46b73f8924373ce6cb2737be103736c96ae7362fa85731547b1727fe44a727230fc72600510722b69717213fbba71c4d2a971642a3970e8ab1970be493a7094df4c701275936fde726c6f9d1de26f7e805a
  | 5, 7 => 0x94947bb794649efa945f04c89445a31494279a9f9405251793ff338893984f599387f31392eefa8692aa26149282c7b69271bf4691f1649d91d1ef2c919859b6917e44869141237990fcb8e990fadd77900e52248fc3c2688f6eaea38f5a9b4b8f2514528ef934e88ee7445a8e24b6c48e03bf888dc9aa2c8d827fa68cc7d2b48cc5fc1c8c6f8f308c6bdf208c17a3398bcca44d8b8670258b4b25398b263dd18ae92c2b8ae4e4b78a0d662289e2b31789867d52891f5a3588a54dd58897308288747dc6885bc45488418f1a87bb5834878a07b985f012f585a6dfa285972e5d8587a68e8558e5ff8536cce685266f5f84eb2ff984d4a58183dbee6383d23383
  | 5, 8 => 0xa4bd820da491c302a47080cba4234eb8a405b46ea3c564fca38efe62a37fa95fa2f7c798a2cbfee0a2c2497ca258083ca210f606a17bc44da174d95fa1226c62a07da0d4a01af7619fd1d4cb9f4e51a19f3d0c1d9f28829d9ed8210b9eb5cfe19e7a808a9e0728c79dee38ee9d961f619d8c520f9d7d37fe9cc6615d9c8f88b89c64f7779c2b36049c0d54c89c03bd259b3834b99b0058059af1a6d19ab61b029a9316049a6f9d9099e054549979738a996f2f4d9941429c98c2252c987a046798636bbf98594b8497af4afb97620dce9758a7fa974c2a1a9716d45f970ee74596cdb80d969ade589593b9e0952f0602952d84f894f42ed794a0a44b949861fc
  | 5, 9 => 0xb7177cb5b7040821b5a89f8cb5a724e5b547eb6db51444fbb5058be7b4fdb552b4e42c5fb4a9ac4fb48fef3cb41ceda0b38e569bb367b997b3487eb5b33c7d7db321e34fb2cad819b24fa736b2240c85b19c4d5cb0e408f7b063891cb057b1efb04713a1b043c4f8b01d5eb6afe7dc87af606eeeaf35fc04af14b8dfae8c9dd7ae1a0d34add09876adb1b80dace77e6dac7324b9ac62cd8fac425f7eab45d6c8aacff31eaa0b27dba9e9dfe3a9348e2ea903b9cba8d7a505a8860ce2a86ccb6ba86b4551a85cfc8da77e123fa7465b91a72ab8daa720c412a712740ea6d91a4fa68fadf3a68f083fa675d4e4a6478dcca5de2fb5a5ccff2ea5cab584a500f4f5
  | 5, 10 => 0xc896380dc8951560c83637e1c801446dc7f3b449c7c519e1c7af3e81c7a76919c7530b09c71c2625c6f8458ac6d21beec6c34accc6b88296c6a9041ac683540bc60715a0c5938cacc50fd29fc4f8b4ddc4bce472c4684ca5c4573584c4310020c395c8a3c38f6332c341454ac2f71cb6c2b25f50c263bbf3c20278d9c19962dac183ea12c0a8c041c088d1e1c003e921bfd040cabf8b158dbf8278e6bf17dff2bf0941aabee3e1bebeaea7cfbea02e3bbe251f1ebe0f36eabdcb9d46bd40b63ebd2233a3bcd035f3bcc6e9c0bca2df68bc42098bbc2a6125badbcd1abaa33badba544cd8ba0da37eb9829e9cb91faa85b8d98466b88b60e6b7e9bb8ab78872f4
  | 5, 11 => 0xda52e58cd9ecb7c5d9e9be6fd9e8e44cd9c9a431d8c924fbd8b11a7ed8af0c8ed7beaccdd7af302cd7a7ff4bd7091c67d6c76f17d6c66b00d6a68302d6871de9d681da97d62dfe99d62a9b16d617b895d5f18e7cd531dc97d48eede0d46b393dd4221bfcd40922fdd3db3681d3988779d369c5ffd350b339d3397fdbd3011eefd2fe13add1f93d7fd1f07087d103f68dd0fec72ed0fd980cd0d10b43cf8d7f52cf7e45baceef3b3ece9abd74cdb29d5acd02d997ccee41b1cc0b9be1cbf93cb1cbdf713acbcb2035cb222afccafefe2acabd5f0acab28baeca28ab72ca118b63c9f908a1c9bf36f0c95da465c90bced1c8f9af64c8d6c0e0c8ce6585c8a4b566
  | 5, 12 => 0xea58f01aea18acbfea1769f3ea1491f6e9eff5dce9c08290e9b3a589e9814875e970e734e90e92ede8d128a0e8863f7ee87c7247e7d46da2e7bcde6ae79a75afe7250ec4e6dc491ce6d20089e6a3e1f4e6742d63e63bd0bee5bf5f27e58a3785e55cd9d3e54b2cabe4ab34e7e425ee49e35a60bbe3451700e305bb18e2bf38f0e1ed99ffe1e6fc86e1a55fc4e19ee6d7e1971ddfe17507c2e136cd0be11ef245e0f0fd7ae0d52f85e0b4b003dfebb1c3dfde4527dfb2d70adf8e6396df7f6183df3e982ddf076dcfdefb1a20dea77470de890361de3924a1de14210fddc8565add09404ddb6c606cdb23374cda9d7548da80909dda6c1550da61fc46da55f6b8
  | 5, 13 => 0xfb9f9078fb05d875faec2900fac1ce00fab00132fa667169f9d84b5df9c84bc8f9bf80b7f9ba6bfdf95d7ec7f95285f0f91bf32bf884ccacf7b07101f7142d35f70f7feff6e61aa1f6d32e34f6cbef38f69aee1ff6940331f61e1f9cf5d4f9ecf5d240b5f58488e9f55b3fc5f55a79e4f54d9ea7f50128d5f4ad7734f47beec4f44a1176f3521ca4f32330cff2ef1263f2cc031ff2206198f20eb813f1f93bbbf1c3136bf18fefa8f12f73a6f10f06fef0b9d819f04cd8f9f0310809f006a9ecf002493defeca372efe54278ef992220ef924ed6ef5b5839ef4cfadbef4a3ae5ef37de27ef324156eeafbebbee4595b0ed6d0efeed6b54d6ece57c22eb873186
  | 5, 14 => 0xffeae9d9ffacf1c7ffa004abff7150baff6b3f2fff63f199ff549f7cff37de0cfe954d16fe8c1ab1fe2cbfc3fe11f7aefe08e54afdcd9111fdc28486fdae5dfbfd2716bcfcebf0a5fccee7e3fc7258b5
  | 6, 0 => 0x1fe5ed231fd30aa21face0891f75dcc81f2268931e268b4a1dc4750a1d96888e1cbeb3591babc2941abf489a1ab8ea191a8c5d5019ffae0b173a1fc516f4bd9116be2ba416a993be15ec7f3214ba503713b45aae137a88fd1318f67212e1e07c12518a1a11f189ee11bc967a11806bee1162bb261135bc0111228fcc110e5d16108d6dfb107e9cd91073d4a310645627103ea6180f1d4f220ee46b7e0e239eb20cfc97570cf752210cb26ec30c6db15d0c1f0e000bdda9100bdc7fa30bbdcae60a5f18750a4423ee08a9cc26089f33cb07ca88f706fc084b068b880005fd5b98053de0eb04971f27040f9ee5030a85b50143c50100d2cec200bf5a2e006d3fd3
  | 6, 1 => 0x3692e3203542839334ee3c5033cfe40333ab47e9337bd49d3317e3ce328c7aad3237c454317830773155c7bc30d0e92330cbe07c308d52963058c065302f7f702ff722cb2f7ab1342f2a78ea2e5ce8c32d15b2c82c7a8afd2c224c902be9b8532b832bec2b60b1d12b5a38e42b3059cf2ada44522aac4f872a9081922a70021029c0cf4729a703d029999734293ab39028f9ea3a28b66c2d28562fd12844556e27f476ae2783a8672769a8962710a2c326e78aef26c4925a25f1c52f24de89592458c7552427675d241d4e53241148c5233e2fb22335a38b22847708224712a0216e0155216351582151742e20c46e742061d50f20426ff6203d2ca42012dee1
  | 6, 2 => 0x4a3abaf44a1de24b49f6935349f314bd49cca10649a63be64926913c490ff18948f3301948509f2348476cbe47fb653f47cd49bb4769b00846e4935346e268c9468a39f0467a5793455ae28544a77b0d445a49b84421c37643839dd5437ad2c44318d0d442fdbfc542d7453842401eb941b38e9741a393f9416bc30e413998344114ea4140cf7f4240cad1fc40a16cae3faa0f863f904bf93f3fdaf63f39a0f53f08f0b43f0870cd3ee009b63e3740d13e1787fc3e0563833c87552c3bca0a203bb48dc83b4b41b53ae7d0a73aca590b3a90ed8d3a1201cd39a0948539084ce83907abd038ed93633882791f3800e7bd37f376e33747a33c3728610b3726a6e3
  | 6, 3 => 0x69312ed568d38480672bcafc6654e5d36645b3a565440bea648dba396424cfef6403955062167bf361ae9954613ba461613564c160fcd2e260f571d260e091e0608d6d446059882c6058469f5fa7d13f5f7e42475f7664e15f634dc05ea5d7675e3d3ec55e099f4d5d1606c25cf912485c9d32895c5e339a5c49674a5bfcaf825bde174d5bc4df255b1c856a5acdc93c5a9fccc95a2630c359fe078c598f40cb58f343c758c48c9857eef7d656b6aa0b56a42bcf5597d1b0558c69a554ebfe0954d31b0054ba759953d9c157534c1b7f51940cc750c8629350b4682e507949fc5040efe94dacd50e4c2c42b44c06b8254bc5b85b4b0e66dc4a9d762e4a5318cb
  | 6, 4 => 0x88a54dd5868fea9e8654e00085f012f58583242f8533794e851cbea084b43a9184a986b684941f588438049883cd53da83a9fb298285997581e9f29581e036f78115ff06804e352d800c08e37fb4639d7ed86a567d81f04f7d7559a37d483bb77c88d2687c70acdb7c4e6ee57c45ad7e7c12c6ab7b3afd9f7b301d977b10ef017aee79cd7ae1cc027a3e34e0793b922178ed8fab78e5caf778247a4177c869c37778a69a7733446677161f99762b060775a50a60758f9198732067517213fbba720dae277202970771b2f21c7189da487147ddb06fde726c6e67fb316dd7f2e46d2c97716c1b06786bdd55766bd916aa6ae617c06a7a24be6a154a5669c4b7ec
  | 6, 5 => 0xa228bd1ea1e21acea1781f09a1537116a05598a79fa82ea49f5cc4f29f58456f9f47bbb29f3d0c1d9e7a808a9dcdfd5f9cc9eb919c03bd259ab8b7ce9a5088a29a14481b99e0545499a208f79979738a9949cbf999330d2b98c0fff4978f8c2396d76d9f96d169f596a2744c966807b495fd810195267c5e94f982ed94f7acee94f5682494f0857b94c9b8e9945f04c894279a9f93ff338893d864889387f31393566aa39306df01929db498911ca6ec90fadd77900c538b8f68ffbf8ee8e5178e2d73338da00f1e8c60d3658c55ddf08c2ce74c8c2983ba8c283f288b5ee6068b5e8acf8af4ea418a5dd6a78a0d662289dbf04e89b7e9ab899b077d896d46be
  | 6, 6 => 0xc21af5f3c216fef1c200fca8c13b59b7c11f18b5c0cd5560c0913df2c0579f48c003e921bfbcc91cbf8b44f0bee3e1bebdc2b6aabdc03678bdb3e450bd27e8bbbd1e4c92bcd099bebc2d8309bc1b571dbbe6bb7ebb8024b6bb1d02e4b9cdc7a0b9586fefb8bf053ab7f033fdb74b3e38b74203acb6bd55d1b5caf07ab4fc0d5cb4368c92b38e569bb17d5d6cb0e408f7b01eb719b01037e0afa94676af2e2725aebe3915ae8c9dd7adbee75dabd1ce00abadfb45ab4cedb1aaca9169aab824efaa18b43aaa0b27dba9578f43a9399454a86b4551a6efb4ada68066a6a547fd17a50cd2f3a4a056e5a49b422ba33b3f73a2cbfee0a291472fa264a4c8a2421a9d
  | 6, 7 => 0xe2bf38f0e27d7739e2355674e1933521e17507c2e173b94ee1077c27defb1a20deee27ecde00f521ddf8b9fcdde2ecacddba8595ddb835e9ddb3e078dd53a166dcaa4c93dc657821dc2d1153dbacb6aadb4f75d6db399693dab80af6da0b4f18d9c9a431d8e0665fd8d80e0bd8c924fbd8b486f5d8af0c8ed7091c67d6ca8e81d6814e29d62ae13dd541c232d5067746d4a036c4d3c8b82fd1fce127d1f93d7fd14559c6cfab6502cf14380cce5e7691cd974070cc35c40ccb222afccaf3b50fcaae8294ca56b2f6c927175ac9202378c74e1866c730abb0c71353fdc6d21beec6a9041ac6936ca8c5622e4dc5475b0fc4cc410ec4421c25c2f71cb6c25502c8
  | 6, 8 => 0xfa9f5b04fa0265aef9bf80b7f9ba6bfdf9b7fa5ff91bc0fbf8d00aecf7d55f41f7b07101f78bea83f76d0a1af6a2d07af62e76c6f5ef3d0af50128d5f4ad7734f48b452bf47beec4f4662174f43dba5df2efe03bf2bf0bd8f226975ef2184e9af101ad9ef0e60ae7f0cdc61bf04a5a4cf03126f1f002dfd9ef9981c2ef860791ee4d150fee2bd2d8ed80b709ec8750edec846a27ec1a6e62eb873186eaddbe6fea4becf7ea18acbfea1491f6e98d26d8e909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e7c27ad4e7bcde6ae6cbbc2ce6a3e1f4e64adac5e63bd0bee62e99cae5e68811e5c8a6d5e5bf0f32e4f2d7fbe4bbaa12e4716d0fe3451700e334c597
  | 6, 9 => 0xff7b92f2ff63f199ff37de0cfcf7cf8afc4243fafbdf5e92fb9f9078fb579f69
  | 7, 0 => 0xfa9f5b04f4ad7734f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaa0b27dba93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe0949cca106455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 8, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000000000000011111111000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 1 => 0x11110000111100000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000eeeeeeee
  | 0, 2 => 0xeeeeeeeeeeee0000000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaa0000aaaa00000000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000333300003333
  | 0, 3 => 0x330033003300330000000000000000000000000000000000000000000000000011001100110011000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f00000f0f0
  | 0, 4 => 0xff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa00aa00aa00aa0000000000000000000000000000000000000000000000000055005500550055
  | 0, 5 => 0xc0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a00000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000010101010101010100000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ff00ffffffffff
  | 0, 6 => 0xf0f0f0fffffffff0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000eee0eee0eee0eee0000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc
  | 0, 7 => 0x111111110000000000000000000000000000000000000000000000000000000011110000ffff00000000000000000000000000000000000000000000000000001111000011110000000000000000000000000000000000000000000000000000110011001100110000000000000000000000000000000000000000000000000010f010f010f010f000000000000000000000000000000000000000000000000010101010101010100000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000f0fffff0f0fffff
  | 0, 8 => 0x22222222222222220000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f0000000000000000000000000000000000000000000000001f001f001f001f0000000000000000000000000000000000000000000000000011ff11ff11ff11ff0000000000000000000000000000000000000000000000001111ffff1111ffff0000000000000000000000000000000000000000000000001111ffff0000000000000000000000000000000000000000000000000000000011111111ffffffff0000000000000000000000000000000000000000000000001111111111111111
  | 0, 9 => 0x3333000033330000000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000030f030f030f030f000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000002a2a2a2a2a2a2a2a00000000000000000000000000000000000000000000000022aa22aa22aa22aa0000000000000000000000000000000000000000000000002222aaaa2222aaaa00000000000000000000000000000000000000000000000022222222aaaaaaaa
  | 0, 10 => 0x3f003f003f003f0000000000000000000000000000000000000000000000000033ff33ff33ff33ff0000000000000000000000000000000000000000000000003333ffff3333ffff0000000000000000000000000000000000000000000000003333ffff0000000000000000000000000000000000000000000000000000000033333333ffffffff0000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000000000000033330000ffff0000
  | 0, 11 => 0x50f050f050f050f000000000000000000000000000000000000000000000000050505050505050500000000000000000000000000000000000000000000000004c4c4c4c4c4c4c4c00000000000000000000000000000000000000000000000044cc44cc44cc44cc0000000000000000000000000000000000000000000000004444cccc4444cccc00000000000000000000000000000000000000000000000044444444cccccccc00000000000000000000000000000000000000000000000044444444444444440000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f
  | 0, 12 => 0x5555ffff5555ffff0000000000000000000000000000000000000000000000005555ffff0000000000000000000000000000000000000000000000000000000055555555ffffffff0000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000055550000ffff000000000000000000000000000000000000000000000000000055550000555500000000000000000000000000000000000000000000000000005500550055005500
  | 0, 13 => 0x888800008888000000000000000000000000000000000000000000000000000088008800880088000000000000000000000000000000000000000000000000008080808080808080000000000000000000000000000000000000000000000000777777777777777700000000000000000000000000000000000000000000000066666666666666660000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f0000000000000000000000000000000000000000000000005f005f005f005f0000000000000000000000000000000000000000000000000055ff55ff55ff55ff
  | 0, 14 => 0xa8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000a2a2a2a2a2a2a2a2000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000a000a000a000a00000000000000000000000000000000000000000000000000088888888888888880000000000000000000000000000000000000000000000008888888800000000
  | 0, 15 => 0xaaaa000000000000000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000aa22aa22aa22aa22000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000aa000000aa000000
  | 1, 0 => 0xaaaaaaaa22222222000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000aaaaaaa0aaaaaaa0000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000aaaa2222aaaa2222000000000000000000000000000000000000000000000000aaaa0000aaaa0000
  | 1, 1 => 0xaaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000aaaaaaaa88888888
  | 1, 2 => 0xaaafaaafaaafaaaf000000000000000000000000000000000000000000000000aaaaffffaaaaffff000000000000000000000000000000000000000000000000aaaaeeeeeeeeeeee000000000000000000000000000000000000000000000000aaaaeeeeaaaaeeee000000000000000000000000000000000000000000000000aaaaaaaaffffffff000000000000000000000000000000000000000000000000aaaaaaaaeeeeeeee000000000000000000000000000000000000000000000000aaaaaaaaaaaaffff000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa
  | 1, 3 => 0xc0c00000c0c00000000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000afafafafafafafaf000000000000000000000000000000000000000000000000aeeeaeeeaeeeaeee000000000000000000000000000000000000000000000000aeaeaeaeaeaeaeae000000000000000000000000000000000000000000000000aaffaaffaaffaaff000000000000000000000000000000000000000000000000aaeeaaeeaaeeaaee
  | 1, 4 => 0xcc44cc44cc44cc44000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000c4c4c4c4c4c4c4c4000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c000000000
  | 1, 5 => 0xccccc0c0ccccc0c0000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000cccc4444cccc4444000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000cc88cc88cc88cc88
  | 1, 6 => 0xccccccccccc0ccc0000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000cccccccc44444444000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000ccccccc0ccccccc0000000000000000000000000000000000000000000000000cccccc00cccccc00
  | 1, 7 => 0xccccccccffffffff000000000000000000000000000000000000000000000000cccccccceeeeeeee000000000000000000000000000000000000000000000000ccccccccccccffff000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000cccccccccccccc00000000000000000000000000000000000000000000000000ccccccccccccc0c0000000000000000000000000000000000000000000000000cccccccccccc8888000000000000000000000000000000000000000000000000cccccccccccc0000
  | 1, 8 => 0xceeeceeeceeeceee000000000000000000000000000000000000000000000000cececececececece000000000000000000000000000000000000000000000000ccffccffccffccff000000000000000000000000000000000000000000000000cceecceecceeccee000000000000000000000000000000000000000000000000cccfcccfcccfcccf000000000000000000000000000000000000000000000000ccccffffccccffff000000000000000000000000000000000000000000000000cccceeeeeeeeeeee000000000000000000000000000000000000000000000000cccceeeecccceeee
  | 1, 9 => 0xeaeaaaaaeaeaaaaa000000000000000000000000000000000000000000000000eaaaeaaaeaaaeaaa000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000e0e0e0e000000000000000000000000000000000000000000000000000000000e0e00000e0e00000000000000000000000000000000000000000000000000000e000e000e000e000000000000000000000000000000000000000000000000000dddddddddddddddd000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf
  | 1, 10 => 0xee00ee0000000000000000000000000000000000000000000000000000000000ee000000ee000000000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000ececececcccccccc000000000000000000000000000000000000000000000000ececccccececcccc000000000000000000000000000000000000000000000000eccceccceccceccc000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000eaeaeaeaaaaaaaaa
  | 1, 11 => 0xeee0eee0eee0eee0000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000eecceecccccccccc000000000000000000000000000000000000000000000000eecccccceecccccc000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000eeaaeeaaaaaaaaaa000000000000000000000000000000000000000000000000eeaaaaaaeeaaaaaa000000000000000000000000000000000000000000000000ee00ee00ee00ee00
  | 1, 12 => 0xeeeecccceeeecccc000000000000000000000000000000000000000000000000eeeecccccccccccc000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000eeeeaaaaaaaaaaaa000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000eeee000000000000000000000000000000000000000000000000000000000000eeeceeeceeeceeec000000000000000000000000000000000000000000000000eeeaeeeaeeeaeeea
  | 1, 13 => 0xeeeeeeeaeeeeeeea000000000000000000000000000000000000000000000000eeeeeee0eeeeeee0000000000000000000000000000000000000000000000000eeeeeecceeeeeecc000000000000000000000000000000000000000000000000eeeeeeaaeeeeeeaa000000000000000000000000000000000000000000000000eeeeee00eeeeee00000000000000000000000000000000000000000000000000eeeeececeeeeecec000000000000000000000000000000000000000000000000eeeeeaeaeeeeeaea000000000000000000000000000000000000000000000000eeeee0e0eeeee0e0
  | 1, 14 => 0xeeeeeeeeee00ee00000000000000000000000000000000000000000000000000eeeeeeeeecececec000000000000000000000000000000000000000000000000eeeeeeeeeaeaeaea000000000000000000000000000000000000000000000000eeeeeeeee0e0e0e0000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000eeeeeeeceeeeeeec
  | 1, 15 => 0xeeeeeeeeeeeecccc000000000000000000000000000000000000000000000000eeeeeeeeeeeeaaaa000000000000000000000000000000000000000000000000eeeeeeeeeeee0000000000000000000000000000000000000000000000000000eeeeeeeeeeeceeec000000000000000000000000000000000000000000000000eeeeeeeeeeeaeeea000000000000000000000000000000000000000000000000eeeeeeeeeee0eee0000000000000000000000000000000000000000000000000eeeeeeeeeecceecc000000000000000000000000000000000000000000000000eeeeeeeeeeaaeeaa
  | 2, 0 => 0xeeeeeeeeeeeeffff000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000eeeeeeeeeeeeeecc000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeaa000000000000000000000000000000000000000000000000eeeeeeeeeeeeee00000000000000000000000000000000000000000000000000eeeeeeeeeeeeecec000000000000000000000000000000000000000000000000eeeeeeeeeeeeeaea000000000000000000000000000000000000000000000000eeeeeeeeeeeee0e0
  | 2, 1 => 0xf000f000f000f000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000efefefefefefefef000000000000000000000000000000000000000000000000eeffeeffeeffeeff000000000000000000000000000000000000000000000000eeefeeefeeefeeef000000000000000000000000000000000000000000000000eeeeffffeeeeffff000000000000000000000000000000000000000000000000eeeeeeeeffffffff
  | 2, 2 => 0xf0f0e0e0f0f0e0e0000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e0000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0
  | 2, 3 => 0xf0f0f0f0f0e0f0e0000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f0e0f0f0f0e0000000000000000000000000000000000000000000000000f0f0f000f0f0f000
  | 2, 4 => 0xf0f0f0f0ffffffff000000000000000000000000000000000000000000000000f0f0f0f0f0f0ffff000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000f0f0f0f0f0f0e0e0000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c0000000000000000000000000000000000000000000000000f0f0f0f0f0f0a0a0000000000000000000000000000000000000000000000000f0f0f0f0f0f00000
  | 2, 5 => 0xfa00fa00fa00fa00000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000f8f0f8f0f8f0f8f0000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f1000000000000000000000000000000000000000000000000f0fff0fff0fff0ff000000000000000000000000000000000000000000000000f0f0fffff0f0ffff
  | 2, 6 => 0xfaf0faf0faf0faf0000000000000000000000000000000000000000000000000faf0faf0f0f0f0f0000000000000000000000000000000000000000000000000faf0f0f0faf0f0f0000000000000000000000000000000000000000000000000faeafaeafaeafaea000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000faaafaaaaaaaaaaa000000000000000000000000000000000000000000000000faaaaaaafaaaaaaa000000000000000000000000000000000000000000000000faa0faa0faa0faa0
  | 2, 7 => 0xfafafafafafafafa000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000fafaaaaaaaaaaaaa000000000000000000000000000000000000000000000000fafa0000fafa0000
  | 2, 8 => 0xfcf0fcf0f0f0f0f0000000000000000000000000000000000000000000000000fcf0f0f0fcf0f0f0000000000000000000000000000000000000000000000000fcecfcecfcecfcec000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000fcccfccccccccccc000000000000000000000000000000000000000000000000fcccccccfccccccc000000000000000000000000000000000000000000000000fcc0fcc0fcc0fcc0000000000000000000000000000000000000000000000000fc00fc00fc00fc00
  | 2, 9 => 0xfcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000fcfccccccccccccc000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0
  | 2, 10 => 0xfeeeeeeefeeeeeee000000000000000000000000000000000000000000000000feecfeecfeecfeec000000000000000000000000000000000000000000000000feeafeeafeeafeea000000000000000000000000000000000000000000000000fee0fee0fee0fee0000000000000000000000000000000000000000000000000feccfeccfeccfecc000000000000000000000000000000000000000000000000feaafeaafeaafeaa000000000000000000000000000000000000000000000000fe00fe00fe00fe00000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc
  | 2, 11 => 0xfefeeeeefefeeeee000000000000000000000000000000000000000000000000fefeeeeeeeeeeeee000000000000000000000000000000000000000000000000fefe0000fefe0000000000000000000000000000000000000000000000000000fef0fef0fef0fef0000000000000000000000000000000000000000000000000fef0fef0f0f0f0f0000000000000000000000000000000000000000000000000fef0f0f0fef0f0f0000000000000000000000000000000000000000000000000feeefeeefeeefeee000000000000000000000000000000000000000000000000feeefeeeeeeeeeee
  | 2, 12 => 0xff00aa00ff00aa00000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000fefefefef0f0f0f0000000000000000000000000000000000000000000000000fefefefeeeeeeeee000000000000000000000000000000000000000000000000fefefefe00000000000000000000000000000000000000000000000000000000fefef0f0fefef0f0
  | 2, 13 => 0xff00ff00ee00ee00000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00fe00ff00fe00000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ff00ee00ff00ee00000000000000000000000000000000000000000000000000ff00cc00ff00cc00
  | 2, 14 => 0xff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00ff00f000000000000000000000000000000000000000000000000000ff00ff00ff00ee00000000000000000000000000000000000000000000000000ff00ff00ff00cc00000000000000000000000000000000000000000000000000ff00ff00ff00aa00000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff00fe00fe00000000000000000000000000000000000000000000000000ff00ff00f000f000
  | 2, 15 => 0xff80ff80ff80ff80000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000ff11ff11ff11ff11000000000000000000000000000000000000000000000000ff0fff0fff0fff0f000000000000000000000000000000000000000000000000ff00ffffff00ffff000000000000000000000000000000000000000000000000ff00ff00ffffffff000000000000000000000000000000000000000000000000ff00ff00ff00ffff
  | 3, 0 => 0xffaaff00ffaaff00000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ffa0ffa0ff00ff00000000000000000000000000000000000000000000000000ffa0ff00ffa0ff00000000000000000000000000000000000000000000000000ff88ff88ff88ff88
  | 3, 1 => 0xffcc0000ffcc0000000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffc0ffc0ff00ff00000000000000000000000000000000000000000000000000ffc0ff00ffc0ff00000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaffaa00000000
  | 3, 2 => 0xffe0ff00ffe0ff00000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000ffcccccccccccccc
  | 3, 3 => 0xffeeffeeeeeeeeee000000000000000000000000000000000000000000000000ffeeffee00000000000000000000000000000000000000000000000000000000ffeeff00ffeeff00000000000000000000000000000000000000000000000000ffeeeeeeffeeeeee000000000000000000000000000000000000000000000000ffeeeeeeeeeeeeee000000000000000000000000000000000000000000000000ffee0000ffee0000000000000000000000000000000000000000000000000000ffe0ffe0ffe0ffe0000000000000000000000000000000000000000000000000ffe0ffe0ff00ff00
  | 3, 4 => 0xfff0fff000000000000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000fff0ff00ff00ff00000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000fff0f0f0f0f0f0f0000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffeeffeeff00ff00
  | 3, 5 => 0xfffcfffc00000000000000000000000000000000000000000000000000000000fffc0000fffc0000000000000000000000000000000000000000000000000000fffafffafffafffa000000000000000000000000000000000000000000000000fffafffa00000000000000000000000000000000000000000000000000000000fffa0000fffa0000000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0
  | 3, 6 => 0xffff0000eeee0000000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fffefffefffefffe000000000000000000000000000000000000000000000000fffefffe00000000000000000000000000000000000000000000000000000000fffe0000fffe0000000000000000000000000000000000000000000000000000fffcfffcfffcfffc
  | 3, 7 => 0xffff000fffff000f000000000000000000000000000000000000000000000000ffff0000ffffffff000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff0000fff00000000000000000000000000000000000000000000000000000ffff0000ffee0000000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000ffff0000fefe0000000000000000000000000000000000000000000000000000ffff0000f0f00000
  | 3, 8 => 0xffffa0a0ffff0000000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000ffff8888ffff0000000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000ffff1111ffff1111000000000000000000000000000000000000000000000000ffff0f0fffff0f0f000000000000000000000000000000000000000000000000ffff00ffffff00ff
  | 3, 9 => 0xffffaaaaffff0000000000000000000000000000000000000000000000000000ffffaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffffaaaaaaaa0000000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ffffaa00ffff0000000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0
  | 3, 10 => 0xffffcccccccccccc000000000000000000000000000000000000000000000000ffffcccccccc0000000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000ffffcc00ffff0000000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffc0c0ffff0000000000000000000000000000000000000000000000000000ffffaaaaffffaaaa
  | 3, 11 => 0xffffeeee00000000000000000000000000000000000000000000000000000000ffffee00ffffee00000000000000000000000000000000000000000000000000ffffee00ffff0000000000000000000000000000000000000000000000000000ffffe0e0ffffe0e0000000000000000000000000000000000000000000000000ffffe0e0ffff0000000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffcccceeeecccc
  | 3, 12 => 0xffffeeeeffffeeee000000000000000000000000000000000000000000000000ffffeeeeffff0000000000000000000000000000000000000000000000000000ffffeeeeeeeeeeee000000000000000000000000000000000000000000000000ffffeeeeeeeecccc000000000000000000000000000000000000000000000000ffffeeeeeeeeaaaa000000000000000000000000000000000000000000000000ffffeeeeeeee0000000000000000000000000000000000000000000000000000ffffeeeecccccccc000000000000000000000000000000000000000000000000ffffeeeeaaaaaaaa
  | 3, 13 => 0xfffffcfcfffffcfc000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000fffff000ffff0000
  | 3, 14 => 0xffffffccffffffcc000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fffffefefffffefe000000000000000000000000000000000000000000000000fffffefe00000000
  | 3, 15 => 0xffffffff00ff00ff000000000000000000000000000000000000000000000000ffffffff000f000f000000000000000000000000000000000000000000000000ffffffff0000ffff000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000000000000000ffffffeeffffffee000000000000000000000000000000000000000000000000ffffffee00000000
  | 4, 0 => 0xffffffffa0a0a0a0000000000000000000000000000000000000000000000000ffffffffa0a00000000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ffffffff88880000000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000ffffffff33333333000000000000000000000000000000000000000000000000ffffffff11111111000000000000000000000000000000000000000000000000ffffffff0f0f0f0f
  | 4, 1 => 0xffffffffcc00cc00000000000000000000000000000000000000000000000000ffffffffcc000000000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffffffffc0c00000000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000ffffffffaa000000
  | 4, 2 => 0xffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffffeeee0000000000000000000000000000000000000000000000000000ffffffffee00ee00000000000000000000000000000000000000000000000000ffffffffee000000000000000000000000000000000000000000000000000000ffffffffe0e0e0e0000000000000000000000000000000000000000000000000ffffffffe0e00000000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000ffffffffcccc0000
  | 4, 3 => 0xffffffffff000000000000000000000000000000000000000000000000000000fffffffffefefefe000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000fffffffff0000000
  | 4, 4 => 0xffffffffffffcccc000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000ffffffffffeeffee000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000ffffffffff00ff00
  | 4, 5 => 0xffffffffffffff00000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000ffffffffffffeeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x79572480de25dd2036f5a7550dfc68954378972494da7689593
  | 3, 0, 0 => 0x69da243d0647f1a243cdf47f1aa68959473572480bc4895e45dd254895e55c9254859e65dd2547f1bd665644859e75dd254895e25dd2547f1bd6655c46d172494fd46d17248106475d72480904895e55dd2047f1bd6a9564
  | 3, 0, 1 => 0x69da25109046d177480fd4895e55dd2547f1bd6855c47f1bd6a954485de65dd25469da24ccbc47f1bd6a95946f5a743cdf4895e35dd2547f1bd6a95546f5aa69d594
  | 4, 0, 0 => 0x861bd5dd254196256d5774950657f1bd5ad254195fc6f58b4dcbc56f5774950615160b79977494bc57f1bd6656433561779977494f157f1bd6594824161679d774949057c1bd5dd254195fc6f5754950657f177495061415fc6f5aa5107d57f1bd60d372f15fc79977494fd5
  | 4, 0, 1 => 0x7f1bd5dd253f15fc6f5774950a57f177495060f9611765774950657f1bd6a9514195fc689774950656f5a75dd2537d616741774950657f1bd5dd2526d6086f5774950657f1bd6657759160e6f5774950657f1bd6a9594955fc6f58e494db5895d85dd252415fc79d77494e35
  | 4, 0, 2 => 0x841bd5dd254195fc6f5974950657f1bd5dd253c15fc6f5774946b57f1e76dd774955fc6a9a243d0657f1bd6a9332a55fc6f5a15712557f1bd65948419610769774949056f577495061995fc6f572494ff5859e75dd254195fc6f57747d0657f1bd5dd5a4195fc6f58b570bc5
  | 4, 0, 3 => 0x7f1bd62d2537d5fc715774950657f1db5dd2541961779977494bc5895cd5c9252f15fc6f5995409057f1bd5dd250c960a6f5774950657f1bd5dd2537d5fc6f5aa564bc5895e57357749560b73d77495065895b45dd254195fc6f577494c15895d75dd252415fc6f599590905
  | 4, 0, 4 => 0x895d75dd254195fc7d5664950657f1bd665644195fc6a9a24ccbc57f1bd6653f4196166f577494fd57f1e65dd2538d5bd69d774950657f1bd60d3f2f15fc6f5aa43cdf5895e55dd252f1610769774950657f1bd6855c2f15fc6f5aa441065811bd5dd254195fc6f574495065
  | 4, 0, 5 => 0x829bd5dd253fd5fc6f5834950657f1bd685253615fc6f577494fa57f1e85dd254195fc6f5a1494df57f1a45dd144196256d177494ff57f1bd5dd5c3355fc6f5724810657f1bd635254195fc6f5995410656f5aa69d0f4195fc6f577480fe57f1bd5dd373555fc6f59b5dd255
  | 4, 0, 6 => 0x7f1bd6a90f4195fc6f5774184d5895cb5dd254195fc6f577570df57f1bd5dd194195fc6f577520e057f1bd639254195fc6f572494fd57f1bd5dd594955fc6f5254185757f1f4599254195fc6f5aa6856457f1bd5dd254015fc6fd774950657f1bd5dd254195fc6ad77495065
  | 4, 0, 7 => 0x7f1bd5dd374196167f1e75dd2557e1bd5dd254195fc6f5aa5dd595859bd5dd253c55bd6a56c4950657f1bd6a95943d5fc6f57f4950656f5aa69d332f160b6f577494fd57f1bd5dd214195fc6f5784950657f1aa68944241400859e75dd2547f1bd5dd253ed60a74177495065
  | 4, 0, 8 => 0x7f1bd639503456256d1774810657f1bd60d3f35562575d774809057f1cf5dd254195fc7b1774510657f1bd60d253795fc6f5a15dd5c57f1bd5dd252555fc6f577494ff57f1bd62d3741962573977494bc582de65dd25419617799bd5dd2557f1bd5dd6433562573177494bc5
  | 4, 0, 9 => 0x895cd5dd252f14007f1bd6656447f1bd5dd6437d5fc6f5774fcdf57f1bd5dd5c4195bd6a17746906585de65dd252415fc6f5774941757f1bd6855c361625795bd5dd255895e56d1774955fc6f5aa5649057f1bd6a9332f15fc6f577494c757f1dd5dd254195fa6f577495065
  | 4, 0, 10 => 0x6d172480bc2416126f5774950658961779d77495625759774949057f1bd5dd2d4195fc6f577540df5895e55dd252415fc6f5aa4490657f1bd5dd253b95fc6f596494df585dbd5dd253f55fc6f5a1570905895d75dd252315bd6a9a7510905895b45dd253f55fc6f58b571065
  | 4, 0, 11 => 0x7f1bd5dd483455fc6f58b4dcde57f1bd6a9342f1617799774950657f1bd5dd5e4955fc6f57751d06582dcf5dd253cd5fc6f5774910657f1cf5dd253fd5fc6f5aa54c9057f1bd5dd464195fc76577494fe57f1bd6a9594195fc6ed77495065895e575d7749560a74177494e75
  | 4, 0, 12 => 0x7f1bd5dd060ed5fc795bd5dd2557f1bd5dd644495fc6f5834fd065895e55dd254195fc6f57756d0657f1bd5dd2540d5fc6f5774950557f1bd6855c41961a6f5774690657f1bd6a9114195fc6f5774810657f1bd6a9442415fc6f58e5409057f1a65992541960a6f577494f35
  | 4, 0, 13 => 0x7f1bd639504195fc5dd2541862585dbd5dd253c561679d77494e357f1bd495061155fc6f577495025895e15dd252415fc6f577494fd57f1b95dd254195fc6f5814950657f1a25dd253815fc76577494e5587dbd5b125419610765774949057f1bd5dd253bd5fc73d77494e75
  | 4, 0, 14 => 0x7f1b15dd2541962578177494bc5859d05dd252f15fc6f5aa548bc57f1bd5dd2541d5fc6f577480ff57f1da5dd253f55fc6f5774990657f1e65dd254195fc74d774950657f1bd6a9595115fc7b5774510657f1a25dd253855fc6f5a54950657f1bd5c9253f95fc6f5aa511065
  | 4, 0, 15 => 0x7f1bd661254195fc6f5995912557f1bd6a9302f15bd69d77494e05895cd5dd202f16206f56c4950657f1bd5dd254055fc6f5aa504905859e75dd252f15fc6f58e5209057f1ae5dd2541961b6f5774690657f1bd5dd584955fc6f5774950457f1bd6595c24162575577495065
  | 4, 1, 0 => 0x7f1bd5cd254195bd69d77494e15895d7735774956066f5774950657f1bd6652536140085de65dd2547f1bd6595c41961176577494f257f1bd6652537d5bd6b1774950657f1bd5dd0617d62573577494b857f1bd5dd484194007f1bd6a95947f1bd68d7741960b73d77494bc5
  | 4, 1, 1 => 0x895d75c9252415fc6f577494e05002257957749521777dbd5dd255895b45dd253f95fc6f5aa4cd06585dfc799774954007f1bd6855c4895b65dd254195fc6f5aa501065845e65dd252416106f577494fe5851bd5dd254195fc6f5254186957f1d05dd253f55fc72577495065
  | 4, 1, 2 => 0x7f1d95dd254196257f1e55dd2557f1bd6594836d625735774950657f1bd5dd364195fc6f577489065845bd5dd253f55fc6f599590bc5841bd5dd253c95fc71d774950657f1bd5d9254195fc6f5aa565335895b45c9254195fc6f5994fcbc57f1e75dd253f55fc74577495065
  | 4, 1, 3 => 0x7f1bd5dd354195fc6f57748d065895b75dd2541961179977495065831bd5dd254195fc6f577480fd57f1bd631254196166f5774950657f1bd5dd253855fc6f57755d2557f1bd6a9452415fc6f5aa43ce057f1bd60d253855fe6f577495065859da5dd252415fc6f58e494e05
  | 4, 1, 4 => 0x69da243cbc24160a74177494bc57f1bd5dd253f961679dbd5dd2557f1bd6a9444cd5fc6f5aa4bd065841da5dd2539562577d77495065859da5dd254195fc68977494df56f5af5dd254195fc6f5aa43ce157f1bd5c5254195fc6f5994950657f1bd6092541960a73d77494bc5
  | 4, 1, 5 => 0x6f577495061095fc6f177495065845d95dd252415fc6f5774dce1569da25dd254195bd6c9774950657f1bd5c9254195fc6f5a1545255
  | 5, 0, 0 => 0x7f1bd5dd252f07d67f1bd6a93343cbc67f1bd5dd2539c866845bd5dd253c8b26001fc6f5965209057f1bd66977495066845fc7657749490685dbd5dd253c4bc67f1bd60d252f07d67f1bd64577495066875fc6f5774950667f1bd5dd254182a6829bd5dd2539c9067f1bd5dd254186d67f1bd5dd2541812686dbd5dd25469066
  | 5, 0, 1 => 0x7f1bd62d77494de67f1bd5dd253a89067f1bd68525418d867f1bd6a9774ccbc67f1cf6f5774950667f1bd5dd25449066001fc6f58b4dcbc57f1bd5dd252f09867f1bd5dd253a4bc67f1bd62577495066881bd5b1252f09067f1bd5dd254550667f1bd5dd254180167f1bd5dd252f09a67f1bd651774950667f1bd65948298906
  | 5, 0, 2 => 0x7f1bd5dd254750667f1bd5dd254180867f1bd68d772f09067f1bd5dd25418b067f1bd5dd254181867f1bd5dd25390bc67f1e65dd25418bc682dfc6f5774950667f1ed5dd14418bc6001fc79d77494e35896176f5774950667f1cf5dd252f08c67f1bd5dd254187467f1a25dd252a49067f1bd62d252f07d67f1bd5dd43494906
  | 5, 0, 3 => 0x6f5ac5dd252f09067f1bd5dcbc2405f67f1bd5dd484950667f1bd5dd25344a667f1bd5dd2533cbc67f1bd5dd643349067f1bd5dd253189067f1bd5dd254186367f1bd5dd594950667f1bd5dd482f09067f1bd6a90f2f07d67f1bd5dd374189067f1f46f5774950667f1bd5dd254189967f1bd5dd253c4e36829d05dd252f0806
  | 5, 0, 4 => 0x895cd6f577494bc6895cd6d177494bc67f1bd5cd252f09067f1bd5dd254182267f1bd5dd34494bc67f1cf5dd25418906819bd5dd252f09067f1bd5dd253fc9067f1bd5dd25418b668a9fc6f5774950667f1bd5dd534949067f1bd5dd6c4950667f1bd5dd25418c967f1d26f577495066001fc689774950657f1bd5dd252f0766
  | 5, 0, 5 => 0x895b65dd252f09067f1bd6a9402f09067f1bd5dd503349067f1bd5dd254180767f1bd5dd384950666f5775b1254690667f1d06f5774950667f1bd494bc2406967f1bd5dd253789067f1cb6f5774950667f1c95dd252f09067f1bd5dd5c418d86801fc6f5774950667f1ca6f5774950667f1bd5dd25418b2686dbd5dd1a418bc6
  | 5, 0, 6 => 0x7f1bd5dd5c418906895b45c9252f09067f1e76f5774950667f1d15dd252f0906881bd5b125418bc67f1bd5dd254182d67f1c86f5774950667f1bd5dd5d495066845bd5dd252e09067f1f66f57749506600210769774949057f1bd5dd254450667f1bd6a9332f09067f1bd5dd444949067f1bd60d252f07a67f1d05dd252f08c6
  | 5, 0, 7 => 0x7f1bd5dd2539c9067f1bd5dd254185667f1bd62d2f494bc6841fc769774949067f1bd5dd222f09067f1bd5dd254183a6002106f5774950657f1cf5dd252f08067f1bd5dd2545d0667f1bd5dd253709067f1bd5dd254185867f1bd5dd372f07d67f1bd5dd25418f467f1bd62d252f07a67f1c75dd252f09067f1bd5d9252f0906
  | 5, 0, 8 => 0x1fc6f577494df57f1bd639775409067f1bd5dd25418e867f1bd5dd254187067f1bd5dd64418cd67f1bd5dd48418bc67f1bd5dd252f08b67f1bd5dd3f418cd67f1bd6a94443c906002256d1774950657f1d95dd252f09060022575d77494905809fc6f577495066001bd5dd251000c5895cd5dd252f09067f1bd5dd362f0906
  | 5, 0, 9 => 0x7f1bd631252f0906859bd5dd252f09067f1bd5dd254181e66f5a75dd252a4906895fc75d774949067f1bd5dd5f4950667f1ce6f577494bc67f1bd5dd252f08167f1bd5dd202e09067f1bd659253609067f1bd5dd253d89067f1bd6a9775109060020a6f5774950657f9bd5dd252f0906841fc6f5774950667fdfc6f577495066
  | 5, 0, 10 => 0x82dbd5dd252f08667f1bd5dd444950667f1bd5dd202f08c67f1d05dd252f0806829fc6f5774950667f1bd5dd254182c685dfc6f5774950667f1bd5dd50418cd67f1bd5dd25418a46831bd5dd252f09067f1bd5dd25418de67f1bd5dd254189e67f1bd6a977494e06859bd5dd25418e36895fc6f577495066895fc6d177495066
  | 5, 0, 11 => 0x1bd69d774950657f1bd5dd254181967f1e56f5b45dd2567f1bd665252f0906001fc6f5834fcbc57f1bd609252f0906001fc6f5774944057f1bd5dd25418d767f1bd5dd3e4950667f1bd5dd254186e67f1bd5dd254187f67f1bd5dd373789067f1bd5dd254185367f1bd5dd254187c67f1bd6a5774950667f1bd5dd352f0906
  | 5, 0, 12 => 0x7f1bd6a977494e16001bd5dd254180c57f1bd5dd52494bc67f1bd5dd252cc9067f1bd5dd252e08c67f1bd5dd25418e76845bd5dd252c8906001fc7d5664950656f5af5dd252f09067f1bd5dd253989067f1bd659774950667f1bd5dd254187367f1bd6a9965409067f1bd5dd595112567f1bd5dd25418bf67f1bd5dd25380bc6
  | 5, 0, 13 => 0x7f1bd6a92f2f09067f1bd5dd254185167f1bd5dd254186c67f1bd5dd25300906895fc769774950667f1ef6f5774950667f1bd5dd254183867f1bd62d372f07a67f1c16f5774950667f1bd5dd204189067f1bd69d774950667f1bd61577494bc67f1cd6f577494bc67f1bd639252989067f1d95dd25418bc67f1bd5dd252f0496
  | 5, 0, 14 => 0x7f1bd5dd25418216859bd5dd25418bc67f1ed6f5774950667f1bd5dd254182867f1bd5dd25384bc67f1bd5dd254180c67f1bd5dd252a490682dbd5dd25418f167f1d95dd252b0906829bd5dd254188067f1e56f577494906001fc4950609c1b57f1bd5dd254180567f1bd649774950667f1bd65925418d86845fc6f577494f26
  | 5, 0, 15 => 0x7f1bd639252a4906001fc6f583495065001fc6f5a1494d857f1bc5dd252f09067f1bd5dd252f89067f1bd5dd2544d06669da25dd252f09067f1bd5dd252405c67f1bd5dd254183f67f1bd5dd253749067f1d06f577494e767f1bd5c9252f09067f1bd5dd2542d06685dfc79dbd5dd256841bd5dd25394bc67f1bd5dd25439066
  | 5, 1, 0 => 0x7f1bd6a90f2a49067f1bd5dd624950667f1be6f5774950667f177494bc2405067f1bd5dd254188c67f1bd5dd254182967f1d46f5774950667f1bd5dd25418a66895fc6f577494ff67f1e66f5774950667f1bd5dd254184e67f1bd66525418bc6001fc6f5774950657f1ed6f5774510667f1e575dbd5dd2567f1bd5dd253f4906
  | 5, 1, 1 => 0x1fc6f58e4950657f1bd5dd6e4950667f1bd5dd252f0976001fc6f5771003657f1bd699774950667f1bd5dd25418a06845bd5dd25418b26001fc6f5775652557f1bd659484949067f1bd5dd2541814685dbd5dd253c49067f1bd5dd252f02e67f1bd5dd254180667f1bd6c1774950667f1bd5dd252f49067f1bd6e977495066
  | 5, 1, 2 => 0x7f1bd5dd25425066001fc6f5aa43d065829bd5dd252f08667f1f76f5774950667f1bd5dd253547a67f1ee6f577495066861bd5dd252f09067f1bd5dd253b0bc67f1bd5dd253489067f1bd5dd3f2f07d67f1bd62d37494bc6895b55dd252f09067f1bd5dd252f04b67f1bd5dd7049506682dcf5dd252f08666f577494bc240546
  | 5, 1, 3 => 0x7f1bd5dd254183c67f1bd5dd254181f67f1ea6f5774950667f1bd63d774950667f1bd5dd2536ca167f1bd5dd25418a967f1e65dd254189067f1e56f5774950667f1bd5dd253f8bc6001bd5dd060d80c57f1ed5dd14418906881bd5dd6c4950667f1bd655774950667f1bd5dd254690667f1bd5dd2a4950667f1bd5dd25421066
  | 5, 1, 4 => 0x7f1bd6592536ca667f1bd5dd31494bc67f1bd5dd694950667f1bd5dd1a451066845d95dd252f09067f1a25dd252f09067f1bd5dd25418b46895fc741774950667f1bd5c925418bc67f1bd5dd252f04767f1bd5dd334950667f1bd5dd504449067f1bd5dd253cc9067f1bd5dd40495066821bd5dd252f0906839bd5dd252f0906
  | 5, 1, 5 => 0x7f1bd5dd372f07567f1bd5dd254188067f1bd6b5774950667f1bd5dd2541831682dcf6f577494bc67f1bd5dd254181167f1bd5dd254181b686dbd5dd1a4189068a1fc6f5774950667f1bd5dd594cd2567f1bd5dd25418c867f1bd5dd254182767f1bd5dd253c8bc67f1bd5dd25418fd689611769774949067f1bd5dd25418166
  | 5, 1, 6 => 0x7f1bd5dd252e89067f1aa6890f2f09067f1bd5dd254187d6001fc6f5774183657f1bd61177495066001fc6f577590cd5896116f577495066001fc6f5774dd0657f1bd659482f090685dbd5dd25418f167f1bd5dd254187167f1bd5f1774950666f577494bc240666895fc79d774950667f1d05dd2538cbc67f1e16f577494906
  | 5, 1, 7 => 0x82dcf5dd252f0906895b45dd252f09067f1bd5dd254350667f1bd5dd3b4950667f1bd5dd25394bc67f1aa68977495066841bd5dd252f09067f1bd5dd454949067f1e75dd2538cbc6865fc6f5774950667f1bd5dd253fc8c6001fc73d774950657f1bd5dd2536cbc6001fc6f577494ff5881bd5b1254189067f1de6f577495066
  | 5, 1, 8 => 0x7f1bd5dd254188267f177599254510667f1a25dd25418bc67f1bd5dd2541878687dfc6f577495066895fc6f577481066829bd5dd252f09067f1bd5dd4b4950667f1bd5dd484189067f1bd5dd252f07e682dfc6f577494f3682dcb6f577494bc67f1bd5dd25418f367f1bd5dd25344bc67f1bd5f977495066001fc6f5aa4ccbc5
  | 5, 1, 9 => 0x22573577494bc57f1c26f5774950667f1bd5dd254189d67f1bd5dd254182467f1bd6a9102f0906811bd5dd252f09067f1bd63925344bc67f1bd5dd253e49067f1bd5d1252f09067f1c55dd252f0906001fc6f5775710657f1d56f5774950667f1bd5dd254180d67f1d95dd252e09067f1e06f577494bc67f1bd5dd25418026
  | 5, 1, 10 => 0x7f1bd60d3f494bc6815fc6f5774950666f5a75dd252f09067f1bd5dd254187a67f1f36f5774950667f1bd67d774950667f1bd5dd253c8ac6889fc6f5774950667f1bd5dd25418526841da5dd252f09067f1cf5dd253cc9067f1bd5dd252b49067f1bd66525418cd67f1d96f5774950667f1bd5dd254181a67f1bd5dd63495066
  | 5, 1, 11 => 0x7f1bd5dd254182367f1bd5dd252405d67f1bd665774950667f1bd5dd25364bc67f1f5599252f09067f1bd5dd25310906841bd5dd25418bc67f1bd62d254187a67f1bd6a977494df67f1bd5dd254186067f1bd5dd444cd256895fc6f577494fd67f1bd5dd2f4950667f1bd5dd6d4950667f1bd5dd25380906895fc73577494bc6
  | 5, 1, 12 => 0x6f5aa69d0f2f09067f1bd5dd2537cbc67f1bd5dd3d4950667f1bd5dd252f04a67f1bd5dd254180a67f1bd5dd25418f167f1bd5dd39494bc67f1bd5dd25368bc67f1bd5dd4a4949067f1c46f5774950667f1d95dd254189067f1bd5dd252405b6895b45dd25418bc67f1bd5dd252f09467f1bd5dd25418556895d75dd252f0906
  | 5, 1, 13 => 0x6f5aa69d774950667f1bd5dd254183367f1bd5dd252889067f1bd5dd253849067f1da6d9774949067f1bd5dd254181067f1bd5dd2541893684dfc6f5774950667f1bd5c9202f0906871fc6f577495066845fc6f5774950667f1bd635252f09067f1bd5dd253e0bc6805fc6f5774950667f1bd65925298906829bd5dd25418bc6
  | 5, 1, 14 => 0x7f1d05dd254188067f1bd675774950667f1bd5dd254180b67f1bd60d252f0906001fc6f577481065001fc6f5aa5109057f1bd5dd61495066001fc6f58e5409057f1bd5dd254182567f1bd5dd254188867f1e85dd252f09067f1bd62d25360bc67f1d7735bd5dd2567f1a45dd142f09067f1da5dd2538c906859bd5dd25418906
  | 5, 1, 15 => 0x7f1bd665254189067f1bd5c9252e09067f1bd5dd3f2f07567f1bd5dd254186567f1bd5dd25418e366f5a75dd25418bc6881fc6f5774950667f1bd5dd724950667f1bd5dd252f09067f1bd5dd254186767f1bd5dd254180467f1bd6a98b4fcbc67f1bd6d97749506682dbd5dd254188667f1bd60d3f2f07567f1ab5dd252f0906
  | 5, 2, 0 => 0x7f1f559925418bc67f1da5dd25394ac67f1bd494bc240576841da5dd252b09067f1f4599252f09067f1bd5dd254182067f1bd659404949067f1bd5dd252f08767f1bd5dd502a4906845d56f577494906001fc795bd5dd2557f1bd659252a49067f1bd5dd32494bc67f1bf5dd252f0906829d06f577494bc67f1bd64177494906
  | 5, 2, 1 => 0x7f1bd5dd252f08d67f1c06f5774950667f1cd6f5774950667f1bd5dd254510667f1bd5c9252f08c67f1bd5dd25461066845d96f5774949067f1bd5dd4c49506688dfc6f5774950667f1bd5dd253d4bc67f1bd639252f09067f1bd5dd25418a167f1bd5dd2534c9067f1d06d577494bc67f1bd5dd254182b67f1bd5dd374187a6
  | 5, 2, 2 => 0x7f1bd5dd254184667f1bd62d774dcbc67f1bd63925418a167f1bd6a92543d0667f1bd5dd254186467f1bd65925418a667f1bd5dd254189f67f1bd5dd252f07b67f1bd6a90f2f0906841bd5dd25418ac6001fc6f577494fd57f1bd5dd514950667f1bd5dcbc2404d6895cb5dd252f09067f1bd659775209067f1bd5dd4d495066
  | 5, 2, 3 => 0x7f1bd671774950667f1bd5dd294950667f1bd5dd254189c66f5a95b1252f09067f1da5dd25418e367f1e96f5774950667f1bd5fd252f09067f1bd62d253787a67f1bd5dd3f440bc67f1bd6a977495066002176f577494f157f1bd5dd212f09067f1bd5e1252f0906829d05dd252f09067f1bd5dd253f89067f1bd5dd25471066
  | 5, 2, 4 => 0x7f1bd5dd25418756891fc6f5774950667f1bd60d25418bc67f1bd5dd274950667f1bd5dd284950667f1bd68525360bc67f1bd5dd254188367f1bd5dd25340bc67f1bd5dd253f8b867f1bd6a98b4950667f1d95dd25418b267f1bd5dd254186a67f1bd60d254187567f1bd5c9254189067f1bd5dd25418af682dbd5dd252f08c6
  | 5, 2, 5 => 0x7f1bd5dd254182f689dfc6f5774950667f1bd601774950667f1bd5dd3c4950667f1bd5dd25418c56001fc79977495065001fc5dd251001b5001fc7b5774510657f1bd5dd254188a67f1bd5dd25418bc685dfc6f577494f167f1bd5dd254184c67f1bd5dd254184f67f1bd6dd77495066845bd5dd253c49067f1e76f577494e36
  | 5, 2, 6 => 0x7f1bd6cd774950667f1bd5dd252a47d67f1bd62d372f09067f1bd5dd254180e67f1bd629774950667f1bd5dd254183667f1bd63925418bc67f1bd5dd64494cd67f1bd689774950667f1bd5dd252dc906001fc6f5251002757f1bd5dd50494d167f1bd5dd374950667f1bd5dd59494bc67f1bd5dd254188967f1bd5dd372f0906
  | 5, 2, 7 => 0x1bd4950609c0c57f1bd5dd254410660021b6f5774690657e9bd5dd252f09067f1e75dd2538c9068960b74177494bc67f1bd5dd50344a167f1bd6a90f418bc67f1df6f577495066895b45dd202f09067f1bd5dd254180f67f1bd5dd253b49067f1cf5dd252f09067f1bd5dd254184367f1ec5dd142f0906001774950606c0c5
  | 5, 2, 8 => 0x7f1a25dd2541890686dfc6f5774690667f1bd5dd254183d67f1bd5dd252f08567f1bd5dd254184767f1bd679774950667f1bd6a177495066841bd5dd252e090680dfc6f5774950667f1bd6a933494bc67f1da6f577494e567f1bd5dd25360cd67f1bd5dd25240156841da6f5774949067f1bd5dd3f494d567f1bd5dd25418376
  | 5, 2, 9 => 0x895d76d1774949067f1bd5dd25418ca67f1bd5dd25418f267f1da5dd252b09067f1bd5dd252405a67f1bd6a9a14950667f1bd5dd5c4950667f1d05dd2539c806845bd5dd25418f167f1bd5dd664950667f1bd5dd5c2f09066f5a85dd1a2f0906895b45dd252e09067f1bd5dd254183567f1bd5dd482a4906002206f56c495065
  | 5, 2, 10 => 0x7f1bd5dd64334bc67f1bd5dd252f01367f1bd5dd37418bc6895b45dd252f08c67f1bd5dd3f334bc6881fc6f56c4950667f1bd5dd252f08f67f1bd5dd25418eb60020b73d77494bc57f1d05dd25418e367f1bd5dd25459066001fc5dd254181b5895bd6d1774950667f1bd5dd2541834683dfc6f577495066895d76f577494906
  | 5, 2, 11 => 0x7f1bd5dd254181d67f1bd60d253549067f1bd5dd25418776825fc6f5774950667f1bd5dd252f09267f1bd5dd48418a667f1bd5dd252f08e67f1c66f5774950667f1bd619774950667f1bd5dd424949067f1bd5dd253cc806001fc6f5254182757f1bd5dd684950667f1bd5dd2546d0667f1bd5dd25418ac6001fc6f577521065
  | 5, 2, 12 => 0x7f1bd60d774fcbc67f1e75dd25418e367f1bd5dd253549067f1bd6d57749506682dfc73d77494bc67f1bd5dd253787567f1bd5dd254184167f1cf5dd25418bc67f1bd5dd25418db67f1bd5dd254189667f1bd5dd25418726845d95dd252c89067f1bd5dd253fcbc67f1bd5dd253509067f1bd5dd2d2f0906829bd5dd252f08c6
  | 5, 2, 13 => 0x7f1bd5dd2537c9067f1bd5dd252405967f1bd5dd254188467f1bd5dd25418d167f1bd5dd462f09067f1bd5dd654950667f1f55dd66495066895b45dd254189067f1bd5dd252403067f1bd5dd254184467f1d86f5774949067f1a25dd252f07d67f1bd5dd25418e567f1bd5dd25418ab6841bd5dd254189067f1bd5dd3f354756
  | 5, 2, 14 => 0x7f1bd5dd254187967f1bd5dd252f04867f1f56f566495066899fc6f5774950667f1bd5dd254186167f1bd5dd5c418bc67f1bd5dd252e49067f1bd5dd25418096001fc6f577494e057f1bd5dd254183967f1bd5dd2c4950667f1bd5dd472f09067f1bd5dd6f4950667f1bd5dd60495066829bd5dd254189067f1bd5dd242f0906
  | 5, 2, 15 => 0x7f1bd6a9444949067f1bd5dd25418d667f1bd639504949067f1bd6a9112f09067f1bd5dd202f09067f1bd5dd25418cd6895fc6f577494fe67f1bd5dd502849067f1bd5dd25394b267f1a6599252f0906869fc6f5774950667f1bd5dd25418866841bd5dd252c89067f1bd685775912567f1bd5e5774950667f1da5dd25418ac6
  | 5, 3, 0 => 0x7f1bd5dd494950667f1bd639502849067f1bd5dd2543d0666f5a75dd254189067f1bd6e1774950667f1f26f5774950667f1bd60d3f2f09067f1fb6f577495066895fc6f572495066869bd5dd1a2f09067f1bd5e9774950667f1bd5dd254810667f1bd5dd2530c9067f1bd691774950667f1bd61d77495066001fc76577495065
  | 5, 3, 1 => 0x7f1bd5dd25380a96002166f5774950657f1bd5dd25418d567f1bd5dd254186f6879fc6f5774950667f1bd5dd3f495066001fc6f577494e157f1bd5dd25418a367f1bd5f5774950667f1eb6f5774950667f1bd5dd2b4950667f1bd60d774950667f5fc6f57749506682dbd5dd253c4bc67f1bd68577494d86001fc5dd060d81b5
  | 5, 3, 2 => 0x7f1bd5dd25418e267f1bd605252f09068960b6f5774950667f1d76f5774949067f1bd5dd25418a867f1bd62d774950667f1bd5dd4e4950667f1bd5dd4836cbc687dbd5b1252f09067f1bd5dd25418cb67f1bd5dd254310667f1bd5dd594950f6001fc6f5060d82757f1bd5dd252e09067f1f5599254189067f1bd5dd64495066
  | 5, 3, 3 => 0x7f1bd5dd2529c9067f1bd5dd252f08c6855fc6f5774950667f1bd5dd504950667f1bd5dd25418ae67f1bd5ed77495066001fc6f5994950657f1bd5dd25418df67f1bd5dd25418f76859fc6f5774950667f1bd639774950667f1e65dd25418f167f1bd5dd254185967f1e5735bd5dd2567f1bd6d1774950667f1bd5dd25479066
  | 5, 3, 4 => 0x7f1bd6a9442f09067f1d95dd253c8bc67f1bd6a9774fd0667f1bd639502f09067f1bd5dd25338bc67f1dc6f5774950667f1bd5b1664950667f1bd62d25418d866f5a75dd252f07d67f1bd5dd50418a167f1bd5dd25418cc67f1bd64d774950667f1bd5dd4f4950667f1bd6a97743d0667f177494bc2406267f1bd5dd25418d86
  | 5, 3, 5 => 0x81dfc6f5774950667f1bd5dd252c49067f1da5dd252e09067f1bd695252f09067f1bd5dd254186867f1bd60d254189067f1bd5dd25418b568a5fc6f5774950667f1bd685253609067f1c36f5774950667f1bd6a9775910667f1bd5dd25418a567f1bd5dd254180367f1bd5dd20418bc67f1bd681774950667f1f16f577495066
  | 5, 3, 6 => 0x7f1cf5dd254188667f1bd6a99649506682dbd5dd253cc8667f1bd5dd262f09060020a74177494bc5001fc6f577494fe57f1e65dd252f09067f1ed5dd254510667f1e56f577494bc67f1bd5dd3f4187567f1bd65977494db67f1d35dd252f09067f1bd5dd674950667f1ed5dd142f09067f1bd5dd254189067f1bd5dd25418406
  | 5, 3, 7 => 0x86dfc6f5774950667f1bd63925418906001fc6f5724950657f1bd5dd252f0916895d55dd252f09067f1bd5dd6a4950667f1bd5dd594949067f1bd5dd25418b867f1f56f5774950667f1bd5dd33494bc67f1bd5dd25418c267f1f96f5774950667f1bd5dd254185e67f1bd6a9775410667f1da6f577495066835fc6f577495066
  | 5, 3, 8 => 0x7f1bd6217749506686dbd5dd1a2f09067f1bd5dd2e4950667f1bd685774950667f1bd5dd3a4950667f1bd5dd254182667f1bd5dd253f4bc67f1bd5dd254181c67f1bd5dd252ec9067f1bd5dd253847d6829fc74177494bc6885fc6f5774950667f1d76f57749506600211765774949057f1bd5dd254180067f1bd5dd252a8906
  | 5, 3, 9 => 0x7f1ec6f5774950667f1bd5dd482849067f1bd6a90f4189067f1ae5dd252f0906
  | 6, 0, 0 => 0x7f1bd5dd254189009ddfc6f577494f22f09077f1bd5dd25418bc1d5dfc6f577599252f09077f1bd5dd252f0900d5c00881bd5b1252f090686dfc6f577468bc241dfc6f577494bc240477001fc6f577494bc1f59fc6f5a85dd252f090780dfc6f577494bc241dfc6f5aa5dd25418bc77f1bd5dd252f0900ddc006f5252f09009c0c67f1bd5dd25440bc241dfc6f5774951a418907
  | 6, 0, 1 => 0x1fc6f5252f09009d9fc6f5775a1252f09077f1bd5dd2546cbc241dfc6f577494bc2b0907001fc6f577520bc2418007f1bd5dd251905267f1bd5dd25418901c5e207f1bd5b1252f09077f1bd5dd25458bc241dfc6f57749506240807001fc5dd252f09006da256f5b45dd252f09077f1bd5dd252f0900d1dfc6f577495062401b70020b7f1bd5dd25419a0f7f1bd5dd252f0907
  | 6, 0, 2 => 0x7f1bd5dd25394bc241dfc6f577494bc2ac907001fc6f577495062c99fc6f5b55dd252f09077f1bd5dd2536cbc241dfc6f577494bc2589077f1bd5dd252f0901c9c007f1bd5dd6c4950667f1bd5dd252f090075dfc6f577494bc240777825fc6f577494bc241dfc6f577520bc2989077f1c66f577494bc241c007f1bd5dd062403667f1bd5dd25418bc0d9dfc6f5865dd252f0907
  | 6, 0, 3 => 0x7f1f56f566494bc241e267f1bd5dd252f09077f1bd5dd252f090185c007f1e76f5774950667f1bd5dd66495062f1dfc6f577494bc2400977f1bd5dd252f0900e5dfc6f5774b1252f09077f1bd62d774fd252f1dfc6f577494bc2408477f1bd5dd25344bc241dfc6f577595252f09077f1f55dd66494bc241c007f1bd5dd44494906001fc741bd5dd254198007f1bd5dd25378906
  | 6, 0, 4 => 0x7f1bd5dd25480bc241dfc6f5a45dd252f09077f1bd61d77494bc241c007f1d95dd252f09067f1bd5dd50494a1241c007f177495062f01b67f1bd5dd25334bc241c007f1bd5dd2539c906845fc769bd5dd25241e1a7f1bd5dd252f09077f1bd65977494a6241dfc6f577494bc2408677f1bd5e577494bc241dfc76977494bc2b09077f1bd5dd252f0901e5c007f1bd62d252f07a6
  | 6, 0, 5 => 0x7f1bd5dd25354901d5dfc6f5835dd252f09077f5fc6f577494bc241c007f1772f0900d81b67f1bd5dd49494bc241dfc6f5774950f2f09077f1bd5dd25418901e9dfc6f5b85dd252f09077f1f26f577494bc241dfc7edbd5dd252f09077f1bd5dd2524064165c007f1bd495062f02767f1bd5dd25418bc2b1e257f1bd5c9252f09077f1bd5dd2541890149dfc6f57a5dd252f0907
  | 6, 0, 6 => 0x7f1bd62d77494bc241dfc6f577539252f0907002177f1bd5dd254198006f577494bc1900c6001fc6f4bc2403609d9fc6f577591252f0907001fc6f5774945211d800895fc6f5774950667f1bd5dd253c8bc2c9dfc6f577494d52f09077f1bd5dd252f0901bddfc6f5774fd252f09077f1bd5dd252f0a3241dfc6f57d5dd252f09077f1eb6f577494bc241dfc6f5774ad252f0907
  | 6, 0, 7 => 0x1fc6f5965dd254199fc6f577494d82f0907845fc6f57749506241dfc6f577541252f09077f1bd5dd252f0ae241dfc6f57b5dd252f0907000007f1bd5dd251015fc6f58e5dd252f09077f1bd5dd252f090165dfc6f5b45dd252f09077f1bd5dd25478bc241dfc6f577495063c49070020b6f577494bc219a2582dbd5dd252f0907001fc74177494bc2019fc6f577494bc2a0907
  | 6, 0, 8 => 0x8a5fc6f577494bc241dfc70dbd5dd252f0907001fc735bd5dd252f19fc6f577494bc2949077f1bd5dd2539c90201c00001bd5dd254180c57f1bd6a9774fcbc241dfc6f56c599252f09077f1bd5dd25418cd2f1dfc6f577540bc284907002116f577494b22419fc6f5935dd252f090782dfc6f577494bc219dfc6f577495062f08677f1bd5dd4f494bc241dfc6f5aa5dd0f2f0907
  | 6, 0, 9 => 0x1fc6f577494a9241a0d7f1bd5dd252f09077f1cf5dd252f090219dfc6f5aa659252f0907845fc6f577494b2241dfc7b577495142f09077f1bd5dd3f2f0901d5dfc6f5774950f418bc77f1bd5dd67494bc241dfc6f5774950638c907881fc6f57749506241dfc6f577494bc240407001fc6f577494bc191a077f1bd5dd252f09077f1bd5dd252f0901a1dfc6f577494bc2d4907
  | 6, 0, 10 => 0x7f1bd5dd252f090001dfc6f58b5dd25418bc786dfc6f577494bc241c007f1bd5c9252f09067f1bd5dd25418a1241dfc6f5775a9252f09077f1bd5dd252f0b8241dfc7d5bd5dd252f09077f1bd5dd25308bc241dfc6f57759125418bc77f1bd5dd252f090179dfc6f5aa5dd502f09077f1bd5dd3f495062f1c007f1ed6f5774950667f1da6f577494bc241c007f1bd5dd254180c6
  | 6, 0, 11 => 0x7f1bd5dd252f0901b5dfc6f577495062406477f1bd5dd252f090049e1b6f5774951a2f0907000007f1bd5dd254195fc7b1bd5dd252f09077f1bd62177494bc241dfc6f5774b9252f09077f1bd68577494bc241dfc6f5774e9252f09077f1bd5dd252f090099dfc6f5b45dd25418bc77f1bd5dd252f090071e217f1bd5dd252f09077f1bd5dd2545106241dfc75dbd5dd252f0907
  | 6, 0, 12 => 0x1bd5dd25240520319fc6f577495062f04077f1bd5dd252f0901d1dfc6f577495062407577f1cf6f577494bc241dfc6f5895dd252f09077f1bd5dd25454bc241dfc6f577494bc2400177f1bd65177494bc241dfc6f5aa5dd254189077f1bd64577494bc241e1d7f1bd5dd252f09077f1bd5dd25418d82f1c007f1bd5dd25418a667f1bd5dd25378901e9dfc6f57754125418bc7
  | 6, 0, 13 => 0x86dfc6f577495062f1dfc6f57749506240367001fc6f577494bc11d9fc6f577521252f0907001fc6f5772f0640d99fc6f577494bc2406377f1f56f577495062f1c007f1bd5dd253cc9067f1f46f577494bc241dfc6f577494bc2649077f1da6f577495062f1dfc6f577494bc2c09077f1bd5dd252f090061e0b7f1bd5dd252f0907001fc6f5774951a4199fc6f577495062f0907
  | 6, 0, 14 => 0x7f1cb6f577494bc241e007f1bd5dd252f09077f1ca6f577494bc241dfc6f577494bc2c8907001fc6f5774950609d9fc6f5a15dd25418bc7001fc6f577494f22f19fc6f577494bc2402277f1bd6a977494bc1f5dfc769bd5dd252b09077f1bd5dd252f0b6241e2a7f1bd5dd252f09077f1bd5dd6c494bc241dfc6f577494c92f09077f1d26f577494bc241c007f1a25dd252f0906
  | 6, 0, 15 => 0x7f1e76f577494bc241c007f1bd5dd2536cbc67f1bd5dd252f0900b5c00001fc6f5774183657f1c86f577494bc241dfc7d9bd5dd252f0907001fc6f577494901499fc6f577495112f0907001fc6f577495061c58007f1bd5dd254188067f1bd5dd252f09001ddfc6f5774e1252f09076f5775b125468bc241c007f1bd5dd254181b67f1d06f577494bc241c007f1bd5dd25274906
  | 6, 1, 0 => 0x841fc6f577494bc241dff7f1bd5dd252f0907001fc6f5254189009d9fc6f577495062b09077f1bd5dd252f0901c1c007f1bd5dd25344bc6002256d177494bc2418007f177495062401b6809fc6f577494bc241e0b7f1bd5dd25418bc7001fc6f577494e52f19fc6f577494bc240567002106f577494bc2419fc6f577494bc2405877f1bd5dd2536cbc299dfc6f57759925418907
  | 6, 1, 1 => 0x7f1bd5dd252f07a1d5dfc6f5a95dd252f09077f1bd5dd44494bc241e0a7f1bd5dd252f09077f1bd5dd252f0900b1e177f1bd5dd252f090782dfc741bd5dd252f1dfc6f577494bc2909077f1d06f577495062f1dfc6f577494de2f09077f1bd5dd252f09e241dfc6f577495062f0b27895fc6f577494bc241e257f1b45dd252f09077f1bd5dd6c495062f1c00829bd5dd252f0906
  | 6, 1, 2 => 0x1fc6f577240520d99fc6f5965dd252f09077f1bd5dd252f0901cddfc79dbd5dd25418bc77f1bd5dd252fcbc241c006f5a75dd252f0906001fc6f577495061e99fc6f577494bc240197001fc6f577494641659fc6f5774f9252f09077f1bd5dd252f0901b9dfc6f577494b22b09077f1bd5dd252f0901fddfc6f577494bc2405377f1bd5dd252f0901f1c007f1bd5dd25418526
  | 6, 1, 3 => 0x1fc6f596494a62419fc6f577494bc2405177f1bd5dd252f0901b1c007f1bd5dd25418f16895fc76977494bc241dfc7bdbd5dd252f09077f1bd5dd252f0900e1dfc705bd5dd252f09077f1bd69d77494bc241dfc75dbd6d1774949077f1bd5dd25298a1241c006f577494bc2400c67f1bd5dd25418cd241dfc6f577494e72f09077f1bd5dd2541890219c007f1f5599252f0906
  | 6, 1, 4 => 0x7f1bd5dd252f086201dfc6f577591254189077f1bd5dd252f05211ddfc6f5774fd254189077f1bd5dd25438bc241dfc6f577494bc240217895fc6f577495062f1dfc7b5bd5dd252f09077f1bd5dd252f0900a1dfc6f577494bc2400c7829bd5dd252f090201c00845fc6f5774950667f1bd5dd2543d06241c007f1252f09009c1b67f1bd5dd252f090015dfc6f5925dd252f0907
  | 6, 1, 5 => 0x7f1bd5dd5049506241dfc751bd5dd252f09077f1bd5dd252f0a6241c007f1bd5dd3f2f0756001fc6f5774950638d800881fc6f5774950667f1bd5dd252f090139c007f1bd5dd252f0906001fc6f577494bc1019fc7b5bd5dd142f09077f1bd6d17749506241dfc6f58b5dd25418907001fc6f583494bc2419fc6f577495132f090785dfc6f577495062f1dfc6f5774cd2543cbc7
  | 6, 1, 6 => 0x7f1bd6a977494a9241c007f1bd639252f09067f1bd5dd6e494bc241c007f1bd5dd25418a167f1bd69977494bc241dfc6f577494bc280907845bd5dd252f0b2241dfc6f577494bc2401477f1bd5dd252f090019dfc6f5965dd25418bc77f1bd6c177494bc241dfc6f577495063609077f1bd6e977494bc241dfc6f9bd5dd252f09077f1bd5dd252f090231dfc6f577494bc240297
  | 6, 1, 7 => 0x7f1bd63d77494bc241dfc7b5bd5dd25418bc77f1bd5dd25418bc031dfc6f577494bc2a4907001bd5dcbc24036031a206f5775b1252f09077f1bd5dd2541890101dfc6f5955dd252f09077f1bd5dd25468bc241c007f1bd5dd25418646001fc6f5aa43cbc2419fc7ddbd5dd252f09077f1ee6f577494bc241c007f1bd5dd254510667f1bd5dd70494bc241c006f577495062f00c6
  | 6, 1, 8 => 0x7f1bd6857749506241c007f1bd5dd25418bc67f1bd5dd25320bc241dfc6f577494bc240277001fc6f577495061d59fc6f577469142f090786dfc6f57749506241dfc6f577494bc2d0907895fc74177494bc241dfc7d5bd5dd254189077f1bd5dd33494bc241dfc6f577501252f0907001fc6f5aa5dd254199fc769bd5dd254189077f1bd5dd252f09007ddfc7a9bd5dd252f0907
  | 6, 1, 9 => 0x865fc6f577494bc241c007f1cf5dd252f0906001fc6f577494c92f18007f1bd5dd254183667f1bd5dd252f0901f5c007f1bd5dcbc2403667f1bd61177494bc241dfc6f5775112543c907896116f577494bc241c007f1bd5dd372f09067f1bd5dd252f0901c5dfc6f577494bc2408077f1bd6b577494bc241dfc6f577495062f0a677f1bd5dd252f090045dfc6f577494bc2401b7
  | 6, 1, 10 => 0x7f1bd5dd252f090209dfc5dd66495142f09077f1bd5dd252f0901e1e1f7f1bd5dd252f0907895fc6f577480bc241dfc6f57752d252f0907001fc6f5252f06409d9fc6f577494f32f09077f1bd5f977494bc241dfc6f58b5dd252f07a77f1bd5dd25434bc241dfc6f5774ed252f0907001fc5dd252f06406da0b7f1bd5dd254189077f1bd5dd25469062f1dfc6a9a25dd252f0907
  | 6, 1, 11 => 0x7f1d06f57749506241dfc765bd5dd252f09077f1bd5dd252f090069dfc6f577495062f01b77f1bd5dd252f09d241dfc6f577495062c89077f1bd5dd252f090091dfc6f5965dd50494907001fc76977494ac2419fc6f577495062f02777f1bd5dd25344bc285c007f1bd5dd664950667f1bd5dd6c49506241dfc755bd5dd252f09077f1bd5dd252f090035dfc6f577494bc240027
  | 6, 1, 12 => 0x7f1bd5dd252f090181dfc79dbd5dd254189077f1bd5dd2f494bc241dfc6f5775b5252f0907815fc6f577494bc241dfc6f577494bc2407a77f1f36f577494bc241c00001fc6f525418275001fc6f577495062b18007f1bd5dd062f0366895fc6f577494b8241e227f1bd5dd252f09077f1bd5dd252f090149dfc6f577495062f0717000007f1774950606d5fc6f577495062f0807
  | 6, 1, 13 => 0x6f5aa69d77494bc241dfc6f577494bc2403377f1bd5dd252f090041dfc6f577494bc24c907871fc6f577494bc241e117f1bd5dd252f09077f1bd5dd3d494bc241c007f1bd5dd252405967f1bd5dd252f090029dfc6f577494f12f09077f1c46f577494bc241dfc741bd5dd252f08077f1bd5dd252f090155e257f1bd5dd252f08c7001fc6f577494d52419fc6f58b494bc2407a7
  | 6, 1, 14 => 0x7f1bd5dd252f09019ddfc6f577494bc2400477f1bd6d977494bc241e0b6f577494bc2408677f1bd5dd25418bc149dfc74177494bc2408077f1bd5dd252f09002de177f1bd5dd25418907001fc6f577480bc2419fc6f577494bc2402577f1cd6f5b45dd252f1c007f1bd5dd25418cd67f1bd5dd252f090221c007f1bd5dd50284906001fc6f57749506219a257f1bd5dd25418907
  | 6, 1, 15 => 0x1fc6f577591254199fc6f577494bc2402b77f1bd5dd372f0901e9c007f1bd49490148276001fc6f5774fd254199fc6f5965dd254189077f1bd5dd252f090081c007f1bd5dd2543d0667f1bd5dd3f494bc1d5dfc6f577494bc240657001fc6f577494901019fc6f577494e32f0907881fc6f577494bc241c007f177494901481b67f1bd5dd25418bc1e9dfc6f5775c9252f0907
  | 6, 2, 0 => 0x7f1bd5dd252f09f241e106f577494bc2b0907001fc6f5b45dd254199fc6f577494f3240867001fc75dbd5dd252419fc6f577535252f0907001fc6f58b5dd254199fc6f577495063c4bc77f1c06f577494bc241dfc735bd5dd252f09077f1bd5dd25450bc241c006f577495062400c67f1bd5dd25460bc241dfc6f577531252f0907001fc6f577494b82419fc6f577494bc284907
  | 6, 2, 1 => 0x7f1bd5dd29494bc241dfc6f577494bc2709077f1e96f577494bc241dfc6f5aa5dd252f09077f1ed6f57749506241dfc6f577495062400c7001fc6f577495063619fc6f5774951c2f0907845fc6f577495062f1c007f1bd5dd252f08c6001fc6f577541254199fc6f58e494bc2849077f1bd6a92543cbc241dfc6f577494bc2406477f1bd659252f0a6241dfc6f577494e52f0ac7
  | 6, 2, 2 => 0x7f1bd5dd252f090229c007f1bd5dd254184067f1bd5dd25418e32f1e207f1bd5dd25418bc77f1bd5dd252f090131dfc6f577494bc2404f77f1bd5dd252f0901d5e247f1bd5dd252f09077f1bd5dd27494bc241dfc6f5774a1252f09077f1bd5dd252f09020ddfc6f5aa62d252f09077f1d95dd252f0b2241dfc6f577494bc2406a77f1bd60d252f0901d5dfc6f577494bc2bc907
  | 6, 2, 3 => 0x7f1bd5dd252f0900d9dfc6f5a25dd252f0907001fc7d5bd5dd254198007f1bd5dd33494bc67f1bd5dd25418bc285dfc6f5774dd252f09077f1bd5dd252f090225dfc6f577494bc2402f7001fc769bd5dd25419a277f1bd5dd252f09077f1bd60177494bc241dfc6f5774f1252f09077f1bd5dd25314bc241dfc6f57749506298907001fc7b577450bc2418007f1bd5dd25418906
  | 6, 2, 4 => 0x7f1bd5dd25418bc191c0086dbd5dd1a2f0906001fc6f5a15dd254198005dd252f09006c0c67f1bd5dd25451062f1dfc6f577494bc2400e70021b7f1bd5dd254199fc6f58a5dd252f0907
  | 7, 0, 0 => 0x7f1bd5dd25418bc241c00001fc6f57749506586dfc6f577494bc241dfc7d5bd5dd252f09077f1da6f577494bc241c007f1bd5dd252f06467f1bd5dd50494bc241dfc6f5b45dd252f09077f1bd62d77494bc241dfc6f5774fd252f09077f1bd5dd2543cbc241dfc6f577494bc240867001fc6f5252f09009d9fc6f577494bc2b0907001fc5dd252f09006d9fc6f577599252f0907
  | 7, 0, 1 => 0x7f1bd5dd252f09006dc007f1bd5dd25418bc67f1bd5dd252f09009ddfc6f5774951a2f09077f1bd5dd252f0a6241c007f1bd5dd252f09067f1ed6f577494bc241dfc6f577494bc2400c7001bd5dd252f0900319fc6f5965dd252f0907895fc6f577494bc241c007f1bd5dd252405267f1d06f577494bc241dfc6f577494bc2c89077f1bd5dd6c494bc241e0b7f1bd5dd252f0907
  | 7, 0, 2 => 0x7f1bd5dd252f0900d9c007f1bd5dd254189067f1bd5dd252f0901d5dfc6f5aa5dd252f09077f1bd5dd252f090191dfc6f577495142f09077f1bd5dd252f0a1241e207f1bd5dd252f0907845fc6f577494bc241dfc6f577494bc2407a77f1bd5dd252f090149c007f1bd5dcbc2403667f1bd5dd252f0901c5dfc6f577494bc240807
  | 8, 0, 0 => 0x7f1bd5dd252f0906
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
  | 0, 0 => 0x3cf0f3c000000033cccf3000003fcc3330c000003fc30f0c3000003fc003000000003c3f00fc00000003ff0003f000000000fffff
  | 0, 1 => 0xff000000300000f0fc00000fc0000ffc0000003f000003ffffffff000003fff00000000003c00fffc00000003c0ff03f00000003ffcfff
  | 0, 2 => 0xfc03ffcfff0000fc000fcfff0000f003cf0f3c0000f0000f0f3c0000cc033cccf30000cc000cccf300ff300003330c00ff0c0000f0c3
  | 0, 3 => 0xf0f0c3c300003030f003c000000ff00fc03f0000000ffffffffffff00fffc000fffff00fffc0000000000f000000fffc0000f00000ff03f
  | 0, 4 => 0xff0ffc3ff0003fff0ffc00000000ff00003ff00000000f003c00003ffc00fc03f0003ff000f003c0003ccc00cc03300033330f303cc0000c
  | 0, 5 => 0xf000f003c00f00cc00cc03300cf3cc00cc03300cc033f033c0c003000ff00fc03000c003f003c0000000fffffc3fffffffff0fffffffffff
  | 0, 6 => 0xfff0fffffffffffff0ffc3f00fc0fff0fc00000000ff0003c3f0000000f003c0000fc0fc00fc03f00ffffc00fc03f00fc0f000f003c00f3c
  | 0, 7 => 0x3ff0000000000030003fff00000030003fc00000000f003c0003000000f003c00303f000f003c003000fffffffff00fffffffffc3ffffff
  | 0, 8 => 0xc000c0030c0c3fffffffff03fc000f003c0003fc0fffffffff0303f03fffffc0fffff03fffc0000000003ff03ffffffff03ff03fc003000
  | 0, 9 => 0xf0003fc30000000f003c000f0c0000f003c00f03f000f003c00f003cc00cc0330ccc3cc00cc0330c0f30c00cc003cccf30c000c033cccf3
  | 0, 10 => 0xf003c000ffc0fffffffff0f0ff0ffffffc3fffff0ffffc000000000fff0fffffffff0fff0ffc30f0c30fff0c000000000f0003fff00000
  | 0, 11 => 0xf003c03303f000f003c03300cf000f003c30f0cf000f003c3033c3000f000cf0f3c30003003cf0f3c30003000c3030cfffffffff0ffc3
  | 0, 12 => 0x33fffffccfffff33fffc0000000033ff33ffffffff33ff33fcc3330c33ff3000000000330003fff00000330003fcc0000000f003c0033300
  | 0, 13 => 0xc0000003000000000000000c0c00000000000c00303fff3ffcf3f3cf3c003c00f3c3cffffffffff33fcc00f003c0033fc0fffffffff3333f
  | 0, 14 => 0xc000c0030ccc330c000c003cc0f3000000000cc0330000000000000000000000000000000000000cc000c000c0030c0c30c000c000000000
  | 0, 15 => 0xcc000000000000c000c0030cccf3000000000cccf3c000c0030cccf00c000c003cccc3000000000cccc00000000000000000000000000000
  | 1, 0 => 0xcc00cc0030c0c3cc00cc00000000cc0000033cccf3cc0000033cccc0cc0000033cc033cc00c0033c0c30cc000c0330c0c3cc000003300000
  | 1, 1 => 0xcc00cc033cccc0cc00cc033cc033cc00cc033c0c30cc00cc03300000cc00cc000cccf3cc00cc000cccc0cc00cc000cc033cc00cc030c0c30
  | 1, 2 => 0xff00fc03fcccf3ccfffc033fffffcc00fc03ffcfffcc00fc033fcfffcc00cfffffffffcc00cc03ffcfffcc00cc033fffffcc00cc033cccf3
  | 1, 3 => 0xf0000cfffcfff3cfcf3fff0ffc3fccff3fc00fc03fccffffc00fc03fccff3ff0ffc3ffcccfffc00fc03fcccff
  | 1, 4 => 0x30003000cf0f0c000000000f0f000000000000000000000000000000c000c0030f0c3c30003000cf033c000000000f003c00000000000000
  | 1, 5 => 0xf0000003cf003cf000c003cc0c30f0003003c3030cf0000003c00000f0000000000000c000c0030f0f3c000000000f0f3cc000c0030f0f30
  | 1, 6 => 0xf000f0000f0f3cf000f0000f0f00f000f0000f003cf000f0030c0c30f000f000c3030cf000f000000000f0000003cf0f3cf0000003cf0f00
  | 1, 7 => 0xf000f3fffffffff000f003ffcffff000f003cffffff000f003cf0f3cf000f003cf0f00f000f003cf003cf000f003cc0c30f000f003c00000
  | 1, 8 => 0xfc00fc03ff0ffffc00fc03ff0ffcff0ffc3fff0f3ffc00fc03ff0f3fff00fc03ff0f3cf0fffc03cffffff000fc03ffcffff000fc03cfcfff
  | 1, 9 => 0xcc00cc033cccf3cc00cc033fccf3000000000fc03f0000000000000000000000000000000000000fc000f3fff3ffcf3f3cfff0ffc3ff0ffc
  | 1, 10 => 0xf000f003cfcf3ff000f003cf0f3cf000f003cf0f3cf000f003cfcf3ccc00cc033fccffcc00cc033cccf3
  | 1, 11 => 0xfcffff000f003cfcffcf000f003cf0f3cf000f003cf0f3ccc00cc033fcff3cc00cc033cccf3cc00cc033cccf3000000000fcfc0
  | 1, 12 => 0xfc00f003ff0f3cfc00f003cf0f3cfc00cc03fcccf3fc00cc033cccf3fc000003f00000fc000000000000f000f003cfcfffcc00cc033fcfff
  | 1, 13 => 0xfc00cc03ffcffffc000003ffcffffc00f003ffcffcfc00cc03ffcff3fc000003ffcfc0fc00f003ffcf3ffc00cc03ffccfffc000003ffc03f
  | 1, 14 => 0xfc00fc000fcfc0fc00fc03cfcf3ffc00fc033fccfffc00fc000fc03ffc00fc03cf0f3cfc00fc033cccf3fc00fc00000000fc00f003ffcfff
  | 1, 15 => 0xfc00fc03ff0f3cfc00fc03fcccf3fc00fc03f00000fc00fc03cfcffffc00fc033fcffffc00fc000fcffffc00fc03cfcffcfc00fc033fcff3
  | 2, 0 => 0xfc00fc03fffffffc00fc03ffcffffc00fc03ffcffcfc00fc03ffcff3fc00fc03ffcfc0fc00fc03ffcf3ffc00fc03ffccfffc00fc03ffc03f
  | 2, 1 => 0xff0000000000000000000000000000000fff0ffc3ffcfffff0ffc3fffcfffff00fc03ffcffffcfffc03fffffffc00ffffffffff
  | 2, 2 => 0x3c0fc03f0000003c0f003c0000003c0cc0330000003c00000000000000000000000000000ff03f000000000ff03c000000000ff033
  | 2, 3 => 0xf00000ff03f000f00000ff000000f00000fc03f000f00000f003c000f00000cc033000f00000000000000003c0ff03f0000003c0ff000
  | 2, 4 => 0xf03ffffffff000f003c0fffff000f003c0ff03f000f003c0ff000000f003c0fc03f000f003c0f003c000f003c0cc033000f003c000000
  | 2, 5 => 0xffcc0c00fc03f0ffc3f000f003c0ffc3f33ff33fccff33f0fff0ffc3ff0ff03ff03fc0ff03fff0ffc3ffff03f00fffc3c0fffff
  | 2, 6 => 0xf003c0ffcff000f003c0ff03f000f003c0ff03fcc00cc033ffcffcc00cc033ffcf3cc00cc033cccf3cc00cc033cccf3000000000ffcf3
  | 2, 7 => 0xcc0fcc3f3ffcffcc0fcc3c0ff03fcc0fcc033cccf3cc0fcc00000000cc0f003f3ff03fcc00cc3f3cccf3cc00cc033cccf3cc00003f300000
  | 2, 8 => 0xf003c0ff03f000f003c0ff03ff000f003cfff3ff000f003cfff3cf000f003cf0f3cf000f003cf0f3c000000000fff3c000000000fff00
  | 2, 9 => 0xf00ff03c0ff03ff00ff003cf0f3cf00ff000000000f00f003fcff03ff000f03fcf0f3cf000f003cf0f3cf000003fc00000000f003c0fff3f
  | 2, 10 => 0xfc00fc03ffcffff000f003cfffffcc00cc033fffff000000000ffffff000f003cffffccc00cc033ffff3000000000fffc0f00ff03fcfff3f
  | 2, 11 => 0xfc00fc3fffcffffc00fc03ffcffffc00003ff00000000f003c0fffff000f003c0ff03f000f003c0ff03ffc00fc03fffffffc00fc03ffcfff
  | 2, 12 => 0x3c00cccc0000003c000000000000000000000fc0ffc3ffffffffc0ffc3c0ff03ffc0ffc03ffcffffc0ffc00000000fc0f003ffff03f
  | 2, 13 => 0xf000000fcfc000f000000f0f0000f000000cccc000f00000000000000003c00fffc0000003c00ff000000003c00fcfc0000003c00f0f00
  | 2, 14 => 0xf003c00fffc000f003c00ff00000f003c00fcfc000f003c00f0f0000f003c00cccc000f003c000000000f000000fffc000f000000ff000
  | 2, 15 => 0xf003c00ffff033ff33fccfffcc0fff0ffc3fffc303ff03fc0fffc0fff0ffc3ffffc000ffffc00fffff00f003ffffffff00f003c00fffff
  | 3, 0 => 0xccf003c33fffc0cc00cfc33cccf3cc00cc033cccf3cc0003c330000000f003c00ffff300f003c00fffc000f003c00fffc0c0f0c3c30ffff0
  | 3, 1 => 0xf00003c3c0000000f003c00ffffc00f003c00fffc000f003c00fffc0ccf0cfc33ffff3ccf0cfc00fffc0ccf0cc033cccf3ccf0cc00000000
  | 3, 2 => 0xf003c00fffc0f0f0f3c3cffffcf0f0f3c00fffc0f0f0f003cf0f3cf0f0f000000000f0f003c3cfffc0f000f3c3cf0f3cf000f003cf0f3c
  | 3, 3 => 0xfcf0fc03ffcffffcf0fc00000000fcf003c3ffffc0fc00ffc3ffcffffc00fc03ffcffffc0003c3f0000000f003c00fffff00f003c00fffc0
  | 3, 4 => 0xff000000000000f003fc0fffc000f003c00fffc0000f03fc0ff03f000f003c0ff03f000003fc000000fcf0ffc3fffffffcf0ffc00fffc0
  | 3, 5 => 0xf0fff000000000f00003ffc00000ccffcfff3fffffccffcc00000000cc0003ff30000000ff03fc0fffff00ff03c00fffc000ff003c0ff03f
  | 3, 6 => 0xff000003f00000ff000003c00000ff000003300000ff000000000000fcfffffffffffffcfffc00000000fc0003fff00000f0fff3ffcfffff
  | 3, 7 => 0xff00fffff00000ff0003ffffffffff0003fff00000ff0003fc000000ff0003c3f00000ff0003c0000000ff00003ff00000ff00003c000000
  | 3, 8 => 0xff0003fff00000ff00c3fffc0c30ff00c3fff00000ffff33fff3330cffff0ffff0f0c3ffff03fff03000fff0fffff00fc0ff0ffffff0003f
  | 3, 9 => 0xff00cffff00000ff00cc03fcccf3ff00cc033cccf3ff00cc03300000ff00cc00000000ff0003fffcccc0ff0003fff00000ff0003fffcc033
  | 3, 10 => 0xff00f003cf0f3cff00f003c00000ff00f000000000ff0003ffff0f00ff0003fff00000ff0003ffff003cff0003fff00000ff00cffffcccf3
  | 3, 11 => 0xff00fc00000000ff0003ffffcfc0ff0003fff00000ff0003ffffc03fff0003fff00000ff00f3ffff0f3cff00f3fff00000ff00f003ff0f3c
  | 3, 12 => 0xff00ffffffcfffff00fffff00000ff00fc03ffcfffff00fc03ff0f3cff00fc03fcccf3ff00fc03f00000ff00fc03cf0f3cff00fc033cccf3
  | 3, 13 => 0xff0ff3ffffff3fff0fcffffffcffff0f03fffff03fff0f03fff00000ff0f003c0ff03fff0f0000000000ff0003fffff000ff0003fff00000
  | 3, 14 => 0xfff0f3fffffffcfff0cffffffff3fff003ffffffc0fff003fff00000fff003c00fffc0fff00000000000ff0fffffffffffff0ffc00000000
  | 3, 15 => 0xfffffc3ff0003ffffffc03f00000fffffc000ffffffffffc00000000ffff03ffffffffffff0000000000fff0fffffffffffff0fc00000000
  | 4, 0 => 0xfffffc000cc033fffffc00000000fffffc030c0c30fffffc03000000fffffffcc3330cfffffffc30f0c3fffffffc003000ffffffc3f00fc0
  | 4, 1 => 0xfffffc000f0f00fffffc00000000fffffc000f003cfffffc00000000fffffc033cccf3fffffc03300000fffffc000cccc0fffffc00000000
  | 4, 2 => 0xfffffc03ffcffffffffc03f00000fffffc000fcfc0fffffc00000000fffffc000fc03ffffffc00000000fffffc03cf0f3cfffffc03c00000
  | 4, 3 => 0xffffffc0000000fffffc3ffffffffffffc3fcfff3ffffffc3f3ffcfffffffc3c0ff03ffffffc3c000000fffffc000ff000fffffc00000000
  | 4, 4 => 0xffffffffff0f3cfffffffffcccf3fffffffff00000fffffffc0fffffffffffc3ffffffffffffc3cffffcffffffc33ffff3ffffffc00fffc0
  | 4, 5 => 0xffffffffffffc0fffffffffff03fffffffffffcfff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x8bc505140000004734445100000198c111040000015430504100000110001000000000c2a005400000000d50001500000000000000
  | 0, 1 => 0x4400000020000030a800000a800003540000002a000001dff55555000001dff55555000001d2a555400000011d555015000000cff54555
  | 0, 2 => 0x33fccfffcfff0033fc000a8aaa0022f08bcf0f3c0022f0000a0a280011cc473cccf30011cc000888a20066300002220800550c0000a082
  | 0, 3 => 0x509042410000301080020000000000000000000000077fddfffffff0077fc000aaaaa0077fc000aaaaa0074a8000aaa80004754000aa02a
  | 0, 4 => 0x550b542d50003f550b542000002a5508002d500015550b542d50003f5403540d50003f5002500940003c44014405100033110a102840000c
  | 0, 5 => 0xa020a082800f00cc11cc47300cf388108842200cc022a022808003000a900a402000c002800200000000557ffc2d5aaabf550b55fff5557f
  | 0, 6 => 0xaab0abdff55fd5aab0aac2a00fc0aab0aa00000a80aa8002c2a00540aab0aac2a00fc0fc33fccff00fffa830a8c2a00fc0f022f08bc00f3c
  | 0, 7 => 0x3cc0220002000038803fff555550388033000100002c40310003000554f553d50303f014c0130003000ffbbfeeff00fffaaf7fec2aaafea
  | 0, 8 => 0xc110c4430c0c3abfcabf2a03fc0aaf4abd2a03fc057cf573d50303f03ffff300abaaa03fffe200aaaaa03cc03fff5755503cc0330003000
  | 0, 9 => 0xf8803743050410ad40b5020f0c0554f553d50f03f054d053410f0038c118c4630ccc34c114c4530c0f30c11cc4438c8e30c110c4734c4d3
  | 0, 10 => 0xaaf4abd2a0ffc05fdf5f7d70f0ff0fffff743afaeb0ffffe200aaaaa0fdd0ffff5f5d70fdd0f7430f0c30fdd0e2000a0820f8803fff55555
  | 0, 11 => 0x554f553d53303f114e113843300cb022b08ac30f0c70227089c3033c3022f088cb0b2c3022308bc7071c30223088c3030caffdaff6b0ffc3
  | 0, 12 => 0x33ffffb8cbbbae33fffe200aaaaa33ee33fff7775d33ee33b8c3330c33ee3220022208338803fff55555338803b8c1110422e42390833300
  | 0, 13 => 0xc0000003040410800080020c0c00400040010c00303fff3ffcf3f3cf3c333cccf3c3cfbbfebbfae33fccaaf4abd2a33fc077ef77bdd3333f
  | 0, 14 => 0xc401c4071ccc334c114c453cc0f3440144051cc0334401440008802244000005144011000000000cc000c000c0030c0c30c000c000080820
  | 0, 15 => 0xcc000000000000cc11cc473cccf3cc11cc473cccf3c810c8432cccf08c118c463cccc3881088422cccc08810880008888088000042244440
  | 1, 0 => 0xcc11cc4438c8e3cc11cc000888a2cc11cc473cccf3cc1088473cccd1cc0144473cc473cc00c0473c4c71cc110c4734c4d3cc000047344451
  | 1, 1 => 0xcc11cc473cccf3cc11cc473cccf3cc11cc473cccf3cc11cc473cccf3cc11cc473cccf3cc11cc422ccce2cc11cc051cc8b3cc11cc030c8cb2
  | 1, 2 => 0xcc11cc473cccf3cc77fc473eeefbcc33fccfffcfffcc33fc473ecefbcc11cddffdddf7cc11cccffdcdf7cc11cc473cccf3cc11cc473cccf3
  | 1, 3 => 0x50000009450014000000000f0000cfddcf773cfcf3eeb1eec7bccff3fc33fccffccfffec31ecc7bccff3dd1bdc6f7cccffdc13dc4f7cccff
  | 1, 4 => 0xb022b08acf0f0ca020a0828f0f00a020a0000a0a00a0000082850500d002d00b4f0c3c70227089cf033c500250094f003c500250000a0028
  | 1, 5 => 0xf002508bcf053cf000c08bcd0d34f022308bc7071cf000008bc50514f0000000000000f022f08bcf0f3cf022f08bcf0f3ce020e0838f0f30
  | 1, 6 => 0xf022f08bcf0f3cf022f0828f0f28f022f0094f0a3cf022f0030e0e38f022f088cb0b2cf022f0000a0a28f022f08bcf0f3cf020a08bcf0f14
  | 1, 7 => 0xf022f1dfff5f7df022f0cfff4f7df022f08bcf0f3cf022f08bcf0f3cf022f08bcf0f3cf022f08bcf0f3cf022f08bcf0f3cf022f08bcf0f3c
  | 1, 8 => 0xfc33fccfff0ffff832f8cbef0ffcf52bf4afdf0f3ff423f48fdf0f3ff022f08bcf0f3cf077fc8bcfafbef033fccfffcffff033fc8bcf8fbe
  | 1, 9 => 0xdc11cc4f7dccf7cc11cc473fccf35403540d5fc03f540354000a802a5400000d554015000000000fc000f3eef3bbcf3f3cfab2facbef0ffc
  | 1, 10 => 0xa830a8000a8a80a80000c2a54540f423f48fdfcf3ff423f48bcf8f3ef422f08fdf4f3df022f08bcfcf3cdc13dc4f7fccffdc13dc473eccfb
  | 1, 11 => 0xfc33fccfffcffff832f8cbefcffcf832f88bcf8fbcf822f0cbef4f7cec31ecc7bfcff3ec31ec473ecef3ec11ccc7bdcdf3a830a8c2afcfc0
  | 1, 12 => 0xfc22f0cfff4f7dfc22f08bcf0f3cfc11cccffdcdf7fc11cc473cccf3fc0000cff54555fc000000000000fc33fccfffcffffc33fccfffcfff
  | 1, 13 => 0xfc33fccfffcffffc33fccfffcffffc32f8cfffcffdfc31eccfffcff7fc30a8cfffcfd5fc23f4cfffcf7ffc13dccfffcdfffc0354cfffc57f
  | 1, 14 => 0xfc33fcc2afcfeafc33fc8fdfcfbffc33fc4f7fcefffc33fc0d5fcabffc33fc8bcf8fbefc33fc473ecefbfc33fc000a8aaafc33fccfffcfff
  | 1, 15 => 0xfc33fccfffcffffc33fccfffcffffc33fccfffcffffc33fccfffcffffc33fccfffcffffc33fccfffcffffc33fccbefcffefc33fcc7bfcffb
  | 2, 0 => 0xfc33fccfffcffffc33fccfffcffffc33fccfffcffffc33fccfffcffffc33fccfffcffffc33fccfffcffffc33fccfffcffffc33fccfffcfff
  | 2, 1 => 0x4401100ff000004400000aa00000000110055000feb3fecfffcffffd3bfcefffcffffc33fccfffcffffc77fccfffeffffc33fddfffdfff
  | 2, 2 => 0x550b553d5fd03f550a513d5f503d5509453d5dd0375508013d555015550800200000005447551d5ff03f504651194ff03c444545151ff033
  | 2, 3 => 0x554f553d5ff03f554f55300ff02a554f542d5fe03f554f54294fa03e554f54251ee03b554f54200aa02a554f553d5ff03f554c013d5ff015
  | 2, 4 => 0x554f55fffff57f554f553d5ff03f554f553d5ff03f554f553d5ff03f554f553d5ff03f554f553d5ff03f554f553d5ff03f554f553d5ff03f
  | 2, 5 => 0x885489522ffcc0d54fd53f5ffc3fd54fd53f5ffc3f77ef77bddff33f5fdf5f7d7ff0ff57cf573d5ff03f554f553d5ff03f557ffd3d5ffabf
  | 2, 6 => 0xdd5fdd7f7ffcffdd5fdd3d5ff8bfdd4f557f7ff47fdc57dd5f7ffcffcc55cd573ffcf3cc55cc473eecf3cc11cd573ddcf3cc55cd573ffcf3
  | 2, 7 => 0xdd5fdd7f7ffcffdd5fdd3d5ff8bfdd5fdc673eecfbdd5fdc200aa8aadd4f557f7ff47fdd19cd7f7ddcf7dd19cc673cccf3dd08017f755455
  | 2, 8 => 0xf56ff53d5ffa3ff54f55bfdff53ff467f59fdfff3ff066f19bcfff3cf066f08bcfaf3cf022f19bcf5f3cf066f19bcfff3ca064a1928fff00
  | 2, 9 => 0xf56ff53d5ffa3ff56ff4abcfaf3ef56ff4200aaa2af54f55bfdff53ff52af1bfdf5f3df52af0abcf0f3cf50801bfd55515f56ff5bfdfff3f
  | 2, 10 => 0xfc33fddfffdffffc77fddffffffffc77fddffffffffc77fddffffffff876f9dbeffffcec75edd7bffff3a874a9d2afffc0f56ff5bfdfff3f
  | 2, 11 => 0xfd3bfdffffdffffd3bfcefffcffffd0801fff55555fd7ffdfffffffffd7ffd3d5ffabffd4f55fffff57ffc77fddffffffffc77fccfffefff
  | 2, 12 => 0xaa908bd2adddc0aa8003d2a55540aa800200000000fd7ffdfffffffffd7ffd3d5ffabffd7ffcefffeffffd7ffc200aaaaafd4f55fffff57f
  | 2, 13 => 0xaaf4aac2afefc0aaf4aa828faf80aaf4aa422eeec0aaf4aa000aaa80aaf4abd2afffc0aac403d2aff540aab0abd2afdfc0aaa0a3d2af5f40
  | 2, 14 => 0xaaf4abd2afffc0aaf4abd2afffc0aaf4abd2afffc0aaf4abd2afffc0aaf4abd2afffc0aaf4abd2afffc0aaf4abd2afffc0aaf4ab100ffa80
  | 2, 15 => 0xeaf4ebd3affff0bbfebbfaefffccaffdaff6bfffc3abfcabf2afffc0aaf4abd2afffc0aaf7ffd2afffeaaaf4abdfffffd5aaf4abd2afffc0
  | 3, 0 => 0xeef4abd7bfffd1ee91cfd7bdddf3ee91ce473cccf3ee8003d7b55551eef5efd7bffff3eef5efd2afffe2eef4abd7bfffd1eaf4ebd3affff0
  | 3, 1 => 0xfa8003dbe55554faf6fbdbeffffcfaf6fbd2afffe8faf4abdbefffd4eef5efd7bffff3eef5efd2afffe2eef5ee473eeef3eef5ee000aaaa2
  | 3, 2 => 0xfef4abdfffffd5faf6fbdbeffffcfaf6fbd2afffe8faf6fa8bcfafbcfaf6fa000aaaa8faf4abdbefffd4faa2f3dbef5f7cfaa2f28bcf0f3c
  | 3, 3 => 0xfef7fecfffeffffef7fe000aaaaafef4abdfffffd5feb3ffdfffdffffeb3fecfffcffffe8003dff55555fef7ffdffffffffef7ffd2afffea
  | 3, 4 => 0xfffffe200aaaaafffcabffffffd5fffcabf2afffc0ffcf57fffff57fffcf573d5ff03fff8803fff55555fef7ffdffffffffef7ffd2afffea
  | 3, 5 => 0xfffffe200aaaaaff8803fff55555fffffffffffffffffffe200aaaaaff8803fff55555fffffffffffffffffffff2afffeaffffff3d5ffabf
  | 3, 6 => 0xff8802eff54555ff8802abc50514ff880267344451ff880220000000fffffffffffffffffffe200aaaaaff8803fff55555ffffffffffffff
  | 3, 7 => 0xff8803fff55555ff8803fff55555ff8803fff55555ff8803fff55555ff8803fff55555ff8803f2a55540ff8803fff55555ff88033d555015
  | 3, 8 => 0xff8947fffdd577ff88c3fffd5d75ff88c3fffd5d75ffee33fff7775dffdd0ffff5f5d7ffcc03fff57555ffb8abfff55fd5ff8b57fff5557f
  | 3, 9 => 0xff99cffffdddf7ff99ceeffdcdf7ff99ce673cccf3ff99ce673cccf3ff99ce200888a2ff988bfffdddd5ff988bfffdddd5ff8947fffdd577
  | 3, 10 => 0xffaaf2abcf0f3cffaaf2abcf0f3cffaaf2200a0a28ffa8a3ffff5f55ffa8a3ffff5f55ff8a53ffff557dff8a53ffff557dff99cffffdddf7
  | 3, 11 => 0xffbbfe200a8aaaffb8abffffdfd5ffb8abffffdfd5ff8b57ffffd57fff8b57ffffd57fffaaf3ffff5f7dffaaf3ffff5f7dffaaf2efff4f7d
  | 3, 12 => 0xffbbffffffdfffffbbffffffdfffffbbfeefffcfffffbbfeefffcfffffbbfeefffcfffffbbfeefffcfffffbbfeabcf8fbeffbbfe673ecefb
  | 3, 13 => 0xffeff7ffffff7fffdfdffffffdffffcf57fffff57fffcf57fffff57fffcf573d5ff03fffcf56200aa02affcc03fffff555ffcc03fffff555
  | 3, 14 => 0xfffefbfffffffdfffdeffffffff7fffcabffffffd5fffcabffffffd5fffcabf2afffc0fffcaa200aaa80fffffffffffffffffffe200aaaaa
  | 3, 15 => 0xfffffe2d5aaabffffffe200aaaaafffffe200aaaaafffffe200aaaaafffffffffffffffffffe200aaaaafffffffffffffffffffe200aaaaa
  | 4, 0 => 0xfffffe251eeabbfffffe251eeabbfffffe230eaebafffffe230eaebaffffffb8cbbbaeffffff743afaebffffff300abaaafffffee2aaafea
  | 4, 1 => 0xfffffea28fafaafffffea28fafaafffffe294faabefffffe294faabefffffe673eeefbfffffe673eeefbfffffe622eeeeafffffe622eeeea
  | 4, 2 => 0xfffffeefffeffffffffeefffeffffffffee2afefeafffffee2afefeafffffe2d5feabffffffe2d5feabffffffeabcfafbefffffeabcfafbe
  | 4, 3 => 0xfffffff2afffeaffffffffffffffffffffbfdfffbfffffff7f7ffeffffffff3d5ffabfffffff3d5ffabfffffff300ffaaaffffff300ffaaa
  | 4, 4 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbeffffefffffff7bffffbfffffff2afffea
  | 4, 5 => 0xffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 555 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 555 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 555 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 555 then wireAt i else 0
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
private theorem z2_c0 : span (Z 2) 6 0 = true := by decide +kernel
private theorem z2_b0 : ∀ i, 0 ≤ i → i < 6 → Z 2 i = true := span_ok z2_c0
private theorem z2 : ∀ i, 0 ≤ i → i < 6 → Z 2 i = true := z2_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c0 : span (Z 3) 28 0 = true := by decide +kernel
private theorem z3_b0 : ∀ i, 0 ≤ i → i < 28 → Z 3 i = true := span_ok z3_c0
private theorem z3 : ∀ i, 0 ≤ i → i < 28 → Z 3 i = true := z3_b0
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
private theorem z4_c10 : span (Z 4) 24 320 = true := by decide +kernel
private theorem z4_b10 : ∀ i, 320 ≤ i → i < 344 → Z 4 i = true := span_ok z4_c10
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := range_split z4_b0 z4_b1
private theorem z4_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 4 i = true := range_split z4_b2 z4_b3
private theorem z4_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 4 i = true := range_split z4_b4 z4_b5
private theorem z4_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 4 i = true := range_split z4_b6 z4_b7
private theorem z4_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 4 i = true := range_split z4_b8 z4_b9
private theorem z4_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 4 i = true := range_split z4_m0_0 z4_m0_1
private theorem z4_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 4 i = true := range_split z4_m0_2 z4_m0_3
private theorem z4_m1_2 : ∀ i, 256 ≤ i → i < 344 → Z 4 i = true := range_split z4_m0_4 z4_b10
private theorem z4_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 4 i = true := range_split z4_m1_0 z4_m1_1
private theorem z4_m3_0 : ∀ i, 0 ≤ i → i < 344 → Z 4 i = true := range_split z4_m2_0 z4_m1_2
private theorem z4 : ∀ i, 0 ≤ i → i < 344 → Z 4 i = true := z4_m3_0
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
private theorem z5_c28 : span (Z 5) 20 896 = true := by decide +kernel
private theorem z5_b28 : ∀ i, 896 ≤ i → i < 916 → Z 5 i = true := span_ok z5_c28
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
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 5 i = true := range_split z5_m0_6 z5_m0_7
private theorem z5_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 5 i = true := range_split z5_m0_8 z5_m0_9
private theorem z5_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 5 i = true := range_split z5_m0_10 z5_m0_11
private theorem z5_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 5 i = true := range_split z5_m0_12 z5_m0_13
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 5 i = true := range_split z5_m1_4 z5_m1_5
private theorem z5_m2_3 : ∀ i, 768 ≤ i → i < 916 → Z 5 i = true := range_split z5_m1_6 z5_b28
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m3_1 : ∀ i, 512 ≤ i → i < 916 → Z 5 i = true := range_split z5_m2_2 z5_m2_3
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 916 → Z 5 i = true := range_split z5_m3_0 z5_m3_1
private theorem z5 : ∀ i, 0 ≤ i → i < 916 → Z 5 i = true := z5_m4_0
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
private theorem z6_c18 : span (Z 6) 8 576 = true := by decide +kernel
private theorem z6_b18 : ∀ i, 576 ≤ i → i < 584 → Z 6 i = true := span_ok z6_c18
private theorem z6_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := range_split z6_b0 z6_b1
private theorem z6_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 6 i = true := range_split z6_b2 z6_b3
private theorem z6_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 6 i = true := range_split z6_b4 z6_b5
private theorem z6_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 6 i = true := range_split z6_b6 z6_b7
private theorem z6_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 6 i = true := range_split z6_b8 z6_b9
private theorem z6_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 6 i = true := range_split z6_b10 z6_b11
private theorem z6_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 6 i = true := range_split z6_b12 z6_b13
private theorem z6_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 6 i = true := range_split z6_b14 z6_b15
private theorem z6_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 6 i = true := range_split z6_b16 z6_b17
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 584 → Z 6 i = true := range_split z6_m0_8 z6_b18
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 584 → Z 6 i = true := range_split z6_m3_0 z6_m1_4
private theorem z6 : ∀ i, 0 ≤ i → i < 584 → Z 6 i = true := z6_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c0 : span (Z 7) 32 0 = true := by decide +kernel
private theorem z7_b0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok z7_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c1 : span (Z 7) 14 32 = true := by decide +kernel
private theorem z7_b1 : ∀ i, 32 ≤ i → i < 46 → Z 7 i = true := span_ok z7_c1
private theorem z7_m0_0 : ∀ i, 0 ≤ i → i < 46 → Z 7 i = true := range_split z7_b0 z7_b1
private theorem z7 : ∀ i, 0 ≤ i → i < 46 → Z 7 i = true := z7_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18442520716384403456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442520716384403456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18442520716384403456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 9 hT6 (by unfold IsConst; decide) low_full

end Six
namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [6, 15]⟩], 16⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204459729229628819032747437400784896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩

theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204459729229628819032747437400784896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 10 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204459729229628819032747437400784896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have dep : ∃ x : Fin 7 → Bool, (fun x : Fin 7 → Bool => (340204459729229628819032747437400784896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ (fun x : Fin 7 → Bool => (340204459729229628819032747437400784896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x :=
    ⟨fun i => (21 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340204459729229628819032747437400784896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true) ≠ (fun x : Fin 7 → Bool => (340204459729229628819032747437400784896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y' true) :=
    ⟨fun i => (21 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_107320__k10.GateElim.gate_elim 6 (fun x : Fin 7 → Bool => (340204459729229628819032747437400784896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) true u dep nc hu
  have heq : (fun y : Fin 6 → Bool => (fun x : Fin 7 → Bool => (340204459729229628819032747437400784896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18442520716384403456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340204459729229628819032747437400784896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18442520716384403456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_107320__k10.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_107320__k10

theorem PEqualNP.Outside.V_meta_107320__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204459729229628819032747437400784896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204459729229628819032747437400784896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_107320__k10.Seven.upper, PEqualNP.Outside.V_meta_107320__k10.Seven.lower⟩
