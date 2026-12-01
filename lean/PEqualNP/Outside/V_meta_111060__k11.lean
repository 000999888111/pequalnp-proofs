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

namespace PEqualNP.Outside.V_meta_111060__k11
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

namespace GateElim.PermInputs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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
end GateElim.PermInputs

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
  let x := ((w ^^^ ((w >>> 64) * 0xD6E8FEB86659FD93) ^^^ seed) * 0x9E3779B97F4A7C15) &&& 0xffffffffffffffff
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
def goal_63 : Nat := 0xfffffff0f888c000fffffff0f888c000fffffff0f888c000fffffff0f888c000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(3, 19), (4, 36), (5, 37), (6, 14), (6, 38), (7, 15), (7, 23), (7, 39), (8, 40), (9, 41), (10, 14), (10, 42), (11, 15), (11, 27), (11, 43), (12, 14), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (16, 48), (17, 19), (17, 49), (18, 19), (18, 50), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (22, 23), (22, 30), (22, 54), (24, 28), (24, 56), (25, 27), (25, 29), (25, 57), (26, 27), (26, 30), (26, 58), (32, 36), (32, 40), (32, 48), (33, 37), (33, 41), (33, 49), (34, 38), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51)]
def r1sG : List Nat := [3, 4, 5, 6, 6, 7, 7, 7, 8, 9, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 16, 17, 17, 18, 18, 20, 20, 21, 21, 21, 22, 22, 22, 24, 24, 25, 25, 25, 26, 26, 26, 32, 32, 32, 33, 33, 33, 34, 34, 34, 35, 35, 35]
def r2sG : List Nat := [19, 36, 37, 14, 38, 15, 23, 39, 40, 41, 14, 42, 15, 27, 43, 14, 28, 44, 15, 29, 45, 48, 19, 49, 19, 50, 28, 52, 23, 29, 53, 23, 30, 54, 28, 56, 27, 29, 57, 27, 30, 58, 36, 40, 48, 37, 41, 49, 38, 42, 50, 39, 43, 51]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [12125282509838, 23120027982867, 38539180907556, 38594948373544, 14401211141660, 7752769543182, 38573322017840, 24340016801828, 14444347264552, 14405909877532, 14349706470436, 38594930809896, 12189487542291, 27638233245744, 24245680744476, 24339800136723, 23240253515812, 14324069506084, 28699408607280, 23197707937806, 28695114552083, 24245511656206, 24279670066707, 24236719476238, 12245172227624, 23240287986728, 23137207857171, 38539095715880, 14405910668316, 14444413849124, 14405439005724, 38594695925288, 38573320313875]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 7
  | 5 => 162
  | 6 => 1516
  | 7 => 987
  | 8 => 47
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf5a9c4d9ceaeec659607ce348c8b7fbf4da5a31a43862ef33806ee1c
  | 5, 0 => 0x5a40f2cb5a33e4eb57bccbeb5667221153d0542052851f8a51706fac515079bc51262dc94f29cdb14af699ec4a024668490ae6b748ea7d8248b6baf3489011e644dbbbbb44b512ae4469100c44610e39433b8fd1415aa8863e8e0bd33e400e993bc86a5a3b32c652392565293644494335a35fa735211c82346e97ac307384912f2dfb5a2c338c7b2ac42d612a84695427d74021275cf22626e92e29243adebb225419d72121ab22210111c120fb0215205fdf831fcacef91f44884e1f139f521a4f146d192fe02415bfb5fe1342c655131d3a070f8ce9d20beb89510a311d2a07d859bd0655b6d50524cb040497e887032f1d900300865902d548cf0208b0e3
  | 5, 1 => 0xbf0fff74bf06c7edbbf6a0d2baf8e2adbaf54051ba852436b8b13ff0b7d063b9b648c6bdb45d4202b3b473e7b3ae641eb0b68054affecd05afd223c5af500badadbeb279ab8cd545ab732be0a905a175a8c5d766a84ab352a73563d3a517a194a1ddc39aa101c6939e0413409c905e249a184aa59953bb5b8eabc95a8d3a73448bcc6c4d86cb830a85092d6d839db81d832dcb3d7f8032857e127d8c7e0612dc7a9865ae7843e6287659f05b758018c774be17637494fd17732525fc70e72c426c8dd5ff6bbcce896aec7fc06a528db0679a54826684de4162cb9b5762531cc8616400885ffc1b8f5fd9e9c25e56b7345e3395865b6924295a6a6e375a49b68b
  | 5, 2 => 0xfcbe428afca5ceeafc67528efa7a3931fa39e0fbf8068d0cf2f2f485f2f2dc26eb34a0cbe83984d8e812dbcbe727e803e6922d92e416fb70e31ba115e2f3de61e1528627db5f6b73d9a248efd7c01040d769ce4bd621461ecf9600f8cbb1400bcb8a96feca46f746c50eb80fc3cf655cc3bda8a0c3158424c2356267c1e136a3c0e147c6c0527765
  | 6, 0 => 0xbb5193e0b55edc90b38ebe60aaa7d3a0a52c01809db0e5609b87a77094735c2093cf1d70935e1c208e47bb508aec0ce088fc13e087edc3e0871fc6c084de90c084b23b00846951a07f238ae07beb4b10773eaa80731e84807317183071e494006fc084b06aa428206a973f706a381ca06a0f18c0683a34e05a0c98105460e0d04acf97404a4860c045dd3cc045c690e041ed5b40411e61803f7a40b03e3b57903cc4e7a032c26c1032bb4cc02de112f02cf3d8b0282d72b0268e32c02620266025e5084020c91750207778201d1a7a201cfc98501bb34810170127f015e878b015e2b910110f0d100f0f7d200d2cec2008169d600276699001d606f00151d28
  | 6, 1 => 0x1642b0ca163e428715c7d8c5157f52ac157454381501900414b67c2e14732e6c1444352b1440bb0014390a691426d7f9141710ed1388ab8e1300680312f4feb712e45208125b452f12529928123d766411e323be11cbb4ac11647fb010db8f9d10ce1ec3108d6dfb107ccc2b105df8b2105afeac10583fa80fabb6c30f78671a0f4cb4460f3e842d0f3a2f250f3882430f1d4f220ed4a1ab0e696beb0e62efad0e5f270a0e3db8130e38b01a0e35ce700dfd394e0ddef9b40dd920b80dd5ef0e0dd09ea60dbe9d660da72ba50d8980780d17f10f0cee109c0ce0e7820cb2a2ff0cb26ec30c8aade10c4e1af20c4cfba40c3031440bed97cd0be385490bdb8de7
  | 6, 2 => 0x1fff63cc1ffca32d1fe8adaf1fd19f1a1fa9db7a1f9634201f6655fc1f5043851f1208151f01a0ae1eac8e6b1e94d6421e647e261e397f181e2b10ba1e19c6431e19118e1e0adffc1df8574c1de9dcf51d9b67cf1d9998ed1d793c9f1d5b138f1d4417911d41fc761d401ed81d0bcbe01c6d42381c37c9811c142e9e1b6cd20d1b3ea7541b3c56f91af6a3d61aea0eee1ad5622d1a20af8519e5543e19801457195d11de195ba19d193b99e419098a7918f7901a18a57000189f1aee183396281801d73117a4fc3a177c84401768039c17616bc017442904172fbdb5172c9edc16f2b71316ef6bb616c82cb9169c41ef1692fa081682720416764e001672af00
  | 6, 3 => 0x2a348fdd2a24ac5929faa0ef29e98c4a29d6dfe129b13d0629765569295e1a1f293ab390291952f828c57cdb28a600a2288c9a65287524372856925a27bc766a277100c2271c0af9271b938826c174ae26b68635264d853d25ef2e3425bfb28025a9f5f825939c47256163b2254d644324eaf54e24ac9576247d35e9241d190b2418bf8f23e1773223cb270a23c36239239759de239104242390aad9238caaae23844d1822ed074d22cbf1f5227d76022251ff682219ec76220ed72c22094a8b220256a9219f9151217ca1b7215bed4a212a005b21128b9c20f75b5a20f4f61620e6cb1820dd4cbc209e212c208757682079e9312012dee1200c28942001fb17
  | 6, 4 => 0x370d76eb36a75b37369cb653369a03a83663a130363250b435bd609135a902383574572e3571c985355c5a49353ea5f834cd8b4b34477e94341c488833bb8756339ae0f8336a64763334e2be333277b333292e07331d4d4f32c6875432631be53238056b321213ce31c97665319c0e4f31992162313e190831066b1730cbe07c30a56afb309c702a308c36d730843acc306914e63058c0652fbb95322f6f14e72f5a073d2f085c782ec5bb312e6976b92e672da42e61a2d32e5ce8c32dd3b0c72d7c113b2d6cede02d15b2c82cd8b91f2cd4fb9f2c6fcbe02c1706cb2befc6e02bdc6d1a2bacb5dd2ba593ef2b2d316e2add4adb2a5e33db2a5da1ce2a43abb7
  | 6, 5 => 0x41d0b38c41ac7d96417e354b41670288414f5b9b411f391140eb049540c8bb1c4069bbff4023c0b63ffd25853fa6ae2d3f8917d63f6dc2573f658c073f4d2ac13f4716b73f349da03f2cff073eb96c723e92487b3e6a56283e3740d13e2197f13e1787fc3e13f52c3ddcaf603d59fd5a3d52f1643d0964093ca52f1e3c9b23ae3c998df33c7d3ccb3c5ea9663c370faf3c144d0b3b1828e53ae911df3ae7d0a73adf412f3aa20b103a8941343a8420063a78491839f1db9939d715a5399f79f5397c2e233974e3e6393106fe38f5870538ca7f2e38c5fb863882791f3850ba8d3823fe85381b167138167ae63804c23c37f3088337a610c037866f11372947ae
  | 6, 6 => 0x4ce105324cc142e74c41a5474c18075c4be88e4d4bd252364bcec3954ba3d5f54b6036db4b295b844b213aa84b1775224aef72714ae52d904ae1a1674a62d8fc4a5d6e934a5bf5944a2417a449dbb85049d4a1924979c319497971f74974297e491b744b490a157348dc2ce3489c8114489bf1164866fa124866a60f481a46ba480c700f48055a2148052aaa47bcc7f547abf32c47a13865478537a34712f20746d93eaa464e58e34618114d46073f5145ecefed45d1d181459636134572d42b455665ca45545a18452dd6fb44dbbbbb44809a33445a1ada4444bb3743c6392d43a44fc6436740bb43504742430b758942ed2b9342cb120c41f6af7241eccbc2
  | 6, 7 => 0x5738d040572c2df456e07d965694a492567eff6f566162e956301aa3561cc2b455fa001055f3d46d55b48776556673e855664940550abdec54d31b0054ce48a2549e8582546fa0ed5448f617542fa9575415a57f540ce6b353d9e84553b65d9b53b3228f5358e49b52e5fe1d52d83cd952163a0151d9883e518bc3c5517f29dc51042cd050ef708950e9533d50cd2aad50a658f450835a554ffd24aa4fe716894fd792004fb1818e4fa8ae874f9eaa684f9097724f6cd6a04f577c8a4f2ad7144efc39e04ea3ff434e6a39784e51bb324e2f67324e11a42f4d9404604d6a632d4d54c2514d5425494d4ed8184d4e38404d4d36414d0e54054d0522bd4cf67383
  | 6, 8 => 0x60e511ce60dfba3a607ba0fd606e855d604e749d603d4ddc5ff46bb55ff120485fe5ca5e5fce5da45fb4ab965f634dc05f5887305f23304a5f1e78055efa38285ee1a3815ec9a9675df8b1015dc0b3195d6b6dd35d69a1635d4538305d06d9565c8091a95c7be4695c4a9f3f5c1c1f025c0acb265bbfac375b8cab0a5b6021595b43d9fb5abdb0d15a9fccc95a4a35135a3ab9d05a1edad05a1db1c95a064da759deb6dd59d783b5598f40cb5951222e59417320592ec8b7592e0344592bda1e58df139658c3bd3f58b8db0a589f88a75888a78f587984ba585cb54c584e7c46581edb6c57e4acff57d2d917578abe42577fa7ce577cfc8c5770157457561487
  | 6, 9 => 0x6ae6f6f26adfeef66a937e0a6a60d4496a5b304c6a128b5e69d97a0969ba27f269877c04695fe4d2692ce4c4690ea34068fc125968d60ea46899b2cf688c7d806846f5ca6814245667ade17b679aee0e67592c6d671e27a76710b3c066f36f79664c1a9c65ce415265aebaaf65a6801c6581a161657d22846564cbee6560cf9465382343652362f06521132165116b2264e4416864cf1649649790ec648dba39645746f16453d40e644cb143644984956403955063e127f563cf922163cc1f8063a95cdc63767e4c6361f676635cdccf63465a256343286f62d7517862d04245627534ba626a2d9462697a5461e2753e615ffae861313ef861104d2d610b9162
  | 6, 10 => 0x750ac3d874fb71a574cc0a5b74b3d2c874650d0a7461430f73abece173aa2f2d7391a299738a315a737d9e1e737be10373464fa372e4e7ad727e8ec5722597be7206a3bd71ddad4f7162af91715b5fcd7152866a70e8ab1970caec6670c6309b70bec37d70be493a70a518357094df4c705b80cb7028ecde6fe7ae656fa29ee66f8047b06f7596346f51d7c66f1a40de6ef81d4b6ed9173e6ebaee2e6eba0fb56eb14b5a6e9c42ba6e67fb316e3f9ba66e3bd3816e0726606de88ffb6db1567c6d0b9f226d07e3fc6cccf6586cbeb6886c73f9c46c6c52136c6352d66c4deda66c2d9e096c02236f6baead9e6b9577d26b8e682c6b76d88e6b60fe916b50fa1b
  | 6, 11 => 0x7f432cc57e7cbed17e758d677e598b9a7e4d9ba47e2239197df672ba7dc42c327d92c6597d36d36a7cd2d2eb7ca64ce07c8c76107c7748d37c696c817c6735be7c6543ea7c442eb87c26f14c7c088cdf7beb928d7bbcc2a87b78f9ed7b370d257afe9a907af0adf17ae098ff7a9a8e2f7a8f0a027a808d847a57155b7a2ddffc7a1b738279fd4a7279cbbf4879baccb279b793d87991bc0578eaae9c78a1f0a578926094788e6d497848c61c780ec89078019503779c4eed776ca1d17730f7cf771adf5076ed538b76e3448f76bfe6e576921639766b6d2c76522667762699ff7621af337617859875f1962675db4fb375c9bd8f75b70d8475464425752b5266
  | 6, 12 => 0x8ab939c98a90f35789f38b8489e2b31789b7e9ab8950959a88f8e66888a54dd58847cad287fd623e87b7621e876be0a187613c02875c9fc48756ee26874a710487006abe86ee53f28661bed6864adbad863c4b93862db6e086188c4c85e9caac85c92b7c85a6dfa285972e5d859703a08587a68e8521f79c84f91ec584d4a58184bd147584a4658f847c4d18841486a683d798bb83cd53da83c2ec518398f88d83441bde833ea17782e564858256b78f824b88f58215202f81e036f781c7a85081831c8581759f608115ff0681029ce380fb55b980cc4e33809fa5f5808bda1d807962b68057d6ee802683fb8011cfdf7fe38c177fdc51257f8ce1837f8677f8
  | 6, 13 => 0x9601fc7396000a4d9597bde89569885d952d84f8949861fc945f04c8945ed843944591dc9426b0f793e3dbb193a3241d938889679387f3139355f9bb9343bd6f92f8097f92e3794a9294944c923d2974923b4d4391d02bb991c45f66919d30bc9183b672916aa19a9156398191544f28913376dd90583bbe90571a8c90539ba6901276278fa460108f867e048f68be378f4780bc8f42f14c8f2c0d788ef934e88ee7445a8ebfe1518e124cfe8e03bf888dba9c428d7d9de38d5331338d1134728ceca6aa8cd3e4698cc53a928c22ca0a8c1f30358bf354c18bcd82e58bcca44d8ba2c4018b7aecc58b67f2148b0dc3298b0d9f6e8af03ffe8adb69f68acccfb0
  | 6, 14 => 0xa2ed55a8a2d337a6a2878fd2a2845312a2822732a252df2ba2494682a236900aa1550e8fa1520cffa107b81fa0e6f21aa0ca0feca07a0ca7a05598a7a04686a99fd456449f9f510f9f90bdbe9f6083199f5d440c9e7a808a9e687bc49dbd4bc09d098c519d01a7839ccb56669ca689659c79d4429c6bd0e49c64f7779c45082f9c3e1d799be5e6819bd032639bba55379bb8ef629b6a65ea9b5d5b049b1f412b9afc5c499aefcbe29a9475c89a91fdfd9a7eb7879a0a3a4a99c6202c9972bd209970388c9941429c993d5a91990f3f6698af36199890d1ac984507759838bfd698155446974441f396bfc6b296ae3d1d96a3b84f969ade58962ced2c96245bb8
  | 6, 15 => 0xacf558c4acf202e9acb904a5ac9c265eac79d0f8ac37cd3bac0ec2d1abffa768abdffac9abcfc589aba085baaba04590ab78ae7eab6263abab32ee62aaf3f215aad92bafaaca9169aabbbd70aab6fb82aaa15fd1aa8cefefaa4d5ccaa9f65c2ca9f38682a982b82fa93f0c6fa8b9a03ea8860ce2a7d8973ba791a954a7876473a76625afa74832bda7417e96a7402b2ea73563d3a719dc19a710032aa70a29ada6fe2c77a6f02346a6dedfa7a6d91a4fa6a7236aa6927e36a676892ba64154b5a6402e78a62f9e6fa5f3c56ca5eb7ddea5e78c65a5860be7a52d92a2a51a4290a42185e1a4105ff6a4081cc2a3e15030a3df32f3a3046828a2f7c798a2effbcf
  | 6, 16 => 0xb8d98466b8c2e8eab8b723fbb86f268ab8139d58b7ed4b8fb7d870d8b7cc6bbeb7b2ee1cb784a116b77da585b76fe05cb755253db74203acb709cdf7b68a4ec4b5a988f9b5a724e5b587f407b4ff49ecb4d3b8d7b4903fcdb46aa33fb4124c57b33b6ccfb2f301d6b2e55436b2c9f5a5b2ac420db2a3dd4cb23e9c82b1ff7126b1bdb0b1b1acf4cfb19bbb52b18b9d34b1872ea0b1072594b0c28d96b06b085db05185b0b04949e8b01037e0aff18c23afbff875afbdf924af546144af5343a1af167653aeffabe2aecef14dae761a3eae5f5ab6ae5cfa3aadf117d8adf0db2aadd15b64adbeb279ada1eb12ad8d5eedad662a44ad5e3b4dad41bf5ead3d4463
  | 6, 17 => 0xc4f8b4ddc4ce51a5c4573584c444b9b7c441f0d2c4300942c429391cc3a8b046c386462ec33d36f0c2f26ad5c2cf8e29c26fd132c23c1fbfc237e3f0c1f999d8c1c66cc6c183ea12c16c928fc10baab8c10a2653c0ed9045c094a830c07d2ccfc06994fdc04fae0ec0365962c02c271dc003e921c0039cb5bfd040cabf818b26bf7f3ec0bf49e520bf2582a5bf176b9dbed20191bebc6f96bea01cbabe4b7f02be0a1de6bd708139bd336f56bcfc5e97bcf785dabcdb4307bcb88929bcb51456bca2df68bc811ed7bc526b07bc3e367fbc2a1707bbdb6806bb764819bb1e73e5bb1d02e4baed8d9bbae1668cbae11e44ba7213bfba07fc03b9740067b8dffdc6
  | 6, 18 => 0xd123383dd069b8bfd04f4769d046bf35d036affccff0f89bcfee193acf3c2a5fcf14380cceff9216ced6efc8ce5abbf3ce1eabdccdfd96b0cde81a04cdd72715cd88d53dcd4d26edcd1aeffcccefe047cc679555cc5fb16fcc5a1f5acbf8d5b8cbb96a99cbb1400bcb8a96fecb7d45eacb72cf32cb6d6a53cb6cee0fcb2ab6e6cae25581cac03323ca9bbd7dca97bbfdca8ab1a8ca1aeb06c9e53fd7c9add605c8fa9c71c8f46d55c8e55ee7c8e3bbe5c8d6c0e0c875a366c861adecc828ca87c7b194f6c7af3e81c73f404fc7261422c71c2625c709aed7c6f8458ac6e5a80bc6c8e2dfc6b6768ac69b0de9c63b577dc606effbc5cbebe2c5938cacc56ca22b
  | 6, 19 => 0xd9bcaa44d99fdf10d976d804d8f6c28dd8af0c8ed88dc970d884918bd833f3e3d801cf71d7ecf578d7b0afd5d7a547b1d7896a74d775e161d775d268d75a51cbd732f190d70c055fd6f7dcf9d6e942bbd6ae20bad694bbb3d63f1363d634439fd62dfe99d5e9cdcdd5c70b38d5becfc7d5ad3c63d5620d4dd5218509d503671cd4fd6b31d4f76b57d3e3d855d3dd6a0ad3ca4879d3bb1c89d3b30d2cd3af3fd6d3988779d325b03dd312589bd3011eefd2faf011d2ce36d3d2b9bc7bd2b22d65d2a19f05d27b0670d276c3c5d2594467d2534c70d24421bfd21c960ad2098f46d1f6bef8d1d895e8d19883dbd189894dd1678902d15bca1bd13896e0d1370472
  | 6, 20 => 0xe5b1d36fe5a50fd1e59f2db7e598f35be572c578e546899ce52e107de51949cbe4d0671ae4c5bc9de4bafa15e4b7ebd3e4595979e4162ea8e3d471ebe3cd2715e3433d8ae3120e08e303f5b9e2e171e7e2e04f76e2ddd790e291bda5e235a5a9e21c3aa4e20ecfbce1dd8b03e1cac5ece1c42e7fe1933521e16d968be16589fde1091038e0f33619e0d50d09e0c609b9e0580566e04e7595e047c9dbe03b2f70e029a4e0e0015e6edfb2d70adf662fe0df31e557df0a453fdeba314fddbe194dddb835e9dd780f48dd2e1100dcfa0dd1dc8c2deedc68c8a8dc3bf838dbd0fff0db8c67d2db7409d2db15c103dae18d5dda85435ada696530da5e0d86d9d5f427
  | 6, 21 => 0xf06c1d22f0026914efeea7d8efde14fdefbc91e9ef924ed6ef551625ef493bb6ef265ff7ef102f1cef102adceec1b166ee7f03c5ee70bfd5ee1892baee086729edf6860bedef1a14edd0674eed73095eed4fbb47ecd78c36ecb4ad0aec793d68ec765e07ebf69771ebf5631aebc46f2ceb7d0f68eb6d7619eb2249b4eae300c0ead0603ceaac87b0ea87845bea18acbfea04092de9ffccc4e9ff0eade9f56816e9d57298e98ff60be950b0d4e8f85e2ae8ee5800e8b1101ce832a85be806b5f3e788c630e754bd06e74409ade731a210e724024ae720010ae70c42c3e6fe4692e6def4f1e6c6a498e6bd83fde6a3e1f4e689cb6ce66b32cee643407be5c18b48
  | 6, 22 => 0xf951bb47f92c6c34f90e07c7f90b500df8f42195f8e35ce1f8ce71c0f8c43d05f8c23d90f8abbd26f8aaeed9f88ed988f82a5b89f821d21ff7fc4e9ff7fb6bf1f7a7a401f7759eb3f762c31ef73066ddf720ee6af719df12f6d32e34f69be126f6782336f6561caff64080cef63fdbb0f60e5294f5aafe1cf582fd0ff55a79e4f5516cfcf50128d5f4e73e58f496cb4af48d1ed8f486daccf482a9d5f3eaeba1f3dafe7ff3bde4bff3521ca4f32371f6f305966ef2ef1263f251f23cf24c5cdef23fb4abf23e30a0f1d18543f1b57346f19d343af16f0b5cf1623399f148371cf1365899f1365513f118a607f0e324a5f0d93679f0c0b67ef0afaa15f08fac42
  | 6, 23 => 0xffc422c2ffbed04cffac19c1ff6cf4caff689443ff63f199ff62afe9ff07f323fed977edfebdea76fe9d9ed8fe7c009ffe4c734cfe1b79eefe1b4fd5fe0d5df0fe08e54afdff2131fdf5ad07fdd331f3fdd2ea63fd7edd9efd7b7ae6fd337163fcf7cf8afcb0857bfc9d3e49fc7258b5fc6f807ffc606629fc194883fbb00253fb57f77cfb42761cfb1985e3fac1ce00fab7042cfa6726e9fa4e3850fa407ab6f9f555b6f9ba6bfdf9a3de66f964ae18
  | 7, 0 => 0xff961120f1d4f220ee46b7e0ec8db060eaedc2b0e9dd9ce0e6bec110e239eb20df434990dd5ef0e0cfc97570cee109c0cb26ec30cb0c0710c6db15d0c5108db0c1f0e000bbdcae60b8506bb0b3298160ad3837a0ab417a50a4423ee0a37662809559fcd092efea2090f95ba08b8aa74089f33cb086460ee07fa652907ca88f70758a4b0072cc77206fc084b06edc883068b880005fd5b980580a2f704d5ab2904b5c5ac04971f27048961b6041fd705041f65f1040f9ee503b6595c032f527402de112f027df79d024753ff0232bda8020c91750170127f0143c5010142391700fce9f100f0f7d200d2cec200c6acbb00bf5a2e00a9b6ee0028900600276699
  | 7, 1 => 0x20bdcc172061d50f20426ff6203d2ca4203c839220349f49201eedab2012dee11fe5ed231fd30aa21fce3c3a1face0891f6655fc1e268b4a1e19c6431dc4750a1d96888e1d793c9f1cbeb3591ca116c71c6d42381c4d369a1babc2941b75ba961b27ec1c1abf489a1ab8ea191a8c5d501a3cac251a0e430b18fbccf4188fb27018723762182129ae16be2ba416a993be16a299131660a9ab163e428714ba5037148099ea14791392145da40e13d2224a13b45aae137a88fd1318f67212718a3412518a1a123d766411f189ee11cf33d111ce637311bc967a117a6ebe1162bb26110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a310645627
  | 7, 2 => 0x3058c065302f7f702ff722cb2f7ab1342e672da42e5ce8c32dd3b0c72da2f9af2d15b2c82cec9af42c7a8afd2c08f66c2be958a62b832bec2b60b1d12b5a38e42b3059cf2addca162ada44522ac462452aac4f872a9081922a70021029a703d029999734299687c8293ab3902939234628f9ea3a28d748e828b66c2d28a752cd2844556e27f476ae27bd9fd727bc766a27a2dd1227935e962783a867271c0af926e9630d269d98d625f1c52f255d20cc2527789824fc49b024de895924b442f72484a3232458c7552452cdc42427675d241d4e53241544ca23e17732237d110b233e2fb2228477082264100421bd913e216e0155216351582151742e20c46e74
  | 7, 3 => 0x40f7b01940cf7f42405b27603ffd25853fe5749c3faa0f863f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d4cb3413c9f70d03c87552c3bca0a203bb48dc83b51c5b73b4b41b53b2f7a493b2b78583ae7d0a73aca590b39e381c638ed936338a530ae3882791f3800e7bd37f376e33728610b3726a6e33702131136a436823686c9cc35ee7aef35a0434c359a0ff735847f2a3542839334ee3c503499b06f34225f2a33cfe40333c0338b33ab47e9337bd49d332af0ac32dbd398328c7aad3237c454323545cd31fb38f831c9766531b123d5317830773155c7bc30f9371a30cbe07c30ad9865
  | 7, 4 => 0x5153fc53513ad29950ce331750c8629350b4682e509dca5650835a55507949fc505828d05040efe9500fc61b5004196a4fed32064ec2265e4e0075444d1ead174d10a3b14cf333df4ce293504c7f67984c2c42b44c06b8254baae61a4b238a544afeec724a3abaf44a13515249f6935349f314bd49d7509b49a63be64926913c490ff18948f3301948a738e648509f2348476cbe47cd49bb47b89e9c47970275478290824769b00847262b3a46e268c946aad186468a39f045ecefed45dd3277455ae285453eb0fa45315ed0443626984421c37643839dd5437ad2c4431ed64b4318d0d442d74538425f623e41f7bc0441d1bbf641a8a422416bc30e4131bcee
  | 7, 5 => 0x61ae9954619e91a5617cb57a613ba46160f571d2608d6d446059882c6058469f60507374603a407f600317915fa7d13f5f8f9c1d5f634dc05ee98ae25ea5d7675e98b8775e0f9ee25e099f4d5df407db5d1606c25cf912485c9d32895c89eaf45c64ad2c5c5f41475c5e339a5c49674a5bfab1675bdd6f095acdc93c5ac0007d5aa9db335a9fccc95a2630c359f055ac598f40cb598009fc592ec8b7591f854a58f343c758e8093e58c48c98589acb7d584e7c465795b1c456e5014556b6aa0b56a42bcf566162e955e5e14755a748a75597d1b05547b9d855152d4e54ebfe0954d31b0053d9c15753cb1d3b53c9293d532813f1528ae3b351f3fa1b51940cc7
  | 7, 6 => 0x753e177d751d4ba074cc0a5b74cbf73073cc3af873c9d6b4738a315a7333f1ae7306f3a572b011097220167d720dae277202970771c04099717442d67147ddb070caec66709395f4704d82d86f5bd5f76f2c12466f1dcb1d6efccbdb6e67fb316e1475e36d2c97716c6028536c1b06786bd916aa6b61244d6b528ff76b51130e6b50e7f46af728886a7a24be6a10869769f5792069d97a09698ccbd569312ed568f731496899b2cf68085fc3672bcafc6710b3c066c328366645b3a565fdd91265ea6b2765d4c13e65cf800f65b1cc9d65440bea64de2bae648dba396424cfef6403955063e804d863cf922162ec02f962c48a1a624424396222d9da61e32752
  | 7, 7 => 0x8402cd1183cd53da83b40fc98325922d831d3b7982af30238285997581e036f781c9af7b8115ff0680b8d94280a0c4e6807962b6804e352d800c08e37fe38c177fc9e4ab7fba74437f49f9f97ed86a567ec4ae837e584d187e26d7447df672ba7df19bd27dcd5ae67d7db69f7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c30160c7c26f14c7c12c6ab7c088cdf7bbdec157bbcc2a87ba446cd7b3afd9f7b301d977aed884c7ae1cc027a3f5b7a7a3e34e07a1b738279a4473e79a3ccf5793b92217925775678ed8fab78e5caf77838102878247a4177f551e777c869c377a4d5ec7733446677161f9976d6d9ae7634d98b7608388a75a50a60758f9198
  | 7, 8 => 0x96a2744c961f70ec95fd810195267c5e94f982ed94f7acee94f0857b94c9b8e994ae89c3945f04c893d864889387f3139306df01922d4f2d9224dfdb91865312904ea41b901a8c909014d36690127627900c538b8fcdd41e8f8d1c798f4780bc8ee8e5178e2d73338dc45a808dc125a48d69d10f8cd412cf8ca504ad8c2ce74c8c2983ba8bd40c478b5ee6068b5e8acf8af4ea418aba63368ab939c989b7e9ab899b077d898ed1d7896d46be89404f1a893bd29b88a54dd5884a1a7e87a82f6b879233e58756ee26871e73af871cce6686e89b8e868fea9e8654e00085a4aeb3856bdd2585678de28533794e851cbea0850f19b084b43a9184a986b684941f58
  | 7, 9 => 0xa547fd17a52eefeda4ce7f55a49b422ba45ad57fa3e15030a33b3f73a326021fa2c412e4a28dee75a264a4c8a2421a9da228bd1ea223f2b0a1e0e7dda1537116a13c7f5ea138e8c2a0ce4e93a0ca0feca08bd44aa05598a79fa82ea49f58456f9f4d40e79f47bbb29ee135369e7a808a9e0dbd169e0905099e0448249dcdfd5f9dcdace59dc9e95c9d60278a9d2d330c9cd679fa9cc9eb919cb62c479c172ec79afd85b69afc5c499acb4d9c9ab8b7ce9ab057009a8677eb9a6b20e899eeea2499a208f7997ef51b9949cbf999330d2b98eb3ddb98c33da398c0fff498995e8e9847b04f983672d6980c8a49978f8c23977d3d9c9716e5d696dc2e2596d76d9f
  | 7, 10 => 0xb9fe2550b9cdc7a0b990d910b9586fefb917a88ab8bf053ab8b6c53cb8660fa5b7f033fdb7760c77b7604e59b74b3e38b74203acb6c4d658b676c421b665dce9b5183c56b511a1d5b4b100a1b43a8cbdb4368c92b3df80e7b32ec8b4b2d0f0e0b2c3e744b20d9da0b1ce9eb1b1679528b151fdb6b0e3d783b0d55eebb0c1e12ab01eb719b01037e0afa94676af969bdaaed4c7cdaec04cbbae9f33ceae7dab5fadbee75dacfc9db3acfa5fb3abf8c158abd1ce00abadfb45aba085baab083cc7aaca9169aab824efaab6fb82aaa2ac27aa5c6920a9578f43a9399454a9219e7ba835d4b7a7e72ad3a77d2f0ea732e9f7a66b02e7a5e78c65a5bbe715a5499956
  | 7, 11 => 0xca3c7572ca063748c927175ac9202378c8fa9c71c85a12cdc8261d77c74e1866c74069bcc73f404fc730abb0c71353fdc5dfd410c5c1d921c5c14d79c54ce7a6c54bd80dc5475b0fc4edefccc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec33703dec32c5e84c3210f03c300d66fc2605d6dc25502c8c216fef1c200fca8c1e72d5ec18aba8dc11f18b5c0913df2c0804dacc0689cc3c021465fc003e921bfd79ce2be855e35be713df6bdc03678bdbcc3dcbdb3e450bd8d1813bd27e8bbbd1e4c92bd158983bca54e74bc770586bc67b668bc434c84bc2f4f9abc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba07fc03
  | 7, 12 => 0xdaa1994bda86b7b4da1fed82d9a4faf1d9a2ad71d93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed8a94bded78e28cad70322bed69a3c28d62ae13dd6046ff9d5fe3bfcd5ca0780d5c7ae39d5bfeeb8d5bea044d541c232d5067746d4a036c4d3e3d855d3c8b82fd37a265ed3460116d29d4c98d228d5a5d1fce127d1f6bef8d1f178f1d14559c6d04f4769d04b8feecff0f89bcfcea77fcfab6502cf764727cf3c2a5fcf14380ccefdef5bcec24d60ce5e7691ce5abbf3ce1679b9cdffe65ccd974070cd10d5fecc898f34cc576b08cc35c40ccbf350a5cba5222acb54035dcb157577cafd6bbdcaf3b50fcadffcb6caae8294ca9bbd7dca472c2a
  | 7, 13 => 0xe9e711a8e97bcb6ae909a3aee8f85e2ae8e3d4aae8a17212e8937318e74409ade6cbbc2ce6c6a498e6a496e0e6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e4fb287ce4bbaa12e4716d0fe3b8f07de3638e9fe334c597e30e0f1fe2e04f76e27d7739e26bf825e235a5a9e1c42e7fe1933521e16a1d4de15485dbe1470e65e1077c27e0f33619e0cf511de09dfbcce0655558e04f2be7e0015e6edeee27ecdeba314fde5fb41fde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9dd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc3bf838dc2d1153dc07c560dbfb497ddbacb6aadbab524fdb7409d2db399693dafbf2fedab80af6
  | 7, 14 => 0xf8e49492f8dd09adf8d00aecf8c7eac5f85def00f7d55f41f78bea83f76d0a1af6a2d07af6782336f672b767f62e76c6f5aafe1cf54dc236f5013eedf50128d5f4e98e04f4b826c9f48b452bf32371f6f2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f24c5cdef226975ef2184e9af1ca359af1b57346f1365899f101ad9ef0e60ae7f0cdc61bf08fac42f066946ef050fcfcf002dfd9f0026914efee9e34efea776eefa45349ef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedf56e48edb739eced80b709ed750da2ed66da21ecb4ad0aec8750edebfb57f7ebf69771ebcf3f33eba48d01eaf7c09eeae4bbcbeaddbe6fea3a2400ea18acbf
  | 7, 15 => 0xffd2a1d6ffbd0a64ff9b4bc7ff7b92f2ff63f199fea9ff6bfd55c5cafd53b015fcf7cf8afcee17a1fc3620f5fbdf5e92fbb216adfb75c936fb643083fb579f69fab50422fa9f5b04fa6726e9fa63ce06fa4b085dfa42ca62fa0265aef9bc3353f9ba6bfdf978b0ddf91bc0fb
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaab6fb82a93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60738a315a648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb02de112f00f0f7d2
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555500000000000055005500000000005050505000000000444444440000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xcccccccc00000000aaaaaaaa00000000aaaa00000000000088888888000000007777ffff0000000077777777000000005555ffff0000000055555555
  | 0, 2 => 0xf0f00000f0f000000ff00ff00ff000000ff0000ffff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f0
  | 0, 3 => 0xaaaaaaaaaaaa0000aaaa0000aaaa000055555555555500005555000055550000333333333333000033330000333300000f0f0f0f0f0f00000f0f0000ffff
  | 0, 4 => 0xffff0000ffff0000ffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc
  | 0, 5 => 0x330033333333330033003300330033000f000f0f0f0f0f000f000f00ff00ff000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff5555ffff
  | 0, 6 => 0xf000f000f000f000cc00cccccccccc00cc00cc00cc00cc00aa00aaaaaaaaaa00aa00aa00aa00aa005555550055555500550055555555550055005500550055
  | 0, 7 => 0xff00ffff00ff0000ff00ff0fff0fff00ff00ff00ff00ff00ff00ff00f000f000ff00ff0000000000ff0000ffff000000ff000000ff000000f000f0f0f0f0f0
  | 0, 8 => 0x505555505055555050505055555555505050505050505050303030333333333030303030303030300ffffff00ffffff00ffff0000ffff0000ff00ffffffffff
  | 0, 9 => 0xf000f00ff00ff000f000f000f000f000c0c0c0ccccccccc0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0555055505550555
  | 0, 10 => 0xf0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f000000000f0f0000ffff00000f0f00000f0f0000
  | 0, 11 => 0x11111111555555551111111133333333111111111111111111001100110011000fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff0f0ff0f00f0ff0f0
  | 0, 12 => 0x303030303030303022222222aaaaaaaa222222222222222215151515151515151313131313131313115511551155115511115555111155551111333311113333
  | 0, 13 => 0x33333333333333333333333300000000333333003333330033333030333330303333000033330000332233223322332233003300330033003232323232323232
  | 0, 14 => 0x33773377337733773333ffff3333ffff3333cccc3333cccc33333f3f33333f3f333333ff333333ff33333333ffffffff33333333cccccccc3333333377777777
  | 0, 15 => 0x444444444444444444440000444400003f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c3777377737773777373737373737373733ff33ff33ff33ff33cc33cc33cc33cc
  | 1, 0 => 0x5550555055505550554455445544554455005500550055005454545454545454505050505050505050005000500050004444cccc4444cccc44444444cccccccc
  | 1, 1 => 0x55555555550055005555555550505050555555554444444455555555000000005555550055555500555550505555505055554444555544445555000055550000
  | 1, 2 => 0x55555555ffffffff55555555aaaaaaaa5555555577777777555555555f5f5f5f5555555555ff55ff555555555555ffff55555555555555555555555555550000
  | 1, 3 => 0x55ff55ff55ff55ff55aa55aa55aa55aa55775577557755775555ffff5555ffff5555aaaa5555aaaa555577775555777755555f5f55555f5f555555ff555555ff
  | 1, 4 => 0x777777777777777777777777444444447777333377773333777700007777000066666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a5757575757575757
  | 1, 5 => 0x88888888888800008888888800000000888888008888880088888080888880808888000088880000880088008800880080808080808080807777ffff7777ffff
  | 1, 6 => 0x8888cccc8888cccc8888cc888888cc888888c8c88888c8c88888aaaa8888aaaa88888888cccccccc88888888aaaaaaaa888888888888cccc8888888888888888
  | 1, 7 => 0xa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a00099999999999999998a8a8a8a8a8a8a8a88aa88aa88aa88aa8888ffff8888ffff
  | 1, 8 => 0xa8a8a8a8a8a8a8a8a8a8a8a888888888a8a8a0a0a8a8a0a0a8a88888a8a88888a8a80000a8a80000a888a888a888a888a5a5a5a5a5a5a5a5a0a0a0a0aaaaaaaa
  | 1, 9 => 0xaa88aa00aa88aa00aa888888aa888888aa880000aa880000aa55aa55aa55aa55aa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa0000000000aa000000aa000000
  | 1, 10 => 0xaaaa0000aaaaaaaaaaaa0000aaaa0000aaaa000088880000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa88aa8888888888
  | 1, 11 => 0xaaaa8888aaaa0000aaaa888888888888aaaa8800aaaa8800aaaa8080aaaa8080aaaa5555aaaa5555aaaa2222aaaa2222aaaa0a0aaaaa0a0aaaaa00aaaaaa00aa
  | 1, 12 => 0xaaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaaa000aaaaa000aaaa8888aaaa8888
  | 1, 13 => 0xaaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa88880000aaaaaaaa55555555aaaaaaaa00000000aaaaaaa0aaaaaaa0
  | 1, 14 => 0xaaaaaaaabbbbbbbbaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaa88aa88
  | 1, 15 => 0xaaaaffff8888ccccaaaaffaaaaaaffaaaaaafafaaaaafafaaaaaeeeeaaaaeeeeaaaabbbbaaaabbbbaaaaafafaaaaafafaaaaaaffaaaaaaffaaaaaaaaffffffff
  | 2, 0 => 0xafafafafafafafafafafafafaaaaaaaaababababababababaaffaaffaaffaaffaaffaaffaaaaaaaaaabbaabbaabbaabbaaaaffffaaaaffffaaaaffffaaaaaaaa
  | 2, 1 => 0xbbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaabbbbbbbb33333333bbbbaaaabbbbaaaabbbb3333bbbb3333bbbb0000bbbb0000bbaabbaabbaabbaababababababababa
  | 2, 2 => 0xc888c000c888c000c3c3c3c3c3c3c3c3c0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbffffbbbbffff
  | 2, 3 => 0xcc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c888c888c8c8c8c888888888c8c8c0c0c8c8c0c0c888c888c888c888
  | 2, 4 => 0xccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc88cc88c888c888cc88cc8888888888cc88cc00cc88cc00cc33cc33cc33cc33cc00cc00cccccccc
  | 2, 5 => 0xccccc000ccccc000cccc8888cccc8888cccc888888888888cccc3333cccc3333cccc0000cccccccccccc0000cccc0000cccc000088880000cccc000000000000
  | 2, 6 => 0xcccccccc44444444cccccccc33333333cccccccc00000000ccccccc0ccccccc0cccccc88cccccc88cccccc00cccccc00ccccc8c8ccccc8c8ccccc0c0ccccc0c0
  | 2, 7 => 0xcccccccccc88cc88cccccccccc00cc00ccccccccc8c8c8c8ccccccccc888c888ccccccccc0c0c0c0cccccccc8888cccccccccccc88888888cccccccc88880000
  | 2, 8 => 0xccccffffcccccccccccccfcfcccccfcfccccccffccccccffccccccccffffffffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc0000
  | 2, 9 => 0xd5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcfcfcccccccccdcdcdcdcdcdcdcdccffccffccffccffccffccffccccccccccddccddccddccddccccffffccccffff
  | 2, 10 => 0xeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0ddddddddddddddddddddddddccccccccdddddddd55555555ddddccccddddccccdddd5555dddd5555dd55dd55dd55dd55
  | 2, 11 => 0xeecceecccccccccceeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaee00ee00ee00ee00ececececececececececececcccccccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaa
  | 2, 12 => 0xeeeecccceeeecccceeeecccccccccccceeeeccccaaaa0000eeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eeee0000aaaa0000eecceecceecceecc
  | 2, 13 => 0xf000f000f000f000f000f00000000000f000c000f000c000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000
  | 2, 14 => 0xf0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000ff00f000ff00f000f0f0f000f0f0
  | 2, 15 => 0xf0f0f0f0f000c000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0
  | 3, 0 => 0xf0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0a0f0a0f0f0f0f0f000f000
  | 3, 1 => 0xf3f3f3f3f3f3f3f3f3f3f3f333333333f0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0fff0f0f0f0fffff0f0fffff0f0ffff0000fffff0f0f0f0ffffffff
  | 3, 2 => 0xf8f8f8f888888888f8f8f0f0f8f8f0f0f888f888f888f888f7f7f7f7f7f7f7f7f5f5f5f5f5f5f5f5f5f5f5f555555555f5f55555f5f55555f555f555f555f555
  | 3, 3 => 0xfaaafaaafaaafaaafaaafaaac888c888faaafaaaaaaaaaaafaaaf000faaaf000faaaaaaafaaaaaaafaaa0000faaa0000fa00fa00fa00fa00f8f8f8f8f8f8f8f8
  | 3, 4 => 0xfafaf0f0f0f0f0f0fafaf0f0aaaa0000fafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000fafa0000aaaa0000faf0faf0faf0faf0faf0faf0f0f0f0f0
  | 3, 5 => 0xfc00fc00fc00fc00fafafafafafafafafafafafafaaafaaafafafafaf0f0f0f0fafafafac8c8c8c8fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0
  | 3, 6 => 0xfcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcccfcccfcccfcccfcccfcccccccccccfcccccccfccccccc
  | 3, 7 => 0xfefefefeaaaaaaaafcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfca8a8a8a8fcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0
  | 3, 8 => 0xff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefefefefefecccccccc
  | 3, 9 => 0xff00ff00fa00fa00ff00ff00f000f000ff00ff00f000c000ff00ff00f0000000ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000
  | 3, 10 => 0xff00ffff0000ffffff00ff00ffffffffff00ff00ff0fff0fff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff000000ff00ff00fc00fc00
  | 3, 11 => 0xff55ff5555555555ff555555ff555555ff33ff33ff33ff33ff33ff3333333333ff0fff0fff0fff0fff0fff0f0f0f0f0fff0fff00ff0fff00ff00ffffff00ffff
  | 3, 12 => 0xffaa0000ffaa0000ffaa0000aaaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ff88ff88ff88ff88ff88ff8888888888ff88ff00ff88ff00ff55ff55ff55ff55
  | 3, 13 => 0xffaaffaacc88cc88ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaaff00aaaa0000ffaaaaaaffaaaaaaffaaaaaaaaaaaaaa
  | 3, 14 => 0xffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaafaaafaaa
  | 3, 15 => 0xffeeffeeaaaaaaaaffccffccffccffccffccffccff00ff00ffccffccccccccccffccffccaa88aa88ffccffcc00000000ffccff00ffccff00ffccff00ff00ff00
  | 4, 0 => 0xfff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffeeffeecccccccc
  | 4, 1 => 0xfffcfffcfffcfffcfffcfffcccccccccfffafffafffafffafffafffaaaaaaaaafff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff0f000f000
  | 4, 2 => 0xffff0000f0f00000ffff0000cccc0000ffff0000bbbb0000ffff0000aaaa0000ffff000088880000ffff000055550000ffff00000000ffffffff000000000000
  | 4, 3 => 0xffff0000ffffffffffff0000ffff0000ffff0000ffcc0000ffff0000ffaa0000ffff0000ff000000ffff0000fcfc0000ffff0000fafa0000ffff0000faaa0000
  | 4, 4 => 0xffff5555ffff5555ffff555555555555ffff3333ffff3333ffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ff
  | 4, 5 => 0xffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000ffff8888ffff8888ffff888888888888ffff7777ffff7777
  | 4, 6 => 0xffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc000ffffc000ffffaaaaffffaaaaffffaaaaffff0000ffffaaaaaaaaaaaa
  | 4, 7 => 0xffffeeeeffffeeeeffffeeeeccccccccffffeeeeaaaaaaaaffffccccffffccccffffccccffff0000ffffccccccccccccffffccccaaaa8888ffffcccc00000000
  | 4, 8 => 0xfffff0f0fffff000fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f0ccccc0c0fffff0f0aaaaa0a0fffff0f000000000fffff000fffff000fffff000ffff0000
  | 4, 9 => 0xffffff00cccccc00ffffff00aaaaaa00ffffff0000000000fffffcfcfffffcfcfffffcfcccccccccfffffafafffffafafffffafaaaaaaaaafffff0f0fffff0f0
  | 4, 10 => 0xffffffccffffffccffffffccccccccccffffffaaffffffaaffffffaaaaaaaaaaffffff00ffffff00ffffff00fffff000ffffff00ffff0000ffffff00ff00ff00
  | 4, 11 => 0xffffffff00ff00ffffffffff0000ffffffffffff00000000fffffff0fffffff0fffffff0ffff0000fffffff0ff00ff00fffffff0f0f0f0f0fffffff000000000
  | 4, 12 => 0xffffffff5555ffffffffffff55555555ffffffff55550000ffffffff55005500ffffffff50505050ffffffff44444444ffffffff33333333ffffffff0f0f0f0f
  | 4, 13 => 0xffffffffaa88aa88ffffffffaa00aa00ffffffffa8a8a8a8ffffffffa0a0a0a0ffffffff8888ccccffffffff88888888ffffffff88880000ffffffff77777777
  | 4, 14 => 0xffffffffc000c000ffffffffbbbbbbbbffffffffaaaaffffffffffffaaaaaaaaffffffffaaaaaa00ffffffffaaaaa0a0ffffffffaaaa8888ffffffffaaaa0000
  | 4, 15 => 0xffffffffccccc0c0ffffffffcccc0000ffffffffcc88cc88ffffffffcc00cc00ffffffffc8c8c8c8ffffffffc888c888ffffffffc888c000ffffffffc0c0c0c0
  | 5, 0 => 0xfffffffff0f0c0c0fffffffff0f00000fffffffff000f000fffffffff000c000fffffffff0000000ffffffffeeeeeeeeffffffffccccccccffffffffcccccc00
  | 5, 1 => 0xffffffffffaaffaaffffffffff00ff00ffffffffff00cc00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffffaaafaaafffffffff0f0f0f0
  | 5, 2 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffcc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x284879d4618b05002698ddd46190009a63575186400279879d461925d879d45fcb059761e735862c1400a165b50cf54
  | 5, 0, 0 => 0x2708ea1e751865002698f21e7518650025d93dc3618f550025d751863fc2750025d861d46194350025d879d46191b50025d911d45d8f55a1e5d879d4618b060025d879ce6192450026b9761e7518650025d879d450cc159761e751863b08d69761e751864609160025d879d450ca1500285a061e82cf550021e7258650cf55
  | 5, 0, 1 => 0x29284dd461943500281879d46180950025d879864603d59761e82dd45e4b060025d879863d4785a1681879d4618ec60025d75186460275002819c21e6183d500288a061e828f559761e751862dc9160025d7518650cdb59a61e7518650c916002819c1d46182750025d879d4618a350025d8797250cf550025d879d4618bb5
  | 5, 0, 2 => 0x25d751862dc275002697518650c2750028ea061e824f550025d879d461917500269879d46594350025d879d4618b659761e7517f50cf560025d7518650c9b5002859458650cf550025d879d46193a59aa5d879d471986600281879d46196559aa5d879d4619796001d4618b709c1359761e7358650cf560025d879d4610b05
  | 5, 0, 3 => 0x9763c895d4618b0697653879865bd1860025d619433d441500269879e16194350025d869d45f8f550025d87a0850cf550025d879d4618b150025d7118650cf5500261976157518650025d751863d47550025d8d5d4618ab50025d879d46187b50025d879d4618b550025d879433d45a50025d879862dc3d5002698798650c3d5
  | 5, 0, 4 => 0x269879d46191f50025d859d4610f550025d879d4618a5500270879d4619665002588796f50cf550025d879d46798650025d879d46011b50025d7517750cf550025d750b71502759761e751862c0a660021e751863d4715001d4619433d42950025d875cb618f550025d879d4610ec50028891a0a50cf5500269879d4619675
  | 5, 0, 5 => 0x28e9460950cf5500292a06147518650025d879d2618b050025d8ddd4618ab50026a879d46180f50026b975d46182750027a9761e7518650028887a0a6f0f5500285919d450cf559761e82d7250cf560021e7518650c9650025d9458050cf5500277879d4618b0500281879d46193850021e7518650c0b59d264879d4619436
  | 5, 0, 6 => 0x25d879d4619185002819a61e751865002117518650cf550025d87986484f550025d855d46186f50025d879d4458f55002819c21e7518659761e751865b4b060025d8f2137518650025d8f1d46192950021e7518646013500269879d46186f50025d879d4618ff50025d879d46192450026a9861e75186500270879d46196a5
  | 5, 0, 7 => 0x242879ce50cf559761e7518650cdb60021e751862dc13500269879d46191450028587a0750cf550025d751862d82750025d87a0b5bd185002929424550cf559d263879d46194360025d751864e82750025d751862e02050025d96d6f50cf550021e619433d43f50025d879d2618ec500270879d46180350021e751864d8f55
  | 5, 0, 8 => 0x9761e751862c08d60025d855d46194350025d751433d45850025d8cdd4618b050025d919ce50cf550025d879d4618b7500269879d46194350025d879d44605450025d879d43d47c5a065d879d4671866002819c21e7505450021e7518650cea50025d751862d42750025d618b70f42750028e87a097f0f550025d859d2618f55
  | 5, 0, 9 => 0xa1681879d4618b06a1681879d4618d66a365d879d4618b06002698f1d46192a50021e751433d45650025d8798650c9e50025d879e16594350025d879d42dc54500269879d450c5450025d751864b0f55a121e7518650cf560025d751862942750025d879d46193c59761e751862dc1c60025d8798650ccc50024d8798050cf55
  | 5, 0, 10 => 0x21e7517c50cf55a0670879d4618916
  | 6, 0, 0 => 0x28890a1e751433d58009761e7398650cf560025d879d4618b019d8009d21e751863a46f60025d7f98647cf509d8009765b7518650cf560025d879d4618f503d80097632751863586f6002819761e751843d5a5d919d4619433d49170025d879d4619433598008798650cf50f41360025d7518650c7f09da749761e7518650c917002749761e751864fd800a065d879f2618ca6
  | 6, 0, 1 => 0x25d87a0b67d6f50d80098a5d879d461943600281879d4619694d58009761e619431fc3d60025d879d46196a2458009761e751863d47760025d879d461943421800a0674975d46182760025d879d443c6f1518009763a879d43d45460025d8e61e7518650d8009761e7518650cb060025d879d46189c1bd800879d4619433801360025d879d4619433ad8009761e7f1ee751866
  | 6, 0, 2 => 0x25d879d4619473d58009761e75186434f560025d879d46194330d800a06749761e6183d6002819c21e7518650da749761e7518650ca27002749761e7f1d4619800a065d879d46a98660028e879c8619433d58009d21e751a96194360025d879d4618f5135800a525d879d4618b060025d879d450cf1151800879d46194343c1360025d879d4619432698009761e7518652cb06
  | 6, 0, 3 => 0x2739761e7518650d8009761e7858650cab60025d879d4659433d5a5d879d4619433d44770025d879d4661432a5a5d879d4619543d49170025d879d46196150d800a4a508418650cf5600281975d43d45409d8009761e7b18650cc8600274879d46181303d8009761e7518650c0d60025d879d46c5863d58009761e751431500e60025d751864c0f509d80097656879d4618f56
  | 6, 0, 4 => 0x25d87a0b5bd432c1800879d450cd6150136002749761e751864c9800975d46b9432fc276002819761e3d4540f58009865d879d4618f560025d879d46196350d8009aa1e7518650c1360025d7518650cf509d8009761e7f1d43d4546002729761e7518650d8009761e619303d43d600274976487517650d80097630879d46186f60025d87a0b5bd433598009aa5d879d4619146
  | 6, 0, 5 => 0x25d879d4619434098009765386d8650cf569aa5d879d46194329dc009761e7518659cab60025d879d4618911bd8009761e751142c05460028197650879863d58009761e80dd450cf5600281879d46189104d800879d43d45404c0f60025d94d8650cf5109a5d879d46195150cf570025d879d461943461800879d46192b3d41360025d8798650d040cd800a065d879d4618ec6
  | 6, 0, 6 => 0x28897646751433d58009761e7518650cfb60025d89dd4619432218009761e7518650ce060025d879d4619433f9800a065d879d46189c60025d879ae50cbf0f5800a061e7e9d4618f56002819d21e751863a58009761e619433d43d60025d87a0b739433d5a5d945d4619433d4917002819763275186359800879f2619433281360021e751432c05404da5d87a09751433d4917
  | 6, 0, 7 => 0x25d879d467d431518009761e7518650d0f6002928c2107518650da819761e7517e5bcf579763c751864a8f5245c009761e771d4618f560025d88dd450cf51418009761e75186464d669aa5d9221e7518650de5d879d4619433d49070025d879ec619433298009d1d46194309c1360027499a1e7518650d80097637751864a8f560025d879d44c8f515180099e5d879d4619436
  | 6, 0, 8 => 0x2748798650c3d04d8009760b5bd433d427600288919d45ed433d5800976517f1d4618f560021e751aa6194304da5d89a1e7518650cf570025d879c8601433d58009761e7518650cb460025d879d4618e31bd8009761e751434e45460025d8b5d4619433d5800a065d879d4618d56002889d21e7517b50d8009761e825fc750f569761e7518650cf5281c009761e751863b0036
  | 6, 0, 9 => 0x9d2669761e7518650de5d879d4619523d49170025d919d4619432c1800a065d8c21e7518660027c9761e751862c1a5d879d4619432c01c70025d879d4618a71fd800751433d45409c1360025d879d461943391800a3a1e7b9c8619436002749761e7398650d800976467518650cd6600292841d46194324580099a1e7518650c8c6002749761e7518603da5d879d4619433581c7
  | 6, 0, 10 => 0x21e7518650cec04d80097614751865d94360025d879d43d45403d8009761e829bc618f560025d879d4619433e98009761e751864acf560025d879d450cd6151800879433d4540f41369761e82d6f50cf50adc009761e75186450ec697653879865bd43399c00975d46191f2c02760026a9761e7518650d8009765a8798650cf560025d879d4619792c1a5d87a0b7517950cf57
  | 6, 0, 11 => 0xa065d94e1e6196f3d5c009761e74d8650cf560025d7518650c9c221800975d4618b009c2060025d879d4619432358009761e751c6618b060025d879d450cb0151800975d77518650cf560025d7b9d46194309d800976347518650cf56002508798650cf504d8009761e739433d45460025d879e1619433d5a819761e751863d45d70028e9d21e7218650d800a065d879d4618916
  | 6, 0, 12 => 0x25d879f27298650da859761e7518650cd670025d879d46191f2ad8009761e7518450cf569d25d879d461943019c009f65d879d4618f560025d8c5d461943359800976197518650cf560025d8798647cb00f5a5d8a21e7518650cb07002327518650cd604d8009761e619433d44f60025d879d46a1432fd8009761e7c98650cca69761e75186470f5245c009762b7518650cf56
  | 6, 0, 13 => 0x29297645751433d58009d25d7518650c2769c25d879d461943245c009761e751863d42f60025d879d4619433418009761e7518650d0969761e75186450b01bde859761e7518650cb070028e879c850cf51518009761e7b98650c3d60025d879d46195e2c18009761e751a050cf560025d879d450cf50e18009761e751976194360021e7518650c9c04d8009761e7c999619436
  | 6, 0, 14 => 0x25d87a09751433598009761e751aa6194360025d7518650cb809da5d879e07518650cd670025d879d46189100d800879d4619433e00e6002819761e7518638da5d879d4619433449170025d879d46998650d8009761e7518650c8a69761e75186494f5245c009761e7518650d0360025d879d46197e3b1a5d879d46f1863d49170025d879d4619434318009d2619761e751866
  | 6, 0, 15 => 0x2669761e751861bd8009761e7558650cf56002859761e82d433d5800879d4621433d41060025d879d4619592c18009761e7518650cda6002619761e750f51518009761e825d450cb060025d751433d45409d8009763c879d4618a769761e7518650cf50c9c0097646619433d43d60025d87a09739433d58009761e7518643c6560025d945d4619433598009d25d8798650c3d6
  | 6, 1, 0 => 0x28e87a09721433d58009763c751864a8d660025d879433d4540f5a5d879d4619433d49470025d87a0a5bd433d58009765370d8650c9160025d879d46194317d8009761e7518650cb760025d879d4605433d5800976357518650cd660025d879d42446f1518008c21e7518650c1360025d879d46190e1bd800a065d879d43b05460025d879d4618f5111800976517518650cb06
  | 6, 1, 1 => 0x28697648751433d58009761e7518650cd860025d879d4618f51a18009761e751ad6194360025d879d4619691bd800976327518650cd660025d8b9d461943359800a065d879d4618f060025d8f1d46192a2c1800a3a1e81d8650cf560025d879d450ce01518009761e751863d46c60025d9421e619433d5800a3a517218650cf560021e7518650c9104d8009761e7518650cec6
  | 6, 1, 2 => 0x25d921d460d433d58009763a879d4618de60025d879fe6191f24580097609751433d42760025d879e4619433d5800976458ea1e750f560025d879d450d0f151a5d879d4619433d48f79761e7519a6196f50dc009761e775863d46960025d879d4619432718009761e75186558b06002949761e751863b18009d65d7518650c276002819761d751863d58009d21e7518650ce96
  | 6, 1, 3 => 0x25d87a0950cf50f58009761e75186598f560025d87a075bd433d58009761e7518650cd56a065d879d4618d6245c00879d46194338c1360028e8798650cf51018009762c7518650cd660025d87a0a601433d5a5d9161e751433d49170028c97653619433d580097622879d450cf560025d879d4619223d58009758650c910f42769761e751862c0a71fdc009761e831d4619436
  | 6, 1, 4 => 0x25d879d461943311800a3e5d879ca6194360028199a5d879d46198009aa5d879d450c54697630879d461943075c00a065d879d0618f5600281879d4619353d5a819761e751862c091700274976197518650d8009761e635433d43760025d879d4618c71bd8009761e75186470d660025d9458650cf50f5a5d87a0a619433d49170025d92217751433d580087dd4619433d4126
  | 6, 1, 5 => 0x25d879d46196b29da5d89e1e7518650cd670027b9761e751863d5a5d879d4601433d49179763a879d4618f5245c00a221e751bc5ecf560025d879e87518650d80097630879d46194360025d87a14751861bd800a065d879d424454600281879d4618f503d8009761e7518650c8160025d879d46195b2c18009761e75186470b060025d879d4619302458009761e751864046f6
  | 6, 1, 6 => 0x25d879d4619252c180097646751aa6194369761e75191619433d5c009763c751864a8e060025d879d46f1862c1a5d89e1e7518650cb079761e7518650cf5175c009761e751863d41b60025d879d4619432458009761e7518650ccf60025d879d4619430298009761e75186494d660025d879d4619432918009763c6192a3d43d60025d879d46f1863598009761e7c943328546
  | 6, 1, 7 => 0x25d879d4618e61bd8009761e751864c0e360025d7518650cf5145a5d879d4619432440e70025d879d4618b01fd800879d4619353d40360025d851d470d8650d8008f21e751862c013600274975d450c5409da5d91e1e7518050cf5797653879865bd433d5c009761e751926194369761e7518650cf1245c00a4a10751863d46f6002819761e751865a5800841d4619433d4006
  | 6, 1, 8 => 0x25d879d46195f3d5a5d9221e7516f50cb070025d879d4619433718000025d751862dc275975d46194335891221c009761e75186570b06002749761e50c540f5800975d46191c3d42760025d879d46a943151a5d9221e7516f50cd679763c879d4618b029dc009d25d879d46054360025d879d46196f4618009761e751a750cd660025d7518650cf5055800a525d859d4618f56
  | 6, 1, 9 => 0x25d8f21e751864e58009be5d879d46194360025d879d46f9142c1a5d879d4619142c09170025d879ff7518650d8009761e6191c3d43d600270975d46194309d800a065d879d4618c760025d879d461943265800a065d879d46189560025d879d46f914359800a0661879d4618f560025d879d46194338d8009761e751862206f600274976508798650da5d879fc751863d4917
  | 6, 1, 10 => 0x2819761e751823d58009761e751433b05460021e7518604c0f039800a065d87a147518660021e751865a8f504d800975d461943344276002889761e829433d580099a1e7518650c1360025d75186494f509d8009761e82d6f50c9160025d75186520f5081a5d94e1e6198050cf57002819761e751864058009a61e7518650d2a60025d751bc618f509d80099a1e7518650c086
  | 6, 1, 11 => 0x25d8c9d450cd61518009761e7518650ca860025d879bc618f50f5a5d879d4619433d49379761e751864c8f5245c009761e7a9d461943697652879ce619433d5c009761e75186404b76002709761e619430f5a5d8f2257518650cf570025d751863586f09d8009761e6197150cf560025d9421e50cf5151800879d450c911501360025d879d46193b2c180097625879d4618b06
  | 6, 1, 12 => 0x25d879863586f0f58009861e751863d403600292a0610751863d58009761e751432705469761e7518653d433d5c00a221e8297b50cf560025d879d46194312d80097645879d450cd660025d8798650cd10f58009d21e751433a45460025d879d4618b01758009761e7518650ce560025d879d4619434b5800975d4618b01bc2760025d879d461d433d58009761e619253d43d6
  | 6, 1, 13 => 0x25d875d4619433d5a5d879d4619433d46170025d879862c06f0f5800a065d879d4618e660025d879d46418650d8009763c879d4618b060025d879d46ed8650d8009e25d879d4618b069761e7518650d39245c00a0674879d46193560021e751865a54304d8009761e8298650cd660025d879d4618f51d18009761e7518650cf060025d9161e751432c1a5d879d467d8650c917
  | 6, 1, 14 => 0x25d7518650ca709d8009c21e7518650ce960021e751865acb004d8009761e7518050cd6600281879d4618f51c98009763a879d4618d660025d751864a8f5069a749761e7518650c9f70025d8798650cf50f18009761e7518650c0960025d94dc3618f51bd800a0e1e7518650cf56002819c21e751863d5800975d46f9143d42760025d87a0a619432c18009761e751862ac6f6
  | 6, 1, 15 => 0x21e7518604c0f031a7497653879865bd4379761e751863d49103dc00976537458650cf560025d879d46191431da5d879d4619433589170025d919d4619432458009761e7518050cb060025d8ea1e751862c1800a065d879d2618f560025d879be450f50f58007518650c2704c0e69d25d879d461943175c00a061e751353d45460021e751863d46f04d800a065d879d4618886
  | 6, 2, 0 => 0x21e7518650d0104d8009761e7418650cf560025d879d4619253298009761e75186460f560025d879f07398650d8009761e6194329c3d60025d879d46187f1bda5d879d4619432c091700293976147518650d800975d46194309c0869761e7818650cf5215c009761e619432e43d69761e7518650cf5189e5d879ce619433d49170025d8c21e75143151800879d46194331c136
  | 6, 2, 1 => 0x25d879f7751862c1800975863d46f0f42760025d879d450c911518009761e751864ccf560028e879c8601433d580087a147518650c13600281975d4618d609da749761e7518650c8370025d879d46180f0398009761e7518650d0e60025d879d46196a3d58009761e7518650c8660021e619430f41303980099a5d879d461943600274879ed7518650d80097645751433d4276
  | 6, 2, 2 => 0x21e7518650cc004d8009758650d010f4276002819761e618d60f58009761e7519b6194360025d879fc751863598009761e751865954360025d879d4661142c180097645879433d43d60025d879d4619433858009761e7c986494ca69761e751b06196f3d5c00a2a5d879d45f543600281975d4618b009d8009761e619430f40860025d879d46196b4e58009760a619433d4276
  | 6, 2, 3 => 0x9761e779d4619433d5e649761e7518650cf57002819761e751862ad800975d46190f1bc2760025d8a9d4619432ad8009fe5d879d4618f560025d879d46f8f51f5800975d4601433d4276002819761e618b00f58009763a751863d42760025d879fe618f51e58009761e751865a54360025d879fc751862c18009765370d8650ce660021e751863581303d8009761e75186550916
  | 6, 2, 4 => 0x25d8ea1e618f50f5800a3a1e7f1c8618f560025d9521e7518650d8009a61e7518650cab6a065d879d4618ec245c00975d4619433c42760025d879d4538f51318009761e751bc6a98660025d879d450ce3151800976487517650cd660025d8fa1e751863d5800a065d94dc3618f5600288879d450cf515d800976327518650c9c60021e7518650ce604d800879d4618b004c0f6
  | 6, 2, 5 => 0x25d8798b50cf50f58009c21e841d46194360025d7518650c27039800879d46194322013600292935d4619433d5800879d4619433a40860025d87a09751432458009761e751863d46f60025d921d45d9432c1800976377518650cd660025d879d4619433898009761e6190f1bc3d60025d879d46196b2c18009761e751864c8d6600281879d4618f504d8009761e601433d43d6
  | 6, 2, 6 => 0x21e7518650cd704d8009761e751864f4f569761e7518650ce0245c009761e75186504f56002819761e751861fd8009761e619433c43d60025d879d46194331d8009761e7518603c0c60025d879d4619432558009761e751864c8b0600292a0674879d46198009de1e7518650cf560025d7517650cf505d800976517518650c9160025d879d46b8bf1bd8009761b7518650cd66
  | 6, 2, 7 => 0x25d879d4619432b5800751863d42704c0f60025d8f1d46192a2458007518650cd609c1360025d879d4609433d58009aa5d8f21e7518660025d87a147518650d800a065d618f50f42769d266879d461943245c009761e7518650c9060025d7f1d4618f509d8009761e7518650c8960025d8798650c3d0398009761e7ad8650cf560025d879d4619434058009da619761e751866
  | 6, 2, 8 => 0x25d8f21e750b01518009761e7f1863d43d600288879d45ed433598009761e7518642c6f60028e97651619433d5800879d4618f504c0360025d89a1e7518650d8007518650cb009c1360025d879d46193e2c18009d21e751861bc1369761e7518650d0f245c009761e7518650ca060028e9761e825433d5800975d4619142c02760025d8d61e751862c18009761e7518650c466
  | 6, 2, 9 => 0x25d87a0b5bcf51bd8009761e7398650cd660025d87986450b00f58009761e78d8647cb069761e751835bd433d5c009761e751863580f60021e618f50f41303d800a221e7517b50cb069761e7518650cd6181c009761e7518650cc0600292841d4619433d5800a161e7517b50cf560021e619433583d04d8009761e7518650d00600288879ce5ed433d5800975d4619433f4276
  | 6, 2, 10 => 0x25d9217650cf50f5a6a9761e7518650c9170025d879ce619432c1800879d43d46f1501360025d879d46191f3458009761e7518650cd360025d879d4619433998009761e751862c00f60021e7518650cab04d8009d25d879d46196a60025d879d46190a1bd8009d22f879d46194360025d879d4619522458008798650cb00f41360025d879d4619142ad800975d4619323d4276
  | 6, 2, 11 => 0x25d92e1e751863d58009761e7518650d0660025d879d461943221800976517518650ce560028e879c861943359800a065d879d46b8bf60025d879e27518650d8009761e75186528f560025d7518650d3909d800a065d879d4618f560025d879864c8f50f58009763d879d46194369761e7518650cab29dc00975d467d8650c2760029297650619433d580094dc3619433d4136
  | 6, 2, 12 => 0x25d879d4619433658009761e7b9d46186f60025d871d4619433d58009761e67d8650c3d60025d879d4618f52dd8009a61e7518650cf560028e879c8619432c1a819761e72d865bcf57a065d879d46196f359c009761e7516a3d45460025d879d2619433d58009761e7518650cdd60025d87a0a6a98650d80099a5d879d450c5460025d879d45c1433d58009761e75186470916
  | 6, 2, 13 => 0x25d7518650cd609d800619433d43d09c1360025d879d46f186245800879c8619433d40160025d8f2147518650d8009761e751862c07d60021e7f98647cf504d8009761e7519650cd660025d879d4619302b1800a21d45ed433d42760025d8fe1e751862c1a819761e751865bcb070025d879d46194335d800879d4619431fc1360025d8798650d390f5800879d45ed433d4026
  | 6, 2, 14 => 0x25d919d4619433898009865d879d4618b060025d879d4618f500d800975d4619432c02760025d879d45a5431518009d25d879d46186f60025d8f21e751863b1800975ce619433d4276002819d21e7518604d8009761e751862c07960025d94245879433d5800975d4618f509c0f60025d879d4659432c18009761e75186494916002619761e75186359800975d4619433581c6
  | 6, 2, 15 => 0x2749761e751864f5800a065d87a0b5bcf560025d879863d43d03d8009761e75186470bf69c25d94e1e7518650dc009761e7518650cce60025d8798650cd60f58009761e75186518f560026a9761e751865ad8009763c751863d47660025d879d4619432b180097646751863d46f69761e751aa61943245c009761e7518647ca76002888797b50cf50f5800a065d879d4618f26
  | 6, 3, 0 => 0x25d9423a879863d5800975d4619473d42760025d879d43d46f151800975d4619434041e60025d93a1e7518650da819d25d879d46180879761e77dd4619433d5c009761e7516b2c05460025d879d4619432ad800a061e750f51501360028e7218650cf509d8009761e7f1d4618d060025d8798650cb00f5a5d879d4619434041c70021e751864c0f504d800a0a5d879d4619396
  | 6, 3, 1 => 0x2927518650cf50a9800879d46b9432fc1369761e75186541433d5e92976536196f50cf57976508798650cf5245c00879d4619433d41360025d879d46b58050d8009761e7514331c5469761e7518650cec245c009761e751be45091600260879d450cf5149a5d879d464d433d48370025d8798652cb00f58009fa74879d46194360025d94dc3619433d5a5d8f21e751862c06f7
  | 6, 3, 2 => 0x281975d4618ec09d80097e1e619433d43b60025d87a14751431518009761e75186580b069d21e7518650ce9245c009761e75186444b0600261975d4618f509d800a065d879ee751866976327518650cd6245c009761e751a46194360025d879d46195d50d800a4a74841d46194360025d879d46d9863d58009761e751434045460025d879d4618f51b58009761e7518650cfc6
  | 6, 3, 3 => 0x2819d25d879d461980097645879d450c916002619761e618f50f58009761e7cd8650cf560025d619433d43d09d8009761e751b9450f560025d879d4619493d58009761e7f98647cf560025d751862446f09d800a0a5d879d4618b060025d8798c619433d5a5d879d46518650cb070025d91630879d450d8009761e751143d44360025d879d4619431fd800a065d869d4618f56
  | 6, 3, 4 => 0x9761e75193619432c1c009761e751956194360025d87a0a619432458009761e618911bc3d60025d87a127518650d80097651751863d46f60025d879e1619433598009763c859d4618f560028197646751863d5a819761e751863b09570025d7518650ce009d8009761e825d43d46f60025d7518650cfe09d800a4a10751433d4546002819761e618ec0f5a819761e751863d41c7
  | 6, 3, 5 => 0x2819761e750f51518009865d879d46190f60025d879d46194d3d5800975d46194343c2760025d879d4619303d58009761e619433803d6a4a85879d4619433d5c009761e751865acec60025d901d4619433d580087a0b5bd433d4136002749761c7518650d8009763a8c21e7518660025d879e1619432c18009761e7f9cb618f560025d879d450ce6151800a1681879d4618f56
  | 6, 3, 6 => 0x288879d46a97b50d8009761e76d433d44e60025d7518650cf5061a5d8f21e751862c01a70025d879d46b9432898009761e619433d42560025d879f96191f3d58009761e7518659cb060025d879d450d06151a5d879d4619433d41d70025d879d4601432458009761e751432205460025d8ea1e75186245a5d8c21e7518650c9170025d7518650cb409da5d879d4619433d49d7
  | 6, 3, 7 => 0x25d879d4619453d5a5d879d46196d50cf570026a975d46194309d8009761e7c98650c9f60025d879d46758650d8009761e7d9d4618f560025d879d46b9432fd80097648751433d459697646879d45bd433d5c00879d46191f2c01369761e7518650cf518dc009761e751433645460025d87a0b50cf516d8009761e7518650cf56002749761e7518600d8009761e6194343c3d6
  | 6, 3, 8 => 0x25d879d4619430d180097632851d46194360025d7c98650cca09d8009d25d94dc36194360025d879d43d45400d800975d450cb0150276002749761e7506f1518009761e751433d41969761e775d461943359c00a065d751862442769761e751862c0911fde5d879d46191f2c0a770025d751433585409d800a0638879d4618f560021e7b9d46194304da5d879cb6196f50cf57
  | 6, 3, 9 => 0x25d895d4618f51ad800919d4619433d41360025d9421e619433598009761e7518650d3860025d879d46194342d8009761e751864e51f69761e7518650ce3245c00a065d879862443d600274879d46194304d800a065d945d4618f560025d879d4618f51cd8009761e7f1d46189160025d87943358540f5800a065d87a09750f569761e7518f619432c1c009aa5d8798650c3d6
  | 6, 3, 10 => 0x2749761e7f98647d8009761e7518650d0a60025d921d45d9432458009c25d879d46186f60025d879f8619433d58009761e82d6f50cf560025d94dc350cf5151800976508798650cb060025d879d46698650d8009761e751432ac5460025d879d4618f51798009761e78d8650caa60025d879fb7518650d8009761e50cb01503d60025d879d4619433c9800879d46189104c0f6
  | 6, 3, 11 => 0x97653879865bd323d5e5d879d46196950c5f79761e7518650cf5171c009761e751863d43660026a879d4619433a58009761e6194340c3d60025d9121e751863d58009761e75186488d660025d879d4618d11bd8009761e7518650c2860025d879d4619322458009d25d619430f42769d25d879d461943021c009761e7518650cc560021e751433d45404d800975d46a98650c276
  | 6, 3, 12 => 0x25d50cf51503d09da5d94e1e67d865bd4379763c879d4618b0245c00a061e751864d4d660025d879ee7518650d8009761e73d8650cf560025d879fe47cf5151800975d4619432dc2760025d879aa619430f58009761e75186598d660025d8de1e751862c18009761e7518647cb060025d879d450c7f151a819761e751865bcec70025d879d46b97350d8009761e751862c0696
  | 6, 3, 13 => 0x25d921d45d94338d8009761a7518650cf56002819d25d879d41518009761e751b850cf5600000a0670879d46194009761e82d8050cf560025d879d4619522218009761e75186464f560025d7518650cec09d8009761e769d450cf5600274879d4619430398009761e751865614360025d879d4618b00818009761e7518650ccd6002749761e751864c1a639761e7518650cf57
  | 6, 3, 14 => 0x25d8798650cec0f5a5d879d4619433d41c70025d8798647cf50b98009d25d879d461943697625879d4619432c1e819761e751863d48d70021e825d450cf504d8009d1d4619433a427600288879d45ed43245a5d8f21e82dd4618b070025d879d4619432498009761e751cb618b0600281879d4619683d5800a061e751864d4b060025d9418650cf509d8007518650c9109c136
  | 6, 3, 15 => 0x25d8f1d46192a2ad8009761e7818650c8560025d879d46194322d8009761e7398650c9160025d879d4618a71bd8009761e751be450c760025d879d4534f51518009761e751862440f69761e751cc619433d5c009761e751303d45460025d919d4619433d5a5d879d4619433585d79761e7518650cec255c008798650c910f4136002517518650cf504d800975d461943270276
  | 6, 4, 0 => 0xa065d89e1e751863d5e5d879d46196a3d49170025d8798650c9c0f58009761e751864c4f560025d879d46a1432f5800a06709761e7518660025d879d4619432e1800a4a5d851d4619436002748798650ce90f58000025d879d46191850025d8798650cd80f5a5d879d4619432c05d797653879865bd43359c0097632619433583d60021e751861bc13039800a265d879d4619436
  | 6, 4, 1 => 0x9761e7518650cab1bdc00a05d4619353d42769aa5d879d46196f50dc00a3a1e7218650c91697628879d4619433d5c0097645879d43d46f60021e7518650ccb04d8009761e75186498b06002819761e751863458008f1d46192a3d41360025d879d450cf51518009761e7518650d0560025d879d46186f0218009c21e7518650cd460025d9221e739433d5a5d94e1e6196f50cb07
  | 6, 4, 2 => 0x2749761e82d6f50d8009621e7518650cf5600281879864d4f50f580097643879d46194369761e751865a543245c009761e7518650c7e60025d879d4619543d5800976307518650c2760025d87a0a618f51bd800a0a5d879d4618ec60025e7518650cf5099800975d4619011bc2760025d879d46b97d50d800a065d879d4618ee60025d879d4661432fda5d94e1e7398650cf57
  | 6, 4, 3 => 0x25d879d4618f50858009761e75186530f560025d7518650cf50e98009761e75186538b06002759761e7518650d800976308798650c3d60025d8821e619433d58009761e751803d46f6002819761e751863dd8009d21e75143150136002619761e75186245800976516196f50cf560025d879d4619432e9800975d4619432442760025d879d450cf51558009761e8256f50cf56
  | 6, 4, 4 => 0x25d879d4619433a1a5d879d46194331c9170025d879d4618f51a9800a061e7518604c0e60025d879f2751864718009c65d879d4619436002819761e7518629d8009761e751863c46f60025d8798650c910f5800976517518650cf560029291610751433d5800879d46191c3d41360025d879d4619432118009761e825d450cf569761e751865acb0245e5d879d4619433d4647
  | 6, 4, 5 => 0x2819c21e75186359a5d87a147518650c91700281879d46e9863d5800975d46194338c2760025d879d467d86461800a065d879d461808600270879d46194304d800879d6619433d41169761e7518650d01245c009aa5d879d46191f6976277518650cf5221c009761e751861bc0e60025d879d4619433198009761e7518650d2360025d879d46b9864958009d25d879cf619436
  | 6, 4, 6 => 0x281975d46190109d800a4a3a841d4618f56002689761e7518650d8009761e7518650c3169761e7518650cf5209e5d879d46194343c5d70021e7518650cd104d8009761e7518650ccb60025d879d447cb01518009761e751863dc0360021e75186494f504d8009da5d879d46186f60025d8f1d46192a3d5800a065d9161e750f560025d879d4618f5201800879d46f1863d4136
  | 6, 4, 7 => 0x292841d4619433c5800975d4619012dc2760025d879d4619433d18009761e5bd433d42b60025d6197150cf509d8009761e839d4618f560021e751862c06f04d8009761e7518650d10699a1e7518650cf5231c009761e7397b50cf560025d8798650ce30f58009d25d919d46194360025d879ee75143151800879d4618d61bc136002819761e829863d5a749761e7518650c1c7
  | 6, 4, 8 => 0x25d75189619433d58009761e7518650cf36002749761e751431518009b65d879d46194360025d879d46c1863d5800976337518650cf560025d879d46196a3598009761e619433d43e6002819761e751803d5800a025d879d4618f560025d879d4618f51e9a5d879d4619433989170025d921d45d8f51bd8009761e75186548f560025d879d46194307d8009761e7f98647cd16
  | 6, 4, 9 => 0x25d879d46191429d8009761e7519f6186f60025d879d46191c3d58009761e751b7618b069761e7518650cf5235c00a065d879d4618f160021e751863d4b304d8009763c751862c0276a065d879d4618f5245c00879d46f9143d41360025d879d46196a2c1a929761e7518050cf570025d879d46195a3d5a5d879c86196f50cb070025d8798652cf50d580097646751433d4546
  | 6, 4, 10 => 0x25d8f21e618b00f5800976517b9d46194369761e7518650cd1275c009761e7518650cc260025d87a097b9d450d8009761e7514341c4960025d879d450cf514d800a065d879d46180e60021e7518650ca704d8000025d879d4618b75000009a61e7518650d685976538798650cf570025d879d46b91c2fd800975d4629433d42260025d879d4619391bd8009761e7bdd4618f56
  | 6, 4, 11 => 0x25d8798650cca0c1800a221e7517b3d46f60025d879d4619433458009161e751433d41360025d879d46190f2c18009761e75186494f560025d879d9619433d58009761e751bc618f5697627879d4619433d5c00879d46194304c0860025d879d46191f3b18009c25d879d46194360025d8f21e751862ad800751863d46f09c1360025d879d4619432bd8009761e751864c8ad6
  | 6, 4, 12 => 0x25d879d4619433b980087a0a619433d4136002909761e72d863d580099a5d7518650c2760028e9361e619433d58009761e7518650c98600274976517518650d8007518650d0109c1360025d879d4618d61bd800879863d46f0f41369761e7518650cf5239c009965d879d46194369761e7518650cf521dc009761e7518650ce7600281879d4618d604d8009d25d87a09751436
  | 6, 4, 13 => 0x25d879d4619081bd8009761e7514e2c05460025d879d4618b01bd8009761e751432e85460025d751432445409d8009761e751864c8e660025d9261e7518650d8009761e751cb618ec60025d879d46cd433d5800a061e751862c01360025d879ce618f51bd8009761e7518550cf560025d879d4619431c1800a061e751864d4ec60025d751865a8f509d8009a65d879d4619436
  | 6, 4, 14 => 0x2749763c751864a9800879d4601433d41369761e7518650cf517dc008ea1e751863d41360025d879d46898650d8009761e6196a3d43d60025d879eb6194335980099a5d8798650c3d60025d879d461943199a5d879d4619432ac9170025d942308798650d8009761e77dd4619436a065d879d4618b029dc009761e751a750cf560025d879d461943129800a065d921d45d8f56
  | 6, 4, 15 => 0x2819761e7519f6198009761e751863d4b360025d9721e5bd433d5800976508798650c9160025d879d46f9143d5800975d46196950c2760025d879d4701863d580097659879d450cf560028e879c8618f51bd800975d8619433d42460025d879d4619433dd8009761e50c911503d60021e7518643c6f04d8009761e7519350c8360025d945d450cf51518009764f879d4618f56
  | 6, 5, 0 => 0x25d751863d46f09d800a161e7218650cf560025d751865acb009d800a05d4618f509c1360025d8f1d44a8f51518009761e6196950c3d60021e7518650c13039800a4a107518650cd660025d87a00751863d58009761e7518650ca760021e75186454f504d80097635751864a8f560025d879d4619432e5800a065d879d46193960021e7518650cf104da5d879d16196f50cf57
  | 6, 5, 1 => 0x25d879865acb00f5800a065d879d4618d6600281879863d43d04d8009762a7518650cd660025d879d46f97e3d58009761e7518650cde60021e7f1d4618f504d800975d46194331c276a06749761e75186245c0097645879d450cf5600274879d46196850d800a2281879d45ecf5600292909d4619433d58009761e7518f3d46760025d879d461943021800a4a107518650cb06
  | 6, 5, 2 => 0x25d879d4618e01bd800a061e751864d49160025d851d46194309d8009761e751862dc276002819761e751862c1800975d461943404d660021e75186450b004d8009761e8298650cf560025d879d450cbf115800a065d879ce618f569d25d879d461943215c009d25d879d46191c60025d7518650d0109d8009761e618f51bc3d60025d94609751433d58009aa1e7518650d356
  | 6, 5, 3 => 0x9763c879d46196f2c1c0097629879d46194360025d8798650d010f5800879d4619443d40f60025d879d461943275800921d45d9433d41360025d879d461943469a5d879d4619142c0a770025d94dc3619323d5800a221e81dd450cf569761e7518650d391c1e5d879d4619303d49170025d879d4618b00698009761e6194331c3d600269879d4619433598009761e7519c619436
  | 6, 5, 4 => 0x25d879e36194332980097646751bc618f560025d879d46190f1bd800975d4619434002760025d879d4470f51518009d25d879d46192569d25d879d461943015c00a3a81879c8618f560025d87a14619430f58009761e7518050cf560021e751864c8f504d8009763a879d4618f560025d879d4619430758009d25d879d46f18669d25d89e1e7518650dc009a61e7518650cb06
  | 6, 5, 5 => 0x25d879d4619153d5800879d4619434e41369761e75192619433d5c009761e7518650cf160025d879f07518650d800879d467d8650c1369761e7518650cc7281c00975d4619433982760025d879d4619394518009761e751863580360021e7518650c13031a5d879d4619433d49170025d879d46193f3d58009761e751864bcf560025d879d462d433d5a83879d46196f50cf57
  | 6, 5, 6 => 0x25d7518650c8809d8009761e75198450f560025d8798650ce60f58009aa5d879d46186f6a1681879d4619433d5c009761e7514334454600281975d4618f509d8009761e751253d45460025d879d950cf51518009761e7518650c0e60021e75186480f504d8009761e751bc3d45460025d879d4618b000d800a4a10619433d43d6a365d879d4619433d5c009c25d879d450c546
  | 6, 5, 7 => 0x25d879d42c06f1518009761e7f1d4618f560025d879d4619551fd8009d25d879d46f91460025d751863d4b709d8009761e7518655d4360025d879d4619434dd8009765370d8650cd66002769761e7518650d800975d4619433588860025d879d46194337d8009761e7518e618f560025d879d43586f151800975d45c1433d42760021e7518650cb204d8009d21e7518650c976
  | 6, 5, 8 => 0x2819761e751863818009761e84dd46194360025d8798650c880f5800879d4618f504c0f60025d879d4619433e58009761e7518654d4360025d879d4619434a5a5d8f1d46192a3d46f70021e7518650cd604d8009765370d8650cb060025d879f2618ca1bd8009761e751ab618f560025d879d46194301180097648751764c0f560025d87986528f50f5800a065d879863d43d6
  | 6, 5, 9 => 0x25d751863d42700d800976487517650cf5600274975d46186f09d8009761e751864246f60025d8858650cf50e58009761e7518650cfd69d25d879d47458650de5d87a0b5bd433d49170025d879d46196a3b1a5d879d461943358a770025d879d4619343d5800879d4619432c01360026a879d4619432b98009761e8158650cf560021e7398650cf504d8009761e75186450b06
  | 6, 5, 10 => 0x25d85dd4619433598009761e619433d42c6002929aa1e7518650d8009d25d9161e7514360025d619433583d09d80097624879d4618f5600274879d46196a3a58009761e799d46194360025d879d4619323d58009761e751433d4236002819761e7518643d800976467516f50cf560025d879fe6191f359a5d879d4619432c0a770025d879d46190c1bd800976367518650cf56
  | 6, 5, 11 => 0x9761e7518647cb0245c009761e618f50f40360025d619432c03d09d8009761e7518650c0c60021e7518650c130358009761e751433d42d600261879d4618f51b9800879d450c5404c0e6002749761e6186f0f58009761e751bc618c660025d879d46194301d800a2e5d879d45f8f560025d879d4659432ad8009761e751aa6186f60025d879d450ca71518009761e7f98647cb06
  | 6, 5, 12 => 0x2819aa5d879d46198009761e7518650c4860025d70d8650cf50518009761e75186480f569761e7b9d461943245c009761e75143150086a1e5d879d4619433d5c009761e7518650cf660025d879d4618da1bd8009761e7518650d3960025d91a0a619433d5800975d43d46f1502760025d879d46197e2c18009761e7519f6194360025d7518650cab09d8009d25d87a0a619436
  | 6, 5, 13 => 0x25d751434045409d8009761e3d46f1503d600281879d4618ec04d800976538798050cf560025d879d4619423d5800975d4619433f0276002749761e7518050d8009761e7518650cb26002749763a879d46198009761e619432ac3d6002819761e750d61518009861e751863d4136001d4619433d42704d8009761e751864c0d660025d879d46fd8650d8009761e7518649cf56
  | 6, 5, 14 => 0x25d879e36191f3d58009761e619433d4166002819761e7518623580097650879863d46f6002819761e750b0151800a221e7517b50cf560021e751862446f04da5d87a14751865bd4370025d879d4618ec1bd8009761e829433d45460025d879d4619302c1a5d8ca277518650cf57
  | 7, 0, 0 => 0x9761e7518650cb060025d87a10751863d46f70025d879d45d9433d45470025d879d46194347cd67000009761e7398650cf56000009761e751863d40f60025d879d4619433d45779761e7518650cf53589180025d879f2751863d46f7000009761e7518650cd66000008798650cf50f4136002819761e751863d4e970025d879d46197350cf570021e7518650d2a3d41379761e7518650cf5244278002749761e7518650c917
  | 7, 0, 1 => 0x25d879d46f98650cc770025d879d47218650c91700000a3a1e7218650cf560025d879d46195550c917002889761e7517b50cf570025d879d4619433d46570025d879d450cf52445470025d879d46f9863d46f70025d879d4619432448c70025d87a097518650cf570025d921d4619433d42770025d879d46194347cb070025d7518650cf509c137002669761e7518650cf57002749761e82dd46194379761e7518650cf52c0918
  | 7, 0, 2 => 0x25d879d4619433d45070027c9761e7518650cf570025d8ca1e7518650c917002819761e751ae618f57a4a5d879d46196f50cf580025d879d450d073d45470025d879d46196950cf570025d879d4619434d4917002749761e7518650cbf70025d8798650cf50f43370025d87a0b751433d4547002819761e751865bcf570025d879d470d8650cf570025d9221e619433d43d70025d8798650cf50f41370025d879d4619433d4527
  | 7, 0, 3 => 0x2819761e7c9d4618f57000009761e751862446f60025d879d46196b3d4b079761e781d4619433d49180025d879d450cf52fc5470025d879d46197b50cb070021e7518650cf504c1070028e9761e7218650cf570025d7518650d1f3d427700000a065d879d4618ec60025d879d46197950cf57000009865d879d4618f5600000975d4619433d42760025d879d46197b50cd670029287a107518650cf570025d8961e751863d46f7
  | 7, 0, 4 => 0x25d879d4619433d42b7000009761e7518650ce060025d879d4619433d4c770025d8798650d1f3d43d7002749761e7518650c5470026e9761e7518650cf57002819761e841d4618f570025d8aa1e7518650cf570025d879e97518650cf570021e7518650cf53a41370025d7518650cf509c2070021e759d4619433d4137000009761e619433d43d60025d879d47198650cf570025d879d46197d50cf570025d879d4619434a8f57
  | 7, 0, 5 => 0x25d751865ed433d42770025d879d4619433582770025d879d46196450cf570025d879d4619434a0f570025d879d4619433583d7002889761e751863d46f7000009761e7518650d0f60025d87a147518650cf570025d94e1e751863d46f79761e7518650d143d46f80025d879d450cf51504c7002819761e751be618f570025d879d46195e50cf570025d879d461943404f570025d879d4619433d4bc70025d8f21e751863d46f7
  | 7, 0, 6 => 0x25d879d464d8650cf57000009761e751433585460025d879f2751ae6194379761e7518650cf5328918000009aa5d879d46194360025d879865ed433d43d70025d879d4619433d4e670021e751ae619433d41370025d879d461943358b070025d879d46195950cf570025d879d47098650cf570025d94dd470d8650cf579761e7518650cf52446f80025d879d4619432c02770021e751865bd433d41370025d879d4619432c03d7
  | 7, 0, 7 => 0x25d94e1e7518650ce670025d879d67518650cf570025d8f1d4619434a8f570025d879d4619433d4c970021e7c9d4619433d4137002929761e7518650c9179761e7518650cf5244858000009761e7c98650cca60025d94e1e70d8650cf57002939761e7518650cf57002749761e751c36194370025d879d4619433d4887000009761e751432c05460025d879d4619433d410700000a065d879d46189160025d879d4619433d45b7
  | 7, 0, 8 => 0x97627879d4619433d49180025d879d46198350cf570025d879d450cf51505270025d87a047518650cf570025d879ec7518650cf570021e751be619433d4137000009d25d7518650c2760028197653879d4618f570025d879d46f986450f570025d879d46195650cf570025d7518650cf50f42770021e841d4619433d4137002819763c879d4618f57002869761e7518650cf570025d879fe7518647cf570025d879d4619433d4e97
  | 7, 0, 9 => 0x25d87a177518650cf570025d9361e7518650cf570025d8798650cf50f4277000009d25d8798650c3d6002749761e751865f5437002749761e7518650d2a70025d9721e7518650cf57000009761e751aa6194360025d7518650cf52c0277002749761e751863d46f70025d879d46196b3d46f700288a065d879d4618f570025d879d470d433d45470025d7518650cf53582770025d879d87518650cf570025d879d46a18650cd67
  | 7, 0, 10 => 0x25d879d46b98650cf570025d879fe7518650c9170025d879d461943470f570025d8798650cf52c03d70025d879dd7518650cf570025d9161e7518650cf570025d879d463d8650cf570025d879e57518650cf570025e9761e7518650cf570025d879d461943358c8700000975d450cf5150276a065d879d4619433d49180025d879d46d58650cf570025d8798650cf53583d70025d879d46196f50cf570025d879d450cf5150507
  | 7, 0, 11 => 0x976327518650cd660025d879d461943494f570025d879f27518650cf570025d879d46f18650cf5700000976508798650cf5600000879d461943244136000009761e7518650cec60025d879d4721863d46f7000009761e50cf51503d60025d879d450d2a3d45470025d879d47058650cf570028ba065d879d4618f57002749761e851d46194370025d879d46196950d3570025d879d46195b50cf570025d879d4619433d4ab7
  | 7, 0, 12 => 0x253879d4619433d41370025d879d4619434b8f570025d879db7518650cf57a3a5d879d4619433d49180025d879d46a9865ed4370025d879f47518650cf570025d879d4619433d47f70025d879d4619433586f70025d8ca1e751863d46f7000009761e7518650c9c60023c879d4619433d41370025d87a107518650cf570025d879d46198050cf570028e9761e7518050cf57000009d21e7518650ce960025d879d4619353d46f7
  | 7, 0, 13 => 0x25d879fa7518650cf57002749761e7518650ce970025d879d46f58650cf570025d87a0b7516f50cf57002939d25d879d46194370026a9761e7518650cb070025d879d461943328b070025d9221e7518650c91700288879d4619433d4137002819d25d879d4618f570025d879d4619432441370025d879d46195c50cf57002819761e751865acf570025d879d461943358ca70025d879d4619432c06f70025d879d46f98650cf57
  | 7, 0, 14 => 0x25d8798650cf50f43770025d879d450cf53a4547002819761e751c8618f570025d879d4619433d49f70025d879d4619434ecf57002959761e7518650cf57976539221e7518650cf580025d8961e7518650cf579761e751865d9433d49180025d7518650cf509c2670000097630879d46194360025d879d461943478f579761e751c3619433d46f80025d879d46f943450f579761e7518650d143d491800000a061e751864d4f56
  | 7, 0, 15 => 0x28197632879d4618f57002789761e7518650cf570025d7518650cf53282770025d94e1e6196f50cf57002749761e751865bd437002819761e751864d4f570025d921d46197650cf570025d879d46194347c9170025d879d46b9433d4bf70025d879d47158650cf570025d879d4619433d45d7002619761e751863d46f7000009761e7518650c9160026c9761e7518650cf570025d7518650cf51bc2770025d9221e7518650ce37
  | 7, 1, 0 => 0x2889761e7518650cf570025d879d45bd433d45470021e751865ad433d41370025d8798650cf53283d70025d879d471d8650cf570025d879d461943500f570025d94e1e7518650cf57002819761e7518650cb070025d879d46194850cf570025d879d4619433d4837002749761e751ae6194379761e82dd4619433d49180025d8798650cf51bc3d79761e7518650d2a3d46f80025d8f21e7518650cf57002819761e7518650cd67
  | 7, 1, 1 => 0x25d879d46618650cf570025d87a017518650cf57002749761e841d46194370025d879d46958650cf570025d879d4619433d43b70025d879d4619433d42a70025d879d46b9433d45479761e7518650cf52fc9180025d879d46194343c6f70028f9761e7518650cf57002749761e7c9d46194370025d8ea1e7518650cf57002929761e751863d46f70025d879d4619433d4007000009761e7518650ce3600274879d4619433d4137
  | 7, 1, 2 => 0x28e9761e7518650cb0700281975d4619433d42770021e751c8619433d41370025d879f2751433d45470025d879f77518650cf570028b9761e7518650cf579d25d879d4619433d40880028e9761e7518650cd67002749761e751be6194370025d879d4619433d4a970025d879d4619433589c70025d879d4619433d41e700288879d46197b50cf570025d879d46197b50c9170025d91a1e7518650cf570025d879ed7518650cf57
  | 7, 1, 3 => 0x25d879fe751863d46f700232879d4619433d4137002819761e619433d43d70025d879ee7518650cf570025d879d46197850cf570025d879d461943450d67000009763c879d4618b060025d879d4619433d40170025d879d46f9433d45470025d879fc7518650cf579761e7518650cf52445480025d879db751433d45470021e7518650d353d41370025d879d46191f3d4b070025d87a10751433d45479761e751865bd6c50cf58
  | 7, 1, 4 => 0x25d879d4619433d42270025d879d4619433589170025d8798650cf50f439700292a065d879d4618f57002749761e7518650cf570025d879d4619432442770025d879d46197650cb070025d879d46196b50cf5700000879d4618f51bc1360025d879d4619433d4be7002889761e82dd450cf570025d879d4619432443d70025d879d46197650cd670025d879d461943450b070021e7518650cf504c0f70025d8c61e7518650cf57
  | 7, 1, 5 => 0x27497653879d4619437000009761e751432445460025d879d4619433d48c70025d87a0b7518650cd67000009761e751865a8f5699a5d879d4619433d49180000099a5d879d46194360025d879c86196f50cf570025d9461e7518650cf5700282a065d879d4618f570025d879d461943410f57002749763c879d46194370025d879d4619432c09170025d879d4618f51bc6e70028e975d4619433d42770025d879d4619434c8f57
  | 7, 1, 6 => 0x28f9d25d879d46194379761e751c3619433d49180025d8f21e751864a8f570025d8f21e751433d45470025d879d4619434f8f57002969761e7518650cf570025d879d47218650cf57002889d25d879d46194370025d9221e751863d46f70025d7518650d143d42770025d879d46195550cf570025d8d61e7518650cf570025d879d4618f51bc1370025d87a0b7518650cb070025d879d46d18650cf570028e9761e619433d43d7
  | 7, 1, 7 => 0x25d879d4619433d40f79761e82dd470d8650cf580025d879d4619432fcb070025d879d468d8650cf570025d8ca1e7518650cf570025d8be1e7518650cf57002609761e7518650cf570025d8ba1e7518650cf57002819761e7f9d4618f570025d8798650d143d43d70025d94e1e751433d45470025d879d4619434d4f570025d879d461943358bf7000009761e751865a54360025d751865d9433d42770025d879d4619433d4357
  | 7, 1, 8 => 0x292879d4619433d41379761e7518650d2a3d49180025d879d46191f3d46f70025d82dd4619433d42770025d9561e7518650cf570025d879d4618f51bc697000009761e751863d46f60025d879d46197450cf57000009761e751865acb060025d879e07518650c91700000a061e751863d41360025d8861e619433d43d70025d879865d9433d43d70025d879d46b986470f570025d7518650cf5244277002889761e751433d4547
  | 7, 1, 9 => 0x9761e82dd4619433d42b8002819761e751863d41370025d879d4619433d47d70025d7518a619433d42770025d879d4619432c0547000009761e851d46194360025d87a0b619433d43d70025d8fe1e7518650cf57a065d879d46196f50cf58000009761e7518650d0160025d879d4619433585470025d879d4619433d4497000009761e7518650cc760025d879e37518650cb070025d8b21e7518650cf570025d8798650cf52443d7
  | 7, 1, 10 => 0x9761e7518650ce660021e7f9d4619433d41370025d879d46197b3d46f70025d879d4619432446f70025d8798650cf52fc3d70021e75186511433d41370025d879ee751c861943700000a4a107518650cf56002819761e7518650cec7002619761e7518650cf570025d879f275186494f57002749761e751865ad4370025d879d4619433d47970028197648879d4618f570025d8798d619433d43d70025d7518650cf52fc277
  | 7, 1, 11 => 0x25d879d4619432448579761e7518650cf5244888000009761e7518650c886002819761e7518647cf57002749761e751c86194370025d7518650cf515027700000a065d879d4618f560025d8798652d433d43d79761e75193619433d49189763c879d4619433d46f8002749761e751433d45470027e9761e7518650cf570025f9761e7518650cf570025d879d4619433289170025d879d45ad433d45470025d879d4619433d4ae7
  | 7, 1, 12 => 0x2709761e7518650cf570025d879d4721433d45470025d879d4619433d4457002829761e7518650cf5797632879d4619433d41c80027497632879d46194370025d879d470d8650cb070025d879d461943474f570025d8798650cf51503d70025d879d46196050cf570025d879d461943444f57002749761e7518650d3579761e7518650cf53a49180025d879d470d8650cd67002929761e7518650cf5700292976107518650cf57
  | 7, 1, 13 => 0x25d879d450d353d4547000009761e751863d40360025d879d4619433d4d4700000975d4619432c02760025d879d4618f51bc277000009d25d879d46186f600248879d4619433d41370025d879d4619433d47270025d879d4619433d4d179761e751865d96f50cf580025d87a0a7518650cf570025d879d4618f51bc3d70025d879d46c98650cf5700000975d461943358276002819761e751cb618f570025d89e1e7518650c917
  | 7, 1, 14 => 0x25d879d4619434042770025d879d4619434a8b07002819761e751865ecf570025d879d46194450cf570025d879d4618f52c06f7002819761e7518650c9179761e751865bd433d4918000009761e619433583d60025d9161e841d450cf570025d879d4619434a8d670025d8ca1e751433d45470025d879d4619433d4247002609761e751433d45470025d879d4618f53586f70025d879d46b18650cf570025d879d4619433d4aa7
  | 7, 1, 15 => 0x25d945d47218650cf5700000879d4619433d41360025d879d450cf51504979763c879d4619433d41a80025d87a09751c850cf5797641879d46196f50cf580025d879d46196750cf57000009765370d8650cf560025d751c3619433d4277000009761e750f51bc5460025d8aa1e7518650cb079761e751ae619433d4918000009761e7518650cab60025d879fe7518650cf570025d879d4619433d4bd7000009761e619432c03d6
  | 7, 2, 0 => 0x292976537518650cf57000009761e7518650c7f60025d9221e751864c0f570021e7518650cf504c0e79761e841d4619433d49180025d879d4619433d46e70025d879d4619433d4a770025d879c3619433d43d70021f879d4619433d41379761e7c9d4619433d49180025d9321e7518650cf570025d879d4619433d45970021e7518650d1f3d41370025d88e1e7518650cf570025d87a077518650cf570025d8ea1e841d4618f57
  | 7, 2, 1 => 0x25d879d4619433d4337002819761e751863d4d670025d9221e7518650cf570025d879d4619433d44070025d879d4619433d4137002819761e751863d427700000a06749761e751866000009758650cf50f42760025d879d4619433d40870025d7518650d2a3d42770025d879f97518650cf579761e751be619433d4918002819761e751863d43d7000009761e7f98647cf560028e9761e7518650c9179761e7518650cf52447f8
  | 7, 2, 2 => 0x25d879d46197650c9170025d879d4619433a4b07002829d25d879d461943700000a065d879d43d45460025d879d46197550cf579761e751865bd433d45480021e751865ed433d4137000009761e751864c0f560025d879d467d865bd4370025d879d4619433a4d670025d879d461943450917002819761e751863d4b070025d8798650d2a3d43d7002929d25d879d46194370025d7518650d013d42770025d879d46196e50cf57
  | 7, 2, 3 => 0x25d87a0f7518650cf570025d879d46196f50cd670025d87a1b7518650cf570025d87e1e7518650cf570025d879d4619433d4f170025d879d4619433d44270025d8de1e7518650cf570025d879d46194347cf5797653879d46197a50cf58000009761e751ae50cbf60025d879d4619433d4697000009761e7518650cf560025d9221e7517650cf57002929761e751433d45470025d879d46190f3d46f70025d879ec7518650cd67
  | 7, 2, 4 => 0x25d879d472d8650cf570021e7518650cf50f41370025d87a067518650cf570025d879d46194344cf5797653879d4619433d49180025d879d461943358ab700281879d4619434d4f570025d879d46b98650cd679761e7518650cf52448380025d879d4618f53286f70025d879d46196f50cb070025d879d4619433d4207002749761e7f9d46194370025d87a0b7518650c9179763c879d4619433d49180025d879d4619433d40e7
  | 7, 2, 5 => 0x9761e751c36196f50cf580025d8798650cf53a43d70025d879f27518650cd670025d879d4619143d4b070025d879fe751433d45470025d92a1e7518650cf570025d879d4619432fc9170021e7518650cf53581370021e7518650cf509c137000009d21e7518650c136a225d879d4619433d49180025d879d47398650cf570025d879d4619432c0ab70025d879d46b98650cb079763c87a0b7518650cf580025d7518650cf53a4277
  | 7, 2, 6 => 0x25d88e1e751433d45470025d879d46f98650cd670025d87a107518650cb07002749761e7518650c0879761e7518650cf52c0a7800000879d450cf51501360028e879d47218650cf570025d879fd7518650cf570025d879f27518650cb070025d879d46197b50cf570025d87a107518650cd67000009761e82d6f50cf560028e9761e82d8650cf570025d761d4619433d42770021e7518650cf52c01370025d95e1e7518650cf57
  | 7, 2, 7 => 0x25d879d4619434e4f570025d879d461943244547002819761e751863d46f70025d879d467d8650cf570025d751ae619433d4277000009761e7518647cb060025d879d46bd8650cf570025d879d46f98650cb070025e975d4619433d42770027497648879d46194370025d879d4619433d42e70025d90a1e7518650cf570025d879f57518650cf57002749761e7518650c1370025d751865bd433d42770025d879d461943498f57
  | 7, 2, 8 => 0x25d879d4619433d41c70025d879d4619433d4277000009d25d879d46194360025d841d4619433d42779761e751865ad433d49180025d879d46194e50cf570025d879d4619433d43d70025d7c9d4619433d42770025d879ae619433d43d70025d9221e751433d45470025d879d450cf5150137002819761e751863d4ca70025d94e1e751864c8f57000009761e7b9d46194360025d879865bd433d43d700290a065d879d4618f57
  | 7, 2, 9 => 0x25d879d4619433d4d27000009761e751433d45460025d879e77518650cf579761e7518650cf52448c80025d8f21e7518650cd670028e9761e751863d46f7002669761e7518650c9170025d87a10619433d43d70025d879d4619433d4b070025d879f2619433d43d70025d751be619433d4277002749761e7518650d1f70025d879d4619433d4d670025d87a0d7518650cf5700000976467518650cf569d25d879d4619433d4918
  | 7, 2, 10 => 0x9761e7518650d353d49180021e7518650cf51bc137002889761e7518650cb070025d879d4619143d46f7002859761e7518650cf57002889761e7398650cf570025d879d470d8650c9170025d94e1e7518650cb07002889761e7518650cd679761e751c8619433d49189761e75186555433d49180025d879d46192a47cf570025d879d450d1f3d45470025d94e1e7518650cd670025d879be619433d43d70025d8f21e7518650cb07
  | 7, 2, 11 => 0x25d879d4618f52446f70025d879d46196a50cf570025d879d4619432c0a970025d879e07518650cf570025d879fc751c8618f570025d879f27518650cca7002819761e751863d4ec70025d879d46618650cb070025d879d46196c50cf570021e7518650cf53281370025d919d46197b50cf570025d879d46a18650cf5700000975d4619432442760025d879d4619763d46f7002749761e751865ed43797632879d4619433d4918
  | 7, 2, 12 => 0x25d879d4619433d4e070025d879fe7518650cd170025d94dd4619433d4277002749761e7518650d397002819761e751863d40370025d75186521433d4277002819761e859d4618f570025d879d4619433d4c870028c9761e7518650cf570025d879d45ed433d45470025d879d46dd8650cf57000009761e619432443d60025d879d4619434a891700000976517518650cf560025d8f1d4619433d4277000009761e825d450cf56
  | 7, 2, 13 => 0x2749761e7518650c2770021e7518650cf504c1170025d879d46194343cf570025d879d4619433d43770025d94e1e619433d43d7002749761e7518650c3d70025d8f21e7518650ce07000009763c751864a8f56a4a8e9761e7518650cf5800288975d4619433d42770025d8f21e619433d43d70025d8e21e7518650cf570028ea065d879d4618f570025d879d4619433d41470025d87a0b751863d46f70025d879d4619433d4027
  | 7, 2, 14 => 0x21e7518650cf83d4137002909761e7518650cf57002749761e7518650cb070025d879d4619433d46f70025d879d46196b50cb0700281879d4619433d41370025d879d4618f51bc6770025d879d4618f51bc6b7002819761e75186450f570025d879d4618f52fc6f70025d7518650cf509c1e7002749761e7518650cd67002889761e619433d43d70025d879d46196b50cd670025d8ee1e7518650cf570025d879d4619433d4267
  | 7, 2, 15 => 0x25d879d4619432448870025d879d47218650cd670025d879d46658650cf570025d879d47298650cf57002819761e751863d49170025d879d450cf53585470025d879d464d8650c9170026a9761e7518650cf570025d879d450cf5150277000009d25d879d450c5460025d879d4619433d4ca70025d9421e7518650cf570025d879d4539433d45470025d879d450cf51503d7002819761e751865d8f570025d8798650cf50f43b7
  | 7, 3, 0 => 0x28e879d4619433d41370025d879d4619433d47670025d879d4619434d4d67002819761e82dd4618f570025d9421e8418650cf57002929761e7518650cf170025d879d47218650cb070025d879d4618f51bc5470025d879d4619433a4917a4a5d879d4619433d49180021e7518650cf504c1270025d879f2619433d4ca7002819761e751865f8f570025d879d4619433d4857000009761e75186470f560025d879d450cf52c0547
  | 7, 3, 1 => 0x9761e751863586f60025d879865ad433d43d70025d879d4619433d4117000009761e7518650cd160025d8ca1e7518650cb07000009761e75186494f560025d7518650cf509c2270025d879d46196850cf5700292976487518650cf57000009761e751bc618f560025d89e1e7518650cf570025d879d4619434d4b0700274975d4619433d42770025d8ca1e7518650cd67000009c25d879d46194360025d751865ad433d4277
  | 7, 3, 2 => 0x21e751865d9433d41370025d9221e7516f50cf570025d8798650d043d43d70025d751c8619433d42770025d879d46b98650c9179761e7f9d4619433d49180025d879d4619433d41a70025d879d4619433e0f570028a9761e7518650cf57000009761e751862c06f6002819761e7518650cf570021e7518650d143d41370025d879d46196f50c917002749761e619433d43d7002819761e751863d4bf70025d879d46a98650cf57
  | 7, 3, 3 => 0x2819761e751863d45470025d879f27518650c9170025d8c9d4619433d42770025d879d470d863d46f70025d879c8619433d43d70021e7518650cf52441370025d879d4619433d43970025d8c21e841d46194370025d7518650d353d42770025d879d4619433d4ec7000009761e751be450f5697653879d46196f50cf5800294a065d879d4618f570025d879d4618f51bc6579763c879d46196f50cf580025d879d4619433d44e7
  | 7, 3, 4 => 0x25d879d47458650cf570021e82dd4619433d41370025d879d4619432447f70025d8798650d353d43d70025d879d4619433d49c70025d879d4619433d403700000879d46194304c0e60025d87a167518650cf570025d87a107518650c917002749761e7518650c6f700274879d4619433d4e970025d8798650cf50f4357000009761e7518650ca760025d8c9d4619433d4d670025d879d46f1865ecf570025d879d4619433d4127
  | 7, 3, 5 => 0x25d879d4619433d430700000a065d879d4618d6697648879d4619433d49180025d879d4619432c0ae79761e7518650cf5244138002749761e751ca6194370000097645879d450cf560025d879d46b98650cbf7000009761e7518650c086002749761e7518650cca70025d879d46f98650c9170025d879d4619433d49770025d8ca1e619433d43d70025d879d46196250cf570028e9761e7518650cf5700000975d4618f51bc276
  | 7, 3, 6 => 0x2929761e7518650cb070025d879d46197a50cf570025d879d46e58650cf570025d879d450cf53285470025d879d46194304c0e70025d879d461943450f57002929761e7518650cd6700000a065d879d4618b060025d879d4619433d44370021e7518650cf52fc137000009761e8298650cf5600000975d461943404276000009761e618f51bc3d60025d879d46192a3d46f70025d879d450cf51bc5470021e75188619433d4137
  | 7, 3, 7 => 0x25d879d45ed6f50cf570025d879d461943358d470025d87a0b6196f50cf570025d879d4619433d49170025d879fe6194347cf57002819761e751c3618f570025d879d461943448f57000009761e7518643c6f60025d879d46196a3d4e97000009761e7518050cf56002709761e7518650cd67000009763a879d4618f560025d879d46e98650cf570025d8861e7518650cf570025d8c21e7518650cf570025d879d46197650cf57
  | 7, 3, 8 => 0x25d87a0a6197b50cf570025d879fe7518650cd670025d9061e7518650cf570025d879d461943358bd70025d879d46194324483700000a065d751863d42760025d87a0b7518650cf570025d8f21e7518650c917000009761e7518650c0e60028a9d25d879d46194370025d879d4619432c0aa7002819d25d879d46194370021e7518650cf51501370025d879d46197e50cf579761e7518650d1f3d4918000009761e7518650cf16
  | 7, 3, 9 => 0x25d879d46298650cf570025d879d4619433d4e3700000a065d879863d43d6002819761e751864a8f57002819761e751433d45470025d879d4619433d4a27000009761e7f1d4618f560025d879d46196750cd67002889761e7518650c9170025d879fe7518650cb070025d879d4619434c0f570025f9761e619433d43d700292975d4619433d42770025d879d46358650cf570025d879d46194341cf570025d94e1e7518650c917
  | 7, 3, 10 => 0x28e9d25d879d46194379761e751865ed433d49180025d879d4619433d4ef700000879d4619432c01360025d879d4619433d46770025d879d4619433d46b70025d879d450cf51504e7002929761e619433d43d70028897648879d450cf57000009761e75186450b060025d879d4619433d4bf7002919761e7518650cf570025d879d4618f53a46f700000879d4618f504c0f600000879d4619433581360025d879d46218650cf57
  | 7, 3, 11 => 0x21e751c3619433d41370025d879d4618f504c0f70025d879d4619433d4ed70025d9221e7518650cd670025d879d4619433581370025d879d4619433d44c7002949761e7518650cf570025d879e37518650cf570025d879d46a58650cf57000009761e751864c8f560025d7518650cf509c2470025d879d46194b50cf570025d879d4619432c0a77a225d94e1e7518650cf580028e976538798650cf5700000976487517650cf56
  | 7, 3, 12 => 0x25d879d4619433d41770025d879dd751863d46f70025d879d463d863d46f70025d8f21e751863d4b070025d879f17518650cf570025d9221e7518650cb070025d879d4619433d4547000009761e7518650d396002749761e7518650d1470025d879d4619432c01370028e9761e751433d45470025d87a027518650cf570025d879d46196f3d46f7000009761e7519f6194360025d7f9d4619433d42770025d879d46858650cf57
  | 7, 3, 13 => 0x25d879d46192a450f570025d879d450d143d45479761e751865ad433d45d80025d879d46196b50c91700000a221e7517b50cf569761e7518650cf52443d80025d879d4619434a8ab70025d879fe619433d43d7000007518650cf509c136002749761e751865d94370025d879d46b9863d46f7
  | 8, 0, 0 => 0xa225d879d4619433d5e5d94e1e7518650cf579763c879d4619433d5c009761e7518650c9169761e751be619433d5e5d87a107518650cf579761e7c9d4619433d5e5d879d46b98650cf579761e751865bd433d5e5d879d4619433d4e970025d8798650cf50f5a5d879d4619434a8f570025d7518650cf509da5d879d470d8650cf570025d879d4619432c18009761e7518650cd66
  | 8, 0, 1 => 0x9761e7518650cf50f5e5d879d46197b50cf579761e7518650d1f3d5c009761e7518650cf5697648879d4619433d5e5d879d4619433d41370021e7518650cf504da5d879fe7518650cf57a4a5d879d4619433d5c00a065d879d4618f560025d879d4618f51bda5d8ca1e7518650cf579761e7518650d353d5e5d879d47218650cf579d25d879d4619433d5e5d879d46196b50cf57
  | 8, 0, 2 => 0x25d879d4619433d45479761e7518650cf52fde5d87a0b7518650cf579761e7518650cf5245e5d879d46197650cf579761e7518650d143d5e8e9761e7518650cf57a065d879d4619433d5e5d879d4619433d4ca79761e7518650cf51bdc009761e751433d45469761e7518650cf52c1e5d879d4619433d4d679761e7518650cf509dc009d25d879d4619436
  | 9, 0, 0 => 0x9761e7518650cf56
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 74
  | 9 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe3e3c8000000038c00038d0000000e300e00680038383000c180001f1f3fe0c18003fc03e07f0100000fff8003fc00000001fffff
  | 0, 1 => 0xe0e0c01f3e40007070dc72e50001c1c300000000000000070e1000ffffffffffc003ffffff8f1e000e3e3cfffffc0038f8f238d1a
  | 0, 2 => 0xfff0000001fc07ffc03ffe000fffff000007fffffffc00000000ff000ffffffffffc003ffffe00000000ff0007ffc0000003fc1f80fe
  | 0, 3 => 0xe381c1c371cb978e000001c72e51c7e3e3c8e346871c0000038d1a03f1f1f3fe0c180fc00001f8306fffff00f81fc07ffc00001fffff
  | 0, 4 => 0xfff000007fffffffc0000000000000ff0007ffc0000000001fff0000000ff07e03f800000001f80fefc0e0e0c01f3e7f000000007cf9
  | 0, 5 => 0x3f1f1f3fe0c180fc007ce00006fffff00f81fc07ffc03ffe000fffff0000f800007fffffffffffffffffffff800003fff8f8f3fffff
  | 0, 6 => 0xff00003fbf038383007cf9fc000e0c0003e78e07070dc72e5e38001c300039471c038f238d1a1c7e3e3c8e346871c038f20001a
  | 0, 7 => 0xfffff0007ffc03fffffffe07ffffff00fff8003ffffc03fc0000fefff00000000000003ffffe0000000000fff80000000003fc1f80fe
  | 0, 8 => 0x1c7e300c8e346871f8f8f238d1a1c7e300c8034000fc7c7cff830603f1f003800c03ffc03ffffffff00000ffffffc03fffffffffffff
  | 0, 9 => 0xff0007ffc00003fc00007f00fc0e0e0c01f3e7f038003007c01e381c1c301cb978e07070dc72e5e381c00301c80471f8f8f200d1a
  | 0, 10 => 0xffffffffffffffffc03fc1f80feffffffff81ffffffffc03e07f01fffff00001fc03ffc0000000000000fffff800000003fc03e00000
  | 0, 11 => 0x7e3e3c8e346801c7c7cff8306007030308e04080000c00038100ffffffff81fffc003fffc007ffefffff00ffffffc003fc03ff80fe
  | 0, 12 => 0x1f07e00180e07070dc72e50381c1c370081071f8c0f238d0203f1f0338e0c0871c0f8f23811a1c7030308e34680fc0c0c3f8306
  | 0, 13 => 0x3f1f1f3fe0c180fc00000000000001f1f3fe0c000007c7cff80060001f1f38000000e07c70df83040001f0007e0c000e0707cdf8206
  | 0, 14 => 0x1ff1fffffe0c7bffc7c7cfffffffc01f1f381f3e7ffc7c7cffff07fff1f1f3fe0ffc0ffffffffffff03fe0e0c01f3e40ffffffff8f1e
  | 0, 15 => 0x1c0e0e0c0030600038383000000fffff1fffffc1ff03807f1ffc071ffffffffe3c787fffc7fff8f06fff1fffffe0ffff007f831f83f9
  | 1, 0 => 0xe3e300e34687038f83038d18000e30000e3400703838f038c1a00000e300e00680000000038000fc0e0e0c01f3e47038383007cf9
  | 1, 1 => 0x1c7e30000e340071c038c03801a1c7e0e0c00306071c0000000000000e3e3c8e34000038f8f23801a1c0e3e3c8030600038f8f200000
  | 1, 2 => 0x1c7ffffffffffc71c7070dc72e51c7ffffffe3c7871fff8fe3ff1b1c7e3fff8e37fc71f8f8f3fffff1c7e3e3c8e346871f8f8f200000
  | 1, 3 => 0xfffe3fff8e37ff8e38c70c38de51ffe3fff8e347bfff8f8f3fffffe38e3e3cf1cb947ff8f8f3f8f1efffe3e3c8ffc6ffff8f8f238dff
  | 1, 4 => 0x1ffffffffe3c787ff8383000c1803fffffffe0c18003ffffe000001f8fcfcf703873fffff8fe3ff1be381ce330fc86c7ffff8fe38f1a
  | 1, 5 => 0xe000000000000380000000000000000000001c00000000000000e000000000000000000000000700000000000000383fffffffffffff
  | 1, 6 => 0xfc00000001f3e78000000007ce1e000000001c3e78e000001c72e5e00e0e0c01f3e78007070dc72e5e000000001f3e780000000070e1
  | 1, 7 => 0x1c07003900000000000000000001c000000000000001c0000e07030308fc78f8e07000c072e1e38001c301c397ffc00001fffff
  | 1, 8 => 0xe00001c071c39780000000070e1000001c070039380000700070e1000001c000000380000001c70e11c7e31ccf037900007070dc72e5
  | 1, 9 => 0x1c00071c80380070000070e10001c00000000071c738f3c721a0001c1c371cb9400070001c7200000000000000000007000000000
  | 1, 10 => 0x1c1c371cb940007070c00000000000000000000000000000000e001c1c071cb9400070701c72e4e001c00071cb8780000000070e1
  | 1, 11 => 0xe001c1c300000380000000070e10001c1c301c0000007070c000e01c71c1c30e34680e07070dc0204e381c1c301c8078e07070c000e5
  | 1, 12 => 0xe001c1c371cb840007070dc72000001c1c30000038007070dc70e50001c1c37003900007070c000000001c1c37000038007070c070e1
  | 1, 13 => 0xe381c00071c8038e000701c70e5e38001c07003938e000000070e1e38000000000038e38f8f238d1ae38000000000000007070dc72e4
  | 1, 14 => 0xe381f1f3ffcf9f8e07070dfffffe381c1c371cb978e07070dc7200e381c1c37003938e07070c070e1e381c1c30000038e070001c72e1
  | 1, 15 => 0xfff0000001f3e78e07070dfffe5e381c1c37fcbfffe07070dc7efde3f1c1c37fcf9fffc7070dc7fe5fff1c1c371cbff8e3ffffffffff
  | 2, 0 => 0xfffff1cff1ff97ffc7070dc72e5e3f1f1c3f1cf97ffc73fffc72fffff1c1c371cb978fc707cfc72e7fff1c1c37fffffffc7070dc72e5
  | 2, 1 => 0xe3f1f1f3ffcf9f8fc7070dc72e5e3f1f1f3fe0c1b8e07c7cfc72e503f1f1f3fe0c180007c7ce00000e381f1c37fcf978e0707cdff2e7
  | 2, 2 => 0xfc7f80e003f8000e0e0c01f3e400003800000f800000000000000000038000000000000000000003ffc7c7cffffff
  | 2, 3 => 0xe000001f0000000000000000000e000000000380003800070f9e000000001c38780000000070e100000e000003e380000000070e1
  | 2, 4 => 0xe00e0e0001f3e40038380007cf8e00e000001f38780000000070e1e000000001c3840038000007c0003fe01f381f0180038383007cf9
  | 2, 5 => 0xe0e0c00000380383830070e1e000000001c3840ff83831f8306000e0e0c01f3e40038383000000000000000000000000000000000
  | 2, 6 => 0xfc0e0e0c003063f007c7cff8306fc0000000000000038383007cf8e00e0e0c01f3840038383007c00e00e0e0c01c3e400383830000f8
  | 2, 7 => 0xfc0e000001f387f038000007c00fc000e0001c3e7f0000000070e1fc000e000003e3f000000007cf9fc00000001c387f000000000000
  | 2, 8 => 0xfffe0e0c01f3e7fff8383007ff9fffe0e0c01f3fff03fffffffffffc0e0e0c01f3e7f038383007c00fc0e0e0c0003e3f038383000000
  | 2, 9 => 0x1c7e3e3c8e37ebfffff83e07ff9fffe0e0c01f3e7f1f8f83207df9fffe0fff81f3fffff8383007cf9fc7e0e3c81f3effff83831fffff
  | 2, 10 => 0xe381c1c371cb9400003f01c00fcfc7e3e3c8ff7eff1f8383007cf9fc7e3e3c8e346bf038f8f207cf91c7e3e3c8e346871f8f8f23fd1a
  | 2, 11 => 0xfc0e0e0c01f3e78e3f070dc7ee5e381c1c371cb94003f0001c7e00fc0e0fcc71f3f7f038383007cf9e381cfc371cbf78e07070dc72e5
  | 2, 12 => 0xfc0fcfcf01f3e7f038383007cf9fc01c1c30000038e3f3f3dc72e5e381c1c371cb94003f3f3c000000001c1c3000003f03f3831c7ef9
  | 2, 13 => 0x7e00000000000000000000000000000000000000000000ff8fcfcf71fbf7fe38383007cf9ff81c1c371cb97fe00000000000
  | 2, 14 => 0xfff00ff001fc0400003fc0000000000000000000000003801f80f8000001c07e0393ffc0003ff8001000000007ffc0000000001f80fe
  | 2, 15 => 0x3800000f8000001c0700390003fc03e07f010000000000000000003fc1f800000000ff00003e000003fc1c00e4
  | 3, 0 => 0xffffe03fc00003fc1f80fe00000ff07e000000003fc0000f800000ff000000000003801f80f8000001c07e039000000001f8000
  | 3, 1 => 0x3f1fff3fe0ff80fc7c7cff8306fff00ffffe03ffffc03ffe000ff00000ffffe03fbffc03fc1ffffffff000007ffffc003ffffffffff
  | 3, 2 => 0xe000000001c38400003fc1f80fee00000007fc3847ffffffff8ffe1c7e3ffcfe37f871f8f8f238d1a1c7e3ffc8e346871f8f8f3f8d1a
  | 3, 3 => 0xe381c1c37fcb978e000000070e1e381c1c371cb940007070df8000e381c1c371cb940007070c000000001c0007fc80380003fc1ff0ff
  | 3, 4 => 0xff07e03f80007070c00000e381cff371cb978e07070dc72e50001cff30000000007070c000000001cff07fcbf800003fc1f80fe
  | 3, 5 => 0xe00007ff0038e073fcdff2ffe381c1c37fcb978e003fc1f80fee3800e0001c3e78e07070dc72e5e380000000000000073fcdf80fe
  | 3, 6 => 0xfc0e0ffc01f3e7f038383007cf9000e0ffc00000000383fc1ffcfe00000ff07e03fbf0383831ffcf9fc0e0e0c01f3e7f038383007cf9
  | 3, 7 => 0xff81c1c371cb97f0383ff1ffcfffc000ff07e03fbf038383007cf9fc0001c071c397f000000000000000e0ffc7e03f800003fc1f80fe
  | 3, 8 => 0xff0007e0000003fc00007c00000ff00071c803ffffc000000ff000ff0000000000000000000000ff8fcfff7ffbfffe38383007cf9
  | 3, 9 => 0x1c0007fc80000000001f8000000000000000000000000000000000e000001f00000070001c720000000fff8003fc0000000000000
  | 3, 10 => 0xfff000007ffffc003ffffffffff000ff00ffffc04003fc001fff00000ff0007e0000003fc00007c00000ff00000000000380001ffc00
  | 3, 11 => 0x1c7e3e3c8e346871fff8f238d1a03fff1f3fffc180fc7c7cff8306fffff00ffffc07ffffc03e07f01000ff00ffffc03ffffc001fffff
  | 3, 12 => 0xff1c30000000007070c00000000ff1c07fff90003fc001fff00e00ff0007fff8780000000070e1000ff0007ffc0071fff8f3fff1a
  | 3, 13 => 0xe38e000001f3878e07070dc72e5e3800000000000003fc70dfff00000ff0007ffc000007070c00000e38ff1c371cb978e07070dc72e5
  | 3, 14 => 0xfc0ffe0c01f3e7f038383007cf9000ffe0c000000003ff801ffff8000ff0007ffc038e3fc70dfffe5e38ff0007ffc038e07070dff2e5
  | 3, 15 => 0xff81c1c371cb97f03ff831ffff9fc0ff0007ffc03f038383007cf9fc01c00071cb87f000000000000000ffe0c7ffc00003fc001fff00
  | 4, 0 => 0x3fffc1fff00000ff0007ffc00003fffc1f80fe00000ff07e03f8003fffc000000ff8fffcf7ffff7fe38383007cf9
  | 4, 1 => 0xfc0ffffc7ffffff038383007cf9e38ffff37fffff8e07070dc72e5000ffff07ffff8003fc001fff0000000ff07e03f800000001f8000
  | 4, 2 => 0xff000000000383830000000001f1f38000000007070c00000000000000000000038f8f200000000000007ffffc0000000000000
  | 4, 3 => 0xffffffffffc003ffffe00000000ffe0c000000003fc70c00000000ff00000000000383ff0000000001cff30000000007070c00000
  | 4, 4 => 0x1c7fffff8e346871f8f8f238d1a03fffffffe0c180fc7c7cff8306ffffffff81fc07ffffc03e07f01ffffffff8003ffffc03ffe000ff
  | 4, 5 => 0xe3800000000000003fffffc7200000fffff800000003fffffc00e4000fffff800003803ffffe070e1e000000001c3847ffffffff8f1e
  | 4, 6 => 0xfffff81f000003ffffe00000000fffff8003e0003ffffe00000000fffff8000038e3fffffc72e5e38fffff8000038e07070dc72e5
  | 4, 7 => 0xff8ffffff1fbf7fe38383007cf9ff81c1c371cb97f03ffffe07cf9fc0fffff800003f038383007cf9fc01c1c301c387f000000000000
  | 4, 8 => 0xffffffe0000003ffffe0000000000ff07e03f800383830000f80001c1c37003900000000000000000ffffffe0000003ffffe00000
  | 4, 9 => 0xe0e0c01f0000007070dc720000000000000003f03fffffffcfffc0e0e0c01f3e78e3fffffff2ffe381c1c371cb94003ffffff80fe
  | 4, 10 => 0xfc0fffffffffe7f038383007cf9e38fffffffff978e07070dc72e5000ffffffffc00003ffffff8000000fffff800000003fc001fff00
  | 4, 11 => 0xfff00fff8003ffffc00001ffffffff00000000000003fffffffffe000fffff800000003fc001fff0000000ff07e03f80000000000000
  | 4, 12 => 0xfffe3e3cfffffffff8f8f238d1afffe3e3c800003fff8c00038d00fff00e300e006bfff8383000c18fff1f1f3fe0c1bffffc03e07f01
  | 4, 13 => 0xfff1c00071cb87ffc70001c7200fff001c071c397ffc00701c00e4fff0000001f3e7ffc00000070e1fff00000000003fffffffff8f1e
  | 4, 14 => 0xfff00000000003ffc7c7cfff3e7fff1c1c37fffffffc7070dc72e5fff1c1c371c803ffc7070dc00e4fff1c1c301c387ffc7070c00000
  | 4, 15 => 0xfffe0e0c0003e3fff8383000000fffe000001f387fff8000007c00fff00e0001c3e7ffc00000070e1fff00000000003ffc03800000f8
  | 5, 0 => 0xfff00ff00003e3ffc03fc000000fff000007e0003ffc0000000000fff00000000003ffff3f3dc7efdfffe0e0c01f3e7fff8383007c00
  | 5, 1 => 0xfffff1c37fff97ffffc001fff00fffff00001f003ffffc00000000fffe0ffc7ff3ffffc73fcdff2fffff1c1c37fcb97ffc03fc1f80fe
  | 5, 2 => 0x3fffffffffff00fffffffffe03fbfffffffe07cf9fffffffff1cb97fffffffe00000fffffff07ffffbfffff831ffff9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x414100400000010504018408000414100610200010100008408000090902400000009001402001000002450001040000000049428
  | 0, 1 => 0x6464512d1a4000b0b14c30610002c2c52081040009091443061000494903650a00012524098408000414101650a00010504018408
  | 0, 2 => 0x49200000012c0092400914000d7249000001252f892400000000960006d6d536d1a4001b5b54920410006d49036d0a000125b40d9468
  | 0, 3 => 0x6182c2c571cb9586000001452a40c3414100e346830c0000028d1a01b090906c0c1806c00001203064922400501ac05248000004df28
  | 0, 4 => 0x6db000005b7ef9b6c0000124b964926d4907ffca1248000016df28249496d07e53f892400001694be6c06464513f3e5b00000004dcb8
  | 0, 5 => 0x2d091b2a400180b40048a000069242400f8080064900093e000419240000f800005b6db5b55fffff6db6d6d56daf5db6d050417dfbe
  | 0, 6 => 0x24900b6000035ad01939344b4f9b4000a4d0003468a0b0f1cc30e5a280034700031471c020a228d1a14541c38861068514020a200012
  | 0, 7 => 0xb6d6ddbab6d2fadb492dbe020d7b6d00b6f80035edb402daa000d6b6d0092a80025a491b7ffe9204192400b6f80010492527fc0d94fe
  | 0, 8 => 0x1c7820088a346861b0d06218d08186820088024000d86c24a9030003612002800c03ffc02dbf6dfffdb600b6fdb7da6db5b7ffedb4ff
  | 0, 9 => 0x492ff49037fca124ad800006b00d80e464d13f1a76029003406801e3834347018b170c0f0b1cc7261c303400701880471e0a0a200912
  | 0, 10 => 0xdb6ff6dfb7fda76db6db6addf68db6b624f81ad076dad803e06b01db6b600a81ac036da4802a04b00924ff6dfa48106492d803e02001
  | 0, 11 => 0x7434308e142801c2c2c2b0102007030308c04080080c04030100fffb6b6f81af5db6edad8006bd6fffb600fdbfefedb6d803f6b4bf
  | 0, 12 => 0x9091b06c00180e0f0f1dc32650381818260081061e0c0e230902037130328c0c0851c0e0e2301120c7030308e346807c0c0c330306
  | 0, 13 => 0x3f1b1b2ec0c180fc4848b203060361b1b2ec0c000b46c6cbb00060241b1b2a400000e86c649b03040121b0906c0c000e4646c9b0206
  | 0, 14 => 0x17f1b9baec0c59bfc6c6cbfdfbe6e41b1b2b772e12fc6c6cbb4b0627f1b1b2ec0e580fdfdfdffb76f03f76767daddbc0fd6d6cbb870e
  | 0, 15 => 0x1c0c0c080230604030302000000dbfbf1bfedac1f626b46f5b68071ff9b9baec2c586fe6c6ebb0b06b7f1bbffec0f5ed486eb75b03d1
  | 1, 0 => 0xc3c3c300e346870b0f06038d18082c34100e3420707070e038c1a04141c300e106800105040384087c0c0c081372e0703939344bc79
  | 1, 1 => 0x1c7c3c388e346871f0f0e238d1a1c7c2c288a346871e0a0a220912186c3c388e34205170f0e23841a1c4c3c388630604130f0e210000
  | 1, 2 => 0x1c7efefdbef5ec71ebabb6e39731c7cbcb8ae346871f9f0f63ad1b1c7c3e7d8e356c71f0f0e279d3a1c7c3c388e346871f0f0e230912
  | 1, 3 => 0xbefc3f7f8e377eaab0dd5c38dcd1efc3d3a8e3479f7f0f0e37dfbe71cc3c38d54a9077f0f0e338f1e5d7c3c388f3c68f3f0f0e238d9e
  | 1, 4 => 0x1ffdbdbaee3c787ff4b4ab28f1e13fdbdbaec0c184936f6ea900001f8d8d8a6238737dfdf0fe3ef1bc7175c370f986c7df4f0ea38f1a
  | 1, 5 => 0xe00242450183078000000004080c002424511c18680090914430e180024245008105000900004702020000240104381fff6f6ebfdfbe
  | 1, 6 => 0xec02424513f3e7a00909144fce9e402424513d3e786090915472e5e006464513d3a7800b0b14c70e1e002424513d3a780090914470e1
  | 1, 7 => 0x208083c07043908200040100084000083c020010000020201c1020e07272759dc78f8c0d091c472e1e282434711c397b6c909156ffff
  | 1, 8 => 0xe082c3c571c39782090d15470e5a082c3c570c397800b0f14c70e18002c3c5208107800b0b15c70e138e8a3c8f06790820b0f15c30e5
  | 1, 9 => 0xc103c2c571c987800f0b14c70e18003c2c5208105554f22a3c72324103c2c571c985040f0201c722041010000410800000f020082000
  | 1, 10 => 0x8203c3c730c186080f0f1c82041820343470081060804040800000e183c3c571cb95860f0f01c72e4e103c2c571cb87840d0915472e1
  | 1, 11 => 0xe203c3c7218307880d0d1c470e1c203c3c731c186880f0f1cc30e18e33c3c72ab56e0e0f0f1d82245c303c3c72189068a0f0f1c820c5
  | 1, 12 => 0xe303c3c771cb870c0f0f1dc7261c303c3c76189078a0f0f1dc70e5a283c3c770c3968a0f0f1d820c58203c3c770c187880f0f1cc70e1
  | 1, 13 => 0xe383c18271ca938e0f0f1dc72e5e38183c2714b938e0d0d1d472e5e3834347418b178e1454491c68ce3810102410a138e0f0f1dc72e5
  | 1, 14 => 0xe383d3d775cb978e0f0f1dcf6ede383c3c771cb978e0f0f1dc72e5e383c3c771cb978e0f0f1dc72e5e383c3c7618b178e0f0f1dc72e5
  | 1, 15 => 0xefb343475bffffae8f0f1deffede793c3c77bdbffbe0f0f1dcfefde3b3c3c779cf9fae8f0f1dc7be5e793c3c771cbdf8e1f5f5ddf6ed
  | 2, 0 => 0xfbebe3cff1ef97efaf8f3fc7be5e3e3e3c7f1cf97df4f2fbfc72f7f7d3cbeff1cbdf8f4f0f9fc72e7efb3c3c77bffffbecf0f1de7bf7
  | 2, 1 => 0xe3f3f3f7fdcf9f8fcf8f9fe73e7e3f1b1b2ed0e1b8f0fcfdfd72e583f3f3f7ec8d1e090fcfde92041e3a3f3d77dcf978e4f4fddf72e7
  | 2, 2 => 0x8006464512d1a49d94b90a497f824064e4512d3e490103900494f8240008000002400010390000040000404001250a3bfcfcfdffffff
  | 2, 3 => 0x480e440013f0a12020000004800000e4400008003901939144f4f9e4064e4513d3e790092914470f1a4064e4512d3e7801919144f4e9
  | 2, 4 => 0xec0e4e4513f3e5b03939004fcf8e80e464513f3a7a03919144fce9e80a424511e387203919144fc694ade452293f0b9203919144fc69
  | 2, 5 => 0x900e4e4d12d1a7c0393934470e1f00a4a4d11c38646f9393522347900e4e4d12d1a64039393402041900a4a4d0081064020202000000
  | 2, 6 => 0xfc0c0c08033263f022626094890fc080808012243f03939344fcf9f80e4e4d13f3a7603939344fc69f40e4e4d13d3e6d03939344b4f9
  | 2, 7 => 0xfc0e4e4d13f3e7f03930204fcb8fc0e4e4d13f3e7f03939344fcf9fc0c0e481373e3f02929344fcf9fc0a4a4d11e3c7f0292934068d1
  | 2, 8 => 0xfdbe4e4d5bfffff4b939344fff9fc9e4e4d13f3fff03b7b74dfcf9fc0e4e4d13f3e7f03939344fcf9fc0e4e4d13f3e7f0393934068d1
  | 2, 9 => 0x3c7c3e789e77ebfdbdb93e4fff9ff6f6e4f93ffe7f1b9b9364fdf9fede4f6f93f3fffb793dbe4fcfffc5e4e6d93f3eff6f939356ffff
  | 2, 10 => 0xe387c7c773dbb492123f01c94fcfc7e7e7d9ff7eff1f9b9b66fdfbfc7c3c388f366bf139f9f65fcf99c7e7e7d8eb56d71f9f0e27fd3a
  | 2, 11 => 0xfd0f4e4d53fbe7ae3f1f1dcfeedeb8bc3c771eb95243f1201cfe28fc8ecfcd73f3f7f2393d354fcfde787cfc773dbf79e0f2f1dc72f5
  | 2, 12 => 0xfe0fcfcf33f3e7f83d3d3c4fcf9fe0bcbcf21a347ce3f3f3dc72e5f38bcbcf71cb96483f3f3c82041920bcbcf208107f43f3b35cfef9
  | 2, 13 => 0x494907e50a00000000120000000494903650a00012524090000ff8fcfcf73fbf7fe3d3d3d4fefdff8bcbcf71ebd7fe24242904a94
  | 2, 14 => 0x49249ff0252d0000127fc0900400000092000000090127b41f94f8208497d07e53b24912527ff9429492494907f7ca092525241f94be
  | 2, 15 => 0x24949db07e52f892503d81694fe24908be07843d892492495220972490092048025800127fc1f946824049ff03653e082127fc1d10e4
  | 3, 0 => 0x24949ff57e53fc92527fc1f94fe24949ff07e53f892527fc1f94fe24949ff06c035892527fc1f94fe24949ff07e53f8925276c1f94be
  | 3, 1 => 0x27f5bff2fe5ff89fc6e6cbb0396b6d49ffffe53fedb402dbf200d7b6d49ffffe53fdb6d27fc1fdffe6db009205b7ef8925b7fd5fb4ff
  | 3, 2 => 0xe4924b6559c3de925b7fd5fb4ffe006d6d57fd3a4fff6ffebf9ffe3cfcbff8fe77f8f3f0f4e338d9e1c7cbff8ae356871f2f2e3f9d3a
  | 3, 3 => 0xe387d7d77fdbb78e1d1d1d6f6ede383c3c779cb96081f5f5dfb469e387d7d775cb96081f5f5c920414107d4907fd8a3925b7fd5ff4ff
  | 3, 4 => 0xa6959ff27e53fa9a4f2f9da20d7e387dff775cb978e0f2f9dc72e58207dff7248106080f2f9c820416597dff07fdbf996567fc1fd6fe
  | 3, 5 => 0x480ed4907ff0a39e5f7fddff6ffe797dff77fdbff9e567fc9fd6fee7974f675bdbff9e4f2f9de72f7e7910922490a5a9a5f7fddfb4ff
  | 3, 6 => 0xfc0edffd37f3e7f0393db44fcf9900edffd248105b27b7fc1ffcfe6c9c9ff07f73fbf03b7b75ffcf9fc0e4e4d5bf3e7f03b7b74dfcf9
  | 3, 7 => 0xff9bcbef79ebdff27b7ff5ffcfffc9c9ff87f73fbf2793db56fcfffc9acbed79e3dff26024a124896b49edffd7ed3fed2727fe1f94fe
  | 3, 8 => 0xff4907ed0a1203fd240dfc28410ff49075c880927fd24092096000ff4902480000024800000000ff9fdfff7ffbfffe7d3dbd6feff
  | 3, 9 => 0x492ff4907ffca124b6d241fdf28492db4907f7ca124b6d241b4b00492f64005bfca124af8201e7b2049292245492d0524a4800124b00
  | 3, 10 => 0x6db920005b7ef924bfdb55fff69492ff4957ffca524bfd241fff28492ff4907ffca124bfd241fff28492ff4906dac0124bfd241fff28
  | 3, 11 => 0x5d7d3c38cf3c6871fff2e2bad1a4bfff5b2fffcb92fe6c6cbb4b06db6ff49ffffca76dad803f26b01db6ff49ffffca5b6ffd241fffbe
  | 3, 12 => 0x820ff7d7248106082f8f1c8204169aff7d07fffb1a6bfd641ffface92ff6d57fffa7a4ad891567be1c92ff6d57ffda575fff2e3fff3a
  | 3, 13 => 0xebaf67475bffb7aeaf8f1de7be5eba92102492e132cbfdf5dfff69cb2ff5927ffca32caf8f1da6b41e38ff7d775cb978e2f8f1dc72e5
  | 3, 14 => 0xfc0ffedd37f3e7f03db9344fcf9900ffedd248105b4bffb41ffff86d2ffc907ffee3aebfdf5dfffedebaff5927ffeb3aebfdf5dfffed
  | 3, 15 => 0xffabebcf79efd7f4bffb75ffff9fd2ffc987ffee3f4bdb9356fff9fd2beacd79efc7f4a4a02124b90d92ffedd7ffda764bff261fff28
  | 4, 0 => 0x6db92920492e5924bfffc1fff68492ffdb07ffca0927fffc1fb4fe249dbff07e53f8003fffc092040ffafffdf7ffff7febdbd3d6fffd
  | 4, 1 => 0xfdbffffd7ffffff6fdbdb56ffffefbffff77fffffbeefaf9de7bf76dbffff07ffff9b6fff6c1fffbe6dbdbff07f7ff9b6f6f6c1fdfbe
  | 4, 2 => 0x924dbffaa40102493dbdbe02041924bfbffa48106492fafbe82041924b6b6f8081064934f4ea100009249292a9250a24924a4aa00000
  | 4, 3 => 0x924fffffb6d1a6493ffffe92041924fffffa48106493ffffe92041924ffdbaa48002493ffffe92041924fffffa48106493ffffe92041
  | 4, 4 => 0x9e7fffffaeb56e79f4f4ea38d1a93ffffffec8d1e4fe6e6ebb0306db6fffffa5ad076dada4be06b01b6dfffffa4835edb64adbe000d7
  | 4, 5 => 0xf3c9292ac10a134d3fffffd7261d34fffffe58906cb3fffffd30e5b2cfffffe48317c93ffffed70e1f24b6b6f91c3867fffffffbaf5f
  | 4, 6 => 0xda4fffffb7f1a7693ffffe96841b64fffffb6d3e6d93ffffe920d1924fffffb6d1a7cf3fffffd72e5f3cfffffe58b17cf2fafbfc72e5
  | 4, 7 => 0xffcffffff7fbf7ff3dbdbf4fefdffcbebeff1ebd7f93ffffedfcf9fe4fffffa5a347f93dbdbe4fcf9fe4bebefb1e3c7f924a4aa04890
  | 4, 8 => 0xb6dffffffed3fedb7fffffb20d7b6ddbffafe53fadb7dbdbf6b4ffb6dbebeff8c3dedb64a4ab20096924ffffffed1a6493fffffb2041
  | 4, 9 => 0xdb6f6f6fdbfda76dafafbfe7b61db69292ac92c03fb7fffffffcfffedf6f6fdbf3ffdf7fffffff6fff7dbebeff9cbdedb7ffffffb4ff
  | 4, 10 => 0xff6fffffffffe7fdbdbdbf6fff9fbefffffffffb7efafafbfe7be5db6ffffffffda76dbffffffff69db6fffffedad076dbff6ebfff28
  | 4, 11 => 0xfff92b6fc92f5fffe4a4ab6dfbefff9292ac92e5bfffffffffffffffffffffedaf5ffffff6ebfffbefffdbffaff7ffbffe4a4ab24b96
  | 4, 12 => 0xfffd3d3adf7efbfff4f4eb3cf9efffd3d3acd2e5bfff4f4eb3cf9efffd3d3acf3e7bfff4b4ab2cf9efff9b9baed2e5bffeda4bf26b97
  | 4, 13 => 0xfffbebeff9efdfffefa6abe7bb6fffbebeff9efdfffe6afabe5bf6fffb6b6fdbffffffedadbf67bf7fffb6b6fc9af5ffff6f6ebbcf9e
  | 4, 14 => 0xfffd2d2adb7efbffefeffff7bf7fffbebeffbffffffefafbfe7bf7fffbebeff9efdfffefafbfe7bf7fffbebeff9efdfffefafbfa6bd7
  | 4, 15 => 0xffff6f6fdbfffffffdbdbf26bd7ffff6f6fdbfffffffdb4ab6ffbeffff6f6fdbfffffffdbdbf6ffffffff6f6fdbfffffff4bdab6dffe
  | 5, 0 => 0xfffdbffaff7ffbfff6ffebb4bd6fffdbdbaff7efbfff6f6ebfdfbefffdbdbaed2e5bffffbfbfeffffffff6f6fdbfffffffdbdbf6ffff
  | 5, 1 => 0xfffffffffffffffffff6ebfffbefffffdbafffefbfffff6ebb6b96ffffffffffffffffffffffffffffffffffffffffffff6ffebfdffe
  | 5, 2 => 0x3fffffffffffffffffffffffffffffffffffffffffffffffffdefdfffffffffb6bd7fffffffafffffbfffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 663 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_0 : ∀ i, 0 ≤ i → i < 24 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_24 : ∀ i, 24 ≤ i → i < 48 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_48 : ∀ i, 48 ≤ i → i < 72 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_72 : ∀ i, 72 ≤ i → i < 96 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_96 : ∀ i, 96 ≤ i → i < 120 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_120 : ∀ i, 120 ≤ i → i < 144 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_144 : ∀ i, 144 ≤ i → i < 168 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_168 : ∀ i, 168 ≤ i → i < 192 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_192 : ∀ i, 192 ≤ i → i < 216 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_216 : ∀ i, 216 ≤ i → i < 240 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_240 : ∀ i, 240 ≤ i → i < 264 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_264 : ∀ i, 264 ≤ i → i < 288 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_288 : ∀ i, 288 ≤ i → i < 312 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_312 : ∀ i, 312 ≤ i → i < 336 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_336 : ∀ i, 336 ≤ i → i < 360 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_360 : ∀ i, 360 ≤ i → i < 384 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_384 : ∀ i, 384 ≤ i → i < 408 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_408 : ∀ i, 408 ≤ i → i < 432 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_432 : ∀ i, 432 ≤ i → i < 456 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_456 : ∀ i, 456 ≤ i → i < 480 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_480 : ∀ i, 480 ≤ i → i < 504 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_504 : ∀ i, 504 ≤ i → i < 528 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_528 : ∀ i, 528 ≤ i → i < 552 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_552 : ∀ i, 552 ≤ i → i < 576 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_576 : ∀ i, 576 ≤ i → i < 600 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_600 : ∀ i, 600 ≤ i → i < 624 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_624 : ∀ i, 624 ≤ i → i < 648 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_648 : ∀ i, 648 ≤ i → i < 663 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 15 648 = true)
private theorem wjoin_0_48 : ∀ i, 0 ≤ i → i < 48 → wireDOK i = true := range_split wcheck_0 wcheck_24
private theorem wjoin_48_96 : ∀ i, 48 ≤ i → i < 96 → wireDOK i = true := range_split wcheck_48 wcheck_72
private theorem wjoin_96_144 : ∀ i, 96 ≤ i → i < 144 → wireDOK i = true := range_split wcheck_96 wcheck_120
private theorem wjoin_144_192 : ∀ i, 144 ≤ i → i < 192 → wireDOK i = true := range_split wcheck_144 wcheck_168
private theorem wjoin_192_240 : ∀ i, 192 ≤ i → i < 240 → wireDOK i = true := range_split wcheck_192 wcheck_216
private theorem wjoin_240_288 : ∀ i, 240 ≤ i → i < 288 → wireDOK i = true := range_split wcheck_240 wcheck_264
private theorem wjoin_288_336 : ∀ i, 288 ≤ i → i < 336 → wireDOK i = true := range_split wcheck_288 wcheck_312
private theorem wjoin_336_384 : ∀ i, 336 ≤ i → i < 384 → wireDOK i = true := range_split wcheck_336 wcheck_360
private theorem wjoin_384_432 : ∀ i, 384 ≤ i → i < 432 → wireDOK i = true := range_split wcheck_384 wcheck_408
private theorem wjoin_432_480 : ∀ i, 432 ≤ i → i < 480 → wireDOK i = true := range_split wcheck_432 wcheck_456
private theorem wjoin_480_528 : ∀ i, 480 ≤ i → i < 528 → wireDOK i = true := range_split wcheck_480 wcheck_504
private theorem wjoin_528_576 : ∀ i, 528 ≤ i → i < 576 → wireDOK i = true := range_split wcheck_528 wcheck_552
private theorem wjoin_576_624 : ∀ i, 576 ≤ i → i < 624 → wireDOK i = true := range_split wcheck_576 wcheck_600
private theorem wjoin_624_663 : ∀ i, 624 ≤ i → i < 663 → wireDOK i = true := range_split wcheck_624 wcheck_648
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_663 : ∀ i, 576 ≤ i → i < 663 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_663
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_663 : ∀ i, 384 ≤ i → i < 663 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_663
private theorem wjoin_0_663 : ∀ i, 0 ≤ i → i < 663 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_663
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 663 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_663 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 663 then wireAt i else 0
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
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 7 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := z4_b0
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
private theorem z5_c5 : span (Z 5) 2 160 = true := by decide +kernel
private theorem z5_b5 : ∀ i, 160 ≤ i → i < 162 → Z 5 i = true := span_ok z5_c5
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 162 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 162 → Z 5 i = true := range_split z5_m1_0 z5_m0_2
private theorem z5 : ∀ i, 0 ≤ i → i < 162 → Z 5 i = true := z5_m2_0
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
private theorem z6_c25 : span (Z 6) 32 800 = true := by decide +kernel
private theorem z6_b25 : ∀ i, 800 ≤ i → i < 832 → Z 6 i = true := span_ok z6_c25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c26 : span (Z 6) 32 832 = true := by decide +kernel
private theorem z6_b26 : ∀ i, 832 ≤ i → i < 864 → Z 6 i = true := span_ok z6_c26
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c27 : span (Z 6) 32 864 = true := by decide +kernel
private theorem z6_b27 : ∀ i, 864 ≤ i → i < 896 → Z 6 i = true := span_ok z6_c27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c28 : span (Z 6) 32 896 = true := by decide +kernel
private theorem z6_b28 : ∀ i, 896 ≤ i → i < 928 → Z 6 i = true := span_ok z6_c28
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c29 : span (Z 6) 32 928 = true := by decide +kernel
private theorem z6_b29 : ∀ i, 928 ≤ i → i < 960 → Z 6 i = true := span_ok z6_c29
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c30 : span (Z 6) 32 960 = true := by decide +kernel
private theorem z6_b30 : ∀ i, 960 ≤ i → i < 992 → Z 6 i = true := span_ok z6_c30
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c31 : span (Z 6) 32 992 = true := by decide +kernel
private theorem z6_b31 : ∀ i, 992 ≤ i → i < 1024 → Z 6 i = true := span_ok z6_c31
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c32 : span (Z 6) 32 1024 = true := by decide +kernel
private theorem z6_b32 : ∀ i, 1024 ≤ i → i < 1056 → Z 6 i = true := span_ok z6_c32
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c33 : span (Z 6) 32 1056 = true := by decide +kernel
private theorem z6_b33 : ∀ i, 1056 ≤ i → i < 1088 → Z 6 i = true := span_ok z6_c33
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c34 : span (Z 6) 32 1088 = true := by decide +kernel
private theorem z6_b34 : ∀ i, 1088 ≤ i → i < 1120 → Z 6 i = true := span_ok z6_c34
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c35 : span (Z 6) 32 1120 = true := by decide +kernel
private theorem z6_b35 : ∀ i, 1120 ≤ i → i < 1152 → Z 6 i = true := span_ok z6_c35
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c36 : span (Z 6) 32 1152 = true := by decide +kernel
private theorem z6_b36 : ∀ i, 1152 ≤ i → i < 1184 → Z 6 i = true := span_ok z6_c36
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c37 : span (Z 6) 32 1184 = true := by decide +kernel
private theorem z6_b37 : ∀ i, 1184 ≤ i → i < 1216 → Z 6 i = true := span_ok z6_c37
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c38 : span (Z 6) 32 1216 = true := by decide +kernel
private theorem z6_b38 : ∀ i, 1216 ≤ i → i < 1248 → Z 6 i = true := span_ok z6_c38
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c39 : span (Z 6) 32 1248 = true := by decide +kernel
private theorem z6_b39 : ∀ i, 1248 ≤ i → i < 1280 → Z 6 i = true := span_ok z6_c39
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c40 : span (Z 6) 32 1280 = true := by decide +kernel
private theorem z6_b40 : ∀ i, 1280 ≤ i → i < 1312 → Z 6 i = true := span_ok z6_c40
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c41 : span (Z 6) 32 1312 = true := by decide +kernel
private theorem z6_b41 : ∀ i, 1312 ≤ i → i < 1344 → Z 6 i = true := span_ok z6_c41
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c42 : span (Z 6) 32 1344 = true := by decide +kernel
private theorem z6_b42 : ∀ i, 1344 ≤ i → i < 1376 → Z 6 i = true := span_ok z6_c42
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c43 : span (Z 6) 32 1376 = true := by decide +kernel
private theorem z6_b43 : ∀ i, 1376 ≤ i → i < 1408 → Z 6 i = true := span_ok z6_c43
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c44 : span (Z 6) 32 1408 = true := by decide +kernel
private theorem z6_b44 : ∀ i, 1408 ≤ i → i < 1440 → Z 6 i = true := span_ok z6_c44
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c45 : span (Z 6) 32 1440 = true := by decide +kernel
private theorem z6_b45 : ∀ i, 1440 ≤ i → i < 1472 → Z 6 i = true := span_ok z6_c45
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c46 : span (Z 6) 32 1472 = true := by decide +kernel
private theorem z6_b46 : ∀ i, 1472 ≤ i → i < 1504 → Z 6 i = true := span_ok z6_c46
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c47 : span (Z 6) 12 1504 = true := by decide +kernel
private theorem z6_b47 : ∀ i, 1504 ≤ i → i < 1516 → Z 6 i = true := span_ok z6_c47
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
private theorem z6_m0_12 : ∀ i, 768 ≤ i → i < 832 → Z 6 i = true := range_split z6_b24 z6_b25
private theorem z6_m0_13 : ∀ i, 832 ≤ i → i < 896 → Z 6 i = true := range_split z6_b26 z6_b27
private theorem z6_m0_14 : ∀ i, 896 ≤ i → i < 960 → Z 6 i = true := range_split z6_b28 z6_b29
private theorem z6_m0_15 : ∀ i, 960 ≤ i → i < 1024 → Z 6 i = true := range_split z6_b30 z6_b31
private theorem z6_m0_16 : ∀ i, 1024 ≤ i → i < 1088 → Z 6 i = true := range_split z6_b32 z6_b33
private theorem z6_m0_17 : ∀ i, 1088 ≤ i → i < 1152 → Z 6 i = true := range_split z6_b34 z6_b35
private theorem z6_m0_18 : ∀ i, 1152 ≤ i → i < 1216 → Z 6 i = true := range_split z6_b36 z6_b37
private theorem z6_m0_19 : ∀ i, 1216 ≤ i → i < 1280 → Z 6 i = true := range_split z6_b38 z6_b39
private theorem z6_m0_20 : ∀ i, 1280 ≤ i → i < 1344 → Z 6 i = true := range_split z6_b40 z6_b41
private theorem z6_m0_21 : ∀ i, 1344 ≤ i → i < 1408 → Z 6 i = true := range_split z6_b42 z6_b43
private theorem z6_m0_22 : ∀ i, 1408 ≤ i → i < 1472 → Z 6 i = true := range_split z6_b44 z6_b45
private theorem z6_m0_23 : ∀ i, 1472 ≤ i → i < 1516 → Z 6 i = true := range_split z6_b46 z6_b47
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 6 i = true := range_split z6_m0_12 z6_m0_13
private theorem z6_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m0_14 z6_m0_15
private theorem z6_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 6 i = true := range_split z6_m0_16 z6_m0_17
private theorem z6_m1_9 : ∀ i, 1152 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m0_18 z6_m0_19
private theorem z6_m1_10 : ∀ i, 1280 ≤ i → i < 1408 → Z 6 i = true := range_split z6_m0_20 z6_m0_21
private theorem z6_m1_11 : ∀ i, 1408 ≤ i → i < 1516 → Z 6 i = true := range_split z6_m0_22 z6_m0_23
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1516 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1516 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1516 → Z 6 i = true := range_split z6_m4_0 z6_m3_2
private theorem z6 : ∀ i, 0 ≤ i → i < 1516 → Z 6 i = true := z6_m5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c0 : span (Z 7) 32 0 = true := by decide +kernel
private theorem z7_b0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok z7_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c1 : span (Z 7) 32 32 = true := by decide +kernel
private theorem z7_b1 : ∀ i, 32 ≤ i → i < 64 → Z 7 i = true := span_ok z7_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c2 : span (Z 7) 32 64 = true := by decide +kernel
private theorem z7_b2 : ∀ i, 64 ≤ i → i < 96 → Z 7 i = true := span_ok z7_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c3 : span (Z 7) 32 96 = true := by decide +kernel
private theorem z7_b3 : ∀ i, 96 ≤ i → i < 128 → Z 7 i = true := span_ok z7_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c4 : span (Z 7) 32 128 = true := by decide +kernel
private theorem z7_b4 : ∀ i, 128 ≤ i → i < 160 → Z 7 i = true := span_ok z7_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c5 : span (Z 7) 32 160 = true := by decide +kernel
private theorem z7_b5 : ∀ i, 160 ≤ i → i < 192 → Z 7 i = true := span_ok z7_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c6 : span (Z 7) 32 192 = true := by decide +kernel
private theorem z7_b6 : ∀ i, 192 ≤ i → i < 224 → Z 7 i = true := span_ok z7_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c7 : span (Z 7) 32 224 = true := by decide +kernel
private theorem z7_b7 : ∀ i, 224 ≤ i → i < 256 → Z 7 i = true := span_ok z7_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c8 : span (Z 7) 32 256 = true := by decide +kernel
private theorem z7_b8 : ∀ i, 256 ≤ i → i < 288 → Z 7 i = true := span_ok z7_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c9 : span (Z 7) 32 288 = true := by decide +kernel
private theorem z7_b9 : ∀ i, 288 ≤ i → i < 320 → Z 7 i = true := span_ok z7_c9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c10 : span (Z 7) 32 320 = true := by decide +kernel
private theorem z7_b10 : ∀ i, 320 ≤ i → i < 352 → Z 7 i = true := span_ok z7_c10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c11 : span (Z 7) 32 352 = true := by decide +kernel
private theorem z7_b11 : ∀ i, 352 ≤ i → i < 384 → Z 7 i = true := span_ok z7_c11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c12 : span (Z 7) 32 384 = true := by decide +kernel
private theorem z7_b12 : ∀ i, 384 ≤ i → i < 416 → Z 7 i = true := span_ok z7_c12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c13 : span (Z 7) 32 416 = true := by decide +kernel
private theorem z7_b13 : ∀ i, 416 ≤ i → i < 448 → Z 7 i = true := span_ok z7_c13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c14 : span (Z 7) 32 448 = true := by decide +kernel
private theorem z7_b14 : ∀ i, 448 ≤ i → i < 480 → Z 7 i = true := span_ok z7_c14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c15 : span (Z 7) 32 480 = true := by decide +kernel
private theorem z7_b15 : ∀ i, 480 ≤ i → i < 512 → Z 7 i = true := span_ok z7_c15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c16 : span (Z 7) 32 512 = true := by decide +kernel
private theorem z7_b16 : ∀ i, 512 ≤ i → i < 544 → Z 7 i = true := span_ok z7_c16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c17 : span (Z 7) 32 544 = true := by decide +kernel
private theorem z7_b17 : ∀ i, 544 ≤ i → i < 576 → Z 7 i = true := span_ok z7_c17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c18 : span (Z 7) 32 576 = true := by decide +kernel
private theorem z7_b18 : ∀ i, 576 ≤ i → i < 608 → Z 7 i = true := span_ok z7_c18
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c19 : span (Z 7) 32 608 = true := by decide +kernel
private theorem z7_b19 : ∀ i, 608 ≤ i → i < 640 → Z 7 i = true := span_ok z7_c19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c20 : span (Z 7) 32 640 = true := by decide +kernel
private theorem z7_b20 : ∀ i, 640 ≤ i → i < 672 → Z 7 i = true := span_ok z7_c20
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c21 : span (Z 7) 32 672 = true := by decide +kernel
private theorem z7_b21 : ∀ i, 672 ≤ i → i < 704 → Z 7 i = true := span_ok z7_c21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c22 : span (Z 7) 32 704 = true := by decide +kernel
private theorem z7_b22 : ∀ i, 704 ≤ i → i < 736 → Z 7 i = true := span_ok z7_c22
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c23 : span (Z 7) 32 736 = true := by decide +kernel
private theorem z7_b23 : ∀ i, 736 ≤ i → i < 768 → Z 7 i = true := span_ok z7_c23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c24 : span (Z 7) 32 768 = true := by decide +kernel
private theorem z7_b24 : ∀ i, 768 ≤ i → i < 800 → Z 7 i = true := span_ok z7_c24
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c25 : span (Z 7) 32 800 = true := by decide +kernel
private theorem z7_b25 : ∀ i, 800 ≤ i → i < 832 → Z 7 i = true := span_ok z7_c25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c26 : span (Z 7) 32 832 = true := by decide +kernel
private theorem z7_b26 : ∀ i, 832 ≤ i → i < 864 → Z 7 i = true := span_ok z7_c26
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c27 : span (Z 7) 32 864 = true := by decide +kernel
private theorem z7_b27 : ∀ i, 864 ≤ i → i < 896 → Z 7 i = true := span_ok z7_c27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c28 : span (Z 7) 32 896 = true := by decide +kernel
private theorem z7_b28 : ∀ i, 896 ≤ i → i < 928 → Z 7 i = true := span_ok z7_c28
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c29 : span (Z 7) 32 928 = true := by decide +kernel
private theorem z7_b29 : ∀ i, 928 ≤ i → i < 960 → Z 7 i = true := span_ok z7_c29
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c30 : span (Z 7) 27 960 = true := by decide +kernel
private theorem z7_b30 : ∀ i, 960 ≤ i → i < 987 → Z 7 i = true := span_ok z7_c30
private theorem z7_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 7 i = true := range_split z7_b0 z7_b1
private theorem z7_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 7 i = true := range_split z7_b2 z7_b3
private theorem z7_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 7 i = true := range_split z7_b4 z7_b5
private theorem z7_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 7 i = true := range_split z7_b6 z7_b7
private theorem z7_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 7 i = true := range_split z7_b8 z7_b9
private theorem z7_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 7 i = true := range_split z7_b10 z7_b11
private theorem z7_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 7 i = true := range_split z7_b12 z7_b13
private theorem z7_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 7 i = true := range_split z7_b14 z7_b15
private theorem z7_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 7 i = true := range_split z7_b16 z7_b17
private theorem z7_m0_9 : ∀ i, 576 ≤ i → i < 640 → Z 7 i = true := range_split z7_b18 z7_b19
private theorem z7_m0_10 : ∀ i, 640 ≤ i → i < 704 → Z 7 i = true := range_split z7_b20 z7_b21
private theorem z7_m0_11 : ∀ i, 704 ≤ i → i < 768 → Z 7 i = true := range_split z7_b22 z7_b23
private theorem z7_m0_12 : ∀ i, 768 ≤ i → i < 832 → Z 7 i = true := range_split z7_b24 z7_b25
private theorem z7_m0_13 : ∀ i, 832 ≤ i → i < 896 → Z 7 i = true := range_split z7_b26 z7_b27
private theorem z7_m0_14 : ∀ i, 896 ≤ i → i < 960 → Z 7 i = true := range_split z7_b28 z7_b29
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m1_7 : ∀ i, 896 ≤ i → i < 987 → Z 7 i = true := range_split z7_m0_14 z7_b30
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 987 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 987 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 987 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 987 → Z 7 i = true := z7_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 15 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 47 → Z 8 i = true := span_ok z8_c1
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 47 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8 : ∀ i, 0 ≤ i → i < 47 → Z 8 i = true := z8_m0_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_c0 : span (Z 9) 1 0 = true := by decide +kernel
private theorem z9_b0 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok z9_c0
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := z9_b0
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z9 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  !coversP pairsG s xsM || (scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  have hcover : coversP pairsG s xsM = true := coversP_ok (T := goal_63) (by decide +kernel) pairsG (by decide +kernel) h
  rw [hcover] at hr
  change (scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)) = true at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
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

theorem low_full : Lower dom_63 roots_63 goal_63 10 := S_full.noCircuit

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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744009159786496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744009159786496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744009159786496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [4, 12]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365730205466276671083518451777536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282365730205466276671083518451777536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365730205466276671083518451777536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365730205466276671083518451777536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_111060__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282365730205466276671083518451777536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (14 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (14 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_111060__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446744009159786496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446744009159786496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_111060__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_111060__k11

theorem PEqualNP.Outside.V_meta_111060__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365730205466276671083518451777536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365730205466276671083518451777536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_111060__k11.Seven.upper, PEqualNP.Outside.V_meta_111060__k11.Seven.lower⟩
