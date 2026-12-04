import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_136262

-- Deep restriction and circuit elimination adapted from f4d56f2a96f706135c3658d78f5c1cf92510a272
-- lean/PEqualNP/Outside/L_meta_10424.lean and its credited L_meta_8437 sources.
open PEqualNP.MetaComplexity

-- The deep triangle restriction is adapted from L_meta_8437 and its credited sources.
namespace Maj.Helpers
open PEqualNP.MetaComplexity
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
end Maj.Helpers
namespace Maj.Helpers
open PEqualNP.MetaComplexity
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
end Maj.Helpers
namespace Maj.Helpers
open PEqualNP.MetaComplexity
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
end Maj.Helpers
namespace Maj.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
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
theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Stat.const false) = Stat.const b :=
  getD_snoc_len _ _ _ _ (by simp)
theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Stat.const b ∈ ins) : ∃ c, (simplify op m ins).2 = Stat.const c := by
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
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Stat.const false) = Stat.const c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
  rw [hnone]; simp
def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false
theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Stat.const false) = Stat.const c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Stat.const false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2 := getD_snoc_eq _ _ _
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
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Stat.const false) ≠ Stat.const c) :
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
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Stat.const false) = Stat.const b := by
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
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Stat.const false)
      = Stat.const b := by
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
      ((elim n gs (initStats n b, [])).1.getD C.output (Stat.const false)).val
        (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) ≠ Stat.const c := by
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
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) with
  | const c => exact absurd hst (hout b c)
  | wire j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this
def par (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)
theorem par_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    par (n + 1) (Fin.snoc y b) = xor (par n y) b := by
  unfold par
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  generalize (∑ i : Fin n, if y i = true then 1 else 0) = S
  have h := Nat.mod_two_eq_zero_or_one S
  cases b <;> rcases h with h | h <;> simp [Nat.add_mod, h]
theorem par_lower : ∀ (n : ℕ) (c : Bool) (s : ℕ),
    HasCircuitSize (n + 1) (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) c) s →
      2 * n ≤ s := by
  intro n
  induction n with
  | zero => intro c s _; omega
  | succ n ih =>
    intro c s h
    have hdep : ∃ x : Fin (n + 1 + 1) → Bool,
        (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c)
          (Function.update x (Fin.last (n + 1)) (!x (Fin.last (n + 1))))
        ≠ (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) x := by
      refine ⟨Fin.snoc (fun _ => false) false, ?_⟩
      simp only [Fin.snoc_last, Fin.update_snoc_last, par_snoc]
      simp
    have hnc : ∀ b : Bool, ∃ y y' : Fin (n + 1) → Bool,
        (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) (Fin.snoc y b)
        ≠ (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) (Fin.snoc y' b) := by
      intro b
      refine ⟨Fin.snoc (fun _ => false) false, Fin.snoc (fun _ => false) true, ?_⟩
      simp only [par_snoc]
      simp
    obtain ⟨b, s', hs, h'⟩ := gate_elim_two (n + 1) _ s hdep hnc h
    have e : (fun y : Fin (n + 1) → Bool =>
          (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) (Fin.snoc y b))
        = fun y : Fin (n + 1) → Bool => xor (par (n + 1) y) (xor b c) := by
      funext y
      show xor (par (n + 1 + 1) (Fin.snoc y b)) c = _
      rw [par_snoc]
      cases par (n + 1) y <;> cases b <;> cases c <;> rfl
    rw [e] at h'
    have := ih _ _ h'
    omega
theorem parity_lower : ∀ (n s : ℕ),
    HasCircuitSize n (fun x : Fin n → Bool =>
      decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)) s →
    2 * (n - 1) ≤ s := by
  intro n s h
  cases n with
  | zero => omega
  | succ n =>
    have e : (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false)
        = fun x : Fin (n + 1) → Bool =>
          decide ((Finset.univ.filter fun i : Fin (n + 1) => x i = true).card % 2 = 1) := by
      funext x
      simp [par]
    have h' : HasCircuitSize (n + 1)
        (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) s := by
      rw [e]; exact h
    have := par_lower n false s h'
    omega
end Maj.Helpers
namespace Maj.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
def CleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])
def CleanL (m : ℕ) (gs : List Gate) : Prop :=
  ∀ (p : ℕ) (g : Gate), gs[p]? = some g → CleanGate (m + p) g
theorem CleanGate.nok {m : ℕ} {g : Gate} (h : CleanGate m g) : NOk g := by
  rcases h with ⟨h1, j, _, h2⟩ | ⟨h1 | h1, j, k, _, _, h2⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inr rfl)
    · rw [h2]; simp
    · intro _; rw [h2]; simp
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inl rfl
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inl rfl)
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
theorem CleanGate.lt {m : ℕ} {g : Gate} (h : CleanGate m g) : ∀ a ∈ g.inputs, a < m := by
  intro a ha
  rcases h with ⟨_, j, hj, h2⟩ | ⟨_, j, k, hj, hk, h2⟩
  · rw [h2] at ha
    simp at ha
    subst ha; exact hj
  · rw [h2] at ha
    simp at ha
    rcases ha with rfl | rfl
    · exact hj
    · exact hk
theorem clean_nok (m : ℕ) (gs : List Gate) (h : CleanL m gs) : ∀ g ∈ gs, NOk g := by
  intro g hg
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hg
  exact (h p g hp).nok
theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat) (hv : ∀ s ∈ ins, s.Valid m) :
    ∀ g ∈ (simplify op m ins).1, CleanGate m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    refine Or.inr ⟨Or.inl rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    refine Or.inr ⟨Or.inr rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    refine Or.inl ⟨rfl, _, ?_, rfl⟩
    exact hv _ List.mem_cons_self
  · simp at hg
  · simp at hg
theorem toList_getElem? {α : Type} (o : Option α) (k : ℕ) (a : α)
    (h : o.toList[k]? = some a) : k = 0 ∧ a ∈ o := by
  cases o with
  | none => simp at h
  | some b =>
    cases k with
    | zero => simp at h; simp [h]
    | succ k => simp at h
theorem clean_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro w acc _ _ h; exact h
  | cons g gs ih =>
    intro w acc hok hinv hcl
    have hinv' : Inv n y (wiresFrom [g] w) (elimStep n acc g) :=
      inv_elim n y hy [g] w acc (fun g' hg' => hok g' (by simp at hg'; simp [hg'])) hinv
    refine ih _ (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')) hinv' ?_
    intro p g' hp
    have hp' : (acc.2 ++ (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)[p]? = some g' := hp
    by_cases hlt : p < acc.2.length
    · rw [List.getElem?_append_left hlt] at hp'
      exact hcl p g' hp'
    · rw [List.getElem?_append_right (by omega)] at hp'
      obtain ⟨h0, hmem⟩ := toList_getElem? _ _ _ hp'
      have hpl : p = acc.2.length := by omega
      rw [hpl]
      exact simplify_clean _ _ _ (fun s hs => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        exact (hinv.2 a).1) g' hmem
def HasClean (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ (gs : List Gate) (o : ℕ), CleanL n gs ∧ gs.length ≤ s ∧
    ∀ x : Fin n → Bool, (wiresFrom gs (List.ofFn x)).getD o false = f x
def idStats (n : ℕ) : List Stat := List.ofFn (fun i : Fin n => Stat.wire i)
theorem inv_id (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (idStats n, []) := by
  refine ⟨by simp [idStats], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [idStats, hlt, Stat.Valid, Stat.val, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [idStats]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩
theorem clean_of (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) : HasClean n f s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  have hok : ∀ g ∈ C.gates, Ok g := ok
  set acc := elim n C.gates (idStats n, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ hok (inv_id n y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y)) = f y := by
    intro y
    rw [((hinv y).2 C.output).2, ← hev y]; rfl
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    refine ⟨acc.2, j, ?_, ?_, ?_⟩
    · exact clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) C.gates _ _ hok
        (inv_id n _) (by intro p g hp; simp at hp)
    · have := elim_len n C.gates (idStats n, [])
      rw [← hacc] at this
      simp only [List.length_nil, zero_add] at this
      omega
    · intro y
      have := hval y
      rw [hst] at this
      exact this
theorem getD_ofFn {α : Type} (m : ℕ) (F : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn F).getD j d = F j := by
  simp
def statAt (n : ℕ) (i : Fin (n + 1)) (b : Bool) : List Stat :=
  List.ofFn (Fin.insertNth i (Stat.const b) (fun k : Fin n => Stat.wire k) : Fin (n + 1) → Stat)
theorem statAt_length (n : ℕ) (i : Fin (n + 1)) (b : Bool) : (statAt n i b).length = n + 1 := by
  simp [statAt]
theorem statAt_at (n : ℕ) (i : Fin (n + 1)) (b : Bool) :
    (statAt n i b).getD i (Stat.const false) = Stat.const b := by
  rw [statAt, getD_ofFn, Fin.insertNth_apply_same]
theorem statAt_above (n : ℕ) (i : Fin (n + 1)) (b : Bool) (k : Fin n) :
    (statAt n i b).getD (i.succAbove k) (Stat.const false) = Stat.wire k := by
  rw [statAt, getD_ofFn, Fin.insertNth_apply_succAbove]
theorem inv_at (n : ℕ) (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool))
      (statAt n i b, []) := by
  refine ⟨by simp [statAt], ?_⟩
  have key : ∀ j : Fin (n + 1),
      ((statAt n i b).getD j (Stat.const false)).Valid (n + 0) ∧
      ((statAt n i b).getD j (Stat.const false)).val (List.ofFn y)
        = (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool)).getD j false := by
    intro j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · rw [statAt_at, getD_ofFn, Fin.insertNth_apply_same]
      exact ⟨trivial, rfl⟩
    · rw [statAt_above, getD_ofFn, Fin.insertNth_apply_succAbove]
      refine ⟨?_, ?_⟩
      · show (k : ℕ) < n + 0
        have := k.isLt
        omega
      · show (List.ofFn y).getD k false = y k
        exact getD_ofFn n y false k
  intro j
  by_cases hlt : j < n + 1
  · exact key ⟨j, hlt⟩
  · show ((statAt n i b).getD j (Stat.const false)).Valid (n + 0) ∧
      ((statAt n i b).getD j (Stat.const false)).val (List.ofFn y)
        = (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool)).getD j false
    rw [List.getD_eq_default _ _ (by rw [statAt_length]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩
def stF (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Stat :=
  (elim n gs (statAt n i b, [])).1.getD a (Stat.const false)
theorem stF_self (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) :
    stF n gs i b i = Stat.const b := by
  show (elim n gs (statAt n i b, [])).1.getD i (Stat.const false) = _
  rw [elim_getD n i _ gs _ (by
    show (i : ℕ) < (statAt n i b).length
    rw [statAt_length]; exact i.isLt)]
  exact statAt_at n i b
theorem split_at {α : Type} : ∀ (l : List α) (p : ℕ) (g : α), l[p]? = some g →
    ∃ pre post, l = pre ++ g :: post ∧ pre.length = p := by
  intro l
  induction l with
  | nil => intro p g h; simp at h
  | cons x l ih =>
    intro p g h
    cases p with
    | zero =>
      simp at h
      subst h
      exact ⟨[], l, rfl, rfl⟩
    | succ p =>
      simp at h
      obtain ⟨pre, post, rfl, rfl⟩ := ih p g h
      exact ⟨x :: pre, post, rfl, rfl⟩
theorem elim_split_getD (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (acc : List Stat × List Gate) (a : ℕ) (d : Stat) (h : a ≤ acc.1.length + pre.length) :
    (elim n (pre ++ g :: post) acc).1.getD a d = (elimStep n (elim n pre acc) g).1.getD a d := by
  rw [elim_append, elim_cons, elim_getD n a d post _ (by
    show a < ((elim n pre acc).1 ++ [_]).length
    rw [List.length_append, elim_fst_len, List.length_singleton]; omega)]
theorem elim_split_getD_lt (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (acc : List Stat × List Gate) (a : ℕ) (d : Stat) (h : a < acc.1.length + pre.length) :
    (elim n (pre ++ g :: post) acc).1.getD a d = (elim n pre acc).1.getD a d := by
  rw [elim_split_getD n pre g post acc a d (le_of_lt h)]
  show ((elim n pre acc).1 ++ [_]).getD a d = _
  exact getD_snoc_ne _ _ _ _ (by rw [elim_fst_len]; omega)
theorem const_of_read (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (hg : NOk g) (a : ℕ) (ha : a ∈ g.inputs)
    (hlt : a < acc.1.length + p)
    (hc : (elim n gs acc).1.getD a (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c, (elim n gs acc).1.getD (acc.1.length + p) (Stat.const false) = Stat.const c := by
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  rw [elim_split_getD_lt n pre g post acc a _ hlt] at hc
  obtain ⟨c, hc'⟩ := elimStep_const n (elim n pre acc) g hg a ha hc
  refine ⟨c, ?_⟩
  rw [elim_split_getD n pre g post acc _ _ (le_refl _)]
  rw [elim_fst_len] at hc'
  exact hc'
theorem elim_count (n : ℕ) (acc : List Stat × List Gate) : ∀ gs : List Gate,
    (∀ g ∈ gs, NOk g) → ∀ S : Finset ℕ,
    (∀ p ∈ S, ∃ g, gs[p]? = some g ∧ ∃ a ∈ g.inputs, a < acc.1.length + p ∧
        ∃ c, (elim n gs acc).1.getD a (Stat.const false) = Stat.const c) →
      (elim n gs acc).2.length + S.card ≤ acc.2.length + gs.length := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ S hS
    have hE : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨g, hg, _⟩ := hS p hp
      simp at hg
    subst hE
    simp [elim]
  | append_singleton gs g ih =>
    intro hok S hS
    have hstep : elim n (gs ++ [g]) acc = elimStep n (elim n gs acc) g := by
      rw [elim_append]; rfl
    have hpre : ∀ (a : ℕ) (d : Stat), a < acc.1.length + gs.length →
        (elim n (gs ++ [g]) acc).1.getD a d = (elim n gs acc).1.getD a d :=
      fun a d h => elim_split_getD_lt n gs g [] acc a d h
    have hok' : ∀ g' ∈ gs, NOk g' := fun g' h => hok g' (List.mem_append_left _ h)
    have ih' := ih hok' (S.erase gs.length) (by
      intro p hp
      obtain ⟨hne, hpS⟩ := Finset.mem_erase.1 hp
      obtain ⟨g', hg', a, ha, hlt, c, hc⟩ := hS p hpS
      have hpl : p < gs.length := by
        obtain ⟨h1, _⟩ := List.getElem?_eq_some_iff.1 hg'
        rw [List.length_append, List.length_singleton] at h1
        omega
      rw [List.getElem?_append_left hpl] at hg'
      rw [hpre a _ (by omega)] at hc
      exact ⟨g', hg', a, ha, hlt, c, hc⟩)
    rw [hstep, List.length_append, List.length_singleton]
    by_cases hin : gs.length ∈ S
    · obtain ⟨g', hg', a, ha, hlt, c, hc⟩ := hS _ hin
      have hgg : g' = g := by
        rw [List.getElem?_concat_length] at hg'
        exact (Option.some.inj hg').symm
      subst hgg
      rw [hpre a _ hlt] at hc
      have h2 := elimStep_none n (elim n gs acc) g' (hok g' (by simp)) a ha c hc
      have hcard := Finset.card_erase_of_mem hin
      have hpos : 1 ≤ S.card := Finset.card_pos.2 ⟨_, hin⟩
      omega
    · have h2 : (elimStep n (elim n gs acc) g).2.length ≤ (elim n gs acc).2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + (elim n gs acc).2.length)
          (g.inputs.map fun i => (elim n gs acc).1.getD i (Stat.const false))).1
        omega
      rw [Finset.erase_eq_of_notMem hin] at ih'
      omega
theorem supp_B (m : ℕ) (i : Fin m) (B : ℕ → Prop) (hi : B i) : ∀ gs : List Gate,
    (∀ p g, gs[p]? = some g → ¬ B (m + p) → ∀ a ∈ g.inputs, ¬ B a) →
    ∀ j, ¬ B j → i ∉ (suppsFrom gs (inputSupps m)).getD j ∅ := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ j hj
    show i ∉ (inputSupps m).getD j ∅
    by_cases hlt : j < m
    · rw [inputSupps_getD m j hlt, Finset.mem_singleton]
      intro e
      apply hj
      have e' : (i : ℕ) = j := congrArg Fin.val e
      rw [← e']; exact hi
    · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp
  | append_singleton gs g ih =>
    intro h j hj
    have ih' := ih (fun p g' hp => h p g' (by
      obtain ⟨hpl, _⟩ := List.getElem?_eq_some_iff.1 hp
      rw [List.getElem?_append_left hpl]; exact hp))
    have hs : suppsFrom (gs ++ [g]) (inputSupps m) = suppsFrom gs (inputSupps m)
        ++ [gateSupp (suppsFrom gs (inputSupps m)) g] := by
      rw [suppsFrom_append]; rfl
    have hl : (suppsFrom gs (inputSupps m)).length = m + gs.length := by
      rw [length_suppsFrom]; simp [inputSupps]
    rw [hs]
    by_cases hjl : j = m + gs.length
    · subst hjl
      rw [getD_snoc_len _ _ _ _ hl]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp _ g _).1 hmem
      exact ih' a (h gs.length g List.getElem?_concat_length hj a ha) hia
    · rw [getD_snoc_ne _ _ _ _ (by rw [hl]; exact hjl)]
      exact ih' j hj
theorem exists_reader (m : ℕ) (i : Fin m) (B : ℕ → Prop) (hi : B i) (gs : List Gate) (o : ℕ)
    (ho : ¬ B o) (hdep : i ∈ (suppsFrom gs (inputSupps m)).getD o ∅) :
    ∃ p g, gs[p]? = some g ∧ ¬ B (m + p) ∧ ∃ a ∈ g.inputs, B a := by
  by_contra hno
  exact supp_B m i B hi gs
    (fun p g hp hB a ha hBa => hno ⟨p, g, hp, hB, a, ha, hBa⟩) o ho hdep
theorem agree_except (k : ℕ) (gs : List Gate) : ∀ w w' : List Bool,
    (∀ g ∈ gs, k ∉ g.inputs) → w.length = w'.length →
    (∀ j, j ≠ k → w.getD j false = w'.getD j false) →
    ∀ j, j ≠ k → (wiresFrom gs w).getD j false = (wiresFrom gs w').getD j false := by
  induction gs with
  | nil => intro w w' _ _ h; exact h
  | cons g gs ih =>
    intro w w' hno hl h
    have hno' := hno g List.mem_cons_self
    have e : (g.inputs.map fun i => w.getD i false) = g.inputs.map fun i => w'.getD i false :=
      List.map_congr_left (fun a ha => h a (fun e => hno' (e ▸ ha)))
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
      (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg')) (by simp [hl])
    intro j hj
    by_cases hjl : j = w.length
    · rw [hjl, getD_snoc_eq, hl, getD_snoc_eq, e]
    · rw [getD_snoc_ne _ _ _ _ hjl, getD_snoc_ne _ _ _ _ (by omega)]
      exact h j hj
def RC (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (p : ℕ) : Prop :=
  ∃ g, gs[p]? = some g ∧ ∃ a ∈ g.inputs, ∃ c, stF n gs i b a = Stat.const c
theorem three_count (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p1 p2 p3 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) :
    (elim n gs (statAt n i b, [])).2.length + 3 ≤ gs.length := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have hcount := elim_count n (statAt n i b, []) gs (clean_nok _ gs hcl) {p1, p2, p3} (by
    intro p hp
    have hR : RC n gs i b p := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    obtain ⟨g, hg, a, ha, c, hc⟩ := hR
    refine ⟨g, hg, a, ha, ?_, c, hc⟩
    rw [hL]
    exact (hcl p g hg).lt a ha)
  have hcard : ({p1, p2, p3} : Finset ℕ).card = 3 :=
    Finset.card_eq_three.2 ⟨p1, p2, p3, h12, h13, h23, rfl⟩
  rw [hcard] at hcount
  simpa using hcount
theorem three_core (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (o : ℕ)
    (hsupp : ∀ i : Fin (n + 1), i ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ (i : Fin (n + 1)) (b c : Bool), stF n gs i b o ≠ Stat.const c)
    (g0 : Gate) (h0 : gs[0]? = some g0) (i : Fin (n + 1)) (hi0 : (i : ℕ) ∈ g0.inputs)
    (halt : (∀ c, ∃ b, stF n gs i b (n + 1) = Stat.const c) ∨
      ∃ p' g', p' ≠ 0 ∧ gs[p']? = some g' ∧ (i : ℕ) ∈ g'.inputs) :
    ∃ b, (elim n gs (statAt n i b, [])).2.length + 3 ≤ gs.length := by
  have hnok := clean_nok _ gs hcl
  have hxi : ∀ b, stF n gs i b i = Stat.const b := stF_self n gs i
  have hrd : ∀ (b : Bool) (p : ℕ) (g : Gate) (a : ℕ), gs[p]? = some g → a ∈ g.inputs →
      stF n gs i b a = Stat.const (fixBit g) → ∃ c, stF n gs i b (n + 1 + p) = Stat.const c := by
    intro b p g a hp ha hc
    have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
    have := const_of_read n gs (statAt n i b, []) p g hp (hnok g (List.mem_of_getElem? hp)) a ha
      (by rw [hL]; exact (hcl p g hp).lt a ha) hc
    rw [hL] at this
    exact this
  have hg0c : ∃ c0, stF n gs i (fixBit g0) (n + 1) = Stat.const c0 :=
    hrd (fixBit g0) 0 g0 i h0 hi0 (hxi _)
  have hox : o ≠ i := fun e => hout i false false (by rw [e]; exact hxi false)
  have ho0 : o ≠ n + 1 := by
    intro e
    obtain ⟨c0, h⟩ := hg0c
    exact hout i (fixBit g0) c0 (by rw [e]; exact h)
  have R0 : ∀ b, RC n gs i b 0 := fun b => ⟨g0, h0, i, hi0, b, hxi b⟩
  obtain ⟨p, g2, hp, hBp, a, ha, hBa⟩ := exists_reader (n + 1) i
    (fun a => a = i ∨ a = n + 1) (Or.inl rfl) gs o
    (fun h => h.elim hox ho0) (hsupp i)
  have hp0 : p ≠ 0 := fun e => hBp (Or.inr (by omega))
  have ha2 : ∃ c, stF n gs i (fixBit g0) a = Stat.const c := by
    rcases hBa with h | h
    · exact ⟨fixBit g0, by rw [h]; exact hxi _⟩
    · rw [h]; exact hg0c
  have third : ∀ (b c2 : Bool), stF n gs i b (n + 1 + p) = Stat.const c2 →
      ∃ p3 g3, gs[p3]? = some g3 ∧ p3 ≠ 0 ∧ p3 ≠ p ∧
        ∃ a3 ∈ g3.inputs, a3 = (i : ℕ) ∨ a3 = n + 1 ∨ a3 = n + 1 + p := by
    intro b c2 hc2
    obtain ⟨p3, g3, hp3, hB3, a3, ha3, hBa3⟩ := exists_reader (n + 1) i
      (fun a => a = i ∨ a = n + 1 ∨ a = n + 1 + p) (Or.inl rfl) gs o
      (fun h => by
        rcases h with h | h | h
        · exact hox h
        · exact ho0 h
        · exact hout i b c2 (by rw [h]; exact hc2)) (hsupp i)
    exact ⟨p3, g3, hp3, fun e => hB3 (Or.inr (Or.inl (by omega))),
      fun e => hB3 (Or.inr (Or.inr (by omega))), a3, ha3, hBa3⟩
  by_cases hc2 : ∃ c, stF n gs i (fixBit g0) (n + 1 + p) = Stat.const c
  · obtain ⟨c2, hc2⟩ := hc2
    obtain ⟨p3, g3, hp3, h30, h3p, a3, ha3, hBa3⟩ := third (fixBit g0) c2 hc2
    refine ⟨fixBit g0, three_count n gs hcl i (fixBit g0) 0 p p3 (Ne.symm hp0) (Ne.symm h30)
      (Ne.symm h3p) (R0 _) ⟨g2, hp, a, ha, ha2⟩ ⟨g3, hp3, a3, ha3, ?_⟩⟩
    rcases hBa3 with h | h | h
    · exact ⟨fixBit g0, by rw [h]; exact hxi _⟩
    · rw [h]; exact hg0c
    · exact ⟨c2, by rw [h]; exact hc2⟩
  · by_cases hx : (i : ℕ) ∈ g2.inputs
    · obtain ⟨c2, hc2'⟩ := hrd (fixBit g2) p g2 i hp hx (hxi _)
      obtain ⟨p3, g3, hp3, h30, h3p, a3, ha3, hBa3⟩ := third (fixBit g2) c2 hc2'
      rcases hBa3 with h | h | h
      · exact ⟨fixBit g2, three_count n gs hcl i (fixBit g2) 0 p p3 (Ne.symm hp0) (Ne.symm h30)
          (Ne.symm h3p) (R0 _) ⟨g2, hp, i, hx, _, hxi _⟩
          ⟨g3, hp3, a3, ha3, fixBit g2, by rw [h]; exact hxi _⟩⟩
      · exact ⟨fixBit g0, three_count n gs hcl i (fixBit g0) 0 p p3 (Ne.symm hp0) (Ne.symm h30)
          (Ne.symm h3p) (R0 _) ⟨g2, hp, a, ha, ha2⟩
          ⟨g3, hp3, a3, ha3, by rw [h]; exact hg0c⟩⟩
      · exact ⟨fixBit g2, three_count n gs hcl i (fixBit g2) 0 p p3 (Ne.symm hp0) (Ne.symm h30)
          (Ne.symm h3p) (R0 _) ⟨g2, hp, i, hx, _, hxi _⟩
          ⟨g3, hp3, a3, ha3, c2, by rw [h]; exact hc2'⟩⟩
    · have ha' : a = n + 1 := by
        rcases hBa with h | h
        · exact absurd (h ▸ ha) hx
        · exact h
      rw [ha'] at ha
      rcases halt with hG | ⟨p', g', hp'0, hp', hx'⟩
      · obtain ⟨b, hb⟩ := hG (fixBit g2)
        obtain ⟨c2, hc2'⟩ := hrd b p g2 (n + 1) hp ha hb
        obtain ⟨p3, g3, hp3, h30, h3p, a3, ha3, hBa3⟩ := third b c2 hc2'
        refine ⟨b, three_count n gs hcl i b 0 p p3 (Ne.symm hp0) (Ne.symm h30)
          (Ne.symm h3p) (R0 _) ⟨g2, hp, n + 1, ha, _, hb⟩ ⟨g3, hp3, a3, ha3, ?_⟩⟩
        rcases hBa3 with h | h | h
        · exact ⟨b, by rw [h]; exact hxi _⟩
        · exact ⟨fixBit g2, by rw [h]; exact hb⟩
        · exact ⟨c2, by rw [h]; exact hc2'⟩
      · have hpp : p ≠ p' := by
          intro e
          rw [← e, hp] at hp'
          exact hx (Option.some.inj hp' ▸ hx')
        exact ⟨fixBit g0, three_count n gs hcl i (fixBit g0) 0 p p' (Ne.symm hp0)
          (Ne.symm hp'0) hpp (R0 _) ⟨g2, hp, n + 1, ha, hg0c⟩
          ⟨g', hp', i, hx', _, hxi _⟩⟩
theorem stat_first (n : ℕ) (gs : List Gate) (g0 : Gate) (h0 : gs[0]? = some g0)
    (i : Fin (n + 1)) (b : Bool) :
    stF n gs i b (n + 1) = (simplify g0.op n
      (g0.inputs.map fun a => (statAt n i b).getD a (Stat.const false))).2 := by
  obtain ⟨pre, post, rfl, hpre⟩ := split_at gs 0 g0 h0
  have hnil : pre = [] := List.eq_nil_of_length_eq_zero hpre
  subst hnil
  show (elim n ([] ++ g0 :: post) (statAt n i b, [])).1.getD (n + 1) (Stat.const false) = _
  rw [elim_split_getD n [] g0 post _ (n + 1) _ (by
    show n + 1 ≤ (statAt n i b).length + 0
    rw [statAt_length])]
  exact getD_snoc_len (statAt n i b) _ _ _ (statAt_length n i b)
theorem first_any (n : ℕ) (gs : List Gate) (g0 : Gate) (h0 : gs[0]? = some g0)
    (i : Fin (n + 1))
    (hshape : (g0.op = GateOp.not ∧ g0.inputs = [(i : ℕ)]) ∨
      ((g0.op = GateOp.and ∨ g0.op = GateOp.or) ∧ g0.inputs = [(i : ℕ), (i : ℕ)])) :
    ∀ c, ∃ b, stF n gs i b (n + 1) = Stat.const c := by
  intro c
  rcases hshape with ⟨hop, hin⟩ | ⟨hop | hop, hin⟩
  · refine ⟨!c, ?_⟩
    rw [stat_first n gs g0 h0, hop, hin]
    simp only [List.map_cons, List.map_nil, statAt_at]
    simp [simplify, simpNot]
  · refine ⟨c, ?_⟩
    rw [stat_first n gs g0 h0, hop, hin]
    simp only [List.map_cons, List.map_nil, statAt_at]
    simp [simplify, simpAnd]
  · refine ⟨c, ?_⟩
    rw [stat_first n gs g0 h0, hop, hin]
    simp only [List.map_cons, List.map_nil, statAt_at]
    simp [simplify, simpOr]
theorem single_reader (n : ℕ) (gs : List Gate) (o : ℕ) (g0 : Gate) (h0 : gs[0]? = some g0)
    (i k : Fin (n + 1)) (hik : k ≠ i) (hop : g0.op = GateOp.and ∨ g0.op = GateOp.or)
    (hin : g0.inputs = [(i : ℕ), (k : ℕ)]) (hoi : o ≠ i)
    (hno : ∀ p' g', gs[p']? = some g' → p' ≠ 0 → (i : ℕ) ∉ g'.inputs)
    (hdep : ∀ u : Fin (n + 1) → Bool,
      (wiresFrom gs (List.ofFn (Function.update u i (!u i)))).getD o false
        ≠ (wiresFrom gs (List.ofFn u)).getD o false) : False := by
  obtain ⟨pre, post, rfl, hpre⟩ := split_at gs 0 g0 h0
  have hnil : pre = [] := List.eq_nil_of_length_eq_zero hpre
  subst hnil
  have hno' : ∀ g ∈ post, (i : ℕ) ∉ g.inputs := by
    intro g hg
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hg
    exact hno (q + 1) g (by simpa using hq) (by omega)
  let u : Fin (n + 1) → Bool := fun j => if j = k then fixBit g0 else false
  have huk : u k = fixBit g0 := by simp [u]
  have hu'k : Function.update u i (!u i) k = fixBit g0 := by
    rw [Function.update_of_ne hik]; exact huk
  apply hdep u
  show (wiresFrom post (List.ofFn (Function.update u i (!u i)) ++
      [g0.op.eval (g0.inputs.map fun a => (List.ofFn (Function.update u i (!u i))).getD a false)])).getD
        o false
    = (wiresFrom post (List.ofFn u ++
      [g0.op.eval (g0.inputs.map fun a => (List.ofFn u).getD a false)])).getD o false
  apply agree_except i post _ _ hno' (by simp) ?_ o hoi
  intro j hj
  by_cases hjl : j = n + 1
  · rw [hjl, getD_snoc_len _ _ _ _ (by simp), getD_snoc_len _ _ _ _ (by simp), hin]
    simp only [List.map_cons, List.map_nil, getD_ofFn, huk, hu'k]
    rcases hop with hop | hop
    · have hf : fixBit g0 = false := by simp [fixBit, hop]
      rw [hop, hf]; simp [GateOp.eval]
    · have hf : fixBit g0 = true := by simp [fixBit, hop]
      rw [hop, hf]; simp [GateOp.eval]
  · rw [getD_snoc_ne _ _ _ _ (by simpa using hjl), getD_snoc_ne _ _ _ _ (by simpa using hjl)]
    by_cases hlt : j < n + 1
    · have e1 : (List.ofFn (Function.update u i (!u i))).getD j false
          = Function.update u i (!u i) ⟨j, hlt⟩ := getD_ofFn (n + 1) _ false ⟨j, hlt⟩
      have e2 : (List.ofFn u).getD j false = u ⟨j, hlt⟩ := getD_ofFn (n + 1) _ false ⟨j, hlt⟩
      rw [e1, e2]
      exact Function.update_of_ne (fun e => hj (congrArg Fin.val e)) _ _
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
theorem three_saved (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (o : ℕ)
    (hdep : ∀ (i : Fin (n + 1)) (u : Fin (n + 1) → Bool),
      (wiresFrom gs (List.ofFn (Function.update u i (!u i)))).getD o false
        ≠ (wiresFrom gs (List.ofFn u)).getD o false)
    (hout : ∀ (i : Fin (n + 1)) (b c : Bool), stF n gs i b o ≠ Stat.const c) :
    ∃ (i : Fin (n + 1)) (b : Bool),
      (elim n gs (statAt n i b, [])).2.length + 3 ≤ gs.length := by
  have hsupp : ∀ i : Fin (n + 1), i ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅ := by
    intro i
    by_contra hns
    refine hdep i (fun _ => false) ?_
    exact (agree_wiresFrom (Function.update (fun _ => false) i (!false)) (fun _ => false) gs _ _ _
      (agree_inputs _ _)).2.2 o (by
        intro k hk
        have : k ≠ i := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
  have hoi : ∀ i : Fin (n + 1), o ≠ i :=
    fun i e => hout i false false (by rw [e]; exact stF_self n gs i false)
  have hg0 : ∃ g0, gs[0]? = some g0 := by
    cases gs with
    | nil =>
      exfalso
      obtain ⟨p, g, hp, _⟩ := exists_reader (n + 1) 0 (fun a => a = ((0 : Fin (n + 1)) : ℕ)) rfl
        [] o (hoi 0) (hsupp 0)
      simp at hp
    | cons g _ => exact ⟨g, rfl⟩
  obtain ⟨g0, h0⟩ := hg0
  rcases hcl 0 g0 h0 with ⟨hop, j, hj, hin⟩ | ⟨hop, j, k, hj, hk, hin⟩
  · obtain ⟨b, hb⟩ := three_core n gs hcl o hsupp hout g0 h0 ⟨j, hj⟩
      (by rw [hin]; exact List.mem_cons_self)
      (Or.inl (first_any n gs g0 h0 ⟨j, hj⟩ (Or.inl ⟨hop, hin⟩)))
    exact ⟨⟨j, hj⟩, b, hb⟩
  · by_cases hjk : j = k
    · subst hjk
      obtain ⟨b, hb⟩ := three_core n gs hcl o hsupp hout g0 h0 ⟨j, hj⟩
        (by rw [hin]; exact List.mem_cons_self)
        (Or.inl (first_any n gs g0 h0 ⟨j, hj⟩ (Or.inr ⟨hop, hin⟩)))
      exact ⟨⟨j, hj⟩, b, hb⟩
    · by_cases hr : ∃ p' g', p' ≠ 0 ∧ gs[p']? = some g' ∧ j ∈ g'.inputs
      · obtain ⟨b, hb⟩ := three_core n gs hcl o hsupp hout g0 h0 ⟨j, hj⟩
          (by rw [hin]; exact List.mem_cons_self) (Or.inr hr)
        exact ⟨⟨j, hj⟩, b, hb⟩
      · exfalso
        exact single_reader n gs o g0 h0 ⟨j, hj⟩ ⟨k, hk⟩
          (fun e => hjk (congrArg Fin.val e).symm) hop hin (hoi ⟨j, hj⟩)
          (fun p' g' hp' hp0 hx => hr ⟨p', g', hp0, hp', hx⟩) (hdep ⟨j, hj⟩)
theorem par_insertNth (n : ℕ) (i : Fin (n + 1)) (y : Fin n → Bool) (b : Bool) :
    par (n + 1) (Fin.insertNth i b y : Fin (n + 1) → Bool) = xor (par n y) b := by
  unfold par
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  generalize (∑ k : Fin n, if y k = true then 1 else 0) = S
  have h := Nat.mod_two_eq_zero_or_one S
  cases b <;> rcases h with h | h <;> simp [Nat.add_mod, h]
theorem par_flip (n : ℕ) (i : Fin (n + 1)) (u : Fin (n + 1) → Bool) :
    par (n + 1) (Function.update u i (!u i)) = !par (n + 1) u := by
  have key : ∀ (x : Bool) (p : Fin n → Bool),
      par (n + 1) (Function.update (Fin.insertNth i x p : Fin (n + 1) → Bool) i (!x))
        = !par (n + 1) (Fin.insertNth i x p : Fin (n + 1) → Bool) := by
    intro x p
    rw [Fin.update_insertNth, par_insertNth, par_insertNth]
    cases par n p <;> cases x <;> rfl
  have := key (u i) (Fin.removeNth i u)
  rw [Fin.insertNth_self_removeNth] at this
  exact this
theorem clean_step (n : ℕ) (c : Bool) (s : ℕ)
    (h : HasClean (n + 1 + 1) (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) s) :
    ∃ (c' : Bool) (s' : ℕ), s' + 3 ≤ s ∧
      HasClean (n + 1) (fun y : Fin (n + 1) → Bool => xor (par (n + 1) y) c') s' := by
  obtain ⟨gs, o, hcl, hsz, hev⟩ := h
  have hev' : ∀ x : Fin (n + 1 + 1) → Bool,
      (wiresFrom gs (List.ofFn x)).getD o false = xor (par (n + 1 + 1) x) c := hev
  have hok : ∀ g ∈ gs, Ok g := fun g hg => (clean_nok _ gs hcl g hg).1
  have hinv : ∀ (i : Fin (n + 1 + 1)) (b : Bool) (y : Fin (n + 1) → Bool),
      Inv (n + 1) (List.ofFn y)
        (wiresFrom gs (List.ofFn (Fin.insertNth i b y : Fin (n + 1 + 1) → Bool)))
        (elim (n + 1) gs (statAt (n + 1) i b, [])) :=
    fun i b y => inv_elim (n + 1) _ (by simp) gs _ _ hok (inv_at (n + 1) i b y)
  have hval : ∀ (i : Fin (n + 1 + 1)) (b : Bool) (y : Fin (n + 1) → Bool),
      (stF (n + 1) gs i b o).val (wiresFrom (elim (n + 1) gs (statAt (n + 1) i b, [])).2
        (List.ofFn y)) = xor (par (n + 1) y) (xor b c) := by
    intro i b y
    have := ((hinv i b y).2 o).2
    rw [hev', par_insertNth, Bool.xor_assoc] at this
    exact this
  have hout : ∀ (i : Fin (n + 1 + 1)) (b c' : Bool), stF (n + 1) gs i b o ≠ Stat.const c' := by
    intro i b c' hst
    have h1 := hval i b (Fin.snoc (fun _ => false) false)
    have h2 := hval i b (Fin.snoc (fun _ => false) true)
    rw [hst] at h1 h2
    have e := h1.symm.trans h2
    rw [par_snoc, par_snoc] at e
    revert e
    cases par n (fun _ => false) <;> cases b <;> cases c <;> simp
  have hdep : ∀ (i : Fin (n + 1 + 1)) (u : Fin (n + 1 + 1) → Bool),
      (wiresFrom gs (List.ofFn (Function.update u i (!u i)))).getD o false
        ≠ (wiresFrom gs (List.ofFn u)).getD o false := by
    intro i u
    rw [hev', hev', par_flip]
    cases par (n + 1 + 1) u <;> cases c <;> simp
  obtain ⟨i, b, hb⟩ := three_saved (n + 1) gs hcl o hdep hout
  cases hst : stF (n + 1) gs i b o with
  | const c' => exact absurd hst (hout i b c')
  | wire j =>
    refine ⟨xor b c, (elim (n + 1) gs (statAt (n + 1) i b, [])).2.length, by omega,
      (elim (n + 1) gs (statAt (n + 1) i b, [])).2, j, ?_, le_refl _, ?_⟩
    · exact clean_elim (n + 1) (List.ofFn fun _ : Fin (n + 1) => false) (by simp) gs _ _ hok
        (inv_at (n + 1) i b _) (by intro p g hp; simp at hp)
    · intro y
      have := hval i b y
      rw [hst] at this
      exact this
theorem par_lower3 : ∀ (n : ℕ) (c : Bool) (s : ℕ),
    HasClean (n + 1) (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) c) s → 3 * n ≤ s := by
  intro n
  induction n with
  | zero => intro c s _; omega
  | succ n ih =>
    intro c s h
    obtain ⟨c', s', hs, h'⟩ := clean_step n c s h
    have := ih c' s' h'
    omega
theorem parity_lower3 : ∀ (n s : ℕ),
    HasCircuitSize n (fun x : Fin n → Bool =>
      decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)) s →
    3 * (n - 1) ≤ s := by
  intro n s h
  cases n with
  | zero => omega
  | succ n =>
    have e : (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false)
        = fun x : Fin (n + 1) → Bool =>
          decide ((Finset.univ.filter fun i : Fin (n + 1) => x i = true).card % 2 = 1) := by
      funext x
      simp [par]
    have h' : HasCircuitSize (n + 1)
        (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) s := by
      rw [e]; exact h
    have hnc : ∃ y y' : Fin (n + 1) → Bool,
        (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) y
          ≠ (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) y' := by
      refine ⟨Fin.snoc (fun _ => false) false, Fin.snoc (fun _ => false) true, ?_⟩
      simp only [par_snoc]
      simp
    have := par_lower3 n false s (clean_of (n + 1) _ s hnc h')
    omega
end Maj.Helpers
namespace Maj.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
def vl {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) : Bool :=
  (wiresFrom gs (List.ofFn u)).getD j false
theorem vl_input {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) (h : j < k) :
    vl gs u j = u ⟨j, h⟩ := by
  unfold vl
  rw [getD_wiresFrom gs _ j (by simpa using h)]
  exact getD_ofFn k u false ⟨j, h⟩
theorem vl_gate {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (p : ℕ)
    (g : Gate) (hp : gs[p]? = some g) :
    vl gs u (k + p) = g.op.eval (g.inputs.map (vl gs u)) := by
  have hlt := (hcl p g hp).lt
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  have hwl : (wiresFrom pre (List.ofFn u)).length = k + pre.length := by
    rw [length_wiresFrom]; simp
  have e : wiresFrom (pre ++ g :: post) (List.ofFn u)
      = wiresFrom post (wiresFrom pre (List.ofFn u) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn u)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have full : ∀ j, j < k + pre.length →
      (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD j false
        = (wiresFrom pre (List.ofFn u)).getD j false := by
    intro j hj
    rw [e, getD_wiresFrom _ _ j (by simp [hwl]; omega), getD_snoc_ne _ _ _ _ (by omega)]
  have top : (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD (k + pre.length) false
      = g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn u)).getD i false) := by
    rw [e, getD_wiresFrom _ _ _ (by simp [hwl]), getD_snoc_len _ _ _ _ hwl]
  show (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD (k + pre.length) false
    = g.op.eval (g.inputs.map fun j => (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD j false)
  rw [top]
  congr 1
  apply List.map_congr_left
  intro a ha
  exact (full a (hlt a ha)).symm
theorem vl_congr {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u u' : Fin k → Bool) (p : ℕ)
    (g : Gate) (hp : gs[p]? = some g) (h : ∀ a ∈ g.inputs, vl gs u a = vl gs u' a) :
    vl gs u (k + p) = vl gs u' (k + p) := by
  rw [vl_gate gs hcl u p g hp, vl_gate gs hcl u' p g hp]
  congr 1
  exact List.map_congr_left h
theorem vl_abs {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (w : ℕ)
    (hw : w ∈ g.inputs) (hv : vl gs u w = fixBit g) : vl gs u (k + p) = fixBit g := by
  rw [vl_gate gs hcl u p g hp]
  rcases hop with h | h
  · have hf : fixBit g = false := by simp [fixBit, h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).all id = false
    rw [List.all_eq_false]
    exact ⟨vl gs u w, List.mem_map.2 ⟨w, hw, rfl⟩, by simp [hv]⟩
  · have hf : fixBit g = true := by simp [fixBit, h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).any id = true
    rw [List.any_eq_true]
    exact ⟨vl gs u w, List.mem_map.2 ⟨w, hw, rfl⟩, by simp [hv]⟩
theorem agree_B {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u u' : Fin k → Bool)
    (B : ℕ → Prop) (L : ℕ) (hin : ∀ j, j < k → ¬ B j → vl gs u j = vl gs u' j)
    (hstep : ∀ p g, gs[p]? = some g → k + p < L → ¬ B (k + p) → (∃ a ∈ g.inputs, B a) →
      (∀ j, j < k + p → ¬ B j → vl gs u j = vl gs u' j) → vl gs u (k + p) = vl gs u' (k + p)) :
    ∀ j, j < L → ¬ B j → vl gs u j = vl gs u' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjL hB
    by_cases hjk : j < k
    · exact hin j hjk hB
    · obtain ⟨p, rfl⟩ : ∃ p, j = k + p := ⟨j - k, by omega⟩
      cases hp : gs[p]? with
      | none =>
        have hlen : gs.length ≤ p := List.getElem?_eq_none_iff.1 hp
        have h1 : ∀ v : Fin k → Bool, vl gs v (k + p) = false := by
          intro v
          unfold vl
          exact List.getD_eq_default _ _ (by rw [length_wiresFrom]; simp; omega)
        rw [h1, h1]
      | some g =>
        by_cases hr : ∃ a ∈ g.inputs, B a
        · exact hstep p g hp hjL hB hr (fun j' hj' hB' => ih j' hj' (by omega) hB')
        · exact vl_congr gs hcl u u' p g hp (fun a ha =>
            ih a ((hcl p g hp).lt a ha) (by have := (hcl p g hp).lt a ha; omega)
              (fun hBa => hr ⟨a, ha, hBa⟩))
theorem takes {k : ℕ} (gs : List Gate)
    (hM1 : ∀ p g, gs[p]? = some g → ∀ c, ¬ ∀ u : Fin k → Bool, vl gs u (k + p) = c)
    (w : ℕ) (hw : w < k + gs.length) (c : Bool) : ∃ u : Fin k → Bool, vl gs u w = c := by
  by_cases hwk : w < k
  · exact ⟨fun _ => c, by rw [vl_input gs _ w hwk]⟩
  · obtain ⟨p, rfl⟩ : ∃ p, w = k + p := ⟨w - k, by omega⟩
    have hpl : p < gs.length := by omega
    by_contra hno
    apply hM1 p gs[p] (List.getElem?_eq_getElem hpl) (!c)
    intro u
    have h := fun h => hno ⟨u, h⟩
    revert h
    cases vl gs u (k + p) <;> cases c <;> simp
theorem gate_eq {gs : List Gate} {p q : ℕ} {g g' : Gate} (h : gs[p]? = some g)
    (h' : gs[q]? = some g') (e : p = q) : g = g' := by
  subst e
  rw [h] at h'
  exact Option.some.inj h'
theorem two_inputs {m : ℕ} {g : Gate} (hg : CleanGate m g) (a b w : ℕ) (ha : a ∈ g.inputs)
    (hb : b ∈ g.inputs) (hab : a ≠ b) (hw : w ∈ g.inputs) : w = a ∨ w = b := by
  rcases hg with ⟨_, j, _, hin⟩ | ⟨_, j, k, _, _, hin⟩ <;> rw [hin] at ha hb hw <;>
    simp at ha hb hw <;> omega
theorem drop_core (k : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (hcl : CleanL k (pre ++ g :: post)) (o : ℕ) (S : Stat)
    (hS : ∀ y : Fin k → Bool, S.Valid (k + (elim k pre (idStats k, [])).2.length) ∧
      S.val (wiresFrom (elim k pre (idStats k, [])).2 (List.ofFn y))
        = vl (pre ++ g :: post) y (k + pre.length))
    (hnc : ∃ y y' : Fin k → Bool, vl (pre ++ g :: post) y o ≠ vl (pre ++ g :: post) y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ (pre ++ g :: post).length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl (pre ++ g :: post) y o := by
  have hok : ∀ g' ∈ pre ++ g :: post, Ok g' := fun g' hg' => (clean_nok _ _ hcl g' hg').1
  have hokpre : ∀ g' ∈ pre, Ok g' := fun g' h => hok g' (List.mem_append_left _ h)
  have hokpost : ∀ g' ∈ post, Ok g' :=
    fun g' h => hok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have inv1 : ∀ y : Fin k → Bool, Inv k (List.ofFn y) (wiresFrom pre (List.ofFn y))
      (elim k pre (idStats k, [])) :=
    fun y => inv_elim k _ (by simp) pre _ _ hokpre (inv_id k y)
  have hwl : ∀ y : Fin k → Bool, (wiresFrom pre (List.ofFn y)).length = k + pre.length := by
    intro y; rw [length_wiresFrom]; simp
  have hfull : ∀ y : Fin k → Bool, wiresFrom (pre ++ g :: post) (List.ofFn y)
      = wiresFrom post (wiresFrom pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false)]) := by
    intro y; rw [wiresFrom_append]; rfl
  have hgv : ∀ y : Fin k → Bool, vl (pre ++ g :: post) y (k + pre.length)
      = g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false) := by
    intro y
    show (wiresFrom (pre ++ g :: post) (List.ofFn y)).getD (k + pre.length) false = _
    rw [hfull, getD_wiresFrom _ _ _ (by simp [hwl y]), getD_snoc_len _ _ _ _ (hwl y)]
  have inv2 : ∀ y : Fin k → Bool, Inv k (List.ofFn y)
      (wiresFrom pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false)])
      ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2) := by
    intro y
    obtain ⟨hl, hi⟩ := inv1 y
    refine ⟨by simp [hl], ?_⟩
    intro a
    show (((elim k pre (idStats k, [])).1 ++ [S]).getD a (Stat.const false)).Valid
        (k + (elim k pre (idStats k, [])).2.length) ∧
      (((elim k pre (idStats k, [])).1 ++ [S]).getD a (Stat.const false)).val
        (wiresFrom (elim k pre (idStats k, [])).2 (List.ofFn y)) = _
    by_cases hal : a = (elim k pre (idStats k, [])).1.length
    · rw [hal, getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨(hS y).1, by rw [(hS y).2, hgv]⟩
    · rw [getD_snoc_ne _ _ _ _ hal, getD_snoc_ne _ _ _ _ (by omega)]
      exact hi a
  have inv3 : ∀ y : Fin k → Bool, Inv k (List.ofFn y)
      (wiresFrom (pre ++ g :: post) (List.ofFn y))
      (elim k post ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2)) := by
    intro y
    rw [hfull]
    exact inv_elim k _ (by simp) post _ _ hokpost (inv2 y)
  have hc1 : CleanL k (elim k pre (idStats k, [])).2 :=
    clean_elim k (List.ofFn fun _ : Fin k => false) (by simp) pre _ _ hokpre (inv_id k _)
      (by intro p g' hp; simp at hp)
  have hc3 : CleanL k
      (elim k post ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2)).2 :=
    clean_elim k (List.ofFn fun _ : Fin k => false) (by simp) post _ _ hokpost (inv2 _) hc1
  have hlen : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
      (elim k pre (idStats k, [])).2)).2.length + 1 ≤ (pre ++ g :: post).length := by
    have h1 : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
        (elim k pre (idStats k, [])).2)).2.length
        ≤ (elim k pre (idStats k, [])).2.length + post.length := elim_len k post _
    have h2 : (elim k pre (idStats k, [])).2.length ≤ 0 + pre.length :=
      elim_len k pre (idStats k, [])
    simp only [List.length_append, List.length_cons]
    omega
  have hval : ∀ y : Fin k → Bool,
      ((elim k post ((elim k pre (idStats k, [])).1 ++ [S],
        (elim k pre (idStats k, [])).2)).1.getD o (Stat.const false)).val
        (wiresFrom (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
          (elim k pre (idStats k, [])).2)).2 (List.ofFn y))
      = vl (pre ++ g :: post) y o := fun y => ((inv3 y).2 o).2
  cases hst : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
      (elim k pre (idStats k, [])).2)).1.getD o (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]
    rfl
  | wire j =>
    refine ⟨_, j, hc3, hlen, ?_⟩
    intro y
    have h := hval y
    rw [hst] at h
    exact h
theorem drop_alias (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p j : ℕ) (hp : p < gs.length)
    (hj : j < k + p) (heq : ∀ y : Fin k → Bool, vl gs y (k + p) = vl gs y j)
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hg
  apply drop_core k pre g post hcl o ((elim k pre (idStats k, [])).1.getD j (Stat.const false))
    ?_ hnc
  intro y
  have hokpre : ∀ g' ∈ pre, Ok g' :=
    fun g' h => (clean_nok _ _ hcl g' (List.mem_append_left _ h)).1
  have inv1 := inv_elim k (List.ofFn y) (by simp) pre _ _ hokpre (inv_id k y)
  refine ⟨(inv1.2 j).1, ?_⟩
  rw [(inv1.2 j).2, heq y]
  show (wiresFrom pre (List.ofFn y)).getD j false
    = (wiresFrom (pre ++ g :: post) (List.ofFn y)).getD j false
  rw [wiresFrom_append, getD_wiresFrom (g :: post) (wiresFrom pre (List.ofFn y)) j
    (by rw [length_wiresFrom]; simp; omega)]
theorem drop_const (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p : ℕ) (c : Bool)
    (hp : p < gs.length) (heq : ∀ y : Fin k → Bool, vl gs y (k + p) = c)
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hg
  exact drop_core k pre g post hcl o (Stat.const c) (fun y => ⟨trivial, (heq y).symm⟩) hnc
abbrev ins {n : ℕ} (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.insertNth i b y
def passG (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) : List Gate :=
  (elim n gs (statAt n i b, [])).2
def IsC (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Prop :=
  ∃ c, stF n gs i b a = Stat.const c
theorem inv_stF (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (y : Fin n → Bool) :
    Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (ins i b y))) (elim n gs (statAt n i b, [])) :=
  inv_elim n _ (by simp) gs _ _ (fun g hg => (clean_nok _ gs hcl g hg).1) (inv_at n i b y)
theorem st_val_const (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (j : ℕ) (c : Bool) (h : stF n gs i b j = Stat.const c) (y : Fin n → Bool) :
    vl gs (ins i b y) j = c := by
  have h1 := ((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (statAt n i b, [])).1.getD j (Stat.const false) = Stat.const c from h] at h1
  exact h1.symm
theorem st_val_wire (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (j q : ℕ) (h : stF n gs i b j = Stat.wire q) (y : Fin n → Bool) :
    vl gs (ins i b y) j = vl (passG n gs i b) y q := by
  have h1 := ((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (statAt n i b, [])).1.getD j (Stat.const false) = Stat.wire q from h] at h1
  exact h1.symm
theorem st_other (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (X : Fin (n + 1))
    (h : X ≠ i) : ∃ k, k < n ∧ stF n gs i b X = Stat.wire k := by
  rcases Fin.eq_self_or_eq_succAbove i X with e | ⟨k, e⟩
  · exact absurd e h
  · refine ⟨k, k.isLt, ?_⟩
    rw [e]
    show (elim n gs (statAt n i b, [])).1.getD (i.succAbove k) (Stat.const false) = _
    rw [elim_getD n _ _ gs _ (by
      show ((i.succAbove k : Fin (n + 1)) : ℕ) < (statAt n i b).length
      rw [statAt_length]; exact (i.succAbove k).isLt)]
    exact statAt_above n i b k
theorem st_gate (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (p : ℕ) (g : Gate) (hp : gs[p]? = some g) :
    ∃ t, stF n gs i b (n + 1 + p)
      = (simplify g.op (n + t) (g.inputs.map (stF n gs i b))).2 := by
  have hlt := (hcl p g hp).lt
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  refine ⟨(elim n pre (statAt n i b, [])).2.length, ?_⟩
  have e1 : stF n (pre ++ g :: post) i b (n + 1 + pre.length)
      = (elimStep n (elim n pre (statAt n i b, [])) g).1.getD (n + 1 + pre.length)
        (Stat.const false) :=
    elim_split_getD n pre g post _ _ _ (by rw [hL])
  have e2 : (elimStep n (elim n pre (statAt n i b, [])) g).1.getD (n + 1 + pre.length)
        (Stat.const false)
      = (simplify g.op (n + (elim n pre (statAt n i b, [])).2.length)
          (g.inputs.map fun a => (elim n pre (statAt n i b, [])).1.getD a (Stat.const false))).2 :=
    getD_snoc_len _ _ _ _ (by rw [elim_fst_len, hL])
  have e3 : (g.inputs.map fun a => (elim n pre (statAt n i b, [])).1.getD a (Stat.const false))
      = g.inputs.map (stF n (pre ++ g :: post) i b) :=
    List.map_congr_left (fun a ha =>
      (elim_split_getD_lt n pre g post _ a _ (by rw [hL]; exact hlt a ha)).symm)
  rw [e1, e2, e3]
theorem simp_allconst (op : GateOp) (t : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (h : ∀ s ∈ ins, ∃ c, s = Stat.const c) : ∃ c, (simplify op t ins).2 = Stat.const c := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      obtain ⟨c', rfl⟩ := h d (by simp)
      exact ⟨_, rfl⟩
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      obtain ⟨c', rfl⟩ := h d (by simp)
      exact ⟨_, rfl⟩
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      exact ⟨_, rfl⟩
theorem simp_fresh (g : Gate) (m : ℕ) (hg : CleanGate m g) (t : ℕ) (F : ℕ → Stat)
    (h : ∀ a ∈ g.inputs, ∀ c, F a ≠ Stat.const c) :
    (simplify g.op t (g.inputs.map F)).2 = Stat.wire t := by
  rcases hg with ⟨hop, j, _, hin⟩ | ⟨hop | hop, j, k, _, _, hin⟩
  · have h1 := h j (by rw [hin]; simp)
    rw [hop, hin]
    cases hF : F j with
    | const c => exact absurd hF (h1 c)
    | wire q => simp [simplify, simpNot, hF]
  · have h1 := h j (by rw [hin]; simp)
    have h2 := h k (by rw [hin]; simp)
    rw [hop, hin]
    cases hF : F j with
    | const c => exact absurd hF (h1 c)
    | wire q =>
      cases hF' : F k with
      | const c => exact absurd hF' (h2 c)
      | wire q' => simp [simplify, simpAnd, hF, hF']
  · have h1 := h j (by rw [hin]; simp)
    have h2 := h k (by rw [hin]; simp)
    rw [hop, hin]
    cases hF : F j with
    | const c => exact absurd hF (h1 c)
    | wire q =>
      cases hF' : F k with
      | const c => exact absurd hF' (h2 c)
      | wire q' => simp [simplify, simpOr, hF, hF']
theorem st_allconst (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (h : ∀ a ∈ g.inputs, IsC n gs i b a) : IsC n gs i b (n + 1 + p) := by
  obtain ⟨t, ht⟩ := st_gate n gs hcl i b p g hp
  have hn := (hcl p g hp).nok
  obtain ⟨c, hc⟩ := simp_allconst g.op (n + t) (g.inputs.map (stF n gs i b)) hn.1.1
    (by simpa using hn.1.2) (by
      intro s hs
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
      exact h a ha)
  exact ⟨c, by rw [ht]; exact hc⟩
theorem st_fresh (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (h : ∀ a ∈ g.inputs, ∀ c, stF n gs i b a ≠ Stat.const c) :
    ∃ q, n ≤ q ∧ stF n gs i b (n + 1 + p) = Stat.wire q := by
  obtain ⟨t, ht⟩ := st_gate n gs hcl i b p g hp
  exact ⟨n + t, by omega, by rw [ht]; exact simp_fresh g _ (hcl p g hp) _ _ h⟩
theorem rc_of_const (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? = some g) (hc : IsC n gs i b (n + 1 + p)) :
    RC n gs i b p := by
  by_contra hno
  obtain ⟨q, _, hq⟩ := st_fresh n gs hcl i b p g hp
    (fun a ha c' hc' => hno ⟨g, hp, a, ha, c', hc'⟩)
  obtain ⟨c, hc⟩ := hc
  rw [hq] at hc
  cases hc
theorem const_read (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? = some g) (a : ℕ) (ha : a ∈ g.inputs)
    (hc : stF n gs i b a = Stat.const (fixBit g)) : IsC n gs i b (n + 1 + p) := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have h := const_of_read n gs (statAt n i b, []) p g hp ((hcl p g hp).nok) a ha
    (by rw [hL]; exact (hcl p g hp).lt a ha) hc
  rw [hL] at h
  exact h
theorem st_shape (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (p : ℕ) (g : Gate) (hp : gs[p]? = some g) (a : ℕ) (ha : a ∈ g.inputs) (c : Bool)
    (hc : stF n gs i b a = Stat.const c) (hn : ∀ c', stF n gs i b (n + 1 + p) ≠ Stat.const c') :
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ c ≠ fixBit g ∧
      ∃ w ∈ g.inputs, ∀ c', stF n gs i b w ≠ Stat.const c' := by
  have hw : ∃ w ∈ g.inputs, ∀ c', stF n gs i b w ≠ Stat.const c' := by
    by_contra hno
    obtain ⟨c', hc'⟩ := st_allconst n gs hcl i b p g hp (fun a' ha' => by
      by_contra h'
      exact hno ⟨a', ha', fun c' hc' => h' ⟨c', hc'⟩⟩)
    exact hn c' hc'
  refine ⟨?_, ?_, hw⟩
  · rcases hcl p g hp with ⟨_, j, _, hin⟩ | ⟨hop, _⟩
    · exfalso
      obtain ⟨w, hw1, hw2⟩ := hw
      have e1 : w = j := by rw [hin] at hw1; simpa using hw1
      have e2 : a = j := by rw [hin] at ha; simpa using ha
      exact hw2 c (by rw [e1, ← e2]; exact hc)
    · exact hop
  · intro e
    obtain ⟨c', hc'⟩ := const_read n gs hcl i b p g hp a ha (by rw [← e]; exact hc)
    exact hn c' hc'
theorem four_count (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p1 p2 p3 p4 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) (h4 : RC n gs i b p4) :
    (passG n gs i b).length + 4 ≤ gs.length := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have hcount := elim_count n (statAt n i b, []) gs (clean_nok _ gs hcl) {p1, p2, p3, p4} (by
    intro p hp
    have hR : RC n gs i b p := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> assumption
    obtain ⟨g, hg, a, ha, c, hc⟩ := hR
    refine ⟨g, hg, a, ha, ?_, c, hc⟩
    rw [hL]
    exact (hcl p g hg).lt a ha)
  have hcard : ({p1, p2, p3, p4} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_eq_three.2 ⟨p2, p3, p4, h23, h24, h34, rfl⟩]
  rw [hcard] at hcount
  simpa [passG] using hcount
def Red (n : ℕ) (gs : List Gate) (o : ℕ) : Prop :=
  ∃ (i : Fin (n + 1)) (b : Bool) (gs' : List Gate) (o' : ℕ), CleanL n gs' ∧
    gs'.length + 4 ≤ gs.length ∧ ∀ y : Fin n → Bool, vl gs' y o' = vl gs (ins i b y) o
structure Min (n : ℕ) (gs : List Gate) (o : ℕ) : Prop where
  hcl : CleanL (n + 1) gs
  hdep : ∀ (i : Fin (n + 1)) (u : Fin (n + 1) → Bool),
    vl gs (Function.update u i (!u i)) o ≠ vl gs u o
  hnc : ∀ (i : Fin (n + 1)) (b : Bool), ∃ y y' : Fin n → Bool,
    vl gs (ins i b y) o ≠ vl gs (ins i b y') o
  m1 : ∀ p g, gs[p]? = some g → ∀ c, ¬ ∀ u : Fin (n + 1) → Bool, vl gs u (n + 1 + p) = c
  m2 : ∀ p g, gs[p]? = some g → ∀ j, j < n + 1 + p →
    ¬ ∀ u : Fin (n + 1) → Bool, vl gs u (n + 1 + p) = vl gs u j
  nored : ¬ Red n gs o
section DeepSection2023
variable {n : ℕ} {gs : List Gate} {o : ℕ}
theorem Min.out (M : Min n gs o) (i : Fin (n + 1)) (b c : Bool) :
    stF n gs i b o ≠ Stat.const c := by
  intro h
  obtain ⟨y, y', hne⟩ := M.hnc i b
  exact hne ((st_val_const n gs M.hcl i b o c h y).trans
    (st_val_const n gs M.hcl i b o c h y').symm)
theorem Min.pass (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) :
    ∃ j, CleanL n (passG n gs i b) ∧
      ∀ y : Fin n → Bool, vl (passG n gs i b) y j = vl gs (ins i b y) o := by
  cases hst : stF n gs i b o with
  | const c => exact absurd hst (M.out i b c)
  | wire j =>
    refine ⟨j, ?_, fun y => (st_val_wire n gs M.hcl i b o j hst y).symm⟩
    exact clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) gs _ _
      (fun g hg => (clean_nok _ gs M.hcl g hg).1) (inv_at n i b _) (by intro p g hp; simp at hp)
theorem Min.nf4 (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) (p1 p2 p3 p4 : ℕ) (h12 : p1 ≠ p2)
    (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) (h4 : RC n gs i b p4) :
    False := by
  obtain ⟨j, hc, he⟩ := M.pass i b
  exact M.nored ⟨i, b, _, j, hc,
    four_count n gs M.hcl i b p1 p2 p3 p4 h12 h13 h14 h23 h24 h34 h1 h2 h3 h4, he⟩
theorem Min.ndup (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) (p1 p2 p3 : ℕ) (h12 : p1 ≠ p2)
    (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) (h1 : RC n gs i b p1) (h2 : RC n gs i b p2)
    (h3 : RC n gs i b p3) (p j q k : ℕ) (hq : stF n gs i b p = Stat.wire q) (hnq : n ≤ q)
    (hk : stF n gs i b j = Stat.wire k) (hkq : k < q)
    (heq : ∀ y : Fin n → Bool, vl gs (ins i b y) p = vl gs (ins i b y) j) : False := by
  obtain ⟨jo, hc, he⟩ := M.pass i b
  have h3c : (passG n gs i b).length + 3 ≤ gs.length :=
    three_count n gs M.hcl i b p1 p2 p3 h12 h13 h23 h1 h2 h3
  have hqv : q < n + (passG n gs i b).length := by
    have h := ((inv_stF n gs M.hcl i b (fun _ => false)).2 p).1
    rw [show (elim n gs (statAt n i b, [])).1.getD p (Stat.const false) = Stat.wire q from hq]
      at h
    exact h
  have heq1 : ∀ y : Fin n → Bool,
      vl (passG n gs i b) y (n + (q - n)) = vl (passG n gs i b) y k := by
    intro y
    rw [show n + (q - n) = q by omega, ← st_val_wire n gs M.hcl i b p q hq y,
      ← st_val_wire n gs M.hcl i b j k hk y]
    exact heq y
  obtain ⟨y, y', hne⟩ := M.hnc i b
  obtain ⟨gs2, o2, hc2, hl2, he2⟩ := drop_alias n (passG n gs i b) hc jo (q - n) k (by omega)
    (by omega) heq1 ⟨y, y', by rw [he y, he y']; exact hne⟩
  exact M.nored ⟨i, b, gs2, o2, hc2, by omega, fun y => by rw [he2 y, he y]⟩
theorem Min.reader (M : Min n gs o) (i : Fin (n + 1)) (B : ℕ → Prop) (hi : B i) (ho : ¬ B o) :
    ∃ p g, gs[p]? = some g ∧ ¬ B (n + 1 + p) ∧ ∃ a ∈ g.inputs, B a := by
  apply exists_reader (n + 1) i B hi gs o ho
  by_contra hns
  refine M.hdep i (fun _ => false) ?_
  exact (agree_wiresFrom (Function.update (fun _ => false) i (!false)) (fun _ => false) gs _ _ _
    (agree_inputs _ _)).2.2 o (by
      intro k hk
      have : k ≠ i := fun e => hns (e ▸ hk)
      simp [Function.update_of_ne this])
theorem Min.cb (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) (B : ℕ → Prop) (hi : B i)
    (hB : ∀ a, B a → IsC n gs i b a) :
    ∃ h1 h2, h1 ≠ h2 ∧ ¬ B (n + 1 + h1) ∧ ¬ B (n + 1 + h2) ∧ RC n gs i b h1 ∧ RC n gs i b h2 := by
  have ho : ¬ B o := fun h => by
    obtain ⟨c, hc⟩ := hB o h
    exact M.out i b c hc
  obtain ⟨h1, g1, hg1, hB1, a1, ha1, hBa1⟩ := M.reader i B hi ho
  have r1 : RC n gs i b h1 := ⟨g1, hg1, a1, ha1, hB a1 hBa1⟩
  by_cases hex : ∃ h2 g2, h2 ≠ h1 ∧ gs[h2]? = some g2 ∧ ¬ B (n + 1 + h2) ∧ ∃ a ∈ g2.inputs, B a
  · obtain ⟨h2, g2, hne, hg2, hB2, a2, ha2, hBa2⟩ := hex
    exact ⟨h1, h2, Ne.symm hne, hB1, hB2, r1, ⟨g2, hg2, a2, ha2, hB a2 hBa2⟩⟩
  by_cases hc1 : IsC n gs i b (n + 1 + h1)
  · obtain ⟨h2, g2, hg2, hB2, a2, ha2, hBa2⟩ := M.reader i (fun a => B a ∨ a = n + 1 + h1)
      (Or.inl hi) (fun h => h.elim ho (fun e => by
        obtain ⟨c, hc⟩ := hc1
        exact M.out i b c (by rw [e]; exact hc)))
    have hB2' : ¬ (B (n + 1 + h2) ∨ n + 1 + h2 = n + 1 + h1) := hB2
    have hBa2' : B a2 ∨ a2 = n + 1 + h1 := hBa2
    refine ⟨h1, h2, fun e => hB2' (Or.inr (by rw [e])), hB1, fun h => hB2' (Or.inl h), r1,
      g2, hg2, a2, ha2, ?_⟩
    rcases hBa2' with h | h
    · exact hB a2 h
    · rw [h]; exact hc1
  · exfalso
    obtain ⟨c1, hc1'⟩ := hB a1 hBa1
    obtain ⟨hop, _, w, hw, hwn⟩ := st_shape n gs M.hcl i b h1 g1 hg1 a1 ha1 c1 hc1'
      (fun c' h => hc1 ⟨c', h⟩)
    have hBw : ¬ B w := fun h => by
      obtain ⟨c, hc⟩ := hB w h
      exact hwn c hc
    have hwlt : w < n + 1 + h1 := (M.hcl h1 g1 hg1).lt w hw
    have hl1 : h1 < gs.length := (List.getElem?_eq_some_iff.1 hg1).1
    obtain ⟨u, hu⟩ := takes gs M.m1 w (by omega) (fixBit g1)
    apply M.hdep i u
    refine agree_B gs M.hcl _ _ B (o + 1) ?_ ?_ o (by omega) ho
    · intro j hj hBj
      rw [vl_input gs _ j hj, vl_input gs _ j hj]
      exact Function.update_of_ne
        (fun e => hBj (by rw [show j = (i : ℕ) from congrArg Fin.val e]; exact hi)) _ _
    · intro p g hp _ hBp hr hear
      obtain ⟨a, ha, hBa⟩ := hr
      have hp1 : p = h1 := by
        by_contra hne
        exact hex ⟨p, g, hne, hp, hBp, a, ha, hBa⟩
      rw [hp1] at hear ⊢
      rw [vl_abs gs M.hcl _ h1 g1 hg1 hop w hw (by rw [hear w hwlt hBw]; exact hu),
        vl_abs gs M.hcl u h1 g1 hg1 hop w hw hu]
theorem Min.one_const (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) (p q : ℕ) (hpq : p ≠ q)
    (gp gq : Gate) (hp : gs[p]? = some gp) (hq : gs[q]? = some gq)
    (cp : IsC n gs i b (n + 1 + p)) (cq : IsC n gs i b (n + 1 + q)) : False := by
  obtain ⟨h1, h2, h12, hB1, hB2, r1, r2⟩ := M.cb i b
    (fun a => a = (i : ℕ) ∨ a = n + 1 + p ∨ a = n + 1 + q) (Or.inl rfl) (by
      intro a ha
      rcases ha with e | e | e
      · rw [e]; exact ⟨b, stF_self n gs i b⟩
      · rw [e]; exact cp
      · rw [e]; exact cq)
  have hB1' : ¬ (n + 1 + h1 = (i : ℕ) ∨ n + 1 + h1 = n + 1 + p ∨ n + 1 + h1 = n + 1 + q) := hB1
  have hB2' : ¬ (n + 1 + h2 = (i : ℕ) ∨ n + 1 + h2 = n + 1 + p ∨ n + 1 + h2 = n + 1 + q) := hB2
  exact M.nf4 i b p q h1 h2 hpq (fun e => hB1' (Or.inr (Or.inl (by rw [e]))))
    (fun e => hB2' (Or.inr (Or.inl (by rw [e])))) (fun e => hB1' (Or.inr (Or.inr (by rw [e]))))
    (fun e => hB2' (Or.inr (Or.inr (by rw [e])))) h12
    (rc_of_const n gs M.hcl i b p gp hp cp) (rc_of_const n gs M.hcl i b q gq hq cq) r1 r2
theorem Min.reader_const (M : Min n gs o) (i : Fin (n + 1)) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (hr : (i : ℕ) ∈ g.inputs) : IsC n gs i (fixBit g) (n + 1 + p) :=
  const_read n gs M.hcl i _ p g hp i hr (stF_self n gs i _)
theorem Min.no_not (M : Min n gs o) (i : Fin (n + 1)) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hop : g.op = GateOp.not) (hr : (i : ℕ) ∈ g.inputs) : False := by
  have hin : g.inputs = [(i : ℕ)] := by
    rcases M.hcl p g hp with ⟨_, j, _, hin⟩ | ⟨h, _⟩
    · rw [hin] at hr
      have e : (i : ℕ) = j := by simpa using hr
      rw [hin, e]
    · rcases h with h | h <;> rw [hop] at h <;> cases h
  have hN : ∀ b, IsC n gs i b (n + 1 + p) := fun b =>
    st_allconst n gs M.hcl i b p g hp (fun a ha => by
      rw [hin] at ha
      have e : a = (i : ℕ) := by simpa using ha
      rw [e]; exact ⟨b, stF_self n gs i b⟩)
  have hNv : ∀ b, stF n gs i b (n + 1 + p) = Stat.const (!b) := by
    intro b
    obtain ⟨c, hc⟩ := hN b
    have h1 := st_val_const n gs M.hcl i b (n + 1 + p) c hc (fun _ => false)
    have h2 : vl gs (ins i b fun _ => false) (i : ℕ) = b := by
      rw [vl_input gs _ i i.isLt]; simp [ins]
    have h3 : c = !b := by
      rw [← h1, vl_gate gs M.hcl _ p g hp, hop, hin]
      simp [GateOp.eval, h2]
    rw [hc, h3]
  have ho : ¬ (o = (i : ℕ) ∨ o = n + 1 + p) := by
    intro h
    rcases h with e | e
    · exact M.out i false false (by rw [e]; exact stF_self n gs i false)
    · exact M.out i false _ (by rw [e]; exact hNv false)
  obtain ⟨q, gq, hq, hBq, a, ha, hBa⟩ :=
    M.reader i (fun a => a = (i : ℕ) ∨ a = n + 1 + p) (Or.inl rfl) ho
  have hBq' : ¬ (n + 1 + q = (i : ℕ) ∨ n + 1 + q = n + 1 + p) := hBq
  have hBa' : a = (i : ℕ) ∨ a = n + 1 + p := hBa
  have hpq : p ≠ q := fun e => hBq' (Or.inr (by rw [e]))
  have hcq : ∃ b, IsC n gs i b (n + 1 + q) := by
    rcases hBa' with e | e
    · exact ⟨fixBit gq, M.reader_const i q gq hq (e ▸ ha)⟩
    · refine ⟨!fixBit gq, const_read n gs M.hcl i _ q gq hq (n + 1 + p) (e ▸ ha) ?_⟩
      rw [hNv]; simp
  obtain ⟨b0, hb0⟩ := hcq
  exact M.one_const i b0 p q hpq g gq hp hq (hN b0) hb0
theorem Min.forced (M : Min n gs o) (X : Fin (n + 1)) (p q : ℕ) (gp : Gate)
    (hp : gs[p]? = some gp) (hXp : (X : ℕ) ∈ gp.inputs)
    (hR : ∀ p' g', gs[p']? = some g' → (X : ℕ) ∈ g'.inputs → p' = p ∨ p' = q)
    (hqo : o ≠ n + 1 + q) (u : Fin (n + 1) → Bool)
    (hq : vl gs (Function.update u X (!u X)) (n + 1 + q) = vl gs u (n + 1 + q) ∨
      ∀ (p' : ℕ) (g' : Gate), gs[p']? = some g' → (n + 1 + q) ∉ g'.inputs) :
    vl gs u (n + 1 + p) = u X := by
  by_contra hne
  have hX : vl gs u X = u X := vl_input gs u X X.isLt
  have hX' : vl gs (Function.update u X (!u X)) X = !u X := by
    rw [vl_input gs _ X X.isLt]; simp
  have key : vl gs (Function.update u X (!u X)) (n + 1 + p) = vl gs u (n + 1 + p) := by
    rcases M.hcl p gp hp with ⟨hopn, _⟩ | ⟨hop, j, k, _, _, hin⟩
    · exact (M.no_not X p gp hp hopn hXp).elim
    · have e1 : ∀ v : Fin (n + 1) → Bool,
          vl gs v (n + 1 + p) = gp.op.eval [vl gs v j, vl gs v k] := by
        intro v
        rw [vl_gate gs M.hcl v p gp hp, hin]
        rfl
      rw [e1 u] at hne
      rw [e1 u, e1 (Function.update u X (!u X))]
      have hjk : (X : ℕ) = j ∨ (X : ℕ) = k := by rw [hin] at hXp; simpa using hXp
      rcases hjk with e | e
      · rw [← e, hX] at hne
        rw [← e, hX', hX]
        revert hne
        generalize vl gs (Function.update u X (!u X)) k = w'
        generalize vl gs u k = w
        generalize u X = x
        rcases hop with hop | hop <;> rw [hop] <;> cases x <;> cases w <;> cases w' <;>
          simp [GateOp.eval]
      · rw [← e, hX] at hne
        rw [← e, hX', hX]
        revert hne
        generalize vl gs (Function.update u X (!u X)) j = w'
        generalize vl gs u j = w
        generalize u X = x
        rcases hop with hop | hop <;> rw [hop] <;> cases x <;> cases w <;> cases w' <;>
          simp [GateOp.eval]
  apply M.hdep X u
  refine agree_B gs M.hcl _ _ (fun a => a = (X : ℕ) ∨ a = n + 1 + q) (o + 1) ?_ ?_ o (by omega) ?_
  · intro j hj hBj
    have hBj' : ¬ (j = (X : ℕ) ∨ j = n + 1 + q) := hBj
    rw [vl_input gs _ j hj, vl_input gs _ j hj]
    exact Function.update_of_ne (fun e => hBj' (Or.inl (congrArg Fin.val e))) _ _
  · intro p' g' hp' _ hB' hr hear
    have hB'' : ¬ (n + 1 + p' = (X : ℕ) ∨ n + 1 + p' = n + 1 + q) := hB'
    obtain ⟨a, ha, hBa⟩ := hr
    have hBa' : a = (X : ℕ) ∨ a = n + 1 + q := hBa
    by_cases hx : (X : ℕ) ∈ g'.inputs
    · rcases hR p' g' hp' hx with e | e
      · rw [e]; exact key
      · exact absurd (Or.inr (by rw [e])) hB''
    · rcases hq with hq | hq
      · apply vl_congr gs M.hcl _ _ p' g' hp'
        intro a' ha'
        by_cases e1 : a' = n + 1 + q
        · rw [e1]; exact hq
        · exact hear a' ((M.hcl p' g' hp').lt a' ha')
            (fun hb => (hb : a' = (X : ℕ) ∨ a' = n + 1 + q).elim (fun e => hx (e ▸ ha')) e1)
      · rcases hBa' with e | e
        · exact absurd (e ▸ ha) hx
        · exact absurd (e ▸ ha) (hq p' g' hp')
  · exact fun (h : o = (X : ℕ) ∨ o = n + 1 + q) => h.elim
      (fun e => M.out X false false (by rw [e]; exact stF_self n gs X false)) hqo
theorem Min.block2 (M : Min n gs o) (Z : Fin (n + 1)) (B : ℕ → Prop) (hZ : B Z) (ho : ¬ B o)
    (u : Fin (n + 1) → Bool) (ha hb : ℕ) (ga gb : Gate) (hga : gs[ha]? = some ga)
    (hgb : gs[hb]? = some gb)
    (hout : ∀ p' g', gs[p']? = some g' → ¬ B (n + 1 + p') → (∃ a ∈ g'.inputs, B a) →
      p' = ha ∨ p' = hb)
    (hopa : ga.op = GateOp.and ∨ ga.op = GateOp.or) (w : ℕ) (hw : w ∈ ga.inputs) (hBw : ¬ B w)
    (hv : vl gs u w = fixBit ga)
    (hagree : ∀ a ∈ gb.inputs, B a → vl gs (Function.update u Z (!u Z)) a = vl gs u a) :
    False := by
  apply M.hdep Z u
  refine agree_B gs M.hcl _ _ B (o + 1) ?_ ?_ o (by omega) ho
  · intro j hj hBj
    rw [vl_input gs _ j hj, vl_input gs _ j hj]
    exact Function.update_of_ne
      (fun e => hBj (by rw [show j = (Z : ℕ) from congrArg Fin.val e]; exact hZ)) _ _
  · intro p' g' hp' _ hB' hr hear
    rcases hout p' g' hp' hB' hr with e | e
    · rw [e] at hear ⊢
      have hwlt : w < n + 1 + ha := (M.hcl ha ga hga).lt w hw
      rw [vl_abs gs M.hcl _ ha ga hga hopa w hw (by rw [hear w hwlt hBw]; exact hv),
        vl_abs gs M.hcl u ha ga hga hopa w hw hv]
    · rw [e] at hear ⊢
      apply vl_congr gs M.hcl _ _ hb gb hgb
      intro a haa
      by_cases hBa : B a
      · exact hagree a haa hBa
      · exact hear a ((M.hcl hb gb hgb).lt a haa) hBa
theorem Min.before (M : Min n gs o) (Z : Fin (n + 1)) (B : ℕ → Prop) (hZ : B Z)
    (u : Fin (n + 1) → Bool) (w : ℕ) (hBw : ¬ B w)
    (hne : vl gs (Function.update u Z (!u Z)) w ≠ vl gs u w) :
    ∃ p' g', gs[p']? = some g' ∧ n + 1 + p' ≤ w ∧ ¬ B (n + 1 + p') ∧ ∃ a ∈ g'.inputs, B a := by
  by_contra hno
  apply hne
  refine agree_B gs M.hcl _ _ B (w + 1) ?_ ?_ w (by omega) hBw
  · intro j hj hBj
    rw [vl_input gs _ j hj, vl_input gs _ j hj]
    exact Function.update_of_ne
      (fun e => hBj (by rw [show j = (Z : ℕ) from congrArg Fin.val e]; exact hZ)) _ _
  · intro p' g' hp' hlt hB' hr _
    exact (hno ⟨p', g', hp', by omega, hB', hr⟩).elim
theorem Min.second (M : Min n gs o) (X Y : Fin (n + 1)) (hXY : X ≠ Y) (pG : ℕ) (gG : Gate)
    (hG : gs[pG]? = some gG) (hop : gG.op = GateOp.and ∨ gG.op = GateOp.or)
    (hY : (Y : ℕ) ∈ gG.inputs) :
    ∃ r gr, r ≠ pG ∧ gs[r]? = some gr ∧ (X : ℕ) ∈ gr.inputs := by
  by_contra hno
  have hu : ∀ v : Fin (n + 1) → Bool, v Y = fixBit gG → vl gs v (n + 1 + pG) = fixBit gG :=
    fun v hv => vl_abs gs M.hcl v pG gG hG hop Y hY (by rw [vl_input gs v Y Y.isLt]; exact hv)
  apply M.hdep X (fun _ => fixBit gG)
  refine agree_B gs M.hcl _ _ (fun a => a = (X : ℕ)) (o + 1) ?_ ?_ o (by omega) ?_
  · intro j hj hBj
    have hBj' : ¬ (j = (X : ℕ)) := hBj
    rw [vl_input gs _ j hj, vl_input gs _ j hj]
    exact Function.update_of_ne (fun e => hBj' (congrArg Fin.val e)) _ _
  · intro p g hp _ _ hr _
    obtain ⟨a, ha, hBa⟩ := hr
    have hBa' : a = (X : ℕ) := hBa
    have hpG : p = pG := by
      by_contra hne
      exact hno ⟨p, g, hne, hp, hBa' ▸ ha⟩
    rw [hpG]
    rw [hu _ (by rw [Function.update_of_ne hXY.symm]), hu _ rfl]
  · exact fun (e : o = (X : ℕ)) => M.out X false false (by rw [e]; exact stF_self n gs X false)
theorem Min.side (M : Min n gs o) (X Y : Fin (n + 1)) (hXY : X ≠ Y) (pG : ℕ) (gG : Gate)
    (hG : gs[pG]? = some gG) (hop : gG.op = GateOp.and ∨ gG.op = GateOp.or)
    (hX : (X : ℕ) ∈ gG.inputs) (hY : (Y : ℕ) ∈ gG.inputs) :
    ∃ r gr, r ≠ pG ∧ gs[r]? = some gr ∧ (X : ℕ) ∈ gr.inputs ∧
      (∀ p' g', gs[p']? = some g' → (X : ℕ) ∈ g'.inputs → p' = r ∨ p' = pG) ∧
      IsC n gs X (!fixBit gG) (n + 1 + r) ∧ fixBit gr = !fixBit gG ∧
      (gr.op = GateOp.and ∨ gr.op = GateOp.or) ∧ (n + 1 + pG) ∉ gr.inputs := by
  have cG : IsC n gs X (fixBit gG) (n + 1 + pG) := M.reader_const X pG gG hG hX
  obtain ⟨r, gr, hrG, hr, hXr⟩ := M.second X Y hXY pG gG hG hop hY
  have ncr : ¬ IsC n gs X (fixBit gG) (n + 1 + r) :=
    fun h => M.one_const X _ pG r (Ne.symm hrG) gG gr hG hr cG h
  have cr := M.reader_const X r gr hr hXr
  have hfr : fixBit gr = !fixBit gG := by
    by_contra hne
    apply ncr
    have e : fixBit gr = fixBit gG := by
      revert hne
      cases fixBit gr <;> cases fixBit gG <;> simp
    rw [← e]; exact cr
  have cr' : IsC n gs X (!fixBit gG) (n + 1 + r) := by rw [← hfr]; exact cr
  refine ⟨r, gr, hrG, hr, hXr, ?_, cr', hfr, ?_, ?_⟩
  · intro p' g' hp' hx
    by_contra hne
    have h1 : p' ≠ r := fun e => hne (Or.inl e)
    have h2 : p' ≠ pG := fun e => hne (Or.inr e)
    have cp := M.reader_const X p' g' hp' hx
    by_cases e : fixBit g' = fixBit gG
    · rw [e] at cp
      exact M.one_const X _ pG p' (Ne.symm h2) gG g' hG hp' cG cp
    · have e' : fixBit g' = !fixBit gG := by
        revert e
        cases fixBit g' <;> cases fixBit gG <;> simp
      rw [e'] at cp
      exact M.one_const X _ r p' (Ne.symm h1) gr g' hr hp' cr' cp
  · rcases M.hcl r gr hr with ⟨hopn, _⟩ | ⟨h, _⟩
    · exact (M.no_not X r gr hr hopn hXr).elim
    · exact h
  · intro hGr
    obtain ⟨c0, hc0⟩ := cG
    obtain ⟨_, _, w, hw, hwn⟩ := st_shape n gs M.hcl X (fixBit gG) r gr hr (n + 1 + pG) hGr c0 hc0
      (fun c' h => ncr ⟨c', h⟩)
    rcases two_inputs (M.hcl r gr hr) (X : ℕ) (n + 1 + pG) w hXr hGr
      (by have := X.isLt; omega) hw with e | e
    · exact hwn _ (by rw [e]; exact stF_self n gs X _)
    · exact hwn c0 (by rw [e]; exact hc0)
theorem Min.pair_false (M : Min n gs o) (X Y : Fin (n + 1)) (hXY : X ≠ Y) (pG : ℕ) (gG : Gate)
    (hG : gs[pG]? = some gG) (hop : gG.op = GateOp.and ∨ gG.op = GateOp.or)
    (hX : (X : ℕ) ∈ gG.inputs) (hY : (Y : ℕ) ∈ gG.inputs) : False := by
  have hXYn : (X : ℕ) ≠ (Y : ℕ) := fun e => hXY (Fin.ext e)
  obtain ⟨r, gr, hrG, hr, hXr, hRX, crX, hfr, hopr, hGr⟩ := M.side X Y hXY pG gG hG hop hX hY
  obtain ⟨r', gr', hr'G, hr', hYr', hRY, _, _, _, hGr'⟩ :=
    M.side Y X hXY.symm pG gG hG hop hY hX
  have cGX : IsC n gs X (fixBit gG) (n + 1 + pG) := M.reader_const X pG gG hG hX
  have cGY : IsC n gs Y (fixBit gG) (n + 1 + pG) := M.reader_const Y pG gG hG hY
  have hoX : o ≠ (X : ℕ) := fun e => M.out X false false (by rw [e]; exact stF_self n gs X false)
  have hoY : o ≠ (Y : ℕ) := fun e => M.out Y false false (by rw [e]; exact stF_self n gs Y false)
  have hoG : o ≠ n + 1 + pG := fun e => by
    have ⟨c, hc⟩ := cGX
    exact M.out X _ c (by rw [e]; exact hc)
  have hor : o ≠ n + 1 + r := fun e => by
    have ⟨c, hc⟩ := crX
    exact M.out X _ c (by rw [e]; exact hc)
  have hGv : ∀ (Z : Fin (n + 1)) (v : Fin (n + 1) → Bool), (Z : ℕ) ∈ gG.inputs →
      v Z = fixBit gG → vl gs v (n + 1 + pG) = fixBit gG :=
    fun Z v hZ hv => vl_abs gs M.hcl v pG gG hG hop Z hZ (by rw [vl_input gs v Z Z.isLt]; exact hv)
  have hrX : ∀ v : Fin (n + 1) → Bool, v X = fixBit gr → vl gs v (n + 1 + r) = fixBit gr :=
    fun v hv => vl_abs gs M.hcl v r gr hr hopr X hXr (by rw [vl_input gs v X X.isLt]; exact hv)
  have hGin : ∀ w ∈ gG.inputs, w = (X : ℕ) ∨ w = (Y : ℕ) :=
    fun w hw => two_inputs (M.hcl pG gG hG) X Y w hX hY hXYn hw
  have fX : ∀ u : Fin (n + 1) → Bool, u Y = fixBit gG → vl gs u (n + 1 + r) = u X := fun u hu =>
    M.forced X r pG gr hr hXr hRX hoG u (Or.inl (by
      rw [hGv Y _ hY (by rw [Function.update_of_ne hXY.symm]; exact hu), hGv Y u hY hu]))
  have hex1 : ∃ (h1 : ℕ) (g1 : Gate), gs[h1]? = some g1 ∧ (n + 1 + pG) ∈ g1.inputs := by
    by_contra hno
    refine M.m2 r gr hr X (by have := X.isLt; omega) (fun u => ?_)
    rw [vl_input gs u X X.isLt]
    exact M.forced X r pG gr hr hXr hRX hoG u
      (Or.inr (fun p' g' hp' hin => hno ⟨p', g', hp', hin⟩))
  obtain ⟨h1, g1, hg1, hGh1⟩ := hex1
  have h1G : h1 ≠ pG := fun e => by
    have := (M.hcl h1 g1 hg1).lt _ hGh1
    omega
  have h1r : h1 ≠ r := fun e => hGr (gate_eq hg1 hr e ▸ hGh1)
  have h1r' : h1 ≠ r' := fun e => hGr' (gate_eq hg1 hr' e ▸ hGh1)
  by_cases hrr : r = r'
  swap
  · by_cases hrc : RC n gs Y (fixBit gG) r
    · exact M.nf4 Y (fixBit gG) pG r' h1 r (Ne.symm hr'G) (Ne.symm h1G) (Ne.symm hrG)
        (Ne.symm h1r') (Ne.symm hrr) h1r ⟨gG, hG, Y, hY, _, stF_self n gs Y _⟩
        ⟨gr', hr', Y, hYr', _, stF_self n gs Y _⟩ ⟨g1, hg1, _, hGh1, cGY⟩ hrc
    · obtain ⟨q, hnq, hq⟩ := st_fresh n gs M.hcl Y (fixBit gG) r gr hr
        (fun a ha c hc => hrc ⟨gr, hr, a, ha, c, hc⟩)
      obtain ⟨k, hk, hkX⟩ := st_other n gs Y (fixBit gG) X hXY
      refine M.ndup Y (fixBit gG) pG r' h1 (Ne.symm hr'G) (Ne.symm h1G) (Ne.symm h1r')
        ⟨gG, hG, Y, hY, _, stF_self n gs Y _⟩ ⟨gr', hr', Y, hYr', _, stF_self n gs Y _⟩
        ⟨g1, hg1, _, hGh1, cGY⟩ (n + 1 + r) X q k hq hnq hkX (by omega) (fun y => ?_)
      rw [vl_input gs _ X X.isLt]
      exact fX _ (by simp [ins])
  · have hRY' : ∀ p' g', gs[p']? = some g' → (Y : ℕ) ∈ g'.inputs → p' = r ∨ p' = pG := by
      intro p' g' hp' hy
      rw [hrr]; exact hRY p' g' hp' hy
    have hex2 : ∃ (h2 : ℕ) (g2 : Gate), gs[h2]? = some g2 ∧ (n + 1 + r) ∈ g2.inputs := by
      by_contra hno
      refine M.m2 pG gG hG X (by have := X.isLt; omega) (fun u => ?_)
      rw [vl_input gs u X X.isLt]
      exact M.forced X pG r gG hG hX (fun p' g' hp' hx => (hRX p' g' hp' hx).symm) hor u
        (Or.inr (fun p' g' hp' hin => hno ⟨p', g', hp', hin⟩))
    obtain ⟨h2, g2, hg2, hrh2⟩ := hex2
    have hrG' : (n + 1 + r) ∉ gG.inputs := fun h => by
      rcases hGin _ h with e | e
      · have := X.isLt; omega
      · have := Y.isLt; omega
    have h2r : h2 ≠ r := fun e => by
      have := (M.hcl h2 g2 hg2).lt _ hrh2
      omega
    have h2G : h2 ≠ pG := fun e => hrG' (gate_eq hg2 hG e ▸ hrh2)
    have h1u : ∀ p' g', gs[p']? = some g' → (n + 1 + pG) ∈ g'.inputs → p' = h1 := by
      intro p' g' hp' hin
      by_contra hne
      have e1 : p' ≠ pG := fun e => by
        have := (M.hcl p' g' hp').lt _ hin
        omega
      have e2 : p' ≠ r := fun e => hGr (gate_eq hp' hr e ▸ hin)
      exact M.nf4 X (fixBit gG) pG r h1 p' (Ne.symm hrG) (Ne.symm h1G) (Ne.symm e1)
        (Ne.symm h1r) (Ne.symm e2) (Ne.symm hne) ⟨gG, hG, X, hX, _, stF_self n gs X _⟩
        ⟨gr, hr, X, hXr, _, stF_self n gs X _⟩ ⟨g1, hg1, _, hGh1, cGX⟩ ⟨g', hp', _, hin, cGX⟩
    have h2u : ∀ p' g', gs[p']? = some g' → (n + 1 + r) ∈ g'.inputs → p' = h2 := by
      intro p' g' hp' hin
      by_contra hne
      have e1 : p' ≠ pG := fun e => hrG' (gate_eq hp' hG e ▸ hin)
      have e2 : p' ≠ r := fun e => by
        have := (M.hcl p' g' hp').lt _ hin
        omega
      exact M.nf4 X (!fixBit gG) pG r h2 p' (Ne.symm hrG) (Ne.symm h2G) (Ne.symm e1)
        (Ne.symm h2r) (Ne.symm e2) (Ne.symm hne) ⟨gG, hG, X, hX, _, stF_self n gs X _⟩
        ⟨gr, hr, X, hXr, _, stF_self n gs X _⟩ ⟨g2, hg2, _, hrh2, crX⟩ ⟨g', hp', _, hin, crX⟩
    have n1X : ¬ IsC n gs X (fixBit gG) (n + 1 + h1) :=
      fun h => M.one_const X _ pG h1 (Ne.symm h1G) gG g1 hG hg1 cGX h
    have n2X : ¬ IsC n gs X (!fixBit gG) (n + 1 + h2) :=
      fun h => M.one_const X _ r h2 (Ne.symm h2r) gr g2 hr hg2 crX h
    have ⟨cg, hcg⟩ := cGX
    have ⟨cr, hcr⟩ := crX
    obtain ⟨hop1, hf1, w1, hw1, hw1n⟩ := st_shape n gs M.hcl X (fixBit gG) h1 g1 hg1 _ hGh1 cg hcg
      (fun c' h => n1X ⟨c', h⟩)
    obtain ⟨hop2, hf2, w2, hw2, hw2n⟩ := st_shape n gs M.hcl X (!fixBit gG) h2 g2 hg2 _ hrh2 cr
      hcr (fun c' h => n2X ⟨c', h⟩)
    have hcgv : cg = fixBit gG := by
      have h := st_val_const n gs M.hcl X (fixBit gG) (n + 1 + pG) cg hcg (fun _ => false)
      rw [hGv X _ hX (by simp [ins])] at h
      exact h.symm
    have hcrv : cr = fixBit gr := by
      have h := st_val_const n gs M.hcl X (!fixBit gG) (n + 1 + r) cr hcr (fun _ => false)
      rw [hrX _ (by simp [ins, hfr])] at h
      exact h.symm
    have f1 : fixBit g1 = !fixBit gG := by
      rw [hcgv] at hf1
      revert hf1
      cases fixBit g1 <;> cases fixBit gG <;> simp
    have f2 : fixBit g2 = fixBit gG := by
      rw [hcrv, hfr] at hf2
      revert hf2
      cases fixBit g2 <;> cases fixBit gG <;> simp
    have h12 : h1 ≠ h2 := fun e => by
      have e' : g1 = g2 := gate_eq hg1 hg2 e
      rw [e', f2] at f1
      revert f1
      cases fixBit gG <;> simp
    have hr1 : (n + 1 + r) ∉ g1.inputs := fun h => h12 (h2u h1 g1 hg1 h)
    have hG2 : (n + 1 + pG) ∉ g2.inputs := fun h => h12 (h1u h2 g2 hg2 h).symm
    have hX1 : (X : ℕ) ∉ g1.inputs := fun h => (hRX h1 g1 hg1 h).elim h1r h1G
    have hY1 : (Y : ℕ) ∉ g1.inputs := fun h => (hRY' h1 g1 hg1 h).elim h1r h1G
    have hX2 : (X : ℕ) ∉ g2.inputs := fun h => (hRX h2 g2 hg2 h).elim h2r h2G
    have hY2 : (Y : ℕ) ∉ g2.inputs := fun h => (hRY' h2 g2 hg2 h).elim h2r h2G
    have hBw1X : ¬ (w1 = (X : ℕ) ∨ w1 = n + 1 + pG ∨ w1 = n + 1 + r) := by
      intro h
      rcases h with e | e | e
      · exact hX1 (e ▸ hw1)
      · exact hw1n cg (by rw [e]; exact hcg)
      · exact hr1 (e ▸ hw1)
    have hBw1Y : ¬ (w1 = (Y : ℕ) ∨ w1 = n + 1 + pG ∨ w1 = n + 1 + r) := by
      intro h
      rcases h with e | e | e
      · exact hY1 (e ▸ hw1)
      · exact hw1n cg (by rw [e]; exact hcg)
      · exact hr1 (e ▸ hw1)
    have hBw2X : ¬ (w2 = (X : ℕ) ∨ w2 = n + 1 + pG ∨ w2 = n + 1 + r) := by
      intro h
      rcases h with e | e | e
      · exact hX2 (e ▸ hw2)
      · exact hG2 (e ▸ hw2)
      · exact hw2n cr (by rw [e]; exact hcr)
    have hBw2Y : ¬ (w2 = (Y : ℕ) ∨ w2 = n + 1 + pG ∨ w2 = n + 1 + r) := by
      intro h
      rcases h with e | e | e
      · exact hY2 (e ▸ hw2)
      · exact hG2 (e ▸ hw2)
      · exact hw2n cr (by rw [e]; exact hcr)
    have hout : ∀ (Z : Fin (n + 1)),
        (∀ p' g', gs[p']? = some g' → (Z : ℕ) ∈ g'.inputs → p' = r ∨ p' = pG) →
        ∀ p' g', gs[p']? = some g' →
          ¬ (n + 1 + p' = (Z : ℕ) ∨ n + 1 + p' = n + 1 + pG ∨ n + 1 + p' = n + 1 + r) →
          (∃ a ∈ g'.inputs, a = (Z : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) →
          p' = h1 ∨ p' = h2 := by
      intro Z hRZ p' g' hp' hB hr
      obtain ⟨a, ha, hBa⟩ := hr
      rcases hBa with e | e | e
      · exfalso
        rcases hRZ p' g' hp' (e ▸ ha) with e' | e'
        · exact hB (Or.inr (Or.inr (by rw [e'])))
        · exact hB (Or.inr (Or.inl (by rw [e'])))
      · exact Or.inl (h1u p' g' hp' (e ▸ ha))
      · exact Or.inr (h2u p' g' hp' (e ▸ ha))
    have hoBY : ¬ (o = (Y : ℕ) ∨ o = n + 1 + pG ∨ o = n + 1 + r) := by
      intro h
      rcases h with e | e | e
      · exact hoY e
      · exact hoG e
      · exact hor e
    have A2 : ∀ u : Fin (n + 1) → Bool, vl gs u w2 = fixBit gG → u X = fixBit gG → False := by
      intro u hv hx
      refine M.block2 Y (fun a => a = (Y : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) (Or.inl rfl)
        hoBY u h2 h1 g2 g1 hg2 hg1 (fun p' g' hp' hB hr => (hout Y hRY' p' g' hp' hB hr).symm)
        hop2 w2 hw2 hBw2Y (by rw [f2]; exact hv) ?_
      intro a ha hBa
      rcases (hBa : a = (Y : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) with e | e | e
      · exact absurd (e ▸ ha) hY1
      · rw [e, hGv X _ hX (by rw [Function.update_of_ne hXY]; exact hx), hGv X u hX hx]
      · exact absurd (e ▸ ha) hr1
    have A4 : ∀ u : Fin (n + 1) → Bool, vl gs u w1 = !fixBit gG → u X = !fixBit gG → False := by
      intro u hv hx
      refine M.block2 Y (fun a => a = (Y : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) (Or.inl rfl)
        hoBY u h1 h2 g1 g2 hg1 hg2 (hout Y hRY') hop1 w1 hw1 hBw1Y (by rw [f1]; exact hv) ?_
      intro a ha hBa
      rcases (hBa : a = (Y : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) with e | e | e
      · exact absurd (e ▸ ha) hY2
      · exact absurd (e ▸ ha) hG2
      · rw [e, hrX _ (by rw [Function.update_of_ne hXY, hfr]; exact hx),
          hrX u (by rw [hfr]; exact hx)]
    have hl1 : h1 < gs.length := (List.getElem?_eq_some_iff.1 hg1).1
    have hl2 : h2 < gs.length := (List.getElem?_eq_some_iff.1 hg2).1
    have hw1lt := (M.hcl h1 g1 hg1).lt w1 hw1
    have hw2lt := (M.hcl h2 g2 hg2).lt w2 hw2
    have lt12 : h1 < h2 := by
      obtain ⟨u, hu⟩ := takes gs M.m1 w2 (by omega) (fixBit gG)
      have hx : u X = !fixBit gG := by
        have h := A2 u hu
        revert h
        cases u X <;> cases fixBit gG <;> simp
      have hne : vl gs (Function.update u X (!u X)) w2 ≠ vl gs u w2 := fun e =>
        A2 _ (by rw [e]; exact hu) (by simp [hx])
      obtain ⟨p', g', hp', hle, hB', hr'⟩ := M.before X
        (fun a => a = (X : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) (Or.inl rfl) u w2 hBw2X hne
      rcases hout X hRX p' g' hp' hB' hr' with e | e
      · rw [e] at hle; omega
      · rw [e] at hle; omega
    have lt21 : h2 < h1 := by
      obtain ⟨u, hu⟩ := takes gs M.m1 w1 (by omega) (!fixBit gG)
      have hx : u X = fixBit gG := by
        have h := A4 u hu
        revert h
        cases u X <;> cases fixBit gG <;> simp
      have hne : vl gs (Function.update u X (!u X)) w1 ≠ vl gs u w1 := fun e =>
        A4 _ (by rw [e]; exact hu) (by simp [hx])
      obtain ⟨p', g', hp', hle, hB', hr'⟩ := M.before X
        (fun a => a = (X : ℕ) ∨ a = n + 1 + pG ∨ a = n + 1 + r) (Or.inl rfl) u w1 hBw1X hne
      rcases hout X hRX p' g' hp' hB' hr' with e | e
      · rw [e] at hle; omega
      · rw [e] at hle; omega
    omega
theorem Min.contra (M : Min n gs o) : False := by
  have hg0 : ∃ g0, gs[0]? = some g0 := by
    cases hgs : gs with
    | nil =>
      exfalso
      obtain ⟨p, g, hp, _⟩ := M.reader 0 (fun a => a = ((0 : Fin (n + 1)) : ℕ)) rfl
        (fun (e : o = ((0 : Fin (n + 1)) : ℕ)) =>
          M.out 0 false false (by rw [e]; exact stF_self n gs 0 false))
      rw [hgs] at hp
      simp at hp
    | cons g _ => exact ⟨g, rfl⟩
  obtain ⟨g0, h0⟩ := hg0
  rcases M.hcl 0 g0 h0 with ⟨hop, j, hj, hin⟩ | ⟨hop, j, k, hj, hk, hin⟩
  · exact M.no_not ⟨j, by omega⟩ 0 g0 h0 hop (by rw [hin]; simp)
  · by_cases hjk : j = k
    · refine M.m2 0 g0 h0 j (by omega) (fun u => ?_)
      rw [vl_gate gs M.hcl u 0 g0 h0, hin, hjk]
      rcases hop with h | h <;> rw [h] <;> simp [GateOp.eval]
    · exact M.pair_false ⟨j, by omega⟩ ⟨k, by omega⟩ (fun e => hjk (congrArg Fin.val e)) 0 g0 h0
        hop (by rw [hin]; simp) (by rw [hin]; simp)
end DeepSection2023
theorem par_lower4 : ∀ (n : ℕ) (c : Bool) (s : ℕ),
    HasClean (n + 1) (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) c) s → 4 * n ≤ s := by
  intro n
  induction n with
  | zero => intro c s _; omega
  | succ n ih =>
    intro c s h
    classical
    have hex : ∃ t, HasClean (n + 1 + 1)
        (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) t := ⟨s, h⟩
    obtain ⟨gs, o, hcl, hsz, hev⟩ := Nat.find_spec hex
    have hfs : Nat.find hex ≤ s := Nat.find_min' hex h
    have hev' : ∀ x : Fin (n + 1 + 1) → Bool, vl gs x o = xor (par (n + 1 + 1) x) c := hev
    have hmin : ∀ (gs' : List Gate) (o' : ℕ), CleanL (n + 1 + 1) gs' →
        (∀ x : Fin (n + 1 + 1) → Bool, vl gs' x o' = xor (par (n + 1 + 1) x) c) →
        gs.length ≤ gs'.length := by
      intro gs' o' hc' he'
      by_contra hlt
      exact Nat.find_min hex (m := gs'.length) (by omega) ⟨gs', o', hc', le_refl _, he'⟩
    suffices 4 * (n + 1) ≤ gs.length by omega
    by_contra hsmall
    have hncf : ∃ y y' : Fin (n + 1 + 1) → Bool, vl gs y o ≠ vl gs y' o := by
      refine ⟨Fin.snoc (fun _ => false) false, Fin.snoc (fun _ => false) true, ?_⟩
      rw [hev', hev', par_snoc, par_snoc]
      cases par (n + 1) (fun _ => false) <;> cases c <;> simp
    have M : Min (n + 1) gs o :=
      { hcl := hcl
        hdep := by
          intro i u
          rw [hev', hev', par_flip]
          cases par (n + 1 + 1) u <;> cases c <;> simp
        hnc := by
          intro i b
          refine ⟨Fin.snoc (fun _ => false) false, Fin.snoc (fun _ => false) true, ?_⟩
          rw [hev', hev', par_insertNth, par_insertNth, par_snoc, par_snoc]
          cases par n (fun _ => false) <;> cases b <;> cases c <;> simp
        m1 := by
          intro p g hp c' hall
          have hpl : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
          obtain ⟨gs', o', hc', hl', he'⟩ := drop_const (n + 1 + 1) gs hcl o p c' hpl hall hncf
          have := hmin gs' o' hc' (fun x => by rw [he' x]; exact hev' x)
          omega
        m2 := by
          intro p g hp j hj hall
          have hpl : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
          obtain ⟨gs', o', hc', hl', he'⟩ :=
            drop_alias (n + 1 + 1) gs hcl o p j hpl hj hall hncf
          have := hmin gs' o' hc' (fun x => by rw [he' x]; exact hev' x)
          omega
        nored := by
          rintro ⟨i, b, gs', o', hc', hl', he'⟩
          have h' : HasClean (n + 1)
              (fun y : Fin (n + 1) → Bool => xor (par (n + 1) y) (xor b c)) gs'.length :=
            ⟨gs', o', hc', le_refl _, fun y => by
              show vl gs' y o' = _
              rw [he' y, hev', par_insertNth, Bool.xor_assoc]⟩
          have := ih _ _ h'
          omega }
    exact M.contra
theorem parity_lower4 : ∀ (n s : ℕ),
    HasCircuitSize n (fun x : Fin n → Bool =>
      decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)) s →
    4 * (n - 1) ≤ s := by
  intro n s h
  cases n with
  | zero => omega
  | succ n =>
    have e : (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false)
        = fun x : Fin (n + 1) → Bool =>
          decide ((Finset.univ.filter fun i : Fin (n + 1) => x i = true).card % 2 = 1) := by
      funext x
      simp [par]
    have h' : HasCircuitSize (n + 1)
        (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) s := by
      rw [e]; exact h
    have hnc : ∃ y y' : Fin (n + 1) → Bool,
        (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) y
          ≠ (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) y' := by
      refine ⟨Fin.snoc (fun _ => false) false, Fin.snoc (fun _ => false) true, ?_⟩
      simp only [par_snoc]
      simp
    have := par_lower4 n false s (clean_of (n + 1) _ s hnc h')
    omega
end Maj.Helpers
namespace Maj.Helpers.PermInputs
open PEqualNP.MetaComplexity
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
theorem snoc_swap (n : ℕ) (p : Fin (n + 1)) (x : Fin (n + 1) → Bool) (b : Bool) :
    (Fin.snoc (fun j : Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
        Fin (n + 1) → Bool) ∘ (Equiv.swap p (Fin.last n))
      = Function.update x p b := by
  funext j
  simp only [Function.comp_apply]
  by_cases hj : j = p
  · subst hj
    rw [Equiv.swap_apply_left, Fin.snoc_last, Function.update_self]
  · have hl : Equiv.swap p (Fin.last n) j ≠ Fin.last n := by
      intro e
      apply hj
      have := congrArg (Equiv.swap p (Fin.last n)) e
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    obtain ⟨t, ht⟩ := Fin.exists_castSucc_eq.2 hl
    rw [← ht, Fin.snoc_castSucc, ht, Equiv.swap_apply_self, Function.update_of_ne hj]
theorem gate_elim_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s' := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) s := relabel_size (⇑σ) f s h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by
      simp [hσ, Equiv.swap_apply_right]
    rw [this]
    exact hx0
  have hnc' : ∀ b : Bool, ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    intro b
    obtain ⟨x, y, hxy⟩ := hnc b
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  obtain ⟨b, s', hs, h'⟩ := gate_elim_two n _ s hdep' hnc' hg
  refine ⟨b, s', hs, ?_⟩
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s' h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''
theorem fix_many {N : ℕ} (T : Finset (Fin N)) (hT : T.Nonempty) :
    ∀ (L : List (Fin N)) (f : (Fin N → Bool) → Bool), L.Nodup → (∀ p ∈ L, p ∉ T) →
    (∀ (a : Fin N → Bool) (pre post : List (Fin N)) (p : Fin N), L = pre ++ p :: post →
      ∃ x : Fin N → Bool, (∀ q ∈ pre, x q = a q) ∧ f (Function.update x p (!x p)) ≠ f x) →
    (∀ (a : Fin N → Bool), ∀ i ∈ T, ∃ x : Fin N → Bool, (∀ q ∈ L, x q = a q) ∧
      f (Function.update x i (!x i)) ≠ f x) →
    ∀ s : ℕ, HasCircuitSize N f s → T.card + 2 * L.length ≤ s + 1 := by
  obtain ⟨i0, hi0⟩ := hT
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := i0.2; omega⟩
  intro L
  induction L with
  | nil =>
    intro f _ _ _ hC s h
    have := dep_lower_set (n + 1) f T (fun i hi => by
      obtain ⟨x, _, hx⟩ := hC (fun _ => false) i hi
      exact ⟨x, hx⟩) s h
    simpa using this
  | cons p L ih =>
    intro f hnd hdis hA hC s h
    have hpL : p ∉ L := (List.nodup_cons.1 hnd).1
    have hpT : p ∉ T := hdis p List.mem_cons_self
    have hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x := by
      obtain ⟨x, _, hx⟩ := hA (fun _ => false) [] L p rfl
      exact ⟨x, hx⟩
    have hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
        f (Function.update x p b) ≠ f (Function.update y p b) := by
      intro b
      obtain ⟨x, hxa, hx⟩ := hC (fun _ => b) i0 hi0
      have hxp : x p = b := hxa p List.mem_cons_self
      have hi0p : i0 ≠ p := fun e => hpT (e ▸ hi0)
      refine ⟨Function.update x i0 (!x i0), x, ?_⟩
      have e1 : Function.update (Function.update x i0 (!x i0)) p b
          = Function.update x i0 (!x i0) :=
        Function.update_eq_self_iff.2 (by rw [Function.update_of_ne (Ne.symm hi0p), hxp])
      have e2 : Function.update x p b = x := Function.update_eq_self_iff.2 hxp.symm
      rw [e1, e2]
      exact hx
    obtain ⟨b, s', hs, h'⟩ := gate_elim_at n f p s hdep hnc h
    have := ih (fun x => f (Function.update x p b)) (List.nodup_cons.1 hnd).2
      (fun q hq => hdis q (List.mem_cons_of_mem _ hq)) ?_ ?_ s' h'
    · simp only [List.length_cons]; omega
    · intro a pre post p' hL
      obtain ⟨x, hxa, hx⟩ := hA (Function.update a p b) (p :: pre) post p' (by rw [hL]; rfl)
      have hxp : x p = b := by
        rw [hxa p List.mem_cons_self, Function.update_self]
      have hp' : p' ≠ p := by
        intro e; apply hpL; rw [← e, hL]; simp
      refine ⟨x, fun q hq => ?_, ?_⟩
      · have hqp : q ≠ p := by
          intro e; apply hpL; rw [← e, hL]; simp [hq]
        rw [hxa q (List.mem_cons_of_mem _ hq), Function.update_of_ne hqp]
      · have e1 : Function.update (Function.update x p' (!x p')) p b
            = Function.update x p' (!x p') :=
          Function.update_eq_self_iff.2 (by rw [Function.update_of_ne (Ne.symm hp'), hxp])
        have e2 : Function.update x p b = x := Function.update_eq_self_iff.2 hxp.symm
        show f _ ≠ f _
        rw [e1, e2]
        exact hx
    · intro a i hi
      obtain ⟨x, hxa, hx⟩ := hC (Function.update a p b) i hi
      have hxp : x p = b := by
        rw [hxa p List.mem_cons_self, Function.update_self]
      have hip : i ≠ p := fun e => hpT (e ▸ hi)
      refine ⟨x, fun q hq => ?_, ?_⟩
      · have hqp : q ≠ p := fun e => hpL (e ▸ hq)
        rw [hxa q (List.mem_cons_of_mem _ hq), Function.update_of_ne hqp]
      · have e1 : Function.update (Function.update x i (!x i)) p b
            = Function.update x i (!x i) :=
          Function.update_eq_self_iff.2 (by rw [Function.update_of_ne (Ne.symm hip), hxp])
        have e2 : Function.update x p b = x := Function.update_eq_self_iff.2 hxp.symm
        show f _ ≠ f _
        rw [e1, e2]
        exact hx
end Maj.Helpers.PermInputs
namespace Maj.Helpers.Forest
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_136262.Maj.Helpers.PermInputs
theorem one_gate_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (b : Bool)
    (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) (s + 1) := relabel_size (⇑σ) f _ h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by
      simp [hσ, Equiv.swap_apply_right]
    rw [this]
    exact hx0
  have hnc' : ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    obtain ⟨x, y, hxy⟩ := hnc
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  have h' := PEqualNP.Outside.L_meta_136262.Maj.Helpers.gate_elim n _ b s hdep' hnc' hg
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''
end Maj.Helpers.Forest
namespace Maj.Helpers.Readers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136262.Maj.Helpers
open PEqualNP.Outside.L_meta_136262.Maj.Helpers.PermInputs
def Dep {m : ℕ} (f : (Fin m → Bool) → Bool) (p : Fin m) : Prop :=
  ∃ x : Fin m → Bool, f (Function.update x p (!x p)) ≠ f x
abbrev set2 {m : ℕ} (x : Fin m → Bool) (p : Fin m) (a : Bool) (q : Fin m) (b : Bool) :
    Fin m → Bool :=
  Function.update (Function.update x p a) q b
def PairFunnel {m : ℕ} (f : (Fin m → Bool) → Bool) (p q : Fin m) : Prop :=
  ∃ a b : Bool, ∀ x : Fin m → Bool,
    f (set2 x p (!a) q b) = f (set2 x p a q (!b)) ∧
    f (set2 x p a q (!b)) = f (set2 x p (!a) q (!b))
def Drop {m : ℕ} (f : (Fin m → Bool) → Bool) (y : Fin m) (b : Bool) (k s : ℕ) : Prop :=
  ∃ s' : ℕ, s' + k ≤ s ∧ HasCircuitSize m (fun x => f (Function.update x y b)) s'
def Pays {m : ℕ} (f : (Fin m → Bool) → Bool) (y : Fin m) (s : ℕ) : Prop :=
  (Drop f y false 3 s ∧ Drop f y true 3 s) ∨ (Drop f y false 4 s ∧ Drop f y true 2 s) ∨
    (Drop f y false 2 s ∧ Drop f y true 4 s)
def RestrNC {m : ℕ} (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ p : Fin m, Dep f p → ∀ b : Bool, ∃ x y : Fin m → Bool,
    f (Function.update x p b) ≠ f (Function.update y p b)
def NoFunnel {m : ℕ} (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ p q : Fin m, p ≠ q → Dep f p → Dep f q → ¬ PairFunnel f p q
structure Least (m : ℕ) (f : (Fin m → Bool) → Bool) (gs : List Gate) (o : ℕ) : Prop where
  hcl : CleanL m gs
  hev : ∀ x : Fin m → Bool, vl gs x o = f x
  hmin : ∀ (gs' : List Gate) (o' : ℕ), CleanL m gs' → (∀ x : Fin m → Bool, vl gs' x o' = f x) →
    gs.length ≤ gs'.length
def Reads (gs : List Gate) (p w : ℕ) : Prop := ∃ g, gs[p]? = some g ∧ w ∈ g.inputs
theorem dep_nc {m : ℕ} {f : (Fin m → Bool) → Bool} {p : Fin m} (h : Dep f p) :
    ∃ x y : Fin m → Bool, f x ≠ f y := by
  obtain ⟨x, hx⟩ := h
  exact ⟨_, _, hx⟩
theorem Drop.mono {m : ℕ} {f : (Fin m → Bool) → Bool} {y : Fin m} {b : Bool} {k s k' s' : ℕ}
    (h : Drop f y b k s) (hk : k' ≤ k) (hs : s ≤ s') : Drop f y b k' s' := by
  obtain ⟨t, ht, hc⟩ := h
  exact ⟨t, by omega, hc⟩
theorem has_of_clean (k : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL k gs) :
    HasCircuitSize k (fun y => vl gs y o) gs.length := by
  refine ⟨⟨gs, o⟩, ?_, le_refl _, fun y => rfl⟩
  intro g hg
  exact (clean_nok k gs hcl g hg).1
theorem reads_lt {k : ℕ} {gs : List Gate} (hcl : CleanL k gs) {q w : ℕ} (h : Reads gs q w) :
    w < k + q := by
  obtain ⟨g, hg, hw⟩ := h
  exact (hcl q g hg).lt w hw
theorem reads_len {gs : List Gate} {q w : ℕ} (h : Reads gs q w) : q < gs.length := by
  obtain ⟨g, hg, _⟩ := h
  exact (List.getElem?_eq_some_iff.1 hg).1
theorem vl_beyond {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (w : ℕ) (h : k + gs.length ≤ w) :
    vl gs u w = false := by
  unfold vl
  exact List.getD_eq_default _ _ (by rw [length_wiresFrom]; simp; omega)
theorem vl_not {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (q : ℕ) (g : Gate)
    (hq : gs[q]? = some g) (j : ℕ) (hop : g.op = GateOp.not) (hin : g.inputs = [j]) :
    vl gs u (k + q) = !vl gs u j := by
  rw [vl_gate gs hcl u q g hq, hop, hin]
  rfl
theorem exists_least (m : ℕ) (f : (Fin m → Bool) → Bool) (s : ℕ)
    (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (h : HasCircuitSize m f s) :
    ∃ (gs : List Gate) (o : ℕ), Least m f gs o ∧ gs.length ≤ s := by
  classical
  have hc := clean_of m f s hnc h
  have hex : ∃ t, HasClean m f t := ⟨s, hc⟩
  obtain ⟨gs, o, hcl, hsz, hev⟩ := Nat.find_spec hex
  have hfs : Nat.find hex ≤ s := Nat.find_min' hex hc
  refine ⟨gs, o, ⟨hcl, hev, ?_⟩, by omega⟩
  intro gs' o' hc' he'
  have := Nat.find_min' hex ⟨gs', o', hc', le_refl _, he'⟩
  omega
theorem drop_dead (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p : ℕ) (hp : p < gs.length)
    (ho : o ≠ k + p) (hno : ∀ q, ¬ Reads gs q (k + p))
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  have hpos : 0 < k + p := by
    rcases hcl p g hg with ⟨_, j, hj, _⟩ | ⟨_, j, _, hj, _, _⟩ <;> omega
  let g0 : Gate := ⟨GateOp.and, [0, 0]⟩
  let gs' := gs.set p g0
  have hlen : gs'.length = gs.length := by simp [gs']
  have hget_p : gs'[p]? = some g0 := by simp [gs', hp]
  have hget_ne : ∀ r, r ≠ p → gs'[r]? = gs[r]? := by
    intro r hr
    simp [gs', Ne.symm hr]
  have hcl' : CleanL k gs' := by
    intro r g' hr'
    by_cases hrp : r = p
    · subst hrp
      rw [hget_p] at hr'
      cases hr'
      exact Or.inr ⟨Or.inl rfl, 0, 0, hpos, hpos, rfl⟩
    · rw [hget_ne r hrp] at hr'
      exact hcl r g' hr'
  have hagree : ∀ y : Fin k → Bool, ∀ w, w ≠ k + p → vl gs' y w = vl gs y w := by
    intro y w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro hw
      by_cases hwk : w < k
      · rw [vl_input gs' y w hwk, vl_input gs y w hwk]
      · obtain ⟨r, rfl⟩ : ∃ r, w = k + r := ⟨w - k, by omega⟩
        have hrp : r ≠ p := fun e => hw (by rw [e])
        cases hr : gs[r]? with
        | none =>
          have hl : gs.length ≤ r := List.getElem?_eq_none_iff.1 hr
          rw [vl_beyond gs' y _ (by omega), vl_beyond gs y _ (by omega)]
        | some g' =>
          have hr' : gs'[r]? = some g' := by rw [hget_ne r hrp]; exact hr
          rw [vl_gate gs' hcl' y r g' hr', vl_gate gs hcl y r g' hr]
          congr 1
          apply List.map_congr_left
          intro a ha
          have hlt := (hcl r g' hr).lt a ha
          exact ih a hlt (fun e => hno r ⟨g', hr, e ▸ ha⟩)
  have halias : ∀ y : Fin k → Bool, vl gs' y (k + p) = vl gs' y 0 := by
    intro y
    rw [vl_gate gs' hcl' y p g0 hget_p]
    simp [g0, GateOp.eval]
  have hnc' : ∃ y y' : Fin k → Bool, vl gs' y o ≠ vl gs' y' o := by
    obtain ⟨y, y', h⟩ := hnc
    exact ⟨y, y', by rw [hagree y o ho, hagree y' o ho]; exact h⟩
  obtain ⟨gs'', o'', hc'', hl'', he''⟩ :=
    drop_alias k gs' hcl' o p 0 (by omega) hpos halias hnc'
  exact ⟨gs'', o'', hc'', by omega, fun y => by rw [he'' y, hagree y o ho]⟩
section DeepSection3096
variable {m : ℕ} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem Least.ncv (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) :
    ∃ y y' : Fin m → Bool, vl gs y o ≠ vl gs y' o := by
  obtain ⟨x, y, h⟩ := hnc
  exact ⟨x, y, by rw [L.hev, L.hev]; exact h⟩
theorem Least.lower (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (s : ℕ)
    (h : HasCircuitSize m f s) : gs.length ≤ s := by
  obtain ⟨gs', o', hc', hl', he'⟩ := clean_of m f s hnc h
  have := L.hmin gs' o' hc' he'
  omega
theorem Least.no_const (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (c : Bool) : ¬ ∀ u : Fin m → Bool, vl gs u (m + p) = c := by
  intro hall
  obtain ⟨gs', o', hc', hl', he'⟩ := drop_const m gs L.hcl o p c hp hall (L.ncv hnc)
  have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
  omega
theorem Least.no_alias (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (j : ℕ) (hj : j < m + p) :
    ¬ ∀ u : Fin m → Bool, vl gs u (m + p) = vl gs u j := by
  intro hall
  obtain ⟨gs', o', hc', hl', he'⟩ := drop_alias m gs L.hcl o p j hp hj hall (L.ncv hnc)
  have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
  omega
theorem Least.live (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (ho : o ≠ m + p) : ∃ q, p < q ∧ Reads gs q (m + p) := by
  by_contra hno
  have hno' : ∀ q, ¬ Reads gs q (m + p) := by
    intro q hq
    by_cases hpq : p < q
    · exact hno ⟨q, hpq, hq⟩
    · have := reads_lt L.hcl hq
      omega
  obtain ⟨gs', o', hc', hl', he'⟩ := drop_dead m gs L.hcl o p hp ho hno' (L.ncv hnc)
  have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
  omega
theorem Least.dep_read (L : Least m f gs o) (i : Fin m) (hd : Dep f i)
    (hnc : ∀ b : Bool, ∃ x y : Fin m → Bool,
      f (Function.update x i b) ≠ f (Function.update y i b)) : ∃ q, Reads gs q i := by
  by_contra hno
  have hno' : ∀ g ∈ gs, (i : ℕ) ∉ g.inputs := by
    intro g hg hi
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hg
    exact hno ⟨q, g, hq, hi⟩
  have hoi : o ≠ i := by
    intro e
    obtain ⟨x, y, hxy⟩ := hnc false
    apply hxy
    rw [← L.hev, ← L.hev, e, vl_input gs _ i i.isLt, vl_input gs _ i i.isLt]
    simp
  obtain ⟨x, hx⟩ := hd
  apply hx
  rw [← L.hev, ← L.hev]
  refine agree_except i gs _ _ hno' (by simp) ?_ o hoi
  intro j hj
  by_cases hjm : j < m
  · rw [show (List.ofFn (Function.update x i (!x i))).getD j false
        = Function.update x i (!x i) ⟨j, hjm⟩ from getD_ofFn m _ false ⟨j, hjm⟩,
      show (List.ofFn x).getD j false = x ⟨j, hjm⟩ from getD_ofFn m x false ⟨j, hjm⟩]
    exact Function.update_of_ne (fun e => hj (congrArg Fin.val e)) _ _
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
end DeepSection3096
theorem upd_ins {n : ℕ} (i : Fin (n + 1)) (b : Bool) (x : Fin (n + 1) → Bool) :
    Function.update x i b = ins i b (Fin.removeNth i x) :=
  (Fin.insertNth_removeNth i b x).symm
theorem restr_const {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
    (hcl : CleanL (n + 1) gs) (hev : ∀ x : Fin (n + 1) → Bool, vl gs x o = f x)
    (i : Fin (n + 1)) (b c : Bool) (h : stF n gs i b o = Stat.const c) (x : Fin (n + 1) → Bool) :
    f (Function.update x i b) = c := by
  rw [upd_ins, ← hev]
  exact st_val_const n gs hcl i b o c h _
theorem save (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (gs : List Gate) (o : ℕ)
    (hcl : CleanL (n + 1) gs) (hev : ∀ x : Fin (n + 1) → Bool, vl gs x o = f x)
    (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (S : Finset ℕ) (hS : ∀ p ∈ S, RC n gs i b p) : Drop f i b S.card gs.length := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have hcount := elim_count n (statAt n i b, []) gs (clean_nok _ gs hcl) S (by
    intro p hp
    obtain ⟨g, hg, a, ha, c, hc⟩ := hS p hp
    refine ⟨g, hg, a, ha, ?_, c, hc⟩
    rw [hL]
    exact (hcl p g hg).lt a ha)
  simp only [List.length_nil, zero_add] at hcount
  cases hst : stF n gs i b o with
  | const c =>
    exfalso
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy ((restr_const hcl hev i b c hst x).trans (restr_const hcl hev i b c hst y).symm)
  | wire j =>
    have hc : CleanL n (passG n gs i b) :=
      clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) gs _ _
        (fun g hg => (clean_nok _ gs hcl g hg).1) (inv_at n i b _) (by intro p g hp; simp at hp)
    have h2 := relabel_size (Fin.succAbove i) _ _ (has_of_clean n (passG n gs i b) j hc)
    have e : (fun x : Fin (n + 1) → Bool => f (Function.update x i b))
        = fun x => vl (passG n gs i b) (x ∘ Fin.succAbove i) j := by
      funext x
      rw [upd_ins, ← hev, st_val_wire n gs hcl i b o j hst]
      rfl
    refine ⟨(passG n gs i b).length, hcount, ?_⟩
    rw [e]
    exact h2
section DeepSection3198
variable {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem Least.save (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (S : Finset ℕ) (hS : ∀ p ∈ S, RC n gs i b p) : Drop f i b S.card gs.length :=
  PEqualNP.Outside.L_meta_136262.Maj.Helpers.Readers.save n f gs o L.hcl L.hev i b hnc S hS
theorem Least.save2 (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p1 p2 : ℕ) (h12 : p1 ≠ p2) (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) :
    Drop f i b 2 gs.length := by
  have := L.save i b hnc {p1, p2} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption)
  rwa [Finset.card_pair h12] at this
theorem Least.save3 (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p1 p2 p3 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) :
    Drop f i b 3 gs.length := by
  have := L.save i b hnc {p1, p2, p3} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption)
  rwa [Finset.card_eq_three.2 ⟨p1, p2, p3, h12, h13, h23, rfl⟩] at this
theorem Least.save4 (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p1 p2 p3 p4 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) (h4 : RC n gs i b p4) :
    Drop f i b 4 gs.length := by
  have := L.save i b hnc {p1, p2, p3, p4} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption)
  have hcard : ({p1, p2, p3, p4} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_eq_three.2 ⟨p2, p3, p4, h23, h24, h34, rfl⟩]
  rwa [hcard] at this
theorem rc_input {gs : List Gate} {q : ℕ} {i : Fin (n + 1)} (b : Bool) (h : Reads gs q i) :
    RC n gs i b q := by
  obtain ⟨g, hg, hin⟩ := h
  exact ⟨g, hg, i, hin, b, stF_self n gs i b⟩
theorem rc_of_reads {gs : List Gate} {q w : ℕ} {i : Fin (n + 1)} {b : Bool} (h : Reads gs q w)
    (hc : IsC n gs i b w) : RC n gs i b q := by
  obtain ⟨g, hg, hin⟩ := h
  obtain ⟨c, hc⟩ := hc
  exact ⟨g, hg, w, hin, c, hc⟩
theorem Least.read_dep (L : Least (n + 1) f gs o) (hnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y)
    (i : Fin (n + 1)) (q : ℕ) (hq : Reads gs q i) : Dep f i := by
  by_contra hnd
  have hnd' : ∀ x : Fin (n + 1) → Bool, f (Function.update x i (!x i)) = f x := by
    intro x
    by_contra h
    exact hnd ⟨x, h⟩
  have hfix : ∀ x : Fin (n + 1) → Bool, f (Function.update x i false) = f x := by
    intro x
    by_cases hx : x i = false
    · have e : Function.update x i false = x := by
        rw [← hx]
        exact Function.update_eq_self i x
      rw [e]
    · have e : (!x i) = false := by simpa using hx
      have := hnd' x
      rwa [e] at this
  have hnc' : ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x i false) ≠ f (Function.update y i false) := by
    obtain ⟨x, y, h⟩ := hnc
    exact ⟨x, y, by rw [hfix, hfix]; exact h⟩
  obtain ⟨s', hs', hc⟩ := L.save i false hnc' {q} (by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    exact rc_input false hq)
  rw [Finset.card_singleton] at hs'
  have e : (fun x : Fin (n + 1) → Bool => f (Function.update x i false)) = f := funext hfix
  rw [e] at hc
  have := L.lower hnc s' hc
  omega
theorem Least.next (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p : ℕ) (hp : p < gs.length) (hc : IsC n gs i b (n + 1 + p)) :
    ∃ q, p < q ∧ Reads gs q (n + 1 + p) ∧ RC n gs i b q := by
  have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
    obtain ⟨x, y, h⟩ := hnc
    exact ⟨_, _, h⟩
  have ho : o ≠ n + 1 + p := by
    intro e
    obtain ⟨c, hc'⟩ := hc
    obtain ⟨x, y, hxy⟩ := hnc
    rw [← e] at hc'
    exact hxy ((restr_const L.hcl L.hev i b c hc' x).trans (restr_const L.hcl L.hev i b c hc' y).symm)
  obtain ⟨q, hpq, hr⟩ := L.live hfnc p hp ho
  exact ⟨q, hpq, hr, rc_of_reads hr hc⟩
end DeepSection3198
end Maj.Helpers.Readers
namespace Maj.Helpers.Readers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136262.Maj.Helpers
theorem gate_cases {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (q : ℕ) (g : Gate)
    (hq : gs[q]? = some g) (a : ℕ) (ha : a ∈ g.inputs) :
    (g.op = GateOp.not ∧ g.inputs = [a] ∧ ∀ u : Fin k → Bool, vl gs u (k + q) = !vl gs u a) ∨
    ∃ w, (g.inputs = [a, w] ∨ g.inputs = [w, a]) ∧
      ((g.op = GateOp.and ∧ ∀ u : Fin k → Bool, vl gs u (k + q) = (vl gs u a && vl gs u w)) ∨
       (g.op = GateOp.or ∧ ∀ u : Fin k → Bool, vl gs u (k + q) = (vl gs u a || vl gs u w))) := by
  rcases hcl q g hq with ⟨hop, j, _, hin⟩ | ⟨hop, j, j', _, _, hin⟩
  · left
    have e : a = j := by rw [hin] at ha; simpa using ha
    subst e
    exact ⟨hop, hin, fun u => vl_not gs hcl u q g hq a hop hin⟩
  · right
    have e : a = j ∨ a = j' := by rw [hin] at ha; simpa using ha
    rcases e with e | e
    · subst e
      refine ⟨j', Or.inl hin, ?_⟩
      rcases hop with hop | hop
      · exact Or.inl ⟨hop, fun u => by rw [vl_gate gs hcl u q g hq, hop, hin]; simp [GateOp.eval]⟩
      · exact Or.inr ⟨hop, fun u => by rw [vl_gate gs hcl u q g hq, hop, hin]; simp [GateOp.eval]⟩
    · subst e
      refine ⟨j, Or.inr hin, ?_⟩
      rcases hop with hop | hop
      · refine Or.inl ⟨hop, fun u => ?_⟩
        rw [vl_gate gs hcl u q g hq, hop, hin]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id,
          Bool.and_true]
        exact Bool.and_comm _ _
      · refine Or.inr ⟨hop, fun u => ?_⟩
        rw [vl_gate gs hcl u q g hq, hop, hin]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id,
          Bool.or_false]
        exact Bool.or_comm _ _
section DeepSection3329
variable {m : ℕ} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem Least.no_tri (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p q a : ℕ)
    (hpa : Reads gs p a) (hqa : Reads gs q a) (hqp : Reads gs q (m + p)) : False := by
  obtain ⟨gp, hgp, hap⟩ := hpa
  obtain ⟨gq, hgq, haq⟩ := hqa
  obtain ⟨gq', hgq', hpq⟩ := hqp
  have e : gq' = gq := by rw [hgq] at hgq'; exact (Option.some.inj hgq').symm
  subst e
  have hlt_a : a < m + p := (L.hcl p gp hgp).lt a hap
  have hlt_p : m + p < m + q := (L.hcl q gq' hgq).lt _ hpq
  have hqlen : q < gs.length := (List.getElem?_eq_some_iff.1 hgq).1
  rcases gate_cases gs L.hcl q gq' hgq a haq with ⟨_, hin, _⟩ | ⟨w, hin, hq⟩
  · rw [hin] at hpq
    simp at hpq
    omega
  · have hw : w = m + p := by
      rcases hin with hin | hin <;> rw [hin] at hpq <;> simp at hpq <;> omega
    subst hw
    rcases gate_cases gs L.hcl p gp hgp a hap with ⟨_, _, hp⟩ | ⟨w', _, hp⟩
    · rcases hq with ⟨_, hq⟩ | ⟨_, hq⟩
      · exact L.no_const hnc q hqlen false (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> rfl)
      · exact L.no_const hnc q hqlen true (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> rfl)
    · rcases hq with ⟨_, hq⟩ | ⟨_, hq⟩ <;> rcases hp with ⟨_, hp⟩ | ⟨_, hp⟩
      · exact L.no_alias hnc q hqlen (m + p) hlt_p (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias hnc q hqlen a (by omega) (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias hnc q hqlen a (by omega) (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias hnc q hqlen (m + p) hlt_p (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
end DeepSection3329
section DeepSection3364
variable {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem isC_reader (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (p : ℕ) (gp : Gate)
    (hgp : gs[p]? = some gp) (hip : (i : ℕ) ∈ gp.inputs) (b : Bool)
    (h : gp.op = GateOp.not ∨ b = fixBit gp) : IsC n gs i b (n + 1 + p) := by
  rcases h with h | rfl
  · apply st_allconst n gs hcl i b p gp hgp
    intro a ha
    rcases hcl p gp hgp with ⟨_, j, _, hin⟩ | ⟨hop, _⟩
    · rw [hin] at ha hip
      simp at ha hip
      rw [ha, ← hip]
      exact ⟨b, stF_self n gs i b⟩
    · rcases hop with hop | hop <;> rw [hop] at h <;> cases h
  · exact const_read n gs hcl i _ p gp hgp i hip (stF_self n gs i _)
theorem Least.third (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p i) (hq : Reads gs q i)
    (hc : IsC n gs i b (n + 1 + p)) : Drop f i b 3 gs.length := by
  have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
    obtain ⟨x, y, h⟩ := hnc
    exact ⟨_, _, h⟩
  obtain ⟨J, hJp, hJr, hJrc⟩ := L.next i b hnc p (reads_len hp) hc
  have hJq : J ≠ q := by
    rintro rfl
    exact L.no_tri hfnc p J i hp hq hJr
  exact L.save3 i b hnc p q J hpq (by omega) (Ne.symm hJq) (rc_input b hp) (rc_input b hq) hJrc
theorem Least.fourth (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p i) (hq : Reads gs q i)
    (hcp : IsC n gs i b (n + 1 + p)) (hcq : IsC n gs i b (n + 1 + q)) :
    Drop f i b 4 gs.length := by
  have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
    obtain ⟨x, y, h⟩ := hnc
    exact ⟨_, _, h⟩
  obtain ⟨J1, h1p, h1r, h1rc⟩ := L.next i b hnc p (reads_len hp) hcp
  obtain ⟨J2, h2q, h2r, h2rc⟩ := L.next i b hnc q (reads_len hq) hcq
  have h1q : J1 ≠ q := by
    rintro rfl
    exact L.no_tri hfnc p J1 i hp hq h1r
  have h2p : J2 ≠ p := by
    rintro rfl
    exact L.no_tri hfnc q J2 i hq hp h2r
  by_cases h12 : J1 = J2
  · have h2r' : Reads gs J1 (n + 1 + q) := by rw [h12]; exact h2r
    have h2q' : q < J1 := by rw [h12]; exact h2q
    obtain ⟨gJ, hgJ, hinp⟩ := h1r
    obtain ⟨gJ', hgJ', hinq⟩ := h2r'
    have e : gJ' = gJ := gate_eq hgJ' hgJ rfl
    subst e
    have hcJ : IsC n gs i b (n + 1 + J1) := st_allconst n gs L.hcl i b J1 gJ' hgJ (fun a ha => by
      rcases two_inputs (L.hcl J1 gJ' hgJ) (n + 1 + p) (n + 1 + q) a hinp hinq (by omega) ha
        with e | e
      · rw [e]; exact hcp
      · rw [e]; exact hcq)
    obtain ⟨K, hKJ, _, hKrc⟩ := L.next i b hnc J1 (List.getElem?_eq_some_iff.1 hgJ).1 hcJ
    exact L.save4 i b hnc p q J1 K hpq (by omega) (by omega) (Ne.symm h1q) (by omega) (by omega)
      (rc_input b hp) (rc_input b hq) h1rc hKrc
  · exact L.save4 i b hnc p q J1 J2 hpq (by omega) (Ne.symm h2p) (Ne.symm h1q) (by omega) h12
      (rc_input b hp) (rc_input b hq) h1rc h2rc
theorem Least.two_readers (L : Least (n + 1) f gs o) (i : Fin (n + 1))
    (hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x i b) ≠ f (Function.update y i b))
    (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p i) (hq : Reads gs q i) : Pays f i gs.length := by
  obtain ⟨gp, hgp, hip⟩ := hp
  obtain ⟨gq, hgq, hiq⟩ := hq
  have hp : Reads gs p i := ⟨gp, hgp, hip⟩
  have hq : Reads gs q i := ⟨gq, hgq, hiq⟩
  have cp := isC_reader L.hcl i p gp hgp hip
  have cq := isC_reader L.hcl i q gq hgq hiq
  by_cases hnp : gp.op = GateOp.not
  · exact Or.inl ⟨L.third i false (hnc false) p q hpq hp hq (cp false (Or.inl hnp)),
      L.third i true (hnc true) p q hpq hp hq (cp true (Or.inl hnp))⟩
  by_cases hnq : gq.op = GateOp.not
  · exact Or.inl ⟨L.third i false (hnc false) q p (Ne.symm hpq) hq hp (cq false (Or.inl hnq)),
      L.third i true (hnc true) q p (Ne.symm hpq) hq hp (cq true (Or.inl hnq))⟩
  by_cases hfb : fixBit gp = fixBit gq
  · cases hc : fixBit gp
    · exact Or.inr (Or.inl ⟨L.fourth i false (hnc false) p q hpq hp hq
        (cp false (Or.inr hc.symm)) (cq false (Or.inr (by rw [← hfb, hc]))),
        L.save2 i true (hnc true) p q hpq (rc_input true hp) (rc_input true hq)⟩)
    · exact Or.inr (Or.inr ⟨L.save2 i false (hnc false) p q hpq (rc_input false hp)
        (rc_input false hq), L.fourth i true (hnc true) p q hpq hp hq
        (cp true (Or.inr hc.symm)) (cq true (Or.inr (by rw [← hfb, hc])))⟩)
  · have key : ∀ b, Drop f i b 3 gs.length := by
      intro b
      by_cases hb : b = fixBit gp
      · exact L.third i b (hnc b) p q hpq hp hq (cp b (Or.inr hb))
      · have hb' : b = fixBit gq := by
          revert hb hfb
          cases b <;> cases fixBit gp <;> cases fixBit gq <;> simp
        exact L.third i b (hnc b) q p (Ne.symm hpq) hq hp (cq b (Or.inr hb'))
    exact Or.inl ⟨key false, key true⟩
theorem Least.not_two_readers (L : Least (n + 1) f gs o) (i : Fin (n + 1))
    (hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x i b) ≠ f (Function.update y i b))
    (r : ℕ) (g : Gate) (hr : gs[r]? = some g) (hop : g.op = GateOp.not)
    (hin : (i : ℕ) ∈ g.inputs) (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p (n + 1 + r))
    (hq : Reads gs q (n + 1 + r)) : Drop f i false 3 gs.length ∧ Drop f i true 3 gs.length := by
  have key : ∀ b, Drop f i b 3 gs.length := by
    intro b
    have hc := isC_reader L.hcl i r g hr hin b (Or.inl hop)
    have hpr := reads_lt L.hcl hp
    have hqr := reads_lt L.hcl hq
    exact L.save3 i b (hnc b) r p q (by omega) (by omega) hpq (rc_input b ⟨g, hr, hin⟩)
      (rc_of_reads hp hc) (rc_of_reads hq hc)
  exact ⟨key false, key true⟩
end DeepSection3364
end Maj.Helpers.Readers
namespace Maj.Helpers.Readers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136262.Maj.Helpers
theorem lit_contra {m : ℕ} {f : (Fin m → Bool) → Bool} (hnc : RestrNC f) (v : Fin m) (c : Bool)
    (h : ∀ u, f u = xor (u v) c) : False := by
  have hd : Dep f v := ⟨fun _ => false, by rw [h, h]; cases c <;> simp⟩
  obtain ⟨x, y, hxy⟩ := hnc v hd false
  apply hxy
  rw [h, h]
  simp
theorem set2_p {m : ℕ} (x : Fin m → Bool) {p q : Fin m} (h : p ≠ q) (a b : Bool) :
    set2 x p a q b p = a := by
  simp [set2, Function.update_of_ne h]
theorem set2_q {m : ℕ} (x : Fin m → Bool) (p q : Fin m) (a b : Bool) :
    set2 x p a q b q = b := by
  simp [set2]
theorem set2_o {m : ℕ} (x : Fin m → Bool) (p q : Fin m) (a b : Bool) (i : Fin m) (hp : i ≠ p)
    (hq : i ≠ q) : set2 x p a q b i = x i := by
  simp [set2, Function.update_of_ne hp, Function.update_of_ne hq]
section DeepSection3492
variable {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem Least.not_input (L : Least (n + 1) f gs o) (hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y)
    (t : ℕ) (ht : ∀ r < t, ∀ g, gs[r]? = some g → g.op = GateOp.not) (r : ℕ) (hr : r < t)
    (g : Gate) (hg : gs[r]? = some g) : ∃ v : Fin (n + 1), g.inputs = [(v : ℕ)] := by
  rcases L.hcl r g hg with ⟨hop, j, hj, hin⟩ | ⟨hop, _⟩
  · by_cases hjn : j < n + 1
    · exact ⟨⟨j, hjn⟩, hin⟩
    · exfalso
      obtain ⟨r', rfl⟩ : ∃ r', j = n + 1 + r' := ⟨j - (n + 1), by omega⟩
      have hrl : r < gs.length := (List.getElem?_eq_some_iff.1 hg).1
      obtain ⟨g', hg'⟩ : ∃ g', gs[r']? = some g' :=
        ⟨gs[r'], List.getElem?_eq_getElem (by omega)⟩
      have hop' := ht r' (by omega) g' hg'
      rcases L.hcl r' g' hg' with ⟨_, j', hj', hin'⟩ | ⟨hop2, _⟩
      · exact L.no_alias hfnc r hrl j' (by omega) (fun u => by
          rw [vl_not gs L.hcl u r g hg _ hop hin, vl_not gs L.hcl u r' g' hg' _ hop' hin']
          simp)
      · rcases hop2 with h | h <;> rw [h] at hop' <;> cases hop'
  · rcases hop with h | h <;> rw [ht r hr g hg] at h <;> cases h
theorem Least.lit_wire (L : Least (n + 1) f gs o) (hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y)
    (t : ℕ) (ht : ∀ r < t, ∀ g, gs[r]? = some g → g.op = GateOp.not) (w : ℕ)
    (hw : w < n + 1 + t) (hwl : w < n + 1 + gs.length) :
    ∃ (v : Fin (n + 1)) (c : Bool), (∀ u, vl gs u w = xor (u v) c) ∧
      (w = v ∨ ∃ r g, r < t ∧ w = n + 1 + r ∧ gs[r]? = some g ∧ g.op = GateOp.not ∧
        g.inputs = [(v : ℕ)]) := by
  by_cases hwn : w < n + 1
  · exact ⟨⟨w, hwn⟩, false, fun u => by rw [vl_input gs u w hwn]; simp, Or.inl rfl⟩
  · obtain ⟨r, rfl⟩ : ∃ r, w = n + 1 + r := ⟨w - (n + 1), by omega⟩
    obtain ⟨g, hg⟩ : ∃ g, gs[r]? = some g := ⟨gs[r], List.getElem?_eq_getElem (by omega)⟩
    have hop := ht r (by omega) g hg
    obtain ⟨v, hin⟩ := L.not_input hfnc t ht r (by omega) g hg
    exact ⟨v, true, fun u => by
      rw [vl_not gs L.hcl u r g hg _ hop hin, vl_input gs u v v.isLt]; simp,
      Or.inr ⟨r, g, by omega, rfl, hg, hop, hin⟩⟩
theorem Least.funnel (L : Least (n + 1) f gs o) (hdep : ∃ p, Dep f p) (hnc : RestrNC f)
    (h1 : ∀ (i : Fin (n + 1)) (p q : ℕ), Reads gs p i → Reads gs q i → p = q)
    (h2 : ∀ (i : Fin (n + 1)) (r : ℕ) (g : Gate), gs[r]? = some g → g.op = GateOp.not →
      (i : ℕ) ∈ g.inputs → ∀ p q : ℕ, Reads gs p (n + 1 + r) → Reads gs q (n + 1 + r) → p = q) :
    ∃ p q : Fin (n + 1), p ≠ q ∧ Dep f p ∧ Dep f q ∧ PairFunnel f p q := by
  classical
  have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
    obtain ⟨p, hp⟩ := hdep
    exact dep_nc hp
  by_cases hex : ∃ (t : ℕ) (g : Gate), gs[t]? = some g ∧ g.op ≠ GateOp.not
  swap
  · exfalso
    push Not at hex
    have ht : ∀ r < gs.length, ∀ g, gs[r]? = some g → g.op = GateOp.not :=
      fun r _ g hg => hex r g hg
    by_cases hol : o < n + 1 + gs.length
    · obtain ⟨v, c, hv, _⟩ := L.lit_wire hfnc gs.length ht o hol hol
      exact lit_contra hnc v c (fun u => by rw [← L.hev, hv])
    · obtain ⟨x, y, hxy⟩ := hfnc
      apply hxy
      rw [← L.hev, ← L.hev, vl_beyond gs x o (by omega), vl_beyond gs y o (by omega)]
  obtain ⟨g, hg, hgop⟩ := Nat.find_spec hex
  set t := Nat.find hex with htdef
  have ht : ∀ r < t, ∀ g', gs[r]? = some g' → g'.op = GateOp.not := by
    intro r hr g' hg'
    by_contra hne
    exact Nat.find_min hex hr ⟨g', hg', hne⟩
  have htl : t < gs.length := (List.getElem?_eq_some_iff.1 hg).1
  rcases L.hcl t g hg with ⟨hop, _⟩ | ⟨hop, j, k, hj, hk, hin⟩
  · exact absurd hop hgop
  obtain ⟨vj, cj, hvj, hsj⟩ := L.lit_wire hfnc t ht j hj (by omega)
  obtain ⟨vk, ck, hvk, hsk⟩ := L.lit_wire hfnc t ht k hk (by omega)
  have hRj : Reads gs t j := ⟨g, hg, by rw [hin]; simp⟩
  have hRk : Reads gs t k := ⟨g, hg, by rw [hin]; simp⟩
  have hRv : ∀ (w : ℕ) (v : Fin (n + 1)), Reads gs t w →
      (w = v ∨ ∃ r g', r < t ∧ w = n + 1 + r ∧ gs[r]? = some g' ∧ g'.op = GateOp.not ∧
        g'.inputs = [(v : ℕ)]) → ∃ r, Reads gs r v := by
    intro w v hw hs
    rcases hs with e | ⟨r, g', _, _, hg', _, hin'⟩
    · exact ⟨t, by rw [← e]; exact hw⟩
    · exact ⟨r, g', hg', by rw [hin']; simp⟩
  have hopnd : ∀ (w : ℕ) (v : Fin (n + 1)), Reads gs t w →
      (w = v ∨ ∃ r g', r < t ∧ w = n + 1 + r ∧ gs[r]? = some g' ∧ g'.op = GateOp.not ∧
        g'.inputs = [(v : ℕ)]) →
      ∀ p' a, (a = (v : ℕ) ∨ a = w) → Reads gs p' a → n + 1 + p' ≠ w → p' = t := by
    intro w v hw hs p' a ha hr hne
    rcases hs with e | ⟨r, g', _, er, hg', hop', hin'⟩
    · have ha' : a = v := by
        rcases ha with ha | ha
        · exact ha
        · rw [ha, e]
      rw [ha'] at hr
      exact h1 v p' t hr (by rw [← e]; exact hw)
    · have hrv : Reads gs r v := ⟨g', hg', by rw [hin']; simp⟩
      rcases ha with ha | ha
      · rw [ha] at hr
        have := h1 v p' r hr hrv
        exact (hne (by rw [this, er])).elim
      · rw [ha, er] at hr
        rw [er] at hw
        exact h2 v r g' hg' hop' (by rw [hin']; simp) p' t hr hw
  have hvjk : vj ≠ vk := by
    intro e
    have hjk : j ≠ k := by
      intro e'
      subst e'
      exact L.no_alias hfnc t htl j hj (fun u => by
        rw [vl_gate gs L.hcl u t g hg, hin]
        rcases hop with h | h <;> rw [h] <;> simp [GateOp.eval])
    rcases hsj with ej | ⟨r1, g1, hr1, ej, hg1, hop1, hin1⟩ <;>
      rcases hsk with ek | ⟨r2, g2, hr2, ek, hg2, hop2, hin2⟩
    · exact hjk (by rw [ej, ek, e])
    · have := h1 vj t r2 (by rw [← ej]; exact hRj) ⟨g2, hg2, by rw [hin2, ← e]; simp⟩
      omega
    · have := h1 vk t r1 (by rw [← ek]; exact hRk) ⟨g1, hg1, by rw [hin1, e]; simp⟩
      omega
    · have := h1 vj r1 r2 ⟨g1, hg1, by rw [hin1]; simp⟩ ⟨g2, hg2, by rw [hin2, ← e]; simp⟩
      exact hjk (by rw [ej, ek, this])
  obtain ⟨rj, hrj⟩ := hRv j vj hRj hsj
  obtain ⟨rk, hrk⟩ := hRv k vk hRk hsk
  have hdj := L.read_dep hfnc vj rj hrj
  have hdk := L.read_dep hfnc vk rk hrk
  have KC : ∀ u u' : Fin (n + 1) → Bool, (∀ i, i ≠ vj → i ≠ vk → u i = u' i) →
      vl gs u (n + 1 + t) = vl gs u' (n + 1 + t) → f u = f u' := by
    intro u u' hagr hgv
    rw [← L.hev, ← L.hev]
    refine agree_B gs L.hcl u u' (fun a => a = (vj : ℕ) ∨ a = (vk : ℕ) ∨ a = j ∨ a = k) (o + 1)
      ?_ ?_ o (by omega) ?_
    · intro a ha hBa
      have hBa' : ¬ (a = (vj : ℕ) ∨ a = (vk : ℕ) ∨ a = j ∨ a = k) := hBa
      rw [vl_input gs u a ha, vl_input gs u' a ha]
      apply hagr
      · intro e
        exact hBa' (Or.inl (congrArg Fin.val e))
      · intro e
        exact hBa' (Or.inr (Or.inl (congrArg Fin.val e)))
    · intro p' g' hp' _ hB' hr _
      have hB'' : ¬ (n + 1 + p' = (vj : ℕ) ∨ n + 1 + p' = (vk : ℕ) ∨ n + 1 + p' = j ∨
          n + 1 + p' = k) := hB'
      obtain ⟨a, ha, hBa⟩ := hr
      have hBa' : a = (vj : ℕ) ∨ a = (vk : ℕ) ∨ a = j ∨ a = k := hBa
      have hR : Reads gs p' a := ⟨g', hp', ha⟩
      have hpt : p' = t := by
        rcases hBa' with e | e | e | e
        · exact hopnd j vj hRj hsj p' a (Or.inl e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inl e'))))
        · exact hopnd k vk hRk hsk p' a (Or.inl e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inr e'))))
        · exact hopnd j vj hRj hsj p' a (Or.inr e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inl e'))))
        · exact hopnd k vk hRk hsk p' a (Or.inr e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inr e'))))
      rw [hpt]
      exact hgv
    · intro hB
      have hB' : o = (vj : ℕ) ∨ o = (vk : ℕ) ∨ o = j ∨ o = k := hB
      rcases hB' with e | e | e | e
      · exact lit_contra hnc vj false (fun x => by
          rw [← L.hev, e, vl_input gs x vj vj.isLt]; simp)
      · exact lit_contra hnc vk false (fun x => by
          rw [← L.hev, e, vl_input gs x vk vk.isLt]; simp)
      · exact lit_contra hnc vj cj (fun x => by rw [← L.hev, e, hvj])
      · exact lit_contra hnc vk ck (fun x => by rw [← L.hev, e, hvk])
  have hag : ∀ (x : Fin (n + 1) → Bool) (a b a' b' : Bool), ∀ i, i ≠ vj → i ≠ vk →
      set2 x vj a vk b i = set2 x vj a' vk b' i := by
    intro x a b a' b' i e1 e2
    rw [set2_o x vj vk a b i e1 e2, set2_o x vj vk a' b' i e1 e2]
  have hval : ∀ (x : Fin (n + 1) → Bool) (a b : Bool),
      vl gs (set2 x vj a vk b) (n + 1 + t) = g.op.eval [xor a cj, xor b ck] := by
    intro x a b
    rw [vl_gate gs L.hcl _ t g hg, hin]
    simp only [List.map_cons, List.map_nil]
    rw [hvj, hvk, set2_p x hvjk, set2_q x]
  refine ⟨vj, vk, hvjk, hdj, hdk, ?_⟩
  rcases hop with hop | hop
  · refine ⟨!cj, !ck, fun x => ⟨KC _ _ (hag x _ _ _ _) ?_, KC _ _ (hag x _ _ _ _) ?_⟩⟩ <;>
      rw [hval, hval, hop] <;> cases cj <;> cases ck <;> rfl
  · refine ⟨cj, ck, fun x => ⟨KC _ _ (hag x _ _ _ _) ?_, KC _ _ (hag x _ _ _ _) ?_⟩⟩ <;>
      rw [hval, hval, hop] <;> cases cj <;> cases ck <;> rfl
end DeepSection3492
end Maj.Helpers.Readers
namespace Maj.Helpers.Readers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136262.Maj.Helpers
theorem fanout_step (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ) (hdep : ∃ p, Dep f p)
    (hnc : RestrNC f) (hnf : NoFunnel f) (h : HasCircuitSize (n + 1) f s) :
    ∃ y : Fin (n + 1), Dep f y ∧ Pays f y s := by
  classical
  have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
    obtain ⟨p, hp⟩ := hdep
    exact dep_nc hp
  obtain ⟨gs, o, L, hls⟩ := exists_least (n + 1) f s hfnc h
  have mono : ∀ y, Pays f y gs.length → Pays f y s := by
    intro y hp
    rcases hp with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a.mono le_rfl hls, b.mono le_rfl hls⟩
    · exact Or.inr (Or.inl ⟨a.mono le_rfl hls, b.mono le_rfl hls⟩)
    · exact Or.inr (Or.inr ⟨a.mono le_rfl hls, b.mono le_rfl hls⟩)
  by_cases hA : ∃ (i : Fin (n + 1)) (p q : ℕ), p ≠ q ∧ Reads gs p i ∧ Reads gs q i
  · obtain ⟨i, p, q, hpq, hp, hq⟩ := hA
    have hd := L.read_dep hfnc i p hp
    exact ⟨i, hd, mono i (L.two_readers i (hnc i hd) p q hpq hp hq)⟩
  by_cases hB : ∃ (i : Fin (n + 1)) (r : ℕ) (g : Gate), gs[r]? = some g ∧ g.op = GateOp.not ∧
      (i : ℕ) ∈ g.inputs ∧ ∃ p q : ℕ, p ≠ q ∧ Reads gs p (n + 1 + r) ∧ Reads gs q (n + 1 + r)
  · obtain ⟨i, r, g, hr, hop, hin, p, q, hpq, hp, hq⟩ := hB
    have hd := L.read_dep hfnc i r ⟨g, hr, hin⟩
    obtain ⟨d1, d2⟩ := L.not_two_readers i (hnc i hd) r g hr hop hin p q hpq hp hq
    exact ⟨i, hd, mono i (Or.inl ⟨d1, d2⟩)⟩
  exfalso
  obtain ⟨p, q, hpq, hdp, hdq, hf⟩ := L.funnel hdep hnc
    (fun i p q hp hq => by
      by_contra hne
      exact hA ⟨i, p, q, hne, hp, hq⟩)
    (fun i r g hr hop hin p q hp hq => by
      by_contra hne
      exact hB ⟨i, r, g, hr, hop, hin, p, q, hne, hp, hq⟩)
  exact hnf p q hpq hdp hdq hf
theorem fanout_step_3_4 (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ) (hdep : ∃ p, Dep f p)
    (hnc : RestrNC f) (hnf : NoFunnel f) (h : HasCircuitSize (n + 1) f s) :
    (∃ (y : Fin (n + 1)) (s' : ℕ), s' + 3 ≤ s ∧
        HasCircuitSize (n + 1) (fun x => f (Function.update x y false)) s') ∨
      (∃ (y : Fin (n + 1)) (s' : ℕ), s' + 4 ≤ s ∧
        HasCircuitSize (n + 1) (fun x => f (Function.update x y true)) s') := by
  obtain ⟨y, _, hp⟩ := fanout_step n f s hdep hnc hnf h
  rcases hp with ⟨⟨s', h1, h2⟩, _⟩ | ⟨⟨s', h1, h2⟩, _⟩ | ⟨_, ⟨s', h1, h2⟩⟩
  · exact Or.inl ⟨y, s', h1, h2⟩
  · exact Or.inl ⟨y, s', by omega, h2⟩
  · exact Or.inr ⟨y, s', h1, h2⟩
theorem noFunnel_of_sep {m : ℕ} (f : (Fin m → Bool) → Bool)
    (h : ∀ p q : Fin m, p ≠ q → Dep f p → Dep f q →
      (∃ x, f (set2 x p true q false) ≠ f (set2 x p false q false)) ∧
      (∃ x, f (set2 x p false q true) ≠ f (set2 x p false q false)) ∧
      (∃ x, f (set2 x p true q false) ≠ f (set2 x p false q true))) : NoFunnel f := by
  intro p q hpq hdp hdq hf
  obtain ⟨a, b, hab⟩ := hf
  obtain ⟨⟨x1, h1⟩, ⟨x2, h2⟩, ⟨x3, h3⟩⟩ := h p q hpq hdp hdq
  cases a <;> cases b
  · exact h3 (hab x3).1
  · exact h1 (hab x1).2.symm
  · exact h2 ((hab x2).1.trans (hab x2).2).symm
  · exact h1 (hab x1).2
end Maj.Helpers.Readers
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136262.Maj.Helpers
open PEqualNP.Outside.L_meta_136262.Maj.Helpers.Readers
def rd (N p a w : ℕ) : ℕ := if w < N + p then w else if w = N + p then a else w - 1
def rdel (N p a : ℕ) (gs : List Gate) : List Gate :=
  gs.take p ++ (gs.drop (p + 1)).map fun g => ⟨g.op, g.inputs.map (rd N p a)⟩
def StmtRD : Prop :=
  ∀ (N : ℕ) (gs : List Gate) (p a : ℕ), CleanL N gs → p < gs.length → a < N + p →
    CleanL N (rdel N p a gs) ∧ (rdel N p a gs).length + 1 = gs.length ∧
    (∀ (x : Fin N → Bool) (w : ℕ), w < N + p → vl (rdel N p a gs) x w = vl gs x w) ∧
    (∀ x : Fin N → Bool, vl gs x (N + p) = vl gs x a →
      ∀ w : ℕ, vl (rdel N p a gs) x (rd N p a w) = vl gs x w)
def TailOK (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (j : ℕ) : Prop :=
  ∃ g, gs[j]? = some g ∧ (g.op = GateOp.not ∨
    (g.op = GateOp.or ∧ ∀ x : Fin N → Bool, vl gs x (N + j) = true → F x = true))
def TailGE (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (t : ℕ) : Prop :=
  t ≤ gs.length ∧ ∀ j, gs.length ≤ j + t → j < gs.length → TailOK N F gs j
def StmtLift : Prop :=
  ∀ (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (o p l h : ℕ) (g : Gate),
    Least N F gs o → (∃ x y : Fin N → Bool, F x ≠ F y) →
    gs[p]? = some g → g.op = GateOp.or → (g.inputs = [l, h] ∨ g.inputs = [h, l]) →
    (∀ x : Fin N → Bool, vl gs x h = true → F x = true) →
    Least N F (rdel N p l gs ++ [⟨GateOp.or, [rd N p l o, h]⟩]) (N + (gs.length - 1)) ∧
    (¬ TailOK N F gs p → ∀ t, TailGE N F gs t →
      TailGE N F (rdel N p l gs ++ [⟨GateOp.or, [rd N p l o, h]⟩]) (t + 1))
def StmtXMove : Prop :=
  ∀ (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (o p p' l q h : ℕ) (g g' : Gate),
    Least N F gs o → (∃ x y : Fin N → Bool, F x ≠ F y) → p < p' →
    gs[p]? = some g → g.op = GateOp.and → (g.inputs = [l, h] ∨ g.inputs = [h, l]) →
    gs[p']? = some g' → g'.op = GateOp.and → (g'.inputs = [q, h] ∨ g'.inputs = [h, q]) →
    (∀ x : Fin N → Bool, vl gs x h = false → F x = true) →
    ∃ (gs' : List Gate) (o' : ℕ), Least N F gs' o' ∧
      ∀ t, TailGE N F gs t → TailGE N F gs' (t + 2)
def StmtExch : Prop :=
  ∀ (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (o h : ℕ) (T : Finset ℕ),
    CleanL N gs → (∀ x : Fin N → Bool, vl gs x o = F x) → (∃ x y : Fin N → Bool, F x ≠ F y) →
    (∀ x : Fin N → Bool, vl gs x h = false → F x = true) →
    (∀ t ∈ T, Reads gs t h ∨ ∃ (r : ℕ) (g : Gate), gs[r]? = some g ∧
      (g.op = GateOp.or ∨ g.op = GateOp.not) ∧ Reads gs r h ∧ Reads gs t (N + r)) →
    ∃ (gs' : List Gate) (o' : ℕ), CleanL N gs' ∧ (∀ x : Fin N → Bool, vl gs' x o' = F x) ∧
      gs'.length + T.card ≤ gs.length + 2
def zeroOn {N : ℕ} (D : Finset (Fin N)) (x : Fin N → Bool) : Fin N → Bool :=
  fun i => if i ∈ D then false else x i
structure DeepHyp {N : ℕ} (F : (Fin N → Bool) → Bool) (D : Finset (Fin N)) : Prop where
  nc : ∀ y ∈ D, ∀ b : Bool, ∃ x x' : Fin N → Bool,
    F (Function.update x y b) ≠ F (Function.update x' y b)
  nf : ∀ y ∈ D, ∀ y' ∈ D, y ≠ y' → ¬ PairFunnel F y y'
  win : ∀ y ∈ D, ∀ x : Fin N → Bool, F (zeroOn D x) = false →
    ∃ x' : Fin N → Bool, (∀ i, i ∉ D → x' i = x i) ∧ x' y = false ∧ F x' = false ∧
      F (Function.update x' y true) = true
  mono : ∀ x : Fin N → Bool, F (zeroOn D x) = true → F x = true
  zero : F (fun _ => false) = false
def IsLit (N : ℕ) (gs : List Gate) (y : Fin N) (l : ℕ) : Prop :=
  l = (y : ℕ) ∨ ∃ pn, l = N + pn ∧ gs[pn]? = some ⟨GateOp.not, [(y : ℕ)]⟩
def DFree {N : ℕ} (D : Finset (Fin N)) (gs : List Gate) (h : ℕ) : Prop :=
  ∀ y ∈ D, y ∉ (suppsFrom gs (inputSupps N)).getD h ∅
def OneReader {N : ℕ} (D : Finset (Fin N)) (gs : List Gate) : Prop :=
  (∀ y ∈ D, ∀ p q : ℕ, Reads gs p (y : ℕ) → Reads gs q (y : ℕ) → p = q) ∧
  (∀ y ∈ D, ∀ pn : ℕ, gs[pn]? = some ⟨GateOp.not, [(y : ℕ)]⟩ →
    ∀ p q : ℕ, Reads gs p (N + pn) → Reads gs q (N + pn) → p = q)
def Front {N : ℕ} (D : Finset (Fin N)) (gs : List Gate) (p : ℕ) (g : Gate) (y : Fin N)
    (l h : ℕ) : Prop :=
  gs[p]? = some g ∧ (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
    (g.inputs = [l, h] ∨ g.inputs = [h, l]) ∧ y ∈ D ∧ IsLit N gs y l ∧ DFree D gs h
def StmtFront : Prop :=
  ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (D : Finset (Fin (n + 1))) (gs : List Gate)
    (o : ℕ), DeepHyp F D → D.Nonempty → Least (n + 1) F gs o → OneReader D gs →
    ∃ (p : ℕ) (g : Gate) (y : Fin (n + 1)) (l h : ℕ), Front D gs p g y l h ∧ o ≠ n + 1 + p
def StmtWin : Prop :=
  ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (D : Finset (Fin (n + 1))) (gs : List Gate)
    (o p : ℕ) (g : Gate) (y : Fin (n + 1)) (l h : ℕ),
    DeepHyp F D → Least (n + 1) F gs o → OneReader D gs → Front D gs p g y l h →
    (g.op = GateOp.or → ∀ x : Fin (n + 1) → Bool, vl gs x h = true → F x = true) ∧
    (g.op = GateOp.and →
      (∀ x : Fin (n + 1) → Bool, vl gs x h = false → F x = true) ∧ n + 1 ≤ h)
def StmtTwo : Prop :=
  ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (D : Finset (Fin (n + 1))) (gs : List Gate)
    (o p : ℕ) (g : Gate) (y : Fin (n + 1)) (l h : ℕ),
    DeepHyp F D → Least (n + 1) F gs o → OneReader D gs → Front D gs p g y l h →
    g.op = GateOp.and → (∃ r, r ≠ p ∧ Reads gs r h) →
    ∃ (r : ℕ) (g' : Gate) (q : ℕ), r ≠ p ∧ gs[r]? = some g' ∧ g'.op = GateOp.and ∧
      (g'.inputs = [q, h] ∨ g'.inputs = [h, q]) ∧
      ∀ t, Reads gs t h → t = p ∨ t = r
def StmtAnd : Prop :=
  ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (gs : List Gate) (o p ph l : ℕ) (g : Gate)
    (y : Fin (n + 1)),
    Least (n + 1) F gs o →
    (∀ b : Bool, ∃ x x' : Fin (n + 1) → Bool,
      F (Function.update x y b) ≠ F (Function.update x' y b)) →
    Dep F y → gs[p]? = some g → g.op = GateOp.and →
    (g.inputs = [l, n + 1 + ph] ∨ g.inputs = [n + 1 + ph, l]) → IsLit (n + 1) gs y l →
    ph < gs.length → (∀ t, Reads gs t (n + 1 + ph) → t = p) →
    o ≠ n + 1 + p → o ≠ n + 1 + ph →
    (l = (y : ℕ) → Drop F y false 3 gs.length) ∧
    (l ≠ (y : ℕ) → Drop F y true 4 gs.length)
def StmtExt : Prop :=
  ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (D : Finset (Fin (n + 1))) (s : ℕ),
    DeepHyp F D → D.Nonempty → HasCircuitSize (n + 1) F s →
    ∃ (gs : List Gate) (o : ℕ), Least (n + 1) F gs o ∧ gs.length ≤ s ∧
      (¬ OneReader D gs ∨
        ∃ (p : ℕ) (g : Gate) (y : Fin (n + 1)) (l h : ℕ), Front D gs p g y l h ∧
          g.op = GateOp.and ∧ n + 1 ≤ h ∧ o ≠ n + 1 + p ∧ ∀ t, Reads gs t h → t = p)
def StmtML : Prop :=
  ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (D : Finset (Fin (n + 1))) (s : ℕ),
    DeepHyp F D → D.Nonempty → HasCircuitSize (n + 1) F s →
    ∃ y ∈ D,
      (∃ s' : ℕ, s' + 3 ≤ s ∧
        HasCircuitSize (n + 1) (fun x => F (Function.update x y false)) s') ∨
      (∃ s' : ℕ, s' + 4 ≤ s ∧
        HasCircuitSize (n + 1) (fun x => F (Function.update x y true)) s')
def StmtLB : Prop :=
  ∀ (n k s : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)),
    (∀ (v : Fin n) (c : G.Walk v v), c.IsCycle → 7 ≤ c.length) →
    (∀ u v : Fin n, u ≠ v → 3 ≤ (G.neighborSet u).ncard → 3 ≤ (G.neighborSet v).ncard →
      ∀ p : G.Walk u v, 7 ≤ p.length) →
    (∀ i j : Fin n, G.Adj i j → i ∉ A) →
    (A.Nonempty ∨ ∃ i j : Fin n, G.Adj i j) →
    (∀ T : Finset (Fin n), (∀ i j : Fin n, G.Adj i j → i ∈ T ∨ j ∈ T) → k ≤ T.card) →
    HasCircuitSize n
      (fun x : Fin n → Bool => @decide ((∃ a ∈ A, x a = true) ∨
        ∃ i j : Fin n, G.Adj i j ∧ x i = true ∧ x j = true) (Classical.propDecidable _)) s →
    A.card + G.edgeSet.ncard + k ≤ s + 1
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136262.Maj.Helpers
open PEqualNP.Outside.L_meta_136262.Maj.Helpers.Readers
theorem rdel_length (N p a : ℕ) (gs : List Gate) (hp : p < gs.length) :
    (rdel N p a gs).length + 1 = gs.length := by
  simp [rdel]; omega
theorem rdel_get_lt (N p a : ℕ) (gs : List Gate) (hp : p < gs.length) (j : ℕ) (hj : j < p) :
    (rdel N p a gs)[j]? = gs[j]? := by
  unfold rdel
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hj]
theorem rdel_get_ge (N p a : ℕ) (gs : List Gate) (hp : p < gs.length) (j : ℕ) (hj : p ≤ j) :
    (rdel N p a gs)[j]? =
      (gs[j + 1]?).map fun g => (⟨g.op, g.inputs.map (rd N p a)⟩ : Gate) := by
  unfold rdel
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_take, List.getElem?_map, List.getElem?_drop]
  congr 2
  omega
theorem vl_append_lt {N : ℕ} (gs gs' : List Gate) (x : Fin N → Bool) (w : ℕ)
    (hw : w < N + gs.length) : vl (gs ++ gs') x w = vl gs x w := by
  unfold vl
  rw [wiresFrom_append, getD_wiresFrom _ _ w (by rw [length_wiresFrom]; simp; omega)]
theorem rd_lt (N p a w : ℕ) (hw : w < N + p) : rd N p a w = w := by
  simp [rd, hw]
theorem rd_eq (N p a : ℕ) : rd N p a (N + p) = a := by
  simp [rd]
theorem rd_gt (N p a w : ℕ) (hw : N + p < w) : rd N p a w = w - 1 := by
  unfold rd
  split_ifs <;> omega
theorem rdel_clean (N p a : ℕ) (gs : List Gate) (hcl : CleanL N gs) (hp : p < gs.length)
    (ha : a < N + p) : CleanL N (rdel N p a gs) := by
  intro j g hj
  by_cases hjp : j < p
  · rw [rdel_get_lt N p a gs hp j hjp] at hj
    exact hcl j g hj
  · rw [rdel_get_ge N p a gs hp j (by omega)] at hj
    obtain ⟨g0, hg0, rfl⟩ := Option.map_eq_some_iff.1 hj
    have hc := hcl (j + 1) g0 hg0
    have hmap : ∀ i, i < N + (j + 1) → rd N p a i < N + j := by
      intro i hi
      unfold rd
      split_ifs <;> omega
    rcases hc with ⟨h1, i, hi, h2⟩ | ⟨h1, i, k, hi, hk, h2⟩
    · exact Or.inl ⟨h1, rd N p a i, hmap i hi, by simp [h2]⟩
    · exact Or.inr ⟨h1, rd N p a i, rd N p a k, hmap i hi, hmap k hk, by simp [h2]⟩
theorem rdel_prefix (N p a : ℕ) (gs : List Gate) (hcl : CleanL N gs) (hp : p < gs.length)
    (ha : a < N + p) (x : Fin N → Bool) :
    ∀ w : ℕ, w < N + p → vl (rdel N p a gs) x w = vl gs x w := by
  have hcl' := rdel_clean N p a gs hcl hp ha
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases hwN : w < N
    · rw [vl_input _ x w hwN, vl_input _ x w hwN]
    · obtain ⟨j, rfl⟩ : ∃ j, w = N + j := ⟨w - N, by omega⟩
      have hj : j < p := by omega
      obtain ⟨g, hg⟩ : ∃ g, gs[j]? = some g := ⟨gs[j], List.getElem?_eq_getElem (by omega)⟩
      have hg' : (rdel N p a gs)[j]? = some g := by rw [rdel_get_lt N p a gs hp j hj, hg]
      rw [vl_gate _ hcl' x j g hg', vl_gate _ hcl x j g hg]
      congr 1
      apply List.map_congr_left
      intro i hi
      exact ih i ((hcl j g hg).lt i hi) (by have := (hcl j g hg).lt i hi; omega)
theorem rdel_all (N p a : ℕ) (gs : List Gate) (hcl : CleanL N gs) (hp : p < gs.length)
    (ha : a < N + p) (x : Fin N → Bool) (hx : vl gs x (N + p) = vl gs x a) :
    ∀ w : ℕ, vl (rdel N p a gs) x (rd N p a w) = vl gs x w := by
  have hcl' := rdel_clean N p a gs hcl hp ha
  have hlen := rdel_length N p a gs hp
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rcases lt_trichotomy w (N + p) with hw | rfl | hw
    · rw [rd_lt N p a w hw]
      exact rdel_prefix N p a gs hcl hp ha x w hw
    · rw [rd_eq, hx]
      exact rdel_prefix N p a gs hcl hp ha x a ha
    · rw [rd_gt N p a w hw]
      obtain ⟨j, rfl⟩ : ∃ j, w = N + (j + 1) := ⟨w - N - 1, by omega⟩
      have e : N + (j + 1) - 1 = N + j := by omega
      rw [e]
      by_cases hjl : j + 1 < gs.length
      · obtain ⟨g, hg⟩ : ∃ g, gs[j + 1]? = some g := ⟨gs[j + 1], List.getElem?_eq_getElem hjl⟩
        have hg' : (rdel N p a gs)[j]? = some ⟨g.op, g.inputs.map (rd N p a)⟩ := by
          rw [rdel_get_ge N p a gs hp j (by omega), hg]; rfl
        rw [vl_gate _ hcl' x j _ hg', vl_gate _ hcl x (j + 1) g hg]
        simp only [List.map_map]
        congr 1
        apply List.map_congr_left
        intro i hi
        exact ih i ((hcl (j + 1) g hg).lt i hi)
      · rw [vl_beyond _ x _ (by omega), vl_beyond _ x _ (by omega)]
theorem stmtRD : StmtRD := by
  intro N gs p a hcl hp ha
  exact ⟨rdel_clean N p a gs hcl hp ha, rdel_length N p a gs hp,
    fun x w hw => rdel_prefix N p a gs hcl hp ha x w hw,
    fun x hx w => rdel_all N p a gs hcl hp ha x hx w⟩
theorem TailGE.zero (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) : TailGE N F gs 0 :=
  ⟨Nat.zero_le _, fun j h1 h2 => absurd h2 (by omega)⟩
theorem TailGE.mono {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {t t' : ℕ}
    (h : TailGE N F gs t) (ht : t' ≤ t) : TailGE N F gs t' :=
  ⟨le_trans ht h.1, fun j h1 h2 => h.2 j (by omega) h2⟩
theorem TailGE.le {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {t : ℕ}
    (h : TailGE N F gs t) : t ≤ gs.length := h.1
theorem TailGE.lt_of_not {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {t p : ℕ}
    (h : TailGE N F gs t) (hp : p < gs.length) (hn : ¬ TailOK N F gs p) : p + t < gs.length := by
  by_contra hc
  exact hn (h.2 p (by omega) hp)
theorem tailGE_rdel_app (N : ℕ) (F : (Fin N → Bool) → Bool) (gs new : List Gate) (p a t : ℕ)
    (S : (Fin N → Bool) → Prop) (hcl : CleanL N gs) (hp : p < gs.length) (ha : a < N + p)
    (ht : TailGE N F gs t) (hpt : p + t < gs.length)
    (hS : ∀ x, S x → vl gs x (N + p) = vl gs x a) (hF : ∀ x, ¬ S x → F x = true)
    (hnew : ∀ i, i < new.length → TailOK N F (rdel N p a gs ++ new) (gs.length - 1 + i)) :
    TailGE N F (rdel N p a gs ++ new) (t + new.length) := by
  have hlen := rdel_length N p a gs hp
  have hl' : (rdel N p a gs ++ new).length = gs.length - 1 + new.length := by
    simp; omega
  refine ⟨by rw [hl']; omega, ?_⟩
  intro j h1 h2
  rw [hl'] at h1 h2
  by_cases hj : gs.length - 1 ≤ j
  · have := hnew (j - (gs.length - 1)) (by omega)
    rwa [show gs.length - 1 + (j - (gs.length - 1)) = j by omega] at this
  · have hok := ht.2 (j + 1) (by omega) (by omega)
    obtain ⟨g, hg, hop⟩ := hok
    have hj' : (rdel N p a gs ++ new)[j]? = some ⟨g.op, g.inputs.map (rd N p a)⟩ := by
      rw [List.getElem?_append_left (by omega), rdel_get_ge N p a gs hp j (by omega), hg]; rfl
    refine ⟨_, hj', ?_⟩
    rcases hop with hop | ⟨hop, hbel⟩
    · exact Or.inl hop
    · refine Or.inr ⟨hop, fun x hx => ?_⟩
      by_cases hSx : S x
      · apply hbel x
        rw [← rdel_all N p a gs hcl hp ha x (hS x hSx) (N + (j + 1)),
          rd_gt N p a _ (by omega), show N + (j + 1) - 1 = N + j by omega,
          ← vl_append_lt (rdel N p a gs) new x (N + j) (by omega)]
        exact hx
      · exact hF x hSx
theorem least_of {N : ℕ} {F : (Fin N → Bool) → Bool} {gs gs0 : List Gate} {o o0 : ℕ}
    (h0 : Least N F gs0 o0) (hcl : CleanL N gs) (hev : ∀ x, vl gs x o = F x)
    (hle : gs.length ≤ gs0.length) : Least N F gs o :=
  ⟨hcl, hev, fun gs' o' hc he => le_trans hle (h0.hmin gs' o' hc he)⟩
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136262.Maj.Helpers
open PEqualNP.Outside.L_meta_136262.Maj.Helpers.Readers
theorem deepHyp_nc {N : ℕ} {F : (Fin N → Bool) → Bool} {D : Finset (Fin N)}
    (hD : DeepHyp F D) (hne : D.Nonempty) : ∃ x y : Fin N → Bool, F x ≠ F y := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨x, x', h⟩ := hD.nc y hy false
  exact ⟨_, _, h⟩
theorem deepHyp_dep {N : ℕ} {F : (Fin N → Bool) → Bool} {D : Finset (Fin N)}
    (hD : DeepHyp F D) {y : Fin N} (hy : y ∈ D) : Dep F y := by
  have h0 : F (zeroOn D (fun _ => false)) = false := by
    have : zeroOn D (fun _ : Fin N => false) = fun _ => false := by
      funext i; simp [zeroOn]
    rw [this]; exact hD.zero
  obtain ⟨x', -, hx'y, hF, hF'⟩ := hD.win y hy _ h0
  refine ⟨x', ?_⟩
  rw [hx'y, hF, show (!false) = true from rfl, hF']
  simp
theorem least_len {N : ℕ} {F : (Fin N → Bool) → Bool} {gs gs' : List Gate} {o o' : ℕ}
    (L : Least N F gs o) (L' : Least N F gs' o') : gs.length = gs'.length :=
  le_antisymm (L.hmin gs' o' L'.hcl L'.hev) (L'.hmin gs o L.hcl L.hev)
theorem vl_bin {N : ℕ} (gs : List Gate) (hcl : CleanL N gs) (x : Fin N → Bool) (p l h : ℕ)
    (g : Gate) (hg : gs[p]? = some g) (hin : g.inputs = [l, h] ∨ g.inputs = [h, l]) :
    (g.op = GateOp.or → vl gs x (N + p) = (vl gs x l || vl gs x h)) ∧
    (g.op = GateOp.and → vl gs x (N + p) = (vl gs x l && vl gs x h)) := by
  rw [vl_gate gs hcl x p g hg]
  constructor <;> intro hop <;> rw [hop] <;>
    rcases hin with e | e <;> rw [e] <;> simp [GateOp.eval, Bool.or_comm, Bool.and_comm]
theorem not_tailOK_or {n : ℕ} {F : (Fin (n + 1) → Bool) → Bool} {D : Finset (Fin (n + 1))}
    {gs : List Gate} {o p : ℕ} {g : Gate} {y : Fin (n + 1)} {l h : ℕ}
    (hD : DeepHyp F D) (L : Least (n + 1) F gs o) (hf : Front D gs p g y l h)
    (hop : g.op = GateOp.or) : ¬ TailOK (n + 1) F gs p := by
  obtain ⟨hg, -, hin, hy, hlit, -⟩ := hf
  rintro ⟨g', hg', hop' | ⟨-, hbel⟩⟩
  · rw [hg] at hg'; cases hg'; rw [hop] at hop'; cases hop'
  · rw [hg] at hg'; cases hg'
    have key : ∀ b : Bool, (∀ x : Fin (n + 1) → Bool, x y = b → vl gs x l = true) → False := by
      intro b hb
      obtain ⟨x, x', hne⟩ := hD.nc y hy b
      have : ∀ z : Fin (n + 1) → Bool, F (Function.update z y b) = true := by
        intro z
        apply hbel
        rw [(vl_bin gs L.hcl _ p l h g hg hin).1 hop, hb _ (by simp)]
        rfl
      exact hne (by rw [this, this])
    rcases hlit with rfl | ⟨pn, rfl, hpn⟩
    · apply key true
      intro x hx
      rw [vl_input gs x y y.isLt]
      simpa using hx
    · apply key false
      intro x hx
      rw [vl_not gs L.hcl x pn _ hpn y rfl rfl, vl_input gs x y y.isLt]
      simpa using hx
theorem stmtExt (hLift : StmtLift) (hX : StmtXMove) (hFront : StmtFront) (hWin : StmtWin)
    (hTwo : StmtTwo) : StmtExt := by
  classical
  intro n F D s hD hne hs
  have hnc := deepHyp_nc hD hne
  obtain ⟨gs0, o0, L0, hl0⟩ := exists_least (n + 1) F s hnc hs
  let P : ℕ → Prop := fun t => ∃ (gs : List Gate) (o : ℕ), Least (n + 1) F gs o ∧
    TailGE (n + 1) F gs t
  have hP0 : P 0 := ⟨gs0, o0, L0, TailGE.zero _ _ _⟩
  have hbound : ∀ t, P t → t ≤ gs0.length := by
    rintro t ⟨gs, o, L, ht⟩
    exact (least_len L L0) ▸ ht.le
  set M := Nat.findGreatest P gs0.length with hM
  obtain ⟨gs, o, L, ht⟩ : P M := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax : ∀ t, P t → t ≤ M := fun t h => Nat.le_findGreatest (hbound t h) h
  refine ⟨gs, o, L, by rw [least_len L L0]; exact hl0, ?_⟩
  by_contra hstop
  push Not at hstop
  obtain ⟨hone, hnoand⟩ := hstop
  obtain ⟨p, g, y, l, h, hf, hop⟩ := hFront n F D gs o hD hne L hone
  have hw := hWin n F D gs o p g y l h hD L hone hf
  obtain ⟨hg, hor, hin, -, -, -⟩ := id hf
  rcases hor with hand | hor
  ·
    obtain ⟨hbel, hhN⟩ := hw.2 hand
    obtain ⟨t, htr, htp⟩ := hnoand p g y l h hf hand hhN hop
    obtain ⟨r, g', q, hrp, hg', hand', hin', -⟩ :=
      hTwo n F D gs o p g y l h hD L hone hf hand ⟨t, htp, htr⟩
    obtain ⟨gs', o', L', ht'⟩ : P (M + 2) := by
      rcases lt_or_gt_of_ne hrp with hlt | hlt
      · obtain ⟨gs', o', L', ht'⟩ :=
          hX (n + 1) F gs o r p q l h g' g L hnc hlt hg' hand' hin' hg hand hin hbel
        exact ⟨gs', o', L', ht' M ht⟩
      · obtain ⟨gs', o', L', ht'⟩ :=
          hX (n + 1) F gs o p r l q h g g' L hnc hlt hg hand hin hg' hand' hin' hbel
        exact ⟨gs', o', L', ht' M ht⟩
    have := hmax _ ⟨gs', o', L', ht'⟩
    omega
  ·
    have hbel := hw.1 hor
    obtain ⟨L', ht'⟩ := hLift (n + 1) F gs o p l h g L hnc hg hor hin hbel
    have := hmax _ ⟨_, _, L', ht' (not_tailOK_or hD L hf hor) M ht⟩
    omega
theorem stmtML (hAnd : StmtAnd) (hExt : StmtExt) : StmtML := by
  intro n F D s hD hne hs
  have hnc := deepHyp_nc hD hne
  obtain ⟨gs, o, L, hls, halt⟩ := hExt n F D s hD hne hs
  rcases halt with hone | ⟨p, g, y, l, h, hf, hand, hhN, hop, honly⟩
  · simp only [OneReader, not_and_or] at hone
    push Not at hone
    rcases hone with ⟨y, hy, p, q, hp, hq, hpq⟩ | ⟨y, hy, pn, hpn, p, q, hp, hq, hpq⟩
    · refine ⟨y, hy, ?_⟩
      rcases L.two_readers y (hD.nc y hy) p q hpq hp hq with
        ⟨h3, -⟩ | ⟨h4, -⟩ | ⟨-, h4⟩
      · exact Or.inl (h3.mono le_rfl hls)
      · exact Or.inl (h4.mono (by omega) hls)
      · exact Or.inr (h4.mono le_rfl hls)
    · refine ⟨y, hy, Or.inl ?_⟩
      exact (L.not_two_readers y (hD.nc y hy) pn _ hpn rfl (by simp) p q hpq hp hq).1.mono
        le_rfl hls
  · obtain ⟨hg, -, hin, hy, hlit, hfree⟩ := hf
    refine ⟨y, hy, ?_⟩
    have hrd : Reads gs p h := ⟨g, hg, by rcases hin with e | e <;> rw [e] <;> simp⟩
    have hhlt := reads_lt L.hcl hrd
    have hplt := reads_len hrd
    have hdep := deepHyp_dep hD hy
    have hoh : o ≠ h := by
      rintro rfl
      obtain ⟨x, hx⟩ := hdep
      apply hx
      rw [← L.hev, ← L.hev]
      exact (agree_wiresFrom (Function.update x y (!x y)) x gs _ _ _
        (agree_inputs _ _)).2.2 o (by
          intro k hk
          have : k ≠ y := fun e => hfree y hy (e ▸ hk)
          simp [Function.update_of_ne this])
    obtain ⟨ph, rfl⟩ : ∃ ph, h = n + 1 + ph := ⟨h - (n + 1), by omega⟩
    have hA := hAnd n F gs o p ph l g y L (hD.nc y hy) hdep hg hand hin hlit (by omega)
      honly hop hoh
    by_cases hl : l = (y : ℕ)
    · exact Or.inl ((hA.1 hl).mono le_rfl hls)
    · exact Or.inr ((hA.2 hl).mono le_rfl hls)
end Maj.EdgeFn
namespace Maj.Helpers.TableSearch
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
def gt (M : ℕ) : GateOp → List ℕ → ℕ
  | GateOp.and, [] => M
  | GateOp.and, [a] => a
  | GateOp.and, a :: b :: _ => a &&& b
  | GateOp.or, [] => 0
  | GateOp.or, [a] => a
  | GateOp.or, a :: b :: _ => a ||| b
  | GateOp.not, [] => M
  | GateOp.not, a :: _ => M ^^^ a
  | _, _ => 0
def tstep (M : ℕ) (T : List ℕ) (g : Gate) : List ℕ :=
  T ++ [gt M g.op (g.inputs.map fun i => T.getD i 0)]
def tabs (M : ℕ) (T0 : List ℕ) (gs : List Gate) : List ℕ :=
  gs.foldl (tstep M) T0
def GOk (g : Gate) : Prop :=
  (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2
theorem gt_testBit (M p : ℕ) (hM : M.testBit p = true) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (l : List ℕ)
    (hl : l.length ≤ 2) :
    (gt M op l).testBit p = op.eval (l.map fun t => t.testBit p) := by
  match l, hl with
  | [], _ => rcases hop with h | h | h <;> subst h <;> simp [gt, GateOp.eval, hM]
  | [a], _ => rcases hop with h | h | h <;> subst h <;> simp [gt, GateOp.eval, Nat.testBit_xor, hM]
  | [a, b], _ =>
    rcases hop with h | h | h <;> subst h <;>
      simp [gt, GateOp.eval, Nat.testBit_xor, Nat.testBit_land, Nat.testBit_lor, hM]
theorem getD_map_testBit (T : List ℕ) (p i : ℕ) :
    (T.map fun t => t.testBit p).getD i false = (T.getD i 0).testBit p := by
  rw [show false = (0 : ℕ).testBit p by simp, List.getD_map]
theorem wires_tabs (M p : ℕ) (hM : M.testBit p = true) :
    ∀ (gs : List Gate) (T0 : List ℕ), (∀ g ∈ gs, GOk g) →
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          (T0.map fun t => t.testBit p)
        = (tabs M T0 gs).map fun t => t.testBit p := by
  intro gs
  induction gs with
  | nil => intro T0 _; rfl
  | cons g gs ih =>
    intro T0 hok
    have hg := hok g (by simp)
    have e : (T0.map fun t => t.testBit p) ++
        [g.op.eval (g.inputs.map fun i => (T0.map fun t => t.testBit p).getD i false)]
        = (tstep M T0 g).map fun t => t.testBit p := by
      simp only [tstep, List.map_append, List.map_cons, List.map_nil]
      congr 2
      rw [gt_testBit M p hM g.op hg.1 _ (by simpa using hg.2), List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      exact getD_map_testBit T0 p i
    simp only [List.foldl_cons]
    rw [e]
    exact ih _ (fun g' hg' => hok g' (by simp [hg']))
def cands (M : ℕ) (S : List ℕ) : List ℕ :=
  M :: 0 :: ((0 :: S).map (fun a => M ^^^ a) ++ (0 :: S) ++
    ((0 :: S).flatMap fun a => (0 :: S).map fun b => a &&& b) ++
    ((0 :: S).flatMap fun a => (0 :: S).map fun b => a ||| b))
def nub : List ℕ → List ℕ
  | [] => []
  | a :: l => if (nub l).contains a then nub l else a :: nub l
theorem mem_nub (x : ℕ) : ∀ l : List ℕ, x ∈ nub l ↔ x ∈ l := by
  intro l
  induction l with
  | nil => simp [nub]
  | cons a l ih =>
    simp only [nub]
    split
    · rename_i h
      simp only [List.contains_iff_mem] at h
      rw [ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h') <;> [exact (ih.1 h); exact h']
    · simp [ih]
def next (M : ℕ) (S : List ℕ) : List ℕ :=
  nub ((cands M S).filter fun t => !(S.contains t))
def reach (M : ℕ) (good : ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, S => (0 :: S).any good
  | k + 1, S => (0 :: S).any good || (next M S).any fun t => reach M good k (S ++ [t])
theorem cands_mono (M : ℕ) (S S' : List ℕ) (h : ∀ x, x ∈ S → x ∈ S') (t : ℕ)
    (ht : t ∈ cands M S) : t ∈ cands M S' := by
  have h0 : ∀ x, x ∈ (0 :: S) → x ∈ (0 :: S') := by
    intro x hx
    rcases List.mem_cons.1 hx with hx | hx
    · simp [hx]
    · exact List.mem_cons_of_mem _ (h x hx)
  simp only [cands, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  simp only [cands, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap]
  rcases ht with ht | ht | ((⟨a, ha, e⟩ | ht) | ⟨a, ha, b, hb, e⟩) | ⟨a, ha, b, hb, e⟩
  · exact Or.inl ht
  · exact Or.inr (Or.inl ht)
  · refine Or.inr (Or.inr (Or.inl (Or.inl (Or.inl ⟨a, ?_, e⟩))))
    have := h0 a (by simpa using ha); simpa using this
  · refine Or.inr (Or.inr (Or.inl (Or.inl (Or.inr ?_))))
    have := h0 t (by simpa using ht); simpa using this
  · refine Or.inr (Or.inr (Or.inl (Or.inr ⟨a, ?_, b, ?_, e⟩)))
    · have := h0 a (by simpa using ha); simpa using this
    · have := h0 b (by simpa using hb); simpa using this
  · refine Or.inr (Or.inr (Or.inr ⟨a, ?_, b, ?_, e⟩))
    · have := h0 a (by simpa using ha); simpa using this
    · have := h0 b (by simpa using hb); simpa using this
theorem mem_next (M : ℕ) (S : List ℕ) (t : ℕ) : t ∈ next M S ↔ t ∈ cands M S ∧ t ∉ S := by
  simp [next, mem_nub]
theorem any_congr_mem (l l' : List ℕ) (f f' : ℕ → Bool) (hl : ∀ x, x ∈ l ↔ x ∈ l')
    (hf : ∀ x, f x = f' x) : l.any f = l'.any f' := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, e⟩; exact ⟨x, (hl x).1 hx, by rw [← hf]; exact e⟩
  · rintro ⟨x, hx, e⟩; exact ⟨x, (hl x).2 hx, by rw [hf]; exact e⟩
theorem reach_congr (M : ℕ) (good : ℕ → Bool) : ∀ (k : ℕ) (S S' : List ℕ),
    (∀ x, x ∈ S ↔ x ∈ S') → reach M good k S = reach M good k S' := by
  intro k
  induction k with
  | zero =>
    intro S S' h
    simp only [reach]
    exact any_congr_mem _ _ _ _ (by intro x; simp [h]) (fun _ => rfl)
  | succ k ih =>
    intro S S' h
    simp only [reach]
    congr 1
    · exact any_congr_mem _ _ _ _ (by intro x; simp [h]) (fun _ => rfl)
    · apply any_congr_mem
      · intro x
        rw [mem_next, mem_next]
        exact ⟨fun ⟨a, b⟩ => ⟨cands_mono M S S' (fun y => (h y).1) x a, by rwa [← h]⟩,
          fun ⟨a, b⟩ => ⟨cands_mono M S' S (fun y => (h y).2) x a, by rwa [h]⟩⟩
      · intro t
        exact ih _ _ (by intro x; simp [h])
theorem reach_of_zero (M : ℕ) (good : ℕ → Bool) (S : List ℕ) (h : reach M good 0 S = true) :
    ∀ k, reach M good k S = true := by
  intro k
  cases k with
  | zero => exact h
  | succ k => simp only [reach] at h ⊢; simp [h]
theorem reach_succ (M : ℕ) (good : ℕ → Bool) (k : ℕ) (S : List ℕ) :
    reach M good (k + 1) S
      = ((0 :: S).any good || (next M S).any fun t => reach M good k (S ++ [t])) := rfl
theorem reach_mono (M : ℕ) (good : ℕ → Bool) : ∀ (k : ℕ) (S : List ℕ),
    reach M good k S = true → reach M good (k + 1) S = true := by
  intro k
  induction k with
  | zero => intro S h; exact reach_of_zero M good S h 1
  | succ k ih =>
    intro S h
    rw [reach_succ M good k S] at h
    rw [reach_succ M good (k + 1) S]
    simp only [Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with h | ⟨t, ht, e⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, ht, ih _ e⟩
theorem getD_mem_zero (S : List ℕ) (o : ℕ) : S.getD o 0 ∈ (0 :: S) := by
  rw [List.getD_eq_getElem?_getD]
  cases hs : S[o]? with
  | none => simp
  | some v => exact List.mem_cons_of_mem _ (List.mem_of_getElem? hs)
theorem mem_cands_not (M : ℕ) (S : List ℕ) (a : ℕ) (ha : a ∈ (0 :: S)) :
    M ^^^ a ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ha)))))
theorem mem_cands_copy (M : ℕ) (S : List ℕ) (a : ℕ) (ha : a ∈ (0 :: S)) : a ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ ha))))
theorem mem_cands_and (M : ℕ) (S : List ℕ) (a b : ℕ) (ha : a ∈ (0 :: S)) (hb : b ∈ (0 :: S)) :
    a &&& b ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, List.mem_map_of_mem hb⟩))))
theorem mem_cands_or (M : ℕ) (S : List ℕ) (a b : ℕ) (ha : a ∈ (0 :: S)) (hb : b ∈ (0 :: S)) :
    a ||| b ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨a, ha, List.mem_map_of_mem hb⟩)))
theorem gt_mem (M : ℕ) (S : List ℕ) (g : Gate) (hg : GOk g) :
    gt M g.op (g.inputs.map fun i => S.getD i 0) ∈ cands M S := by
  obtain ⟨hop, hl⟩ := hg
  have hm : ∀ i, S.getD i 0 ∈ (0 :: S) := getD_mem_zero S
  generalize g.inputs = ins at hl ⊢
  match ins, hl with
  | [], _ =>
    rcases hop with h | h | h <;> rw [h] <;> simp [gt, cands]
  | [i], _ =>
    rcases hop with h | h | h <;> rw [h] <;> simp only [gt, List.map_cons, List.map_nil]
    · exact mem_cands_copy M S _ (hm i)
    · exact mem_cands_copy M S _ (hm i)
    · exact mem_cands_not M S _ (hm i)
  | [i, j], _ =>
    rcases hop with h | h | h <;> rw [h] <;> simp only [gt, List.map_cons, List.map_nil]
    · exact mem_cands_and M S _ _ (hm i) (hm j)
    · exact mem_cands_or M S _ _ (hm i) (hm j)
    · exact mem_cands_not M S _ (hm i)
theorem reach_sound (M : ℕ) (good : ℕ → Bool) : ∀ (gs : List Gate) (k : ℕ) (S : List ℕ)
    (o : ℕ), gs.length ≤ k → (∀ g ∈ gs, GOk g) → good ((tabs M S gs).getD o 0) = true →
    reach M good k S = true := by
  intro gs
  induction gs with
  | nil =>
    intro k S o _ _ hgood
    apply reach_of_zero
    simp only [reach, List.any_eq_true]
    exact ⟨_, getD_mem_zero S o, hgood⟩
  | cons g gs ih =>
    intro k S o hk hok hgood
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    have hg := hok g (by simp)
    set t := gt M g.op (g.inputs.map fun i => S.getD i 0) with ht
    have h1 : reach M good k' (S ++ [t]) = true :=
      ih k' (S ++ [t]) o (by simpa using hk) (fun g' hg' => hok g' (by simp [hg'])) hgood
    by_cases hin : t ∈ S
    · have e : reach M good k' (S ++ [t]) = reach M good k' S :=
        reach_congr M good k' _ _ (by intro x; simp only [List.mem_append, List.mem_singleton]
                                      constructor
                                      · rintro (h | rfl) <;> assumption
                                      · exact Or.inl)
      exact reach_mono M good k' S (e ▸ h1)
    · simp only [reach, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨t, (mem_next M S t).2 ⟨gt_mem M S g hg, hin⟩, h1⟩
theorem mod_eq_of_testBit (B t tgt : ℕ) (htgt : tgt < 2 ^ B)
    (h : ∀ p, p < B → t.testBit p = tgt.testBit p) : t % 2 ^ B = tgt := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < B
  · simp [hi, h i hi]
  · simp only [hi, decide_false, Bool.false_and]
    symm
    apply Nat.testBit_eq_false_of_lt
    exact lt_of_lt_of_le htgt (Nat.pow_le_pow_right (by norm_num) (by omega))
theorem lower_of_search (n B : ℕ) (f : (Fin n → Bool) → Bool) (T0 : List ℕ) (tgt k : ℕ)
    (htgt : tgt < 2 ^ B)
    (hpt : ∀ p, p < B → ∃ x : Fin n → Bool, List.ofFn x = T0.map (fun t => t.testBit p) ∧
      f x = tgt.testBit p)
    (hsearch : reach (2 ^ B - 1) (fun t => t % 2 ^ B == tgt) k T0 = false) :
    ¬ HasCircuitSize n f k := by
  rintro ⟨C, hC, hsize, hev⟩
  have hok : ∀ g ∈ C.gates, GOk g := by
    intro g hg
    obtain ⟨h1, h2⟩ := hC g hg
    refine ⟨?_, h2⟩
    simpa [Set.mem_insert_iff] using h1
  have hgood : (fun t => t % 2 ^ B == tgt) ((tabs (2 ^ B - 1) T0 C.gates).getD C.output 0)
      = true := by
    simp only [beq_iff_eq]
    apply mod_eq_of_testBit B _ tgt htgt
    intro p hp
    obtain ⟨x, hx, hfx⟩ := hpt p hp
    have hM : (2 ^ B - 1).testBit p = true := by
      rw [Nat.testBit_two_pow_sub_one]; simpa using hp
    have := hev x
    rw [hfx] at this
    rw [← this, Circuit.eval, Circuit.wires, hx, wires_tabs _ p hM _ _ hok,
      getD_map_testBit]
  have := reach_sound (2 ^ B - 1) (fun t => t % 2 ^ B == tgt) C.gates k T0 C.output hsize hok hgood
  rw [hsearch] at this
  exact absurd this (by decide)
end Maj.Helpers.TableSearch
namespace Maj.Exchange
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def StmtExchange : Prop :=
  ∀ (n : ℕ) (C : Circuit) (h : ℕ), FanInTwo C →
    (∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD h false = false →
      circuitFun n C x = true) →
    ∃ D : Circuit, FanInTwo D ∧ circuitFun n D = circuitFun n C ∧
      D.size + C.gates.zipIdx.countP (fun p => decide (h < n + p.2) &&
        (match p.1.op with
         | GateOp.not => p.1.inputs.take 1
         | _ => p.1.inputs).contains h) ≤ C.size + 2
def StmtTwoReaders : Prop :=
  ∀ (n : ℕ) (C : Circuit) (h : ℕ), IsMinimalCircuit n C →
    (∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD h false = false →
      circuitFun n C x = true) →
    C.gates.zipIdx.countP (fun p => decide (h < n + p.2) &&
        (match p.1.op with
         | GateOp.not => p.1.inputs.take 1
         | _ => p.1.inputs).contains h) ≤ 2
def StmtExchangeShape : Prop :=
  ∀ (n : ℕ) (C : Circuit) (h : ℕ), FanInTwo C →
    (∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD h false = false →
      circuitFun n C x = true) →
    ∃ (D : Circuit) (k : ℕ) (σ : ℕ → ℕ) (o : ℕ),
      FanInTwo D ∧ circuitFun n D = circuitFun n C ∧
      k + C.gates.zipIdx.countP (fun p => decide (h < n + p.2) &&
        (match p.1.op with
         | GateOp.not => p.1.inputs.take 1
         | _ => p.1.inputs).contains h) = C.size ∧
      D.gates.length = k + 2 ∧ D.output = n + k + 1 ∧
      D.gates[k]? = some ⟨GateOp.not, [h]⟩ ∧
      D.gates[k + 1]? = some ⟨GateOp.or, [o, n + k]⟩ ∧
      StrictMono σ ∧
      (∀ i, i < k → ∃ g gD, C.gates[σ i]? = some g ∧ D.gates[i]? = some gD ∧
        gD.op = g.op ∧
        ¬ (decide (h < n + σ i) &&
          (match g.op with
           | GateOp.not => g.inputs.take 1
           | _ => g.inputs).contains h) = true ∧
        ∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD h false = true →
          (D.wires (List.ofFn x)).getD (n + i) false =
            (C.wires (List.ofFn x)).getD (n + σ i) false)
theorem twoReaders_of_exchange (hE : StmtExchange) : StmtTwoReaders := by
  intro n C h hmin hcov
  obtain ⟨D, hD, hfun, hsize⟩ := hE n C h hmin.1 hcov
  have := hmin.2 D hD hfun
  omega
def nand3C : Circuit :=
  ⟨[⟨GateOp.and, [0, 1]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.not, [4]⟩], 5⟩
theorem nand3C_hyp :
    FanInTwo nand3C ∧
    (∀ x : Fin 3 → Bool, (nand3C.wires (List.ofFn x)).getD 3 false = false →
      circuitFun 3 nand3C x = true) ∧
    nand3C.gates.zipIdx.countP (fun p => decide (3 < 3 + p.2) &&
        (match p.1.op with
         | GateOp.not => p.1.inputs.take 1
         | _ => p.1.inputs).contains 3) = 1 ∧
    3 ≠ nand3C.output ∧
    (∃ x y : Fin 3 → Bool, circuitFun 3 nand3C x ≠ circuitFun 3 nand3C y) ∧
    (∃ x : Fin 3 → Bool, circuitFun 3 nand3C x ≠ !(nand3C.wires (List.ofFn x)).getD 3 false) := by
  refine ⟨?_, by decide, by decide, by decide, ⟨fun _ => true, fun _ => false, by decide⟩,
    ⟨fun i => decide (i ≠ 2), by decide⟩⟩
  intro g hg
  simp only [nand3C, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp
open PEqualNP.Outside.L_meta_136262.Maj.Helpers.TableSearch in
theorem nand3C_minimal : IsMinimalCircuit 3 nand3C := by
  have hlow : ¬ HasCircuitSize 3 (circuitFun 3 nand3C) 2 := by
    apply lower_of_search 3 8 _ [170, 204, 240] 127 2 (by norm_num) _ (by decide +kernel)
    have key : ∀ p, p < 8 → (List.ofFn fun i : Fin 3 => p.testBit i)
        = [170, 204, 240].map (fun t : ℕ => t.testBit p) ∧
        circuitFun 3 nand3C (fun i => p.testBit i) = Nat.testBit 127 p := by decide
    exact fun p hp => ⟨_, key p hp⟩
  refine ⟨nand3C_hyp.1, fun D hD hfun => ?_⟩
  by_contra hlt
  exact hlow ⟨D, hD, by simp [nand3C, Circuit.size] at hlt ⊢; omega,
    fun x => congrFun hfun x⟩
def n4C : Circuit :=
  ⟨[⟨GateOp.and, [0, 4]⟩, ⟨GateOp.and, [1, 4]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.or, [8, 3]⟩, ⟨GateOp.and, [9, 10]⟩], 11⟩
theorem n4C_hyp :
    (∀ x : Fin 5 → Bool, (n4C.wires (List.ofFn x)).getD 4 false = false →
      circuitFun 5 n4C x = true) ∧
    n4C.gates.zipIdx.countP (fun p => decide (4 < 5 + p.2) &&
        (match p.1.op with
         | GateOp.not => p.1.inputs.take 1
         | _ => p.1.inputs).contains 4) = 2 := by
  refine ⟨?_, by decide⟩
  decide +kernel
def StmtTwoReadersSyntactic : Prop :=
  ∀ (n : ℕ) (C : Circuit) (h : ℕ), IsMinimalCircuit n C →
    (∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD h false = false →
      circuitFun n C x = true) →
    (C.gates.filter fun g => g.inputs.contains h).length ≤ 2
def synC : Circuit :=
  ⟨[⟨GateOp.not, [1, 2]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.and, [2, 4]⟩, ⟨GateOp.not, [5, 2]⟩], 6⟩
open PEqualNP.Outside.L_meta_136262.Maj.Helpers.TableSearch in
theorem synC_minimal : IsMinimalCircuit 3 synC := by
  have hlow : ¬ HasCircuitSize 3 (circuitFun 3 synC) 3 := by
    apply lower_of_search 3 8 _ [170, 204, 240] 79 3 (by norm_num) _ (by decide +kernel)
    have key : ∀ p, p < 8 → (List.ofFn fun i : Fin 3 => p.testBit i)
        = [170, 204, 240].map (fun t : ℕ => t.testBit p) ∧
        circuitFun 3 synC (fun i => p.testBit i) = Nat.testBit 79 p := by decide
    exact fun p hp => ⟨_, key p hp⟩
  refine ⟨?_, fun D hD hfun => ?_⟩
  · intro g hg
    simp only [synC, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · by_contra hlt
    exact hlow ⟨D, hD, by simp [synC, Circuit.size] at hlt ⊢; omega,
      fun x => congrFun hfun x⟩
theorem not_twoReadersSyntactic : ¬ StmtTwoReadersSyntactic := by
  intro hS
  have := hS 3 synC 2 synC_minimal (by decide)
  revert this
  decide
theorem synC_semantic :
    synC.gates.zipIdx.countP (fun p => decide (2 < 3 + p.2) &&
        (match p.1.op with
         | GateOp.not => p.1.inputs.take 1
         | _ => p.1.inputs).contains 2) = 1 := by
  decide
end Maj.Exchange
namespace Maj.Exchange
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136262.Maj.Helpers
theorem elim_prefix (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    ∃ t : List Gate, (elim n gs acc).2 = acc.2 ++ t := by
  induction gs with
  | nil => intro acc; exact ⟨[], by simp [elim]⟩
  | cons g gs ih =>
    intro acc
    obtain ⟨t, ht⟩ := ih (elimStep n acc g)
    refine ⟨(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList ++ t, ?_⟩
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ht]
    simp [elimStep]
theorem elim_count (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length →
    (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (elim n gs acc).2.length + gs.countP (fun g => g.inputs.contains k)
      ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _; simp [elim]
  | cons g gs ih =>
    intro acc hok hk hc
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons, List.countP_cons]
    have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (by simp [elimStep]; omega)
      (by
        obtain ⟨c, hc⟩ := hc
        refine ⟨c, ?_⟩
        simp only [elimStep]
        rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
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
      have hct : g.inputs.contains k = true := by simpa using hkg
      simp only [hct, ↓reduceIte]
      omega
    · have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      have hct : g.inputs.contains k = false := by simpa using hkg
      simp only [hct, Bool.false_eq_true, ↓reduceIte]
      omega
theorem countP_zipIdx_le (n h : ℕ) (f : Gate → Bool) : ∀ (l : List Gate) (m : ℕ),
    (l.zipIdx m).countP (fun p => decide (h < n + p.2) && f p.1)
      ≤ (l.drop (h + 1 - n - m)).countP f := by
  intro l
  induction l with
  | nil => intro m; simp
  | cons a l ih =>
    intro m
    rw [List.zipIdx_cons, List.countP_cons]
    have := ih (m + 1)
    by_cases hd : h + 1 - n - m = 0
    · rw [hd, List.drop_zero, List.countP_cons]
      have e : h + 1 - n - (m + 1) = 0 := by omega
      rw [e, List.drop_zero] at this
      have hlt : h < n + m := by omega
      by_cases hfa : f a = true <;> simp [hlt, hfa] <;> omega
    · obtain ⟨d, hd'⟩ : ∃ d, h + 1 - n - m = d + 1 := ⟨h + 1 - n - m - 1, by omega⟩
      rw [hd', List.drop_succ_cons]
      have e : h + 1 - n - (m + 1) = d := by omega
      rw [e] at this
      have hlt : ¬ h < n + m := by omega
      simp [hlt]
      exact this
theorem eff_eq (g : Gate) :
    (match g.op with
     | GateOp.not => g.inputs.take 1
     | _ => g.inputs) = (normGate g).inputs := by
  obtain ⟨op, ins⟩ := g
  cases op <;> rfl
def startStats (m h : ℕ) : List Stat :=
  (List.range m).map fun i => if i = h then Stat.const true else Stat.wire i
theorem startStats_getD (m h i : ℕ) :
    (startStats m h).getD i (Stat.const false) =
      if i < m then (if i = h then Stat.const true else Stat.wire i) else Stat.const false := by
  unfold startStats
  by_cases hi : i < m
  · simp [hi]
  · rw [List.getD_eq_default _ _ (by simp; omega)]; simp [hi]
theorem inv_start (n h : ℕ) (pre : List Gate) (y : List Bool) (hy : y.length = n)
    (hh : (wiresFrom pre y).getD h false = true) :
    Inv n y (wiresFrom pre y) (startStats (n + pre.length) h, pre) := by
  have lw : (wiresFrom pre y).length = n + pre.length := by rw [length_wiresFrom, hy]
  refine ⟨by simp [startStats, lw], ?_⟩
  intro i
  rw [startStats_getD]
  by_cases hi : i < n + pre.length
  · by_cases hih : i = h
    · subst hih; simp only [hi, ite_true]; exact ⟨trivial, hh.symm⟩
    · simp only [hi, hih, ite_true, ite_false]; exact ⟨hi, rfl⟩
  · simp only [hi, ite_false]
    exact ⟨trivial, by rw [List.getD_eq_default _ _ (by omega)]; rfl⟩
theorem exchange_core (n : ℕ) (C : Circuit) (h : ℕ) (f : Gate → Bool)
    (hf : ∀ g, f g = (normGate g).inputs.contains h) (hC : FanInTwo C)
    (hcov : ∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD h false = false →
      circuitFun n C x = true) :
    ∃ D : Circuit, FanInTwo D ∧ circuitFun n D = circuitFun n C ∧
      D.size + C.gates.zipIdx.countP (fun p => decide (h < n + p.2) && f p.1)
        ≤ C.size + 2 := by
  set r := C.gates.zipIdx.countP (fun p => decide (h < n + p.2) && f p.1) with hr
  have hrle : r ≤ (C.gates.drop (h + 1 - n)).countP
      (fun g => (normGate g).inputs.contains h) := by
    have := countP_zipIdx_le n h f C.gates 0
    simp only [Nat.sub_zero] at this
    rw [hr]
    refine le_trans this (le_of_eq ?_)
    apply List.countP_congr
    intro g _
    rw [hf]
  have hrs : r ≤ C.gates.length := by
    refine le_trans hrle (le_trans (List.countP_le_length) ?_)
    simp
  have hconst : (∀ x : Fin n → Bool, circuitFun n C x = true) →
      ∃ D : Circuit, FanInTwo D ∧ circuitFun n D = circuitFun n C ∧ D.size + r ≤ C.size + 2 := by
    intro hT
    refine ⟨⟨[⟨GateOp.and, []⟩], n⟩, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
      subst hg; simp
    · funext x
      rw [hT x]
      show (wiresFrom [⟨GateOp.and, []⟩] (List.ofFn x)).getD n false = true
      simp [wiresFrom, GateOp.eval]
    · simp only [Circuit.size, List.length_cons, List.length_nil]
      omega
  by_cases hex : ∃ x0 : Fin n → Bool, (C.wires (List.ofFn x0)).getD h false = true
  swap
  · apply hconst
    intro x
    apply hcov x
    push Not at hex
    simpa using hex x
  obtain ⟨x0, hx0⟩ := hex
  have hhs : h < n + C.size := by
    by_contra hlt
    rw [List.getD_eq_default _ _ (by
      rw [wires_eq, length_wiresFrom]; simp [Circuit.size] at hlt ⊢; omega)] at hx0
    cases hx0
  set k := h + 1 - n with hk
  have hks : k ≤ C.gates.length := by simp [Circuit.size] at hhs; omega
  have hhk : h < n + k := by omega
  set gs := C.gates.map normGate with hgs
  set pre := gs.take k with hpre
  set post := gs.drop k with hpost
  have hlpre : pre.length = k := by simp [hpre, hgs]; omega
  have hlpost : post.length = C.gates.length - k := by simp [hpost, hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (hC g0 hg0)
  have hnokpost : ∀ g ∈ post, NOk g := fun g hg => hnok g (List.mem_of_mem_drop hg)
  have hokpre : ∀ g ∈ pre, Ok g := fun g hg => (hnok g (List.mem_of_mem_take hg)).1
  have hwC : ∀ y : List Bool, C.wires y = wiresFrom post (wiresFrom pre y) := by
    intro y
    rw [← wiresFrom_append, hpre, hpost, List.take_append_drop, hgs, wiresFrom_norm]; rfl
  have hyl : ∀ x : Fin n → Bool, (List.ofFn x).length = n := by simp
  have hwh : ∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD h false
      = (wiresFrom pre (List.ofFn x)).getD h false := by
    intro x
    rw [hwC, getD_wiresFrom _ _ _ (by rw [length_wiresFrom, hyl, hlpre]; exact hhk)]
  set acc := elim n post (startStats (n + pre.length) h, pre) with hacc
  have hinv : ∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD h false = true →
      Inv n (List.ofFn x) (C.wires (List.ofFn x)) acc := by
    intro x hx
    rw [hwC, hacc]
    exact inv_elim n _ (hyl x) post _ _ (fun g hg => (hnokpost g hg).1)
      (inv_start n h pre _ (hyl x) (by rw [← hwh]; exact hx))
  obtain ⟨t, ht⟩ := elim_prefix n post (startStats (n + pre.length) h, pre)
  rw [← hacc] at ht
  have hcount := elim_count n h post (startStats (n + pre.length) h, pre) hnokpost
    (by simp [startStats]; omega)
    ⟨true, by rw [startStats_getD]; simp [hhk, hlpre]⟩
  rw [← hacc] at hcount
  have hR : post.countP (fun g => g.inputs.contains h)
      = (C.gates.drop k).countP (fun g => (normGate g).inputs.contains h) := by
    rw [hpost, hgs, ← List.map_drop, List.countP_map]; rfl
  have hLk : acc.2.length = k + t.length := by rw [ht]; simp [hlpre]
  have hsize : acc.2.length + r ≤ C.gates.length := by
    change acc.2.length + post.countP (fun g => g.inputs.contains h)
      ≤ pre.length + post.length at hcount
    rw [hlpre, hlpost, hR] at hcount
    omega
  have hwhA : ∀ x : Fin n → Bool, (wiresFrom acc.2 (List.ofFn x)).getD h false
      = (C.wires (List.ofFn x)).getD h false := by
    intro x
    rw [ht, wiresFrom_append, hwh,
      getD_wiresFrom _ _ _ (by rw [length_wiresFrom, hyl, hlpre]; exact hhk)]
  have hval : ∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD h false = true →
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn x))
        = circuitFun n C x := by
    intro x hx
    exact ((hinv x hx).2 C.output).2
  have hvalid : (acc.1.getD C.output (Stat.const false)).Valid (n + acc.2.length) :=
    ((hinv x0 hx0).2 C.output).1
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    cases c with
    | true =>
      apply hconst
      intro x
      by_cases hx : (C.wires (List.ofFn x)).getD h false = true
      · rw [← hval x hx, hst]; rfl
      · exact hcov x (by simpa using hx)
    | false =>
      refine ⟨⟨pre ++ [⟨GateOp.not, [h]⟩], n + k⟩, ?_, ?_, ?_⟩
      · intro g hg
        rcases List.mem_append.1 hg with hg | hg
        · exact hokpre g hg
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
          subst hg; simp
      · funext x
        show (wiresFrom (pre ++ [⟨GateOp.not, [h]⟩]) (List.ofFn x)).getD (n + k) false = _
        rw [wiresFrom_append]
        have hl : (wiresFrom pre (List.ofFn x)).length = n + k := by
          rw [length_wiresFrom, hyl, hlpre]
        show ((wiresFrom pre (List.ofFn x)) ++ [GateOp.not.eval
          ([h].map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]).getD (n + k) false = _
        rw [getD_snoc_len _ _ _ _ hl]
        simp only [List.map_cons, List.map_nil, GateOp.eval, List.headD_cons]
        rw [← hwh]
        by_cases hx : (C.wires (List.ofFn x)).getD h false = true
        · rw [hx, ← hval x hx, hst]; rfl
        · rw [hcov x (by simpa using hx)]; simpa using hx
      · simp only [Circuit.size, List.length_append, List.length_cons, List.length_nil, hlpre]
        omega
  | wire j =>
    rw [hst] at hvalid
    have hj : j < n + acc.2.length := hvalid
    set L := acc.2.length with hL
    refine ⟨⟨acc.2 ++ [⟨GateOp.not, [h]⟩, ⟨GateOp.or, [j, n + L]⟩], n + L + 1⟩, ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact elim_ok n post _ hokpre g hg
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
        rcases hg with rfl | rfl <;> simp
    · funext x
      show (wiresFrom (acc.2 ++ [⟨GateOp.not, [h]⟩, ⟨GateOp.or, [j, n + L]⟩])
        (List.ofFn x)).getD (n + L + 1) false = _
      rw [wiresFrom_append]
      set W := wiresFrom acc.2 (List.ofFn x) with hW
      have hl : W.length = n + L := by rw [hW, length_wiresFrom, hyl]
      set W' := W ++ [GateOp.not.eval ([h].map fun i => W.getD i false)] with hW'
      have hl' : W'.length = n + L + 1 := by simp [hW', hl]
      show (W' ++ [GateOp.or.eval ([j, n + L].map fun i => W'.getD i false)]).getD
        (n + L + 1) false = _
      rw [getD_snoc_len _ _ _ _ hl']
      have e1 : W'.getD j false = W.getD j false := List.getD_append _ _ _ _ (by omega)
      have e2 : W'.getD (n + L) false = !(W.getD h false) := by
        rw [hW', getD_snoc_len _ _ _ _ hl]; simp [GateOp.eval]
      simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil,
        id, Bool.or_false, e1, e2]
      rw [hW, hwhA]
      by_cases hx : (C.wires (List.ofFn x)).getD h false = true
      · rw [hx, ← hval x hx, hst]; simp [Stat.val]
      · have hx' : (C.wires (List.ofFn x)).getD h false = false := by simpa using hx
        rw [hcov x hx', hx']; simp
    · simp only [Circuit.size, List.length_append, List.length_cons, List.length_nil]
      omega
theorem exchange' : StmtExchange := by
  intro n C h hC hcov
  exact exchange_core n C h (fun g => (match g.op with
         | GateOp.not => g.inputs.take 1
         | _ => g.inputs).contains h)
    (fun g => by obtain ⟨op, ins⟩ := g; cases op <;> rfl) hC hcov
theorem twoReaders' : StmtTwoReaders := twoReaders_of_exchange exchange'
end Maj.Exchange
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136262.Maj.Helpers
open PEqualNP.Outside.L_meta_136262.Maj.Helpers.Readers
theorem exch_startStats_length (m h : ℕ) : (Exchange.startStats m h).length = m := by
  simp [Exchange.startStats]
theorem exch_clean_take (N k : ℕ) (gs : List Gate) (hcl : CleanL N gs) :
    CleanL N (gs.take k) := by
  intro p g hp
  rw [List.getElem?_take] at hp
  by_cases hpk : p < k
  · rw [if_pos hpk] at hp; exact hcl p g hp
  · rw [if_neg hpk] at hp; cases hp
theorem exch_const_reader (N : ℕ) (post : List Gate) (acc : List Stat × List Gate)
    (hok : ∀ g ∈ post, NOk g) (h q : ℕ) (g : Gate) (hq : post[q]? = some g)
    (hop : g.op = GateOp.or ∨ g.op = GateOp.not) (hh : h ∈ g.inputs) (hlt : h < acc.1.length)
    (hst : acc.1.getD h (Stat.const false) = Stat.const true) :
    ∃ c, (elim N post acc).1.getD (acc.1.length + q) (Stat.const false) = Stat.const c := by
  obtain ⟨pre, post', rfl, rfl⟩ := split_at post q g hq
  rw [elim_split_getD N pre g post' acc _ _ (le_refl _)]
  have hgok : NOk g := hok g (by simp)
  have hl : (elim N pre acc).1.length = acc.1.length + pre.length := elim_fst_len N pre acc
  simp only [elimStep]
  rw [getD_snoc_len _ _ _ _ hl]
  apply simplify_const _ _ _ hgok.1.1 (by simpa using hgok.1.2)
    (fun h' => by simpa using hgok.2 h') true
  · intro h'; rcases hop with h2 | h2 <;> rw [h2] at h' <;> cases h'
  · intro _; rfl
  · refine List.mem_map.2 ⟨h, hh, ?_⟩
    rw [elim_getD N h _ pre acc hlt]; exact hst
theorem stmtExch : StmtExch := by
  intro N F gs o h T hcl hev hnc hcov hT
  have hyl : ∀ x : Fin N → Bool, (List.ofFn x).length = N := by simp
  have hnotT : ¬ ∀ x : Fin N → Bool, F x = true := by
    intro hT'
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy (by rw [hT' x, hT' y])
  have hex : ∃ x0 : Fin N → Bool, vl gs x0 h = true := by
    by_contra hne
    push Not at hne
    exact hnotT fun x => hcov x (by simpa using hne x)
  obtain ⟨x0, hx0⟩ := hex
  have hhs : h < N + gs.length := by
    by_contra hlt
    rw [vl_beyond gs x0 h (by omega)] at hx0
    cases hx0
  set k := h + 1 - N with hk
  have hks : k ≤ gs.length := by omega
  have hhk : h < N + k := by omega
  set pre := gs.take k with hpre
  set post := gs.drop k with hpost
  have hlpre : pre.length = k := by simp [hpre]; omega
  have hlpost : post.length = gs.length - k := by simp [hpost]
  have hnok : ∀ g ∈ gs, NOk g := clean_nok N gs hcl
  have hnokpost : ∀ g ∈ post, NOk g := fun g hg => hnok g (List.mem_of_mem_drop hg)
  have hclpre : CleanL N pre := exch_clean_take N k gs hcl
  have hwg : ∀ y : List Bool, wiresFrom gs y = wiresFrom post (wiresFrom pre y) := by
    intro y
    rw [← wiresFrom_append, hpre, hpost, List.take_append_drop]
  have hwh : ∀ x : Fin N → Bool, vl gs x h = (wiresFrom pre (List.ofFn x)).getD h false := by
    intro x
    show (wiresFrom gs (List.ofFn x)).getD h false = _
    rw [hwg, getD_wiresFrom _ _ _ (by rw [length_wiresFrom, hyl, hlpre]; exact hhk)]
  set acc0 : List Stat × List Gate := (Exchange.startStats (N + pre.length) h, pre) with hacc0
  have hl0 : acc0.1.length = N + k := by
    rw [hacc0, exch_startStats_length, hlpre]
  set acc := elim N post acc0 with hacc
  have hinv : ∀ x : Fin N → Bool, vl gs x h = true →
      Inv N (List.ofFn x) (wiresFrom gs (List.ofFn x)) acc := by
    intro x hx
    rw [hwg, hacc]
    exact inv_elim N _ (hyl x) post _ _ (fun g hg => (hnokpost g hg).1)
      (Exchange.inv_start N h pre _ (hyl x) (by rw [← hwh]; exact hx))
  obtain ⟨tl, htl⟩ := Exchange.elim_prefix N post acc0
  rw [← hacc] at htl
  have hLk : acc.2.length = k + tl.length := by rw [htl]; simp [hacc0, hlpre]
  have hclacc : CleanL N acc.2 :=
    clean_elim N (List.ofFn x0) (hyl x0) post _ _ (fun g hg => (hnokpost g hg).1)
      (Exchange.inv_start N h pre _ (hyl x0) (by rw [← hwh]; exact hx0)) hclpre
  have hsth0 : acc0.1.getD h (Stat.const false) = Stat.const true := by
    rw [hacc0, Exchange.startStats_getD]; simp [hlpre, hhk]
  have hsth : acc.1.getD h (Stat.const false) = Stat.const true := by
    rw [hacc, elim_getD N h _ post acc0 (by omega)]; exact hsth0
  have hTk : ∀ t ∈ T, k ≤ t := by
    intro t ht
    rcases hT t ht with hr | ⟨r, g, _, _, hrh, htr⟩
    · have := reads_lt hcl hr; omega
    · have := reads_lt hcl hrh; have := reads_lt hcl htr; omega
  have hcount := Helpers.elim_count N acc0 post hnokpost (T.image fun t => t - k) (by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hp
    have htk := hTk t ht
    have hpt : post[t - k]? = gs[t]? := by
      rw [hpost, List.getElem?_drop]; congr 1; omega
    rcases hT t ht with ⟨g, hg, hhg⟩ | ⟨r, g', hg', hop, hrh, ⟨g, hg, hrg⟩⟩
    · refine ⟨g, by rw [hpt]; exact hg, h, hhg, ?_, true, ?_⟩
      · have := (hcl t g hg).lt h hhg; omega
      · rw [← hacc]; exact hsth
    · refine ⟨g, by rw [hpt]; exact hg, N + r, hrg, ?_, ?_⟩
      · have := (hcl t g hg).lt _ hrg; omega
      · have hrk : k ≤ r := by have := reads_lt hcl hrh; omega
        obtain ⟨g'', hg'', hhg''⟩ := hrh
        rw [hg'] at hg''
        cases hg''
        have hpr : post[r - k]? = some g' := by
          rw [hpost, List.getElem?_drop]
          have e : k + (r - k) = r := by omega
          rw [e]; exact hg'
        obtain ⟨c, hc⟩ := exch_const_reader N post acc0 hnokpost h (r - k) g' hpr hop hhg''
          (by omega) hsth0
        refine ⟨c, ?_⟩
        have e : acc0.1.length + (r - k) = N + r := by omega
        rw [e] at hc; exact hc)
  have hcard : (T.image fun t => t - k).card = T.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have := hTk a ha; have := hTk b hb
    simp only at hab; omega
  rw [hcard, ← hacc] at hcount
  have hsize : acc.2.length + T.card ≤ gs.length := by
    have : acc0.2.length = k := by simp [hacc0, hlpre]
    omega
  have hwhA : ∀ x : Fin N → Bool, (wiresFrom acc.2 (List.ofFn x)).getD h false = vl gs x h := by
    intro x
    rw [htl, wiresFrom_append, hwh, getD_wiresFrom _ _ _ (by
      rw [length_wiresFrom, hyl]; simp [hacc0, hlpre]; exact hhk)]
  have hval : ∀ x : Fin N → Bool, vl gs x h = true →
      (acc.1.getD o (Stat.const false)).val (wiresFrom acc.2 (List.ofFn x)) = F x := by
    intro x hx
    rw [((hinv x hx).2 o).2, ← hev x]; rfl
  have hvalid : (acc.1.getD o (Stat.const false)).Valid (N + acc.2.length) :=
    ((hinv x0 hx0).2 o).1
  cases hst : acc.1.getD o (Stat.const false) with
  | const c =>
    cases c with
    | true =>
      exfalso
      apply hnotT
      intro x
      by_cases hx : vl gs x h = true
      · rw [← hval x hx, hst]; rfl
      · exact hcov x (by simpa using hx)
    | false =>
      refine ⟨pre ++ [⟨GateOp.not, [h]⟩], N + k, ?_, ?_, ?_⟩
      · intro p g hp
        by_cases hlt : p < pre.length
        · rw [List.getElem?_append_left hlt] at hp; exact hclpre p g hp
        · rw [List.getElem?_append_right (by omega)] at hp
          have hp0 : p - pre.length = 0 := by
            by_contra hne
            rw [List.getElem?_singleton, if_neg hne] at hp; cases hp
          rw [hp0, List.getElem?_singleton, if_pos rfl] at hp
          cases hp
          have hpl : p = k := by omega
          rw [hpl]
          exact Or.inl ⟨rfl, h, by omega, rfl⟩
      · intro x
        show (wiresFrom (pre ++ [⟨GateOp.not, [h]⟩]) (List.ofFn x)).getD (N + k) false = _
        rw [wiresFrom_append]
        have hl : (wiresFrom pre (List.ofFn x)).length = N + k := by
          rw [length_wiresFrom, hyl, hlpre]
        show ((wiresFrom pre (List.ofFn x)) ++ [GateOp.not.eval
          ([h].map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]).getD (N + k) false = _
        rw [getD_snoc_len _ _ _ _ hl]
        simp only [List.map_cons, List.map_nil, GateOp.eval, List.headD_cons]
        rw [← hwh]
        by_cases hx : vl gs x h = true
        · rw [hx, ← hval x hx, hst]; rfl
        · rw [hcov x (by simpa using hx)]; simpa using hx
      · simp only [List.length_append, List.length_cons, List.length_nil, hlpre]
        omega
  | wire j =>
    rw [hst] at hvalid
    have hj : j < N + acc.2.length := hvalid
    set L := acc.2.length with hL
    refine ⟨acc.2 ++ [⟨GateOp.not, [h]⟩, ⟨GateOp.or, [j, N + L]⟩], N + L + 1, ?_, ?_, ?_⟩
    · intro p g hp
      by_cases hlt : p < L
      · rw [List.getElem?_append_left hlt] at hp; exact hclacc p g hp
      · rw [List.getElem?_append_right (by omega)] at hp
        by_cases h0 : p - L = 0
        · rw [h0] at hp
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
          subst hp
          have hpl : p = L := by omega
          rw [hpl]
          exact Or.inl ⟨rfl, h, by omega, rfl⟩
        · by_cases h1 : p - L = 1
          · rw [h1] at hp
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq] at hp
            subst hp
            have hpl : p = L + 1 := by omega
            rw [hpl]
            exact Or.inr ⟨Or.inr rfl, j, N + L, by omega, by omega, rfl⟩
          · obtain ⟨d, hd⟩ : ∃ d, p - L = d + 2 := ⟨p - L - 2, by omega⟩
            rw [hd] at hp
            simp at hp
    · intro x
      show (wiresFrom (acc.2 ++ [⟨GateOp.not, [h]⟩, ⟨GateOp.or, [j, N + L]⟩])
        (List.ofFn x)).getD (N + L + 1) false = _
      rw [wiresFrom_append]
      set W := wiresFrom acc.2 (List.ofFn x) with hW
      have hl : W.length = N + L := by rw [hW, length_wiresFrom, hyl]
      set W' := W ++ [GateOp.not.eval ([h].map fun i => W.getD i false)] with hW'
      have hl' : W'.length = N + L + 1 := by simp [hW', hl]
      show (W' ++ [GateOp.or.eval ([j, N + L].map fun i => W'.getD i false)]).getD
        (N + L + 1) false = _
      rw [getD_snoc_len _ _ _ _ hl']
      have e1 : W'.getD j false = W.getD j false := List.getD_append _ _ _ _ (by omega)
      have e2 : W'.getD (N + L) false = !(W.getD h false) := by
        rw [hW', getD_snoc_len _ _ _ _ hl]; simp [GateOp.eval]
      simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil,
        id, Bool.or_false, e1, e2]
      rw [hW, hwhA]
      by_cases hx : vl gs x h = true
      · rw [hx, ← hval x hx, hst]; simp [Stat.val]
      · have hx' : vl gs x h = false := by simpa using hx
        rw [hcov x hx', hx']; simp
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136262.Maj.Helpers
open PEqualNP.Outside.L_meta_136262.Maj.Helpers.Readers
theorem out_lt_of_nc {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {o : ℕ}
    (hev : ∀ x, vl gs x o = F x) (hnc : ∃ x y : Fin N → Bool, F x ≠ F y) :
    o < N + gs.length := by
  by_contra hc
  obtain ⟨x, y, hxy⟩ := hnc
  apply hxy
  rw [← hev x, ← hev y, vl_beyond _ x o (by omega), vl_beyond _ y o (by omega)]
theorem stmtLift : StmtLift := by
  intro N F gs o p l h g hle hnc hg hop hin hbel
  have hcl := hle.hcl
  have hp : p < gs.length := (List.getElem?_eq_some_iff.1 hg).1
  have hlen := rdel_length N p l gs hp
  have ho := out_lt_of_nc hle.hev hnc
  have hlh : l < N + p ∧ h < N + p := by
    rcases hcl p g hg with ⟨h1, _⟩ | ⟨_, j, k, hj, hk, h2⟩
    · rw [hop] at h1; cases h1
    · rcases hin with e | e <;> rw [e] at h2 <;> simp at h2 <;> omega
  obtain ⟨hl, hh⟩ := hlh
  have hS : ∀ x : Fin N → Bool, vl gs x h = false → vl gs x (N + p) = vl gs x l := by
    intro x hx
    rw [vl_gate _ hcl x p g hg, hop]
    rcases hin with e | e <;> rw [e] <;> simp [hx, GateOp.eval]
  have hro : rd N p l o < N + (gs.length - 1) := by
    unfold rd; split_ifs <;> omega
  set gs2 := rdel N p l gs ++ [⟨GateOp.or, [rd N p l o, h]⟩] with hgs2
  have hcl' := rdel_clean N p l gs hcl hp hl
  have hcl2 : CleanL N gs2 := by
    intro j g' hj
    by_cases hj' : j < (rdel N p l gs).length
    · rw [hgs2, List.getElem?_append_left hj'] at hj
      exact hcl' j g' hj
    · rw [hgs2, List.getElem?_append_right (by omega)] at hj
      obtain ⟨e1, e2⟩ := List.getElem?_eq_some_iff.1 hj
      simp at e1
      have ej : j = (rdel N p l gs).length := by omega
      subst ej
      simp at e2
      subst e2
      exact Or.inr ⟨Or.inr rfl, rd N p l o, h, by omega, by omega, rfl⟩
  have hlast : (gs2)[gs.length - 1]? = some ⟨GateOp.or, [rd N p l o, h]⟩ := by
    rw [hgs2, List.getElem?_append_right (by omega)]
    rw [show gs.length - 1 - (rdel N p l gs).length = 0 by omega]; rfl
  have hval : ∀ x : Fin N → Bool, vl gs2 x (N + (gs.length - 1)) = F x := by
    intro x
    rw [vl_gate _ hcl2 x _ _ hlast]
    have e1 : vl gs2 x (rd N p l o) = vl (rdel N p l gs) x (rd N p l o) :=
      vl_append_lt _ _ x _ (by omega)
    have e2 : vl gs2 x h = vl gs x h := by
      rw [vl_append_lt _ _ x _ (by omega), rdel_prefix N p l gs hcl hp hl x h hh]
    simp only [List.map, GateOp.eval, e1, e2]
    cases hx : vl gs x h
    · rw [rdel_all N p l gs hcl hp hl x (hS x hx) o, hle.hev x]; simp
    · rw [hbel x hx]; simp
  refine ⟨least_of hle hcl2 hval (by simp [hgs2]; omega), ?_⟩
  intro hnt t ht
  have hpt := ht.lt_of_not hp hnt
  have := tailGE_rdel_app N F gs [⟨GateOp.or, [rd N p l o, h]⟩] p l t
    (fun x : Fin N → Bool => vl gs x h = false) hcl hp hl ht hpt hS
    (fun x hx => hbel x (by simpa using hx)) ?_
  · simpa using this
  · intro i hi
    simp at hi
    subst hi
    refine ⟨_, by simpa using hlast, Or.inr ⟨rfl, fun x hx => ?_⟩⟩
    rw [← hval x]; simpa using hx
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136262.Maj.Helpers
open PEqualNP.Outside.L_meta_136262.Maj.Helpers.Readers
theorem not_tailOK_and {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {j : ℕ} {g : Gate}
    (hg : gs[j]? = some g) (hop : g.op = GateOp.and) : ¬ TailOK N F gs j := by
  rintro ⟨g0, hg0, h | ⟨h, _⟩⟩ <;>
  · rw [hg] at hg0
    cases hg0
    rw [hop] at h
    cases h
theorem vl_and_true {N : ℕ} (gs : List Gate) (hcl : CleanL N gs) (x : Fin N → Bool) (p l h : ℕ)
    (g : Gate) (hg : gs[p]? = some g) (hop : g.op = GateOp.and)
    (hin : g.inputs = [l, h] ∨ g.inputs = [h, l]) (hx : vl gs x h = true) :
    vl gs x (N + p) = vl gs x l := by
  rw [vl_gate gs hcl x p g hg, hop]
  rcases hin with hi | hi <;> rw [hi] <;> simp [GateOp.eval, hx]
theorem stmtXMove : StmtXMove := by
  intro N F gs o p p' l q h g g' hL hnc hpp hg hop hin hg' hop' hin' hbel
  have hcl := hL.hcl
  have hp's : p' < gs.length := (List.getElem?_eq_some_iff.1 hg').1
  have hl : l < N + p := (hcl p g hg).lt l (by rcases hin with hi | hi <;> simp [hi])
  have hh : h < N + p := (hcl p g hg).lt h (by rcases hin with hi | hi <;> simp [hi])
  have hq : q < N + p' := (hcl p' g' hg').lt q (by rcases hin' with hi | hi <;> simp [hi])
  have ho : o < N + gs.length := by
    by_contra hc
    obtain ⟨x, y, hxy⟩ := hnc
    apply hxy
    rw [← hL.hev x, ← hL.hev y, vl_beyond _ x o (by omega), vl_beyond _ y o (by omega)]
  have hcl1 := rdel_clean N p' q gs hcl hp's hq
  have hlen1 := rdel_length N p' q gs hp's
  have hp1 : p < (rdel N p' q gs).length := by omega
  have hg1 : (rdel N p' q gs)[p]? = some g := by rw [rdel_get_lt N p' q gs hp's p hpp, hg]
  have hcl2 := rdel_clean N p l (rdel N p' q gs) hcl1 hp1 hl
  have hlen2 := rdel_length N p l (rdel N p' q gs) hp1
  have ho2 : rd N p l (rd N p' q o) < N + (rdel N p l (rdel N p' q gs)).length := by
    unfold rd
    split_ifs <;> omega
  have hh2 : h < N + (rdel N p l (rdel N p' q gs)).length := by omega
  have hgood : ∀ x : Fin N → Bool, vl gs x h = true →
      vl (rdel N p l (rdel N p' q gs)) x (rd N p l (rd N p' q o)) = F x ∧
      vl (rdel N p l (rdel N p' q gs)) x h = true := by
    intro x hx
    have hx1 := vl_and_true gs hcl x p' q h g' hg' hop' hin' hx
    have hx2 : vl (rdel N p' q gs) x (N + p) = vl (rdel N p' q gs) x l := by
      rw [rdel_prefix N p' q gs hcl hp's hq x (N + p) (by omega),
        rdel_prefix N p' q gs hcl hp's hq x l (by omega)]
      exact vl_and_true gs hcl x p l h g hg hop hin hx
    refine ⟨?_, ?_⟩
    · rw [rdel_all N p l _ hcl1 hp1 hl x hx2, rdel_all N p' q gs hcl hp's hq x hx1, hL.hev x]
    · rw [rdel_prefix N p l _ hcl1 hp1 hl x h hh,
        rdel_prefix N p' q gs hcl hp's hq x h (by omega), hx]
  set gs2 := rdel N p l (rdel N p' q gs) with hgs2
  set o2 := rd N p l (rd N p' q o) with ho2def
  set new : List Gate := [⟨GateOp.not, [h]⟩, ⟨GateOp.or, [o2, N + gs2.length]⟩] with hnew
  have hget0 : (gs2 ++ new)[gs2.length]? = some ⟨GateOp.not, [h]⟩ := by simp [hnew]
  have hget1 : (gs2 ++ new)[gs2.length + 1]? = some ⟨GateOp.or, [o2, N + gs2.length]⟩ := by
    simp [hnew]
  have hclA : CleanL N (gs2 ++ new) := by
    intro j g0 hj
    by_cases hj2 : j < gs2.length
    · rw [List.getElem?_append_left hj2] at hj
      exact hcl2 j g0 hj
    · rw [List.getElem?_append_right (by omega)] at hj
      have hjl : j - gs2.length < 2 := by
        have := (List.getElem?_eq_some_iff.1 hj).1
        simpa [hnew] using this
      rcases (by omega : j - gs2.length = 0 ∨ j - gs2.length = 1) with e | e
      · rw [e] at hj
        simp [hnew] at hj
        subst hj
        exact Or.inl ⟨rfl, h, by omega, rfl⟩
      · rw [e] at hj
        simp [hnew] at hj
        subst hj
        exact Or.inr ⟨Or.inr rfl, o2, N + gs2.length, by omega, by omega, rfl⟩
  have hvtop : ∀ x : Fin N → Bool, vl (gs2 ++ new) x (N + (gs2.length + 1)) = F x := by
    intro x
    have h0 : vl (gs2 ++ new) x (N + gs2.length) = !vl gs2 x h := by
      rw [vl_gate _ hclA x _ _ hget0]
      simp [GateOp.eval, vl_append_lt gs2 new x h hh2]
    rw [vl_gate _ hclA x _ _ hget1]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id,
      Bool.or_false]
    rw [h0, vl_append_lt gs2 new x o2 ho2]
    by_cases hx : vl gs x h = true
    · obtain ⟨e1, e2⟩ := hgood x hx
      rw [e1, e2]
      simp
    · have hF := hbel x (by simpa using hx)
      have e2 : vl gs2 x h = vl gs x h := by
        rw [hgs2, rdel_prefix N p l _ hcl1 hp1 hl x h hh,
          rdel_prefix N p' q gs hcl hp's hq x h (by omega)]
      rw [hF, e2]
      simp [hx]
  have hlenA : (gs2 ++ new).length = gs.length := by simp [hnew]; omega
  refine ⟨gs2 ++ new, N + (gs2.length + 1),
    least_of hL hclA hvtop (le_of_eq hlenA), ?_⟩
  intro t ht
  have hpt' : p' + t < gs.length := ht.lt_of_not hp's (not_tailOK_and hg' hop')
  have hF : ∀ x : Fin N → Bool, ¬ (vl gs x h = true) → F x = true :=
    fun x hx => hbel x (by simpa using hx)
  have ht1 : TailGE N F (rdel N p' q gs) t := by
    have := tailGE_rdel_app N F gs [] p' q t (fun x => vl gs x h = true) hcl hp's hq ht hpt'
      (fun x hx => vl_and_true gs hcl x p' q h g' hg' hop' hin' hx) hF
      (fun i hi => absurd hi (by simp))
    simpa using this
  have hS2 : ∀ x : Fin N → Bool, vl gs x h = true →
      vl (rdel N p' q gs) x (N + p) = vl (rdel N p' q gs) x l := by
    intro x hx
    rw [rdel_prefix N p' q gs hcl hp's hq x (N + p) (by omega),
      rdel_prefix N p' q gs hcl hp's hq x l (by omega)]
    exact vl_and_true gs hcl x p l h g hg hop hin hx
  have hlen2' : gs2.length = (rdel N p' q gs).length - 1 := by omega
  have := tailGE_rdel_app N F (rdel N p' q gs) new p l t (fun x => vl gs x h = true) hcl1 hp1 hl
    ht1 (by omega) hS2 hF (by
      intro i hi
      have hi2 : i < 2 := by simpa [hnew] using hi
      rw [← hlen2']
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact ⟨_, by simpa using hget0, Or.inl rfl⟩
      · refine ⟨_, hget1, Or.inr ⟨rfl, fun x hx => ?_⟩⟩
        rw [show N + (gs2.length + 1) = N + (gs2.length + 1) from rfl, hvtop x] at hx
        exact hx)
  simpa [hnew] using this
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136262.Maj.Helpers
open PEqualNP.Outside.L_meta_136262.Maj.Helpers.Readers
def andSwap (gs : List Gate) (ph : ℕ) {N : ℕ} (y : Fin N) : List Gate :=
  gs.set ph ⟨GateOp.not, [(y : ℕ)]⟩
theorem andSwap_length (gs : List Gate) (ph : ℕ) {N : ℕ} (y : Fin N) :
    (andSwap gs ph y).length = gs.length := by
  simp [andSwap]
theorem andSwap_get_ne (gs : List Gate) (ph : ℕ) {N : ℕ} (y : Fin N) (r : ℕ) (hr : r ≠ ph) :
    (andSwap gs ph y)[r]? = gs[r]? := by
  simp [andSwap, Ne.symm hr]
theorem andSwap_get_eq (gs : List Gate) (ph : ℕ) {N : ℕ} (y : Fin N) (hph : ph < gs.length) :
    (andSwap gs ph y)[ph]? = some ⟨GateOp.not, [(y : ℕ)]⟩ := by
  simp [andSwap, hph]
theorem andSwap_clean {N : ℕ} (gs : List Gate) (ph : ℕ) (y : Fin N) (hcl : CleanL N gs)
    (hph : ph < gs.length) : CleanL N (andSwap gs ph y) := by
  intro r g' hr'
  by_cases hrp : r = ph
  · subst hrp
    rw [andSwap_get_eq gs r y hph] at hr'
    cases hr'
    exact Or.inl ⟨rfl, y, by omega, rfl⟩
  · rw [andSwap_get_ne gs ph y r hrp] at hr'
    exact hcl r g' hr'
theorem andSwap_agree {N : ℕ} (gs : List Gate) (hcl : CleanL N gs) (p ph l : ℕ) (g : Gate)
    (y : Fin N) (hph : ph < gs.length) (hgp : gs[p]? = some g) (hop : g.op = GateOp.and)
    (hin : g.inputs = [l, N + ph] ∨ g.inputs = [N + ph, l]) (hlne : l ≠ N + ph)
    (hone : ∀ t, Reads gs t (N + ph) → t = p) (x : Fin N → Bool) (hlx : vl gs x l = false) :
    ∀ w, w ≠ N + ph → vl (andSwap gs ph y) x w = vl gs x w := by
  have hcl' := andSwap_clean gs ph y hcl hph
  have hlen := andSwap_length gs ph y
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases hwk : w < N
    · rw [vl_input _ x w hwk, vl_input gs x w hwk]
    · obtain ⟨r, rfl⟩ : ∃ r, w = N + r := ⟨w - N, by omega⟩
      have hrp : r ≠ ph := fun e => hw (by rw [e])
      cases hr : gs[r]? with
      | none =>
        have hl : gs.length ≤ r := List.getElem?_eq_none_iff.1 hr
        rw [vl_beyond _ x _ (by omega), vl_beyond gs x _ (by omega)]
      | some g' =>
        have hr' : (andSwap gs ph y)[r]? = some g' := by
          rw [andSwap_get_ne gs ph y r hrp]; exact hr
        rw [vl_gate _ hcl' x r g' hr', vl_gate gs hcl x r g' hr]
        by_cases hrp' : r = p
        · subst hrp'
          rw [hgp] at hr
          cases hr
          have hllt : l < N + r := (hcl r g hgp).lt l (by rcases hin with h | h <;> simp [h])
          have hl' : vl (andSwap gs ph y) x l = false := by rw [ih l hllt hlne]; exact hlx
          rw [hop]
          rcases hin with h | h <;> rw [h] <;> simp [GateOp.eval, hl', hlx]
        · congr 1
          apply List.map_congr_left
          intro a ha
          have hlt := (hcl r g' hr).lt a ha
          exact ih a hlt (fun e => hrp' (hone r ⟨g', hr, e ▸ ha⟩))
theorem andUpd_self {N : ℕ} (x : Fin N → Bool) (y : Fin N) (b : Bool) :
    Function.update x y b y = b := Function.update_self y b x
theorem and_core (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (gs : List Gate) (o p ph l : ℕ)
    (g : Gate) (y : Fin (n + 1)) (L : Least (n + 1) F gs o) (b : Bool)
    (hnc : ∃ x x' : Fin (n + 1) → Bool,
      F (Function.update x y b) ≠ F (Function.update x' y b))
    (hgp : gs[p]? = some g) (hop : g.op = GateOp.and)
    (hin : g.inputs = [l, n + 1 + ph] ∨ g.inputs = [n + 1 + ph, l]) (hlne : l ≠ n + 1 + ph)
    (hph : ph < gs.length) (hone : ∀ t, Reads gs t (n + 1 + ph) → t = p)
    (ho2 : o ≠ n + 1 + ph)
    (hlx : ∀ x : Fin (n + 1) → Bool, x y = b → vl gs x l = false)
    (S : Finset ℕ) (hS : ∀ q ∈ S, RC n (andSwap gs ph y) y b q) :
    Drop F y b S.card gs.length := by
  have hcl' := andSwap_clean gs ph y L.hcl hph
  have hag : ∀ x : Fin (n + 1) → Bool,
      vl (andSwap gs ph y) (Function.update x y b) o = F (Function.update x y b) := by
    intro x
    rw [andSwap_agree gs L.hcl p ph l g y hph hgp hop hin hlne hone _
      (hlx _ (andUpd_self x y b)) o ho2, L.hev]
  have hnc' : ∃ x x' : Fin (n + 1) → Bool,
      vl (andSwap gs ph y) (Function.update x y b) o
        ≠ vl (andSwap gs ph y) (Function.update x' y b) o := by
    obtain ⟨x, x', h⟩ := hnc
    exact ⟨x, x', by rw [hag, hag]; exact h⟩
  obtain ⟨s', hs', hc⟩ := save n (fun x => vl (andSwap gs ph y) x o) (andSwap gs ph y) o hcl'
    (fun _ => rfl) y b hnc' S hS
  refine ⟨s', by rw [andSwap_length] at hs'; exact hs', ?_⟩
  have e : (fun x : Fin (n + 1) → Bool => F (Function.update x y b))
      = fun x => (fun x => vl (andSwap gs ph y) x o) (Function.update x y b) := by
    funext x
    exact (hag x).symm
  rw [e]
  exact hc
theorem stmtAnd : StmtAnd := by
  intro n F gs o p ph l g y L hnc _hdep hgp hop hin hlit hph hone ho1 ho2
  have hfnc : ∃ x x' : Fin (n + 1) → Bool, F x ≠ F x' := by
    obtain ⟨x, x', h⟩ := hnc false
    exact ⟨_, _, h⟩
  have hlmem : l ∈ g.inputs := by rcases hin with h | h <;> simp [h]
  have hhmem : n + 1 + ph ∈ g.inputs := by rcases hin with h | h <;> simp [h]
  have hp : p < gs.length := (List.getElem?_eq_some_iff.1 hgp).1
  have hphp : n + 1 + ph < n + 1 + p := (L.hcl p g hgp).lt _ hhmem
  have hllt : l < n + 1 + p := (L.hcl p g hgp).lt _ hlmem
  have hlne : l ≠ n + 1 + ph := by
    intro e
    apply L.no_alias hfnc p hp (n + 1 + ph) hphp
    intro u
    rw [vl_gate gs L.hcl u p g hgp, hop]
    rcases hin with h | h <;> rw [h, ← e] <;> simp [GateOp.eval]
  have hcl' := andSwap_clean gs ph y L.hcl hph
  have hgp' : (andSwap gs ph y)[p]? = some g := by
    rw [andSwap_get_ne gs ph y p (by omega)]; exact hgp
  obtain ⟨S, hpS, hSr⟩ := L.live hfnc p hp ho1
  have hSr' : Reads (andSwap gs ph y) S (n + 1 + p) := by
    obtain ⟨g', hg', hm⟩ := hSr
    exact ⟨g', by rw [andSwap_get_ne gs ph y S (by omega)]; exact hg', hm⟩
  have hphR : Reads (andSwap gs ph y) ph y := ⟨_, andSwap_get_eq gs ph y hph, by simp⟩
  have hpR : Reads (andSwap gs ph y) p l := ⟨g, hgp', hlmem⟩
  refine ⟨fun hly => ?_, fun hly => ?_⟩
  ·
    subst hly
    have hlx : ∀ x : Fin (n + 1) → Bool, x y = false → vl gs x y = false := by
      intro x hx
      rw [vl_input gs x y y.isLt]
      exact hx
    have hcp : IsC n (andSwap gs ph y) y false (n + 1 + p) :=
      isC_reader hcl' y p g hgp' hlmem false (Or.inr (by simp [fixBit, hop]))
    have h3 := and_core n F gs o p ph y g y L false (hnc false) hgp hop hin hlne hph hone ho2 hlx
      {ph, p, S} (by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact rc_input false hphR
        · exact rc_input false hpR
        · exact rc_of_reads hSr' hcp)
    rwa [Finset.card_eq_three.2 ⟨ph, p, S, by omega, by omega, by omega, rfl⟩] at h3
  ·
    rcases hlit with e | ⟨pn, rfl, hpn⟩
    · exact absurd e hly
    have hpnp : pn < p := by omega
    have hpnph : pn ≠ ph := fun e => hlne (by rw [e])
    have hpn' : (andSwap gs ph y)[pn]? = some ⟨GateOp.not, [(y : ℕ)]⟩ := by
      rw [andSwap_get_ne gs ph y pn hpnph]; exact hpn
    have hlx : ∀ x : Fin (n + 1) → Bool, x y = true → vl gs x (n + 1 + pn) = false := by
      intro x hx
      rw [vl_not gs L.hcl x pn _ hpn (y : ℕ) rfl rfl, vl_input gs x y y.isLt]
      simp [hx]
    have hpnR : Reads (andSwap gs ph y) pn y := ⟨_, hpn', by simp⟩
    obtain ⟨c, hc⟩ := isC_reader hcl' y pn _ hpn' (by simp) true (Or.inl rfl)
    have hc0 : c = false := by
      have h1 := st_val_const n _ hcl' y true _ c hc (fun _ => false)
      rw [vl_not _ hcl' _ pn _ hpn' (y : ℕ) rfl rfl, vl_input _ _ y y.isLt] at h1
      simp [ins] at h1
      exact h1
    subst hc0
    have hcp : IsC n (andSwap gs ph y) y true (n + 1 + p) :=
      const_read n _ hcl' y true p g hgp' (n + 1 + pn) hlmem (by simp [hc, fixBit, hop])
    have h4 := and_core n F gs o p ph (n + 1 + pn) g y L true (hnc true) hgp hop hin hlne hph
      hone ho2 hlx {ph, pn, p, S} (by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact rc_input true hphR
        · exact rc_input true hpnR
        · exact rc_of_reads hpR ⟨false, hc⟩
        · exact rc_of_reads hSr' hcp)
    have hcard : ({ph, pn, p, S} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_eq_three.2 ⟨pn, p, S, by omega, by omega, by omega, rfl⟩]
    rwa [hcard] at h4
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136262.Maj.Helpers
open PEqualNP.Outside.L_meta_136262.Maj.Helpers.Readers
theorem vl_dfree {N : ℕ} {D : Finset (Fin N)} {gs : List Gate} {h : ℕ} (hD : DFree D gs h)
    (u u' : Fin N → Bool) (hu : ∀ i, i ∉ D → u i = u' i) : vl gs u h = vl gs u' h := by
  unfold vl
  exact (agree_wiresFrom u u' gs _ _ _ (agree_inputs _ _)).2.2 h (fun i hi =>
    hu i (fun hiD => hD i hiD hi))
theorem out_ne_lit {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {o : ℕ}
    (hcl : CleanL N gs) (hev : ∀ x : Fin N → Bool, vl gs x o = F x) (y : Fin N)
    (hnc : ∀ b : Bool, ∃ x x' : Fin N → Bool,
      F (Function.update x y b) ≠ F (Function.update x' y b))
    (l : ℕ) (hl : IsLit N gs y l) : o ≠ l := by
  intro e
  subst e
  obtain ⟨x, x', hne⟩ := hnc false
  apply hne
  rw [← hev, ← hev]
  rcases hl with e | ⟨pn, e, hpn⟩
  · rw [e, vl_input _ _ _ y.isLt, vl_input _ _ _ y.isLt]
    simp
  · rw [e, vl_not gs hcl _ pn _ hpn (y : ℕ) rfl rfl, vl_not gs hcl _ pn _ hpn (y : ℕ) rfl rfl,
      vl_input _ _ _ y.isLt, vl_input _ _ _ y.isLt]
    simp
theorem win_core {N : ℕ} {F : (Fin N → Bool) → Bool} {D : Finset (Fin N)} {gs : List Gate}
    {o p : ℕ} {g : Gate} {y : Fin N} {l h : ℕ} (H : DeepHyp F D) (hcl : CleanL N gs)
    (hev : ∀ x : Fin N → Bool, vl gs x o = F x) (hO : OneReader D gs)
    (hF : Front D gs p g y l h) : ∀ x : Fin N → Bool, vl gs x h = fixBit g → F x = true := by
  obtain ⟨hp, hop, hin, hy, hl, hD⟩ := hF
  intro x hx
  cases hFx : F x with
  | true => rfl
  | false =>
  exfalso
  have hz : F (zeroOn D x) = false := by
    cases e : F (zeroOn D x) with
    | false => rfl
    | true => rw [H.mono x e] at hFx; cases hFx
  obtain ⟨x', hx'D, _, hF0, hF1⟩ := H.win y hy x hz
  have hagr : ∀ i, i ∉ D → x i = Function.update x' y true i := by
    intro i hi
    have hiy : i ≠ y := fun e => hi (e ▸ hy)
    rw [Function.update_of_ne hiy, hx'D i hi]
  have hagr' : ∀ i, i ∉ D → x i = x' i := fun i hi => (hx'D i hi).symm
  have hlmem : l ∈ g.inputs := by rcases hin with e | e <;> simp [e]
  have hhmem : h ∈ g.inputs := by rcases hin with e | e <;> simp [e]
  have hc1 : vl gs x' (N + p) = fixBit g :=
    vl_abs gs hcl x' p g hp hop h hhmem (by rw [← vl_dfree hD x x' hagr']; exact hx)
  have hc2 : vl gs (Function.update x' y true) (N + p) = fixBit g :=
    vl_abs gs hcl _ p g hp hop h hhmem (by rw [← vl_dfree hD x _ hagr]; exact hx)
  have hol : o ≠ l := out_ne_lit hcl hev y (H.nc y hy) l hl
  have hoy : o ≠ (y : ℕ) := out_ne_lit hcl hev y (H.nc y hy) y (Or.inl rfl)
  have key := agree_B gs hcl x' (Function.update x' y true) (fun j => j = (y : ℕ) ∨ j = l)
    (o + 1)
    (by
      intro j hj hB
      rw [vl_input _ _ _ hj, vl_input _ _ _ hj]
      have hne : (⟨j, hj⟩ : Fin N) ≠ y := fun e => hB (Or.inl (by rw [← e]))
      rw [Function.update_of_ne hne])
    (by
      intro q g' hq _ hBq hBa _
      obtain ⟨a, ha, hBa⟩ := hBa
      have hreads : Reads gs q a := ⟨g', hq, ha⟩
      have hqp : q = p := by
        rcases hl with el | ⟨pn, el, hpn⟩
        · have hay : a = (y : ℕ) := by
            rcases hBa with e | e
            · exact e
            · rw [e, el]
          exact hO.1 y hy q p (hay ▸ hreads) ⟨g, hp, el ▸ hlmem⟩
        · rcases hBa with e | e
          · exfalso
            have hq' := hO.1 y hy q pn (e ▸ hreads) ⟨_, hpn, by simp⟩
            apply hBq
            right
            rw [el, hq']
          · exact hO.2 y hy pn hpn q p (by rw [← el, ← e]; exact hreads)
              ⟨g, hp, el ▸ hlmem⟩
      rw [hqp, hc1, hc2])
    o (by omega) (by rintro (e | e) <;> contradiction)
  rw [hev, hev, hF0, hF1] at key
  cases key
theorem stmtWin : StmtWin := by
  intro n F D gs o p g y l h H L hO hF
  have core := win_core H L.hcl L.hev hO hF
  refine ⟨fun e x hx => core x (by simp [fixBit, e, hx]),
    fun e => ⟨fun x hx => core x (by simp [fixBit, e, hx]), ?_⟩⟩
  by_contra hge
  have hlt : h < n + 1 := by omega
  have h0 := core (fun _ => false) (by rw [vl_input _ _ _ hlt]; simp [fixBit, e])
  rw [H.zero] at h0
  cases h0
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136262.Maj.Helpers
open PEqualNP.Outside.L_meta_136262.Maj.Helpers.Readers
theorem vl_update_of_not_supp {N : ℕ} (gs : List Gate) (h : ℕ) (y : Fin N)
    (hy : y ∉ (suppsFrom gs (inputSupps N)).getD h ∅) (x : Fin N → Bool) (b : Bool) :
    vl gs (Function.update x y b) h = vl gs x h := by
  have A := agree_wiresFrom (Function.update x y b) x gs _ _ _
    (agree_inputs (Function.update x y b) x)
  refine A.2.2 h ?_
  intro i hi
  have hiy : i ≠ y := fun e => hy (e ▸ hi)
  exact Function.update_of_ne hiy b x
theorem stmtTwo : StmtExch → StmtWin → StmtTwo := by
  intro hEx hWin n F D gs o p g y l h hD L hOne hF hand hsec
  obtain ⟨hgp, _, hin, hyD, hlit, hfree⟩ := hF
  have hcl := L.hcl
  have hnc : ∃ x x' : Fin (n + 1) → Bool, F x ≠ F x' := by
    obtain ⟨x, x', hx⟩ := hD.nc y hyD false
    exact ⟨_, _, hx⟩
  obtain ⟨-, hW⟩ := hWin n F D gs o p g y l h hD L hOne ⟨hgp, Or.inl hand, hin, hyD, hlit, hfree⟩
  obtain ⟨hcov, hhN⟩ := hW hand
  have hT : ∀ T : Finset ℕ, (∀ t ∈ T, Reads gs t h ∨ ∃ (r : ℕ) (g : Gate), gs[r]? = some g ∧
      (g.op = GateOp.or ∨ g.op = GateOp.not) ∧ Reads gs r h ∧ Reads gs t (n + 1 + r)) →
      T.card ≤ 2 := by
    intro T hTm
    obtain ⟨gs', o', hc', he', hlen⟩ := hEx (n + 1) F gs o h T hcl L.hev hnc hcov hTm
    have := L.hmin gs' o' hc' he'
    omega
  have hpread : Reads gs p h := ⟨g, hgp, by rcases hin with e | e <;> rw [e] <;> simp⟩
  obtain ⟨r, hrp, hrr⟩ := hsec
  have hall : ∀ t, Reads gs t h → t = p ∨ t = r := by
    intro t ht
    by_contra hne
    push_neg at hne
    have := hT {p, r, t} (by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inl hpread
      · exact Or.inl hrr
      · exact Or.inl ht)
    rw [Finset.card_insert_of_notMem (by simp [hrp.symm, hne.1.symm]),
      Finset.card_insert_of_notMem (by simp [hne.2.symm]), Finset.card_singleton] at this
    omega
  obtain ⟨gr, hgr, hhr⟩ := hrr
  have hrlen : r < gs.length := (List.getElem?_eq_some_iff.1 hgr).1
  have hhlt : h < n + 1 + r := reads_lt hcl ⟨gr, hgr, hhr⟩
  rcases hcl r gr hgr with ⟨hnot, j, _, hjin⟩ | ⟨hop, j, k, _, _, hjk⟩
  ·
    exfalso
    have hj : j = h := by rw [hjin] at hhr; simp at hhr; exact hhr.symm
    rw [hj] at hjin
    by_cases ho : o = n + 1 + r
    ·
      have h0 : F (zeroOn D (fun _ => false)) = false := by
        have : zeroOn D (fun _ : Fin (n + 1) => false) = fun _ => false := by
          funext i; simp [zeroOn]
        rw [this]; exact hD.zero
      obtain ⟨x', _, hx'y, hFx', hFx''⟩ := hD.win y hyD _ h0
      have e1 := L.hev x'
      have e2 := L.hev (Function.update x' y true)
      rw [ho, vl_not gs hcl _ r gr hgr h hnot hjin] at e1 e2
      rw [vl_update_of_not_supp gs h y (hfree y hyD) x' true] at e2
      have : F x' = F (Function.update x' y true) := by rw [← e1, ← e2]
      rw [this, hFx''] at hFx'
      exact Bool.noConfusion hFx'
    · obtain ⟨t, hrt, htr⟩ := L.live hnc r hrlen ho
      have htp : t ≠ p := by
        rintro rfl
        obtain ⟨g2, hg2, hmem⟩ := htr
        have := gate_eq hgp hg2 rfl
        subst this
        have hm : n + 1 + r = l ∨ n + 1 + r = h := by
          rcases hin with e | e <;> rw [e] at hmem <;> simp at hmem <;> omega
        rcases hm with e | e
        · rcases hlit with e' | ⟨pn, e', hpn⟩
          · have := y.isLt; omega
          · have hrpn : r = pn := by omega
            subst hrpn
            have := gate_eq hgr hpn rfl
            rw [this] at hjin
            simp at hjin
            have := y.isLt; omega
        · omega
      have := hT {p, r, t} (by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact Or.inl hpread
        · exact Or.inl ⟨gr, hgr, hhr⟩
        · exact Or.inr ⟨r, gr, hgr, Or.inr hnot, ⟨gr, hgr, hhr⟩, htr⟩)
      rw [Finset.card_insert_of_notMem (by simp [hrp.symm, htp.symm]),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton] at this
      omega
  · rcases hop with hop | hop
    ·
      refine ⟨r, gr, (if j = h then k else j), hrp, hgr, hop, ?_, hall⟩
      rw [hjk] at hhr ⊢
      by_cases hjh : j = h
      · subst hjh; right; simp
      · left
        simp at hhr ⊢
        omega
    ·
      exfalso
      by_cases ho : o = n + 1 + r
      ·
        apply hnc.elim
        intro x hx
        obtain ⟨x', hxx'⟩ := hx
        have key : ∀ z : Fin (n + 1) → Bool, F z = true := by
          intro z
          cases hz : vl gs z h
          · exact hcov z hz
          · rw [← L.hev z, ho, vl_gate gs hcl z r gr hgr, hop, hjk]
            rw [hjk] at hhr
            simp at hhr
            rcases hhr with e | e <;> subst e <;> simp [GateOp.eval, hz]
        exact hxx' (by rw [key x, key x'])
      · obtain ⟨t, hrt, htr⟩ := L.live hnc r hrlen ho
        have htp : t ≠ p := by
          rintro rfl
          obtain ⟨g2, hg2, hmem⟩ := htr
          have := gate_eq hgp hg2 rfl
          subst this
          have hm : n + 1 + r = l ∨ n + 1 + r = h := by
            rcases hin with e | e <;> rw [e] at hmem <;> simp at hmem <;> omega
          rcases hm with e | e
          · rcases hlit with e' | ⟨pn, e', hpn⟩
            · have := y.isLt; omega
            · have hrpn : r = pn := by omega
              subst hrpn
              have := gate_eq hgr hpn rfl
              rw [this] at hop
              exact GateOp.noConfusion hop
          · omega
        have := hT {p, r, t} (by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact Or.inl hpread
          · exact Or.inl ⟨gr, hgr, hhr⟩
          · exact Or.inr ⟨r, gr, hgr, Or.inl hop, ⟨gr, hgr, hhr⟩, htr⟩)
        rw [Finset.card_insert_of_notMem (by simp [hrp.symm, htp.symm]),
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton] at this
        omega
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136262.Maj.Helpers
open PEqualNP.Outside.L_meta_136262.Maj.Helpers.Readers
theorem front_suppsFrom_prefix {m : ℕ} (gs : List Gate) :
    ∀ L : List (Finset (Fin m)), ∃ T, suppsFrom gs L = L ++ T := by
  induction gs with
  | nil => intro L; exact ⟨[], by simp [suppsFrom]⟩
  | cons g gs ih =>
    intro L
    obtain ⟨T, hT⟩ := ih (L ++ [gateSupp L g])
    exact ⟨[gateSupp L g] ++ T, by
      show suppsFrom gs (L ++ [gateSupp L g]) = _
      rw [hT, List.append_assoc]⟩
theorem front_supp_input {m : ℕ} (gs : List Gate) (i : ℕ) (hi : i < m) :
    (suppsFrom gs (inputSupps m)).getD i ∅ = {(⟨i, hi⟩ : Fin m)} := by
  obtain ⟨T, hT⟩ := front_suppsFrom_prefix gs (inputSupps m)
  rw [hT, List.getD_append _ _ _ _ (by simp [inputSupps]; exact hi)]
  simp [inputSupps, hi]
theorem front_supp_beyond {m : ℕ} (gs : List Gate) (w : ℕ) (hw : m + gs.length ≤ w) :
    (suppsFrom gs (inputSupps m)).getD w ∅ = ∅ :=
  List.getD_eq_default _ _ (by rw [length_suppsFrom]; simp [inputSupps]; omega)
theorem front_supp_gate {m : ℕ} (gs : List Gate) (hcl : CleanL m gs) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (i : Fin m) :
    i ∈ (suppsFrom gs (inputSupps m)).getD (m + p) ∅ ↔
      ∃ a ∈ g.inputs, i ∈ (suppsFrom gs (inputSupps m)).getD a ∅ := by
  have hlt := (hcl p g hp).lt
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  set L0 := suppsFrom pre (inputSupps m) with hL0
  have hl0 : L0.length = m + pre.length := by rw [hL0, length_suppsFrom]; simp [inputSupps]
  have e : suppsFrom (pre ++ g :: post) (inputSupps m)
      = suppsFrom post (L0 ++ [gateSupp L0 g]) := by
    rw [suppsFrom_append]; rfl
  obtain ⟨T, hT⟩ := front_suppsFrom_prefix post (L0 ++ [gateSupp L0 g])
  have full : ∀ j, j < m + pre.length →
      (suppsFrom (pre ++ g :: post) (inputSupps m)).getD j ∅ = L0.getD j ∅ := by
    intro j hj
    rw [e, hT, List.getD_append _ _ _ _ (by simp [hl0]; omega), getD_snoc_ne _ _ _ _ (by omega)]
  have top : (suppsFrom (pre ++ g :: post) (inputSupps m)).getD (m + pre.length) ∅
      = gateSupp L0 g := by
    rw [e, hT, List.getD_append _ _ _ _ (by simp [hl0]), ← hl0, getD_snoc_eq]
  rw [top, mem_gateSupp]
  constructor
  · rintro ⟨a, ha, hia⟩
    exact ⟨a, ha, by rw [full a (hlt a ha)]; exact hia⟩
  · rintro ⟨a, ha, hia⟩
    exact ⟨a, ha, by rw [← full a (hlt a ha)]; exact hia⟩
section DeepSection5678
variable {n : ℕ} {F : (Fin (n + 1) → Bool) → Bool} {D : Finset (Fin (n + 1))} {gs : List Gate}
  {o : ℕ}
theorem front_nlit (DH : DeepHyp F D) {y : Fin (n + 1)} (hy : y ∈ D) (c : Bool) :
    ¬ ∀ u, F u = xor (u y) c := by
  intro h
  obtain ⟨x, x', hx⟩ := DH.nc y hy false
  apply hx
  rw [h, h]
  simp
theorem front_fnc (DH : DeepHyp F D) {y : Fin (n + 1)} (hy : y ∈ D) :
    ∃ x x' : Fin (n + 1) → Bool, F x ≠ F x' := by
  obtain ⟨x, x', hx⟩ := DH.nc y hy false
  exact ⟨_, _, hx⟩
theorem front_dep (DH : DeepHyp F D) (L : Least (n + 1) F gs o) {y : Fin (n + 1)} (hy : y ∈ D) :
    y ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅ := by
  have hz : zeroOn D (fun _ : Fin (n + 1) => false) = fun _ => false := by
    funext i; simp [zeroOn]
  obtain ⟨x', -, -, hF0, hF1⟩ := DH.win y hy (fun _ => false) (by rw [hz]; exact DH.zero)
  by_contra hno
  have hag := (agree_wiresFrom (Function.update x' y true) x' gs _ _ _
    (agree_inputs _ _)).2.2 o (by
      intro k hk
      have : k ≠ y := fun e => hno (e ▸ hk)
      simp [Function.update_of_ne this])
  have e : F (Function.update x' y true) = F x' := by
    rw [← L.hev, ← L.hev]
    exact hag
  rw [hF0, hF1] at e
  cases e
theorem front_dlit (L : Least (n + 1) F gs o) (hfnc : ∃ x x' : Fin (n + 1) → Bool, F x ≠ F x')
    (p0 : ℕ) (hmin : ∀ r < p0, ∀ g, gs[r]? = some g → (g.op = GateOp.and ∨ g.op = GateOp.or) →
      ∀ i ∈ D, i ∉ (suppsFrom gs (inputSupps (n + 1))).getD (n + 1 + r) ∅) :
    ∀ w, w < n + 1 + p0 → (∃ i ∈ D, i ∈ (suppsFrom gs (inputSupps (n + 1))).getD w ∅) →
      ∃ y ∈ D, ∃ c : Bool, (∀ u, vl gs u w = xor (u y) c) ∧
        (w = y ∨ ∃ pn, pn < p0 ∧ w = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not, [(y : ℕ)]⟩) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rintro hw ⟨i, hi, his⟩
    by_cases hwn : w < n + 1
    · rw [front_supp_input gs w hwn, Finset.mem_singleton] at his
      subst his
      exact ⟨⟨w, hwn⟩, hi, false, fun u => by rw [vl_input gs u w hwn]; simp, Or.inl rfl⟩
    · obtain ⟨r, rfl⟩ : ∃ r, w = n + 1 + r := ⟨w - (n + 1), by omega⟩
      cases hg : gs[r]? with
      | none =>
        have hlen : gs.length ≤ r := List.getElem?_eq_none_iff.1 hg
        rw [front_supp_beyond gs _ (by omega)] at his
        simp at his
      | some g =>
        have hrl : r < gs.length := (List.getElem?_eq_some_iff.1 hg).1
        rcases L.hcl r g hg with ⟨hop, j, hj, hin⟩ | ⟨hop, _⟩
        · obtain ⟨a, ha, hia⟩ := (front_supp_gate gs L.hcl r g hg i).1 his
          rw [hin, List.mem_singleton] at ha
          subst ha
          obtain ⟨y, hy, c, hv, hs⟩ := ih a (by omega) (by omega) ⟨i, hi, hia⟩
          rcases hs with e | ⟨pn, hpn, e, hgpn⟩
          · have hge : g = ⟨GateOp.not, [(y : ℕ)]⟩ := by
              cases g
              simp only at hop hin
              rw [hop, hin, e]
            refine ⟨y, hy, !c, fun u => ?_, Or.inr ⟨r, by omega, rfl, by rw [← hge]; exact hg⟩⟩
            rw [vl_not gs L.hcl u r g hg a hop hin, hv]
            cases u y <;> cases c <;> rfl
          · exfalso
            have hpl : pn < gs.length := (List.getElem?_eq_some_iff.1 hgpn).1
            refine L.no_alias hfnc r hrl y (by have := y.isLt; omega) (fun u => ?_)
            rw [vl_not gs L.hcl u r g hg a hop hin, e,
              vl_not gs L.hcl u pn _ hgpn (y : ℕ) rfl rfl, vl_input gs u y y.isLt]
            simp
        · exact absurd his (hmin r (by omega) g hg hop i hi)
theorem front_out (DH : DeepHyp F D) (L : Least (n + 1) F gs o) (p : ℕ) (g : Gate)
    (hg : gs[p]? = some g) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (l : ℕ)
    (hl : l ∈ g.inputs) {y : Fin (n + 1)} (hy : y ∈ D) (c : Bool)
    (hv : ∀ u, vl gs u l = xor (u y) c) : o ≠ n + 1 + p := by
  intro e
  obtain ⟨x, x', hx⟩ := DH.nc y hy (xor (fixBit g) c)
  have hc : ∀ z : Fin (n + 1) → Bool, F (Function.update z y (xor (fixBit g) c)) = fixBit g := by
    intro z
    rw [← L.hev, e]
    refine vl_abs gs L.hcl _ p g hg hop l hl ?_
    rw [hv]
    simp
  exact hx (by rw [hc, hc])
theorem front_two (DH : DeepHyp F D) (L : Least (n + 1) F gs o) (OR : OneReader D gs) (p : ℕ)
    (g : Gate) (hg : gs[p]? = some g) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (j k : ℕ)
    (hin : g.inputs = [j, k]) (hj : j < n + 1 + p) (hk : k < n + 1 + p)
    (yj : Fin (n + 1)) (hyj : yj ∈ D) (cj : Bool) (hvj : ∀ u, vl gs u j = xor (u yj) cj)
    (hsj : j = yj ∨ ∃ pn, pn < p ∧ j = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not, [(yj : ℕ)]⟩)
    (yk : Fin (n + 1)) (hyk : yk ∈ D) (ck : Bool) (hvk : ∀ u, vl gs u k = xor (u yk) ck)
    (hsk : k = yk ∨ ∃ pn, pn < p ∧ k = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not, [(yk : ℕ)]⟩) :
    False := by
  have hfnc := front_fnc DH hyj
  have htl : p < gs.length := (List.getElem?_eq_some_iff.1 hg).1
  have hRj : Reads gs p j := ⟨g, hg, by rw [hin]; simp⟩
  have hRk : Reads gs p k := ⟨g, hg, by rw [hin]; simp⟩
  have hopnd : ∀ (w : ℕ) (v : Fin (n + 1)), v ∈ D → Reads gs p w →
      (w = v ∨ ∃ pn, pn < p ∧ w = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not, [(v : ℕ)]⟩) →
      ∀ p' a, (a = (v : ℕ) ∨ a = w) → Reads gs p' a → n + 1 + p' ≠ w → p' = p := by
    intro w v hv hw hs p' a ha hr hne
    rcases hs with e | ⟨r, _, er, hg'⟩
    · have ha' : a = v := by
        rcases ha with ha | ha
        · exact ha
        · rw [ha, e]
      rw [ha'] at hr
      exact OR.1 v hv p' p hr (by rw [← e]; exact hw)
    · have hrv : Reads gs r v := ⟨_, hg', by simp⟩
      rcases ha with ha | ha
      · rw [ha] at hr
        have := OR.1 v hv p' r hr hrv
        exact (hne (by rw [this, er])).elim
      · rw [ha, er] at hr
        rw [er] at hw
        exact OR.2 v hv r hg' p' p hr hw
  have hvjk : yj ≠ yk := by
    intro e
    have hjk : j ≠ k := by
      intro e'
      subst e'
      exact L.no_alias hfnc p htl j hj (fun u => by
        rw [vl_gate gs L.hcl u p g hg, hin]
        rcases hop with h | h <;> rw [h] <;> simp [GateOp.eval])
    rcases hsj with ej | ⟨r1, hr1, ej, hg1⟩ <;> rcases hsk with ek | ⟨r2, hr2, ek, hg2⟩
    · exact hjk (by rw [ej, ek, e])
    · have := OR.1 yj hyj p r2 (by rw [← ej]; exact hRj) ⟨_, hg2, by rw [← e]; simp⟩
      omega
    · have := OR.1 yk hyk p r1 (by rw [← ek]; exact hRk) ⟨_, hg1, by rw [e]; simp⟩
      omega
    · have := OR.1 yj hyj r1 r2 ⟨_, hg1, by simp⟩ ⟨_, hg2, by rw [← e]; simp⟩
      exact hjk (by rw [ej, ek, this])
  have KC : ∀ u u' : Fin (n + 1) → Bool, (∀ i, i ≠ yj → i ≠ yk → u i = u' i) →
      vl gs u (n + 1 + p) = vl gs u' (n + 1 + p) → F u = F u' := by
    intro u u' hagr hgv
    rw [← L.hev, ← L.hev]
    refine agree_B gs L.hcl u u' (fun a => a = (yj : ℕ) ∨ a = (yk : ℕ) ∨ a = j ∨ a = k) (o + 1)
      ?_ ?_ o (by omega) ?_
    · intro a ha hBa
      have hBa' : ¬ (a = (yj : ℕ) ∨ a = (yk : ℕ) ∨ a = j ∨ a = k) := hBa
      rw [vl_input gs u a ha, vl_input gs u' a ha]
      apply hagr
      · intro e
        exact hBa' (Or.inl (congrArg Fin.val e))
      · intro e
        exact hBa' (Or.inr (Or.inl (congrArg Fin.val e)))
    · intro p' g' hp' _ hB' hr _
      have hB'' : ¬ (n + 1 + p' = (yj : ℕ) ∨ n + 1 + p' = (yk : ℕ) ∨ n + 1 + p' = j ∨
          n + 1 + p' = k) := hB'
      obtain ⟨a, ha, hBa⟩ := hr
      have hBa' : a = (yj : ℕ) ∨ a = (yk : ℕ) ∨ a = j ∨ a = k := hBa
      have hR : Reads gs p' a := ⟨g', hp', ha⟩
      have hpt : p' = p := by
        rcases hBa' with e | e | e | e
        · exact hopnd j yj hyj hRj hsj p' a (Or.inl e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inl e'))))
        · exact hopnd k yk hyk hRk hsk p' a (Or.inl e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inr e'))))
        · exact hopnd j yj hyj hRj hsj p' a (Or.inr e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inl e'))))
        · exact hopnd k yk hyk hRk hsk p' a (Or.inr e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inr e'))))
      rw [hpt]
      exact hgv
    · intro hB
      have hB' : o = (yj : ℕ) ∨ o = (yk : ℕ) ∨ o = j ∨ o = k := hB
      rcases hB' with e | e | e | e
      · exact front_nlit DH hyj false (fun x => by
          rw [← L.hev, e, vl_input gs x yj yj.isLt]; simp)
      · exact front_nlit DH hyk false (fun x => by
          rw [← L.hev, e, vl_input gs x yk yk.isLt]; simp)
      · exact front_nlit DH hyj cj (fun x => by rw [← L.hev, e, hvj])
      · exact front_nlit DH hyk ck (fun x => by rw [← L.hev, e, hvk])
  have hag : ∀ (x : Fin (n + 1) → Bool) (a b a' b' : Bool), ∀ i, i ≠ yj → i ≠ yk →
      set2 x yj a yk b i = set2 x yj a' yk b' i := by
    intro x a b a' b' i e1 e2
    rw [set2_o x yj yk a b i e1 e2, set2_o x yj yk a' b' i e1 e2]
  have hval : ∀ (x : Fin (n + 1) → Bool) (a b : Bool),
      vl gs (set2 x yj a yk b) (n + 1 + p) = g.op.eval [xor a cj, xor b ck] := by
    intro x a b
    rw [vl_gate gs L.hcl _ p g hg, hin]
    simp only [List.map_cons, List.map_nil]
    rw [hvj, hvk, set2_p x hvjk, set2_q x]
  apply DH.nf yj hyj yk hyk hvjk
  rcases hop with hop | hop
  · refine ⟨!cj, !ck, fun x => ⟨KC _ _ (hag x _ _ _ _) ?_, KC _ _ (hag x _ _ _ _) ?_⟩⟩ <;>
      rw [hval, hval, hop] <;> cases cj <;> cases ck <;> rfl
  · refine ⟨cj, ck, fun x => ⟨KC _ _ (hag x _ _ _ _) ?_, KC _ _ (hag x _ _ _ _) ?_⟩⟩ <;>
      rw [hval, hval, hop] <;> cases cj <;> cases ck <;> rfl
end DeepSection5678
theorem stmtFront : StmtFront := by
  intro n F D gs o DH hD L OR
  classical
  obtain ⟨y0, hy0⟩ := hD
  have hfnc := front_fnc DH hy0
  by_cases hex : ∃ p g, gs[p]? = some g ∧ (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
      ∃ i ∈ D, i ∈ (suppsFrom gs (inputSupps (n + 1))).getD (n + 1 + p) ∅
  · obtain ⟨g, hg, hop, i, hi, his⟩ := Nat.find_spec hex
    set p := Nat.find hex with hpdef
    have hmin : ∀ r < p, ∀ g', gs[r]? = some g' → (g'.op = GateOp.and ∨ g'.op = GateOp.or) →
        ∀ i ∈ D, i ∉ (suppsFrom gs (inputSupps (n + 1))).getD (n + 1 + r) ∅ :=
      fun r hr g' hg' hop' i hi his => Nat.find_min hex hr ⟨g', hg', hop', i, hi, his⟩
    rcases L.hcl p g hg with ⟨hop2, _⟩ | ⟨_, j, k, hj, hk, hin⟩
    · rcases hop with h | h <;> rw [h] at hop2 <;> cases hop2
    obtain ⟨a, ha, hia⟩ := (front_supp_gate gs L.hcl p g hg i).1 his
    rw [hin] at ha
    have hlitof : ∀ (w : ℕ) (y : Fin (n + 1)),
        (w = y ∨ ∃ pn, pn < p ∧ w = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not, [(y : ℕ)]⟩) →
        IsLit (n + 1) gs y w := by
      rintro w y (e | ⟨pn, _, e, hpn⟩)
      · exact Or.inl e
      · exact Or.inr ⟨pn, e, hpn⟩
    by_cases mj : ∃ i ∈ D, i ∈ (suppsFrom gs (inputSupps (n + 1))).getD j ∅ <;>
      by_cases mk : ∃ i ∈ D, i ∈ (suppsFrom gs (inputSupps (n + 1))).getD k ∅
    · exfalso
      obtain ⟨yj, hyj, cj, hvj, hsj⟩ := front_dlit L hfnc p hmin j hj mj
      obtain ⟨yk, hyk, ck, hvk, hsk⟩ := front_dlit L hfnc p hmin k hk mk
      exact front_two DH L OR p g hg hop j k hin hj hk yj hyj cj hvj hsj yk hyk ck hvk hsk
    · obtain ⟨y, hy, c, hv, hs⟩ := front_dlit L hfnc p hmin j hj mj
      refine ⟨p, g, y, j, k, ⟨hg, hop, Or.inl hin, hy, hlitof j y hs,
        fun y' hy' hm => mk ⟨y', hy', hm⟩⟩,
        front_out DH L p g hg hop j (by rw [hin]; simp) hy c hv⟩
    · obtain ⟨y, hy, c, hv, hs⟩ := front_dlit L hfnc p hmin k hk mk
      refine ⟨p, g, y, k, j, ⟨hg, hop, Or.inr hin, hy, hlitof k y hs,
        fun y' hy' hm => mj ⟨y', hy', hm⟩⟩,
        front_out DH L p g hg hop k (by rw [hin]; simp) hy c hv⟩
    · exfalso
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact mj ⟨i, hi, hia⟩
      · exact mk ⟨i, hi, hia⟩
  · exfalso
    have hmin : ∀ r < gs.length, ∀ g', gs[r]? = some g' →
        (g'.op = GateOp.and ∨ g'.op = GateOp.or) →
        ∀ i ∈ D, i ∉ (suppsFrom gs (inputSupps (n + 1))).getD (n + 1 + r) ∅ :=
      fun r _ g' hg' hop' i hi his => hex ⟨r, g', hg', hop', i, hi, his⟩
    by_cases hol : o < n + 1 + gs.length
    · obtain ⟨y, hy, c, hv, _⟩ := front_dlit L hfnc gs.length hmin o hol
        ⟨y0, hy0, front_dep DH L hy0⟩
      exact front_nlit DH hy c (fun u => by rw [← L.hev, hv])
    · obtain ⟨x, x', hxx⟩ := hfnc
      apply hxx
      rw [← L.hev, ← L.hev, vl_beyond gs x o (by omega), vl_beyond gs x' o (by omega)]
end Maj.EdgeFn
namespace Maj
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_136262.Maj.Helpers
open PEqualNP.Outside.L_meta_136262.Maj.Helpers.PermInputs
open PEqualNP.Outside.L_meta_136262.Maj.Helpers.Forest
open PEqualNP.Outside.L_meta_136262.Maj.Helpers.Readers
open PEqualNP.Outside.L_meta_136262.Maj.EdgeFn
theorem stmtML_final : StmtML :=
  stmtML stmtAnd (stmtExt stmtLift stmtXMove stmtFront stmtWin (stmtTwo stmtExch stmtWin))
end Maj

-- Theta truth-row certificate and coverage argument adapted from the same snapshot,
-- lean/PEqualNP/Outside/L_meta_3384.lean, retaining only the full-basis layout.
namespace ThetaCert

-- search functions, written with recursors so that the kernel runs them quickly
def mem (w : ℕ) (l : List ℕ) : Bool :=
  List.rec false (fun a _ ih => cond (Nat.beq a w) true ih) l
def del (w : ℕ) (l : List ℕ) : List ℕ :=
  List.rec [] (fun a l ih => cond (Nat.beq a w) l (a :: ih)) l
def cat (m l : List ℕ) : List ℕ :=
  List.rec m (fun a _ ih => a :: ih) l
def ne (l : List (ℕ × ℕ)) : Bool := List.rec false (fun _ _ _ => true) l
def capp (m l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.rec m (fun a _ ih => a :: ih) l
def hit (a c : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  List.rec true (fun p _ ih => cond (cond (Nat.beq p.1 a) true (cond (Nat.beq p.2 a) true
    (cond (Nat.beq p.1 c) true (Nat.beq p.2 c)))) ih false) l

def sp (T M k w : ℕ) : ℕ :=
  cond (Nat.beq k 0) (Nat.land (Nat.land w M) (Nat.xor (Nat.shiftRight w T) M))
    (Nat.land (Nat.xor w (Nat.shiftRight w T)) M)

def occ1 (s o1 o2 o3 : ℕ) (ih : ℕ → ℕ → ℕ → Bool) : Bool :=
  ih (Nat.lor o1 s) (Nat.lor o2 (Nat.land o1 s)) (Nat.lor o3 (Nat.land o2 s))
def occ (T M k : ℕ) (q : ℕ → ℕ → ℕ → Bool) (l : List ℕ) : ℕ → ℕ → ℕ → Bool :=
  List.rec (fun o1 o2 o3 => q o1 o2 o3) (fun w _ ih o1 o2 o3 => occ1 (sp T M k w) o1 o2 o3 ih) l

def gv (T M G k e w : ℕ) : ℕ := Nat.land (Nat.add (Nat.land (sp T M k w) e) M) G
def gl (T M G k e : ℕ) (l : List ℕ) : List (ℕ × ℕ) :=
  List.rec [] (fun w _ ih => (w, gv T M G k e w) :: ih) l
def cfl (P r : ℕ) : Bool := cond (Nat.ble P r) (cond (Nat.beq (Nat.mod r P) 0) false true) false
def ed1 (P w g : ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.rec [] (fun h _ ih => cond (cfl P (Nat.land g h.2)) ((w, h.1) :: ih) ih) l
def ed (P : ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.rec [] (fun h t ih => capp ih (ed1 P h.1 h.2 t)) l

abbrev Pf := List (ℕ × ℕ × ℕ × ℕ)
abbrev Sty := ℕ → ℕ → ℕ → List ℕ → List ℕ → ℕ → List ℕ → Bool → ℕ → ℕ → List (ℕ × ℕ) → Pf → Bool

def nd3 (S : Sty) (k b sl : ℕ) (pf : Pf) (A T' : List ℕ) (c : ℕ) (B : List ℕ) (nt : Bool)
    (e1 e2 : ℕ) (K : List (ℕ × ℕ)) : Bool :=
  cond (cond (Nat.beq sl 0) (ne K) false) true (S k b sl A T' c B nt e1 e2 K pf)
def nd2 (T M G P : ℕ) (S : Sty) (k b sl : ℕ) (pf : Pf) (A T' : List ℕ) (c : ℕ) (B : List ℕ) (nt : Bool)
    (L : List ℕ) (e1 e2 : ℕ) : Bool :=
  nd3 S k b sl pf A T' c B nt e1 e2 (ed P (gl T M G k e1 L))
def nd1 (T M G P : ℕ) (S : Sty) (k b sl : ℕ) (pf : Pf) (A T' : List ℕ) (c : ℕ) (B : List ℕ) (nt : Bool)
    (L : List ℕ) : Bool :=
  occ T M k (fun o1 o2 o3 => cond (Nat.beq o1 M)
    (nd2 T M G P S k b sl pf A T' c B nt L (Nat.xor o1 o2) (Nat.xor o2 o3)) true) L 0 0 0
def nd (T M G P : ℕ) (S : Sty) (k b sl : ℕ) (pf : Pf) (A T' : List ℕ) (c : ℕ) (B : List ℕ) (nt : Bool) : Bool :=
  nd1 T M G P S k b sl pf A T' c B nt (cat (c :: B) A)

def nh (T M G P : ℕ) (S : Sty) (k b sl : ℕ) (pf : Pf) (A B : List ℕ) : Bool :=
  List.rec true (fun c' B' _ => nd T M G P S k b sl pf A A c' B' true) B

def wf (ta tc tu h : Bool) (sl : ℕ) (kb ka kc k0 : Bool) : Bool :=
  cond (cond ta (cond tc (cond tu k0 true) true) true)
    (cond (Nat.beq sl 0) true
      (cond (cond (Nat.beq sl 1) h true)
        (cond (cond ta ka true) (cond (cond tc kc true)
          (cond (Nat.beq sl 1) true (cond (cond (Nat.beq sl 2) h true) kb true)) false) false) true)) false

def wd (T M G P : ℕ) (S : Sty) (k b sl : ℕ) (A T1 T2 : List ℕ) (a c : ℕ) (B : List ℕ)
    (K : List (ℕ × ℕ)) (pf : Pf) (w : ℕ) (ta tc tu : Bool) : Bool :=
  cond (cond (Nat.ble 2 sl) true (cond ta true tc))
    (cond (mem w A) true (cond (Nat.beq w c) true (cond (mem w B) true
      (wf ta tc tu (hit a c K) sl
        (nd T M G P S k b (Nat.sub sl 2) pf A T1 c (cat [w] B) false)
        (nd T M G P S k b (Nat.sub sl 1) pf (del a A) T2 c (cat [w] B) false)
        (nh T M G P S k b (Nat.sub sl 1) pf A (cat [w] B))
        (nh T M G P S k b sl pf (del a A) (cat [w] B)))))) true

def sub (e s : ℕ) : Bool := Nat.beq (Nat.land s e) e
def we1 (T M G P : ℕ) (S : Sty) (k b sl : ℕ) (A T1 T2 : List ℕ) (a c : ℕ) (B : List ℕ)
    (K : List (ℕ × ℕ)) (pf : Pf) (ea ec u w sw : ℕ) : Bool :=
  wd T M G P S k b sl A T1 T2 a c B K pf w (sub ea sw) (sub ec sw) (sub u sw)
def we (T M G P : ℕ) (S : Sty) (k b sl : ℕ) (A T1 T2 : List ℕ) (a c : ℕ) (B : List ℕ) (e2 : ℕ)
    (K : List (ℕ × ℕ)) (pf : Pf) (ea ec op w : ℕ) : Bool :=
  we1 T M G P S k b sl A T1 T2 a c B K ((op, a, c, w) :: pf) ea ec
    (Nat.land e2 (Nat.land (sp T M k a) (sp T M k c))) w (sp T M k w)

def orB (Xt b a c : ℕ) (f : ℕ → Bool) : Bool :=
  cond (cond (Nat.beq a Xt) true (Nat.beq c Xt)) (cond (Nat.beq b 0) true (f (Nat.pred b))) (f b)

def pr (T M G P Xt : ℕ) (S : Sty) (k b sl : ℕ) (A T1 T2 : List ℕ) (a c : ℕ) (B : List ℕ) (e2 : ℕ)
    (K : List (ℕ × ℕ)) (pf : Pf) (ea ec : ℕ) : Bool :=
  cond (we T M G P S k b sl A T1 T2 a c B e2 K pf ea ec 0 (Nat.land a c))
    (orB Xt b a c fun b' => we T M G P S k b' sl A T1 T2 a c B e2 K pf ea ec 1 (Nat.lor a c)) false

def nt1 (T M G P : ℕ) (S : Sty) (k b sl : ℕ) (A T1 : List ℕ) (c : ℕ) (B : List ℕ) (pf : Pf) (w : ℕ) : Bool :=
  cond (mem w A) true (cond (Nat.beq w c) true (cond (mem w B) true
    (cond (nh T M G P S (Nat.pred k) b sl ((2, c, c, w) :: pf) A (cat [w] B))
      (cond (Nat.beq sl 0) true
        (nd T M G P S (Nat.pred k) b (Nat.pred sl) ((2, c, c, w) :: pf) A T1 c (cat [w] B) false)) false)))

def Lv (T M G P MM Xt : ℕ) (C : Sty) (fu : ℕ) : Sty :=
  Nat.rec (fun _ _ _ _ _ _ _ _ _ _ _ _ => false) (fun _ S k b sl A T1 c B nt e1 e2 K pf =>
   cond nt (cond (cond (Nat.beq k 0) true (nt1 T M G P C k b sl A T1 c B pf (Nat.xor c MM)))
     (S k b sl A T1 c B false e1 e2 K pf) false) <|
   List.rec
    (List.rec true (fun c' B' _ => S k b sl (cat [c] A) (cat [c] A) c' B' true e1 e2 K pf) B)
    (fun a T2 _ =>
     cond (pr T M G P Xt C k b sl A T1 T2 a c B e2 K pf (Nat.land e1 (sp T M k a)) (Nat.land e1 (sp T M k c)))
       (S k b sl A T2 c B nt e1 e2 K pf) false) T1) fu

def Sr (T M G P MM Xt : ℕ) (ck : Pf → Bool) (n : ℕ) : Sty :=
  Nat.rec (fun _ _ _ _ _ _ _ _ _ _ _ pf => ck pf) (fun _ ih => Lv T M G P MM Xt ih 200) n

def hd (N : ℕ) (pf : Pf) : ℕ := List.rec 0 (fun e _ _ => Nat.mod e.2.2.2 N) pf
def Ft (N i : ℕ) (C : Sty) : Sty := fun k b sl A T1 c B nt e1 e2 K pf =>
  cond (Nat.beq (hd N pf) i) (C k b sl A T1 c B nt e1 e2 K pf) true

-- list helper facts
theorem beqf {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact h

theorem mem_iff (w : ℕ) (l : List ℕ) : mem w l = true ↔ w ∈ l := by
  induction l with
  | nil => simp [mem]
  | cons a l ih =>
    have h : mem w (a :: l) = cond (Nat.beq a w) true (mem w l) := rfl
    rw [h]
    by_cases e : a = w
    · subst e; simp
    · have : Nat.beq a w = false := beqf e
      rw [this, Bool.cond_false, ih]
      have e' : w ≠ a := fun h => e h.symm
      simp [e']

theorem del_eq (w : ℕ) (l : List ℕ) : del w l = l.erase w := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h : del w (a :: l) = cond (Nat.beq a w) l (a :: del w l) := rfl
    rw [h]
    by_cases e : a = w
    · subst e; simp
    · have : Nat.beq a w = false := beqf e
      rw [this, Bool.cond_false, ih, List.erase_cons_tail (by simpa using e)]

theorem cat_eq (m l : List ℕ) : cat m l = l ++ m := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h : cat m (a :: l) = a :: cat m l := rfl
    rw [h, ih, List.cons_append]

theorem capp_eq (m l : List (ℕ × ℕ)) : capp m l = l ++ m := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h : capp m (a :: l) = a :: capp m l := rfl
    rw [h, ih, List.cons_append]

theorem hit_of (a c : ℕ) (l : List (ℕ × ℕ))
    (h : ∀ p ∈ l, p.1 = a ∨ p.2 = a ∨ p.1 = c ∨ p.2 = c) : hit a c l = true := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have e : hit a c (p :: l) = cond (cond (Nat.beq p.1 a) true (cond (Nat.beq p.2 a) true
      (cond (Nat.beq p.1 c) true (Nat.beq p.2 c)))) (hit a c l) false := rfl
    rw [e, ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    have := h p List.mem_cons_self
    rcases this with h | h | h | h <;> simp [h]

theorem nodup_sub_len {l m : List ℕ} (h : l.Nodup) (s : ∀ z ∈ l, z ∈ m) : l.length ≤ m.length :=
  (List.subperm_of_subset h s).length_le

theorem two_le_countP {l : List ℕ} {p : ℕ → Bool} {a b : ℕ} (hab : a ≠ b)
    (ha : a ∈ l) (hb : b ∈ l) (pa : p a = true) (pb : p b = true) : 2 ≤ l.countP p := by
  rw [List.countP_eq_length_filter]
  have : [a, b].length ≤ (l.filter p).length := nodup_sub_len (by simp [hab]) (by
    intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> simp [*])
  simpa using this

theorem three_le_countP {l : List ℕ} {p : ℕ → Bool} {a b c : ℕ} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (pa : p a = true) (pb : p b = true) (pc : p c = true) : 3 ≤ l.countP p := by
  rw [List.countP_eq_length_filter]
  have : [a, b, c].length ≤ (l.filter p).length := nodup_sub_len (by simp [hab, hac, hbc]) (by
    intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> simp [*])
  simpa using this

-- occurrence counting
theorem occ_spec (T M k : ℕ) (l : List ℕ) : ∀ (o1 o2 o3 : ℕ) (cn : ℕ → ℕ),
    (∀ p, o1.testBit p = decide (1 ≤ cn p)) → (∀ p, o2.testBit p = decide (2 ≤ cn p)) →
    (∀ p, o3.testBit p = decide (3 ≤ cn p)) →
    ∃ r1 r2 r3, (∀ q, occ T M k q l o1 o2 o3 = q r1 r2 r3) ∧
      (∀ p, r1.testBit p = decide (1 ≤ cn p + l.countP (fun w => (sp T M k w).testBit p))) ∧
      (∀ p, r2.testBit p = decide (2 ≤ cn p + l.countP (fun w => (sp T M k w).testBit p))) ∧
      (∀ p, r3.testBit p = decide (3 ≤ cn p + l.countP (fun w => (sp T M k w).testBit p))) := by
  induction l with
  | nil => intro o1 o2 o3 cn h1 h2 h3; exact ⟨o1, o2, o3, fun _ => rfl, by simpa using h1, by simpa using h2, by simpa using h3⟩
  | cons w l ih =>
    intro o1 o2 o3 cn h1 h2 h3
    obtain ⟨r1, r2, r3, hr, a1, a2, a3⟩ := ih (Nat.lor o1 (sp T M k w))
      (Nat.lor o2 (Nat.land o1 (sp T M k w))) (Nat.lor o3 (Nat.land o2 (sp T M k w)))
      (fun p => cn p + if (sp T M k w).testBit p then 1 else 0)
      (by
        intro p
        show (o1 ||| sp T M k w).testBit p = _
        rw [Nat.testBit_or, h1]
        cases (sp T M k w).testBit p <;> simp)
      (by
        intro p
        show (o2 ||| (o1 &&& sp T M k w)).testBit p = _
        rw [Nat.testBit_or, Nat.testBit_and, h1, h2]
        cases (sp T M k w).testBit p
        · simp
        · simp; by_cases h : 2 ≤ cn p <;> by_cases h' : 1 ≤ cn p <;> simp [h, h'] <;> omega)
      (by
        intro p
        show (o3 ||| (o2 &&& sp T M k w)).testBit p = _
        rw [Nat.testBit_or, Nat.testBit_and, h2, h3]
        cases (sp T M k w).testBit p
        · simp
        · simp; by_cases h : 3 ≤ cn p <;> by_cases h' : 2 ≤ cn p <;> simp [h, h'] <;> omega)
    have key : ∀ p, (cn p + if (sp T M k w).testBit p then 1 else 0) +
        l.countP (fun w => (sp T M k w).testBit p) =
        cn p + (w :: l).countP (fun w => (sp T M k w).testBit p) := by
      intro p
      rw [List.countP_cons]
      cases (sp T M k w).testBit p <;> simp <;> omega
    exact ⟨r1, r2, r3, hr, fun p => by rw [a1 p, key], fun p => by rw [a2 p, key], fun p => by rw [a3 p, key]⟩

theorem occ_zero (T M k : ℕ) (l : List ℕ) :
    ∃ r1 r2 r3, (∀ q, occ T M k q l 0 0 0 = q r1 r2 r3) ∧
      (∀ p, r1.testBit p = decide (1 ≤ l.countP (fun w => (sp T M k w).testBit p))) ∧
      (∀ p, r2.testBit p = decide (2 ≤ l.countP (fun w => (sp T M k w).testBit p))) ∧
      (∀ p, r3.testBit p = decide (3 ≤ l.countP (fun w => (sp T M k w).testBit p))) := by
  have := occ_spec T M k l 0 0 0 (fun _ => 0) (by simp) (by simp) (by simp)
  simpa using this

theorem sp_sub (T M k w p : ℕ) (h : (sp T M k w).testBit p = true) : M.testBit p = true := by
  unfold sp at h
  cases hk : Nat.beq k 0 <;> rw [hk] at h
  · change ((w ^^^ (w >>> T)) &&& M).testBit p = true at h
    rw [Nat.testBit_and] at h; simp at h; exact h.2
  · change ((w &&& M) &&& ((w >>> T) ^^^ M)).testBit p = true at h
    rw [Nat.testBit_and, Nat.testBit_and] at h; simp at h; exact h.1.2

theorem sub_of (e s : ℕ) (h : ∀ p, e.testBit p = true → s.testBit p = true) : sub e s = true := by
  unfold sub
  have : Nat.land s e = e := by
    apply Nat.eq_of_testBit_eq
    intro p
    change (s &&& e).testBit p = _
    rw [Nat.testBit_and]
    cases he : e.testBit p
    · simp
    · simp [h p he]
  rw [this]; simp

theorem ed1_mem (P w g : ℕ) (l : List (ℕ × ℕ)) (e : ℕ × ℕ) (h : e ∈ ed1 P w g l) :
    e.1 = w ∧ ∃ h2 ∈ l, e.2 = h2.1 ∧ cfl P (Nat.land g h2.2) = true := by
  induction l with
  | nil => simp [ed1] at h
  | cons x l ih =>
    have e1 : ed1 P w g (x :: l) = cond (cfl P (Nat.land g x.2)) ((w, x.1) :: ed1 P w g l) (ed1 P w g l) := rfl
    rw [e1] at h
    cases hc : cfl P (Nat.land g x.2) <;> rw [hc] at h
    · obtain ⟨a, h2, b, c⟩ := ih h
      exact ⟨a, h2, List.mem_cons_of_mem _ b, c⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨rfl, x, List.mem_cons_self, rfl, hc⟩
      · obtain ⟨a, h2, b, c⟩ := ih h
        exact ⟨a, h2, List.mem_cons_of_mem _ b, c⟩

theorem ed_mem (P : ℕ) (l : List (ℕ × ℕ)) (hl : (l.map Prod.fst).Nodup) (e : ℕ × ℕ) (h : e ∈ ed P l) :
    e.1 ≠ e.2 ∧ ∃ x ∈ l, ∃ y ∈ l, e.1 = x.1 ∧ e.2 = y.1 ∧ cfl P (Nat.land x.2 y.2) = true := by
  induction l with
  | nil => simp [ed] at h
  | cons x l ih =>
    have e1 : ed P (x :: l) = capp (ed P l) (ed1 P x.1 x.2 l) := rfl
    rw [e1, capp_eq, List.mem_append] at h
    rw [List.map_cons, List.nodup_cons] at hl
    rcases h with h | h
    · obtain ⟨a, y, b, c, d⟩ := ed1_mem _ _ _ _ _ h
      refine ⟨?_, x, List.mem_cons_self, y, List.mem_cons_of_mem _ b, a, c, d⟩
      rw [a, c]; intro he; exact hl.1 (he ▸ List.mem_map_of_mem b)
    · obtain ⟨n, a, b, c, d, e, f, g⟩ := ih hl.2 h
      exact ⟨n, a, List.mem_cons_of_mem _ b, c, List.mem_cons_of_mem _ d, e, f, g⟩

theorem gl_eq (T M G k e : ℕ) (l : List ℕ) : gl T M G k e l = l.map (fun w => (w, gv T M G k e w)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h : gl T M G k e (a :: l) = (a, gv T M G k e a) :: gl T M G k e l := rfl
    rw [h, ih, List.map_cons]

section Core
variable (val : ℕ → (Fin 7 → Bool) → Bool) (op l r : ℕ → ℕ) (F : ℕ)
variable (T M MM Xt : ℕ) (xr yr : ℕ → Fin 7 → Bool)

def Sem (z : ℕ) : Prop := ∀ p, M.testBit p = true →
  z.testBit p = val z (xr p) ∧ z.testBit (T + p) = val z (yr p)

def GateOk (w : ℕ) : Prop :=
  (op w = 0 ∧ w = Nat.land (l w) (r w) ∧ (∀ x, val w x = (val (l w) x && val (r w) x)) ∧ l w ≠ r w) ∨
  (op w = 1 ∧ w = Nat.lor (l w) (r w) ∧ (∀ x, val w x = (val (l w) x || val (r w) x)) ∧ l w ≠ r w) ∨
  (op w = 2 ∧ w = Nat.xor (l w) MM ∧ (∀ x, val w x = !val (l w) x) ∧ r w = l w)

def Valid : List ℕ → List ℕ → Prop
  | _, [] => True
  | L, w :: t => l w ∈ L ∧ r w ∈ L ∧ Valid (w :: L) t

def Used (z : ℕ) (rest : List ℕ) : Prop := z = F ∨ ∃ w ∈ rest, l w = z ∨ r w = z

def cN (rest : List ℕ) : ℕ := rest.countP (fun w => Nat.beq (op w) 2)
def cO (rest : List ℕ) : ℕ :=
  rest.countP (fun w => Nat.beq (op w) 1 && (Nat.beq (l w) Xt || Nat.beq (r w) Xt))

def Inv (L rest : List ℕ) (k b : ℕ) : Prop :=
  Valid l r L rest ∧ (L ++ rest).Nodup ∧ (∀ z ∈ L ++ rest, Sem val T M xr yr z) ∧
  (∀ w ∈ rest, GateOk val op l r MM w) ∧ (∀ z ∈ L ++ rest, Used l r F z rest) ∧ F ∈ L ++ rest ∧
  k = cN op rest ∧ cO op l r Xt rest ≤ b

variable {val op l r F T M MM Xt xr yr}

theorem Valid.mono {rest : List ℕ} : ∀ {L L' : List ℕ}, (∀ z ∈ L, z ∈ L') → Valid l r L rest → Valid l r L' rest := by
  induction rest with
  | nil => intro L L' _ _; trivial
  | cons w t ih =>
    intro L L' h ⟨a, b, c⟩
    refine ⟨h _ a, h _ b, ih ?_ c⟩
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h z hz)

theorem Valid.restrict {rest : List ℕ} : ∀ {L L' : List ℕ},
    (∀ z ∈ L, (∃ w ∈ rest, l w = z ∨ r w = z) → z ∈ L') → Valid l r L rest → Valid l r L' rest := by
  induction rest with
  | nil => intro L L' _ _; trivial
  | cons w t ih =>
    intro L L' h ⟨a, b, c⟩
    refine ⟨h _ a ⟨w, List.mem_cons_self, Or.inl rfl⟩, h _ b ⟨w, List.mem_cons_self, Or.inr rfl⟩, ih ?_ c⟩
    intro z hz ⟨w', hw', hu⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h z hz ⟨w', List.mem_cons_of_mem _ hw', hu⟩)

theorem Valid.front {w : ℕ} {rest : List ℕ} : ∀ {L : List ℕ}, w ∈ rest → l w ∈ L → r w ∈ L →
    Valid l r L rest → Valid l r (w :: L) (rest.erase w) := by
  induction rest with
  | nil => intro L h; simp at h
  | cons v t ih =>
    intro L hw ha hb ⟨a, b, c⟩
    by_cases e : v = w
    · subst e; rw [List.erase_cons_head]; exact c
    · rw [List.erase_cons_tail (by simpa using e)]
      have hwt : w ∈ t := by
        rcases List.mem_cons.1 hw with h | h
        · exact absurd h.symm e
        · exact h
      refine ⟨List.mem_cons_of_mem _ a, List.mem_cons_of_mem _ b, ?_⟩
      refine Valid.mono ?_ (ih (L := v :: L) hwt (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb) c)
      intro z hz
      simp only [List.mem_cons] at hz ⊢
      tauto

theorem erase_perm {w : ℕ} {rest : List ℕ} (h : w ∈ rest) : rest.Perm (w :: rest.erase w) :=
  List.perm_cons_erase h

theorem GateOk.ops {w : ℕ} (h : GateOk val op l r MM w) : op w = 0 ∨ op w = 1 ∨ op w = 2 := by
  rcases h with h | h | h
  · exact Or.inl h.1
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr h.1)

theorem Inv.step {L rest : List ℕ} {k b : ℕ} (H : Inv val op l r F T M MM Xt xr yr L rest k b)
    {w : ℕ} (hw : w ∈ rest) (ha : l w ∈ L) (hb : r w ∈ L) {L' : List ℕ} (nd' : L'.Nodup)
    (hL : ∀ z, z ∈ L' ↔ (z ∈ L ∨ z = w) ∧ Used l r F z (rest.erase w)) :
    Inv val op l r F T M MM Xt xr yr L' (rest.erase w) (k - (if op w = 2 then 1 else 0))
      (b - (if op w = 1 ∧ (l w = Xt ∨ r w = Xt) then 1 else 0)) ∧ w ∈ L' ∧
      (if op w = 2 then 1 else 0) ≤ k ∧ (if op w = 1 ∧ (l w = Xt ∨ r w = Xt) then 1 else 0) ≤ b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := H
  have pm := erase_perm hw
  have nr : rest.Nodup := (List.nodup_append.1 h2).2.1
  have dj : ∀ z ∈ L, z ∉ rest := fun z hz hr => (List.nodup_append.1 h2).2.2 z hz z hr rfl
  have nw : w ∉ rest.erase w := by
    intro h; exact (List.nodup_cons.1 (pm.nodup_iff.1 nr)).1 h
  have hmem : ∀ z, z ∈ rest ↔ z = w ∨ z ∈ rest.erase w := by
    intro z; rw [pm.mem_iff, List.mem_cons]
  have usedE : ∀ z ∈ rest, Used l r F z (rest.erase w) := by
    intro z hz
    rcases h5 z (List.mem_append_right _ hz) with h | ⟨v, hv, hu⟩
    · exact Or.inl h
    · refine Or.inr ⟨v, ?_, hu⟩
      rcases (hmem v).1 hv with rfl | h
      · exfalso
        rcases hu with rfl | rfl
        · exact dj _ ha hz
        · exact dj _ hb hz
      · exact h
  have wL : w ∈ L' := (hL w).2 ⟨Or.inr rfl, usedE w hw⟩
  have c1 : cN op rest = (if op w = 2 then 1 else 0) + cN op (rest.erase w) := by
    unfold cN; rw [pm.countP_eq, List.countP_cons]
    by_cases h : op w = 2
    · simp [h]; omega
    · simp [h]
  have c2 : cO op l r Xt rest = (if op w = 1 ∧ (l w = Xt ∨ r w = Xt) then 1 else 0) +
      cO op l r Xt (rest.erase w) := by
    unfold cO; rw [pm.countP_eq, List.countP_cons]
    by_cases h : op w = 1 ∧ (l w = Xt ∨ r w = Xt)
    · simp [h]; omega
    · simp [h]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, wL, ?_, ?_⟩
  · refine Valid.restrict ?_ (Valid.front hw ha hb h1)
    intro z hz hu
    refine (hL z).2 ⟨?_, Or.inr hu⟩
    rcases List.mem_cons.1 hz with h | h
    · exact Or.inr h
    · exact Or.inl h
  · rw [List.nodup_append]
    refine ⟨nd', nr.erase _, ?_⟩
    rintro z hz z' hz' rfl
    rcases ((hL z).1 hz).1 with h | rfl
    · exact dj z h ((hmem z).2 (Or.inr hz'))
    · exact nw hz'
  · intro z hz
    apply h3
    rcases List.mem_append.1 hz with h | h
    · rcases ((hL z).1 h).1 with h | rfl
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ hw
    · exact List.mem_append_right _ ((hmem z).2 (Or.inr h))
  · exact fun v hv => h4 v ((hmem v).2 (Or.inr hv))
  · intro z hz
    rcases List.mem_append.1 hz with h | h
    · exact ((hL z).1 h).2
    · exact usedE z ((hmem z).2 (Or.inr h))
  · rcases List.mem_append.1 h6 with h | h
    · exact List.mem_append_left _ ((hL F).2 ⟨Or.inl h, Or.inl rfl⟩)
    · rcases (hmem F).1 h with h | h
      · exact List.mem_append_left _ ((hL F).2 ⟨Or.inr h, Or.inl rfl⟩)
      · exact List.mem_append_right _ h
  · omega
  · omega
  · omega
  · omega

open Classical in
theorem Inv.next {L rest : List ℕ} {k b : ℕ} (H : Inv val op l r F T M MM Xt xr yr L rest k b)
    {w : ℕ} (hw : w ∈ rest) : ∃ L' : List ℕ, L'.Nodup ∧
    (∀ z, z ∈ L' ↔ (z ∈ L ∨ z = w) ∧ Used l r F z (rest.erase w)) := by
  have dj : ∀ z ∈ L, z ∉ rest := fun z hz hr => (List.nodup_append.1 H.2.1).2.2 z hz z hr rfl
  refine ⟨(w :: L).filter (fun z => decide (Used l r F z (rest.erase w))), ?_, ?_⟩
  · apply List.Nodup.filter
    exact List.nodup_cons.2 ⟨fun h => dj w h hw, (List.nodup_append.1 H.2.1).1⟩
  · intro z
    rw [List.mem_filter, List.mem_cons, decide_eq_true_eq]
    tauto

theorem Inv.len_step {L rest : List ℕ} {k b : ℕ} (H : Inv val op l r F T M MM Xt xr yr L rest k b)
    {w : ℕ} (hw : w ∈ rest) {L' : List ℕ} (wL : w ∈ L')
    (hL : ∀ z, z ∈ L' ↔ (z ∈ L ∨ z = w) ∧ Used l r F z (rest.erase w)) :
    (∀ z ∈ w :: L, z ∈ l w :: r w :: L') ∧ (w :: L).Nodup := by
  have dj : ∀ z ∈ L, z ∉ rest := fun z hz hr => (List.nodup_append.1 H.2.1).2.2 z hz z hr rfl
  constructor
  · intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · simp [wL]
    · by_cases h1 : z = l w
      · simp [h1]
      · by_cases h2 : z = r w
        · simp [h2]
        · simp only [List.mem_cons]
          refine Or.inr (Or.inr ((hL z).2 ⟨Or.inl hz, ?_⟩))
          rcases H.2.2.2.2.1 z (List.mem_append_left _ hz) with h | ⟨v, hv, hu⟩
          · exact Or.inl h
          · refine Or.inr ⟨v, ?_, hu⟩
            rcases List.mem_cons.1 ((erase_perm hw).mem_iff.1 hv) with rfl | h
            · rcases hu with h | h
              · exact absurd h.symm h1
              · exact absurd h.symm h2
            · exact h
  · exact List.nodup_cons.2 ⟨fun h => dj w h hw, (List.nodup_append.1 H.2.1).1⟩

theorem Inv.size : ∀ (n : ℕ) {L rest : List ℕ} {k b : ℕ}, rest.length = n →
    Inv val op l r F T M MM Xt xr yr L rest k b → L.length + k ≤ rest.length + 1 := by
  intro n
  induction n with
  | zero =>
    intro L rest k b hn H
    obtain rfl := List.length_eq_zero_iff.1 hn
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := H
    have : L.length ≤ [F].length := nodup_sub_len (List.nodup_append.1 h2).1 (by
      intro z hz
      rcases h5 z (List.mem_append_left _ hz) with h | ⟨w, hw, _⟩
      · simp [h]
      · simp at hw)
    have hk : k = 0 := by rw [h7]; rfl
    simp at this
    simp [hk]; omega
  | succ n ih =>
    intro L rest k b hn H
    obtain ⟨w, t, rfl⟩ : ∃ w t, rest = w :: t := by
      cases rest with
      | nil => simp at hn
      | cons w t => exact ⟨w, t, rfl⟩
    have hw : w ∈ w :: t := List.mem_cons_self
    obtain ⟨L', nd', hL⟩ := H.next hw
    obtain ⟨H', wL, hk, _⟩ := H.step hw H.1.1 H.1.2.1 nd' hL
    obtain ⟨hs, hd⟩ := H.len_step hw wL hL
    have e : (w :: t).erase w = t := List.erase_cons_head ..
    rw [e] at H' hL
    have hl := ih (by simpa using hn) H'
    simp only [List.length_cons] at hn ⊢
    by_cases h2 : op w = 2
    · have hg := H.2.2.2.1 w hw
      have hr : r w = l w := by
        rcases hg with h | h | h
        · exact absurd h.1 (by omega)
        · exact absurd h.1 (by omega)
        · exact h.2.2.2
      have : (w :: L).length ≤ (l w :: L').length := nodup_sub_len hd (by
        intro z hz; have := hs z hz; rw [hr] at this; simpa using this)
      simp only [List.length_cons] at this
      rw [if_pos h2] at hl hk
      omega
    · have : (w :: L).length ≤ (l w :: r w :: L').length := nodup_sub_len hd hs
      simp only [List.length_cons] at this
      rw [if_neg h2] at hl hk
      omega

theorem cov_any {x y : Fin 7 → Bool} : ∀ {rest L : List ℕ}, Valid l r L rest → (∀ w ∈ rest, GateOk val op l r MM w) →
    ∀ z ∈ L ++ rest, val z x ≠ val z y → ∃ z' ∈ L, val z' x ≠ val z' y := by
  intro rest
  induction rest with
  | nil => intro L _ _ z hz h; exact ⟨z, by simpa using hz, h⟩
  | cons w t ih =>
    intro L ⟨a, b, c⟩ hg z hz h
    have hz' : z ∈ (w :: L) ++ t := by simp at hz ⊢; tauto
    obtain ⟨z', hz', h'⟩ := ih c (fun v hv => hg v (List.mem_cons_of_mem _ hv)) z hz' h
    rcases List.mem_cons.1 hz' with rfl | hz'
    · by_contra hn
      push Not at hn
      have ea := hn _ a
      have eb := hn _ b
      apply h'
      rcases hg z' List.mem_cons_self with g | g | g
      · rw [g.2.2.1, g.2.2.1, ea, eb]
      · rw [g.2.2.1, g.2.2.1, ea, eb]
      · rw [g.2.2.1, g.2.2.1, ea]
    · exact ⟨z', hz', h'⟩

theorem cov_pos {x y : Fin 7 → Bool} : ∀ {rest L : List ℕ}, Valid l r L rest → (∀ w ∈ rest, GateOk val op l r MM w) →
    (∀ w ∈ rest, op w ≠ 2) →
    ∀ z ∈ L ++ rest, val z x = true → val z y = false → ∃ z' ∈ L, val z' x = true ∧ val z' y = false := by
  intro rest
  induction rest with
  | nil => intro L _ _ _ z hz h h2; exact ⟨z, by simpa using hz, h, h2⟩
  | cons w t ih =>
    intro L ⟨a, b, c⟩ hg hn z hz h h2
    have hz' : z ∈ (w :: L) ++ t := by simp at hz ⊢; tauto
    obtain ⟨z', hz', h', h2'⟩ := ih c (fun v hv => hg v (List.mem_cons_of_mem _ hv))
      (fun v hv => hn v (List.mem_cons_of_mem _ hv)) z hz' h h2
    rcases List.mem_cons.1 hz' with rfl | hz'
    · rcases hg z' List.mem_cons_self with g | g | g
      · rw [g.2.2.1] at h' h2'
        simp only [Bool.and_eq_true, Bool.and_eq_false_iff] at h' h2'
        rcases h2' with q | q
        · exact ⟨_, a, h'.1, q⟩
        · exact ⟨_, b, h'.2, q⟩
      · rw [g.2.2.1] at h' h2'
        simp only [Bool.or_eq_true, Bool.or_eq_false_iff] at h' h2'
        rcases h' with q | q
        · exact ⟨_, a, q, h2'.1⟩
        · exact ⟨_, b, q, h2'.2⟩
      · exact absurd g.1 (hn z' List.mem_cons_self)
    · exact ⟨z', hz', h', h2'⟩

-- semantic separation used for k pending NOT gates
def Sp (val : ℕ → (Fin 7 → Bool) → Bool) (k : ℕ) (z : ℕ) (x y : Fin 7 → Bool) : Prop :=
  if k = 0 then val z x = true ∧ val z y = false else val z x ≠ val z y

theorem sp_sem {z : ℕ} (h : Sem val T M xr yr z) (k p : ℕ) :
    (sp T M k z).testBit p = true ↔ M.testBit p = true ∧ Sp val k z (xr p) (yr p) := by
  unfold sp Sp
  by_cases hk : k = 0
  · subst hk
    change ((z &&& M) &&& ((z >>> T) ^^^ M)).testBit p = true ↔ _
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight]
    cases hm : M.testBit p
    · simp
    · obtain ⟨a, b⟩ := h p hm
      rw [a, b]; simp
  · rw [beqf hk, if_neg hk]
    change ((z ^^^ (z >>> T)) &&& M).testBit p = true ↔ _
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight]
    cases hm : M.testBit p
    · simp
    · obtain ⟨a, b⟩ := h p hm
      rw [a, b]; simp

theorem Inv.noNot {L rest : List ℕ} {b : ℕ} (H : Inv val op l r F T M MM Xt xr yr L rest 0 b) :
    ∀ w ∈ rest, op w ≠ 2 := by
  intro w hw h
  have : 0 < cN op rest := by
    unfold cN; rw [List.countP_pos_iff]; exact ⟨w, hw, by simp [h]⟩
  have := H.2.2.2.2.2.2.1
  omega

theorem Inv.cover {L rest : List ℕ} {k b : ℕ} (H : Inv val op l r F T M MM Xt xr yr L rest k b)
    {x y : Fin 7 → Bool} (hx : val F x = true) (hy : val F y = false) : ∃ z ∈ L, Sp val k z x y := by
  unfold Sp
  by_cases hk : k = 0
  · subst hk
    simp only [if_true]
    exact cov_pos H.1 H.2.2.2.1 H.noNot F H.2.2.2.2.2.1 hx hy
  · simp only [if_neg hk]
    exact cov_any H.1 H.2.2.2.1 F H.2.2.2.2.2.1 (by rw [hx, hy]; simp)

-- read-once form
def RO (val : ℕ → (Fin 7 → Bool) → Bool) (F : ℕ) (L : List ℕ) (k : ℕ) : Prop :=
  ∃ (A : ℕ → ℕ → Prop) (s : ℕ → Bool) (P Q : (Fin 7 → Bool) → ℕ → Prop),
    (∀ x, val F x = true → ∀ i, P x i → i ∈ L ∧ val i x = s i) ∧
    (∀ y, val F y = false → ∀ i, Q y i → i ∈ L ∧ val i y = !s i) ∧
    (∀ x, val F x = true → ∀ i j, i ≠ j → P x i → P x j → A i j) ∧
    (∀ y, val F y = false → ∀ i j, i ≠ j → Q y i → Q y j → ¬ A i j) ∧
    (∀ x y, val F x = true → val F y = false → ∃ i, P x i ∧ Q y i) ∧
    (k = 0 → ∀ i ∈ L, s i = true)

theorem RO.base (L : List ℕ) (k : ℕ) (hF : F ∈ L) (hL : ∀ z ∈ L, z = F) : RO val F L k := by
  refine ⟨fun _ _ => True, fun _ => true, fun _ i => i = F, fun _ i => i = F, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x hx i rfl; exact ⟨hF, hx⟩
  · rintro x hx i rfl; exact ⟨hF, by simpa using hx⟩
  · intros; trivial
  · rintro y _ i j hij rfl rfl; exact absurd rfl hij
  · intro x y _ _; exact ⟨F, rfl, rfl⟩
  · intros; rfl

theorem RO.bin {L L1 : List ℕ} {k w a c : ℕ} (hac : a ≠ c) (ha : a ∈ L) (hc : c ∈ L) (ha1 : a ∉ L1) (hc1 : c ∉ L1)
    (hsub : ∀ z ∈ L1, z = w ∨ z ∈ L) (hw : w ∉ L) (hw1 : w ∈ L1) (hsup : ∀ z ∈ L, z ≠ a → z ≠ c → z ∈ L1)
    (hg : (∀ x, val w x = (val a x && val c x)) ∨ (∀ x, val w x = (val a x || val c x)))
    (R : RO val F L1 k) : RO val F L k := by
  obtain ⟨A, s, P, Q, h1, h2, h3, h4, h5, h6⟩ := R
  -- v : conjunction in the literal of w
  obtain ⟨v, hv⟩ : ∃ v : Bool, ∀ x, (val w x = s w → (v = true → val a x = s w ∧ val c x = s w) ∧
      (v = false → val a x = s w ∨ val c x = s w)) ∧ (val w x = !s w →
      (v = true → val a x = (!s w) ∨ val c x = (!s w)) ∧ (v = false → val a x = (!s w) ∧ val c x = (!s w))) := by
    rcases hg with hg | hg
    · refine ⟨s w, fun x => ?_⟩
      rw [hg x]
      cases val a x <;> cases val c x <;> cases s w <;> simp
    · refine ⟨!s w, fun x => ?_⟩
      rw [hg x]
      cases val a x <;> cases val c x <;> cases s w <;> simp
  let φ : ℕ → ℕ := fun z => if z = a ∨ z = c then w else z
  have φa : φ a = w := by simp [φ]
  have φc : φ c = w := by simp [φ]
  have φo : ∀ z, z ≠ a → z ≠ c → φ z = z := by intro z h h'; simp [φ, h, h']
  have wa : w ≠ a := fun h => hw (h ▸ ha)
  have wc : w ≠ c := fun h => hw (h ▸ hc)
  have nL1 : ∀ z ∈ L1, z ≠ a ∧ z ≠ c := fun z hz => ⟨fun h => ha1 (h ▸ hz), fun h => hc1 (h ▸ hz)⟩
  -- choice sets
  let PP : (Fin 7 → Bool) → ℕ → Prop := fun x i => (i ≠ w ∧ P x i) ∨ (P x w ∧ (i = a ∨ i = c) ∧ val i x = s w ∧
    (v = false → (i = a ∨ val a x ≠ s w)))
  let QQ : (Fin 7 → Bool) → ℕ → Prop := fun y i => (i ≠ w ∧ Q y i) ∨ (Q y w ∧ (i = a ∨ i = c) ∧ val i y = (!s w) ∧
    (v = true → (i = a ∨ val a y ≠ !s w)))
  refine ⟨fun i j => if φ i = φ j then v = true else A (φ i) (φ j), fun z => s (φ z), PP, QQ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x hx i (⟨hi, hp⟩ | ⟨hp, hi, hval, _⟩)
    · obtain ⟨m, e⟩ := h1 x hx i hp
      have := nL1 i m
      refine ⟨?_, by simp only [φo i this.1 this.2]; exact e⟩
      rcases hsub i m with h | h
      · exact absurd h hi
      · exact h
    · rcases hi with rfl | rfl
      · exact ⟨ha, by simp only [φa]; exact hval⟩
      · exact ⟨hc, by simp only [φc]; exact hval⟩
  · rintro x hx i (⟨hi, hp⟩ | ⟨hp, hi, hval, _⟩)
    · obtain ⟨m, e⟩ := h2 x hx i hp
      have := nL1 i m
      refine ⟨?_, by simp only [φo i this.1 this.2]; exact e⟩
      rcases hsub i m with h | h
      · exact absurd h hi
      · exact h
    · rcases hi with rfl | rfl
      · exact ⟨ha, by simp only [φa]; exact hval⟩
      · exact ⟨hc, by simp only [φc]; exact hval⟩
  · rintro x hx i j hij (⟨hi, hp⟩ | ⟨hp, hi, hval, hone⟩) (⟨hj, hq⟩ | ⟨hq, hj, hval', hone'⟩)
    · have ni := nL1 i (h1 x hx i hp).1
      have nj := nL1 j (h1 x hx j hq).1
      simp only [φo i ni.1 ni.2, φo j nj.1 nj.2]
      rw [if_neg hij]; exact h3 x hx i j hij hp hq
    · have ni := nL1 i (h1 x hx i hp).1
      have : φ j = w := by rcases hj with rfl | rfl <;> simp [φ]
      simp only [φo i ni.1 ni.2, this]
      rw [if_neg hi]; exact h3 x hx i w hi hp hq
    · have nj := nL1 j (h1 x hx j hq).1
      have : φ i = w := by rcases hi with rfl | rfl <;> simp [φ]
      simp only [φo j nj.1 nj.2, this]
      rw [if_neg (Ne.symm hj)]; exact h3 x hx w j (Ne.symm hj) hp hq
    · have e1 : φ i = w := by rcases hi with rfl | rfl <;> simp [φ]
      have e2 : φ j = w := by rcases hj with rfl | rfl <;> simp [φ]
      simp only [e1, e2, if_true]
      cases hvv : v
      · exfalso
        have o1 := hone hvv
        have o2 := hone' hvv
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact hij rfl
        · rcases o2 with h | h
          · exact hac h.symm
          · exact h hval
        · rcases o1 with h | h
          · exact hac h.symm
          · exact h hval'
        · exact hij rfl
      · rfl
  · rintro x hx i j hij (⟨hi, hp⟩ | ⟨hp, hi, hval, hone⟩) (⟨hj, hq⟩ | ⟨hq, hj, hval', hone'⟩)
    · have ni := nL1 i (h2 x hx i hp).1
      have nj := nL1 j (h2 x hx j hq).1
      simp only [φo i ni.1 ni.2, φo j nj.1 nj.2]
      rw [if_neg hij]; exact h4 x hx i j hij hp hq
    · have ni := nL1 i (h2 x hx i hp).1
      have : φ j = w := by rcases hj with rfl | rfl <;> simp [φ]
      simp only [φo i ni.1 ni.2, this]
      rw [if_neg hi]; exact h4 x hx i w hi hp hq
    · have nj := nL1 j (h2 x hx j hq).1
      have : φ i = w := by rcases hi with rfl | rfl <;> simp [φ]
      simp only [φo j nj.1 nj.2, this]
      rw [if_neg (Ne.symm hj)]; exact h4 x hx w j (Ne.symm hj) hp hq
    · have e1 : φ i = w := by rcases hi with rfl | rfl <;> simp [φ]
      have e2 : φ j = w := by rcases hj with rfl | rfl <;> simp [φ]
      simp only [e1, e2, if_true]
      cases hvv : v
      · simp
      · exfalso
        have o1 := hone hvv
        have o2 := hone' hvv
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact hij rfl
        · rcases o2 with h | h
          · exact hac h.symm
          · exact h hval
        · rcases o1 with h | h
          · exact hac h.symm
          · exact h hval'
        · exact hij rfl
  · intro x y hx hy
    obtain ⟨i, hp, hq⟩ := h5 x y hx hy
    by_cases hi : i = w
    · subst hi
      have vx := ((hv x).1 (h1 x hx _ hp).2)
      have vy := ((hv y).2 (h2 y hy _ hq).2)
      cases hvv : v
      · obtain ⟨ya, yc⟩ := vy.2 hvv
        by_cases xa : val a x = s i
        · exact ⟨a, Or.inr ⟨hp, Or.inl rfl, xa, fun _ => Or.inl rfl⟩, Or.inr ⟨hq, Or.inl rfl, ya, fun _ => Or.inl rfl⟩⟩
        · have xc : val c x = s i := (vx.2 hvv).resolve_left xa
          exact ⟨c, Or.inr ⟨hp, Or.inr rfl, xc, fun _ => Or.inr xa⟩,
            Or.inr ⟨hq, Or.inr rfl, yc, fun h => by rw [hvv] at h; exact absurd h (by simp)⟩⟩
      · obtain ⟨xa, xc⟩ := vx.1 hvv
        by_cases ya : val a y = !s i
        · exact ⟨a, Or.inr ⟨hp, Or.inl rfl, xa, fun _ => Or.inl rfl⟩, Or.inr ⟨hq, Or.inl rfl, ya, fun _ => Or.inl rfl⟩⟩
        · have yc : val c y = !s i := (vy.1 hvv).resolve_left ya
          exact ⟨c, Or.inr ⟨hp, Or.inr rfl, xc, fun h => by rw [hvv] at h; exact absurd h (by simp)⟩,
            Or.inr ⟨hq, Or.inr rfl, yc, fun _ => Or.inr ya⟩⟩
    · exact ⟨i, Or.inl ⟨hi, hp⟩, Or.inl ⟨hi, hq⟩⟩
  · intro hk i hi
    by_cases h1a : i = a ∨ i = c
    · have e : φ i = w := by rcases h1a with rfl | rfl <;> simp [φ]
      simp only [e]
      exact h6 hk w hw1
    · push Not at h1a
      simp only [φo i h1a.1 h1a.2]
      exact h6 hk i (hsup i hi h1a.1 h1a.2)

theorem RO.neg {L L1 : List ℕ} {k w a : ℕ} (ha : a ∈ L) (ha1 : a ∉ L1)
    (hsub : ∀ z ∈ L1, z = w ∨ z ∈ L) (hw : w ∉ L)
    (hg : ∀ x, val w x = !val a x) (hk0 : k ≠ 0)
    (R : RO val F L1 (k - 1)) : RO val F L k := by
  obtain ⟨A, s, P, Q, h1, h2, h3, h4, h5, h6⟩ := R
  let φ : ℕ → ℕ := fun z => if z = a then w else z
  have φa : φ a = w := by simp [φ]
  have φo : ∀ z, z ≠ a → φ z = z := by intro z h; simp [φ, h]
  have wa : w ≠ a := fun h => hw (h ▸ ha)
  have nL1 : ∀ z ∈ L1, z ≠ a := fun z hz h => ha1 (h ▸ hz)
  refine ⟨fun i j => A (φ i) (φ j), fun z => if z = a then !s w else s z, fun x i => (i ≠ w ∧ P x i) ∨ (i = a ∧ P x w),
    fun x i => (i ≠ w ∧ Q x i) ∨ (i = a ∧ Q x w), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x hx i (⟨hi, hp⟩ | ⟨rfl, hp⟩)
    · obtain ⟨m, e⟩ := h1 x hx i hp
      refine ⟨(hsub i m).resolve_left hi, ?_⟩
      simp only [if_neg (nL1 i m)]; exact e
    · refine ⟨ha, ?_⟩
      have := (h1 x hx w hp).2
      rw [hg] at this
      simp only [if_true]; rw [← this]; simp
  · rintro x hx i (⟨hi, hp⟩ | ⟨rfl, hp⟩)
    · obtain ⟨m, e⟩ := h2 x hx i hp
      refine ⟨(hsub i m).resolve_left hi, ?_⟩
      simp only [if_neg (nL1 i m)]; exact e
    · refine ⟨ha, ?_⟩
      have := (h2 x hx w hp).2
      rw [hg] at this
      simp only [if_true]; rw [← this]; simp
  · rintro x hx i j hij (⟨hi, hp⟩ | ⟨rfl, hp⟩) (⟨hj, hq⟩ | ⟨rfl, hq⟩)
    · rw [φo i (nL1 i (h1 x hx i hp).1), φo j (nL1 j (h1 x hx j hq).1)]; exact h3 x hx i j hij hp hq
    · rw [φo i (nL1 i (h1 x hx i hp).1), φa]; exact h3 x hx i w hi hp hq
    · rw [φo j (nL1 j (h1 x hx j hq).1), φa]; exact h3 x hx w j (Ne.symm hj) hp hq
    · exact absurd rfl hij
  · rintro x hx i j hij (⟨hi, hp⟩ | ⟨rfl, hp⟩) (⟨hj, hq⟩ | ⟨rfl, hq⟩)
    · show ¬ A (φ i) (φ j); rw [φo i (nL1 i (h2 x hx i hp).1), φo j (nL1 j (h2 x hx j hq).1)]; exact h4 x hx i j hij hp hq
    · show ¬ A (φ i) (φ j); rw [φo i (nL1 i (h2 x hx i hp).1), φa]; exact h4 x hx i w hi hp hq
    · show ¬ A (φ i) (φ j); rw [φo j (nL1 j (h2 x hx j hq).1), φa]; exact h4 x hx w j (Ne.symm hj) hp hq
    · exact absurd rfl hij
  · intro x y hx hy
    obtain ⟨i, hp, hq⟩ := h5 x y hx hy
    by_cases hi : i = w
    · subst hi; exact ⟨a, Or.inr ⟨rfl, hp⟩, Or.inr ⟨rfl, hq⟩⟩
    · exact ⟨i, Or.inl ⟨hi, hp⟩, Or.inl ⟨hi, hq⟩⟩
  · intro h; exact absurd h hk0

theorem Inv.tight : ∀ (n : ℕ) {L rest : List ℕ} {k b : ℕ}, rest.length = n →
    Inv val op l r F T M MM Xt xr yr L rest k b → L.length + k = rest.length + 1 → RO val F L k := by
  intro n
  induction n with
  | zero =>
    intro L rest k b hn H _
    obtain rfl := List.length_eq_zero_iff.1 hn
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := H
    refine RO.base L k (by simpa using h6) ?_
    intro z hz
    rcases h5 z (List.mem_append_left _ hz) with h | ⟨w, hw, _⟩
    · exact h
    · simp at hw
  | succ n ih =>
    intro L rest k b hn H ht
    obtain ⟨w, t, rfl⟩ : ∃ w t, rest = w :: t := by
      cases rest with
      | nil => simp at hn
      | cons w t => exact ⟨w, t, rfl⟩
    have hw : w ∈ w :: t := List.mem_cons_self
    obtain ⟨L', nd', hL⟩ := H.next hw
    obtain ⟨H', wL, hk, _⟩ := H.step hw H.1.1 H.1.2.1 nd' hL
    obtain ⟨hs, hd⟩ := H.len_step hw wL hL
    have e : (w :: t).erase w = t := List.erase_cons_head ..
    rw [e] at H' hL
    have hn' : t.length = n := by simpa using hn
    have hl := Inv.size n hn' H'
    have wnL : w ∉ L := (List.nodup_cons.1 hd).1
    have hsub : ∀ z ∈ L', z = w ∨ z ∈ L := fun z hz => ((hL z).1 hz).1.symm
    simp only [List.length_cons] at hn ht
    have len2 : (∀ z ∈ w :: L, z ∈ L') → False ∨ (w :: L).length ≤ L'.length := fun h => Or.inr (nodup_sub_len hd h)
    rcases H.2.2.2.1 w hw with hg | hg | hg
    all_goals have opw := hg.1
    · rw [opw] at hl hk H'
      simp only [show ¬ ((0 : ℕ) = 2) by omega, if_false, Nat.sub_zero] at hl hk H'
      have q : (w :: L).length ≤ (l w :: r w :: L').length := nodup_sub_len hd hs
      simp only [List.length_cons] at q
      have na : l w ∉ L' := by
        intro h
        have : (w :: L).length ≤ (r w :: L').length := nodup_sub_len hd (by
          intro z hz
          have := hs z hz
          simp only [List.mem_cons] at this ⊢
          rcases this with rfl | h' | h'
          · exact Or.inr h
          · exact Or.inl h'
          · exact Or.inr h')
        simp only [List.length_cons] at this; omega
      have nb : r w ∉ L' := by
        intro h
        have : (w :: L).length ≤ (l w :: L').length := nodup_sub_len hd (by
          intro z hz
          have := hs z hz
          simp only [List.mem_cons] at this ⊢
          rcases this with h' | rfl | h'
          · exact Or.inl h'
          · exact Or.inr h
          · exact Or.inr h')
        simp only [List.length_cons] at this; omega
      refine RO.bin hg.2.2.2 H.1.1 H.1.2.1 na nb hsub wnL wL ?_ (Or.inl hg.2.2.1) (ih hn' H' (by omega))
      intro z hz h1 h2
      have := hs z (List.mem_cons_of_mem _ hz)
      simp only [List.mem_cons, h1, h2, false_or] at this
      exact this
    · rw [opw] at hl hk H'
      simp only [show ¬ ((1 : ℕ) = 2) by omega, if_false, Nat.sub_zero] at hl hk H'
      have q : (w :: L).length ≤ (l w :: r w :: L').length := nodup_sub_len hd hs
      simp only [List.length_cons] at q
      have na : l w ∉ L' := by
        intro h
        have : (w :: L).length ≤ (r w :: L').length := nodup_sub_len hd (by
          intro z hz
          have := hs z hz
          simp only [List.mem_cons] at this ⊢
          rcases this with rfl | h' | h'
          · exact Or.inr h
          · exact Or.inl h'
          · exact Or.inr h')
        simp only [List.length_cons] at this; omega
      have nb : r w ∉ L' := by
        intro h
        have : (w :: L).length ≤ (l w :: L').length := nodup_sub_len hd (by
          intro z hz
          have := hs z hz
          simp only [List.mem_cons] at this ⊢
          rcases this with h' | rfl | h'
          · exact Or.inl h'
          · exact Or.inr h
          · exact Or.inr h')
        simp only [List.length_cons] at this; omega
      refine RO.bin hg.2.2.2 H.1.1 H.1.2.1 na nb hsub wnL wL ?_ (Or.inr hg.2.2.1) (ih hn' H' (by omega))
      intro z hz h1 h2
      have := hs z (List.mem_cons_of_mem _ hz)
      simp only [List.mem_cons, h1, h2, false_or] at this
      exact this
    · have hr : r w = l w := hg.2.2.2
      rw [opw] at hl hk H'
      simp only [if_true] at hl hk H'
      have q : (w :: L).length ≤ (l w :: L').length := nodup_sub_len hd (by
        intro z hz; have := hs z hz; rw [hr] at this; simpa using this)
      simp only [List.length_cons] at q
      have na : l w ∉ L' := by
        intro h
        have : (w :: L).length ≤ L'.length := nodup_sub_len hd (by
          intro z hz
          have := hs z hz
          rw [hr] at this
          simp only [List.mem_cons] at this
          rcases this with rfl | rfl | h'
          · exact h
          · exact h
          · exact h')
        simp only [List.length_cons] at this; omega
      exact RO.neg H.1.1 na hsub wnL hg.2.2.1 (by omega) (ih hn' H' (by omega))

-- essential separation and conflicts
def Ess (val : ℕ → (Fin 7 → Bool) → Bool) (k : ℕ) (L : List ℕ) (i : ℕ) (x y : Fin 7 → Bool) : Prop :=
  val F x = true ∧ val F y = false ∧ Sp val k i x y ∧ ∀ z ∈ L, Sp val k z x y → z = i

def Conf (val : ℕ → (Fin 7 → Bool) → Bool) (F k : ℕ) (L : List ℕ) (i j : ℕ) : Prop :=
  i ≠ j ∧ i ∈ L ∧ j ∈ L ∧
  (∃ x y y', Ess (F := F) val k L i x y ∧ Ess (F := F) val k L j x y') ∧
  (∃ y x x', Ess (F := F) val k L i x y ∧ Ess (F := F) val k L j x' y)

theorem RO.ess {L : List ℕ} {k : ℕ} {A : ℕ → ℕ → Prop} {s : ℕ → Bool} {P Q : (Fin 7 → Bool) → ℕ → Prop}
    (h1 : ∀ x, val F x = true → ∀ i, P x i → i ∈ L ∧ val i x = s i)
    (h2 : ∀ y, val F y = false → ∀ i, Q y i → i ∈ L ∧ val i y = !s i)
    (h5 : ∀ x y, val F x = true → val F y = false → ∃ i, P x i ∧ Q y i)
    (h6 : k = 0 → ∀ i ∈ L, s i = true) {i : ℕ} {x y : Fin 7 → Bool} (hE : Ess (F := F) val k L i x y) :
    P x i ∧ Q y i := by
  obtain ⟨hx, hy, _, hu⟩ := hE
  obtain ⟨z, hp, hq⟩ := h5 x y hx hy
  have a := h1 x hx z hp
  have c := h2 y hy z hq
  have : Sp val k z x y := by
    unfold Sp
    by_cases hk : k = 0
    · rw [if_pos hk]
      have := h6 hk z a.1
      rw [a.2, c.2, this]; simp
    · rw [if_neg hk, a.2, c.2]; cases s z <;> simp
  have := hu z a.1 this
  subst this
  exact ⟨hp, hq⟩

theorem RO.noConf {L : List ℕ} {k i j : ℕ} (R : RO val F L k) : ¬ Conf val F k L i j := by
  rintro ⟨hij, _, _, ⟨x, y, y', e1, e2⟩, ⟨v, u, u', e3, e4⟩⟩
  obtain ⟨A, s, P, Q, h1, h2, h3, h4, h5, h6⟩ := R
  have q1 := RO.ess (A := A) h1 h2 h5 h6 e1
  have q2 := RO.ess (A := A) h1 h2 h5 h6 e2
  have q3 := RO.ess (A := A) h1 h2 h5 h6 e3
  have q4 := RO.ess (A := A) h1 h2 h5 h6 e4
  exact h4 v e3.2.1 i j hij q3.2 q4.2 (h3 x e1.1 i j hij q1.1 q2.1)

theorem Ess.keep {L L' : List ℕ} {k i w a c : ℕ} {x y : Fin 7 → Bool} (hE : Ess (F := F) val k L i x y)
    (hsub : ∀ z ∈ L', z = w ∨ z ∈ L) (ha : a ∈ L) (hc : c ∈ L) (hia : i ≠ a) (hic : i ≠ c)
    (hg : (∀ x, val w x = (val a x && val c x)) ∨ (∀ x, val w x = (val a x || val c x))) :
    Ess (F := F) val k L' i x y := by
  obtain ⟨hx, hy, hs, hu⟩ := hE
  refine ⟨hx, hy, hs, ?_⟩
  intro z hz h
  rcases hsub z hz with rfl | hz
  · exfalso
    have na : ¬ Sp val k a x y := fun h => hia (hu a ha h).symm
    have nc : ¬ Sp val k c x y := fun h => hic (hu c hc h).symm
    unfold Sp at h na nc
    by_cases hk : k = 0
    · rw [if_pos hk] at h na nc
      rcases hg with g | g <;> rw [g x, g y] at h <;> revert h na nc <;>
        cases val a x <;> cases val a y <;> cases val c x <;> cases val c y <;> simp
    · rw [if_neg hk] at h na nc
      rcases hg with g | g <;> rw [g x, g y] at h <;> revert h na nc <;>
        cases val a x <;> cases val a y <;> cases val c x <;> cases val c y <;> simp
  · exact hu z hz h

theorem Conf.keep {L L' : List ℕ} {k i j w a c : ℕ} (hE : Conf val F k L i j)
    (hsub : ∀ z ∈ L', z = w ∨ z ∈ L) (hi' : i ∈ L') (hj' : j ∈ L') (ha : a ∈ L) (hc : c ∈ L)
    (hia : i ≠ a) (hic : i ≠ c) (hja : j ≠ a) (hjc : j ≠ c)
    (hg : (∀ x, val w x = (val a x && val c x)) ∨ (∀ x, val w x = (val a x || val c x))) :
    Conf val F k L' i j := by
  obtain ⟨hij, _, _, ⟨x, y, y', e1, e2⟩, ⟨v, u, u', e3, e4⟩⟩ := hE
  exact ⟨hij, hi', hj', ⟨x, y, y', e1.keep hsub ha hc hia hic hg, e2.keep hsub ha hc hja hjc hg⟩,
    ⟨v, u, u', e3.keep hsub ha hc hia hic hg, e4.keep hsub ha hc hja hjc hg⟩⟩

def wds (pf : Pf) : List ℕ := pf.map (fun e => e.2.2.2)

def PfV (XS : List ℕ) : Pf → Prop
  | [] => True
  | e :: t => (e.2.1 ∈ XS ∨ e.2.1 ∈ wds t) ∧ (e.2.2.1 ∈ XS ∨ e.2.2.1 ∈ wds t) ∧ PfV XS t

def PfI (op l r : ℕ → ℕ) (XS gs : List ℕ) (pf : Pf) (L rest : List ℕ) : Prop :=
  (∀ e ∈ pf, op e.2.2.2 = e.1 ∧ ((l e.2.2.2 = e.2.1 ∧ r e.2.2.2 = e.2.2.1) ∨ (l e.2.2.2 = e.2.2.1 ∧ r e.2.2.2 = e.2.1))) ∧
  (wds pf ++ rest).Perm gs ∧ PfV XS pf ∧ (∀ z ∈ L, z ∈ XS ∨ z ∈ wds pf)

def Excl (op l r : ℕ → ℕ) (A T1 : List ℕ) (c : ℕ) (B : List ℕ) (nt : Bool) (rest : List ℕ) : Prop :=
  ∀ w ∈ rest, l w ∈ A ++ c :: B → r w ∈ A ++ c :: B →
    (l w ∈ B ∨ r w ∈ B) ∨ (l w = c ∧ r w ∈ T1) ∨ (r w = c ∧ l w ∈ T1) ∨ (op w = 2 ∧ l w = c ∧ nt = true)

variable (val op l r F T M MM Xt xr yr)
def Node (XS gs : List ℕ) (n k b sl : ℕ) (A T1 : List ℕ) (c : ℕ) (B : List ℕ) (nt : Bool) (e1 e2 : ℕ)
    (K : List (ℕ × ℕ)) (pf : Pf) (rest : List ℕ) : Prop :=
  rest.length = n ∧ Inv val op l r F T M MM Xt xr yr (A ++ c :: B) rest k b ∧
  (A ++ c :: B).length + k + sl = n + 1 ∧ ((∀ a ∈ T1, a ∈ A) ∧ T1.Nodup) ∧ Excl op l r A T1 c B nt rest ∧
  (∀ p, e1.testBit p = decide ((A ++ c :: B).countP (fun w => (sp T M k w).testBit p) = 1)) ∧
  (∀ p, e2.testBit p = decide ((A ++ c :: B).countP (fun w => (sp T M k w).testBit p) = 2)) ∧
  (∀ e ∈ K, Conf val F k (A ++ c :: B) e.1 e.2) ∧ PfI op l r XS gs pf (A ++ c :: B) rest

def Good (XS gs : List ℕ) (n : ℕ) {ι : Type} (C : ι → Sty) : Prop :=
  ∀ k b sl A T1 c B nt e1 e2 K pf rest, (∀ i, C i k b sl A T1 c B nt e1 e2 K pf = true) →
    Node val op l r F T M MM Xt xr yr XS gs n k b sl A T1 c B nt e1 e2 K pf rest → False

variable {val op l r F T M MM Xt xr yr}

def CtxF (val : ℕ → (Fin 7 → Bool) → Bool) (F M : ℕ) (xr yr : ℕ → Fin 7 → Bool) : Prop :=
  ∀ p, M.testBit p = true → val F (xr p) = true ∧ val F (yr p) = false
def CtxC (M G P : ℕ) (xr yr : ℕ → Fin 7 → Bool) : Prop :=
  ∀ e e' : ℕ, (∀ p, e.testBit p = true → M.testBit p = true) → (∀ p, e'.testBit p = true → M.testBit p = true) →
    cfl P (Nat.land (Nat.land (Nat.add e M) G) (Nat.land (Nat.add e' M) G)) = true →
    (∃ p p', e.testBit p = true ∧ e'.testBit p' = true ∧ xr p = xr p') ∧
    (∃ p p', e.testBit p = true ∧ e'.testBit p' = true ∧ yr p = yr p')

theorem ess_of_bit {L rest : List ℕ} {k b : ℕ} (H : Inv val op l r F T M MM Xt xr yr L rest k b)
    (hF : CtxF val F M xr yr) {e1 : ℕ} (he : ∀ p, e1.testBit p = decide (L.countP (fun w => (sp T M k w).testBit p) = 1))
    {i p : ℕ} (hi : i ∈ L) (h1 : e1.testBit p = true) (h2 : (sp T M k i).testBit p = true) :
    Ess (F := F) val k L i (xr p) (yr p) := by
  have hS : ∀ z ∈ L, Sem val T M xr yr z := fun z hz => H.2.2.1 z (List.mem_append_left _ hz)
  have hm := sp_sub _ _ _ _ _ h2
  refine ⟨(hF p hm).1, (hF p hm).2, ((sp_sem (hS i hi) k p).1 h2).2, ?_⟩
  intro z hz hs
  by_contra hne
  have hz2 := (sp_sem (hS z hz) k p).2 ⟨hm, hs⟩
  have := two_le_countP (l := L) (p := fun w => (sp T M k w).testBit p) hne hz hi hz2 h2
  rw [he] at h1
  simp only [decide_eq_true_eq] at h1
  omega

theorem conf_of_ed {L rest : List ℕ} {k b G P : ℕ} (H : Inv val op l r F T M MM Xt xr yr L rest k b)
    (hF : CtxF val F M xr yr) (hC : CtxC M G P xr yr) {e1 : ℕ}
    (he : ∀ p, e1.testBit p = decide (L.countP (fun w => (sp T M k w).testBit p) = 1))
    {e : ℕ × ℕ} (h : e ∈ ed P (gl T M G k e1 L)) : Conf val F k L e.1 e.2 := by
  rw [gl_eq] at h
  have hnd : L.Nodup := (List.nodup_append.1 H.2.1).1
  obtain ⟨hne, x, hx, y, hy, e1', e2', hc⟩ := ed_mem P _ (by
    rw [List.map_map]; simpa [Function.comp_def] using hnd) e h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
  simp only at e1' e2' hc
  have sb : ∀ z p, (Nat.land (sp T M k z) e1).testBit p = true →
      e1.testBit p = true ∧ (sp T M k z).testBit p = true := by
    intro z p hp
    change ((sp T M k z) &&& e1).testBit p = true at hp
    rw [Nat.testBit_and] at hp; simp at hp; exact ⟨hp.2, hp.1⟩
  obtain ⟨⟨p, p', a1, a2, a3⟩, ⟨q, q', b1, b2, b3⟩⟩ := hC _ _
    (fun p hp => sp_sub _ _ _ _ _ (sb i p hp).2) (fun p hp => sp_sub _ _ _ _ _ (sb j p hp).2) hc
  rw [e1', e2'] at hne ⊢
  have E := fun {z p} hz hp => ess_of_bit H hF he (i := z) (p := p) hz (sb z p hp).1 (sb z p hp).2
  refine ⟨hne, hi, hj, ⟨xr p, yr p, yr p', E hi a1, ?_⟩, ⟨yr q, xr q, xr q', E hi b1, ?_⟩⟩
  · rw [a3]; exact E hj a2
  · rw [b3]; exact E hj b2

theorem xd (m n : ℕ) : (decide (m ≤ n) ^^ decide (m + 1 ≤ n)) = decide (n = m) := by
  rcases lt_trichotomy n m with h | h | h
  · have a : ¬ m ≤ n := by omega
    have b : ¬ m + 1 ≤ n := by omega
    have c : ¬ n = m := by omega
    simp only [a, b, c]; rfl
  · subst h; simp
  · have a : m ≤ n := by omega
    have b : m + 1 ≤ n := by omega
    have c : ¬ n = m := by omega
    simp only [a, b, c]; rfl

theorem nd_good {XS gs : List ℕ} {n G P : ℕ} {ι : Type} {C : ι → Sty}
    (hG : Good val op l r F T M MM Xt xr yr XS gs n C)
    (hF : CtxF val F M xr yr) (hC : CtxC M G P xr yr)
    {k b sl : ℕ} {A T1 : List ℕ} {c : ℕ} {B : List ℕ} {nt : Bool} {pf : Pf} {rest : List ℕ}
    (h : ∀ i, nd T M G P (C i) k b sl pf A T1 c B nt = true) (hn : rest.length = n)
    (H : Inv val op l r F T M MM Xt xr yr (A ++ c :: B) rest k b)
    (hs : (A ++ c :: B).length + k + sl = n + 1) (hT : (∀ a ∈ T1, a ∈ A) ∧ T1.Nodup)
    (hE : Excl op l r A T1 c B nt rest) (hp : PfI op l r XS gs pf (A ++ c :: B) rest) : False := by
  have hcat : cat (c :: B) A = A ++ c :: B := cat_eq _ _
  obtain ⟨r1, r2, r3, hq, b1, b2, b3⟩ := occ_zero T M k (A ++ c :: B)
  have hS : ∀ z ∈ A ++ c :: B, Sem val T M xr yr z := fun z hz => H.2.2.1 z (List.mem_append_left _ hz)
  have hr1 : r1 = M := by
    apply Nat.eq_of_testBit_eq
    intro p
    rw [b1]
    by_cases hm : M.testBit p = true
    · rw [hm, decide_eq_true_eq]
      obtain ⟨z, hz, hsz⟩ := H.cover (hF p hm).1 (hF p hm).2
      have : 0 < (A ++ c :: B).countP (fun w => (sp T M k w).testBit p) :=
        List.countP_pos_iff.2 ⟨z, hz, (sp_sem (hS z hz) k p).2 ⟨hm, hsz⟩⟩
      omega
    · rw [Bool.not_eq_true] at hm
      rw [hm, decide_eq_false_iff_not]
      intro hh
      obtain ⟨z, hz, hsz⟩ := List.countP_pos_iff.1 (show 0 < _ from hh)
      rw [sp_sub _ _ _ _ _ hsz] at hm
      exact absurd hm (by simp)
  have c1 : ∀ p, (Nat.xor r1 r2).testBit p = decide ((A ++ c :: B).countP (fun w => (sp T M k w).testBit p) = 1) := by
    intro p
    change (r1 ^^^ r2).testBit p = _
    rw [Nat.testBit_xor, b1, b2]; exact xd 1 _
  have c2 : ∀ p, (Nat.xor r2 r3).testBit p = decide ((A ++ c :: B).countP (fun w => (sp T M k w).testBit p) = 2) := by
    intro p
    change (r2 ^^^ r3).testBit p = _
    rw [Nat.testBit_xor, b2, b3]; exact xd 2 _
  have hK : ∀ e ∈ ed P (gl T M G k (Nat.xor r1 r2) (A ++ c :: B)), Conf val F k (A ++ c :: B) e.1 e.2 :=
    fun e he => conf_of_ed H hF hC c1 he
  refine hG k b sl A T1 c B nt (Nat.xor r1 r2) (Nat.xor r2 r3) (ed P (gl T M G k (Nat.xor r1 r2) (A ++ c :: B))) pf rest
    ?_ ⟨hn, H, hs, hT, hE, c1, c2, hK, hp⟩
  intro i
  have hi := h i
  unfold nd nd1 at hi
  have hb : Nat.beq r1 M = true := by rw [hr1]; exact Nat.beq_refl M
  rw [hcat, hq, hb, Bool.cond_true] at hi
  unfold nd2 nd3 at hi
  by_cases hsl : sl = 0
  · have R := Inv.tight n hn H (by omega)
    have hne : ne (ed P (gl T M G k (Nat.xor r1 r2) (A ++ c :: B))) = false := by
      cases hh : ed P (gl T M G k (Nat.xor r1 r2) (A ++ c :: B)) with
      | nil => rfl
      | cons e t => exact absurd (hK e (by rw [hh]; exact List.mem_cons_self)) R.noConf
    rw [hsl] at hi ⊢
    rw [hne] at hi
    simpa using hi
  · rw [beqf hsl] at hi
    simpa using hi

theorem nh_good {XS gs : List ℕ} {n G P : ℕ} {ι : Type} {C : ι → Sty}
    (hG : Good val op l r F T M MM Xt xr yr XS gs n C)
    (hF : CtxF val F M xr yr) (hC : CtxC M G P xr yr)
    {k b sl : ℕ} {A B : List ℕ} {pf : Pf} {rest : List ℕ} (hB : B ≠ [])
    (h : ∀ i, nh T M G P (C i) k b sl pf A B = true) (hn : rest.length = n)
    (H : Inv val op l r F T M MM Xt xr yr (A ++ B) rest k b)
    (hs : (A ++ B).length + k + sl = n + 1)
    (hE : ∀ w ∈ rest, l w ∈ A → r w ∈ A → False) (hp : PfI op l r XS gs pf (A ++ B) rest) : False := by
  cases B with
  | nil => exact hB rfl
  | cons c B =>
    refine nd_good hG hF hC (c := c) (B := B) (nt := true) (T1 := A) (fun i => h i) hn H hs ⟨fun a h => h, (List.nodup_append.1 (List.nodup_append.1 H.2.1).1).1⟩ ?_ hp
    intro w hw ha hb
    have hg := H.2.2.2.1 w hw
    have e := hE w hw
    simp only [List.mem_append, List.mem_cons] at ha hb
    rcases ha with ha | ha | ha
    · rcases hb with hb | hb | hb
      · exact absurd hb (fun h => e ha h)
      · exact Or.inr (Or.inr (Or.inl ⟨hb, ha⟩))
      · exact Or.inl (Or.inr hb)
    · rcases hb with hb | hb | hb
      · exact Or.inr (Or.inl ⟨ha, hb⟩)
      · refine Or.inr (Or.inr (Or.inr ⟨?_, ha, rfl⟩))
        rcases hg with g | g | g
        · exact absurd (ha.trans hb.symm) g.2.2.2
        · exact absurd (ha.trans hb.symm) g.2.2.2
        · exact g.1
      · exact Or.inl (Or.inr hb)
    · exact Or.inl (Or.inl ha)

theorem PfI.step {XS gs : List ℕ} {pf : Pf} {L rest L' : List ℕ} (h : PfI op l r XS gs pf L rest)
    {w a c : ℕ} (hw : w ∈ rest) (ha : a ∈ L) (hc : c ∈ L)
    (hac : (l w = a ∧ r w = c) ∨ (l w = c ∧ r w = a)) (hL : ∀ z ∈ L', z = w ∨ z ∈ L) :
    PfI op l r XS gs ((op w, a, c, w) :: pf) L' (rest.erase w) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ⟨h4 a ha, h4 c hc, h3⟩, ?_⟩
  · intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨rfl, hac⟩
    · exact h1 e he
  · refine List.Perm.trans ?_ h2
    show (w :: wds pf ++ rest.erase w).Perm _
    refine List.Perm.trans ?_ (List.Perm.append_left _ (erase_perm hw).symm)
    exact List.perm_middle.symm
  · intro z hz
    rcases hL z hz with rfl | hz
    · exact Or.inr List.mem_cons_self
    · rcases h4 z hz with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

theorem wf_k0 {h : Bool} {sl : ℕ} {kb ka kc k0 : Bool} (e : wf true true true h sl kb ka kc k0 = true) : k0 = true := by
  unfold wf at e; cases k0 <;> simp_all
theorem wf_ka {tc tu h : Bool} {sl : ℕ} {kb ka kc k0 : Bool} (e : wf true tc tu h sl kb ka kc k0 = true)
    (h0 : 1 ≤ sl) (h1 : sl = 1 → h = true) : ka = true := by
  unfold wf at e
  rw [beqf (show sl ≠ 0 by omega)] at e
  by_cases hs : sl = 1
  · rw [h1 hs, hs] at e; cases ka <;> simp_all
  · rw [beqf hs] at e; cases ka <;> simp_all
theorem wf_kc {ta tu h : Bool} {sl : ℕ} {kb ka kc k0 : Bool} (e : wf ta true tu h sl kb ka kc k0 = true)
    (h0 : 1 ≤ sl) (h1 : sl = 1 → h = true) : kc = true := by
  unfold wf at e
  rw [beqf (show sl ≠ 0 by omega)] at e
  by_cases hs : sl = 1
  · rw [h1 hs, hs] at e; cases ta <;> cases ka <;> cases kc <;> simp_all
  · rw [beqf hs] at e; cases ta <;> cases ka <;> cases kc <;> simp_all
theorem wf_kb {ta tc tu h : Bool} {sl : ℕ} {kb ka kc k0 : Bool} (e : wf ta tc tu h sl kb ka kc k0 = true)
    (h0 : 2 ≤ sl) (h1 : sl = 2 → h = true) : kb = true := by
  unfold wf at e
  rw [beqf (show sl ≠ 0 by omega), beqf (show sl ≠ 1 by omega)] at e
  by_cases hs : sl = 2
  · rw [h1 hs, hs] at e; cases ta <;> cases tc <;> cases ka <;> cases kc <;> cases kb <;> simp_all
  · rw [beqf hs] at e; cases ta <;> cases tc <;> cases ka <;> cases kc <;> cases kb <;> simp_all

theorem cnd {a b : Bool} (h : cond a b false = true) : a = true ∧ b = true := by
  cases a <;> simp_all
theorem cnt {a b : Bool} (h : cond a true b = true) (ha : a = false) : b = true := by
  subst ha; exact h

theorem r1 {a c b w : Prop} (h : a ∨ c ∨ b ∨ w) : (a ∨ c ∨ b) ∨ w := by tauto
theorem r2 {a c b w : Prop} (h : a ∨ c ∨ b ∨ w) (hw : ¬ w) : a ∨ c ∨ b := by tauto
theorem r3 {a c b w u : Prop} (h : ((a ∨ c ∨ b) ∨ w) ∧ u) : a ∨ c ∨ b ∨ w := by tauto
theorem s1 {a c b w : Prop} (h : a ∨ b ∨ w) : (a ∨ c ∨ b) ∨ w := by tauto
theorem s2 {a c b w : Prop} (h : a ∨ b ∨ w) (hw : ¬ w) : a ∨ c ∨ b := by tauto
theorem s3 {a c b w : Prop} (h : (a ∨ c ∨ b) ∨ w) (hc : ¬ c) : a ∨ b ∨ w := by tauto
theorem t1 {a n c b w : Prop} (h : (a ∧ n) ∨ c ∨ b ∨ w) : (a ∨ c ∨ b) ∨ w := by tauto
theorem t2 {a n c b w : Prop} (h : (a ∧ n) ∨ c ∨ b ∨ w) (hw : ¬ w) : a ∨ c ∨ b := by tauto
theorem t3 {a n c b w : Prop} (h : (a ∨ c ∨ b) ∨ w) (hn : n) : (a ∧ n) ∨ c ∨ b ∨ w := by tauto
theorem u1 {a n c b w : Prop} (h : (a ∧ n) ∨ b ∨ w) : (a ∨ c ∨ b) ∨ w := by tauto
theorem u2 {a n c b w : Prop} (h : (a ∧ n) ∨ b ∨ w) (hw : ¬ w) : a ∨ c ∨ b := by tauto
theorem u3 {a n c b w : Prop} (h : (a ∨ c ∨ b) ∨ w) (hn : n) (hc : ¬ c) : (a ∧ n) ∨ b ∨ w := by tauto

theorem mem_f {w : ℕ} {l : List ℕ} (h : w ∉ l) : mem w l = false := by
  rw [← Bool.not_eq_true, mem_iff]; exact h

-- one gate with operands a, c is chosen and moved to the front
set_option maxHeartbeats 8000000 in
theorem pair_step {XS gs : List ℕ} {n G P : ℕ} {ι : Type} {C : ι → Sty}
    (hG : Good val op l r F T M MM Xt xr yr XS gs n C)
    (hF : CtxF val F M xr yr) (hC : CtxC M G P xr yr)
    {k b sl : ℕ} {A : List ℕ} {a : ℕ} {T2 : List ℕ} {c : ℕ} {B : List ℕ} {e1 e2 : ℕ} {K : List (ℕ × ℕ)}
    {pf : Pf} {rest : List ℕ}
    (N : Node val op l r F T M MM Xt xr yr XS gs (n + 1) k b sl A (a :: T2) c B false e1 e2 K pf rest)
    {w : ℕ} (hw : w ∈ rest) (hac : (l w = a ∧ r w = c) ∨ (l w = c ∧ r w = a)) (o2 : op w ≠ 2) {b' : ℕ}
    (hb' : b' = b - (if op w = 1 ∧ (l w = Xt ∨ r w = Xt) then 1 else 0))
    (h : ∀ i, we T M G P (C i) k b' sl A (a :: T2) T2 a c B e2 K pf (Nat.land e1 (sp T M k a))
      (Nat.land e1 (sp T M k c)) (op w) w = true) : False := by
  obtain ⟨hn, H, hs, ⟨hT, hT1⟩, hE, c1, c2, hK, hp⟩ := N
  have aA : a ∈ A := hT a List.mem_cons_self
  have ndAll := (List.nodup_append.1 H.2.1).1
  have ndA : A.Nodup := (List.nodup_append.1 ndAll).1
  have ndcB : (c :: B).Nodup := (List.nodup_append.1 ndAll).2.1
  have djA : ∀ z ∈ A, z ∉ c :: B := fun z hz hz' => (List.nodup_append.1 ndAll).2.2 z hz z hz' rfl
  have dj : ∀ z ∈ A ++ c :: B, z ∉ rest := fun z hz hr => (List.nodup_append.1 H.2.1).2.2 z hz z hr rfl
  have aL : a ∈ A ++ c :: B := List.mem_append_left _ aA
  have cL : c ∈ A ++ c :: B := List.mem_append_right _ List.mem_cons_self
  have cB : c ∉ B := (List.nodup_cons.1 ndcB).1
  have ndB : B.Nodup := (List.nodup_cons.1 ndcB).2
  have ac : a ≠ c := fun h => djA a aA (h ▸ List.mem_cons_self)
  have cA : c ∉ A := fun h => djA c h List.mem_cons_self
  have aB : a ∉ B := fun h => djA a aA (List.mem_cons_of_mem _ h)
  have wL : w ∉ A ++ c :: B := fun h => dj w h hw
  have wA : w ∉ A := fun h => wL (List.mem_append_left _ h)
  have wc : w ≠ c := fun h => wL (h ▸ cL)
  have wa : w ≠ a := fun h => wL (h ▸ aL)
  have wB : w ∉ B := fun h => wL (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have la : l w ∈ A ++ c :: B := by rcases hac with h | h <;> rw [h.1] <;> assumption
  have ra : r w ∈ A ++ c :: B := by rcases hac with h | h <;> rw [h.2] <;> assumption
  have hg := H.2.2.2.1 w hw
  have hgv : (∀ x, val w x = (val a x && val c x)) ∨ (∀ x, val w x = (val a x || val c x)) := by
    rcases hg with g | g | g
    · left; intro x; rw [g.2.2.1]
      rcases hac with h | h <;> rw [h.1, h.2]
      exact Bool.and_comm _ _
    · right; intro x; rw [g.2.2.1]
      rcases hac with h | h <;> rw [h.1, h.2]
      exact Bool.or_comm _ _
    · exact absurd g.1 o2
  let U : ℕ → Prop := fun z => Used l r F z (rest.erase w)
  have hU : ∀ z ∈ A ++ c :: B, z ≠ a → z ≠ c → U z := by
    intro z hz h1 h2
    rcases H.2.2.2.2.1 z (List.mem_append_left _ hz) with h | ⟨v, hv, hu⟩
    · exact Or.inl h
    · refine Or.inr ⟨v, ?_, hu⟩
      rcases List.mem_cons.1 ((erase_perm hw).mem_iff.1 hv) with rfl | h
      · exfalso
        rcases hac with g | g <;> rcases hu with q | q <;> rw [← q] at h1 h2 <;> simp [g] at h1 h2
      · exact h
  have hUw : U w := by
    obtain ⟨L0, n0, e0⟩ := H.next hw
    exact ((e0 w).1 (H.step hw la ra n0 e0).2.1).2
  have lenr : (rest.erase w).length = n := by rw [List.length_erase_of_mem hw]; omega
  have mB : ∀ z, z ∈ cat [w] B ↔ z ∈ B ∨ z = w := by intro z; rw [cat_eq]; simp
  have lB : (cat [w] B).length = B.length + 1 := by rw [cat_eq]; simp
  have nB : (cat [w] B).Nodup := by
    rw [cat_eq, List.nodup_append]
    exact ⟨ndB, by simp, by rintro z hz z' hz' rfl; simp at hz'; exact wB (hz' ▸ hz)⟩
  have mD : ∀ z, z ∈ del a A ↔ z ∈ A ∧ z ≠ a := by
    intro z; rw [del_eq, ndA.mem_erase_iff]; tauto
  have nD : (del a A).Nodup := by rw [del_eq]; exact ndA.erase _
  have lD : (del a A).length + 1 = A.length := by
    rw [del_eq, List.length_erase_of_mem aA]
    have := List.length_pos_of_mem aA; omega
  have mk : ∀ (L' : List ℕ), L'.Nodup → (∀ z, z ∈ L' ↔ (z ∈ A ++ c :: B ∨ z = w) ∧ U z) →
      Inv val op l r F T M MM Xt xr yr L' (rest.erase w) k b' ∧ L'.length + k ≤ n + 1 ∧
      PfI op l r XS gs ((op w, a, c, w) :: pf) L' (rest.erase w) := by
    intro L' n' e'
    have q := (H.step hw la ra n' e').1
    rw [if_neg o2, ← hb'] at q
    refine ⟨q, ?_, hp.step hw aL cL hac (fun z hz => ((e' z).1 hz).1.symm)⟩
    have := Inv.size n lenr q
    omega
  have cov : ∀ (L' : List ℕ), (∀ z, z ∈ L' ↔ (z ∈ A ++ c :: B ∨ z = w) ∧ U z) → L'.Nodup →
      ∀ p, M.testBit p = true → (∀ z ∈ A ++ c :: B, U z → (sp T M k z).testBit p = false) →
      (sp T M k w).testBit p = true := by
    intro L' e' n' p hm hz
    have q := (mk L' n' e').1
    obtain ⟨z, hz1, hz2⟩ := q.cover (hF p hm).1 (hF p hm).2
    have hb := (sp_sem (q.2.2.1 z (List.mem_append_left _ hz1)) k p).2 ⟨hm, hz2⟩
    obtain ⟨h1 | rfl, h2⟩ := (e' z).1 hz1
    · rw [hz z h1 h2] at hb; exact absurd hb (by simp)
    · exact hb
  have uniq : ∀ p u z, u ∈ A ++ c :: B → z ∈ A ++ c :: B → (Nat.land e1 (sp T M k u)).testBit p = true →
      (sp T M k z).testBit p = true → z = u := by
    intro p u z hu hz h1 h2
    change (e1 &&& sp T M k u).testBit p = true at h1
    rw [Nat.testBit_and, Bool.and_eq_true] at h1
    exact (ess_of_bit H hF c1 hu h1.1 h1.2).2.2.2 z hz
      ((sp_sem (H.2.2.1 z (List.mem_append_left _ hz)) k p).1 h2).2
  have mbit : ∀ p u, (Nat.land e1 (sp T M k u)).testBit p = true → M.testBit p = true := by
    intro p u h1
    change (e1 &&& sp T M k u).testBit p = true at h1
    rw [Nat.testBit_and, Bool.and_eq_true] at h1
    exact sp_sub _ _ _ _ _ h1.2
  -- the three containment tests
  have tS : ∀ u, u ∈ A ++ c :: B → ¬ U u → sub (Nat.land e1 (sp T M k u)) (sp T M k w) = true := by
    intro u hu hnu
    obtain ⟨L0, n0, e0⟩ := H.next hw
    refine sub_of _ _ (fun p hp1 => cov L0 e0 n0 p (mbit p u hp1) ?_)
    intro z hz hUz
    by_contra hb
    rw [Bool.not_eq_false] at hb
    exact hnu (uniq p u z hu hz hp1 hb ▸ hUz)
  have tU : ¬ U a → ¬ U c → sub (Nat.land e2 (Nat.land (sp T M k a) (sp T M k c))) (sp T M k w) = true := by
    intro ha hc
    obtain ⟨L0, n0, e0⟩ := H.next hw
    refine sub_of _ _ (fun p hp1 => ?_)
    change (e2 &&& (sp T M k a &&& sp T M k c)).testBit p = true at hp1
    rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at hp1
    refine cov L0 e0 n0 p (sp_sub _ _ _ _ _ hp1.2.1) ?_
    intro z hz hUz
    by_contra hb
    rw [Bool.not_eq_false] at hb
    have q1 : z ≠ a := fun h => ha (h ▸ hUz)
    have q2 : z ≠ c := fun h => hc (h ▸ hUz)
    have := three_le_countP (l := A ++ c :: B) (p := fun w => (sp T M k w).testBit p) q1 q2 ac hz aL cL hb hp1.2.1 hp1.2.2
    have e := hp1.1
    rw [c2, decide_eq_true_eq] at e
    omega
  -- conflicts must be hit when the next state is tight
  have hH : ∀ (L' : List ℕ), L'.Nodup → (∀ z, z ∈ L' ↔ (z ∈ A ++ c :: B ∨ z = w) ∧ U z) → L'.length + k = n + 1 →
      hit a c K = true := by
    intro L' n' e' ht
    apply hit_of
    intro e he
    by_contra hcon
    push Not at hcon
    obtain ⟨p1, p2, p3, p4⟩ := hcon
    have q := hK e he
    have R := Inv.tight n lenr (mk L' n' e').1 (by omega)
    refine RO.noConf R (q.keep (L' := L') (fun z hz => ((e' z).1 hz).1.symm) ?_ ?_ aL cL p1 p3 p2 p4 hgv)
    · exact (e' _).2 ⟨Or.inl q.2.1, hU _ q.2.1 p1 p3⟩
    · exact (e' _).2 ⟨Or.inl q.2.2.1, hU _ q.2.2.1 p2 p4⟩
  have exc : ∀ v ∈ rest.erase w, l v ∈ A ++ c :: B → r v ∈ A ++ c :: B →
      (l v ∈ B ∨ r v ∈ B) ∨ (l v = c ∧ r v ∈ a :: T2) ∨ (r v = c ∧ l v ∈ a :: T2) := by
    intro v hv h1 h2
    rcases hE v (List.mem_of_mem_erase hv) h1 h2 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd h.2.2 (by simp)
  have memL : ∀ z, z ∈ A ++ c :: B ↔ z ∈ A ∨ z = c ∨ z ∈ B := by intro z; simp
  simp only [List.length_append, List.length_cons] at hs
  have wdE : ∀ i, (2 ≤ sl ∨ ¬ U a ∨ ¬ U c) → wf (sub (Nat.land e1 (sp T M k a)) (sp T M k w)) (sub (Nat.land e1 (sp T M k c)) (sp T M k w))
      (sub (Nat.land e2 (Nat.land (sp T M k a) (sp T M k c))) (sp T M k w)) (hit a c K) sl
        (nd T M G P (C i) k b' (Nat.sub sl 2) ((op w, a, c, w) :: pf) A (a :: T2) c (cat [w] B) false)
        (nd T M G P (C i) k b' (Nat.sub sl 1) ((op w, a, c, w) :: pf) (del a A) T2 c (cat [w] B) false)
        (nh T M G P (C i) k b' (Nat.sub sl 1) ((op w, a, c, w) :: pf) A (cat [w] B))
        (nh T M G P (C i) k b' sl ((op w, a, c, w) :: pf) (del a A) (cat [w] B)) = true := by
    intro i hor
    have hi := h i
    unfold we we1 wd at hi
    rw [mem_f wA, mem_f wB, beqf wc] at hi
    have g : cond (Nat.ble 2 sl) true (cond (sub (Nat.land e1 (sp T M k a)) (sp T M k w)) true
        (sub (Nat.land e1 (sp T M k c)) (sp T M k w))) = true := by
      rcases hor with q | q | q
      · rw [show Nat.ble 2 sl = true from Nat.ble_eq.mpr q]; rfl
      · rw [tS a aL q]; cases Nat.ble 2 sl <;> rfl
      · rw [tS c cL q]; cases Nat.ble 2 sl <;> cases sub (Nat.land e1 (sp T M k a)) (sp T M k w) <;> rfl
    rw [g] at hi
    simpa only [Bool.cond_true, Bool.cond_false] using hi
  by_cases ua : U a <;> by_cases uc : U c
  · -- both kept
    have n' : (A ++ c :: cat [w] B).Nodup := by
      rw [List.nodup_append, List.nodup_cons]
      refine ⟨ndA, ⟨?_, nB⟩, ?_⟩
      · rw [mB]; rintro (h | h)
        · exact cB h
        · exact wc h.symm
      · rintro z hz z' hz' rfl
        rcases List.mem_cons.1 hz' with rfl | h
        · exact cA hz
        · rcases (mB z).1 h with h | rfl
          · exact djA z hz (List.mem_cons_of_mem _ h)
          · exact wA hz
    have e' : ∀ z, z ∈ A ++ c :: cat [w] B ↔ (z ∈ A ++ c :: B ∨ z = w) ∧ U z := by
      intro z
      rw [memL, List.mem_append, List.mem_cons, mB]
      constructor
      · intro hz
        refine ⟨r1 hz, ?_⟩
        by_cases z1 : z = a
        · exact z1 ▸ ua
        · by_cases z2 : z = c
          · exact z2 ▸ uc
          · by_cases z3 : z = w
            · exact z3 ▸ hUw
            · exact hU z ((memL z).2 (r2 hz z3)) z1 z2
      · exact r3
    obtain ⟨q1, q2, q3⟩ := mk _ n' e'
    have hh := hH _ n' e'
    simp only [List.length_append, List.length_cons, lB] at q2 hh
    have sl2 : 2 ≤ sl := by omega
    refine nd_good hG hF hC (fun i => wf_kb (wdE i (Or.inl sl2)) sl2 (fun h => hh (by omega))) lenr q1 ?_ ⟨hT, hT1⟩ ?_ q3
    · simp only [List.length_append, List.length_cons, lB]
      show _ + (sl - 2) = _
      omega
    · intro v hv h1 h2
      rw [List.mem_append, List.mem_cons, mB] at h1 h2
      by_cases lw : l v = w
      · exact Or.inl (Or.inl ((mB _).2 (Or.inr lw)))
      · by_cases rw' : r v = w
        · exact Or.inl (Or.inr ((mB _).2 (Or.inr rw')))
        · rcases exc v hv ((memL _).2 (r2 h1 lw)) ((memL _).2 (r2 h2 rw')) with (h | h) | h | h
          · exact Or.inl (Or.inl ((mB _).2 (Or.inl h)))
          · exact Or.inl (Or.inr ((mB _).2 (Or.inl h)))
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
  · -- c dropped
    have n' : (A ++ cat [w] B).Nodup := by
      rw [List.nodup_append]
      refine ⟨ndA, nB, ?_⟩
      rintro z hz z' hz' rfl
      rcases (mB z).1 hz' with h | rfl
      · exact djA z hz (List.mem_cons_of_mem _ h)
      · exact wA hz
    have e' : ∀ z, z ∈ A ++ cat [w] B ↔ (z ∈ A ++ c :: B ∨ z = w) ∧ U z := by
      intro z
      rw [memL, List.mem_append, mB]
      constructor
      · intro hz
        refine ⟨s1 hz, ?_⟩
        by_cases z1 : z = a
        · exact z1 ▸ ua
        · by_cases z3 : z = w
          · exact z3 ▸ hUw
          · have z2 : z ≠ c := by
              rintro rfl
              rcases hz with h | h | h
              · exact cA h
              · exact cB h
              · exact z3 h
            exact hU z ((memL z).2 (s2 hz z3)) z1 z2
      · rintro ⟨hz, hu⟩
        have z2 : z ≠ c := fun h => uc (h ▸ hu)
        exact s3 hz z2
    obtain ⟨q1, q2, q3⟩ := mk _ n' e'
    have hh := hH _ n' e'
    simp only [List.length_append, lB] at q2 hh
    have sl1 : 1 ≤ sl := by omega
    refine nh_good hG hF hC (by rw [cat_eq]; simp) (fun i => by
      have := wdE i (Or.inr (Or.inr uc))
      rw [tS c cL uc] at this
      exact wf_kc this sl1 (fun h => hh (by omega))) lenr q1 ?_ ?_ q3
    · simp only [List.length_append, lB]
      show _ + (sl - 1) = _
      omega
    · intro v hv h1 h2
      rcases exc v hv ((memL _).2 (Or.inl h1)) ((memL _).2 (Or.inl h2)) with (h | h) | h | h
      · exact djA _ h1 (List.mem_cons_of_mem _ h)
      · exact djA _ h2 (List.mem_cons_of_mem _ h)
      · exact cA (h.1 ▸ h1)
      · exact cA (h.1 ▸ h2)
  · -- a dropped
    have n' : (del a A ++ c :: cat [w] B).Nodup := by
      rw [List.nodup_append, List.nodup_cons]
      refine ⟨nD, ⟨?_, nB⟩, ?_⟩
      · rw [mB]; rintro (h | h)
        · exact cB h
        · exact wc h.symm
      · rintro z hz z' hz' rfl
        have hz := ((mD z).1 hz).1
        rcases List.mem_cons.1 hz' with rfl | h
        · exact cA hz
        · rcases (mB z).1 h with h | rfl
          · exact djA z hz (List.mem_cons_of_mem _ h)
          · exact wA hz
    have e' : ∀ z, z ∈ del a A ++ c :: cat [w] B ↔ (z ∈ A ++ c :: B ∨ z = w) ∧ U z := by
      intro z
      rw [memL, List.mem_append, List.mem_cons, mB, mD]
      constructor
      · intro hz
        refine ⟨t1 hz, ?_⟩
        by_cases z2 : z = c
        · exact z2 ▸ uc
        · by_cases z3 : z = w
          · exact z3 ▸ hUw
          · have z1 : z ≠ a := by
              rintro rfl
              rcases hz with h | h | h | h
              · exact h.2 rfl
              · exact ac h
              · exact aB h
              · exact wa h.symm
            exact hU z ((memL z).2 (t2 hz z3)) z1 z2
      · rintro ⟨hz, hu⟩
        have z1 : z ≠ a := fun h => ua (h ▸ hu)
        exact t3 hz z1
    obtain ⟨q1, q2, q3⟩ := mk _ n' e'
    have hh := hH _ n' e'
    simp only [List.length_append, List.length_cons, lB] at q2 hh
    have sl1 : 1 ≤ sl := by omega
    refine nd_good hG hF hC (fun i => by
      have := wdE i (Or.inr (Or.inl ua))
      rw [tS a aL ua] at this
      exact wf_ka this sl1 (fun h => hh (by omega))) lenr q1 ?_ ?_ ?_ q3
    · simp only [List.length_append, List.length_cons, lB]
      show _ + (sl - 1) = _
      omega
    · refine ⟨fun z hz => ?_, (List.nodup_cons.1 hT1).2⟩
      refine (mD z).2 ⟨hT z (List.mem_cons_of_mem _ hz), ?_⟩
      rintro rfl
      exact (List.nodup_cons.1 hT1).1 hz
    · intro v hv h1 h2
      rw [List.mem_append, List.mem_cons, mB, mD] at h1 h2
      by_cases lw : l v = w
      · exact Or.inl (Or.inl ((mB _).2 (Or.inr lw)))
      · by_cases rw' : r v = w
        · exact Or.inl (Or.inr ((mB _).2 (Or.inr rw')))
        · rcases exc v hv ((memL _).2 (t2 h1 lw)) ((memL _).2 (t2 h2 rw')) with (h | h) | h | h
          · exact Or.inl (Or.inl ((mB _).2 (Or.inl h)))
          · exact Or.inl (Or.inr ((mB _).2 (Or.inl h)))
          · refine Or.inr (Or.inl ⟨h.1, ?_⟩)
            rcases List.mem_cons.1 h.2 with g | g
            · exfalso
              rw [g] at h2
              rcases h2 with q | q | q | q
              · exact q.2 rfl
              · exact ac q
              · exact aB q
              · exact wa q.symm
            · exact g
          · refine Or.inr (Or.inr (Or.inl ⟨h.1, ?_⟩))
            rcases List.mem_cons.1 h.2 with g | g
            · exfalso
              rw [g] at h1
              rcases h1 with q | q | q | q
              · exact q.2 rfl
              · exact ac q
              · exact aB q
              · exact wa q.symm
            · exact g
  · -- both dropped
    have n' : (del a A ++ cat [w] B).Nodup := by
      rw [List.nodup_append]
      refine ⟨nD, nB, ?_⟩
      rintro z hz z' hz' rfl
      have hz := ((mD z).1 hz).1
      rcases (mB z).1 hz' with h | rfl
      · exact djA z hz (List.mem_cons_of_mem _ h)
      · exact wA hz
    have e' : ∀ z, z ∈ del a A ++ cat [w] B ↔ (z ∈ A ++ c :: B ∨ z = w) ∧ U z := by
      intro z
      rw [memL, List.mem_append, mB, mD]
      constructor
      · intro hz
        refine ⟨u1 hz, ?_⟩
        by_cases z3 : z = w
        · exact z3 ▸ hUw
        · have z1 : z ≠ a := by
            rintro rfl
            rcases hz with h | h | h
            · exact h.2 rfl
            · exact aB h
            · exact wa h.symm
          have z2 : z ≠ c := by
            rintro rfl
            rcases hz with h | h | h
            · exact cA h.1
            · exact cB h
            · exact z3 h
          exact hU z ((memL z).2 (u2 hz z3)) z1 z2
      · rintro ⟨hz, hu⟩
        have z1 : z ≠ a := fun h => ua (h ▸ hu)
        have z2 : z ≠ c := fun h => uc (h ▸ hu)
        exact u3 hz z1 z2
    obtain ⟨q1, q2, q3⟩ := mk _ n' e'
    simp only [List.length_append, lB] at q2
    refine nh_good hG hF hC (by rw [cat_eq]; simp) (fun i => by
      have := wdE i (Or.inr (Or.inr uc))
      rw [tS c cL uc, tS a aL ua, tU ua uc] at this
      exact wf_k0 this) lenr q1 ?_ ?_ q3
    · simp only [List.length_append, lB]
      omega
    · intro v hv h1 h2
      have h1 := ((mD _).1 h1).1
      have h2 := ((mD _).1 h2).1
      rcases exc v hv ((memL _).2 (Or.inl h1)) ((memL _).2 (Or.inl h2)) with (h | h) | h | h
      · exact djA _ h1 (List.mem_cons_of_mem _ h)
      · exact djA _ h2 (List.mem_cons_of_mem _ h)
      · exact cA (h.1 ▸ h1)
      · exact cA (h.1 ▸ h2)

set_option maxHeartbeats 2000000 in
theorem not_step {XS gs : List ℕ} {n G P : ℕ} {ι : Type} {C : ι → Sty}
    (hG : Good val op l r F T M MM Xt xr yr XS gs n C)
    (hF : CtxF val F M xr yr) (hC : CtxC M G P xr yr)
    {k b sl : ℕ} {A T1 : List ℕ} {c : ℕ} {B : List ℕ} {nt : Bool} {e1 e2 : ℕ} {K : List (ℕ × ℕ)}
    {pf : Pf} {rest : List ℕ}
    (N : Node val op l r F T M MM Xt xr yr XS gs (n + 1) k b sl A T1 c B nt e1 e2 K pf rest)
    {w : ℕ} (hw : w ∈ rest) (hlc : l w = c) (o2 : op w = 2)
    (h : ∀ i, nt1 T M G P (C i) k b sl A T1 c B pf w = true) : False := by
  obtain ⟨hn, H, hs, hT, hE, c1, c2, hK, hp⟩ := N
  have ndAll := (List.nodup_append.1 H.2.1).1
  have ndA : A.Nodup := (List.nodup_append.1 ndAll).1
  have ndcB : (c :: B).Nodup := (List.nodup_append.1 ndAll).2.1
  have djA : ∀ z ∈ A, z ∉ c :: B := fun z hz hz' => (List.nodup_append.1 ndAll).2.2 z hz z hz' rfl
  have dj : ∀ z ∈ A ++ c :: B, z ∉ rest := fun z hz hr => (List.nodup_append.1 H.2.1).2.2 z hz z hr rfl
  have cL : c ∈ A ++ c :: B := List.mem_append_right _ List.mem_cons_self
  have cB : c ∉ B := (List.nodup_cons.1 ndcB).1
  have ndB : B.Nodup := (List.nodup_cons.1 ndcB).2
  have cA : c ∉ A := fun h => djA c h List.mem_cons_self
  have wL : w ∉ A ++ c :: B := fun h => dj w h hw
  have wA : w ∉ A := fun h => wL (List.mem_append_left _ h)
  have wc : w ≠ c := fun h => wL (h ▸ cL)
  have wB : w ∉ B := fun h => wL (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have gn : ∀ v ∈ rest, op v = 2 → v = Nat.xor (l v) MM ∧ r v = l v := by
    intro v hv o
    rcases H.2.2.2.1 v hv with g | g | g
    · exact absurd g.1 (by omega)
    · exact absurd g.1 (by omega)
    · exact ⟨g.2.1, g.2.2.2⟩
  have hrc : r w = c := (gn w hw o2).2.trans hlc
  have la : l w ∈ A ++ c :: B := hlc ▸ cL
  have ra : r w ∈ A ++ c :: B := hrc ▸ cL
  let U : ℕ → Prop := fun z => Used l r F z (rest.erase w)
  have hU : ∀ z ∈ A ++ c :: B, z ≠ c → U z := by
    intro z hz h2
    rcases H.2.2.2.2.1 z (List.mem_append_left _ hz) with h | ⟨v, hv, hu⟩
    · exact Or.inl h
    · refine Or.inr ⟨v, ?_, hu⟩
      rcases List.mem_cons.1 ((erase_perm hw).mem_iff.1 hv) with rfl | h
      · exfalso
        rcases hu with q | q
        · exact h2 (q.symm.trans hlc)
        · exact h2 (q.symm.trans hrc)
      · exact h
  have hUw : U w := by
    obtain ⟨L0, n0, e0⟩ := H.next hw
    exact ((e0 w).1 (H.step hw la ra n0 e0).2.1).2
  have lenr : (rest.erase w).length = n := by rw [List.length_erase_of_mem hw]; omega
  have mB : ∀ z, z ∈ cat [w] B ↔ z ∈ B ∨ z = w := by intro z; rw [cat_eq]; simp
  have lB : (cat [w] B).length = B.length + 1 := by rw [cat_eq]; simp
  have nB : (cat [w] B).Nodup := by
    rw [cat_eq, List.nodup_append]
    exact ⟨ndB, by simp, by rintro z hz z' hz' rfl; simp at hz'; exact wB (hz' ▸ hz)⟩
  have mk : ∀ (L' : List ℕ), L'.Nodup → (∀ z, z ∈ L' ↔ (z ∈ A ++ c :: B ∨ z = w) ∧ U z) →
      Inv val op l r F T M MM Xt xr yr L' (rest.erase w) (k - 1) b ∧ L'.length + (k - 1) ≤ n + 1 ∧
      PfI op l r XS gs ((2, c, c, w) :: pf) L' (rest.erase w) ∧ 1 ≤ k := by
    intro L' n' e'
    have q := (H.step hw la ra n' e')
    rw [if_pos o2, if_neg (by omega), Nat.sub_zero] at q
    refine ⟨q.1, ?_, o2 ▸ hp.step hw cL cL (Or.inl ⟨hlc, hrc⟩) (fun z hz => ((e' z).1 hz).1.symm), q.2.2.1⟩
    have := Inv.size n lenr q.1
    omega
  have memL : ∀ z, z ∈ A ++ c :: B ↔ z ∈ A ∨ z = c ∨ z ∈ B := by intro z; simp
  simp only [List.length_append, List.length_cons] at hs
  have hE' : ∀ i, nh T M G P (C i) (k - 1) b sl ((2, c, c, w) :: pf) A (cat [w] B) = true ∧
      cond (Nat.beq sl 0) true (nd T M G P (C i) (k - 1) b (sl - 1) ((2, c, c, w) :: pf) A T1 c (cat [w] B) false) = true := by
    intro i
    have hi := h i
    unfold nt1 at hi
    rw [mem_f wA, mem_f wB, beqf wc] at hi
    exact cnd hi
  by_cases uc : U c
  · have n' : (A ++ c :: cat [w] B).Nodup := by
      rw [List.nodup_append, List.nodup_cons]
      refine ⟨ndA, ⟨?_, nB⟩, ?_⟩
      · rw [mB]; rintro (h | h)
        · exact cB h
        · exact wc h.symm
      · rintro z hz z' hz' rfl
        rcases List.mem_cons.1 hz' with rfl | h
        · exact cA hz
        · rcases (mB z).1 h with h | rfl
          · exact djA z hz (List.mem_cons_of_mem _ h)
          · exact wA hz
    have e' : ∀ z, z ∈ A ++ c :: cat [w] B ↔ (z ∈ A ++ c :: B ∨ z = w) ∧ U z := by
      intro z
      rw [memL, List.mem_append, List.mem_cons, mB]
      constructor
      · intro hz
        refine ⟨r1 hz, ?_⟩
        by_cases z2 : z = c
        · exact z2 ▸ uc
        · by_cases z3 : z = w
          · exact z3 ▸ hUw
          · exact hU z ((memL z).2 (r2 hz z3)) z2
      · exact r3
    obtain ⟨q1, q2, q3, q4⟩ := mk _ n' e'
    simp only [List.length_append, List.length_cons, lB] at q2
    have sl1 : sl ≠ 0 := by omega
    refine nd_good hG hF hC (fun i => by
      have := (hE' i).2
      rw [beqf sl1] at this
      exact this) lenr q1 ?_ hT ?_ q3
    · simp only [List.length_append, List.length_cons, lB]
      omega
    · intro v hv h1 h2
      rw [List.mem_append, List.mem_cons, mB] at h1 h2
      by_cases lw : l v = w
      · exact Or.inl (Or.inl ((mB _).2 (Or.inr lw)))
      · by_cases rw' : r v = w
        · exact Or.inl (Or.inr ((mB _).2 (Or.inr rw')))
        · have hv' := List.mem_of_mem_erase hv
          rcases hE v hv' ((memL _).2 (r2 h1 lw)) ((memL _).2 (r2 h2 rw')) with (h | h) | h | h | h
          · exact Or.inl (Or.inl ((mB _).2 (Or.inl h)))
          · exact Or.inl (Or.inr ((mB _).2 (Or.inl h)))
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exfalso
            have e1 := (gn v hv' h.1).1
            have e2 := (gn w hw o2).1
            rw [h.2.1] at e1
            rw [hlc] at e2
            have : v = w := e1.trans e2.symm
            rw [this] at hv
            have nr : rest.Nodup := (List.nodup_append.1 H.2.1).2.1
            exact (List.nodup_cons.1 ((erase_perm hw).nodup_iff.1 nr)).1 hv
  · have n' : (A ++ cat [w] B).Nodup := by
      rw [List.nodup_append]
      refine ⟨ndA, nB, ?_⟩
      rintro z hz z' hz' rfl
      rcases (mB z).1 hz' with h | rfl
      · exact djA z hz (List.mem_cons_of_mem _ h)
      · exact wA hz
    have e' : ∀ z, z ∈ A ++ cat [w] B ↔ (z ∈ A ++ c :: B ∨ z = w) ∧ U z := by
      intro z
      rw [memL, List.mem_append, mB]
      constructor
      · intro hz
        refine ⟨s1 hz, ?_⟩
        by_cases z3 : z = w
        · exact z3 ▸ hUw
        · have z2 : z ≠ c := by
            rintro rfl
            rcases hz with h | h | h
            · exact cA h
            · exact cB h
            · exact z3 h
          exact hU z ((memL z).2 (s2 hz z3)) z2
      · rintro ⟨hz, hu⟩
        have z2 : z ≠ c := fun h => uc (h ▸ hu)
        exact s3 hz z2
    obtain ⟨q1, q2, q3, q4⟩ := mk _ n' e'
    simp only [List.length_append, lB] at q2
    refine nh_good hG hF hC (by rw [cat_eq]; simp) (fun i => (hE' i).1) lenr q1 ?_ ?_ q3
    · simp only [List.length_append, lB]
      omega
    · intro v hv h1 h2
      rcases hE v (List.mem_of_mem_erase hv) ((memL _).2 (Or.inl h1)) ((memL _).2 (Or.inl h2)) with (h | h) | h | h | h
      · exact djA _ h1 (List.mem_cons_of_mem _ h)
      · exact djA _ h2 (List.mem_cons_of_mem _ h)
      · exact cA (h.1 ▸ h1)
      · exact cA (h.1 ▸ h2)
      · exact cA (h.2.1 ▸ h1)

theorem Lv_good {XS gs : List ℕ} {n G P : ℕ} {ι : Type} [Nonempty ι] {C : ι → Sty}
    (hG : Good val op l r F T M MM Xt xr yr XS gs n C)
    (hF : CtxF val F M xr yr) (hC : CtxC M G P xr yr) : ∀ fu : ℕ,
    Good val op l r F T M MM Xt xr yr XS gs (n + 1) (fun i => Lv T M G P MM Xt (C i) fu) := by
  intro fu
  induction fu with
  | zero =>
    intro k b sl A T1 c B nt e1 e2 K pf rest h _
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact absurd (h i) (by simp [Lv])
  | succ fu ih =>
    intro k b sl A T1 c B nt e1 e2 K pf rest h N
    have N0 := N
    obtain ⟨hn, H, hs, hT, hE, c1, c2, hK, hp⟩ := N
    cases nt with
    | true =>
      have h' : ∀ i, cond (cond (Nat.beq k 0) true (nt1 T M G P (C i) k b sl A T1 c B pf (Nat.xor c MM)))
          (Lv T M G P MM Xt (C i) fu k b sl A T1 c B false e1 e2 K pf) false = true := h
      by_cases hex : ∃ w ∈ rest, op w = 2 ∧ l w = c
      · obtain ⟨w, hw, o2, hlc⟩ := hex
        have hk : k ≠ 0 := by
          have : 0 < cN op rest := by
            unfold cN; rw [List.countP_pos_iff]; exact ⟨w, hw, by simp [o2]⟩
          have := H.2.2.2.2.2.2.1
          omega
        have ew : w = Nat.xor c MM := by
          rcases H.2.2.2.1 w hw with g | g | g
          · exact absurd g.1 (by omega)
          · exact absurd g.1 (by omega)
          · rw [← hlc]; exact g.2.1
        refine not_step hG hF hC N0 hw hlc o2 (fun i => ?_)
        have := (cnd (h' i)).1
        rw [beqf hk] at this
        rw [ew]; exact this
      · refine ih k b sl A T1 c B false e1 e2 K pf rest (fun i => (cnd (h' i)).2) ⟨hn, H, hs, hT, ?_, c1, c2, hK, hp⟩
        intro w hw h1 h2
        rcases hE w hw h1 h2 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact absurd ⟨w, hw, h.1, h.2.1⟩ hex
    | false =>
      cases T1 with
      | nil =>
        cases B with
        | nil =>
          obtain ⟨w, t, rfl⟩ : ∃ w t, rest = w :: t := by
            cases rest with
            | nil => simp at hn
            | cons w t => exact ⟨w, t, rfl⟩
          rcases hE w List.mem_cons_self H.1.1 H.1.2.1 with (h | h) | h | h | h
          · simp at h
          · simp at h
          · simp at h
          · simp at h
          · exact absurd h.2.2 (by simp)
        | cons c' B' =>
          have h' : ∀ i, Lv T M G P MM Xt (C i) fu k b sl (cat [c] A) (cat [c] A) c' B' true e1 e2 K pf = true := h
          rw [cat_eq] at h'
          have eL : (A ++ [c]) ++ c' :: B' = A ++ c :: c' :: B' := by simp
          refine ih k b sl (A ++ [c]) (A ++ [c]) c' B' true e1 e2 K pf rest h' ⟨hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [eL]; exact H
          · rw [eL]; exact hs
          · refine ⟨fun a h => h, ?_⟩
            have := (List.nodup_append.1 H.2.1).1
            rw [← eL] at this
            exact (List.nodup_append.1 this).1
          · intro w hw ha hb
            rw [eL] at ha hb
            rcases hE w hw ha hb with h | h | h | h
            · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha hb ⊢
              have hg := H.2.2.2.1 w hw
              by_cases l1 : l w = c'
              · by_cases l2 : r w = c'
                · refine Or.inr (Or.inr (Or.inr ⟨?_, l1, trivial⟩))
                  rcases hg with g | g | g
                  · exact absurd (l1.trans l2.symm) g.2.2.2
                  · exact absurd (l1.trans l2.symm) g.2.2.2
                  · exact g.1
                · rcases hb with hb | hb | hb | hb
                  · exact Or.inr (Or.inl ⟨l1, Or.inl hb⟩)
                  · exact Or.inr (Or.inl ⟨l1, Or.inr hb⟩)
                  · exact absurd hb l2
                  · exact Or.inl (Or.inr hb)
              · by_cases l2 : r w = c'
                · rcases ha with ha | ha | ha | ha
                  · exact Or.inr (Or.inr (Or.inl ⟨l2, Or.inl ha⟩))
                  · exact Or.inr (Or.inr (Or.inl ⟨l2, Or.inr ha⟩))
                  · exact absurd ha l1
                  · exact Or.inl (Or.inl ha)
                · left
                  simp only [List.mem_cons, l1, l2, false_or] at h
                  exact h
            · simp at h
            · simp at h
            · exact absurd h.2.2 (by simp)
          · rw [eL]; exact c1
          · rw [eL]; exact c2
          · rw [eL]; exact hK
          · rw [eL]; exact hp
      | cons a T2 =>
        have h' : ∀ i, cond (pr T M G P Xt (C i) k b sl A (a :: T2) T2 a c B e2 K pf (Nat.land e1 (sp T M k a)) (Nat.land e1 (sp T M k c)))
          (Lv T M G P MM Xt (C i) fu k b sl A T2 c B false e1 e2 K pf) false = true := h
        by_cases hex : ∃ w ∈ rest, (l w = a ∧ r w = c) ∨ (l w = c ∧ r w = a)
        · obtain ⟨w, hw, hac⟩ := hex
          have aA : a ∈ A := hT.1 a List.mem_cons_self
          have ndAll := (List.nodup_append.1 H.2.1).1
          have ac : a ≠ c := by
            rintro rfl
            exact (List.nodup_append.1 ndAll).2.2 a aA a List.mem_cons_self rfl
          have hg := H.2.2.2.1 w hw
          have aL : a ∈ A ++ c :: B := List.mem_append_left _ aA
          have cL : c ∈ A ++ c :: B := List.mem_append_right _ List.mem_cons_self
          have la : l w ∈ A ++ c :: B := by rcases hac with h | h <;> rw [h.1] <;> assumption
          have ra : r w ∈ A ++ c :: B := by rcases hac with h | h <;> rw [h.2] <;> assumption
          rcases hg with g | g | g
          · have ew : w = Nat.land a c := by
              rcases hac with q | q
              · rw [← q.1, ← q.2]; exact g.2.1
              · rw [← q.1, ← q.2]; exact g.2.1.trans (Nat.land_comm _ _)
            refine pair_step hG hF hC N0 hw hac (by omega) (b' := b) (by rw [if_neg (by omega)]; rfl) (fun i => ?_)
            have := (cnd (cnd (h' i)).1).1
            rw [g.1, ew]; exact this
          · have ew : w = Nat.lor a c := by
              rcases hac with q | q
              · rw [← q.1, ← q.2]; exact g.2.1
              · rw [← q.1, ← q.2]; exact g.2.1.trans (Nat.lor_comm _ _)
            obtain ⟨L0, n0, e0⟩ := H.next hw
            have hb := (H.step hw la ra n0 e0).2.2.2
            have hor : (l w = Xt ∨ r w = Xt) ↔ (a = Xt ∨ c = Xt) := by
              rcases hac with q | q <;> rw [q.1, q.2]
              exact or_comm
            refine pair_step hG hF hC N0 hw hac (by omega) rfl (fun i => ?_)
            have := (cnd (cnd (h' i)).1).2
            rw [g.1, ew]
            unfold orB at this
            rw [← ew]
            by_cases hx : a = Xt ∨ c = Xt
            · have e : cond (Nat.beq a Xt) true (Nat.beq c Xt) = true := by
                rcases hx with q | q
                · rw [q]; simp
                · rw [q]; cases Nat.beq a Xt <;> simp
              rw [if_pos ⟨g.1, hor.2 hx⟩] at hb
              rw [e, beqf (show b ≠ 0 by omega), ← ew] at this
              rw [if_pos ⟨rfl, hor.2 hx⟩]
              exact this
            · have e : cond (Nat.beq a Xt) true (Nat.beq c Xt) = false := by
                push Not at hx
                rw [beqf hx.1, beqf hx.2]; rfl
              rw [e, ← ew] at this
              rw [if_neg (fun q => hx (hor.1 q.2))]
              exact this
          · exfalso
            have := g.2.2.2
            rcases hac with q | q
            · rw [q.1, q.2] at this; exact ac this.symm
            · rw [q.1, q.2] at this; exact ac this
        · refine ih k b sl A T2 c B false e1 e2 K pf rest (fun i => (cnd (h' i)).2)
            ⟨hn, H, hs, ⟨fun z hz => hT.1 z (List.mem_cons_of_mem _ hz), (List.nodup_cons.1 hT.2).2⟩, ?_, c1, c2, hK, hp⟩
          intro w hw h1 h2
          rcases hE w hw h1 h2 with h | h | h | h
          · exact Or.inl h
          · rcases List.mem_cons.1 h.2 with q | q
            · exact absurd ⟨w, hw, Or.inr ⟨h.1, q⟩⟩ hex
            · exact Or.inr (Or.inl ⟨h.1, q⟩)
          · rcases List.mem_cons.1 h.2 with q | q
            · exact absurd ⟨w, hw, Or.inl ⟨q, h.1⟩⟩ hex
            · exact Or.inr (Or.inr (Or.inl ⟨h.1, q⟩))
          · exact absurd h.2.2 (by simp)

theorem Sr_good {XS gs : List ℕ} {G P : ℕ} {ι : Type} [Nonempty ι] {ck : ι → Pf → Bool}
    (hck : ∀ pf L, PfI op l r XS gs pf L [] → (∀ i, ck i pf = true) → False)
    (hF : CtxF val F M xr yr) (hC : CtxC M G P xr yr) : ∀ n : ℕ,
    Good val op l r F T M MM Xt xr yr XS gs n (fun i : ι => Sr T M G P MM Xt (ck i) n) := by
  intro n
  induction n with
  | zero =>
    intro k b sl A T1 c B nt e1 e2 K pf rest h N
    obtain ⟨hn, H, hs, hT, hE, c1, c2, hK, hp⟩ := N
    obtain rfl := List.length_eq_zero_iff.1 hn
    exact hck pf _ hp h
  | succ n ih => exact Lv_good ih hF hC 200

theorem hd_lt {N : ℕ} (hN : 0 < N) (pf : Pf) : hd N pf < N := by
  cases pf with
  | nil => exact hN
  | cons e t => exact Nat.mod_lt _ hN

theorem Ft_good {XS gs : List ℕ} {n N : ℕ} (hN : 0 < N) {κ : Fin N → Type} {C : (h : Fin N) → κ h → Sty}
    (hG : ∀ h, Good val op l r F T M MM Xt xr yr XS gs n (C h)) :
    Good val op l r F T M MM Xt xr yr XS gs n (fun i : (Σ h : Fin N, κ h) => Ft N i.1 (C i.1 i.2)) := by
  intro k b sl A T1 c B nt e1 e2 K pf rest h N1
  refine hG ⟨hd N pf, hd_lt hN pf⟩ k b sl A T1 c B nt e1 e2 K pf rest (fun j => ?_) N1
  have := h ⟨⟨hd N pf, hd_lt hN pf⟩, j⟩
  simp only [Ft] at this
  simpa using this

-- search with three levels of splitting and a split of the final check
def hs (N : ℕ) (pf : Pf) : ℕ := Nat.mod (List.rec 0 (fun e _ ih => Nat.add e.2.2.2 ih) pf) N
def ckL (ck : Pf → Bool) (N x : ℕ) (pf : Pf) : Bool := cond (Nat.beq (hs N pf) x) (ck pf) true
def srch3 (T M G P MM Xt : ℕ) (ck : Pf → Bool) (X : List ℕ) (N1 k b sl : ℕ) (h n2 j n3 x n4 y : ℕ) : Bool :=
  nh T M G P (Lv T M G P MM Xt (Ft N1 h (Lv T M G P MM Xt (Ft n2 j (Lv T M G P MM Xt (Ft n3 x
    (Sr T M G P MM Xt (ckL ck n4 y) 8)) 200)) 200)) 200) k b sl [] [] X

theorem s3_good {XS gs : List ℕ} {G P : ℕ} {ck : Pf → Bool}
    (hck : ∀ pf L, PfI op l r XS gs pf L [] → ck pf = true → False)
    (hF : CtxF val F M xr yr) (hC : CtxC M G P xr yr) {N1 : ℕ} (hN1 : 0 < N1) (n2 : ℕ → ℕ) (hn2 : ∀ h, 0 < n2 h)
    (n3 : ℕ → ℕ → ℕ) (hn3 : ∀ h j, 0 < n3 h j)
    (n4 : ℕ → ℕ → ℕ → ℕ) (hn4 : ∀ h j x, 0 < n4 h j x) :
    Good val op l r F T M MM Xt xr yr XS gs 11 (fun i : (Σ h : Fin N1, Σ j : Fin (n2 h), Σ x : Fin (n3 h j), Fin (n4 h j x)) =>
      Lv T M G P MM Xt (Ft N1 i.1 (Lv T M G P MM Xt (Ft (n2 i.1) i.2.1 (Lv T M G P MM Xt (Ft (n3 i.1 i.2.1) i.2.2.1
        (Sr T M G P MM Xt (ckL ck (n4 i.1 i.2.1 i.2.2.1) i.2.2.2) 8)) 200)) 200)) 200) := by
  have ne4 : ∀ h j x, Nonempty (Fin (n4 h j x)) := fun h j x => ⟨⟨0, hn4 h j x⟩⟩
  have ne3 : ∀ h j : ℕ, Nonempty (Σ x : Fin (n3 h j), Fin (n4 h j x)) := fun h j => ⟨⟨⟨0, hn3 h j⟩, ⟨0, hn4 h j 0⟩⟩⟩
  have ne2 : ∀ h : ℕ, Nonempty (Σ j : Fin (n2 h), Σ x : Fin (n3 h j), Fin (n4 h j x)) := fun h => ⟨⟨⟨0, hn2 h⟩, ⟨⟨0, hn3 h 0⟩, ⟨0, hn4 h 0 0⟩⟩⟩⟩
  have ne1 : Nonempty (Σ h : Fin N1, Σ j : Fin (n2 h), Σ x : Fin (n3 h j), Fin (n4 h j x)) :=
    ⟨⟨⟨0, hN1⟩, ⟨⟨0, hn2 0⟩, ⟨⟨0, hn3 0 0⟩, ⟨0, hn4 0 0 0⟩⟩⟩⟩⟩
  refine Lv_good (C := fun i : (Σ h : Fin N1, Σ j : Fin (n2 h), Σ x : Fin (n3 h j), Fin (n4 h j x)) =>
      Ft N1 i.1 (Lv T M G P MM Xt (Ft (n2 i.1) i.2.1 (Lv T M G P MM Xt (Ft (n3 i.1 i.2.1) i.2.2.1
        (Sr T M G P MM Xt (ckL ck (n4 i.1 i.2.1 i.2.2.1) i.2.2.2) 8)) 200)) 200)) ?_ hF hC 200
  refine Ft_good (κ := fun h : Fin N1 => Σ j : Fin (n2 h), Σ x : Fin (n3 h j), Fin (n4 h j x))
    (C := fun (h : Fin N1) (y : Σ j : Fin (n2 h), Σ x : Fin (n3 h j), Fin (n4 h j x)) =>
      Lv T M G P MM Xt (Ft (n2 h) y.1 (Lv T M G P MM Xt (Ft (n3 h y.1) y.2.1 (Sr T M G P MM Xt (ckL ck (n4 h y.1 y.2.1) y.2.2) 8)) 200)) 200) hN1 ?_
  intro h
  have := ne2 h
  refine Lv_good (C := fun y : (Σ j : Fin (n2 h), Σ x : Fin (n3 h j), Fin (n4 h j x)) => Ft (n2 h) y.1
    (Lv T M G P MM Xt (Ft (n3 h y.1) y.2.1 (Sr T M G P MM Xt (ckL ck (n4 h y.1 y.2.1) y.2.2) 8)) 200)) ?_ hF hC 200
  refine Ft_good (κ := fun j : Fin (n2 h) => Σ x : Fin (n3 h j), Fin (n4 h j x))
    (C := fun (j : Fin (n2 h)) (y : Σ x : Fin (n3 h j), Fin (n4 h j x)) =>
      Lv T M G P MM Xt (Ft (n3 h j) y.1 (Sr T M G P MM Xt (ckL ck (n4 h j y.1) y.2) 8)) 200) (hn2 h) ?_
  intro j
  have := ne3 h j
  refine Lv_good (C := fun y : (Σ x : Fin (n3 h j), Fin (n4 h j x)) => Ft (n3 h j) y.1 (Sr T M G P MM Xt (ckL ck (n4 h j y.1) y.2) 8)) ?_ hF hC 200
  refine Ft_good (κ := fun x : Fin (n3 h j) => Fin (n4 h j x))
    (C := fun (x : Fin (n3 h j)) (y : Fin (n4 h j x)) => Sr T M G P MM Xt (ckL ck (n4 h j x) y) 8) (hn3 h j) ?_
  intro x
  have := ne4 h j x
  refine Sr_good (ck := fun y : Fin (n4 h j x) => ckL ck (n4 h j x) y) ?_ hF hC 8
  intro pf L hp hall
  apply hck pf L hp
  have hx := hall ⟨hs (n4 h j x) pf, Nat.mod_lt _ (hn4 h j x)⟩
  simp only [ckL] at hx
  simpa using hx

end Core

-- concrete layout of the row pairs
section Layout
variable (Pl Nl : List ℕ) (K1 np nn T M G : ℕ)

def asg (m : ℕ) : Fin 7 → Bool := fun i => m.testBit i
def xr (p : ℕ) : Fin 7 → Bool :=
  asg (cond (Nat.blt p K1) (Pl.getD (p / (nn + 1)) 0) (Pl.getD ((p - K1) % (np + 1)) 0))
def yr (p : ℕ) : Fin 7 → Bool :=
  asg (cond (Nat.blt p K1) (Nl.getD (p % (nn + 1)) 0) (Nl.getD ((p - K1) / (np + 1)) 0))

def encB (h : (Fin 7 → Bool) → Bool) (i : ℕ) : Bool :=
  cond (Nat.blt i T) (M.testBit i && h (xr Pl K1 np nn i)) (M.testBit (i - T) && h (yr Nl K1 np nn (i - T)))
def bitsV (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bitsV f n + cond (f n) (2 ^ n) 0
def enc (h : (Fin 7 → Bool) → Bool) : ℕ := bitsV (encB Pl Nl K1 np nn T M h) (2 * T)

theorem bitsV_lt (f : ℕ → Bool) (n : ℕ) : bitsV f n < 2 ^ n := by
  induction n with
  | zero => simp [bitsV]
  | succ n ih =>
    rw [bitsV, pow_succ]
    cases f n <;> simp <;> omega

theorem bitsV_bit (f : ℕ → Bool) (n i : ℕ) : (bitsV f n).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [bitsV]
  | succ n ih =>
    rw [bitsV]
    have hlt := bitsV_lt f n
    cases hf : f n
    · simp only [Bool.cond_false, Nat.add_zero, ih]
      by_cases h : i = n
      · subst h; simp [hf]
      · have : decide (i < n) = decide (i < n + 1) := by
          apply decide_eq_decide.2; omega
        rw [this]
    · simp only [Bool.cond_true]
      rcases lt_trichotomy i n with h | h | h
      · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt h, ih]
        have a : i < n + 1 := by omega
        simp [h, a]
      · subst h
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        simp [hf]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (b := 2 ^ (n + 1)) (by rw [pow_succ]; omega) (Nat.pow_le_pow_right (by omega) h))]
        have a : ¬ i < n + 1 := by omega
        simp [a]

theorem enc_bit (h : (Fin 7 → Bool) → Bool) (i : ℕ) :
    (enc Pl Nl K1 np nn T M h).testBit i = (decide (i < 2 * T) && encB Pl Nl K1 np nn T M h i) := bitsV_bit _ _ _

theorem enc_sem (hM : M < 2 ^ T) (h : (Fin 7 → Bool) → Bool) (p : ℕ) (hp : M.testBit p = true) :
    (enc Pl Nl K1 np nn T M h).testBit p = h (xr Pl K1 np nn p) ∧
    (enc Pl Nl K1 np nn T M h).testBit (T + p) = h (yr Nl K1 np nn p) := by
  have hpT : p < T := by
    by_contra hc
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by omega) (not_lt.1 hc)))] at hp
    exact absurd hp (by simp)
  rw [enc_bit, enc_bit]
  unfold encB
  have a : Nat.blt p T = true := by simpa [Nat.blt_eq] using hpT
  have b : Nat.blt (T + p) T = false := by
    rw [← Bool.not_eq_true, Nat.blt_eq]; omega
  have c : p < 2 * T := by omega
  have d : T + p < 2 * T := by omega
  rw [a, b, Nat.add_sub_cancel_left, hp]
  simp [c, d]

theorem enc_and (h1 h2 : (Fin 7 → Bool) → Bool) : enc Pl Nl K1 np nn T M (fun x => h1 x && h2 x) =
    Nat.land (enc Pl Nl K1 np nn T M h1) (enc Pl Nl K1 np nn T M h2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  change _ = (enc Pl Nl K1 np nn T M h1 &&& enc Pl Nl K1 np nn T M h2).testBit i
  rw [Nat.testBit_and, enc_bit, enc_bit, enc_bit]
  unfold encB
  cases Nat.blt i T <;> cases decide (i < 2 * T) <;> simp <;>
    cases M.testBit _ <;> simp

theorem enc_or (h1 h2 : (Fin 7 → Bool) → Bool) : enc Pl Nl K1 np nn T M (fun x => h1 x || h2 x) =
    Nat.lor (enc Pl Nl K1 np nn T M h1) (enc Pl Nl K1 np nn T M h2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  change _ = (enc Pl Nl K1 np nn T M h1 ||| enc Pl Nl K1 np nn T M h2).testBit i
  rw [Nat.testBit_or, enc_bit, enc_bit, enc_bit]
  unfold encB
  cases Nat.blt i T <;> cases decide (i < 2 * T) <;> simp <;>
    cases M.testBit _ <;> simp

theorem enc_not (h : (Fin 7 → Bool) → Bool) : enc Pl Nl K1 np nn T M (fun x => !h x) =
    Nat.xor (enc Pl Nl K1 np nn T M h) (enc Pl Nl K1 np nn T M (fun _ => true)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  change _ = (enc Pl Nl K1 np nn T M h ^^^ enc Pl Nl K1 np nn T M (fun _ => true)).testBit i
  rw [Nat.testBit_xor, enc_bit, enc_bit, enc_bit]
  unfold encB
  cases Nat.blt i T <;> cases decide (i < 2 * T) <;> simp <;>
    cases M.testBit _ <;> simp

theorem enc_congr {h1 h2 : (Fin 7 → Bool) → Bool} (h : ∀ x, h1 x = h2 x) :
    enc Pl Nl K1 np nn T M h1 = enc Pl Nl K1 np nn T M h2 := by
  rw [show h1 = h2 from funext h]

-- carry projection: a guard bit of e + M is set only if the field of e below it is not empty
theorem carry (e M s t : ℕ) (hst : s ≤ t) (hM : M.testBit t = false) (he : e &&& M = e)
    (hlow : 2 * (M % 2 ^ s) < 2 ^ s) (h : ∀ p, s ≤ p → p < t → e.testBit p = false) :
    (e + M).testBit t = false := by
  have e0 : ∀ p, s ≤ p → p ≤ t → e.testBit p = false := by
    intro p h1 h2
    rcases Nat.lt_or_ge p t with h3 | h3
    · exact h p h1 h3
    · have : p = t := by omega
      subst this
      rw [← he, Nat.testBit_and, hM]; simp
  have hes : e % 2 ^ s ≤ M % 2 ^ s := by
    have : e % 2 ^ s = (e % 2 ^ s) &&& (M % 2 ^ s) := by rw [← Nat.and_mod_two_pow, he]
    rw [this]; exact Nat.and_le_right
  have het : e % 2 ^ (t + 1) = e % 2 ^ s := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < s
    · have : i < t + 1 := by omega
      simp [hi, this]
    · by_cases hi2 : i < t + 1
      · rw [e0 i (by omega) (by omega)]; simp
      · simp [hi, hi2]
  have hMt : M % 2 ^ (t + 1) = M % 2 ^ t := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i = t
    · subst hi; simp [hM]
    · have : decide (i < t + 1) = decide (i < t) := decide_eq_decide.2 (by omega)
      rw [this]
  have hMt2 : M % 2 ^ t + 2 ^ s ≤ 2 ^ t + M % 2 ^ s := by
    have hdvd : 2 ^ s ∣ 2 ^ t := pow_dvd_pow 2 hst
    have e1 : M % 2 ^ t % 2 ^ s = M % 2 ^ s := Nat.mod_mod_of_dvd _ hdvd
    have hlt : M % 2 ^ t < 2 ^ t := Nat.mod_lt _ (by positivity)
    obtain ⟨q, hq⟩ := hdvd
    have e2 := Nat.div_add_mod (M % 2 ^ t) (2 ^ s)
    rw [e1] at e2
    have : M % 2 ^ t / 2 ^ s < q := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rw [mul_comm]; omega
    have h3 : 2 ^ s * (M % 2 ^ t / 2 ^ s + 1) ≤ 2 ^ s * q := Nat.mul_le_mul_left _ this
    rw [mul_add, mul_one] at h3
    omega
  have hsum : (e + M) % 2 ^ (t + 1) < 2 ^ t := by
    rw [Nat.add_mod, het, hMt]
    refine lt_of_le_of_lt (Nat.mod_le _ _) ?_
    omega
  have : ((e + M) % 2 ^ (t + 1)).testBit t = (e + M).testBit t := by
    rw [Nat.testBit_mod_two_pow]; simp
  rw [← this, Nat.testBit_lt_two_pow hsum]

def chkC : Bool :=
  (List.range T).all fun t => !(G.testBit t) ||
    (!(M.testBit t) &&
     (cond (Nat.blt t K1)
      (Nat.ble nn t && Nat.blt (2 * (M % 2 ^ (t - nn))) (2 ^ (t - nn)) &&
        (List.range nn).all fun d => Nat.blt (t - nn + d) K1 && Nat.beq ((t - nn + d) / (nn + 1)) (t / (nn + 1)))
      (Nat.ble np t && Nat.blt (2 * (M % 2 ^ (t - np))) (2 ^ (t - np)) &&
        (List.range np).all fun d => !(Nat.blt (t - np + d) K1) &&
          Nat.beq ((t - np + d - K1) / (np + 1)) ((t - K1) / (np + 1)))))

variable {Pl Nl K1 np nn T M G}

theorem fieldbit (hc : chkC K1 np nn T M G = true) (hG : G < 2 ^ T) {e t : ℕ}
    (he : ∀ p, e.testBit p = true → M.testBit p = true)
    (ht : (Nat.land (Nat.add e M) G).testBit t = true) :
    ∃ p, e.testBit p = true ∧ (t < K1 → p < K1 ∧ p / (nn + 1) = t / (nn + 1)) ∧
      (K1 ≤ t → K1 ≤ p ∧ (p - K1) / (np + 1) = (t - K1) / (np + 1)) := by
  change ((e + M) &&& G).testBit t = true at ht
  rw [Nat.testBit_and, Bool.and_eq_true] at ht
  have htT : t < T := by
    by_contra h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hG (Nat.pow_le_pow_right (by omega) (not_lt.1 h)))] at ht
    exact absurd ht.2 (by simp)
  have he' : e &&& M = e := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases h : e.testBit i
    · simp
    · simp [he i h]
  unfold chkC at hc
  have hc := List.all_eq_true.1 hc t (List.mem_range.2 htT)
  rw [ht.2] at hc
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨hMt, hc⟩ := hc
  by_cases hk : t < K1
  · have hb : Nat.blt t K1 = true := by simpa [Nat.blt_eq] using hk
    rw [hb] at hc
    simp only [Bool.cond_true, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.blt_eq, Nat.beq_eq] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    have h1 : nn ≤ t := Nat.ble_eq.mp h1
    by_contra hcon
    push Not at hcon
    have := carry e M (t - nn) t (by omega) hMt he' h2 (by
      intro p hp1 hp2
      by_contra hb
      rw [Bool.not_eq_false] at hb
      have q := h3 (p - (t - nn)) (by omega)
      rw [show t - nn + (p - (t - nn)) = p by omega] at q
      exact absurd (hcon p hb (fun _ => q) ).1 (by omega))
    rw [this] at ht
    exact absurd ht.1 (by simp)
  · have hb : Nat.blt t K1 = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; exact hk
    rw [hb] at hc
    simp only [Bool.cond_false, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.blt_eq, Nat.beq_eq,
      Bool.not_eq_true'] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    have h1 : np ≤ t := Nat.ble_eq.mp h1
    by_contra hcon
    push Not at hcon
    have := carry e M (t - np) t (by omega) hMt he' h2 (by
      intro p hp1 hp2
      by_contra hb
      rw [Bool.not_eq_false] at hb
      have q := h3 (p - (t - np)) (by omega)
      rw [show t - np + (p - (t - np)) = p by omega, ← Bool.not_eq_true, Nat.blt_eq] at q
      have r := hcon p hb (fun h => absurd h hk)
      exact r.2 (by omega) q.2)
    rw [this] at ht
    exact absurd ht.1 (by simp)

theorem ctxC_of (hc : chkC K1 np nn T M G = true) (hG : G < 2 ^ T) :
    CtxC M G (2 ^ K1) (xr Pl K1 np nn) (yr Nl K1 np nn) := by
  intro e e' he he' hcf
  set g := Nat.land (Nat.add e M) G with hg
  set g' := Nat.land (Nat.add e' M) G with hg'
  unfold cfl at hcf
  have h1 : Nat.ble (2 ^ K1) (Nat.land g g') = true := by
    cases h : Nat.ble (2 ^ K1) (Nat.land g g')
    · rw [h] at hcf; simp at hcf
    · rfl
  rw [h1] at hcf
  have h2 : Nat.land g g' % 2 ^ K1 ≠ 0 := by
    intro h
    have : Nat.beq (Nat.mod (Nat.land g g') (2 ^ K1)) 0 = true := by
      rw [Nat.beq_eq]; exact h
    rw [this] at hcf
    simp at hcf
  have h1 : 2 ^ K1 ≤ Nat.land g g' := Nat.ble_eq.mp h1
  constructor
  · obtain ⟨t, ht⟩ := Nat.exists_testBit_of_ne_zero h2
    rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨hk, ht⟩ := ht
    change (g &&& g').testBit t = true at ht
    rw [Nat.testBit_and, Bool.and_eq_true] at ht
    obtain ⟨p, p1, p2, _⟩ := fieldbit hc hG he ht.1
    obtain ⟨q, q1, q2, _⟩ := fieldbit hc hG he' ht.2
    refine ⟨p, q, p1, q1, ?_⟩
    have a : Nat.blt p K1 = true := by simpa [Nat.blt_eq] using (p2 hk).1
    have b : Nat.blt q K1 = true := by simpa [Nat.blt_eq] using (q2 hk).1
    unfold xr
    rw [a, b, (p2 hk).2, (q2 hk).2]
    rfl
  · have : Nat.land g g' / 2 ^ K1 ≠ 0 := by
      have := Nat.div_pos h1 (by positivity)
      omega
    obtain ⟨t, ht⟩ := Nat.exists_testBit_of_ne_zero this
    rw [Nat.testBit_div_two_pow] at ht
    change (g &&& g').testBit (t + K1) = true at ht
    rw [Nat.testBit_and, Bool.and_eq_true] at ht
    obtain ⟨p, p1, _, p2⟩ := fieldbit hc hG he ht.1
    obtain ⟨q, q1, _, q2⟩ := fieldbit hc hG he' ht.2
    refine ⟨p, q, p1, q1, ?_⟩
    have p2 := p2 (by omega)
    have q2 := q2 (by omega)
    have a : Nat.blt p K1 = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; omega
    have b : Nat.blt q K1 = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; omega
    unfold yr
    rw [a, b, p2.2, q2.2]
    rfl

end Layout

-- runs of words
abbrev Tr := ℕ × ℕ × ℕ
def outW (MM : ℕ) (t : Tr) : ℕ :=
  if t.1 = 0 then Nat.land t.2.1 t.2.2 else if t.1 = 1 then Nat.lor t.2.1 t.2.2 else Nat.xor t.2.1 MM
def WRun (MM q : ℕ) : List ℕ → List Tr → Prop
  | _, [] => True
  | L, t :: ts => t.1 ≤ q ∧ t.2.1 ∈ L ∧ t.2.2 ∈ L ∧ (2 ≤ t.1 → t.2.2 = t.2.1) ∧ WRun MM q (outW MM t :: L) ts
def Rch (MM q F : ℕ) (X : List ℕ) (n : ℕ) : Prop :=
  ∃ ts : List Tr, WRun MM q X ts ∧ ts.length = n ∧ F ∈ X ++ ts.map (outW MM)

theorem WRun.mono {MM q : ℕ} {ts : List Tr} : ∀ {L L' : List ℕ}, (∀ z ∈ L, z ∈ L') → WRun MM q L ts → WRun MM q L' ts := by
  induction ts with
  | nil => intro L L' _ _; trivial
  | cons t ts ih =>
    intro L L' h ⟨a, b, c, d, e⟩
    refine ⟨a, h _ b, h _ c, d, ih ?_ e⟩
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h z hz)

theorem WRun.restrict {MM q : ℕ} {ts : List Tr} : ∀ {L L' : List ℕ},
    (∀ z ∈ L, (∃ t ∈ ts, t.2.1 = z ∨ t.2.2 = z) → z ∈ L') → WRun MM q L ts → WRun MM q L' ts := by
  induction ts with
  | nil => intro L L' _ _; trivial
  | cons t ts ih =>
    intro L L' h ⟨a, b, c, d, e⟩
    refine ⟨a, h _ b ⟨t, List.mem_cons_self, Or.inl rfl⟩, h _ c ⟨t, List.mem_cons_self, Or.inr rfl⟩, d, ih ?_ e⟩
    intro z hz ⟨w', hw', hu⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h z hz ⟨w', List.mem_cons_of_mem _ hw', hu⟩)

theorem WRun.split {MM q : ℕ} {a b : List Tr} : ∀ {L : List ℕ}, WRun MM q L (a ++ b) →
    WRun MM q L a ∧ WRun MM q (L ++ a.map (outW MM)) b := by
  induction a with
  | nil => intro L h; exact ⟨trivial, by simpa using h⟩
  | cons t a ih =>
    intro L ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨p, p'⟩ := ih h5
    refine ⟨⟨h1, h2, h3, h4, p⟩, p'.mono ?_⟩
    intro z hz; simp only [List.map_cons, List.mem_append, List.mem_cons] at hz ⊢; tauto

theorem WRun.join {MM q : ℕ} {a b : List Tr} : ∀ {L : List ℕ}, WRun MM q L a →
    WRun MM q (L ++ a.map (outW MM)) b → WRun MM q L (a ++ b) := by
  induction a with
  | nil => intro L _ h; simpa using h
  | cons t a ih =>
    intro L ⟨h1, h2, h3, h4, h5⟩ h
    refine ⟨h1, h2, h3, h4, ih h5 (h.mono ?_)⟩
    intro z hz; simp only [List.map_cons, List.mem_append, List.mem_cons] at hz ⊢; tauto

theorem nodup_splits {l : List ℕ} : ∀ {X : List ℕ}, X.Nodup → (∀ a t b, l = a ++ t :: b → t ∉ X ++ a) → (X ++ l).Nodup := by
  induction l with
  | nil => intro X h _; simpa using h
  | cons t l ih =>
    intro X hX h
    have e : X ++ t :: l = (X ++ [t]) ++ l := by simp
    rw [e]
    apply ih
    · rw [List.nodup_append]
      refine ⟨hX, by simp, ?_⟩
      rintro z hz z' hz' rfl
      simp only [List.mem_singleton] at hz'
      have := h [] t l rfl
      rw [List.append_nil] at this
      exact this (hz' ▸ hz)
    · rintro a t' b rfl
      have := h (t :: a) t' b rfl
      simpa using this

section RunInv
variable (Pl Nl : List ℕ) (K1 np nn T M : ℕ)

def IsEnc (z : ℕ) : Prop := ∃ h, enc Pl Nl K1 np nn T M h = z

open Classical in
noncomputable def idx (p0 : ℕ) (x : Fin 7 → Bool) : ℕ :=
  if h : ∃ p, M.testBit p = true ∧ xr Pl K1 np nn p = x then Classical.choose h
  else if h : ∃ p, M.testBit p = true ∧ yr Nl K1 np nn p = x then T + Classical.choose h else p0

noncomputable def vl (p0 z : ℕ) (x : Fin 7 → Bool) : Bool := z.testBit (idx Pl Nl K1 np nn T M p0 x)

variable {Pl Nl K1 np nn T M}

theorem idx_enc (hM : M < 2 ^ T) {p0 : ℕ} (h0 : M.testBit p0 = true) (x : Fin 7 → Bool) :
    (enc Pl Nl K1 np nn T M (fun _ => true)).testBit (idx Pl Nl K1 np nn T M p0 x) = true := by
  unfold idx
  split_ifs with h h2
  · exact (enc_sem Pl Nl K1 np nn T M hM _ _ (Classical.choose_spec h).1).1
  · exact (enc_sem Pl Nl K1 np nn T M hM _ _ (Classical.choose_spec h2).1).2
  · exact (enc_sem Pl Nl K1 np nn T M hM _ _ h0).1

theorem sem_of_enc (hM : M < 2 ^ T) {p0 z : ℕ} (hz : IsEnc Pl Nl K1 np nn T M z) :
    Sem (vl Pl Nl K1 np nn T M p0) T M (xr Pl K1 np nn) (yr Nl K1 np nn) z := by
  obtain ⟨h, rfl⟩ := hz
  intro p hp
  have key : ∀ x, ((∃ p, M.testBit p = true ∧ xr Pl K1 np nn p = x) ∨ (∃ p, M.testBit p = true ∧ yr Nl K1 np nn p = x)) →
      vl Pl Nl K1 np nn T M p0 (enc Pl Nl K1 np nn T M h) x = h x := by
    intro x hx
    unfold vl idx
    split_ifs with h1 h2
    · have := Classical.choose_spec h1
      rw [(enc_sem Pl Nl K1 np nn T M hM _ _ this.1).1, this.2]
    · have := Classical.choose_spec h2
      rw [(enc_sem Pl Nl K1 np nn T M hM _ _ this.1).2, this.2]
    · exact absurd hx (not_or.2 ⟨h1, h2⟩)
  obtain ⟨a, b⟩ := enc_sem Pl Nl K1 np nn T M hM h p hp
  rw [a, b, key _ (Or.inl ⟨p, hp, rfl⟩), key _ (Or.inr ⟨p, hp, rfl⟩)]
  exact ⟨rfl, rfl⟩

theorem isEnc_out {MM : ℕ} (hMM : enc Pl Nl K1 np nn T M (fun _ => true) = MM) {t : Tr}
    (h1 : IsEnc Pl Nl K1 np nn T M t.2.1) (h2 : IsEnc Pl Nl K1 np nn T M t.2.2) :
    IsEnc Pl Nl K1 np nn T M (outW MM t) := by
  obtain ⟨f, hf⟩ := h1
  obtain ⟨g, hg⟩ := h2
  unfold outW
  split_ifs
  · exact ⟨fun x => f x && g x, by rw [enc_and, hf, hg]⟩
  · exact ⟨fun x => f x || g x, by rw [enc_or, hf, hg]⟩
  · exact ⟨fun x => !f x, by rw [enc_not, hf, hMM]⟩

theorem isEnc_run {MM q : ℕ} (hMM : enc Pl Nl K1 np nn T M (fun _ => true) = MM) {ts : List Tr} :
    ∀ {L : List ℕ}, (∀ z ∈ L, IsEnc Pl Nl K1 np nn T M z) → WRun MM q L ts →
    ∀ z ∈ L ++ ts.map (outW MM), IsEnc Pl Nl K1 np nn T M z := by
  induction ts with
  | nil => intro L h _ z hz; exact h z (by simpa using hz)
  | cons t ts ih =>
    intro L h ⟨_, b, c, _, e⟩ z hz
    refine ih (L := outW MM t :: L) ?_ e z ?_
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact isEnc_out hMM (h _ b) (h _ c)
      · exact h z hz
    · simp only [List.map_cons, List.mem_append, List.mem_cons] at hz ⊢; tauto

def tro (MM : ℕ) (ts : List Tr) (w : ℕ) : Tr := (ts.find? (fun t => Nat.beq (outW MM t) w)).getD (0, 0, 0)

theorem tro_eq {MM : ℕ} {ts : List Tr} (hn : (ts.map (outW MM)).Nodup) {t : Tr} (ht : t ∈ ts) :
    tro MM ts (outW MM t) = t := by
  unfold tro
  cases h : ts.find? (fun s => Nat.beq (outW MM s) (outW MM t)) with
  | none =>
    have := List.find?_eq_none.1 h t ht
    simp at this
  | some s =>
    have h1 := List.mem_of_find?_eq_some h
    have h2 := List.find?_some h
    simp only [Nat.beq_eq] at h2
    simp only [Option.getD_some]
    exact List.inj_on_of_nodup_map hn h1 ht h2

theorem run_irr {MM q : ℕ} {ts : List Tr} : ∀ {L : List ℕ}, WRun MM q L ts → (L ++ ts.map (outW MM)).Nodup →
    ∀ t ∈ ts, outW MM t ≠ t.2.1 ∧ outW MM t ≠ t.2.2 ∧ t.1 ≤ q ∧ (2 ≤ t.1 → t.2.2 = t.2.1) := by
  induction ts with
  | nil => intro L _ _ t h; simp at h
  | cons s ts ih =>
    intro L ⟨a, b, c, d, e⟩ hn t ht
    rw [List.map_cons] at hn
    have hd := (List.nodup_append.1 hn).2.2
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨fun h => hd _ b _ List.mem_cons_self h.symm, fun h => hd _ c _ List.mem_cons_self h.symm, a, d⟩
    · refine ih (L := outW MM s :: L) e ?_ t ht
      exact (List.perm_middle (l₁ := L)).nodup_iff.1 hn

theorem least_nodup {MM q F n : ℕ} {X : List ℕ} (hX : X.Nodup) (hl : ∀ m < n, ¬ Rch MM q F X m) {ts : List Tr}
    (hr : WRun MM q X ts) (hn : ts.length = n) (hF : F ∈ X ++ ts.map (outW MM)) :
    (X ++ ts.map (outW MM)).Nodup := by
  apply nodup_splits hX
  intro a w b hab hw
  obtain ⟨a', c, rfl, ha, hc⟩ := List.map_eq_append_iff.1 hab
  obtain ⟨t, b', rfl, ht, hb⟩ := List.map_eq_cons_iff.1 hc
  obtain ⟨r1, r2⟩ := hr.split
  subst ht ha hb
  refine hl (a'.length + b'.length) (by rw [← hn]; simp) ⟨a' ++ b', ?_, by simp, ?_⟩
  · refine r1.join (r2.2.2.2.2.mono ?_)
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hw
    · exact hz
  · simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hF hw ⊢
    rcases hF with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rw [h]; rcases hw with q | q
      · exact Or.inl q
      · exact Or.inr (Or.inl q)
    · exact Or.inr (Or.inr h)

theorem least_used {MM q F n : ℕ} {X : List ℕ} (hl : ∀ m < n, ¬ Rch MM q F X m) {ts : List Tr}
    (hr : WRun MM q X ts) (hn : ts.length = n) (hF : F ∈ X ++ ts.map (outW MM)) :
    ∀ t ∈ ts, outW MM t = F ∨ ∃ s ∈ ts, s.2.1 = outW MM t ∨ s.2.2 = outW MM t := by
  intro t ht
  by_contra hcon
  push Not at hcon
  obtain ⟨hne, hno⟩ := hcon
  obtain ⟨a, b, rfl⟩ := List.append_of_mem ht
  obtain ⟨r1, r2⟩ := hr.split
  refine hl (a.length + b.length) (by rw [← hn]; simp) ⟨a ++ b, ?_, by simp, ?_⟩
  · refine r1.join (r2.2.2.2.2.restrict ?_)
    rintro z hz ⟨s, hs, hu⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exfalso
      have := hno s (by simp [hs])
      rcases hu with h | h
      · exact this.1 h
      · exact this.2 h
    · exact hz
  · simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hF ⊢
    rcases hF with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd h.symm hne
    · exact Or.inr (Or.inr h)

def depChk (T M kk : ℕ) (X : List ℕ) : Bool :=
  X.all fun z => !(Nat.beq ((X.erase z).foldr (fun w s => Nat.lor (sp T M kk w) s) 0) M)

theorem fold_bit (T M kk : ℕ) (l : List ℕ) (p : ℕ) (h : ∀ z ∈ l, (sp T M kk z).testBit p = false) :
    (l.foldr (fun w s => Nat.lor (sp T M kk w) s) 0).testBit p = false := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons]
    change (sp T M kk a ||| _).testBit p = false
    rw [Nat.testBit_or, h a List.mem_cons_self, ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]; rfl

theorem fold_sub (T M kk : ℕ) (l : List ℕ) (p : ℕ)
    (h : (l.foldr (fun w s => Nat.lor (sp T M kk w) s) 0).testBit p = true) : ∃ z ∈ l, (sp T M kk z).testBit p = true := by
  by_contra hcon
  push Not at hcon
  rw [fold_bit T M kk l p (fun z hz => by simpa using hcon z hz)] at h
  exact absurd h (by simp)

theorem run_inv (hM : M < 2 ^ T) {p0 : ℕ} (h0 : M.testBit p0 = true)
    {MM : ℕ} (hMM : enc Pl Nl K1 np nn T M (fun _ => true) = MM)
    {X : List ℕ} (hX : X.Nodup) (hXe : ∀ z ∈ X, IsEnc Pl Nl K1 np nn T M z) {q n : ℕ} (hq : q ≤ 2)
    {kk : ℕ} (hkk : kk = 0 → q ≤ 1) (hdep : depChk T M kk X = true)
    (hl : ∀ m < n, ¬ Rch MM q M X m) {ts : List Tr}
    (hr : WRun MM q X ts) (hn : ts.length = n) (hF : M ∈ X ++ ts.map (outW MM)) {Xt b : ℕ}
    (hb : cO (fun w => (tro MM ts w).1) (fun w => (tro MM ts w).2.1) (fun w => (tro MM ts w).2.2) Xt (ts.map (outW MM)) ≤ b) :
    Inv (vl Pl Nl K1 np nn T M p0) (fun w => (tro MM ts w).1) (fun w => (tro MM ts w).2.1) (fun w => (tro MM ts w).2.2)
      M T M MM Xt (xr Pl K1 np nn) (yr Nl K1 np nn) X (ts.map (outW MM))
      (cN (fun w => (tro MM ts w).1) (ts.map (outW MM))) b := by
  have hnd := least_nodup hX hl hr hn hF
  have hus := least_used hl hr hn hF
  have hirr := run_irr hr hnd
  have hno : (ts.map (outW MM)).Nodup := (List.nodup_append.1 hnd).2.1
  have htr : ∀ t ∈ ts, tro MM ts (outW MM t) = t := fun t ht => tro_eq hno ht
  have hval : ∀ (us : List Tr) (L : List ℕ), WRun MM q L us → (∀ t ∈ us, tro MM ts (outW MM t) = t) →
      Valid (fun w => (tro MM ts w).2.1) (fun w => (tro MM ts w).2.2) L (us.map (outW MM)) := by
    intro us
    induction us with
    | nil => intro L _ _; trivial
    | cons u us ih =>
      intro L ⟨a, b, c, d, e⟩ ht
      have hu := ht u List.mem_cons_self
      refine ⟨?_, ?_, ih _ e (fun t h => ht t (List.mem_cons_of_mem _ h))⟩
      · show (tro MM ts (outW MM u)).2.1 ∈ L
        rw [hu]; exact b
      · show (tro MM ts (outW MM u)).2.2 ∈ L
        rw [hu]; exact c
  have henc := isEnc_run hMM hXe hr
  have hgate : ∀ w ∈ ts.map (outW MM), GateOk (vl Pl Nl K1 np nn T M p0) (fun w => (tro MM ts w).1)
      (fun w => (tro MM ts w).2.1) (fun w => (tro MM ts w).2.2) MM w := by
    intro w hw
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hw
    obtain ⟨i1, i2, i3, i4⟩ := hirr t ht
    unfold GateOk
    simp only [htr t ht]
    have hne : t.1 = 0 ∨ t.1 = 1 → t.2.1 ≠ t.2.2 := by
      intro h e
      apply i1
      unfold outW
      rcases h with h | h
      · rw [if_pos h, ← e]; exact Nat.and_self _
      · rw [if_neg (by omega), if_pos h, ← e]; exact Nat.or_self _
    rcases (by omega : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2) with h | h | h
    · refine Or.inl ⟨h, by unfold outW; rw [if_pos h], ?_, hne (Or.inl h)⟩
      intro x
      unfold vl outW
      rw [if_pos h]
      exact Nat.testBit_and _ _ _
    · refine Or.inr (Or.inl ⟨h, by unfold outW; rw [if_neg (by omega), if_pos h], ?_, hne (Or.inr h)⟩)
      intro x
      unfold vl outW
      rw [if_neg (by omega), if_pos h]
      exact Nat.testBit_or _ _ _
    · refine Or.inr (Or.inr ⟨h, by unfold outW; rw [if_neg (by omega), if_neg (by omega)], ?_, i4 (by omega)⟩)
      intro x
      unfold vl outW
      rw [if_neg (by omega), if_neg (by omega)]
      have := idx_enc (Pl := Pl) (Nl := Nl) (K1 := K1) (np := np) (nn := nn) hM h0 x
      rw [hMM] at this
      show (t.2.1 ^^^ MM).testBit _ = _
      rw [Nat.testBit_xor, this]; simp
  have hsem : ∀ z ∈ X ++ ts.map (outW MM), Sem (vl Pl Nl K1 np nn T M p0) T M (xr Pl K1 np nn) (yr Nl K1 np nn) z :=
    fun z hz => sem_of_enc hM (henc z hz)
  have hMlt : ∀ p, M.testBit (T + p) = false := fun p =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by omega) (by omega)))
  have hVF : ∀ p, M.testBit p = true → vl Pl Nl K1 np nn T M p0 M (xr Pl K1 np nn p) = true ∧
      vl Pl Nl K1 np nn T M p0 M (yr Nl K1 np nn p) = false := by
    intro p hp
    obtain ⟨a, b⟩ := hsem M hF p hp
    rw [← a, ← b]; exact ⟨hp, hMlt p⟩
  refine ⟨hval ts X hr htr, hnd, hsem, hgate, ?_, hF, rfl, hb⟩
  intro z hz
  rcases List.mem_append.1 hz with hz | hz
  · by_contra hcon
    unfold Used at hcon
    push Not at hcon
    obtain ⟨hz1, hz2⟩ := hcon
    have hc := List.all_eq_true.1 hdep z hz
    simp only [Bool.not_eq_true'] at hc
    have : (X.erase z).foldr (fun w s => Nat.lor (sp T M kk w) s) 0 ≠ M := by
      intro h; rw [h, Nat.beq_refl] at hc; exact absurd hc (by simp)
    apply this
    apply Nat.eq_of_testBit_eq
    intro p
    cases hp : M.testBit p
    · rw [fold_bit]
      intro z hz
      by_contra h
      rw [Bool.not_eq_false] at h
      rw [sp_sub _ _ _ _ _ h] at hp
      exact absurd hp (by simp)
    · by_contra hfalse
      rw [Bool.not_eq_true] at hfalse
      have hvalid : Valid (fun w => (tro MM ts w).2.1) (fun w => (tro MM ts w).2.2) (X.erase z) (ts.map (outW MM)) := by
        refine (hval ts X hr htr).restrict ?_
        rintro v hv ⟨w, hw, hu⟩
        rw [hX.mem_erase_iff]
        refine ⟨?_, hv⟩
        rintro rfl
        rcases hu with h | h
        · exact (hz2 w hw).1 h
        · exact (hz2 w hw).2 h
      have hF' : M ∈ X.erase z ++ ts.map (outW MM) := by
        rcases List.mem_append.1 hF with h | h
        · exact List.mem_append_left _ (hX.mem_erase_iff.2 ⟨fun e => hz1 e.symm, h⟩)
        · exact List.mem_append_right _ h
      obtain ⟨v1, v2⟩ := hVF p hp
      have : ∃ z' ∈ X.erase z, Sp (vl Pl Nl K1 np nn T M p0) kk z' (xr Pl K1 np nn p) (yr Nl K1 np nn p) := by
        unfold Sp
        by_cases hk : kk = 0
        · simp only [if_pos hk]
          refine cov_pos hvalid hgate ?_ M hF' v1 v2
          intro w hw h2
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hw
          simp only [htr t ht] at h2
          have := (hirr t ht).2.2.1
          have := hkk hk
          omega
        · simp only [if_neg hk]
          exact cov_any hvalid hgate M hF' (by rw [v1, v2]; simp)
      obtain ⟨z', hz', hs⟩ := this
      have hb1 := (sp_sem (hsem z' (List.mem_append_left _ (List.mem_of_mem_erase hz'))) kk p).2 ⟨hp, hs⟩
      have : ((X.erase z).foldr (fun w s => Nat.lor (sp T M kk w) s) 0).testBit p = true := by
        by_contra h
        rw [Bool.not_eq_true] at h
        have key : ∀ l : List ℕ, z' ∈ l → (l.foldr (fun w s => Nat.lor (sp T M kk w) s) 0).testBit p = true := by
          intro l
          induction l with
          | nil => intro h; simp at h
          | cons a l ih =>
            intro h
            rw [List.foldr_cons]
            change (sp T M kk a ||| _).testBit p = true
            rw [Nat.testBit_or]
            rcases List.mem_cons.1 h with rfl | h
            · rw [hb1]; rfl
            · rw [ih h]; simp
        rw [key _ hz'] at h
        exact absurd h (by simp)
      rw [this] at hfalse
      exact absurd hfalse (by simp)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
    rcases hus t ht with h | ⟨s, hs, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨outW MM s, List.mem_map_of_mem hs, ?_⟩
      simp only [htr s hs]
      exact h

-- a successful search refutes every state with the given parameters
theorem search_false {val : ℕ → (Fin 7 → Bool) → Bool} {op l r : ℕ → ℕ} {F T M MM Xt G P : ℕ} {xr yr : ℕ → Fin 7 → Bool}
    {X rest : List ℕ} {k b sl n : ℕ} {ι : Type} {C : ι → Sty} (hX : X ≠ [])
    (hG : Good val op l r F T M MM Xt xr yr X rest n C) (hF : CtxF val F M xr yr) (hC : CtxC M G P xr yr)
    (H : Inv val op l r F T M MM Xt xr yr X rest k b) (hn : rest.length = n) (hs : X.length + k + sl = n + 1)
    (h : ∀ i, nh T M G P (C i) k b sl [] [] X = true) : False := by
  refine nh_good hG hF hC hX h hn (by simpa using H) (by simpa using hs) (fun w _ ha => by simp at ha) ?_
  refine ⟨by simp, by simp [wds], trivial, ?_⟩
  intro z hz
  exact Or.inl (by simpa using hz)

end RunInv

-- final check of a complete gate list against the shifted circuit
def px (XS : List ℕ) (u : ℕ) : ℕ := List.rec 0 (fun a _ ih => cond (Nat.beq a u) 0 (Nat.succ ih)) XS
def ln (pf : Pf) : ℕ := List.rec 7 (fun _ _ ih => Nat.succ ih) pf
def ps (XS : List ℕ) (u : ℕ) (pf : Pf) : ℕ :=
  List.rec (px XS u) (fun e t ih => cond (Nat.beq e.2.2.2 u) (ln t) ih) pf
def lt2 (ch : List ℕ) : Bool := List.rec true (fun _ t _ => List.rec true (fun _ _ _ => false) t) ch
def rdO (full v : ℕ) (ch : List ℕ) (u : ℕ) (k : ℕ → List ℕ → Bool) : Bool :=
  cond (k v ch) (cond (mem u ch) (k full ch) (cond (lt2 ch) (k full (u :: ch)) true)) false
def gt (env p : ℕ) : ℕ := Nat.land (Nat.shiftRight env (Nat.mul 8 p)) 255
def dst (XS : List ℕ) (e : ℕ × ℕ × ℕ × ℕ) (t : Pf) (full : ℕ) (k : ℕ → List ℕ → Bool) (env : ℕ) (ch : List ℕ) : Bool :=
  rdO full (gt env (ps XS e.2.1 t)) ch e.2.1 fun x ch1 => rdO full (gt env (ps XS e.2.2.1 t)) ch1 e.2.2.1 fun y ch2 =>
    k (Nat.lor env (Nat.shiftLeft (cond (Nat.beq e.1 0) (Nat.land x y) (Nat.lor x y)) (Nat.mul 8 (ln t)))) ch2
def Dc (XS : List ℕ) (full : ℕ) (env0 : ℕ) (pf : Pf) : (ℕ → List ℕ → Bool) → Bool :=
  List.rec (fun k => k env0 []) (fun e t ih k => ih (dst XS e t full k)) pf
def ckD (XS : List ℕ) (full tgt F : ℕ) (env0 : ℕ) (pf : Pf) : Bool :=
  Dc XS full env0 pf fun env _ => cond (Nat.beq (gt env (ps XS F pf)) tgt) false true

theorem ps_cons (XS : List ℕ) (u : ℕ) (e : ℕ × ℕ × ℕ × ℕ) (t : Pf) :
    ps XS u (e :: t) = cond (Nat.beq e.2.2.2 u) (ln t) (ps XS u t) := rfl
theorem ln_cons (e : ℕ × ℕ × ℕ × ℕ) (t : Pf) : ln (e :: t) = ln t + 1 := rfl
theorem px_lt {XS : List ℕ} {u : ℕ} (h : u ∈ XS) : px XS u < XS.length := by
  induction XS with
  | nil => simp at h
  | cons a l ih =>
    have e : px (a :: l) u = cond (Nat.beq a u) 0 (Nat.succ (px l u)) := rfl
    rw [e]
    by_cases h' : a = u
    · subst h'; simp
    · rw [beqf h']
      have := ih (by rcases List.mem_cons.1 h with q | q; exact absurd q.symm h'; exact q)
      simp only [Bool.cond_false, List.length_cons]; omega
theorem ps_lt {XS : List ℕ} (h7 : XS.length = 7) {u : ℕ} {pf : Pf} (h : u ∈ XS ∨ u ∈ wds pf) : ps XS u pf < ln pf := by
  induction pf with
  | nil =>
    rcases h with h | h
    · have := px_lt h; rw [h7] at this; exact this
    · simp [wds] at h
  | cons e t ih =>
    rw [ps_cons, ln_cons]
    by_cases h' : e.2.2.2 = u
    · rw [h']; simp
    · rw [beqf h']
      have := ih (by
        rcases h with q | q
        · exact Or.inl q
        · rcases List.mem_cons.1 q with q | q
          · exact absurd q.symm h'
          · exact Or.inr q)
      simp only [Bool.cond_false]; omega

theorem gt_bit (env p i : ℕ) : (gt env p).testBit i = (env.testBit (8 * p + i) && decide (i < 8)) := by
  change ((env >>> (8 * p)) &&& 255).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, show (255 : ℕ) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]

theorem gt_old {env v p m : ℕ} (hp : p < m) : gt (Nat.lor env (Nat.shiftLeft v (Nat.mul 8 m))) p = gt env p := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [gt_bit, gt_bit]
  change ((env ||| (v <<< (8 * m))).testBit (8 * p + i) && _) = _
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < 8
  · have : ¬ (8 * p + i ≥ 8 * m) := by omega
    simp [this]
  · simp [hi]

theorem gt_new {env v m : ℕ} (he : env < 2 ^ (8 * m)) (hv : v < 256) : gt (Nat.lor env (Nat.shiftLeft v (Nat.mul 8 m))) m = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [gt_bit]
  change ((env ||| (v <<< (8 * m))).testBit (8 * m + i) && _) = _
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_lt_two_pow (lt_of_lt_of_le he (Nat.pow_le_pow_right (by omega) (by omega)))]
  by_cases hi : i < 8
  · have : 8 * m + i ≥ 8 * m := by omega
    simp [hi]
  · have : v.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (b := 2 ^ 8) (by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, this]

theorem env_lt {env v m : ℕ} (he : env < 2 ^ (8 * m)) (hv : v < 256) : Nat.lor env (Nat.shiftLeft v (Nat.mul 8 m)) < 2 ^ (8 * (m + 1)) := by
  change env ||| (v <<< (8 * m)) < _
  apply Nat.or_lt_two_pow
  · exact lt_of_lt_of_le he (Nat.pow_le_pow_right (by omega) (by omega))
  · rw [Nat.shiftLeft_eq, show 8 * (m + 1) = 8 + 8 * m by ring, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

theorem lt2_of {ch : List ℕ} (h : ch.length < 2) : lt2 ch = true := by
  match ch, h with
  | [], _ => rfl
  | [_], _ => rfl

section Dpart
variable (dv : ℕ → ℕ) (full wa wb : ℕ)
def Rd (z u : ℕ) : Prop := u = dv z ∨ (u = full ∧ (z = wa ∨ z = wb))
def ChOk (ch : List ℕ) : Prop := ch.Nodup ∧ ∀ z ∈ ch, z = wa ∨ z = wb
variable {dv full wa wb}

theorem rdO_ok {vv : ℕ} {ch : List ℕ} {u v : ℕ} {k : ℕ → List ℕ → Bool} (hc : ChOk wa wb ch)
    (he : vv = dv u) (hr : Rd dv full wa wb u v) (h : rdO full vv ch u k = true) :
    ∃ ch', ChOk wa wb ch' ∧ k v ch' = true := by
  unfold rdO at h
  obtain ⟨h1, h2⟩ := cnd h
  rcases hr with rfl | ⟨rfl, hu⟩
  · exact ⟨ch, hc, he ▸ h1⟩
  · by_cases hm : u ∈ ch
    · rw [(mem_iff u ch).2 hm] at h2
      exact ⟨ch, hc, h2⟩
    · rw [mem_f hm] at h2
      have hlen : ch.length < 2 := by
        have : (u :: ch).length ≤ [wa, wb].length := nodup_sub_len (List.nodup_cons.2 ⟨hm, hc.1⟩) (by
          intro z hz
          rcases List.mem_cons.1 hz with rfl | hz
          · simpa using hu
          · simpa using hc.2 z hz)
        simp at this; omega
      rw [lt2_of hlen] at h2
      refine ⟨u :: ch, ⟨List.nodup_cons.2 ⟨hm, hc.1⟩, ?_⟩, h2⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hu
      · exact hc.2 z hz

theorem Dc_ok {XS : List ℕ} {env0 : ℕ} (h7 : XS.length = 7) (hlt : ∀ z, dv z < 256) (he0 : env0 < 2 ^ (8 * 7))
    (h0 : ∀ z ∈ XS, gt env0 (px XS z) = dv z) : ∀ (pf : Pf)
    (k : ℕ → List ℕ → Bool), PfV XS pf → (XS ++ wds pf).Nodup →
    (∀ e ∈ pf, ∃ x y, Rd dv full wa wb e.2.1 x ∧ Rd dv full wa wb e.2.2.1 y ∧
      dv e.2.2.2 = cond (Nat.beq e.1 0) (Nat.land x y) (Nat.lor x y)) →
    Dc XS full env0 pf k = true → ∃ env ch, ChOk wa wb ch ∧ env < 2 ^ (8 * ln pf) ∧
      (∀ z, z ∈ XS ∨ z ∈ wds pf → gt env (ps XS z pf) = dv z) ∧ k env ch = true := by
  intro pf
  induction pf with
  | nil =>
    intro k _ _ _ h
    exact ⟨env0, [], ⟨List.nodup_nil, by simp⟩, he0, by intro z hz; rcases hz with hz | hz; exact h0 z hz; simp [wds] at hz, h⟩
  | cons e t ih =>
    intro k hv hn hg h
    obtain ⟨hv1, hv2, hv3⟩ := hv
    have hn' : (XS ++ wds t).Nodup := by
      have : (XS ++ wds (e :: t)).Perm (e.2.2.2 :: (XS ++ wds t)) := List.perm_middle
      exact (List.nodup_cons.1 (this.nodup_iff.1 hn)).2
    have hw : e.2.2.2 ∉ XS ++ wds t := by
      have : (XS ++ wds (e :: t)).Perm (e.2.2.2 :: (XS ++ wds t)) := List.perm_middle
      exact (List.nodup_cons.1 (this.nodup_iff.1 hn)).1
    have h' : Dc XS full env0 t (dst XS e t full k) = true := h
    obtain ⟨env, ch, hc, hel, henv, hk⟩ := ih _ hv3 hn' (fun e he => hg e (List.mem_cons_of_mem _ he)) h'
    obtain ⟨x, y, hx, hy, hxy⟩ := hg e List.mem_cons_self
    unfold dst at hk
    obtain ⟨ch1, hc1, hk1⟩ := rdO_ok hc (henv _ hv1) hx hk
    obtain ⟨ch2, hc2, hk2⟩ := rdO_ok hc1 (henv _ hv2) hy hk1
    rw [← hxy] at hk2
    refine ⟨_, ch2, hc2, env_lt hel (hlt _), ?_, hk2⟩
    intro z hz
    rw [ps_cons]
    by_cases hzw : e.2.2.2 = z
    · subst hzw; rw [Nat.beq_refl, Bool.cond_true]; exact gt_new hel (hlt _)
    · rw [beqf hzw, Bool.cond_false]
      have hz' : z ∈ XS ∨ z ∈ wds t := by
        rcases hz with hz | hz
        · exact Or.inl hz
        · rcases List.mem_cons.1 hz with rfl | hz
          · exact absurd rfl hzw
          · exact Or.inr hz
      show gt (Nat.lor env (Nat.shiftLeft (dv e.2.2.2) (Nat.mul 8 (ln t)))) (ps XS z t) = _
      rw [gt_old (ps_lt h7 hz')]
      exact henv z hz'

theorem ckD_ok {op l r : ℕ → ℕ} {XS gs L : List ℕ} {pf : Pf} {env0 : ℕ} {tgt F : ℕ} (h7 : XS.length = 7) (hlt : ∀ z, dv z < 256) (he0 : env0 < 2 ^ (8 * 7))
    (hp : PfI op l r XS gs pf L []) (hn : (XS ++ gs).Nodup) (h0 : ∀ z ∈ XS, gt env0 (px XS z) = dv z)
    (hg : ∀ w ∈ gs, ∃ x y, Rd dv full wa wb (l w) x ∧ Rd dv full wa wb (r w) y ∧
      dv w = cond (Nat.beq (op w) 0) (Nat.land x y) (Nat.lor x y))
    (hF : F ∈ XS ++ gs) (hd : dv F = tgt) (h : ckD XS full tgt F env0 pf = true) : False := by
  obtain ⟨h1, h2, h3, _⟩ := hp
  rw [List.append_nil] at h2
  have hn' : (XS ++ wds pf).Nodup := (List.Perm.append_left XS h2).nodup_iff.2 hn
  obtain ⟨env, ch, _, _, henv, hk⟩ := Dc_ok h7 hlt he0 h0 pf _ h3 hn' (by
    intro e he
    have hm : e.2.2.2 ∈ gs := h2.mem_iff.1 (List.mem_map_of_mem he)
    obtain ⟨x, y, hx, hy, hxy⟩ := hg _ hm
    obtain ⟨ho, hlr⟩ := h1 e he
    rw [ho] at hxy
    rcases hlr with q | q
    · exact ⟨x, y, q.1 ▸ hx, q.2 ▸ hy, hxy⟩
    · refine ⟨y, x, q.2 ▸ hy, q.1 ▸ hx, ?_⟩
      rw [hxy]
      cases Nat.beq e.1 0
      · exact Nat.lor_comm _ _
      · exact Nat.land_comm _ _) h
  have : gt env (ps XS F pf) = tgt := by
    rw [henv F ?_, hd]
    rcases List.mem_append.1 hF with q | q
    · exact Or.inl q
    · exact Or.inr (h2.mem_iff.2 q)
  rw [this, Nat.beq_refl] at hk
  exact absurd hk (by simp)
end Dpart

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

-- wires of a circuit (adapted from PEqualNP/MetaComplexity/Helpers/Shannon.lean, Apache-2.0)
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w
theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]
theorem wiresFrom_start (gs : List Gate) : ∀ w : List Bool,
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
  obtain ⟨t, ht, hl⟩ := wiresFrom_start gs w
  rw [ht]; simp [hl]
theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_start gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem gate_val (C : Circuit) (x : List Bool) (a b : List Gate) (g : Gate) (h : C.gates = a ++ g :: b) :
    (C.wires x).getD (x.length + a.length) false = g.op.eval (g.inputs.map fun j =>
      if j < x.length + a.length then (C.wires x).getD j false else false) := by
  have e : C.wires x = wiresFrom b (wiresFrom a x ++ [g.op.eval (g.inputs.map fun i => (wiresFrom a x).getD i false)]) := by
    show wiresFrom C.gates x = _
    rw [h, wiresFrom_append]; rfl
  have la := length_wiresFrom a x
  rw [e, getD_wiresFrom _ _ _ (by simp [la])]
  have : (wiresFrom a x ++ [g.op.eval (g.inputs.map fun i => (wiresFrom a x).getD i false)]).getD (x.length + a.length) false
      = g.op.eval (g.inputs.map fun i => (wiresFrom a x).getD i false) := by
    rw [← la, List.getD_append_right _ _ _ _ (le_refl _)]; simp
  rw [this]
  congr 1
  apply List.map_congr_left
  intro j _
  by_cases hj : j < x.length + a.length
  · have hh := getD_wiresFrom b (wiresFrom a x ++ [g.op.eval (g.inputs.map fun i => (wiresFrom a x).getD i false)]) j
      (by rw [List.length_append, la]; omega)
    rw [if_pos hj, hh, List.getD_append _ _ _ _ (by omega)]
  · rw [if_neg hj, List.getD_eq_default _ _ (by omega)]

theorem wire_in (C : Circuit) (x : List Bool) (j : ℕ) (h : j < x.length) :
    (C.wires x).getD j false = x.getD j false := getD_wiresFrom C.gates x j h
theorem wire_out (C : Circuit) (x : List Bool) (j : ℕ) (h : x.length + C.gates.length ≤ j) :
    (C.wires x).getD j false = false := by
  rw [List.getD_eq_default]
  have := length_wiresFrom C.gates x
  show (wiresFrom C.gates x).length ≤ j
  omega

section Circ
variable (Pl Nl : List ℕ) (K1 np nn T M : ℕ)

def fnw (C : Circuit) (j : ℕ) (x : Fin 7 → Bool) : Bool := (C.wires (List.ofFn x)).getD j false
def Wd (C : Circuit) (j : ℕ) : ℕ := enc Pl Nl K1 np nn T M (fnw C j)
def trip (W : ℕ → ℕ) (g : Gate) : Tr :=
  match g.op, g.inputs with
  | GateOp.and, [p, q] => (0, W p, W q)
  | GateOp.or, [p, q] => (1, W p, W q)
  | GateOp.not, p :: _ => (2, W p, W p)
  | _, _ => (0, 0, 0)

variable {Pl Nl K1 np nn T M}

theorem enc_false : enc Pl Nl K1 np nn T M (fun _ => false) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [enc_bit]; unfold encB
  cases Nat.blt i T <;> simp

theorem land_MM (f : (Fin 7 → Bool) → Bool) : Nat.land (enc Pl Nl K1 np nn T M (fun _ => true)) (enc Pl Nl K1 np nn T M f) =
    enc Pl Nl K1 np nn T M f := by
  rw [← enc_and]; simp
theorem lor_MM (f : (Fin 7 → Bool) → Bool) : Nat.lor (enc Pl Nl K1 np nn T M (fun _ => true)) (enc Pl Nl K1 np nn T M f) =
    enc Pl Nl K1 np nn T M (fun _ => true) := by
  rw [← enc_or]; simp

-- form of a gate whose word is new
theorem gate_form {MM : ℕ} (hMM : enc Pl Nl K1 np nn T M (fun _ => true) = MM) {A : List ℕ} (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (hlen : g.inputs.length ≤ 2)
    (wf : ℕ → (Fin 7 → Bool) → Bool) (w : ℕ → ℕ) (hw : ∀ j, enc Pl Nl K1 np nn T M (wf j) = w j)
    (hin : ∀ j, w j = 0 ∨ w j = MM ∨ w j ∈ A) (v : ℕ)
    (hv : v = enc Pl Nl K1 np nn T M (fun x => g.op.eval (g.inputs.map fun j => wf j x)))
    (hnew : v ≠ 0 ∧ v ≠ MM ∧ v ∉ A) :
    (∃ p q, g.inputs = [p, q] ∧ w p ∈ A ∧ w q ∈ A ∧ ((g.op = GateOp.and ∧ v = Nat.land (w p) (w q)) ∨
      (g.op = GateOp.or ∧ v = Nat.lor (w p) (w q)))) ∨
    (∃ p t, g.inputs = p :: t ∧ w p ∈ A ∧ g.op = GateOp.not ∧ v = Nat.xor (w p) MM) := by
  obtain ⟨n0, n1, n2⟩ := hnew
  have copy : ∀ j, v ≠ w j := by
    intro j h
    rcases hin j with q | q | q
    · exact n0 (h.trans q)
    · exact n1 (h.trans q)
    · exact n2 (h ▸ q)
  rcases hop with h | h | h
  · rw [h] at hv
    rcases hi : g.inputs with _ | ⟨p, _ | ⟨q, _ | ⟨s, t⟩⟩⟩
    · rw [hi] at hv; exact absurd (hv.trans hMM) n1
    · rw [hi] at hv
      refine absurd (hv.trans ?_) (copy p)
      rw [← hw p]; exact enc_congr _ _ _ _ _ _ _ (fun x => by simp [GateOp.eval])
    · rw [hi] at hv
      have hv' : v = Nat.land (w p) (w q) := by
        rw [hv, ← hw p, ← hw q, ← enc_and]; exact enc_congr _ _ _ _ _ _ _ (fun x => by simp [GateOp.eval])
      left
      refine ⟨p, q, rfl, ?_, ?_, Or.inl ⟨h, hv'⟩⟩
      · rcases hin p with z | z | z
        · rw [z] at hv'; exact absurd (hv'.trans (Nat.zero_and _)) n0
        · rw [z, ← hw q, ← hMM, land_MM, hw q] at hv'; exact absurd hv' (copy q)
        · exact z
      · rcases hin q with z | z | z
        · rw [z] at hv'; exact absurd (hv'.trans (Nat.and_zero _)) n0
        · rw [z, ← hw p, ← hMM, show ∀ x y, Nat.land x y = Nat.land y x from Nat.land_comm, land_MM, hw p] at hv'; exact absurd hv' (copy p)
        · exact z
    · rw [hi] at hlen; simp at hlen
  · rw [h] at hv
    rcases hi : g.inputs with _ | ⟨p, _ | ⟨q, _ | ⟨s, t⟩⟩⟩
    · rw [hi] at hv; exact absurd (hv.trans enc_false) n0
    · rw [hi] at hv
      refine absurd (hv.trans ?_) (copy p)
      rw [← hw p]; exact enc_congr _ _ _ _ _ _ _ (fun x => by simp [GateOp.eval])
    · rw [hi] at hv
      have hv' : v = Nat.lor (w p) (w q) := by
        rw [hv, ← hw p, ← hw q, ← enc_or]; exact enc_congr _ _ _ _ _ _ _ (fun x => by simp [GateOp.eval])
      left
      refine ⟨p, q, rfl, ?_, ?_, Or.inr ⟨h, hv'⟩⟩
      · rcases hin p with z | z | z
        · rw [z] at hv'; exact absurd (hv'.trans (Nat.zero_or _)) (copy q)
        · rw [z, ← hw q, ← hMM, lor_MM, hMM] at hv'; exact absurd hv' n1
        · exact z
      · rcases hin q with z | z | z
        · rw [z] at hv'; exact absurd (hv'.trans (Nat.or_zero _)) (copy p)
        · rw [z, ← hw p, ← hMM, show ∀ x y, Nat.lor x y = Nat.lor y x from Nat.lor_comm, lor_MM, hMM] at hv'; exact absurd hv' n1
        · exact z
    · rw [hi] at hlen; simp at hlen
  · have h : g.op = GateOp.not := h
    rw [h] at hv
    rcases hi : g.inputs with _ | ⟨p, t⟩
    · rw [hi] at hv
      refine absurd (hv.trans ?_) n1
      rw [← hMM]; exact enc_congr _ _ _ _ _ _ _ (fun x => by simp [GateOp.eval])
    · rw [hi] at hv
      have hv' : v = Nat.xor (w p) MM := by
        rw [hv, ← hw p, ← hMM, ← enc_not]; exact enc_congr _ _ _ _ _ _ _ (fun x => by simp [GateOp.eval])
      right
      refine ⟨p, t, rfl, ?_, h, hv'⟩
      rcases hin p with z | z | z
      · rw [z] at hv'; exact absurd (hv'.trans (Nat.zero_xor _)) n1
      · rw [z] at hv'; exact absurd (hv'.trans (Nat.xor_self _)) n0
      · exact z

variable {MM q : ℕ} {X : List ℕ} {C : Circuit}

def Cov (MM q : ℕ) (X : List ℕ) (W : ℕ → ℕ) (m i : ℕ) : Prop :=
  ∃ ts : List Tr, WRun MM q X ts ∧ ts.length ≤ m ∧ ∀ j < 7 + i, W j = 0 ∨ W j = MM ∨ W j ∈ X ++ ts.map (outW MM)

def Pos (C : Circuit) (a : List Gate) (g : Gate) (b : List Gate) : Prop := C.gates = a ++ g :: b

theorem word_gate (hMM : enc Pl Nl K1 np nn T M (fun _ => true) = MM)
    {a b : List Gate} {g : Gate} (h : C.gates = a ++ g :: b) :
    Wd Pl Nl K1 np nn T M C (7 + a.length) = enc Pl Nl K1 np nn T M (fun x => g.op.eval (g.inputs.map fun j =>
      (fun j x => if j < 7 + a.length then fnw C j x else false) j x)) := by
  unfold Wd
  apply enc_congr
  intro x
  have := gate_val C (List.ofFn x) a b g h
  rw [List.length_ofFn] at this
  exact this

theorem word_low (j m : ℕ) : enc Pl Nl K1 np nn T M ((fun j x => if j < m then fnw C j x else false) j) =
    if j < m then Wd Pl Nl K1 np nn T M C j else 0 := by
  by_cases h : j < m
  · rw [if_pos h]; exact enc_congr _ _ _ _ _ _ _ (fun x => if_pos h)
  · rw [if_neg h, ← enc_false (Pl := Pl) (Nl := Nl) (K1 := K1) (np := np) (nn := nn) (T := T) (M := M)]
    exact enc_congr _ _ _ _ _ _ _ (fun x => if_neg h)

theorem cov_step (hMM : enc Pl Nl K1 np nn T M (fun _ => true) = MM)
    (hok : FanInTwo C) (hq : ∀ g ∈ C.gates, g.op = GateOp.not → 2 ≤ q) (hq1 : 1 ≤ q)
    {a b : List Gate} {g : Gate} (h : C.gates = a ++ g :: b) {m : ℕ}
    (hc : Cov MM q X (Wd Pl Nl K1 np nn T M C) m a.length) :
    Cov MM q X (Wd Pl Nl K1 np nn T M C) (m + 1) (a.length + 1) := by
  obtain ⟨ts, hr, hl, hW⟩ := hc
  have hg : g ∈ C.gates := by rw [h]; simp
  by_cases hnew : Wd Pl Nl K1 np nn T M C (7 + a.length) = 0 ∨ Wd Pl Nl K1 np nn T M C (7 + a.length) = MM ∨
      Wd Pl Nl K1 np nn T M C (7 + a.length) ∈ X ++ ts.map (outW MM)
  · refine ⟨ts, hr, by omega, ?_⟩
    intro j hj
    by_cases e : j = 7 + a.length
    · rw [e]; exact hnew
    · exact hW j (by omega)
  · push Not at hnew
    have key : ∃ t : Tr, t.1 ≤ q ∧ t.2.1 ∈ X ++ ts.map (outW MM) ∧ t.2.2 ∈ X ++ ts.map (outW MM) ∧ (2 ≤ t.1 → t.2.2 = t.2.1) ∧
        outW MM t = Wd Pl Nl K1 np nn T M C (7 + a.length) := by
      rcases gate_form hMM (A := X ++ ts.map (outW MM)) g (hok g hg).1 (hok g hg).2 _ _ (fun j => word_low j (7 + a.length)) (by
        intro j
        by_cases hj : j < 7 + a.length
        · rw [if_pos hj]; exact hW j hj
        · rw [if_neg hj]; exact Or.inl rfl) _ (word_gate hMM h) hnew with ⟨p, p', _, h1, h2, h3⟩ | ⟨p, t, _, h1, h2, h3⟩
      · rcases h3 with ⟨_, h3⟩ | ⟨_, h3⟩
        · exact ⟨(0, _, _), by simp, h1, h2, by simp, by rw [h3]; rfl⟩
        · exact ⟨(1, _, _), hq1, h1, h2, by simp, by rw [h3]; rfl⟩
      · exact ⟨(2, _, _), hq g hg h2, h1, h1, by simp, by rw [h3]; rfl⟩
    obtain ⟨t, t1, t2, t3, t4, t5⟩ := key
    refine ⟨ts ++ [t], hr.join ⟨t1, t2, t3, t4, trivial⟩, by simp; omega, ?_⟩
    intro j hj
    by_cases e : j = 7 + a.length
    · rw [e, ← t5]; simp
    · rcases hW j (by omega) with q | q | q
      · exact Or.inl q
      · exact Or.inr (Or.inl q)
      · refine Or.inr (Or.inr ?_)
        simp only [List.map_append, List.mem_append] at q ⊢
        tauto

theorem cov_all (hMM : enc Pl Nl K1 np nn T M (fun _ => true) = MM)
    (hok : FanInTwo C) (hq : ∀ g ∈ C.gates, g.op = GateOp.not → 2 ≤ q) (hq1 : 1 ≤ q) : ∀ (b a c : List Gate),
    C.gates = a ++ (b ++ c) → ∀ m, Cov MM q X (Wd Pl Nl K1 np nn T M C) m a.length →
    Cov MM q X (Wd Pl Nl K1 np nn T M C) (m + b.length) (a.length + b.length) := by
  intro b
  induction b with
  | nil => intro a c _ m h; exact h
  | cons g b ih =>
    intro a c h m hc
    have hh : C.gates = a ++ g :: (b ++ c) := h
    have := ih (a ++ [g]) c (hh.trans (by simp)) (m + 1) (by
      rw [List.length_append]; exact cov_step hMM hok hq hq1 hh hc)
    rw [List.length_append] at this
    rw [List.length_cons, show m + (b.length + 1) = m + 1 + b.length by omega,
      show a.length + (b.length + 1) = a.length + [g].length + b.length by simp; omega]
    exact this

theorem wd_high {j : ℕ} (h : 7 + C.gates.length ≤ j) : Wd Pl Nl K1 np nn T M C j = 0 := by
  rw [← enc_false (Pl := Pl) (Nl := Nl) (K1 := K1) (np := np) (nn := nn) (T := T) (M := M)]
  unfold Wd
  apply enc_congr
  intro x
  exact wire_out C _ j (by rw [List.length_ofFn]; exact h)

theorem cov_final (hok : FanInTwo C) (hM0 : M ≠ 0) (hMM' : M ≠ MM)
    (hF : Wd Pl Nl K1 np nn T M C C.output = M) {m : ℕ}
    (hc : Cov MM q X (Wd Pl Nl K1 np nn T M C) m C.gates.length) : ∃ m' ≤ m, Rch MM q M X m' := by
  obtain ⟨ts, hr, hl, hW⟩ := hc
  refine ⟨ts.length, hl, ts, hr, rfl, ?_⟩
  by_cases ho : C.output < 7 + C.gates.length
  · have := hW _ ho
    rw [hF] at this
    rcases this with h | h | h
    · exact absurd h hM0
    · exact absurd h hMM'
    · exact h
  · rw [wd_high (by omega)] at hF
    exact absurd hF.symm hM0

theorem cov_zero (hX : ∀ j < 7, Wd Pl Nl K1 np nn T M C j ∈ X) : Cov MM q X (Wd Pl Nl K1 np nn T M C) 0 0 :=
  ⟨[], trivial, by simp, fun j hj => Or.inr (Or.inr (by simpa using hX j (by simpa using hj)))⟩

-- a circuit of least size has only new words
theorem all_new (hMM : enc Pl Nl K1 np nn T M (fun _ => true) = MM)
    (hok : FanInTwo C) (hq : ∀ g ∈ C.gates, g.op = GateOp.not → 2 ≤ q) (hq1 : 1 ≤ q)
    (hX : ∀ j < 7, Wd Pl Nl K1 np nn T M C j ∈ X) (hM0 : M ≠ 0) (hMM' : M ≠ MM)
    (hF : Wd Pl Nl K1 np nn T M C C.output = M)
    (hl : ∀ m < C.gates.length, ¬ Rch MM q M X m)
    {a b : List Gate} {g : Gate} (h : C.gates = a ++ g :: b) :
    Wd Pl Nl K1 np nn T M C (7 + a.length) ≠ 0 ∧ Wd Pl Nl K1 np nn T M C (7 + a.length) ≠ MM ∧
    ∀ j < 7 + a.length, Wd Pl Nl K1 np nn T M C j ≠ Wd Pl Nl K1 np nn T M C (7 + a.length) := by
  by_contra hcon
  have c1 := cov_all hMM hok hq hq1 a [] (g :: b) (by simpa using h) 0 (cov_zero (MM := MM) (q := q) hX)
  simp only [List.length_nil, Nat.zero_add] at c1
  have c2 : Cov MM q X (Wd Pl Nl K1 np nn T M C) a.length (a ++ [g]).length := by
    obtain ⟨ts, hr, hlen, hW⟩ := c1
    refine ⟨ts, hr, hlen, ?_⟩
    intro j hj
    rw [List.length_append, List.length_singleton] at hj
    by_cases e : j = 7 + a.length
    · rw [e]
      by_contra hno
      push Not at hno
      apply hcon
      refine ⟨hno.1, hno.2.1, ?_⟩
      intro j hj heq
      rcases hW j hj with q | q | q
      · exact hno.1 (heq ▸ q)
      · exact hno.2.1 (heq ▸ q)
      · exact hno.2.2 (heq ▸ q)
    · exact hW j (by omega)
  have c3 := cov_all hMM hok hq hq1 b (a ++ [g]) [] (by rw [h]; simp) a.length c2
  have e : (a ++ [g]).length + b.length = C.gates.length := by rw [h]; simp; omega
  rw [e] at c3
  obtain ⟨m', hm', hR⟩ := cov_final hok hM0 hMM' hF c3
  refine hl m' ?_ hR
  rw [h]; simp; omega

theorem shape (hMM : enc Pl Nl K1 np nn T M (fun _ => true) = MM)
    (hok : FanInTwo C) (hq : ∀ g ∈ C.gates, g.op = GateOp.not → 2 ≤ q) (hq1 : 1 ≤ q)
    (hX : ∀ j < 7, Wd Pl Nl K1 np nn T M C j ∈ X) (hX0 : ∀ z ∈ X, z ≠ 0) (hM0 : M ≠ 0) (hMM' : M ≠ MM)
    (hF : Wd Pl Nl K1 np nn T M C C.output = M)
    (hl : ∀ m < C.gates.length, ¬ Rch MM q M X m)
    {a b : List Gate} {g : Gate} (h : C.gates = a ++ g :: b) :
    (∃ p p', g.inputs = [p, p'] ∧ p < 7 + a.length ∧ p' < 7 + a.length ∧
      ((g.op = GateOp.and ∧ Wd Pl Nl K1 np nn T M C (7 + a.length) = Nat.land (Wd Pl Nl K1 np nn T M C p) (Wd Pl Nl K1 np nn T M C p')) ∨
      (g.op = GateOp.or ∧ Wd Pl Nl K1 np nn T M C (7 + a.length) = Nat.lor (Wd Pl Nl K1 np nn T M C p) (Wd Pl Nl K1 np nn T M C p')))) ∨
    (∃ p t, g.inputs = p :: t ∧ p < 7 + a.length ∧ g.op = GateOp.not ∧
      Wd Pl Nl K1 np nn T M C (7 + a.length) = Nat.xor (Wd Pl Nl K1 np nn T M C p) MM) := by
  have hg : g ∈ C.gates := by rw [h]; simp
  obtain ⟨n0, n1, n2⟩ := all_new hMM hok hq hq1 hX hM0 hMM' hF hl h
  have nz : ∀ j < 7 + a.length, Wd Pl Nl K1 np nn T M C j ≠ 0 := by
    intro j hj
    by_cases h7 : j < 7
    · exact hX0 _ (hX j h7)
    · have hi : j - 7 < C.gates.length := by rw [h]; simp; omega
      have e : C.gates = C.gates.take (j - 7) ++ C.gates[j - 7] :: C.gates.drop (j - 7 + 1) := by simp
      have := (all_new hMM hok hq hq1 hX hM0 hMM' hF hl e).1
      rw [List.length_take, min_eq_left (by omega), show 7 + (j - 7) = j by omega] at this
      exact this
  have inA : ∀ p, (if p < 7 + a.length then Wd Pl Nl K1 np nn T M C p else 0) ∈
      (List.range (7 + a.length)).map (Wd Pl Nl K1 np nn T M C) → p < 7 + a.length := by
    intro p hp
    by_contra hn
    rw [if_neg hn] at hp
    obtain ⟨j, hj, hj2⟩ := List.mem_map.1 hp
    exact nz j (List.mem_range.1 hj) hj2
  rcases gate_form hMM (A := (List.range (7 + a.length)).map (Wd Pl Nl K1 np nn T M C)) g (hok g hg).1 (hok g hg).2 _ _
    (fun j => word_low j (7 + a.length)) (by
      intro j
      by_cases hj : j < 7 + a.length
      · rw [if_pos hj]; exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_range.2 hj)))
      · rw [if_neg hj]; exact Or.inl rfl) _ (word_gate hMM h) ⟨n0, n1, by
        intro hm
        obtain ⟨j, hj, hj2⟩ := List.mem_map.1 hm
        exact n2 j (List.mem_range.1 hj) hj2⟩ with ⟨p, p', e, h1, h2, h3⟩ | ⟨p, t, e, h1, h2, h3⟩
  · left
    refine ⟨p, p', e, inA p h1, inA p' h2, ?_⟩
    rw [if_pos (inA p h1), if_pos (inA p' h2)] at h3
    exact h3
  · right
    refine ⟨p, t, e, inA p h1, h2, ?_⟩
    rw [if_pos (inA p h1)] at h3
    exact h3

theorem trip_out (hMM : enc Pl Nl K1 np nn T M (fun _ => true) = MM)
    (hok : FanInTwo C) (hq : ∀ g ∈ C.gates, g.op = GateOp.not → 2 ≤ q) (hq1 : 1 ≤ q)
    (hX : ∀ j < 7, Wd Pl Nl K1 np nn T M C j ∈ X) (hX0 : ∀ z ∈ X, z ≠ 0) (hM0 : M ≠ 0) (hMM' : M ≠ MM)
    (hF : Wd Pl Nl K1 np nn T M C C.output = M)
    (hl : ∀ m < C.gates.length, ¬ Rch MM q M X m)
    {a b : List Gate} {g : Gate} (h : C.gates = a ++ g :: b) :
    outW MM (trip (Wd Pl Nl K1 np nn T M C) g) = Wd Pl Nl K1 np nn T M C (7 + a.length) := by
  rcases shape hMM hok hq hq1 hX hX0 hM0 hMM' hF hl h with ⟨p, p', e, _, _, ⟨o, w⟩ | ⟨o, w⟩⟩ | ⟨p, t, e, _, o, w⟩
  · rw [w]; unfold trip; rw [o, e]; rfl
  · rw [w]; unfold trip; rw [o, e]; rfl
  · rw [w]; unfold trip; rw [o, e]; rfl

theorem exact_run (hMM : enc Pl Nl K1 np nn T M (fun _ => true) = MM)
    (hok : FanInTwo C) (hq : ∀ g ∈ C.gates, g.op = GateOp.not → 2 ≤ q) (hq1 : 1 ≤ q)
    (hX : ∀ j < 7, Wd Pl Nl K1 np nn T M C j ∈ X) (hX0 : ∀ z ∈ X, z ≠ 0) (hM0 : M ≠ 0) (hMM' : M ≠ MM)
    (hF : Wd Pl Nl K1 np nn T M C C.output = M)
    (hl : ∀ m < C.gates.length, ¬ Rch MM q M X m) : ∀ (b a : List Gate), C.gates = a ++ b →
    WRun MM q ((List.range (7 + a.length)).map (Wd Pl Nl K1 np nn T M C)) (b.map (trip (Wd Pl Nl K1 np nn T M C))) ∧
    (b.map (trip (Wd Pl Nl K1 np nn T M C))).map (outW MM) =
      (List.range b.length).map (fun i => Wd Pl Nl K1 np nn T M C (7 + a.length + i)) := by
  intro b
  induction b with
  | nil => intro a _; exact ⟨trivial, rfl⟩
  | cons g b ih =>
    intro a h
    obtain ⟨i1, i2⟩ := ih (a ++ [g]) (by rw [h]; simp)
    have ho := trip_out hMM hok hq hq1 hX hX0 hM0 hMM' hF hl h
    have memr : ∀ p, p < 7 + a.length → Wd Pl Nl K1 np nn T M C p ∈ (List.range (7 + a.length)).map (Wd Pl Nl K1 np nn T M C) :=
      fun p hp => List.mem_map_of_mem (List.mem_range.2 hp)
    have hg : g ∈ C.gates := by rw [h]; simp
    constructor
    · rw [List.map_cons]
      have hs : (trip (Wd Pl Nl K1 np nn T M C) g).1 ≤ q ∧
          (trip (Wd Pl Nl K1 np nn T M C) g).2.1 ∈ (List.range (7 + a.length)).map (Wd Pl Nl K1 np nn T M C) ∧
          (trip (Wd Pl Nl K1 np nn T M C) g).2.2 ∈ (List.range (7 + a.length)).map (Wd Pl Nl K1 np nn T M C) ∧
          (2 ≤ (trip (Wd Pl Nl K1 np nn T M C) g).1 → (trip (Wd Pl Nl K1 np nn T M C) g).2.2 = (trip (Wd Pl Nl K1 np nn T M C) g).2.1) := by
        rcases shape hMM hok hq hq1 hX hX0 hM0 hMM' hF hl h with ⟨p, p', e, l1, l2, ⟨o, w⟩ | ⟨o, w⟩⟩ | ⟨p, t, e, l1, o, w⟩
        · unfold trip; rw [o, e]; exact ⟨Nat.zero_le _, memr p l1, memr p' l2, by simp⟩
        · unfold trip; rw [o, e]; exact ⟨hq1, memr p l1, memr p' l2, by simp⟩
        · unfold trip; rw [o, e]; exact ⟨hq g hg o, memr p l1, memr p l1, by simp⟩
      refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, i1.mono ?_⟩
      intro z hz
      rw [List.length_append, List.length_singleton, ← Nat.add_assoc, List.range_succ, List.map_append] at hz
      rw [ho]
      simp only [List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | hz
      · exact List.mem_cons_of_mem _ hz
      · rw [hz]; exact List.mem_cons_self
    · rw [List.map_cons, List.map_cons, i2, ho, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [List.length_append, List.length_singleton, Function.comp_apply]
      congr 1; omega

end Circ

def ff : (Fin 7 → Bool) → Bool := fun x1 => [(1 : ℕ), (12 : ℕ), (4 : ℕ), (15 : ℕ), (26 : ℕ), (35 : ℕ), (46 : ℕ), (36 : ℕ)].any fun (x2 : ℕ) => x1 (Fin.ofNat (7 : ℕ) (x2 / (10 : ℕ))) && x1 (Fin.ofNat (7 : ℕ) (x2 % (10 : ℕ)))

section Final
variable {Pl Nl : List ℕ} {K1 np nn T M G P MM Xt : ℕ} {X : List ℕ}

-- no run shorter than eleven
theorem noRch (hM : M < 2 ^ T) {p0 : ℕ} (h0 : M.testBit p0 = true)
    (hMM : enc Pl Nl K1 np nn T M (fun _ => true) = MM)
    (hX : X.Nodup) (hX7 : X.length = 7) (hXe : ∀ z ∈ X, IsEnc Pl Nl K1 np nn T M z) {q : ℕ} (hq : q ≤ 2)
    {kk : ℕ} (hkk : kk = 0 → q ≤ 1) (hdep : depChk T M kk X = true)
    (hC : CtxC M G P (xr Pl K1 np nn) (yr Nl K1 np nn))
    (hs : ∀ n k, n < 11 → (k = 0 ∨ 2 ≤ q) → 7 + k ≤ n + 1 →
      nh T M G P (Sr T M G P MM Xt (fun _ => false) n) k 99 (n + 1 - 7 - k) [] [] X = true) :
    ∀ m, m < 11 → ¬ Rch MM q M X m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm ⟨ts, hr, hn, hF⟩
    have hl : ∀ m' < m, ¬ Rch MM q M X m' := fun m' h => ih m' h (by omega)
    have H := run_inv (Xt := Xt) (b := 99) hM h0 hMM hX hXe hq hkk hdep hl hr hn hF (by
      refine le_trans List.countP_le_length ?_
      rw [List.length_map]; omega)
    have hrest : (ts.map (outW MM)).length = m := by rw [List.length_map]; exact hn
    have hsz := Inv.size m hrest H
    rw [hrest, hX7] at hsz
    have hFc : CtxF (vl Pl Nl K1 np nn T M p0) M M (xr Pl K1 np nn) (yr Nl K1 np nn) := by
      intro p hp
      have hsem := H.2.2.1 M hF
      obtain ⟨a, b⟩ := hsem p hp
      rw [← a, ← b]
      exact ⟨hp, Nat.testBit_lt_two_pow (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by omega) (by omega)))⟩
    have hk : cN (fun w => (tro MM ts w).1) (ts.map (outW MM)) = 0 ∨ 2 ≤ q := by
      by_contra hcon
      push Not at hcon
      apply hcon.1
      unfold cN
      rw [List.countP_eq_zero]
      intro w hw
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hw
      have hnd := least_nodup hX hl hr hn hF
      show ¬ Nat.beq (tro MM ts (outW MM t)).1 2 = true
      rw [tro_eq (List.nodup_append.1 hnd).2.1 ht]
      have := (run_irr hr hnd t ht).2.2.1
      simp only [Nat.beq_eq]
      omega
    exact search_false (ι := Unit) (by intro h; rw [h] at hX7; simp at hX7)
      (Sr_good (ι := Unit) (ck := fun _ _ => false) (fun _ _ _ h => by have := h (); simp at this) hFc hC m) hFc hC H hrest (by omega)
      (fun _ => hs m _ hm hk hsz)

variable {C : Circuit} {q : ℕ}

-- the run of a circuit of least size, as a search state
theorem circ_inv (hM : M < 2 ^ T) {p0 : ℕ} (h0 : M.testBit p0 = true)
    (hMM : enc Pl Nl K1 np nn T M (fun _ => true) = MM)
    (hX : X.Nodup) (hXe : ∀ z ∈ X, IsEnc Pl Nl K1 np nn T M z) (hX0 : ∀ z ∈ X, z ≠ 0) (hq2 : q ≤ 2)
    {kk : ℕ} (hkk : kk = 0 → q ≤ 1) (hdep : depChk T M kk X = true) (hMM' : M ≠ MM)
    (hok : FanInTwo C) (h11 : C.gates.length = 11) (hq : ∀ g ∈ C.gates, g.op = GateOp.not → 2 ≤ q) (hq1 : 1 ≤ q)
    (hW : (List.range 7).map (Wd Pl Nl K1 np nn T M C) = X)
    (hF : Wd Pl Nl K1 np nn T M C C.output = M)
    (hl : ∀ m < 11, ¬ Rch MM q M X m) :
    let W := Wd Pl Nl K1 np nn T M C
    let ts := C.gates.map (trip W)
    WRun MM q X ts ∧ ts.length = 11 ∧ ts.map (outW MM) = (List.range 11).map (fun i => W (7 + i)) ∧
    M ∈ X ++ ts.map (outW MM) ∧ (X ++ ts.map (outW MM)).Nodup ∧ ((List.range 18).map W).Nodup ∧ C.output < 18 ∧
    (∀ (b : ℕ), cO (fun w => (tro MM ts w).1) (fun w => (tro MM ts w).2.1) (fun w => (tro MM ts w).2.2) Xt (ts.map (outW MM)) ≤ b →
      Inv (vl Pl Nl K1 np nn T M p0) (fun w => (tro MM ts w).1) (fun w => (tro MM ts w).2.1) (fun w => (tro MM ts w).2.2)
        M T M MM Xt (xr Pl K1 np nn) (yr Nl K1 np nn) X (ts.map (outW MM)) (cN (fun w => (tro MM ts w).1) (ts.map (outW MM))) b) ∧
    CtxF (vl Pl Nl K1 np nn T M p0) M M (xr Pl K1 np nn) (yr Nl K1 np nn) := by
  intro W ts
  have hM0 : M ≠ 0 := by rintro rfl; simp at h0
  have hX' : ∀ j < 7, W j ∈ X := fun j hj => by rw [← hW]; exact List.mem_map_of_mem (List.mem_range.2 hj)
  have hl' : ∀ m < C.gates.length, ¬ Rch MM q M X m := by rw [h11]; exact hl
  obtain ⟨e1, e2⟩ := exact_run hMM hok hq hq1 hX' hX0 hM0 hMM' hF hl' C.gates [] rfl
  simp only [List.length_nil, Nat.add_zero] at e1 e2
  rw [hW] at e1
  rw [h11] at e2
  have hlen : ts.length = 11 := by rw [List.length_map]; exact h11
  have hsplit : X ++ ts.map (outW MM) = (List.range 18).map W := by
    rw [e2, ← hW, show (18 : ℕ) = 7 + 11 from rfl, List.range_add, List.map_append, List.map_map]
    rfl
  have ho : C.output < 18 := by
    by_contra hcon
    rw [wd_high (by omega)] at hF
    exact hM0 hF.symm
  have hFin : M ∈ X ++ ts.map (outW MM) := by
    rw [hsplit, ← hF]; exact List.mem_map_of_mem (List.mem_range.2 ho)
  have hnd := least_nodup hX hl e1 hlen hFin
  have hI : ∀ (b : ℕ), cO (fun w => (tro MM ts w).1) (fun w => (tro MM ts w).2.1) (fun w => (tro MM ts w).2.2) Xt (ts.map (outW MM)) ≤ b →
      Inv (vl Pl Nl K1 np nn T M p0) (fun w => (tro MM ts w).1) (fun w => (tro MM ts w).2.1) (fun w => (tro MM ts w).2.2)
        M T M MM Xt (xr Pl K1 np nn) (yr Nl K1 np nn) X (ts.map (outW MM)) (cN (fun w => (tro MM ts w).1) (ts.map (outW MM))) b :=
    fun b hb => run_inv hM h0 hMM hX hXe hq2 hkk hdep hl e1 hlen hFin hb
  refine ⟨e1, hlen, e2, hFin, hnd, hsplit ▸ hnd, ho, hI, ?_⟩
  intro p hp
  have hsem := (hI _ (le_refl _)).2.2.1 M hFin
  obtain ⟨a, b⟩ := hsem p hp
  rw [← a, ← b]
  exact ⟨hp, Nat.testBit_lt_two_pow (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by omega) (by omega)))⟩

theorem fnw_in (C : Circuit) (j : Fin 7) (x : Fin 7 → Bool) : fnw C j x = x j := by
  unfold fnw
  rw [wire_in C _ _ (by rw [List.length_ofFn]; exact j.isLt)]
  have : (j : ℕ) < (List.ofFn x).length := by rw [List.length_ofFn]; exact j.isLt
  rw [List.getD_eq_getElem _ _ this, List.getElem_ofFn]

theorem wd_in (C : Circuit) (j : Fin 7) : Wd Pl Nl K1 np nn T M C j = enc Pl Nl K1 np nn T M (fun x => x j) :=
  enc_congr _ _ _ _ _ _ _ (fun x => fnw_in C j x)

theorem wd_inputs (C : Circuit) (h : (List.finRange 7).map (fun j => enc Pl Nl K1 np nn T M (fun x => x j)) = X) :
    (List.range 7).map (Wd Pl Nl K1 np nn T M C) = X := by
  rw [← h]
  rw [show List.range 7 = (List.finRange 7).map Fin.val from by decide, List.map_map]
  apply List.map_congr_left
  intro j _
  exact wd_in C j

theorem isEnc_inputs (h : (List.finRange 7).map (fun j => enc Pl Nl K1 np nn T M (fun x => x j)) = X) :
    ∀ z ∈ X, IsEnc Pl Nl K1 np nn T M z := by
  intro z hz
  rw [← h] at hz
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hz
  exact ⟨_, rfl⟩

end Final


def PlB : List ℕ := [3, 6, 17, 34, 40, 68, 72, 80, 11, 21, 22, 41, 44, 49, 50, 56, 67, 69, 74, 82, 98, 100]
def NlB : List ℕ := [13, 26, 28, 37, 52, 66, 97, 5, 9, 10, 18, 20, 33, 36, 48, 65, 96]
def MB : ℕ := 406983254271880875117262964573394121945345224839295586984138265000598091335119852269132205883844193548103455379245501353304124959663940661583480527001959727165258752520256350295766406228964992486513694544321339814928776264773421640843263
def GB : ℕ := 406983351304273211074125193473634417745177031302783045876733049912004110546915312711511373324109211083601855972491954755813160398504927146078061959854831049945966537947763004985371079844254492954033792776953880153539332626520091700363264
def QB : ℕ := 161390617380431786853494948250188242145606612051826469551916209783790476376052574664352834580008614464743948248296718336
def MMB : ℕ := 331270778006019687843840408661188412953266972544587950823996428196708646572808332248334042151785307666673142379401382209767272334361875732790654177232796889260810584372845807131356557104417313927400229514558218893867578063726525106047004027913540846869560720043795718784680149790210046199699900320652095728440135117462617854875265656181958254528101907992793118617837321224702393357777319871432320634185953506832219874386671152214393420522230895598696974744331178533401264127
def XB : List ℕ := [39490549387391280271079980924959993209588266425375809847917835959968400450199413821228153798879349158771579823905168314803339256473411306867718822324223738699668629454437856276008789923729814935357537631331978245858260169659816184561737865651276604925062769088537921945168395183141648774939223478856613316247209617509376869211448293508414401849059957143468441121415701830145918189219801181462101854310538121852258252769200006070566896470609678714941887730316531073023, 950700508150817133186893746803502049161811800169905768338323767598815027763426593209159045644669913918289045874984498448401354629220831010295809724608668592555388390966466137230548808667829350193792472182365425083493851111089448502309406577545122412451052343706499531653304129863607743693767132529562686769105669630941317980518436398867894083588057386522788312054826009058551776797024328336789707236882123177755220265274275432103935, 561194459967734949621459592479225970149978902814447092962234796594903960801352592696342081455187558180168148706565846128993164835183863546326744281954928616144859164301085011091021053423046142584964325722950226850141806783744034673572148983139875970043927135966739651515366513482251780283794091928430588497317099929601916345554550339381781394425548805168123769782901280508211127735792387880512845776853314880643461642137183248214541491049732265534554112, 113332332152225629471170156813085320743862666922665407559883400422861917424542964519447574820651671983947466788194332422318044611330597647705221440124179323914727917579946897137891049418495669052744393604029441774039660042334348979565444822355870134923625365378417441280257138391444272240418646059186447664607298581896192071508395723878498871615227498920907408660794876080235374981042754550288405070963659675618159929336004608, 4707640336440954240689275375954514282603964974505001394063465692253269976359957687119883036937471276343357459487171609876682355331862099108285717294803678366482671806526009176850353227167755036631130196470509769503259395592822327625913968842927852656048814909614811513547319336278425426073825810159074154655695299952846138072336465525066188670668957463212334412110195280400238558988989245723137466719167570023842048292262821705353063393857064353519352456151040, 331270738515470300452560137648107072890806956416732597025283830141407244720785120209836311158070640622987870215272001802927376752859237461621782886211247238374686006367761050630111992593256118204681339319050128071996192841330238674108859193631127403399880730766479209299980609360625658644107618730084291213652322898286246270871527603902805771377021965453536203842469844941799740681555433678616028663256678759531555117891508555615826476937902936290147078822543741633144291328, 331270778006014980202942773180080403830735414276793566162489281906747796231330115817505577873629850150150946656776095007550891942157228151009177355444192898473166705111003711983129846054675712606224078430380724591754171145610114758453490569807228285438901107391451183684235454448387310284951880490891626089051486956519311351586844850593835164426390857806093507917945525257174290639595614295788711987099374572057505925817350189297819193413372251261223083045627367762151079936]
abbrev xrB : ℕ → Fin 7 → Bool := xr PlB 396 22 17
abbrev yrB : ℕ → Fin 7 → Bool := yr NlB 396 22 17
abbrev layB (h : (Fin 7 → Bool) → Bool) : ℕ := enc PlB NlB 396 22 17 787 MB h
set_option maxRecDepth 100000 in
theorem eMB : layB (fun _ => true) = MMB := by decide +kernel
set_option maxRecDepth 100000 in
theorem eFB : layB ff = MB := by decide +kernel
set_option maxRecDepth 100000 in
theorem eXB : (List.finRange 7).map (fun j => layB (fun x => x j)) = XB := by decide +kernel
set_option maxRecDepth 100000 in
theorem eCB : chkC 396 22 17 787 MB GB = true := by decide +kernel
theorem eLB : MB < 2 ^ 787 := by decide +kernel
theorem eGB : GB < 2 ^ 787 := by decide +kernel
theorem eQB : QB = 2 ^ 396 := by decide +kernel
theorem e0B : MB.testBit 0 = true := by decide +kernel
theorem eDB : XB.Nodup := by decide +kernel
theorem eWB : XB.length = 7 := by decide +kernel
theorem eZB : ∀ z ∈ XB, z ≠ 0 := by decide +kernel
theorem eNB : MB ≠ MMB := by decide +kernel
set_option maxRecDepth 100000 in
theorem eHB : depChk 787 MB 1 XB = true := by decide +kernel
theorem eKB : CtxC MB GB QB xrB yrB := by
  rw [eQB]; exact ctxC_of eCB eGB

def sB (n k : ℕ) : Bool := nh 787 MB GB QB (Sr 787 MB GB QB MMB 0 (fun _ => false) n) k 99 (n + 1 - 7 - k) [] [] XB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallB (n k : ℕ) (h1 : n < 11) (h2 : 7 + k ≤ n + 1) : sB n k = true := by
  have hk : k < 5 := by omega
  have hn : 6 ≤ n := by omega
  interval_cases n
  · have hk : k < 1 := by omega
    interval_cases k
    · decide +kernel
  · have hk : k < 2 := by omega
    interval_cases k
    · decide +kernel
    · decide +kernel
  · have hk : k < 3 := by omega
    interval_cases k
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · have hk : k < 4 := by omega
    interval_cases k
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · have hk : k < 5 := by omega
    interval_cases k
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

theorem noRchB : ∀ m, m < 11 → ¬ Rch MMB 2 MB XB m :=
  noRch (Xt := 0) eLB e0B eMB eDB eWB (isEnc_inputs eXB) (le_refl _) (kk := 1) (fun h => absurd h (by omega)) eHB eKB
    (by
      intro n k hn _ hs
      exact smallB n k hn hs)
end ThetaCert

open PEqualNP.MetaComplexity
open Maj.EdgeFn Maj.Helpers.Readers

abbrev Fn10 := (Fin 10 → Bool) → Bool

def theta (x : Fin 10 → Bool) : Bool :=
  (x 0 && x 5) || (x 0 && x 8) || (x 1 && x 4) || (x 1 && x 8) ||
  (x 4 && x 6) || (x 5 && x 6) || (x 6 && x 9) || (x 8 && x 9)

def core (x : Fin 10 → Bool) : Bool := theta x || (x 7 && x 9)

def goalFun (x : Fin 10 → Bool) : Bool :=
  core x || (x 7 && (x 2 || x 3)) || (x 2 && x 3)

def special : Finset (Fin 10) := {2, 3}
def zero : Fin 10 → Bool := fun _ => false
def point (a : Fin 10) (i : Fin 10) : Bool := decide (i = a)
def edge05 (i : Fin 10) : Bool := decide (i = 0 ∨ i = 5)

theorem core_zero (x : Fin 10 → Bool) : core (zeroOn special x) = core x := by
  simp [core, theta, zeroOn, special]

theorem core_update2 (x : Fin 10 → Bool) (b : Bool) : core (Function.update x 2 b) = core x := by
  simp [core, theta, Function.update_apply]

theorem core_update3 (x : Fin 10 → Bool) (b : Bool) : core (Function.update x 3 b) = core x := by
  simp [core, theta, Function.update_apply]

theorem deep_goal : DeepHyp goalFun special := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy b
    simp [special] at hy
    rcases hy with rfl | rfl <;> cases b <;> exact ⟨zero, edge05, by decide⟩
  · intro y hy z hz hne
    simp [special] at hy hz
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · exact (hne rfl).elim
    · rintro ⟨a, b, h⟩
      have h0 := h zero
      have h1 := h (point 7)
      cases a <;> cases b <;> simp [goalFun, core, theta, set2, Function.update_apply, zero, point] at h0 h1
    · rintro ⟨a, b, h⟩
      have h0 := h zero
      have h1 := h (point 7)
      cases a <;> cases b <;> simp [goalFun, core, theta, set2, Function.update_apply, zero, point] at h0 h1
    · exact (hne rfl).elim
  · intro y hy x hx
    have hc : core x = false := by
      have hz : core (zeroOn special x) = false := by simpa [goalFun, zeroOn, special] using hx
      exact (core_zero x).symm.trans hz
    simp [special] at hy
    rcases hy with rfl | rfl
    · let x' := Function.update (Function.update x 2 false) 3 (!x 7)
      refine ⟨x', ?_, ?_, ?_, ?_⟩
      · intro i hi
        simp [special] at hi
        simp [x', Function.update_of_ne hi.1, Function.update_of_ne hi.2]
      · simp [x']
      · simp [goalFun, core_update2, core_update3, x', hc]
      · cases h7 : x 7 <;> simp [goalFun, core_update2, core_update3, x', hc, h7]
    · let x' := Function.update (Function.update x 3 false) 2 (!x 7)
      refine ⟨x', ?_, ?_, ?_, ?_⟩
      · intro i hi
        simp [special] at hi
        simp [x', Function.update_of_ne hi.1, Function.update_of_ne hi.2]
      · simp [x']
      · simp [goalFun, core_update2, core_update3, x', hc]
      · cases h7 : x 7 <;> simp [goalFun, core_update2, core_update3, x', hc, h7]
  · intro x hx
    have hc : core x = true := by
      have hz : core (zeroOn special x) = true := by simpa [goalFun, zeroOn, special] using hx
      exact (core_zero x).symm.trans hz
    simp [goalFun, hc]
  · decide

def Lower (f : Fn10) (k : ℕ) : Prop := ∀ s, HasCircuitSize 10 f s → k ≤ s

def fixed (f : Fn10) (p : Fin 10) (b : Bool) : Fn10 := fun x => f (Function.update x p b)

def uses (f : Fn10) (p : Fin 10) (x : Fin 10 → Bool) : Prop :=
  fixed f p (!x p) x ≠ f x

def varies (f : Fn10) : Prop := f zero ≠ f edge05

theorem lowerOne {f : Fn10} {p : Fin 10} {b : Bool} {k : ℕ} {x : Fin 10 → Bool}
    (hk : 0 < k) (hd : uses f p x) (hn : varies (fixed f p b))
    (hl : Lower (fixed f p b) k) : Lower f (k + 1) := by
  intro t h
  have hnc : ∃ u v, fixed f p b u ≠ fixed f p b v := ⟨zero, edge05, hn⟩
  cases t with
  | zero =>
      obtain ⟨C, hfan, hsize, heval⟩ := h
      have h' : HasCircuitSize 10 f 1 := ⟨C, hfan, by omega, heval⟩
      have h0 := hl 0 (Maj.Helpers.Forest.one_gate_at 9 f p b 0 ⟨x, hd⟩ hnc h')
      omega
  | succ t =>
      have h0 := hl t (Maj.Helpers.Forest.one_gate_at 9 f p b t ⟨x, hd⟩ hnc h)
      omega

theorem lowerTwo {f : Fn10} {p : Fin 10} {k : ℕ} {x : Fin 10 → Bool}
    (hd : uses f p x) (hn : ∀ b, varies (fixed f p b))
    (hl : ∀ b, Lower (fixed f p b) k) : Lower f (k + 2) := by
  intro t h
  obtain ⟨b, s, hs, hc⟩ :=
    Maj.Helpers.PermInputs.gate_elim_at 9 f p t ⟨x, hd⟩ (fun b => ⟨zero, edge05, hn b⟩) h
  have h0 := hl b s hc
  omega

namespace ThetaCert

open PEqualNP.CircuitLowerBounds

theorem thetaLowerSeven (s : ℕ) (h : HasCircuitSize 7 ff s) : 11 ≤ s := by
  obtain ⟨C, hok, hsz, hev⟩ := h
  have hF : Wd PlB NlB 396 22 17 787 MB C C.output = MB :=
    (enc_congr _ _ _ _ _ _ _ (fun x => show fnw C C.output x = ff x from hev x)).trans eFB
  have hW := wd_inputs C eXB
  have hX : ∀ j < 7, Wd PlB NlB 396 22 17 787 MB C j ∈ XB := by
    intro j hj
    rw [← hW]
    exact List.mem_map_of_mem (List.mem_range.2 hj)
  have hM0 : MB ≠ 0 := by
    intro e
    have hb := e0B
    rw [e] at hb
    simp at hb
  have hc : Cov MMB 2 XB (Wd PlB NlB 396 22 17 787 MB C)
      C.gates.length C.gates.length := by
    simpa using
      (cov_all (q := 2) eMB hok (fun _ _ _ => le_rfl) (by omega)
        C.gates [] [] (by simp) 0 (cov_zero hX))
  obtain ⟨m, hm, hr⟩ := cov_final hok hM0 eNB hF hc
  change C.gates.length ≤ s at hsz
  by_contra hn
  exact noRchB m (by omega) hr

end ThetaCert

def thetaIndices : Fin 10 → Fin 7 := ![0, 5, 0, 0, 3, 4, 6, 0, 1, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem thetaLower : Lower theta 11 := by
  intro t h
  have hr := Maj.Helpers.PermInputs.relabel_size thetaIndices theta t h
  have he : (fun x : Fin 7 → Bool => theta (x ∘ thetaIndices)) = ThetaCert.ff := by
    funext x
    revert x
    decide +kernel
  rw [he] at hr
  exact ThetaCert.thetaLowerSeven t hr

def falseFace (z : Fin 10) (x : Fin 10 → Bool) : Bool := theta x || (x 7 && (x 9 || x z))
def pendant (b : Bool) (x : Fin 10 → Bool) : Bool := theta x || (x 7 && (x 9 || b))
def trueFace (z : Fin 10) (x : Fin 10 → Bool) : Bool := theta x || x 7 || x z
def single (z : Fin 10) (x : Fin 10 → Bool) : Bool := theta x || x z

theorem pendantLower (b : Bool) : Lower (pendant b) 12 := by
  have he : fixed (pendant b) 7 false = theta := by
    funext x
    simp [fixed, pendant, theta, Function.update_apply]
  have hd : uses (pendant b) 7 (point 9) := by unfold uses; cases b <;> decide
  have hn : varies (fixed (pendant b) 7 false) := by rw [he]; unfold varies; decide
  exact lowerOne (by decide) hd hn (he.symm ▸ thetaLower)

theorem falseLower (z : Fin 10) (hz : z = 2 ∨ z = 3) : Lower (falseFace z) 14 := by
  have he (b : Bool) : fixed (falseFace z) z b = pendant b := by
    funext x
    rcases hz with rfl | rfl <;>
      simp [fixed, falseFace, pendant, theta, Function.update_apply]
  have hd : uses (falseFace z) z (point 7) := by unfold uses; rcases hz with rfl | rfl <;> decide
  have hn (b : Bool) : varies (fixed (falseFace z) z b) := by rw [he]; unfold varies; cases b <;> decide
  exact lowerTwo hd hn (fun b => (he b).symm ▸ pendantLower b)

theorem trueLower (z : Fin 10) (hz : z = 2 ∨ z = 3) : Lower (trueFace z) 13 := by
  have he : fixed (single z) z false = theta := by
    funext x
    rcases hz with rfl | rfl <;> simp [fixed, single, theta, Function.update_apply]
  have hd : uses (single z) z zero := by unfold uses; rcases hz with rfl | rfl <;> decide
  have hn : varies (fixed (single z) z false) := by rw [he]; unfold varies; decide
  have h12 : Lower (single z) 12 := lowerOne (by decide) hd hn (he.symm ▸ thetaLower)
  have he' : fixed (trueFace z) 7 false = single z := by
    funext x
    rcases hz with rfl | rfl <;> simp [fixed, trueFace, single, theta, Function.update_apply]
  have hd' : uses (trueFace z) 7 zero := by unfold uses; rcases hz with rfl | rfl <;> decide
  have hn' : varies (fixed (trueFace z) 7 false) := by
    rw [he']
    unfold varies
    rcases hz with rfl | rfl <;> decide
  exact lowerOne (by decide) hd' hn' (he'.symm ▸ h12)

theorem falseFaces : fixed goalFun 2 false = falseFace 3 ∧ fixed goalFun 3 false = falseFace 2 := by
  constructor <;> funext x <;> cases h7 : x 7 <;>
    simp [fixed, goalFun, core, falseFace, theta, h7, Bool.or_assoc]

theorem trueFaces : fixed goalFun 2 true = trueFace 3 ∧ fixed goalFun 3 true = trueFace 2 := by
  constructor <;> funext x <;> cases h7 : x 7 <;>
    simp [fixed, goalFun, core, trueFace, theta, Function.update_apply, h7]

theorem goalLower : Lower goalFun 17 := by
  intro t h
  obtain ⟨y, hy, hcase⟩ := Maj.stmtML_final 9 goalFun special t deep_goal (by simp [special]) h
  have hy' : y = 2 ∨ y = 3 := by simpa [special] using hy
  rcases hcase with ⟨s, hs, hf⟩ | ⟨s, hs, ht⟩
  · change HasCircuitSize 10 (fixed goalFun y false) s at hf
    have h14 : 14 ≤ s := by
      rcases hy' with rfl | rfl
      · exact falseLower 3 (Or.inr rfl) s (falseFaces.1 ▸ hf)
      · exact falseLower 2 (Or.inl rfl) s (falseFaces.2 ▸ hf)
    omega
  · change HasCircuitSize 10 (fixed goalFun y true) s at ht
    have h13 : 13 ≤ s := by
      rcases hy' with rfl | rfl
      · exact trueLower 3 (Or.inr rfl) s (trueFaces.1 ▸ ht)
      · exact trueLower 2 (Or.inl rfl) s (trueFaces.2 ▸ ht)
    omega

theorem andDistributes (a b c : Bool) : (a && (b || c)) = ((a && b) || (a && c)) := by
  cases a <;> rfl

theorem goalFun_unfold :
    (fun x : Fin 10 → Bool => (x 0 && x 5) || (x 0 && x 8) || (x 1 && x 4) || (x 1 && x 8) ||
      (x 2 && x 3) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 6) || (x 5 && x 6) ||
      (x 6 && x 9) || (x 7 && x 9) || (x 8 && x 9)) = goalFun := by
  funext x
  simp only [goalFun, core, theta, andDistributes]
  ac_rfl

end PEqualNP.Outside.L_meta_136262

theorem PEqualNP.Outside.L_meta_136262 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 10 (fun x : Fin 10 → Bool => (x 0 && x 5) || (x 0 && x 8) || (x 1 && x 4) || (x 1 && x 8) || (x 2 && x 3) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 6) || (x 5 && x 6) || (x 6 && x 9) || (x 7 && x 9) || (x 8 && x 9)) t → 17 ≤ t := by
  rw [PEqualNP.Outside.L_meta_136262.goalFun_unfold]
  exact PEqualNP.Outside.L_meta_136262.goalLower
