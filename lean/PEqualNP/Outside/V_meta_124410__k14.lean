import PEqualNP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sublists

namespace PEqualNP.Outside.V_meta_124410__k14_aux.Helpers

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

end PEqualNP.Outside.V_meta_124410__k14_aux.Helpers

namespace PEqualNP.Outside.V_meta_124410__k14_aux.RepReads

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.V_meta_124410__k14_aux.Helpers
open PEqualNP.Represents

theorem wiresFrom_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresFrom (gs ++ [g]) x = wiresFrom gs x ++
      [g.op.eval (g.inputs.map fun i => (wiresFrom gs x).getD i false)] := by
  rw [wiresFrom_append]; rfl

theorem getD_snoc (V : List Bool) (e : Bool) (i : ℕ) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem needed (n : ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    ∀ N : Finset ℕ, ∃ N' : Finset ℕ, N'.card ≤ N.card + gs.length ∧
      ∀ x y : List Bool, x.length = n → y.length = n →
        (∀ i ∈ N', x.getD i false = y.getD i false) →
        ∀ i ∈ N, (wiresFrom gs x).getD i false = (wiresFrom gs y).getD i false := by
  induction gs using List.reverseRecOn with
  | nil => intro N; exact ⟨N, by simp, fun x y _ _ h => h⟩
  | append_singleton gs g ih =>
    intro N
    have hgs : ∀ g ∈ gs, g.inputs.length ≤ 2 := fun g' h => hg g' (List.mem_append_left _ h)
    have hg2 : g.inputs.length ≤ 2 := hg g (by simp)
    by_cases hm : n + gs.length ∈ N
    · obtain ⟨N', hc, hN⟩ := ih hgs (N.erase (n + gs.length) ∪ g.inputs.toFinset)
      refine ⟨N', ?_, fun x y hx hy h i hi => ?_⟩
      · have h1 := Finset.card_union_le (N.erase (n + gs.length)) g.inputs.toFinset
        have h2 := Finset.card_erase_of_mem hm
        have h3 := List.toFinset_card_le g.inputs
        have h4 : 0 < N.card := Finset.card_pos.2 ⟨_, hm⟩
        rw [List.length_append, List.length_singleton]
        omega
      · have H := hN x y hx hy h
        rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom,
          length_wiresFrom, hx, hy]
        split_ifs with hk
        · congr 1
          apply List.map_congr_left
          intro a ha
          exact H a (Finset.mem_union_right _ (List.mem_toFinset.2 ha))
        · exact H i (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hk, hi⟩))
    · obtain ⟨N', hc, hN⟩ := ih hgs N
      refine ⟨N', ?_, fun x y hx hy h i hi => ?_⟩
      · rw [List.length_append, List.length_singleton]; omega
      · rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom,
          length_wiresFrom, hx, hy]
        have hk : i ≠ n + gs.length := fun h => hm (h ▸ hi)
        rw [if_neg hk, if_neg hk]
        exact hN x y hx hy h i hi

theorem op_mono (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (S T : ℕ → Bool) (h : ∀ i, S i = true → T i = true)
    (he : g.op.eval (g.inputs.map S) = true) : g.op.eval (g.inputs.map T) = true := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop <;> rw [hop] at he ⊢
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id] at he ⊢
    exact fun i hi => h i (he i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id] at he ⊢
    obtain ⟨i, hi, hv⟩ := he
    exact ⟨i, hi, h i hv⟩

theorem mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (x y : List Bool) (hl : x.length = y.length)
    (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ i, (wiresFrom gs x).getD i false = true → (wiresFrom gs y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => exact h
  | append_singleton gs g ih =>
    have H := ih fun g' h' => hg g' (List.mem_append_left _ h')
    intro i
    rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom, length_wiresFrom,
      hl]
    split_ifs with hk
    · exact op_mono g (hg g (by simp)) _ _ H
    · exact H i

def inp (N : ℕ) (P : Finset ℕ) : List Bool := List.ofFn fun i : Fin N => decide ((i : ℕ) ∈ P)

theorem inp_getD (N : ℕ) (P : Finset ℕ) (i : ℕ) :
    (inp N P).getD i false = decide (i < N ∧ i ∈ P) := by
  unfold inp
  by_cases h : i < N <;> simp [List.getD_eq_getElem?_getD, h]

theorem oneEach_eq {n m : ℕ} (u : Fin n) (v : Fin m) :
    oneEach u v = inp (n + m) {(u : ℕ), n + (v : ℕ)} := by
  have hu := u.2
  have hv := v.2
  apply List.ext_getElem
  · simp [oneEach, inp]
  · intro i h1 h2
    simp only [oneEach, inp, List.length_append, List.length_ofFn] at h1 h2 ⊢
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simpa using hi)]
      simp only [List.getElem_ofFn, Fin.ext_iff, Finset.mem_insert, Finset.mem_singleton,
        decide_eq_decide]
      omega
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn, List.length_ofFn, Fin.ext_iff, Finset.mem_insert,
        Finset.mem_singleton, decide_eq_decide]
      omega

def forcedL {n m : ℕ} (A : Fin n → Fin m → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun u => ∃ v, A u v = true ∧ ∃ u', A u' v = false

def forcedR {n m : ℕ} (A : Fin n → Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun v => ∃ u, A u v = true ∧ ∃ w, A u w = false

theorem reads_le {n m s : ℕ} (A : Fin n → Fin m → Bool) (h : RepSizeAtMost A s) :
    (forcedL A).card + (forcedR A).card ≤ s + 1 := by
  obtain ⟨C, hC, hs, hR⟩ := h
  obtain ⟨S, hcard, hS⟩ := needed (n + m) C.gates (fun g hg => (hC g hg).2) {C.output}
  have hop : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) :=
    fun g hg => (hC g hg).1
  have hev : ∀ P, C.eval (inp (n + m) P) =
      (wiresFrom C.gates (inp (n + m) P)).getD C.output false := fun P => rfl

  have hoff : ∀ P w, w ∉ S → C.eval (inp (n + m) P) = C.eval (inp (n + m) (P.erase w)) := by
    intro P w hw
    rw [hev, hev]
    refine hS _ _ (by simp [inp]) (by simp [inp]) (fun i hi => ?_) _ (Finset.mem_singleton_self _)
    rw [inp_getD, inp_getD, decide_eq_decide, Finset.mem_erase]
    have : i ≠ w := fun e => hw (e ▸ hi)
    tauto
  have hmono : ∀ P Q : Finset ℕ, P ⊆ Q → C.eval (inp (n + m) P) = true →
      C.eval (inp (n + m) Q) = true := by
    intro P Q hPQ
    rw [hev, hev]
    refine mono C.gates hop _ _ (by simp [inp]) (fun i => ?_) _
    rw [inp_getD, inp_getD, decide_eq_true_eq, decide_eq_true_eq]
    exact fun ⟨a, b⟩ => ⟨a, hPQ b⟩
  have hA : ∀ (u : Fin n) (v : Fin m), C.eval (inp (n + m) {(u : ℕ), n + (v : ℕ)}) = A u v := by
    intro u v
    rw [← oneEach_eq]; exact hR u v
  have hL : ∀ u ∈ forcedL A, (u : ℕ) ∈ S := by
    intro u hu
    obtain ⟨v, h1, u', h2⟩ := (Finset.mem_filter.1 hu).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} u hw
    rw [hA, h1] at e
    have := hmono _ {(u' : ℕ), n + (v : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hRr : ∀ v ∈ forcedR A, n + (v : ℕ) ∈ S := by
    intro v hv
    obtain ⟨u, h1, w, h2⟩ := (Finset.mem_filter.1 hv).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} (n + v) hw
    rw [hA, h1] at e
    have := hmono _ {(u : ℕ), n + (w : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hsub : (forcedL A).image (fun u : Fin n => (u : ℕ)) ∪
      (forcedR A).image (fun v : Fin m => n + (v : ℕ)) ⊆ S := by
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hi; exact hL u hu
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi; exact hRr v hv
  have hdis : Disjoint ((forcedL A).image (fun u : Fin n => (u : ℕ)))
      ((forcedR A).image (fun v : Fin m => n + (v : ℕ))) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨v, _, hv⟩ := Finset.mem_image.1 h2
    have := u.2
    omega
  have hcc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ (fun a b h => Fin.ext h),
    Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))] at hcc
  rw [Finset.card_singleton] at hcard
  have : C.gates.length ≤ s := hs
  omega

end PEqualNP.Outside.V_meta_124410__k14_aux.RepReads

namespace PEqualNP.Outside.V_meta_124410__k14_aux.RepInduced

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.V_meta_124410__k14_aux.Helpers
open PEqualNP.Represents RepReads

open scoped Classical

section kill
variable (N : ℕ) (Z : Finset ℕ) (gs : List Gate)

def gat (j : ℕ) : Gate := gs.getD j ⟨.and, []⟩

noncomputable def st : ℕ → List Gate × (ℕ → Option ℕ)
  | 0 => ([], fun w => if w < N ∧ w ∉ Z then some w else none)
  | j + 1 =>
    let p := st j
    let g := gat gs j
    if ∃ i ∈ g.inputs, p.2 i = none then
      (p.1, Function.update p.2 (N + j)
        (if g.op = GateOp.and then none else (g.inputs.filterMap p.2).head?))
    else (p.1 ++ [⟨g.op, g.inputs.map fun i => (p.2 i).getD 0⟩],
      Function.update p.2 (N + j) (some (N + p.1.length)))

def Dead (j : ℕ) : Prop := ∃ i ∈ (gat gs j).inputs, (st N Z gs j).2 i = none

theorem st_dead {j : ℕ} (h : Dead N Z gs j) : st N Z gs (j + 1) =
    ((st N Z gs j).1, Function.update (st N Z gs j).2 (N + j)
      (if (gat gs j).op = GateOp.and then none
        else ((gat gs j).inputs.filterMap (st N Z gs j).2).head?)) := by
  rw [st]; exact if_pos h

theorem st_keep {j : ℕ} (h : ¬ Dead N Z gs j) : st N Z gs (j + 1) =
    ((st N Z gs j).1 ++ [⟨(gat gs j).op, (gat gs j).inputs.map fun i =>
      ((st N Z gs j).2 i).getD 0⟩],
      Function.update (st N Z gs j).2 (N + j) (some (N + (st N Z gs j).1.length))) := by
  rw [st]; exact if_neg h

theorem st_ne {j w : ℕ} (h : w ≠ N + j) : (st N Z gs (j + 1)).2 w = (st N Z gs j).2 w := by
  by_cases hd : Dead N Z gs j
  · rw [st_dead N Z gs hd]; exact Function.update_of_ne h _ _
  · rw [st_keep N Z gs hd]; exact Function.update_of_ne h _ _

theorem st_late (j : ℕ) : ∀ w, N + j ≤ w → (st N Z gs j).2 w = none := by
  induction j with
  | zero => intro w h; simp [st, show ¬ w < N by omega]
  | succ j ih => intro w h; rw [st_ne N Z gs (by omega)]; exact ih w (by omega)

theorem st_final {j k w : ℕ} (hjk : j ≤ k) (h : w < N + j) :
    (st N Z gs k).2 w = (st N Z gs j).2 w := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [st_ne N Z gs (by omega)]; exact ih

theorem st_off {j k w : ℕ} (hjk : j ≤ k) (h : (st N Z gs k).2 w = none) :
    (st N Z gs j).2 w = none := by
  by_cases hw : w < N + j
  · rw [← st_final N Z gs hjk hw]; exact h
  · exact st_late N Z gs j w (by omega)

theorem st_len (j : ℕ) : (st N Z gs j).1.length +
    ((Finset.range j).filter fun i => Dead N Z gs i).card = j := by
  induction j with
  | zero => simp [st]
  | succ j ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hd : Dead N Z gs j
    · rw [if_pos hd, Finset.card_insert_of_notMem (by simp), st_dead N Z gs hd]
      show (st N Z gs j).1.length + _ = _
      omega
    · rw [if_neg hd, st_keep N Z gs hd]
      simp only [List.length_append, List.length_singleton]
      omega

theorem st_lt (j : ℕ) : ∀ w a, (st N Z gs j).2 w = some a → a < N + (st N Z gs j).1.length := by
  induction j with
  | zero =>
    intro w a h
    simp only [st] at h
    split_ifs at h with hw
    · simp only [Option.some.injEq] at h
      simp [st]; omega
  | succ j ih =>
    intro w a h
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd] at h ⊢
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self] at h
        split_ifs at h
        have hm := List.mem_of_mem_head? (Option.mem_def.2 h)
        obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 hm
        exact ih i a hi
      · simp only [Function.update_of_ne hw] at h
        exact ih w a h
    · rw [st_keep N Z gs hd] at h ⊢
      simp only [List.length_append, List.length_singleton]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, Option.some.injEq] at h
        omega
      · simp only [Function.update_of_ne hw] at h
        have := ih w a h
        omega

variable (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)

include hgs in
theorem gat_ok (j : ℕ) : ((gat gs j).op = GateOp.and ∨ (gat gs j).op = GateOp.or) ∧
    (gat gs j).inputs.length ≤ 2 := by
  by_cases h : j < gs.length
  · have := hgs (gat gs j) (by rw [gat, List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
    simpa using this
  · rw [gat, List.getD_eq_default _ _ (by omega)]; simp

include hgs in
theorem st_ok (j : ℕ) : ∀ g ∈ (st N Z gs j).1,
    g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction j with
  | zero => simp [st]
  | succ j ih =>
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd]; exact ih
    · rw [st_keep N Z gs hd]
      intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact ih g hg
      · rw [List.mem_singleton.1 hg]
        have := gat_ok gs hgs j
        simpa using this

theorem take_succ (j : ℕ) (hj : j < gs.length) : gs.take (j + 1) = gs.take j ++ [gat gs j] := by
  rw [List.take_succ_eq_append_getElem hj, gat, List.getD_eq_getElem _ _ hj]

include hgs in

theorem st_val (P : Finset ℕ) (j : ℕ) (hj : j ≤ gs.length) : ∀ w,
    ((st N Z gs j).2 w = none → (wiresFrom (gs.take j) (inp N (P \ Z))).getD w false = false) ∧
    ∀ a, (st N Z gs j).2 w = some a → (wiresFrom (st N Z gs j).1 (inp N P)).getD a false =
      (wiresFrom (gs.take j) (inp N (P \ Z))).getD w false := by
  induction j with
  | zero =>
    intro w
    simp only [st, List.take_zero, wiresFrom, List.foldl_nil, inp_getD, Finset.mem_sdiff]
    constructor
    · intro h
      split_ifs at h with hw
      simp only [decide_eq_false_iff_not]; tauto
    · intro a h
      split_ifs at h with hw
      simp only [Option.some.injEq] at h
      subst h
      rw [decide_eq_decide]; tauto
  | succ j ih =>
    have H := ih (by omega)
    have hl1 : (wiresFrom (gs.take j) (inp N (P \ Z))).length = N + j := by
      rw [length_wiresFrom, List.length_take]; simp [inp]; omega
    have hl2 : (wiresFrom (st N Z gs j).1 (inp N P)).length = N + (st N Z gs j).1.length := by
      rw [length_wiresFrom]; simp [inp]
    have hok := gat_ok gs hgs j
    rw [take_succ gs j (by omega), wiresFrom_snoc]
    set V := wiresFrom (gs.take j) (inp N (P \ Z)) with hV
    intro w
    rw [getD_snoc, hl1]
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, if_true]
        obtain ⟨i, hi, hoff⟩ := hd
        have hi0 := (H i).1 hoff
        rcases hok.1 with hop | hop
        · simp only [hop, if_true]
          refine ⟨fun _ => ?_, fun a h => by simp at h⟩
          rw [← Bool.not_eq_true, GateOp.eval, List.all_eq_true]
          intro h
          have := h _ (List.mem_map.2 ⟨i, hi, rfl⟩)
          rw [hi0] at this; simp at this
        · simp only [hop, reduceCtorEq, if_false]

          have hlen := hok.2
          constructor
          · intro h
            rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at h
            rw [← Bool.not_eq_true, GateOp.eval, List.any_eq_true]
            rintro ⟨b, hb, hb1⟩
            obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hb
            have := (H i').1 (h i' hi')
            rw [this] at hb1; simp at hb1
          · intro a h
            obtain ⟨i', hi', hia⟩ := List.mem_filterMap.1 (List.mem_of_mem_head? (Option.mem_def.2 h))
            rw [(H i').2 a hia, GateOp.eval]
            have hne : i ≠ i' := by rintro rfl; rw [hoff] at hia; simp at hia

            have hall : ∀ b ∈ (gat gs j).inputs, b = i ∨ b = i' := by
              intro b hb
              by_contra hn
              push Not at hn
              have h3 : ({i, i', b} : Finset ℕ) ⊆ (gat gs j).inputs.toFinset := by
                intro c hc
                simp only [Finset.mem_insert, Finset.mem_singleton] at hc
                rcases hc with rfl | rfl | rfl <;> simpa
              have := Finset.card_le_card h3
              rw [Finset.card_eq_three.2 ⟨i, i', b, hne, fun e => hn.1 e.symm, fun e => hn.2 e.symm,
                rfl⟩] at this
              have := List.toFinset_card_le (gat gs j).inputs
              omega
            apply Bool.eq_iff_iff.2
            rw [List.any_eq_true]
            constructor
            · intro hv; exact ⟨_, List.mem_map.2 ⟨i', hi', rfl⟩, hv⟩
            · rintro ⟨b, hb, hb1⟩
              obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
              rcases hall c hc with rfl | rfl
              · rw [hi0] at hb1; simp at hb1
              · exact hb1
      · simp only [Function.update_of_ne hw, if_neg hw]
        exact H w
    · rw [st_keep N Z gs hd]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, if_true]
        refine ⟨fun h => by simp at h, fun a h => ?_⟩
        simp only [Option.some.injEq] at h
        subst h
        rw [wiresFrom_snoc, getD_snoc, hl2, if_pos rfl]
        simp only [List.map_map]
        congr 1
        apply List.map_congr_left
        intro i hi
        obtain ⟨b, hb⟩ : ∃ b, (st N Z gs j).2 i = some b := by
          cases h : (st N Z gs j).2 i with
          | none => exact absurd ⟨i, hi, h⟩ hd
          | some b => exact ⟨b, rfl⟩
        simp only [Function.comp_apply, hb, Option.getD_some]
        exact (H i).2 b hb
      · simp only [Function.update_of_ne hw, if_neg hw]
        refine ⟨(H w).1, fun a h => ?_⟩
        have hlt := st_lt N Z gs j w a h
        rw [wiresFrom_snoc, getD_snoc, hl2, if_neg (by omega)]
        exact (H w).2 a h

def Live (o : ℕ) : ℕ → Prop :=
  Relation.ReflTransGen (fun g w => ∃ j < gs.length, g = N + j ∧ w ∈ (gat gs j).inputs) o

theorem live_dep (o : ℕ) (x y : List Bool) (hx : x.length = N) (hy : y.length = N)
    (h : ∀ i, Live N gs o i → x.getD i false = y.getD i false) (j : ℕ) (hj : j ≤ gs.length) :
    ∀ w, Live N gs o w →
      (wiresFrom (gs.take j) x).getD w false = (wiresFrom (gs.take j) y).getD w false := by
  induction j with
  | zero => intro w hw; simpa [wiresFrom] using h w hw
  | succ j ih =>
    intro w hw
    have H := ih (by omega)
    rw [take_succ gs j (by omega), wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc,
      length_wiresFrom, length_wiresFrom, hx, hy, List.length_take, Nat.min_eq_left (by omega)]
    split_ifs with hwj
    · congr 1
      apply List.map_congr_left
      intro a ha
      exact H a (hw.tail ⟨j, by omega, hwj, ha⟩)
    · exact H w hw

include hgs in

theorem kill_count (o : ℕ) (Z0 : Finset ℕ) (hZ0 : ∀ i ∈ Z0, i < N ∧ i ∈ Z ∧ Live N gs o i)
    (ho : (st N Z gs gs.length).2 o ≠ none) :
    Z0.card ≤ ((Finset.range gs.length).filter fun i => Dead N Z gs i).card := by
  set k := gs.length with hk
  let K := (Finset.range k).filter fun j => Dead N Z gs j ∧ Live N gs o (N + j)
  let Y := (Finset.range k).filter fun j => (st N Z gs k).2 (N + j) = none ∧ Live N gs o (N + j)
  let Q : Finset (Σ _ : ℕ, ℕ) := K.sigma fun j =>
    (gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none
  let W := Z0 ∪ Y.image fun j => N + j
  have hYK : Y ⊆ K := by
    intro j hj
    obtain ⟨hjk, hz, hl⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_filter.2 ⟨hjk, ?_, hl⟩
    by_contra hd
    have hjk' := Finset.mem_range.1 hjk
    rw [st_final N Z gs (show j + 1 ≤ k by omega) (by omega), st_keep N Z gs hd] at hz
    simp at hz
  have hW : W ⊆ Q.image fun q => q.2 := by
    intro w hw
    have hw2 : (st N Z gs k).2 w = none ∧ Live N gs o w := by
      rcases Finset.mem_union.1 hw with h | h
      · obtain ⟨h1, h2, h3⟩ := hZ0 w h
        refine ⟨?_, h3⟩
        rw [st_final N Z gs (Nat.zero_le k) (by omega)]
        simp [st, h2]
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
        exact (Finset.mem_filter.1 hj).2
    have hne : w ≠ o := fun e => ho (e ▸ hw2.1)
    rcases Relation.ReflTransGen.cases_tail hw2.2 with e | ⟨g, hg, j, hj, rfl, hi⟩
    · exact absurd e hne
    · have hoff := st_off N Z gs (show j ≤ k by omega) hw2.1
      refine Finset.mem_image.2 ⟨⟨j, w⟩, Finset.mem_sigma.2 ⟨?_, ?_⟩, rfl⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ⟨w, hi, hoff⟩, hg⟩
      · exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 hi, hoff⟩
  have hWc : W.card = Z0.card + Y.card := by
    have : Disjoint Z0 (Y.image fun j => N + j) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h2
      have := (hZ0 _ h1).1
      omega
    show (Z0 ∪ Y.image fun j => N + j).card = _
    rw [Finset.card_union_of_disjoint this,
      Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  have hQ : Q.card ≤ K.card + Y.card := by
    show (K.sigma _).card ≤ _
    rw [Finset.card_sigma]
    calc ∑ j ∈ K, ((gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none).card
        ≤ ∑ j ∈ K, (1 + if j ∈ Y then 1 else 0) := by
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨hjk, hd, hl⟩ := Finset.mem_filter.1 hj
          have hjk' := Finset.mem_range.1 hjk
          have hok := gat_ok gs hgs j
          have hc := List.toFinset_card_le (gat gs j).inputs
          have hf := Finset.card_filter_le (gat gs j).inputs.toFinset
            fun i => (st N Z gs j).2 i = none
          split_ifs with hY
          · omega
          ·
            have hsome : (st N Z gs k).2 (N + j) ≠ none := fun e =>
              hY (Finset.mem_filter.2 ⟨hjk, e, hl⟩)
            rw [st_final N Z gs (show j + 1 ≤ k by omega) (by omega), st_dead N Z gs hd] at hsome
            simp only [Function.update_self] at hsome
            obtain ⟨i, hi, hia⟩ : ∃ i ∈ (gat gs j).inputs, (st N Z gs j).2 i ≠ none := by
              by_contra hn
              push Not at hn
              apply hsome
              split_ifs
              · rfl
              · rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff]; exact hn
            have hlt : ((gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none).card <
                (gat gs j).inputs.toFinset.card :=
              Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, List.mem_toFinset.2 hi, hia⟩)
            omega
      _ = K.card + Y.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_ite_mem,
            Finset.inter_eq_right.2 hYK, Finset.sum_const, smul_eq_mul, mul_one]
  have h1 := Finset.card_le_card hW
  have h2 := Finset.card_image_le (s := Q) (f := fun q => q.2)
  have h3 : K.card ≤ ((Finset.range k).filter fun i => Dead N Z gs i).card :=
    Finset.card_le_card fun j hj => by
      obtain ⟨a, b, _⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_filter.2 ⟨a, b⟩
  omega

include hgs in

theorem kill (o : ℕ) (Z0 : Finset ℕ) (hZ0 : ∀ i ∈ Z0, i < N ∧ i ∈ Z ∧ Live N gs o i)
    (P0 : Finset ℕ) (hP0 : Circuit.eval ⟨gs, o⟩ (inp N (P0 \ Z)) = true) :
    ∃ D : Circuit, Monotone2 D ∧ D.size + Z0.card ≤ gs.length ∧
      ∀ P, D.eval (inp N P) = Circuit.eval ⟨gs, o⟩ (inp N (P \ Z)) := by
  have hv : ∀ P, _ := fun P => st_val N Z gs hgs P gs.length le_rfl o
  simp only [List.take_length] at hv
  have ho : (st N Z gs gs.length).2 o ≠ none := by
    intro e
    have := (hv P0).1 e
    rw [show Circuit.eval ⟨gs, o⟩ (inp N (P0 \ Z)) =
      (wiresFrom gs (inp N (P0 \ Z))).getD o false from rfl, this] at hP0
    exact Bool.noConfusion hP0
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 ho
  refine ⟨⟨(st N Z gs gs.length).1, a⟩, st_ok N Z gs hgs _, ?_, fun P => (hv P).2 a ha⟩
  have h1 := kill_count N Z gs hgs o Z0 hZ0 ho
  have h2 := st_len N Z gs gs.length
  show (st N Z gs gs.length).1.length + Z0.card ≤ gs.length
  omega

end kill

theorem induced : ∀ (n m s : ℕ) (A : Fin n → Fin m → Bool) (R : Finset (Fin n)) (K : Finset (Fin m)), (∀ u ∈ R, ∃ v ∈ K, A u v = false) → (∀ v ∈ K, ∃ u ∈ R, A u v = false) → (∃ u ∈ R, ∃ v ∈ K, A u v = true) → PEqualNP.Represents.RepSizeAtMost A s → ∃ s' : ℕ, PEqualNP.Represents.RepSizeAtMost (fun u v => A u v && decide (u ∈ R) && decide (v ∈ K)) s' ∧ s' + ((Finset.univ.filter (fun a : Fin n => ∃ b : Fin m, A a b = true ∧ ∃ a' : Fin n, A a' b = false)).card + (Finset.univ.filter (fun b : Fin m => ∃ a : Fin n, A a b = true ∧ ∃ b' : Fin m, A a b' = false)).card) ≤ s + ((R.filter (fun a => ∃ b ∈ K, A a b = true)).card + (K.filter (fun b => ∃ a ∈ R, A a b = true)).card) := by
  intro n m s A R K hR hK ⟨u0, hu0, v0, hv0, h0⟩ ⟨⟨gs, o⟩, hC, hs, hrep⟩
  let BL := R.filter fun a => ∃ b ∈ K, A a b = true
  let BR := K.filter fun b => ∃ a ∈ R, A a b = true
  let Z : Finset ℕ := (Finset.univ.filter fun a : Fin n => a ∉ BL).image (fun a : Fin n => (a : ℕ)) ∪
    (Finset.univ.filter fun b : Fin m => b ∉ BR).image (fun b : Fin m => n + (b : ℕ))
  have hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := hC
  have hop : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := fun g hg => (hC g hg).1
  have hZl : ∀ a : Fin n, (a : ℕ) ∈ Z ↔ a ∉ BL := by
    intro a
    simp only [Z, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨x, hx, e⟩ | ⟨x, _, e⟩)
      · rwa [← Fin.ext e]
      · have := a.2; omega
    · exact fun h => Or.inl ⟨a, h, rfl⟩
  have hZr : ∀ b : Fin m, n + (b : ℕ) ∈ Z ↔ b ∉ BR := by
    intro b
    simp only [Z, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨x, _, e⟩ | ⟨x, hx, e⟩)
      · have := x.2; omega
      · rwa [← Fin.ext (show (x : ℕ) = b by omega)]
    · exact fun h => Or.inr ⟨b, h, rfl⟩
  have hmono : ∀ P Q : Finset ℕ, P ⊆ Q → Circuit.eval ⟨gs, o⟩ (inp (n + m) P) = true →
      Circuit.eval ⟨gs, o⟩ (inp (n + m) Q) = true := by
    intro P Q hPQ
    refine mono gs hop _ _ (by simp [inp]) (fun i => ?_) _
    rw [inp_getD, inp_getD, decide_eq_true_eq, decide_eq_true_eq]
    exact fun ⟨a, b⟩ => ⟨a, hPQ b⟩
  have hA : ∀ (u : Fin n) (v : Fin m),
      Circuit.eval ⟨gs, o⟩ (inp (n + m) {(u : ℕ), n + (v : ℕ)}) = A u v := by
    intro u v; rw [← oneEach_eq]; exact hrep u v
  have hoff : ∀ P w, ¬ Live (n + m) gs o w →
      Circuit.eval ⟨gs, o⟩ (inp (n + m) P) = Circuit.eval ⟨gs, o⟩ (inp (n + m) (P.erase w)) := by
    intro P w hw
    have := live_dep (n + m) gs o (inp (n + m) P) (inp (n + m) (P.erase w)) (by simp [inp])
      (by simp [inp]) (fun i hi => by
        rw [inp_getD, inp_getD, decide_eq_decide, Finset.mem_erase]
        have : i ≠ w := fun e => hw (e ▸ hi)
        tauto) gs.length le_rfl o Relation.ReflTransGen.refl
    rw [List.take_length] at this
    exact this
  have hL : ∀ u ∈ forcedL A, Live (n + m) gs o (u : ℕ) := by
    intro u hu
    obtain ⟨v, h1, u', h2⟩ := (Finset.mem_filter.1 hu).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} u hw
    rw [hA, h1] at e
    have := hmono _ {(u' : ℕ), n + (v : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hRr : ∀ v ∈ forcedR A, Live (n + m) gs o (n + (v : ℕ)) := by
    intro v hv
    obtain ⟨u, h1, w, h2⟩ := (Finset.mem_filter.1 hv).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} (n + v) hw
    rw [hA, h1] at e
    have := hmono _ {(u : ℕ), n + (w : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hBL : BL ⊆ forcedL A := by
    intro a ha
    obtain ⟨_, b, hb, hab⟩ := Finset.mem_filter.1 ha
    obtain ⟨a', _, ha'⟩ := hK b hb
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hab, a', ha'⟩
  have hBR : BR ⊆ forcedR A := by
    intro b hb
    obtain ⟨_, a, ha, hab⟩ := Finset.mem_filter.1 hb
    obtain ⟨b', _, hb'⟩ := hR a ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a, hab, b', hb'⟩
  let Z0 : Finset ℕ := (forcedL A \ BL).image (fun a : Fin n => (a : ℕ)) ∪
    (forcedR A \ BR).image (fun b : Fin m => n + (b : ℕ))
  have hZ0 : ∀ i ∈ Z0, i < n + m ∧ i ∈ Z ∧ Live (n + m) gs o i := by
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ha
      exact ⟨by have := a.2; omega, (hZl a).2 h2, hL a h1⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hb
      exact ⟨by have := b.2; omega, (hZr b).2 h2, hRr b h1⟩
  have hZ0c : Z0.card = (forcedL A \ BL).card + (forcedR A \ BR).card := by
    have hdis : Disjoint ((forcedL A \ BL).image (fun a : Fin n => (a : ℕ)))
        ((forcedR A \ BR).image (fun b : Fin m => n + (b : ℕ))) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨v, _, hv⟩ := Finset.mem_image.1 h2
      have := u.2
      omega
    show (_ ∪ _ : Finset ℕ).card = _
    rw [Finset.card_union_of_disjoint hdis,
      Finset.card_image_of_injective _ (fun a b h => Fin.ext h),
      Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))]

  have hval : ∀ (u : Fin n) (v : Fin m),
      Circuit.eval ⟨gs, o⟩ (inp (n + m) (({(u : ℕ), n + (v : ℕ)} : Finset ℕ) \ Z)) =
        (A u v && decide (u ∈ R) && decide (v ∈ K)) := by
    intro u v
    by_cases hu : u ∈ BL
    · by_cases hv : v ∈ BR
      · have hu' := (Finset.mem_filter.1 hu).1
        have hv' := (Finset.mem_filter.1 hv).1
        rw [show ({(u : ℕ), n + (v : ℕ)} : Finset ℕ) \ Z = {(u : ℕ), n + (v : ℕ)} from by
          rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
          intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          · rw [hZl]; exact fun h => h hu
          · rw [Finset.mem_singleton.1 hi, hZr]; exact fun h => h hv, hA]
        simp [hu', hv']
      ·
        have hu' := (Finset.mem_filter.1 hu).1
        obtain ⟨b, hb, hab⟩ := hR u hu'
        have e1 : (A u v && decide (u ∈ R) && decide (v ∈ K)) = false := by
          by_contra hne
          simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hne
          exact hv (Finset.mem_filter.2 ⟨hne.2, u, hne.1.2, hne.1.1⟩)
        rw [e1]
        by_contra hne
        rw [Bool.not_eq_false] at hne
        have := hmono _ {(u : ℕ), n + (b : ℕ)} (fun i hi => by
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
          rcases Finset.mem_insert.1 h1 with rfl | h1
          · simp
          · rw [Finset.mem_singleton.1 h1] at h2; exact absurd ((hZr v).2 hv) h2) hne
        rw [hA, hab] at this
        exact Bool.noConfusion this
    ·
      have e1 : (A u v && decide (u ∈ R) && decide (v ∈ K)) = false := by
        by_contra hne
        simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hne
        exact hu (Finset.mem_filter.2 ⟨hne.1.2, v, hne.2, hne.1.1⟩)
      rw [e1]
      by_contra hne
      rw [Bool.not_eq_false] at hne
      obtain ⟨b, hb, a, hab⟩ : ∃ b : Fin m, (n + (v : ℕ) ∉ Z → b = v) ∧ ∃ a : Fin n, A a b = false := by
        by_cases hv : v ∈ BR
        · obtain ⟨a, _, ha⟩ := hK v (Finset.mem_filter.1 hv).1
          exact ⟨v, fun _ => rfl, a, ha⟩
        · obtain ⟨a, _, ha⟩ := hK v0 hv0
          exact ⟨v0, fun h => absurd ((hZr v).2 hv) h, a, ha⟩
      have := hmono _ {(a : ℕ), n + (b : ℕ)} (fun i hi => by
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
        rcases Finset.mem_insert.1 h1 with rfl | h1
        · exact absurd ((hZl u).2 hu) h2
        · rw [Finset.mem_singleton.1 h1] at h2 ⊢
          rw [hb h2]; simp) hne
      rw [hA, hab] at this
      exact Bool.noConfusion this
  obtain ⟨D, hD1, hD2, hD3⟩ := kill (n + m) Z gs hgs o Z0 hZ0 {(u0 : ℕ), n + (v0 : ℕ)}
    (by rw [hval]; simp [h0, hu0, hv0])
  refine ⟨D.size, ⟨D, hD1, le_rfl, fun u v => ?_⟩, ?_⟩
  · rw [oneEach_eq, hD3, hval]
  · have c1 := Finset.card_sdiff_add_card_eq_card hBL
    have c2 := Finset.card_sdiff_add_card_eq_card hBR
    have hs' : gs.length ≤ s := hs
    have e1 : (Finset.univ.filter (fun a : Fin n => ∃ b : Fin m, A a b = true ∧
      ∃ a' : Fin n, A a' b = false)).card = (forcedL A).card := by unfold forcedL; congr
    have e2 : (Finset.univ.filter (fun b : Fin m => ∃ a : Fin n, A a b = true ∧
      ∃ b' : Fin m, A a b' = false)).card = (forcedR A).card := by unfold forcedR; congr
    have e3 : (R.filter (fun a => ∃ b ∈ K, A a b = true)).card = BL.card := by congr
    have e4 : (K.filter (fun b => ∃ a ∈ R, A a b = true)).card = BR.card := by congr
    rw [e1, e2]
    try rw [e3, e4]
    omega

end PEqualNP.Outside.V_meta_124410__k14_aux.RepInduced

namespace PEqualNP.Outside.V_meta_124410__k14_aux

section Live

variable {α : Type} [DecidableEq α]

private def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

private def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

private theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

private theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

private theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

private theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

private abbrev W := BitVec 128

private def ops (x y : W) : List W := [x &&& y, x ||| y]

private abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

private def sep (x : W) : BitVec 64 := ((x >>> 64) &&& ~~~x).setWidth 64

private def cuts (ws : List W) : BitVec 64 := ws.foldr (fun w v => sep w ||| v) 0

private def allP : BitVec 64 := BitVec.allOnes 64

private def goal : W := (BitVec.allOnes 64) ++ (0 : BitVec 64)

private def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

private def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

private theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

private theorem pick_two {α : Type} {a b : α} {ws : List α}
    (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

private def differs (i : Fin 64) (w : W) : Prop :=
  w.getLsbD (64 + i.val) = true ∧ w.getLsbD i.val = false

private theorem ops_differs (i : Fin 64) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (64 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (64 + i.val) <;> cases b.getLsbD i.val <;> simp

private theorem goal_differs : ∀ i : Fin 64, differs i goal := by intro i; unfold differs; revert i; decide +kernel

private theorem cuts_spec (ws : List W) (i : Fin 64) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 128 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

private theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = allP := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 64)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

private theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

private def keepChoices {α : Type} (a b : α) (r : List α) : List (List α) :=
  [r, a :: r, b :: r, a :: b :: r]

private theorem recover_kept_map {ids rIds : List ℕ} {aId bId : ℕ} {f : ℕ → W}
    {needed : Finset W}
    (hp : ids.Perm (aId :: bId :: rIds)) (hn : (ids.map f).Nodup)
    (hs : (ids.map f).toFinset = insert (f aId) (insert (f bId) needed)) :
    ∃ kept ∈ keepChoices aId bId rIds, (kept.map f).Nodup ∧ (kept.map f).toFinset = needed := by
  have hpW : (ids.map f).Perm (f aId :: f bId :: rIds.map f) := hp.map f
  have habr := hpW.nodup_iff.mp hn
  have hbase : (ids.map f).toFinset = insert (f aId) (insert (f bId) (rIds.map f).toFinset) := by
    ext v
    simp [hpW.mem_iff]
  have henne : ∀ v, v ∈ rIds.map f ↔ v ∈ needed ∧ v ≠ f aId ∧ v ≠ f bId := by
    intro v
    have he : (v ∈ insert (f aId) (insert (f bId) (rIds.map f).toFinset)) ↔
        v ∈ insert (f aId) (insert (f bId) needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : f aId ∈ needed <;> by_cases hb : f bId ∈ needed
  · refine ⟨aId :: bId :: rIds, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨aId :: rIds, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨bId :: rIds, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨rIds, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

private theorem singleton_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def possible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 128 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 128) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 128) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x := by
  rcases hx with rfl | hx
  · simp [possible]
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

private theorem pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possible] using atom hy
  rcases hy with rfl | hy
  · simpa [possible] using atom (.inr hx)
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨BitVec.allOnes 128, by simp [possible],
        by intro k; simp only [step, GateOp.eval, List.map_append, List.map_cons, List.map_nil, List.all_nil, bit, BitVec.getElem_allOnes]⟩
    · exact ⟨0, by simp [possible], by simp [step, GateOp.eval, bit]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (pair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (pair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩

private def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 128 ∨ u ∈ available

private theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 128 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 128 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 128 ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ basicOps a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
  rcases hz with ((h | h) | ⟨x, hx, h | ⟨y, hy, h | h⟩⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · subst z; exact lift (hw _ hx)
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · left; simp
    · rw [BitVec.allOnes_and]; exact lift (hw _ hy)
    rcases hw _ hy with rfl | rfl | hv
    · left; simp
    · rw [BitVec.and_allOnes]; exact .inr (.inr (.inl hu))
    by_cases h : x = y
    · subst h; rw [BitVec.and_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · rw [show (0 : W) ||| y = y by ext i hi; simp]; exact lift (hw _ hy)
    · right; left; exact BitVec.allOnes_or
    rcases hw _ hy with rfl | rfl | hv
    · rw [show x ||| (0 : W) = x by ext i hi; simp]; exact .inr (.inr (.inl hu))
    · right; left; exact BitVec.or_allOnes
    by_cases h : x = y
    · subst h; rw [BitVec.or_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))

private theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : represents av w)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    build basicOps goal gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hval : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have hr := read_wire w out
    rw [hval] at hr
    rcases hr with hz | hm
    · exact False.elim ((by decide +kernel : goal ≠ (0 : W)) hz)
    · rcases hw _ hm with h | h | h
      · exact False.elim ((by decide +kernel : goal ≠ (0 : W)) h)
      · exact False.elim ((by decide +kernel : goal ≠ BitVec.allOnes 128) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 128 ∨ z ∈ av) :
        represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classify hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all

private inductive BST
  | e
  | n (v : ℕ) (l r : BST)

private def bstMem (x : ℕ) : BST → Bool
  | .e => false
  | .n v l r =>
    if x == v then true
    else if x < v then bstMem x l
    else bstMem x r

private def allBST (p : ℕ → Bool) : BST → Bool
  | .e => true
  | .n v l r => p v && allBST p l && allBST p r

private theorem allBST_mem {p : ℕ → Bool} {t : BST} {x : ℕ}
    (ha : allBST p t = true) (hm : bstMem x t = true) : p x = true := by
  induction t with
  | e => simp [bstMem] at hm
  | n v l r ihl ihr =>
    simp only [allBST, Bool.and_eq_true] at ha
    simp only [bstMem] at hm
    split_ifs at hm with h1 h2
    · have : x = v := beq_iff_eq.mp h1
      exact this ▸ ha.1.1
    · exact ihl ha.1.2 hm
    · exact ihr ha.2 hm

private inductive WArr
  | l (w : W)
  | b (lo hi : WArr)

private def wGet : ℕ → ℕ → WArr → W
  | _, _, .l w => w
  | 0, _, .b lo _ => wGet 0 0 lo
  | d + 1, i, .b lo hi =>
    if i % 2 == 0 then wGet d (i / 2) lo else wGet d (i / 2) hi

private inductive IdBST
  | e
  | n (w : W) (id : ℕ) (l r : IdBST)

private def idOf (x : W) : IdBST → Option ℕ
  | .e => none
  | .n w id l r =>
    if x == w then some id
    else if x.toNat < w.toNat then idOf x l
    else idOf x r

private def wireArr : WArr :=
  (.b (.b (.b (.b (.b (.b (.b (.b (.l 0x0) (.l 0xff0000ff00000000e0e0e0e0e0e0e0e0)) (.b (.l 0xff00ffffff00008484848484848484) (.l 0xffffff00000000001818181818181818))) (.b (.b (.l 0xffffffffff0101010101010101) (.l 0xffff000000000000e0e0e0e0e0e0e0e0)) (.b (.l 0xffffffffffff00c6c6c6c6c6c6c6c6) (.l 0x0)))) (.b (.b (.b (.l 0xffffff2121212121212121) (.l 0xff00ffff0000ff004040404040404040)) (.b (.l 0xffff0000ff00008484848484848484) (.l 0xffffffff0000ff00e0e0e0e0e0e0e0e0))) (.b (.b (.l 0xff000000ff00000000000000000000) (.l 0xffff0000ff0000ff1010101010101010)) (.b (.l 0xff00000000ffffff0101010101010101) (.l 0x0))))) (.b (.b (.b (.b (.l 0x4040404040404040) (.l 0xff0000ffff0000ff1010101010101010)) (.b (.l 0xffff00000000001818181818181818) (.l 0xffffff00ff0000ff3b3b3b3b3b3b3b3b))) (.b (.b (.l 0xffff0000ff00c0c0c0c0c0c0c0c0) (.l 0xffff000000ff0000efefefefefefefef)) (.b (.l 0xff00000000000000e2e2e2e2e2e2e2e2) (.l 0x0)))) (.b (.b (.b (.l 0xffff0000000707070707070707) (.l 0xff00ffff00ffffffe1e1e1e1e1e1e1e1)) (.b (.l 0xffffff0000ff004040404040404040) (.l 0xffffffffff00ff004040404040404040))) (.b (.b (.l 0xff000000ffffff0101010101010101) (.l 0xffff00ffffff00000606060606060606)) (.b (.l 0xff000000ff0000ff1010101010101010) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x808080808080808) (.l 0xff0000ffff0000008686868686868686)) (.b (.l 0xff00ffffff00ff8686868686868686) (.l 0xffffff0000ff0000fcfcfcfcfcfcfcfc))) (.b (.b (.l 0xff0000ffffff0101010101010101) (.l 0xffff000000ff0000c4c4c4c4c4c4c4c4)) (.b (.l 0xff000000000000004040404040404040) (.l 0x0)))) (.b (.b (.b (.l 0xff000000000000000000000000) (.l 0xff00ffff0000ff00ebebebebebebebeb)) (.b (.l 0xffff0000ffffff1919191919191919) (.l 0xffffffff00ffff00e0e0e0e0e0e0e0e0))) (.b (.b (.l 0xff000000ff0000afafafafafafafaf) (.l 0xffff0000ffff00fff4f4f4f4f4f4f4f4)) (.b (.l 0xff00000000ffffffebebebebebebebeb) (.l 0x0))))) (.b (.b (.b (.b (.l 0xff00000000000000000000) (.l 0xff00ff00000000000000000000000000)) (.b (.l 0xffff00000000003b3b3b3b3b3b3b3b) (.l 0xffffff00ffff00ff9c9c9c9c9c9c9c9c))) (.b (.b (.l 0xffffff0000000606060606060606) (.l 0xffff000000ffffff0101010101010101)) (.b (.l 0xff000000000000ff0000000000000000) (.l 0x0)))) (.b (.b (.b (.l 0xffff0000008686868686868686) (.l 0xff00ffffff00ff00e6e6e6e6e6e6e6e6)) (.b (.l 0xffffffff0000001e1e1e1e1e1e1e1e) (.l 0xffffffffffff00ff9e9e9e9e9e9e9e9e))) (.b (.b (.l 0xff0000ffffffff0101010101010101) (.l 0xffff00ffffff0000efefefefefefefef)) (.b (.l 0xff000000ff00ffff1010101010101010) (.l 0x0))))))) (.b (.b (.b (.b (.b (.b (.l 0x202020202020202) (.l 0xff0000ffff0000002626262626262626)) (.b (.l 0xff00ffffff0000a6a6a6a6a6a6a6a6) (.l 0xffffff0000ff00008484848484848484))) (.b (.b (.l 0xffffffffff2f2f2f2f2f2f2f2f) (.l 0xffff000000ff00008484848484848484)) (.b (.l 0xff000000000000002020202020202020) (.l 0x0)))) (.b (.b (.b (.l 0xff0000000000000000000000) (.l 0xff00ffff0000ff00c0c0c0c0c0c0c0c0)) (.b (.l 0xffff0000ffff000000000000000000) (.l 0xffffffff00ffff004040404040404040))) (.b (.b (.l 0xff000000ff00008686868686868686) (.l 0xffff0000ffff0000e4e4e4e4e4e4e4e4)) (.b (.l 0xff00000000ffffff2b2b2b2b2b2b2b2b) (.l 0x0))))) (.b (.b (.b (.b (.l 0xff0000000000000000) (.l 0xff0000ffffffffff0707070707070707)) (.b (.l 0xffff00000000001a1a1a1a1a1a1a1a) (.l 0xffffff00ff00ffff1818181818181818))) (.b (.b (.l 0xffff00ffff004040404040404040) (.l 0xffff000000ff00ffe4e4e4e4e4e4e4e4)) (.b (.l 0xff00000000000000e8e8e8e8e8e8e8e8) (.l 0x0)))) (.b (.b (.b (.l 0xffff0000002626262626262626) (.l 0xff00ffffff00ff004040404040404040)) (.b (.l 0xffffff00ffff004040404040404040) (.l 0xffffffffff00fffff8f8f8f8f8f8f8f8))) (.b (.b (.l 0xff0000ff0000000000000000000000) (.l 0xffff00ffffff0000a6a6a6a6a6a6a6a6)) (.b (.l 0xff000000ff0000ff3b3b3b3b3b3b3b3b) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x2020202020202020) (.l 0xff0000ffff000000efefefefefefefef)) (.b (.l 0xff00ffffffffff8787878787878787) (.l 0xffffff00ff0000ff1010101010101010))) (.b (.b (.l 0xffff0000ff006060606060606060) (.l 0xffff000000ff0000e4e4e4e4e4e4e4e4)) (.b (.l 0xff00000000000000e0e0e0e0e0e0e0e0) (.l 0x0)))) (.b (.b (.b (.l 0xffff0000000000000000000000) (.l 0xff00ffff0000ffffe0e0e0e0e0e0e0e0)) (.b (.l 0xffff00ff0000001818181818181818) (.l 0xffffffffff0000ff1818181818181818))) (.b (.b (.l 0xff000000ff00ff8484848484848484) (.l 0xffff00ff00ff0000e4e4e4e4e4e4e4e4)) (.b (.l 0xff000000ff000000e0e0e0e0e0e0e0e0) (.l 0x0))))) (.b (.b (.b (.b (.l 0xffffff0303030303030303) (.l 0xff00ff0000ffffff0101010101010101)) (.b (.l 0xffff000000ff001818181818181818) (.l 0xffffff00ffffffff1919191919191919))) (.b (.b (.l 0xffffff00ff004646464646464646) (.l 0xffff0000ff0000000000000000000000)) (.b (.l 0xff0000000000ff00e0e0e0e0e0e0e0e0) (.l 0x0)))) (.b (.b (.b (.l 0xffff00ff000606060606060606) (.l 0xff00ffffff00fffff0f0f0f0f0f0f0f0)) (.b (.l 0xffffffffff00008686868686868686) (.l 0x0))) (.b (.b (.l 0xff00ffff0000000606060606060606) (.l 0xffff00ffffff00ff9696969696969696)) (.b (.l 0xff000000ffffffff0101010101010101) (.l 0x0)))))))) (.b (.b (.b (.b (.b (.b (.b (.l 0x101010101010101) (.l 0xff0000ffff0000000606060606060606)) (.b (.l 0xff00ffffff00008686868686868686) (.l 0xffffff0000000000f8f8f8f8f8f8f8f8))) (.b (.b (.l 0xffffffffff0707070707070707) (.l 0xffff000000ff00000000000000000000)) (.b (.l 0xff000000000000000000000000000000) (.l 0x0)))) (.b (.b (.b (.l 0xffffff2b2b2b2b2b2b2b2b) (.l 0xff00ffff0000ff006060606060606060)) (.b (.l 0xffff0000ff00009c9c9c9c9c9c9c9c) (.l 0xffffffff0000ff00f8f8f8f8f8f8f8f8))) (.b (.b (.l 0xff000000ff00008484848484848484) (.l 0xffff0000ffff00008484848484848484)) (.b (.l 0xff00000000ffffff2121212121212121) (.l 0x0))))) (.b (.b (.b (.b (.l 0x8080808080808080) (.l 0xff0000ffff0000ff1616161616161616)) (.b (.l 0xffff00000000001919191919191919) (.l 0xffffff00ff0000fff8f8f8f8f8f8f8f8))) (.b (.b (.l 0xffff0000ffff4040404040404040) (.l 0xffff000000ff00ff8484848484848484)) (.b (.l 0xff00000000000000e4e4e4e4e4e4e4e4) (.l 0x0)))) (.b (.b (.b (.l 0xffff0000000e0e0e0e0e0e0e0e) (.l 0xff00ffffff0000000606060606060606)) (.b (.l 0xffffff0000ff005858585858585858) (.l 0xffffffffff00ffff5858585858585858))) (.b (.b (.l 0xff000000ffffff8585858585858585) (.l 0xffff00ffffff00008686868686868686)) (.b (.l 0xff000000ff0000ff1818181818181818) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x1010101010101010) (.l 0xff0000ffff000000e6e6e6e6e6e6e6e6)) (.b (.l 0xff00ffffffff008686868686868686) (.l 0xffffff0000ffffff1919191919191919))) (.b (.b (.l 0xffff0000ff004040404040404040) (.l 0xffff000000ff0000e0e0e0e0e0e0e0e0)) (.b (.l 0xff000000000000008080808080808080) (.l 0x0)))) (.b (.b (.b (.l 0xff00ffffff0101010101010101) (.l 0xff00ffff0000ffff4040404040404040)) (.b (.l 0xffff0000ffffff3b3b3b3b3b3b3b3b) (.l 0xffffffff00ffff00e4e4e4e4e4e4e4e4))) (.b (.b (.l 0xff000000ff0000c4c4c4c4c4c4c4c4) (.l 0xffff0000ffffffff0101010101010101)) (.b (.l 0xff000000ff0000000000000000000000) (.l 0x0))))) (.b (.b (.b (.b (.l 0xffffff0101010101010101) (.l 0xff00ff0000000000e0e0e0e0e0e0e0e0)) (.b (.l 0xffff00000000ff1818181818181818) (.l 0xffffff00ffff00fffcfcfcfcfcfcfcfc))) (.b (.b (.l 0xffffff00ff004040404040404040) (.l 0xffff000000ffffffe5e5e5e5e5e5e5e5)) (.b (.l 0xff000000000000ffe0e0e0e0e0e0e0e0) (.l 0x0)))) (.b (.b (.b (.l 0xffff0000ff0606060606060606) (.l 0xff00ffffff00ffff5050505050505050)) (.b (.l 0xffffffff00ff004040404040404040) (.l 0xffffffffffffff00e6e6e6e6e6e6e6e6))) (.b (.b (.l 0xff00ff00ff00008484848484848484) (.l 0xffff00ffffff00ff8686868686868686)) (.b (.l 0xff000000ffff00ff1010101010101010) (.l 0x0))))))) (.b (.b (.b (.b (.b (.b (.l 0x404040404040404) (.l 0xff0000ffff0000002f2f2f2f2f2f2f2f)) (.b (.l 0xff00ffffff0000afafafafafafafaf) (.l 0xffffff0000ff0000e4e4e4e4e4e4e4e4))) (.b (.b (.l 0xff00000000000000000000000000) (.l 0xffff000000ff0000a4a4a4a4a4a4a4a4)) (.b (.l 0xff000000000000002b2b2b2b2b2b2b2b) (.l 0x0)))) (.b (.b (.b (.l 0xffffffff0101010101010101) (.l 0xff00ffff0000ff00e0e0e0e0e0e0e0e0)) (.b (.l 0xffff0000ffffff0101010101010101) (.l 0xffffffff00ffff00c4c4c4c4c4c4c4c4))) (.b (.b (.l 0xff000000ff0000a4a4a4a4a4a4a4a4) (.l 0xffff0000ffff00ff9494949494949494)) (.b (.l 0xff00000000ffffffe1e1e1e1e1e1e1e1) (.l 0x0))))) (.b (.b (.b (.b (.l 0xff000000000000000000) (.l 0xff0000ffffffffffe7e7e7e7e7e7e7e7)) (.b (.l 0xffff00000000003838383838383838) (.l 0xffffff00ffff00ff1818181818181818))) (.b (.b (.l 0xffff00ffffff4141414141414141) (.l 0xffff000000ffff00e4e4e4e4e4e4e4e4)) (.b (.l 0xff00000000000000ebebebebebebebeb) (.l 0x0)))) (.b (.b (.b (.l 0xffff0000002f2f2f2f2f2f2f2f) (.l 0xff00ffffff00ff00e0e0e0e0e0e0e0e0)) (.b (.l 0xffffff00ffff00c4c4c4c4c4c4c4c4) (.l 0xffffffffffff00008686868686868686))) (.b (.b (.l 0xff0000ffff00008484848484848484) (.l 0xffff00ffffff0000e6e6e6e6e6e6e6e6)) (.b (.l 0xff000000ff0000fff0f0f0f0f0f0f0f0) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x2b2b2b2b2b2b2b2b) (.l 0xff0000ffff0000ff0606060606060606)) (.b (.l 0xffff00000000000000000000000000) (.l 0xffffff00ff0000ff1818181818181818))) (.b (.b (.l 0xffff0000ff006b6b6b6b6b6b6b6b) (.l 0xffff000000ff0000e6e6e6e6e6e6e6e6)) (.b (.l 0xff00000000000000e1e1e1e1e1e1e1e1) (.l 0x0)))) (.b (.b (.b (.l 0xffff0000000606060606060606) (.l 0xff00ffff00ffff00e0e0e0e0e0e0e0e0)) (.b (.l 0xffffff000000001818181818181818) (.l 0xffffffffff0000ff1e1e1e1e1e1e1e1e))) (.b (.b (.l 0xff000000ffff008484848484848484) (.l 0xffff00ffff0000000606060606060606)) (.b (.l 0xff000000ff0000ff0000000000000000) (.l 0x0))))) (.b (.b (.b (.b (.l 0xffffff0909090909090909) (.l 0xff00ff00ff0000ff1010101010101010)) (.b (.l 0xffff0000ff00001818181818181818) (.l 0xffffffff0000ff004040404040404040))) (.b (.b (.l 0xff0000000000000000000000000000) (.l 0xffff0000ff000000e0e0e0e0e0e0e0e0)) (.b (.l 0xff00000000ff0000e0e0e0e0e0e0e0e0) (.l 0x0)))) (.b (.b (.b (.l 0xffffff00000606060606060606) (.l 0xffff0000000000000000000000000000)) (.b (.l 0xffffffffff00009e9e9e9e9e9e9e9e) (.l 0x0))) (.b (.b (.l 0xff00ffffff00000606060606060606) (.l 0xffff00ffffffffffe7e7e7e7e7e7e7e7)) (.b (.l 0xff000000ffffffff1111111111111111) (.l 0x0)))))))))

private def wireW (i : ℕ) : W := wGet 8 i wireArr

private def wireIdTree : IdBST :=
  (.n 0xff00000000ff0000e0e0e0e0e0e0e0e0 111 (.n 0xff000000ffff008484848484848484 55 (.n 0xffff0000002f2f2f2f2f2f2f2f 27 (.n 0xffffff0101010101010101 13 (.n 0x2020202020202020 6 (.n 0x404040404040404 3 (.n 0x101010101010101 1 (.n 0x0 0 .e .e) (.n 0x202020202020202 2 .e .e)) (.n 0x1010101010101010 5 (.n 0x808080808080808 4 .e .e) .e)) (.n 0xff0000000000000000 10 (.n 0x4040404040404040 8 (.n 0x2b2b2b2b2b2b2b2b 7 .e .e) (.n 0x8080808080808080 9 .e .e)) (.n 0xff00000000000000000000 12 (.n 0xff000000000000000000 11 .e .e) .e))) (.n 0xff000000000000000000000000 20 (.n 0xffffff2b2b2b2b2b2b2b2b 17 (.n 0xffffff0909090909090909 15 (.n 0xffffff0303030303030303 14 .e .e) (.n 0xffffff2121212121212121 16 .e .e)) (.n 0xffffffff0101010101010101 19 (.n 0xff0000000000000000000000 18 .e .e) .e)) (.n 0xffff0000000707070707070707 24 (.n 0xffff0000000000000000000000 22 (.n 0xff00ffffff0101010101010101 21 .e .e) (.n 0xffff0000000606060606060606 23 .e .e)) (.n 0xffff0000002626262626262626 26 (.n 0xffff0000000e0e0e0e0e0e0e0e 25 .e .e) .e)))) (.n 0xffff0000ffff4040404040404040 41 (.n 0xffffffffff2f2f2f2f2f2f2f2f 34 (.n 0xffffff00000606060606060606 31 (.n 0xffff0000ff0606060606060606 29 (.n 0xffff0000008686868686868686 28 .e .e) (.n 0xffff00ff000606060606060606 30 .e .e)) (.n 0xffffffffff0707070707070707 33 (.n 0xffffffffff0101010101010101 32 .e .e) .e)) (.n 0xffff0000ff006060606060606060 38 (.n 0xff0000ffffff0101010101010101 36 (.n 0xff00000000000000000000000000 35 .e .e) (.n 0xffff0000ff004040404040404040 37 .e .e)) (.n 0xffff0000ff00c0c0c0c0c0c0c0c0 40 (.n 0xffff0000ff006b6b6b6b6b6b6b6b 39 .e .e) .e))) (.n 0xff000000ff00000000000000000000 48 (.n 0xffffff00ff004040404040404040 45 (.n 0xffff00ffffff4141414141414141 43 (.n 0xffff00ffff004040404040404040 42 .e .e) (.n 0xffffff0000000606060606060606 44 .e .e)) (.n 0xff0000000000000000000000000000 47 (.n 0xffffff00ff004646464646464646 46 .e .e) .e)) (.n 0xff000000ff0000afafafafafafafaf 52 (.n 0xff000000ff00008686868686868686 50 (.n 0xff000000ff00008484848484848484 49 .e .e) (.n 0xff000000ff0000a4a4a4a4a4a4a4a4 51 .e .e)) (.n 0xff000000ff00ff8484848484848484 54 (.n 0xff000000ff0000c4c4c4c4c4c4c4c4 53 .e .e) .e))))) (.n 0xffff0000ffffff0101010101010101 83 (.n 0xff00ffffffff008686868686868686 69 (.n 0xff00ffff0000000606060606060606 62 (.n 0xff0000ffff00008484848484848484 59 (.n 0xff000000ffffff8585858585858585 57 (.n 0xff000000ffffff0101010101010101 56 .e .e) (.n 0xff0000ff0000000000000000000000 58 .e .e)) (.n 0xff00ff00ff00008484848484848484 61 (.n 0xff0000ffffffff0101010101010101 60 .e .e) .e)) (.n 0xff00ffffff0000a6a6a6a6a6a6a6a6 66 (.n 0xff00ffffff00008484848484848484 64 (.n 0xff00ffffff00000606060606060606 63 .e .e) (.n 0xff00ffffff00008686868686868686 65 .e .e)) (.n 0xff00ffffff00ff8686868686868686 68 (.n 0xff00ffffff0000afafafafafafafaf 67 .e .e) .e))) (.n 0xffff00000000003b3b3b3b3b3b3b3b 76 (.n 0xffff00000000001919191919191919 73 (.n 0xffff00000000000000000000000000 71 (.n 0xff00ffffffffff8787878787878787 70 .e .e) (.n 0xffff00000000001818181818181818 72 .e .e)) (.n 0xffff00000000003838383838383838 75 (.n 0xffff00000000001a1a1a1a1a1a1a1a 74 .e .e) .e)) (.n 0xffff0000ff00008484848484848484 80 (.n 0xffff000000ff001818181818181818 78 (.n 0xffff00000000ff1818181818181818 77 .e .e) (.n 0xffff0000ff00001818181818181818 79 .e .e)) (.n 0xffff0000ffff000000000000000000 82 (.n 0xffff0000ff00009c9c9c9c9c9c9c9c 81 .e .e) .e)))) (.n 0xff000000000000000000000000000000 97 (.n 0xffffff00ffff004040404040404040 90 (.n 0xffffff000000001818181818181818 87 (.n 0xffff0000ffffff3b3b3b3b3b3b3b3b 85 (.n 0xffff0000ffffff1919191919191919 84 .e .e) (.n 0xffff00ff0000001818181818181818 86 .e .e)) (.n 0xffffff0000ff005858585858585858 89 (.n 0xffffff0000ff004040404040404040 88 .e .e) .e)) (.n 0xffffffffff00008686868686868686 94 (.n 0xffffffff0000001e1e1e1e1e1e1e1e 92 (.n 0xffffff00ffff00c4c4c4c4c4c4c4c4 91 .e .e) (.n 0xffffffff00ff004040404040404040 93 .e .e)) (.n 0xffffffffffff00c6c6c6c6c6c6c6c6 96 (.n 0xffffffffff00009e9e9e9e9e9e9e9e 95 .e .e) .e))) (.n 0xff00000000000000e2e2e2e2e2e2e2e2 104 (.n 0xff000000000000008080808080808080 101 (.n 0xff000000000000002b2b2b2b2b2b2b2b 99 (.n 0xff000000000000002020202020202020 98 .e .e) (.n 0xff000000000000004040404040404040 100 .e .e)) (.n 0xff00000000000000e1e1e1e1e1e1e1e1 103 (.n 0xff00000000000000e0e0e0e0e0e0e0e0 102 .e .e) .e)) (.n 0xff000000000000ff0000000000000000 108 (.n 0xff00000000000000e8e8e8e8e8e8e8e8 106 (.n 0xff00000000000000e4e4e4e4e4e4e4e4 105 .e .e) (.n 0xff00000000000000ebebebebebebebeb 107 .e .e)) (.n 0xff0000000000ff00e0e0e0e0e0e0e0e0 110 (.n 0xff000000000000ffe0e0e0e0e0e0e0e0 109 .e .e) .e)))))) (.n 0xffff000000ff0000e6e6e6e6e6e6e6e6 167 (.n 0xff0000ffffffffffe7e7e7e7e7e7e7e7 139 (.n 0xff000000ffff00ff1010101010101010 125 (.n 0xff000000ff000000e0e0e0e0e0e0e0e0 118 (.n 0xff00000000ffffffe1e1e1e1e1e1e1e1 115 (.n 0xff00000000ffffff2121212121212121 113 (.n 0xff00000000ffffff0101010101010101 112 .e .e) (.n 0xff00000000ffffff2b2b2b2b2b2b2b2b 114 .e .e)) (.n 0xff000000ff0000000000000000000000 117 (.n 0xff00000000ffffffebebebebebebebeb 116 .e .e) .e)) (.n 0xff000000ff0000ff3b3b3b3b3b3b3b3b 122 (.n 0xff000000ff0000ff1010101010101010 120 (.n 0xff000000ff0000ff0000000000000000 119 .e .e) (.n 0xff000000ff0000ff1818181818181818 121 .e .e)) (.n 0xff000000ff00ffff1010101010101010 124 (.n 0xff000000ff0000fff0f0f0f0f0f0f0f0 123 .e .e) .e))) (.n 0xff0000ffff0000008686868686868686 132 (.n 0xff0000ffff0000000606060606060606 129 (.n 0xff000000ffffffff1111111111111111 127 (.n 0xff000000ffffffff0101010101010101 126 .e .e) (.n 0xff0000ff00000000e0e0e0e0e0e0e0e0 128 .e .e)) (.n 0xff0000ffff0000002f2f2f2f2f2f2f2f 131 (.n 0xff0000ffff0000002626262626262626 130 .e .e) .e)) (.n 0xff0000ffff0000ff1010101010101010 136 (.n 0xff0000ffff000000efefefefefefefef 134 (.n 0xff0000ffff000000e6e6e6e6e6e6e6e6 133 .e .e) (.n 0xff0000ffff0000ff0606060606060606 135 .e .e)) (.n 0xff0000ffffffffff0707070707070707 138 (.n 0xff0000ffff0000ff1616161616161616 137 .e .e) .e)))) (.n 0xff00ffffff0000000606060606060606 153 (.n 0xff00ffff0000ff00c0c0c0c0c0c0c0c0 146 (.n 0xff00ff00ff0000ff1010101010101010 143 (.n 0xff00ff0000000000e0e0e0e0e0e0e0e0 141 (.n 0xff00ff00000000000000000000000000 140 .e .e) (.n 0xff00ff0000ffffff0101010101010101 142 .e .e)) (.n 0xff00ffff0000ff006060606060606060 145 (.n 0xff00ffff0000ff004040404040404040 144 .e .e) .e)) (.n 0xff00ffff0000ffffe0e0e0e0e0e0e0e0 150 (.n 0xff00ffff0000ff00ebebebebebebebeb 148 (.n 0xff00ffff0000ff00e0e0e0e0e0e0e0e0 147 .e .e) (.n 0xff00ffff0000ffff4040404040404040 149 .e .e)) (.n 0xff00ffff00ffffffe1e1e1e1e1e1e1e1 152 (.n 0xff00ffff00ffff00e0e0e0e0e0e0e0e0 151 .e .e) .e))) (.n 0xffff000000000000e0e0e0e0e0e0e0e0 160 (.n 0xff00ffffff00ffff5050505050505050 157 (.n 0xff00ffffff00ff00e0e0e0e0e0e0e0e0 155 (.n 0xff00ffffff00ff004040404040404040 154 .e .e) (.n 0xff00ffffff00ff00e6e6e6e6e6e6e6e6 156 .e .e)) (.n 0xffff0000000000000000000000000000 159 (.n 0xff00ffffff00fffff0f0f0f0f0f0f0f0 158 .e .e) .e)) (.n 0xffff000000ff0000c4c4c4c4c4c4c4c4 164 (.n 0xffff000000ff00008484848484848484 162 (.n 0xffff000000ff00000000000000000000 161 .e .e) (.n 0xffff000000ff0000a4a4a4a4a4a4a4a4 163 .e .e)) (.n 0xffff000000ff0000e4e4e4e4e4e4e4e4 166 (.n 0xffff000000ff0000e0e0e0e0e0e0e0e0 165 .e .e) .e))))) (.n 0xffffff0000ff0000e4e4e4e4e4e4e4e4 195 (.n 0xffff0000ffffffff0101010101010101 181 (.n 0xffff0000ff0000000000000000000000 174 (.n 0xffff000000ffff00e4e4e4e4e4e4e4e4 171 (.n 0xffff000000ff00ff8484848484848484 169 (.n 0xffff000000ff0000efefefefefefefef 168 .e .e) (.n 0xffff000000ff00ffe4e4e4e4e4e4e4e4 170 .e .e)) (.n 0xffff000000ffffffe5e5e5e5e5e5e5e5 173 (.n 0xffff000000ffffff0101010101010101 172 .e .e) .e)) (.n 0xffff0000ffff0000e4e4e4e4e4e4e4e4 178 (.n 0xffff0000ff0000ff1010101010101010 176 (.n 0xffff0000ff000000e0e0e0e0e0e0e0e0 175 .e .e) (.n 0xffff0000ffff00008484848484848484 177 .e .e)) (.n 0xffff0000ffff00fff4f4f4f4f4f4f4f4 180 (.n 0xffff0000ffff00ff9494949494949494 179 .e .e) .e))) (.n 0xffff00ffffff0000efefefefefefefef 188 (.n 0xffff00ffffff00008686868686868686 185 (.n 0xffff00ffff0000000606060606060606 183 (.n 0xffff00ff00ff0000e4e4e4e4e4e4e4e4 182 .e .e) (.n 0xffff00ffffff00000606060606060606 184 .e .e)) (.n 0xffff00ffffff0000e6e6e6e6e6e6e6e6 187 (.n 0xffff00ffffff0000a6a6a6a6a6a6a6a6 186 .e .e) .e)) (.n 0xffffff00000000001818181818181818 192 (.n 0xffff00ffffff00ff9696969696969696 190 (.n 0xffff00ffffff00ff8686868686868686 189 .e .e) (.n 0xffff00ffffffffffe7e7e7e7e7e7e7e7 191 .e .e)) (.n 0xffffff0000ff00008484848484848484 194 (.n 0xffffff0000000000f8f8f8f8f8f8f8f8 193 .e .e) .e)))) (.n 0xffffffff0000ff00f8f8f8f8f8f8f8f8 209 (.n 0xffffff00ff00ffff1818181818181818 202 (.n 0xffffff00ff0000ff1818181818181818 199 (.n 0xffffff0000ffffff1919191919191919 197 (.n 0xffffff0000ff0000fcfcfcfcfcfcfcfc 196 .e .e) (.n 0xffffff00ff0000ff1010101010101010 198 .e .e)) (.n 0xffffff00ff0000fff8f8f8f8f8f8f8f8 201 (.n 0xffffff00ff0000ff3b3b3b3b3b3b3b3b 200 .e .e) .e)) (.n 0xffffff00ffffffff1919191919191919 206 (.n 0xffffff00ffff00ff9c9c9c9c9c9c9c9c 204 (.n 0xffffff00ffff00ff1818181818181818 203 .e .e) (.n 0xffffff00ffff00fffcfcfcfcfcfcfcfc 205 .e .e)) (.n 0xffffffff0000ff00e0e0e0e0e0e0e0e0 208 (.n 0xffffffff0000ff004040404040404040 207 .e .e) .e))) (.n 0xffffffffff00ff004040404040404040 216 (.n 0xffffffff00ffff00e4e4e4e4e4e4e4e4 213 (.n 0xffffffff00ffff00c4c4c4c4c4c4c4c4 211 (.n 0xffffffff00ffff004040404040404040 210 .e .e) (.n 0xffffffff00ffff00e0e0e0e0e0e0e0e0 212 .e .e)) (.n 0xffffffffff0000ff1e1e1e1e1e1e1e1e 215 (.n 0xffffffffff0000ff1818181818181818 214 .e .e) .e)) (.n 0xffffffffffff00008686868686868686 219 (.n 0xffffffffff00fffff8f8f8f8f8f8f8f8 218 (.n 0xffffffffff00ffff5858585858585858 217 .e .e) .e) (.n 0xffffffffffffff00e6e6e6e6e6e6e6e6 221 (.n 0xffffffffffff00ff9e9e9e9e9e9e9e9e 220 .e .e) .e)))))))

private def encode : List ℕ → ℕ
  | [] => 0
  | x :: xs => (x + 1) + 256 * encode xs

private def decode : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, c =>
    if c == 0 then []
    else ((c % 256) - 1) :: decode fuel (c / 256)

private theorem decode_encode : ∀ (fuel : ℕ) (xs : List ℕ),
    xs.length ≤ fuel → (∀ x ∈ xs, x + 1 < 256) → decode fuel (encode xs) = xs := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs hl _
    cases xs with
    | nil => rfl
    | cons => simp at hl
  | succ fuel ih =>
    intro xs hl hb
    cases xs with
    | nil => simp [encode, decode]
    | cons x xs =>
      have hx : x + 1 < 256 := hb x (by simp)
      have hne : (x + 1) + 256 * encode xs ≠ 0 := by omega
      have hmod : ((x + 1) + 256 * encode xs) % 256 = x + 1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      have hdiv : ((x + 1) + 256 * encode xs) / 256 = encode xs := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 256), Nat.div_eq_of_lt hx, Nat.zero_add]
      simp only [encode, decode, beq_iff_eq, hne, ite_false, hmod, Nat.add_sub_cancel, hdiv]
      congr 1
      exact ih xs (by simp at hl; omega) (fun y hy => hb y (by simp [hy]))

private def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

private theorem insertNat_length (x : ℕ) (xs : List ℕ) :
    (insertNat x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertNat]
    split_ifs <;> simp [ih]

private theorem mem_insertNat (x y : ℕ) (xs : List ℕ) :
    y ∈ insertNat x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertNat]
  | cons z zs ih =>
    simp only [insertNat]
    split_ifs with h
    · simp
    · simp only [List.mem_cons, ih]; tauto

private def sortNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

private theorem sortNat_length (xs : List ℕ) : (sortNat xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortNat, insertNat_length, ih]

private theorem mem_sortNat (y : ℕ) (xs : List ℕ) : y ∈ sortNat xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [sortNat]
  | cons x xs ih => simp [sortNat, mem_insertNat, ih]

private def strictSorted : List W → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x.toNat < y.toNat) && strictSorted (y :: rest)

private theorem strictSorted_lt {x : W} {xs : List W}
    (h : strictSorted (x :: xs) = true) : ∀ y ∈ xs, x.toNat < y.toNat := by
  induction xs generalizing x with
  | nil => intro y hy; simp at hy
  | cons z zs ih =>
    simp only [strictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 y hy)

private theorem strictSorted_nodup {ws : List W} (h : strictSorted ws = true) : ws.Nodup := by
  induction ws with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hlt := strictSorted_lt h
      simp only [strictSorted, Bool.and_eq_true] at h
      exact List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl _ (hlt x hm), ih h.2⟩

private def inDead (tbl : BST) (w : W) (keptIds : List ℕ) : Bool :=
  match idOf w wireIdTree with
  | none => false
  | some wid =>
    wireW wid == w &&
    decide (wid + 1 < 256) &&
    let nxt := sortNat (wid :: keptIds)
    decide (nxt.length ≤ 10) &&
    bstMem (encode nxt) tbl

private def checkPair (tbl : BST) (rem : ℕ) (aId bId : ℕ) (rIds : List ℕ) : Bool :=
  let a := wireW aId
  let b := wireW bId
  let r := rIds.map wireW
  let base := cuts r
  let sa := sep a
  let sb := sep b
  let lenR := rIds.length
  (ops a b).all fun w =>
    if w == a || w == b || r.elem w then true
    else
      let v := sep w ||| base
      (!(decide (lenR ≤ rem) && v == allP) || inDead tbl w rIds) &&
      (!(decide (lenR + 1 ≤ rem) && (v ||| sa) == allP) || inDead tbl w (aId :: rIds)) &&
      (!(decide (lenR + 1 ≤ rem) && (v ||| sb) == allP) || inDead tbl w (bId :: rIds)) &&
      (!(decide (lenR + 2 ≤ rem) && (v ||| sa ||| sb) == allP) || inDead tbl w (aId :: bId :: rIds))

private def checkState (tbl : BST) (rem : ℕ) (code : ℕ) : Bool :=
  let ids := decode 10 code
  let ws := ids.map wireW
  strictSorted ws &&
  !(ws == [goal]) &&
  ids.all (fun i => decide (i + 1 < 256)) &&
  (pairs ids).all (fun (aId, bId, rIds) => checkPair tbl rem aId bId rIds)

private def dead_0 : BST :=
  .e

private def dead_1 : BST :=
  .e

private def dead_2 : BST :=
  (.n 0xda8f42 (.n 0xd3c822 (.n 0xcfbe26 (.n 0xcf9642 .e .e) .e) (.n 0xd6c821 (.n 0xd5c822 .e .e) .e)) (.n 0xddd90e (.n 0xddb626 (.n 0xdcda0e .e .e) .e) (.n 0xded70e (.n 0xdec816 .e .e) .e)))

private def dead_3_c0 : BST :=
  (.n 0xc894400e (.n 0xc8676116 (.n 0xbe795526 (.n 0x96795542 (.n 0x94795322 (.n 0x78554226 .e .e) .e) (.n 0x99795318 (.n 0x96804942 .e .e) .e)) (.n 0xc867472b (.n 0xc867462c (.n 0xbe804926 .e .e) .e) (.n 0xc8675c21 (.n 0xc8675b22 .e .e) .e))) (.n 0xc891420e (.n 0xc87f4226 (.n 0xc8724226 (.n 0xc8714226 .e .e) .e) (.n 0xc88f4226 (.n 0xc8865c16 .e .e) .e)) (.n 0xc8943122 (.n 0xc892420e (.n 0xc8917142 .e .e) .e) (.n 0xc8943221 .e .e)))) (.n 0xc8a72f16 (.n 0xc89d3216 (.n 0xc8983222 (.n 0xc896420e (.n 0xc8944216 .e .e) .e) (.n 0xc89b420e (.n 0xc8995c22 .e .e) .e)) (.n 0xc8a72621 (.n 0xc8a62622 (.n 0xc8a22622 .e .e) .e) (.n 0xc8a72b22 .e .e))) (.n 0xc8ba910e (.n 0xc8b9260e (.n 0xc8b64226 (.n 0xc8ad4226 .e .e) .e) (.n 0xc8ba7126 (.n 0xc8ba260e .e .e) .e)) (.n 0xc8be260e (.n 0xc8bc2616 (.n 0xc8bb260e .e .e) .e) (.n 0xcb67422c .e .e)))))

private def dead_3_c1 : BST :=
  (.n 0xd6c8170e (.n 0xcf973218 (.n 0xcf6e4226 (.n 0xcf67422a (.n 0xcca72622 (.n 0xcc943222 .e .e) .e) (.n 0xcf6d4226 (.n 0xcf674526 .e .e) .e)) (.n 0xcf943718 (.n 0xcf94321e (.n 0xcf883226 .e .e) .e) (.n 0xcf963218 .e .e))) (.n 0xd3c8180e (.n 0xcfaa2618 (.n 0xcfa72a18 (.n 0xcfa7261e .e .e) .e) (.n 0xd0c8420e (.n 0xcfab2618 .e .e) .e)) (.n 0xd5c8180e (.n 0xd5795522 (.n 0xd5794922 .e .e) .e) (.n 0xd6794921 .e .e)))) (.n 0xd9c8420e (.n 0xd794420e (.n 0xd6c89922 (.n 0xd6c82c22 (.n 0xd6c81816 .e .e) .e) (.n 0xd7865c0e (.n 0xd767610e .e .e) .e)) (.n 0xd7bc260e (.n 0xd7a72f0e (.n 0xd79d320e .e .e) .e) (.n 0xd7d6180e .e .e))) (.n 0xddaf260e (.n 0xda9a320e (.n 0xda8f3218 (.n 0xda8d420e .e .e) .e) (.n 0xdcc8260e (.n 0xdac3180e .e .e) .e)) (.n 0xde89490e (.n 0xde79580e (.n 0xde794916 .e .e) .e) (.n 0xdec8150e .e .e)))))

private def dead_3 : BST :=
  (.n 0xcc674726 dead_3_c0 dead_3_c1)

private def dead_4_c0 : BST :=
  (.n 0x7974554026 (.n 0x7967554526 (.n 0x796749472b (.n 0x784942260e (.n 0xc891420e (.n 0xc8714226 .e .e) (.n 0xc8ba260e .e .e)) (.n 0x7855322622 (.n 0x7855322618 .e .e) (.n 0x796749462c .e .e))) (.n 0x7967532c18 (.n 0x7967504726 (.n 0x79674f422c .e .e) (.n 0x7967532622 .e .e)) (.n 0x796755422a (.n 0x7967544226 .e .e) .e))) (.n 0x796761580e (.n 0x79675c4921 (.n 0x79675b4922 (.n 0x79675a4225 .e .e) (.n 0x79675b5522 .e .e)) (.n 0x7967614916 (.n 0x79675f5a0e .e .e) .e)) (.n 0x7971554226 (.n 0x796e554226 (.n 0x796d554226 .e .e) (.n 0x7971494226 .e .e)) (.n 0x7974532618 (.n 0x7972494226 .e .e) .e)))) (.n 0x896761490e (.n 0x8067494526 (.n 0x7e67494726 (.n 0x7975554226 (.n 0x79745b5518 .e .e) (.n 0x7d6749422c .e .e)) (.n 0x806749422a (.n 0x7f79494226 .e .e) .e)) (.n 0x86795c580e (.n 0x806e494226 (.n 0x806d494226 .e .e) (.n 0x86795c4916 .e .e)) (.n 0x8880493226 (.n 0x8879553226 .e .e) .e))) (.n 0x917955420e (.n 0x8c79554226 (.n 0x8a7f493226 (.n 0x89865c490e .e .e) (.n 0x8b79553226 .e .e)) (.n 0x9179553222 (.n 0x917949420e .e .e) .e)) (.n 0x9479493221 (.n 0x927949420e (.n 0x9179714942 .e .e) (.n 0x9479493122 .e .e)) (.n 0x9479494216 (.n 0x947949400e .e .e) .e)))))

private def dead_4_c1 : BST :=
  (.n 0x9d79493216 (.n 0x948949420e (.n 0x947955422c (.n 0x947955321e (.n 0x9479543218 (.n 0x947953180e .e .e) (.n 0x9479553122 .e .e)) (.n 0x947955400e (.n 0x9479553718 .e .e) (.n 0x9479554222 .e .e))) (.n 0x947e493222 (.n 0x94795c5418 (.n 0x947958420e .e .e) (.n 0x94795c5522 .e .e)) (.n 0x9480493718 (.n 0x948049321e .e .e) .e))) (.n 0x9879493222 (.n 0x9680493218 (.n 0x967949420e (.n 0x948a493214 .e .e) (.n 0x9679553218 .e .e)) (.n 0x9780493218 (.n 0x9779553218 .e .e) .e)) (.n 0x9b7949420e (.n 0x99795c4922 (.n 0x9979554226 .e .e) (.n 0x99795c5518 .e .e)) (.n 0x9c8a49320e (.n 0x9b8a49320e .e .e) .e)))) (.n 0xa77955261e (.n 0xa679492622 (.n 0x9e715c4918 (.n 0x9d8949320e (.n 0x9d7958320e .e .e) (.n 0x9e71494226 .e .e)) (.n 0xa379552622 (.n 0x9e825c490e .e .e) .e)) (.n 0xa779492f16 (.n 0xa779492621 (.n 0xa679552622 .e .e) (.n 0xa779492b22 .e .e)) (.n 0xa779542618 (.n 0xa779502622 .e .e) .e))) (.n 0xa780492a18 (.n 0xa779582f0e (.n 0xa779552a18 (.n 0xa779552623 .e .e) (.n 0xa779554726 .e .e)) (.n 0xa78049261e (.n 0xa77e492622 .e .e) .e)) (.n 0xaa80492618 (.n 0xa794795522 (.n 0xa789492f0e .e .e) (.n 0xaa79552618 .e .e)) (.n 0xab80492618 (.n 0xab79552618 .e .e) .e)))))

private def dead_4_c2 : BST :=
  (.n 0xc867322b22 (.n 0xc19179420e (.n 0xbc79552622 (.n 0xba9179490e (.n 0xba7955260e (.n 0xba7949260e .e .e) (.n 0xba79714926 .e .e)) (.n 0xbb7949260e (.n 0xba9e49260e .e .e) (.n 0xbc79492616 .e .e))) (.n 0xbe7949260e (.n 0xbc7958260e (.n 0xbc79554726 .e .e) (.n 0xbc8949260e .e .e)) (.n 0xc179714226 (.n 0xc079554226 .e .e) .e))) (.n 0xc7a726180e (.n 0xc76742260e (.n 0xc679714226 (.n 0xc1ba79260e .e .e) (.n 0xc68b793226 .e .e)) (.n 0xc7945c180e (.n 0xc79432180e .e .e) .e)) (.n 0xc86642260e (.n 0xc86342260e (.n 0xc86242260e .e .e) (.n 0xc86542260e .e .e)) (.n 0xc867322621 (.n 0xc867312622 .e .e) .e)))) (.n 0xc867422b0e (.n 0xc86742260e (.n 0xc8673a2b18 (.n 0xc867322f16 (.n 0xc867322c1f .e .e) (.n 0xc867382c18 .e .e)) (.n 0xc86741260e (.n 0xc86740260e .e .e) .e)) (.n 0xc867422625 (.n 0xc867422614 (.n 0xc867422611 .e .e) (.n 0xc867422616 .e .e)) (.n 0xc867422a0e (.n 0xc86742270e .e .e) .e))) (.n 0xc86746260e (.n 0xc867423d26 (.n 0xc867422e0e (.n 0xc867422c0c .e .e) (.n 0xc867423926 .e .e)) (.n 0xc86745260e (.n 0xc86743260e .e .e) .e)) (.n 0xc8675c170e (.n 0xc86759420e (.n 0xc86747260d .e .e) (.n 0xc8675b180e .e .e)) (.n 0xc8675c2c22 (.n 0xc8675c1816 .e .e) .e)))))

private def dead_4_c3 : BST :=
  (.n 0xc879714226 (.n 0xc87142260e (.n 0xc86f42260e (.n 0xc86942260e (.n 0xc86761150e (.n 0xc8675f260e .e .e) (.n 0xc86842260e .e .e)) (.n 0xc86d42260e (.n 0xc86a42260e .e .e) (.n 0xc86e42260e .e .e))) (.n 0xc871322622 (.n 0xc87042260e (.n 0xc870322622 .e .e) (.n 0xc871322618 .e .e)) (.n 0xc871422608 (.n 0xc871422601 .e .e) .e))) (.n 0xc872322618 (.n 0xc8715c2618 (.n 0xc871423226 (.n 0xc871422618 .e .e) (.n 0xc871494226 .e .e)) (.n 0xc871674226 (.n 0xc871624226 .e .e) .e)) (.n 0xc8745c2622 (.n 0xc874422622 (.n 0xc874422612 .e .e) (.n 0xc874554226 .e .e)) (.n 0xc87742260e (.n 0xc87642260e .e .e) .e)))) (.n 0xc88832260e (.n 0xc8825c260e (.n 0xc8815c180e (.n 0xc880744226 (.n 0xc87f322618 .e .e) (.n 0xc88142260e .e .e)) (.n 0xc88242260e (.n 0xc88232260e .e .e) .e)) (.n 0xc886322616 (.n 0xc88332260e (.n 0xc882713226 .e .e) (.n 0xc88532260e .e .e)) (.n 0xc8865c150e (.n 0xc8863e260e .e .e) .e))) (.n 0xc89132180e (.n 0xc88d42260e (.n 0xc88b713226 (.n 0xc88b32260e .e .e) (.n 0xc88c42260e .e .e)) (.n 0xc88f322618 (.n 0xc88e42260e .e .e) .e)) (.n 0xc89142180e (.n 0xc891420e01 (.n 0xc89132220e .e .e) (.n 0xc891420e08 .e .e)) (.n 0xc89142320e (.n 0xc89142260e .e .e) .e)))))

private def dead_4_c4 : BST :=
  (.n 0xc894393218 (.n 0xc89432190e (.n 0xc89332180e (.n 0xc891713218 (.n 0xc89162420e (.n 0xc8915c180e .e .e) (.n 0xc89167420e .e .e)) (.n 0xc89182320e (.n 0xc89179420e .e .e) (.n 0xc89232180e .e .e))) (.n 0xc89432180f (.n 0xc89432170e (.n 0xc89431180e .e .e) (.n 0xc89432180e .e .e)) (.n 0xc894321816 (.n 0xc894321814 .e .e) .e))) (.n 0xc894322c22 (.n 0xc89432220d (.n 0xc894321f0e (.n 0xc894321e0e .e .e) (.n 0xc89432200e .e .e)) (.n 0xc894322518 (.n 0xc894322212 .e .e) .e)) (.n 0xc89436180e (.n 0xc89433180e (.n 0xc894322d0e .e .e) (.n 0xc89434180e .e .e)) (.n 0xc89438180e (.n 0xc89437180e .e .e) .e)))) (.n 0xc8945d420e (.n 0xc89442280e (.n 0xc89442150e (.n 0xc8943e180e (.n 0xc8943c180e .e .e) (.n 0xc8943f320e .e .e)) (.n 0xc89442220e (.n 0xc894421c0e .e .e) .e)) (.n 0xc894553222 (.n 0xc894422f0e (.n 0xc894422c0e .e .e) (.n 0xc89451180e .e .e)) (.n 0xc8945c220e (.n 0xc8945a420e .e .e) .e))) (.n 0xc8948f3218 (.n 0xc894803222 (.n 0xc894713218 (.n 0xc89461180e .e .e) (.n 0xc894743222 .e .e)) (.n 0xc8948a420e (.n 0xc89482320e .e .e) .e)) (.n 0xc899322622 (.n 0xc89732180e (.n 0xc89632180e .e .e) (.n 0xc89832180e .e .e)) (.n 0xc8995c180e (.n 0xc89942260e .e .e) .e)))))

private def dead_4_c5 : BST :=
  (.n 0xc8a7261e0e (.n 0xc8a382260e (.n 0xc8a042260e (.n 0xc89c32180e (.n 0xc89a94320e (.n 0xc89a32260e .e .e) (.n 0xc89b32180e .e .e)) (.n 0xc89d42260e (.n 0xc89d32150e .e .e) (.n 0xc89e94420e .e .e))) (.n 0xc8a326220e (.n 0xc8a226180e (.n 0xc8a142260e .e .e) (.n 0xc8a326180e .e .e)) (.n 0xc8a3712618 (.n 0xc8a342260e .e .e) .e))) (.n 0xc8a726180e (.n 0xc8a526180e (.n 0xc8a394180e (.n 0xc8a391180e .e .e) (.n 0xc8a426180e .e .e)) (.n 0xc8a726170e (.n 0xc8a626180e .e .e) .e)) (.n 0xc8a726190e (.n 0xc8a7261814 (.n 0xc8a726180f .e .e) (.n 0xc8a7261816 .e .e)) (.n 0xc8a7261d0e (.n 0xc8a7261b0e .e .e) .e)))) (.n 0xc8a7392618 (.n 0xc8a729180e (.n 0xc8a7262212 (.n 0xc8a726200e (.n 0xc8a7261f0e .e .e) (.n 0xc8a726220d .e .e)) (.n 0xc8a727180e (.n 0xc8a7262518 .e .e) .e)) (.n 0xc8a72d260e (.n 0xc8a72b180e (.n 0xc8a72a180e .e .e) (.n 0xc8a72c2622 .e .e)) (.n 0xc8a72f150e (.n 0xc8a72e180e .e .e) .e))) (.n 0xc8a7802622 (.n 0xc8a759180e (.n 0xc8a747260e (.n 0xc8a73f260e .e .e) (.n 0xc8a7552622 .e .e)) (.n 0xc8a7742622 (.n 0xc8a7712618 .e .e) .e)) (.n 0xc8a826180e (.n 0xc8a791180e (.n 0xc8a782260e .e .e) (.n 0xc8a794220e .e .e)) (.n 0xc8ab26180e (.n 0xc8aa26180e .e .e) .e)))))

private def dead_4_c6 : BST :=
  (.n 0xc8bc5d260e (.n 0xc8ba42260e (.n 0xc8b726180e (.n 0xc8af42260e (.n 0xc8ada72618 (.n 0xc8ad322618 .e .e) (.n 0xc8ae42260e .e .e)) (.n 0xc8b226180e (.n 0xc8b042260e .e .e) (.n 0xc8b326180e .e .e))) (.n 0xc8ba260e08 (.n 0xc8b8a7260e (.n 0xc8b832260e .e .e) (.n 0xc8ba260e01 .e .e)) (.n 0xc8ba32260e (.n 0xc8ba26180e .e .e) .e))) (.n 0xc8bc26150e (.n 0xc8ba79260e (.n 0xc8ba62260e (.n 0xc8ba49260e .e .e) (.n 0xc8ba67260e .e .e)) (.n 0xc8baa3260e (.n 0xc8ba82260e .e .e) .e)) (.n 0xc8bc42260e (.n 0xc8bc261c0e (.n 0xc8bc26180e .e .e) (.n 0xc8bc26220e .e .e)) (.n 0xc8bc47260e (.n 0xc8bc44260e .e .e) .e)))) (.n 0xcc673a2618 (.n 0xc8c394180e (.n 0xc8bfbc260e (.n 0xc8bc8a260e (.n 0xc8bc60260e .e .e) (.n 0xc8bc94180e .e .e)) (.n 0xc8c326180e (.n 0xc8c042260e .e .e) .e)) (.n 0xcb9432180e (.n 0xcb67322c18 (.n 0xc8c426180e .e .e) (.n 0xcb6742260e .e .e)) (.n 0xcc67322622 (.n 0xcba726180e .e .e) .e))) (.n 0xcf6742260b (.n 0xcf6732261e (.n 0xcc9432180e (.n 0xcc6742260e .e .e) (.n 0xcca726180e .e .e)) (.n 0xcf67372618 (.n 0xcf67322a18 .e .e) .e)) (.n 0xcf9432180b (.n 0xcf6e322618 (.n 0xcf6d322618 .e .e) (.n 0xcf79744226 .e .e)) (.n 0xcfa726180b (.n 0xcf94793222 .e .e) .e)))))

private def dead_4_c7 : BST :=
  (.n 0xd6c828180e (.n 0xd679542618 (.n 0xd4c826180e (.n 0xd0c832180e (.n 0xcfc8943222 (.n 0xcfc8744226 .e .e) (.n 0xcfc8a72622 .e .e)) (.n 0xd1c832180e (.n 0xd0c8a7180e .e .e) .e)) (.n 0xd67949170e (.n 0xd57949180e (.n 0xd4c891180e .e .e) (.n 0xd57955180e .e .e)) (.n 0xd679492c22 (.n 0xd679491816 .e .e) .e))) (.n 0xd699794922 (.n 0xd68949180e (.n 0xd679552c18 (.n 0xd679552622 .e .e) (.n 0xd67958180e .e .e)) (.n 0xd694795522 (.n 0xd694795418 .e .e) .e)) (.n 0xd6c818150e (.n 0xd6c726180e (.n 0xd699795518 .e .e) (.n 0xd6c794180e .e .e)) (.n 0xd6c826220e (.n 0xd6c826180e .e .e) .e)))) (.n 0xd78632260e (.n 0xd6c899180e (.n 0xd6c894180e (.n 0xd6c842260e (.n 0xd6c82c180e .e .e) (.n 0xd6c85a180e .e .e)) (.n 0xd6c895180e (.n 0xd6c894220e .e .e) .e)) (.n 0xd767322f0e (.n 0xd6c89f180e (.n 0xd6c89e180e .e .e) (.n 0xd6d2c8180e .e .e)) (.n 0xd7675c180e (.n 0xd76742260e .e .e) .e))) (.n 0xdad6c8180e (.n 0xd8c8bc260e (.n 0xd7a726180e (.n 0xd79432180e .e .e) (.n 0xd8c894420e .e .e)) (.n 0xdac894420e (.n 0xda8d32180e .e .e) .e)) (.n 0xdec826180e (.n 0xddc8bc260e (.n 0xdbd6c8180e .e .e) (.n 0xde7949150e .e .e)) (.n 0xdec894180e (.n 0xdec842260e .e .e) .e)))))

private def dead_4 : BST :=
  (.n 0xc89149420e (.n 0xae79554226 (.n 0x9479503222 dead_4_c0 dead_4_c1) (.n 0xc8675e420e dead_4_c2 dead_4_c3)) (.n 0xc8ac26180e (.n 0xc899943222 dead_4_c4 dead_4_c5) (.n 0xcfa7792622 dead_4_c6 dead_4_c7)))

private def dead_5_c0 : BST :=
  (.n 0x79624942260e (.n 0xc89432220e (.n 0xc86242260e (.n 0x9479553222 (.n 0x7974554226 (.n 0x7971494226 .e .e) (.n 0x917949420e .e .e)) (.n 0xba7949260e (.n 0xa779552622 .e .e) .e)) (.n 0xc88232260e (.n 0xc874322622 (.n 0xc871322618 .e .e) (.n 0xc87442260e .e .e)) (.n 0xc89132180e (.n 0xc88642260e .e .e) .e))) (.n 0xc8a794180e (.n 0xc8a326180e (.n 0xc89442260e (.n 0xc89442180e .e .e) (.n 0xc8945c180e .e .e)) (.n 0xc8a742260e (.n 0xc8a726220e .e .e) .e)) (.n 0xd6c894180e (.n 0xc8bc42260e (.n 0xc8bc26180e .e .e) (.n 0xd6c826180e .e .e)) (.n 0x78493226220e (.n 0x78493226180e .e .e) .e)))) (.n 0x7967493a2b18 (.n 0x79674842260e (.n 0x79644942260e (.n 0x79625542260e (.n 0x796255322622 .e .e) (.n 0x79634942260e .e .e)) (.n 0x79664942260e (.n 0x79654942260e .e .e) .e)) (.n 0x796749322c1f (.n 0x796749322621 (.n 0x796749312622 .e .e) (.n 0x796749322b22 .e .e)) (.n 0x796749382c18 (.n 0x796749322f16 .e .e) .e))) (.n 0x796749422616 (.n 0x796749422610 (.n 0x79674941260e (.n 0x79674940260e .e .e) (.n 0x79674942260e .e .e)) (.n 0x796749422614 (.n 0x796749422611 .e .e) .e)) (.n 0x796749422a0e (.n 0x79674942270e (.n 0x796749422625 .e .e) .e) (.n 0x796749422c0c (.n 0x796749422b0e .e .e) .e)))))

private def dead_5_c1 : BST :=
  (.n 0x796755423a26 (.n 0x796752392618 (.n 0x79674c42260e (.n 0x79674946260e (.n 0x79674943260e (.n 0x796749423926 .e .e) (.n 0x79674945260e .e .e)) (.n 0x79674a42260e (.n 0x79674947260d .e .e) .e)) (.n 0x796750322622 (.n 0x79674f322c18 (.n 0x79674e42260e .e .e) (.n 0x79674f42260e .e .e)) (.n 0x79675042260e (.n 0x7967503a2618 .e .e) .e))) (.n 0x796755372618 (.n 0x79675532261e (.n 0x796754322618 (.n 0x79675326180e .e .e) (.n 0x796755312622 .e .e)) (.n 0x796755322a18 (.n 0x796755322623 .e .e) .e)) (.n 0x796755422612 (.n 0x79675542260b (.n 0x79675540260e .e .e) .e) (.n 0x796755422c26 (.n 0x796755422622 .e .e) .e)))) (.n 0x79675b49180e (.n 0x79675842260e (.n 0x796756322623 (.n 0x796755474226 (.n 0x796755473226 .e .e) (.n 0x796756322622 .e .e)) (.n 0x796758322f0e (.n 0x79675742260e .e .e) .e)) (.n 0x79675a322d0e (.n 0x79675952180e (.n 0x79675949420e .e .e) (.n 0x79675a322518 .e .e)) (.n 0x79675a51180e (.n 0x79675a42240e .e .e) .e))) (.n 0x79675c552c18 (.n 0x79675c492c22 (.n 0x79675c49170e (.n 0x79675b55180e .e .e) (.n 0x79675c491816 .e .e)) (.n 0x79675c552622 (.n 0x79675c542618 .e .e) .e)) (.n 0x79676149150e (.n 0x79675f49260e (.n 0x79675c58180e .e .e) .e) (.n 0x79694942260e (.n 0x79684942260e .e .e) .e)))))

private def dead_5_c2 : BST :=
  (.n 0x797449422622 (.n 0x797149422601 (.n 0x796e55322618 (.n 0x796d4942260e (.n 0x796c55322622 (.n 0x796b4942260e .e .e) (.n 0x796c5542260e .e .e)) (.n 0x796e4942260e (.n 0x796d55322618 .e .e) .e)) (.n 0x797149322618 (.n 0x797049322622 (.n 0x796f4942260e .e .e) (.n 0x79704942260e .e .e)) (.n 0x797149322622 (.n 0x79714932261c .e .e) .e))) (.n 0x79715c492618 (.n 0x797149423226 (.n 0x79714942260e (.n 0x797149422608 .e .e) (.n 0x797149422618 .e .e)) (.n 0x797155322618 (.n 0x79714d322618 .e .e) .e)) (.n 0x797349322618 (.n 0x797167494226 (.n 0x797162494226 .e .e) (.n 0x797249322618 .e .e)) (.n 0x797449422612 (.n 0x797449322623 .e .e) .e)))) (.n 0x797467554226 (.n 0x79745542260e (.n 0x797455322622 (.n 0x797455312618 (.n 0x79744d322622 .e .e) (.n 0x79745532261c .e .e)) (.n 0x797455422608 (.n 0x797455422601 .e .e) .e)) (.n 0x797456322618 (.n 0x797455423226 (.n 0x797455422618 .e .e) (.n 0x797455494226 .e .e)) (.n 0x79745c552618 (.n 0x79745c492622 .e .e) .e))) (.n 0x79774942260e (.n 0x797555322618 (.n 0x797549322623 (.n 0x797549322622 .e .e) (.n 0x79754942260e .e .e)) (.n 0x79764942260e (.n 0x797556322618 .e .e) .e)) (.n 0x7d6749322c18 (.n 0x7c7149322618 (.n 0x7a674942260e .e .e) .e) (.n 0x7e6749322622 (.n 0x7d674942260e .e .e) .e)))))

private def dead_5_c3 : BST :=
  (.n 0x86795832260e (.n 0x82794942260e (.n 0x806d49322618 (.n 0x806749322a18 (.n 0x7f7949322618 (.n 0x7e674942260e .e .e) (.n 0x80674932261e .e .e)) (.n 0x80674942260b (.n 0x806749372618 .e .e) .e)) (.n 0x81795c49180e (.n 0x807974494226 (.n 0x806e49322618 .e .e) (.n 0x81794942260e .e .e)) (.n 0x827949322612 (.n 0x82794932260e .e .e) .e))) (.n 0x84794932260e (.n 0x827971493226 (.n 0x82795532260e (.n 0x82794d32260e .e .e) (.n 0x82795c49260e .e .e)) (.n 0x83794932260e (.n 0x827c4932260e .e .e) .e)) (.n 0x8679493e260e (.n 0x867949322616 (.n 0x85794932260e .e .e) .e) (.n 0x86795542260e (.n 0x867955322622 .e .e) .e)))) (.n 0x8c794942260e (.n 0x89864932260e (.n 0x896749322f0e (.n 0x87794942260e (.n 0x86795c49150e .e .e) (.n 0x88794932260e .e .e)) (.n 0x89675c49180e (.n 0x89674942260e .e .e) .e)) (.n 0x8a774932260e (.n 0x8a6749322e0e (.n 0x8a6749322614 .e .e) (.n 0x8a764932260e .e .e)) (.n 0x8b7971493226 (.n 0x8b794932260e .e .e) .e))) (.n 0x917949321c0e (.n 0x90674942260e (.n 0x8c7955322622 (.n 0x8c7955322618 .e .e) (.n 0x8e794942260e .e .e)) (.n 0x917949321812 (.n 0x91794932180e .e .e) .e)) (.n 0x917949420e08 (.n 0x917949420e01 (.n 0x91794932220e .e .e) .e) (.n 0x91794942260e (.n 0x91794942180e .e .e) .e)))))

private def dead_5_c4 : BST :=
  (.n 0x94794933180e (.n 0x94794932180f (.n 0x91827949320e (.n 0x91796249420e (.n 0x91795532180e (.n 0x91794d32180e .e .e) (.n 0x91795c49180e .e .e)) (.n 0x917971493218 (.n 0x91796749420e .e .e) .e)) (.n 0x94794931180e (.n 0x93794932180e (.n 0x92794932180e .e .e) (.n 0x94794832180e .e .e)) (.n 0x94794932180e (.n 0x94794932170e .e .e) .e))) (.n 0x947949321f0e (.n 0x94794932190e (.n 0x947949321814 (.n 0x947949321810 .e .e) (.n 0x947949321816 .e .e)) (.n 0x947949321e0e (.n 0x947949321a0e .e .e) .e)) (.n 0x947949322518 (.n 0x94794932220d (.n 0x94794932200e .e .e) (.n 0x947949322212 .e .e)) (.n 0x947949322d0e (.n 0x947949322c22 .e .e) .e)))) (.n 0x947949422f0e (.n 0x9479493e180e (.n 0x94794938180e (.n 0x94794936180e (.n 0x94794934180e .e .e) (.n 0x94794937180e .e .e)) (.n 0x9479493c180e (.n 0x947949393218 .e .e) .e)) (.n 0x94794942220e (.n 0x94794942150e (.n 0x9479493f320e .e .e) (.n 0x947949421c0e .e .e)) (.n 0x947949422c0e (.n 0x94794942280e .e .e) .e))) (.n 0x94795531180e (.n 0x94794f32180e (.n 0x94794b32180e (.n 0x94794a32180e .e .e) (.n 0x94794e32180e .e .e)) (.n 0x94795149180e (.n 0x94795032180e .e .e) .e)) (.n 0x947955322201 (.n 0x947955321812 (.n 0x94795532180b .e .e) .e) (.n 0x94795532220e (.n 0x947955322208 .e .e) .e)))))

private def dead_5_c5 : BST :=
  (.n 0x94827949320e (.n 0x94795c4d180e (.n 0x94795732180e (.n 0x94795542180e (.n 0x947955322c18 (.n 0x947955322622 .e .e) (.n 0x9479553a3218 .e .e)) (.n 0x947955493222 (.n 0x94795542260e .e .e) .e)) (.n 0x94795c491812 (.n 0x94795a49420e (.n 0x94795832180e .e .e) (.n 0x94795c48180e .e .e)) (.n 0x94795c49220e (.n 0x94795c491c0e .e .e) .e))) (.n 0x947974553218 (.n 0x947967553222 (.n 0x94795d49420e (.n 0x94795c55180e .e .e) (.n 0x94796149180e .e .e)) (.n 0x947974493222 (.n 0x947971493218 .e .e) .e)) (.n 0x947e4932180e (.n 0x947d4932180e (.n 0x947a4932180e .e .e) .e) (.n 0x948079493222 (.n 0x94804932180b .e .e) .e)))) (.n 0x999479493222 (.n 0x96794932180e (.n 0x94904932180e (.n 0x948a4932130e (.n 0x94894932180e .e .e) (.n 0x948a7949420e .e .e)) (.n 0x95795c49180e (.n 0x95794942260e .e .e) .e)) (.n 0x99794942260e (.n 0x98794932180e (.n 0x97794932180e .e .e) (.n 0x997949322622 .e .e)) (.n 0x99795c49180e (.n 0x997955322618 .e .e) .e))) (.n 0x9e625c49180e (.n 0x9d794932150e (.n 0x9b794932180e (.n 0x999479553218 .e .e) (.n 0x9c794932180e .e .e)) (.n 0x9e624942260e (.n 0x9d794942260e .e .e) .e)) (.n 0x9e947949420e (.n 0x9e824932260e (.n 0x9e7149322618 .e .e) .e) (.n 0xa3794926180e (.n 0xa1794942260e .e .e) .e)))))

private def dead_5_c6 : BST :=
  (.n 0xa7794926200e (.n 0xa6795526180e (.n 0xa3827949260e (.n 0xa3794d26180e (.n 0xa3794926220e (.n 0xa37949261c0e .e .e) (.n 0xa3794942260e .e .e)) (.n 0xa37971492618 (.n 0xa3795526180e .e .e) .e)) (.n 0xa4794926180e (.n 0xa3947949180e (.n 0xa3917949180e .e .e) (.n 0xa39e4926180e .e .e)) (.n 0xa6794926180e (.n 0xa5794926180e .e .e) .e))) (.n 0xa77949261816 (.n 0xa7794926180f (.n 0xa7794926170e (.n 0xa7794826180e .e .e) (.n 0xa7794926180e .e .e)) (.n 0xa77949261814 (.n 0xa77949261810 .e .e) .e)) (.n 0xa77949261d0e (.n 0xa77949261a0e (.n 0xa7794926190e .e .e) (.n 0xa77949261b0e .e .e)) (.n 0xa77949261f0e (.n 0xa77949261e0e .e .e) .e)))) (.n 0xa779493f260e (.n 0xa779492a180e (.n 0xa77949262518 (.n 0xa77949262212 (.n 0xa7794926220d .e .e) (.n 0xa7794926230e .e .e)) (.n 0xa7794929180e (.n 0xa7794927180e .e .e) .e)) (.n 0xa779492e180e (.n 0xa779492c2622 (.n 0xa779492b180e .e .e) (.n 0xa779492d260e .e .e)) (.n 0xa77949392618 (.n 0xa779492f150e .e .e) .e))) (.n 0xa7794e26180e (.n 0xa7794a26180e (.n 0xa7794944260e (.n 0xa77949422612 .e .e) (.n 0xa7794947260e .e .e)) (.n 0xa7794d42260e (.n 0xa7794b26180e .e .e) .e)) (.n 0xa7795526180b (.n 0xa7795026180e (.n 0xa7794f26180e .e .e) .e) (.n 0xa77955261c0e (.n 0xa77955261812 .e .e) .e)))))

private def dead_5_c7 : BST :=
  (.n 0xa8794926180e (.n 0xa77974492622 (.n 0xa7795542260e (.n 0xa779552c2618 (.n 0xa7795526220e (.n 0xa77955262208 .e .e) (.n 0xa77955262218 .e .e)) (.n 0xa779553a2618 (.n 0xa77955322622 .e .e) .e)) (.n 0xa7795949180e (.n 0xa7795726180e (.n 0xa77955492622 .e .e) (.n 0xa7795826180e .e .e)) (.n 0xa77971492618 (.n 0xa77967552622 .e .e) .e))) (.n 0xa7827949260e (.n 0xa77e4926180e (.n 0xa77a4926180e (.n 0xa77974552618 .e .e) (.n 0xa77d4926180e .e .e)) (.n 0xa78079492622 (.n 0xa7804926180b .e .e) .e)) (.n 0xa7917949180e (.n 0xa7904926180e (.n 0xa7894926180e .e .e) .e) (.n 0xa7947955180e (.n 0xa7947949220e .e .e) .e)))) (.n 0xba7949260e01 (.n 0xaea779552618 (.n 0xac794926180e (.n 0xaa794926180e (.n 0xa9794942260e .e .e) (.n 0xab794926180e .e .e)) (.n 0xae7955322618 (.n 0xae794942260e .e .e) .e)) (.n 0xb2794926180e (.n 0xb1944932180e (.n 0xb1674942260e .e .e) (.n 0xb1a74926180e .e .e)) (.n 0xb7794926180e (.n 0xb3794926180e .e .e) .e))) (.n 0xba827949260e (.n 0xba794942260e (.n 0xba794926180e (.n 0xba7949260e08 .e .e) (.n 0xba794932260e .e .e)) (.n 0xba796749260e (.n 0xba796249260e .e .e) .e)) (.n 0xbc794926180e (.n 0xbc794926150e (.n 0xbaa37949260e .e .e) .e) (.n 0xbc794926220e (.n 0xbc7949261c0e .e .e) .e)))))

private def dead_5_c8 : BST :=
  (.n 0xc8624226180e (.n 0xc17971322618 (.n 0xbc8a7949260e (.n 0xbc795542260e (.n 0xbc794947260e (.n 0xbc794944260e .e .e) (.n 0xbc795526180e .e .e)) (.n 0xbc796049260e (.n 0xbc795d49260e .e .e) .e)) (.n 0xc0794942260e (.n 0xbd794942260e (.n 0xbc947949180e .e .e) (.n 0xbfbc7949260e .e .e)) (.n 0xc1796742260e (.n 0xc1796242260e .e .e) .e))) (.n 0xc67971322618 (.n 0xc1a37926180e (.n 0xc1917932180e (.n 0xc1827932260e .e .e) (.n 0xc1947932180e .e .e)) (.n 0xc4794926180e (.n 0xc1a77926180e .e .e) .e)) (.n 0xc8623226220e (.n 0xc7675c26180e (.n 0xc7673226180e .e .e) (.n 0xc8623226180e .e .e)) (.n 0xc86242260e08 (.n 0xc86242260e01 .e .e) .e)))) (.n 0xc8673226190e (.n 0xc8673126180e (.n 0xc8633226180e (.n 0xc8624942260e (.n 0xc8624232260e .e .e) (.n 0xc8625c26180e .e .e)) (.n 0xc8663226180e (.n 0xc8653226180e .e .e) .e)) (.n 0xc86732261811 (.n 0xc8673226180e (.n 0xc8673226170e .e .e) (.n 0xc8673226180f .e .e)) (.n 0xc86732261816 (.n 0xc86732261814 .e .e) .e))) (.n 0xc86732262212 (.n 0xc86732261f0e (.n 0xc86732261d0e (.n 0xc86732261b0e .e .e) (.n 0xc86732261e0e .e .e)) (.n 0xc8673226220d (.n 0xc8673226200e .e .e) .e)) (.n 0xc8673229180e (.n 0xc8673227180e (.n 0xc86732262518 .e .e) .e) (.n 0xc867322b180e (.n 0xc867322a180e .e .e) .e)))))

private def dead_5_c9 : BST :=
  (.n 0xc8674226120e (.n 0xc8673f32260e (.n 0xc8673626180e (.n 0xc867322f150e (.n 0xc867322d260e (.n 0xc867322c2622 .e .e) (.n 0xc867322e180e .e .e)) (.n 0xc8673426180e (.n 0xc8673326180e .e .e) .e)) (.n 0xc8673a26180d (.n 0xc8673826180e (.n 0xc8673726180e .e .e) (.n 0xc86739322618 .e .e)) (.n 0xc8673e26180e (.n 0xc8673c26180e .e .e) .e))) (.n 0xc86742260e07 (.n 0xc86742260e04 (.n 0xc86742260e02 (.n 0xc86742260e01 .e .e) (.n 0xc86742260e03 .e .e)) (.n 0xc86742260e06 (.n 0xc86742260e05 .e .e) .e)) (.n 0xc86742260e0b (.n 0xc86742260e0a (.n 0xc86742260e09 .e .e) .e) (.n 0xc86742260e0d (.n 0xc86742260e0c .e .e) .e)))) (.n 0xc8674732260e (.n 0xc867422c260e (.n 0xc8674226220e (.n 0xc8674226150e (.n 0xc8674226130e .e .e) (.n 0xc86742261c0e .e .e)) (.n 0xc8674228260e (.n 0xc8674226240e .e .e) .e)) (.n 0xc867423a260e (.n 0xc8674230260e (.n 0xc867422f260e .e .e) (.n 0xc8674235260e .e .e)) (.n 0xc8674442260e (.n 0xc867423b260e .e .e) .e))) (.n 0xc8675932180e (.n 0xc8675242260e (.n 0xc8674d42260e (.n 0xc8674742260e .e .e) (.n 0xc8675126180e .e .e)) (.n 0xc8675542260e (.n 0xc86755322622 .e .e) .e)) (.n 0xc8675c26220e (.n 0xc8675c18150e (.n 0xc8675a42260e .e .e) .e) (.n 0xc8675c2c180e (.n 0xc8675c28180e .e .e) .e)))))

private def dead_5_c10 : BST :=
  (.n 0xc8744226180e (.n 0xc8703226180e (.n 0xc8683226180e (.n 0xc8676126180e (.n 0xc8675d42260e (.n 0xc8675c5a180e .e .e) (.n 0xc8676042260e .e .e)) (.n 0xc8676242260e (.n 0xc8676142260e .e .e) .e)) (.n 0xc86d3226180e (.n 0xc86a3226180e (.n 0xc8693226180e .e .e) (.n 0xc86c6742260e .e .e)) (.n 0xc86f3226180e (.n 0xc86e3226180e .e .e) .e))) (.n 0xc87432261812 (.n 0xc87149322618 (.n 0xc87132261808 (.n 0xc87132261801 .e .e) (.n 0xc8713226180e .e .e)) (.n 0xc87167322618 (.n 0xc87162322618 .e .e) .e)) (.n 0xc87432262218 (.n 0xc87432262208 (.n 0xc87432262201 .e .e) (.n 0xc8743226220e .e .e)) (.n 0xc87442260e08 (.n 0xc87442260e01 .e .e) .e)))) (.n 0xc8797442260e (.n 0xc8746742260e (.n 0xc87455322618 (.n 0xc87449322622 (.n 0xc8744232260e .e .e) (.n 0xc8744942260e .e .e)) (.n 0xc87467322622 (.n 0xc8745c26180e .e .e) .e)) (.n 0xc8796c42260e (.n 0xc8773226180e (.n 0xc8763226180e .e .e) (.n 0xc8796242260e .e .e)) (.n 0xc87974322622 (.n 0xc87971322618 .e .e) .e))) (.n 0xc88232260e01 (.n 0xc8806742260e (.n 0xc87c6742260e (.n 0xc87b6742260e .e .e) (.n 0xc88067322622 .e .e)) (.n 0xc8813226180e (.n 0xc88074322618 .e .e) .e)) (.n 0xc8824932260e (.n 0xc8823226180e (.n 0xc88232260e08 .e .e) .e) (.n 0xc8826732260e (.n 0xc8826232260e .e .e) .e)))))

private def dead_5_c11 : BST :=
  (.n 0xc89432180e02 (.n 0xc88a8632260e (.n 0xc8864232260e (.n 0xc88642260e01 (.n 0xc88632261c0e (.n 0xc8863226150e .e .e) (.n 0xc8863226220e .e .e)) (.n 0xc8864226180e (.n 0xc88642260e08 .e .e) .e)) (.n 0xc8866742260e (.n 0xc8865c26180e (.n 0xc8864942260e .e .e) (.n 0xc8865d32260e .e .e)) (.n 0xc88a6742260e (.n 0xc8867942260e .e .e) .e))) (.n 0xc8913226180e (.n 0xc88e3226180e (.n 0xc88c3226220e (.n 0xc88c3226180e .e .e) (.n 0xc88d3226180e .e .e)) (.n 0xc89132180e08 (.n 0xc89132180e01 .e .e) .e)) (.n 0xc8916732180e (.n 0xc8916232180e (.n 0xc8914932180e .e .e) .e) (.n 0xc89432180e01 (.n 0xc8917932180e .e .e) .e)))) (.n 0xc894321c180e (.n 0xc89432180e0a (.n 0xc89432180e06 (.n 0xc89432180e04 (.n 0xc89432180e03 .e .e) (.n 0xc89432180e05 .e .e)) (.n 0xc89432180e09 (.n 0xc89432180e07 .e .e) .e)) (.n 0xc8943218120e (.n 0xc89432180e0c (.n 0xc89432180e0b .e .e) (.n 0xc89432180e0d .e .e)) (.n 0xc8943218150e (.n 0xc8943218130e .e .e) .e))) (.n 0xc894322c180e (.n 0xc8943224180e (.n 0xc89432220e08 (.n 0xc89432220e01 .e .e) (.n 0xc8943222180e .e .e)) (.n 0xc8943228180e (.n 0xc8943226220e .e .e) .e)) (.n 0xc8943532180e (.n 0xc8943230180e (.n 0xc894322f180e .e .e) .e) (.n 0xc89442180e01 (.n 0xc8943a32180e .e .e) .e)))))

private def dead_5_c12 : BST :=
  (.n 0xc8947942260e (.n 0xc8945c180e08 (.n 0xc8944942180e (.n 0xc8944232180e (.n 0xc89442260e08 (.n 0xc89442260e01 .e .e) (.n 0xc8944226180e .e .e)) (.n 0xc8944932220e (.n 0xc8944232260e .e .e) .e)) (.n 0xc8945532180e (.n 0xc8944d32180e (.n 0xc8944942260e .e .e) (.n 0xc8945232180e .e .e)) (.n 0xc8945c180e01 (.n 0xc8945a32180e .e .e) .e))) (.n 0xc8946742180e (.n 0xc8945d32180e (.n 0xc8945c32180e (.n 0xc8945c26180e .e .e) (.n 0xc8945c49180e .e .e)) (.n 0xc8946732220e (.n 0xc8946232180e .e .e) .e)) (.n 0xc8947432180e (.n 0xc894675c180e (.n 0xc8946742260e .e .e) (.n 0xc8946c32180e .e .e)) (.n 0xc8947942180e (.n 0xc8947932220e .e .e) .e)))) (.n 0xc89e675c180e (.n 0xc8948d32180e (.n 0xc8948032180e (.n 0xc8947b32180e (.n 0xc894795c180e .e .e) (.n 0xc8947c32180e .e .e)) (.n 0xc8948a32180e (.n 0xc8948632180e .e .e) .e)) (.n 0xc89d3226180e (.n 0xc8993226180e (.n 0xc8959432180e .e .e) (.n 0xc8999432180e .e .e)) (.n 0xc89e6742260e (.n 0xc89d9432180e .e .e) .e))) (.n 0xc8a33226180e (.n 0xc8a13226180e (.n 0xc89f9432180e (.n 0xc89e9432180e .e .e) (.n 0xc8a03226180e .e .e)) (.n 0xc8a326180e08 (.n 0xc8a326180e01 .e .e) .e)) (.n 0xc8a36726180e (.n 0xc8a36226180e (.n 0xc8a34926180e .e .e) .e) (.n 0xc8a726180e01 (.n 0xc8a37926180e .e .e) .e)))))

private def dead_5_c13 : BST :=
  (.n 0xc8a742260e08 (.n 0xc8a7261c180e (.n 0xc8a726180e0a (.n 0xc8a726180e06 (.n 0xc8a726180e04 (.n 0xc8a726180e03 .e .e) (.n 0xc8a726180e05 .e .e)) (.n 0xc8a726180e09 (.n 0xc8a726180e07 .e .e) .e)) (.n 0xc8a72618120e (.n 0xc8a726180e0c (.n 0xc8a726180e0b .e .e) (.n 0xc8a726180e0d .e .e)) (.n 0xc8a72618150e (.n 0xc8a72618130e .e .e) .e))) (.n 0xc8a72f26180e (.n 0xc8a72624180e (.n 0xc8a726220e08 (.n 0xc8a726220e01 .e .e) (.n 0xc8a72622180e .e .e)) (.n 0xc8a72c26180e (.n 0xc8a72826180e .e .e) .e)) (.n 0xc8a73526180e (.n 0xc8a73226220e (.n 0xc8a73026180e .e .e) .e) (.n 0xc8a742260e01 (.n 0xc8a73a26180e .e .e) .e)))) (.n 0xc8a76c26180e (.n 0xc8a75526180e (.n 0xc8a74942260e (.n 0xc8a74232260e (.n 0xc8a74226180e .e .e) (.n 0xc8a74926220e .e .e)) (.n 0xc8a75226180e (.n 0xc8a74d26180e .e .e) .e)) (.n 0xc8a76226180e (.n 0xc8a75c26180e (.n 0xc8a75a26180e .e .e) (.n 0xc8a75d26180e .e .e)) (.n 0xc8a76742260e (.n 0xc8a76726220e .e .e) .e))) (.n 0xc8a78026180e (.n 0xc8a77942260e (.n 0xc8a779261c0e (.n 0xc8a77426180e .e .e) (.n 0xc8a77926220e .e .e)) (.n 0xc8a77c26180e (.n 0xc8a77b26180e .e .e) .e)) (.n 0xc8a794180e01 (.n 0xc8a78a26180e (.n 0xc8a78626180e .e .e) .e) (.n 0xc8a79426180e (.n 0xc8a794180e08 .e .e) .e)))))

private def dead_5_c14 : BST :=
  (.n 0xc8bca726180e (.n 0xc8bc26180e08 (.n 0xc8ae3226180e (.n 0xc8a79e26180e (.n 0xc8a79467180e (.n 0xc8a79449180e .e .e) (.n 0xc8a79479180e .e .e)) (.n 0xc8a9a726180e (.n 0xc8a7a026180e .e .e) .e)) (.n 0xc8b4a726180e (.n 0xc8b46742260e (.n 0xc8aea726180e .e .e) (.n 0xc8b49432180e .e .e)) (.n 0xc8bc26180e01 (.n 0xc8b5a726180e .e .e) .e))) (.n 0xc8bc4942260e (.n 0xc8bc4226180e (.n 0xc8bc42260e01 (.n 0xc8bc3226180e .e .e) (.n 0xc8bc42260e08 .e .e)) (.n 0xc8bc4926180e (.n 0xc8bc4232260e .e .e) .e)) (.n 0xc8bc7926180e (.n 0xc8bc6742260e (.n 0xc8bc6726180e .e .e) .e) (.n 0xc8bc8626180e (.n 0xc8bc7942260e .e .e) .e)))) (.n 0xcdc86742260e (.n 0xc9c89432180e (.n 0xc8c2a726180e (.n 0xc8c26742260e (.n 0xc8bf6742260e .e .e) (.n 0xc8c29432180e .e .e)) (.n 0xc9c86742260e (.n 0xc8c5a726180e .e .e) .e)) (.n 0xcac8a726180e (.n 0xcac86742260e (.n 0xc9c8a726180e .e .e) (.n 0xcac89432180e .e .e)) (.n 0xcc673226180e (.n 0xcb673226180e .e .e) .e))) (.n 0xcf7974322618 (.n 0xcf673226180b (.n 0xcdc8a726180e (.n 0xcdc89432180e .e .e) (.n 0xcec8a726180e .e .e)) (.n 0xcf796742260e (.n 0xcf7967322622 .e .e) .e)) (.n 0xcfc867322622 (.n 0xcfa77926180e (.n 0xcf947932180e .e .e) .e) (.n 0xcfc874322618 (.n 0xcfc86742260e .e .e) .e)))))

private def dead_5_c15 : BST :=
  (.n 0xd6c84926180e (.n 0xd6795526180e (.n 0xd6794918150e (.n 0xd4794926180e (.n 0xd1794932180e (.n 0xcfc8a726180e .e .e) (.n 0xd2c89432180e .e .e)) (.n 0xd6794826180e (.n 0xd4917949180e .e .e) .e)) (.n 0xd6794928180e (.n 0xd67949261c0e (.n 0xd6794926180e .e .e) (.n 0xd6794926220e .e .e)) (.n 0xd6794942260e (.n 0xd679492c180e .e .e) .e))) (.n 0xd6997949180e (.n 0xd6947949220e (.n 0xd6947948180e (.n 0xd6795a49180e .e .e) (.n 0xd6947949180e .e .e)) (.n 0xd6957949180e (.n 0xd6947955180e .e .e) .e)) (.n 0xd6c826180e01 (.n 0xd69f7949180e (.n 0xd69e7949180e .e .e) .e) (.n 0xd6c83226180e (.n 0xd6c826180e08 .e .e) .e)))) (.n 0xd8c86742260e (.n 0xd6c89432180e (.n 0xd6c894180e01 (.n 0xd6c86726180e (.n 0xd6c85c26180e .e .e) (.n 0xd6c87926180e .e .e)) (.n 0xd6c89426180e (.n 0xd6c894180e08 .e .e) .e)) (.n 0xd6c8a726180e (.n 0xd6c89467180e (.n 0xd6c89449180e .e .e) (.n 0xd6c89479180e .e .e)) (.n 0xd7673226180e (.n 0xd6d27949180e .e .e) .e))) (.n 0xdac8a726180e (.n 0xdac86742260e (.n 0xd8c89432180e (.n 0xd8c88632260e .e .e) (.n 0xd8c8a726180e .e .e)) (.n 0xdac89432180e (.n 0xdac8675c180e .e .e) .e)) (.n 0xde794926180e (.n 0xddc86742260e (.n 0xdbc89432180e .e .e) .e) (.n 0xde947949180e (.n 0xde794942260e .e .e) .e)))))

private def dead_5 : BST :=
  (.n 0xbc794942260e (.n 0x91794942320e (.n 0x796a4942260e (.n 0x796749422e0e dead_5_c0 dead_5_c1) (.n 0x7e67493a2618 dead_5_c2 dead_5_c3)) (.n 0xa37949261812 (.n 0x947955322218 dead_5_c4 dead_5_c5) (.n 0xa77955262201 dead_5_c6 dead_5_c7))) (.n 0xc89442180e08 (.n 0xc8675c42260e (.n 0xc867322c180c dead_5_c8 dead_5_c9) (.n 0xc8827932260e dead_5_c10 dead_5_c11)) (.n 0xc8a79432180e (.n 0xc8a726180e02 dead_5_c12 dead_5_c13) (.n 0xcfc89432180e dead_5_c14 dead_5_c15))))

private def dead_6_c0 : BST :=
  (.n 0xc8796742260e (.n 0x94795c49180e (.n 0x79744942260e (.n 0x796755322622 (.n 0xc8a726180e (.n 0xc89432180e (.n 0xc86742260e .e .e) .e) (.n 0x79624942260e .e .e)) (.n 0x797149322618 (.n 0x796c4942260e (.n 0x79675542260e .e .e) .e) (.n 0x797449322622 .e .e))) (.n 0x94794932220e (.n 0x86794942260e (.n 0x82794932260e (.n 0x797455322618 .e .e) .e) (.n 0x91794932180e .e .e)) (.n 0x94794942260e (.n 0x94794942180e .e .e) (.n 0x94795532180e .e .e)))) (.n 0xc8623226180e (.n 0xa7795526180e (.n 0xa7794926220e (.n 0xa77949261c0e (.n 0xa3794926180e .e .e) .e) (.n 0xa7794942260e .e .e)) (.n 0xbc794926180e (.n 0xa7947949180e .e .e) (.n 0xbc794942260e .e .e))) (.n 0xc8674232260e (.n 0xc86742260e08 (.n 0xc86742260e01 (.n 0xc8673226220e .e .e) .e) (.n 0xc8674226180e .e .e)) (.n 0xc8675c26180e (.n 0xc8674942260e .e .e) (.n 0xc8743226180e .e .e))))) (.n 0x79624932261c0e (.n 0xc8a726180e08 (.n 0xc8944932180e (.n 0xc89432180e08 (.n 0xc89432180e01 (.n 0xc8863226180e .e .e) .e) (.n 0xc8943226180e .e .e)) (.n 0xc8947932180e (.n 0xc8946732180e .e .e) (.n 0xc8a726180e01 .e .e))) (.n 0xd6794926180e (.n 0xc8a76726180e (.n 0xc8a74926180e (.n 0xc8a73226180e .e .e) .e) (.n 0xc8a77926180e .e .e)) (.n 0x7962493226180e (.n 0xd6947949180e .e .e) (.n 0x79624932261812 .e .e)))) (.n 0x7963493226180e (.n 0x7962494232260e (.n 0x79624942260e08 (.n 0x79624942260e01 (.n 0x7962493226220e .e .e) .e) (.n 0x7962494226180e .e .e)) (.n 0x7962553226180e (.n 0x79624d3226180e .e .e) (.n 0x79625c4926180e .e .e))) (.n 0x7967493126180e (.n 0x7966493226180e (.n 0x7965493226180e (.n 0x7964493226180e .e .e) .e) (.n 0x7967483226180e .e .e)) (.n 0x7967493226180f (.n 0x7967493226170e .e .e) (.n 0x79674932261810 .e .e))))))

private def dead_6_c1 : BST :=
  (.n 0x79674942260e02 (.n 0x796749322a180e (.n 0x79674932261f0e (.n 0x79674932261b0e (.n 0x7967493226190e (.n 0x79674932261816 (.n 0x79674932261814 .e .e) .e) (.n 0x79674932261a0e .e .e)) (.n 0x79674932261d0e (.n 0x79674932261c12 .e .e) (.n 0x79674932261e0e .e .e))) (.n 0x79674932262312 (.n 0x79674932262212 (.n 0x7967493226220d (.n 0x7967493226200e .e .e) .e) (.n 0x7967493226230e .e .e)) (.n 0x7967493227180e (.n 0x79674932262518 .e .e) (.n 0x7967493229180e .e .e)))) (.n 0x7967493626180e (.n 0x796749322e180e (.n 0x796749322c2622 (.n 0x796749322c180c (.n 0x796749322b180e .e .e) .e) (.n 0x796749322d260e .e .e)) (.n 0x7967493326180e (.n 0x796749322f150e .e .e) (.n 0x7967493426180e .e .e))) (.n 0x7967493c26180e (.n 0x79674939322618 (.n 0x7967493826180e (.n 0x7967493726180e .e .e) .e) (.n 0x7967493a26180d .e .e)) (.n 0x7967493f32260e (.n 0x7967493e26180e .e .e) (.n 0x79674942260e01 .e .e))))) (.n 0x796749422c260e (.n 0x79674942260e0c (.n 0x79674942260e07 (.n 0x79674942260e05 (.n 0x79674942260e04 (.n 0x79674942260e03 .e .e) .e) (.n 0x79674942260e06 .e .e)) (.n 0x79674942260e0a (.n 0x79674942260e09 .e .e) (.n 0x79674942260e0b .e .e))) (.n 0x79674942261c0e (.n 0x7967494226130e (.n 0x7967494226120e (.n 0x79674942260e0d .e .e) .e) (.n 0x7967494226150e .e .e)) (.n 0x7967494226240e (.n 0x7967494226220e .e .e) (.n 0x7967494228260e .e .e)))) (.n 0x7967494742260e (.n 0x796749423a260e (.n 0x79674942322612 (.n 0x7967494230260e (.n 0x796749422f260e .e .e) .e) (.n 0x7967494235260e .e .e)) (.n 0x7967494442260e (.n 0x7967494432260e .e .e) (.n 0x7967494732260e .e .e))) (.n 0x79674d32261c0e (.n 0x79674c3226180e (.n 0x79674b3226180e (.n 0x79674a3226180e .e .e) .e) (.n 0x79674d32261812 .e .e)) (.n 0x79674d4232260e (.n 0x79674d3226220e .e .e) (.n 0x79674d4942260e .e .e))))))

private def dead_6_c2 : BST :=
  (.n 0x79675c4d26180e (.n 0x7967554232260e (.n 0x79675532262201 (.n 0x7967524942260e (.n 0x7967514926180e (.n 0x7967503226180e (.n 0x79674f3226180e .e .e) .e) (.n 0x7967523026180e .e .e)) (.n 0x79675532261812 (.n 0x7967553226180b (.n 0x7967553126180e .e .e) .e) (.n 0x79675532261c0e .e .e))) (.n 0x7967553a322618 (.n 0x79675532262218 (.n 0x7967553226220e (.n 0x79675532262208 .e .e) .e) (.n 0x796755322c2618 .e .e)) (.n 0x79675542260e08 (.n 0x79675542260e01 .e .e) (.n 0x7967554226180e .e .e)))) (.n 0x79675a4942260e (.n 0x7967573226180e (.n 0x7967563226180e (.n 0x7967554942260e (.n 0x79675549322622 .e .e) .e) (.n 0x79675632261812 .e .e)) (.n 0x7967594932180e (.n 0x7967583226180e .e .e) (.n 0x79675a3224180e .e .e))) (.n 0x79675c4926220e (.n 0x79675c49261812 (.n 0x79675c4918150e (.n 0x79675c4826180e .e .e) .e) (.n 0x79675c49261c0e .e .e)) (.n 0x79675c492c180e (.n 0x79675c4928180e .e .e) (.n 0x79675c4942260e .e .e))))) (.n 0x796c494232260e (.n 0x7969493226180e (.n 0x7967614926180e (.n 0x79675d4942260e (.n 0x79675c5a49180e (.n 0x79675c5526180e .e .e) .e) (.n 0x7967604942260e .e .e)) (.n 0x7967624942260e (.n 0x7967614942260e .e .e) (.n 0x7968493226180e .e .e))) (.n 0x796c493226220e (.n 0x796c4932261812 (.n 0x796b493226180e (.n 0x796a493226180e .e .e) .e) (.n 0x796c4932261c0e .e .e)) (.n 0x796c4942260e08 (.n 0x796c4942260e01 .e .e) (.n 0x796c494226180e .e .e)))) (.n 0x79714932261801 (.n 0x796d493226180e (.n 0x796c5c4926180e (.n 0x796c553226180e (.n 0x796c4d3226180e .e .e) .e) (.n 0x796c674942260e .e .e)) (.n 0x796f493226180e (.n 0x796e493226180e .e .e) (.n 0x7970493226180e .e .e))) (.n 0x79744932261812 (.n 0x79716249322618 (.n 0x7971493226180e (.n 0x79714932261808 .e .e) .e) (.n 0x79716749322618 .e .e)) (.n 0x79744932262201 (.n 0x79744932261c0e .e .e) (.n 0x79744932262208 .e .e))))))

private def dead_6_c3 : BST :=
  (.n 0x86794932261812 (.n 0x7977493226180e (.n 0x7974553226180e (.n 0x7974494232260e (.n 0x79744942260e08 (.n 0x79744942260e01 (.n 0x79744932262218 .e .e) .e) (.n 0x7974494226180e .e .e)) (.n 0x79745532261801 (.n 0x79744d3226180e .e .e) (.n 0x79745532261808 .e .e))) (.n 0x79746755322618 (.n 0x79746749322622 (.n 0x79745c4926180e (.n 0x79745549322618 .e .e) .e) (.n 0x7974674942260e .e .e)) (.n 0x79754932261812 (.n 0x7975493226180e .e .e) (.n 0x7976493226180e .e .e)))) (.n 0x8079674942260e (.n 0x7d67493226180e (.n 0x7c62493226180e (.n 0x7b79674942260e (.n 0x7a67493226180e .e .e) .e) (.n 0x7c79674942260e .e .e)) (.n 0x8067493226180b (.n 0x7e67493226180e .e .e) (.n 0x80796749322622 .e .e))) (.n 0x8279493226180e (.n 0x82794932260e01 (.n 0x8179493226180e (.n 0x80797449322618 .e .e) .e) (.n 0x82794932260e08 .e .e)) (.n 0x8279674932260e (.n 0x8279624932260e .e .e) (.n 0x8679493226150e .e .e))))) (.n 0x8c79493226180e (.n 0x86795c4926180e (.n 0x8679494226180e (.n 0x86794942260e01 (.n 0x8679493226220e (.n 0x86794932261c0e .e .e) .e) (.n 0x86794942260e08 .e .e)) (.n 0x86794d3226180e (.n 0x8679494232260e .e .e) (.n 0x8679553226180e .e .e))) (.n 0x8967493226180e (.n 0x8779493226180e (.n 0x8679674942260e (.n 0x86795d4932260e .e .e) .e) (.n 0x87794932261c0e .e .e)) (.n 0x8a79674942260e (.n 0x8a67493226130e .e .e) (.n 0x8a86794932260e .e .e)))) (.n 0x94794932180e01 (.n 0x91794932180e08 (.n 0x9067493226180e (.n 0x8e79493226180e (.n 0x8c79493226220e .e .e) .e) (.n 0x91794932180e01 .e .e)) (.n 0x9179624932180e (.n 0x9179493226180e .e .e) (.n 0x9179674932180e .e .e))) (.n 0x94794932180e06 (.n 0x94794932180e04 (.n 0x94794932180e03 (.n 0x94794932180e02 .e .e) .e) (.n 0x94794932180e05 .e .e)) (.n 0x94794932180e09 (.n 0x94794932180e07 .e .e) (.n 0x94794932180e0a .e .e))))))

private def dead_6_c4 : BST :=
  (.n 0x94795c4926180e (.n 0x9479493a32180e (.n 0x9479493224180e (.n 0x9479493218150e (.n 0x9479493218120e (.n 0x94794932180e0d (.n 0x94794932180e0c .e .e) .e) (.n 0x9479493218130e .e .e)) (.n 0x94794932220e08 (.n 0x94794932220e01 (.n 0x947949321c180e .e .e) .e) (.n 0x9479493222180e .e .e))) (.n 0x947949322c180e (.n 0x9479493226220e (.n 0x94794932261c0e (.n 0x94794932261812 .e .e) .e) (.n 0x9479493228180e .e .e)) (.n 0x9479493230180e (.n 0x947949322f180e .e .e) (.n 0x9479493532180e .e .e)))) (.n 0x94794d4932180e (.n 0x9479494226180e (.n 0x94794942260e01 (.n 0x94794942180e08 (.n 0x94794942180e01 .e .e) .e) (.n 0x94794942260e08 .e .e)) (.n 0x9479494232260e (.n 0x9479494232180e .e .e) (.n 0x94794d3226180e .e .e))) (.n 0x9479554932180e (.n 0x94795532180e08 (.n 0x94795532180e01 (.n 0x9479524932180e .e .e) .e) (.n 0x9479553226180e .e .e)) (.n 0x94795c49180e01 (.n 0x94795a4932180e .e .e) (.n 0x94795c49180e08 .e .e))))) (.n 0x9979493226180e (.n 0x94796c4932180e (.n 0x9479674942180e (.n 0x9479624932180e (.n 0x94795d4932180e (.n 0x94795c4932180e .e .e) .e) (.n 0x9479674932220e .e .e)) (.n 0x9479675532180e (.n 0x9479674942260e .e .e) (.n 0x9479675c49180e .e .e))) (.n 0x9486794932180e (.n 0x947c794932180e (.n 0x947b794932180e (.n 0x9479744932180e .e .e) .e) (.n 0x9480794932180e .e .e)) (.n 0x9579493226180e (.n 0x948a794932180e .e .e) (.n 0x9594794932180e .e .e)))) (.n 0xa179493226180e (.n 0x9e79674942260e (.n 0x9d94794932180e (.n 0x9d79493226180e (.n 0x9994794932180e .e .e) .e) (.n 0x9e62493226180e .e .e)) (.n 0x9e94794932180e (.n 0x9e79675c49180e .e .e) (.n 0x9f94794932180e .e .e))) (.n 0xa379674926180e (.n 0xa379493226180e (.n 0xa3794926180e08 (.n 0xa3794926180e01 .e .e) .e) (.n 0xa379624926180e .e .e)) (.n 0xa7794926180e02 (.n 0xa7794926180e01 .e .e) (.n 0xa7794926180e03 .e .e))))))

private def dead_6_c5 : BST :=
  (.n 0xa7795526180e08 (.n 0xa779492624180e (.n 0xa779492618120e (.n 0xa7794926180e0a (.n 0xa7794926180e07 (.n 0xa7794926180e06 (.n 0xa7794926180e05 .e .e) .e) (.n 0xa7794926180e09 .e .e)) (.n 0xa7794926180e0c (.n 0xa7794926180e0b .e .e) (.n 0xa7794926180e0d .e .e))) (.n 0xa77949261c180e (.n 0xa77949261c0e01 (.n 0xa779492618150e (.n 0xa779492618130e .e .e) .e) (.n 0xa77949261c0e08 .e .e)) (.n 0xa7794926220e08 (.n 0xa7794926220e01 .e .e) (.n 0xa779492622180e .e .e)))) (.n 0xa779493a26180e (.n 0xa7794932261812 (.n 0xa779492f26180e (.n 0xa779492c26180e (.n 0xa779492826180e .e .e) .e) (.n 0xa779493026180e .e .e)) (.n 0xa779493226220e (.n 0xa7794932261c0e .e .e) (.n 0xa779493526180e .e .e))) (.n 0xa7794d3226180e (.n 0xa779494226180e (.n 0xa7794942260e08 (.n 0xa7794942260e01 .e .e) .e) (.n 0xa779494232260e .e .e)) (.n 0xa779524926180e (.n 0xa7794d4926180e .e .e) (.n 0xa7795526180e01 .e .e))))) (.n 0xa7947949180e01 (.n 0xa779674942260e (.n 0xa7795d4926180e (.n 0xa7795a4926180e (.n 0xa779554926180e (.n 0xa779553226180e .e .e) .e) (.n 0xa7795c4926180e .e .e)) (.n 0xa7796749261c0e (.n 0xa779624926180e .e .e) (.n 0xa779674926220e .e .e))) (.n 0xa77c794926180e (.n 0xa779744926180e (.n 0xa7796c4926180e (.n 0xa779675526180e .e .e) .e) (.n 0xa77b794926180e .e .e)) (.n 0xa786794926180e (.n 0xa780794926180e .e .e) (.n 0xa78a794926180e .e .e)))) (.n 0xaea7794926180e (.n 0xa79e794926180e (.n 0xa794794932180e (.n 0xa794794926180e (.n 0xa7947949180e08 .e .e) .e) (.n 0xa794796749180e .e .e)) (.n 0xa9a7794926180e (.n 0xa979493226180e .e .e) (.n 0xae79493226180e .e .e))) (.n 0xb5a7794926180e (.n 0xb494794932180e (.n 0xb479674942260e (.n 0xb167493226180e .e .e) .e) (.n 0xb4a7794926180e .e .e)) (.n 0xbc794926180e08 (.n 0xbc794926180e01 .e .e) (.n 0xbc79493226180e .e .e))))))

private def dead_6_c6 : BST :=
  (.n 0xc867322622180e (.n 0xc8673226180e01 (.n 0xc179623226180e (.n 0xbc79674942260e (.n 0xbc79494232260e (.n 0xbc79494226180e (.n 0xbc794942260e08 .e .e) .e) (.n 0xbc79674926180e .e .e)) (.n 0xbca7794926180e (.n 0xbc86794926180e .e .e) (.n 0xbf79674942260e .e .e))) (.n 0xc5a7794926180e (.n 0xc294794932180e (.n 0xc279674942260e (.n 0xc179673226180e .e .e) .e) (.n 0xc2a7794926180e .e .e)) (.n 0xc8623226180e08 (.n 0xc8623226180e01 .e .e) (.n 0xc862493226180e .e .e)))) (.n 0xc8673226180e0b (.n 0xc8673226180e06 (.n 0xc8673226180e04 (.n 0xc8673226180e03 (.n 0xc8673226180e02 .e .e) .e) (.n 0xc8673226180e05 .e .e)) (.n 0xc8673226180e09 (.n 0xc8673226180e07 .e .e) (.n 0xc8673226180e0a .e .e))) (.n 0xc867322618150e (.n 0xc867322618120e (.n 0xc8673226180e0d (.n 0xc8673226180e0c .e .e) .e) (.n 0xc867322618130e .e .e)) (.n 0xc8673226220e01 (.n 0xc86732261c180e .e .e) (.n 0xc8673226220e08 .e .e))))) (.n 0xc867494232260e (.n 0xc8674226180e01 (.n 0xc867323026180e (.n 0xc867322c26180e (.n 0xc867322826180e (.n 0xc867322624180e .e .e) .e) (.n 0xc867322f26180e .e .e)) (.n 0xc8673a3226180e (.n 0xc867353226180e .e .e) (.n 0xc86742260e0801 .e .e))) (.n 0xc867493226220e (.n 0xc8674232260e08 (.n 0xc8674232260e01 (.n 0xc8674226180e08 .e .e) .e) (.n 0xc867423226180e .e .e)) (.n 0xc8674942260e08 (.n 0xc8674942260e01 .e .e) (.n 0xc867494226180e .e .e)))) (.n 0xc8675d3226180e (.n 0xc8675c26180e01 (.n 0xc867553226180e (.n 0xc867523226180e (.n 0xc8674d3226180e .e .e) .e) (.n 0xc8675a3226180e .e .e)) (.n 0xc8675c3226180e (.n 0xc8675c26180e08 .e .e) (.n 0xc8675c4926180e .e .e))) (.n 0xc874493226180e (.n 0xc8743226180e01 (.n 0xc86c673226180e (.n 0xc867623226180e .e .e) .e) (.n 0xc8743226180e08 .e .e)) (.n 0xc879623226180e (.n 0xc874673226180e .e .e) (.n 0xc8796732261812 .e .e))))))

private def dead_6_c7 : BST :=
  (.n 0xc8a73226180e01 (.n 0xc88a673226180e (.n 0xc879743226180e (.n 0xc879674232260e (.n 0xc8796742260e08 (.n 0xc8796742260e01 (.n 0xc879673226220e .e .e) .e) (.n 0xc879674226180e .e .e)) (.n 0xc879675c26180e (.n 0xc879674942260e .e .e) (.n 0xc8796c3226180e .e .e))) (.n 0xc8863226180e08 (.n 0xc880673226180e (.n 0xc87c673226180e (.n 0xc87b673226180e .e .e) .e) (.n 0xc8863226180e01 .e .e)) (.n 0xc886673226180e (.n 0xc886493226180e .e .e) (.n 0xc886793226180e .e .e)))) (.n 0xc894673226180e (.n 0xc8944932180e08 (.n 0xc8943226180e08 (.n 0xc8943226180e01 (.n 0xc89432180e0801 .e .e) .e) (.n 0xc8944932180e01 .e .e)) (.n 0xc8946732180e01 (.n 0xc894493226180e .e .e) (.n 0xc8946732180e08 .e .e))) (.n 0xc894794932180e (.n 0xc8947932180e08 (.n 0xc8947932180e01 (.n 0xc894674932180e .e .e) .e) (.n 0xc894793226180e .e .e)) (.n 0xc89e673226180e (.n 0xc894796732180e .e .e) (.n 0xc8a726180e0801 .e .e))))) (.n 0xcac8673226180e (.n 0xc8a77926180e01 (.n 0xc8a76726180e01 (.n 0xc8a74926180e08 (.n 0xc8a74926180e01 (.n 0xc8a73226180e08 .e .e) .e) (.n 0xc8a7493226180e .e .e)) (.n 0xc8a7673226180e (.n 0xc8a76726180e08 .e .e) (.n 0xc8a7674926180e .e .e))) (.n 0xc8b4673226180e (.n 0xc8a7794926180e (.n 0xc8a7793226180e (.n 0xc8a77926180e08 .e .e) .e) (.n 0xc8a7796726180e .e .e)) (.n 0xc979673226180e (.n 0xc8c2673226180e .e .e) (.n 0xc9c8673226180e .e .e)))) (.n 0xd679674926180e (.n 0xd6794926180e01 (.n 0xcfc8673226180e (.n 0xcf79673226180e (.n 0xcdc8673226180e .e .e) .e) (.n 0xd294794932180e .e .e)) (.n 0xd679493226180e (.n 0xd6794926180e08 .e .e) (.n 0xd6795c4926180e .e .e))) (.n 0xd694796749180e (.n 0xd694794926180e (.n 0xd6947949180e08 (.n 0xd6947949180e01 .e .e) .e) (.n 0xd694794932180e .e .e)) (.n 0xd8c8673226180e (.n 0xd6a7794926180e .e .e) (.n 0xdac8673226180e .e .e))))))

private def dead_6 : BST :=
  (.n 0x94794932180e0b (.n 0x79674e3226180e (.n 0x79674932261811 dead_6_c0 dead_6_c1) (.n 0x7974493226220e dead_6_c2 dead_6_c3)) (.n 0xbc794942260e01 (.n 0xa7794926180e04 dead_6_c4 dead_6_c5) (.n 0xc8796732261c0e dead_6_c6 dead_6_c7)))

private def dead_7_c0 : BST :=
  (.n 0xc867493226180e (.n 0x79675c4926180e (.n 0x7967493226220e (.n 0xc8673226180e (.n 0x94794932180e (.n 0x79674942260e .e .e) (.n 0xa7794926180e .e .e)) (.n 0x79674932261812 (.n 0x7962493226180e .e .e) (.n 0x79674932261c0e .e .e))) (.n 0x7967494232260e (.n 0x79674942260e08 (.n 0x79674942260e01 .e .e) (.n 0x7967494226180e .e .e)) (.n 0x7967553226180e (.n 0x79674d3226180e .e .e) .e))) (.n 0x9479674932180e (.n 0x94794932180e01 (.n 0x7974493226180e (.n 0x796c493226180e .e .e) (.n 0x8679493226180e .e .e)) (.n 0x9479493226180e (.n 0x94794932180e08 .e .e) .e)) (.n 0xa779674926180e (.n 0xa7794926180e08 (.n 0xa7794926180e01 .e .e) (.n 0xa779493226180e .e .e)) (.n 0xc8673226180e08 (.n 0xc8673226180e01 .e .e) .e)))) (.n 0x7967493226180e0d (.n 0x7967493226180e05 (.n 0x7967493226180e01 (.n 0x7962493226180e01 (.n 0xc879673226180e .e .e) (.n 0x7962493226180e08 .e .e)) (.n 0x7967493226180e03 (.n 0x7967493226180e02 .e .e) (.n 0x7967493226180e04 .e .e))) (.n 0x7967493226180e0a (.n 0x7967493226180e07 (.n 0x7967493226180e06 .e .e) (.n 0x7967493226180e09 .e .e)) (.n 0x7967493226180e0c (.n 0x7967493226180e0b .e .e) .e))) (.n 0x79674932261c0e08 (.n 0x796749322618130e (.n 0x7967493226181208 (.n 0x7967493226181201 .e .e) (.n 0x796749322618120e .e .e)) (.n 0x79674932261c0e01 (.n 0x796749322618150e .e .e) .e)) (.n 0x796749322622180e (.n 0x7967493226220e01 (.n 0x79674932261c180e .e .e) (.n 0x7967493226220e08 .e .e)) (.n 0x796749322826180e (.n 0x796749322624180e .e .e) .e)))))

private def dead_7_c1 : BST :=
  (.n 0x797467493226180e (.n 0x7967553226180e01 (.n 0x7967494232260e01 (.n 0x7967493a3226180e (.n 0x796749323026180e (.n 0x796749322f26180e .e .e) (.n 0x796749353226180e .e .e)) (.n 0x7967494226180e01 (.n 0x79674942260e0801 .e .e) (.n 0x7967494226180e08 .e .e))) (.n 0x79674d3226180e08 (.n 0x796749423226180e (.n 0x7967494232260e08 .e .e) (.n 0x79674d3226180e01 .e .e)) (.n 0x796752493226180e (.n 0x79674d493226180e .e .e) .e))) (.n 0x79675d493226180e (.n 0x79675c4926180e01 (.n 0x796755493226180e (.n 0x7967553226180e08 .e .e) (.n 0x79675a493226180e .e .e)) (.n 0x79675c493226180e (.n 0x79675c4926180e08 .e .e) .e)) (.n 0x796c67493226180e (.n 0x796c493226180e01 (.n 0x796762493226180e .e .e) (.n 0x796c493226180e08 .e .e)) (.n 0x7974493226180e08 (.n 0x7974493226180e01 .e .e) .e)))) (.n 0xa7794926180e0801 (.n 0x94794932180e0801 (.n 0x8679493226180e01 (.n 0x7c7967493226180e (.n 0x7b7967493226180e .e .e) (.n 0x807967493226180e .e .e)) (.n 0x867967493226180e (.n 0x8679493226180e08 .e .e) (.n 0x8a7967493226180e .e .e))) (.n 0x9479674932180e08 (.n 0x9479493226180e08 (.n 0x9479493226180e01 .e .e) (.n 0x9479674932180e01 .e .e)) (.n 0x9e7967493226180e (.n 0x947967493226180e .e .e) .e))) (.n 0xc27967493226180e (.n 0xa779674926180e08 (.n 0xa779493226180e08 (.n 0xa779493226180e01 .e .e) (.n 0xa779674926180e01 .e .e)) (.n 0xb47967493226180e (.n 0xa77967493226180e .e .e) .e)) (.n 0xc879673226180e01 (.n 0xc867493226180e01 (.n 0xc8673226180e0801 .e .e) (.n 0xc867493226180e08 .e .e)) (.n 0xc87967493226180e (.n 0xc879673226180e08 .e .e) .e)))))

private def dead_7 : BST :=
  (.n 0x796749322c26180e dead_7_c0 dead_7_c1)

private def dead_8 : BST :=
  (.n 0x7967493226180e08 (.n 0x7967493226180e01 (.n 0x7967493226180e .e .e) .e) (.n 0x7967493226180e0801 .e .e))

private def dead : ℕ → BST
  | 0 => dead_0
  | 1 => dead_1
  | 2 => dead_2
  | 3 => dead_3
  | 4 => dead_4
  | 5 => dead_5
  | 6 => dead_6
  | 7 => dead_7
  | 8 => dead_8
  | _ => .e

private theorem hvalid_0 : allBST (checkState dead_0 0) dead_1 = true := rfl

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_1 : allBST (checkState dead_1 1) dead_2 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_2_c0 : allBST (checkState dead_2 2) dead_3_c0 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_2_c1 : allBST (checkState dead_2 2) dead_3_c1 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_2 : allBST (checkState dead_2 2) dead_3 = true := by
  simp only [dead_3, allBST, hvalid_2_c0, hvalid_2_c1, Bool.and_true]
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3_c0 : allBST (checkState dead_3 3) dead_4_c0 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3_c1 : allBST (checkState dead_3 3) dead_4_c1 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3_c2 : allBST (checkState dead_3 3) dead_4_c2 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3_c3 : allBST (checkState dead_3 3) dead_4_c3 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3_c4 : allBST (checkState dead_3 3) dead_4_c4 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3_c5 : allBST (checkState dead_3 3) dead_4_c5 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3_c6 : allBST (checkState dead_3 3) dead_4_c6 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3_c7 : allBST (checkState dead_3 3) dead_4_c7 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_3 : allBST (checkState dead_3 3) dead_4 = true := by
  simp only [dead_4, allBST, hvalid_3_c0, hvalid_3_c1, hvalid_3_c2, hvalid_3_c3, hvalid_3_c4, hvalid_3_c5, hvalid_3_c6, hvalid_3_c7, Bool.and_true]
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c0 : allBST (checkState dead_4 4) dead_5_c0 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c1 : allBST (checkState dead_4 4) dead_5_c1 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c2 : allBST (checkState dead_4 4) dead_5_c2 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c3 : allBST (checkState dead_4 4) dead_5_c3 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c4 : allBST (checkState dead_4 4) dead_5_c4 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c5 : allBST (checkState dead_4 4) dead_5_c5 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c6 : allBST (checkState dead_4 4) dead_5_c6 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c7 : allBST (checkState dead_4 4) dead_5_c7 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c8 : allBST (checkState dead_4 4) dead_5_c8 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c9 : allBST (checkState dead_4 4) dead_5_c9 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c10 : allBST (checkState dead_4 4) dead_5_c10 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c11 : allBST (checkState dead_4 4) dead_5_c11 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c12 : allBST (checkState dead_4 4) dead_5_c12 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c13 : allBST (checkState dead_4 4) dead_5_c13 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c14 : allBST (checkState dead_4 4) dead_5_c14 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4_c15 : allBST (checkState dead_4 4) dead_5_c15 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_4 : allBST (checkState dead_4 4) dead_5 = true := by
  simp only [dead_5, allBST, hvalid_4_c0, hvalid_4_c1, hvalid_4_c2, hvalid_4_c3, hvalid_4_c4, hvalid_4_c5, hvalid_4_c6, hvalid_4_c7, hvalid_4_c8, hvalid_4_c9, hvalid_4_c10, hvalid_4_c11, hvalid_4_c12, hvalid_4_c13, hvalid_4_c14, hvalid_4_c15, Bool.and_true]
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c0 : allBST (checkState dead_5 5) dead_6_c0 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c1 : allBST (checkState dead_5 5) dead_6_c1 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c2 : allBST (checkState dead_5 5) dead_6_c2 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c3 : allBST (checkState dead_5 5) dead_6_c3 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c4 : allBST (checkState dead_5 5) dead_6_c4 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c5 : allBST (checkState dead_5 5) dead_6_c5 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c6 : allBST (checkState dead_5 5) dead_6_c6 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5_c7 : allBST (checkState dead_5 5) dead_6_c7 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_5 : allBST (checkState dead_5 5) dead_6 = true := by
  simp only [dead_6, allBST, hvalid_5_c0, hvalid_5_c1, hvalid_5_c2, hvalid_5_c3, hvalid_5_c4, hvalid_5_c5, hvalid_5_c6, hvalid_5_c7, Bool.and_true]
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_6_c0 : allBST (checkState dead_6 6) dead_7_c0 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_6_c1 : allBST (checkState dead_6 6) dead_7_c1 = true := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_6 : allBST (checkState dead_6 6) dead_7 = true := by
  simp only [dead_7, allBST, hvalid_6_c0, hvalid_6_c1, Bool.and_true]
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem hvalid_7 : allBST (checkState dead_7 7) dead_8 = true := by
  decide +kernel

private theorem hvalid_all (r : ℕ) (hr : r < 8) :
    allBST (checkState (dead r) r) (dead (r + 1)) = true := by
  match r with
  | 0 => exact hvalid_0
  | 1 => exact hvalid_1
  | 2 => exact hvalid_2
  | 3 => exact hvalid_3
  | 4 => exact hvalid_4
  | 5 => exact hvalid_5
  | 6 => exact hvalid_6
  | 7 => exact hvalid_7
  | n + 8 => omega

private def DeadCode (r : ℕ) (S : Finset W) : Prop :=
  ∃ code : ℕ, bstMem code (dead r) = true ∧ ((decode 10 code).map wireW).toFinset = S

private theorem inDead_sound {r : ℕ} {w : W} {keptIds : List ℕ}
    (hb : ∀ i ∈ keptIds, i + 1 < 256)
    (h : inDead (dead r) w keptIds = true) :
    DeadCode r (insert w (keptIds.map wireW).toFinset) := by
  unfold inDead at h
  cases hid : idOf w wireIdTree with
  | none => simp [hid] at h
  | some wid =>
    simp only [hid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨hw, hwid⟩, hlen, hmem⟩
    refine ⟨encode (sortNat (wid :: keptIds)), hmem, ?_⟩
    have hball : ∀ i ∈ sortNat (wid :: keptIds), i + 1 < 256 := by
      intro i hi
      rw [mem_sortNat] at hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hwid
      · exact hb i hi
    rw [decode_encode 10 _ hlen hball]
    ext u
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_insert]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [mem_sortNat] at hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Or.inl hw
      · exact Or.inr ⟨i, hi, rfl⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨wid, (mem_sortNat _ _).mpr (by simp), hw⟩
      · exact ⟨i, (mem_sortNat _ _).mpr (List.mem_cons_of_mem _ hi), rfl⟩

private theorem checkPair_sound {r aId bId : ℕ} {rIds keptIds : List ℕ} {z : W}
    (hcp : checkPair (dead r) r aId bId rIds = true)
    (hb : ∀ i ∈ aId :: bId :: rIds, i + 1 < 256)
    (hz : z ∈ basicOps (wireW aId) (wireW bId))
    (hnot : z ≠ wireW aId ∧ z ≠ wireW bId ∧ z ∉ rIds.map wireW)
    (hk : keptIds ∈ keepChoices aId bId rIds)
    (hlen : keptIds.length ≤ r)
    (hcut : cuts (z :: keptIds.map wireW) = allP) :
    DeadCode r (insert z (keptIds.map wireW).toFinset) := by
  unfold checkPair at hcp
  have hze := List.all_eq_true.mp hcp z (List.mem_toFinset.mp hz)
  have hcond : (z == wireW aId || z == wireW bId || (rIds.map wireW).elem z) = false := by
    simp [hnot.1, hnot.2.1, hnot.2.2]
  simp only [hcond, Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hze
  have hbk : ∀ i ∈ keptIds, i + 1 < 256 := by
    simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact fun i hi => hb i (by simp [hi])
    · exact fun i hi => hb i (by rcases List.mem_cons.mp hi with rfl | hi <;> simp [hi])
    · exact fun i hi => hb i (by rcases List.mem_cons.mp hi with rfl | hi <;> simp [hi])
    · exact hb
  simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · simp only [cuts, List.foldr_cons] at hcut
    apply inDead_sound hbk
    rcases hze.1.1.1 with (h1 | h2) | h3
    · exact False.elim (h1 hlen)
    · exact False.elim (h2 hcut)
    · exact h3
  · simp only [List.map_cons, cuts, List.foldr_cons] at hcut
    simp only [List.length_cons] at hlen
    have hcut' : (sep z ||| cuts (rIds.map wireW)) ||| sep (wireW aId) = allP := by
      rw [← hcut]; unfold cuts; ac_rfl
    apply inDead_sound hbk
    rcases hze.1.1.2 with (h1 | h2) | h3
    · exact False.elim (h1 hlen)
    · exact False.elim (h2 hcut')
    · exact h3
  · simp only [List.map_cons, cuts, List.foldr_cons] at hcut
    simp only [List.length_cons] at hlen
    have hcut' : (sep z ||| cuts (rIds.map wireW)) ||| sep (wireW bId) = allP := by
      rw [← hcut]; unfold cuts; ac_rfl
    apply inDead_sound hbk
    rcases hze.1.2 with (h1 | h2) | h3
    · exact False.elim (h1 hlen)
    · exact False.elim (h2 hcut')
    · exact h3
  · simp only [List.map_cons, cuts, List.foldr_cons] at hcut
    simp only [List.length_cons] at hlen
    have hcut' : ((sep z ||| cuts (rIds.map wireW)) ||| sep (wireW aId)) ||| sep (wireW bId) = allP := by
      rw [← hcut]; unfold cuts; ac_rfl
    apply inDead_sound hbk
    rcases hze.2 with (h1 | h2) | h3
    · exact False.elim (h1 hlen)
    · exact False.elim (h2 hcut')
    · exact h3

private theorem dead_sound : ∀ r ≤ 8, ∀ S : Finset W, DeadCode r S → ¬ live basicOps goal r S := by
  intro r
  induction r with
  | zero =>
    intro _ S ⟨code, hmem, _⟩ _
    simp [dead, dead_0, bstMem] at hmem
  | succ r ih =>
    intro hr S ⟨code, hmem, hS⟩ hl
    have hchk := allBST_mem (hvalid_all r (by omega)) hmem
    unfold checkState at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hchk
    rcases hchk with ⟨⟨⟨hsort, hnegoal⟩, hallB⟩, hpairs⟩
    set ids := decode 10 code
    have hndW : (ids.map wireW).Nodup := strictSorted_nodup hsort
    have hallB' : ∀ i ∈ ids, i + 1 < 256 := fun i hi =>
      decide_eq_true_eq.mp (List.all_eq_true.mp hallB i hi)
    rcases first_live hl with hdone | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · exact hnegoal (singleton_list hndW (hS.trans hdone))
    · have ha' : a ∈ ids.map wireW := List.mem_toFinset.mp (hS ▸ ha)
      have hb' : b ∈ ids.map wireW := List.mem_toFinset.mp (hS ▸ hb)
      obtain ⟨aId, haId, rfl⟩ := List.mem_map.mp ha'
      obtain ⟨bId, hbId, rfl⟩ := List.mem_map.mp hb'
      have habId : aId ≠ bId := fun e => hab (e ▸ rfl)
      obtain ⟨rIds, hm, hp⟩ := pick_two haId hbId habId
      have go {xId yId : ℕ} (perm : ids.Perm (xId :: yId :: rIds))
          (hset : (ids.map wireW).toFinset = insert (wireW xId) (insert (wireW yId) needed))
          (hop : z ∈ basicOps (wireW xId) (wireW yId))
          (hpair : (xId, yId, rIds) ∈ pairs ids) : False := by
        obtain ⟨keptIds, hk, hnk, hfin⟩ := recover_kept_map perm hndW hset
        have hznew : z ∉ keptIds.map wireW := by
          intro hu
          apply hout
          rw [← hS, hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hndZ : (z :: keptIds.map wireW).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl' : live basicOps goal r (z :: keptIds.map wireW).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl'
        rw [List.toFinset_card_of_nodup hndZ, List.length_cons, List.length_map] at hc
        have hnot : z ≠ wireW xId ∧ z ≠ wireW yId ∧ z ∉ rIds.map wireW := by
          have hzout : z ∉ ids.map wireW := fun hu => hout (hS ▸ List.mem_toFinset.mpr hu)
          have hpW := (perm.map wireW).mem_iff (a := z)
          simp only [List.map_cons, List.mem_cons] at hpW
          exact ⟨fun e => hzout (hpW.mpr (.inl e)),
                 fun e => hzout (hpW.mpr (.inr (.inl e))),
                 fun hu => hzout (hpW.mpr (.inr (.inr hu)))⟩
        have hbx : ∀ i ∈ xId :: yId :: rIds, i + 1 < 256 := fun i hi =>
          hallB' i (perm.mem_iff.mpr hi)
        have hcp := List.all_eq_true.mp hpairs (xId, yId, rIds) hpair
        have hdc := checkPair_sound hcp hbx hop hnot hk (by omega) (cuts_full hl')
        exact ih (by omega) _ hdc (hfin ▸ tail)
      rcases hm with direct | swap
      · exact go hp (hS.trans hs) hz direct
      · exact go (hp.trans (.swap _ _ _)) (by rw [hS, hs, Finset.insert_comm])
          (ops_swap (wireW aId) (wireW bId) ▸ hz) swap

private def A : Fin 6 → Fin 6 → Bool :=
  fun (u : Fin 6) (v : Fin 6) => (12651701242 : ℕ).testBit (6 * u.val + v.val) && decide (u ∈ ({0, 2, 4, 5} : Finset (Fin 6))) && decide (v ∈ ({2, 3, 4, 5} : Finset (Fin 6)))

private def posL : List (Fin 6 × Fin 6) := [(0, 3), (0, 4), (0, 5), (2, 3), (2, 4), (4, 4), (4, 5), (5, 3)]

private def negL : List (Fin 6 × Fin 6) := [(0, 2), (2, 2), (2, 5), (4, 2), (4, 3), (5, 2), (5, 4), (5, 5)]

private def samp (i : Fin 128) : Fin 6 × Fin 6 :=
  if i.val < 64 then negL.getD (i.val % 8) (0, 0)
  else posL.getD ((i.val - 64) / 8) (0, 0)

private def rawInputs : List W := [0xffffff0101010101010101, 0x0, 0xffff0000000606060606060606, 0x0, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0x0, 0x0, 0x2b2b2b2b2b2b2b2b, 0xff000000ff0000ff1010101010101010, 0xffff0000ff004040404040404040, 0xff000000ff00008484848484848484]

private def activeInputs : List W := [0xffffff0101010101010101, 0xffff0000000606060606060606, 0xffff00000000001818181818181818, 0xff00000000000000e0e0e0e0e0e0e0e0, 0x2b2b2b2b2b2b2b2b, 0xff000000ff0000ff1010101010101010, 0xffff0000ff004040404040404040, 0xff000000ff00008484848484848484]

private theorem input_rows : ∀ i : Fin 128,
    rawInputs.map (bit i) = PEqualNP.Represents.oneEach (samp i).1 (samp i).2 := by
  decide +kernel

private theorem goal_rows : ∀ i : Fin 128, bit i goal = A (samp i).1 (samp i).2 := by
  decide +kernel

private theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (i : Fin 128) :
    (C.gates.foldl step (rawInputs.map (bit i))).getD C.output false = bit i goal := by
  rw [input_rows i, goal_rows i]
  exact hr (samp i).1 (samp i).2

private theorem active_inputs_check : (rawInputs.all fun u => u == 0 || activeInputs.contains u) = true := by
  decide +kernel

private theorem initial_rep : represents activeInputs.toFinset rawInputs := by
  intro u hu
  have hc := List.all_eq_true.mp active_inputs_check u hu
  have h : u = 0 ∨ u ∈ activeInputs := by simpa using hc
  exact h.elim (fun hz => .inl hz) (fun hi => .inr (.inr (List.mem_toFinset.mpr hi)))

private theorem get_build (C : Circuit) (hg : Monotone2 C) (hr : PEqualNP.Represents.Represents A C) :
    build basicOps goal C.gates.length activeInputs.toFinset :=
  compile C.gates C.output hg rawInputs activeInputs.toFinset initial_rep (rows_eval C hr)

private theorem extend_live {m n : ℕ} {s : Finset W} (le : m ≤ n) (h : live basicOps goal m s) :
    live basicOps goal n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

private theorem inputs_nodup : activeInputs.Nodup := by decide +kernel

private def inDeadList (tbl : BST) (l : List W) : Bool :=
  match l.mapM (fun w => idOf w wireIdTree) with
  | none => false
  | some ids =>
    ids.map wireW == l &&
    ids.all (fun i => decide (i + 1 < 256)) &&
    let s := sortNat ids
    decide (s.length ≤ 10) &&
    bstMem (encode s) tbl

private theorem inDeadList_sound {r : ℕ} {l : List W}
    (h : inDeadList (dead r) l = true) : DeadCode r l.toFinset := by
  unfold inDeadList at h
  cases hm : l.mapM (fun w => idOf w wireIdTree) with
  | none => simp [hm] at h
  | some ids =>
    simp only [hm, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨hmap, hallB⟩, hlen, hmem⟩
    refine ⟨encode (sortNat ids), hmem, ?_⟩
    have hb : ∀ i ∈ sortNat ids, i + 1 < 256 := fun i hi =>
      decide_eq_true_eq.mp (List.all_eq_true.mp hallB i ((mem_sortNat i ids).mp hi))
    rw [decode_encode 10 _ hlen hb]
    rw [← hmap]
    ext u
    simp only [List.mem_toFinset, List.mem_map, mem_sortNat]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem all_front : activeInputs.sublists.all
    (fun l => decide (9 < l.length) || (cuts l != allP) || inDeadList (dead 8) l) = true := by
  decide +kernel

theorem no_small (C : Circuit) (hm : Monotone2 C) (hs : C.size ≤ 8)
    (hr : PEqualNP.Represents.Represents A C) : False := by
  obtain ⟨S, hsub, hl⟩ := compress (get_build C hm hr)
  have hlK : live basicOps goal 8 S := extend_live hs hl
  let l := activeInputs.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩
  have hnd : l.Nodup := inputs_nodup.filter _
  have hcard := live_card hlK
  rw [← hlS, List.toFinset_card_of_nodup hnd] at hcard
  have hcut := cuts_full (hlS ▸ hlK)
  have hmem : l ∈ activeInputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hrow := List.all_eq_true.mp all_front l hmem
  have hlen : decide (9 < l.length) = false := by simp; omega
  have hcutf : (cuts l != allP) = false := by simp [hcut]
  rw [hlen, hcutf] at hrow
  simp only [Bool.false_or] at hrow
  have hdc := inDeadList_sound hrow
  exact dead_sound 8 (le_refl _) S (hlS ▸ hdc) hlK

end PEqualNP.Outside.V_meta_124410__k14_aux

theorem PEqualNP.Outside.V_meta_124410__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12651701242 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12651701242 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨?_, ?_⟩
  · exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [14, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [14, 16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [18, 20] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [19, 21] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [22, 23] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [24, 7] }], output := 25 } : PEqualNP.CircuitLowerBounds.Circuit),
      by simp [PEqualNP.MetaComplexity.Monotone2], by decide, by decide, by decide +kernel⟩
  · intro C hm _ hr
    by_contra hlt
    have hs : C.size ≤ 13 := by omega
    obtain ⟨s, hD, hbound⟩ := PEqualNP.Outside.V_meta_124410__k14_aux.RepInduced.induced 6 6 13
      (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12651701242 (6 * i.val + j.val)) ({0, 2, 4, 5} : Finset (Fin 6)) ({2, 3, 4, 5} : Finset (Fin 6))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨C, hm, hs, hr⟩
    have h1 : (Finset.univ.filter (fun a : Fin 6 => ∃ b : Fin 6, Nat.testBit 12651701242 (6 * a.val + b.val) = true ∧ ∃ a' : Fin 6, Nat.testBit 12651701242 (6 * a'.val + b.val) = false)).card = 6 := by decide +kernel
    have h2 : (Finset.univ.filter (fun b : Fin 6 => ∃ a : Fin 6, Nat.testBit 12651701242 (6 * a.val + b.val) = true ∧ ∃ b' : Fin 6, Nat.testBit 12651701242 (6 * a.val + b'.val) = false)).card = 6 := by decide +kernel
    have h3 : (({0, 2, 4, 5} : Finset (Fin 6)).filter (fun a => ∃ b ∈ ({2, 3, 4, 5} : Finset (Fin 6)), Nat.testBit 12651701242 (6 * a.val + b.val) = true)).card = 4 := by decide +kernel
    have h4 : (({2, 3, 4, 5} : Finset (Fin 6)).filter (fun b => ∃ a ∈ ({0, 2, 4, 5} : Finset (Fin 6)), Nat.testBit 12651701242 (6 * a.val + b.val) = true)).card = 3 := by decide +kernel
    change s + ((Finset.univ.filter (fun a : Fin 6 => ∃ b : Fin 6, Nat.testBit 12651701242 (6 * a.val + b.val) = true ∧ ∃ a' : Fin 6, Nat.testBit 12651701242 (6 * a'.val + b.val) = false)).card + (Finset.univ.filter (fun b : Fin 6 => ∃ a : Fin 6, Nat.testBit 12651701242 (6 * a.val + b.val) = true ∧ ∃ b' : Fin 6, Nat.testBit 12651701242 (6 * a.val + b'.val) = false)).card) ≤ 13 + ((({0, 2, 4, 5} : Finset (Fin 6)).filter (fun a => ∃ b ∈ ({2, 3, 4, 5} : Finset (Fin 6)), Nat.testBit 12651701242 (6 * a.val + b.val) = true)).card + (({2, 3, 4, 5} : Finset (Fin 6)).filter (fun b => ∃ a ∈ ({0, 2, 4, 5} : Finset (Fin 6)), Nat.testBit 12651701242 (6 * a.val + b.val) = true)).card) at hbound
    rw [h1, h2, h3, h4] at hbound
    obtain ⟨D, hmD, hsD, hrD⟩ := hD
    exact PEqualNP.Outside.V_meta_124410__k14_aux.no_small D hmD (by omega) hrD
