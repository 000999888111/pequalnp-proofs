import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80077.Helpers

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

end PEqualNP.Outside.L_meta_80077.Helpers

namespace PEqualNP.Outside.L_meta_80077.RepReads

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_80077.Helpers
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

end PEqualNP.Outside.L_meta_80077.RepReads

namespace PEqualNP.Outside.L_meta_80077.RepInduced

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_80077.Helpers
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

end PEqualNP.Outside.L_meta_80077.RepInduced

namespace PEqualNP.Outside.L_meta_80077

def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)

def decodeNode (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := unpack packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)

def treeBlock (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start

theorem treeBlock_at {start count i : Nat} {check : Nat → Bool}
    (h : treeBlock start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)

theorem treeBlock_merge {start left right : Nat} {check : Nat → Bool}
    (a : treeBlock start left check = true)
    (b : treeBlock (start + left) right check = true) :
    treeBlock start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && treeBlock (start + 1) (left + right) check) = true
    change (check start && treeBlock (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩

def rootWords (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

def rootState (base : List Nat) (fuel token : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, rootWords base token, [])

def insertWord (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws

def childState (mask token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 64)
  let b := (token / (4 * 3)) % 64
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, insertWord w rest, (w, x, y) :: history)

def gateToken (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep

def stockWord (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed

def recipeStart (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (stockWord mask stock seen word)) words) []

def recipeClosure (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then stockWord mask stock (stockWord mask stock seen a) b else seen))
    history start

def recipeNeeded (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  recipeClosure mask stock history (recipeStart mask stock words)

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def availableB (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w

def recipeGate (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  availableB mask bank a &&
    ((w == mask ^^^ a) || (availableB mask bank b && (w == a &&& b || w == a ||| b)))

def replayRecipes (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !availableB mask bank v &&
          recipeGate mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank

def boundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - flatCount mask ws
     if remaining < lower then
       let start := recipeStart mask stock ws
       if start.length + remaining < lower then
         let needed := recipeClosure mask stock history start
         if needed.length + remaining < lower then
           let replay := replayRecipes mask needed history.reverse stock
           (replay.length + remaining < lower) &&
             ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask))
         else false
       else false
     else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => boundCloses target state bound || later) bounds

def AvailableWord (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

def WordBuilds (mask : Nat) (roots : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

def Lower (mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

def Known (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1

theorem restrictWord (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Nat} {out : Nat} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Nat} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · refine Or.inl ⟨a &&& cut, av ha, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have cutAt := congrArg (fun n : Nat => n.testBit i) submask
    simp only [Nat.testBit_and, Nat.testBit_xor] at cutAt ⊢
    cases h : cut.testBit i
    · simp
    · simp [h] at cutAt
      simp [cutAt]
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp

theorem projectBuilds {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots values : List Nat} (builds : WordBuilds mask roots values) :
    WordBuilds cut (roots.map (· &&& cut)) (values.map (· &&& cut)) := by
  induction values generalizing roots with
  | nil => trivial
  | cons w ws ih =>
    exact ⟨projectGate submask builds.1, ih builds.2⟩

theorem availableWeaken {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

theorem gateWeaken {mask : Nat} {small big : List Nat} {out : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

theorem extendKnown {bound : (Nat × List Nat × Nat × Nat)} {bounds : List (Nat × List Nat × Nat × Nat)}
    (old : Known bounds)
    (new : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    Known (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h

def AgreesAt (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j

theorem agreesAvailable {i j mask : Nat} {bank : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (av : AvailableWord mask bank word) : AgreesAt i j word := by
  rcases av with rfl | rfl | h
  · simp [AgreesAt]
  · exact m
  · exact all _ h

theorem agreesGate {i j mask : Nat} {bank : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (gate : GateWord mask bank word) : AgreesAt i j word := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · simp only [AgreesAt, Nat.testBit_xor] at m ⊢
    rw [m, show a.testBit i = a.testBit j from agreesAvailable m all ha]
  · subst word
    simp only [AgreesAt, Nat.testBit_and]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]
  · subst word
    simp only [AgreesAt, Nat.testBit_or]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]

theorem agreesBuilds {i j mask : Nat} {roots values : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ roots, AgreesAt i j w)
    (builds : WordBuilds mask roots values)
    (av : AvailableWord mask (values ++ roots) word) : AgreesAt i j word := by
  induction values generalizing roots with
  | nil => exact agreesAvailable m all av
  | cons v vs ih =>
    have vg := agreesGate m all builds.1
    have hc : ∀ w ∈ v :: roots, AgreesAt i j w := by
      intro w h
      rcases List.mem_cons.mp h with rfl | mem
      · exact vg
      · exact all _ mem
    apply ih hc builds.2
    rcases av with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by
        simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using h))

theorem buildsMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    {values : List Nat} (h : WordBuilds m roots values) :
    WordBuilds n bank (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, AvailableWord n bank (f v))
      (h : AvailableWord m roots v) : AvailableWord n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  induction values generalizing roots bank with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rcases h.1 with ⟨a, ha, eq⟩ | ⟨a, b, ha, hb, eq | eq⟩
      · exact Or.inl ⟨f a, av supply ha, eq ▸ invert a⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem lowerMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    (bound : Lower n bank (f goal) minimum) :
    Lower m roots goal minimum := by
  intro values build hit
  suffices AvailableWord n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (buildsMap f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact availableWeaken (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)

theorem buildsWeaken {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : WordBuilds mask small values) :
    WordBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gateWeaken supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem gateBuildsIndex {mask : Nat} (bank values : List Nat)
    (legal : ∀ i, i < values.length →
      GateWord mask (bank ++ values.take i) (values.getD i 0)) :
    WordBuilds mask bank values := by
  induction values generalizing bank with
  | nil => trivial
  | cons v vs ih =>
    have first := legal 0 (by simp)
    have tail : ∀ i, i < vs.length →
        GateWord mask ((bank ++ [v]) ++ vs.take i) (vs.getD i 0) := by
      intro i hi
      simpa [List.take_succ_cons, List.append_assoc] using
        legal (i + 1) (by simpa using hi)
    refine ⟨by simpa using first, buildsWeaken ?_ (ih (bank ++ [v]) tail)⟩
    intro w mem
    exact Or.inr (Or.inr (by simpa [or_comm] using mem))

theorem lowerWeaken {mask goal minimum : Nat} {old new : List Nat}
    (lower : Lower mask old goal minimum) (supply : ∀ w ∈ new, AvailableWord mask old w) :
    Lower mask new goal minimum := by
  apply lowerMap id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower

def properWord (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Nat) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Nat}

def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Nat} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Nat)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

def wordRep (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

theorem pullWord {w : List (Nat)} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : wordRep mask w z ∨ wordWitness mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveWordProper h z hm
      rcases hz with hr | (⟨a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase ((mask ^^^ a))
        have ht : LiveWord mask target k t (insert ((mask ^^^ a)) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : (mask ^^^ a) ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (binWord d a b)
        have ht : LiveWord mask target k t (insert (binWord d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binWord d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

def Masked (mask word : Nat) : Prop := word &&& mask = word

theorem maskedAvailable {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := projectGate (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := maskedAvailable all ha
    unfold Masked at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all

def binaryWitness (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Nat}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Nat}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩

theorem classifyWord {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, h | h⟩
  · rcases classify ha with rfl | hma | ⟨hm, hp⟩
    · exact Or.inl (by simpa using cm)
    · exact Or.inl (by simpa [hma] using c0)
    · exact Or.inr (Or.inl ⟨a, hm, hp, rfl⟩)
  · subst out; exact (classifyBinary all false ha hb).imp id Or.inr
  · subst out; exact (classifyBinary all true ha hb).imp id Or.inr

theorem extractWordLive {roots values : List Nat}
    (all : ∀ w ∈ roots, Masked mask w) (builds : WordBuilds mask roots values)
    (hit : AvailableWord mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k t S, k ≤ values.length ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate all builds.1
      · exact all _ hv
    have ht : AvailableWord mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, t, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    obtain ⟨k', t', S', hk', hl, hsub⟩ := pullWord live (classifyWord all builds.1) available
    exact ⟨k', t', S', by simp only [List.length_cons]; omega, hl, hsub⟩

theorem insertWordMem {x w : Nat} {ws : List Nat} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]

theorem insertWordNodup {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (insertWord w ws).Nodup := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: insertWord w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [insertWordMem, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩

theorem insertWordSet (w : Nat) (ws : List Nat) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]

theorem eraseWordSet {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]

theorem gateTokenFields {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 64) = a ∧
    gateToken a b op keep / (4 * 3) % 64 = b := by
  unfold gateToken
  omega

def keepWord (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem keepPairSet {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h

theorem getWord {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb

theorem unaryChild {mask fuel a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : properWord mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    childState mask (gateToken a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (mask ^^^ x) (keepWord (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [childState, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, keepWord]

theorem binaryChild {mask fuel a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (binWord d x y)) (fresh : binWord d x y ∉ ws) :
    childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (binWord d x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (binWord d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) hb64 oh hk
  simp only [childState, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, binWord, properWord]

def WordViable (mask : Nat) (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset

def HasChild (mask : Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    childState mask (gateToken a b op keep) state = some child

theorem unaryProgress {mask fuel k t : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k t (insert (mask ^^^ x) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by
    rw [← List.mem_toFinset, he]
    simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := getWord xm
  have p := liveWordProper tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by
    unfold keep
    cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord save x ws
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := unaryChild (fuel := fuel) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup nd save x) (fun h => fn (keepSubset save x ws _ h)),
      k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord (mask ^^^ x) rest).toFinset
    rw [insertWordSet, keepSet nd he]
    exact tail

theorem binaryProgress {mask fuel k t : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k t (insert (binWord d x y) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := binWord d x y
  have p := liveWordProper tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail

theorem wordProgress {mask : Nat} {target : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 64) (h : WordViable mask target state) :
    target ∈ state.2.1 ∨ ∃ child, HasChild mask state child ∧ WordViable mask target child := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨nd, k, t, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    left
    change ws.toFinset = {target} at eq
    rw [← List.mem_toFinset, eq]
    simp
  | succ k =>
    right
    rcases live with ⟨u,U,x,_,eq,px,fresh,tail⟩ | ⟨U,x,y,d,eq,px,py,xy,fresh,tail⟩
    · exact unaryProgress nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← getWord xm, same, getWord ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact binaryProgress nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : binWord d y x ∉ insert y (insert x U) := by
        rw [binWord_comm d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k t (insert (binWord d y x) U) := by
        rw [binWord_comm d y x]; exact tail
      exact binaryProgress nd width cap eq' xy.symm (by omega) fresh' tail'

theorem rootWordSublist (base : List Nat) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _

theorem rootToken (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (rootWords base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [rootWords]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then rootWords ws (code >>> 1)
        else w :: rootWords ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]

variable {rows : Nat}

def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

theorem toNatMasked (v : BitVec rows) : Masked (fullMask rows) v.toNat := by
  unfold Masked fullMask
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt v.isLt]

theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl

theorem gateOfAvailable {bank : List Nat} {w : Nat}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def encodePoint (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : (Fin rows → Bool)) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeNot (f : (Fin rows → Bool)) : encodePoint (fun j => !f j) = ~~~encodePoint f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_not, encodeBit f ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
  simp [hi]

theorem encodeAnd (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : (Fin rows → Bool)) : Nat := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  pointWord fun i => word.testBit (sourceIndex i).val

theorem maskBit {i : Nat} (hi : i < rows) : (fullMask rows).testBit i = true := by
  simp [fullMask, Nat.testBit_two_pow_sub_one, hi]

theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]

theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))

theorem relabelMask (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex (fullMask rows) = fullMask rows := by
  have all : (fun i => (fullMask rows).testBit (sourceIndex i).val) = fun _ => true := by
    funext i
    exact maskBit (sourceIndex i).isLt
  have bits : encodePoint (fun _ : Fin rows => true) = BitVec.allOnes rows := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp [hi]
  simp [relabel, all, pointWord, bits, fullMask]

theorem relabelNot (sourceIndex : Fin rows → Fin rows) (a : Nat) :
    relabel sourceIndex (fullMask rows ^^^ a) = fullMask rows ^^^ relabel sourceIndex a := by
  have eq : (fun i => (fullMask rows ^^^ a).testBit (sourceIndex i).val) =
      fun i => !a.testBit (sourceIndex i).val := by
    funext i
    simp [Nat.testBit_xor, maskBit (sourceIndex i).isLt]
  simp only [relabel, eq, pointWord, encodeNot, notNat]

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem lowerRelabel (sourceIndex : Fin rows → Fin rows) {bank roots : List Nat}
    {src dst : Nat} {minimum : Nat}
    (old : Lower (fullMask rows) bank src minimum)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord (fullMask rows) bank (relabel sourceIndex w)) :
    Lower (fullMask rows) roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) (relabelMask sourceIndex)
    (relabelNot sourceIndex) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rw [goal]
  exact old

theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq

theorem lowerRelabelMasked (sourceIndex : Fin rows → Fin rows)
    {oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : Lower oldMask bank src minimum)
    (masks : relabel sourceIndex newMask = oldMask)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord oldMask bank (relabel sourceIndex w)) :
    Lower newMask roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) masks
    (fun w => by rw [relabelXor, masks]) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rwa [goal]

theorem extendKnownRelabel (sourceIndex : Fin rows → Fin rows) {bounds : List (Nat × List Nat × Nat × Nat)}
    {source destination : (Nat × List Nat × Nat × Nat)} (old : Known bounds) (mem : source ∈ bounds)
    (budget : destination.2.2.1 = source.2.2.1)
    (masks : relabel sourceIndex destination.1 = source.1)
    (goal : relabel sourceIndex destination.2.2.2 = source.2.2.2)
    (supply : ∀ w ∈ destination.2.1,
      AvailableWord source.1 source.2.1 (relabel sourceIndex w)) :
    Known (destination :: bounds) := by
  apply extendKnown old
  rw [budget]
  exact lowerRelabelMasked sourceIndex (old _ mem) masks goal supply

theorem relabelToNatBound (sourceIndex : Fin rows → Fin rows) (word : Nat) :
    Masked (fullMask rows) (relabel sourceIndex word) := toNatMasked _

theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i

theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)

theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
    (eq : relabel sourceIndex a = relabel sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [relabelBit, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]

def Dominates (mask target better worse : Nat) : Prop :=
  ∀ i, mask.testBit i = true →
    worse.testBit i = target.testBit i → better.testBit i = target.testBit i

def dominanceB (mask target better worse : Nat) : Bool :=
  (((worse ^^^ target) ^^^ mask) &&& (better ^^^ target) &&& mask) == 0

theorem dominanceB_spec {mask target better worse : Nat} :
    dominanceB mask target better worse = true ↔ Dominates mask target better worse := by
  rw [show dominanceB mask target better worse = true ↔
       (((worse ^^^ target) ^^^ mask) &&& (better ^^^ target) &&& mask) = 0 by simp [dominanceB]]
  constructor
  · intro hz i mi wi
    have bit := congrArg (fun n : Nat => n.testBit i) hz
    simp only [Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit] at bit
    cases ti : target.testBit i <;> cases bi : better.testBit i <;> simp_all
  · intro dom
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit]
    cases mi : mask.testBit i
    · simp
    cases wi : worse.testBit i <;> cases ti : target.testBit i <;>
      cases bi : better.testBit i <;> simp_all [Dominates]

theorem dominanceRefl (mask target word : Nat) : Dominates mask target word word :=
  fun _ _ h => h

theorem dominanceTrans {mask target a b c : Nat}
    (ab : Dominates mask target a b) (bc : Dominates mask target b c) :
    Dominates mask target a c :=
  fun i hi hc => ab i hi (bc i hi hc)

theorem dominanceBin {mask target a b c d : Nat} (op : Bool)
    (ac : Dominates mask target a c) (bd : Dominates mask target b d) :
    Dominates mask target (binWord op a b) (binWord op c d) := by
  intro i mi matchBit
  have h₁ := ac i mi
  have h₂ := bd i mi
  cases op <;> simp only [binWord, Bool.false_eq_true, ite_true, ite_false,
    Nat.testBit_and, Nat.testBit_or] at matchBit ⊢ <;>
    cases ht : target.testBit i <;> cases ha : a.testBit i <;> cases hb : b.testBit i <;>
    cases hc : c.testBit i <;> cases hd : d.testBit i <;> simp_all

theorem dominanceTarget {mask target word : Nat} (gw : Masked mask word)
    (gt : Masked mask target) (h : Dominates mask target word target) :
    word = target := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hm : mask.testBit i = true
  · exact h i hm rfl
  · have hw := congrArg (fun n : Nat => n.testBit i) gw
    have ht := congrArg (fun n : Nat => n.testBit i) gt
    simp_all [Nat.testBit_and]

def MonoGate (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b)

def MonoBuilds (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => MonoGate mask bank w ∧ MonoBuilds mask (w :: bank) ws

def MonoLower (mask : Nat) (bank : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, MonoBuilds mask bank values →
    AvailableWord mask (values ++ bank) target → minimum ≤ values.length

def DomPool (mask target : Nat) (bank source : List Nat) : Prop :=
  ∀ w, AvailableWord mask source w →
    ∃ d, AvailableWord mask bank d ∧ Dominates mask target d w

theorem domPoolCons {mask target w d : Nat} {bank source : List Nat}
    (supply : DomPool mask target bank source)
    (av : AvailableWord mask bank d) (dom : Dominates mask target d w) :
    DomPool mask target bank (w :: source) := by
  intro v hv
  rcases hv with eq | eq | hv
  · subst v; exact ⟨0, Or.inl rfl, dominanceRefl mask target 0⟩
  · subst v; exact ⟨mask, Or.inr (Or.inl rfl), dominanceRefl mask target mask⟩
  · rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨d, av, dom⟩
    · exact supply _ (Or.inr (Or.inr hv))

theorem dominanceSkip {mask target w d : Nat} {bank : List Nat}
    (av : AvailableWord mask bank d) (dom : Dominates mask target d w) :
    DomPool mask target bank (w :: bank) :=
  domPoolCons (fun _ h => ⟨_, h, dominanceRefl mask target _⟩) av dom

def DomBuilds (mask target : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => MonoGate mask bank w ∧
    (∀ d, AvailableWord mask bank d → ¬ Dominates mask target d w) ∧
    DomBuilds mask target (w :: bank) ws

theorem normalizeDominance {mask target : Nat} (gt : Masked mask target)
    {original bank values : List Nat} (build : MonoBuilds mask original values)
    (supply : DomPool mask target bank original)
    (bounded : ∀ w ∈ bank, Masked mask w)
    (hit : AvailableWord mask (values ++ original) target) :
    ∃ normalized, normalized.length ≤ values.length ∧
      DomBuilds mask target bank normalized ∧ AvailableWord mask (normalized ++ bank) target := by
  classical
  induction values generalizing original bank with
  | nil =>
    obtain ⟨d, av, dominates⟩ := supply target hit
    have eq := dominanceTarget (maskedAvailable bounded av) gt dominates
    exact ⟨[], Nat.le_refl _, trivial, eq ▸ av⟩
  | cons w ws ih =>
    have hit' : AvailableWord mask (ws ++ w :: original) target := by
      simpa [AvailableWord, List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hit
    obtain ⟨a, b, ha, hb, gate⟩ := build.1
    obtain ⟨a', avA, domA⟩ := supply a ha
    obtain ⟨b', avB, domB⟩ := supply b hb
    have simulate (op : Bool) (wEq : w = binWord op a b) :
        ∃ normalized, normalized.length ≤ (w :: ws).length ∧
          DomBuilds mask target bank normalized ∧ AvailableWord mask (normalized ++ bank) target := by
      let v := binWord op a' b'
      have vd : Dominates mask target v w := wEq ▸ dominanceBin op domA domB
      have vg : MonoGate mask bank v := ⟨a', b', avA, avB, by cases op <;> simp [v, binWord]⟩
      by_cases redundant : ∃ d, AvailableWord mask bank d ∧ Dominates mask target d v
      · obtain ⟨d, av, dv⟩ := redundant
        obtain ⟨ys, len, good, out⟩ := ih build.2 (domPoolCons supply av (dominanceTrans dv vd)) bounded hit'
        exact ⟨ys, by simp only [List.length_cons]; omega, good, out⟩
      · have grow : DomPool mask target (v :: bank) original := by
          intro x hx
          obtain ⟨d, av, dx⟩ := supply x hx
          exact ⟨d, availableWeaken (fun _ hm => Or.inr (Or.inr (List.mem_cons_of_mem _ hm))) av, dx⟩
        have mb : ∀ x ∈ v :: bank, Masked mask x := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact maskedGate bounded (Or.inr vg)
          · exact bounded _ hx
        obtain ⟨ys, len, good, out⟩ :=
          ih build.2 (domPoolCons grow (Or.inr (Or.inr List.mem_cons_self)) vd) mb hit'
        refine ⟨v :: ys, by simp [len], ⟨vg, fun d av dv => redundant ⟨d, av, dv⟩, good⟩, ?_⟩
        simpa [AvailableWord, List.mem_append, List.mem_cons, or_assoc, or_left_comm] using out
    rcases gate with h | h
    · exact simulate false h
    · exact simulate true h

def DominanceRule (enabled : Bool) (mask target : Nat) (stock : List Nat)
    (S : Finset Nat) (w : Nat) : Prop :=
  enabled = true → ∀ x, (x ∈ S ∨ AvailableWord mask stock x) → ¬ Dominates mask target x w

def MonoPlan (enabled : Bool) (mask target : Nat) (stock : List Nat) :
    Nat → Finset Nat → Prop
  | 0, S => S = {target} ∧ properWord mask target
  | k + 1, S => ∃ (U : Finset Nat) (a b : Nat) (op : Bool),
      S = insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord op a b ∉ S ∧ binWord op a b ∉ stock ∧ DominanceRule enabled mask target stock S (binWord op a b) ∧
      MonoPlan enabled mask target stock k (insert (binWord op a b) U)

theorem monoPlanLive {enabled : Bool} {stock : List Nat} {k : Nat} {S : Finset Nat}
    (run : MonoPlan enabled mask target stock k S) : LiveWord mask target k 0 S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := run
    exact LiveWord.stop hp
  | succ k ih =>
    obtain ⟨U, a, b, op, rfl, pa, pb, ab, fresh, _, _, tail⟩ := run
    exact LiveWord.binary pa pb ab fresh (ih tail)

def AdmissibleBuilds (enabled : Bool) (mask target : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => MonoGate mask bank w ∧
    (enabled = true → ∀ d, AvailableWord mask bank d → ¬ Dominates mask target d w) ∧
    AdmissibleBuilds enabled mask target (w :: bank) ws

theorem monoAdmissible {mask : Nat} {bank values : List Nat}
    (build : MonoBuilds mask bank values) : AdmissibleBuilds false mask target bank values := by
  induction values generalizing bank with
  | nil => trivial
  | cons w ws ih => exact ⟨build.1, by simp, ih build.2⟩

theorem domAdmissible {mask : Nat} {bank values : List Nat}
    (build : DomBuilds mask target bank values) : AdmissibleBuilds true mask target bank values := by
  induction values generalizing bank with
  | nil => trivial
  | cons w ws ih => exact ⟨build.1, fun _ => build.2.1, ih build.2.2⟩

theorem extractMonoPlan {enabled : Bool} {stock bank values : List Nat}
    (stockSub : ∀ w ∈ stock, w ∈ bank)
    (masked : ∀ w ∈ bank, Masked mask w)
    (build : AdmissibleBuilds enabled mask target bank values)
    (hit : AvailableWord mask (values ++ bank) target) (goal : properWord mask target) :
    ∃ k S, k ≤ values.length ∧ MonoPlan enabled mask target stock k S ∧ ∀ w ∈ S, w ∈ bank := by
  have mem := (hit.resolve_left goal.1).resolve_left goal.2
  induction values generalizing bank with
  | nil => exact ⟨0, {target}, Nat.zero_le _, ⟨rfl, goal⟩, by simpa using mem⟩
  | cons w ws ih =>
    have sub : ∀ v ∈ stock, v ∈ w :: bank := fun v hv => List.mem_cons_of_mem _ (stockSub v hv)
    have masked' : ∀ v ∈ w :: bank, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate masked (Or.inr build.1)
      · exact masked _ hv
    have mem' : target ∈ ws ++ w :: bank := by
      simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using mem
    obtain ⟨k, S, hk, plan, hs⟩ := ih sub masked' build.2.2 (Or.inr (Or.inr mem')) mem'
    have dropped (h : w ∉ S ∨ w ∈ bank) : ∀ v ∈ S, v ∈ bank := by
      intro v hv
      rcases List.mem_cons.mp (hs v hv) with rfl | hv'
      · exact h.resolve_left (fun hn => hn hv)
      · exact hv'
    by_cases used : w ∈ S
    swap
    · exact ⟨k, S, by simp only [List.length_cons]; omega, plan, dropped (Or.inl used)⟩
    by_cases old : w ∈ bank
    · exact ⟨k, S, by simp only [List.length_cons]; omega, plan, dropped (Or.inr old)⟩
    have proper := liveWordProper (monoPlanLive plan) w used
    have binary : binaryWitness mask bank w := by
      obtain ⟨a, b, ha, hb, h | h⟩ := build.1
      · rw [h]
        refine (classifyBinary masked false ha hb).resolve_left ?_
        intro hr
        exact ((hr.resolve_left (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using old)) (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using proper))
      · rw [h]
        refine (classifyBinary masked true ha hb).resolve_left ?_
        intro hr
        exact ((hr.resolve_left (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using old)) (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using proper))
    obtain ⟨op, a, b, ha, hb, pa, pb, ab, rfl⟩ := binary
    let v := binWord op a b
    let U := S.erase v
    have bankU : ∀ x ∈ U, x ∈ bank := by
      intro x hx
      obtain ⟨ne, hx⟩ := Finset.mem_erase.mp hx
      exact (List.mem_cons.mp (hs x hx)).resolve_left ne
    have bankNew : ∀ x ∈ insert a (insert b U), x ∈ bank := by simpa using And.intro ha (And.intro hb bankU)
    have rule : DominanceRule enabled mask target stock (insert a (insert b U)) v := by
      intro on d hd
      apply build.2.1 on d
      rcases hd with hd | hd
      · exact Or.inr (Or.inr (bankNew d hd))
      · exact availableWeaken (fun y hy => Or.inr (Or.inr (stockSub y hy))) hd
    refine ⟨k+1, _, by simp only [List.length_cons]; omega,
      ⟨U,a,b,op,rfl,pa,pb,ab,fun h => old (bankNew _ h),fun h => old (stockSub _ h),rule,?_⟩, bankNew⟩
    simpa [U, v, Finset.insert_erase used] using plan

theorem keepFilterEq {S U : Finset Nat} {a b : Nat} (ab : a ≠ b)
    (eq : S = insert a (insert b U)) :
    S.filter (fun x => (decide (a ∈ U) = true ∨ x ≠ a) ∧
      (decide (b ∈ U) = true ∨ x ≠ b)) = U := by
  ext x
  rw [Finset.mem_filter, eq]
  by_cases ha : x = a
  · subst x; simp [ab]
  by_cases hb : x = b
  · subst x; simp [ab.symm]
  simp [ha, hb]

theorem monoPlanWeaken {enabled : Bool} {stock : List Nat} {k : Nat} {S : Finset Nat}
    (h : MonoPlan enabled mask target stock k S) :
    MonoPlan false mask target stock k S := by
  induction k generalizing S with
  | zero => exact h
  | succ k ih =>
    obtain ⟨U,a,b,op,eq,pa,pb,ab,fresh,old,_,tail⟩ := h
    exact ⟨U,a,b,op,eq,pa,pb,ab,fresh,old,by simp [DominanceRule],ih tail⟩

theorem monoLowerWeaken {mask target minimum : Nat} {old new : List Nat}
    (lower : MonoLower mask old target minimum) (supply : ∀ w ∈ new, AvailableWord mask old w) :
    MonoLower mask new target minimum := by
  intro values build hit
  apply lower values
  · clear hit lower
    induction values generalizing new old with
    | nil => trivial
    | cons v vs ih =>
      obtain ⟨a,b,ha,hb,g⟩ := build.1
      refine ⟨⟨a,b,availableWeaken supply ha,availableWeaken supply hb,g⟩, ih ?_ build.2⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)
  · apply availableWeaken _ hit
    intro w hw
    rcases List.mem_append.mp hw with hv | hn
    · exact Or.inr (Or.inr (List.mem_append_left _ hv))
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_append_right _ hx))) (supply _ hn)

namespace PackedRect

def domN (w d : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.land w 4095) (Nat.sub 16777215 d)) 0 &&
  Nat.beq (Nat.land (Nat.land d (Nat.sub 16777215 w)) 16773120) 0

def blk (m : Bool) (w d : ℕ) : Bool := cond m (domN w d) (Nat.beq w d)

def base10 : List ℕ :=
  [113184, 430348, 902208, 3227782, 5521457, 5689661, 8532035, 11083800, 13501056, 15731968]

def base12 : List ℕ := 0 :: 16777215 :: base10

theorem land_compl (w : ℕ) : w &&& (16777215 - w) = 0 := by
  rcases lt_or_ge w (2 ^ 24) with h | h
  · apply Nat.eq_of_testBit_eq
    intro i
    have e : 16777215 - w = 2 ^ 24 - (w + 1) := by omega
    rw [e, Nat.testBit_and, Nat.testBit_two_pow_sub_succ h]
    cases w.testBit i <;> simp
  · have e : 16777215 - w = 0 := by omega
    simp [e]

theorem domN_refl (w : ℕ) : domN w w = true := by
  have h := land_compl w
  have h1 : Nat.land (Nat.land w 4095) (Nat.sub 16777215 w) = 0 := by
    show (w &&& 4095) &&& (16777215 - w) = 0
    rw [Nat.and_right_comm, h]; simp
  have h2 : Nat.land (Nat.land w (Nat.sub 16777215 w)) 16773120 = 0 := by
    show (w &&& (16777215 - w)) &&& 16773120 = 0
    rw [h]; simp
  unfold domN
  rw [h1, h2]
  rfl

theorem blk_refl (m : Bool) (w : ℕ) : blk m w w = true := by
  cases m
  · simp [blk]
  · simp [blk, domN_refl]

def Reach (m : Bool) : Finset Nat → Nat → Prop
  | D, 0 => D = {4095}
  | D, k + 1 => D = {4095} ∨ ∃ (u v w : Nat) (ka kb : Bool),
    u ∈ D ∧ v ∈ D ∧ (w = u &&& v ∨ w = u ||| v) ∧
    (∀ d ∈ D, blk m w d = false) ∧ True ∧
    Reach m (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k

theorem Reach.ind {m : Bool} {P : ∀ D k, Reach m D k → Prop}
    (done : ∀ k, P {4095} k (by cases k <;> first | rfl | exact Or.inl rfl))
    (step : ∀ D k u v w (ka kb : Bool) (hu : u ∈ D) (hv : v ∈ D)
      (hw : w = u &&& v ∨ w = u ||| v) (hd : ∀ d ∈ D, blk m w d = false), True →
      (tail : Reach m (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k) →
      P (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k tail →
      P D (k + 1) (Or.inr ⟨u,v,w,ka,kb,hu,hv,hw,hd,trivial,tail⟩))
    {D k} (h : Reach m D k) : P D k h := by
  induction k generalizing D with
  | zero =>
    change D = {4095} at h
    subst D
    exact done 0
  | succ k ih =>
    rcases h with he | ⟨u, v, w, ka, kb, hu, hv, gate, hd, hb, tail⟩
    · subst D
      exact done (k + 1)
    · exact step D k u v w ka kb hu hv gate hd hb tail (ih tail)

theorem Reach.card {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) : D.card ≤ k + 1 := by
  induction h using Reach.ind with
  | done k => simp
  | step D k u v w ka kb hu hv hw hd hb _ ih =>
    have hwD : w ∉ D := fun hm => by
      have := hd w hm
      rw [blk_refl] at this
      exact Bool.noConfusion this
    have hwF : w ∉ D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwD (Finset.mem_of_mem_filter _ hm)
    rw [Finset.card_insert_of_notMem hwF] at ih
    have hsub : D ⊆ insert u (insert v
        (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) := by
      intro x hx
      by_cases h1 : x = u
      · simp [h1]
      by_cases h2 : x = v
      · simp [h2]
      simp [hx, h1, h2]
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_insert_le u (insert v
        (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))))
    have h4 := Finset.card_insert_le v
        (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))
    omega

theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]

theorem Reach.sep {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) (e i : ℕ) (he : e < 12)
    (hi : 12 ≤ i) : ∃ w ∈ D, w.testBit e = true ∧ w.testBit i = false := by
  induction h using Reach.ind with
  | done k =>
    refine ⟨4095, by simp, ?_, ?_⟩
    · rw [tb4095]; simpa using he
    · rw [tb4095]; simpa using hi
  | step D k u v w ka kb hu hv hw hd hb _ ih =>
    obtain ⟨x, hx, h1, h2⟩ := ih
    rcases Finset.mem_insert.mp hx with hxw | hx
    · subst hxw
      rcases hw with hw | hw
      · subst hw
        rw [Nat.testBit_and] at h1 h2
        cases hum : u.testBit i
        · exact ⟨u, hu, by simp_all, hum⟩
        · exact ⟨v, hv, by simp_all, by simp_all⟩
      · subst hw
        rw [Nat.testBit_or] at h1 h2
        cases hue : u.testBit e
        · exact ⟨v, hv, by simp_all, by simp_all⟩
        · exact ⟨u, hu, hue, by simp_all⟩
    · exact ⟨x, Finset.mem_of_mem_filter _ hx, h1, h2⟩

def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl

def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)

def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12

theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp

theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]

theorem sep_bit {m : Bool} {D : Finset ℕ} {k : ℕ} (hR : Reach m D k) (p : ℕ) (hp : p < 144) :
    ∃ x ∈ D, (rectW x).testBit p = true := by
  obtain ⟨x, hx, h1, h2⟩ := hR.sep (p / 12) (12 + p % 12) (by omega) (by omega)
  refine ⟨x, hx, ?_⟩
  have := rectW_tb x (p / 12) (p % 12) (by omega) (Nat.mod_lt _ (by norm_num)) h1 h2
  rwa [Nat.div_add_mod] at this

def full : ℕ := 22300745198530623141535718272648361505980415

theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]

def covR (c : ℕ) : Bool := Nat.beq (Nat.land c full) full

theorem covR_of (c : ℕ) (h : ∀ p, p < 144 → c.testBit p = true) : covR c = true := by
  have e : Nat.land c full = full := by
    show c &&& full = full
    rw [full_eq]
    apply Nat.eq_of_testBit_eq
    intro p
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hp : p < 144
    · simp [hp, h p hp]
    · simp [hp]
  unfold covR
  rw [e]
  exact Nat.beq_refl _

def orR : List ℕ → ℕ
  | [] => 0
  | x :: l => Nat.lor (rectW x) (orR l)

theorem orR_tb (p : ℕ) : ∀ l : List ℕ, ∀ x ∈ l, (rectW x).testBit p = true →
    (orR l).testBit p = true := by
  intro l
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    intro x hx h
    show (rectW a ||| orR l).testBit p = true
    rw [Nat.testBit_or]
    rcases List.mem_cons.mp hx with hxa | hx
    · rw [← hxa, h]; rfl
    · rw [ih x hx h]; simp

theorem cover_sound {m : Bool} {l : List ℕ} {k : ℕ} (h : covR (orR l) = false) :
    ¬ Reach m l.toFinset k := by
  intro hR
  have : covR (orR l) = true := by
    apply covR_of
    intro p hp
    obtain ⟨x, hx, hb⟩ := sep_bit hR p hp
    exact orR_tb p l x (List.mem_toFinset.mp hx) hb
  rw [h] at this
  exact Bool.noConfusion this
def bor (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) b true a
def band (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) false b a
def bnot (a : Bool) : Bool := @Bool.rec (fun _ => Bool) true false a

theorem bor_eq (a b : Bool) : bor a b = (a || b) := by cases a <;> rfl
theorem band_eq (a b : Bool) : band a b = (a && b) := by cases a <;> rfl
theorem bnot_eq (a : Bool) : bnot a = !a := by cases a <;> rfl
def tb' (w e : ℕ) : Bool := bnot (Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb'_eq (w e : ℕ) : tb' w e = tb w e := by
  unfold tb' tb; rw [bnot_eq]

def rect' (x J n : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ) 0
    (fun e ih => Nat.lor (@Bool.rec (fun _ => ℕ) 0 (Nat.shiftLeft J (Nat.mul 12 e)) (tb' x e)) ih) n

theorem rect'_eq (x J n : ℕ) : rect' x J n = rect x J n := by
  induction n with
  | zero => rfl
  | succ e ih =>
    show Nat.lor (@Bool.rec (fun _ => ℕ) 0 (Nat.shiftLeft J (Nat.mul 12 e)) (tb' x e)) (rect' x J e) =
      Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)
    rw [ih, tb'_eq]
    cases tb x e <;> rfl

theorem rectTest (x J n q : Nat) (bounded : J < 4096) :
    (rect x J n).testBit q =
      (decide (q / 12 < n) && x.testBit (q / 12) && J.testBit (q % 12)) := by
  induction n with
  | zero => simp [rect]
  | succ n ih =>
    change ((cond (tb x n) (J <<< (12*n)) 0) ||| rect x J n).testBit q = _
    rw [Nat.testBit_or, ih, tb_eq]
    by_cases before : q / 12 < n
    · have start : ¬ 12*n ≤ q := by omega
      have next : q/12 < n+1 := by omega
      cases x.testBit n <;> simp [Nat.testBit_shiftLeft, start, before, next]
    by_cases lane : q / 12 = n
    · have start : 12*n ≤ q := by omega
      have off : q-12*n = q % 12 := by omega
      have next : q/12 < n+1 := by omega
      cases enabled : x.testBit n <;> simp [Nat.testBit_shiftLeft, start, off, before, next, lane, enabled]
    · have next : ¬ q/12 < n+1 := by omega
      have off : 12 ≤ q-12*n := by omega
      have beyond : J.testBit (q-12*n) = false := by
        apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le bounded (Nat.pow_le_pow_right (by decide : 0 < 2) off)
      cases x.testBit n <;> simp [Nat.testBit_shiftLeft, before, next, beyond]

def rectScan (p : Nat → Bool) : Nat → Nat → Bool :=
  Nat.rec p (fun k prev s => prev s && prev (s + 2^k))

theorem rectScanAt {p : Nat → Bool} {k s i : Nat}
    (h : rectScan p k s = true) (lo : s ≤ i) (hi : i < s + 2^k) : p i = true := by
  induction k generalizing s with
  | zero =>
    have eq : i = s := by omega
    simpa [eq, rectScan] using h
  | succ k ih =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
    by_cases half : i < s + 2^k
    · exact ih left lo half
    · apply ih right (by omega)
      rw [Nat.pow_succ] at hi
      omega

def rectRowMask (p : Nat) : Nat :=
  let table := 0xfffffffffffffffffffff000ffffff000fffffffff000000fff000fffffffff000fff000fff000000ffffff000000000000fffffffff000ffffff000000fff000fff000fff000000000000ffffff000000fff000000000000fff000000000000
  (unpack table 48 (p &&& 15)) |||
    ((unpack table 48 ((p >>> 4) &&& 15)) <<< 48) |||
    ((unpack table 48 ((p >>> 8) &&& 15)) <<< 96)

def rectRepeat (J : Nat) : Nat := J * 0x1001001001001001001001001001001001

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rectArithmeticCheck :
    rectScan (fun v => Nat.beq (rectRowMask v) (rect' v 4095 12) &&
      Nat.beq (rectRepeat v) (rect' 4095 v 12)) 12 0 = true := by
  decide +kernel

theorem rectArithmeticAt {i : Nat} (h : i < 4096) :
    rectRowMask i = rect i 4095 12 ∧ rectRepeat i = rect 4095 i 12 := by
  have line := rectScanAt rectArithmeticCheck (i := i) (Nat.zero_le _) (by simpa using h)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp line
  exact ⟨(Nat.beq_eq.mp a).trans (rect'_eq ..), (Nat.beq_eq.mp b).trans (rect'_eq ..)⟩

def rectW' (x : Nat) : Nat :=
  let J := (x >>> 12) ^^^ 4095
  if Nat.blt J 4096 then rectRowMask (x % 4096) &&& rectRepeat J
  else rect' x J 12

theorem rectW'_eq (x : Nat) : rectW' x = rectW x := by
  unfold rectW' rectW
  let J := (x >>> 12) ^^^ 4095
  change (if Nat.blt J 4096 then rectRowMask (x % 4096) &&& rectRepeat J
    else rect' x J 12) = rect x J 12
  split
  · next good =>
    have small := Nat.blt_eq.mp good
    have modSmall : x % 4096 < 4096 := Nat.mod_lt _ (by decide)
    rw [(rectArithmeticAt modSmall).1, (rectArithmeticAt small).2]
    apply Nat.eq_of_testBit_eq
    intro q
    rw [Nat.testBit_and, rectTest _ _ _ _ (by decide), rectTest _ _ _ _ small,
      rectTest _ _ _ _ small, tb4095, tb4095]
    change (_ && (x % 2^12).testBit (q/12) && _ && _) = _
    rw [Nat.testBit_mod_two_pow]
    have modLt : q % 12 < 12 := Nat.mod_lt _ (by decide)
    simp only [modLt, decide_true, Bool.and_true]
    cases decide (q/12 < 12) <;> rfl
  · exact rect'_eq ..

theorem ite_p {c : Prop} [Decidable c] (a b : ℕ) (h : c) : (if c then a else b) = a := by
  split
  · rfl
  · contradiction

theorem ite_n {c : Prop} [Decidable c] (a b : ℕ) (h : ¬ c) : (if c then a else b) = b := by
  split
  · contradiction
  · rfl

theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab

theorem kw_step (D D' : Finset ℕ) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, e < 12 → 12 ≤ i →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', e < 12 → e' < 12 → 12 ≤ i → 12 ≤ i' → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, e < 12 → 12 ≤ i →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', e < 12 → e' < 12 → 12 ≤ i → 12 ≤ i' → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, e < 12 → 12 ≤ i → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_p _ _ (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_n _ _ (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_p _ _ (h3), ite_p _ _ (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_n _ _ (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_n _ _ (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_n _ _ h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_n _ _ h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_n _ _ (h3n)]
        exact h3

theorem size_lb2 (D : Finset ℕ) (u v : ℕ) (ka kb : Bool) :
    D.card ≤ (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))).card +
      (cond ka 0 1 + cond kb 0 1) := by
  have hsub : D ⊆ (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ∪
      ((cond ka ∅ {u}) ∪ (cond kb ∅ {v})) := by
    intro x hx
    by_cases h1 : x = u <;> by_cases h2 : x = v <;> cases ka <;> cases kb <;> simp_all
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))
    ((cond ka ∅ {u}) ∪ (cond kb ∅ {v}))
  have h3 := Finset.card_union_le (cond ka (∅ : Finset ℕ) {u}) (cond kb ∅ {v})
  have h4 : (cond ka (∅ : Finset ℕ) {u}).card = cond ka 0 1 := by cases ka <;> simp
  have h5 : (cond kb (∅ : Finset ℕ) {v}).card = cond kb 0 1 := by cases kb <;> simp
  omega

theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem Reach.kw {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) (ht : D.card = k + 1) :
    ∃ f : ℕ → ℕ → ℕ,
      (∀ e i, e < 12 → 12 ≤ i →
        f e i ∈ D ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
      (∀ e i e' i', e < 12 → e' < 12 → 12 ≤ i → 12 ≤ i' → f e i = f e' i' → f e i' = f e i) := by
  induction h using Reach.ind with
  | done k =>
    refine ⟨fun _ _ => 4095, ?_, ?_⟩
    · intro e i he hi
      refine ⟨by simp, ?_, ?_⟩
      · rw [tb4095]; simpa using he
      · rw [tb4095]; simpa using hi
    · intros; rfl
  | step D k u v w ka kb hu hv hw hd hb hR ih =>
    have hwD : w ∉ D := fun hm => by
      have := hd w hm
      rw [blk_refl] at this
      exact Bool.noConfusion this
    have hwu : w ≠ u := fun h => hwD (h ▸ hu)
    have hwv : w ≠ v := fun h => hwD (h ▸ hv)
    have huv : u ≠ v := by
      rintro rfl
      rcases hw with hw | hw
      · rw [Nat.and_self] at hw; exact hwu hw
      · rw [Nat.or_self] at hw; exact hwu hw
    have hwF : w ∉ D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwD (Finset.mem_of_mem_filter _ hm)
    have hkk : ka = false ∧ kb = false := by
      have h1 := hR.card
      rw [Finset.card_insert_of_notMem hwF] at h1
      have h2 := size_lb2 D u v ka kb
      generalize (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))).card = c at h1 h2
      cases ka <;> cases kb
      · exact ⟨rfl, rfl⟩
      · exfalso
        have h2' : D.card ≤ c + (1 + 0) := h2
        omega
      · exfalso
        have h2' : D.card ≤ c + (0 + 1) := h2
        omega
      · exfalso
        have h2' : D.card ≤ c + (0 + 0) := h2
        omega
    obtain ⟨rfl, rfl⟩ := hkk
    have h1 := hR.card
    rw [Finset.card_insert_of_notMem hwF] at h1
    have h2 : D.card ≤ (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))).card + (1 + 1) :=
      size_lb2 D u v false false
    have hc : (insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v)))).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hwF]; omega
    obtain ⟨f, hf, hr⟩ := ih hc
    have huD : u ∉ insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact hwu h.symm
      · have := (Finset.mem_filter.mp h).2.1
        simp at this
    have hvD : v ∉ insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact hwv h.symm
      · have := (Finset.mem_filter.mp h).2.2
        simp at this
    have hsub : ∀ x ∈ insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))), x ≠ w → x ∈ D := by
      intro x hx hxw
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxw
      · exact Finset.mem_of_mem_filter _ h
    rcases hw with rfl | rfl
    · exact kw_step D _ u v (u &&& v) (fun _ i => !(u.testBit i)) f hu hv huv huD hvD hsub hf hr
        (fun e i h1 h2 h3 => and_cu u v e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv u v e i h1 h2 h3)
        (fun e i e' i' h => h.symm)
    · exact kw_step D _ u v (u ||| v) (fun e _ => u.testBit e) f hu hv huv huD hvD hsub hf hr
        (fun e i h1 h2 h3 => or_cu u v e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv u v e i h1 h2 h3)
        (fun e i e' i' _ => rfl)

theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q

theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q

theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q

theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]

theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl

theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim

def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)

def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)

theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]

theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]

theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp

theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp

def rowM : ℕ := 5445847423328601499764522166702896582657

theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩

def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM

def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095

def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)

def hull (p : ℕ) : ℕ := hullC (Nat.land p full)

theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩

theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩

theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩

theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩

def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))

def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))

def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))

def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0

def orL : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.lor a (orL l)

def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)

def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')

def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)

theorem Part.rect {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, IsRect z.1 := h.1

theorem Part.bnd {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → q < 144 := h.2.1

theorem Part.disj {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) := h.2.2.1

theorem Part.cov {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ q, q < 144 → ∃ z ∈ zs, z.1 q := h.2.2.2.1

theorem Part.sub {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true := h.2.2.2.2

theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2

theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl

theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)

theorem orL_tb' (q : ℕ) : ∀ as : List ℕ, ∀ a ∈ as, a.testBit q = true →
    (orL as).testBit q = true := by
  intro as
  induction as with
  | nil => intro a ha; simp at ha
  | cons b l ih =>
    intro a ha h
    show (Nat.lor b (orL l)).testBit q = true
    rw [tb_lor]
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [h]; rfl
    · rw [ih a ha h]; simp

theorem Part.covR {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    covR (orL (zs.map Prod.snd)) = true := by
  apply covR_of
  intro q hq
  obtain ⟨z, hz, hzq⟩ := hP.cov q hq
  exact orL_tb' q _ z.2 (List.mem_map.mpr ⟨z, hz, rfl⟩) (hP.sub z hz q hzq)

theorem part_of_reach {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hlen : l.length = k + 1)
    (hR : Reach m l.toFinset k) :
    ∃ zs : List ((ℕ → Prop) × ℕ), zs.map Prod.snd = l.map rectW ∧ Part zs := by
  have hc : l.toFinset.card = k + 1 := by rw [List.toFinset_card_of_nodup hnd, hlen]
  obtain ⟨f, hf, hr⟩ := hR.kw hc
  refine ⟨l.map (fun w => ((fun q => q < 144 ∧ f (q / 12) (12 + q % 12) = w), rectW w)), ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      intro e i e' i' he hi he' hi' h1 h2
      have h1' : f ((12 * e + i) / 12) (12 + (12 * e + i) % 12) = w := h1.2
      have h2' : f ((12 * e' + i') / 12) (12 + (12 * e' + i') % 12) = w := h2.2
      have e1 : (12 * e + i) / 12 = e := by omega
      have e2 : (12 * e + i) % 12 = i := by omega
      have e3 : (12 * e' + i') / 12 = e' := by omega
      have e4 : (12 * e' + i') % 12 = i' := by omega
      have e5 : (12 * e + i') / 12 = e := by omega
      have e6 : (12 * e + i') % 12 = i' := by omega
      rw [e1, e2] at h1'
      rw [e3, e4] at h2'
      show 12 * e + i' < 144 ∧ f ((12 * e + i') / 12) (12 + (12 * e + i') % 12) = w
      rw [e5, e6]
      exact ⟨by omega, (hr e (12 + i) e' (12 + i') he he' (by omega) (by omega)
        (h1'.trans h2'.symm)).trans h1'⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) hnd
    · intro q hq
      have h := (hf (q / 12) (12 + q % 12) (by omega) (by omega)).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp h, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      have hq1 : q < 144 := hq.1
      have hq2 : f (q / 12) (12 + q % 12) = w := hq.2
      have h := hf (q / 12) (12 + q % 12) (by omega) (by omega)
      rw [hq2] at h
      have h3 := rectW_tb w (q / 12) (q % 12) (by omega) (Nat.mod_lt _ (by norm_num)) h.2.1 h.2.2
      rwa [Nat.div_add_mod] at h3

theorem rectOK1_sound {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hlen : l.length = k + 1)
    (hR : Reach m l.toFinset k) : rectOK1 l = true := by
  obtain ⟨zs, he, hP⟩ := part_of_reach hnd hlen hR
  unfold rectOK1
  rw [← he]
  exact avOK1_sound hP

def rectP1 (l : List ℕ) (k : ℕ) : Bool := !(Nat.beq l.length (Nat.succ k)) || rectOK1 l
def tw' (l : List ℕ) : ℕ → ℕ → ℕ :=
  @List.rec ℕ (fun _ => ℕ → ℕ → ℕ) (fun _ t => t)
    (fun a _ ih o t => ih (Nat.lor o a) (Nat.lor t (Nat.land o a))) l

theorem tw'_eq (l : List ℕ) : ∀ o t : ℕ, tw' l o t = tw l o t := by
  induction l with
  | nil => intro o t; rfl
  | cons a l ih =>
    intro o t
    show tw' l (Nat.lor o a) (Nat.lor t (Nat.land o a)) = tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))
    exact ih _ _

def hullsOK' (t : ℕ) (l : List ℕ) : ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → Bool) (fun _ => true)
    (fun a _ ih acc => (fun h => band (Nat.beq (Nat.land h a) h)
      (band (Nat.beq (Nat.land acc h) 0) (ih (Nat.lor acc h)))) (priv t a)) l

theorem hullsOK'_eq (t : ℕ) (l : List ℕ) : ∀ acc : ℕ, hullsOK' t l acc = hullsOK t l acc := by
  induction l with
  | nil => intro acc; rfl
  | cons a l ih =>
    intro acc
    show band (Nat.beq (Nat.land (priv t a) a) (priv t a))
      (band (Nat.beq (Nat.land acc (priv t a)) 0) (hullsOK' t l (Nat.lor acc (priv t a)))) =
      (Nat.beq (Nat.land (priv t a) a) (priv t a) &&
        (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a))))
    rw [ih, band_eq, band_eq]

def mapW' (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun x _ ih => rectW' x :: ih) l

theorem mapW'_eq (l : List ℕ) : mapW' l = l.map rectW := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show rectW' x :: mapW' l = rectW x :: l.map rectW
    rw [ih, rectW'_eq]
def Pc (x e i : ℕ) : Prop := x.testBit e = true ∧ x.testBit i = false

def IsRect2 (S : ℕ → ℕ → Prop) : Prop := ∀ e i e' i' : ℕ, S e i → S e' i' → S e i'

theorem pc_rect (x : ℕ) : IsRect2 (Pc x) := fun _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩

def KS (D : Finset ℕ) (j : ℕ) (f : ℕ → ℕ → ℕ) (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ)
    (Pi : ℕ → ℕ → ℕ → Prop) : Prop :=
  (∀ e i, e < 12 → 12 ≤ i → f e i ∈ D ∧ env (f e i) e i) ∧
  (∀ x ∈ D, IsRect2 (env x)) ∧
  (∀ x ∈ D, ∀ e i, env x e i → Pc x e i) ∧
  (∀ x ∈ D, ∀ y ∈ D, x ≠ y → c x = c y → ∀ e i, env x e i → env y e i → False) ∧
  (∀ x ∈ D, 1 ≤ c x → ∀ e i, env x e i → Pi (c x) e i) ∧
  (∀ n, IsRect2 (Pi n)) ∧
  (∀ n e i, 1 ≤ n → Pi n e i → ∃ y ∈ D, 1 ≤ c y ∧ c y ≤ n ∧ Pc y e i) ∧
  (∀ x ∈ D, c x ≤ j)

theorem KS.own {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ e i, e < 12 → 12 ≤ i → f e i ∈ D ∧ env (f e i) e i := h.1

theorem KS.envR {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, IsRect2 (env x) := h.2.1

theorem KS.envP {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, ∀ e i, env x e i → Pc x e i := h.2.2.1

theorem KS.s1 {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, ∀ y ∈ D, x ≠ y → c x = c y → ∀ e i, env x e i → env y e i → False := h.2.2.2.1

theorem KS.s2 {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, 1 ≤ c x → ∀ e i, env x e i → Pi (c x) e i := h.2.2.2.2.1

theorem KS.piR {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ n, IsRect2 (Pi n) := h.2.2.2.2.2.1

theorem KS.s3 {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ n e i, 1 ≤ n → Pi n e i → ∃ y ∈ D, 1 ≤ c y ∧ c y ≤ n ∧ Pc y e i := h.2.2.2.2.2.2.1

theorem KS.lab {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, c x ≤ j := h.2.2.2.2.2.2.2

theorem ks_done : KS {4095} 0 (fun _ _ => 4095) (fun _ e i => Pc 4095 e i) (fun _ => 0)
    (fun _ _ _ => False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e i he hi
    refine ⟨by simp, ?_, ?_⟩
    · rw [tb4095]; simpa using he
    · rw [tb4095]; simpa using hi
  · intro x _; exact pc_rect 4095
  · intro x hx e i h
    rw [Finset.mem_singleton.mp hx]; exact h
  · intro x hx y hy hxy
    exact absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy
  · intro x _ h; simp at h
  · intro n e i e' i' h; exact h.elim
  · intro n e i _ h; exact h.elim
  · intro x _; exact le_rfl

def shiftL (c : ℕ → ℕ) (x y : ℕ) : ℕ := if y = x then 1 else if c y = 0 then 0 else c y + 1

theorem shiftL_self (c : ℕ → ℕ) (x : ℕ) : shiftL c x x = 1 := by
  unfold shiftL; exact ite_p _ _ rfl

theorem shiftL_ne (c : ℕ → ℕ) (x y : ℕ) (h : y ≠ x) :
    (c y = 0 ∧ shiftL c x y = 0) ∨ (1 ≤ c y ∧ shiftL c x y = c y + 1) := by
  unfold shiftL
  rw [ite_n _ _ h]
  by_cases h0 : c y = 0
  · rw [ite_p _ _ h0]; exact Or.inl ⟨h0, rfl⟩
  · rw [ite_n _ _ h0]; exact Or.inr ⟨by omega, rfl⟩

theorem KS.promote {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) (x : ℕ) (hxD : x ∈ D) :
    KS D (j + 1) f (fun y e i => (y = x ∧ Pc x e i) ∨ (y ≠ x ∧ env y e i)) (shiftL c x)
      (fun n e i => (n = 1 ∧ Pc x e i) ∨ (2 ≤ n ∧ Pi (n - 1) e i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2⟩ := h.own e i he hi
    refine ⟨h1, ?_⟩
    by_cases hx : f e i = x
    · exact Or.inl ⟨hx, hx ▸ h.envP _ h1 e i h2⟩
    · exact Or.inr ⟨hx, h2⟩
  · intro y hy e i e' i' h1 h2
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩ <;> rcases h2 with ⟨hx', h2⟩ | ⟨hx', h2⟩
    · exact Or.inl ⟨hx, pc_rect x e i e' i' h1 h2⟩
    · exact absurd hx hx'
    · exact absurd hx' hx
    · exact Or.inr ⟨hx, h.envR y hy e i e' i' h1 h2⟩
  · intro y hy e i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩
    · rw [hx]; exact h1
    · exact h.envP y hy e i h1
  · intro y hy z hz hyz hc e i h1 h2
    by_cases hyx : y = x
    · have hzx : z ≠ x := fun hh => hyz (hyx.trans hh.symm)
      rw [hyx, shiftL_self] at hc
      rcases shiftL_ne c x z hzx with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
    · by_cases hzx : z = x
      · rw [hzx, shiftL_self] at hc
        rcases shiftL_ne c x y hyx with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
      · have hcc : c y = c z := by
          rcases shiftL_ne c x y hyx with ⟨_, h3⟩ | ⟨_, h3⟩ <;>
            rcases shiftL_ne c x z hzx with ⟨_, h4⟩ | ⟨_, h4⟩ <;> omega
        rcases h1 with ⟨hx, _⟩ | ⟨_, h1⟩
        · exact hyx hx
        · rcases h2 with ⟨hx, _⟩ | ⟨_, h2⟩
          · exact hzx hx
          · exact h.s1 y hy z hz hyz hcc e i h1 h2
  · intro y hy hc e i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩
    · rw [hx, shiftL_self]; exact Or.inl ⟨rfl, h1⟩
    · rcases shiftL_ne c x y hx with ⟨_, h3⟩ | ⟨h4, h3⟩
      · omega
      · rw [h3]
        refine Or.inr ⟨by omega, ?_⟩
        rw [Nat.add_sub_cancel]
        exact h.s2 y hy h4 e i h1
  · intro n e i e' i' h1 h2
    rcases h1 with ⟨hn, h1⟩ | ⟨hn, h1⟩ <;> rcases h2 with ⟨hn', h2⟩ | ⟨hn', h2⟩
    · exact Or.inl ⟨hn, pc_rect x e i e' i' h1 h2⟩
    · omega
    · omega
    · exact Or.inr ⟨hn, h.piR _ e i e' i' h1 h2⟩
  · intro n e i hn h1
    rcases h1 with ⟨hn1, h1⟩ | ⟨hn2, h1⟩
    · exact ⟨x, hxD, by rw [shiftL_self], by rw [shiftL_self]; omega, h1⟩
    · obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 (n - 1) e i (by omega) h1
      by_cases hyx : y = x
      · exact ⟨y, hy, by rw [hyx, shiftL_self], by rw [hyx, shiftL_self]; omega, h5⟩
      · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩
        · omega
        · exact ⟨y, hy, by omega, by omega, h5⟩
  · intro y hy
    have := h.lab y hy
    by_cases hyx : y = x
    · rw [hyx, shiftL_self]; omega
    · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;> omega

def Prom (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (w x : ℕ) : Prop :=
  (∀ e i, Pc x e i → env x e i) ∧ 1 ≤ c x ∧ (1 ≤ c w → c x ≤ c w)

theorem prom_self (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (w x : ℕ) :
    Prom (fun y e i => (y = x ∧ Pc x e i) ∨ (y ≠ x ∧ env y e i)) (shiftL c x) w x := by
  refine ⟨fun e i h => Or.inl ⟨rfl, h⟩, by rw [shiftL_self], fun h => by rw [shiftL_self]; exact h⟩

theorem prom_other (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (w x y : ℕ) (hyx : y ≠ x) (hwx : w ≠ x)
    (h : Prom env c w y) :
    Prom (fun y e i => (y = x ∧ Pc x e i) ∨ (y ≠ x ∧ env y e i)) (shiftL c x) w y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun e i hp => Or.inr ⟨hyx, h1 e i hp⟩, ?_, ?_⟩
  · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;> omega
  · intro hw
    rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;>
      rcases shiftL_ne c x w hwx with ⟨_, h7⟩ | ⟨_, h7⟩ <;> omega

theorem ks_prom {D' : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (hK : KS D' j f env c Pi) (u v w : ℕ) (_huw : u ≠ w) (hvw : v ≠ w)
    (huv : u ≠ v) (ka kb : Bool) (hua : u ∈ D' ↔ ka = true) (hvb : v ∈ D' ↔ kb = true) :
    ∃ (j2 : ℕ) (env2 : ℕ → ℕ → ℕ → Prop) (c2 : ℕ → ℕ) (Pi2 : ℕ → ℕ → ℕ → Prop),
      KS D' j2 f env2 c2 Pi2 ∧ j2 = j + (cond ka 1 0 + cond kb 1 0) ∧
      (u ∈ D' → Prom env2 c2 w u) ∧ (v ∈ D' → Prom env2 c2 w v) := by
  cases ka <;> cases kb
  · exact ⟨j, env, c, Pi, hK, rfl, fun h => Bool.noConfusion (hua.mp h),
      fun h => Bool.noConfusion (hvb.mp h)⟩
  · exact ⟨_, _, _, _, hK.promote v (hvb.mpr rfl), rfl, fun h => Bool.noConfusion (hua.mp h),
      fun _ => prom_self env c w v⟩
  · exact ⟨_, _, _, _, hK.promote u (hua.mpr rfl), rfl, fun _ => prom_self env c w u,
      fun h => Bool.noConfusion (hvb.mp h)⟩
  · exact ⟨_, _, _, _, (hK.promote u (hua.mpr rfl)).promote v (hvb.mpr rfl), rfl,
      fun _ => prom_other _ _ w v u huv (Ne.symm hvw) (prom_self env c w u),
      fun _ => prom_self _ _ w v⟩

theorem KS.step {D D' : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D' j f env c Pi) (u v w : ℕ) (hu : u ∈ D) (hv : v ∈ D)
    (huv : u ≠ v) (hwD : w ∉ D) (hw : w ∈ D') (hD' : ∀ x ∈ D', x ≠ w → x ∈ D)
    (cc : ℕ → ℕ → Bool)
    (hcu : ∀ e i, Pc w e i → cc e i = true → Pc u e i)
    (hcv : ∀ e i, Pc w e i → cc e i = false → Pc v e i)
    (hcr : ∀ (b : Bool) (e i e' i' : ℕ), cc e i = b → cc e' i' = b → cc e i' = b)
    (hku : u ∈ D' → Prom env c w u) (hkv : v ∈ D' → Prom env c w v) :
    ∃ (f2 : ℕ → ℕ → ℕ) (env2 : ℕ → ℕ → ℕ → Prop) (c2 : ℕ → ℕ), KS D j f2 env2 c2 Pi := by
  have hc2a : ∀ x, x ∈ D' → (if x ∈ D' then c x else c w) = c x := fun x hx => ite_p _ _ hx
  have hc2b : ∀ x, x ∉ D' → (if x ∈ D' then c x else c w) = c w := fun x hx => ite_n _ _ hx
  refine ⟨fun e i => if f e i = w then cond (cc e i) u v else f e i,
    fun x e i => (x ∈ D' ∧ env x e i) ∨
      (x ∉ D' ∧ env w e i ∧ ((x = u ∧ cc e i = true) ∨ (x = v ∧ cc e i = false))),
    fun x => if x ∈ D' then c x else c w, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2⟩ := h.own e i he hi
    show (if f e i = w then cond (cc e i) u v else f e i) ∈ D ∧
      (((if f e i = w then cond (cc e i) u v else f e i) ∈ D' ∧
        env (if f e i = w then cond (cc e i) u v else f e i) e i) ∨
      ((if f e i = w then cond (cc e i) u v else f e i) ∉ D' ∧ env w e i ∧
        (((if f e i = w then cond (cc e i) u v else f e i) = u ∧ cc e i = true) ∨
         ((if f e i = w then cond (cc e i) u v else f e i) = v ∧ cc e i = false))))
    by_cases hfw : f e i = w
    · rw [ite_p _ _ hfw]
      rw [hfw] at h2
      have hpw := h.envP w hw e i h2
      cases hcc : cc e i
      · refine ⟨hv, ?_⟩
        by_cases hvD : v ∈ D'
        · exact Or.inl ⟨hvD, (hkv hvD).1 e i (hcv e i hpw hcc)⟩
        · exact Or.inr ⟨hvD, h2, Or.inr ⟨rfl, rfl⟩⟩
      · refine ⟨hu, ?_⟩
        by_cases huD : u ∈ D'
        · exact Or.inl ⟨huD, (hku huD).1 e i (hcu e i hpw hcc)⟩
        · exact Or.inr ⟨huD, h2, Or.inl ⟨rfl, rfl⟩⟩
    · rw [ite_n _ _ hfw]
      exact ⟨hD' _ h1 hfw, Or.inl ⟨h1, h2⟩⟩
  · intro x _ e i e' i' h1 h2
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1, h1c⟩ <;> rcases h2 with ⟨hx', h2⟩ | ⟨hx', h2, h2c⟩
    · exact Or.inl ⟨hx, h.envR x hx e i e' i' h1 h2⟩
    · exact absurd hx hx'
    · exact absurd hx' hx
    · refine Or.inr ⟨hx, h.envR w hw e i e' i' h1 h2, ?_⟩
      rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩ <;> rcases h2c with ⟨hxu', hc2⟩ | ⟨hxv', hc2⟩
      · exact Or.inl ⟨hxu, hcr true e i e' i' hc1 hc2⟩
      · exact absurd (hxu.symm.trans hxv') huv
      · exact absurd (hxu'.symm.trans hxv) huv
      · exact Or.inr ⟨hxv, hcr false e i e' i' hc1 hc2⟩
  · intro x _ e i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨_, h1, h1c⟩
    · exact h.envP x hx e i h1
    · have hpw := h.envP w hw e i h1
      rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩
      · rw [hxu]; exact hcu e i hpw hc1
      · rw [hxv]; exact hcv e i hpw hc1
  · intro x hx y hy hxy hc e i h1 h2
    have hxw : x ≠ w := fun hh => hwD (hh ▸ hx)
    have hyw : y ≠ w := fun hh => hwD (hh ▸ hy)
    have hc' : (if x ∈ D' then c x else c w) = (if y ∈ D' then c y else c w) := hc
    rcases h1 with ⟨hx', h1⟩ | ⟨hx', h1, h1c⟩ <;> rcases h2 with ⟨hy', h2⟩ | ⟨hy', h2, h2c⟩
    · rw [hc2a x hx', hc2a y hy'] at hc'
      exact h.s1 x hx' y hy' hxy hc' e i h1 h2
    · rw [hc2a x hx', hc2b y hy'] at hc'
      exact h.s1 x hx' w hw hxw hc' e i h1 h2
    · rw [hc2b x hx', hc2a y hy'] at hc'
      exact h.s1 w hw y hy' (Ne.symm hyw) hc' e i h1 h2
    · rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩ <;> rcases h2c with ⟨hyu, hc2⟩ | ⟨hyv, hc2⟩
      · exact hxy (hxu.trans hyu.symm)
      · rw [hc1] at hc2; exact Bool.noConfusion hc2
      · rw [hc1] at hc2; exact Bool.noConfusion hc2
      · exact hxy (hxv.trans hyv.symm)
  · intro x _ hc e i h1
    have hc' : 1 ≤ (if x ∈ D' then c x else c w) := hc
    show Pi (if x ∈ D' then c x else c w) e i
    rcases h1 with ⟨hx', h1⟩ | ⟨hx', h1, _⟩
    · rw [hc2a x hx'] at hc' ⊢
      exact h.s2 x hx' hc' e i h1
    · rw [hc2b x hx'] at hc' ⊢
      exact h.s2 w hw hc' e i h1
  · exact h.piR
  · intro n e i hn h1
    obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 n e i hn h1
    show ∃ y ∈ D, 1 ≤ (if y ∈ D' then c y else c w) ∧ (if y ∈ D' then c y else c w) ≤ n ∧ Pc y e i
    by_cases hyw : y = w
    · rw [hyw] at h3 h4 h5
      cases hcc : cc e i
      · refine ⟨v, hv, ?_, ?_, hcv e i h5 hcc⟩
        · by_cases hvD : v ∈ D'
          · rw [hc2a v hvD]; exact (hkv hvD).2.1
          · rw [hc2b v hvD]; exact h3
        · by_cases hvD : v ∈ D'
          · rw [hc2a v hvD]; exact le_trans ((hkv hvD).2.2 h3) h4
          · rw [hc2b v hvD]; exact h4
      · refine ⟨u, hu, ?_, ?_, hcu e i h5 hcc⟩
        · by_cases huD : u ∈ D'
          · rw [hc2a u huD]; exact (hku huD).2.1
          · rw [hc2b u huD]; exact h3
        · by_cases huD : u ∈ D'
          · rw [hc2a u huD]; exact le_trans ((hku huD).2.2 h3) h4
          · rw [hc2b u huD]; exact h4
    · exact ⟨y, hD' y hy hyw, by rw [hc2a y hy]; exact h3, by rw [hc2a y hy]; exact h4, h5⟩
  · intro x _
    show (if x ∈ D' then c x else c w) ≤ j
    by_cases hx' : x ∈ D'
    · rw [hc2a x hx']; exact h.lab x hx'
    · rw [hc2b x hx']; exact h.lab w hw

theorem cond_sum (b : Bool) : (cond b 1 0 : ℕ) + cond b 0 1 = 1 := by cases b <;> rfl

theorem Reach.ks {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) :
    ∃ (j : ℕ) (f : ℕ → ℕ → ℕ) (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (Pi : ℕ → ℕ → ℕ → Prop),
      KS D j f env c Pi ∧ j + D.card ≤ k + 1 := by
  induction h using Reach.ind with
  | done k => exact ⟨0, _, _, _, _, ks_done, by simp⟩
  | step D k u v w ka kb hu hv hw hd hb hR ih =>
    obtain ⟨j, f, env, c, Pi, hK, hj⟩ := ih
    have hwD : w ∉ D := fun hm => by
      have := hd w hm
      rw [blk_refl] at this
      exact Bool.noConfusion this
    have hwu : w ≠ u := fun h => hwD (h ▸ hu)
    have hwv : w ≠ v := fun h => hwD (h ▸ hv)
    have huv : u ≠ v := by
      rintro rfl
      rcases hw with hw | hw
      · rw [Nat.and_self] at hw; exact hwu hw
      · rw [Nat.or_self] at hw; exact hwu hw
    have hwF : w ∉ D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwD (Finset.mem_of_mem_filter _ hm)
    rw [Finset.card_insert_of_notMem hwF] at hj
    have hsz := size_lb2 D u v ka kb
    generalize (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))).card = size at hj hsz
    have hua : u ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ↔
        ka = true := by
      rw [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (h | ⟨_, h, _⟩)
        · exact absurd h.symm hwu
        · exact h.resolve_right (fun hh => hh rfl)
      · intro h
        exact Or.inr ⟨hu, Or.inl h, Or.inr huv⟩
    have hvb : v ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ↔
        kb = true := by
      rw [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (h | ⟨_, _, h⟩)
        · exact absurd h.symm hwv
        · exact h.resolve_right (fun hh => hh rfl)
      · intro h
        exact Or.inr ⟨hv, Or.inr (Ne.symm huv), Or.inl h⟩
    obtain ⟨j2, env2, c2, Pi2, hK2, hj2, hpu, hpv⟩ :=
      ks_prom hK u v w (Ne.symm hwu) (Ne.symm hwv) huv ka kb hua hvb
    have hD' : ∀ x ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))),
        x ≠ w → x ∈ D := by
      intro x hx hxw
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxw
      · exact Finset.mem_of_mem_filter _ h
    have hfin : ∃ (f2 : ℕ → ℕ → ℕ) (env3 : ℕ → ℕ → ℕ → Prop) (c3 : ℕ → ℕ),
        KS D j2 f2 env3 c3 Pi2 := by
      rcases hw with rfl | rfl
      · exact hK2.step u v (u &&& v) hu hv huv hwD (Finset.mem_insert_self _ _) hD'
          (fun _ i => !(u.testBit i))
          (fun e i h1 h3 => and_cu u v e i h1.1 h1.2 h3)
          (fun e i h1 h3 => and_cv u v e i h1.1 h1.2 h3)
          (fun b e i e' i' _ h2 => h2) hpu hpv
      · exact hK2.step u v (u ||| v) hu hv huv hwD (Finset.mem_insert_self _ _) hD'
          (fun e _ => u.testBit e)
          (fun e i h1 h3 => or_cu u v e i h1.1 h1.2 h3)
          (fun e i h1 h3 => or_cv u v e i h1.1 h1.2 h3)
          (fun b e i e' i' h1 _ => h1) hpu hpv
    obtain ⟨f2, env3, c3, hK3⟩ := hfin
    refine ⟨j2, f2, env3, c3, Pi2, hK3, ?_⟩
    have e1 := cond_sum ka
    have e2 := cond_sum kb
    omega

def MS (l : List ℕ) (j : ℕ) (Env : ℕ → ℕ → Prop) (c : ℕ → ℕ) (PiM : ℕ → ℕ → Prop) : Prop :=
  (∀ q, q < 144 → ∃ x ∈ l, Env x q) ∧
  (∀ x ∈ l, IsRect (Env x)) ∧
  (∀ x ∈ l, ∀ q, Env x q → q < 144 ∧ (rectW x).testBit q = true) ∧
  (∀ x ∈ l, ∀ y ∈ l, x ≠ y → c x = c y → ∀ q, Env x q → Env y q → False) ∧
  (∀ x ∈ l, 1 ≤ c x → ∀ q, Env x q → PiM (c x) q) ∧
  (∀ n, IsRect (PiM n)) ∧
  (∀ n q, 1 ≤ n → PiM n q → ∃ y ∈ l, 1 ≤ c y ∧ c y ≤ n ∧ (rectW y).testBit q = true) ∧
  (∀ x ∈ l, c x ≤ j)

theorem MS.own {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ q, q < 144 → ∃ x ∈ l, Env x q := h.1

theorem MS.envR {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, IsRect (Env x) := h.2.1

theorem MS.envB {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, ∀ q, Env x q → q < 144 ∧ (rectW x).testBit q = true := h.2.2.1

theorem MS.s1 {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, ∀ y ∈ l, x ≠ y → c x = c y → ∀ q, Env x q → Env y q → False := h.2.2.2.1

theorem MS.s2 {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, 1 ≤ c x → ∀ q, Env x q → PiM (c x) q := h.2.2.2.2.1

theorem MS.piR {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ n, IsRect (PiM n) := h.2.2.2.2.2.1

theorem MS.s3 {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ n q, 1 ≤ n → PiM n q → ∃ y ∈ l, 1 ≤ c y ∧ c y ≤ n ∧ (rectW y).testBit q = true := h.2.2.2.2.2.2.1

theorem MS.lab {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, c x ≤ j := h.2.2.2.2.2.2.2

theorem rect_conv (S : ℕ → ℕ → Prop) (hS : IsRect2 S) :
    IsRect (fun q => q < 144 ∧ S (q / 12) (12 + q % 12)) := by
  intro e i e' i' he hi he' hi' h1 h2
  have h1' : S ((12 * e + i) / 12) (12 + (12 * e + i) % 12) := h1.2
  have h2' : S ((12 * e' + i') / 12) (12 + (12 * e' + i') % 12) := h2.2
  have e1 : (12 * e + i) / 12 = e := by omega
  have e2 : (12 * e + i) % 12 = i := by omega
  have e3 : (12 * e' + i') / 12 = e' := by omega
  have e4 : (12 * e' + i') % 12 = i' := by omega
  have e5 : (12 * e + i') / 12 = e := by omega
  have e6 : (12 * e + i') % 12 = i' := by omega
  rw [e1, e2] at h1'
  rw [e3, e4] at h2'
  show 12 * e + i' < 144 ∧ S ((12 * e + i') / 12) (12 + (12 * e + i') % 12)
  rw [e5, e6]
  exact ⟨by omega, hS _ _ _ _ h1' h2'⟩

theorem pc_bit (x q : ℕ) (hq : q < 144) (h : Pc x (q / 12) (12 + q % 12)) :
    (rectW x).testBit q = true := by
  have h3 := rectW_tb x (q / 12) (q % 12) (by omega) (Nat.mod_lt _ (by norm_num)) h.1 h.2
  rwa [Nat.div_add_mod] at h3

theorem KS.toMS {l : List ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS l.toFinset j f env c Pi) :
    MS l j (fun x q => q < 144 ∧ env x (q / 12) (12 + q % 12)) c
      (fun n q => q < 144 ∧ Pi n (q / 12) (12 + q % 12)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨h1, h2⟩ := h.own (q / 12) (12 + q % 12) (by omega) (by omega)
    exact ⟨_, List.mem_toFinset.mp h1, hq, h2⟩
  · intro x hx
    exact rect_conv _ (h.envR x (List.mem_toFinset.mpr hx))
  · intro x hx q hq
    exact ⟨hq.1, pc_bit x q hq.1 (h.envP x (List.mem_toFinset.mpr hx) _ _ hq.2)⟩
  · intro x hx y hy hxy hc q h1 h2
    exact h.s1 x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy) hxy hc _ _ h1.2 h2.2
  · intro x hx hc q h1
    exact ⟨h1.1, h.s2 x (List.mem_toFinset.mpr hx) hc _ _ h1.2⟩
  · intro n
    exact rect_conv _ (h.piR n)
  · intro n q hn h1
    obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 n _ _ hn h1.2
    exact ⟨y, List.mem_toFinset.mp hy, h3, h4, pc_bit y q h1.1 h5⟩
  · intro x hx
    exact h.lab x (List.mem_toFinset.mpr hx)

theorem MS.priv_env {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop}
    (hM : MS l j Env c PiM) : ∀ y ∈ l, ∀ q,
    (priv (tw (l.map rectW) 0 0) (rectW y)).testBit q = true → Env y q := by
  intro y hy q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land (rectW y) (Nat.xor (tw (l.map rectW) 0 0) full)).testBit x = true → Env y x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (l.map rectW) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z, hz, hzq⟩ := hM.own x hx
    by_cases hzz : z = y
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) l hpw z hz y hy hzz
        ⟨(hM.envB z hz x hzq).2, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hM.envR y hy (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

def ValidLab (l : List ℕ) (K : ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ x ∈ l, c x ≤ K) ∧
  (∀ x ∈ l, ∀ y ∈ l, x ≠ y → c x = c y →
    Nat.land (priv (tw (l.map rectW) 0 0) (rectW x)) (priv (tw (l.map rectW) 0 0) (rectW y)) = 0) ∧
  (∀ i U : ℕ, 1 ≤ i →
    (∀ q, U.testBit q = true →
      ∃ x ∈ l, c x = i ∧ (priv (tw (l.map rectW) 0 0) (rectW x)).testBit q = true) →
    ∀ q, (hull U).testBit q = true → ∃ y ∈ l, 1 ≤ c y ∧ c y ≤ i ∧ (rectW y).testBit q = true) ∧
  (∀ x ∈ l, ∀ q, (priv (tw (l.map rectW) 0 0) (rectW x)).testBit q = true →
    (rectW x).testBit q = true)

theorem MS.validLab {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop}
    (hM : MS l j Env c PiM) (K : ℕ) (hK : j ≤ K) : ValidLab l K c := by
  refine ⟨fun x hx => le_trans (hM.lab x hx) hK, ?_, ?_, ?_⟩
  · intro x hx y hy hxy hc
    exact land_disj _ _ (fun q h1 h2 =>
      hM.s1 x hx y hy hxy hc q (hM.priv_env x hx q h1) (hM.priv_env y hy q h2))
  · intro i U hi hU q hq
    obtain ⟨_, a, e', ha, he', h1, h2⟩ := hull_spec _ q hq
    obtain ⟨x1, hx1, hc1, hb1⟩ := hU _ h1
    obtain ⟨x2, hx2, hc2, hb2⟩ := hU _ h2
    have hp1 := hM.s2 x1 hx1 (by omega) _ (hM.priv_env x1 hx1 _ hb1)
    have hp2 := hM.s2 x2 hx2 (by omega) _ (hM.priv_env x2 hx2 _ hb2)
    rw [hc1] at hp1
    rw [hc2] at hp2
    have h3 := hM.piR i (q / 12) a e' (q % 12) (by omega) ha he' (Nat.mod_lt _ (by norm_num))
      hp1 hp2
    rw [Nat.div_add_mod] at h3
    exact hM.s3 i q hi h3
  · intro x hx q hq
    exact (hM.envB x hx q (hM.priv_env x hx q hq)).2

theorem reach_validLab {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hR : Reach m l.toFinset k) :
    ∃ c : ℕ → ℕ, ValidLab l (Nat.sub (Nat.succ k) l.length) c := by
  obtain ⟨j, f, env, c, Pi, hK, hj⟩ := hR.ks
  rw [List.toFinset_card_of_nodup hnd] at hj
  exact ⟨c, hK.toMS.validLab _ (by
    show j ≤ (k + 1) - l.length
    omega)⟩

def fld (x i : ℕ) : ℕ := Nat.land (Nat.shiftRight x (Nat.mul 144 i)) full

def put (x i v : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft v (Nat.mul 144 i))

def subM (h c : ℕ) : Bool := Nat.beq (Nat.land h c) h

def chkA (bc hs cs K : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, pre =>
    subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))) &&
    chkA bc hs cs K n (Nat.lor pre (fld cs (Nat.sub K n)))

def tryL (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs : ℕ) : ℕ → Bool
  | 0 => false
  | n + 1 =>
    (Nat.beq (Nat.land (fld us (Nat.sub K n)) h) 0 &&
      (chkA bc (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
          (put cs (Nat.sub K n) a) K K 0 &&
        cont (put us (Nat.sub K n) h)
          (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
          (put cs (Nat.sub K n) a))) ||
    tryL K bc a h cont us hs cs n

def orA : List ℕ → ℕ
  | [] => 0
  | it :: r => Nat.lor (fld it 0) (orA r)

def go (K base : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [] => fun _ _ _ => true
  | it :: rest => fun us hs cs =>
    tryL K (Nat.lor base (orA rest)) (fld it 0) (fld it 1) (go K base rest) us hs cs (Nat.succ K)

def vs (t t2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: l => cond (Nat.beq (Nat.land (priv t a) t2) 0) (vs t t2 l)
      (put (Nat.land a full) 1 (priv t a) :: vs t t2 l)

def fcov (t t2 : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => cond (Nat.beq (Nat.land (priv t a) t2) 0) (Nat.lor a (fcov t t2 l)) (fcov t t2 l)

def degI (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: l => cond (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0) (degI x l) (Nat.succ (degI x l))

def insD (all : List ℕ) (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: l => cond (Nat.blt (degI y all) (degI x all)) (x :: y :: l) (y :: insD all x l)

def sortD (all : List ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: l => insD all x (sortD all l)

theorem insD_perm (all : List ℕ) (x : ℕ) : ∀ l : List ℕ, (insD all x l).Perm (x :: l) := by
  intro l
  induction l with
  | nil => exact List.Perm.refl _
  | cons y l ih =>
    unfold insD
    cases Nat.blt (degI y all) (degI x all)
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y l)
    · exact List.Perm.refl _

theorem sortD_perm (all : List ℕ) : ∀ l : List ℕ, (sortD all l).Perm l := by
  intro l
  induction l with
  | nil => exact List.Perm.refl _
  | cons x l ih => exact (insD_perm all x _).trans (List.Perm.cons x ih)

def classP3 (K t t2 : ℕ) (as : List ℕ) : Bool :=
  go K (fcov t t2 as)
    (cond (Nat.blt 1 K) (sortD (vs t t2 as) (vs t t2 as)) (vs t t2 as)) 0 0 0

def classP2 (K : ℕ) (as : List ℕ) (t : ℕ) : Bool := classP3 K t (tw (as.map (priv t)) 0 0) as

def classP (l : List ℕ) (k : ℕ) : Bool :=
  classP2 (Nat.sub (Nat.succ k) l.length) (l.map rectW) (tw (l.map rectW) 0 0)
def chkA' (bc hs cs K n : ℕ) : ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → Bool) (fun _ => true)
    (fun n ih pre => band (subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))))
      (ih (Nat.lor pre (fld cs (Nat.sub K n))))) n

theorem chkA'_eq (bc hs cs K n : ℕ) : ∀ pre : ℕ, chkA' bc hs cs K n pre = chkA bc hs cs K n pre := by
  induction n with
  | zero => intro pre; rfl
  | succ n ih =>
    intro pre
    show band (subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))))
      (chkA' bc hs cs K n (Nat.lor pre (fld cs (Nat.sub K n)))) =
      (subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))) &&
        chkA bc hs cs K n (Nat.lor pre (fld cs (Nat.sub K n))))
    rw [ih, band_eq]

def tryL' (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs n : ℕ) : Bool :=
  @Nat.rec (fun _ => Bool) false
    (fun n ih => bor
      (band (Nat.beq (Nat.land (fld us (Nat.sub K n)) h) 0)
        (band (chkA' bc (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a) K K 0)
          (cont (put us (Nat.sub K n) h)
            (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a))))
      ih) n

theorem tryL'_eq (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs n : ℕ) :
    tryL' K bc a h cont us hs cs n = tryL K bc a h cont us hs cs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show bor
      (band (Nat.beq (Nat.land (fld us (Nat.sub K n)) h) 0)
        (band (chkA' bc (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a) K K 0)
          (cont (put us (Nat.sub K n) h)
            (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a))))
      (tryL' K bc a h cont us hs cs n) = tryL K bc a h cont us hs cs (n + 1)
    rw [ih, bor_eq, band_eq, band_eq, chkA'_eq]
    rfl

def orA' (l : List ℕ) : ℕ := @List.rec ℕ (fun _ => ℕ) 0 (fun it _ ih => Nat.lor (fld it 0) ih) l

theorem orA'_eq (l : List ℕ) : orA' l = orA l := by
  induction l with
  | nil => rfl
  | cons it r ih => show Nat.lor (fld it 0) (orA' r) = Nat.lor (fld it 0) (orA r); rw [ih]

def go' (K base : ℕ) (l : List ℕ) : ℕ → ℕ → ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
    (fun it rest ih us hs cs =>
      tryL' K (Nat.lor base (orA' rest)) (fld it 0) (fld it 1) ih us hs cs (Nat.succ K)) l

theorem go'_eq (K base : ℕ) (l : List ℕ) : go' K base l = go K base l := by
  induction l with
  | nil => rfl
  | cons it rest ih =>
    funext us hs cs
    show tryL' K (Nat.lor base (orA' rest)) (fld it 0) (fld it 1) (go' K base rest) us hs cs
      (Nat.succ K) = tryL K (Nat.lor base (orA rest)) (fld it 0) (fld it 1) (go K base rest) us hs cs
      (Nat.succ K)
    rw [ih, orA'_eq, tryL'_eq]

def vs' (t t2 : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) []
    (fun a _ ih => @Bool.rec (fun _ => List ℕ) (put (Nat.land a full) 1 (priv t a) :: ih) ih
      (Nat.beq (Nat.land (priv t a) t2) 0)) l

theorem vs'_eq (t t2 : ℕ) (l : List ℕ) : vs' t t2 l = vs t t2 l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show @Bool.rec (fun _ => List ℕ) (put (Nat.land a full) 1 (priv t a) :: vs' t t2 l) (vs' t t2 l)
      (Nat.beq (Nat.land (priv t a) t2) 0) =
      cond (Nat.beq (Nat.land (priv t a) t2) 0) (vs t t2 l)
        (put (Nat.land a full) 1 (priv t a) :: vs t t2 l)
    rw [ih]
    cases Nat.beq (Nat.land (priv t a) t2) 0 <;> rfl

def fcov' (t t2 : ℕ) (l : List ℕ) : ℕ :=
  @List.rec ℕ (fun _ => ℕ) 0
    (fun a _ ih => @Bool.rec (fun _ => ℕ) ih (Nat.lor a ih) (Nat.beq (Nat.land (priv t a) t2) 0)) l

theorem fcov'_eq (t t2 : ℕ) (l : List ℕ) : fcov' t t2 l = fcov t t2 l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show @Bool.rec (fun _ => ℕ) (fcov' t t2 l) (Nat.lor a (fcov' t t2 l))
      (Nat.beq (Nat.land (priv t a) t2) 0) =
      cond (Nat.beq (Nat.land (priv t a) t2) 0) (Nat.lor a (fcov t t2 l)) (fcov t t2 l)
    rw [ih]
    cases Nat.beq (Nat.land (priv t a) t2) 0 <;> rfl

def degI' (x : ℕ) (l : List ℕ) : ℕ :=
  @List.rec ℕ (fun _ => ℕ) 0
    (fun y _ ih => @Bool.rec (fun _ => ℕ) (Nat.succ ih) ih
      (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0)) l

theorem degI'_eq (x : ℕ) (l : List ℕ) : degI' x l = degI x l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    show @Bool.rec (fun _ => ℕ) (Nat.succ (degI' x l)) (degI' x l)
      (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0) =
      cond (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0) (degI x l) (Nat.succ (degI x l))
    rw [ih]
    cases Nat.beq (Nat.land (fld y 1) (fld x 1)) 0 <;> rfl

def insD' (all : List ℕ) (x : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [x]
    (fun y t ih => @Bool.rec (fun _ => List ℕ) (y :: ih) (x :: y :: t)
      (Nat.blt (degI' y all) (degI' x all))) l

theorem insD'_eq (all : List ℕ) (x : ℕ) (l : List ℕ) : insD' all x l = insD all x l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    show @Bool.rec (fun _ => List ℕ) (y :: insD' all x l) (x :: y :: l)
      (Nat.blt (degI' y all) (degI' x all)) =
      cond (Nat.blt (degI y all) (degI x all)) (x :: y :: l) (y :: insD all x l)
    rw [ih, degI'_eq, degI'_eq]
    cases Nat.blt (degI y all) (degI x all) <;> rfl

def sortD' (all : List ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun x _ ih => insD' all x ih) l

theorem sortD'_eq (all : List ℕ) (l : List ℕ) : sortD' all l = sortD all l := by
  induction l with
  | nil => rfl
  | cons x l ih => show insD' all x (sortD' all l) = insD all x (sortD all l); rw [ih, insD'_eq]

def mapP' (t : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun a _ ih => priv t a :: ih) l

theorem mapP'_eq (t : ℕ) (l : List ℕ) : mapP' t l = l.map (priv t) := by
  induction l with
  | nil => rfl
  | cons a l ih => show priv t a :: mapP' t l = priv t a :: l.map (priv t); rw [ih]

def classQ (K : ℕ) (as : List ℕ) : Bool :=
  (fun t => (fun t2 => (fun items =>
      go' K (fcov' t t2 as)
        (@Bool.rec (fun _ => List ℕ) items (sortD' items items) (Nat.blt 1 K)) 0 0 0)
    (vs' t t2 as)) (tw' (mapP' t as) 0 0)) (tw' as 0 0)

def classP' (l : List ℕ) (k : ℕ) : Bool := classQ (Nat.sub (Nat.succ k) (l.length)) (mapW' l)

theorem classP'_eq (l : List ℕ) (k : ℕ) : classP' l k = classP l k := by
  show go' _ (fcov' _ _ (mapW' l))
    (@Bool.rec (fun _ => List ℕ) (vs' _ _ (mapW' l)) (sortD' (vs' _ _ (mapW' l)) (vs' _ _ (mapW' l)))
      (Nat.blt 1 (Nat.sub (Nat.succ k) (l.length)))) 0 0 0 = classP l k
  rw [mapW'_eq, tw'_eq, mapP'_eq, tw'_eq, go'_eq, fcov'_eq, vs'_eq, sortD'_eq]
  unfold classP classP2 classP3
  cases Nat.blt 1 (Nat.sub (Nat.succ k) l.length) <;> rfl

def privH (l : List ℕ) (x : ℕ) : ℕ := priv (tw (l.map rectW) 0 0) (rectW x)

def t2Of (l : List ℕ) : ℕ := tw ((l.map rectW).map (priv (tw (l.map rectW) 0 0))) 0 0

def isConf (l : List ℕ) (x : ℕ) : Prop := Nat.land (privH l x) (t2Of l) ≠ 0

def ClassLab (l : List ℕ) (K : ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ x ∈ l, isConf l x → c x ≤ K) ∧
  (l.Pairwise (fun x y => isConf l x → isConf l y → c x = c y →
        Nat.land (privH l x) (privH l y) = 0)) ∧
  (∀ i U : ℕ, 1 ≤ i → i ≤ K →
        (∀ r, U.testBit r = true →
          ∃ x ∈ l, isConf l x ∧ c x = i ∧ (privH l x).testBit r = true) →
        ∀ q, (hull U).testBit q = true →
        ∃ y ∈ l, (rectW y).testBit q = true ∧ (isConf l y → 1 ≤ c y ∧ c y ≤ i))

theorem ClassLab.le {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (h : ClassLab l K c) :
    ∀ x ∈ l, isConf l x → c x ≤ K := h.1

theorem ClassLab.ne {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (h : ClassLab l K c) :
    l.Pairwise (fun x y => isConf l x → isConf l y → c x = c y →
        Nat.land (privH l x) (privH l y) = 0) := h.2.1

theorem ClassLab.cov {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (h : ClassLab l K c) :
    ∀ i U : ℕ, 1 ≤ i → i ≤ K →
        (∀ r, U.testBit r = true →
          ∃ x ∈ l, isConf l x ∧ c x = i ∧ (privH l x).testBit r = true) →
        ∀ q, (hull U).testBit q = true →
        ∃ y ∈ l, (rectW y).testBit q = true ∧ (isConf l y → 1 ≤ c y ∧ c y ≤ i) := h.2.2

theorem ValidLab.classLab {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (hnd : l.Nodup)
    (h : ValidLab l K c) : ClassLab l K c := by
  obtain ⟨h1, h2, h3, _⟩ := h
  refine ⟨fun x hx _ => h1 x hx, ?_, ?_⟩
  · have hnd' : l.Pairwise (fun x y => x ≠ y) := hnd
    exact List.Pairwise.imp_of_mem (fun hx hy hxy _ _ hc => h2 _ hx _ hy hxy hc) hnd'
  · intro i U hi1 _ hU q hq
    obtain ⟨y, hy, hc1, hc2, hb⟩ :=
      h3 i U hi1 (fun r hr => (hU r hr).imp (fun x hx => ⟨hx.1, hx.2.2⟩)) q hq
    exact ⟨y, hy, hb, fun _ => ⟨hc1, hc2⟩⟩

theorem fld_tb (x i q : ℕ) :
    (fld x i).testBit q = (x.testBit (144 * i + q) && decide (q < 144)) := by
  unfold fld
  rw [tb_land, full_tb]
  show ((x >>> (144 * i)).testBit q && decide (q < 144)) = _
  rw [Nat.testBit_shiftRight]

theorem put_tb (x i v r : ℕ) :
    (put x i v).testBit r = (x.testBit r || (decide (144 * i ≤ r) && v.testBit (r - 144 * i))) := by
  unfold put
  rw [tb_lor]
  show (x.testBit r || (v <<< (144 * i)).testBit r) = _
  rw [Nat.testBit_shiftLeft]

theorem fld_lt (x i q : ℕ) (h : (fld x i).testBit q = true) : q < 144 := by
  rw [fld_tb, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem fld_zero (j q : ℕ) : (fld 0 j).testBit q = false := by
  rw [fld_tb, Nat.zero_testBit]
  rfl

theorem fld_put_same (x i v q : ℕ) (hv : ∀ r, v.testBit r = true → r < 144) :
    (fld (put x i v) i).testBit q = ((fld x i).testBit q || v.testBit q) := by
  rw [fld_tb, put_tb, fld_tb]
  have e : 144 * i + q - 144 * i = q := by omega
  have e2 : decide (144 * i ≤ 144 * i + q) = true := decide_eq_true (by omega)
  rw [e, e2]
  cases h : v.testBit q
  · simp
  · have e3 : decide (q < 144) = true := decide_eq_true (hv q h)
    rw [e3]
    simp

theorem fld_put_ne (x i j v q : ℕ) (hv : ∀ r, v.testBit r = true → r < 144) (hij : j ≠ i) :
    (fld (put x i v) j).testBit q = (fld x j).testBit q := by
  rw [fld_tb, put_tb, fld_tb]
  by_cases hq : q < 144
  · have e : (decide (144 * i ≤ 144 * j + q) && v.testBit (144 * j + q - 144 * i)) = false := by
      by_cases hle : 144 * i ≤ 144 * j + q
      · have hb : v.testBit (144 * j + q - 144 * i) = false := by
          cases hc : v.testBit (144 * j + q - 144 * i)
          · rfl
          · have := hv _ hc
            omega
        rw [hb]
        exact Bool.and_false _
      · rw [decide_eq_false hle]
        rfl
    rw [e, Bool.or_false]
  · rw [decide_eq_false hq, Bool.and_false, Bool.and_false]

theorem land_zero_tb (a b q : ℕ) (h : Nat.land a b = 0) (ha : a.testBit q = true)
    (hb : b.testBit q = true) : False := by
  have e := tb_land a b q
  rw [h, ha, hb, Nat.zero_testBit] at e
  exact Bool.noConfusion e

theorem chkA_true (bc hs cs K : ℕ)
    (G : ∀ i, 1 ≤ i → i ≤ K → ∀ q, (fld hs i).testBit q = true →
      bc.testBit q = true ∨ ∃ j, 1 ≤ j ∧ j ≤ i ∧ (fld cs j).testBit q = true) :
    ∀ n pre : ℕ, n ≤ K →
      (∀ j, 1 ≤ j → j + n ≤ K → ∀ q, (fld cs j).testBit q = true → pre.testBit q = true) →
      chkA bc hs cs K n pre = true := by
  intro n
  induction n with
  | zero => intro pre _ _; rfl
  | succ n ih =>
    intro pre hn hpre
    show (subM (fld hs (K - n)) (Nat.lor bc (Nat.lor pre (fld cs (K - n)))) &&
      chkA bc hs cs K n (Nat.lor pre (fld cs (K - n)))) = true
    rw [Bool.and_eq_true]
    constructor
    · have e : Nat.land (fld hs (K - n)) (Nat.lor bc (Nat.lor pre (fld cs (K - n)))) =
          fld hs (K - n) := by
        apply land_sub
        intro q hq
        rw [tb_lor, tb_lor]
        rcases G (K - n) (by omega) (by omega) q hq with h | ⟨j, hj1, hj2, hj⟩
        · rw [h]; rfl
        · by_cases hj' : j = K - n
          · subst hj'; rw [hj]; simp
          · rw [hpre j hj1 (by omega) q hj]; simp
      unfold subM
      rw [e]
      exact Nat.beq_refl _
    · apply ih _ (by omega)
      intro j hj1 hj2 q hq
      rw [tb_lor]
      by_cases hj' : j = K - n
      · subst hj'; rw [hq]; simp
      · rw [hpre j hj1 (by omega) q hq]; simp

theorem tryL_true (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs j : ℕ)
    (h1 : Nat.land (fld us j) h = 0)
    (h2 : chkA bc (put hs j (hull (Nat.lor (fld us j) h))) (put cs j a) K K 0 = true)
    (h3 : cont (put us j h) (put hs j (hull (Nat.lor (fld us j) h))) (put cs j a) = true) :
    ∀ n : ℕ, j ≤ K → K - j < n → tryL K bc a h cont us hs cs n = true := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ n ih =>
    intro hj hn
    show ((Nat.beq (Nat.land (fld us (K - n)) h) 0 &&
      (chkA bc (put hs (K - n) (hull (Nat.lor (fld us (K - n)) h)))
          (put cs (K - n) a) K K 0 &&
        cont (put us (K - n) h)
          (put hs (K - n) (hull (Nat.lor (fld us (K - n)) h)))
          (put cs (K - n) a))) ||
      tryL K bc a h cont us hs cs n) = true
    by_cases e : K - j = n
    · have e2 : K - n = j := by omega
      rw [e2, h1, h2, h3]
      rfl
    · rw [ih hj (by omega)]
      exact Bool.or_true _

theorem orA_tb (q : ℕ) : ∀ (rest : List (ℕ × ℕ)), ∀ p ∈ rest, (fld p.1 0).testBit q = true →
    (orA (rest.map Prod.fst)).testBit q = true := by
  intro rest
  induction rest with
  | nil => intro p hp; simp at hp
  | cons r rest ih =>
    intro p hp hb
    show (Nat.lor (fld r.1 0) (orA (rest.map Prod.fst))).testBit q = true
    rw [tb_lor]
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [hb]; rfl
    · rw [ih p hp hb]; exact Bool.or_true _

theorem go_inv (K base : ℕ) (M : ℕ × ℕ → Prop)
    (h2 : ∀ i, 1 ≤ i → i ≤ K → ∀ q,
      (∃ U : ℕ, (∀ r, U.testBit r = true → ∃ p, M p ∧ p.2 = i ∧ (fld p.1 1).testBit r = true) ∧
        (hull U).testBit q = true) →
      base.testBit q = true ∨ ∃ p, M p ∧ 1 ≤ p.2 ∧ p.2 ≤ i ∧ (fld p.1 0).testBit q = true) :
    ∀ (rest : List (ℕ × ℕ)) (us hs cs : ℕ),
      (∀ p ∈ rest, M p) → (∀ p ∈ rest, p.2 ≤ K) →
      rest.Pairwise (fun p r => p.2 = r.2 → Nat.land (fld p.1 1) (fld r.1 1) = 0) →
      (∀ r ∈ rest, ∀ q, (fld us r.2).testBit q = true → (fld r.1 1).testBit q = true → False) →
      (∀ j q, (fld us j).testBit q = true → ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit q = true) →
      (∀ j q, (fld hs j).testBit q = true →
        ∃ U : ℕ, (∀ r, U.testBit r = true → ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit r = true) ∧
          (hull U).testBit q = true) →
      (∀ p, M p → p ∈ rest ∨ ∀ q, (fld p.1 0).testBit q = true → (fld cs p.2).testBit q = true) →
      go K base (rest.map Prod.fst) us hs cs = true := by
  intro rest
  induction rest with
  | nil => intro us hs cs _ _ _ _ _ _ _; rfl
  | cons it rest ih =>
    intro us hs cs hM hK hP Ius Ius2 Ihs Ics
    show tryL K (Nat.lor base (orA (rest.map Prod.fst))) (fld it.1 0) (fld it.1 1)
      (go K base (rest.map Prod.fst)) us hs cs (Nat.succ K) = true
    have hit : it ∈ it :: rest := List.mem_cons_self
    have bh : ∀ r, (fld it.1 1).testBit r = true → r < 144 := fun r => fld_lt _ _ r
    have ba : ∀ r, (fld it.1 0).testBit r = true → r < 144 := fun r => fld_lt _ _ r
    have bH : ∀ r, (hull (Nat.lor (fld us it.2) (fld it.1 1))).testBit r = true → r < 144 :=
      fun r hr => (hull_spec _ r hr).1
    have Fus : ∀ j q, (fld (put us it.2 (fld it.1 1)) j).testBit q = true →
        ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit q = true := by
      intro j q hq
      by_cases hj : j = it.2
      · subst hj
        rw [fld_put_same _ _ _ _ bh, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact Ius2 _ q hq
        · exact ⟨it, hM it hit, rfl, hq⟩
      · rw [fld_put_ne _ _ _ _ _ bh hj] at hq
        exact Ius2 j q hq
    have Fhs : ∀ j q,
        (fld (put hs it.2 (hull (Nat.lor (fld us it.2) (fld it.1 1)))) j).testBit q = true →
        ∃ U : ℕ, (∀ r, U.testBit r = true → ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit r = true) ∧
          (hull U).testBit q = true := by
      intro j q hq
      by_cases hj : j = it.2
      · subst hj
        rw [fld_put_same _ _ _ _ bH, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact Ihs _ q hq
        · refine ⟨Nat.lor (fld us it.2) (fld it.1 1), ?_, hq⟩
          intro r hr
          rw [tb_lor, Bool.or_eq_true] at hr
          rcases hr with hr | hr
          · exact Ius2 _ r hr
          · exact ⟨it, hM it hit, rfl, hr⟩
      · rw [fld_put_ne _ _ _ _ _ bH hj] at hq
        exact Ihs j q hq
    have Fcs : ∀ p, M p → p ∈ rest ∨
        ∀ q, (fld p.1 0).testBit q = true →
          (fld (put cs it.2 (fld it.1 0)) p.2).testBit q = true := by
      intro p hp
      have key : (∀ q, (fld p.1 0).testBit q = true → (fld cs p.2).testBit q = true) →
          ∀ q, (fld p.1 0).testBit q = true →
            (fld (put cs it.2 (fld it.1 0)) p.2).testBit q = true := by
        intro hold q hq
        by_cases hj : p.2 = it.2
        · rw [hj, fld_put_same _ _ _ _ ba, ← hj, hold q hq]
          rfl
        · rw [fld_put_ne _ _ _ _ _ ba hj]
          exact hold q hq
      rcases Ics p hp with hin | hold
      · rcases List.mem_cons.mp hin with rfl | hin
        · right
          intro q hq
          rw [fld_put_same _ _ _ _ ba, hq]
          exact Bool.or_true _
        · exact Or.inl hin
      · exact Or.inr (key hold)
    have hP' := List.pairwise_cons.mp hP
    apply tryL_true K _ _ _ _ us hs cs it.2 ?_ ?_ ?_ (Nat.succ K) (hK it hit)
      (Nat.lt_succ_of_le (Nat.sub_le _ _))
    · exact land_disj _ _ (Ius it hit)
    · apply chkA_true _ _ _ _ ?_ K 0 (Nat.le_refl _)
      · intro j hj1 hj2; omega
      · intro i hi1 hi2 q hq
        rcases h2 i hi1 hi2 q (Fhs i q hq) with hb | ⟨p, hp, hp1, hp2, hpq⟩
        · left
          rw [tb_lor, hb]
          rfl
        · rcases Fcs p hp with hin | hc
          · left
            rw [tb_lor, orA_tb q rest p hin hpq]
            exact Bool.or_true _
          · exact Or.inr ⟨p.2, hp1, hp2, hc q hpq⟩
    · apply ih _ _ _ (fun p hp => hM p (List.mem_cons_of_mem _ hp))
        (fun p hp => hK p (List.mem_cons_of_mem _ hp)) hP'.2 ?_ Fus Fhs Fcs
      intro r hr q hq hrq
      by_cases hj : r.2 = it.2
      · rw [hj, fld_put_same _ _ _ _ bh, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · rw [← hj] at hq
          exact Ius r (List.mem_cons_of_mem _ hr) q hq hrq
        · exact land_zero_tb _ _ q (hP'.1 r hr hj.symm) hq hrq
      · rw [fld_put_ne _ _ _ _ _ bh hj] at hq
        exact Ius r (List.mem_cons_of_mem _ hr) q hq hrq

theorem perm_map_lift {α β : Type} (f : α → β) {l1 l2 : List β} (h : l1.Perm l2) :
    ∀ ps : List α, ps.map f = l1 → ∃ ps' : List α, ps'.Perm ps ∧ ps'.map f = l2 := by
  induction h with
  | nil => intro ps hps; exact ⟨ps, List.Perm.refl _, hps⟩
  | cons x _ ih =>
    intro ps hps
    rcases ps with _ | ⟨p, ps⟩
    · simp at hps
    · rw [List.map_cons, List.cons.injEq] at hps
      obtain ⟨qs, hq1, hq2⟩ := ih ps hps.2
      refine ⟨p :: qs, List.Perm.cons p hq1, ?_⟩
      rw [List.map_cons, hq2, hps.1]
  | swap x y l =>
    intro ps hps
    rcases ps with _ | ⟨p, _ | ⟨q, r⟩⟩
    · simp at hps
    · rw [List.map_cons, List.cons.injEq] at hps
      simp at hps
    · rw [List.map_cons, List.map_cons, List.cons.injEq, List.cons.injEq] at hps
      refine ⟨q :: p :: r, List.Perm.swap _ _ _, ?_⟩
      rw [List.map_cons, List.map_cons, hps.1, hps.2.1, hps.2.2]
  | trans _ _ ih1 ih2 =>
    intro ps hps
    obtain ⟨qs, a, b⟩ := ih1 ps hps
    obtain ⟨rs, c, d⟩ := ih2 qs b
    exact ⟨rs, c.trans a, d⟩

theorem go_complete (K base : ℕ) (all : List (ℕ × ℕ)) (its : List ℕ)
    (hperm : its.Perm (all.map Prod.fst))
    (hK : ∀ p ∈ all, p.2 ≤ K)
    (h1 : all.Pairwise (fun p r => p.2 = r.2 → Nat.land (fld p.1 1) (fld r.1 1) = 0))
    (h2 : ∀ i, 1 ≤ i → i ≤ K → ∀ q,
      (∃ U : ℕ, (∀ r, U.testBit r = true →
          ∃ p, p ∈ all ∧ p.2 = i ∧ (fld p.1 1).testBit r = true) ∧
        (hull U).testBit q = true) →
      base.testBit q = true ∨
        ∃ p, p ∈ all ∧ 1 ≤ p.2 ∧ p.2 ≤ i ∧ (fld p.1 0).testBit q = true) :
    go K base its 0 0 0 = true := by
  obtain ⟨ps, hps, hmap⟩ := perm_map_lift Prod.fst hperm.symm all rfl
  rw [← hmap]
  have hsym : ∀ {p r : ℕ × ℕ}, (p.2 = r.2 → Nat.land (fld p.1 1) (fld r.1 1) = 0) →
      (r.2 = p.2 → Nat.land (fld r.1 1) (fld p.1 1) = 0) := by
    intro p r h e
    have h' := h e.symm
    apply land_disj
    intro q ha hb
    exact land_zero_tb _ _ q h' hb ha
  apply go_inv K base (fun p => p ∈ all) h2 ps 0 0 0
  · exact fun p hp => hps.mem_iff.mp hp
  · exact fun p hp => hK p (hps.mem_iff.mp hp)
  · exact (hps.pairwise_iff hsym).mpr h1
  · intro r _ q hq
    rw [fld_zero] at hq
    exact Bool.noConfusion hq
  · intro j q hq
    rw [fld_zero] at hq
    exact Bool.noConfusion hq
  · intro j q hq
    rw [fld_zero] at hq
    exact Bool.noConfusion hq
  · exact fun p hp => Or.inl (hps.mem_iff.mpr hp)

theorem vs_eq (t t2 : ℕ) : ∀ l : List ℕ, vs t t2 (l.map rectW) =
    (l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
      (fun x => put (Nat.land (rectW x) full) 1 (priv t (rectW x))) := by
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    show cond (Nat.beq (Nat.land (priv t (rectW x)) t2) 0) (vs t t2 (l.map rectW))
      (put (Nat.land (rectW x) full) 1 (priv t (rectW x)) :: vs t t2 (l.map rectW)) = _
    rw [ih]
    cases hb : Nat.beq (Nat.land (priv t (rectW x)) t2) 0
    · rw [List.filter_cons_of_pos (by rw [hb]; rfl)]
      rfl
    · rw [List.filter_cons_of_neg (by rw [hb]; exact Bool.noConfusion)]
      rfl

theorem fcov_tb (t t2 q : ℕ) : ∀ as : List ℕ, ∀ a ∈ as,
    Nat.beq (Nat.land (priv t a) t2) 0 = true → a.testBit q = true →
    (fcov t t2 as).testBit q = true := by
  intro as
  induction as with
  | nil => intro a ha; simp at ha
  | cons b as ih =>
    intro a ha hb hq
    show (cond (Nat.beq (Nat.land (priv t b) t2) 0) (Nat.lor b (fcov t t2 as))
      (fcov t t2 as)).testBit q = true
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [hb]
      show (Nat.lor a (fcov t t2 as)).testBit q = true
      rw [tb_lor, hq]
      rfl
    · have := ih a ha hb hq
      cases Nat.beq (Nat.land (priv t b) t2) 0
      · exact this
      · show (Nat.lor b (fcov t t2 as)).testBit q = true
        rw [tb_lor, this]
        exact Bool.or_true _

theorem item_tb1 (a h q : ℕ) (hh : (fld (put (Nat.land a full) 1 h) 1).testBit q = true) :
    h.testBit q = true := by
  rw [fld_tb, put_tb, tb_land, full_tb] at hh
  have e : 144 * 1 + q - 144 * 1 = q := by omega
  have e1 : decide (144 * 1 + q < 144) = false := decide_eq_false (by omega)
  rw [e, e1, Bool.and_false, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at hh
  exact hh.1.2

theorem item_tb0 (a h q : ℕ) (hq : q < 144) (ha : a.testBit q = true) :
    (fld (put (Nat.land a full) 1 h) 0).testBit q = true := by
  rw [fld_tb, put_tb, tb_land, full_tb]
  have e : 144 * 0 + q = q := by omega
  rw [e, ha, decide_eq_true hq]
  rfl

theorem beq0_false {n : ℕ} (h : Nat.beq n 0 = false) : n ≠ 0 := by
  intro e
  rw [e] at h
  exact Bool.noConfusion h

theorem classP3_of_lab (K t t2 : ℕ) (l : List ℕ) (c : ℕ → ℕ)
    (hle : ∀ x ∈ l, Nat.land (priv t (rectW x)) t2 ≠ 0 → c x ≤ K)
    (hne : l.Pairwise (fun x y => Nat.land (priv t (rectW x)) t2 ≠ 0 →
      Nat.land (priv t (rectW y)) t2 ≠ 0 → c x = c y →
      Nat.land (priv t (rectW x)) (priv t (rectW y)) = 0))
    (hcov : ∀ i U : ℕ, 1 ≤ i → i ≤ K →
      (∀ r, U.testBit r = true → ∃ x ∈ l, Nat.land (priv t (rectW x)) t2 ≠ 0 ∧ c x = i ∧
        (priv t (rectW x)).testBit r = true) →
      ∀ q, (hull U).testBit q = true → ∃ y ∈ l, (rectW y).testBit q = true ∧
        (Nat.land (priv t (rectW y)) t2 ≠ 0 → 1 ≤ c y ∧ c y ≤ i)) :
    classP3 K t t2 (l.map rectW) = true := by
  have hmem : ∀ p : ℕ × ℕ,
      p ∈ (l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
        (fun x => (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)) →
      ∃ x ∈ l, Nat.land (priv t (rectW x)) t2 ≠ 0 ∧
        p = (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x) := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    refine ⟨x, hx1, ?_, rfl⟩
    apply beq0_false
    cases hb : Nat.beq (Nat.land (priv t (rectW x)) t2) 0
    · rfl
    · rw [hb] at hx2
      exact Bool.noConfusion hx2
  unfold classP3
  apply go_complete K _
    ((l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
      (fun x => (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)))
  · have e : ((l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
        (fun x => (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x))).map Prod.fst =
        vs t t2 (l.map rectW) := by
      rw [vs_eq, List.map_map]
      rfl
    rw [e]
    cases Nat.blt 1 K
    · exact List.Perm.refl _
    · exact sortD_perm _ _
  · intro p hp
    obtain ⟨x, hx, hc, rfl⟩ := hmem p hp
    exact hle x hx hc
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.filter _ hne)
    intro x y hx hy hxy hc
    have hx' := hmem _ (List.mem_map_of_mem (f := fun x =>
      (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)) hx)
    have hy' := hmem _ (List.mem_map_of_mem (f := fun x =>
      (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)) hy)
    obtain ⟨x', _, hcx, ex⟩ := hx'
    obtain ⟨y', _, hcy, ey⟩ := hy'
    have ex1 := congrArg Prod.fst ex
    have ey1 := congrArg Prod.fst ey
    have ex2 := congrArg Prod.snd ex
    have ey2 := congrArg Prod.snd ey
    have hcx' : Nat.land (priv t (rectW x)) t2 ≠ 0 := by
      have hx2 := (List.mem_filter.mp hx).2
      apply beq0_false
      cases hb : Nat.beq (Nat.land (priv t (rectW x)) t2) 0
      · rfl
      · rw [hb] at hx2
        exact Bool.noConfusion hx2
    have hcy' : Nat.land (priv t (rectW y)) t2 ≠ 0 := by
      have hy2 := (List.mem_filter.mp hy).2
      apply beq0_false
      cases hb : Nat.beq (Nat.land (priv t (rectW y)) t2) 0
      · rfl
      · rw [hb] at hy2
        exact Bool.noConfusion hy2
    have h0 := hxy hcx' hcy' hc
    apply land_disj
    intro q ha hb
    exact land_zero_tb _ _ q h0 (item_tb1 _ _ q ha) (item_tb1 _ _ q hb)
  · intro i hi1 hi2 q hq
    obtain ⟨U, hU, hUq⟩ := hq
    have hq144 : q < 144 := (hull_spec U q hUq).1
    obtain ⟨y, hy, hyq, hyc⟩ := hcov i U hi1 hi2 (by
      intro r hr
      obtain ⟨p, hp, hpi, hpr⟩ := hU r hr
      obtain ⟨x, hx, hc, rfl⟩ := hmem p hp
      exact ⟨x, hx, hc, hpi, item_tb1 _ _ r hpr⟩) q hUq
    cases hb : Nat.beq (Nat.land (priv t (rectW y)) t2) 0
    · right
      have hc := hyc (beq0_false hb)
      refine ⟨(put (Nat.land (rectW y) full) 1 (priv t (rectW y)), c y), ?_, hc.1, hc.2,
        item_tb0 _ _ q hq144 hyq⟩
      apply List.mem_map_of_mem
      apply List.mem_filter.mpr
      refine ⟨hy, ?_⟩
      rw [hb]
      rfl
    · left
      exact fcov_tb t t2 q _ (rectW y) (List.mem_map_of_mem hy) hb hyq

theorem classP_of_classLab (l : List ℕ) (k : ℕ) (c : ℕ → ℕ)
    (h : ClassLab l (Nat.sub (Nat.succ k) l.length) c) : classP l k = true :=
  classP3_of_lab _ _ _ l c h.le h.ne h.cov

theorem classP_of_validLab (l : List ℕ) (k : ℕ) (c : ℕ → ℕ) (hnd : l.Nodup)
    (h : ValidLab l (Nat.sub (Nat.succ k) l.length) c) : classP l k = true :=
  classP_of_classLab l k c (h.classLab hnd)

theorem classP'_of_validLab (l : List ℕ) (k : ℕ) (c : ℕ → ℕ) (hnd : l.Nodup)
    (h : ValidLab l (Nat.sub (Nat.succ k) l.length) c) : classP' l k = true := by
  rw [classP'_eq]
  exact classP_of_validLab l k c hnd h

theorem reachMore {m : Bool} {S : Finset Nat} {k : Nat} (h : Reach m S k) : Reach m S (k+1) := by
  induction h using Reach.ind with
  | done k => exact Or.inl rfl
  | step D k u v w ka kb hu hv gate hd hb tail ih =>
    exact Or.inr ⟨u,v,w,ka,kb,hu,hv,gate,hd,hb,ih⟩

theorem reachPad {m : Bool} {S : Finset Nat} {k cap : Nat}
    (le : k ≤ cap) (h : Reach m S k) : Reach m S cap := by
  induction le with
  | refl => exact h
  | step _ ih => exact reachMore ih

def forceWord (w : Nat) (k : Nat → Bool) : Bool :=
  Nat.rec (k 0) (fun n _ => k (n + 1)) w

theorem forceWordEq (w : Nat) (k : Nat → Bool) : forceWord w k = k w := by
  cases w <;> rfl

def forceColumns (ws : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun f => f [])
    (fun a _ next f => forceWord a (fun w => next (fun tail => f (w :: tail)))) ws) k

theorem forceColumnsEq (ws : List Nat) (k : List Nat → Bool) : forceColumns ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons a ws ih =>
    change forceWord a (fun w => forceColumns ws (fun tail => k (w :: tail))) = _
    rw [forceWordEq, ih]

def tryFast (K base a h : Nat) (cont : Nat → Nat → Nat → Bool)
    (us hs cs n : Nat) : Bool :=
  Nat.rec false (fun i more =>
    let j := K - i
    forceWord (fld us j) (fun old =>
      if Nat.beq (old &&& h) 0 then
        forceWord (hull (old ||| h)) (fun box =>
          forceWord (put hs j box) (fun boxes =>
            forceWord (put cs j a) (fun covered =>
              (chkA' base boxes covered K K 0 && cont (put us j h) boxes covered) || more)))
      else more)) n

theorem tryFastEq (K base a h : Nat) (cont : Nat → Nat → Nat → Bool)
    (us hs cs n : Nat) : tryFast K base a h cont us hs cs n = tryL' K base a h cont us hs cs n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    let j := K-i
    let old := fld us j
    let box := hull (old ||| h)
    let boxes := put hs j box
    let covered := put cs j a
    change forceWord old (fun prev => if Nat.beq (prev &&& h) 0 then
      forceWord (hull (prev ||| h)) (fun shape =>
        forceWord (put hs j shape) (fun saved =>
          forceWord covered (fun bank =>
            (chkA' base saved bank K K 0 && cont (put us j h) saved bank) ||
              tryFast K base a h cont us hs cs i))) else tryFast K base a h cont us hs cs i)
      = bor (band (Nat.beq (old &&& h) 0)
        (band (chkA' base boxes covered K K 0) (cont (put us j h) boxes covered)))
        (tryL' K base a h cont us hs cs i)
    simp only [forceWordEq, ih, bor_eq, band_eq]
    cases Nat.beq (old &&& h) 0 <;> rfl

def goFast (K base : Nat) (items : List Nat) : Nat → Nat → Nat → Bool :=
  List.rec (fun _ _ _ => true)
    (fun item rest run us hs cs =>
      forceWord (base ||| orA' rest) (fun cover =>
        tryFast K cover (fld item 0) (fld item 1) run us hs cs (K+1))) items

theorem goFastEq (K base : Nat) (items : List Nat) : goFast K base items = go' K base items := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    funext us hs cs
    change forceWord (base ||| orA' rest) (fun cover =>
      tryFast K cover (fld item 0) (fld item 1) (goFast K base rest) us hs cs (K+1)) =
      tryL' K (base ||| orA' rest) (fld item 0) (fld item 1) (go' K base rest) us hs cs (K+1)
    rw [forceWordEq, tryFastEq, ih]

def classQFast (K : Nat) (as : List Nat) : Bool :=
  forceWord (tw' as 0 0) fun t =>
    forceColumns (mapP' t as) fun ps =>
      forceWord (tw' ps 0 0) fun t2 =>
        forceColumns (vs' t t2 as) fun items =>
          forceWord (fcov' t t2 as) fun cover =>
            goFast K cover (cond (Nat.blt 1 K) (sortD' items items) items) 0 0 0

theorem classQFastEq (K : Nat) (as : List Nat) : classQFast K as = classQ K as := by
  simp only [classQFast, forceWordEq, forceColumnsEq, goFastEq, classQ]
  cases Nat.blt 1 K <;> rfl

def forceClass (ws : List Nat) (fuel : Nat) : Bool :=
  forceColumns (mapW' ws) (classQFast (fuel + 1 - ws.length))

theorem forceClassEq (ws : List Nat) (fuel : Nat) : forceClass ws fuel = classP' ws fuel := by
  simp only [forceClass, forceColumnsEq, classQFastEq, classP']
  rfl

noncomputable def packedClassTerm : {f : List Nat → Nat → Bool // f = forceClass} := by
  refine ⟨?f, ?proof⟩
  case proof =>
    delta forceClass classQFast forceColumns forceWord goFast tryFast chkA' fld put subM hull hullC rowsOf colsOf orS orSL rowM full
      band bor bnot vs' fcov' priv tw' mapP' mapW' rectW' rectRowMask rectRepeat rect' tb' orA' sortD' insD' degI'
    beta_reduce
    exact rfl

noncomputable def packedClass : List Nat → Nat → Bool := packedClassTerm.1

theorem packedClassEq : packedClass = classP' := by
  unfold packedClass
  rw [packedClassTerm.2]
  funext ws fuel
  exact forceClassEq ws fuel

def orFast (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ acc => rectW' w ||| acc) ws

theorem orFastEq (ws : List Nat) : orFast ws = orR ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change rectW' w ||| orFast ws = rectW w ||| orR ws
    rw [rectW'_eq, ih]

def fastRectColumn (ws : List Nat) : Bool :=
  forceColumns (mapW' ws) fun rs =>
    forceWord (tw' rs 0 0) fun twice => hullsOK' twice rs 0

theorem fastRectColumnEq (ws : List Nat) : fastRectColumn ws = rectOK1 ws := by
  simp only [fastRectColumn, forceColumnsEq, forceWordEq, mapW'_eq, hullsOK'_eq, tw'_eq, rectOK1, avOK1]

noncomputable def fastRectTerm : {f : List Nat → Bool // f = fastRectColumn} := by
  refine ⟨?algorithm, ?proof⟩
  case proof =>
    delta fastRectColumn forceColumns forceWord mapW' hullsOK' tw' priv hull hullC rowsOf colsOf orS orSL rowM full rectW'
      rect' tb' band bor bnot
    beta_reduce
    exact rfl

noncomputable def fastRect := fastRectTerm.1

theorem fastRectEq (ws : List Nat) : fastRect ws = rectOK1 ws :=
  congrFun fastRectTerm.2 ws |>.trans (fastRectColumnEq ws)

end PackedRect

def DagAuto (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal

def mixStep (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right

def BitLinear (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true

theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]

theorem bitLinearOr {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f w ||| g w) := by
  intro w i
  change ((f w ||| g w).testBit i = true) ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [hf w i, hg w i]
  constructor
  · rintro (⟨j,hw,hj⟩ | ⟨j,hw,hj⟩)
    · exact ⟨j,hw,Or.inl hj⟩
    · exact ⟨j,hw,Or.inr hj⟩
  · rintro ⟨j,hw,hj | hj⟩
    · exact Or.inl ⟨j,hw,hj⟩
    · exact Or.inr ⟨j,hw,hj⟩

theorem bitLinearLeft (mask n : Nat) : BitLinear (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩

theorem bitLinearRight (mask n : Nat) : BitLinear (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩

theorem mixStepLinear (move : (List (Nat × Nat) × List (Nat × Nat))) : BitLinear (mixStep move) := by
  obtain ⟨left, right⟩ := move
  unfold mixStep
  apply bitLinearOr
  · induction left with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearLeft part count) ih
  · induction right with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearRight part count) ih

def mixMove (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (mixStep step w)) move) w

theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]

theorem bitLinearComp {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f (g w)) := by
  intro w i
  change (f (g w)).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (g (2 ^ j))).testBit i = true
  rw [hf]
  constructor
  · rintro ⟨j,gj,fj⟩
    obtain ⟨k,wk,gk⟩ := (hg w j).mp gj
    exact ⟨k,wk,(hf (g (2^k)) i).mpr ⟨j,gk,fj⟩⟩
  · rintro ⟨j,wj,h⟩
    obtain ⟨k,gk,fk⟩ := (hf (g (2^j)) i).mp h
    exact ⟨k,(hg w k).mpr ⟨j,wj,gk⟩,fk⟩

theorem mixMoveLinear (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (mixMove move) := by
  induction move with
  | nil => exact bitLinearId
  | cons op ops ih =>
    change BitLinear (fun w => mixMove ops (mixStep op w))
    exact bitLinearComp ih (mixStepLinear op)

def permuteAxes (axes : List Nat) (offset row : Nat) : Nat :=
  offset ^^^ (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun j _ next i => (if row.testBit i then 1 <<< j else 0) ||| next (i + 1)) axes) 0

theorem relabelLinear (select : Fin rows → Fin rows) : BitLinear (relabel select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (relabel select w).testBit ii.val = true ↔ _
    rw [relabelBit]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (relabel select (2 ^ (select ii).val)).testBit ii.val = true
      rw [relabelBit, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (relabel select (2^j)).testBit ii.val = true at bit
      rw [relabelBit, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]
    simp [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]

theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Nat} (masked : Masked mask w) : mixMove move w = relabel select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [mixMoveLinear, relabelLinear]
  have source {j : Nat} (bit : w.testBit j = true) :
      mixMove move (2^j) = relabel select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩

theorem relabelBasis {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      relabel select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (relabel select (2 ^ j.val)).testBit pos.val = _
    rw [relabelBit, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]

theorem dagAutoFromMove {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : Masked (fullMask rows) mask)
    (gm : Masked mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : mixMove move mask = mask) (sameGoal : mixMove move goal = goal) :
    DagAuto mask goal select ∧ ∀ w, Masked mask w → mixMove move w = relabel select w := by
  have agree {w : Nat} (hw : Masked mask w) : mixMove move w = relabel select w :=
    wordMoveAgreement bm (fun i h => (basis i h).trans (relabelBasis left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [Masked])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩

def MonoAuto (target : Nat) (stock : List Nat) (map : Fin rows → Fin rows) : Prop :=
  Function.Surjective map ∧ relabel map target = target ∧
    stock.toFinset.image (relabel map) = stock.toFinset

theorem monoImage {map : Fin rows → Fin rows} {target : Nat} {stock : List Nat}
    (auto : MonoAuto target stock map) (stockMasked : ∀ w ∈ stock, Masked (fullMask rows) w)
    {k : Nat} {S : Finset Nat}
    (stateMasked : ∀ w ∈ S, Masked (fullMask rows) w)
    (run : MonoPlan false (fullMask rows) target stock k S) :
    MonoPlan false (fullMask rows) target stock k (S.image (relabel map)) := by
  let f := relabel map
  have inj {a b : Nat} (ha : Masked (fullMask rows) a) (hb : Masked (fullMask rows) b) :
      f a = f b → a = b := relabelInj map auto.1 ha hb
  have maskConst : Masked (fullMask rows) (fullMask rows) := by simp [Masked]
  have zeroConst : Masked (fullMask rows) 0 := by simp [Masked]
  have proper {w : Nat} (hm : Masked (fullMask rows) w) (hp : properWord (fullMask rows) w) :
      properWord (fullMask rows) (f w) := by
    refine ⟨fun h => hp.1 (inj hm zeroConst (h.trans (relabelZero map).symm)),
      fun h => hp.2 (inj hm maskConst (h.trans (relabelMask map).symm))⟩
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := run
    change (Finset.image f {target}) = {target} ∧ _
    rw [Finset.image_singleton, show f target = target from auto.2.1]
    exact ⟨rfl, hp⟩
  | succ k ih =>
    obtain ⟨U,a,b,op,rfl,pa,pb,ab,fresh,old,_,tail⟩ := run
    let v := binWord op a b
    have ma := stateMasked a (Finset.mem_insert_self ..)
    have mb := stateMasked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked (fullMask rows) v := by
      have av : ∀ w ∈ [a,b], Masked (fullMask rows) w := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro w (rfl | rfl) <;> assumption
      apply maskedGate av
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, binWord]⟩
    have childMasked : ∀ w ∈ insert v U, Masked (fullMask rows) w := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hU
      · exact mv
      · exact stateMasked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have mapV : f v = binWord op (f a) (f b) := by
      cases op
      · exact relabelAnd ..
      · exact relabelOr ..
    have freshMap : f v ∉ (insert a (insert b U)).image f := by
      intro hh
      obtain ⟨w, hw, hEq⟩ := Finset.mem_image.mp hh
      have eq := inj (stateMasked _ hw) mv hEq
      change v ∉ _ at fresh
      exact fresh (eq ▸ hw)
    have oldMap : f v ∉ stock := by
      intro hm
      have he : f v ∈ stock.toFinset.image f := by
        rw [auto.2.2]
        exact List.mem_toFinset.mpr hm
      obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp he
      have wm := List.mem_toFinset.mp hw
      have heq := inj (stockMasked _ wm) mv eq
      change v ∉ stock at old
      exact old (heq ▸ wm)
    have next := ih childMasked tail
    change MonoPlan false (fullMask rows) target stock (k+1) ((insert a (insert b U)).image f)
    refine ⟨U.image f,f a,f b,op,by simp only [Finset.image_insert],proper ma pa,proper mb pb,
      fun h => ab (inj ma mb h),?_,?_,by simp [DominanceRule],?_⟩
    · rwa [← mapV]
    · rwa [← mapV]
    · rw [Finset.image_insert] at next
      change MonoPlan false (fullMask rows) target stock k (insert (f v) (U.image f)) at next
      rw [mapV] at next
      exact next

def KWAuto (target : Nat) (stock : List Nat) (move : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) : Prop :=
  MonoAuto target stock move.2 ∧
    ∀ w, Masked (fullMask 24) w → mixMove move.1 w = relabel move.2 w

def imageWords (move : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => insertWord (mixMove move.1 w) next) ws

theorem imageWordsSet (move : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (ws : List Nat)
    (agree : ∀ w ∈ ws, mixMove move.1 w = relabel move.2 w) :
    (imageWords move ws).toFinset = ws.toFinset.image (relabel move.2) := by
  induction ws with
  | nil => simp [imageWords]
  | cons w ws ih =>
    change (insertWord (mixMove move.1 w) (imageWords move ws)).toFinset = _
    rw [insertWordSet, ih (fun w h => agree w (List.mem_cons_of_mem _ h)),
      agree w (by simp), List.toFinset_cons, Finset.image_insert]

def kwMove (fuel : Nat) (ws : List Nat) (x y w : Nat) (keep : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel - 1, insertWord w (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)), [(w,x,y)])

theorem binaryTransition {mask fuel : Nat} {x y : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hf : fuel ≠ 0)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (p : properWord mask (binWord d x y)) :
    ∃ a b keep child, a < b ∧ b < ws.length ∧ keep < 4 ∧
      childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) = some child ∧
      ws.getD a 0 = x ∧ ws.getD b 0 = y ∧ child.2.1 = (kwMove fuel ws x y (binWord d x y) keep).2.1 ∧
      child.1 = fuel - 1 ∧ child.2.2.head?.map Prod.fst = some (binWord d x y) ∧ child.2.1.Nodup ∧ child.2.1.toFinset = insert (binWord d x y) U := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := binWord d x y
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨a, b, keep, child, hab, hb, keepLt, ?_, ?_⟩
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) hf keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨hx, hy, by simp [child, kwMove, rest, v, bx, by'], rfl, rfl, insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), ?_⟩
    change (insertWord v rest).toFinset = insert v U
    rw [insertWordSet, keepPairSet nd xy he]

theorem monoPlanPacked {enabled : Bool} {stock : List Nat} {k : Nat} {S : Finset Nat}
    (h : MonoPlan enabled 16777215 4095 stock k S) :
    PackedRect.Reach false S k := by
  induction k generalizing S with
  | zero => exact h.1
  | succ k ih =>
    obtain ⟨U,a,b,op,eq,pa,pb,ab,fresh,old,rule,tail⟩ := h
    have allowed : ∀ d ∈ S, PackedRect.blk false (binWord op a b) d = false := by
      intro d hd
      apply Bool.eq_false_iff.mpr
      intro h
      have e : binWord op a b = d := by simpa [PackedRect.blk] using h
      exact fresh (e.symm ▸ hd)
    have ha : a ∈ S := by rw [eq]; simp
    have hb : b ∈ S := by rw [eq]; simp
    have opEq : binWord op a b = a &&& b ∨ binWord op a b = a ||| b := by
      cases op <;> simp [binWord]
    apply Or.inr
    refine ⟨a,b,binWord op a b,decide (a ∈ U),decide (b ∈ U),ha,hb,opEq,allowed,trivial,?_⟩
    rw [keepFilterEq ab eq]
    exact ih tail

theorem packedValidClass {enabled : Bool} {stock ws : List Nat} {k fuel : Nat}
    (nd : ws.Nodup) (cap : k ≤ fuel)
    (plan : MonoPlan enabled 16777215 4095 stock k ws.toFinset) :
    PackedRect.covR (PackedRect.orR ws) = true ∧
      (if ws.length == fuel + 1 then PackedRect.rectOK1 ws else PackedRect.classP' ws fuel) = true := by
  have packed := monoPlanPacked plan
  have grow : PackedRect.Reach false ws.toFinset fuel := by
    exact PackedRect.reachPad cap packed
  have cover : PackedRect.covR (PackedRect.orR ws) = true := by
    cases h : PackedRect.covR (PackedRect.orR ws)
    · exact False.elim (PackedRect.cover_sound h grow)
    · rfl
  refine ⟨cover, ?_⟩
  by_cases hlen : ws.length = fuel + 1
  · simp [hlen, PackedRect.rectOK1_sound nd hlen grow]
  · obtain ⟨c, hc⟩ := PackedRect.reach_validLab nd grow
    simp [hlen, PackedRect.classP'_of_validLab _ _ c nd hc]

def MonoViable (enabled : Bool) (mask target : Nat) (stock : List Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ (∀ w ∈ state.2.1, Masked mask w) ∧
    ∃ k, k ≤ state.1 ∧ MonoPlan enabled mask target stock k state.2.1.toFinset

def monoBlocked (dom : Bool) (mask target : Nat) (stock : List Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  match child.2.2.head? with
  | none => true
  | some (w, _, _) =>
    stock.contains w || (dom && (dominanceB mask target 0 w || dominanceB mask target mask w ||
      (state.2.1 ++ stock).any (fun d => dominanceB mask target d w)))

theorem monoBlockedClear {dom : Bool} {stock : List Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    {w : Nat} (value : child.2.2.head?.map Prod.fst = some w) (fresh : w ∉ stock)
    (rule : DominanceRule dom mask target stock state.2.1.toFinset w) :
    monoBlocked dom mask target stock state child = false := by
  cases eq : child.2.2.head? with
  | none => simp [eq] at value
  | some recipe =>
    unfold monoBlocked
    rw [eq]
    obtain ⟨v,a,b⟩ := recipe
    have ev : v = w := by simpa [eq] using value
    subst v
    have absent : stock.contains w = false := by simpa using fresh
    change (stock.contains w || _) = false
    rw [absent, Bool.false_or]
    cases enabled : dom
    · rfl
    have zero : dominanceB mask target 0 w = false :=
      Bool.eq_false_iff.mpr (fun h => rule enabled _ (Or.inr (Or.inl rfl)) (dominanceB_spec.mp h))
    have one : dominanceB mask target mask w = false :=
      Bool.eq_false_iff.mpr (fun h => rule enabled _ (Or.inr (Or.inr (Or.inl rfl))) (dominanceB_spec.mp h))
    have bank : (state.2.1 ++ stock).any (fun d => dominanceB mask target d w) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨d, hd, dc⟩ := List.any_eq_true.mp h
      rcases List.mem_append.mp hd with hl | hs
      · exact rule enabled d (Or.inl (List.mem_toFinset.mpr hl)) (dominanceB_spec.mp dc)
      · exact rule enabled d (Or.inr (Or.inr (Or.inr hs))) (dominanceB_spec.mp dc)
    simp [enabled, zero, one, bank]

theorem monoProgress {dom : Bool} {stock : List Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 64) (h : MonoViable dom mask target stock state) :
    target ∈ state.2.1 ∨ ∃ a b op keep child, a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4 ∧
      childState mask (gateToken a b op keep) state = some child ∧
      monoBlocked dom mask target stock state child = false ∧
      let x := state.2.1.getD a 0
      let y := state.2.1.getD b 0
      let w := if op == 0 then x &&& y else x ||| y
      properWord mask w ∧ w ∉ state.2.1 ∧ w ∉ stock ∧
      child.2.1 = (kwMove state.1 state.2.1 x y w keep).2.1 ∧
      child.1 = state.1 - 1 ∧ MonoViable dom mask target stock child := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨nd, masked, k, cap, plan⟩ := h
  cases k with
  | zero =>
    exact Or.inl (List.mem_toFinset.mp (by rw [plan.1]; simp))
  | succ k =>
    right
    obtain ⟨U,x,y,d,he,px,py,xy,fresh,old,rule,tail⟩ := plan
    have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
    have ne : ws.idxOf x ≠ ws.idxOf y := by
      intro h
      apply xy
      rw [← getWord xm, h, getWord ym]
    have advance {x y : Nat} (eq : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
        (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ ws.toFinset)
        (old : binWord d x y ∉ stock) (rule : DominanceRule dom mask target stock ws.toFinset (binWord d x y))
        (tail : MonoPlan dom mask target stock k (insert (binWord d x y) U)) :
        ∃ a b op keep child, a < b ∧ b < ws.length ∧ op < 2 ∧ keep < 4 ∧
          childState mask (gateToken a b op keep) (fuel, ws, history) = some child ∧
          monoBlocked dom mask target stock (fuel, ws, history) child = false ∧
          let left := ws.getD a 0
          let right := ws.getD b 0
          let w := if op == 0 then left &&& right else left ||| right
          properWord mask w ∧ w ∉ ws ∧ w ∉ stock ∧
          child.2.1 = (kwMove fuel ws left right w keep).2.1 ∧
          child.1 = fuel - 1 ∧ MonoViable dom mask target stock child := by
      have pf := liveWordProper (monoPlanLive tail) _ (Finset.mem_insert_self ..)
      have hf : fuel ≠ 0 := by change k + 1 ≤ fuel at cap; omega
      obtain ⟨a,b,keep,child,hab,hb,hk,eval,hx,hy,words,budget,val,nodup,childSet⟩ :=
        binaryTransition (fuel := fuel) (history := history) nd width hf eq xy ordered (by simpa only [← eq] using fresh) pf
      refine ⟨a,b,if d then 1 else 0,keep,child,hab,hb,by cases d <;> decide,hk,eval,
        monoBlockedClear val old rule,?_,?_,?_,?_,budget,nodup,?_,k,?_,?_⟩
      · simp only [hx,hy]; cases d <;> exact pf
      · simp only [hx,hy,← List.mem_toFinset]; cases d <;> exact fresh
      · simp only [hx,hy]; cases d <;> exact old
      · simp only [hx,hy]; cases d <;> exact words
      · intro w hw
        have hm := List.mem_toFinset.mpr hw
        rw [childSet] at hm
        rcases Finset.mem_insert.mp hm with rfl | hU
        · have av : ∀ w ∈ ws, Masked mask w := masked
          apply maskedGate av
          have hx : x ∈ ws := by rw [← List.mem_toFinset,eq]; simp
          have hy : y ∈ ws := by rw [← List.mem_toFinset,eq]; simp
          exact Or.inr ⟨x,y,Or.inr (Or.inr hx),Or.inr (Or.inr hy),by cases d <;> simp [binWord]⟩
        · apply masked
          rw [← List.mem_toFinset, eq]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU)
      · rw [budget]
        change k + 1 ≤ fuel at cap
        omega
      · rwa [childSet]
    by_cases order : ws.idxOf x < ws.idxOf y
    · exact advance he xy order fresh old rule tail
    · apply advance (x := y) (y := x)
      · rw [he, Finset.insert_comm]
      · exact xy.symm
      · omega
      · simpa only [binWord_comm d y x] using fresh
      · simpa only [binWord_comm d y x] using old
      · simpa only [binWord_comm d y x] using rule
      · simpa only [binWord_comm d y x] using tail

def kwTableSize (table : (Nat × Nat × (Nat → List Nat))) : Nat := table.1

def unpackKW (dictionary fieldBits width word : Nat) : List Nat :=
  (Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun i next data =>
      let slot := unpack data fieldBits i
      if slot == 0 then [] else unpack dictionary 24 (slot-1) :: next data) width) word

def packKW (width : Nat) (ws : List Nat) : Nat :=
  let packed := (List.rec (motive := fun _ => Nat → Nat) id
    (fun w _ next acc => next ((acc <<< 24) ||| w)) ws) 0
  packed <<< (24 * (width - ws.length))

def kwLookup (table : (Nat × Nat × (Nat → List Nat))) (i : Nat) : Option (List Nat) :=
  if i < kwTableSize table then some (table.2.2 i) else none

theorem kwLookupInside {table : (Nat × Nat × (Nat → List Nat))} {i : Nat} {ws : List Nat}
    (lookup : kwLookup table i = some ws) : i < kwTableSize table := by
  by_contra! h
  simp [kwLookup, Nat.not_lt.mpr h] at lookup

def kwWordsEq (a b : List Nat) : Bool :=
  (List.rec (motive := fun _ => List Nat → Bool)
    (fun ys => List.rec true (fun _ _ _ => false) ys)
    (fun x _ next ys => List.rec false (fun y tail _ => Nat.beq x y && next tail) ys) a) b

theorem kwWordsEqSpec {a b : List Nat} (h : kwWordsEq a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [kwWordsEq]
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      change (Nat.beq x y && kwWordsEq xs ys) = true at h
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
      rw [Nat.beq_eq.mp head, ih tail]

def kwSearch (entries : (Nat × Nat × (Nat → List Nat))) (key : List Nat) (limit lo hi : Nat) : Bool :=
  let packed := packKW entries.2.1 key
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo + hi) / 2
        let stored := packKW entries.2.1 (entries.2.2 mid)
        if Nat.beq packed stored then
          match kwLookup entries mid with
          | none => false
          | some ws => kwWordsEq key ws
        else if Nat.blt packed stored then next lo mid else next (mid + 1) hi
      else false) limit) lo hi

def kwFind (entries : (Nat × Nat × (Nat → List Nat))) (key : List Nat) : Bool :=
  kwSearch entries key (entries.1.log2 + 2) 0 entries.1

theorem kwSearchSpec {entries : (Nat × Nat × (Nat → List Nat))} {key : List Nat} {limit lo hi : Nat}
    (ok : kwSearch entries key limit lo hi = true) : ∃ i : Nat, kwLookup entries i = some key := by
  induction limit generalizing lo hi with
  | zero => contradiction
  | succ limit ih =>
    let mid := (lo + hi) / 2
    let stored := packKW entries.2.1 (entries.2.2 mid)
    let packed := packKW entries.2.1 key
    change (if Nat.blt lo hi then
        if Nat.beq packed stored then
          match kwLookup entries mid with
          | none => false
          | some ws => kwWordsEq key ws
        else if Nat.blt packed stored then kwSearch entries key limit lo mid
          else kwSearch entries key limit (mid + 1) hi
      else false) = true at ok
    split at ok
    · split at ok
      · split at ok
        · contradiction
        next ws entry =>
          have eq : key = ws := kwWordsEqSpec ok
          exact ⟨mid, by rwa [eq]⟩
      · split at ok <;> exact ih ok
    · contradiction

theorem kwFindSpec {entries : (Nat × Nat × (Nat → List Nat))} {key : List Nat} (ok : kwFind entries key = true) :
    ∃ i : Nat, kwLookup entries i = some key := kwSearchSpec ok

def kwReferences (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (entries memo : (Nat × Nat × (Nat → List Nat))) (ws : List Nat) : Bool :=
  (kwFind entries ws || kwFind memo ws) ||
    maps.any (fun f => let image := imageWords f ws; kwFind entries image || kwFind memo image)

def kwHintFind (packed budget lo hi token : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
    (fun _ next first endAt =>
      if Nat.blt first endAt then
        let mid := (first + endAt) / 2
        let entry := (packed >>> (34 * mid)) &&& ((1 <<< 34) - 1)
        let code := entry >>> 18
        if Nat.beq code token then entry &&& ((1 <<< 18) - 1)
        else if Nat.blt token code then next first mid else next (mid + 1) endAt
      else 0) budget) lo hi

def kwHintLookup (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (entries memo : (Nat × Nat × (Nat → List Nat)))
    (ws : List Nat) (hint : Nat) : Bool :=
  if hint == 0 then false
  else
    let code := hint - 1
    let table := if (code / 16) % 2 == 0 then entries else memo
    match kwLookup table (code / 32) with
    | none => false
    | some stored =>
      let transform := code % 16
      if transform == 0 then kwWordsEq ws stored
      else
        match maps[transform - 1]? with
        | none => false
        | some f => kwWordsEq (imageWords f ws) stored

theorem kwHintSpec {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))} {entries memo : (Nat × Nat × (Nat → List Nat))}
    {ws : List Nat} {hint : Nat} (ok : kwHintLookup maps entries memo ws hint = true) :
    ∃ key i, (kwLookup entries i = some key ∨ kwLookup memo i = some key) ∧
      (key = ws ∨ ∃ f ∈ maps, key = imageWords f ws) := by
  unfold kwHintLookup at ok
  split at ok
  · contradiction
  next good =>
    let index := (hint - 1) / 32
    let table := if (hint - 1) / 16 % 2 == 0 then entries else memo
    change (match kwLookup table index with
      | none => false
      | some stored =>
        if (hint - 1) % 16 == 0 then kwWordsEq ws stored
        else match maps[(hint - 1) % 16 - 1]? with
             | none => false
             | some f => kwWordsEq (imageWords f ws) stored) = true at ok
    split at ok
    · contradiction
    next stored found =>
      have member : kwLookup entries index = some stored ∨ kwLookup memo index = some stored := by
        unfold table at found
        split at found
        · exact Or.inl found
        · exact Or.inr found
      refine ⟨stored,index,member,?_⟩
      split at ok
      · exact Or.inl (kwWordsEqSpec ok).symm
      · split at ok
        · contradiction
        next f hf =>
          exact Or.inr ⟨f,List.mem_of_getElem? hf,(kwWordsEqSpec ok).symm⟩

def kwReferenceCheck (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (entries memo : (Nat × Nat × (Nat → List Nat)))
    (ws : List Nat) (hint : Option Nat) : Bool :=
  match hint with
  | none => kwReferences maps entries memo ws
  | some code => kwHintLookup maps entries memo ws code

theorem kwReferenceSpec {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))} {entries memo : (Nat × Nat × (Nat → List Nat))}
    {ws : List Nat} {hint : Option Nat}
    (ok : kwReferenceCheck maps entries memo ws hint = true) :
    ∃ key i, (kwLookup entries i = some key ∨ kwLookup memo i = some key) ∧
      (key = ws ∨ ∃ f ∈ maps, key = imageWords f ws) := by
  cases hint with
  | some code => exact kwHintSpec ok
  | none =>
    have ref {key : List Nat} (lookup : (kwFind entries key || kwFind memo key) = true) :
        ∃ i, kwLookup entries i = some key ∨ kwLookup memo i = some key := by
      rcases Bool.or_eq_true_iff.mp lookup with he | hm
      · obtain ⟨i,hi⟩ := kwFindSpec he; exact ⟨i,Or.inl hi⟩
      · obtain ⟨i,hi⟩ := kwFindSpec hm; exact ⟨i,Or.inr hi⟩
    rcases Bool.or_eq_true_iff.mp ok with base | image
    · obtain ⟨i,hi⟩ := ref base
      exact ⟨ws,i,hi,Or.inl rfl⟩
    · obtain ⟨f,hf,hm⟩ := List.any_eq_true.mp image
      obtain ⟨i,hi⟩ := ref hm
      exact ⟨_,i,hi,Or.inr ⟨f,hf,rfl⟩⟩

noncomputable def kwColor (fuel : Nat) (ws : List Nat) : Bool :=
  if ws.length == fuel + 1 then PackedRect.fastRect ws else PackedRect.packedClass ws fuel

noncomputable def kwPruned (fuel : Nat) (ws : List Nat) : Bool :=
  ws.length > fuel + 1 || !kwColor fuel ws || !PackedRect.covR (PackedRect.orFast ws)

noncomputable def kwClosed (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (entries memo : (Nat × Nat × (Nat → List Nat))) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (hint : Option Nat := none) : Bool :=
  let (fuel, ws, _) := state
  ws.length > fuel + 1 || !PackedRect.covR (PackedRect.orFast ws) ||
    (!ws.contains 4095 && (fuel == 0 || kwReferenceCheck maps entries memo ws hint || !kwColor fuel ws))

def kwSortedAfter (previous : Nat) (ws : List Nat) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun w _ next prior => Nat.blt prior w && next w) ws) previous

theorem kwSortedSpec {previous : Nat} {ws : List Nat} (valid : kwSortedAfter previous ws = true) :
    (previous :: ws).Pairwise (· < ·) := by
  induction ws generalizing previous with
  | nil => simp
  | cons w tail ih =>
    change (Nat.blt previous w && kwSortedAfter w tail) = true at valid
    obtain ⟨less, sorted⟩ := Bool.and_eq_true_iff.mp valid
    exact List.Pairwise.cons_cons_of_trans (Nat.blt_eq.mp less) (ih sorted)

def kwStateValid (ws : List Nat) : Bool :=
  kwSortedAfter 0 ws && (ws.all fun w => w &&& 16777215 == w)

theorem kwStateValidSpec {ws : List Nat} (valid : kwStateValid ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked 16777215 w := by
  simp only [kwStateValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Masked] at valid
  refine ⟨?_, valid.2⟩
  exact (List.pairwise_cons.mp (kwSortedSpec valid.1)).2.imp (fun h => Nat.ne_of_lt h)

noncomputable def kwAfterCover (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (next memo : (Nat × Nat × (Nat → List Nat))) (fuel : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  ws.length > fuel + 1 ||
    (!ws.contains 4095 && (fuel == 0 || kwReferenceCheck maps next memo ws (some hint) || !kwColor fuel ws))

def kwCoverRest (ws : List Nat) (x y : Nat) : Nat :=
  List.rec 0 (fun w _ next => if w == x || w == y then next else PackedRect.rectW' w ||| next) ws

def kwCoverAdd (rest x y out : Nat) (keep : Nat) : Nat :=
  let left := if keep.testBit 0 then PackedRect.rectW' x else 0
  let right := if keep.testBit 1 then PackedRect.rectW' y else 0
  (rest ||| PackedRect.rectW' out) ||| (left ||| right)

def kwForceWord (word : Nat) (cont : Nat → Bool) : Bool :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem kwForceWordEq (word : Nat) (cont : Nat → Bool) :
    kwForceWord word cont = cont word := by cases word <;> rfl

def kwForceWords (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => kwForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem kwForceWordsEq (words : List Nat) (cont : List Nat → Bool) :
    kwForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change kwForceWord w (fun v => kwForceWords ws (fun rest => cont (v :: rest))) = _
    rw [kwForceWordEq, ih]

def kwRetainedCount (size keep : Nat) : Nat :=
  (size + 1 - (if keep.testBit 0 then 0 else 1)) - (if keep.testBit 1 then 0 else 1)

def kwCachedRest (ws cols : List Nat) (x y : Nat) : Nat :=
  (List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0)
    (fun w _ more cs => List.rec 0 (fun c tail _ =>
      if Nat.beq w x || Nat.beq w y then more tail else Nat.lor c (more tail)) cs) ws) cols

theorem kwCachedRestEq (ws : List Nat) (x y : Nat) :
    kwCachedRest ws (PackedRect.mapW' ws) x y = kwCoverRest ws x y := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (if Nat.beq w x || Nat.beq w y then kwCachedRest ws (PackedRect.mapW' ws) x y
      else PackedRect.rectW' w ||| kwCachedRest ws (PackedRect.mapW' ws) x y) = _
    rw [ih]
    rfl

def kwCachedAdd (rest x y out : Nat) (keep : Nat) : Nat :=
  (rest ||| out) ||| ((if keep.testBit 0 then x else 0) ||| (if keep.testBit 1 then y else 0))

theorem kwCachedAddEq {ws : List Nat} {a b : Nat} (ha : a < ws.length) (hb : b < ws.length)
    (rest out keep : Nat) :
    kwCachedAdd rest ((PackedRect.mapW' ws).getD a 0) ((PackedRect.mapW' ws).getD b 0)
      (PackedRect.rectW' out) keep = kwCoverAdd rest (ws.getD a 0) (ws.getD b 0) out keep := by
  rw [PackedRect.mapW'_eq]
  simp only [kwCachedAdd, kwCoverAdd, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.map_some,
    Option.getD_some, PackedRect.rectW'_eq]

def kwScanWords (check : Nat → Nat → Bool) (ws : List Nat) (start : Nat) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun w _ rest i => check i w && rest (i+1)) ws) start

theorem kwScanAt {check : Nat → Nat → Bool} {ws : List Nat} {start i : Nat}
    (ok : kwScanWords check ws start = true) (inside : i < ws.length) :
    check (start+i) (ws.getD i 0) = true := by
  induction ws generalizing start i with
  | nil => simp at inside
  | cons w ws ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases i with
    | zero => exact head
    | succ i =>
      have e : start+i.succ = (start+1)+i := by omega
      rw [e]
      exact ih tail (by simpa using inside)

def kwScanPairs (check : Nat → Nat → Nat → Nat → Bool) (ws : List Nat) (start : Nat) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun w tail rest i => kwScanWords (check i w) tail (i+1) && rest (i+1)) ws) start

theorem kwScanPairAt {check : Nat → Nat → Nat → Nat → Bool} {ws : List Nat} {start a b : Nat}
    (ok : kwScanPairs check ws start = true) (lt : a < b) (inside : b < ws.length) :
    check (start+a) (ws.getD a 0) (start+b) (ws.getD b 0) = true := by
  induction ws generalizing start a b with
  | nil => simp at inside
  | cons w ws ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases b with
    | zero => omega
    | succ b =>
      have eb : start+b.succ = (start+1)+b := by omega
      rw [eb]
      cases a with
      | zero => exact kwScanAt head (by simpa using inside)
      | succ a =>
        have ea : start+a.succ = (start+1)+a := by omega
        rw [ea]
        exact ih tail (by omega) (by simpa using inside)

noncomputable def kwCheckState (dom : Bool) (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (next memo : (Nat × Nat × (Nat → List Nat))) (fuel : Nat) (ws : List Nat) (hints : Nat → Nat) : Bool :=
  let n := ws.length
  kwStateValid ws && (n ≤ 64) && !ws.contains 4095 &&
    kwForceWords (PackedRect.mapW' ws) (fun columns =>
      kwScanPairs (fun a x b y =>
          kwForceWord (kwCachedRest ws columns x y) (fun rest =>
            treeBlock 0 2 (fun op =>
              let z := if op == 0 then x &&& y else x ||| y
              (z == 0 || z == 16777215 || stock.contains z || ws.contains z) ||
                kwForceWord (PackedRect.rectW' z) (fun out =>
                  treeBlock 0 4 (fun keep =>
                    (kwRetainedCount n keep > (fuel-1)+1) ||
                    !PackedRect.covR (kwCachedAdd rest (columns.getD a 0) (columns.getD b 0) out keep) ||
                    kwForceWords (kwMove fuel ws x y z keep).2.1
                      (fun child => kwAfterCover maps next memo (fuel-1) child (hints (gateToken a b op keep)))))))) ws 0)

noncomputable def kwFastStateTerm :
    {f : Bool → List Nat → List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)) → (Nat × Nat × (Nat → List Nat)) → (Nat × Nat × (Nat → List Nat)) →
      Nat → List Nat → (Nat → Nat) → Bool // f = kwCheckState} := by
  refine ⟨?algorithm, ?proof⟩
  case proof =>
    delta kwCheckState treeBlock kwScanPairs kwScanWords kwCachedRest kwCachedAdd PackedRect.mapW' PackedRect.rectW' PackedRect.rectRowMask PackedRect.rectRepeat kwAfterCover kwReferenceCheck kwHintLookup
      kwMove keepWord insertWord kwWordsEq imageWords mixMove mixStep kwForceWords kwForceWord kwColor kwLookup kwTableSize packKW unpackKW
    beta_reduce
    exact rfl

noncomputable def kwFastState := kwFastStateTerm.1

theorem kwFastStateEq : kwFastState = kwCheckState := kwFastStateTerm.2

noncomputable def kwCheckNodeIn (dom : Bool) (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (here next memo : (Nat × Nat × (Nat → List Nat))) (hints : Nat → Nat → Nat) (fuel i : Nat) : Bool :=
  match kwLookup here i with
  | none => false
  | some ws => kwForceWords ws (fun known => kwFastState dom stock maps next memo fuel known (hints i))

noncomputable def kwCheckNode (dom : Bool) (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (levels memo : (Nat → (Nat × Nat × (Nat → List Nat)))) (hints : (Nat → Nat → Nat → Nat)) (fuel i : Nat) : Bool :=
  kwCheckNodeIn dom stock maps (levels fuel) (levels (fuel-1)) (memo (fuel-1)) (hints fuel) fuel i

noncomputable def kwCheckRoots (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (entries memo : (Nat × Nat × (Nat → List Nat))) (fuel : Nat) : Bool :=
  treeBlock 0 (2 ^ stock.length) fun token =>
    kwClosed maps entries memo (rootState stock fuel token)

theorem kwLocal {stock ws : List Nat} {k fuel : Nat}
    (nd : ws.Nodup) (cap : k ≤ fuel)
    (plan : MonoPlan false 16777215 4095 stock k ws.toFinset) :
    ¬ ws.length > fuel + 1 ∧ PackedRect.covR (PackedRect.orFast ws) = true ∧ kwColor fuel ws = true := by
  obtain ⟨cover, coloring⟩ := packedValidClass nd cap plan
  have card := (liveWordSize (monoPlanLive plan)).2
  rw [List.toFinset_card_of_nodup nd] at card
  exact ⟨by omega, by simpa only [PackedRect.orFastEq] using cover,
    by simpa only [kwColor, PackedRect.fastRectEq, PackedRect.packedClassEq] using coloring⟩

noncomputable def kwCheckMemoIn (table : (Nat × Nat × (Nat → List Nat))) (fuel i : Nat) : Bool :=
  match kwLookup table i with
  | none => false
  | some ws => kwForceWords ws (fun known => kwStateValid known && kwPruned fuel known)

noncomputable def kwCheckMemo (memo : (Nat → (Nat × Nat × (Nat → List Nat)))) (fuel i : Nat) : Bool :=
  kwCheckMemoIn (memo fuel) fuel i

theorem kwMemoSound {stock : List Nat} {memo : (Nat → (Nat × Nat × (Nat → List Nat)))} {fuel : Nat}
    (certified : treeBlock 0 (kwTableSize (memo fuel)) (kwCheckMemo memo fuel) = true) :
    ∀ (i : Nat) (ws : List Nat), kwLookup (memo fuel) i = some ws → ∀ k ≤ fuel,
      ¬ MonoPlan false 16777215 4095 stock k ws.toFinset := by
  intro i ws hm k cap plan
  have inside := kwLookupInside hm
  have checked := treeBlock_at certified (Nat.zero_le i) (by simpa using inside)
  simp only [kwCheckMemo, kwCheckMemoIn, hm, kwForceWordsEq, Bool.and_eq_true] at checked
  have ⟨card, cover, color⟩ := kwLocal (kwStateValidSpec checked.1).1 cap plan
  simp [kwPruned, card, cover, color] at checked

theorem kwClosedSound {stock : List Nat} {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))}
    (autos : ∀ f ∈ maps, KWAuto 4095 stock f)
    (stockMasked : ∀ w ∈ stock, Masked 16777215 w)
    {entries memo : (Nat × Nat × (Nat → List Nat))} {state : (Nat × List Nat × List (Nat × Nat × Nat))} {hint : Option Nat}
    (refutes : ∀ (i : Nat) (ws : List Nat), kwLookup entries i = some ws → ∀ k ≤ state.1,
      ¬ MonoPlan false 16777215 4095 stock k ws.toFinset)
    (refuteMemo : ∀ (i : Nat) (ws : List Nat), kwLookup memo i = some ws → ∀ k ≤ state.1,
      ¬ MonoPlan false 16777215 4095 stock k ws.toFinset)
    (closed : kwClosed maps entries memo state hint = true)
    (viable : MonoViable false 16777215 4095 stock state) : False := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨nd, masked, k, cap, plan⟩ := viable
  change k ≤ fuel at cap
  obtain ⟨card, cover, color⟩ := kwLocal nd cap plan
  simp only [kwClosed, card, decide_false, cover, color, Bool.not_true, Bool.false_or,
    Bool.or_false, Bool.and_eq_true] at closed
  rcases Bool.or_eq_true_iff.mp closed.2 with hz | refs
  · have h0 : k = 0 := by rw [beq_iff_eq] at hz; omega
    subst k
    have mem : 4095 ∈ ws.toFinset := by rw [plan.1]; simp
    have absent : 4095 ∉ ws := by simpa using closed.1
    exact absent (List.mem_toFinset.mp mem)
  · obtain ⟨key,i,lookup,equiv⟩ := kwReferenceSpec refs
    have possible : MonoPlan false 16777215 4095 stock k key.toFinset := by
      rcases equiv with rfl | ⟨f,hf,rfl⟩
      · exact plan
      · rw [imageWordsSet f ws (fun w hw => (autos f hf).2 w (masked w hw))]
        exact monoImage (autos f hf).1 stockMasked (fun w hw => masked w (List.mem_toFinset.mp hw)) plan
    rcases lookup with hi | hi
    · exact refutes i key hi k cap possible
    · exact refuteMemo i key hi k cap possible

theorem kwUnionBit (ws : List Nat) (i : Nat) :
    (PackedRect.orFast ws).testBit i = true ↔ ∃ w ∈ ws, (PackedRect.rectW' w).testBit i = true := by
  induction ws with
  | nil => simp [PackedRect.orFast]
  | cons w ws ih =>
    change (PackedRect.rectW' w ||| PackedRect.orFast ws).testBit i = true ↔ _
    simp only [Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨v,hv,ht⟩)
      · exact ⟨w, Or.inl rfl, h⟩
      · exact ⟨v, Or.inr hv, ht⟩
    · rintro ⟨v,rfl | hv, ht⟩
      · exact Or.inl ht
      · exact Or.inr ⟨v,hv,ht⟩

theorem kwRestBit (ws : List Nat) (x y : Nat) (i : Nat) :
    (kwCoverRest ws x y).testBit i = true ↔
      ∃ w ∈ ws, w ≠ x ∧ w ≠ y ∧ (PackedRect.rectW' w).testBit i = true := by
  induction ws with
  | nil => simp [kwCoverRest]
  | cons w ws ih =>
    change (if w == x || w == y then kwCoverRest ws x y
        else PackedRect.rectW' w ||| kwCoverRest ws x y).testBit i = true ↔ _
    by_cases hx : w = x <;> by_cases hy : w = y <;>
      simp only [hx, hy, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true, or_true, true_or,
        or_false, false_or, ↓reduceIte, Nat.testBit_or, ih, List.mem_cons]
    all_goals grind

theorem kwCoverChild {ws : List Nat} {x y w : Nat} {keep fuel : Nat}
    (nd : ws.Nodup) (xy : x ≠ y) (hx : x ∈ ws) (hy : y ∈ ws) :
    kwCoverAdd (kwCoverRest ws x y) x y w keep =
      PackedRect.orFast (kwMove fuel ws x y w keep).2.1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  unfold kwMove
  simp only [kwCoverAdd, kwUnionBit, insertWordMem, Bool.or_eq_true, Nat.testBit_or, kwRestBit]
  cases left : keep.testBit 0 <;> cases right : keep.testBit 1 <;>
    simp only [left, right, keepWord, Bool.false_eq_true, ite_true, ite_false, Nat.zero_testBit,
      or_false, false_or, nd.mem_erase_iff, (nd.erase x).mem_erase_iff] <;> grind

theorem insertWordLength (w : Nat) (ws : List Nat) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change (if w ≤ x then w :: x :: xs else x :: insertWord w xs).length = _
    split <;> simp [ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem kwChildLength {ws : List Nat} {x y w : Nat} {keep fuel : Nat}
    (xy : x ≠ y) (hx : x ∈ ws) (hy : y ∈ ws) :
    kwRetainedCount ws.length keep = (kwMove fuel ws x y w keep).2.1.length := by
  have hy' : y ∈ ws.erase x := (List.mem_erase_of_ne xy.symm).mpr hy
  have lb : 0 < (ws.erase x).length := List.length_pos_of_mem hy'
  rw [List.length_erase_of_mem hx] at lb
  change (ws.length + 1 - (if keep.testBit 0 then 0 else 1)) -
    (if keep.testBit 1 then 0 else 1) =
      (insertWord w (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws))).length
  simp only [insertWordLength]
  cases left : keep.testBit 0 <;> cases right : keep.testBit 1 <;>
    simp only [left, right, Bool.false_eq_true, ite_true, ite_false, keepWord,
      List.length_erase_of_mem hx, List.length_erase_of_mem hy, List.length_erase_of_mem hy',
      Nat.sub_zero] <;> omega

theorem kwChildFrontier {stock : List Nat} {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))}
    {next memo : (Nat × Nat × (Nat → List Nat))} {hints : Nat → Nat} {fuel a b op keep : Nat} {ws : List Nat} {child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (checked : kwCheckState false stock maps next memo fuel ws hints = true)
    (ab : a < b) (hb : b < ws.length) (hop : op < 2) (hk : keep < 4)
    (out : Nat) (outEq : out = if op == 0 then ws.getD a 0 &&& ws.getD b 0 else ws.getD a 0 ||| ws.getD b 0)
    (proper : properWord 16777215 out) (fresh : out ∉ ws) (new : out ∉ stock)
    (childFuel : child.1 = fuel - 1)
    (childWords : child.2.1 = (kwMove fuel ws (ws.getD a 0) (ws.getD b 0) out keep).2.1) :
    kwClosed maps next memo child (some (hints (gateToken a b op keep))) = true := by
  simp only [kwCheckState, kwForceWordsEq, Bool.and_eq_true, decide_eq_true_eq] at checked
  have nd := (kwStateValidSpec checked.1.1.1).1
  have pair := kwScanPairAt checked.2 ab hb
  have hv := pair
  simp only [Nat.zero_add] at hv
  rw [kwForceWordEq] at hv
  have opv := treeBlock_at hv (i := op) (Nat.zero_le _) (by omega)
  let x := ws.getD a 0
  let y := ws.getD b 0
  have hx : x ∈ ws := by
    simpa [x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a < ws.length by omega)]
      using List.getElem_mem (l := ws) (show a < ws.length by omega)
  have hy : y ∈ ws := by
    simpa [y, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb] using List.getElem_mem (l := ws) hb
  have xy : x ≠ y := by
    intro e
    simp [x,y,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb,List.getElem?_eq_getElem (show a < ws.length by omega)] at e
    exact (Nat.ne_of_lt ab) (nd.getElem_inj_iff.mp e)
  rw [← outEq, kwForceWordEq] at opv
  have ok := treeBlock_at (by
    simpa [proper.1, proper.2, fresh, new] using opv) (i := keep) (Nat.zero_le _) (by simpa using hk)
  have addEq (rest w keep : Nat) := kwCachedAddEq (Nat.lt_trans ab hb) hb rest w keep
  simp only [List.getD_eq_getElem?_getD] at addEq
  rw [kwCachedRestEq, addEq] at ok
  change (decide (kwRetainedCount ws.length keep > (fuel-1)+1) ||
    !PackedRect.covR (kwCoverAdd (kwCoverRest ws x y) x y out keep) ||
    kwAfterCover maps next memo (fuel-1) (kwMove fuel ws x y out keep).2.1
      (hints (gateToken a b op keep))) = true at ok
  rw [kwChildLength (w := out) (fuel := fuel) xy hx hy,
    kwCoverChild (fuel := fuel) nd xy hx hy, ← childWords] at ok
  rcases Bool.or_eq_true_iff.mp ok with quick | rest
  · rcases Bool.or_eq_true_iff.mp quick with card | cut
    · rcases child with ⟨f,words,history⟩
      have cap : f = fuel - 1 := childFuel
      subst f
      unfold kwClosed
      exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl card)))
    · rcases child with ⟨f,words,history⟩
      simp [kwClosed, cut]
  · rcases child with ⟨f,words,history⟩
    change f = fuel - 1 at childFuel
    change words = _ at childWords
    change kwAfterCover maps next memo (fuel-1) words (hints (gateToken a b op keep)) = true at rest
    unfold kwAfterCover at rest
    rcases Bool.or_eq_true_iff.mp rest with tooMany | closed
    · simp [kwClosed, childFuel, tooMany]
    · unfold kwClosed
      rw [childFuel]
      exact Bool.or_eq_true_iff.mpr (Or.inr closed)

theorem kwLevelSound {stock : List Nat} {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))}
    {levels memo : (Nat → (Nat × Nat × (Nat → List Nat)))} {hints : (Nat → Nat → Nat → Nat)} {budget : Nat}
    (autos : ∀ f ∈ maps, KWAuto 4095 stock f)
    (stockMasked : ∀ w ∈ stock, Masked 16777215 w)
    (certified : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (levels fuel))
      (kwCheckNode false stock maps levels memo hints fuel) = true)
    (certMemo : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (memo fuel)) (kwCheckMemo memo fuel) = true) :
    ∀ fuel ≤ budget, ∀ (i : Nat) (ws : List Nat), kwLookup (levels fuel) i = some ws →
      ∀ k ≤ fuel, ¬ MonoPlan false 16777215 4095 stock k ws.toFinset := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro bf i ws fromLevel k cap plan
    have inside := kwLookupInside fromLevel
    have checked := treeBlock_at (certified fuel bf) (Nat.zero_le i) (by simpa using inside)
    have ok : kwCheckState false stock maps (levels (fuel-1)) (memo (fuel-1)) fuel ws (hints fuel i) = true := by
      simpa only [kwCheckNode, kwCheckNodeIn, kwFastStateEq, kwForceWordsEq, fromLevel] using checked
    have components := ok
    simp only [kwCheckState, Bool.and_eq_true, decide_eq_true_eq] at components
    obtain ⟨nd, masked⟩ := kwStateValidSpec components.1.1.1
    have width := components.1.1.2
    have absent : 4095 ∉ ws := by simpa using components.1.2
    have v : MonoViable false 16777215 4095 stock (fuel, ws, []) := ⟨nd,masked,k,cap,plan⟩
    have fuelPos : 0 < fuel := by
      by_contra! empty
      have kz : k = 0 := by omega
      subst k
      exact absent (List.mem_toFinset.mp (by rw [plan.1]; simp))
    rcases monoProgress width v with hit | ⟨a,b,op,keep,child,ab,hb,hop,hk,eval,allow,hproper,hfresh,hnew,childWords,childFuel,childOK⟩
    · exact absent hit
    have childClosed := kwChildFrontier ok ab hb hop hk _ rfl hproper hfresh hnew childFuel childWords
    apply kwClosedSound autos stockMasked _ _ childClosed childOK
    · intro j ys found k' bound
      change child.1 = fuel - 1 at childFuel
      rw [childFuel] at bound
      exact ih (fuel-1) (by omega) (by omega) j ys found k' bound
    · intro j ys found k' bound
      change child.1 = fuel - 1 at childFuel
      rw [childFuel] at bound
      exact kwMemoSound (certMemo (fuel-1) (by omega)) j ys found k' bound

theorem lowerKW {roots stock : List Nat} {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))} {levels memo : (Nat → (Nat × Nat × (Nat → List Nat)))} {hints : (Nat → Nat → Nat → Nat)}
    {budget : Nat}
    (autos : ∀ f ∈ maps, KWAuto 4095 stock f)
    (stockMasked : ∀ w ∈ stock, Masked 16777215 w)
    (rootMasked : ∀ w ∈ roots, Masked 16777215 w)
    (stockNd : stock.Nodup) (stockSub : ∀ w ∈ stock, w ∈ roots)
    (cover : ∀ w ∈ roots, properWord 16777215 w → w ∈ stock)
    (rootCheck : kwCheckRoots stock maps (levels budget) (memo budget) budget = true)
    (certified : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (levels fuel))
      (kwCheckNode false stock maps levels memo hints fuel) = true)
    (certMemo : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (memo fuel)) (kwCheckMemo memo fuel) = true) :
    MonoLower 16777215 roots 4095 (budget + 1) := by
  intro values build hit
  by_contra! short
  obtain ⟨k,S,hk,plan,sub⟩ := extractMonoPlan stockSub rootMasked (monoAdmissible build) hit
    (by unfold properWord; decide : properWord 16777215 4095)
  have stockCovers : S ⊆ stock.toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr (cover w (sub w hw) (liveWordProper (monoPlanLive plan) w hw))
  obtain ⟨token, ht, eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr stockCovers] at eq
  have ok := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using ht)
  apply kwClosedSound (state := rootState stock budget token) (memo := memo budget) autos stockMasked
    (kwLevelSound autos stockMasked certified certMemo budget (Nat.le_refl _))
    (kwMemoSound (certMemo budget (Nat.le_refl _))) ok
  have sublist := rootWordSublist stock token
  refine ⟨sublist.nodup stockNd, fun w hw => stockMasked w (sublist.subset hw), k, ?_, ?_⟩
  · change k ≤ budget
    omega
  · change MonoPlan false 16777215 4095 stock k (rootWords stock token).toFinset
    rwa [eq]

theorem monoBuildsWeaken {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : MonoBuilds mask small values) :
    MonoBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨a,b,ha,hb,g⟩ := build.1
    refine ⟨⟨a,b,availableWeaken supply ha,availableWeaken supply hb,g⟩, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem monoBuildsIndex {mask : Nat} (bank values : List Nat)
    (legal : ∀ i, i < values.length →
      MonoGate mask (bank ++ values.take i) (values.getD i 0)) :
    MonoBuilds mask bank values := by
  induction values generalizing bank with
  | nil => trivial
  | cons v vs ih =>
    have first := legal 0 (by simp)
    have tail : ∀ i, i < vs.length →
        MonoGate mask ((bank ++ [v]) ++ vs.take i) (vs.getD i 0) := by
      intro i hi
      simpa [List.take_succ_cons, List.append_assoc] using legal (i + 1) (by simpa using hi)
    refine ⟨by simpa using first, monoBuildsWeaken ?_ (ih (bank ++ [v]) tail)⟩
    intro w mem
    exact Or.inr (Or.inr (by simpa [or_comm] using mem))

theorem monoPrefixLower (values : List (BitVec rows)) (baseCount : Nat)
    (goal : BitVec rows) (minimum : Nat)
    (h : MonoLower (fullMask rows) ((values.take baseCount).map BitVec.toNat) goal.toNat minimum)
    (cap : values.length - baseCount < minimum)
    (legal : ∀ i, baseCount ≤ i → i < values.length →
      MonoGate (fullMask rows) ((values.take i).map BitVec.toNat) (values.getD i 0).toNat) :
    goal ∉ values := by
  intro hit
  let bank := (values.take baseCount).map BitVec.toNat
  let vals := (values.drop baseCount).map BitVec.toNat
  have builds : MonoBuilds (fullMask rows) bank vals := by
    apply monoBuildsIndex
    intro i hi
    have hb : baseCount + i < values.length := by
      have hi' : i < values.length - baseCount := by simpa [vals] using hi
      omega
    have step := legal (baseCount + i) (Nat.le_add_right ..) hb
    have pool : bank ++ vals.take i = (values.take (baseCount + i)).map BitVec.toNat := by
      simp only [bank, vals, ← List.map_take, ← List.map_append]
      rw [List.take_add]
    have value : vals.getD i 0 = (values.getD (baseCount + i) 0).toNat := by
      have eq := List.getD_map (l := values.drop baseCount) (f := BitVec.toNat) (n := i) (d := (0 : BitVec rows))
      simpa [vals, List.getD_eq_getElem?_getD, List.getElem?_drop] using eq
    rw [pool, value]
    exact step
  apply Nat.not_le_of_lt cap
  have av : AvailableWord (fullMask rows) (vals ++ bank) goal.toNat := by
    have hm : goal.toNat ∈ bank ++ vals := by
      have all : bank ++ vals = values.map BitVec.toNat := by simp [bank, vals, ← List.map_append]
      rw [all]
      exact List.mem_map_of_mem hit
    exact Or.inr (Or.inr (by simpa [List.mem_append, or_comm] using hm))
  simpa [vals] using h vals builds av

theorem monoIndexedConst {bank : List (BitVec rows)} {w : BitVec rows}
    (eq : w = BitVec.allOnes rows) :
    MonoGate (fullMask rows) (bank.map BitVec.toNat) w.toNat := by
  exact ⟨fullMask rows, 0, Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (by simp [eq, fullMask])⟩

theorem monoIndexedPair {bank : List (BitVec rows)} {w a b : BitVec rows}
    (ha : a ∈ bank) (hb : b ∈ bank) (gate : w = a &&& b ∨ w = a ||| b) :
    MonoGate (fullMask rows) (bank.map BitVec.toNat) w.toNat := by
  refine ⟨a.toNat, b.toNat, Or.inr (Or.inr (List.mem_map_of_mem ha)),
    Or.inr (Or.inr (List.mem_map_of_mem hb)), ?_⟩
  rcases gate with rfl | rfl
  · exact Or.inl (BitVec.toNat_and ..)
  · exact Or.inr (BitVec.toNat_or ..)

def repGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | _ => 0

def repStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [repGateVal bank g]

theorem repGetDBit {rows : Nat} (bank : List (BitVec rows)) (i k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem repAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem repOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem repGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (repGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl
  · simp only [repGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, repAndBit, List.map_map]
    congr 1; apply List.map_congr_left; intro k _; exact repGetDBit bank i.val k
  · simp only [repGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, repOrBit, List.map_map]
    congr 1; apply List.map_congr_left; intro k _; exact repGetDBit bank i.val k

theorem repFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hmon : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl repStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (repStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [repStep, List.map_append, List.map_cons, List.map_nil,
        repGateBit bank i g (hmon g List.mem_cons_self).1]
    rw [ih (repStep bank g) (fun g' hg' => hmon g' (List.mem_cons_of_mem _ hg')), hstep]

theorem repMonoOfAv {mask : Nat} {bank : List Nat} {w : Nat}
    (av : AvailableWord mask bank w) : MonoGate mask bank w :=
  ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem repGateMono {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    MonoGate (fullMask rows) (bank.map BitVec.toNat) (repGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl
  · cases ins with
    | nil => exact repMonoOfAv (by simpa [repGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact repMonoOfAv (by simpa [repGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [repGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact repMonoOfAv (by simpa [repGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact repMonoOfAv (by simpa [repGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [repGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen

theorem repMonoBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hmon : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ MonoBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl repStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := repGateVal bank g
    have hg := hmon g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (repStep bank g) (fun g' hg' => hmon g' (List.mem_cons_of_mem _ hg'))
    have eq : (repStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [repStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨repGateMono bank g hg.1 hg.2, monoBuildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m

theorem repLowerOnRows {n m q : Nat} (rows : Fin q → Fin n × Fin m)
    (raw : List (BitVec q)) (goal : BitVec q) (minimum : Nat)
    (A : Fin n → Fin m → Bool)
    (inputs : ∀ i : Fin q, raw.map (fun w => w.getLsbD i.val) =
      PEqualNP.Represents.oneEach (rows i).1 (rows i).2)
    (output : ∀ i : Fin q, goal.getLsbD i.val = A (rows i).1 (rows i).2)
    (lower : MonoLower (fullMask q) (raw.map BitVec.toNat) goal.toNat minimum)
    (k : Nat) (h : PEqualNP.Represents.RepSizeAtMost A k) : minimum ≤ k := by
  obtain ⟨C, monotone, size, represents⟩ := h
  obtain ⟨values, length, builds, subset⟩ := repMonoBuilds raw C.gates monotone
  let bank := C.gates.foldl repStep raw
  have equal : bank.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let i : Fin q := ⟨j, hj⟩
    have hbits := repFoldBits raw i C.gates monotone
    have eval : (C.wires (PEqualNP.Represents.oneEach (rows i).1 (rows i).2)).getD C.output false =
        A (rows i).1 (rows i).2 := represents _ _
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun l => w.getD l false)])
      (PEqualNP.Represents.oneEach (rows i).1 (rows i).2)).getD C.output false = _ at eval
    rw [← inputs i, ← hbits] at eval
    change (bank.getD C.output 0).getLsbD i.val = goal.getLsbD i.val
    rw [output i, ← eval, ← repGetDBit]
  have available : AvailableWord (fullMask q) (values ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← equal, List.getD_eq_getElem?_getD]
    cases member : bank[C.output]? with
    | none => exact Or.inl rfl
    | some w => exact Or.inr (Or.inr (subset w (List.mem_of_getElem? member)))
  have bound := lower values builds available
  have gateCount : C.gates.length ≤ k := size
  omega

def c0b0Stock : List Nat := [57488, 71697, 557632, 589866, 1183812, 3154952, 4456582, 6293761, 8536352, 8652288]

def c0b0Map0Rows (i : Fin 24) : Fin 24 := ([11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] : List (Fin 24)).getD i.val 0

def c0b0Map0 : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)) := ([([(0xfff7fe, 0), (0x1, 11)], [(0x800, 11)])], c0b0Map0Rows)

def c0b0Map1Rows (i : Fin 24) : Fin 24 := ([11, 1, 3, 2, 8, 7, 10, 5, 4, 9, 6, 0, 21, 17, 14, 23, 22, 13, 19, 18, 20, 12, 16, 15] : List (Fin 24)).getD i.val 0

def c0b0Map1 : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)) := ([([(0x104202, 0), (0x40004, 1), (0x20, 2), (0x2050, 4), (0x10000, 6), (0x8000, 8), (0x1000, 9), (0x1, 11)], [(0x80008, 1), (0x80, 2), (0x20500, 4), (0x400000, 6), (0x800000, 8), (0x200000, 9), (0x800, 11)])], c0b0Map1Rows)

def c0b0Maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)) := [c0b0Map0, c0b0Map1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Autos : ∀ f ∈ c0b0Maps, KWAuto 4095 c0b0Stock f := by
  simp only [c0b0Maps, List.mem_cons, List.not_mem_nil, or_false]
  intro f h
  rcases h with rfl | rfl
  · change MonoAuto 4095 c0b0Stock c0b0Map0Rows ∧ _
    refine ⟨by unfold MonoAuto Function.Surjective; decide +kernel, ?_⟩
    intro w h
    exact wordMoveAgreement (by unfold Masked; decide +kernel) (by decide +kernel) h
  · change MonoAuto 4095 c0b0Stock c0b0Map1Rows ∧ _
    refine ⟨by unfold MonoAuto Function.Surjective; decide +kernel, ?_⟩
    intro w h
    exact wordMoveAgreement (by unfold Masked; decide +kernel) (by decide +kernel) h

def c0b0Dictionary : Nat := 0xfadb65f66f29f66daff667aef659e7f636cef61fc7f53f19f42f09f4268ef26d29f25965eecf61ed9f51ec8f41eacb61e6e9b7e64f21e649a7e51f11e4ef97e40f87e40f01e24921d651e6d616c6cd86eecd06aecc86c6c647a6c641a6c51e97c4e696c40e87c40686b66728b53e19b4e698b42608b2f5fcb2e5b8b2756cb265289bd36e9b516e9ad364975f75971e5596576496164493597592f1f4925b659259659253649251648fc76a8f5f3b8f472a8ec7608d9e518d866a8d1e3b8d062a8c86408bf9bb8be1ba8bc36a8b593b8b412a8ae3f08ac360875f3186e7b0864f2186472085fe91851e1184e690840e0184060083f9b183593182e9b182e3b082e1b0824b218249218247208243208241208010007b9b557a9b4579af6b793d3b792d2b78efd978af497719d77619c774e49e742d8f74248e731955723d4d721945713d1970ed99702f09702d096d8bef6d19bf6d09af6c8bc7699b51698b6b69193b69092b68ebd1688b4165199764e997640b8764098761191160e991600b41600b016009015718d75610c64d82ee4d18bf4d00ae4c82c645189744e096440a874409874408874406864402864400864000003bb66e3b346e3ab64c39e4ba39a66a393c3b39242a38e6d838a648333c5d32f4dc323c4d32364c32344c31fc99313c1930e498302e09302d09302c093026083024082080001b9a551b926e1b187f1b106e1a924413f8d5131a5513185512f0d412184512124412104410400010000009f8bb09e2fa09e0ba099a7b099a5109826a09183b09082b09026a09022a09002a08e2d0088b41088a4108824008000004000001f891011e11011a1101181101000000ea9100e89100e29000e090008000004000002000001000000b41000a01000841000811000805000803000801000240000220000210000202000200000140000090000060000050000048000044000040000030000020000018000010000004000002

def c0b0LevelsRead13 (i : Nat) : List Nat :=
  unpackKW c0b0Dictionary 8 10 (unpack 0x1e23292d3a475e6c939d 80 (i - 0))

def c0b0LevelsAt13 : (Nat × Nat × (Nat → List Nat)) := (1, 10, c0b0LevelsRead13)

def c0b0LevelsRead12 (i : Nat) : List Nat :=
  if Nat.ble i 23 then
    unpackKW c0b0Dictionary 8 11 (unpack 0x1e23292d3a475e6ca200001e23292d3a475e6c9db6001e23292d3a475e6c9da2001e23292d3a475e6c93cb001e23292d3a475e6c939dad1e23292d3a475e6c939d9f1e23292d3a475e6c75939d1e23292d3a475e6c70939d1e23292d3a475e6c6f939d1e23292d3a475e676c939d1e23292d3a475e666c939d1e23292d3a475e656c939d1e23292d3a475e646c939d1e23292d3a47565e6c939d1e23292d3a47545e6c939d1e23292d3a474d5e6c939d1e23292d3a474c5e6c939d1e23292d3a42475e6c939d1e23292d3a3d475e6c939d1e23292d353a475e6c939d1e23292d323a475e6c939d1e23292d313a475e6c939d131e23292d3a475e6c939d0e1e23292d3a475e6c939d 88 (i - 0))
  else
    unpackKW c0b0Dictionary 8 11 (unpack 0x23292d3a475e6c989d00001e232d3a475e75939d00001e23292d4f5e6c939d00001e23292d475e6c9db600001e23292d3a5e7f939d00001e23292d3a5e6c7f939d001e23292d3a4c5e6c939d001e23292d3a4771939d00001e23292d3a476c93cb00001e23292d3a476c939dcb001e23292d3a476c71939d001e23292d3a475e71939d00 88 (i - 24))

def c0b0LevelsAt12 : (Nat × Nat × (Nat → List Nat)) := (36, 11, c0b0LevelsRead12)

def c0b0LevelsRead11 (i : Nat) : List Nat :=
  if Nat.ble i 71 then
    if Nat.ble i 23 then
      unpackKW c0b0Dictionary 8 10 (unpack 0x1e23292d3a475e6c969d1e23292d3a475e6c949d1e23292d3a475e6c939e1e23292d3a475e6c86a21e23292d3a475e6a6ca21e23292d3a475e676ca21e23292d3a475e666ca21e23292d3a475e656ca21e23292d3a475e646ca21e23292d3a475671939d1e23292d3a475471939d1e23292d3a474c71939d1e23292d3a3d5e7f939d1e23292d3a3d475e6ca21e23292d35475e6c9db61e23292d32475e6c9db6161e292d3a475e6c939d131e292d3a475e70939d131e23292d4f5e6c939d131e23292d3a476c93cb121e232d3a475e6c939d0e23292d3a475e6c989d0e1e232d3a475e6c93ad0e1e23292d3a4771939d 80 (i - 0))
    else
      if Nat.ble i 47 then
        unpackKW c0b0Dictionary 8 10 (unpack 0x1e23292d3a476c93cbd81e23292d3a476c93cbd41e23292d3a476c93cbd21e23292d3a476c93cbd11e23292d3a476c93cbd01e23292d3a476c93cbce1e23292d3a476c93cbcd1e23292d3a476c93c3cb1e23292d3a476c93b6cb1e23292d3a476c93a8cb1e23292d3a476c939bcb1e23292d3a476c8393cb1e23292d3a476c7593cb1e23292d3a476c7193cb1e23292d3a476c7093cb1e23292d3a476c6f93cb1e23292d3a475e6d939d1e23292d3a475e6ca2d01e23292d3a475e6ca2cb1e23292d3a475e6ca2ca1e23292d3a475e6ca2bd1e23292d3a475e6ca2b31e23292d3a475e6ca2a51e23292d3a475e6ca2a4 80 (i - 24))
      else
        unpackKW c0b0Dictionary 8 10 (unpack 0x1e23292d3a5e667f939d1e23292d3a5e657f939d1e23292d3a5e647f939d1e23292d3a4c71939d001e23292d3a495e6c939d1e23292d3a485e6c939d1e23292d3a477193cb001e23292d3a4771939ddb1e23292d3a4771939dd81e23292d3a4771939dcb1e23292d3a4771939dc31e23292d3a4771939dbc1e23292d3a4771939dad1e23292d3a4771939da01e23292d3a4771939d9f1e23292d3a477189939d1e23292d3a477187939d1e23292d3a47717c939d1e23292d3a47717b939d1e23292d3a477174939d1e23292d3a477173939d1e23292d3a476cb6cb001e23292d3a476ca2cb001e23292d3a476c93cbe4 80 (i - 48))
  else
    if Nat.ble i 119 then
      if Nat.ble i 95 then
        unpackKW c0b0Dictionary 8 10 (unpack 0x1e23292d475e6c9db6c11e23292d475e6c9db6bd1e23292d475e6c9db6bb1e23292d475e6c9db6ba1e23292d475e6c9da0b61e23292d475e6c9d9fb61e23292d475e6c869db61e23292d475e6c719db61e23292d475e676c9db61e23292d474d5e6c9db61e23292d474c5e6c9db61e23292d42475e6c9db61e23292d3a717f939d001e23292d3a5e7fa200001e23292d3a5e7f939de31e23292d3a5e7f939dcf1e23292d3a5e7f8d939d1e23292d3a5e7f8b939d1e23292d3a5e7f87939d1e23292d3a5e7f84939d1e23292d3a5e7f81939d1e23292d3a5e717f939d1e23292d3a5e6a7f939d1e23292d3a5e677f939d 80 (i - 72))
      else
        unpackKW c0b0Dictionary 8 10 (unpack 0x1e232d3a475e75939dcf1e232d3a475e7586939d1e232d3a475e757b939d1e232d3a475e7579939d1e232d3a475e6775939d1e232d3a42475e75939d1e232d353a475e75939d1e232d32475e6c9db6001e232932475e6c9db6001e23292d5e7f939db6001e23292d5e6c7f9db6001e23292d4f6c93cb00001e23292d4f5e6c70939d1e23292d4f5e6c6f939d1e23292d4f535e6c939d1e23292d4f525e6c939d1e23292d4c5e6c9db6001e23292d47719db600001e23292d476c719db6001e23292d475e719db6001e23292d475e6cb6cb001e23292d475e6c9db6d51e23292d475e6c9db6cf1e23292d475e6c9db6c4 80 (i - 96))
    else
      if Nat.ble i 143 then
        unpackKW c0b0Dictionary 8 10 (unpack 0x23292d3a475e6c989dad23292d3a475e6c989da423292d3a47545e6c989d23292d3a474c5e6ca20023292c2d475e6c9db6001e2d3a475e7593a000001e29313a4771939d00001e29313a475e6ca200001e292d475e6ca0b600001e292d3e4771939d00001e292d3e475e6ca200001e292d3a5e7f93a000001e292d3a475e6ca0b6001e292d31475e6c9db6001e2332475e6c9db600001e23323a5e7f939d00001e23323a4771939d00001e23323a476c93cb00001e23323a475e6ca200001e232d475e759db600001e232d475e75939db6001e232d3a4c5e75939d001e232d3a475e75a200001e232d3a475e759db600 80 (i - 120))
      else
        unpackKW c0b0Dictionary 8 10 (unpack 0x23292d4c5e6c9db6000023292d3a4c5e6c9db60023292d3a4771989d000023292d3a475e6c989dba 80 (i - 144))

def c0b0LevelsAt11 : (Nat × Nat × (Nat → List Nat)) := (148, 10, c0b0LevelsRead11)

def c0b0LevelsRead10 (i : Nat) : List Nat :=
  if Nat.ble i 119 then
    if Nat.ble i 47 then
      if Nat.ble i 23 then
        unpackKW c0b0Dictionary 8 10 (unpack 0x1e23292d3a47666ca2d01e23292d3a47656ca2d01e23292d3a475e6ccad01e23292d3a475e6cbdd01e23292d3a475e6cb3d01e23292d3a475e6ca5d01e23292d3a475e6ca4bd1e23292d3a475e6ca2ea1e23292d3a3d5e7fa200181e2d3a475e7593a000161e323a475e6c939d00161e292d4f5e6c939d00161e292d3a476c93cb00131e292d4f5e70939d00131e23323a476c93cb00131e23323a475e79939d131e23292d4f6c93cb0012232d3a475e6c989d00121e313a475e6c939d00121e232d3a4771939d000e232d3a475e6c98ad000e23292d3a4771989d000e1e29313a4771939d000e1e232d3a47717b939d 80 (i - 0))
      else
        unpackKW c0b0Dictionary 8 10 (unpack 0x1e23292d3a4771939fd81e23292d3a4771939deb1e23292d3a4771939de71e23292d3a4771939dd91e23292d3a477093cbd81e23292d3a476f93cbd81e23292d3a476cc3cbd01e23292d3a476cb6cbd01e23292d3a476ca8cbd01e23292d3a476c9bcbd01e23292d3a476c96cb001e23292d3a476c93d4d81e23292d3a476c93d1d81e23292d3a476c93d0e41e23292d3a476c93d0d21e23292d3a476c93d0d11e23292d3a476c93ced81e23292d3a476c93ced01e23292d3a476c93cdd81e23292d3a476c93cbea1e23292d3a476c93cbe71e23292d3a476c93cbd91e23292d3a476c86a2d01e23292d3a47676ca2d0 80 (i - 24))
    else
      if Nat.ble i 71 then
        unpackKW c0b0Dictionary 8 10 (unpack 0x1e23292d3a5e7f81a2001e23292d3a5e6a7fa2001e23292d3a5e667fa2001e23292d3a5e657fa2001e23292d3a5e647fa2001e23292d3a567187939d1e23292d3a547187939d1e23292d3a4c7187939d1e23292d3a496c93cb001e23292d3a4871939d001e23292d3a4789939dd81e23292d3a4787939ddb1e23292d3a478393cbd81e23292d3a477c87939d1e23292d3a477b939dd81e23292d3a477b87939d1e23292d3a477593cbd81e23292d3a4774939dd81e23292d3a477487939d1e23292d3a4773939dd81e23292d3a4771949d001e23292d3a477193bcd81e23292d3a477193add81e23292d3a477193a0d8 80 (i - 48))
      else
        if Nat.ble i 95 then
          unpackKW c0b0Dictionary 8 10 (unpack 0x1e23292d476c71b6cb001e23292d474c719db6001e23292d3d5e7f84939d1e23292d3d475e6ca2bd1e23292d3c476c93cb001e23292d3b4771939d001e23292d3a7f87939dcf1e23292d3a7187939dc31e23292d3a677f87939d1e23292d3a667f87939d1e23292d3a657f87939d1e23292d3a5e87939de31e23292d3a5e878d939d1e23292d3a5e878b939d1e23292d3a5e8187939d1e23292d3a5e8184939d1e23292d3a5e7fa2d0001e23292d3a5e7fa2bd001e23292d3a5e7fa2a5001e23292d3a5e7fa2a4001e23292d3a5e7f939deb1e23292d3a5e7f8ba2001e23292d3a5e7f87a2001e23292d3a5e7f84a200 80 (i - 72))
        else
          unpackKW c0b0Dictionary 8 10 (unpack 0x1e232d35475e759db6001e232a2d3a476c93cb001e23292d717f9db600001e23292d5e717f9db6001e23292d5e6c869db6c41e23292d525e6c84939d1e23292d4f6c93cbd8001e23292d4f6c93cbd0001e23292d4f6c93c4cb001e23292d4f6c939bcb001e23292d4f6c8493cb001e23292d4f6c7093cb001e23292d4f6c6f93cb001e23292d4f5e6f84939d1e23292d4f5e6c9b9dc41e23292d4f5e6c969d001e23292d4f5e6c939e001e23292d4f536c93cb001e23292d4f526c93cb001e23292d4771b6cb00001e23292d47719db6d8001e23292d47719da0b6001e23292d47719d9fb6001e23292d4771879db600 80 (i - 96))
  else
    if Nat.ble i 191 then
      if Nat.ble i 143 then
        unpackKW c0b0Dictionary 8 10 (unpack 0x1e2332343a475e6ca2001e232d4c5e759db600001e232d475e759db6d5001e232d475e759db6cf001e232d475e759db6c4001e232d475e759db6c1001e232d475e759db6ba001e232d475e75869db6001e232d475e757b9db6001e232d475e757b939db61e232d475e75799db6001e232d475e67759db6001e232d42475e759db6001e232d3a5e667f8b939d1e232d3a485e6c93ad001e232d3a47757b939dcf1e232d3a475e797b939d1e232d3a475e75a2d0001e232d3a475e75a2a4001e232d3a475e7586a2001e232d3a475e757e939d1e232d3a475e75799db61e232d3a475e6775a2001e232d3a4754717b939d 80 (i - 120))
      else
        if Nat.ble i 167 then
          unpackKW c0b0Dictionary 8 10 (unpack 0x1e23323a5e7fa20000001e23323a5e7f87939d001e23323a5e7f84939d001e23323a5e647f939d001e23323a4771939dd8001e23323a4771939da0001e23323a477187939d001e23323a476c7093cb001e23323a476c6f93cb001e23323a475e6f79939d1e23323a475e6ca2d0001e23323a475e6ca2a5001e23323a475e6c969d001e23323a475e646ca2001e23323a474c71939d001e23323a3d5e7f939d001e23323a3d475e6ca2001e233236475e6c9db6001e2332363a4771939d001e2332363a476c93cb001e233234475e6c9db6001e2332343a5e7f939d001e2332343a4771939d001e2332343a476c93cb00 80 (i - 144))
        else
          unpackKW c0b0Dictionary 8 10 (unpack 0x1e292d475e6c86a0b6001e292d475e676ca0b6001e292d42475e6ca0b6001e292d3e4771939dd8001e292d3e4771939dc3001e292d3e4771939dbe001e292d3e475e6c9dbbc31e292d3e475e676ca2001e292d3e475671939d001e292d3e434771939d001e292d3a5e7f93a0cf001e292d3a5e7f8793a0001e292d3a5e7f8493a0001e292d3a5e677f93a0001e292d3a475e70969d001e292d3a475e656ca2a51e292d35475e6ca0b6001e24292d3a4771939d001e233a42475e7579939d1e23324f6c93cb0000001e233247719db60000001e2332475e6c9da0b6001e2332474d5e6c9db6001e2332474c5e6c9db600 80 (i - 168))
    else
      if Nat.ble i 215 then
        unpackKW c0b0Dictionary 8 10 (unpack 0x1e2d3a475e677593a0001e2d3a42475e7593a0001e2d353a475e7593a0001e29313a5e7fa20000001e29313a4771939dad001e29313a475e6ca2d0001e29313a475e6ca2a4001e29313a475e6c949d001e29313a475e6a6ca2001e29313a475471939d001e29313a434771939d001e29313a3d475e6ca2001e2931343a4771939d001e2931343a475e6ca2001e293132475e6c9db6001e292d4c5e6ca0b600001e292d475e6ca0b6d5001e292d475e6ca0b6cf001e292d475e6ca0b6ce001e292d475e6ca0b6c4001e292d475e6ca0b6c1001e292d475e6ca0b6bf001e292d475e6ca0b6ba001e292d475e6ca0afb600 80 (i - 192))
      else
        if Nat.ble i 239 then
          unpackKW c0b0Dictionary 8 10 (unpack 0x23292d3a4c5e6ca2cb0023292d3a485e6c989d0023292d3a4771989dd80023292d3a4771989dc50023292d3a4771989dbc0023292d3a4771989dba0023292d3a4771989dad0023292d3a4771989da70023292d3a4771989da40023292d3a477187989d0023292d3a475e6d989d0023292d3a475e6c9da4ba23292d3a475e6c98a4bc23292d3a475471989d0023292d3a3d475e6ca2a423292d354c5e6c9db60023292d35475e6c9db6ba1e3132475e6c9db600001e2d475e75a0b60000001e2d3e475e75a20000001e2d3a4c5e7593a000001e2d3a475e75a0b600001e2d3a475e757b93a0001e2d3a475e757993a000 80 (i - 216))
        else
          unpackKW c0b0Dictionary 8 10 (unpack 0x29313a4771989d000000232d4c5e759db6000000232d474c5e759db60000232d3a4c5e759db6000023292d4c5e6c9db6c60023292d4c5e6c9db6ba0023292d4c5e6c889db60023292d4c5e676c9db60023292d4c595e6c9db60023292d4c525e6c9db60023292d424c5e6c9db60023292d3a545e6c989dc523292d3a4c6ca2cb0000 80 (i - 240))

def c0b0LevelsAt10 : (Nat × Nat × (Nat → List Nat)) := (253, 10, c0b0LevelsRead10)

def c0b0LevelsRead9 (i : Nat) : List Nat :=
  if Nat.ble i 95 then
    if Nat.ble i 47 then
      if Nat.ble i 23 then
        unpackKW c0b0Dictionary 8 10 (unpack 0x1e23292d3a5e878ba2001e23292d3a5e8187a2001e23292d3a5e8184a2001e23292d3a5e7fbdd0001e23292d3a5e7fa5d0001e23292d3a5e7fa4bd00181e2d475e75a0b60000181e2d3a475e7593ce00181e2d3a475e7593af00181e2d3a475e677593a01632363a475e6c939d0016292d4f525e6c939d00161e324f5e6c939d0000161e323a476c93cb0000161e323a475e79939d00161e292d4f6c93cb0000131e23324f6c93cb000012313a475e6c989d000012232d475e6c989dba0012232d3a4771989d0000121e3143475e6c939d00121e313a4771939d0000121e313a475e6c93af000e29313a4771989d0000 80 (i - 0))
      else
        unpackKW c0b0Dictionary 8 10 (unpack 0x1e232d3a48717b939d001e232d3a477586a2d0001e232d3a47717b949d001e232d3a476775a2d0001e232a2d4f6c93cb00001e23292d536c93c4cb001e23292d526c8493cb001e23292d4f7093cbd8001e23292d4f6f93cbd8001e23292d4f6f8493cb001e23292d4f6cc4cbd0001e23292d4f6c9bcbd0001e23292d4f6c9bc4cb001e23292d4f6c96cb00001e23292d4f536c93cbd01e23292d4c71879db6001e23292d4771a0b6d8001e23292d47719fb6d8001e23292d3d5e7fa2bd001e23292d3d5e7f84a2001e23292d3a667fa2d0001e23292d3a667f87a2001e23292d3a657fa2d0001e23292d3a657f87a200 80 (i - 24))
    else
      if Nat.ble i 71 then
        unpackKW c0b0Dictionary 8 10 (unpack 0x1e23323a475e6ca5d0001e23323a3d5e7fa200001e2332364f6c93cb00001e23323647719db600001e2332363a4771939dd81e2332363a477187939d1e2332344f6c93cb00001e23323447719db600001e2332343a5e7fa200001e2332343a5e7f87939d1e2332343a4771939dd81e2332343a477187939d1e2332343a476c93cbd81e2332343a476c93cbd01e2332343a475e6ca2d01e232d5e75869db6c4001e232d47757b9db6d5001e232d47757b9db6cf001e232d475e797b9db6001e232d475e757e9db6001e232d3b47717b939d001e232d3a66878b939d001e232d3a5e667f8ba2001e232d3a547b87939d00 80 (i - 48))
      else
        unpackKW c0b0Dictionary 8 10 (unpack 0x1e23324f5e6c9b9dc4001e23324f5e6c969d00001e23324f536c93cb00001e23324f526c93cb00001e233247719db6d800001e233247719da0b600001e23324771879db600001e2332474c719db600001e23323d5e7f84939d001e23323c475e79939d001e23323a5e7fa2d000001e23323a5e7fa2a500001e23323a5e7f87a200001e23323a5e7f84a200001e23323a5e647fa200001e23323a4c7187939d001e23323a496c93cb00001e23323a477193a0d8001e23323a477093cbd8001e23323a476f93cbd8001e23323a476c9bcbd0001e23323a476c96cb00001e23323a475e79969d001e23323a475e79939e00 80 (i - 72))
  else
    if Nat.ble i 143 then
      if Nat.ble i 119 then
        unpackKW c0b0Dictionary 8 10 (unpack 0x1e2931343a5e7fa200001e2931343a4771939dd81e2931343a477187939d1e2931343a475e6ca2d01e292d5e6c86a0b6c4001e292d535e6c9dbbc3001e292d535e6c9b9dc4001e292d4f5e70969d00001e292d475e676ca0b6bf1e292d434771939dbe001e292d3e477193bed8001e292d3e434771939dd81e292d3a7f8793a0cf001e292d3a677f8793a0001e292d3a5e657fa2a5001e292d3a476c9bced0001e292d3a476c96cbce001e292d3a47656ca5d0001e242d3a47717b939d001e23475e75799db6c1001e2342475e75799db6001e23324f6c7093cb00001e23324f6c6f93cb00001e23324f5e6f84939d00 80 (i - 96))
      else
        unpackKW c0b0Dictionary 8 10 (unpack 0x1e2d3a4b5e7593a000001e2d3a47758693a0ce001e2d3a47757b93a0cf001e2d3a47757b93a0ce001e2d3a475e7597a000001e2d3a475e7593afce001e2d3a475e757e93a0001e2d3a475e757b93a0af1e2d3a475e7579a0b6001e2d3a475e757993a0ce1e2d35475e75a0b600001e29313a5e7fa2d000001e29313a5e7fa2a400001e29313a5e7f8ba200001e29313a5e7f87a200001e29313a5e6a7fa200001e29313a547187939d001e29313a4871939d00001e29313a477593cbd8001e29313a4771949d00001e29313a477193bcd8001e29313a477193add8001e29313a476cb6cbd0001e29313a3d5e7fa20000 80 (i - 120))
    else
      if Nat.ble i 167 then
        unpackKW c0b0Dictionary 8 10 (unpack 0x23292d3a477198add80023292d3a477198a4bc0023292d3a477187989da723292d3a3d5e7fa2a40023292d3a3d5e7f81a2001e3234475e6c9da0b6001e3234474d5e6c9db6001e32343a475e6ca2a5001e2d4c5e75a0b60000001e2d475e75a0b6d500001e2d475e75a0b6cf00001e2d475e75a0b6ce00001e2d475e75a0b6c400001e2d475e75a0b6c100001e2d475e75a0b6bf00001e2d475e75a0b6ba00001e2d475e75a0afb600001e2d475e7586a0b600001e2d475e757ba0b600001e2d475e7579a0b600001e2d475e6775a0b600001e2d42475e75a0b600001e2d3e475e6775a200001e2d3a4c5e7593a0af00 80 (i - 144))
      else
        if Nat.ble i 191 then
          unpackKW c0b0Dictionary 8 10 (unpack 0x232d4c5e67759db60000232d4c595e759db60000232d4c525e759db60000232d424c5e759db60000232d3a4c5e759dc5cf00232d3a485e6c98ad0000232d3a475471989da700232d354c5e759db60000232d35475e759db6ba00232c2d3a47719da7c30023292d4c5e6c9dc6d50023292d4c5e6c9dc1c60023292d4771989dbabc0023292d475e6ca4babc0023292d3d475e6ca4bd0023292d3b4771989d000023292d3a7187989dc50023292d3a5471989dc50023292d3a547187989d0023292d3a4c6cb6cbd00023292d3a4871989d000023292d3a47719da7c50023292d3a47719da4ba0023292d3a477198bcd800 80 (i - 168))
        else
          unpackKW c0b0Dictionary 8 10 (unpack 0x2d4c5e75a0b6000000002d3a4c5e75a0b600000029313a4771989dba000029313a4771989dad000029313a4771989da4000029313a475471989d000029313a434771989d00002931343a4771989d000024292d3a4771989d0000232d4c5e759db6d50000232d4c5e759db6cf0000232d4c5e759db6c60000232d4c5e759db6c50000232d4c5e759db6c40000232d4c5e759db6c10000232d4c5e759db6ba0000232d4c5e758c9db60000232d4c5e75889db60000232d4c5e75869db60000232d4c5e757b9db60000232d4c5e75799db60000 80 (i - 192))

def c0b0LevelsAt9 : (Nat × Nat × (Nat → List Nat)) := (213, 10, c0b0LevelsRead9)

def c0b0LevelsRead8 (i : Nat) : List Nat :=
  if Nat.ble i 47 then
    if Nat.ble i 23 then
      unpackKW c0b0Dictionary 8 9 (unpack 0x1e2332344f6c93cbd81e2332344f6c93cbd01e23323447719db6d81e2332344771879db61e2332343a5e7fa2d01e2332343a5e7f87a21e232d3a66878ba200191e2d475ea0b60000182d4c5e75a0b60000181e2d475e7ba0b600181e2d475e79a0b600181e2d475e6775a0b616363a475e79939d0016324f525e6c939d001632364f5e6c939d001632363a476c93cb0016292d4f526c93cb00161e324f6c93cb00001231475e6c989dba00123143475e6c989d0012313a4771989d000012232d4771989dba00121e43475e6c93af00121e31434771939d00 72 (i - 0))
    else
      unpackKW c0b0Dictionary 8 9 (unpack 0x1e2d3a475e7b97a0001e2d3a475e7997a0001e2d3a475e7597ce001e2d3a475e7597af001e2d3a475e677597a01e29313a5e878ba2001e2931343a5e7fa2d01e2931343a5e7f87a21e292d3a657fa5d0001e2332526c8493cb001e23324f7093cbd8001e23324f6f93cbd8001e23324f6f8493cb001e23324f6cc4cbd0001e23324f6c9bcbd0001e23324f6c9bc4cb001e23324f6c96cb00001e23324c71879db6001e23324771a0b6d8001e23323d5e7f84a2001e23323a5e7fa5d0001e2332364f6c8493cb1e23323647719db6d81e2332364771879db6 72 (i - 24))
  else
    if Nat.ble i 71 then
      unpackKW c0b0Dictionary 8 9 (unpack 0x232d4c5e67758c9db623292d4771a4babc00212d475e75a0b600001e475e7579a0b6c1001e42475e7579a0b6001e32535e6c9b9dc4001e323447719da0b6001e32343a5e7fa2a5001e31343a5e7f8ba2001e2d5e7586a0b6c4001e2d4b5e75a0b600001e2d47757ba0b6d5001e2d47757ba0b6cf001e2d475e797ba0b6001e2d475e75a0b900001e2d475e757ea0b6001e2d475e6775a0b6bf1e2d3a4b5e7b93a0001e2d3a4b5e7993a0001e2d3a4b5e7593ce001e2d3a4b5e7593af001e2d3a4b5e677593a01e2d3a47797b93a0ce1e2d3a47757b93afce 72 (i - 48))
    else
      if Nat.ble i 95 then
        unpackKW c0b0Dictionary 8 9 (unpack 0x2d4c5e7579a0b600002d4c5e6775a0b600002d4c595e75a0b600002d4c525e75a0b600002d424c5e75a0b600002d354c5e75a0b600002d35475e75a0b6ba0029313a7187989dc50029313a5471989dc50029313a547187989d0029313a4871989d000029313a47719da4ba0029313a477198bcd80029313a477198add80029313a477198a4bc0029313a434771989da429313a3d5e7fa2a4002931343a4771989dd82931343a477187989d233236474c719db600232d5e75889db6c600232d595e759db6c600232d4c5e759dc6d500232d4c5e759dc1c600 72 (i - 72))
      else
        unpackKW c0b0Dictionary 8 9 (unpack 0x2d4c5e75a0b6c600002d4c5e75a0b6ba00002d4c5e758ca0b600002d4c5e7588a0b600002d4c5e757ba0b60000 72 (i - 96))

def c0b0LevelsAt8 : (Nat × Nat × (Nat → List Nat)) := (101, 9, c0b0LevelsRead8)

def c0b0LevelsRead7 (i : Nat) : List Nat :=
  unpackKW c0b0Dictionary 8 8 (unpack 0x2d4c5e75a0c6d5002d4c5e75a0c1c6002d4c5e75a0b900002d4c5e67758ca0b6212d475e7ba0b600212d475e79a0b600212d475e6775a0b61e3a47797b93afce1e2d4b5e7ba0b6001e2d4b5e79a0b6001e2d4b5e6775a0b61e2d475e7ba0b9001e2d475e79a0b9001e2d475e6775a0b9192d4c5ea0b60000191e2d475e67a0b6182d4c5e6775a0b616324f526c93cb001632364f6c93cb0012314771989dba001231434771989d00 64 (i - 0))

def c0b0LevelsAt7 : (Nat × Nat × (Nat → List Nat)) := (21, 8, c0b0LevelsRead7)

def c0b0LevelsRead6 (i : Nat) : List Nat :=
  unpackKW c0b0Dictionary 8 7 (unpack 0x2d4c5e6775a0b9192d4c5e67a0b6 56 (i - 0))

def c0b0LevelsAt6 : (Nat × Nat × (Nat → List Nat)) := (2, 7, c0b0LevelsRead6)

def c0b0Levels : (Nat → (Nat × Nat × (Nat → List Nat)))
  | 13 => c0b0LevelsAt13
  | 12 => c0b0LevelsAt12
  | 11 => c0b0LevelsAt11
  | 10 => c0b0LevelsAt10
  | 9 => c0b0LevelsAt9
  | 8 => c0b0LevelsAt8
  | 7 => c0b0LevelsAt7
  | 6 => c0b0LevelsAt6
  | _ => (0, 0, fun _ => [])

def c0b0MemoRead12 (i : Nat) : List Nat :=
  if Nat.ble i 23 then
    unpackKW c0b0Dictionary 8 11 (unpack 0x1e23292d3a475e7f939d001e23292d3a475e75939d001e23292d3a475e6c989d001e23292d3a475e6c93a2001e23292d3a475e6c93a0001e23292d3a475e6c93989d1e23292d3a474f5e6c939d1e23292d3a41475e6c939d1e23292d3a3e475e6c939d1e23292d383a475e6c939d1e23292d333a475e6c939d1e23292c2d3a475e6c939d1e2327292d3a475e6c939d1e2326292d3a475e6c939d1e2223292d3a475e6c939d1d1e23292d3a475e6c939d1c1e23292d3a475e6c939d1b1e23292d3a475e6c939d1a1e23292d3a475e6c939d071e23292d3a475e6c939d051e23292d3a475e6c939d031e23292d3a475e6c939d021e23292d3a475e6c939d011e23292d3a475e6c939d 88 (i - 0))
  else
    unpackKW c0b0Dictionary 8 11 (unpack 0x1e23292d3a4f5e6c939d00 88 (i - 24))

def c0b0MemoAt12 : (Nat × Nat × (Nat → List Nat)) := (25, 11, c0b0MemoRead12)

def c0b0MemoRead11 (i : Nat) : List Nat :=
  if Nat.ble i 311 then
    if Nat.ble i 143 then
      if Nat.ble i 71 then
        if Nat.ble i 23 then
          unpackKW c0b0Dictionary 8 10 (unpack 0x2232c2d3a475e6c939d0223292d3a4c5e6c939d0223292d3a475e6c989d021e29313a475e6c939d021e292d3e475e6c939d021e292d3a475e6c93a0021e23323a475e6c939d021e232d3a475e75939d021e23292d4f5e6c939d021e23292d476a6c939d021e23292d475e6c9db6021e23292d3a5e7f939d021e23292d3a4771939d021e23292d3a476c93cb021e23292d3a475e6ca20123292d3a475e6c989d011e232d3a475e75939d011e23293a47676c939d011e23292d4f5e6c939d011e23292d475e6c9db6011e23292d3a5e7f939d011e23292d3a4771939d011e23292d3a476c93cb011e23292d3a475e6ca2 80 (i - 0))
        else
          if Nat.ble i 47 then
            unpackKW c0b0Dictionary 8 10 (unpack 0x51e292d3a475e6c93a0051e23323a475e6c939d051e232d3a475e75939d051e23293a475e6c9da8051e23292d4f5e6c939d051e23292d475e6c9db6051e23292d3a5e7f939d051e23292d3a4771939d051e23292d3a476c93cb051e23292d3a475e6ca203232c2d3a475e6c939d0323292d3a4c5e6c939d0323292d3a475e6c989d031e29313a475e6c939d031e292d3e475e6c939d031e292d3a475e6c93a0031e23323a475e6c939d031e232d3a475e75939d031e23292d4f5e6c939d031e23292d475e6c9db6031e23292d3a5e7f939d031e23292d3a4771939d031e23292d3a476c93cb031e23292d3a475e6ca2 80 (i - 24))
          else
            unpackKW c0b0Dictionary 8 10 (unpack 0xe1e23292d3a5e7f939d0e1e23292d3a476c93cb0e1e23292d3a475e6ca20c23292d3a475e6c939d081e23292d475e6c939d07232c2d3a475e6c939d0723292d3a4c5e6c939d0723292d3a475e6c989d071e29313a475e6c939d071e292d3e475e6c939d071e292d3a475e6c93a0071e23323a475e6c939d071e232d3a475e75939d071e23292d4f5e6c939d071e23292d475e6c9db6071e23292d3a5e7f939d071e23292d3a4771939d071e23292d3a476c93cb071e23292d3a475e6ca205232c2d3a475e6c939d0523292d3a4c5e6c939d0523292d3a475e6c989d051e29313a475e6c939d051e292d3e475e6c939d 80 (i - 48))
      else
        if Nat.ble i 95 then
          unpackKW c0b0Dictionary 8 10 (unpack 0x1b1e23292d3a476c93cb1b1e23292d3a475e6ca21a232c2d3a475e6c939d1a23292d3a4c5e6c939d1a23292d3a475e6c989d1a1e29313a475e6c939d1a1e292d3a475e6c93a01a1e23323a475e6c939d1a1e232d3a475e75939d1a1e23292d4f5e6c939d1a1e23292d475e6c9db61a1e23292d3a5e7f939d1a1e23292d3a4771939d1a1e23292d3a476c93cb1a1e23292d3a475e6ca21323292d3a475e6c989d131e232d3a475e75939d131e23292d475e6c9db6131e23292d3a5e7f939d131e23292d3a4771939d131e23292d3a475e6ca20e1e232d3a475e75939d0e1e23292d4f5e6c939d0e1e23292d475e6c9db6 80 (i - 72))
        else
          if Nat.ble i 119 then
            unpackKW c0b0Dictionary 8 10 (unpack 0x1d1e23292d475e6c9db61d1e23292d3a5e7f939d1d1e23292d3a4771939d1d1e23292d3a476c93cb1d1e23292d3a475e6ca21c1e232d3a475e75939d1c1e23292d4f5e6c939d1c1e23292d475e6c9db61c1e23292d3a5e7f939d1c1e23292d3a4771939d1c1e23292d3a476c93cb1c1e23292d3a475e6ca21b232c2d3a475e6c939d1b23292d3a4c5e6c939d1b23292d3a475e6c989d1b1e29313a475e6c939d1b1e292d3e475e6c939d1b1e292d3a475e6c93a01b1e23323a475e6c939d1b1e232d3a475e75939d1b1e23292d4f5e6c939d1b1e23292d475e6c9db61b1e23292d3a5e7f939d1b1e23292d3a4771939d 80 (i - 96))
          else
            unpackKW c0b0Dictionary 8 10 (unpack 0x1e2326292d475e6c9db61e2326292d3a5e7f939d1e2326292d3a4771939d1e2326292d3a476c93cb1e2326292d3a475e6ca21e2229313a475e6c939d1e22292d3e475e6c939d1e22292d3a475e6c93a01e2223323a475e6c939d1e22232d3a475e75939d1e2223292d4f5e6c939d1e2223292d475e6c9db61e2223292d3a5e7f939d1e2223292d3a4771939d1e2223292d3a476c93cb1e2223292d3a475e6ca21d23292d3a4c5e6c939d1d23292d3a475e6c989d1d1e29313a475e6c939d1d1e292d3e475e6c939d1d1e292d3a475e6c93a01d1e23323a475e6c939d1d1e232d3a475e75939d1d1e23292d4f5e6c939d 80 (i - 120))
    else
      if Nat.ble i 215 then
        if Nat.ble i 167 then
          unpackKW c0b0Dictionary 8 10 (unpack 0x1e23292d313a476c93cb1e23292d313a475e6ca21e23292c2d4f5e6c939d1e23292c2d475e6c9db61e23292c2d3a5e7f939d1e23292c2d3a4771939d1e23292c2d3a476c93cb1e23292c2d3a475e6ca21e23282d3a475e75939d1e2328292d475e6c9db61e2328292d3a5e7f939d1e2328292d3a4771939d1e2328292d3a475e6ca21e2327323a475e6c939d1e23272d3a475e75939d1e2327292d4f5e6c939d1e2327292d475e6c9db61e2327292d3a5e7f939d1e2327292d3a4771939d1e2327292d3a476c93cb1e2327292d3a475e6ca21e2326323a475e6c939d1e23262d3a475e75939d1e2326292d4f5e6c939d 80 (i - 144))
        else
          if Nat.ble i 191 then
            unpackKW c0b0Dictionary 8 10 (unpack 0x1e23292d383a5e7f939d1e23292d383a4771939d1e23292d383a476c93cb1e23292d383a475e6ca21e23292d354f5e6c939d1e23292d353a5e7f939d1e23292d353a4771939d1e23292d353a476c93cb1e23292d353a475e6ca21e23292d334f5e6c939d1e23292d33475e6c9db61e23292d333a5e7f939d1e23292d333a4771939d1e23292d333a476c93cb1e23292d333a475e6ca21e23292d324f5e6c939d1e23292d323a5e7f939d1e23292d323a4771939d1e23292d323a476c93cb1e23292d323a475e6ca21e23292d314f5e6c939d1e23292d31475e6c9db61e23292d313a5e7f939d1e23292d313a4771939d 80 (i - 168))
          else
            unpackKW c0b0Dictionary 8 10 (unpack 0x1e23292d3a47545e6ca21e23292d3a474f71939d1e23292d3a474f6c93cb1e23292d3a474f5e6ca21e23292d3a474d71939d1e23292d3a474d6c93cb1e23292d3a474d5e6ca21e23292d3a474c6c93cb1e23292d3a474c5e6ca21e23292d3a425e7f939d1e23292d3a424771939d1e23292d3a42476c93cb1e23292d3a42475e6ca21e23292d3a415e7f939d1e23292d3a414771939d1e23292d3a41476c93cb1e23292d3a41475e6ca21e23292d3a3e5e7f939d1e23292d3a3e4771939d1e23292d3a3e476c93cb1e23292d3a3e475e6ca21e23292d3a3d4771939d1e23292d3a3d476c93cb1e23292d38475e6c9db6 80 (i - 192))
      else
        if Nat.ble i 263 then
          if Nat.ble i 239 then
            unpackKW c0b0Dictionary 8 10 (unpack 0x1e23292d3a475e6ca2a81e23292d3a475e6ca2a61e23292d3a475e6ca0b61e23292d3a475e6ca0a21e23292d3a475e6c9fa21e23292d3a475e6c9dbd1e23292d3a475e6c9dba1e23292d3a475e6c9da41e23292d3a475e6c9ba21e23292d3a475e6c98cb1e23292d3a475e6c93d01e23292d3a475e6c93ce1e23292d3a475e6c93a51e23292d3a475e6c83a21e23292d3a475e6c7fa21e23292d3a475e6c77a21e23292d3a475e6c75a21e23292d3a475e6c71a21e23292d3a475e6c70a21e23292d3a475e6c6fa21e23292d3a475d5e6ca21e23292d3a47566c93cb1e23292d3a47565e6ca21e23292d3a47546c93cb 80 (i - 216))
          else
            unpackKW c0b0Dictionary 8 10 (unpack 0x1e23292d3a475e7fa2001e23292d3a475e7f9da21e23292d3a475e7f93cb1e23292d3a475e7b939d1e23292d3a475e75a2001e23292d3a475e759db61e23292d3a475e759da21e23292d3a475e7593cb1e23292d3a475e719db61e23292d3a475e71989d1e23292d3a475e7193cb1e23292d3a475e7193a21e23292d3a475e7193a01e23292d3a475e6cb6cb1e23292d3a475e6ca2dc1e23292d3a475e6ca2d71e23292d3a475e6ca2cf1e23292d3a475e6ca2c71e23292d3a475e6ca2c31e23292d3a475e6ca2bc1e23292d3a475e6ca2b61e23292d3a475e6ca2b21e23292d3a475e6ca2ae1e23292d3a475e6ca2ad 80 (i - 240))
        else
          if Nat.ble i 287 then
            unpackKW c0b0Dictionary 8 10 (unpack 0x1e23292d3a476c9398cb1e23292d3a476c8693cb1e23292d3a476c7f93cb1e23292d3a476c7793cb1e23292d3a476c71a2001e23292d3a476c719db61e23292d3a476c719da21e23292d3a476c71989d1e23292d3a476c7193a21e23292d3a476c7193a01e23292d3a476a71939d1e23292d3a476a6c93cb1e23292d3a476771939d1e23292d3a47676c93cb1e23292d3a476671939d1e23292d3a47666c93cb1e23292d3a476571939d1e23292d3a47656c93cb1e23292d3a476471939d1e23292d3a47646c93cb1e23292d3a47616c939d1e23292d3a475f6c939d1e23292d3a475e8b939d1e23292d3a475e87939d 80 (i - 264))
          else
            unpackKW c0b0Dictionary 8 10 (unpack 0x1e23292d3a4771939b9d1e23292d3a477193989d1e23292d3a477186939d1e23292d3a477183939d1e23292d3a47717f939d1e23292d3a477177939d1e23292d3a477175939d1e23292d3a477071939d1e23292d3a476f71939d1e23292d3a476c9db6cb1e23292d3a476c9da2cb1e23292d3a476c98cb001e23292d3a476c989dcb1e23292d3a476c93cbd71e23292d3a476c93cbcf1e23292d3a476c93c7cb1e23292d3a476c93bccb1e23292d3a476c93aecb1e23292d3a476c93adcb1e23292d3a476c93a6cb1e23292d3a476c93a2cb1e23292d3a476c93a0cb1e23292d3a476c939fcb1e23292d3a476c939dd8 80 (i - 288))
  else
    if Nat.ble i 479 then
      if Nat.ble i 383 then
        if Nat.ble i 335 then
          unpackKW c0b0Dictionary 8 10 (unpack 0x1e23292d3a4c5e75939d1e23292d3a4c5e71939d1e23292d3a4c5e6c9db61e23292d3a4c5e6c9da21e23292d3a4c5e6c989d1e23292d3a4c5e6c93cb1e23292d3a4c5e6c93a01e23292d3a477f93cb001e23292d3a477f939dcb1e23292d3a477593cb001e23292d3a4775939dcb1e23292d3a47719db6001e23292d3a4771989d001e23292d3a477193a2001e23292d3a477193a0001e23292d3a4771939dd71e23292d3a4771939dd61e23292d3a4771939dcf1e23292d3a4771939dc71e23292d3a4771939db61e23292d3a4771939dae1e23292d3a4771939da81e23292d3a4771939da61e23292d3a4771939da2 80 (i - 312))
        else
          if Nat.ble i 359 then
            unpackKW c0b0Dictionary 8 10 (unpack 0x1e23292d3a5e6c84939d1e23292d3a5e6c81939d1e23292d3a5e6c7fa2001e23292d3a5e6c7f9db61e23292d3a5e6c7f9da21e23292d3a5e6c7f989d1e23292d3a5e6c7f93a21e23292d3a5e6c7f93a01e23292d3a565e7f939d1e23292d3a545e7f939d1e23292d3a525e6c939d1e23292d3a4f71939d001e23292d3a4f6c93cb001e23292d3a4f6c939dcb1e23292d3a4f6c71939d1e23292d3a4f5e71939d1e23292d3a4f5e6c9db61e23292d3a4f5e6c9da21e23292d3a4f5e6c93cb1e23292d3a4d5e7f939d1e23292d3a4c6c93cb001e23292d3a4c6c939dcb1e23292d3a4c6c71939d1e23292d3a4c5e7f939d 80 (i - 336))
          else
            unpackKW c0b0Dictionary 8 10 (unpack 0x1e23292d3a5e7f93a0001e23292d3a5e7f939de51e23292d3a5e7f939dd71e23292d3a5e7f939dd61e23292d3a5e7f939dcb1e23292d3a5e7f939dc31e23292d3a5e7f939dbc1e23292d3a5e7f939db61e23292d3a5e7f939dae1e23292d3a5e7f939dad1e23292d3a5e7f939da81e23292d3a5e7f939da61e23292d3a5e7f939da21e23292d3a5e7f939da01e23292d3a5e7f939d9f1e23292d3a5e7f939b9d1e23292d3a5e7f93989d1e23292d3a5e7f86939d1e23292d3a5e7f83939d1e23292d3a5e7f82939d1e23292d3a5e777f939d1e23292d3a5e757f939d1e23292d3a5e707f939d1e23292d3a5e6f7f939d 80 (i - 360))
      else
        if Nat.ble i 431 then
          if Nat.ble i 407 then
            unpackKW c0b0Dictionary 8 10 (unpack 0x1e23292d3e5e7f939d001e23292d3e5e6c7f939d1e23292d3e4c5e6c939d1e23292d3e4771939d001e23292d3e476c93cb001e23292d3e476c939dcb1e23292d3e476c71939d1e23292d3e475e7f939d1e23292d3e475e75939d1e23292d3e475e71939d1e23292d3e475e6ca2001e23292d3e475e6c9db61e23292d3e475e6c9da21e23292d3e475e6c989d1e23292d3e475e6c93cb1e23292d3e475e6c93a21e23292d3e475e6c93a01e23292d3d4f5e6c939d1e23292d3d475e6c9db61e23292d3a7f939dcb001e23292d3a6c7f939dcb1e23292d3a6c717f939d1e23292d3a5e7f9da2001e23292d3a5e7f93a200 80 (i - 384))
          else
            unpackKW c0b0Dictionary 8 10 (unpack 0x1e23292d475e6c93a2b61e23292d475e6c93a0b61e23292d475e6c839db61e23292d475e6c7f9db61e23292d475e6c779db61e23292d475e6c759db61e23292d475e6c709db61e23292d475e6c6f9db61e23292d475e6a6c9db61e23292d475e666c9db61e23292d475e656c9db61e23292d475e646c9db61e23292d475d5e6c9db61e23292d47565e6c9db61e23292d47545e6c9db61e23292d474f6c93cb001e23292d474f6c939dcb1e23292d474f5e71939d1e23292d474f5e6ca2001e23292d474f5e6c9db61e23292d474f5e6c9da21e23292d474f5e6c93cb1e23292d424f5e6c939d1e23292d41475e6c9db6 80 (i - 408))
        else
          if Nat.ble i 455 then
            unpackKW c0b0Dictionary 8 10 (unpack 0x1e23292d4771939db6001e23292d476c71939db61e23292d475e7f939db61e23292d475e759db6001e23292d475e75939db61e23292d475e71939db61e23292d475e6ca2b6001e23292d475e6ca0b6001e23292d475e6c9db6e21e23292d475e6c9db6d71e23292d475e6c9db6d61e23292d475e6c9db6cb1e23292d475e6c9db6c71e23292d475e6c9db6c31e23292d475e6c9db6c01e23292d475e6c9db6bc1e23292d475e6c9daeb61e23292d475e6c9dadb61e23292d475e6c9da8b61e23292d475e6c9da6b61e23292d475e6c9da2b61e23292d475e6c9b9db61e23292d475e6c989db61e23292d475e6c93b6cb 80 (i - 432))
          else
            unpackKW c0b0Dictionary 8 10 (unpack 0x1e2329313a475e6c93a21e2329313a475e6c93a01e23292d4f6c939dcb001e23292d4f5e75939d001e23292d4f5e71939d001e23292d4f5e6c9db6001e23292d4f5e6c9da2001e23292d4f5e6c989d001e23292d4f5e6c93cb001e23292d4f5e6c939dad1e23292d4f5e6c939d9f1e23292d4f5e6c93989d1e23292d4f5e6c75939d1e23292d4f5e676c939d1e23292d4f5e666c939d1e23292d4f5e656c939d1e23292d4f5e646c939d1e23292d4f5b5e6c939d1e23292d4f5a5e6c939d1e23292d4f565e6c939d1e23292d4f545e6c939d1e23292d4d4f5e6c939d1e23292d4c5e6c939db61e23292d4c4f5e6c939d 80 (i - 456))
    else
      if Nat.ble i 551 then
        if Nat.ble i 503 then
          unpackKW c0b0Dictionary 8 10 (unpack 0x1e2329323a4771939d001e2329323a476c93cb001e2329323a476c939dcb1e2329323a475e7f939d1e2329323a475e75939d1e2329323a475e71939d1e2329323a475e6ca2001e2329323a475e6c9db61e2329323a475e6c9da21e2329323a475e6c93cb1e2329323a475e6c93a21e2329323a475e6c93a01e2329313a5e7f939d001e2329313a4771939d001e2329313a476c93cb001e2329313a476c939dcb1e2329313a476c71939d1e2329313a475e7f939d1e2329313a475e75939d1e2329313a475e71939d1e2329313a475e6ca2001e2329313a475e6c9da21e2329313a475e6c989d1e2329313a475e6c93cb 80 (i - 480))
        else
          if Nat.ble i 527 then
            unpackKW c0b0Dictionary 8 10 (unpack 0x1e232d3a474c5e75939d1e232d3a3e475e75939d1e232d3a3d475e75939d1e232d383a475e75939d1e232d323a5e7f939d001e232d323a4771939d001e232d323a476c93cb001e232d323a475e7f939d1e232d323a475e75939d1e232d323a475e71939d1e232d323a475e6ca2001e232d323a475e6c9db61e232d323a475e6c9da21e232d323a475e6c989d1e232d323a475e6c93cb1e232d313a475e75939d1e232c2d3a5e7f939d001e232c2d3a4771939d001e232c2d3a476c93cb001e232c2d3a475e71939d1e232c2d3a475e6c9db61e232c2d3a475e6c9da21e232c2d3a475e6c93cb1e2329323a5e7f939d00 80 (i - 504))
          else
            unpackKW c0b0Dictionary 8 10 (unpack 0x1e232d3a475e75939da01e232d3a475e75939d9f1e232d3a475e75939b9d1e232d3a475e7593989d1e232d3a475e7590939d1e232d3a475e758b939d1e232d3a475e7583939d1e232d3a475e757a939d1e232d3a475e7577939d1e232d3a475e7576939d1e232d3a475e7175939d1e232d3a475e7075939d1e232d3a475e6f75939d1e232d3a475e6c75a2001e232d3a475e6c759db61e232d3a475e6c759da21e232d3a475e6a75939d1e232d3a475e6675939d1e232d3a475e6575939d1e232d3a475e6475939d1e232d3a47565e75939d1e232d3a47545e75939d1e232d3a474f5e75939d1e232d3a474d5e75939d 80 (i - 528))
      else
        if Nat.ble i 599 then
          if Nat.ble i 575 then
            unpackKW c0b0Dictionary 8 10 (unpack 0x1e23323a475e6c9db6001e23323a475e6c9da2001e23313a475e75939d001e232d475e6c759db6001e232d3e475e75939d001e232d3a5e757f939d001e232d3a4f5e75939d001e232d3a4775939dcb001e232d3a477175939d001e232d3a475e759da2001e232d3a475e7593a2001e232d3a475e7593a0001e232d3a475e75939ddf1e232d3a475e75939dde1e232d3a475e75939dcb1e232d3a475e75939dc71e232d3a475e75939dc31e232d3a475e75939dbc1e232d3a475e75939db61e232d3a475e75939dae1e232d3a475e75939dad1e232d3a475e75939da81e232d3a475e75939da61e232d3a475e75939da2 80 (i - 552))
          else
            unpackKW c0b0Dictionary 8 10 (unpack 0x1e292d3e475e6c9da2001e292d3e475e6c989d001e292d3a5e7f939da0001e292d3a475e7f93a0001e292d3a475e7593a0001e292d3a475e6ca0a2001e292d3a475e6c9da0b61e292d3a475e6c9da0a21e292d3a475e6c98a0001e292d3a3e4771939d001e292d3a3e475e6ca2001e292d3a3e475e6c9db61e292d3a3e475e6c9da21e292d313a5e7f939d001e292d313a4771939d001e292d313a475e7f939d1e292d313a475e71939d1e292d313a475e6ca2001e292d313a475e6c9db61e292d313a475e6c9da21e292d313a475e6c989d1e23323a475e7f939d001e23323a475e75939d001e23323a475e71939d00 80 (i - 576))
        else
          if Nat.ble i 623 then
            unpackKW c0b0Dictionary 8 10 (unpack 0x23292d3a475e646c989d23292d3a47565e6c989d23292d3a474f5e6c989d23292d3a474d5e6c989d23292d3a474c5e6c9db623292d3a474c5e6c989d23292d3a42475e6c989d23292d3a41475e6c989d23292d3a3e475e6c989d23292d3a3d475e6c989d23292d383a475e6c989d23292d353a475e6c989d23292d333a475e6c989d23292d323a475e6c989d23292d313a475e6c989d23292c2d3a475e6ca20023292c2d3a475e6c9db623292c2d3a475e6c9da22327292d3a475e6c989d2223292d3a475e6c989d1e29313a475e6c9da2001e29313a475e6c989d001e292d475e6c9da0b6001e292d3e475e6c9db600 80 (i - 600))
          else
            unpackKW c0b0Dictionary 8 10 (unpack 0x23292d4f5e6c989d000023292d3a5e6c7f989d0023292d3a4f5e6c989d0023292d3a4c5e6c989d0023292d3a476c71989d0023292d3a475e71989d0023292d3a475e6c98cb0023292d3a475e6c98a00023292d3a475e6c989dab23292d3a475e6c989d9f23292d3a475e6c989c9d23292d3a475e6c75989d23292d3a475e6c70989d23292d3a475e6c6f989d23292d3a475e676c989d23292d3a475e666c989d23292d3a475e656c989d 80 (i - 624))

def c0b0MemoAt11 : (Nat × Nat × (Nat → List Nat)) := (641, 10, c0b0MemoRead11)

def c0b0MemoRead10 (i : Nat) : List Nat :=
  if Nat.ble i 719 then
    if Nat.ble i 359 then
      if Nat.ble i 167 then
        if Nat.ble i 71 then
          if Nat.ble i 23 then
            unpackKW c0b0Dictionary 8 9 (unpack 0x21e23292d6a7f939d021e23292d47719db6021e23292d476cb6cb021e23292d476a6ca2021e23292d3a5e7fa20123292d4c5e6c9db60123292d3a4771989d011e2d3a475e7593a0011e29313a475e6ca2011e292d475e6ca0b6011e292d3e4771939d011e292d3e475e6ca2011e292d3a5e7f93a0011e233a476775939d011e2332475e6c9db6011e23323a5e7f939d011e23323a4771939d011e23323a475e6ca2011e232d475e759db6011e232d3a475e75a2011e232947676c9db6011e23292d4f6c93cb011e23292d47719db6011e23292d3a5e7fa2 72 (i - 0))
          else
            if Nat.ble i 47 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x2232c2d3a5e7f939d02232c2d3a4771939d02232c2d3a476c93cb0223292d4c5e6c9db60223292d3a4c6c93cb0223292d3a4771989d021e2d3e475e75939d021e2d3a475e7593a0021e29313a5e7f939d021e29313a4771939d021e29313a476c93cb021e29313a475e6ca2021e292d475e6ca0b6021e292d3e476c93cb021e292d3e475e6ca2021e292d3a5e7f93a0021e23324f5e6c939d021e2332475e6c9db6021e23323a5e7f939d021e23323a4771939d021e23323a476c93cb021e23323a475e6ca2021e232d475e759db6021e232d3a475e75a2 72 (i - 24))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x31e29313a476c93cb031e29313a475e6ca2031e292d475e6ca0b6031e292d3e4771939d031e292d3e476c93cb031e292d3e475e6ca2031e292d3a5e7f93a0031e23324f5e6c939d031e2332475e6c9db6031e23323a5e7f939d031e23323a4771939d031e23323a476c93cb031e23323a475e6ca2031e232d475e759db6031e232d3a475e75a2031e23292d4f6c93cb031e23292d47719db6031e23292d3a5e7fa2022c2d3e475e6c939d022c2d3a475e6c93a00229313a4c5e6c939d0229313a475e6c989d02292d3a4c5e6c93a002232d3a4c5e75939d 72 (i - 48))
        else
          if Nat.ble i 119 then
            if Nat.ble i 95 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x51e2332475e6c9db6051e23323a5e7f939d051e23323a4771939d051e23323a476c93cb051e232d475e759db6051e232d3a475e75a2051e23292d4f6c93cb051e23292d47719db6051e23292d3a5e7fa20429313a4c5e6c939d0329313a4c5e6c939d03292d3e4c5e6c939d03292d3a4c5e6c93a003232d3a4c5e75939d03232c2d3a5e7f939d03232c2d3a4771939d03232c2d3a476c93cb0323292d4c5e6c9db60323292d3a4c6c93cb0323292d3a4771989d031e2d3e475e75939d031e2d3a475e7593a0031e29313a5e7f939d031e29313a4771939d 72 (i - 72))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x529313a4c5e6c939d05292d3a4c5e6c93a005232d3a4c5e75939d05232c3a475e6c9da805232c2d3a5e7f939d05232c2d3a4771939d05232c2d3a476c93cb0523292d4c5e6c9db60523292d3a4c6c93cb0523292d3a4771989d051e2d3e475e75939d051e2d3a475e7593a0051e293e475e6c9da8051e2931475e6c9db6051e29313a5e7f939d051e29313a4771939d051e29313a476c93cb051e29313a475e6ca2051e292d475e6ca0b6051e292d3e4771939d051e292d3e476c93cb051e292d3e475e6ca2051e292d3a5e7f93a0051e23324f5e6c939d 72 (i - 96))
          else
            if Nat.ble i 143 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x723292d3a4771989d071e2d3a475e7593a0071e29313a5e7f939d071e29313a4771939d071e29313a476c93cb071e29313a475e6ca2071e292d475e6ca0b6071e292d3e4771939d071e292d3e476c93cb071e292d3e475e6ca2071e292d3a5e7f93a0071e2332475e6c9db6071e23323a5e7f939d071e23323a4771939d071e23323a476c93cb071e23323a475e6ca2071e232d475e759db6071e232d3a475e75a2071e23292d4f6c93cb071e23292d47719db6071e23292d3a5e7fa20629313a475e6c989d052c2d3e475e6c939d052c2d3a475e6c93a0 72 (i - 120))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0xc23292d3a4771939d0c23292d3a476c93cb0c23292d3a475e6ca20b1e2332475e6c9db60a2c2d3e475e6c939d091e23324f5e6c939d08232c2d475e6c939d081e2332475e6c939d081e232d475e75939d081e23292d5e7f939d081e23292d4771939d081e23292d476c93cb081e23292d475e6ca2072c2d3a475e6c93a00729313a4c5e6c939d0729313a475e6c989d07292d3a4c5e6c93a007232d3a4c5e75939d07232c2d475e6c9db607232c2d3a5e7f939d07232c2d3a4771939d07232c2d3a476c93cb0723292d4c5e6c9db60723292d3a4c6c93cb 72 (i - 144))
      else
        if Nat.ble i 263 then
          if Nat.ble i 215 then
            if Nat.ble i 191 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x102c2d3a475e6c93a00f1e23323a476c93cb0e23292d4f5e6c989d0e23292d4c5e6c9db60e1e29313a475e6ca20e1e292d475e6ca0b60e1e292d3e4771939d0e1e292d3e475e6ca20e1e292d3a5e7f93a00e1e2332475e6c9db60e1e23323a5e7f939d0e1e23323a4771939d0e1e232d4f5e6c93ad0e1e232d475e759db60e1e232d3a5e7f93ad0e1e232d3a477193ad0e1e23292d4f6c93cb0e1e23292d47719db60e1e23292d3a5e7fa20d1e232d475e759db60c29313a475e6c939d0c292d3e475e6c939d0c292d3a475e6c93a00c23292d3a5e7f939d 72 (i - 168))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x1323292d4c5e6c9db61323292d3a4771989d131e29313a475e6ca2131e292d475e6ca0b6131e292d3e475e6ca2131e292d3a477093cb131e292d3a475e70a2131e2332475e6c9db6131e23323a5e7f939d131e23323a4771939d131e23323a475e6ca2131e232d475e759db6131e232d3a475e75a2131e23292d47719db6131e23292d3a5e7fa212232d3a4c5e6c939d121e2d3e475e6c939d121e2d3a475e6c93a0121e232d4f5e6c939d121e232d475e6c9db6121e232d3a5e7f939d121e232d3a476c93cb121e232d3a475e6ca2111e23323a475e6ca2 72 (i - 192))
          else
            if Nat.ble i 239 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x1a1e23324f5e6c939d1a1e2332475e6c9db61a1e23323a5e7f939d1a1e23323a4771939d1a1e23323a476c93cb1a1e23323a475e6ca21a1e232d475e759db61a1e232d3a475e75a21a1e23292d4f6c93cb1a1e23292d47719db61a1e23292d3a5e7fa2171e2d3e475e75939d162c2d3a475e6c939d16292d3a4c5e6c939d16292d3a475e6c989d161e2d3a475e75939d161e292d475e6c9db6161e292d3a5e7f939d161e292d3a4771939d161e292d3a475e6ca2151e292d3e4771939d141e29313a4771939d13292d3a475e70989d1323292d4f5e6c989d 72 (i - 216))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x1b1e23323a475e6ca21b1e232d475e759db61b1e232d3a475e75a21b1e23292d4f6c93cb1b1e23292d47719db61b1e23292d3a5e7fa21a2c2d3a475e6c93a01a29313a4c5e6c939d1a29313a475e6c989d1a292d3a4c5e6c93a01a232d3a4c5e75939d1a232c2d3a5e7f939d1a232c2d3a4771939d1a232c2d3a476c93cb1a23292d4c5e6c9db61a23292d3a4c6c93cb1a23292d3a4771989d1a1e2d3a475e7593a01a1e29313a5e7f939d1a1e29313a4771939d1a1e29313a476c93cb1a1e29313a475e6ca21a1e292d475e6ca0b61a1e292d3a5e7f93a0 72 (i - 240))
        else
          if Nat.ble i 311 then
            if Nat.ble i 287 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x1b2c2d3e475e6c939d1b2c2d3a475e6c93a01b29313a475e6c989d1b232c2d3a5e7f939d1b232c2d3a4771939d1b232c2d3a476c93cb1b23292d4c5e6c9db61b23292d3a4771989d1b1e2d3e475e75939d1b1e2d3a475e7593a01b1e29313a5e7f939d1b1e29313a4771939d1b1e29313a476c93cb1b1e29313a475e6ca21b1e292d475e6ca0b61b1e292d3e4771939d1b1e292d3e476c93cb1b1e292d3e475e6ca21b1e292d3a5e7f93a01b1e23324f5e6c939d1b1e2332475e6c9db61b1e23323a5e7f939d1b1e23323a4771939d1b1e23323a476c93cb 72 (i - 264))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x1d1e23323a475e6ca21d1e232d475e759db61d1e232d3a475e75a21d1e23292d4f6c93cb1d1e23292d47719db61d1e23292d3a5e7fa21c23292d4c5e6c9db61c1e2d3a475e7593a01c1e29313a4771939d1c1e29313a475e6ca21c1e292d475e6ca0b61c1e292d3e4771939d1c1e292d3e475e6ca21c1e292d3a5e7f93a01c1e2332475e6c9db61c1e23323a5e7f939d1c1e23323a4771939d1c1e23323a476c93cb1c1e23323a475e6ca21c1e232d475e759db61c1e232d3a475e75a21c1e23292d4f6c93cb1c1e23292d47719db61c1e23292d3a5e7fa2 72 (i - 288))
          else
            if Nat.ble i 335 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e2223292d3a5e7fa21d29313a4c5e6c939d1d29313a475e6c989d1d292d3a4c5e6c93a01d232d3a4c5e75939d1d23292d4c5e6c9db61d23292d3a4c6c93cb1d23292d3a4771989d1d1e2d3e475e75939d1d1e2d3a475e7593a01d1e29313a5e7f939d1d1e29313a4771939d1d1e29313a476c93cb1d1e29313a475e6ca21d1e292d475e6ca0b61d1e292d3e4771939d1d1e292d3e476c93cb1d1e292d3e475e6ca21d1e292d3a5e7f93a01d1e23324f5e6c939d1d1e2332475e6c9db61d1e23323a5e7f939d1d1e23323a4771939d1d1e23323a476c93cb 72 (i - 312))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e2326323a476c93cb1e2326323a475e6ca21e23262d475e759db61e23262d3a475e75a21e2326292d4f6c93cb1e2326292d47719db61e2326292d3a5e7fa21e222d3e475e75939d1e222d3a475e7593a01e22292d475e6ca0b61e22292d3e4771939d1e22292d3e476c93cb1e22292d3e475e6ca21e22292d3a5e7f93a01e2223324f5e6c939d1e222332475e6c9db61e2223323a5e7f939d1e2223323a4771939d1e2223323a476c93cb1e2223323a475e6ca21e22232d475e759db61e22232d3a475e75a21e2223292d4f6c93cb1e2223292d47719db6 72 (i - 336))
    else
      if Nat.ble i 527 then
        if Nat.ble i 431 then
          if Nat.ble i 383 then
            unpackKW c0b0Dictionary 8 9 (unpack 0x1e23292d314f6c93cb1e23292d3147719db61e23292d313a5e7fa21e23292c2d4f6c93cb1e23292c2d47719db61e23292c2d3a5e7fa21e232832475e6c9db61e23282d475e759db61e23282d3a475e75a21e2328292d47719db61e2328292d3a5e7fa21e2327324f5e6c939d1e232732475e6c9db61e2327323a5e7f939d1e2327323a4771939d1e2327323a475e6ca21e23272d475e759db61e23272d3a475e75a21e2327292d47719db61e2327292d3a5e7fa21e2326324f5e6c939d1e232632475e6c9db61e2326323a5e7f939d1e2326323a4771939d 72 (i - 360))
          else
            if Nat.ble i 407 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e23292d3a476ca4cb1e23292d3a476ca2d81e23292d3a476c94cb1e23292d3a476c93cc1e23292d3a4762939d1e23292d3a47606c931e23292d3a475e6da21e23292d3a475e6ca31e23292d3a475e6ca21e23292d3a475e6c951e23292d3a425e7fa21e23292d3a415e7fa21e23292d3a3e5e7fa21e23292d3847719db61e23292d383a5e7fa21e23292d354f6c93cb1e23292d3547719db61e23292d353a5e7fa21e23292d334f6c93cb1e23292d3347719db61e23292d333a5e7fa21e23292d324f6c93cb1e23292d3247719db61e23292d323a5e7fa2 72 (i - 384))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e23292d3a4c7193a01e23292d3a4c6cb6cb1e23292d3a4c6ca2cb1e23292d3a4a5e939d1e23292d3a4971939d1e23292d3a495e6ca21e23292d3a486c93cb1e23292d3a485e6ca21e23292d3a478793cb1e23292d3a477fa2cb1e23292d3a477b93cb1e23292d3a4775b6cb1e23292d3a4775a2cb1e23292d3a4772939d1e23292d3a4771b6cb1e23292d3a4771a2c31e23292d3a477198cb1e23292d3a4771969d1e23292d3a477193d01e23292d3a477193ce1e23292d3a4771939e1e23292d3a476d93cb1e23292d3a476cbdcb1e23292d3a476cbacb 72 (i - 408))
        else
          if Nat.ble i 479 then
            if Nat.ble i 455 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e23292d3a5e7fa2ec1e23292d3a5e7fa2e31e23292d3a5e7fa2cf1e23292d3a5e7fa2cb1e23292d3a5e7fa2ca1e23292d3a5e7fa2b31e23292d3a5e7fa2b21e23292d3a5e7f969d1e23292d3a5e7f949d1e23292d3a5e7f939e1e23292d3a5e7f939d1e23292d3a5e7f8da21e23292d3a5e7f86a21e23292d3a5e7f82a21e23292d3a5e717fa21e23292d3a5e677fa21e23292d3a5d5e7fa21e23292d3a5271939d1e23292d3a4f7193cb1e23292d3a4f6cb6cb1e23292d3a4f6ca2cb1e23292d3a4c719db61e23292d3a4c71989d1e23292d3a4c7193cb 72 (i - 432))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e23292d3e4c71939d1e23292d3e477193cb1e23292d3e476cb6cb1e23292d3e476ca2cb1e23292d3d476cb6cb1e23292d3c5e7f939d1e23292d3c4771939d1e23292d3c475e6ca21e23292d3b5e7f939d1e23292d3b476c93cb1e23292d3b475e6ca21e23292d3a7fa2cb001e23292d3a7f93c3cb1e23292d3a7f939dd81e23292d3a7184939d1e23292d3a7181939d1e23292d3a717fa2001e23292d3a717f9db61e23292d3a717f9da21e23292d3a717f989d1e23292d3a717f93a21e23292d3a717f93a01e23292d3a6c7fa2cb1e23292d3a5e80939d 72 (i - 456))
          else
            if Nat.ble i 503 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e23292d4764719db61e23292d47646cb6cb1e23292d475e7b9db61e23292d475e75b6cb1e23292d475e71b6cb1e23292d475e71a0b61e23292d475e6d9db61e23292d475e6cb6d01e23292d475e6cb6ce1e23292d475e6c9eb61e23292d475e6c9db81e23292d475e6c9db71e23292d475d719db61e23292d4756719db61e23292d4754719db61e23292d474f7193cb1e23292d474f6cb6cb1e23292d474f6ca2cb1e23292d474d719db61e23292d4247719db61e23292d42476cb6cb1e23292d41476cb6cb1e23292d3e717f939d1e23292d3e5e7fa200 72 (i - 480))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e23292d47719db6ba1e23292d47719daeb61e23292d47719dadb61e23292d477193b6cb1e23292d4771899db61e23292d4771869db61e23292d47717f9db61e23292d47717c9db61e23292d47717b9db61e23292d4771779db61e23292d4771759db61e23292d4771749db61e23292d4771739db61e23292d4770719db61e23292d476f719db61e23292d476c86b6cb1e23292d476c83b6cb1e23292d476c71a0b61e23292d4767719db61e23292d47676cb6cb1e23292d4766719db61e23292d47666cb6cb1e23292d4765719db61e23292d47656cb6cb 72 (i - 504))
      else
        if Nat.ble i 623 then
          if Nat.ble i 575 then
            if Nat.ble i 551 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e23292d4c71939db61e23292d4c6c719db61e23292d4c5e759db61e23292d4c5e719db61e23292d4c5e6cb6cb1e23292d4c5e6ca0b61e23292d495e6c9db61e23292d485e6c9db61e23292d4771a0b6001e23292d47719db6e91e23292d47719db6e21e23292d47719db6db1e23292d47719db6d71e23292d47719db6d51e23292d47719db6cf1e23292d47719db6cb1e23292d47719db6c71e23292d47719db6c41e23292d47719db6c31e23292d47719db6c11e23292d47719db6c01e23292d47719db6bd1e23292d47719db6bc1e23292d47719db6bb 72 (i - 528))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e23292d4f6c93cbe81e23292d4f6c93cbe41e23292d4f6c93cbd41e23292d4f6c93cbd21e23292d4f6c93cbd11e23292d4f6c93cbce1e23292d4f6c93cbcd1e23292d4f6c93c3cb1e23292d4f6c93b6cb1e23292d4f6c93a8cb1e23292d4f6c93a6cb1e23292d4f6c9398cb1e23292d4f6c8393cb1e23292d4f6c7793cb1e23292d4f6c7593cb1e23292d4f6c7193cb1e23292d4f616c939d1e23292d4f5e6d939d1e23292d4f5e6ca2cb1e23292d4f5e6c949d1e23292d4f5e6c86a21e23292d4f5b6c93cb1e23292d4f5a6c93cb1e23292d4c719db600 72 (i - 552))
          else
            if Nat.ble i 599 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e23292d5e7f9db6cf1e23292d5e7f9da8b61e23292d5e7f9da6b61e23292d5e7f9da2b61e23292d5e7f9b9db61e23292d5e7f989db61e23292d5e7f93a2b61e23292d5e7f93a0b61e23292d5e7f939dbb1e23292d5e777f9db61e23292d5e757f9db61e23292d5e707f9db61e23292d5e6f7f9db61e23292d5e6c819db61e23292d5e6c7fa0b61e23292d515e6c939d1e23292d505e6c939d1e23292d4f7593cb001e23292d4f7193cb001e23292d4f71939dcb1e23292d4f71939dbc1e23292d4f6cb6cb001e23292d4f6ca2cb001e23292d4f6c98cb00 72 (i - 576))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e2329324f6c93cb001e23293247719db6001e232932476c719db61e232932475e759db61e232932475e719db61e232932475e6cb6cb1e232932475e6ca0b61e2329323a717f939d1e2329323a5e7fa2001e2329323a477193cb1e2329323a476cb6cb1e2329323a476ca2cb1e2329315e7f939db61e2329313a717f939d1e2329313a5e7fa2001e2329313a4c71939d1e2329313a477193cb1e2329313a476ca2cb1e2329303a476c93cb1e23292e3a4771939d1e23292d717f939db61e23292d6c717f9db61e23292d5e7fa2b6001e23292d5e7f9db6d7 72 (i - 600))
        else
          if Nat.ble i 671 then
            if Nat.ble i 647 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e232d32475e759db61e232d32475e719db61e232d32475e6cb6cb1e232d323a717f939d1e232d323a5e7fa2001e232d323a4c71939d1e232d323a477193cb1e232d323a476cb6cb1e232d323a476ca2cb1e232d31475e759db61e232d313a475e75a21e232c32475e6c9db61e232c2d3a717f939d1e232c2d3a4c71939d1e232c2d3a477193cb1e232c2d3a476cb6cb1e232c2d3a476ca2cb1e232b2d3a475e939d1e232a2d475e6c9db61e232a2d3a5e7f939d1e232a2d3a4771939d1e232a2d3a475e6ca21e2329325e7f939db61e2329325e6c7f9db6 72 (i - 624))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e232d3a475e7576a21e232d3a475e6e939d1e232d3a475e6d93ad1e232d3a475e6a75a21e232d3a475e6675a21e232d3a475e6575a21e232d3a475e6475a21e232d3a475d5e75a21e232d3a47565e75a21e232d3a474f5e75a21e232d3a474d5e75a21e232d3a474c5e75a21e232d3a42475e75a21e232d3a3e475e75a21e232d3a3d475e75a21e232d38475e759db61e232d383a475e75a21e232d353a475e75a21e232d325e7f939db61e232d325e6c7f9db61e232d324f6c93cb001e232d324c5e6c9db61e232d3247719db6001e232d32476c719db6 72 (i - 648))
          else
            if Nat.ble i 695 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e232d3a4c5e7593a01e232d3a495e75939d1e232d3a485e75939d1e232d3a4775a2cb001e232d3a47759db6cb1e232d3a476c75a2cb1e232d3a475e75a2e11e232d3a475e75a2cf1e232d3a475e75a2cb1e232d3a475e75a2ca1e232d3a475e75a2bd1e232d3a475e75a2b31e232d3a475e75a2a51e232d3a475e75a0b61e232d3a475e759dbd1e232d3a475e75969d1e232d3a475e75949d1e232d3a475e75939e1e232d3a475e75939d1e232d3a475e7590a21e232d3a475e758ba21e232d3a475e757ba21e232d3a475e757aa21e232d3a475e7579a2 72 (i - 672))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e232d475e757a9db61e232d475e75769db61e232d475e71759db61e232d475e6c799db61e232d475e6a759db61e232d475e65759db61e232d475e64759db61e232d475d5e759db61e232d47565e759db61e232d474f5e759db61e232d474d5e759db61e232d474c5e759db61e232d424f5e75939d1e232d3e4c5e75939d1e232d3e475e75a2001e232d3e475e759db61e232d3d475e759db61e232d3c475e75939d1e232d3b475e75939d1e232d3a525e75939d1e232d3a4f5e759db61e232d3a4c75939dcb1e232d3a4c5e759db61e232d3a4c5e759da2 72 (i - 696))
  else
    if Nat.ble i 1079 then
      if Nat.ble i 887 then
        if Nat.ble i 791 then
          if Nat.ble i 743 then
            unpackKW c0b0Dictionary 8 9 (unpack 0x1e232d476c71759db61e232d475e75a2b6001e232d475e75a0b6001e232d475e759db6ed1e232d475e759db6df1e232d475e759db6de1e232d475e759db6cb1e232d475e759db6c71e232d475e759db6c31e232d475e759db6bd1e232d475e759db6bc1e232d475e759db6bb1e232d475e759daeb61e232d475e759da8b61e232d475e759da2b61e232d475e759da0b61e232d475e759d9fb61e232d475e759b9db61e232d475e75989db61e232d475e7593a2b61e232d475e7593a0b61e232d475e75939dbb1e232d475e75909db61e232d475e758b9db6 72 (i - 720))
          else
            if Nat.ble i 767 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e23323a3d476c93cb1e233238475e6c9db61e2332383a5e7f939d1e2332383a4771939d1e2332383a476c93cb1e2332383a475e6ca21e2332363a5e7f939d1e2332363a475e6ca21e233235475e6c9db61e233233475e6c9db61e2331475e75939db61e23313a4c5e75939d1e23313a475e75a2001e233132475e6c9db61e2331323a5e7f939d1e2331323a4771939d1e2331323a476c93cb1e2331323a475e6ca21e232d5e757f9db6001e232d5e6c757f9db61e232d4f5e759db6001e232d4c5e75939db61e232d4c5e6c759db61e232d4771759db600 72 (i - 744))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e23323a475e656ca21e23323a475d5e6ca21e23323a475871939d1e23323a47586c93cb1e23323a47585e6ca21e23323a475671939d1e23323a475471939d1e23323a474f71939d1e23323a474f6c93cb1e23323a474f5e6ca21e23323a474d71939d1e23323a474d6c93cb1e23323a474d5e6ca21e23323a474c6c93cb1e23323a474c5e6ca21e23323a445e7f939d1e23323a444771939d1e23323a44476c93cb1e23323a44475e6ca21e23323a3e5e7f939d1e23323a3e4771939d1e23323a3e476c93cb1e23323a3e475e6ca21e23323a3d4771939d 72 (i - 768))
        else
          if Nat.ble i 839 then
            if Nat.ble i 815 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e23323a475e6d939d1e23323a475e6ca2dc1e23323a475e6ca2cb1e23323a475e6ca2ca1e23323a475e6ca2bd1e23323a475e6ca2b51e23323a475e6ca2b31e23323a475e6ca2b01e23323a475e6ca2aa1e23323a475e6ca2a41e23323a475e6ca0a21e23323a475e6c9ba21e23323a475e6c949d1e23323a475e6c86a21e23323a475e6c83a21e23323a475e6c7fa21e23323a475e6c79a21e23323a475e6c71a21e23323a475e6c70a21e23323a475e6c6fa21e23323a475e6a6ca21e23323a475e696ca21e23323a475e676ca21e23323a475e666ca2 72 (i - 792))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e23323a477193989d1e23323a477189939d1e23323a47717e939d1e23323a47717c939d1e23323a47717b939d1e23323a477179939d1e23323a477174939d1e23323a477173939d1e23323a477071939d1e23323a476f71939d1e23323a476cb6cb001e23323a476ca2cb001e23323a476c93cbd31e23323a476c93b0cb1e23323a476c93aacb1e23323a476c9398cb1e23323a476c7993cb1e23323a476c7593cb1e23323a476c71a2001e23323a476971939d1e23323a47696c93cb1e23323a476471939d1e23323a47646c93cb1e23323a475e7fa200 72 (i - 816))
          else
            if Nat.ble i 863 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e23323a5e677f939d1e23323a5e667f939d1e23323a5e657f939d1e23323a585e7f939d1e23323a4f71939d001e23323a4f6c93cb001e23323a4d5e7f939d1e23323a4c5e7f939d1e23323a477f93cb001e23323a47719db6001e23323a477193cb001e23323a477193a2001e23323a4771939ddb1e23323a4771939dcb1e23323a4771939dc71e23323a4771939dc31e23323a4771939dbc1e23323a4771939db61e23323a4771939db01e23323a4771939dad1e23323a4771939daa1e23323a4771939da21e23323a4771939d9f1e23323a4771939b9d 72 (i - 840))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e23323a5e7f939de31e23323a5e7f939dcf1e23323a5e7f939dcb1e23323a5e7f939dbc1e23323a5e7f939db61e23323a5e7f939db01e23323a5e7f939daa1e23323a5e7f939da21e23323a5e7f939da01e23323a5e7f939d9f1e23323a5e7f939b9d1e23323a5e7f93989d1e23323a5e7f8f939d1e23323a5e7f8d939d1e23323a5e7f8b939d1e23323a5e7f82939d1e23323a5e7f81939d1e23323a5e797f939d1e23323a5e717f939d1e23323a5e707f939d1e23323a5e6f7f939d1e23323a5e6c7fa2001e23323a5e6a7f939d1e23323a5e697f939d 72 (i - 864))
      else
        if Nat.ble i 983 then
          if Nat.ble i 935 then
            if Nat.ble i 911 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e2332475e6c799db61e2332475e6c779db61e2332475e6c759db61e2332475e6c719db61e2332475e6c709db61e2332475e6c6f9db61e2332475e696c9db61e2332475e676c9db61e2332475e666c9db61e2332475e656c9db61e2332475e646c9db61e2332475d5e6c9db61e233247585e6c9db61e233247565e6c9db61e233247545e6c9db61e2332474f5e6ca2001e233244475e6c9db61e233242475e6c9db61e23323d475e6c9db61e23323a7f939dcb001e23323a717f939d001e23323a5e7f9da2001e23323a5e7f93a2001e23323a5e7f939de5 72 (i - 888))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e2332475e759db6001e2332475e719db6001e2332475e6cb6cb001e2332475e6c9db6e21e2332475e6c9db6d71e2332475e6c9db6d51e2332475e6c9db6cf1e2332475e6c9db6cb1e2332475e6c9db6c71e2332475e6c9db6c41e2332475e6c9db6c21e2332475e6c9db6c11e2332475e6c9db6c01e2332475e6c9db6bd1e2332475e6c9db6bb1e2332475e6c9db6ba1e2332475e6c9db0b61e2332475e6c9daeb61e2332475e6c9dadb61e2332475e6c9daab61e2332475e6c9d9fb61e2332475e6c9b9db61e2332475e6c869db61e2332475e6c7f9db6 72 (i - 912))
          else
            if Nat.ble i 959 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e292c2d3e475e6ca21e292c2d3a5e7f93a01e2829313a475e6ca21e28292d475e6ca0b61e28292d3e475e6ca21e272d3e475e75939d1e272d3a475e7593a01e2729313a5e7f939d1e2729313a4771939d1e2729313a475e6ca21e27292d475e6ca0b61e27292d3e4771939d1e27292d3e475e6ca21e27292d3a5e7f93a01e242d3a475e75939d1e24292d475e6c9db61e24292d3a5e7f939d1e24292d3a475e6ca21e23325e7f939db6001e23325e6c7f9db6001e23324f5e71939d001e23324f5e6c9da2001e23324771939db6001e2332476c719db600 72 (i - 936))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e292d323e4771939d1e292d323e475e6ca21e292d323a5e7f93a01e292d315e7f939db61e292d315e6c7f9db61e292d314c5e6c9db61e292d3147719db6001e292d31476c719db61e292d31475e719db61e292d31475e6cb6cb1e292d313e5e7f939d1e292d313e4771939d1e292d313e475e6ca21e292d313a717f939d1e292d313a5e7fa2001e292d313a4c71939d1e292d313a477193cb1e292d313a476cb6cb1e292d313a476ca2cb1e292c313a5e7f939d1e292c313a4771939d1e292c313a475e6ca21e292c2d475e6ca0b61e292c2d3e4771939d 72 (i - 960))
        else
          if Nat.ble i 1031 then
            if Nat.ble i 1007 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e292d3a4c5e6ca0b61e292d3a4c5e6c98a01e292d3a476c71a0b61e292d3a475e75a0b61e292d3a475e70939e1e292d3a475e6ca0ba1e292d3a475e6c96a01e292d3a475e6c94a01e292d3a425e7f93a01e292d3a415e7f93a01e292d3a3e717f939d1e292d3a3e4c71939d1e292d3a3e477193cb1e292d3a3e476cb6cb1e292d3a3e476ca2cb1e292d3a3d5e7f93a01e292d38475e6ca0b61e292d383e4771939d1e292d383e475e6ca21e292d383a5e7f93a01e292d353e4771939d1e292d353e475e6ca21e292d353a5e7f93a01e292d32475e6ca0b6 72 (i - 984))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e292d3a717f939da01e292d3a5e7f93a0e61e292d3a5e7f93a0e31e292d3a5e7f93a0ce1e292d3a5e7f93a0be1e292d3a5e7f93a0b61e292d3a5e7f93a0b11e292d3a5e7f93a0af1e292d3a5e7f93a0a81e292d3a5e7f93a0a61e292d3a5e7f93a0a51e292d3a5e7f93a0a11e292d3a5e7f9398a01e292d3a5e7f8d93a01e292d3a5e7f8b93a01e292d3a5e7f8693a01e292d3a5e7f8193a01e292d3a5e717f93a01e292d3a5e6c7fa0b61e292d3a5e6a7f93a01e292d3a5e667f93a01e292d3a5e657f93a01e292d3a5e647f93a01e292d3a4c5e7593a0 72 (i - 1008))
          else
            if Nat.ble i 1055 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e292d3e475e6c75a21e292d3e475e6c71a21e292d3e475e6c6fa21e292d3e475e6b6ca21e292d3e475e6a6ca21e292d3e475e666ca21e292d3e475e656ca21e292d3e475e646ca21e292d3e475d5e6ca21e292d3e47565e6ca21e292d3e475471939d1e292d3e47545e6ca21e292d3e475371939d1e292d3e47535e6ca21e292d3e474c71939d1e292d3e474c5e6ca21e292d3e454771939d1e292d3e45475e6ca21e292d3e43475e6ca21e292d3e404771939d1e292d3e40475e6ca21e292d3d475e6ca0b61e292d3d3e475e6ca21e292d3a717f93a000 72 (i - 1032))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e292d3e476b71939d1e292d3e476771939d1e292d3e475e75a2001e292d3e475e6ca2dc1e292d3e475e6ca2d01e292d3e475e6ca2cb1e292d3e475e6ca2ca1e292d3e475e6ca2c31e292d3e475e6ca2bf1e292d3e475e6ca2be1e292d3e475e6ca2bd1e292d3e475e6ca2bb1e292d3e475e6ca2b31e292d3e475e6ca2b21e292d3e475e6ca2ae1e292d3e475e6ca2a81e292d3e475e6ca2a51e292d3e475e6ca2a41e292d3e475e6c969d1e292d3e475e6c949d1e292d3e475e6c86a21e292d3e475e6c85a21e292d3e475e6c7fa21e292d3e475e6c77a2 72 (i - 1056))
    else
      if Nat.ble i 1247 then
        if Nat.ble i 1151 then
          if Nat.ble i 1103 then
            unpackKW c0b0Dictionary 8 9 (unpack 0x1e292d3e4771939ddb1e292d3e4771939dcb1e292d3e4771939dc71e292d3e4771939dbc1e292d3e4771939dbb1e292d3e4771939dae1e292d3e4771939dad1e292d3e4771939da81e292d3e4771939da61e292d3e4771939da01e292d3e4771939d9f1e292d3e477193989d1e292d3e47718a939d1e292d3e477189939d1e292d3e477187939d1e292d3e47717c939d1e292d3e47717b939d1e292d3e477177939d1e292d3e477174939d1e292d3e477173939d1e292d3e476cb6cb001e292d3e476ca2cb001e292d3e476c98cb001e292d3e476c71a200 72 (i - 1080))
          else
            if Nat.ble i 1127 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e292d475e6c71a0b61e292d475e6c6fa0b61e292d475e6a6ca0b61e292d475e666ca0b61e292d475e646ca0b61e292d475d5e6ca0b61e292d47565e6ca0b61e292d47545e6ca0b61e292d474f5e6ca0b61e292d474d5e6ca0b61e292d474c5e6ca0b61e292d43475e6c9db61e292d41475e6ca0b61e292d3e717f939d001e292d3e5e6c7fa2001e292d3e5e657f939d1e292d3e4c71939d001e292d3e4c5e75939d1e292d3e4c5e6c9da21e292d3e4c5e6c989d1e292d3e477593cb001e292d3e4771989d001e292d3e477193cb001e292d3e477193a200 72 (i - 1104))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e292d475e75a0b6001e292d475e7593a0b61e292d475e6ca0b6e21e292d475e6ca0b6da1e292d475e6ca0b6d61e292d475e6ca0b6c91e292d475e6ca0b6c31e292d475e6ca0b6c01e292d475e6ca0b6be1e292d475e6ca0b6bd1e292d475e6ca0b6bb1e292d475e6ca0b1b61e292d475e6ca0a8b61e292d475e6ca0a6b61e292d475e6ca0a5b61e292d475e6ca0a1b61e292d475e6c9fa0b61e292d475e6c9dafb61e292d475e6c98a0b61e292d475e6c92a0b61e292d475e6c83a0b61e292d475e6c7fa0b61e292d475e6c77a0b61e292d475e6c75a0b6 72 (i - 1128))
        else
          if Nat.ble i 1199 then
            if Nat.ble i 1175 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e29313a475671939d1e29313a47545e6ca21e29313a474f71939d1e29313a474f5e6ca21e29313a474c71939d1e29313a474c5e6ca21e29313a43475e6ca21e29313a414771939d1e29313a41475e6ca21e29313a3d4771939d1e2931383a4771939d1e2931383a475e6ca21e2931373a4771939d1e2931373a475e6ca21e293135475e6c9db61e2931323a4771939d1e2931323a475e6ca21e292d5e7f93a0b6001e292d5e6c7fa0b6001e292d5e6c7f9da0b61e292d4c5e6c9da0b61e292d476c71a0b6001e292d476c719da0b61e292d475e7f93a0b6 72 (i - 1152))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e29313a475e6ca2b41e29313a475e6ca2b31e29313a475e6ca2b21e29313a475e6ca2af1e29313a475e6ca2ad1e29313a475e6ca2a91e29313a475e6ca2a61e29313a475e6ca2a51e29313a475e6c969d1e29313a475e6c86a21e29313a475e6c83a21e29313a475e6c7fa21e29313a475e6c78a21e29313a475e6c75a21e29313a475e6c71a21e29313a475e6c6fa21e29313a475e686ca21e29313a475e676ca21e29313a475e666ca21e29313a475e656ca21e29313a475e646ca21e29313a475d5e6ca21e29313a475771939d1e29313a47575e6ca2 72 (i - 1176))
          else
            if Nat.ble i 1223 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e29313a5e6c7fa2001e29313a4c71939d001e29313a477f93cb001e29313a4771989d001e29313a477193cb001e29313a477193a2001e29313a4771939d9f1e29313a477193989d1e29313a47717d939d1e29313a47717b939d1e29313a477175939d1e29313a477174939d1e29313a477173939d1e29313a476ca2cb001e29313a476c98cb001e29313a476c71a2001e29313a476871939d1e29313a475e7fa2001e29313a475e6ca2dc1e29313a475e6ca2cb1e29313a475e6ca2ca1e29313a475e6ca2bd1e29313a475e6ca2bc1e29313a475e6ca2b6 72 (i - 1200))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e2932475e6ca0b6001e2932475e6c9da0b61e29323e475e6ca2001e29323a5e7f93a0001e29323a475e6ca0b61e2931475e6ca2b6001e2931475e6c9db6d61e2931475e6c9db6cf1e2931475e6c9db6c31e2931475e6c9daeb61e2931475e6c9da6b61e2931475e6c9da2b61e2931475e6c989db61e2931475e6c779db61e2931475e676c9db61e293147565e6c9db61e2931474f5e6ca2001e29313e475e6ca2001e29313e475e6c9da21e29313e475e6c989d1e29313a7f939dcb001e29313a717f939d001e29313a5e7f9da2001e29313a5e7f93a200 72 (i - 1224))
      else
        if Nat.ble i 1343 then
          if Nat.ble i 1295 then
            if Nat.ble i 1271 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x1e2d3e475e759db6001e2d3e475e759da2001e2d3e475e6c75a2001e2d3a475e759da0b61e2d3a475e7593a0e01e2d3a475e7593a0a11e2d3a475e759398a01e2d3a475e759093a01e2d3a475e758b93a01e2d3a475e757693a01e2d3a475e6c75a0b61e2d3a475e647593a01e2d3a47565e7593a01e2d3a474f5e7593a01e2d3a474c5e7593a01e2d3a3e475e75a2001e2d3a3e475e759db61e2d3a3d475e7593a01e2d383a475e7593a01e2d32475e6c9da0b61e2d31475e6c759db61e2d3132475e6c9db61e2c2d3a5e7f93a0001e2c2d3a475e6ca0b6 72 (i - 1248))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x23292c2d475e6cb6cb23292c2d475e6ca0b623292c2d3a5e7fa20023292c2d3a476cb6cb23292c2d3a476ca2cb2328292d3a4771989d2327292d4c5e6c9db62327292d3a4771989d2326292d4c5e6c9db62223292d4c5e6c9db62223292d3a4771989d2023292d475e6c9db62023292d3a475e6ca21f23292d475e6c9db61f23292d3a475e6ca21e32475e6c9da0b6001e323a3e475e6ca2001e313a475e6c75a2001e31323a475e6ca2001e31323a475e6c9db61e31323a475e6c9da21e31323a475e6c989d1e2d475e759da0b6001e2d475e6c75a0b600 72 (i - 1272))
          else
            if Nat.ble i 1319 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x23292d3a474c71989d23292d3a474c6cb6cb23292d3a474c6ca2cb23292d3a474c5e7fa223292d3a474c5e75a223292d3a424771989d23292d3a414771989d23292d3a3e4771989d23292d394c5e6c9db623292d384c5e6c9db623292d383a4771989d23292d334c5e6c9db623292d333a4771989d23292d324c5e6c9db623292d323a4771989d23292d314c5e6c9db623292d313a4771989d23292c32475e6c9db623292c2d5e6c7f9db623292c2d4c5e6c9db623292c2d47719db60023292c2d476c719db623292c2d475e759db623292c2d475e719db6 72 (i - 1296))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x23292d3a4771989ddb23292d3a4771989dcb23292d3a4771989dc723292d3a4771989dc323292d3a4771989dae23292d3a4771989dab23292d3a4771989da023292d3a4771989d9f23292d3a4771989c9d23292d3a477189989d23292d3a47717c989d23292d3a47717b989d23292d3a477174989d23292d3a477173989d23292d3a476c7198cb23292d3a476c6f98cb23292d3a475f6c989d23292d3a475e6c9a9d23292d3a475e6c999d23292d3a475e6c989e23292d3a475671989d23292d3a47555e6ca223292d3a474f71989d23292d3a474d71989d 72 (i - 1320))
        else
          if Nat.ble i 1391 then
            if Nat.ble i 1367 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x23292d3a4c6cb6cb0023292d3a4c6c9db6cb23292d3a4c5e7fa20023292d3a4c5e759db623292d3a4c5e759da223292d3a4c5e719db623292d3a4c5e6cb6cb23292d3a4c5e6ca2d723292d3a4c5e6ca2bc23292d3a4c5e6ca2ae23292d3a4c5e6ca2ad23292d3a4c5e6ca0b623292d3a4c5e6ca0a223292d3a4c5e6c9dbd23292d3a4c5e6c86a223292d3a4c5e6c7fa223292d3a4c565e6ca223292d3a4c545e6ca223292d3a4c4f5e6ca223292d3a4c4d5e6ca223292d3a495e6c989d23292d3a477198cb0023292d3a477198a00023292d3a4771989ddd 72 (i - 1344))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x23292d4c5e6c6f9db623292d4c5e666c9db623292d4c5e656c9db623292d4c5e646c9db623292d4c565e6c9db623292d4c555e6c9db623292d4c545e6c9db623292d4c4f5e6ca20023292d4c4e5e6c9db623292d4c4d5e6c9db623292d474c5e759db623292d474c5e719db623292d474c5e6cb6cb23292d474c5e6ca0b623292d474c4f5e6ca223292d414c5e6c9db623292d3e4c5e6c9db623292d3e4771989d0023292d3e474c5e6ca223292d3a717f989d0023292d3a5e7f989dcf23292d3a5e717f989d23292d3a4f71989d0023292d3a4c71989d00 72 (i - 1368))
          else
            if Nat.ble i 1415 then
              unpackKW c0b0Dictionary 8 9 (unpack 0x232c2d3a475e666ca2232c2d323a475e6ca22329323a474c5e6ca22329313a4771989d002329313a474c5e6ca223292d5e7f989db60023292d4f5e6c989dba23292d4f5e6c989dad23292d4f5e6c989da423292d4f5e6c70989d23292d4f5e6c6f989d23292d4f545e6c989d23292d4f535e6c989d23292d4f525e6c989d23292d4c5e759db60023292d4c5e719db60023292d4c5e6cb6cb0023292d4c5e6ca0b60023292d4c5e6c9db6c023292d4c5e6c9dadb623292d4c5e6c9d9fb623292d4c5e6c819db623292d4c5e6c759db623292d4c5e6c709db6 72 (i - 1392))
            else
              unpackKW c0b0Dictionary 8 9 (unpack 0x292d313a4771989d00232d475e75989db600232d3a4c5e759da200232d3a475e75989dcf232d3a474c5e75a200232d3a474c5e759db6232d3a474c5e759da2232d323a4771989d00232c2d475e759db600232c2d3a5e7f9da200232c2d3a47719db600232c2d3a476cb6cb00232c2d3a476ca2cb00232c2d3a475e719db6232c2d3a475e6cb6cb232c2d3a475e6ca0b6 72 (i - 1416))

def c0b0MemoAt10 : (Nat × Nat × (Nat → List Nat)) := (1432, 9, c0b0MemoRead10)

def c0b0MemoRead9 (i : Nat) : List Nat :=
  if Nat.ble i 239 then
    if Nat.ble i 119 then
      if Nat.ble i 47 then
        if Nat.ble i 23 then
          unpackKW c0b0Dictionary 8 8 (unpack 0x31e233247719db6031e23323a5e7fa2022d3a4c5e7593a0022c2d3e476c93cb022c2d3a5e7f93a00229313a4c6c93cb0229313a4771989d02292d4c5e6ca0b602232d4c5e759db6021e2d475e75a0b6021e2d3e475e75a2021e29313a5e7fa2021e23323a5e7fa2021e23292d6a7fa201232d4c5e759db60123294c676c9db6011e3a47677593a0011e2d475e75a0b6011e2d3e475e75a2011e2947676ca0b6011e29313a5e7fa2011e234767759db6011e233247719db6011e23323a5e7fa2 64 (i - 0))
        else
          unpackKW c0b0Dictionary 8 8 (unpack 0x71e2d475e75a0b6071e29313a5e7fa2071e23323a5e7fa20629313a4771989d052d3a4c5e7593a0052c3e475e6c9da8052c2d3e4771939d052c2d3e476c93cb052c2d3a5e7f93a00529313a4c6c93cb05292d4c5e6ca0b605232d4c5e759db6051e2d475e75a0b6051e2d3e475e75a2051e29313a5e7fa2051e23324f6c93cb0429313a4c6c93cb032d3a4c5e7593a003292d4c5e6ca0b603232d4c5e759db6031e2d475e75a0b6031e2d3e475e75a2031e29313a5e7fa2031e23324f6c93cb 64 (i - 24))
      else
        if Nat.ble i 71 then
          unpackKW c0b0Dictionary 8 8 (unpack 0xe232d4f5e6c98ad0e232d4c5e759db60e232d3a477198ad0e1e313a477193ad0e1e29313a5e7fa20e1e233247719db60d232d4c5e759db60d1e2d475e75a0b60c2d3a475e7593a00c292d475e6ca0b60c23292d3a5e7fa20b1e233247719db60a2c2d3e4771939d0a2c2d3e476c93cb091e23324f6c93cb08232d4c5e75939d081e2d475e7593a0081e23292d5e7fa2072d3a4c5e7593a0072c2d3a5e7f93a00729313a4c6c93cb0729313a4771989d07292d4c5e6ca0b607232d4c5e759db6 64 (i - 48))
        else
          if Nat.ble i 95 then
            unpackKW c0b0Dictionary 8 8 (unpack 0x161e323a5e7f939d161e323a4771939d161e323a475e6ca2161e292d3a5e7fa2152c2d3e4771939d1429313a4771989d13292d4f5e70989d13232d4c5e759db6131e323a477093cb131e292d4f7093cb131e233247719db6131e23323a5e7fa212313a4c5e6c939d12232d4f5e6c989d121e313a5e7f939d121e313a476c93cb121e313a475e6ca2121e2d475e6ca0b6121e2d3e4771939d121e232d47719db6121e232d3a5e7fa2111e23323a5e7fa2102c2d3a5e7f93a00f1e23324f6c93cb 64 (i - 72))
          else
            unpackKW c0b0Dictionary 8 8 (unpack 0x1b29313a4771989d1b1e2d475e75a0b61b1e2d3e475e75a21b1e29313a5e7fa21b1e23324f6c93cb1b1e233247719db61b1e23323a5e7fa21a2d3a4c5e7593a01a2c2d3a5e7f93a01a29313a4c6c93cb1a29313a4771989d1a292d4c5e6ca0b61a232d4c5e759db61a1e2d475e75a0b61a1e29313a5e7fa21a1e23324f6c93cb1a1e233247719db61a1e23323a5e7fa2171e2d3e475e75a2162d3a4c5e75939d162c2d3a476c93cb16292d4f5e6c989d16292d3a4c6c93cb161e32475e6c9db6 64 (i - 96))
    else
      if Nat.ble i 167 then
        if Nat.ble i 143 then
          unpackKW c0b0Dictionary 8 8 (unpack 0x1e2223324f6c93cb1e22233247719db61e2223323a5e7fa21d2d3a4c5e7593a01d29313a4c6c93cb1d29313a4771989d1d292d4c5e6ca0b61d232d4c5e759db61d1e2d475e75a0b61d1e2d3e475e75a21d1e29313a5e7fa21d1e23324f6c93cb1d1e233247719db61d1e23323a5e7fa21c232d4c5e759db61c1e2d475e75a0b61c1e2d3e475e75a21c1e29313a5e7fa21c1e23324f6c93cb1c1e233247719db61c1e23323a5e7fa21b2c2d3e4771939d1b2c2d3e476c93cb1b2c2d3a5e7f93a0 64 (i - 120))
        else
          unpackKW c0b0Dictionary 8 8 (unpack 0x1e232b2d4f5e939d1e232b2d3a4793cb1e232932717f9db61e2329324771b6cb1e2329304f6c93cb1e23292d71819db61e23292d717fa0b61e23292d516c93cb1e23292d4f6c93cc1e23292d4f62939d1e23292d4c71b6cb1e23292d48719db61e23292d477bb6cb1e23292d4771b6ce1e23292d47719db71e23292d3a4a93cb1e23292d3a4771951e23273247719db61e2327323a5e7fa21e2326324f6c93cb1e23263247719db61e2326323a5e7fa21e222d475e75a0b61e222d3e475e75a2 64 (i - 144))
      else
        if Nat.ble i 191 then
          unpackKW c0b0Dictionary 8 8 (unpack 0x1e23323a4a5e939d1e23323a4971939d1e23323a495e6ca21e23323a4871939d1e23323a4771969d1e23323a4771949d1e23323a4771939e1e23323a476c93cc1e23323a4762939d1e23323a475e6ca31e23323a445e7fa21e23323a3e5e7fa21e23323847719db61e2332383a5e7fa21e2332363a5e7fa21e232f3a4771939d1e232d505e6c93ad1e232d4c5e75a0b61e232d3b5e7f93ad1e232d3b477193ad1e232d3a5e8093ad1e232d3a487193ad1e232d32717f9db61e232d324771b6cb 64 (i - 168))
        else
          if Nat.ble i 215 then
            unpackKW c0b0Dictionary 8 8 (unpack 0x1e2332475e6c9eb61e2332475e6c9db81e23324758719db61e2332474d719db61e23323c5e7f939d1e23323c4771939d1e23323c475e6ca21e23323b4771939d1e23323a5e7fa2ec1e23323a5e7fa2bd1e23323a5e7fa2b51e23323a5e7fa2a41e23323a5e7f969d1e23323a5e7f939e1e23323a5e7f939d1e23323a5e7f8fa21e23323a5e7f8ba21e23323a5e7f82a21e23323a5e7f81a21e23323a5e6a7fa21e23323a5e697fa21e23323a5e667fa21e23323a5e657fa21e23323a5d5e7fa2 64 (i - 192))
          else
            unpackKW c0b0Dictionary 8 8 (unpack 0x1e242d3a477193ad1e24292d47719db61e2332717f9db6001e23325e717f9db61e23324f6c93cbd31e23324f6c93aacb1e23324f6c9398cb1e23324f6c7993cb1e23324f5c6c93cb1e2332495e6c9db61e23324771b6cb001e233247719db6e91e233247719db6c71e233247719db6c41e233247719db6c21e233247719db6bd1e233247719db6bb1e233247719db6ba1e233247719db0b61e233247719d9fb61e233247717e9db61e23324771749db61e23324771739db61e2332476c71b6cb 64 (i - 216))
  else
    if Nat.ble i 359 then
      if Nat.ble i 287 then
        if Nat.ble i 263 then
          unpackKW c0b0Dictionary 8 8 (unpack 0x1e292d5e6c81a0b61e292d4f5e70939e1e292d4c6c71a0b61e292d4c5e75a0b61e292d3f4771939d1e292d3e5e7fa2a51e292d3e5e657fa21e292d3e4871939d1e292d3e4771a2c31e292d3e4771949d1e292d3e476c96cb1e292d3a477096cb1e292d3a475e70a31e292d31717f9db61e292d314771b6cb1e292c313a5e7fa21e282d475e75a0b61e282d3e475e75a21e2829313a5e7fa21e272d475e75a0b61e272d3e475e75a21e2729313a5e7fa21e25292d3a4771931e24323a4771939d 64 (i - 240))
        else
          unpackKW c0b0Dictionary 8 8 (unpack 0x1e29313a5e7f8ea21e29313a5e7f84a21e29313a5e7f81a21e29313a5e687fa21e29313a5e667fa21e29313a5e657fa21e29313a5e647fa21e29313a5d5e7fa21e29313a485e6ca21e29313a4772939d1e29313a476c96cb1e29313a476c94cb1e29313a475e6da21e29313a475e6ca21e29313a475e6c951e29313a435e7fa21e29313a415e7fa21e2931383a5e7fa21e2931373a5e7fa21e29313247719db61e292d717fa0b6001e292d717f9da0b61e292d5e7fa0b6cf1e292d5e717fa0b6 64 (i - 264))
      else
        if Nat.ble i 311 then
          unpackKW c0b0Dictionary 8 8 (unpack 0x1e2d3e475e7579a21e2d3e475e7576a21e2d3e475e6b75a21e2d3e475e6475a21e2d3e475d5e75a21e2d3e47565e75a21e2d3e47535e75a21e2d3e474c5e75a21e2d3e43475e75a21e2d3e40475e75a21e2d3d475e75a0b61e2d3a4c5e75a0b61e2d3a47637593a01e2d38475e75a0b61e2d383e475e75a21e2d353e475e75a21e2a2d3a477093cb1e29313b475e6ca21e29313a5e7fa2ec1e29313a5e7fa2bd1e29313a5e7fa2b41e29313a5e7fa2b21e29313a5e7fa2a51e29313a5e7f949d 64 (i - 288))
        else
          if Nat.ble i 335 then
            unpackKW c0b0Dictionary 8 8 (unpack 0x1e2d475e75a0a8b61e2d475e75a0a5b61e2d475e75a0a1b61e2d475e7598a0b61e2d475e7592a0b61e2d475e7590a0b61e2d475e758ba0b61e2d475e7576a0b61e2d475e6a75a0b61e2d475e6475a0b61e2d475d5e75a0b61e2d47565e75a0b61e2d474f5e75a0b61e2d474c5e75a0b61e2d3e475e75a2e11e2d3e475e75a2d01e2d3e475e75a2ca1e2d3e475e75a2bf1e2d3e475e75a2b31e2d3e475e75a2a41e2d3e475e7591a21e2d3e475e758ba21e2d3e475e7586a21e2d3e475e757ba2 64 (i - 312))
          else
            unpackKW c0b0Dictionary 8 8 (unpack 0x20292d3a475e70a2202332475e6c9db62023323a475e6ca21f29313a475e6ca21f23292d47719db61e32475e6c9dafb61e323d3e475e6ca21e323a475e70969d1e31475e6c799db61e31325e6c7f9db61e31324c5e6c9db61e313247719db6001e3132476c719db61e3132475e719db61e3132475e6cb6cb1e2d4c5e759da0b61e2d4c5e7593a0b61e2d4c5e6c75a0b61e2d475e75a0b6ed1e2d475e75a0b6e01e2d475e75a0b6de1e2d475e75a0b6c91e2d475e75a0b6c31e2d475e75a0b6be 64 (i - 336))
    else
      if Nat.ble i 407 then
        if Nat.ble i 383 then
          unpackKW c0b0Dictionary 8 8 (unpack 0x23292d4c6c88b6cb23292d4c6c86b6cb23292d4c6c83b6cb23292d4c6c71b6cb23292d4c67719db623292d4c676cb6cb23292d4c526cb6cb23292d474c71b6cb23292d424c6cb6cb23292d3e4c6ca2cb23292d3a4c75a2cb23292d3a4c71b6cb23292d3a4c6cbdcb23292d3a4772989d23292d3a4771999d23292d3a47606c9823292d354c719db623292c2d717f9db623292c2d4771b6cb23282d4c5e759db623272d4c5e759db623262d4c5e759db622292d4c5e6ca0b622232d4c5e759db6 64 (i - 360))
        else
          unpackKW c0b0Dictionary 8 8 (unpack 0x232d314c5e759db6232c3247719db600232c32475e719db6232c32475e6cb6cb232c32475e6ca0b6232c2d3a5e7f8ba2232c2d3a5e667fa2232c2d3247719db62329313a4c6ca2cb23292e3a4771989d23292d505e6c989d23292d4f71989dbc23292d4f71989dba23292d4f6c6f98cb23292d4f5e6d989d23292d4f5e6c9a9d23292d4f5e6c989e23292d4f526c98cb23292d4c71b6cb0023292d4c719db6d523292d4c719db6cf23292d4c719db6cb23292d4c719db6ba23292d4c719d9fb6 64 (i - 384))
      else
        if Nat.ble i 431 then
          unpackKW c0b0Dictionary 8 8 (unpack 0x232d4c5e759b9db6232d4c5e75909db6232d4c5e758b9db6232d4c5e757a9db6232d4c5e75769db6232d4c5e6a759db6232d4c5e65759db6232d4c5e64759db6232d4c565e759db6232d4c4e5e759db6232d4c4d5e759db6232d474c5e75a0b6232d464c5e759db6232d3e4c5e759db6232d3a4c75a2cb00232d3a4c759db6cb232d3a4c5e75a2cb232d3a4c5e75a0b6232d3a4c5e759dbd232d3a4c5e7586a2232d3a475e6e989d232d3a475e6d98ad232d394c5e759db6232d384c5e759db6 64 (i - 408))
        else
          if Nat.ble i 455 then
            unpackKW c0b0Dictionary 8 8 (unpack 0x29313a475771989d29313a474f71989d29313a414771989d2931383a4771989d292d4c5e75a0b600292d474c5e75a0b6292d3a4c5e75a0b6292d3a475e709a9d2729313a4771989d232d4c5e75a0b600232d4c5e759db6ed232d4c5e759db6df232d4c5e759db6de232d4c5e759db6cb232d4c5e759db6c8232d4c5e759db6c7232d4c5e759db6bd232d4c5e759db6bc232d4c5e759db6bb232d4c5e759daeb6232d4c5e759da8b6232d4c5e759da2b6232d4c5e759da0b6232d4c5e759d9fb6 64 (i - 432))
          else
            unpackKW c0b0Dictionary 8 8 (unpack 0x2d3a474c5e75a0b629313a4771989dac29313a47717d989d29313a47717b989d 64 (i - 456))

def c0b0MemoAt9 : (Nat × Nat × (Nat → List Nat)) := (460, 8, c0b0MemoRead9)

def c0b0Memo : (Nat → (Nat × Nat × (Nat → List Nat)))
  | 12 => c0b0MemoAt12
  | 11 => c0b0MemoAt11
  | 10 => c0b0MemoAt10
  | 9 => c0b0MemoAt9
  | _ => (0, 0, fun _ => [])

def c0b0Hints : (Nat → Nat → Nat → Nat)
  | 13, i, token =>
    let offset := unpack 0x3700 7 i
    let ending := unpack 0x3700 7 (i + 1)
    kwHintFind 0x18730064c61c802a1187100a4461c002e1186f0044c55cc01b315670054c558c005312730018c49c80341127100a0449c00361126f005c4499c0083125b0010c49680321125900c04496003811257004cc3dcc02130f6f0024c3d9c00a30f5b007cc3d6803c10f5900bc43d6003e10f57002cc3d3c00c30c730048c319c00e30c6600e8c319402c10c6401004318c00d30c5b0040c313c01430c4b000c4310c02310c4200c4c310403110c400108430fc01d109730068c259c01630963001c4256c0183094f00704252c001109430050424fc003309370030419cc0261066f00004199c0243065b0088419680273065900b4419600441064f00684190c012106370084418cc0091062b0018418a80283062900d0c18a003630627005cc0dcc0223037200b4c0dc4027103700110c0d9c01e3035b008040d5c0021034f006040d0c01010337007c40cd802f3033500f0c0cd003e30333002c40cac0041032a00c0c0ca40323032800e0c0c9c0131031f006c401cc0241006700944019802b3006500ac4019004610063003c4016c01e1004f00584012c0073004300384010802c3004100e8401000403003f0034400dc00a1002b00204007c0191001e00a8c00740293001c00b8c006c0111001300544003c0051 7 offset ending token
  | 12, i, token =>
    let offset := unpack 0x4f395517209bc66f2d3d932d650c97119208376648b413e25e480899041e63906a0c416a2984a8860f01a42c84a0780b80b800 11 i
    let ending := unpack 0x4f395517209bc66f2d3d932d650c97119208376648b413e25e480899041e63906a0c416a2984a8860f01a42c84a0780b80b800 11 (i + 1)
    kwHintFind 0x559c11c1156303f4c499c4c73125b13b4c495c04730f671314c3d944f510f6312ec43d6c4f130f570194c3d3c4c330f4e13e443d344f710f4c048843d2c4b930c671344c318c08130c5b0480c315c0d310c4f133cc31384ff10c4b02dcc310c4d3309670468c256c12010957034cc253c4d9309431374c24fc02b10937136c424d84fd3093513f4424d050110933132c4199c4e33065b13c44195c0651064f1384c190c4e51063f0044418dc4dd1063300acc18ac4d310367047840d8c0041035b0470c0d5c0fd1034f13ac40d384f330343138c40cdc11a1032b134440c9c0811031f131440c784f53031b12ecc019c4eb3006513cc4016c4ed10057011c4013c4e91004b02844010c4e1100371364400ac4cf1002913fcc009c0b71001f130c400784f73001d13e4c00701223001b12e44004c4c71156711444559846d1156511ac455900f21156303dcc499c4671126302544496c465112570104c3d9c46310f6611c443d8c13310f5b03b843d3c0ea10f4b0444c319c46110c6301ecc316c45f10c4f11144312c0b330c4303b04259c45d1095b116c425680f61095903c0425600f8109570334c253c4471094b01dc4250c42f1093f0084424dc4231093511cc424cc4191066711644196c45510657016c4193c0e81064b04fc4190c0e61063f003c418dc427106330094c18ac0e410367113c40d984a73036511a440d901141035b112c40d3c4411034b027c40d0c42b10337108440cac41d1032a12a4c0ca4477103280420c0c9c0af1031f100440c7447b1031b04344019c44d1005b11244016849f3005703944013c43d1004b03cc4010c4291003f017cc00dc41f100360418c00d40f4100340438c00cc0c91002b106c4007c0e210013048c4003c03d11567052cc55983b31156303c4c499c16d3125b0484c495c03b30f670584c3d983bb10f650ebc43d900d810f6304c443d6c17730f4f055cc3d343b710f4b042cc319c39b30c6301d4c316c0d030c57031cc313c0d230c4b02b4c310c39d30c3f007c4259c3a33095b0e7cc255c0571094f0e84c250c3a51093f002c424dc39d10933007cc199c3ad10663024c4196c3ab3064f0e9c419343b9106430e8c418dc39b1063301d4418ac1611062a0ebcc18a43bb306280360c189c131303670e9cc0d983b93035b0350c0d3c0d61034b002840d0c3a110337034840ccc0ad1032b055c40ca83b730327042c40c7c16d100670eac4016c3a91005a0ec4c01643b11005814044015c0e31004f03504010c39f1003f015cc00dc0d010033031c400ac1771001f052c400783b33001b03c44004c1211000f00ec4559c0bc1156303fcc499c37f112630124c496c37d10f67031043d8c01b10f5b0de443d640c610f5704bc43d3c0b010f4e032843d340c810f4c033043d2c34710c6703004318c18110c5b0ddc4315c08330c4f0d64431380da10c4b02e4c310c0b21096702f84258c0551095b0dbc4253c3571094302b8424fc009109370d14424cc02d306670dcc4198c0731065b0db44195c0911064f0d54419384791064d0e24419300f8106430d34418dc3431062b0040418a80e0106290378418a01021062704f440d9c0ba1036302ac40d6c0b61035a12cc40d6438110358043840d3c3531034b027440d0c34b1033702b040cac1551032a041040c9c1091031f05ac4019c0b81006303844016c0b41004f0d444010c3491003f019cc00dc0aa100360490c00d40ce100340498400cc0c51002b00484007c1491001e04584006c0ef10013047c4003c039115670b9c45598303115650c04455900a41156303e4c499c2fd1126301f4c496c0a211257010cc3d9c2f710f660c2443d8c12d10f5b028043d3c09a10f4b044cc319c2f310c5b0bc4431680dc10c57033cc313c09810c4b05fc4310c09210c3f00644259c2ef1095b0bac4255c0531094f02784252c027309430240424fc0071093706744199c2ed10663023c4196c2e91064f02704190c08e106370654418cc0711062b057c418a8417106290fc4418a01001062704ec40d9c2e51036612ac40d942ff10364042040d6c2e11034f0b6440d2c09b10343023040cdc18d103350cbc40ccc0a91032b054c40ca8495103290f5c40ca010c30327041c40c7c169100670b8c4016c2df1005a12b4c015c0df1004f02584012c0c3100430228400fc061300370058400ac1751001f051c400784af3001d0ffc4007010a3001b03b44004c11d1000f00dc461c82c7118710b0c461c02cb112720bec449982f911262010cc3dc830710f4e0c1443d3409410f4c029843d2411330c660cacc31942c910c640368431642cf10c4d0b6c425342d71064e0c3cc19342d51064c11d4418a8313306290c94c18a0327303720c7cc0dc42c11037011dcc0d342d310349026c40cd8321303350cb440cd032f3032a0c74c0ca4323303280ca4c0198315300650b14401904ff100590b34401342d11001e0c5cc00743113001c0c6cc61c8299112720a94449c4295112700a9c449682a3112590a744496008810f5a0b344319839310c650a6c431900ce10c410aec4196835d306590a7c419600f41062a0d84c0dc8387303710a4c40dc00f6303360e2cc0cd432b103340370c0ca8385303290e34c0ca038f300720da4c0198363300650a5c401904fb100620384c01683653004e0dacc0128055300360dd4c00a80c23001e0d9cc007435f3001c0e0cc00680ff100120decc00380491156709c4455942851156303ecc499c07e1126304ac4496c080112570114c3d9c27b10f6301fcc3d6c07a10f4f01b843d2c0b530c6701e04316c27910c5a0e3c4316428910c5803304315c0d130c4f01c04312c01710c4306b4431042b910c3f05f44259c2771095b09d44255c0511094f01b04252c005109430070424fc02930937066c4199c0761066300004196c2731064f01a84190c01a10637064c418cc06f1062b0574418a8415106290fbc418a00fe1062704e440d9c074103650a0c40d6c26f1034f01a040d2c09910343069c40cdc18b10336127440cd432910334043040ccc0a71032b054440ca8493103290f5440ca011210327041440c7c1671006701c84016c26d1005a12d4c01642871005804884015c0dd1004f01984012c063300430060401040881003f0304400dc1851002b05cc4007c1451001e12dcc00743fd1001c0440c006c0eb10013046c4003c0351156701584558c0f53126701784498c10f3125b0494c495c03f30f67018043d8c07930f5b014043d3c23b10f4d0a4443d2c0b130c6701704318c01510c5b01384316406410c57032cc313c04810c4306ac4310834110c410adc431000d810c3f05ec4259c05a10963000c4256c04c10957013c4253c2391094306d4424fc0233093706644199c0581066302344196c2491064f01184193428d1064306c4418dc1911063301b4418ac15b1062a104c418a43ed1062803f04189c13530367015040d6c04a1034f010840d2c00810343069440cdc189103361214c0cd4327103340400c0ccc0a51032b053c40ca8481303290f4c40ca00fe30327040c40c7c1651006701484018c05d3005b08fc4016425910057036c4013c0401004306844010847f300410a9c401001023003f02fc400dc1831002b05c44007c1431001e11f4c00743fb1001c03e8c006c0e91001304644003c03311566096c45594247115640188455840f53127109044499425510f65094443d8407930f4e0c1c43d3428f10f4c0c244319424f10c5909744310833f10c410ad4431003bb1096509344199424b106610234419383d93064d0a2c419304711062a0f74c18a43eb106280fb4c0d983e730365091440d90483303360fa4c0cd4325103340fc4c0ca83e5303290f4440ca03ef30065090c40164257100420f84c01042a5100400378c00783df3001d0f6cc00703e33187208cc461c422f1187008dc455c8241112720a044499827f112620114c3d3830510f4d099c43d300a610f4902d4c319838d10c6508d4431900ca10c4d09a4431042b31094d0994419383bd3064d098c4193046f1062a0f04c18a43d1306280f4cc0dc83cb3037108b440dc047b3034d098440d24099103360f34c0cd4323103340f5cc0ca83c9303290f3c40ca03d5300660f0cc01942311006413e44013425f100410a8c400783c53001d0efcc00703c73187107e4449c807c1127107ec449c00821126e04ac4499827d10f59084443d3426b10c660e14431941ff10c6403204313422b10c49005c4310833d10c410ac4431003b71094d089c42524005106590824419342231062a1034418a43e510628120440dc41f71034d087c40cd8491303350c7440cd04953032a123c40ca43c910328124cc01984873006507f4401904f71004d086c4012406330042122cc010429d100400410c00784893001d0fe44007048d3156707cc4558c04b3126700f04498c1271125b06f4449682371125706dc43d9c03810f630214c3d6c1c310f5a0b2c43d6420f10f58029043d5c0bb30f4f00a04319c03610c63035cc316c1c510c4f00984312c01310c4306a44310833b10c3f05e44259c0341096301344256c1c11094f00904252c0011094306cc424fc02f30937065c4199c1e510663022c4196c1bf1065a10d4419642071065803c84193c0221064306bc418dc18f1063301ac418ac1591062a102c418a43e31062803e84189c1371036700c840d6c1bb10357025c40d3c02010343068c40cdc18710336126c40cd431b10334042840ccc0a31032b053440ca848d103290f1c40ca011010327040440c7c1631006700c04018c0d91005b06e44013c01e1004b01a4c010c19f100420460400fc0bd100370050400ac16f1001f0504400784c11001b039c4004c1171000f00c4461c41d5112660974449941f5112640190449682351125907fc4496028910f5a0b244319837110c5a0d6c4313834f10c4a006c4310833910c410abc431003b510c3e0604424d40a81065a10cc419642051065803c0418d43311063101cc418a8409106290f84418a047f10366128c40d941db10364041840cd8499103350c6440cd04b11033102ac40ca848b10071074c401084d7100410a6c40100124100350c2c400784bf1001d0fdc400701183156507c44499825b1126500e84499006211261049c4496823310f6507b443d8408530f5a0b1c43d6420d10f580c0c431c41d510c6507a44310833710c410ab4431003b310965078c419941e110661022c4196843110659080c4196046d1062a101c418a43df1062811f440d984a110365076440d904a510336125c40cd43171033412bc40ca8489103290f1440ca04b7100710744401941d71004212fcc0104299100400458c00784bd1001d0fd4400704c131871072c449982531125a0110449641fb1125802084495810f30f59082c43d3423d10c660d84431941f510c6403184313422910c4900544310833510c410aac431003af1094d089442524003106590804419342211062a100c418a43dd10628104cc0dc41c91034d087440cd8411303350c4c40cd04173032a1034c0ca43c1103281054c0198405300650734401904f51004d08644012405d300421024c0104295100400380c00784073001d0fcc4007040b318700784449c024b1125801d843d602ed10c640db4431003ad1066c00084196045710628092cc0dc0457303340bb4c0ca00763006404784010036d3001c0784c61f01d111870075c449c02431125801c843d602e310c6402d0431003ab106581134418a024930370114cc0cd02e93032809ccc01904ef100400da4c00701dd31b7c06fc449f004611258098c43d602d510c700d54431003a7106280914c0df044f303340b94c0ca00743007013ac401000b63001c0764c6df01bb1127c01084496026110f580b4c431c035310c40035841960439106280108c0df043930354003040cd02d3303280984c01c04e9100400d4cc00701bb31b7c06e4449f004011258097c43d902cd10f580b44431c035110c400350419901c73065810dc418a004a3037c112cc0d8000e103340b84c0ca026f30070139c401003653001c073cc6df00241127c08944499022710f640240431c00ae10c400e944252000d106640398418a02253037c0398c0cd009030328089cc01c04e51004002b8c007002431b7c0088455902091127c08844499022310f640238431c034d10c54021c431003a31066410b4418a024d3037c1164c0cd02ef3032809dcc01c04e3100400dbcc00701e331b7c0080455f01c91127c08744499021f10f640230431c034b10c400e844199042b1062808e4c0df043f303340b5cc0ca026530070138440150089100400d5cc00701c131b7c0078449f021911264086c43d9008a10c700d244310039f1066410a4418a004c3037c1154c0cd02eb3032809d4c01c04df100480164c010036b3001c077cc6df01b31157c06d44559001c10f640afc431c034510c400e64424f001d30664109c418a02293037c10bcc0cd00923032808acc01c04dd100400d3cc007002631b7c06bc455f01b1115640068449e000631264084c43d902bd10c700d0c43100397106641094418a024f3037c1174c0cd02f33032801e0c01c011a1004c0754c01003713001c07a4c6df01a31157c0694455901a710f640aa4431c00ac10c4c0b3cc3100395106641084418a00483037c110cc0cd02db3032809a4c01c04d9100400d6cc00701c531b7c067c455f01a111564006043d902a110c7002a84310039110664107c418a004e3037c116cc0cd02f13032809e4c01c04d51003c0354400701e731b7c065c455f019911564066c4499019d10c7002a043130333106640390418a023d3037c03b0c0d00211303340b74c0ca026b30070134c401300b23001c00a0c6df00141157c060c4559018511264005843dc01d310f4c0aec431c030b10c4c0c344199041b106280140c0df045f303340bd4c0ca007a300701334401303753001c07acc6df016f1157c05c4455901731126405d443dc001210f4c05dc419900e210634072cc18a02533037c03b8c0d000a03032809f4c01c04c91004c0308c00701ef31b7c0564455f015b1156405744499015f10f70004043d3016110664103c418901293037c118cc0d002f73032801f0c01c04c51004c0de4c007003a31b7c0534455f014f1156405444499015310f70055443d30157106641004418a00443037c10ecc0d00094303240454401c04c31004c02c0c00701bd31b7c025c455f00081156402644499009b10f70027443d3000a10964027c424d00083067c027cc199000c10640026cc18d009930370028440d3009d30328025cc01f002a1007000b8401602171004c02184010008630034085cc00a002a3001000b8c6df008b1157c02344559000011264023c43dc009110f4c024c425f0002109640254424d008d3067c0254c190008f306340000c0dc00041034c0244c0ca008b3007000b04019003e10058085440130084100400210c00d02153001c00f8c004002c3 7 offset ending token
  | 11, i, token =>
    let offset := unpack 0x99e96494c91591090c9079018eb8d789f8688307f57be7867507387256ee6b667e6476105d95c15a957355b55454f54553b53452d5285114fa4e44d049949548f48a48546d43641f4083f53f03e83e23dd3d73d13cb3c73c23bb3b43ac3a73a239a37f34734033733032831a31330a3022fc2f62ee2e62e02c92bb2ac29028827827026725d25524e24523d22e22621b2122091f21d71cf1bf1b61ae1a519618b18317a17316c16315a15314b14313912a11c11410d1040fd0f50ee0df0d10c20b90b30ad0a509d09709008708007907206b06405604c04103202401900f000 12 i
    let ending := unpack 0x99e96494c91591090c9079018eb8d789f8688307f57be7867507387256ee6b667e6476105d95c15a957355b55454f54553b53452d5285114fa4e44d049949548f48a48546d43641f4083f53f03e83e23dd3d73d13cb3c73c23bb3b43ac3a73a239a37f34734033733032831a31330a3022fc2f62ee2e62e02c92bb2ac29028827827026725d25524e24523d22e22621b2122091f21d71cf1bf1b61ae1a519618b18317a17316c16315a15314b14313912a11c11410d1040fd0f50ee0df0d10c20b90b30ad0a509d09709008708007907206b06405604c04103202401900f000 12 (i + 1)
    kwHintFind 0x125b2b54c495c29530f5b2b3cc3d5c09d30f4f28e4c316c1e830c5701644313ca3530c4d2bbc4312ca1310c4328c4c3104af110c3f2834c256c1f01095728fc4253caeb3094b048cc250cae51093f07ccc24dc1ec109330384c196c1ec3065703844193cadd306432b6cc18dc1ea106330094418ac1e8106270164c0d6caeb10357048c40d3cae91034b05e440d0cae3103422bb4c0d04af31034007d840cdcadd1032b2b5440c9c2951031f28d440c78aef3031b284cc016cae53005707cc4013cae33004e2bccc0134aed1004c07d8c010cae11003f06bc400dcadb1002b2b3c4009c09d1001f28c440078af13001b28344004ca39115652a5443d68aad10f592a8c43d60aaf10f4d2a9442568ad33094e2b34c2508ad73093e0164424d81e61093228f4418a41e41034e2b14c0d34aa91034c07c840ca4ac110325048c40c78ac73005a2b2cc0164a991005807d0c00a4abf1002507cc40078ac93125b07384495c29b30f5b076843d5ca1110f4f2a0443d2c0f530c5b29ec4315c13130c4f07604312c23110c430730430fc1ff3095b07584253c1d41094b08ecc250ca6d1093f0154424dca53109352acc424cca3b1065b29dc4193ca751064b03744190ca6b1063f008c418dca57106330194c18aca451035b074840d5c0041034f074040d2c2911034329a440cdc1c41032b290c40c9c11f1031f28cc40c78b211031b28544016ca73100592a0c4013ca6f1004b02644010ca671003f06b4400dca511002b2904400a4abd1002707bc4007ca2f1001e2cbc40074b091001c07e04006ca0b1001328dc455981c810f4c0750425981e2309342c0c400701d830f4c0748424d0b01103600018400701d230f4c0738425941c6109590720424d0aff1001c0740c49601c410f6c0030c31981e2109342be440d981c63001c0758c318812b30c5a2a4443164a4910c582aac43138a93109362b0c424d4a8b109342b44418d4a8f1035a2c44c0d64a47103582c9c40d04a55103352a3440c78b133031d2c2c40c70b19300352a24400a4abb1001e2c54c0074b071001c2c6cc3d64a1f10f4e289443d34a2110f4c289c43138a2b106362a54c0d8812b1035a2a6cc0d38a973034d288c40d30b1f103422a74c0cd8a9f3032a0778c0ca4a2d103280780c0168aa730059287440160b2b300112a84c496c9dd312570a34c3d6c9e710f57007043d3c9e530f4b0254c316c1b030c571dcc4313c1aa30c4306c8430fc2bf3095b2784c255c11d3094f2734c250c9df1093f07b4c24dc1ac3065b277cc195c1ed1064f274cc19381b63064d06d0419301ba1064b08b4c190c9e11063f0474418dc9d7306330144418ac9d510627272c40d6c1b2303570afc40d3c9d93034b036440d0c1b01033f1dccc0cdc1ae10333008440cac9d7103270144c0c7c1ac1005b27944015c0951004f278c4012c261100432774400fc28d100372764400cc0d93002b274c400a81b43002906d8400a01ba3002708b44007c9cd1001306a84496c7873125926144495c28930f5b0658c3d5c76f10f4f245cc3d2c09130c5b2484c315c11930c4f2474c310c19a30c3f07a4c256c19c3094f249cc253898d3094b08a4c250c9333093f0134424dc92b10933246c4196c97d3064f25dcc192c0d11064325fc418fc1b51063724cc418cc04d3062b06684189c1e91035b069840d5c0021034f260cc0d0c97d10337067040cac92110327046440c7c1961031b1dbcc016c9831004f2604401389893004d2624401301f81004b097c4010c9771003f0344c00dc927100352634400cc2291002b24744007c9171001b02444004c787100112614c003c2891125b25ac4495c0a130f5b069043d5c76d10f4f250c43d3897110f4b24d44316c96710c57049cc313c94910c4e263c4313496d10c4c06a04312c1f730c4325344256c9651095708dcc253c94b109430678424fc0491093724a4424d899f1093324644196c95f1065703344193c9471064b06ac4190c93f1063f007c418dc931106330174c18ac92310627079440d6c95b1035705dc40d3c9451034e27f440d0c93b1033724b440cac91f10327045440c7c1941031b1dec4016c1a21005709744013c9411004324dc400fc0e5300372494400d8b1b300330894400ac1981001f24544006c08d100131e144003c2851125b06104495c8d910f5b23ec43d5c0a530f4f23e443d2c1a910c5b06384315c04710c4f06284312c76b10c43233c4310890510c3f23144256c188109571efc4253c8f51094b04b4c250c8d510942242c424fc1fb3093705f84196c18610657032c4193c1801064b0af44190c8d31063705f0418cc01d1062b230c4189c0613035b23c440d5c1131034f23a440d2c17510343234440d089f11034123fc40d001ba10337232440cac8c11031f1ec440c749bf1031b1de44016c18210057096c4013c8e11004b022c4010c8cd10037231c400cc0eb3002b22ec400a81f2300290640400a01f630027088c4007c15e100131e0c40048b2b3000f0a0c4496c7893125922844495c28b30f5b05e043d5c76910f4f227c43d2c09330c5b226c4315c11b30c4f05d84310c88310c3f07acc256c1741094f225c4252c22b30943221c424fc1b710937209c424cc7bd1065b22544193c8911064b03244190c8811063f006c418dc16e10633013cc18ac16c106270aec40d6c8931035705cc40d3c88f1034321fc40cdc82b1032b207c40c9c1111031f1ebc40c749973031b1dc4c016c88b1004f2224401348a51004b09644010c8791003f034cc00dc8231003522bc400cc2211002b20644009c0891001f1edc4004c78110012264cc00449913001006a0c003c2811125b21a44495c0a330f5b219c43d5c76710f4f20f443d3887110f4b20bc4316c86310c5704a4c313c84310c4e22cc4312c1f930c43211c4256c85f1095708e4c253c8451094b069c4250c8391093f010c424dc825109331eec4196c8571065703144193c8411064305c0418fc0191063720b4418cc05f3062b206c4189c2b71035b215440d5c1711034f20fc40d389eb1034d21ac40d301b81034320d440cdc8291032b207440c9c10d1031f1eb440c749bb1031b1ddc4016c84d10057095c4013c83b1004320c4400fc0e7300372084400cc21d1002b205c4009c0851001f1ed44004c77f100122c74c003c27d1125b1fec4495c28f30f5b203443d5c1c930f4f202c43d2c09730c5b20244315c76510c4f05a84310c16810c3f0b04c256c8071095707844253c8051094e24344252c22f309430598424fc7b9109371fa4424cc0411065b20044195c2b51064f1ffc4192c0c3106431fd4418fc053306370590418cc0171062b1f3c40d6c8031035705bc40d3c7fd103431fcc40cdc7e71032b1f3440c9c10b1031f1eac40c749b91031b1dd4c016c7f910057020c4013c7f71004b09544010c7ef1003f086c400dc7e310033036cc00ac7c11001f1ecc4004c77d1001227b4c00449c31001006e0c003c27b10f4e1f6c431387eb1095a23bc425581e31094e235c425088cb1093e011c424d88bf109321efc418a417a1034e276c40d347d91034c06d040ca48b710325044c40c749b7100651f54400d8b25300351f7c400d01f430029205440048b2330011270440040b2730f591e7443d387a110f4d1e7c43d307a310c4e1e9c425688dd106620354419689ad1064e2694419089a310636268440d389c71031e271440c741921031c06f0400d8aa5300351e94400d0af13001d244c4496c735112570a4cc3d6c74910f57026cc3d3c74710c5b1d144315c03d10c4f1d044313474b10c4b0b9c4310c71910c421d444310474d10c400558430fc7091095b1cf44255c5fd1094f1cfc4252c121309431c84425087591093f07c4c24dc7231065b1cec4195c1491064f1cbc4192c16d106431c7c418dc71310633004c418ac70710627015cc0d6c73310357077440d3c1541034e280440d0c7171033f068440cdc70d1032b054840c7c1261031b0ac44016c73110057094c4013c727100431c54400dc70b10033037cc00ac1501002a2abcc009c2171001f04b04006c277100130b544003c07f1125b1b84449686f5112591bcc4496014e1125709fcc3d6c6f110f57043cc3d3c6ef10f4b021cc316c6eb10c5a1be44315c2e510c4f1bb44310c14c10c3f0ae4c256c6e91094f1b9c4253875b1094b087cc250c14a1093f17ec424dc6c31093300ec4196c6e51065705ac4193c6e31064b02f44190c6d71063f0114c18dc6c1106330044418ac61110627041c40d6c6df1035a229cc0d3c6db103431b4440cfc19f103371aec40cac60910327076c40c7c1241031b0abc4016c6dd1004f1b64401388733004b09444010c6cf1003f0854400dc14810033031cc00ac1301001f17cc4006c275100130b4c4003c07d1125b1a54449646a9112570a1cc3d6c14610f570b8c43d3c6a710f4b023cc316c6a310c57045cc313c6a110c430508430fc1e73095b1a7c4253c69d1094e1d4c425346ad1094c05584252c227309431a34424fc039109371884424d46b71093317e44196c69b1065705a44193c6971064b02ec4190c68b1063f003c418dc62b10633012cc18ac60f10627041440d6c1441034f1a4440d0c6831033f067440cdc61b1032b181c40ca898b30327076440c7c1221031b0ab44016c6931004f1a3c401389733004b093c4010c6811003f033cc00dc13210033084c400ac6011001f04a84006c273100130b444003c07b1125b04a0c495c27130f5b0480c3d5c2ab30f4f0b3cc3d2c07930c5b1834c315c10330c4f17fcc310c60530c411abc430fc1d73095b18a4c255c0371094f1854c253467b1094b0844c250c61930937187c424d86b5309351ad4424d01581093317dc4196c6771065705f44193c6731064b02e44190c66f1063718a4418cc0373062b18344189c1031035b19bcc0d3c13e30343050040cfc01210337186440cac6051032a1abcc0c9c1d71031f048040c6c2ab1005b19ccc015c0b93004f19c44012c24d1004304f8400dc6151003619ecc00cc2111002b17fc4007c1281001b09c44004c2cf1000f01e44496c65d11257027cc3d6c13a10f570b8443d3c63d10f4e19ac43d2c62d10c5b19644315c12530c4f1904431386c510c4d19844313014e10c4b07d4c310c6451095b195c4255c2353094f190c4250c6371093f00d4424dc61d109361c04424cc5f51065b19544195c1811064f18fc4190c6351063f0034418dc62710633016cc18ac60b10627040440d6c1381034f18ec40d2c19b1034318bc40cdc6171032b180c40ca89ff10327075440c7c11e1031b0aa44016c64d10057092c4013c6391004304d0400fc0e330037184c400d8b1930033083c400ac12e1001f17c44006c26f100130b344003c0771125b16f44495c29930f5b172443d5c15910f4f171c43d2c16510c5b04684315c03310c4f170c4312c2df10c430438430fc5911095b04584255c5211094f17044252c12f309431684424fc1fd3093704404196c1141065702dc4193c5b7106430428418fc2f1106370420418cc00b1062b163c4189c0633035b16e440d5c1d31034f16c440d389f31034d172c40d301ba10343167c40cfc19910337165440cac58b1031f13f440c6c2a71005b04484015c2491004f16bc4010c59d1003f09b4400dc5931003303b4c00ac5891002a07d0400a411c1002807d84009c20d1001f03b84004c2cb1000f01d4449685b31125916a4449605cd112560a64c3d345c510f49029cc313411810c430430425345bf1064d16d4419240b710365169440d687e130359169c40d601b63034d16b440c745eb1004e1f74c01345ab1004c2cb4401242491002a1f7cc00a45d5100280640c559857110f6615d4425685d51095915cc4256011c1093515e440d988fd3036515bc40d901b61032a2404c0ca4585103282434c0c745e9100662394c01688db30056096cc01388e33004a0a5c401088e73003e032cc00a88f33001e0630c00488f73000e02944496c5631125705fcc3d6c0fc10f570b7443d3c54510f4b14c44316c55d10c5704d4c313c54710c4b080cc310c0f81095b156c4255c23d3094f15244252c0fd1094314e4424fc0311093714b4424cc51f1065b15644195c0b51064f15044192c2ef1064303c8418fc0091063714bc418cc0693062b149c40d6c5571034f150c40d2c1971034314d440cdc52b1032b149440ca89d110329160c40ca01b810327074440c7c4fb1031d179c40c6c2a51005b03e84015c2471004f14fc4012c26b1004314cc400fc0f13003714a4400d8b2710033082c400ac5231001f14744004c2c91000f01cc4559455310f5a159c425685bb1094e168c425280ff10942165c424f8033109361634424d457710934175c424c85211064f03d0418a41061035a27a440d645551035806d040ca89cf10329160440ca09ef10325074c400d8b251003515cc400d01f21002915fc4559056110f4e0400425601181036406a8c0ca07b3300582ca4400d015e3187003e0425901101037006b0c0ca07cf3003405e8c61c054510f6604004259810c1096404384255013f1065903d8419340fe1037006c840ca0801300340600c61c054111560054cc3d640f610f4d03f8425940f4109640428418a815a1037006c040ca0809300340628c61c00f21125a03d8425901081063c005440dc01ae103280590c00d017c31870149c4259010610940161c4196815a1037006b040ca07f13004005f8c61c051d10c6403b840dc01aa1033405a8c010018c30f59142c43d3851110f4d143443d3051310c4e146442538599106661ce4419880bf1065a1cb44193871d106421c44418f8013106361c14418c80573035a272440c789c51031d179440c701bc103190ac4400d8aa3300351454400d0aef3001d17bc43d644d510f4e136c43d344d710f4c1374431384e1106661cdc419881091065a1cac4195816d1064e1c6c419344d91064c1d3c4190870f106361c0c40d689bd10359134c40d609bf1031d17b4400d8aad3001e28b4400744f91001c0780c00642771125a12a4449644a31125812cc43d240a930c4d12bc425344ad1064d12ac418a851b10629138c418a075b10365127c40d688ad30359128440d6090d1034d129c40ca87a910329131c40ca08af3004e22a4c01344a51004c2c14400788ab30f6202a4c3d684b110c4212d4431040e810c4003a84250449d1064217644190449b10640176c418a8519106291384418a07591035a242440d6449310358242c40d044991032a1e9c4013449510041125c40078a2b1125b03804495c27930f5b038843d5c2b330f4f0b5cc3d2c08130c5b11fc4315c14530c4f03784312c21930c430368430fc1df3095b11e44255c0051094f11b44252c0b3109431194424dc4551093300fcc196c47710657057c4193c46b10643118c4190448d10637114c418cc0fb1062b0c14418a851710629137c418a0158106270ba4c0d6c4751034f037040d0c0d81033f003840cdc0cc10333073c40cac2ff1032a1d5cc0c9c2a31031f0c2c4016c473100570304c013c4691004d12044012c245100430358400dc0ca100330824400ac3111001f0be4400787553001b09a44004c2c71000f01c443dc00d8106280360c0d20014100642bf443dc00d610c4d0350418a00dc30354006040190afb100360348c49c00cc10c660390c18a00da303660350c0190af7112700328431680e4106280378c0190af51005a0348c3d6444710f4e113443d3444910f4c1144431384951064e174c4193444b1064c0470418a85151035a241c40d6444510358064040ca87a51006607b8401882631005a2b9c40138adf100422b64400f80e13002a070040078a291001a0a5440048a0f1000e02744496c425112570a74c3d6c43d10f5702b4c3d3c0c610f4b0b6c4316c42d10c570c544313c42f10c4b04ccc310c0c010c3f0804c256c4291095702c44253c41d109431044424fc003109370f54424cc0673065b109c4195c0f91064f106c4192c15d10643103c418dc3d31062b0c0c418a8513106291374418a0156106270bb440d6c42110357073440d3c0c41034d10fc40d0c4091033f065440cdc3cb1032b0bf440ca87a3103270a8440c7c3091005b107c4015c2431004f03084010c4071003f03bcc00dc0bc100351144400cc2071002b0c3c4007c2f71001e289c4006c267100130b144003c06f10f6610ec43d880ab30f5a10dc431084b510c41104c431000ea10c3d0804c250440d10642173c4190440b106401744418a851110629136c418a07511035a240c40d643fd10358241440d044051033d065440ca87a110041100c400d444d1001e289443d9843510f6200b443d6843110f590f9c43d600c810f560b6c43104415109410fec424f40031064d0fac419043f71062a1434418a44d7106281d3440d643e5103410fcc40ca879f100410fbc400f40ef300362b24400d4449100342bc440078a2110f5600ac43d380be10f4d0f9c43d300c810c411004425043f91064d0fa4419043f51062a142c418a44d5106281d2c40d943df103410fc440ca879d100410fb4400d8ac710035111c400d0aef1001e287c43d304351064c0468418a0745103580638400d01e8315700f8443d3043310c4c12bc41930118106281d0c40d6018c1032826c4400d01c030f4c10b4431080e61064c0458418a073d103580620400d01e630f4c10a441930114106281ce440d601861003407b0c3d304251066c0624419305bd106281cd440d608ed100342b54c49b01c530f4c1084419305b9106281ccc40d608eb100342b94c3d3041f1064c0448418a0731103580608400d01ee1002a06f843d300c41064c16c4418a0154100342b8cc3d300c21064c16bc418a072710358237c400d0ae710f64100443d3041510c72039841930110106281c8c40d9017e100340790c3d900be10f480f5c431300e81064c166c418a071910364233c400d0a3130f640fe443d603fb1093c001c41960108106281c4440d9017c10328268c400d01ea112580f2c4196058b10628054840d908bd100342b34449600bc106581624418a01501036422ec400c0233112640f1c449603c9106580418418a06fd1036405e840cd08b910040079040070a93315660e6c45594397115640e7c43d983a510c5a12dc4316439d10c5803a8431343a31062a1424418a44d1106281bdc40d9880f103650e5440d90811103361f2c40cd43c31033422d440ca879510329131440ca09951005a2664c0164399100582ae4401343a11001e266cc00744f71001c2674c496c38f11257051cc3d6c09e10f570b6443d3c09210f4b0dbc4316c09c10c5708fcc313c09010c4b0c4c4310c08c10c3f009c4256c3851095702bc4253c3791094b01acc250c3711093f0004424dc31b1065b0e0c4195c15b1064f02504190c08a106370c64418cc0f71062b0c04418a850710629133c418a014e106270bac40d6c09a1034f0dd440d2c19310343022040cdc317103350f0440ccc1cb1032b0bec40ca879310329130c40ca01a8103270a7c40c7c3071005b02604015c2411004f02384012c205100430218400fc0f3300370078400ac30d1001f0bd440078a1b1001b09944004c2c31000f01b44559038d10f71025843d340a8106281bbc40d9080b103282064c0070817315640e2c449c409610f4e02c8431604af106281bb440d9016a103281edcc0160ab71001c1ed4c61c0379115600554c3d340a6106281b5440dc07f51032821bcc0070839318700250455b018f30f4d029041908104106281b4c40dc07f31032805d0c007085d318700248455980961126602a043d980b21094d0298425040ae1064d0290419040ac10628053040dc01681034102a840ca016c3004d02884007081b318700240418a014a10370059840ca08273004d0280400d40ba1001c2094c61c008e10f4d0288431340a0106281b3c40dc07ef1035406f440ca08973003605c8c0070859318700dcc431900e8106281b2c40dc07ed103341e6cc0ca0799300642ad440070797318700230430f002f106281b0c40dc07e91032805b8c007082d318700dc443d680ae106281afc40dc01641032821b4c007017031870022843d680ac10c4804f441968104106281af440dc07e7103282254c007085331870022043d680aa106281aec40dc07e51033422c440ca087d30048054440070841318700218418a0148103701f8c40ca08913003c035cc007085130c5a113c4316436510c5811444310436d1062a141440d9435f103361f2440cd43bf1033422bc40ca879110329130440ca098d1006626acc01689a7300590d8c40160ab11004a0354c00d89af3002a26c4c00789a93001d13d4400709b53001226ccc61c03551127001f84496035710f580dec4319044310c4012444196056d1062802d8c0dc057d303340ed4c0ca03b3300642a1c401003db3001c0ec4c61c0351112700d4c4496007c10f580e444319044110c40123c419c01021065815ac418a03ad3037015ecc0cd03af3032802d0c01901dc100400f64c00703ab315650cec43d3434f10c5a10644316434310c580320431083d110c410dac4310048b1064d0d2c418a8503106291334418a06ab103650ce440cd87c7103350ef440cd08a31032a1e3c40ca44bf10328261c401689f5300590cfc40160a851004227e4c01043611004006f0c00789f73001d13cc400709fb30f71017043d3407810c5810e4418a06a710334227c40ca09173005829fc4007091530c7101684319406410c5803184313407a1066501884193407210628051840d940601034d01b040cd0178103280658c01c4058100650178401601da1004d01a04007019430c5810c443100489106281a9440cd089d103282444c0160a7d100400648c007090f315640d04449c405c10f4e02c04316042b106281a8440cd0176103282474c0160a791001c0660c49c405a1126501904316042310c40121c419b0008106281a7c40cd0899103280670c01601d61001c24b4c499406210c58106c41980161106281a6440cd0893103280698401601d21001c255cc499406010c580310418a014410334223440ca097b3005829cc400709453127101604499405e10c580308418a069310334222c40ca09831005829c4401009ab3001c254cc55c805a1127201e843190417106281a3440cd08851032824ccc0190a6d1001c24c4c559805c1126601e043d980b010c6403004253407410941021041934070106410208418a01421034d01a840cd0883103280668c01901cc1004102004007092331560055cc3d3407410c641044418a068910334220440ca096f3006429ac4007093f3127201c843d3407010c64103c4315013b1066e0000419080f0106281a1c40cd087f1032825f440190a691001c2564c49c806c10f4d01a843190409106281a0c40cd087b1032825e440190a6710054053c40070947315720160449c806810c64101c418a06811035406ec40cd08791032825dc40190a651001c2554c318802b10c4e0ffc431083cf10c410da443100485109350f1c41934349106350f14418a850110629132c418a067b103361f1440cd43bb1033421dc40ca878d100590cc440108a4d100410d7440100aaf100350edc40078a191001d13c440070b19112650cb443d3839310f4d0d3443d303a910c590ccc431083cd10c410d9c431004831064e1594419343471064c15a4418a84ff106291324418a0679103361f0c40cd43b91033421d440ca878b1032912f440ca0975100590cbc40108a4b100410d6c401001e01001e285c400744ef1001c2c5c455c40381156501104310047d106281834c0cd061130328183cc01006ff3001c182cc31c403610c6501204313407610c400388419940461064d01b8418a01203036500f840d34056103340490c0ca01223007100d04019403a1004d0150401001263001c0478c49c40361126501204310047b1066c0614418a0629303341ae4c0ca062b300401c1cc007062731565010843db014130c4011e4418a0667303341b04c0ca0669300401c4cc00706353156501004499404610c6c04e4431004771062819d4c0cd06e5303281a6cc010072f3001c1944c3dc403810f65011043d6405210c590140431000e01096501084256404e106650100418a01283036500f040d6404c1033417ccc0ca012a3004004b0c00705f13156500f04499403e10c4011d4418a066f3035a04f0c0d28010303341b34c0ca06853006c05344010071f3001c18fcc49c40341126500e8431004731062819ccc0cd06e3303281a5cc01007293001c193cc61c803811572014843d303a710c4011c4418a05ff3033404c0c0ca0601300401becc007012e3157201404310046f106281854c0cd06b13032804c8c01001503001c184cc55c804e10c4011b4418a0663303340520c0ca0665300401c2cc00701343157201304498001a30c400370418a013e3037204f0c0cd06c73032819f4c01007153001c18e4c55c80361127201d8431903ff10c40119c418a0619303341accc0ca061b300400548c00706173127201b8431004631062819b440cd06df303280510c01001543001c192cc31900be10c401184418a05df30334178cc0ca05e130064298c401005e53001c1774c49c805610c400360418a014010348069440cd06c93032819fcc01007173001c18ecc55c8034112720150431000d61062804f840d50016103341b6cc0ca0691300642984401007253001c1924c61c0323112700cd44496034510f580e44431903e310c401174419c053b10658152c418a065f103701d8cc0cd075f303280570c01901ca100401d84c007075d30f71008043d9402a10f58027843d3403210c6500a0425940261094d00c0419600fc1064d00b8418a013a10365009040d3402c10334219c40ca01a410f580e244310045b10658157c418a065b10334219440ca096910040077840070b0d3127100804499402a10f580e1c4196055d10628196440cd086310328259c4499402810f580270419b018310658156c418a065710334216c40ca0965100650088400d40b811265009843db014330f580e144196055910628194c40cd0857103282574455b01c731265009043d6009a10658155c418a01381034e058040cd084f10328254443d6009810c650088419600fa10628193440cd084d103280688400d81c2118700c84449c004a112580cf443d6038110c640f6c431000d0106581544418a0136103701f4c40d6016210334212c40ca094f10064297440100a093001c281cc61c031f112700cac4496006610f580dfc431903d910c4011644196054f10628191c40dc07d110334212440ca01a010064296c40100a053001c280cc61c0321112700ca44496033710f580df4431903dd10c4003384196054d1062803b0c0dc054b303581f5c40cd04e930328139cc0190a591004013acc00704e5318720080449c803210f580ddc431004571065803e0418a064510334211c40ca094d100402a4c43d9008c10c4800a4419905391062818dc40cd0837103280678449c803010f640dc4419900f21062818cc40cd01701032824f4449c802e10f640228431501371066414dc418a06311033420d440ca093b1001c2c3c449c802c10f640220419905351062818bc40dc81601033420cc40ca093910054052c43d900861066414cc418a01341033420c440ca09371004803a4c3d6808410c640f54418a06251033405b840ca092f10064295c4007019e3126c0028c3d6808210c640f4c419680f010628188c40cd082b103280670401901c41001c258cc3d6808010c6402f0418a013210334208c40ca092710064293c40070961318700078431680ba1062804c040dc07c11032805d8c01681723001c2184c499001e10c7202e0419905231062804b840cd0813103280660401c81c2112580c3c419600ee1062817bc40d9015e10328244c401c81be1004007004496030310658143c418902f3103641ec440ca01921004028d4400701de3187006e4449c00161125806ec43d601bd10c6406fc43100018106580704418a001a10364070c40d001c51031c071c401c04ed300340d64c00a032731870068c449c01a510c400050418a01a53036406cc40c701a3300701f5c401901621001c1f5cc0040162312700038424d000e30658005040d901b1100700338401900d01004c117c4010049110034117cc00a00ce300100340c3d3000e109340048419c80103065806944190019f306340674c0d301a130328066cc01c03291006401284013007e1004002d8400d04bb1002803b04004013631870060c449c018511258002043d6018710c6406244310018b106700634418d018f10628002840d9000c1034006444016053d100280c94c004031d3125800104310017b10670001840ca000430064296c401601ca1004c297c401001dc100340770c00a0a5f300100728c496016110f58058c4310016710634058cc18a01613036400184016053b100400408400d01023001c14ecc3d9015d109700584425680001093405a44190017310634000840d900041032805dcc0190066100580d144013007c1004002d0400d04b91001c0570400401a03 6 offset ending token
  | 10, i, token =>
    let offset := unpack 0x25247e8a911e1c43285f0ae1242083b0660ac0c81501a01bff7f2fd5f93ee7d6f9df1be07baf61eabd179ef15cd3726c8d59a6342678ce59b30f616c2583b01600bf17caf75e4bc1772df5bab696bad45a4b35652c7588b015eaba570ad1592b1560ab5552a754ca914f29c532a4547a694849011ea3b4288490820f416821022003f87e8fb9f33d67a8f39e53c6784ee9da3ae754e89cc3926f0dc9b63666c0d69aa34a68ccf19a32e654c798d316620c3984304600bf17c2f25c4b41662c8584af15a2ac544a714b28a5089f13a26c4c89712424247c8e11a2304588991121640c811022023fc7f0fe1fc3ec7d0f81e43b0738e31c63786c0d419c32c620bd1742e85b0b415a294528a5148290520a3142284508a11342604b09412624c4989312223c4788d11a2244088110220440881102200400801002003f87e0fa1ec3d87a0f41dc3a8750de1882c0520981141e8390620ac1081b02803002000 11 i
    let ending := unpack 0x25247e8a911e1c43285f0ae1242083b0660ac0c81501a01bff7f2fd5f93ee7d6f9df1be07baf61eabd179ef15cd3726c8d59a6342678ce59b30f616c2583b01600bf17caf75e4bc1772df5bab696bad45a4b35652c7588b015eaba570ad1592b1560ab5552a754ca914f29c532a4547a694849011ea3b4288490820f416821022003f87e8fb9f33d67a8f39e53c6784ee9da3ae754e89cc3926f0dc9b63666c0d69aa34a68ccf19a32e654c798d316620c3984304600bf17c2f25c4b41662c8584af15a2ac544a714b28a5089f13a26c4c89712424247c8e11a2304588991121640c811022023fc7f0fe1fc3ec7d0f81e43b0738e31c63786c0d419c32c620bd1742e85b0b415a294528a5148290520a3142284508a11342604b09412624c4989312223c4788d11a2244088110220440881102200400801002003f87e0fa1ec3d87a0f41dc3a8750de1882c0520981141e8390620ac1081b02803002000 11 (i + 1)
    kwHintFind 0xf4f068043d2c11530c4f0668c312c37f10c430e54c30fc0593094f0e2cc252c065309430690c24fc0ef109370670c24cc0db3064f0678c190c1a41063f03bcc18dc38f30633008c418ac38d106270e2440d3c391303430e5440cfc059103370e4c40ccc0b51032b0e3c40c9c0233031f067040c6c0db1004f06884012c000100430680c00fc115100370e44400ac19e1001f0e2c4006c0651001306684003c37f30f4f0dbc43d2c11330c4f0dec4312c08310c430de4430fc08d1094f06584252c01f109430dd4424fc2d7109370608424cc2d33064f06484192c333106430dcc418fc063306370620418cc3471062b06184189c04b3034f063040d2c049103430da440cdc180103330b6440cac17e10327004c40c7c17c1031b0084c013c36b1004b035c4010c363100420e1cc010437d1004006a0400dc3591003302c4400ac3531001f0d344006c039100130cbc4003c2d11065a0638419583311064e0dc441928063306420d6c418f80d930636061040c7434f103190084c01383833004d0d24401301a63001d0d2c4496433b10c4e0d044193836d106420d74418f8061106360d54418c801f1062a05e8418983311031d05e0401383853004d0cf4401301a61001d0d14400640d710c5905a8424d81683065905a0418a416a3034006484013019230c400c0c40d0018a1004c0640c31602ff1096605a0c0d00186100580630c31602f510c4c0bdc418c00111034c05f840c702f53005805f8c00702f73096605a8c0d3017c100580658c007030930f580bcc40d3017a100580638c3d602ef1034c05e040c702fd300580610c3d3015c10c600028c0d601643001c0598c25342e7103420c9cc0d042eb103400d0c40c78329300290bb44007832b3001d0c7c4007032d3034c0cfc4007032130f4c0558424d031b1036405d04007016030959054040d6414e1001c0668c310815e1034d055040cd415c1001c0690c496414c10f59054042538166109340c6440d800081001c0678c49681521095a0598424d03171001c069043d6414e10354022c400701a210c4d05504310c14a1033605c8400701a0309590530425341521001c06804316815e1035b052840cd415a1001c0670c3d302e5109340c4c40d903351001c0660c3d301521095805904007015430f4c0530425601641001c05c8c3d8000c30c5a05704313815a1035a05c84007019e10f580520425901621001c05b0c3d302df1034c05c0401601943001c0c1cc0d3016e1005805d8c31342b310c420adc431042b510c400ae4425082bd106420afc40d382c51002a0ba4c00a42bb100280c2cc3d3c13210f4b0a5c4313c2ab10c4b02044310c2a910c3f00884253c13c1094b00744250c1381093f07a4424dc12a109330a2c4193c1361064b09544190c2a51063f01acc18dc293106330384c18ac12c1034f04d040d2c0471034304b840cfc1231033704a040ccc1ef1032b049840c9c00d1031f0a2440c6c02b3004f04c04012c101100430a6c400fc037100370a44400cc10f1002b0a344009c0573001f0a14400781a63001d04f8400701a81001b03b44004c10a10f4f0a0c43d2c09330c4f0a044312c1e710c4309c4430fc2671094f09fc4252c0693094309d4424fc0df3093709cc4193c27d1064b03c4c190c2771063f032c418dc26b10633006c418ac26310627094c40d3c27b1034b011440d0c26f1033f07b440cdc12210333002c40cac26510327009cc0c7c25f1031b04844013c2791004b03fc4010c26d1003f0434400dc26910033013cc00ac2611002703ac4007c25d1001b00d44004c2511064e0abc419342591064c04f840d6c1201005a0a9cc015803d1004e0a64c0128101300420a74c00f8119100360a7cc00c80473001e0a8cc004813a3064e0a84419280d5106420a54418f805f106360a3c418c801d1062a0a1c4189825510343043840c741241002a0e5c400a42591002806984007425b10f620078c319811810c5a0468419681203065804a84192006f10367044040d34112103410450c00a012e3125401fcc3d8802030c6704304313411210c410450c196410e1065804a040d981183031e0470c00a013831263007043d9811230f4e04484196012610330003c400a012630658049040d3811c3003404b0c256010a103660468c00d013a30f4f092c43d2c07730c4f04204312c1e510c430408430fc2311094f09244252c0f53094308f4424fc21d109370400424cc0191064f091c4192c0431064308fc418fc0b73063708e4418cc0071062b08844189c0d31034f091440d2c08710343041040cdc2371032b087c40c9c05d1031f03b840c6c1eb1004f04184012c0fd1004308ec400fc0e91003708cc400cc0533002b03c04007c21b1001b00cc4004c1f11000f042c43d640f410354022440c780f43004c0688431301081031f03a0431301061002a05b0c559022510f6408a443d300f810c4c0904401602e3300340b1cc316010010f600010c31380fe1031e03d8c016019e1126703a8c25980fe30058067043d600f01006605b0c499c0ec10f4f03a840d980f43034203d8c016019a1126703a043d600ee10f4c0864400d030530c42082c4250820f103420ab440d042091034004f84016819030056040cc01383773004a00ec4010835f300360d9cc00c80493001e0650c00483653000e044c40d0013c1002805f0c25002131034004e8400a01703034004e04018007d100280600c24d80e61034004d8400a017a3034004d0400a018630f600324c18dc0de10360027440d00132100280620c0d00130100280640c00781763095401c4c0d0012e100280608c25980e61034004b0400a0178315670378418c00091034c0498400a017e3034c0490400d0184300100ce4c25640da1062b0360400400ee3125807fc400400f030f590368418a40dc10360026c400401043093403904004014630358048840040100312670360425980dc100100408c31080d61094c084c4004025130c5a0358418d40d410010097cc004026330c4e0350400401223156407dc43d901f910934038040c702c1100580e04400402cf30f640330431600d21034c042840198176300340650c31601dd10664077c419380ca10628078440cd02071032808b4c01601981001c089cc19900c6103700470c3d3c08a30f4b0424c313c08230c4b047cc310c12930c3f00c4c253c1cf3094b01ccc250c0b83093f039cc24dc0ba309330344c193c1d71064b02444190c1d51063f0104418dc1d11062b073c4189c0731034f0744c0d0c0c230337031040ccc00e1032b02e840c9c0d11031f020840c6c11f1004f0754c012c04130043074c400fc0fb100370308400ac0b810027039c4007c08a1001b04244004c1291000f00c443d3c1c110f4b045cc313c1c910c4b00fcc310c0b610c3f04b44253c1c51094b059c4250c1c71093f019cc24dc0b2109330374c193c1c31064b01e44190c1bb1063f0214418dc1b710633000c418ac1ab106270094c0d3c1bf1034b033c40d0c0b41033706d440ccc0ab1032b06a440c7c0801031b04744013c1bd1004b03e44010c1b91003706cc400cc04d3002b02c04009c0e51001f02204006c10710013049c4003c02f10c4002d040c7814410f4c06a440c78142100280becc3d300b01001e0560c3d3c19f10f4b01d4c313c0aa10c4b04ac4310c0a610c3f06044253c19d1094b03ccc250c0a41093f0594424dc18910933005c4193c19b1064b02544190c1911063f00a4c18dc187106330004418ac16b10627016c40d3c0a810343063440cfc0a910337060c40cac16910327033440c7c07e1031b046c4013c1991004b03dc4010c18b1003f038c400dc0a2100330144c00ac08c1001f058c4006c1051001304944003c02d11564029840c7c07c115640290400a40ae115640288425300b610359027040c7c07a1001f021843d6409c1094c02d040c780fa3095802c840c7c0781003502804007c08410f660268424d00c41033c02bc40c7809a30f660260424d00c210348005040078096303480048400700d030c4c02a840d6408e1031f01c8449800c730f590238431300a81031e05004559016d10f64025043d3017710c4c065c425601ad1093402f0419340921034c0b04431600a210c4e0280425600b01001e03c8c559008c1094e02b843d6008c103280b0c43d30088100360560c499c08610f4f0210431600881004203c8c499c07430c4002284013809630f4c020040d681441033605084559007e10f4f01f04499c07a10f4f01e0431600801036603e8c559c0741126701d8431000821035a0260c0d3809a3126701c843d6007e10366050040d382b11034d057440d3013e1005a0628401581031004e0d84401083571003e0444400d835110032012cc0078170100120b544003803910c4201b840d3013c1002806584310806c1034c04e8400a01941093601c040d30136100280638419080c81034c04d0400a018c1034c04c0400a018a1001e05b8425980701035804b0400a018410c6601b8419340681064101a840d6012a1002806084316006c103640480c313406810c4101a8419980c81035804a0400a018010f4e01a0418c0005103580498400a017e1064e031840d601241003405e0461c006210c4c019043d3015510c4c055c424d015f10328056cc0c701593005805d04256006c1036404684259006a103700450c310405c10641016040ca02811032809e443d9805c1032809cc400d03391096401a040dc011210628031840d9010e10f66016040ca012210f6c0008c31300601035804284019816e1003405c0431000561062805c4c0d980903034c093c40cd01953032805ccc01001af3001c05b4c18a815310629052c418a01db1034e085440d341431034c085c40ca81f5100410514400782dd10628076440d602111064001c040d600e610f700148418a00543004c0388c18a00823034101404010404e10c4d0128418a008a3034d012040cdc042112660128418a00b83034d011840cd405411266012043d5001630c4d0118418a00c2303360300c18a00ba300410130400d405210f660140418a00c41033c02b443d9804e10c410130418a00c2103480040401603151003602f8c3dc004c106280300400d00e2312540060c3d900461062802f840cd00e210f640110418a00bc1034c03804016031110f6404fc418a00563034c08344016030f115670108431680541062802e840d680c030c4e0148418a00b8100580c34401380be3064104dc418a8151106290524418a01cb1035904d440ca81f3100360bc4400d413b100340c2c400782db1062802d840d3403e1004d00f043d3403e1062802d043d3403c1062806e4400d03011062802c8400d40401062806c4400d02f910c4e0100418a00b01187000e0418a00ae1004c0390c3d6003a10064058843100141106280278c0cd01933032805f4c01001cd3001c05ecc31601331066405644193806610628068440cd02071032803f0c01601601001c08bcc0d900d6103700350461c00341064c0190461c00301187000b841900064103280370c61c002c1187000a8400d00e430c5900a0419040361062802a840d640261034100c840ca010810f5900a04198009710628067440ca0249100590090400d403a10f590098418a00a810342034840cd020510328090c4316402410628066440ca010610036052043d3402e106420188418a018f103280410400703251064d00b84190403410628029840d040301032804084013402c10628029040ca023d1004d00a8400d403810f4d00b04313402a10628062c40d500b91032808ec400d814610c3c0054418a018910328040043d9803610f5a00d04312006d1065a0188418a01851032808dc4007032310f6600c843d6803010628060c40d980d210334080c40ca02351004801ec418a00a21032808cc400f005530f6c0018c19300601032803f84019015a10c640100418a00a010c400504418a009e1036602b0c0cd01a7303280694c01001ad3001c068cc31601391066405544193805e1062805e440cd02011032803f0401601561001c0934c010014230640018040ca00fa100400510c31601331064e0168418a01751033407f440ca00f8100580b8c400702c93032803d8401601501032803d04016014e10c5800f8418a009c10c5800f0431000501062802684310004e10628026040ca00f21004005604495001a30c400120418a00961036403404310004410628025040d980ce1034c07e440cd01fb1032808ac401002cd3001c0b2cc0d600d01064c01704196005810f5800d843d6003210364033043d6002810f580098418a008e1034c033043d600241003405884319803a10c5a00e0418a008c1032803c0401981481005a051843d9402010f4d0078c25600221066500784193402030643007040cd002230058045840100257100340478400a011e3001c095cc00401163156402ec43d9001410f4c02f4431300bf109580304424d00161064d004840c7801a100640534c00a013130f640040418a001610358031440cd801810064053cc00a013d30c400040418a001410340030c40c700c71003405fcc00a016f30f6402b4418a00ad3035802cc4019020d1005803804007020d300100380c310000e1064c02bc401901711005802504010009e100340278c00a0171300100250c01c0090100640248400d00ac100100338c24d000e1064c02b44019013f1005801104010014110034051c400a00561001002f0c3d300081095a0028424d00a51031c0030401303371001c0b84c559009f10f64028443d3000410c4c028c4199400210629001840d6000c10334029c401301e33001004bcc316009910634026c418a0004103580020400a016110010088cc3d3008b10934023c40c7008b3004c0cd4400d01741002805d0c004033530664022c40ca0000100580b8c401302e5100400558400d0160100280c744004019810664022440d600001005803e04013022d1004003f0400d00fc3002808b4c00400f83006401684010005e100340198400700ca1 6 offset ending token
  | 9, i, token =>
    let offset := unpack 0x2b14ba4d1a89419e4e26934994c6592b954a24f2591c8a43208f472371a8cc6631178b4562711874361b0c85c260f0682c120501803f9fafc7e3edf6fa7c3d9e8f378bbdd8ea74b9dc4dd6cb5daed667b399acb6230580be5eaed72b85bad566b358ac15eaf572b558ab5429d4ca55229146a350a813e9e4f2793a9c4e26d369a4ca5d249147235148742208fe7d3e1f0f4783b9d8ec753a9d0e672381bcde6f371b4d26632990c05d2d164b0572b154a85329144a04f279389a4c26130984c2612c9248239148842200fc7c3d1e0f0783b1d8e872391b8dc6e371a8d45c291207836190b05026110783014080280c0400 9 i
    let ending := unpack 0x2b14ba4d1a89419e4e26934994c6592b954a24f2591c8a43208f472371a8cc6631178b4562711874361b0c85c260f0682c120501803f9fafc7e3edf6fa7c3d9e8f378bbdd8ea74b9dc4dd6cb5daed667b399acb6230580be5eaed72b85bad566b358ac15eaf572b558ab5429d4ca55229146a350a813e9e4f2793a9c4e26d369a4ca5d249147235148742208fe7d3e1f0f4783b9d8ec753a9d0e672381bcde6f371b4d26632990c05d2d164b0572b154a85329144a04f279389a4c26130984c2612c9248239148842200fc7c3d1e0f0783b1d8e872391b8dc6e371a8d45c291207836190b05026110783014080280c0400 9 (i + 1)
    kwHintFind 0xc430310c24cc01e1064302e8c18dc0be3062b030040d0c0c81032b031040c7c0c2100430308c00dc0c03002b02f84007c0bc1001302e840c780b81001102d843d380a81064e02b8c0c740b030c4d0290400480a43064d0288419040a81031f0280431500063094e02b8425080ac1004e0288c00480a63125b028043d6c09a3065a02b0c19380b030f5b02704310c09a1005a0290c00d80a63064d0248401000ba3004002d0c25340921062a025840d340901031d0250401000c8100400318c01000b83064d0240401000c230040031840cac08e1004c0310419680961004c0308401300b63004c0300401300be106430238401300bc1065a0250401300ba1004c02e0401300b61004c02c8c00400a23004c02d0401300b2100280278c0d000921004c0250c0d000901004c0258c3d3008c103600010400700ae30c400230400700aa3001c02c04315000a3001c02b8431800083001c02b0400700983001c02a8400700a83094c0230400700a81001c0298400700a41094c0230400700a21001c0280c007009e10c400208431300801004e0318400480b41093601e0400700ba3093601d8400700b43001c02f8c18a807c1001c02e0c0cd80881001c0308c31500201032b01b8400700c43001c0318400480b21001c0300c196807c1001c02d8c312801c1095a01e040d040701033501d0400700c010c4a0068425040701093501d040d680881001c02f84496c06e10f4b0060431080701001c02f040d080861002802d84004007630c5901a04310406c1064c01e840d640661034101a840cdc0641002801c8c00a00863064c01d840d640601033501884316405a10c4101784193007210359016040d0405c103370158400a008a30c42018040d080623002801d0c196007010c64018040d000603031c021843100062103640188c01680b21002802d040c7c0521002a0278431040541031e01f840d040541031f0140431800003005802b0401300aa100340208c01300a61004c0290400d00983005a027843d6c05210f4f014040d3807e1005802704019009a10f58014840cd007c1031c021040d3006e100280238c00400543001001f8c004005030c58013843d2001630c4c013840d300881035802184316804a1031e0128c316804810935011840cf000c1002a0100c007804230c64011843d2000e30c58010040ca008410c5800f84496c0343094e0130c0d38046309420130401080403001e0110c0d0403a1031f00a84007c03210c4100e840c780821031f00a0400a403c1001f00c04250803c1001e0260455900381034d00d840c7c02610c4d00d840c780801031f0090400a40381095800f04253003a109340128424d004810f480040c24d00421093400f8431300361094e00e043d6c02c30c4300d040108042300360110c3d3c03210c4300c0400d809810c5800c8431900301125b00b043d6c02e1034e0120c0d0804a30f4f00a84310c0281034e020843d6c02610f4f009040d680801187000904316002a10c6400a04310002e10c4000b043d600261034c01f040d300781034c01d840d600741035801c04559002210c4c008843180002306280130c18a004c100400210c18a004a106280120418a0046100340210c18a004410f480048c18a004210f480050c18a00401062800f8418a00343062800f0418a003a1062800e04193002210358013841900022103280150418a00361034001384310401c106410068418dc018103280078401600721002801e84004008a103340068c016005a1003401a0400a006a300100170c0cd001c300580160400d00661002801b0c004005e30964006040cd0018300640158400d0064100280190c004005630f640040424d00121034c005843d9000e1031c00504316000c1032a005040c7801210934003040c780101031c0058418a000c1033600384013003e1001000f8c31000061064e002840c7400810c40001040c7000a1094e001040c7000610f4c000041990002103580020418a40001034c0018418a00021003402a8400a00aa3 4 offset ending token
  | 8, i, token =>
    let offset := unpack 0x25c78f16244890604081020407ef9f3e7cf9f3e7cf9f3e7af1dba72e5ab56ad5ab56ad58b162c56ad56a94a84e95223448501f3a74e9d3a74e9d3a74e1b366cd9b366cd9b366cd9b366cd992c4c80c182c50910182840404080 7 i
    let ending := unpack 0x25c78f16244890604081020407ef9f3e7cf9f3e7cf9f3e7af1dba72e5ab56ad5ab56ad58b162c56ad56a94a84e95223448501f3a74e9d3a74e9d3a74e1b366cd9b366cd9b366cd9b366cd992c4c80c182c50910182840404080 7 (i + 1)
    kwHintFind 0x19040281031e0098c01040261001100a0c30f000c3001f008840d3802630f4f0088c30fc00810337008840d38028309480008c2550000300400098c01000283004000a040100026100580088424d402010335007840cac01c1001c0090c24d401810335005840cac0141001c0090c24d401210335004040cac00e1001c009043d8000a1001c0088c19300181064c0058400a0010300280048c1960014100280038c0d6001a103340068419300121064c0040400a001e300280080c196000e100280070c30f000430c3c0018c18dc00a10328003040cac0081004c009040070024300580048400a0018100100080401600101002800584004001e1032800204019000e1002800504004001c10c5800184316000410934001040c700061032a001840c780041093400084310000010642000840c740001031c000840d300001 3 offset ending token
  | 7, i, token =>
    let offset := unpack 0x9998777666655543200000 4 i
    let ending := unpack 0x9998777666655543200000 4 (i + 1)
    kwHintFind 0x7c00210f480000c00700023001c0008c00700021032b000040ca0000100580008400700023 2 offset ending token
  | _, _, _ => 0

noncomputable def c0b0RootCheck (token : Nat) := kwClosed c0b0Maps (c0b0Levels 13) (c0b0Memo 13) (rootState c0b0Stock 13 token)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock0 : treeBlock 0 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock64 : treeBlock 64 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock128 : treeBlock 128 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock192 : treeBlock 192 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock256 : treeBlock 256 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock320 : treeBlock 320 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock384 : treeBlock 384 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock448 : treeBlock 448 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock512 : treeBlock 512 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock576 : treeBlock 576 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock640 : treeBlock 640 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock704 : treeBlock 704 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock768 : treeBlock 768 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock832 : treeBlock 832 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock896 : treeBlock 896 64 c0b0RootCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock960 : treeBlock 960 64 c0b0RootCheck = true := by
  decide +kernel

theorem c0b0RootsVerified : treeBlock 0 1024 c0b0RootCheck = true :=
  (@treeBlock_merge 0 512 512 c0b0RootCheck (@treeBlock_merge 0 256 256 c0b0RootCheck (@treeBlock_merge 0 128 128 c0b0RootCheck (@treeBlock_merge 0 64 64 c0b0RootCheck c0b0RootsBlock0 c0b0RootsBlock64) (@treeBlock_merge 128 64 64 c0b0RootCheck c0b0RootsBlock128 c0b0RootsBlock192)) (@treeBlock_merge 256 128 128 c0b0RootCheck (@treeBlock_merge 256 64 64 c0b0RootCheck c0b0RootsBlock256 c0b0RootsBlock320) (@treeBlock_merge 384 64 64 c0b0RootCheck c0b0RootsBlock384 c0b0RootsBlock448))) (@treeBlock_merge 512 256 256 c0b0RootCheck (@treeBlock_merge 512 128 128 c0b0RootCheck (@treeBlock_merge 512 64 64 c0b0RootCheck c0b0RootsBlock512 c0b0RootsBlock576) (@treeBlock_merge 640 64 64 c0b0RootCheck c0b0RootsBlock640 c0b0RootsBlock704)) (@treeBlock_merge 768 128 128 c0b0RootCheck (@treeBlock_merge 768 64 64 c0b0RootCheck c0b0RootsBlock768 c0b0RootsBlock832) (@treeBlock_merge 896 64 64 c0b0RootCheck c0b0RootsBlock896 c0b0RootsBlock960))))

theorem c0b0Roots : kwCheckRoots c0b0Stock c0b0Maps (c0b0Levels 13) (c0b0Memo 13) 13 = true := c0b0RootsVerified

noncomputable def c0b0Check13 := kwCheckNodeIn false c0b0Stock c0b0Maps c0b0LevelsAt13 c0b0LevelsAt12 c0b0MemoAt12 (c0b0Hints 13) 13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level13Block0 : treeBlock 0 1 c0b0Check13 = true := by
  decide +kernel

noncomputable def c0b0Check12 := kwCheckNodeIn false c0b0Stock c0b0Maps c0b0LevelsAt12 c0b0LevelsAt11 c0b0MemoAt11 (c0b0Hints 12) 12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level12Block0 : treeBlock 0 12 c0b0Check12 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level12Block12 : treeBlock 12 12 c0b0Check12 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level12Block24 : treeBlock 24 12 c0b0Check12 = true := by
  decide +kernel

theorem c0b0Level12Verified : treeBlock 0 36 c0b0Check12 = true :=
  (@treeBlock_merge 0 12 24 c0b0Check12 c0b0Level12Block0 (@treeBlock_merge 12 12 12 c0b0Check12 c0b0Level12Block12 c0b0Level12Block24))

noncomputable def c0b0Check11 := kwCheckNodeIn false c0b0Stock c0b0Maps c0b0LevelsAt11 c0b0LevelsAt10 c0b0MemoAt10 (c0b0Hints 11) 11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level11Block0 : treeBlock 0 12 c0b0Check11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level11Block12 : treeBlock 12 12 c0b0Check11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level11Block24 : treeBlock 24 12 c0b0Check11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level11Block36 : treeBlock 36 12 c0b0Check11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level11Block48 : treeBlock 48 12 c0b0Check11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level11Block60 : treeBlock 60 12 c0b0Check11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level11Block72 : treeBlock 72 12 c0b0Check11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level11Block84 : treeBlock 84 12 c0b0Check11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level11Block96 : treeBlock 96 12 c0b0Check11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level11Block108 : treeBlock 108 12 c0b0Check11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level11Block120 : treeBlock 120 12 c0b0Check11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level11Block132 : treeBlock 132 12 c0b0Check11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level11Block144 : treeBlock 144 4 c0b0Check11 = true := by
  decide +kernel

theorem c0b0Level11Verified : treeBlock 0 148 c0b0Check11 = true :=
  (@treeBlock_merge 0 72 76 c0b0Check11 (@treeBlock_merge 0 36 36 c0b0Check11 (@treeBlock_merge 0 12 24 c0b0Check11 c0b0Level11Block0 (@treeBlock_merge 12 12 12 c0b0Check11 c0b0Level11Block12 c0b0Level11Block24)) (@treeBlock_merge 36 12 24 c0b0Check11 c0b0Level11Block36 (@treeBlock_merge 48 12 12 c0b0Check11 c0b0Level11Block48 c0b0Level11Block60))) (@treeBlock_merge 72 36 40 c0b0Check11 (@treeBlock_merge 72 12 24 c0b0Check11 c0b0Level11Block72 (@treeBlock_merge 84 12 12 c0b0Check11 c0b0Level11Block84 c0b0Level11Block96)) (@treeBlock_merge 108 24 16 c0b0Check11 (@treeBlock_merge 108 12 12 c0b0Check11 c0b0Level11Block108 c0b0Level11Block120) (@treeBlock_merge 132 12 4 c0b0Check11 c0b0Level11Block132 c0b0Level11Block144))))

noncomputable def c0b0Check10 := kwCheckNodeIn false c0b0Stock c0b0Maps c0b0LevelsAt10 c0b0LevelsAt9 c0b0MemoAt9 (c0b0Hints 10) 10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block0 : treeBlock 0 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block12 : treeBlock 12 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block24 : treeBlock 24 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block36 : treeBlock 36 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block48 : treeBlock 48 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block60 : treeBlock 60 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block72 : treeBlock 72 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block84 : treeBlock 84 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block96 : treeBlock 96 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block108 : treeBlock 108 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block120 : treeBlock 120 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block132 : treeBlock 132 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block144 : treeBlock 144 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block156 : treeBlock 156 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block168 : treeBlock 168 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block180 : treeBlock 180 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block192 : treeBlock 192 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block204 : treeBlock 204 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block216 : treeBlock 216 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block228 : treeBlock 228 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block240 : treeBlock 240 12 c0b0Check10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block252 : treeBlock 252 1 c0b0Check10 = true := by
  decide +kernel

theorem c0b0Level10Verified : treeBlock 0 253 c0b0Check10 = true :=
  (@treeBlock_merge 0 132 121 c0b0Check10 (@treeBlock_merge 0 60 72 c0b0Check10 (@treeBlock_merge 0 24 36 c0b0Check10 (@treeBlock_merge 0 12 12 c0b0Check10 c0b0Level10Block0 c0b0Level10Block12) (@treeBlock_merge 24 12 24 c0b0Check10 c0b0Level10Block24 (@treeBlock_merge 36 12 12 c0b0Check10 c0b0Level10Block36 c0b0Level10Block48))) (@treeBlock_merge 60 36 36 c0b0Check10 (@treeBlock_merge 60 12 24 c0b0Check10 c0b0Level10Block60 (@treeBlock_merge 72 12 12 c0b0Check10 c0b0Level10Block72 c0b0Level10Block84)) (@treeBlock_merge 96 12 24 c0b0Check10 c0b0Level10Block96 (@treeBlock_merge 108 12 12 c0b0Check10 c0b0Level10Block108 c0b0Level10Block120)))) (@treeBlock_merge 132 60 61 c0b0Check10 (@treeBlock_merge 132 24 36 c0b0Check10 (@treeBlock_merge 132 12 12 c0b0Check10 c0b0Level10Block132 c0b0Level10Block144) (@treeBlock_merge 156 12 24 c0b0Check10 c0b0Level10Block156 (@treeBlock_merge 168 12 12 c0b0Check10 c0b0Level10Block168 c0b0Level10Block180))) (@treeBlock_merge 192 36 25 c0b0Check10 (@treeBlock_merge 192 12 24 c0b0Check10 c0b0Level10Block192 (@treeBlock_merge 204 12 12 c0b0Check10 c0b0Level10Block204 c0b0Level10Block216)) (@treeBlock_merge 228 12 13 c0b0Check10 c0b0Level10Block228 (@treeBlock_merge 240 12 1 c0b0Check10 c0b0Level10Block240 c0b0Level10Block252)))))

noncomputable def c0b0Check9 := kwCheckNodeIn false c0b0Stock c0b0Maps c0b0LevelsAt9 c0b0LevelsAt8 (0, 0, fun _ => []) (c0b0Hints 9) 9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block0 : treeBlock 0 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block12 : treeBlock 12 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block24 : treeBlock 24 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block36 : treeBlock 36 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block48 : treeBlock 48 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block60 : treeBlock 60 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block72 : treeBlock 72 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block84 : treeBlock 84 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block96 : treeBlock 96 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block108 : treeBlock 108 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block120 : treeBlock 120 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block132 : treeBlock 132 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block144 : treeBlock 144 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block156 : treeBlock 156 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block168 : treeBlock 168 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block180 : treeBlock 180 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block192 : treeBlock 192 12 c0b0Check9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block204 : treeBlock 204 9 c0b0Check9 = true := by
  decide +kernel

theorem c0b0Level9Verified : treeBlock 0 213 c0b0Check9 = true :=
  (@treeBlock_merge 0 108 105 c0b0Check9 (@treeBlock_merge 0 48 60 c0b0Check9 (@treeBlock_merge 0 24 24 c0b0Check9 (@treeBlock_merge 0 12 12 c0b0Check9 c0b0Level9Block0 c0b0Level9Block12) (@treeBlock_merge 24 12 12 c0b0Check9 c0b0Level9Block24 c0b0Level9Block36)) (@treeBlock_merge 48 24 36 c0b0Check9 (@treeBlock_merge 48 12 12 c0b0Check9 c0b0Level9Block48 c0b0Level9Block60) (@treeBlock_merge 72 12 24 c0b0Check9 c0b0Level9Block72 (@treeBlock_merge 84 12 12 c0b0Check9 c0b0Level9Block84 c0b0Level9Block96)))) (@treeBlock_merge 108 48 57 c0b0Check9 (@treeBlock_merge 108 24 24 c0b0Check9 (@treeBlock_merge 108 12 12 c0b0Check9 c0b0Level9Block108 c0b0Level9Block120) (@treeBlock_merge 132 12 12 c0b0Check9 c0b0Level9Block132 c0b0Level9Block144)) (@treeBlock_merge 156 24 33 c0b0Check9 (@treeBlock_merge 156 12 12 c0b0Check9 c0b0Level9Block156 c0b0Level9Block168) (@treeBlock_merge 180 12 21 c0b0Check9 c0b0Level9Block180 (@treeBlock_merge 192 12 9 c0b0Check9 c0b0Level9Block192 c0b0Level9Block204)))))

noncomputable def c0b0Check8 := kwCheckNodeIn false c0b0Stock c0b0Maps c0b0LevelsAt8 c0b0LevelsAt7 (0, 0, fun _ => []) (c0b0Hints 8) 8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block0 : treeBlock 0 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block12 : treeBlock 12 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block24 : treeBlock 24 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block36 : treeBlock 36 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block48 : treeBlock 48 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block60 : treeBlock 60 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block72 : treeBlock 72 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block84 : treeBlock 84 12 c0b0Check8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block96 : treeBlock 96 5 c0b0Check8 = true := by
  decide +kernel

theorem c0b0Level8Verified : treeBlock 0 101 c0b0Check8 = true :=
  (@treeBlock_merge 0 48 53 c0b0Check8 (@treeBlock_merge 0 24 24 c0b0Check8 (@treeBlock_merge 0 12 12 c0b0Check8 c0b0Level8Block0 c0b0Level8Block12) (@treeBlock_merge 24 12 12 c0b0Check8 c0b0Level8Block24 c0b0Level8Block36)) (@treeBlock_merge 48 24 29 c0b0Check8 (@treeBlock_merge 48 12 12 c0b0Check8 c0b0Level8Block48 c0b0Level8Block60) (@treeBlock_merge 72 12 17 c0b0Check8 c0b0Level8Block72 (@treeBlock_merge 84 12 5 c0b0Check8 c0b0Level8Block84 c0b0Level8Block96))))

noncomputable def c0b0Check7 := kwCheckNodeIn false c0b0Stock c0b0Maps c0b0LevelsAt7 c0b0LevelsAt6 (0, 0, fun _ => []) (c0b0Hints 7) 7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block0 : treeBlock 0 12 c0b0Check7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block12 : treeBlock 12 9 c0b0Check7 = true := by
  decide +kernel

theorem c0b0Level7Verified : treeBlock 0 21 c0b0Check7 = true :=
  (@treeBlock_merge 0 12 9 c0b0Check7 c0b0Level7Block0 c0b0Level7Block12)

noncomputable def c0b0Check6 := kwCheckNodeIn false c0b0Stock c0b0Maps c0b0LevelsAt6 (0, 0, fun _ => []) (0, 0, fun _ => []) (c0b0Hints 6) 6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block0 : treeBlock 0 2 c0b0Check6 = true := by
  decide +kernel

theorem c0b0Certified : ∀ fuel ≤ 13, treeBlock 0 (kwTableSize (c0b0Levels fuel)) (kwCheckNode false c0b0Stock c0b0Maps c0b0Levels c0b0Memo c0b0Hints fuel) = true := by
  intro fuel cap
  interval_cases fuel
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact c0b0Level6Block0
  · exact c0b0Level7Verified
  · exact c0b0Level8Verified
  · exact c0b0Level9Verified
  · exact c0b0Level10Verified
  · exact c0b0Level11Verified
  · exact c0b0Level12Verified
  · exact c0b0Level13Block0

noncomputable def c0b0MemoCheck12 := kwCheckMemoIn c0b0MemoAt12 12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo12Block0 : treeBlock 0 19 c0b0MemoCheck12 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo12Block19 : treeBlock 19 6 c0b0MemoCheck12 = true := by
  decide +kernel

theorem c0b0Memo12Verified : treeBlock 0 25 c0b0MemoCheck12 = true :=
  (@treeBlock_merge 0 19 6 c0b0MemoCheck12 c0b0Memo12Block0 c0b0Memo12Block19)

noncomputable def c0b0MemoCheck11 := kwCheckMemoIn c0b0MemoAt11 11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block0 : treeBlock 0 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block19 : treeBlock 19 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block38 : treeBlock 38 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block57 : treeBlock 57 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block76 : treeBlock 76 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block95 : treeBlock 95 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block114 : treeBlock 114 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block133 : treeBlock 133 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block152 : treeBlock 152 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block171 : treeBlock 171 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block190 : treeBlock 190 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block209 : treeBlock 209 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block228 : treeBlock 228 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block247 : treeBlock 247 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block266 : treeBlock 266 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block285 : treeBlock 285 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block304 : treeBlock 304 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block323 : treeBlock 323 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block342 : treeBlock 342 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block361 : treeBlock 361 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block380 : treeBlock 380 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block399 : treeBlock 399 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block418 : treeBlock 418 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block437 : treeBlock 437 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block456 : treeBlock 456 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block475 : treeBlock 475 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block494 : treeBlock 494 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block513 : treeBlock 513 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block532 : treeBlock 532 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block551 : treeBlock 551 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block570 : treeBlock 570 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block589 : treeBlock 589 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block608 : treeBlock 608 19 c0b0MemoCheck11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo11Block627 : treeBlock 627 14 c0b0MemoCheck11 = true := by
  decide +kernel

theorem c0b0Memo11Verified : treeBlock 0 641 c0b0MemoCheck11 = true :=
  (@treeBlock_merge 0 323 318 c0b0MemoCheck11 (@treeBlock_merge 0 152 171 c0b0MemoCheck11 (@treeBlock_merge 0 76 76 c0b0MemoCheck11 (@treeBlock_merge 0 38 38 c0b0MemoCheck11 (@treeBlock_merge 0 19 19 c0b0MemoCheck11 c0b0Memo11Block0 c0b0Memo11Block19) (@treeBlock_merge 38 19 19 c0b0MemoCheck11 c0b0Memo11Block38 c0b0Memo11Block57)) (@treeBlock_merge 76 38 38 c0b0MemoCheck11 (@treeBlock_merge 76 19 19 c0b0MemoCheck11 c0b0Memo11Block76 c0b0Memo11Block95) (@treeBlock_merge 114 19 19 c0b0MemoCheck11 c0b0Memo11Block114 c0b0Memo11Block133))) (@treeBlock_merge 152 76 95 c0b0MemoCheck11 (@treeBlock_merge 152 38 38 c0b0MemoCheck11 (@treeBlock_merge 152 19 19 c0b0MemoCheck11 c0b0Memo11Block152 c0b0Memo11Block171) (@treeBlock_merge 190 19 19 c0b0MemoCheck11 c0b0Memo11Block190 c0b0Memo11Block209)) (@treeBlock_merge 228 38 57 c0b0MemoCheck11 (@treeBlock_merge 228 19 19 c0b0MemoCheck11 c0b0Memo11Block228 c0b0Memo11Block247) (@treeBlock_merge 266 19 38 c0b0MemoCheck11 c0b0Memo11Block266 (@treeBlock_merge 285 19 19 c0b0MemoCheck11 c0b0Memo11Block285 c0b0Memo11Block304))))) (@treeBlock_merge 323 152 166 c0b0MemoCheck11 (@treeBlock_merge 323 76 76 c0b0MemoCheck11 (@treeBlock_merge 323 38 38 c0b0MemoCheck11 (@treeBlock_merge 323 19 19 c0b0MemoCheck11 c0b0Memo11Block323 c0b0Memo11Block342) (@treeBlock_merge 361 19 19 c0b0MemoCheck11 c0b0Memo11Block361 c0b0Memo11Block380)) (@treeBlock_merge 399 38 38 c0b0MemoCheck11 (@treeBlock_merge 399 19 19 c0b0MemoCheck11 c0b0Memo11Block399 c0b0Memo11Block418) (@treeBlock_merge 437 19 19 c0b0MemoCheck11 c0b0Memo11Block437 c0b0Memo11Block456))) (@treeBlock_merge 475 76 90 c0b0MemoCheck11 (@treeBlock_merge 475 38 38 c0b0MemoCheck11 (@treeBlock_merge 475 19 19 c0b0MemoCheck11 c0b0Memo11Block475 c0b0Memo11Block494) (@treeBlock_merge 513 19 19 c0b0MemoCheck11 c0b0Memo11Block513 c0b0Memo11Block532)) (@treeBlock_merge 551 38 52 c0b0MemoCheck11 (@treeBlock_merge 551 19 19 c0b0MemoCheck11 c0b0Memo11Block551 c0b0Memo11Block570) (@treeBlock_merge 589 19 33 c0b0MemoCheck11 c0b0Memo11Block589 (@treeBlock_merge 608 19 14 c0b0MemoCheck11 c0b0Memo11Block608 c0b0Memo11Block627))))))

noncomputable def c0b0MemoCheck10 := kwCheckMemoIn c0b0MemoAt10 10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block0 : treeBlock 0 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block19 : treeBlock 19 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block38 : treeBlock 38 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block57 : treeBlock 57 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block76 : treeBlock 76 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block95 : treeBlock 95 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block114 : treeBlock 114 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block133 : treeBlock 133 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block152 : treeBlock 152 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block171 : treeBlock 171 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block190 : treeBlock 190 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block209 : treeBlock 209 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block228 : treeBlock 228 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block247 : treeBlock 247 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block266 : treeBlock 266 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block285 : treeBlock 285 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block304 : treeBlock 304 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block323 : treeBlock 323 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block342 : treeBlock 342 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block361 : treeBlock 361 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block380 : treeBlock 380 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block399 : treeBlock 399 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block418 : treeBlock 418 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block437 : treeBlock 437 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block456 : treeBlock 456 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block475 : treeBlock 475 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block494 : treeBlock 494 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block513 : treeBlock 513 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block532 : treeBlock 532 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block551 : treeBlock 551 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block570 : treeBlock 570 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block589 : treeBlock 589 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block608 : treeBlock 608 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block627 : treeBlock 627 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block646 : treeBlock 646 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block665 : treeBlock 665 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block684 : treeBlock 684 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block703 : treeBlock 703 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block722 : treeBlock 722 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block741 : treeBlock 741 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block760 : treeBlock 760 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block779 : treeBlock 779 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block798 : treeBlock 798 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block817 : treeBlock 817 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block836 : treeBlock 836 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block855 : treeBlock 855 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block874 : treeBlock 874 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block893 : treeBlock 893 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block912 : treeBlock 912 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block931 : treeBlock 931 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block950 : treeBlock 950 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block969 : treeBlock 969 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block988 : treeBlock 988 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block1007 : treeBlock 1007 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block1026 : treeBlock 1026 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block1045 : treeBlock 1045 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block1064 : treeBlock 1064 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block1083 : treeBlock 1083 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block1102 : treeBlock 1102 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block1121 : treeBlock 1121 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block1140 : treeBlock 1140 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block1159 : treeBlock 1159 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block1178 : treeBlock 1178 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block1197 : treeBlock 1197 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block1216 : treeBlock 1216 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block1235 : treeBlock 1235 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block1254 : treeBlock 1254 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block1273 : treeBlock 1273 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block1292 : treeBlock 1292 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block1311 : treeBlock 1311 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block1330 : treeBlock 1330 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block1349 : treeBlock 1349 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block1368 : treeBlock 1368 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block1387 : treeBlock 1387 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block1406 : treeBlock 1406 19 c0b0MemoCheck10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo10Block1425 : treeBlock 1425 7 c0b0MemoCheck10 = true := by
  decide +kernel

theorem c0b0Memo10Verified : treeBlock 0 1432 c0b0MemoCheck10 = true :=
  (@treeBlock_merge 0 722 710 c0b0MemoCheck10 (@treeBlock_merge 0 361 361 c0b0MemoCheck10 (@treeBlock_merge 0 171 190 c0b0MemoCheck10 (@treeBlock_merge 0 76 95 c0b0MemoCheck10 (@treeBlock_merge 0 38 38 c0b0MemoCheck10 (@treeBlock_merge 0 19 19 c0b0MemoCheck10 c0b0Memo10Block0 c0b0Memo10Block19) (@treeBlock_merge 38 19 19 c0b0MemoCheck10 c0b0Memo10Block38 c0b0Memo10Block57)) (@treeBlock_merge 76 38 57 c0b0MemoCheck10 (@treeBlock_merge 76 19 19 c0b0MemoCheck10 c0b0Memo10Block76 c0b0Memo10Block95) (@treeBlock_merge 114 19 38 c0b0MemoCheck10 c0b0Memo10Block114 (@treeBlock_merge 133 19 19 c0b0MemoCheck10 c0b0Memo10Block133 c0b0Memo10Block152)))) (@treeBlock_merge 171 95 95 c0b0MemoCheck10 (@treeBlock_merge 171 38 57 c0b0MemoCheck10 (@treeBlock_merge 171 19 19 c0b0MemoCheck10 c0b0Memo10Block171 c0b0Memo10Block190) (@treeBlock_merge 209 19 38 c0b0MemoCheck10 c0b0Memo10Block209 (@treeBlock_merge 228 19 19 c0b0MemoCheck10 c0b0Memo10Block228 c0b0Memo10Block247))) (@treeBlock_merge 266 38 57 c0b0MemoCheck10 (@treeBlock_merge 266 19 19 c0b0MemoCheck10 c0b0Memo10Block266 c0b0Memo10Block285) (@treeBlock_merge 304 19 38 c0b0MemoCheck10 c0b0Memo10Block304 (@treeBlock_merge 323 19 19 c0b0MemoCheck10 c0b0Memo10Block323 c0b0Memo10Block342))))) (@treeBlock_merge 361 171 190 c0b0MemoCheck10 (@treeBlock_merge 361 76 95 c0b0MemoCheck10 (@treeBlock_merge 361 38 38 c0b0MemoCheck10 (@treeBlock_merge 361 19 19 c0b0MemoCheck10 c0b0Memo10Block361 c0b0Memo10Block380) (@treeBlock_merge 399 19 19 c0b0MemoCheck10 c0b0Memo10Block399 c0b0Memo10Block418)) (@treeBlock_merge 437 38 57 c0b0MemoCheck10 (@treeBlock_merge 437 19 19 c0b0MemoCheck10 c0b0Memo10Block437 c0b0Memo10Block456) (@treeBlock_merge 475 19 38 c0b0MemoCheck10 c0b0Memo10Block475 (@treeBlock_merge 494 19 19 c0b0MemoCheck10 c0b0Memo10Block494 c0b0Memo10Block513)))) (@treeBlock_merge 532 95 95 c0b0MemoCheck10 (@treeBlock_merge 532 38 57 c0b0MemoCheck10 (@treeBlock_merge 532 19 19 c0b0MemoCheck10 c0b0Memo10Block532 c0b0Memo10Block551) (@treeBlock_merge 570 19 38 c0b0MemoCheck10 c0b0Memo10Block570 (@treeBlock_merge 589 19 19 c0b0MemoCheck10 c0b0Memo10Block589 c0b0Memo10Block608))) (@treeBlock_merge 627 38 57 c0b0MemoCheck10 (@treeBlock_merge 627 19 19 c0b0MemoCheck10 c0b0Memo10Block627 c0b0Memo10Block646) (@treeBlock_merge 665 19 38 c0b0MemoCheck10 c0b0Memo10Block665 (@treeBlock_merge 684 19 19 c0b0MemoCheck10 c0b0Memo10Block684 c0b0Memo10Block703)))))) (@treeBlock_merge 722 361 349 c0b0MemoCheck10 (@treeBlock_merge 722 171 190 c0b0MemoCheck10 (@treeBlock_merge 722 76 95 c0b0MemoCheck10 (@treeBlock_merge 722 38 38 c0b0MemoCheck10 (@treeBlock_merge 722 19 19 c0b0MemoCheck10 c0b0Memo10Block722 c0b0Memo10Block741) (@treeBlock_merge 760 19 19 c0b0MemoCheck10 c0b0Memo10Block760 c0b0Memo10Block779)) (@treeBlock_merge 798 38 57 c0b0MemoCheck10 (@treeBlock_merge 798 19 19 c0b0MemoCheck10 c0b0Memo10Block798 c0b0Memo10Block817) (@treeBlock_merge 836 19 38 c0b0MemoCheck10 c0b0Memo10Block836 (@treeBlock_merge 855 19 19 c0b0MemoCheck10 c0b0Memo10Block855 c0b0Memo10Block874)))) (@treeBlock_merge 893 95 95 c0b0MemoCheck10 (@treeBlock_merge 893 38 57 c0b0MemoCheck10 (@treeBlock_merge 893 19 19 c0b0MemoCheck10 c0b0Memo10Block893 c0b0Memo10Block912) (@treeBlock_merge 931 19 38 c0b0MemoCheck10 c0b0Memo10Block931 (@treeBlock_merge 950 19 19 c0b0MemoCheck10 c0b0Memo10Block950 c0b0Memo10Block969))) (@treeBlock_merge 988 38 57 c0b0MemoCheck10 (@treeBlock_merge 988 19 19 c0b0MemoCheck10 c0b0Memo10Block988 c0b0Memo10Block1007) (@treeBlock_merge 1026 19 38 c0b0MemoCheck10 c0b0Memo10Block1026 (@treeBlock_merge 1045 19 19 c0b0MemoCheck10 c0b0Memo10Block1045 c0b0Memo10Block1064))))) (@treeBlock_merge 1083 171 178 c0b0MemoCheck10 (@treeBlock_merge 1083 76 95 c0b0MemoCheck10 (@treeBlock_merge 1083 38 38 c0b0MemoCheck10 (@treeBlock_merge 1083 19 19 c0b0MemoCheck10 c0b0Memo10Block1083 c0b0Memo10Block1102) (@treeBlock_merge 1121 19 19 c0b0MemoCheck10 c0b0Memo10Block1121 c0b0Memo10Block1140)) (@treeBlock_merge 1159 38 57 c0b0MemoCheck10 (@treeBlock_merge 1159 19 19 c0b0MemoCheck10 c0b0Memo10Block1159 c0b0Memo10Block1178) (@treeBlock_merge 1197 19 38 c0b0MemoCheck10 c0b0Memo10Block1197 (@treeBlock_merge 1216 19 19 c0b0MemoCheck10 c0b0Memo10Block1216 c0b0Memo10Block1235)))) (@treeBlock_merge 1254 95 83 c0b0MemoCheck10 (@treeBlock_merge 1254 38 57 c0b0MemoCheck10 (@treeBlock_merge 1254 19 19 c0b0MemoCheck10 c0b0Memo10Block1254 c0b0Memo10Block1273) (@treeBlock_merge 1292 19 38 c0b0MemoCheck10 c0b0Memo10Block1292 (@treeBlock_merge 1311 19 19 c0b0MemoCheck10 c0b0Memo10Block1311 c0b0Memo10Block1330))) (@treeBlock_merge 1349 38 45 c0b0MemoCheck10 (@treeBlock_merge 1349 19 19 c0b0MemoCheck10 c0b0Memo10Block1349 c0b0Memo10Block1368) (@treeBlock_merge 1387 19 26 c0b0MemoCheck10 c0b0Memo10Block1387 (@treeBlock_merge 1406 19 7 c0b0MemoCheck10 c0b0Memo10Block1406 c0b0Memo10Block1425)))))))

noncomputable def c0b0MemoCheck9 := kwCheckMemoIn c0b0MemoAt9 9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block0 : treeBlock 0 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block19 : treeBlock 19 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block38 : treeBlock 38 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block57 : treeBlock 57 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block76 : treeBlock 76 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block95 : treeBlock 95 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block114 : treeBlock 114 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block133 : treeBlock 133 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block152 : treeBlock 152 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block171 : treeBlock 171 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block190 : treeBlock 190 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block209 : treeBlock 209 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block228 : treeBlock 228 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block247 : treeBlock 247 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block266 : treeBlock 266 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block285 : treeBlock 285 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block304 : treeBlock 304 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block323 : treeBlock 323 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block342 : treeBlock 342 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block361 : treeBlock 361 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block380 : treeBlock 380 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block399 : treeBlock 399 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block418 : treeBlock 418 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block437 : treeBlock 437 19 c0b0MemoCheck9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Memo9Block456 : treeBlock 456 4 c0b0MemoCheck9 = true := by
  decide +kernel

theorem c0b0Memo9Verified : treeBlock 0 460 c0b0MemoCheck9 = true :=
  (@treeBlock_merge 0 228 232 c0b0MemoCheck9 (@treeBlock_merge 0 114 114 c0b0MemoCheck9 (@treeBlock_merge 0 57 57 c0b0MemoCheck9 (@treeBlock_merge 0 19 38 c0b0MemoCheck9 c0b0Memo9Block0 (@treeBlock_merge 19 19 19 c0b0MemoCheck9 c0b0Memo9Block19 c0b0Memo9Block38)) (@treeBlock_merge 57 19 38 c0b0MemoCheck9 c0b0Memo9Block57 (@treeBlock_merge 76 19 19 c0b0MemoCheck9 c0b0Memo9Block76 c0b0Memo9Block95))) (@treeBlock_merge 114 57 57 c0b0MemoCheck9 (@treeBlock_merge 114 19 38 c0b0MemoCheck9 c0b0Memo9Block114 (@treeBlock_merge 133 19 19 c0b0MemoCheck9 c0b0Memo9Block133 c0b0Memo9Block152)) (@treeBlock_merge 171 19 38 c0b0MemoCheck9 c0b0Memo9Block171 (@treeBlock_merge 190 19 19 c0b0MemoCheck9 c0b0Memo9Block190 c0b0Memo9Block209)))) (@treeBlock_merge 228 114 118 c0b0MemoCheck9 (@treeBlock_merge 228 57 57 c0b0MemoCheck9 (@treeBlock_merge 228 19 38 c0b0MemoCheck9 c0b0Memo9Block228 (@treeBlock_merge 247 19 19 c0b0MemoCheck9 c0b0Memo9Block247 c0b0Memo9Block266)) (@treeBlock_merge 285 19 38 c0b0MemoCheck9 c0b0Memo9Block285 (@treeBlock_merge 304 19 19 c0b0MemoCheck9 c0b0Memo9Block304 c0b0Memo9Block323))) (@treeBlock_merge 342 57 61 c0b0MemoCheck9 (@treeBlock_merge 342 19 38 c0b0MemoCheck9 c0b0Memo9Block342 (@treeBlock_merge 361 19 19 c0b0MemoCheck9 c0b0Memo9Block361 c0b0Memo9Block380)) (@treeBlock_merge 399 38 23 c0b0MemoCheck9 (@treeBlock_merge 399 19 19 c0b0MemoCheck9 c0b0Memo9Block399 c0b0Memo9Block418) (@treeBlock_merge 437 19 4 c0b0MemoCheck9 c0b0Memo9Block437 c0b0Memo9Block456)))))

theorem c0b0MemoCertified : ∀ fuel ≤ 13, treeBlock 0 (kwTableSize (c0b0Memo fuel)) (kwCheckMemo c0b0Memo fuel) = true := by
  intro fuel cap
  interval_cases fuel
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact c0b0Memo9Verified
  · exact c0b0Memo10Verified
  · exact c0b0Memo11Verified
  · exact c0b0Memo12Verified
  · exact rfl

theorem c0b0Lower : MonoLower 16777215 [6293761, 57488, 589866, 0, 8652288, 1183812, 0, 71697, 3154952, 4456582, 557632, 8536352] 4095 14 := by

  apply lowerKW c0b0Autos _ _ _ _ _ c0b0Roots c0b0Certified c0b0MemoCertified

  · simp only [c0b0Stock, List.mem_cons, List.not_mem_nil, or_false, Masked]
    intro w h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Masked]
    intro w h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · unfold c0b0Stock
    decide +kernel
  · simp only [c0b0Stock, List.mem_cons, List.not_mem_nil, or_false]
    intro w h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · simp only [List.mem_cons, List.not_mem_nil, or_false, properWord]
    intro w h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def graph : Fin 6 → Fin 6 → Bool := (fun (u : Fin 6) (v : Fin 6) => (27198411491 : ℕ).testBit (6 * u.val + v.val) && decide (u ∈ ({0, 1, 2, 4, 5} : Finset (Fin 6))) && decide (v ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6))))

def twinRows (i : Fin 24) : Fin 6 × Fin 6 :=
  ([(0,1), (2,3), (5,3), (2,2), (1,1), (2,5), (5,4), (1,3), (0,5), (4,4), (4,2), (0,1), (5,1), (1,2), (1,5), (1,4), (2,1), (5,5), (4,3), (2,4), (5,2), (0,2), (0,3), (4,5)] : List (Fin 6 × Fin 6)).getD i.val (0,0)

def twinBase : List (BitVec 24) := [6293761, 57488, 589866, 0, 8652288, 1183812, 0, 71697, 3154952, 4456582, 557632, 8536352]

theorem main : ¬ PEqualNP.Represents.RepSizeAtMost graph 13 := by
  intro e
  have h := repLowerOnRows twinRows twinBase (4095 : BitVec 24) 14 graph
    (by decide +kernel) (by decide +kernel) c0b0Lower 13 e
  omega
end PEqualNP.Outside.L_meta_80077

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_80077 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27198411491 (6 * i.val + j.val)) C) := by
  rintro ⟨C, hm, -, hs, hr⟩
  obtain ⟨s', h1, h2⟩ := PEqualNP.Outside.L_meta_80077.RepInduced.induced 6 6 15
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27198411491 (6 * i.val + j.val))
    ({0, 1, 2, 4, 5} : Finset (Fin 6)) ({1, 2, 3, 4, 5} : Finset (Fin 6))
    (by decide) (by decide) (by decide) ⟨C, hm, hs, hr⟩
  have c1 : (Finset.univ.filter (fun a : Fin 6 => ∃ b : Fin 6,
      Nat.testBit 27198411491 (6 * a.val + b.val) = true ∧
      ∃ a' : Fin 6, Nat.testBit 27198411491 (6 * a'.val + b.val) = false)).card = 6 := by decide
  have c2 : (Finset.univ.filter (fun b : Fin 6 => ∃ a : Fin 6,
      Nat.testBit 27198411491 (6 * a.val + b.val) = true ∧
      ∃ b' : Fin 6, Nat.testBit 27198411491 (6 * a.val + b'.val) = false)).card = 6 := by decide
  have c3 : (({0, 1, 2, 4, 5} : Finset (Fin 6)).filter (fun a => ∃ b ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)),
      Nat.testBit 27198411491 (6 * a.val + b.val) = true)).card = 5 := by decide
  have c4 : (({1, 2, 3, 4, 5} : Finset (Fin 6)).filter (fun b => ∃ a ∈ ({0, 1, 2, 4, 5} : Finset (Fin 6)),
      Nat.testBit 27198411491 (6 * a.val + b.val) = true)).card = 5 := by decide
  rw [c1, c2, c3, c4] at h2
  obtain ⟨D, hD1, hD2, hD3⟩ := h1
  exact PEqualNP.Outside.L_meta_80077.main ⟨D, hD1, by omega, hD3⟩
