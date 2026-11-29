import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1808_aux

open PEqualNP.CircuitLowerBounds

private def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private lemma wiresFrom_append (gs1 gs2 : List Gate) (w : List Bool) :
    wiresFrom (gs1 ++ gs2) w = wiresFrom gs2 (wiresFrom gs1 w) := by
  simp [wiresFrom, List.foldl_append]

private lemma wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have hstep : wiresFrom (g :: gs) w =
        wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [hstep, ht]; simp

private lemma length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

private lemma getD_append_left {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (h : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD, List.getElem?_append_left h]

private lemma getD_append_right {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (h : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD, List.getElem?_append_right h]

private lemma getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : ℕ) (d : α) (h : i < n) :
    (List.ofFn f).getD i d = f ⟨i, h⟩ := by
  simp [List.getD, h]

private lemma getD_eq_of_lt {α : Type*} (l : List α) (i : ℕ) (d1 d2 : α) (h : i < l.length) :
    l.getD i d1 = l.getD i d2 := by
  simp [List.getD, List.getElem?_eq_getElem h]

private lemma getD_wiresFrom_lt (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, getD_append_left _ _ _ _ h]

private lemma getD_wiresFrom_single (g : Gate) (w : List Bool) :
    (wiresFrom [g] w).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  have h : wiresFrom [g] w = w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := rfl
  rw [h, getD_append_right _ _ _ _ (le_refl _)]
  simp

private lemma all_congr_mem {α : Type*} (l : List α) (f g : α → Bool)
    (h : ∀ a ∈ l, f a = g a) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, h x (List.mem_cons_self ..), ih (fun a ha => h a (List.mem_cons_of_mem x ha))]

private def MGoodGate (bound : ℕ) (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧
  g.inputs.length ≤ 2 ∧
  ∀ i ∈ g.inputs, i < bound

private def MGoodGates (m : ℕ) (gs : List Gate) : Prop :=
  ∀ j < gs.length, MGoodGate (m + j) (gs.getD j ⟨GateOp.or, []⟩)

private lemma mgoodGates_nil (m : ℕ) : MGoodGates m [] := by
  intro j hj; simp at hj

private lemma mgoodGates_single {m : ℕ} {g : Gate} (hg : MGoodGate m g) : MGoodGates m [g] := by
  intro j hj
  have hj0 : j = 0 := by simp at hj; omega
  subst hj0; simpa using hg

private lemma mgoodGates_append {m : ℕ} {gs1 gs2 : List Gate}
    (h1 : MGoodGates m gs1) (h2 : MGoodGates (m + gs1.length) gs2) :
    MGoodGates m (gs1 ++ gs2) := by
  intro j hj
  by_cases hj1 : j < gs1.length
  · rw [getD_append_left gs1 gs2 j _ hj1]; exact h1 j hj1
  · have hge : gs1.length ≤ j := Nat.le_of_not_lt hj1
    have hj2 : j - gs1.length < gs2.length := by simp at hj; omega
    rw [getD_append_right gs1 gs2 j _ hge]
    have hadd : m + gs1.length + (j - gs1.length) = m + j := by omega
    rw [← hadd]
    exact h2 (j - gs1.length) hj2

private lemma monotone2_of_mgoodGates {m : ℕ} {C : Circuit} (h : MGoodGates m C.gates) :
    PEqualNP.MetaComplexity.Monotone2 C := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
  have hgj := h j hj
  have hget : C.gates.getD j ⟨GateOp.or, []⟩ = C.gates[j] := by
    simp [List.getD, List.getElem?_eq_getElem hj]
  rw [hget] at hgj
  exact ⟨hgj.1, hgj.2.1⟩

private lemma readsBack_of_mgoodGates {n : ℕ} {C : Circuit} (h : MGoodGates n C.gates) :
    PEqualNP.MetaComplexity.NestedCover.ReadsBack n C := by
  intro j hj i hi
  exact (h j hj).2.2 i hi

private lemma flatMap_const_len {α β : Type*} (c : ℕ) (f : α → List β)
    (hf : ∀ a, (f a).length = c) : ∀ (xs : List α), (xs.flatMap f).length = xs.length * c
  | [] => by simp
  | x :: xs => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, hf x, flatMap_const_len c f hf xs]
    ring

private lemma getD_flatMap_const {α β : Type*} (c : ℕ) (d : β) (f : α → List β)
    (hf : ∀ a, (f a).length = c) :
    ∀ (xs : List α) (j : ℕ) (hj : j < xs.length) (r : ℕ) (hr : r < c),
      (xs.flatMap f).getD (j * c + r) d = (f xs[j]).getD r d
  | [], _, hj, _, _ => by simp at hj
  | x :: xs, 0, _, r, hr => by
    simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
    rw [getD_append_left (f x) (xs.flatMap f) r d (by rw [hf x]; exact hr)]
  | x :: xs, j + 1, hj, r, hr => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    have hge : (f x).length ≤ (j + 1) * c + r := by rw [hf x, Nat.add_mul, Nat.one_mul]; omega
    rw [getD_append_right (f x) (xs.flatMap f) ((j + 1) * c + r) d hge]
    have hsub : (j + 1) * c + r - (f x).length = j * c + r := by rw [hf x, Nat.add_mul, Nat.one_mul]; omega
    rw [hsub]
    exact getD_flatMap_const c d f hf xs j (by simp at hj; omega) r hr

private def andListAux : ℕ → List ℕ → ℕ → (List Gate × ℕ)
  | acc, [], _ => ([], acc)
  | acc, u :: us, m =>
      let res := andListAux m us (m + 1)
      (⟨GateOp.and, [acc, u]⟩ :: res.1, res.2)

private lemma andListAux_len :
    ∀ (us : List ℕ) (acc m : ℕ), (andListAux acc us m).1.length = us.length
  | [], _, _ => rfl
  | _ :: us, _, m => by simp [andListAux, andListAux_len us m (m + 1)]

private lemma andListAux_out_lt :
    ∀ (us : List ℕ) (acc m : ℕ), acc < m →
      (andListAux acc us m).2 < m + (andListAux acc us m).1.length
  | [], acc, m, hacc => by simpa [andListAux] using hacc
  | u :: us, acc, m, _ => by
    simp only [andListAux, List.length_cons]
    have hih := andListAux_out_lt us m (m + 1) (Nat.lt_succ_self m)
    omega

private lemma andListAux_good :
    ∀ (us : List ℕ) (acc m : ℕ), acc < m → (∀ u ∈ us, u < m) →
      MGoodGates m (andListAux acc us m).1
  | [], _, m, _, _ => mgoodGates_nil m
  | u :: us, acc, m, hacc, hus => by
    simp only [andListAux]
    have hg0 : MGoodGate m ⟨GateOp.and, [acc, u]⟩ := by
      refine ⟨by simp, by simp, ?_⟩
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with hi | hi <;> rw [hi]
      · exact hacc
      · exact hus u (List.mem_cons_self ..)
    have hrest : MGoodGates (m + 1) (andListAux m us (m + 1)).1 :=
      andListAux_good us m (m + 1) (Nat.lt_succ_self m)
        (fun v hv => lt_trans (hus v (List.mem_cons_of_mem u hv)) (Nat.lt_succ_self m))
    have hcons : ⟨GateOp.and, [acc, u]⟩ :: (andListAux m us (m + 1)).1 =
        [⟨GateOp.and, [acc, u]⟩] ++ (andListAux m us (m + 1)).1 := rfl
    rw [hcons]
    exact mgoodGates_append (mgoodGates_single hg0) (by simpa using hrest)

private lemma andListAux_eval :
    ∀ (us : List ℕ) (acc m : ℕ) (w : List Bool),
      w.length = m → acc < m → (∀ u ∈ us, u < m) →
      (wiresFrom (andListAux acc us m).1 w).getD (andListAux acc us m).2 false =
        (w.getD acc false && us.all (fun u => w.getD u false))
  | [], acc, _, w, _, _, _ => by simp [andListAux, wiresFrom]
  | u :: us, acc, m, w, hw, hacc, hus => by
    have hstep : wiresFrom (andListAux acc (u :: us) m).1 w =
        wiresFrom (andListAux m us (m + 1)).1 (wiresFrom [⟨GateOp.and, [acc, u]⟩] w) := rfl
    have hout : (andListAux acc (u :: us) m).2 = (andListAux m us (m + 1)).2 := rfl
    rw [hstep, hout]
    set w1 := wiresFrom [⟨GateOp.and, [acc, u]⟩] w
    have hw1_len : w1.length = m + 1 := by rw [length_wiresFrom, hw]; simp
    have hus1 : ∀ v ∈ us, v < m + 1 := fun v hv =>
      lt_trans (hus v (List.mem_cons_of_mem u hv)) (Nat.lt_succ_self m)
    rw [andListAux_eval us m (m + 1) w1 hw1_len (Nat.lt_succ_self m) hus1]
    have hm_val : w1.getD m false = (w.getD acc false && w.getD u false) := by
      rw [← hw, getD_wiresFrom_single]; simp [GateOp.eval]
    have hall : us.all (fun v => w1.getD v false) = us.all (fun v => w.getD v false) := by
      refine all_congr_mem us _ _ (fun v hv => ?_)
      exact getD_wiresFrom_lt [⟨GateOp.and, [acc, u]⟩] w v (by rw [hw]; exact hus v (List.mem_cons_of_mem u hv))
    rw [hm_val, hall]
    simp [Bool.and_assoc]

private def andList (wireT : ℕ) (ws : List ℕ) (m : ℕ) : (List Gate × ℕ) :=
  match ws with
  | [] => ([], wireT)
  | u :: us => andListAux u us m

private lemma andList_len (wireT : ℕ) (ws : List ℕ) (m : ℕ) :
    (andList wireT ws m).1.length = ws.length - 1 := by
  cases ws with
  | nil => rfl
  | cons u us => simp [andList, andListAux_len]

private lemma andList_out_lt (wireT : ℕ) (ws : List ℕ) (m : ℕ)
    (hT : wireT < m) (hws : ∀ u ∈ ws, u < m) :
    (andList wireT ws m).2 < m + (andList wireT ws m).1.length := by
  cases ws with
  | nil => simpa [andList] using hT
  | cons u us => exact andListAux_out_lt us u m (hws u (List.mem_cons_self ..))

private lemma andList_good (wireT : ℕ) (ws : List ℕ) (m : ℕ) (hws : ∀ u ∈ ws, u < m) :
    MGoodGates m (andList wireT ws m).1 := by
  cases ws with
  | nil => exact mgoodGates_nil m
  | cons u us =>
    exact andListAux_good us u m (hws u (List.mem_cons_self ..))
      (fun v hv => hws v (List.mem_cons_of_mem u hv))

private lemma andList_eval (wireT : ℕ) (ws : List ℕ) (m : ℕ) (w : List Bool)
    (hw : w.length = m) (hws : ∀ u ∈ ws, u < m) (hTval : w.getD wireT false = true) :
    (wiresFrom (andList wireT ws m).1 w).getD (andList wireT ws m).2 false =
      ws.all (fun u => w.getD u false) := by
  cases ws with
  | nil => simp only [andList, wiresFrom, List.foldl_nil, List.all_nil]; exact hTval
  | cons u us =>
    simpa [andList] using andListAux_eval us u m w hw (hws u (List.mem_cons_self ..))
      (fun v hv => hws v (List.mem_cons_of_mem u hv))

private def pIdx (k : ℕ) (p : Fin k × Fin (3 * k + 1)) : ℕ :=
  p.1.val * (3 * k + 1) + p.2.val

private lemma pIdx_lt (k : ℕ) (p : Fin k × Fin (3 * k + 1)) :
    pIdx k p < k * (3 * k + 1) := by
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  dsimp only [pIdx]
  nlinarith

private def allPairs (k : ℕ) : List (Fin k × Fin (3 * k + 1)) :=
  (List.finRange k).flatMap (fun i => (List.finRange (3 * k + 1)).map (fun t => (i, t)))

private lemma allPairs_len (k : ℕ) : (allPairs k).length = k * (3 * k + 1) := by
  unfold allPairs
  rw [flatMap_const_len (3 * k + 1) _ (fun _ => by simp)]
  simp

private lemma allPairs_getD (k : ℕ) (hk : 0 < k) (i : Fin k) (t : Fin (3 * k + 1)) :
    (allPairs k).getD (pIdx k (i, t)) (⟨0, hk⟩, ⟨0, Nat.succ_pos _⟩) = (i, t) := by
  unfold allPairs pIdx
  rw [getD_flatMap_const (3 * k + 1) _ _ (fun _ => by simp) (List.finRange k) i.val (by simp) t.val t.isLt]
  simp [List.getD, t.isLt]

private def okRec (k : ℕ) (colAt : Fin k → ℕ → Fin 3)
    (imp : Fin k → ℕ → Option (Fin k → Fin (3 * k + 1))) (Q : Fin k → Fin 3 → Bool) :
    ℕ → Fin k → Fin (3 * k + 1) → Bool
  | 0, i, t => (imp i t.val).isSome
  | s + 1, i, t =>
      match imp i t.val with
      | none => false
      | some f =>
          ((List.finRange k).all (fun j => okRec k colAt imp Q s j (f j))) &&
          (if ht : t.val + 1 < 3 * k + 1 then
             Q i (colAt i t.val) || okRec k colAt imp Q s i ⟨t.val + 1, ht⟩
           else Q i (colAt i t.val))

private lemma okRec_succ (k : ℕ) (colAt : Fin k → ℕ → Fin 3)
    (imp : Fin k → ℕ → Option (Fin k → Fin (3 * k + 1))) (Q : Fin k → Fin 3 → Bool)
    (s : ℕ) (i : Fin k) (t : Fin (3 * k + 1)) :
    okRec k colAt imp Q (s + 1) i t =
      match imp i t.val with
      | none => false
      | some f =>
          ((List.finRange k).all (fun j => okRec k colAt imp Q s j (f j))) &&
          (if ht : t.val + 1 < 3 * k + 1 then
             Q i (colAt i t.val) || okRec k colAt imp Q s i ⟨t.val + 1, ht⟩
           else Q i (colAt i t.val)) := rfl

private lemma okRec_mono (k : ℕ) (colAt : Fin k → ℕ → Fin 3)
    (imp : Fin k → ℕ → Option (Fin k → Fin (3 * k + 1))) (Q : Fin k → Fin 3 → Bool) :
    ∀ s i t, okRec k colAt imp Q (s + 1) i t = true → okRec k colAt imp Q s i t = true
  | 0, i, t, h => by
    rw [okRec_succ] at h
    simp only [okRec]
    cases himp : imp i t.val with
    | none => rw [himp] at h; simp at h
    | some f => simp
  | s + 1, i, t, h => by
    rw [okRec_succ] at h ⊢
    cases himp : imp i t.val with
    | none => rw [himp] at h; simp at h
    | some f =>
      rw [himp] at h
      simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
      refine ⟨fun j hj => okRec_mono k colAt imp Q s j (f j) (h.1 j hj), ?_⟩
      split_ifs at h ⊢ with ht
      · simp only [Bool.or_eq_true] at h ⊢
        rcases h.2 with hq | ho
        · exact Or.inl hq
        · exact Or.inr (okRec_mono k colAt imp Q s i ⟨t.val + 1, ht⟩ ho)
      · exact h.2

private lemma okRec_step_congr (k : ℕ) (colAt : Fin k → ℕ → Fin 3)
    (imp : Fin k → ℕ → Option (Fin k → Fin (3 * k + 1))) (Q : Fin k → Fin 3 → Bool)
    (s : ℕ) (h : ∀ i t, okRec k colAt imp Q (s + 1) i t = okRec k colAt imp Q s i t) :
    ∀ i t, okRec k colAt imp Q (s + 2) i t = okRec k colAt imp Q (s + 1) i t := by
  intro i t
  rw [okRec_succ, okRec_succ]
  cases imp i t.val with
  | none => rfl
  | some f =>
    dsimp only
    have hall : (List.finRange k).all (fun j => okRec k colAt imp Q (s + 1) j (f j)) =
        (List.finRange k).all (fun j => okRec k colAt imp Q s j (f j)) :=
      all_congr_mem _ _ _ (fun j _ => h j (f j))
    rw [hall]
    split_ifs with ht
    · rw [h i ⟨t.val + 1, ht⟩]
    · rfl

private lemma okRec_stable_from (k : ℕ) (colAt : Fin k → ℕ → Fin 3)
    (imp : Fin k → ℕ → Option (Fin k → Fin (3 * k + 1))) (Q : Fin k → Fin 3 → Bool)
    (s : ℕ) (h : ∀ i t, okRec k colAt imp Q (s + 1) i t = okRec k colAt imp Q s i t) :
    ∀ d i t, okRec k colAt imp Q (s + d + 1) i t = okRec k colAt imp Q (s + d) i t
  | 0, i, t => h i t
  | d + 1, i, t => okRec_step_congr k colAt imp Q (s + d) (okRec_stable_from k colAt imp Q s h d) i t

private lemma okRec_stable (k : ℕ) (colAt : Fin k → ℕ → Fin 3)
    (imp : Fin k → ℕ → Option (Fin k → Fin (3 * k + 1))) (Q : Fin k → Fin 3 → Bool) :
    ∀ i t, okRec k colAt imp Q (k * (3 * k + 1) + 1) i t = okRec k colAt imp Q (k * (3 * k + 1)) i t := by
  let R := k * (3 * k + 1)
  let S : ℕ → Finset (Fin k × Fin (3 * k + 1)) := fun s =>
    Finset.univ.filter (fun p => okRec k colAt imp Q s p.1 p.2 = true)
  have hsub : ∀ s, S (s + 1) ⊆ S s := by
    intro s p hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact okRec_mono k colAt imp Q s p.1 p.2 hp
  by_contra hne
  have hne_all : ∀ s ≤ R, ∃ p : Fin k × Fin (3 * k + 1),
      okRec k colAt imp Q (s + 1) p.1 p.2 ≠ okRec k colAt imp Q s p.1 p.2 := by
    intro s hs
    by_contra hall
    have heq : ∀ i t, okRec k colAt imp Q (s + 1) i t = okRec k colAt imp Q s i t := by
      intro i t
      by_contra hneq
      exact hall ⟨(i, t), hneq⟩
    have hR := okRec_stable_from k colAt imp Q s heq (R - s)
    have hadd : s + (R - s) = R := by omega
    rw [hadd] at hR
    exact hne hR
  have hlt_step : ∀ s ≤ R, (S (s + 1)).card < (S s).card := by
    intro s hs
    obtain ⟨p, hp⟩ := hne_all s hs
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (hsub s)]
    refine ⟨p, ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      cases h1 : okRec k colAt imp Q (s + 1) p.1 p.2
      · cases h0 : okRec k colAt imp Q s p.1 p.2
        · exfalso; exact hp (by rw [h1, h0])
        · rfl
      · exfalso
        have h0 := okRec_mono k colAt imp Q s p.1 p.2 h1
        exact hp (by rw [h1, h0])
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      cases h1 : okRec k colAt imp Q (s + 1) p.1 p.2
      · simp
      · exfalso
        have h0 := okRec_mono k colAt imp Q s p.1 p.2 h1
        exact hp (by rw [h1, h0])
  have hdec : ∀ s ≤ R + 1, (S s).card + s ≤ (S 0).card := by
    intro s
    induction s with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have h1 := ih (by omega)
      have h2 := hlt_step r (by omega)
      omega
  have htop : (S 0).card ≤ R := by
    calc (S 0).card ≤ (Finset.univ : Finset (Fin k × Fin (3 * k + 1))).card := Finset.card_le_univ _
      _ = k * (3 * k + 1) := by simp
  have hfin := hdec (R + 1) (le_refl _)
  omega

private def buildOkState (wireF wireT k : ℕ) (colAt : Fin k → ℕ → Fin 3)
    (imp : Fin k → ℕ → Option (Fin k → Fin (3 * k + 1))) (prevW : List ℕ)
    (p : Fin k × Fin (3 * k + 1)) (m : ℕ) : (List Gate × ℕ) :=
  match imp p.1 p.2.val with
  | none => ([], wireF)
  | some f =>
      let impWires := (List.finRange k).map (fun j => prevW.getD (pIdx k (j, f j)) wireF)
      let resAnd := andList wireT impWires m
      let m1 := m + resAnd.1.length
      let qWire := p.1.val * 3 + (colAt p.1 p.2.val).val
      if ht : p.2.val + 1 < 3 * k + 1 then
        let nextW := prevW.getD (pIdx k (p.1, ⟨p.2.val + 1, ht⟩)) wireF
        let gOr : Gate := ⟨GateOp.or, [qWire, nextW]⟩
        let gAnd : Gate := ⟨GateOp.and, [resAnd.2, m1]⟩
        (resAnd.1 ++ [gOr, gAnd], m1 + 1)
      else
        let gAnd : Gate := ⟨GateOp.and, [resAnd.2, qWire]⟩
        (resAnd.1 ++ [gAnd], m1)

private def buildOkPairs (wireF wireT k : ℕ) (colAt : Fin k → ℕ → Fin 3)
    (imp : Fin k → ℕ → Option (Fin k → Fin (3 * k + 1))) (prevW : List ℕ) :
    List (Fin k × Fin (3 * k + 1)) → ℕ → (List Gate × List ℕ)
  | [], _ => ([], [])
  | p :: rest, m =>
      let res1 := buildOkState wireF wireT k colAt imp prevW p m
      let m1 := m + res1.1.length
      let res2 := buildOkPairs wireF wireT k colAt imp prevW rest m1
      (res1.1 ++ res2.1, res1.2 :: res2.2)

private def buildOkRound (wireF wireT k : ℕ) (colAt : Fin k → ℕ → Fin 3)
    (imp : Fin k → ℕ → Option (Fin k → Fin (3 * k + 1))) (prevW : List ℕ) (m : ℕ) :
    (List Gate × List ℕ) :=
  buildOkPairs wireF wireT k colAt imp prevW (allPairs k) m

private def buildOkRounds (wireF wireT k : ℕ) (colAt : Fin k → ℕ → Fin 3)
    (imp : Fin k → ℕ → Option (Fin k → Fin (3 * k + 1))) :
    ℕ → ℕ → (List Gate × List ℕ)
  | 0, _ => ([], (allPairs k).map (fun p => if (imp p.1 p.2.val).isSome then wireT else wireF))
  | r + 1, m =>
      let res1 := buildOkRounds wireF wireT k colAt imp r m
      let m1 := m + res1.1.length
      let res2 := buildOkRound wireF wireT k colAt imp res1.2 m1
      (res1.1 ++ res2.1, res2.2)

private lemma buildOkState_props (wireF wireT k : ℕ) (hk : 0 < k)
    (colAt : Fin k → ℕ → Fin 3)
    (imp : Fin k → ℕ → Option (Fin k → Fin (3 * k + 1)))
    (prevW : List ℕ) (p : Fin k × Fin (3 * k + 1)) (m : ℕ)
    (hm : 3 * k + 2 ≤ m) (hF : wireF < m) (hT : wireT < m)
    (hprev : ∀ u < k * (3 * k + 1), prevW.getD u wireF < m) :
    (buildOkState wireF wireT k colAt imp prevW p m).1.length ≤ k + 1 ∧
    MGoodGates m (buildOkState wireF wireT k colAt imp prevW p m).1 ∧
    (buildOkState wireF wireT k colAt imp prevW p m).2 <
      m + (buildOkState wireF wireT k colAt imp prevW p m).1.length ∧
    ∀ (w : List Bool) (prevF : Fin k → Fin (3 * k + 1) → Bool) (Q : Fin k → Fin 3 → Bool),
      w.length = m → w.getD wireF false = false → w.getD wireT false = true →
      (∀ (i : Fin k) (c : Fin 3), w.getD (i.val * 3 + c.val) false = Q i c) →
      (∀ (i : Fin k) (t : Fin (3 * k + 1)), w.getD (prevW.getD (pIdx k (i, t)) wireF) false = prevF i t) →
      (wiresFrom (buildOkState wireF wireT k colAt imp prevW p m).1 w).getD
        (buildOkState wireF wireT k colAt imp prevW p m).2 false =
        (match imp p.1 p.2.val with
         | none => false
         | some f =>
             ((List.finRange k).all (fun j => prevF j (f j))) &&
             (if ht : p.2.val + 1 < 3 * k + 1 then
                Q p.1 (colAt p.1 p.2.val) || prevF p.1 ⟨p.2.val + 1, ht⟩
              else Q p.1 (colAt p.1 p.2.val))) := by
  unfold buildOkState
  cases himp : imp p.1 p.2.val with
  | none =>
    dsimp only
    refine ⟨by simp, mgoodGates_nil m, by simpa using hF, ?_⟩
    intro w prevF Q _ hFval _ _ _
    simpa [wiresFrom] using hFval
  | some f =>
    dsimp only
    set impWires := (List.finRange k).map (fun j => prevW.getD (pIdx k (j, f j)) wireF)
    set resAnd := andList wireT impWires m
    set m1 := m + resAnd.1.length
    set qWire := p.1.val * 3 + (colAt p.1 p.2.val).val
    have himpW_len : impWires.length = k := by simp [impWires]
    have himpW_lt : ∀ u ∈ impWires, u < m := by
      intro u hu; simp only [impWires, List.mem_map] at hu
      obtain ⟨j, _, rfl⟩ := hu
      exact hprev _ (pIdx_lt k (j, f j))
    have hAnd_len : resAnd.1.length = k - 1 := by rw [andList_len, himpW_len]
    have hAnd_good : MGoodGates m resAnd.1 := andList_good wireT impWires m himpW_lt
    have hAnd_out : resAnd.2 < m1 := andList_out_lt wireT impWires m hT himpW_lt
    have hq_lt : qWire < m := by
      have h1 := p.1.isLt; have h2 := (colAt p.1 p.2.val).isLt
      dsimp only [qWire]; omega
    split_ifs with ht
    · set nextW := prevW.getD (pIdx k (p.1, ⟨p.2.val + 1, ht⟩)) wireF
      set gOr : Gate := ⟨GateOp.or, [qWire, nextW]⟩
      set gAnd : Gate := ⟨GateOp.and, [resAnd.2, m1]⟩
      have hnext_lt : nextW < m := hprev _ (pIdx_lt k (p.1, ⟨p.2.val + 1, ht⟩))
      have hgOr : MGoodGate m1 gOr := by
        refine ⟨by simp [gOr], by simp [gOr], ?_⟩
        intro i hi; simp only [gOr, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with hi | hi <;> rw [hi] <;> omega
      have hgAnd : MGoodGate (m1 + 1) gAnd := by
        refine ⟨by simp [gAnd], by simp [gAnd], ?_⟩
        intro i hi; simp only [gAnd, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with hi | hi <;> rw [hi] <;> omega
      have hgood : MGoodGates m (resAnd.1 ++ [gOr, gAnd]) := by
        have h1 : MGoodGates m1 [gOr, gAnd] := by
          have hsp : [gOr, gAnd] = [gOr] ++ [gAnd] := rfl
          rw [hsp]; exact mgoodGates_append (mgoodGates_single hgOr) (by simpa using mgoodGates_single hgAnd)
        exact mgoodGates_append hAnd_good h1
      refine ⟨by change (resAnd.1 ++ [gOr, gAnd]).length ≤ k + 1; simp only [List.length_append, List.length_cons, List.length_nil]; omega,
        hgood, by change m1 + 1 < m + (resAnd.1 ++ [gOr, gAnd]).length; simp only [List.length_append, List.length_cons, List.length_nil, m1]; omega, ?_⟩
      intro w prevF Q hw hFval hTval hQE hprevE
      change (wiresFrom (resAnd.1 ++ [gOr, gAnd]) w).getD (m1 + 1) false = _
      have hsp : resAnd.1 ++ [gOr, gAnd] = resAnd.1 ++ [gOr] ++ [gAnd] := by simp
      rw [hsp, wiresFrom_append, wiresFrom_append]
      set w1 := wiresFrom resAnd.1 w
      have hw1_len : w1.length = m1 := by rw [length_wiresFrom, hw]
      set w2 := wiresFrom [gOr] w1
      have hw2_len : w2.length = m1 + 1 := by rw [length_wiresFrom, hw1_len]; simp
      have hm1_eq : m1 + 1 = w2.length := hw2_len.symm
      rw [hm1_eq, getD_wiresFrom_single]
      simp only [gAnd, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
        id_eq, Bool.and_true]
      have hv1 : w2.getD resAnd.2 false = (List.finRange k).all (fun j => prevF j (f j)) := by
        rw [getD_wiresFrom_lt [gOr] w1 resAnd.2 (by omega),
          andList_eval wireT impWires m w hw himpW_lt hTval]
        simp only [impWires, List.all_map]
        exact all_congr_mem (List.finRange k) _ _ (fun j _ => hprevE j (f j))
      have hv2 : w2.getD m1 false = (Q p.1 (colAt p.1 p.2.val) || prevF p.1 ⟨p.2.val + 1, ht⟩) := by
        have hm1_eq' : m1 = w1.length := hw1_len.symm
        rw [hm1_eq', getD_wiresFrom_single]
        simp only [gOr, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
          id_eq, Bool.or_false]
        rw [getD_wiresFrom_lt resAnd.1 w qWire (by omega),
          getD_wiresFrom_lt resAnd.1 w nextW (by omega),
          hQE p.1 (colAt p.1 p.2.val), hprevE p.1 ⟨p.2.val + 1, ht⟩]
      rw [hv1, hv2]
    · set gAnd : Gate := ⟨GateOp.and, [resAnd.2, qWire]⟩
      have hgAnd : MGoodGate m1 gAnd := by
        refine ⟨by simp [gAnd], by simp [gAnd], ?_⟩
        intro i hi; simp only [gAnd, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with hi | hi <;> rw [hi] <;> omega
      have hgood : MGoodGates m (resAnd.1 ++ [gAnd]) :=
        mgoodGates_append hAnd_good (mgoodGates_single hgAnd)
      refine ⟨by change (resAnd.1 ++ [gAnd]).length ≤ k + 1; simp only [List.length_append, List.length_cons, List.length_nil]; omega,
        hgood, by change m1 < m + (resAnd.1 ++ [gAnd]).length; simp only [List.length_append, List.length_cons, List.length_nil, m1]; omega, ?_⟩
      intro w prevF Q hw hFval hTval hQE hprevE
      change (wiresFrom (resAnd.1 ++ [gAnd]) w).getD m1 false = _
      rw [wiresFrom_append]
      set w1 := wiresFrom resAnd.1 w
      have hw1_len : w1.length = m1 := by rw [length_wiresFrom, hw]
      have hm1_eq : m1 = w1.length := hw1_len.symm
      rw [hm1_eq, getD_wiresFrom_single]
      simp only [gAnd, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
        id_eq, Bool.and_true]
      have hv1 : w1.getD resAnd.2 false = (List.finRange k).all (fun j => prevF j (f j)) := by
        rw [andList_eval wireT impWires m w hw himpW_lt hTval]
        simp only [impWires, List.all_map]
        exact all_congr_mem (List.finRange k) _ _ (fun j _ => hprevE j (f j))
      have hv2 : w1.getD qWire false = Q p.1 (colAt p.1 p.2.val) := by
        rw [getD_wiresFrom_lt resAnd.1 w qWire (by omega), hQE p.1 (colAt p.1 p.2.val)]
      rw [hv1, hv2]

private lemma buildOkPairs_props (wireF wireT k : ℕ) (hk : 0 < k)
    (colAt : Fin k → ℕ → Fin 3)
    (imp : Fin k → ℕ → Option (Fin k → Fin (3 * k + 1))) (prevW : List ℕ) :
    ∀ (sts : List (Fin k × Fin (3 * k + 1))) (m : ℕ),
      3 * k + 2 ≤ m → wireF < m → wireT < m →
      (∀ u < k * (3 * k + 1), prevW.getD u wireF < m) →
      (buildOkPairs wireF wireT k colAt imp prevW sts m).1.length ≤ sts.length * (k + 1) ∧
      (buildOkPairs wireF wireT k colAt imp prevW sts m).2.length = sts.length ∧
      MGoodGates m (buildOkPairs wireF wireT k colAt imp prevW sts m).1 ∧
      (∀ u < sts.length, (buildOkPairs wireF wireT k colAt imp prevW sts m).2.getD u wireF <
        m + (buildOkPairs wireF wireT k colAt imp prevW sts m).1.length) ∧
      ∀ (w : List Bool) (prevF : Fin k → Fin (3 * k + 1) → Bool) (Q : Fin k → Fin 3 → Bool),
        w.length = m → w.getD wireF false = false → w.getD wireT false = true →
        (∀ (i : Fin k) (c : Fin 3), w.getD (i.val * 3 + c.val) false = Q i c) →
        (∀ (i : Fin k) (t : Fin (3 * k + 1)), w.getD (prevW.getD (pIdx k (i, t)) wireF) false = prevF i t) →
        ∀ (u : ℕ) (hu : u < sts.length),
          let p := sts.getD u (⟨0, hk⟩, ⟨0, Nat.succ_pos _⟩)
          (wiresFrom (buildOkPairs wireF wireT k colAt imp prevW sts m).1 w).getD
            ((buildOkPairs wireF wireT k colAt imp prevW sts m).2.getD u wireF) false =
            (match imp p.1 p.2.val with
             | none => false
             | some f =>
                 ((List.finRange k).all (fun j => prevF j (f j))) &&
                 (if ht : p.2.val + 1 < 3 * k + 1 then
                    Q p.1 (colAt p.1 p.2.val) || prevF p.1 ⟨p.2.val + 1, ht⟩
                  else Q p.1 (colAt p.1 p.2.val)))
  | [], m, _, _, _, _ =>
    ⟨by simp [buildOkPairs], rfl, mgoodGates_nil m, fun _ hu => by simp at hu,
      fun _ _ _ _ _ _ _ _ _ hu => by simp at hu⟩
  | p :: rest, m, hm, hF, hT, hprev => by
    have h1 := buildOkState_props wireF wireT k hk colAt imp prevW p m hm hF hT hprev
    set res1 := buildOkState wireF wireT k colAt imp prevW p m
    set m1 := m + res1.1.length
    have h2 := buildOkPairs_props wireF wireT k hk colAt imp prevW rest m1 (by omega) (by omega) (by omega)
      (fun u hu => lt_of_lt_of_le (hprev u hu) (Nat.le_add_right ..))
    set res2 := buildOkPairs wireF wireT k colAt imp prevW rest m1
    have hgs_eq : (buildOkPairs wireF wireT k colAt imp prevW (p :: rest) m).1 = res1.1 ++ res2.1 := rfl
    have hws_eq : (buildOkPairs wireF wireT k colAt imp prevW (p :: rest) m).2 = res1.2 :: res2.2 := rfl
    refine ⟨?_, ?_, by rw [hgs_eq]; exact mgoodGates_append h1.2.1 h2.2.2.1, ?_, ?_⟩
    · rw [hgs_eq, List.length_append, List.length_cons]
      have ha := h1.1; have hb := h2.1
      have hmul : (rest.length + 1) * (k + 1) = rest.length * (k + 1) + (k + 1) := by ring
      omega
    · rw [hws_eq, List.length_cons, List.length_cons, h2.2.1]
    · intro u hu
      rw [hgs_eq, hws_eq, List.length_append]
      cases u with
      | zero =>
        simp only [List.getD_cons_zero]
        have := h1.2.2.1; omega
      | succ u' =>
        simp only [List.getD_cons_succ]
        have hu' : u' < rest.length := by simp at hu; omega
        have := h2.2.2.2.1 u' hu'; omega
    · intro w prevF Q hw hFval hTval hQE hprevE u hu
      rw [hgs_eq, hws_eq, wiresFrom_append]
      set w1 := wiresFrom res1.1 w
      have hw1_len : w1.length = m1 := by rw [length_wiresFrom, hw]
      cases u with
      | zero =>
        simp only [List.getD_cons_zero]
        have hlt : res1.2 < w1.length := by rw [hw1_len]; exact h1.2.2.1
        rw [getD_wiresFrom_lt res2.1 w1 res1.2 hlt]
        exact h1.2.2.2 w prevF Q hw hFval hTval hQE hprevE
      | succ u' =>
        simp only [List.getD_cons_succ]
        have hu' : u' < rest.length := by simp at hu; omega
        have hF1 : w1.getD wireF false = false := by
          rw [getD_wiresFrom_lt res1.1 w wireF (by omega)]; exact hFval
        have hT1 : w1.getD wireT false = true := by
          rw [getD_wiresFrom_lt res1.1 w wireT (by omega)]; exact hTval
        have hQE1 : ∀ (i : Fin k) (c : Fin 3), w1.getD (i.val * 3 + c.val) false = Q i c := by
          intro i c; have hi := i.isLt; have hc := c.isLt
          rw [getD_wiresFrom_lt res1.1 w _ (by omega)]; exact hQE i c
        have hprevE1 : ∀ (i : Fin k) (t : Fin (3 * k + 1)),
            w1.getD (prevW.getD (pIdx k (i, t)) wireF) false = prevF i t := by
          intro i t
          rw [getD_wiresFrom_lt res1.1 w _ (by rw [hw]; exact hprev _ (pIdx_lt k (i, t)))]
          exact hprevE i t
        exact h2.2.2.2.2 w1 prevF Q hw1_len hF1 hT1 hQE1 hprevE1 u' hu'

private lemma buildOkRound_props (wireF wireT k : ℕ) (hk : 0 < k)
    (colAt : Fin k → ℕ → Fin 3)
    (imp : Fin k → ℕ → Option (Fin k → Fin (3 * k + 1)))
    (prevW : List ℕ) (m : ℕ)
    (hm : 3 * k + 2 ≤ m) (hF : wireF < m) (hT : wireT < m)
    (hprev : ∀ u < k * (3 * k + 1), prevW.getD u wireF < m) :
    (buildOkRound wireF wireT k colAt imp prevW m).1.length ≤ k * (3 * k + 1) * (k + 1) ∧
    (buildOkRound wireF wireT k colAt imp prevW m).2.length = k * (3 * k + 1) ∧
    MGoodGates m (buildOkRound wireF wireT k colAt imp prevW m).1 ∧
    (∀ u < k * (3 * k + 1), (buildOkRound wireF wireT k colAt imp prevW m).2.getD u wireF <
      m + (buildOkRound wireF wireT k colAt imp prevW m).1.length) ∧
    ∀ (w : List Bool) (prevF : Fin k → Fin (3 * k + 1) → Bool) (Q : Fin k → Fin 3 → Bool),
      w.length = m → w.getD wireF false = false → w.getD wireT false = true →
      (∀ (i : Fin k) (c : Fin 3), w.getD (i.val * 3 + c.val) false = Q i c) →
      (∀ (i : Fin k) (t : Fin (3 * k + 1)), w.getD (prevW.getD (pIdx k (i, t)) wireF) false = prevF i t) →
      ∀ (i : Fin k) (t : Fin (3 * k + 1)),
        (wiresFrom (buildOkRound wireF wireT k colAt imp prevW m).1 w).getD
          ((buildOkRound wireF wireT k colAt imp prevW m).2.getD (pIdx k (i, t)) wireF) false =
          (match imp i t.val with
           | none => false
           | some f =>
               ((List.finRange k).all (fun j => prevF j (f j))) &&
               (if ht : t.val + 1 < 3 * k + 1 then
                  Q i (colAt i t.val) || prevF i ⟨t.val + 1, ht⟩
                else Q i (colAt i t.val))) := by
  have hb := buildOkPairs_props wireF wireT k hk colAt imp prevW (allPairs k) m hm hF hT hprev
  have hlen : (allPairs k).length = k * (3 * k + 1) := allPairs_len k
  unfold buildOkRound
  refine ⟨by rw [hlen] at hb; exact hb.1, by rw [hb.2.1, hlen], hb.2.2.1,
    fun u hu => hb.2.2.2.1 u (by rw [hlen]; exact hu), ?_⟩
  intro w prevF Q hw hFval hTval hQE hprevE i t
  have hu : pIdx k (i, t) < (allPairs k).length := by rw [hlen]; exact pIdx_lt k (i, t)
  have hev := hb.2.2.2.2 w prevF Q hw hFval hTval hQE hprevE (pIdx k (i, t)) hu
  dsimp only at hev
  rw [allPairs_getD k hk i t] at hev
  exact hev

private lemma buildOkRounds_props (wireF wireT k : ℕ) (hk : 0 < k)
    (colAt : Fin k → ℕ → Fin 3)
    (imp : Fin k → ℕ → Option (Fin k → Fin (3 * k + 1))) :
    ∀ r m, 3 * k + 2 ≤ m → wireF < m → wireT < m →
      (buildOkRounds wireF wireT k colAt imp r m).1.length ≤ r * (k * (3 * k + 1) * (k + 1)) ∧
      (buildOkRounds wireF wireT k colAt imp r m).2.length = k * (3 * k + 1) ∧
      MGoodGates m (buildOkRounds wireF wireT k colAt imp r m).1 ∧
      (∀ u < k * (3 * k + 1), (buildOkRounds wireF wireT k colAt imp r m).2.getD u wireF <
        m + (buildOkRounds wireF wireT k colAt imp r m).1.length) ∧
      ∀ (w : List Bool) (Q : Fin k → Fin 3 → Bool),
        w.length = m → w.getD wireF false = false → w.getD wireT false = true →
        (∀ (i : Fin k) (c : Fin 3), w.getD (i.val * 3 + c.val) false = Q i c) →
        ∀ (i : Fin k) (t : Fin (3 * k + 1)),
          (wiresFrom (buildOkRounds wireF wireT k colAt imp r m).1 w).getD
            ((buildOkRounds wireF wireT k colAt imp r m).2.getD (pIdx k (i, t)) wireF) false =
            okRec k colAt imp Q r i t
  | 0, m, _, hF, hT => by
    refine ⟨by simp [buildOkRounds], by simp [buildOkRounds, allPairs_len], mgoodGates_nil m, ?_, ?_⟩
    · intro u hu
      simp only [buildOkRounds, List.length_nil, Nat.add_zero]
      have hu' : u < (allPairs k).length := by rw [allPairs_len]; exact hu
      have hget : ((allPairs k).map (fun p => if (imp p.1 p.2.val).isSome then wireT else wireF)).getD u wireF =
          (if (imp ((allPairs k).getD u (⟨0, hk⟩, ⟨0, Nat.succ_pos _⟩)).1
              ((allPairs k).getD u (⟨0, hk⟩, ⟨0, Nat.succ_pos _⟩)).2.val).isSome then wireT else wireF) := by
        simp [List.getD, List.getElem?_eq_getElem hu']
      rw [hget]
      split_ifs <;> assumption
    · intro w Q _ hFval hTval _ i t
      simp only [buildOkRounds, wiresFrom, List.foldl_nil, okRec]
      have hu' : pIdx k (i, t) < (allPairs k).length := by rw [allPairs_len]; exact pIdx_lt k (i, t)
      have hget : ((allPairs k).map (fun p => if (imp p.1 p.2.val).isSome then wireT else wireF)).getD (pIdx k (i, t)) wireF =
          (if (imp ((allPairs k).getD (pIdx k (i, t)) (⟨0, hk⟩, ⟨0, Nat.succ_pos _⟩)).1
              ((allPairs k).getD (pIdx k (i, t)) (⟨0, hk⟩, ⟨0, Nat.succ_pos _⟩)).2.val).isSome then wireT else wireF) := by
        simp [List.getD, List.getElem?_eq_getElem hu']
      rw [hget, allPairs_getD k hk i t]
      cases (imp i t.val).isSome
      · simp only [Bool.false_eq_true, ite_false]; exact hFval
      · simp only [ite_true]; exact hTval
  | r + 1, m, hm, hF, hT => by
    have h1 := buildOkRounds_props wireF wireT k hk colAt imp r m hm hF hT
    set res1 := buildOkRounds wireF wireT k colAt imp r m
    set m1 := m + res1.1.length
    have h2 := buildOkRound_props wireF wireT k hk colAt imp res1.2 m1 (by omega) (by omega) (by omega) h1.2.2.2.1
    set res2 := buildOkRound wireF wireT k colAt imp res1.2 m1
    have hgs_eq : (buildOkRounds wireF wireT k colAt imp (r + 1) m).1 = res1.1 ++ res2.1 := rfl
    have hws_eq : (buildOkRounds wireF wireT k colAt imp (r + 1) m).2 = res2.2 := rfl
    refine ⟨?_, by rw [hws_eq]; exact h2.2.1, by rw [hgs_eq]; exact mgoodGates_append h1.2.2.1 h2.2.2.1, ?_, ?_⟩
    · rw [hgs_eq, List.length_append]
      have ha := h1.1; have hb := h2.1
      have hmul : (r + 1) * (k * (3 * k + 1) * (k + 1)) =
          r * (k * (3 * k + 1) * (k + 1)) + k * (3 * k + 1) * (k + 1) := by ring
      omega
    · intro u hu
      rw [hgs_eq, hws_eq, List.length_append]
      have := h2.2.2.2.1 u hu; omega
    · intro w Q hw hFval hTval hQE i t
      rw [hgs_eq, hws_eq, wiresFrom_append]
      set w1 := wiresFrom res1.1 w
      have hw1_len : w1.length = m1 := by rw [length_wiresFrom, hw]
      have hF1 : w1.getD wireF false = false := by
        rw [getD_wiresFrom_lt res1.1 w wireF (by omega)]; exact hFval
      have hT1 : w1.getD wireT false = true := by
        rw [getD_wiresFrom_lt res1.1 w wireT (by omega)]; exact hTval
      have hQE1 : ∀ (i0 : Fin k) (c : Fin 3), w1.getD (i0.val * 3 + c.val) false = Q i0 c := by
        intro i0 c; have hi0 := i0.isLt; have hc := c.isLt
        rw [getD_wiresFrom_lt res1.1 w _ (by omega)]; exact hQE i0 c
      have hprev1 : ∀ (i0 : Fin k) (t0 : Fin (3 * k + 1)),
          w1.getD (res1.2.getD (pIdx k (i0, t0)) wireF) false = okRec k colAt imp Q r i0 t0 :=
        h1.2.2.2.2 w Q hw hFval hTval hQE
      exact h2.2.2.2.2 w1 (okRec k colAt imp Q r) Q hw1_len hF1 hT1 hQE1 hprev1 i t

private def step3 (a b : Fin 3) : ℤ :=
  if (a.val + 1) % 3 = b.val then 1 else -1

private lemma step3_abs (a b : Fin 3) : step3 a b = 1 ∨ step3 a b = -1 := by
  unfold step3; split_ifs <;> simp

private lemma step3_mod3 {a b : Fin 3} (hne : a ≠ b) :
    ((a.val : ℤ) + step3 a b) % 3 = (b.val : ℤ) := by
  have ha := a.isLt; have hb := b.isLt
  have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
  unfold step3; split_ifs <;> omega

private def colorAt {n : ℕ} (g : Fin (n + 1) → Fin 3) (y : Fin (n + 1) → ℤ) (v : Fin (n + 1)) : Fin 3 :=
  ⟨((((g v).val : ℤ) + y v) % 3).toNat, by omega⟩

private lemma colorAt_val {n : ℕ} (g : Fin (n + 1) → Fin 3) (y : Fin (n + 1) → ℤ) (v : Fin (n + 1)) :
    ((colorAt g y v).val : ℤ) = (((g v).val : ℤ) + y v) % 3 := by
  dsimp only [colorAt]; omega

private lemma colorAt_eq {n : ℕ} (g : Fin (n + 1) → Fin 3) (y1 y2 : Fin (n + 1) → ℤ) (v : Fin (n + 1))
    (h : (((g v).val : ℤ) + y1 v) % 3 = (((g v).val : ℤ) + y2 v) % 3) :
    colorAt g y1 v = colorAt g y2 v := by
  apply Fin.ext
  have h1 := colorAt_val g y1 v
  have h2 := colorAt_val g y2 v
  omega

private lemma colorAt_shift {n : ℕ} (g : Fin (n + 1) → Fin 3) (y : Fin (n + 1) → ℤ) (c : ℤ) (v : Fin (n + 1)) :
    colorAt g (fun u => y u + 3 * c) v = colorAt g y v :=
  colorAt_eq g _ _ v (by omega)

private def ValidEdge {n m : ℕ} (src dst : Fin m → Fin (n + 1)) (g : Fin (n + 1) → Fin 3)
    (y : Fin (n + 1) → ℤ) : Prop :=
  ∀ e : Fin m,
    (step3 (g (src e)) (g (dst e)) = 1 → (y (dst e) = y (src e) ∨ y (dst e) = y (src e) + 1)) ∧
    (step3 (g (src e)) (g (dst e)) = -1 → (y (dst e) = y (src e) ∨ y (dst e) = y (src e) - 1))

private lemma validEdge_shift {n m : ℕ} {src dst : Fin m → Fin (n + 1)} {g : Fin (n + 1) → Fin 3}
    {y : Fin (n + 1) → ℤ} (hy : ValidEdge src dst g y) (c : ℤ) :
    ValidEdge src dst g (fun v => y v + c) := by
  intro e
  have he := hy e
  dsimp only
  exact ⟨fun h => by rcases he.1 h with h1 | h1 <;> omega,
    fun h => by rcases he.2 h with h1 | h1 <;> omega⟩

private lemma validEdge_min {n m : ℕ} {src dst : Fin m → Fin (n + 1)} {g : Fin (n + 1) → Fin 3}
    {y1 y2 : Fin (n + 1) → ℤ} (h1 : ValidEdge src dst g y1) (h2 : ValidEdge src dst g y2) :
    ValidEdge src dst g (fun v => min (y1 v) (y2 v)) := by
  intro e
  have e1 := h1 e; have e2 := h2 e
  dsimp only
  constructor
  · intro hs
    rcases e1.1 hs with a | a <;> rcases e2.1 hs with b | b <;> omega
  · intro hs
    rcases e1.2 hs with a | a <;> rcases e2.2 hs with b | b <;> omega

private lemma validEdge_max {n m : ℕ} {src dst : Fin m → Fin (n + 1)} {g : Fin (n + 1) → Fin 3}
    {y1 y2 : Fin (n + 1) → ℤ} (h1 : ValidEdge src dst g y1) (h2 : ValidEdge src dst g y2) :
    ValidEdge src dst g (fun v => max (y1 v) (y2 v)) := by
  intro e
  have e1 := h1 e; have e2 := h2 e
  dsimp only
  constructor
  · intro hs
    rcases e1.1 hs with a | a <;> rcases e2.1 hs with b | b <;> omega
  · intro hs
    rcases e1.2 hs with a | a <;> rcases e2.2 hs with b | b <;> omega

private def isWalk {n m : ℕ} (src dst : Fin m → Fin (n + 1)) :
    Fin (n + 1) → Fin (n + 1) → List (Fin m × Bool) → Prop
  | u, v, [] => u = v
  | u, v, (e, dir) :: rest =>
      (if dir then src e = u else dst e = u) ∧
      isWalk src dst (if dir then dst e else src e) v rest

private lemma isWalk_append {n m : ℕ} (src dst : Fin m → Fin (n + 1)) :
    ∀ (P Q : List (Fin m × Bool)) (u v w : Fin (n + 1)),
      isWalk src dst u v P → isWalk src dst v w Q → isWalk src dst u w (P ++ Q)
  | [], _, _, _, _, h1, h2 => by subst h1; exact h2
  | (e, dir) :: rest, Q, u, v, w, h1, h2 =>
      ⟨h1.1, isWalk_append src dst rest Q (if dir then dst e else src e) v w h1.2 h2⟩

private lemma exists_walk_of_conn {n m : ℕ} (src dst : Fin m → Fin (n + 1))
    (u v : Fin (n + 1))
    (h : Relation.ReflTransGen (fun a b => ∃ e, (src e = a ∧ dst e = b) ∨ (src e = b ∧ dst e = a)) u v) :
    ∃ P : List (Fin m × Bool), isWalk src dst u v P := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | tail _ hstep ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hstep
    · exact ⟨P ++ [(e, true)], isWalk_append src dst P [(e, true)] _ _ _ hP ⟨h1, h2⟩⟩
    · exact ⟨P ++ [(e, false)], isWalk_append src dst P [(e, false)] _ _ _ hP ⟨h2, h1⟩⟩

private def walkFlow {m : ℕ} : List (Fin m × Bool) → Fin m → ℤ
  | [], _ => 0
  | (e', dir) :: rest, e => (if e' = e then (if dir then 1 else -1) else 0) + walkFlow rest e

private lemma walkFlow_append {m : ℕ} :
    ∀ (P Q : List (Fin m × Bool)) (e : Fin m), walkFlow (P ++ Q) e = walkFlow P e + walkFlow Q e
  | [], _, _ => by simp [walkFlow]
  | (e', dir) :: rest, Q, e => by
    simp only [List.cons_append, walkFlow, walkFlow_append rest Q e]
    ring

private def walkWeight {m : ℕ} (w : Fin m → ℤ) : List (Fin m × Bool) → ℤ
  | [] => 0
  | (e, dir) :: rest => (if dir then w e else -w e) + walkWeight w rest

private lemma walkWeight_append {m : ℕ} (w : Fin m → ℤ) :
    ∀ (P Q : List (Fin m × Bool)), walkWeight w (P ++ Q) = walkWeight w P + walkWeight w Q
  | [], _ => by simp [walkWeight]
  | (e, dir) :: rest, Q => by
    simp only [List.cons_append, walkWeight, walkWeight_append w rest Q]
    ring

private lemma walkWeight_eq_sum {m : ℕ} (w : Fin m → ℤ) :
    ∀ (P : List (Fin m × Bool)), walkWeight w P = ∑ e : Fin m, walkFlow P e * w e
  | [] => by simp [walkWeight, walkFlow]
  | (e0, dir) :: rest => by
    simp only [walkWeight, walkFlow]
    have hsum : (∑ e : Fin m, ((if e0 = e then (if dir then (1 : ℤ) else -1) else 0) + walkFlow rest e) * w e) =
        (∑ e : Fin m, (if e0 = e then (if dir then (1 : ℤ) else -1) else 0) * w e) +
        (∑ e : Fin m, walkFlow rest e * w e) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [hsum, ← walkWeight_eq_sum w rest]
    have hfirst : (∑ e : Fin m, (if e0 = e then (if dir then (1 : ℤ) else -1) else 0) * w e) =
        if dir then w e0 else -w e0 := by
      have heq : (fun e : Fin m => (if e0 = e then (if dir then (1 : ℤ) else -1) else 0) * w e) =
          (fun e : Fin m => if e0 = e then (if dir then w e else -w e) else 0) := by
        funext e; split_ifs <;> ring
      rw [heq]; simp
    rw [hfirst]

private lemma walkFlow_boundary {n m : ℕ} (src dst : Fin m → Fin (n + 1)) :
    ∀ (P : List (Fin m × Bool)) (u v : Fin (n + 1)), isWalk src dst u v P →
      ∀ x : Fin (n + 1),
        (∑ e : Fin m, if src e = x then walkFlow P e else 0) -
        (∑ e : Fin m, if dst e = x then walkFlow P e else 0) =
        (if u = x then (1 : ℤ) else 0) - (if v = x then 1 else 0)
  | [], u, v, h, x => by subst h; simp [walkFlow]
  | (e0, dir) :: rest, u, v, h, x => by
    have hih := walkFlow_boundary src dst rest (if dir then dst e0 else src e0) v h.2 x
    have h1 : (∑ e : Fin m, if src e = x then walkFlow ((e0, dir) :: rest) e else 0) =
        (if src e0 = x then (if dir then (1 : ℤ) else -1) else 0) +
        (∑ e : Fin m, if src e = x then walkFlow rest e else 0) := by
      simp only [walkFlow]
      have hsp : (∑ e : Fin m, if src e = x then (if e0 = e then (if dir then (1 : ℤ) else -1) else 0) + walkFlow rest e else 0) =
          (∑ e : Fin m, if e0 = e then (if src e = x then (if dir then (1 : ℤ) else -1) else 0) else 0) +
          (∑ e : Fin m, if src e = x then walkFlow rest e else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      rw [hsp]; simp
    have h2 : (∑ e : Fin m, if dst e = x then walkFlow ((e0, dir) :: rest) e else 0) =
        (if dst e0 = x then (if dir then (1 : ℤ) else -1) else 0) +
        (∑ e : Fin m, if dst e = x then walkFlow rest e else 0) := by
      simp only [walkFlow]
      have hsp : (∑ e : Fin m, if dst e = x then (if e0 = e then (if dir then (1 : ℤ) else -1) else 0) + walkFlow rest e else 0) =
          (∑ e : Fin m, if e0 = e then (if dst e = x then (if dir then (1 : ℤ) else -1) else 0) else 0) +
          (∑ e : Fin m, if dst e = x then walkFlow rest e else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      rw [hsp]; simp
    rw [h1, h2]
    cases dir
    · simp only [Bool.false_eq_true, ite_false] at h hih ⊢
      rw [← h.1]; omega
    · simp only [ite_true] at h hih ⊢
      rw [← h.1]; omega

private lemma validEdge_to_coloring {n m : ℕ} (src dst : Fin m → Fin (n + 1))
    (g : Fin (n + 1) → Fin 3) (hg : ∀ e, g (src e) ≠ g (dst e))
    (y : Fin (n + 1) → ℤ) (hy : ValidEdge src dst g y) :
    (∀ e, colorAt g y (src e) ≠ colorAt g y (dst e)) ∧
    ∀ d : Fin m → ℤ,
      (∀ v : Fin (n + 1), (∑ e : Fin m, if src e = v then d e else 0) =
        ∑ e : Fin m, if dst e = v then d e else 0) →
      (∑ e : Fin m, d e * step3 (colorAt g y (src e)) (colorAt g y (dst e))) =
        ∑ e : Fin m, d e * step3 (g (src e)) (g (dst e)) := by
  have hedge : ∀ e, colorAt g y (src e) ≠ colorAt g y (dst e) ∧
      step3 (colorAt g y (src e)) (colorAt g y (dst e)) - step3 (g (src e)) (g (dst e)) =
        -2 * (y (dst e) - y (src e)) := by
    intro e
    have hgm := step3_mod3 (hg e)
    have hga := step3_abs (g (src e)) (g (dst e))
    have hs := colorAt_val g y (src e)
    have hd := colorAt_val g y (dst e)
    have he := hy e
    have h1 := (g (src e)).isLt; have h2 := (g (dst e)).isLt
    have h3 := (colorAt g y (src e)).isLt; have h4 := (colorAt g y (dst e)).isLt
    rcases hga with hga | hga
    · rw [hga] at hgm
      rcases he.1 hga with hdy | hdy
      · have hne : colorAt g y (src e) ≠ colorAt g y (dst e) := fun h => by
          have : (colorAt g y (src e)).val = (colorAt g y (dst e)).val := congrArg Fin.val h
          omega
        refine ⟨hne, ?_⟩
        unfold step3 at hga ⊢
        split_ifs at hga ⊢ <;> omega
      · have hne : colorAt g y (src e) ≠ colorAt g y (dst e) := fun h => by
          have : (colorAt g y (src e)).val = (colorAt g y (dst e)).val := congrArg Fin.val h
          omega
        refine ⟨hne, ?_⟩
        unfold step3 at hga ⊢
        split_ifs at hga ⊢ <;> omega
    · rw [hga] at hgm
      rcases he.2 hga with hdy | hdy
      · have hne : colorAt g y (src e) ≠ colorAt g y (dst e) := fun h => by
          have : (colorAt g y (src e)).val = (colorAt g y (dst e)).val := congrArg Fin.val h
          omega
        refine ⟨hne, ?_⟩
        unfold step3 at hga ⊢
        split_ifs at hga ⊢ <;> omega
      · have hne : colorAt g y (src e) ≠ colorAt g y (dst e) := fun h => by
          have : (colorAt g y (src e)).val = (colorAt g y (dst e)).val := congrArg Fin.val h
          omega
        refine ⟨hne, ?_⟩
        unfold step3 at hga ⊢
        split_ifs at hga ⊢ <;> omega
  refine ⟨fun e => (hedge e).1, ?_⟩
  intro d hc
  have hdiff : (∑ e : Fin m, d e * step3 (colorAt g y (src e)) (colorAt g y (dst e))) -
      (∑ e : Fin m, d e * step3 (g (src e)) (g (dst e))) =
      -2 * ((∑ e : Fin m, d e * y (dst e)) - (∑ e : Fin m, d e * y (src e))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h2 := (hedge e).2
    calc d e * step3 (colorAt g y (src e)) (colorAt g y (dst e)) - d e * step3 (g (src e)) (g (dst e))
        = d e * (step3 (colorAt g y (src e)) (colorAt g y (dst e)) - step3 (g (src e)) (g (dst e))) := by ring
      _ = d e * (-2 * (y (dst e) - y (src e))) := by rw [h2]
      _ = -2 * (d e * y (dst e) - d e * y (src e)) := by ring
  have hdst : (∑ e : Fin m, d e * y (dst e)) =
      ∑ v : Fin (n + 1), (∑ e : Fin m, if dst e = v then d e else 0) * y v := by
    trans (∑ e : Fin m, ∑ v : Fin (n + 1), if dst e = v then d e * y v else 0)
    · exact Finset.sum_congr rfl fun e _ => by simp
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
  have hsrc : (∑ e : Fin m, d e * y (src e)) =
      ∑ v : Fin (n + 1), (∑ e : Fin m, if src e = v then d e else 0) * y v := by
    trans (∑ e : Fin m, ∑ v : Fin (n + 1), if src e = v then d e * y v else 0)
    · exact Finset.sum_congr rfl fun e _ => by simp
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
  have hzero : (∑ e : Fin m, d e * y (dst e)) = ∑ e : Fin m, d e * y (src e) := by
    rw [hdst, hsrc]
    exact Finset.sum_congr rfl fun v _ => by rw [hc v]
  omega

private lemma coloring_to_validEdge {n m : ℕ} (src dst : Fin m → Fin (n + 1))
    (hconn : ∀ v : Fin (n + 1),
      Relation.ReflTransGen (fun a b => ∃ e, (src e = a ∧ dst e = b) ∨ (src e = b ∧ dst e = a)) 0 v)
    (g f : Fin (n + 1) → Fin 3)
    (hg : ∀ e, g (src e) ≠ g (dst e)) (hf : ∀ e, f (src e) ≠ f (dst e))
    (hsame : ∀ d : Fin m → ℤ,
      (∀ v : Fin (n + 1), (∑ e : Fin m, if src e = v then d e else 0) =
        ∑ e : Fin m, if dst e = v then d e else 0) →
      (∑ e : Fin m, d e * step3 (f (src e)) (f (dst e))) =
        ∑ e : Fin m, d e * step3 (g (src e)) (g (dst e))) :
    ∃ y : Fin (n + 1) → ℤ, ValidEdge src dst g y ∧ ∀ v, colorAt g y v = f v := by
  let w : Fin m → ℤ := fun e =>
    if step3 (g (src e)) (g (dst e)) = step3 (f (src e)) (f (dst e)) then 0
    else step3 (g (src e)) (g (dst e))
  have hw_rel : ∀ e, step3 (g (src e)) (g (dst e)) - step3 (f (src e)) (f (dst e)) = 2 * w e := by
    intro e
    have h1 := step3_abs (g (src e)) (g (dst e))
    have h2 := step3_abs (f (src e)) (f (dst e))
    dsimp only [w]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
  have hw_circ : ∀ d : Fin m → ℤ,
      (∀ v : Fin (n + 1), (∑ e : Fin m, if src e = v then d e else 0) =
        ∑ e : Fin m, if dst e = v then d e else 0) →
      (∑ e : Fin m, d e * w e) = 0 := by
    intro d hc
    have h2 : 2 * (∑ e : Fin m, d e * w e) =
        (∑ e : Fin m, d e * step3 (g (src e)) (g (dst e))) -
        (∑ e : Fin m, d e * step3 (f (src e)) (f (dst e))) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by
        calc 2 * (d e * w e) = d e * (2 * w e) := by ring
          _ = d e * (step3 (g (src e)) (g (dst e)) - step3 (f (src e)) (f (dst e))) := by rw [← hw_rel e]
          _ = d e * step3 (g (src e)) (g (dst e)) - d e * step3 (f (src e)) (f (dst e)) := by ring
    have hs := hsame d hc
    omega
  let walkOf : Fin (n + 1) → List (Fin m × Bool) := fun v =>
    Classical.choose (exists_walk_of_conn src dst 0 v (hconn v))
  have hwalkOf : ∀ v, isWalk src dst 0 v (walkOf v) := fun v =>
    Classical.choose_spec (exists_walk_of_conn src dst 0 v (hconn v))
  let p : Fin (n + 1) → ℤ := fun v => walkWeight w (walkOf v)
  have hp_edge : ∀ e : Fin m, p (dst e) - p (src e) = w e := by
    intro e
    let P1 := walkOf (src e) ++ [(e, true)]
    let P2 := walkOf (dst e)
    have hP1 : isWalk src dst 0 (dst e) P1 :=
      isWalk_append src dst (walkOf (src e)) [(e, true)] 0 (src e) (dst e) (hwalkOf (src e)) ⟨rfl, rfl⟩
    let d : Fin m → ℤ := fun e' => walkFlow P1 e' - walkFlow P2 e'
    have hd_circ : ∀ v : Fin (n + 1),
        (∑ e' : Fin m, if src e' = v then d e' else 0) =
        ∑ e' : Fin m, if dst e' = v then d e' else 0 := by
      intro v
      have b1 := walkFlow_boundary src dst P1 0 (dst e) hP1 v
      have b2 := walkFlow_boundary src dst P2 0 (dst e) (hwalkOf (dst e)) v
      have hs1 : (∑ e' : Fin m, if src e' = v then d e' else 0) =
          (∑ e' : Fin m, if src e' = v then walkFlow P1 e' else 0) -
          (∑ e' : Fin m, if src e' = v then walkFlow P2 e' else 0) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e' _ => by dsimp only [d]; split_ifs <;> ring
      have hs2 : (∑ e' : Fin m, if dst e' = v then d e' else 0) =
          (∑ e' : Fin m, if dst e' = v then walkFlow P1 e' else 0) -
          (∑ e' : Fin m, if dst e' = v then walkFlow P2 e' else 0) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e' _ => by dsimp only [d]; split_ifs <;> ring
      omega
    have hzero := hw_circ d hd_circ
    have hsum_eq : (∑ e' : Fin m, d e' * w e') = walkWeight w P1 - walkWeight w P2 := by
      rw [walkWeight_eq_sum w P1, walkWeight_eq_sum w P2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e' _ => by dsimp only [d]; ring
    have hP1w : walkWeight w P1 = p (src e) + w e := by
      dsimp only [P1, p]
      rw [walkWeight_append]; simp [walkWeight]
    have hP2w : walkWeight w P2 = p (dst e) := rfl
    omega
  let c0 : ℤ := ((f 0).val : ℤ) - ((g 0).val : ℤ) - p 0
  let y : Fin (n + 1) → ℤ := fun v => p v + c0
  have hy_edge : ∀ e : Fin m, y (dst e) - y (src e) = w e := fun e => by
    have := hp_edge e; dsimp only [y]; omega
  have hy_valid : ValidEdge src dst g y := by
    intro e
    have hye := hy_edge e
    dsimp only [w] at hye
    constructor
    · intro h1; rw [h1] at hye; split_ifs at hye <;> omega
    · intro h1; rw [h1] at hye; split_ifs at hye <;> omega
  have hcol_edge : ∀ e : Fin m,
      (((g (src e)).val : ℤ) + y (src e)) % 3 = ((f (src e)).val : ℤ) ↔
      (((g (dst e)).val : ℤ) + y (dst e)) % 3 = ((f (dst e)).val : ℤ) := by
    intro e
    have hgm := step3_mod3 (hg e)
    have hfm := step3_mod3 (hf e)
    have hga := step3_abs (g (src e)) (g (dst e))
    have hfa := step3_abs (f (src e)) (f (dst e))
    have hye := hy_edge e
    have hwr := hw_rel e
    have h1 := (g (src e)).isLt; have h2 := (g (dst e)).isLt
    have h3 := (f (src e)).isLt; have h4 := (f (dst e)).isLt
    rcases hga with hga | hga <;> rcases hfa with hfa | hfa <;>
      rw [hga] at hgm hwr <;> rw [hfa] at hfm hwr <;> omega
  have hwalk_col : ∀ (P : List (Fin m × Bool)) (u v : Fin (n + 1)),
      isWalk src dst u v P →
      (((g u).val : ℤ) + y u) % 3 = ((f u).val : ℤ) →
      (((g v).val : ℤ) + y v) % 3 = ((f v).val : ℤ) := by
    intro P
    induction P with
    | nil => intro u v h hu; subst h; exact hu
    | cons s rest ih =>
      rcases s with ⟨e, dir⟩
      intro u v h hu
      cases dir
      · simp only [isWalk, Bool.false_eq_true, ite_false] at h
        rw [← h.1] at hu
        exact ih (src e) v h.2 ((hcol_edge e).mpr hu)
      · simp only [isWalk, ite_true] at h
        rw [← h.1] at hu
        exact ih (dst e) v h.2 ((hcol_edge e).mp hu)
  refine ⟨y, hy_valid, fun v => ?_⟩
  have h0 : (((g 0).val : ℤ) + y 0) % 3 = ((f 0).val : ℤ) := by
    have hf0 := (f 0).isLt
    dsimp only [y, c0]; omega
  have hv := hwalk_col (walkOf v) 0 v (hwalkOf v) h0
  apply Fin.ext
  have hcv := colorAt_val g y v
  omega

private def ValidLift {n m : ℕ} (src dst : Fin m → Fin (n + 1))
    (g : Fin (n + 1) → Fin 3) (A : Fin (n + 1) → Fin 3 → Bool)
    (y0 : Fin (n + 1) → ℤ) (k : ℕ) (r : Fin (n + 1) → ℕ) : Prop :=
  (∀ v, r v ≤ 3 * k) ∧
  ValidEdge src dst g (fun v => y0 v + (r v : ℤ)) ∧
  ∀ v, A v (colorAt g (fun u => y0 u + (r u : ℤ)) v) = true

private lemma validLift_min {n m k : ℕ} {src dst : Fin m → Fin (n + 1)}
    {g : Fin (n + 1) → Fin 3} {A : Fin (n + 1) → Fin 3 → Bool} {y0 : Fin (n + 1) → ℤ}
    {r1 r2 : Fin (n + 1) → ℕ}
    (h1 : ValidLift src dst g A y0 k r1) (h2 : ValidLift src dst g A y0 k r2) :
    ValidLift src dst g A y0 k (fun v => min (r1 v) (r2 v)) := by
  refine ⟨fun v => le_trans (min_le_left _ _) (h1.1 v), ?_, ?_⟩
  · have hve := validEdge_min h1.2.1 h2.2.1
    have heq : (fun v => min (y0 v + (r1 v : ℤ)) (y0 v + (r2 v : ℤ))) =
        (fun v => y0 v + ((min (r1 v) (r2 v) : ℕ) : ℤ)) := by
      funext v; omega
    rwa [heq] at hve
  · intro v
    by_cases hle : r1 v ≤ r2 v
    · have hmin : min (r1 v) (r2 v) = r1 v := min_eq_left hle
      have hcol : colorAt g (fun u => y0 u + ((min (r1 u) (r2 u) : ℕ) : ℤ)) v =
          colorAt g (fun u => y0 u + (r1 u : ℤ)) v := colorAt_eq g _ _ v (by rw [hmin])
      rw [hcol]; exact h1.2.2 v
    · have hmin : min (r1 v) (r2 v) = r2 v := min_eq_right (by omega)
      have hcol : colorAt g (fun u => y0 u + ((min (r1 u) (r2 u) : ℕ) : ℤ)) v =
          colorAt g (fun u => y0 u + (r2 u : ℤ)) v := colorAt_eq g _ _ v (by rw [hmin])
      rw [hcol]; exact h2.2.2 v

private lemma validLift_max {n m k : ℕ} {src dst : Fin m → Fin (n + 1)}
    {g : Fin (n + 1) → Fin 3} {A : Fin (n + 1) → Fin 3 → Bool} {y0 : Fin (n + 1) → ℤ}
    {r1 r2 : Fin (n + 1) → ℕ}
    (h1 : ValidLift src dst g A y0 k r1) (h2 : ValidLift src dst g A y0 k r2) :
    ValidLift src dst g A y0 k (fun v => max (r1 v) (r2 v)) := by
  refine ⟨fun v => max_le (h1.1 v) (h2.1 v), ?_, ?_⟩
  · have hve := validEdge_max h1.2.1 h2.2.1
    have heq : (fun v => max (y0 v + (r1 v : ℤ)) (y0 v + (r2 v : ℤ))) =
        (fun v => y0 v + ((max (r1 v) (r2 v) : ℕ) : ℤ)) := by
      funext v; omega
    rwa [heq] at hve
  · intro v
    by_cases hle : r1 v ≤ r2 v
    · have hmax : max (r1 v) (r2 v) = r2 v := max_eq_right hle
      have hcol : colorAt g (fun u => y0 u + ((max (r1 u) (r2 u) : ℕ) : ℤ)) v =
          colorAt g (fun u => y0 u + (r2 u : ℤ)) v := colorAt_eq g _ _ v (by rw [hmax])
      rw [hcol]; exact h2.2.2 v
    · have hmax : max (r1 v) (r2 v) = r1 v := max_eq_left (by omega)
      have hcol : colorAt g (fun u => y0 u + ((max (r1 u) (r2 u) : ℕ) : ℤ)) v =
          colorAt g (fun u => y0 u + (r1 u : ℤ)) v := colorAt_eq g _ _ v (by rw [hmax])
      rw [hcol]; exact h1.2.2 v

private lemma validLift_finset_inf {n m k : ℕ} {α : Type*} [DecidableEq α]
    {src dst : Fin m → Fin (n + 1)} {g : Fin (n + 1) → Fin 3}
    {A : Fin (n + 1) → Fin 3 → Bool} {y0 : Fin (n + 1) → ℤ}
    (S : Finset α) (hS : S.Nonempty) (F : α → Fin (n + 1) → ℕ)
    (hF : ∀ a ∈ S, ValidLift src dst g A y0 k (F a)) :
    ValidLift src dst g A y0 k (fun v => S.inf' hS (fun a => F a v)) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hF a (Finset.mem_singleton_self a)
  | cons a s has hs ih =>
    have h1 := hF a (Finset.mem_cons_self a s)
    have h2 := ih (fun b hb => hF b (Finset.mem_cons_of_mem hb))
    have heq : (fun v => (Finset.cons a s has).inf' (Finset.cons_nonempty has) (fun b => F b v)) =
        (fun v => min (F a v) (s.inf' hs (fun b => F b v))) := by
      funext v; exact Finset.inf'_cons (f := fun b => F b v) hs
    rw [heq]
    exact validLift_min h1 h2

private lemma validLift_finset_sup {n m k : ℕ} {α : Type*} [DecidableEq α]
    {src dst : Fin m → Fin (n + 1)} {g : Fin (n + 1) → Fin 3}
    {A : Fin (n + 1) → Fin 3 → Bool} {y0 : Fin (n + 1) → ℤ}
    (S : Finset α) (hS : S.Nonempty) (F : α → Fin (n + 1) → ℕ)
    (hF : ∀ a ∈ S, ValidLift src dst g A y0 k (F a)) :
    ValidLift src dst g A y0 k (fun v => S.sup' hS (fun a => F a v)) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hF a (Finset.mem_singleton_self a)
  | cons a s has hs ih =>
    have h1 := hF a (Finset.mem_cons_self a s)
    have h2 := ih (fun b hb => hF b (Finset.mem_cons_of_mem hb))
    have heq : (fun v => (Finset.cons a s has).sup' (Finset.cons_nonempty has) (fun b => F b v)) =
        (fun v => max (F a v) (s.sup' hs (fun b => F b v))) := by
      funext v; exact Finset.sup'_cons (f := fun b => F b v) hs
    rw [heq]
    exact validLift_max h1 h2

private lemma fold_to_bounded {n m k : ℕ} (src dst : Fin m → Fin (n + 1))
    (port : Fin k → Fin (n + 1)) (g : Fin (n + 1) → Fin 3)
    (A : Fin (n + 1) → Fin 3 → Bool) (y0 : Fin (n + 1) → ℤ)
    (hy0_e : ValidEdge src dst g y0) (hy0_A : ∀ v, A v (colorAt g y0 v) = true)
    (Q : Fin k → Fin 3 → Bool) :
    (∃ y : Fin (n + 1) → ℤ, ValidEdge src dst g y ∧
      (∀ v, A v (colorAt g y v) = true) ∧ (∀ i, Q i (colorAt g y (port i)) = true)) ↔
    (∃ r : Fin (n + 1) → ℕ, ValidLift src dst g A y0 k r ∧
      ∀ i, Q i (colorAt g (fun u => y0 u + (r u : ℤ)) (port i)) = true) := by
  constructor
  · rintro ⟨y, hye, hyA, hyQ⟩
    by_cases hk : k = 0
    · refine ⟨fun _ => 0, ⟨fun _ => Nat.zero_le _, ?_, ?_⟩, fun i => absurd i.isLt (by omega)⟩
      · simpa using hy0_e
      · simpa using hy0_A
    · have hkpos : 0 < k := by omega
      have hne_k : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hkpos⟩, Finset.mem_univ _⟩
      let M : ℤ := Finset.univ.inf' hne_k (fun i => y (port i) - y0 (port i))
      let t : ℤ := max 0 (-M)
      let ys : Fin (n + 1) → ℤ := fun v => max (y v + 3 * t) (y0 v)
      have hys_e : ValidEdge src dst g ys := validEdge_max (validEdge_shift hye (3 * t)) hy0_e
      have hys_A : ∀ v, A v (colorAt g ys v) = true := by
        intro v
        by_cases hle : y0 v ≤ y v + 3 * t
        · have hmax : ys v = y v + 3 * t := max_eq_left hle
          have hcol : colorAt g ys v = colorAt g y v := colorAt_eq g _ _ v (by rw [hmax]; omega)
          rw [hcol]; exact hyA v
        · have hmax : ys v = y0 v := max_eq_right (by omega)
          have hcol : colorAt g ys v = colorAt g y0 v := colorAt_eq g _ _ v (by rw [hmax])
          rw [hcol]; exact hy0_A v
      have hys_ge : ∀ v, y0 v ≤ ys v := fun v => le_max_right _ _
      have hys_Q : ∀ i, Q i (colorAt g ys (port i)) = true := by
        intro i
        have hM : M ≤ y (port i) - y0 (port i) := Finset.inf'_le _ (Finset.mem_univ i)
        have hge : y0 (port i) ≤ y (port i) + 3 * t := by dsimp only [t]; omega
        have hmax : ys (port i) = y (port i) + 3 * t := max_eq_left hge
        have hcol : colorAt g ys (port i) = colorAt g y (port i) := colorAt_eq g _ _ (port i) (by rw [hmax]; omega)
        rw [hcol]; exact hyQ i
      let P : ℕ → Prop := fun s =>
        ∃ z : Fin (n + 1) → ℤ, ValidEdge src dst g z ∧
          (∀ v, A v (colorAt g z v) = true) ∧
          (∀ v, y0 v ≤ z v) ∧
          (∀ i, Q i (colorAt g z (port i)) = true) ∧
          (∑ i : Fin k, (z (port i) - y0 (port i)).toNat) = s
      have hP_ex : ∃ s, P s := ⟨_, ys, hys_e, hys_A, hys_ge, hys_Q, rfl⟩
      classical
      let sMin := Nat.find hP_ex
      obtain ⟨z, hze, hzA, hz_ge, hzQ, hz_sum⟩ := Nat.find_spec hP_ex
      have hz_le : ∀ i : Fin k, z (port i) - y0 (port i) ≤ 3 * (k : ℤ) := by
        intro i0
        by_contra hgt
        have hbig : 3 * (k : ℤ) + 1 ≤ z (port i0) - y0 (port i0) := by omega
        let badBlocks : Finset (Fin k) :=
          (Finset.univ.erase i0).biUnion (fun i =>
            Finset.univ.filter (fun b : Fin k =>
              z (port i) - y0 (port i) = 3 * (b.val : ℤ) + 1 ∨
              z (port i) - y0 (port i) = 3 * (b.val : ℤ) + 2))
        have hcard_each : ∀ i : Fin k,
            (Finset.univ.filter (fun b : Fin k =>
              z (port i) - y0 (port i) = 3 * (b.val : ℤ) + 1 ∨
              z (port i) - y0 (port i) = 3 * (b.val : ℤ) + 2)).card ≤ 1 := by
          intro i
          rw [Finset.card_le_one]
          intro b1 hb1 b2 hb2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
          apply Fin.ext; omega
        have hbad_lt : badBlocks.card < (Finset.univ : Finset (Fin k)).card := by
          have h1 : badBlocks.card ≤ ∑ i ∈ Finset.univ.erase i0,
              (Finset.univ.filter (fun b : Fin k =>
                z (port i) - y0 (port i) = 3 * (b.val : ℤ) + 1 ∨
                z (port i) - y0 (port i) = 3 * (b.val : ℤ) + 2)).card := Finset.card_biUnion_le
          have h2 : (∑ i ∈ Finset.univ.erase i0,
              (Finset.univ.filter (fun b : Fin k =>
                z (port i) - y0 (port i) = 3 * (b.val : ℤ) + 1 ∨
                z (port i) - y0 (port i) = 3 * (b.val : ℤ) + 2)).card) ≤
              ∑ _i ∈ Finset.univ.erase i0, 1 := Finset.sum_le_sum (fun i _ => hcard_each i)
          have h3 : (Finset.univ.erase i0).card = k - 1 := by simp
          simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h2 ⊢
          omega
        have hne_sdiff : (Finset.univ \ badBlocks).Nonempty := by
          rw [← Finset.card_pos]
          have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ badBlocks)
          omega
        obtain ⟨b, hb_mem⟩ := hne_sdiff
        have hb_not : b ∉ badBlocks := (Finset.mem_sdiff.mp hb_mem).2
        have hb_free : ∀ i : Fin k,
            z (port i) - y0 (port i) ≠ 3 * (b.val : ℤ) + 1 ∧
            z (port i) - y0 (port i) ≠ 3 * (b.val : ℤ) + 2 := by
          intro i
          by_cases hi0 : i = i0
          · subst hi0; have hb_lt := b.isLt; omega
          · constructor <;> intro heq <;> apply hb_not <;>
              simp only [badBlocks, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ,
                and_true, Finset.mem_filter, true_and]
            · exact ⟨i, hi0, Or.inl heq⟩
            · exact ⟨i, hi0, Or.inr heq⟩
        let z2 : Fin (n + 1) → ℤ := fun v => min (z v) (max (y0 v + 3 * (b.val : ℤ)) (z v - 3))
        have hz2_e : ValidEdge src dst g z2 :=
          validEdge_min hze (validEdge_max (validEdge_shift hy0_e (3 * (b.val : ℤ))) (validEdge_shift hze (-3)))
        have hz2_A : ∀ v, A v (colorAt g z2 v) = true := by
          intro v
          have hcase : z2 v = z v ∨ z2 v = y0 v + 3 * (b.val : ℤ) ∨ z2 v = z v - 3 := by
            dsimp only [z2]; omega
          rcases hcase with hc | hc | hc
          · have hcol : colorAt g z2 v = colorAt g z v := colorAt_eq g _ _ v (by rw [hc])
            rw [hcol]; exact hzA v
          · have hcol : colorAt g z2 v = colorAt g y0 v := colorAt_eq g _ _ v (by rw [hc]; omega)
            rw [hcol]; exact hy0_A v
          · have hcol : colorAt g z2 v = colorAt g z v := colorAt_eq g _ _ v (by rw [hc]; omega)
            rw [hcol]; exact hzA v
        have hz2_ge : ∀ v, y0 v ≤ z2 v := by
          intro v; have := hz_ge v; dsimp only [z2]; omega
        have hz2_Q : ∀ i, Q i (colorAt g z2 (port i)) = true := by
          intro i
          have hfr := hb_free i
          have hge := hz_ge (port i)
          have hcase : z2 (port i) = z (port i) ∨ z2 (port i) = z (port i) - 3 := by
            dsimp only [z2]; omega
          rcases hcase with hc | hc
          · have hcol : colorAt g z2 (port i) = colorAt g z (port i) := colorAt_eq g _ _ (port i) (by rw [hc])
            rw [hcol]; exact hzQ i
          · have hcol : colorAt g z2 (port i) = colorAt g z (port i) := colorAt_eq g _ _ (port i) (by rw [hc]; omega)
            rw [hcol]; exact hzQ i
        have hz2_sum_lt : (∑ i : Fin k, (z2 (port i) - y0 (port i)).toNat) < sMin := by
          dsimp only [sMin]
          rw [← hz_sum]
          apply Finset.sum_lt_sum
          · intro i _; have := hz_ge (port i); dsimp only [z2]; omega
          · refine ⟨i0, Finset.mem_univ i0, ?_⟩
            have hb_lt := b.isLt; have := hz_ge (port i0); dsimp only [z2]; omega
        exact Nat.find_min hP_ex hz2_sum_lt ⟨z2, hz2_e, hz2_A, hz2_ge, hz2_Q, rfl⟩
      let zf : Fin (n + 1) → ℤ := fun v => min (z v) (y0 v + 3 * (k : ℤ))
      let r : Fin (n + 1) → ℕ := fun v => (zf v - y0 v).toNat
      have hzf_eq : ∀ v, y0 v + (r v : ℤ) = zf v := by
        intro v; have := hz_ge v; dsimp only [r, zf]; omega
      have hr_le : ∀ v, r v ≤ 3 * k := by
        intro v; have := hz_ge v; dsimp only [r, zf]; omega
      have hzf_e : ValidEdge src dst g zf := validEdge_min hze (validEdge_shift hy0_e (3 * (k : ℤ)))
      have hr_e : ValidEdge src dst g (fun v => y0 v + (r v : ℤ)) := by
        have : (fun v => y0 v + (r v : ℤ)) = zf := funext hzf_eq
        rw [this]; exact hzf_e
      have hr_A : ∀ v, A v (colorAt g (fun u => y0 u + (r u : ℤ)) v) = true := by
        intro v
        have hcol_eq : colorAt g (fun u => y0 u + (r u : ℤ)) v = colorAt g zf v :=
          colorAt_eq g _ _ v (by rw [hzf_eq v])
        rw [hcol_eq]
        by_cases hle : z v ≤ y0 v + 3 * (k : ℤ)
        · have hm : zf v = z v := min_eq_left hle
          have hcol : colorAt g zf v = colorAt g z v := colorAt_eq g _ _ v (by rw [hm])
          rw [hcol]; exact hzA v
        · have hm : zf v = y0 v + 3 * (k : ℤ) := min_eq_right (by omega)
          have hcol : colorAt g zf v = colorAt g y0 v := colorAt_eq g _ _ v (by rw [hm]; omega)
          rw [hcol]; exact hy0_A v
      refine ⟨r, ⟨hr_le, hr_e, hr_A⟩, fun i => ?_⟩
      have hle := hz_le i
      have hm : zf (port i) = z (port i) := min_eq_left (by omega)
      have hcol : colorAt g (fun u => y0 u + (r u : ℤ)) (port i) = colorAt g z (port i) :=
        colorAt_eq g _ _ (port i) (by rw [hzf_eq (port i), hm])
      rw [hcol]; exact hzQ i
  · rintro ⟨r, hr, hrQ⟩
    exact ⟨fun v => y0 v + (r v : ℤ), hr.2.1, hr.2.2, hrQ⟩

private lemma L_lib_1808_core (n m k : ℕ) (src dst : Fin m → Fin (n + 1))
    (port : Fin k → Fin (n + 1))
    (hconn : ∀ v : Fin (n + 1),
      Relation.ReflTransGen (fun a b => ∃ e, (src e = a ∧ dst e = b) ∨ (src e = b ∧ dst e = a)) 0 v)
    (g : Fin (n + 1) → Fin 3) (hg : ∀ e, g (src e) ≠ g (dst e))
    (A : Fin (n + 1) → Fin 3 → Bool) :
    let inputs := 3 * k + 2
    ∃ C : Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
      C.size ≤ 20 * (k + 1) ^ 5 ∧ C.output < inputs + C.size ∧
      ∀ Q : Fin k → Fin 3 → Bool,
        let ws := C.wires (((List.finRange k).flatMap (fun i => List.ofFn (Q i))) ++ [false, true])
        ws.getD C.output false = true ↔
          ∃ f : Fin (n + 1) → Fin 3, (∀ e, f (src e) ≠ f (dst e)) ∧ (∀ v, A v (f v) = true) ∧
            (∀ d : Fin m → ℤ,
              (∀ v : Fin (n + 1), (∑ e : Fin m, if src e = v then d e else 0) =
                ∑ e : Fin m, if dst e = v then d e else 0) →
              (∑ e : Fin m, d e * step3 (f (src e)) (f (dst e))) =
                ∑ e : Fin m, d e * step3 (g (src e)) (g (dst e))) ∧
            ∀ i, Q i (f (port i)) = true := by
  classical
  let inputs := 3 * k + 2
  let wireF := 3 * k
  let wireT := 3 * k + 1
  have hraw_props : ∀ Q : Fin k → Fin 3 → Bool,
      let raw := ((List.finRange k).flatMap (fun i => List.ofFn (Q i))) ++ [false, true]
      raw.length = inputs ∧
      raw.getD wireF false = false ∧
      raw.getD wireT false = true ∧
      ∀ (i : Fin k) (c : Fin 3), raw.getD (i.val * 3 + c.val) false = Q i c := by
    intro Q
    let pref := (List.finRange k).flatMap (fun i => List.ofFn (Q i))
    have hpref_len : pref.length = 3 * k := by
      dsimp only [pref]
      rw [flatMap_const_len 3 _ (fun _ => by simp)]
      simp; ring
    refine ⟨by change (pref ++ [false, true]).length = inputs; rw [List.length_append, hpref_len]; rfl, ?_, ?_, ?_⟩
    · rw [getD_append_right pref [false, true] wireF false (by omega)]
      simp [wireF, hpref_len]
    · rw [getD_append_right pref [false, true] wireT false (by omega)]
      have hsub : wireT - pref.length = 1 := by dsimp only [wireT]; omega
      rw [hsub]; rfl
    · intro i c
      have hi := i.isLt; have hc := c.isLt
      rw [getD_append_left pref [false, true] (i.val * 3 + c.val) false (by omega)]
      dsimp only [pref]
      rw [getD_flatMap_const 3 false (fun i => List.ofFn (Q i)) (fun _ => by simp)
        (List.finRange k) i.val (by simp) c.val hc]
      simp only [List.getElem_finRange, Fin.eta]
      exact getD_ofFn (Q i) c.val false hc
  have hequiv_y : ∀ Q : Fin k → Fin 3 → Bool,
      (∃ f : Fin (n + 1) → Fin 3, (∀ e, f (src e) ≠ f (dst e)) ∧ (∀ v, A v (f v) = true) ∧
        (∀ d : Fin m → ℤ,
          (∀ v : Fin (n + 1), (∑ e : Fin m, if src e = v then d e else 0) =
            ∑ e : Fin m, if dst e = v then d e else 0) →
          (∑ e : Fin m, d e * step3 (f (src e)) (f (dst e))) =
            ∑ e : Fin m, d e * step3 (g (src e)) (g (dst e))) ∧
        ∀ i, Q i (f (port i)) = true) ↔
      (∃ y : Fin (n + 1) → ℤ, ValidEdge src dst g y ∧
        (∀ v, A v (colorAt g y v) = true) ∧ ∀ i, Q i (colorAt g y (port i)) = true) := by
    intro Q
    constructor
    · rintro ⟨f, hf, hfA, hsame, hfQ⟩
      obtain ⟨y, hye, hycol⟩ := coloring_to_validEdge src dst hconn g f hg hf hsame
      exact ⟨y, hye, fun v => by rw [hycol v]; exact hfA v, fun i => by rw [hycol (port i)]; exact hfQ i⟩
    · rintro ⟨y, hye, hyA, hyQ⟩
      obtain ⟨hf, hsame⟩ := validEdge_to_coloring src dst g hg y hye
      exact ⟨colorAt g y, hf, hyA, hsame, hyQ⟩
  by_cases hAnchor : ∃ y0 : Fin (n + 1) → ℤ, ValidEdge src dst g y0 ∧ ∀ v, A v (colorAt g y0 v) = true
  · obtain ⟨y0, hy0_e, hy0_A⟩ := hAnchor
    by_cases hk : k = 0
    · refine ⟨⟨[], wireT⟩, monotone2_of_mgoodGates (mgoodGates_nil inputs),
        readsBack_of_mgoodGates (mgoodGates_nil inputs), by simp [Circuit.size],
        by simp [Circuit.size, wireT, inputs], ?_⟩
      intro Q
      have hrp := hraw_props Q
      rw [hequiv_y Q]
      change (wiresFrom [] _).getD wireT false = true ↔ _
      simp only [wiresFrom, List.foldl_nil, hrp.2.2.1, true_iff]
      exact ⟨y0, hy0_e, hy0_A, fun i => absurd i.isLt (by omega)⟩
    · have hkpos : 0 < k := by omega
      let colAt : Fin k → ℕ → Fin 3 := fun i t =>
        colorAt g (fun u => y0 u + (t : ℤ)) (port i)
      let Sset (i : Fin k) (t : ℕ) : Finset (Fin (n + 1) → Fin (3 * k + 1)) :=
        Finset.univ.filter (fun r =>
          ValidLift src dst g A y0 k (fun v => (r v).val) ∧ t ≤ (r (port i)).val)
      let minLift (i : Fin k) (t : ℕ) (hne : (Sset i t).Nonempty) : Fin (n + 1) → ℕ :=
        fun v => (Sset i t).inf' hne (fun r => (r v).val)
      have hmin_valid : ∀ i t hne, ValidLift src dst g A y0 k (minLift i t hne) := by
        intro i t hne
        exact validLift_finset_inf (Sset i t) hne (fun r v => (r v).val)
          (fun r hr => (Finset.mem_filter.mp hr).2.1)
      have hmin_ge : ∀ i t hne, t ≤ minLift i t hne (port i) := by
        intro i t hne
        exact Finset.le_inf' hne _ (fun r hr => (Finset.mem_filter.mp hr).2.2)
      have hmin_le : ∀ i t hne (r : Fin (n + 1) → ℕ),
          ValidLift src dst g A y0 k r → t ≤ r (port i) →
          ∀ v, minLift i t hne v ≤ r v := by
        intro i t hne r hr htr v
        let rf : Fin (n + 1) → Fin (3 * k + 1) := fun u => ⟨r u, Nat.lt_succ_of_le (hr.1 u)⟩
        have hmem : rf ∈ Sset i t := by
          simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hr, htr⟩
        exact Finset.inf'_le (fun f => (f v).val) hmem
      let imp : Fin k → ℕ → Option (Fin k → Fin (3 * k + 1)) := fun i t =>
        if hne : (Sset i t).Nonempty then
          some (fun j => ⟨minLift i t hne (port j), Nat.lt_succ_of_le ((hmin_valid i t hne).1 (port j))⟩)
        else none
      have hS_zero : ∀ i : Fin k, (Sset i 0).Nonempty := by
        intro i
        refine ⟨fun _ => ⟨0, Nat.succ_pos _⟩, ?_⟩
        simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨fun _ => Nat.zero_le _, ?_, ?_⟩, Nat.zero_le _⟩
        · simpa using hy0_e
        · simpa using hy0_A
      let R := k * (3 * k + 1)
      let res := buildOkRounds wireF wireT k colAt imp R inputs
      let C : Circuit := ⟨res.1, res.2.getD 0 wireF⟩
      have hres := buildOkRounds_props wireF wireT k hkpos colAt imp R inputs (le_refl _) (by omega) (by omega)
      have hSize : C.size ≤ 20 * (k + 1) ^ 5 := by
        have h1 : res.1.length ≤ R * (R * (k + 1)) := hres.1
        have hR_le : R ≤ 3 * (k + 1) ^ 2 := by
          dsimp only [R]; nlinarith
        have hR2 : R * R ≤ 9 * (k + 1) ^ 4 := by nlinarith
        have h3 : R * (R * (k + 1)) ≤ 9 * (k + 1) ^ 5 := by
          have hpow : (k + 1) ^ 5 = (k + 1) ^ 4 * (k + 1) := by ring
          rw [hpow]; nlinarith
        change res.1.length ≤ _
        omega
      have hOut : C.output < inputs + C.size := by
        have hRpos : 0 < k * (3 * k + 1) := Nat.mul_pos hkpos (Nat.succ_pos _)
        exact hres.2.2.2.1 0 hRpos
      refine ⟨C, monotone2_of_mgoodGates hres.2.2.1, readsBack_of_mgoodGates hres.2.2.1,
        hSize, hOut, ?_⟩
      intro Q
      have hrp := hraw_props Q
      rw [hequiv_y Q, fold_to_bounded src dst port g A y0 hy0_e hy0_A Q]
      have hidx0 : pIdx k (⟨0, hkpos⟩, ⟨0, Nat.succ_pos _⟩) = 0 := by simp [pIdx]
      have heval : (C.wires (((List.finRange k).flatMap (fun i => List.ofFn (Q i))) ++ [false, true])).getD C.output false =
          okRec k colAt imp Q R ⟨0, hkpos⟩ ⟨0, Nat.succ_pos _⟩ := by
        change (wiresFrom res.1 _).getD (res.2.getD 0 wireF) false = _
        have hget0 : res.2.getD 0 wireF = res.2.getD (pIdx k (⟨0, hkpos⟩, ⟨0, Nat.succ_pos _⟩)) wireF := by
          rw [hidx0]
        rw [hget0]
        exact hres.2.2.2.2 _ Q hrp.1 hrp.2.1 hrp.2.2.1 hrp.2.2.2 ⟨0, hkpos⟩ ⟨0, Nat.succ_pos _⟩
      dsimp only
      rw [heval]
      constructor
      · intro hok0
        have hstab : ∀ i t, okRec k colAt imp Q (R + 1) i t = okRec k colAt imp Q R i t :=
          okRec_stable k colAt imp Q
        have hall0 : ∀ j : Fin k, okRec k colAt imp Q R j ⟨0, Nat.succ_pos _⟩ = true := by
          intro j
          have hstep := hstab ⟨0, hkpos⟩ ⟨0, Nat.succ_pos _⟩
          rw [hok0, okRec_succ] at hstep
          have hne0 := hS_zero ⟨0, hkpos⟩
          have himp0 : imp ⟨0, hkpos⟩ 0 =
              some (fun j0 => ⟨minLift ⟨0, hkpos⟩ 0 hne0 (port j0),
                Nat.lt_succ_of_le ((hmin_valid ⟨0, hkpos⟩ 0 hne0).1 (port j0))⟩) := dif_pos hne0
          rw [himp0] at hstep
          simp only [Bool.and_eq_true, List.all_eq_true] at hstep
          have hmin0 : minLift ⟨0, hkpos⟩ 0 hne0 (port j) = 0 := by
            have hle := hmin_le ⟨0, hkpos⟩ 0 hne0 (fun _ => 0)
              ⟨fun _ => Nat.zero_le _, by simpa using hy0_e, by simpa using hy0_A⟩
              (Nat.zero_le _) (port j)
            omega
          have hjok := hstep.1 j (List.mem_finRange j)
          have hfin : (⟨minLift ⟨0, hkpos⟩ 0 hne0 (port j),
              Nat.lt_succ_of_le ((hmin_valid ⟨0, hkpos⟩ 0 hne0).1 (port j))⟩ : Fin (3 * k + 1)) =
              ⟨0, Nat.succ_pos _⟩ := Fin.ext (by dsimp only; exact hmin0)
          rwa [hfin] at hjok
        let okSet (j : Fin k) : Finset (Fin (3 * k + 1)) :=
          Finset.univ.filter (fun t => okRec k colAt imp Q R j t = true)
        have hokSet_ne : ∀ j : Fin k, (okSet j).Nonempty := by
          intro j
          exact ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall0 j⟩⟩
        let tau : Fin k → Fin (3 * k + 1) := fun j => (okSet j).max' (hokSet_ne j)
        have htau_ok : ∀ j, okRec k colAt imp Q R j (tau j) = true := fun j =>
          (Finset.mem_filter.mp (Finset.max'_mem (okSet j) (hokSet_ne j))).2
        have htau_max : ∀ j (t : Fin (3 * k + 1)), okRec k colAt imp Q R j t = true → t.val ≤ (tau j).val := by
          intro j t ht
          exact Finset.le_max' (okSet j) t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)
        have htau_ne : ∀ i : Fin k, (Sset i (tau i).val).Nonempty := by
          intro i
          have hstep := hstab i (tau i)
          rw [htau_ok i, okRec_succ] at hstep
          by_contra hnone
          have himp_n : imp i (tau i).val = none := dif_neg hnone
          rw [himp_n] at hstep; simp at hstep
        have htau_imp : ∀ i j : Fin k, minLift i (tau i).val (htau_ne i) (port j) ≤ (tau j).val := by
          intro i j
          have hstep := hstab i (tau i)
          rw [htau_ok i, okRec_succ] at hstep
          have himp_s : imp i (tau i).val =
              some (fun j0 => ⟨minLift i (tau i).val (htau_ne i) (port j0),
                Nat.lt_succ_of_le ((hmin_valid i (tau i).val (htau_ne i)).1 (port j0))⟩) := dif_pos (htau_ne i)
          rw [himp_s] at hstep
          simp only [Bool.and_eq_true, List.all_eq_true] at hstep
          have hjok := hstep.1 j (List.mem_finRange j)
          exact htau_max j _ hjok
        have htau_Q : ∀ j : Fin k, Q j (colAt j (tau j).val) = true := by
          intro j
          have hstep := hstab j (tau j)
          rw [htau_ok j, okRec_succ] at hstep
          have himp_s : imp j (tau j).val =
              some (fun j0 => ⟨minLift j (tau j).val (htau_ne j) (port j0),
                Nat.lt_succ_of_le ((hmin_valid j (tau j).val (htau_ne j)).1 (port j0))⟩) := dif_pos (htau_ne j)
          rw [himp_s] at hstep
          simp only [Bool.and_eq_true] at hstep
          have h2 := hstep.2
          split_ifs at h2 with ht
          · simp only [Bool.or_eq_true] at h2
            rcases h2 with hq | ho
            · exact hq
            · exfalso
              have hle := htau_max j ⟨(tau j).val + 1, ht⟩ ho
              dsimp only at hle; omega
          · exact h2
        have hne_k : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hkpos⟩, Finset.mem_univ _⟩
        let rStar : Fin (n + 1) → ℕ := fun v =>
          Finset.univ.sup' hne_k (fun i => minLift i (tau i).val (htau_ne i) v)
        have hrStar_valid : ValidLift src dst g A y0 k rStar :=
          validLift_finset_sup Finset.univ hne_k (fun i => minLift i (tau i).val (htau_ne i))
            (fun i _ => hmin_valid i (tau i).val (htau_ne i))
        have hrStar_port : ∀ j : Fin k, rStar (port j) = (tau j).val := by
          intro j
          apply le_antisymm
          · exact Finset.sup'_le hne_k _ (fun i _ => htau_imp i j)
          · exact le_trans (hmin_ge j (tau j).val (htau_ne j))
              (Finset.le_sup' (fun i => minLift i (tau i).val (htau_ne i) (port j)) (Finset.mem_univ j))
        refine ⟨rStar, hrStar_valid, fun j => ?_⟩
        have hcol : colorAt g (fun u => y0 u + (rStar u : ℤ)) (port j) = colAt j (tau j).val :=
          colorAt_eq g _ _ (port j) (by rw [hrStar_port j])
        rw [hcol]; exact htau_Q j
      · rintro ⟨r, hr_valid, hrQ⟩
        have hok_all : ∀ s (i : Fin k) (t : Fin (3 * k + 1)),
            t.val ≤ r (port i) → okRec k colAt imp Q s i t = true := by
          intro s
          induction s with
          | zero =>
            intro i t htr
            simp only [okRec]
            have hne : (Sset i t.val).Nonempty := by
              refine ⟨fun u => ⟨r u, Nat.lt_succ_of_le (hr_valid.1 u)⟩, ?_⟩
              simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hr_valid, htr⟩
            have himp_s : imp i t.val =
                some (fun j0 => ⟨minLift i t.val hne (port j0),
                  Nat.lt_succ_of_le ((hmin_valid i t.val hne).1 (port j0))⟩) := dif_pos hne
            rw [himp_s]; rfl
          | succ s' ih =>
            intro i t htr
            rw [okRec_succ]
            have hne : (Sset i t.val).Nonempty := by
              refine ⟨fun u => ⟨r u, Nat.lt_succ_of_le (hr_valid.1 u)⟩, ?_⟩
              simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hr_valid, htr⟩
            have himp_s : imp i t.val =
                some (fun j0 => ⟨minLift i t.val hne (port j0),
                  Nat.lt_succ_of_le ((hmin_valid i t.val hne).1 (port j0))⟩) := dif_pos hne
            rw [himp_s]
            simp only [Bool.and_eq_true, List.all_eq_true]
            refine ⟨fun j _ => ih j _ (hmin_le i t.val hne r hr_valid htr (port j)), ?_⟩
            split_ifs with ht
            · simp only [Bool.or_eq_true]
              by_cases heq : t.val = r (port i)
              · left
                have hcol : colAt i t.val = colorAt g (fun u => y0 u + (r u : ℤ)) (port i) :=
                  colorAt_eq g _ _ (port i) (by rw [heq])
                rw [hcol]; exact hrQ i
              · right
                exact ih i ⟨t.val + 1, ht⟩ (by dsimp only; omega)
            · have hrle := hr_valid.1 (port i)
              have heq : t.val = r (port i) := by omega
              have hcol : colAt i t.val = colorAt g (fun u => y0 u + (r u : ℤ)) (port i) :=
                colorAt_eq g _ _ (port i) (by rw [heq])
              rw [hcol]; exact hrQ i
        exact hok_all R ⟨0, hkpos⟩ ⟨0, Nat.succ_pos _⟩ (Nat.zero_le _)
  · refine ⟨⟨[], wireF⟩, monotone2_of_mgoodGates (mgoodGates_nil inputs),
      readsBack_of_mgoodGates (mgoodGates_nil inputs), by simp [Circuit.size],
      by simp [Circuit.size, wireF, inputs], ?_⟩
    intro Q
    have hrp := hraw_props Q
    rw [hequiv_y Q]
    change (wiresFrom [] _).getD wireF false = true ↔ _
    simp only [wiresFrom, List.foldl_nil, hrp.2.1, Bool.false_eq_true, false_iff]
    rintro ⟨y, hye, hyA, _⟩
    exact hAnchor ⟨y, hye, hyA⟩

end PEqualNP.Outside.L_lib_1808_aux

open PEqualNP.Outside.L_lib_1808_aux in
theorem PEqualNP.Outside.L_lib_1808 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n m k : Nat) (src dst : Fin m → Fin (n+1)) (port : Fin k → Fin (n+1)),
  let V := Fin (n+1)
  let adj := fun u v : V => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)
  let circ := fun (d : Fin m → Int) => ∀ v : V,
    (∑ e : Fin m, if src e = v then d e else 0) =
    (∑ e : Fin m, if dst e = v then d e else 0)
  let step := fun (f : V → Fin 3) (e : Fin m) =>
    if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1
  let proper := fun (f : V → Fin 3) => ∀ e, f (src e) ≠ f (dst e)
  (∀ v : V, Relation.ReflTransGen adj 0 v) →
  ∀ (g : V → Fin 3), proper g → ∀ (A : V → Fin 3 → Bool),
  let inputs := 3*k+2
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
    C.size ≤ 20*(k+1)^5 ∧ C.output < inputs+C.size ∧
    ∀ Q : Fin k → Fin 3 → Bool,
      let ws := C.wires (((List.finRange k).flatMap (fun i => List.ofFn (Q i))) ++ [false,true])
      ws.getD C.output false = true ↔
        ∃ f : V → Fin 3, proper f ∧ (∀ v, A v (f v) = true) ∧
          (∀ d, circ d → (∑ e : Fin m, d e * step f e) = ∑ e : Fin m, d e * step g e) ∧
          ∀ i, Q i (f (port i)) = true := by
  intro n m k src dst port
  dsimp only
  intro hconn g hg A
  obtain ⟨C, hM, hR, hS, hO, hEval⟩ := L_lib_1808_core n m k src dst port hconn g hg A
  refine ⟨C, hM, hR, hS, hO, fun Q => ?_⟩
  have hEv := hEval Q
  dsimp only at hEv ⊢
  rw [hEv]
  have hstep_eq : ∀ (f : Fin (n + 1) → Fin 3) (e : Fin m),
      (@ite Int (((f (src e)).val + 1) % 3 = (f (dst e)).val) (Classical.propDecidable _) 1 (-1)) =
        step3 (f (src e)) (f (dst e)) := by
    intro f e
    unfold step3
    by_cases h : ((f (src e)).val + 1) % 3 = (f (dst e)).val
    · simp [h]
    · simp [h]
  have hcirc_iff : ∀ (d : Fin m → Int),
      (∀ v : Fin (n + 1),
        (∑ e : Fin m, @ite Int (src e = v) (Classical.propDecidable _) (d e) 0) =
        (∑ e : Fin m, @ite Int (dst e = v) (Classical.propDecidable _) (d e) 0)) ↔
      (∀ v : Fin (n + 1),
        (∑ e : Fin m, if src e = v then d e else 0) =
        (∑ e : Fin m, if dst e = v then d e else 0)) := by
    intro d
    refine forall_congr' fun v => ?_
    have h1 : (∑ e : Fin m, @ite Int (src e = v) (Classical.propDecidable _) (d e) 0) =
        ∑ e : Fin m, if src e = v then d e else 0 :=
      Finset.sum_congr rfl fun e _ => by by_cases h : src e = v <;> simp [h]
    have h2 : (∑ e : Fin m, @ite Int (dst e = v) (Classical.propDecidable _) (d e) 0) =
        ∑ e : Fin m, if dst e = v then d e else 0 :=
      Finset.sum_congr rfl fun e _ => by by_cases h : dst e = v <;> simp [h]
    rw [h1, h2]
  constructor
  · rintro ⟨f, hf, hfA, hsame, hfQ⟩
    refine ⟨f, hf, hfA, fun d hd => ?_, hfQ⟩
    have hd' := (hcirc_iff d).mp hd
    have hs := hsame d hd'
    have hs1 : (∑ e : Fin m, d e * @ite Int (((f (src e)).val + 1) % 3 = (f (dst e)).val) (Classical.propDecidable _) 1 (-1)) =
        ∑ e : Fin m, d e * step3 (f (src e)) (f (dst e)) :=
      Finset.sum_congr rfl fun e _ => by rw [hstep_eq f e]
    have hs2 : (∑ e : Fin m, d e * @ite Int (((g (src e)).val + 1) % 3 = (g (dst e)).val) (Classical.propDecidable _) 1 (-1)) =
        ∑ e : Fin m, d e * step3 (g (src e)) (g (dst e)) :=
      Finset.sum_congr rfl fun e _ => by rw [hstep_eq g e]
    rw [hs1, hs2]; exact hs
  · rintro ⟨f, hf, hfA, hsame, hfQ⟩
    refine ⟨f, hf, hfA, fun d hd => ?_, hfQ⟩
    have hd' := (hcirc_iff d).mpr hd
    have hs := hsame d hd'
    have hs1 : (∑ e : Fin m, d e * @ite Int (((f (src e)).val + 1) % 3 = (f (dst e)).val) (Classical.propDecidable _) 1 (-1)) =
        ∑ e : Fin m, d e * step3 (f (src e)) (f (dst e)) :=
      Finset.sum_congr rfl fun e _ => by rw [hstep_eq f e]
    have hs2 : (∑ e : Fin m, d e * @ite Int (((g (src e)).val + 1) % 3 = (g (dst e)).val) (Classical.propDecidable _) 1 (-1)) =
        ∑ e : Fin m, d e * step3 (g (src e)) (g (dst e)) :=
      Finset.sum_congr rfl fun e _ => by rw [hstep_eq g e]
    rw [← hs1, ← hs2]; exact hs
