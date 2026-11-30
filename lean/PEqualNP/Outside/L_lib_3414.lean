import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3414

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def run (gs : List Gate) (w : List Bool) : List Bool := gs.foldl stepW w

lemma wires_eq (C : Circuit) (x : List Bool) : C.wires x = run C.gates x := rfl

lemma run_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    run (g :: gs) w = run gs (stepW w g) := rfl

lemma run_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    run (gs ++ [g]) w =
      run gs w ++ [g.op.eval (g.inputs.map fun i => (run gs w).getD i false)] := by
  unfold run
  rw [List.foldl_append]
  rfl

lemma run_length (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    rw [run_cons, ih]
    simp [stepW]
    omega

lemma getD_ge (w : List Bool) (i : ℕ) (hi : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

lemma run_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton hs g ih =>
    rw [run_snoc, List.getD_append _ _ _ _ (by rw [run_length]; omega), ih]

lemma run_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (run gs w).getD (w.length + j) false =
      (gs.get ⟨j, hj⟩).op.eval ((gs.get ⟨j, hj⟩).inputs.map fun i =>
        if i < w.length + j then (run gs w).getD i false else false) := by
  induction gs using List.reverseRecOn generalizing j with
  | nil => simp at hj
  | append_singleton hs g ih =>
    have hlen : (run hs w).length = w.length + hs.length := run_length hs w
    rw [run_snoc]
    by_cases hlt : j < hs.length
    · have h1 : w.length + j < (run hs w).length := by omega
      rw [List.getD_append _ _ _ _ h1, ih j hlt]
      have hget : (hs ++ [g]).get ⟨j, hj⟩ = hs.get ⟨j, hlt⟩ := by
        simp [List.getElem_append_left hlt]
      rw [hget]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length + j
      · simp only [hi, ite_true]
        rw [List.getD_append _ _ _ _ (by omega)]
      · simp only [hi, ite_false]
    · have hjeq : j = hs.length := by
        simp at hj
        omega
      subst hjeq
      have hget : (hs ++ [g]).get ⟨hs.length, hj⟩ = g := by simp
      rw [hget, ← hlen, List.getD_append_right _ _ _ _ (le_refl _)]
      simp only [Nat.sub_self, List.getD_cons_zero]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < (run hs w).length
      · simp only [hi, ite_true]
        rw [List.getD_append _ _ _ _ hi]
      · simp only [hi, ite_false]
        exact getD_ge _ _ (by omega)

abbrev val (n : ℕ) (C : Circuit) (v : Fin n) (b : Bool) (i : ℕ) (x : Fin n → Bool) : Bool :=
  (C.wires (List.ofFn (Function.update x v b))).getD i false

lemma val_input (n : ℕ) (C : Circuit) (v : Fin n) (b : Bool) (i : ℕ) (hi : i < n)
    (x : Fin n → Bool) : val n C v b i x = Function.update x v b ⟨i, hi⟩ := by
  unfold val
  rw [wires_eq, run_getD_lt _ _ _ (by simpa using hi)]
  simp [List.getD_eq_getElem?_getD, hi]

lemma val_gate (n : ℕ) (C : Circuit) (v : Fin n) (b : Bool) (q : Fin C.gates.length)
    (x : Fin n → Bool) :
    val n C v b (n + q.val) x =
      (C.gates.get q).op.eval ((C.gates.get q).inputs.map fun i =>
        if i < n + q.val then val n C v b i x else false) := by
  unfold val
  rw [wires_eq]
  have h := run_getD_gate C.gates (List.ofFn (Function.update x v b)) q.val q.isLt
  simp only [List.length_ofFn] at h
  exact h

lemma val_ge (n : ℕ) (C : Circuit) (v : Fin n) (b : Bool) (i : ℕ)
    (hi : n + C.gates.length ≤ i) (x : Fin n → Bool) : val n C v b i x = false := by
  unfold val
  rw [wires_eq]
  exact getD_ge _ _ (by rw [run_length]; simpa using hi)

def Ok (n : ℕ) (C : Circuit) (v : Fin n) (b : Bool) (ds : List Gate) (r : Bool ⊕ ℕ) (i : ℕ) :
    Prop :=
  match r with
  | Sum.inl c => ∀ x : Fin n → Bool, val n C v b i x = c
  | Sum.inr d => d < n + ds.length ∧
      ∀ x : Fin n → Bool, val n C v b i x = (run ds (List.ofFn x)).getD d false

lemma Ok_mono {n : ℕ} {C : Circuit} {v : Fin n} {b : Bool} {ds : List Gate} {r : Bool ⊕ ℕ}
    {i : ℕ} (g : Gate) (h : Ok n C v b ds r i) : Ok n C v b (ds ++ [g]) r i := by
  cases r with
  | inl c => exact h
  | inr d =>
    obtain ⟨hd, hx⟩ := h
    refine ⟨by simp; omega, fun x => ?_⟩
    rw [hx x, run_snoc, List.getD_append _ _ _ _ (by rw [run_length]; simpa using hd)]

lemma Ok_congr {n : ℕ} {C : Circuit} {v : Fin n} {b : Bool} {ds : List Gate} {r : Bool ⊕ ℕ}
    {i i' : ℕ} (he : ∀ x, val n C v b i x = val n C v b i' x) (h : Ok n C v b ds r i') :
    Ok n C v b ds r i := by
  cases r with
  | inl c => exact fun x => (he x).trans (h x)
  | inr d => exact ⟨h.1, fun x => (he x).trans (h.2 x)⟩

def ev (ρ : ℕ → Bool) (r : Bool ⊕ ℕ) : Bool := Sum.elim id ρ r

def trArgs (l : List (Bool ⊕ ℕ)) : List ℕ :=
  l.filterMap fun r => Sum.elim (fun _ => none) some r

lemma trArgs_length (l : List (Bool ⊕ ℕ)) : (trArgs l).length ≤ l.length :=
  List.length_filterMap_le _ _

def trNot (l : List (Bool ⊕ ℕ)) : Gate :=
  match l with
  | [Sum.inr d] => ⟨GateOp.not, [d]⟩
  | [Sum.inl true] => ⟨GateOp.or, []⟩
  | _ => ⟨GateOp.and, []⟩

lemma trNot_fan (l : List (Bool ⊕ ℕ)) :
    (trNot l).op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      (trNot l).inputs.length ≤ 2 := by
  unfold trNot
  split <;> simp

def tr (op : GateOp) (l : List (Bool ⊕ ℕ)) : Gate :=
  match op with
  | GateOp.and => if Sum.inl false ∈ l then ⟨GateOp.or, []⟩ else ⟨GateOp.and, trArgs l⟩
  | GateOp.or => if Sum.inl true ∈ l then ⟨GateOp.and, []⟩ else ⟨GateOp.or, trArgs l⟩
  | _ => trNot l

lemma tr_and (ρ : ℕ → Bool) (l : List (Bool ⊕ ℕ)) :
    GateOp.and.eval (l.map (ev ρ)) =
      (tr GateOp.and l).op.eval ((tr GateOp.and l).inputs.map ρ) := by
  unfold tr
  by_cases h : Sum.inl false ∈ l
  · simp only [h, ite_true, GateOp.eval, List.map_nil, List.any_nil]
    rw [List.all_eq_false]
    exact ⟨false, List.mem_map.2 ⟨_, h, rfl⟩, by simp⟩
  · simp only [h, ite_false, GateOp.eval]
    induction l with
    | nil => rfl
    | cons r l ih =>
      have hr : Sum.inl false ≠ r := fun e => h (by simp [e])
      have hl : Sum.inl false ∉ l := fun e => h (by simp [e])
      cases r with
      | inl c =>
        cases c with
        | false => exact absurd rfl hr
        | true => simpa [trArgs, ev] using ih hl
      | inr d =>
        have h2 := ih hl
        simp [trArgs, ev] at h2 ⊢
        rw [h2]

lemma tr_or (ρ : ℕ → Bool) (l : List (Bool ⊕ ℕ)) :
    GateOp.or.eval (l.map (ev ρ)) =
      (tr GateOp.or l).op.eval ((tr GateOp.or l).inputs.map ρ) := by
  unfold tr
  by_cases h : Sum.inl true ∈ l
  · simp only [h, ite_true, GateOp.eval, List.map_nil, List.all_nil]
    rw [List.any_eq_true]
    exact ⟨true, List.mem_map.2 ⟨_, h, rfl⟩, rfl⟩
  · simp only [h, ite_false, GateOp.eval]
    induction l with
    | nil => rfl
    | cons r l ih =>
      have hr : Sum.inl true ≠ r := fun e => h (by simp [e])
      have hl : Sum.inl true ∉ l := fun e => h (by simp [e])
      cases r with
      | inl c =>
        cases c with
        | true => exact absurd rfl hr
        | false => simpa [trArgs, ev] using ih hl
      | inr d =>
        have h2 := ih hl
        simp [trArgs, ev] at h2 ⊢
        rw [h2]

lemma tr_not (ρ : ℕ → Bool) (r : Bool ⊕ ℕ) :
    GateOp.not.eval ([r].map (ev ρ)) =
      (tr GateOp.not [r]).op.eval ((tr GateOp.not [r]).inputs.map ρ) := by
  cases r with
  | inl c => cases c <;> simp [tr, trNot, ev, GateOp.eval]
  | inr d => simp [tr, trNot, ev, GateOp.eval]

lemma tr_fan (op : GateOp) (l : List (Bool ⊕ ℕ)) (hl : l.length ≤ 2) :
    (tr op l).op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      (tr op l).inputs.length ≤ 2 := by
  have ht := trArgs_length l
  cases op with
  | and =>
    unfold tr
    by_cases h : Sum.inl false ∈ l
    · simp [h]
    · simp only [h, ite_false]
      exact ⟨by simp, by omega⟩
  | or =>
    unfold tr
    by_cases h : Sum.inl true ∈ l
    · simp [h]
    · simp only [h, ite_false]
      exact ⟨by simp, by omega⟩
  | not => exact trNot_fan l
  | mod m => exact trNot_fan l
  | maj => exact trNot_fan l

lemma and_const (c : Bool) (f : α → Bool) :
    (∃ d, ∀ x, (c && f x) = d) ∨ (∀ x, (c && f x) = f x) := by
  cases c
  · exact Or.inl ⟨false, fun x => rfl⟩
  · exact Or.inr fun x => rfl

lemma or_const (c : Bool) (f : α → Bool) :
    (∃ d, ∀ x, (c || f x) = d) ∨ (∀ x, (c || f x) = f x) := by
  cases c
  · exact Or.inr fun x => rfl
  · exact Or.inl ⟨true, fun x => rfl⟩

lemma eval_and2 (p q : Bool) : GateOp.and.eval [p, q] = (p && q) := by simp [GateOp.eval]

lemma eval_or2 (p q : Bool) : GateOp.or.eval [p, q] = (p || q) := by simp [GateOp.eval]

end PEqualNP.Outside.L_lib_3414

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_lib_3414 in
theorem PEqualNP.Outside.L_lib_3414 : (∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (v : Fin n) (b : Bool) (K P : Finset (Fin C.gates.length)), PEqualNP.MetaComplexity.FanInTwo C → (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not → g.inputs.length = 1) → (∃ y : Fin n → Bool, C.eval (List.ofFn (Function.update y v b)) = false) → Disjoint K P → (∀ j ∈ K, (∃ c : Bool, ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + j.val) false = c) ∨ (∃ w ∈ (C.gates.get j).inputs, ∃ c : Bool, ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD w false = c) ∨ ∃ w ∈ (C.gates.get j).inputs, w < n + j.val ∧ ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + j.val) false = (C.wires (List.ofFn (Function.update x v b))).getD w false) → (∀ p ∈ P, n + p.val ≠ C.output ∧ ∀ k : Fin C.gates.length, n + p.val ∈ (C.gates.get k).inputs → k ∈ P ∨ (k ∈ K ∧ ((∃ c : Bool, ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + k.val) false = c) ∨ ∃ w ∈ (C.gates.get k).inputs, w < n + k.val ∧ w ≠ n + p.val ∧ (w < n ∨ ∀ q ∈ P, w ≠ n + q.val) ∧ ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + k.val) false = (C.wires (List.ofFn (Function.update x v b))).getD w false))) → ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo D ∧ D.size + K.card + P.card ≤ C.size ∧ ∀ x : Fin n → Bool, D.eval (List.ofFn x) = C.eval (List.ofFn (Function.update x v b))) := by
  intro n C v b K P hfan hnot hfalse hdisj hK hP
  have hPread : ∀ q : Fin C.gates.length, q ∈ K → ∀ w ∈ (C.gates.get q).inputs,
      (∃ p ∈ P, w = n + p.val) →
      (∃ c : Bool, ∀ x, val n C v b (n + q.val) x = c) ∨
      (∃ w', w' < n + q.val ∧ (∀ p ∈ P, w' ≠ n + p.val) ∧
        ∀ x, val n C v b (n + q.val) x = val n C v b w' x) := by
    intro q hq w hw hp
    obtain ⟨p, hp, hwp⟩ := hp
    subst hwp
    rcases (hP p hp).2 q hw with hqP | ⟨_, hc | ⟨w', _, hlt, _, hnp, heq⟩⟩
    · exact absurd hqP (Finset.disjoint_left.1 hdisj hq)
    · exact Or.inl hc
    · refine Or.inr ⟨w', hlt, ?_, heq⟩
      intro p' hp' e
      rcases hnp with h | h
      · omega
      · exact h p' hp' e
  have hA : ∀ q : Fin C.gates.length, q ∈ K →
      (∃ c : Bool, ∀ x, val n C v b (n + q.val) x = c) ∨
      (∃ w', w' < n + q.val ∧ (∀ p ∈ P, w' ≠ n + p.val) ∧
        ∀ x, val n C v b (n + q.val) x = val n C v b w' x) := by
    intro q hq
    have fin : ∀ i ∈ (C.gates.get q).inputs,
        (∀ x, val n C v b (n + q.val) x = if i < n + q.val then val n C v b i x else false) →
        (∃ c : Bool, ∀ x, val n C v b (n + q.val) x = c) ∨
        (∃ w', w' < n + q.val ∧ (∀ p ∈ P, w' ≠ n + p.val) ∧
          ∀ x, val n C v b (n + q.val) x = val n C v b w' x) := by
      intro i hi h
      by_cases hlt : i < n + q.val
      · by_cases hp : ∃ p ∈ P, i = n + p.val
        · exact hPread q hq i hi hp
        · refine Or.inr ⟨i, hlt, fun p hp' e => hp ⟨p, hp', e⟩, fun x => ?_⟩
          rw [h x, ite_eq_left hlt]
      · exact Or.inl ⟨false, fun x => by rw [h x, ite_eq_right hlt]⟩
    rcases hK q hq with hc | ⟨w, hw, c, hc⟩ | ⟨w, hw, hlt, heq⟩
    · exact Or.inl hc
    · have hmem : C.gates.get q ∈ C.gates := List.get_mem _ _
      obtain ⟨hop, hlen⟩ := hfan (C.gates.get q) hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
      have hn1 := hnot (C.gates.get q) hmem
      have hval := val_gate n C v b q
      have hcw : ∀ x, (if w < n + q.val then val n C v b w x else false) =
          (if w < n + q.val then c else false) := by
        intro x
        by_cases h : w < n + q.val
        · simp only [h, ite_true]
          exact hc x
        · simp only [h, ite_false]
      rcases hins : (C.gates.get q).inputs with _ | ⟨a, _ | ⟨a', _ | ⟨a'', rest⟩⟩⟩
      · rw [hins] at hw
        simp at hw
      · rw [hins] at hw
        have hwa : w = a := by simpa using hw
        subst hwa
        refine Or.inl ⟨(C.gates.get q).op.eval [if w < n + q.val then c else false], fun x => ?_⟩
        rw [hval x, hins]
        simp only [List.map_cons, List.map_nil, hcw x]
      · rw [hins] at hw
        have hw2 : w = a ∨ w = a' := by simpa using hw
        have hop2 : (C.gates.get q).op = GateOp.and ∨ (C.gates.get q).op = GateOp.or := by
          rcases hop with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · have h1 := hn1 h
            rw [hins] at h1
            simp at h1
        have ha : a ∈ (C.gates.get q).inputs := by rw [hins]; simp
        have ha' : a' ∈ (C.gates.get q).inputs := by rw [hins]; simp
        have hv : ∀ x, val n C v b (n + q.val) x = (C.gates.get q).op.eval
            [if a < n + q.val then val n C v b a x else false,
             if a' < n + q.val then val n C v b a' x else false] := by
          intro x
          rw [hval x, hins]
          rfl
        rcases hop2 with ho | ho <;> rcases hw2 with e | e
        · subst e
          rcases and_const (if w < n + q.val then c else false)
              (fun x => if a' < n + q.val then val n C v b a' x else false) with ⟨d, hd⟩ | hcopy
          · exact Or.inl ⟨d, fun x => by rw [hv x, ho, eval_and2, hcw x]; exact hd x⟩
          · exact fin a' ha' (fun x => by rw [hv x, ho, eval_and2, hcw x]; exact hcopy x)
        · subst e
          rcases and_const (if w < n + q.val then c else false)
              (fun x => if a < n + q.val then val n C v b a x else false) with ⟨d, hd⟩ | hcopy
          · exact Or.inl ⟨d, fun x => by rw [hv x, ho, eval_and2, hcw x, Bool.and_comm]; exact hd x⟩
          · exact fin a ha (fun x => by rw [hv x, ho, eval_and2, hcw x, Bool.and_comm]; exact hcopy x)
        · subst e
          rcases or_const (if w < n + q.val then c else false)
              (fun x => if a' < n + q.val then val n C v b a' x else false) with ⟨d, hd⟩ | hcopy
          · exact Or.inl ⟨d, fun x => by rw [hv x, ho, eval_or2, hcw x]; exact hd x⟩
          · exact fin a' ha' (fun x => by rw [hv x, ho, eval_or2, hcw x]; exact hcopy x)
        · subst e
          rcases or_const (if w < n + q.val then c else false)
              (fun x => if a < n + q.val then val n C v b a x else false) with ⟨d, hd⟩ | hcopy
          · exact Or.inl ⟨d, fun x => by rw [hv x, ho, eval_or2, hcw x, Bool.or_comm]; exact hd x⟩
          · exact fin a ha (fun x => by rw [hv x, ho, eval_or2, hcw x, Bool.or_comm]; exact hcopy x)
      · rw [hins] at hlen
        simp at hlen
    · exact fin w hw (fun x => by rw [ite_eq_left hlt]; exact heq x)
  have key : ∀ j, j ≤ C.gates.length → ∃ (ds : List Gate) (rep : ℕ → Bool ⊕ ℕ),
      (∀ g ∈ ds, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
        g.inputs.length ≤ 2) ∧
      ds.length + ((K ∪ P).filter (fun q => q.val < j)).card = j ∧
      ∀ i, i < n + j → (∀ p ∈ P, i ≠ n + p.val) → Ok n C v b ds (rep i) i := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨[], fun i => if i = v.val then Sum.inl b else Sum.inr i, by simp, by simp, ?_⟩
      intro i hi _
      have hi' : i < n := by simpa using hi
      by_cases hiv : i = v.val
      · simp only [hiv, ite_true]
        intro x
        rw [val_input n C v b v.val v.isLt x]
        simp
      · simp only [hiv, ite_false]
        refine ⟨by simpa using hi, fun x => ?_⟩
        rw [val_input n C v b i hi' x]
        have hne : (⟨i, hi'⟩ : Fin n) ≠ v := fun e => hiv (by rw [← e])
        rw [Function.update_of_ne hne]
        simp [run, List.getD_eq_getElem?_getD, hi']
    | succ j ih =>
      intro hj
      obtain ⟨ds, rep, hds, hcnt, hok⟩ := ih (by omega)
      have hjlt : j < C.gates.length := by omega
      have hfilter : ∀ S : Finset (Fin C.gates.length),
          (S.filter (fun t => t.val < j + 1)).card =
            (S.filter (fun t => t.val < j)).card + (if (⟨j, hjlt⟩ : Fin C.gates.length) ∈ S then 1 else 0) := by
        intro S
        by_cases hq : (⟨j, hjlt⟩ : Fin C.gates.length) ∈ S
        · rw [ite_eq_left hq]
          have : S.filter (fun t => t.val < j + 1) =
              insert (⟨j, hjlt⟩ : Fin C.gates.length) (S.filter (fun t => t.val < j)) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨ht, hlt⟩
              by_cases e : t.val = j
              · exact Or.inl (Fin.ext e)
              · exact Or.inr ⟨ht, by omega⟩
            · rintro (rfl | ⟨ht, hlt⟩)
              · exact ⟨hq, by simp⟩
              · exact ⟨ht, by omega⟩
          rw [this, Finset.card_insert_of_notMem (by simp)]
        · rw [ite_eq_right hq]
          have : S.filter (fun t => t.val < j + 1) = S.filter (fun t => t.val < j) := by
            ext t
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨ht, hlt⟩
              refine ⟨ht, ?_⟩
              by_contra h
              have e : t = ⟨j, hjlt⟩ := Fin.ext (by simp; omega)
              exact hq (e ▸ ht)
            · rintro ⟨ht, hlt⟩
              exact ⟨ht, by omega⟩
          rw [this]
          simp
      by_cases hqP : (⟨j, hjlt⟩ : Fin C.gates.length) ∈ P
      · refine ⟨ds, rep, hds, ?_, ?_⟩
        · rw [hfilter, ite_eq_left (Finset.mem_union_right _ hqP)]
          omega
        · intro i hi hnp
          have hne : i ≠ n + j := fun e => hnp ⟨j, hjlt⟩ hqP e
          exact hok i (by omega) hnp
      · by_cases hqK : (⟨j, hjlt⟩ : Fin C.gates.length) ∈ K
        · have hc1 : ds.length + ((K ∪ P).filter (fun t => t.val < j + 1)).card = j + 1 := by
            rw [hfilter, ite_eq_left (Finset.mem_union_left _ hqK)]
            omega
          rcases hA ⟨j, hjlt⟩ hqK with ⟨c, hc⟩ | ⟨w', hlt, hnp', heq⟩
          · refine ⟨ds, Function.update rep (n + j) (Sum.inl c), hds, hc1, ?_⟩
            intro i hi hnp
            by_cases e : i = n + j
            · subst e
              rw [Function.update_self]
              exact hc
            · rw [Function.update_of_ne e]
              exact hok i (by omega) hnp
          · refine ⟨ds, Function.update rep (n + j) (rep w'), hds, hc1, ?_⟩
            intro i hi hnp
            by_cases e : i = n + j
            · subst e
              rw [Function.update_self]
              exact Ok_congr heq (hok w' hlt hnp')
            · rw [Function.update_of_ne e]
              exact hok i (by omega) hnp
        · have hmem : C.gates.get ⟨j, hjlt⟩ ∈ C.gates := List.get_mem _ _
          obtain ⟨hop, hlen⟩ := hfan (C.gates.get ⟨j, hjlt⟩) hmem
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
          have hn1 := hnot (C.gates.get ⟨j, hjlt⟩) hmem
          refine ⟨ds ++ [tr (C.gates.get ⟨j, hjlt⟩).op ((C.gates.get ⟨j, hjlt⟩).inputs.map
              fun i => if i < n + j then rep i else Sum.inl false)],
            Function.update rep (n + j) (Sum.inr (n + ds.length)), ?_, ?_, ?_⟩
          · intro h hh
            rcases List.mem_append.1 hh with h1 | h1
            · exact hds h h1
            · rw [List.mem_singleton.1 h1]
              exact tr_fan _ _ (by simpa using hlen)
          · rw [hfilter, ite_eq_right (by simp [hqK, hqP])]
            simp only [List.length_append, List.length_singleton]
            omega
          · intro i hi hnp
            by_cases e : i = n + j
            · subst e
              rw [Function.update_self]
              refine ⟨by simp, fun x => ?_⟩
              rw [run_snoc, List.getD_append_right _ _ _ _ (by rw [run_length]; simp), run_length]
              simp only [List.length_ofFn, Nat.sub_self, List.getD_cons_zero]
              rw [val_gate n C v b ⟨j, hjlt⟩ x]
              have hrd : ∀ i ∈ (C.gates.get ⟨j, hjlt⟩).inputs,
                  (if i < n + j then val n C v b i x else false) =
                    ev (fun d => (run ds (List.ofFn x)).getD d false)
                      (if i < n + j then rep i else Sum.inl false) := by
                intro i hi'
                by_cases hlt : i < n + j
                · have hnpi : ∀ p ∈ P, i ≠ n + p.val := by
                    intro p hp e
                    rcases (hP p hp).2 ⟨j, hjlt⟩ (by rw [← e]; exact hi') with h | ⟨h, _⟩
                    · exact hqP h
                    · exact hqK h
                  have hOk := hok i hlt hnpi
                  simp only [hlt, ite_true]
                  cases hr : rep i with
                  | inl c =>
                    rw [hr] at hOk
                    exact hOk x
                  | inr d =>
                    rw [hr] at hOk
                    exact hOk.2 x
                · simp only [hlt, ite_false]
                  rfl
              have hmap : ((C.gates.get ⟨j, hjlt⟩).inputs.map fun i =>
                  if i < n + j then val n C v b i x else false) =
                  ((C.gates.get ⟨j, hjlt⟩).inputs.map
                    fun i => if i < n + j then rep i else Sum.inl false).map
                    (ev fun d => (run ds (List.ofFn x)).getD d false) := by
                rw [List.map_map]
                exact List.map_congr_left hrd
              rw [hmap]
              rcases hop with ho | ho | ho
              · rw [ho]
                exact tr_and _ _
              · rw [ho]
                exact tr_or _ _
              · rw [ho]
                obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (hn1 ho)
                rw [ha]
                exact tr_not _ _
            · rw [Function.update_of_ne e]
              exact Ok_mono _ (hok i (by omega) hnp)
  obtain ⟨ds, rep, hds, hcnt, hok⟩ := key C.gates.length le_rfl
  have hall : (K ∪ P).filter (fun q => q.val < C.gates.length) = K ∪ P :=
    Finset.filter_true_of_mem fun q _ => q.isLt
  rw [hall, Finset.card_union_of_disjoint hdisj] at hcnt
  by_cases ho : C.output < n + C.gates.length
  · have hnp : ∀ p ∈ P, C.output ≠ n + p.val := fun p hp e => (hP p hp).1 e.symm
    have hO := hok C.output ho hnp
    cases hr : rep C.output with
    | inl c =>
      rw [hr] at hO
      obtain ⟨y, hy⟩ := hfalse
      have hc : c = false := by
        rw [← hO y]
        exact hy
      subst hc
      refine ⟨⟨ds, n + ds.length⟩, hds, ?_, fun x => ?_⟩
      · show ds.length + K.card + P.card ≤ C.gates.length
        omega
      · show (run ds (List.ofFn x)).getD (n + ds.length) false = _
        rw [getD_ge _ _ (by rw [run_length]; simp)]
        exact (hO x).symm
    | inr d =>
      rw [hr] at hO
      refine ⟨⟨ds, d⟩, hds, ?_, fun x => ?_⟩
      · show ds.length + K.card + P.card ≤ C.gates.length
        omega
      · exact (hO.2 x).symm
  · refine ⟨⟨ds, n + ds.length⟩, hds, ?_, fun x => ?_⟩
    · show ds.length + K.card + P.card ≤ C.gates.length
      omega
    · show (run ds (List.ofFn x)).getD (n + ds.length) false = val n C v b C.output x
      rw [getD_ge _ _ (by rw [run_length]; simp), val_ge n C v b C.output (by omega) x]
