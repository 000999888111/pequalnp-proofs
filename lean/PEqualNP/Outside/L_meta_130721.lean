import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity

namespace PEqualNP.Outside.L_meta_130721_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def run (gs : List Gate) (w : List Bool) : List Bool := gs.foldl stepW w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = run C.gates x := rfl

theorem run_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    run (g :: gs) w = run gs (stepW w g) := rfl

theorem run_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    run (gs ++ [g]) w =
      run gs w ++ [g.op.eval (g.inputs.map fun i => (run gs w).getD i false)] := by
  unfold run
  rw [List.foldl_append]
  rfl

theorem run_length (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    rw [run_cons, ih]
    simp [stepW]
    omega

theorem getD_ge (w : List Bool) (i : ℕ) (hi : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

theorem run_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton hs g ih =>
    rw [run_snoc, List.getD_append _ _ _ _ (by rw [run_length]; omega), ih]

theorem run_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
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

def applyEnv {n : ℕ} (env : Fin n → Option Bool) (x : Fin n → Bool) (m : Fin n) : Bool :=
  (env m).getD (x m)

def noneEnv (n : ℕ) : Fin n → Option Bool := fun _ => none

def pairEnv {n : ℕ} (i j : Fin n) (a b : Bool) : Fin n → Option Bool :=
  fun m => if m = j then some b else if m = i then some a else none

theorem applyEnv_none {n : ℕ} (x : Fin n → Bool) : applyEnv (noneEnv n) x = x := by
  funext m
  rfl

theorem applyEnv_pair {n : ℕ} (i j : Fin n) (a b : Bool) (x : Fin n → Bool) :
    applyEnv (pairEnv i j a b) x = Function.update (Function.update x i a) j b := by
  funext m
  unfold applyEnv pairEnv
  by_cases hmj : m = j
  · subst hmj
    simp
  · by_cases hmi : m = i
    · subst hmi
      simp [hmj]
    · simp [hmj, hmi]

abbrev valE {n : ℕ} (C : Circuit) (env : Fin n → Option Bool) (w : ℕ) (x : Fin n → Bool) : Bool :=
  (C.wires (List.ofFn (applyEnv env x))).getD w false

theorem valE_input {n : ℕ} (C : Circuit) (env : Fin n → Option Bool) (i : ℕ) (hi : i < n)
    (x : Fin n → Bool) : valE C env i x = applyEnv env x ⟨i, hi⟩ := by
  unfold valE
  rw [wires_eq, run_getD_lt _ _ _ (by simpa using hi)]
  simp [List.getD_eq_getElem?_getD, hi]

theorem valE_gate {n : ℕ} (C : Circuit) (env : Fin n → Option Bool) (q : Fin C.gates.length)
    (x : Fin n → Bool) :
    valE C env (n + q.val) x =
      (C.gates.get q).op.eval ((C.gates.get q).inputs.map fun i =>
        if i < n + q.val then valE C env i x else false) := by
  unfold valE
  rw [wires_eq]
  have h := run_getD_gate C.gates (List.ofFn (applyEnv env x)) q.val q.isLt
  simp only [List.length_ofFn] at h
  exact h

theorem valE_ge {n : ℕ} (C : Circuit) (env : Fin n → Option Bool) (i : ℕ)
    (hi : n + C.gates.length ≤ i) (x : Fin n → Bool) : valE C env i x = false := by
  unfold valE
  rw [wires_eq]
  exact getD_ge _ _ (by rw [run_length]; simpa using hi)

def OkE {n : ℕ} (C : Circuit) (env : Fin n → Option Bool) (ds : List Gate)
    (r : Bool ⊕ ℕ) (i : ℕ) : Prop :=
  match r with
  | Sum.inl c => ∀ x : Fin n → Bool, valE C env i x = c
  | Sum.inr d => d < n + ds.length ∧
      ∀ x : Fin n → Bool, valE C env i x = (run ds (List.ofFn x)).getD d false

theorem OkE_mono {n : ℕ} {C : Circuit} {env : Fin n → Option Bool} {ds : List Gate}
    {r : Bool ⊕ ℕ} {i : ℕ} (g : Gate) (h : OkE C env ds r i) :
    OkE C env (ds ++ [g]) r i := by
  cases r with
  | inl c => exact h
  | inr d =>
    obtain ⟨hd, hx⟩ := h
    refine ⟨by simp; omega, fun x => ?_⟩
    rw [hx x, run_snoc, List.getD_append _ _ _ _ (by rw [run_length]; simpa using hd)]

theorem OkE_congr {n : ℕ} {C : Circuit} {env : Fin n → Option Bool} {ds : List Gate}
    {r : Bool ⊕ ℕ} {i i' : ℕ} (he : ∀ x, valE C env i x = valE C env i' x)
    (h : OkE C env ds r i') : OkE C env ds r i := by
  cases r with
  | inl c => exact fun x => (he x).trans (h x)
  | inr d => exact ⟨h.1, fun x => (he x).trans (h.2 x)⟩

def ev (ρ : ℕ → Bool) (r : Bool ⊕ ℕ) : Bool := Sum.elim id ρ r

def trArgs (l : List (Bool ⊕ ℕ)) : List ℕ :=
  l.filterMap fun r => Sum.elim (fun _ => none) some r

theorem trArgs_length (l : List (Bool ⊕ ℕ)) : (trArgs l).length ≤ l.length :=
  List.length_filterMap_le _ _

def trNot (l : List (Bool ⊕ ℕ)) : Gate :=
  match l with
  | [Sum.inr d] => ⟨GateOp.not, [d]⟩
  | [Sum.inl true] => ⟨GateOp.or, []⟩
  | _ => ⟨GateOp.and, []⟩

theorem trNot_fan (l : List (Bool ⊕ ℕ)) :
    (trNot l).op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      (trNot l).inputs.length ≤ 2 := by
  unfold trNot
  split <;> simp

def tr (op : GateOp) (l : List (Bool ⊕ ℕ)) : Gate :=
  match op with
  | GateOp.and => if Sum.inl false ∈ l then ⟨GateOp.or, []⟩ else ⟨GateOp.and, trArgs l⟩
  | GateOp.or => if Sum.inl true ∈ l then ⟨GateOp.and, []⟩ else ⟨GateOp.or, trArgs l⟩
  | _ => trNot l

theorem tr_and (ρ : ℕ → Bool) (l : List (Bool ⊕ ℕ)) :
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

theorem tr_or (ρ : ℕ → Bool) (l : List (Bool ⊕ ℕ)) :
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

theorem tr_not (ρ : ℕ → Bool) (r : Bool ⊕ ℕ) :
    GateOp.not.eval ([r].map (ev ρ)) =
      (tr GateOp.not [r]).op.eval ((tr GateOp.not [r]).inputs.map ρ) := by
  cases r with
  | inl c => cases c <;> simp [tr, trNot, ev, GateOp.eval]
  | inr d => simp [tr, trNot, ev, GateOp.eval]

theorem tr_fan (op : GateOp) (l : List (Bool ⊕ ℕ)) (hl : l.length ≤ 2) :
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

theorem and_const (c : Bool) (f : α → Bool) :
    (∃ d, ∀ x, (c && f x) = d) ∨ (∀ x, (c && f x) = f x) := by
  cases c
  · exact Or.inl ⟨false, fun x => rfl⟩
  · exact Or.inr fun x => rfl

theorem or_const (c : Bool) (f : α → Bool) :
    (∃ d, ∀ x, (c || f x) = d) ∨ (∀ x, (c || f x) = f x) := by
  cases c
  · exact Or.inr fun x => rfl
  · exact Or.inl ⟨true, fun x => rfl⟩

theorem eval_and2 (p q : Bool) : GateOp.and.eval [p, q] = (p && q) := by simp [GateOp.eval]

theorem eval_or2 (p q : Bool) : GateOp.or.eval [p, q] = (p || q) := by simp [GateOp.eval]

theorem hasCircuitSize_const (n : ℕ) (c : Bool) (k : ℕ) (hk : 1 ≤ k) :
    HasCircuitSize n (fun _ => c) k := by
  cases c with
  | false =>
    refine ⟨⟨[], n⟩, by intro g hg; simp at hg, by simp [Circuit.size], fun x => ?_⟩
    show (run [] (List.ofFn x)).getD n false = false
    rw [getD_ge _ _ (by simp [run])]
  | true =>
    refine ⟨⟨[⟨GateOp.and, []⟩], n⟩, ?_, by simp [Circuit.size]; omega, fun x => ?_⟩
    · intro g hg
      rw [List.mem_singleton.1 hg]
      simp
    · show (run [⟨GateOp.and, []⟩] (List.ofFn x)).getD n false = true
      have h := run_getD_gate [⟨GateOp.and, []⟩] (List.ofFn x) 0 (by simp)
      simp only [List.length_ofFn, Nat.add_zero] at h
      rw [h]
      rfl

theorem elimK {n : ℕ} (C : Circuit) (env : Fin n → Option Bool) (K : Finset (Fin C.gates.length))
    (hfan : FanInTwo C)
    (hnot : ∀ g ∈ C.gates, g.op = GateOp.not → g.inputs.length = 1)
    (hK : ∀ q ∈ K,
      (∃ c : Bool, ∀ x : Fin n → Bool, valE C env (n + q.val) x = c) ∨
      (∃ w ∈ (C.gates.get q).inputs, ∃ c : Bool, ∀ x : Fin n → Bool, valE C env w x = c) ∨
      (∃ w : ℕ, w < n + q.val ∧ ∀ x : Fin n → Bool, valE C env (n + q.val) x = valE C env w x)) :
    (∃ c : Bool, ∀ x : Fin n → Bool, C.eval (List.ofFn (applyEnv env x)) = c) ∨
    (∃ D : Circuit, FanInTwo D ∧ D.size + K.card ≤ C.size ∧
      ∀ x : Fin n → Bool, D.eval (List.ofFn x) = C.eval (List.ofFn (applyEnv env x))) := by
  have hA : ∀ q : Fin C.gates.length, q ∈ K →
      (∃ c : Bool, ∀ x, valE C env (n + q.val) x = c) ∨
      (∃ w' : ℕ, w' < n + q.val ∧ ∀ x, valE C env (n + q.val) x = valE C env w' x) := by
    intro q hq
    have fin : ∀ i : ℕ,
        (∀ x, valE C env (n + q.val) x = if i < n + q.val then valE C env i x else false) →
        (∃ c : Bool, ∀ x, valE C env (n + q.val) x = c) ∨
        (∃ w' : ℕ, w' < n + q.val ∧ ∀ x, valE C env (n + q.val) x = valE C env w' x) := by
      intro i h
      by_cases hlt : i < n + q.val
      · exact Or.inr ⟨i, hlt, fun x => by rw [h x, ite_eq_left hlt]⟩
      · exact Or.inl ⟨false, fun x => by rw [h x, ite_eq_right hlt]⟩
    rcases hK q hq with hc | ⟨w, hw, c, hc⟩ | ⟨w, hlt, heq⟩
    · exact Or.inl hc
    · have hmem : C.gates.get q ∈ C.gates := List.get_mem _ _
      obtain ⟨hop, hlen⟩ := hfan (C.gates.get q) hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
      have hn1 := hnot (C.gates.get q) hmem
      have hval := valE_gate C env q
      have hcw : ∀ x, (if w < n + q.val then valE C env w x else false) =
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
        have hv : ∀ x, valE C env (n + q.val) x = (C.gates.get q).op.eval
            [if a < n + q.val then valE C env a x else false,
             if a' < n + q.val then valE C env a' x else false] := by
          intro x
          rw [hval x, hins]
          rfl
        rcases hop2 with ho | ho <;> rcases hw2 with e | e
        · subst e
          rcases and_const (if w < n + q.val then c else false)
              (fun x => if a' < n + q.val then valE C env a' x else false) with ⟨d, hd⟩ | hcopy
          · exact Or.inl ⟨d, fun x => by rw [hv x, ho, eval_and2, hcw x]; exact hd x⟩
          · exact fin a' (fun x => by rw [hv x, ho, eval_and2, hcw x]; exact hcopy x)
        · subst e
          rcases and_const (if w < n + q.val then c else false)
              (fun x => if a < n + q.val then valE C env a x else false) with ⟨d, hd⟩ | hcopy
          · exact Or.inl ⟨d, fun x => by rw [hv x, ho, eval_and2, hcw x, Bool.and_comm]; exact hd x⟩
          · exact fin a (fun x => by rw [hv x, ho, eval_and2, hcw x, Bool.and_comm]; exact hcopy x)
        · subst e
          rcases or_const (if w < n + q.val then c else false)
              (fun x => if a' < n + q.val then valE C env a' x else false) with ⟨d, hd⟩ | hcopy
          · exact Or.inl ⟨d, fun x => by rw [hv x, ho, eval_or2, hcw x]; exact hd x⟩
          · exact fin a' (fun x => by rw [hv x, ho, eval_or2, hcw x]; exact hcopy x)
        · subst e
          rcases or_const (if w < n + q.val then c else false)
              (fun x => if a < n + q.val then valE C env a x else false) with ⟨d, hd⟩ | hcopy
          · exact Or.inl ⟨d, fun x => by rw [hv x, ho, eval_or2, hcw x, Bool.or_comm]; exact hd x⟩
          · exact fin a (fun x => by rw [hv x, ho, eval_or2, hcw x, Bool.or_comm]; exact hcopy x)
      · rw [hins] at hlen
        simp at hlen
    · exact Or.inr ⟨w, hlt, heq⟩
  have key : ∀ j, j ≤ C.gates.length → ∃ (ds : List Gate) (rep : ℕ → Bool ⊕ ℕ),
      (∀ g ∈ ds, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
        g.inputs.length ≤ 2) ∧
      ds.length + (K.filter (fun q => q.val < j)).card = j ∧
      ∀ i, i < n + j → OkE C env ds (rep i) i := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨[], fun i => if h : i < n then match env ⟨i, h⟩ with | some c => Sum.inl c | none => Sum.inr i else Sum.inr i, by simp, by simp, ?_⟩
      intro i hi
      have hi' : i < n := by simpa using hi
      simp only [hi', dite_true]
      cases hval : env ⟨i, hi'⟩ with
      | some c =>
        intro x
        rw [valE_input C env i hi' x]
        simp [applyEnv, hval]
      | none =>
        refine ⟨by simpa using hi, fun x => ?_⟩
        rw [valE_input C env i hi' x]
        simp [applyEnv, hval, run, List.getD_eq_getElem?_getD, hi']
    | succ j ih =>
      intro hj
      obtain ⟨ds, rep, hds, hcnt, hok⟩ := ih (by omega)
      have hjlt : j < C.gates.length := by omega
      have hfilter : (K.filter (fun t => t.val < j + 1)).card =
          (K.filter (fun t => t.val < j)).card + (if (⟨j, hjlt⟩ : Fin C.gates.length) ∈ K then 1 else 0) := by
        by_cases hq : (⟨j, hjlt⟩ : Fin C.gates.length) ∈ K
        · rw [ite_eq_left hq]
          have : K.filter (fun t => t.val < j + 1) =
              insert (⟨j, hjlt⟩ : Fin C.gates.length) (K.filter (fun t => t.val < j)) := by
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
          have : K.filter (fun t => t.val < j + 1) = K.filter (fun t => t.val < j) := by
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
      by_cases hqK : (⟨j, hjlt⟩ : Fin C.gates.length) ∈ K
      · have hc1 : ds.length + (K.filter (fun t => t.val < j + 1)).card = j + 1 := by
          rw [hfilter, ite_eq_left hqK]
          omega
        rcases hA ⟨j, hjlt⟩ hqK with ⟨c, hc⟩ | ⟨w', hlt, heq⟩
        · refine ⟨ds, Function.update rep (n + j) (Sum.inl c), hds, hc1, ?_⟩
          intro i hi
          by_cases e : i = n + j
          · subst e
            rw [Function.update_self]
            exact hc
          · rw [Function.update_of_ne e]
            exact hok i (by omega)
        · refine ⟨ds, Function.update rep (n + j) (rep w'), hds, hc1, ?_⟩
          intro i hi
          by_cases e : i = n + j
          · subst e
            rw [Function.update_self]
            exact OkE_congr heq (hok w' hlt)
          · rw [Function.update_of_ne e]
            exact hok i (by omega)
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
        · rw [hfilter, ite_eq_right hqK]
          simp only [List.length_append, List.length_singleton]
          omega
        · intro i hi
          by_cases e : i = n + j
          · subst e
            rw [Function.update_self]
            refine ⟨by simp, fun x => ?_⟩
            rw [run_snoc, List.getD_append_right _ _ _ _ (by rw [run_length]; simp), run_length]
            simp only [List.length_ofFn, Nat.sub_self, List.getD_cons_zero]
            rw [valE_gate C env ⟨j, hjlt⟩ x]
            have hrd : ∀ i ∈ (C.gates.get ⟨j, hjlt⟩).inputs,
                (if i < n + j then valE C env i x else false) =
                  ev (fun d => (run ds (List.ofFn x)).getD d false)
                    (if i < n + j then rep i else Sum.inl false) := by
              intro i _
              by_cases hlt : i < n + j
              · have hOk := hok i hlt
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
                if i < n + j then valE C env i x else false) =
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
            exact OkE_mono _ (hok i (by omega))
  obtain ⟨ds, rep, hds, hcnt, hok⟩ := key C.gates.length le_rfl
  have hall : K.filter (fun q => q.val < C.gates.length) = K :=
    Finset.filter_true_of_mem fun q _ => q.isLt
  rw [hall] at hcnt
  by_cases ho : C.output < n + C.gates.length
  · have hO := hok C.output ho
    cases hr : rep C.output with
    | inl c =>
      rw [hr] at hO
      exact Or.inl ⟨c, hO⟩
    | inr d =>
      rw [hr] at hO
      refine Or.inr ⟨⟨ds, d⟩, hds, ?_, fun x => ?_⟩
      · show ds.length + K.card ≤ C.gates.length
        omega
      · exact (hO.2 x).symm
  · refine Or.inl ⟨false, fun x => valE_ge C env C.output (by omega) x⟩

theorem elimDead {n : ℕ} (C : Circuit) (p : Fin C.gates.length)
    (hfan : FanInTwo C)
    (hnot : ∀ g ∈ C.gates, g.op = GateOp.not → g.inputs.length = 1)
    (hout : n + p.val ≠ C.output)
    (hdead : ∀ k : Fin C.gates.length, p.val < k.val → n + p.val ∉ (C.gates.get k).inputs) :
    ∃ D : Circuit, FanInTwo D ∧ D.size + 1 ≤ C.size ∧
      ∀ x : Fin n → Bool, D.eval (List.ofFn x) = C.eval (List.ofFn x) := by
  have key : ∀ j, j ≤ C.gates.length → ∃ (ds : List Gate) (rep : ℕ → ℕ),
      (∀ g ∈ ds, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
        g.inputs.length ≤ 2) ∧
      ds.length + (if p.val < j then 1 else 0) = j ∧
      ∀ i, i < n + j → i ≠ n + p.val →
        rep i < n + ds.length ∧ ∀ x : Fin n → Bool, valE C (noneEnv n) i x = (run ds (List.ofFn x)).getD (rep i) false := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨[], id, by simp, by simp, ?_⟩
      intro i hi _
      have hi' : i < n := by simpa using hi
      refine ⟨by simpa using hi, fun x => ?_⟩
      rw [valE_input C (noneEnv n) i hi' x]
      simp [applyEnv_none, run, List.getD_eq_getElem?_getD, hi']
    | succ j ih =>
      intro hj
      obtain ⟨ds, rep, hds, hcnt, hok⟩ := ih (by omega)
      have hjlt : j < C.gates.length := by omega
      by_cases hjp : j = p.val
      · refine ⟨ds, rep, hds, ?_, ?_⟩
        · by_cases hlt : p.val < j
          · omega
          · have hlt2 : p.val < j + 1 := by omega
            simp only [hlt, ite_false, hlt2, ite_true] at hcnt ⊢
            omega
        · intro i hi hne
          exact hok i (by omega) hne
      · have hmem : C.gates.get ⟨j, hjlt⟩ ∈ C.gates := List.get_mem _ _
        obtain ⟨hop, hlen⟩ := hfan (C.gates.get ⟨j, hjlt⟩) hmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
        have hn1 := hnot (C.gates.get ⟨j, hjlt⟩) hmem
        let ng : Gate := tr (C.gates.get ⟨j, hjlt⟩).op ((C.gates.get ⟨j, hjlt⟩).inputs.map
          fun u => if u < n + j then Sum.inr (rep u) else Sum.inl false)
        refine ⟨ds ++ [ng], Function.update rep (n + j) (n + ds.length), ?_, ?_, ?_⟩
        · intro h hh
          rcases List.mem_append.1 hh with h1 | h1
          · exact hds h h1
          · rw [List.mem_singleton.1 h1]
            exact tr_fan _ _ (by simpa using hlen)
        · simp only [List.length_append, List.length_singleton]
          by_cases hlt : p.val < j
          · have hlt2 : p.val < j + 1 := by omega
            simp only [hlt, ite_true, hlt2] at hcnt ⊢
            omega
          · have hlt2 : ¬ (p.val < j + 1) := by omega
            simp only [hlt, ite_false, hlt2] at hcnt ⊢
            omega
        · intro i hi hne
          by_cases e : i = n + j
          · subst e
            rw [Function.update_self]
            refine ⟨by simp, fun x => ?_⟩
            rw [run_snoc, List.getD_append_right _ _ _ _ (by rw [run_length]; simp), run_length]
            simp only [List.length_ofFn, Nat.sub_self, List.getD_cons_zero]
            rw [valE_gate C (noneEnv n) ⟨j, hjlt⟩ x]
            have hrd : ∀ u ∈ (C.gates.get ⟨j, hjlt⟩).inputs,
                (if u < n + j then valE C (noneEnv n) u x else false) =
                  ev (fun d => (run ds (List.ofFn x)).getD d false)
                    (if u < n + j then Sum.inr (rep u) else Sum.inl false) := by
              intro u hu
              by_cases hlt : u < n + j
              · have hunp : u ≠ n + p.val := by
                  intro eq
                  subst eq
                  have hltp : p.val < (⟨j, hjlt⟩ : Fin C.gates.length).val := by simp; omega
                  exact hdead ⟨j, hjlt⟩ hltp hu
                have hOk := hok u hlt hunp
                simp only [hlt, ite_true, ev, Sum.elim_inr]
                exact hOk.2 x
              · simp only [hlt, ite_false]
                rfl
            have hmap : ((C.gates.get ⟨j, hjlt⟩).inputs.map fun u =>
                if u < n + j then valE C (noneEnv n) u x else false) =
                ((C.gates.get ⟨j, hjlt⟩).inputs.map
                  fun u => if u < n + j then Sum.inr (rep u) else Sum.inl false).map
                  (ev fun d => (run ds (List.ofFn x)).getD d false) := by
              rw [List.map_map]
              exact List.map_congr_left hrd
            rw [hmap]
            dsimp only [ng]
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
            obtain ⟨hd, hx⟩ := hok i (by omega) hne
            refine ⟨by simp; omega, fun x => ?_⟩
            rw [hx x, run_snoc, List.getD_append _ _ _ _ (by rw [run_length]; simpa using hd)]
  obtain ⟨ds, rep, hds, hcnt, hok⟩ := key C.gates.length le_rfl
  simp only [p.isLt, ite_true] at hcnt
  by_cases ho : C.output < n + C.gates.length
  · have hO := hok C.output ho (fun e => hout e.symm)
    refine ⟨⟨ds, rep C.output⟩, hds, ?_, fun x => ?_⟩
    · show ds.length + 1 ≤ C.gates.length
      omega
    · have hx := (hO.2 x).symm
      unfold valE at hx
      rw [applyEnv_none] at hx
      exact hx
  · refine ⟨⟨ds, n + ds.length⟩, hds, ?_, fun x => ?_⟩
    · show ds.length + 1 ≤ C.gates.length
      omega
    · show (run ds (List.ofFn x)).getD (n + ds.length) false = C.eval (List.ofFn x)
      rw [getD_ge _ _ (by rw [run_length]; simp)]
      have hge := valE_ge C (noneEnv n) C.output (by omega) x
      unfold valE at hge
      rw [applyEnv_none] at hge
      exact hge.symm

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not =>
    match g.inputs with
    | [] => ⟨GateOp.and, []⟩
    | a :: _ => ⟨GateOp.not, [a]⟩
  | _ => g

def normNot (C : Circuit) : Circuit := ⟨C.gates.map normGate, C.output⟩

theorem normGate_eval (g : Gate) (ρ : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map ρ) = g.op.eval (g.inputs.map ρ) := by
  rcases g with ⟨op, ins⟩
  unfold normGate
  cases op with
  | and => rfl
  | or => rfl
  | not =>
    cases ins with
    | nil => rfl
    | cons a rest => rfl
  | mod m => rfl
  | maj => rfl

theorem normNot_wires (C : Circuit) (x : List Bool) : (normNot C).wires x = C.wires x := by
  unfold normNot Circuit.wires
  have h : ∀ (gs : List Gate) (w : List Bool),
      (gs.map normGate).foldl stepW w = gs.foldl stepW w := by
    intro gs
    induction gs with
    | nil => intro w; rfl
    | cons g gs ih =>
      intro w
      simp only [List.map_cons, List.foldl_cons, stepW]
      rw [normGate_eval]
      exact ih _
  exact h C.gates x

theorem normNot_fan {C : Circuit} (h : FanInTwo C) : FanInTwo (normNot C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  obtain ⟨hop, hlen⟩ := h g0 hg0
  rcases g0 with ⟨op, ins⟩
  unfold normGate
  cases op with
  | not =>
    cases ins <;> simp
  | and => exact ⟨hop, hlen⟩
  | or => exact ⟨hop, hlen⟩
  | mod m => exact ⟨hop, hlen⟩
  | maj => exact ⟨hop, hlen⟩

theorem normNot_not (C : Circuit) :
    ∀ g ∈ (normNot C).gates, g.op = GateOp.not → g.inputs.length = 1 := by
  intro g hg hnot
  obtain ⟨⟨op, ins⟩, _, rfl⟩ := List.mem_map.1 hg
  unfold normGate at hnot ⊢
  cases op with
  | not =>
    cases ins with
    | nil => simp at hnot
    | cons a rest => rfl
  | and => exact absurd hnot (by simp)
  | or => exact absurd hnot (by simp)
  | mod m => exact absurd hnot (by simp)
  | maj => exact absurd hnot (by simp)

theorem normNot_size (C : Circuit) : (normNot C).size = C.size :=
  List.length_map _

def PairFull (n : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (i j : Fin n), i < j → ∀ (a1 b1 a2 b2 : Bool),
    (fun x : Fin n → Bool => f (Function.update (Function.update x i a1) j b1)) =
    (fun x : Fin n → Bool => f (Function.update (Function.update x i a2) j b2)) →
    a1 = a2 ∧ b1 = b2

theorem pairFull_nonconst {n : ℕ} {f : (Fin n → Bool) → Bool} (hn : 4 ≤ n)
    (hpf : PairFull n f) : ¬ ∃ c : Bool, ∀ x : Fin n → Bool, f x = c := by
  rintro ⟨c, hc⟩
  have h := hpf ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) false false false true
    (by funext x; rw [hc, hc])
  exact Bool.noConfusion h.2

def wsStep (ws : List Bool) (g : Gate) : List Bool :=
  ws ++ [g.inputs.all (fun u => ws.getD u false)]

def wsRun (gs : List Gate) (init : List Bool) : List Bool :=
  gs.foldl wsStep init

def wsInit (n : ℕ) (i j : Fin n) : List Bool :=
  List.ofFn (fun m : Fin n => decide (m = i ∨ m = j))

def wsWires (n : ℕ) (C : Circuit) (i j : Fin n) : List Bool :=
  wsRun C.gates (wsInit n i j)

theorem wsRun_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wsRun (gs ++ [g]) w =
      wsRun gs w ++ [g.inputs.all (fun u => (wsRun gs w).getD u false)] := by
  unfold wsRun
  rw [List.foldl_append]
  rfl

theorem wsRun_length (gs : List Gate) (w : List Bool) :
    (wsRun gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [wsRun]
  | cons g gs ih =>
    change (wsRun gs (wsStep w g)).length = w.length + (gs.length + 1)
    rw [ih]
    simp [wsStep]
    omega

theorem wsRun_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (wsRun gs w).getD i false = w.getD i false := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton hs g ih =>
    rw [wsRun_snoc, List.getD_append _ _ _ _ (by rw [wsRun_length]; omega), ih]

theorem list_all_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons]
    rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem wsRun_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (wsRun gs w).getD (w.length + j) false =
      (gs.get ⟨j, hj⟩).inputs.all (fun u =>
        if u < w.length + j then (wsRun gs w).getD u false else false) := by
  induction gs using List.reverseRecOn generalizing j with
  | nil => simp at hj
  | append_singleton hs g ih =>
    have hlen : (wsRun hs w).length = w.length + hs.length := wsRun_length hs w
    rw [wsRun_snoc]
    by_cases hlt : j < hs.length
    · have h1 : w.length + j < (wsRun hs w).length := by omega
      rw [List.getD_append _ _ _ _ h1, ih j hlt]
      have hget : (hs ++ [g]).get ⟨j, hj⟩ = hs.get ⟨j, hlt⟩ := by
        simp [List.getElem_append_left hlt]
      rw [hget]
      apply list_all_congr
      intro u _
      by_cases hu : u < w.length + j
      · simp only [hu, ite_true]
        rw [List.getD_append _ _ _ _ (by omega)]
      · simp only [hu, ite_false]
    · have hjeq : j = hs.length := by simp at hj; omega
      subst hjeq
      have hget : (hs ++ [g]).get ⟨hs.length, hj⟩ = g := by simp
      rw [hget, ← hlen, List.getD_append_right _ _ _ _ (le_refl _)]
      simp only [Nat.sub_self, List.getD_cons_zero]
      apply list_all_congr
      intro u _
      by_cases hu : u < (wsRun hs w).length
      · simp only [hu, ite_true]
        rw [List.getD_append _ _ _ _ hu]
      · simp only [hu, ite_false]
        exact getD_ge _ _ (by omega)

theorem wsWires_input {n : ℕ} (C : Circuit) (i j : Fin n) (w : ℕ) (hw : w < n) :
    (wsWires n C i j).getD w false = decide (w = i.val ∨ w = j.val) := by
  unfold wsWires
  rw [wsRun_getD_lt _ _ _ (by simp [wsInit, hw])]
  simp [wsInit, List.getD_eq_getElem?_getD, hw, Fin.ext_iff]

theorem wsWires_gate {n : ℕ} (C : Circuit) (i j : Fin n) (q : Fin C.gates.length) :
    (wsWires n C i j).getD (n + q.val) false =
      (C.gates.get q).inputs.all (fun u =>
        if u < n + q.val then (wsWires n C i j).getD u false else false) := by
  unfold wsWires
  have h := wsRun_getD_gate C.gates (wsInit n i j) q.val q.isLt
  simp only [wsInit, List.length_ofFn] at h
  exact h

theorem wsWires_ge {n : ℕ} (C : Circuit) (i j : Fin n) (w : ℕ) (hw : n + C.gates.length ≤ w) :
    (wsWires n C i j).getD w false = false := by
  unfold wsWires
  exact getD_ge _ _ (by rw [wsRun_length]; simp [wsInit]; omega)

theorem wsWires_const {n : ℕ} (C : Circuit) (i j : Fin n) (a b : Bool) :
    ∀ w : ℕ, (wsWires n C i j).getD w false = true →
      ∀ x : Fin n → Bool, valE C (pairEnv i j a b) w x = valE C (pairEnv i j a b) w (fun _ => false) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw x
    by_cases hwn : w < n
    · rw [wsWires_input C i j w hwn] at hw
      simp only [decide_eq_true_eq] at hw
      rw [valE_input C (pairEnv i j a b) w hwn x, valE_input C (pairEnv i j a b) w hwn (fun _ => false)]
      unfold applyEnv pairEnv
      rcases hw with hi | hj
      · have h1 : (⟨w, hwn⟩ : Fin n) = i := Fin.ext hi
        rw [h1]
        by_cases hij : i = j <;> simp [hij]
      · have h1 : (⟨w, hwn⟩ : Fin n) = j := Fin.ext hj
        rw [h1]
        simp
    · by_cases hwg : w < n + C.gates.length
      · obtain ⟨q, rfl⟩ : ∃ q : Fin C.gates.length, w = n + q.val := ⟨⟨w - n, by omega⟩, by dsimp; omega⟩
        rw [wsWires_gate C i j q] at hw
        rw [valE_gate C (pairEnv i j a b) q x, valE_gate C (pairEnv i j a b) q (fun _ => false)]
        congr 1
        apply List.map_congr_left
        intro u hu
        have huw := List.all_eq_true.1 hw u hu
        by_cases hlt : u < n + q.val
        · simp only [hlt, ite_true] at huw ⊢
          exact ih u hlt huw x
        · simp only [hlt, ite_false]
      · rw [wsWires_ge C i j w (by omega)] at hw
        simp at hw

def isBal (g : Bool → Bool → Bool) : Bool :=
  decide ((if g false false then 1 else 0) + (if g false true then 1 else 0) +
          (if g true false then 1 else 0) + (if g true true then 1 else 0) = 2)

theorem bal_of_inj2 (g1 g2 : Bool → Bool → Bool)
    (h : ∀ a1 b1 a2 b2, g1 a1 b1 = g1 a2 b2 → g2 a1 b1 = g2 a2 b2 → a1 = a2 ∧ b1 = b2) :
    isBal g1 = true ∧ isBal g2 = true := by
  have h1 : ∀ (x00 x01 x10 x11 y00 y01 y10 y11 : Bool),
      (∀ a1 b1 a2 b2 : Bool,
        (match a1, b1 with | false, false => x00 | false, true => x01 | true, false => x10 | true, true => x11) =
        (match a2, b2 with | false, false => x00 | false, true => x01 | true, false => x10 | true, true => x11) →
        (match a1, b1 with | false, false => y00 | false, true => y01 | true, false => y10 | true, true => y11) =
        (match a2, b2 with | false, false => y00 | false, true => y01 | true, false => y10 | true, true => y11) →
        a1 = a2 ∧ b1 = b2) →
      decide ((if x00 then 1 else 0) + (if x01 then 1 else 0) + (if x10 then 1 else 0) + (if x11 then 1 else 0) = 2) = true ∧
      decide ((if y00 then 1 else 0) + (if y01 then 1 else 0) + (if y10 then 1 else 0) + (if y11 then 1 else 0) = 2) = true := by
    decide
  apply h1 (g1 false false) (g1 false true) (g1 true false) (g1 true true)
           (g2 false false) (g2 false true) (g2 true false) (g2 true true)
  intro a1 b1 a2 b2 e1 e2
  apply h a1 b1 a2 b2
  · cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> exact e1
  · cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> exact e2

theorem not_bal_and_or (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (f1 f2 : Bool) :
    isBal (fun a b => op.eval [xor f1 a, xor f2 b]) = false := by
  rcases hop with rfl | rfl <;> cases f1 <;> cases f2 <;> decide

theorem not_bal_and_or_swap (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (f1 f2 : Bool) :
    isBal (fun a b => op.eval [xor f2 b, xor f1 a]) = false := by
  rcases hop with rfl | rfl <;> cases f1 <;> cases f2 <;> decide

theorem isBal_not (g : Bool → Bool → Bool) : isBal (fun a b => !(g a b)) = isBal g := by
  have h : ∀ a b c d : Bool,
      decide ((if !a then 1 else 0) + (if !b then 1 else 0) + (if !c then 1 else 0) + (if !d then 1 else 0) = 2) =
      decide ((if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) + (if d then 1 else 0) = 2) := by
    decide
  exact h (g false false) (g false true) (g true false) (g true true)

theorem absorb_and_or (op1 op0 : GateOp) (h1 : op1 = GateOp.and ∨ op1 = GateOp.or)
    (h0 : op0 = GateOp.and ∨ op0 = GateOp.or) :
    (∀ a b : Bool, op1.eval [a, op0.eval [a, b]] = a) ∨
    (∀ a b : Bool, op1.eval [a, op0.eval [a, b]] = op0.eval [a, b]) := by
  rcases h1 with rfl | rfl <;> rcases h0 with rfl | rfl
  · exact Or.inr (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr (by decide)

set_option maxHeartbeats 1600000 in
theorem pairFull_elim5 {n : ℕ} (f : (Fin n → Bool) → Bool) (hn : 4 ≤ n)
    (hpf : PairFull n f) (k : ℕ) (hk : 1 ≤ k) (hsize : HasCircuitSize n f (k + 5)) :
    ∃ (i j : Fin n), i < j ∧
      ∃ (a0 b0 : Bool), ∀ (a b : Bool), (a ≠ a0 ∨ b ≠ b0) →
        HasCircuitSize n (fun x : Fin n → Bool => f (Function.update (Function.update x i a) j b)) k := by
  classical
  have hex : ∃ m, HasCircuitSize n f m := ⟨k + 5, hsize⟩
  let s0 := Nat.find hex
  have hs0_spec : HasCircuitSize n f s0 := Nat.find_spec hex
  have hs0_le : s0 ≤ k + 5 := Nat.find_min' hex hsize
  obtain ⟨C0, hfan0, hsz0, hev0⟩ := hs0_spec
  let C := normNot C0
  have hfan : FanInTwo C := normNot_fan hfan0
  have hnot : ∀ g ∈ C.gates, g.op = GateOp.not → g.inputs.length = 1 := normNot_not C0
  have hsz : C.size ≤ k + 5 := by rw [normNot_size]; omega
  have hev : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x := by
    intro x
    show ((normNot C0).wires (List.ofFn x)).getD C0.output false = f x
    rw [normNot_wires]
    exact hev0 x
  have hmin : ∀ D : Circuit, FanInTwo D → (∀ x : Fin n → Bool, D.eval (List.ofFn x) = f x) →
      C.size ≤ D.size := by
    intro D hD hDev
    have hle : s0 ≤ D.size := Nat.find_min' hex ⟨D, hD, le_rfl, hDev⟩
    rw [normNot_size]
    omega
  have hnonconst : ¬ ∃ c : Bool, ∀ x : Fin n → Bool, f x = c := pairFull_nonconst hn hpf
  have min_nonconst : ∀ q : Fin C.gates.length, ¬ ∃ c : Bool, ∀ x : Fin n → Bool, valE C (noneEnv n) (n + q.val) x = c := by
    intro q ⟨c, hc⟩
    rcases elimK C (noneEnv n) {q} hfan hnot (by intro q' hq'; rw [Finset.mem_singleton.1 hq']; exact Or.inl ⟨c, hc⟩) with ⟨c', hc'⟩ | ⟨D, hD, hDsz, hDev⟩
    · exact hnonconst ⟨c', fun x => by rw [← hev x, ← applyEnv_none x]; exact hc' x⟩
    · have h1 := hmin D hD (fun x => by rw [hDev x, applyEnv_none, hev x])
      simp only [Finset.card_singleton] at hDsz
      omega
  have min_no_copy : ∀ (q : Fin C.gates.length) (w : ℕ), w < n + q.val →
      ¬ ∀ x : Fin n → Bool, valE C (noneEnv n) (n + q.val) x = valE C (noneEnv n) w x := by
    intro q w hw hcopy
    rcases elimK C (noneEnv n) {q} hfan hnot (by intro q' hq'; rw [Finset.mem_singleton.1 hq']; exact Or.inr (Or.inr ⟨w, hw, hcopy⟩)) with ⟨c', hc'⟩ | ⟨D, hD, hDsz, hDev⟩
    · exact hnonconst ⟨c', fun x => by rw [← hev x, ← applyEnv_none x]; exact hc' x⟩
    · have h1 := hmin D hD (fun x => by rw [hDev x, applyEnv_none, hev x])
      simp only [Finset.card_singleton] at hDsz
      omega
  have min_no_dead : ∀ q : Fin C.gates.length, n + q.val ≠ C.output →
      ∃ m : Fin C.gates.length, q.val < m.val ∧ n + q.val ∈ (C.gates.get m).inputs := by
    intro q ho
    by_contra h
    push Not at h
    obtain ⟨D, hD, hDsz, hDev⟩ := elimDead C q hfan hnot ho h
    have h1 := hmin D hD (fun x => (hDev x).trans (hev x))
    omega
  have min_not_in : ∀ q : Fin C.gates.length, (C.gates.get q).op = GateOp.not →
      ∃ u : ℕ, (C.gates.get q).inputs = [u] ∧ u < n + q.val := by
    intro q hop
    have hlen1 := hnot (C.gates.get q) (List.get_mem _ _) hop
    obtain ⟨u, hu⟩ := List.length_eq_one_iff.1 hlen1
    by_cases hlt : u < n + q.val
    · exact ⟨u, hu, hlt⟩
    · exfalso
      apply min_nonconst q
      refine ⟨true, fun x => ?_⟩
      rw [valE_gate C (noneEnv n) q x, hop, hu]
      simp [hlt, GateOp.eval]
  have min_ao_in : ∀ q : Fin C.gates.length,
      (C.gates.get q).op = GateOp.and ∨ (C.gates.get q).op = GateOp.or →
      ∃ u v : ℕ, (C.gates.get q).inputs = [u, v] ∧ u < n + q.val ∧ v < n + q.val ∧ u ≠ v := by
    intro q hop
    have hlen := (hfan (C.gates.get q) (List.get_mem _ _)).2
    rcases hins : (C.gates.get q).inputs with _ | ⟨u, _ | ⟨v, _ | ⟨w, rest⟩⟩⟩
    · exfalso
      apply min_nonconst q
      refine ⟨(C.gates.get q).op.eval [], fun x => ?_⟩
      rw [valE_gate C (noneEnv n) q x, hins]
      rfl
    · exfalso
      by_cases hu : u < n + q.val
      · apply min_no_copy q u hu
        intro x
        rw [valE_gate C (noneEnv n) q x, hins]
        rcases hop with ho | ho <;> rw [ho] <;> simp [hu, GateOp.eval]
      · apply min_nonconst q
        refine ⟨false, fun x => ?_⟩
        rw [valE_gate C (noneEnv n) q x, hins]
        rcases hop with ho | ho <;> rw [ho] <;> simp [hu, GateOp.eval]
    · by_cases hu : u < n + q.val
      · by_cases hv : v < n + q.val
        · by_cases huv : u = v
          · exfalso
            subst huv
            apply min_no_copy q u hu
            intro x
            rw [valE_gate C (noneEnv n) q x, hins]
            rcases hop with ho | ho <;> rw [ho] <;> simp [hu, GateOp.eval]
          · exact ⟨u, v, rfl, hu, hv, huv⟩
        · exfalso
          rcases hop with ho | ho
          · apply min_nonconst q
            refine ⟨false, fun x => ?_⟩
            rw [valE_gate C (noneEnv n) q x, hins, ho]
            simp [hu, hv, GateOp.eval]
          · apply min_no_copy q u hu
            intro x
            rw [valE_gate C (noneEnv n) q x, hins, ho]
            simp [hu, hv, GateOp.eval]
      · exfalso
        by_cases hv : v < n + q.val
        · rcases hop with ho | ho
          · apply min_nonconst q
            refine ⟨false, fun x => ?_⟩
            rw [valE_gate C (noneEnv n) q x, hins, ho]
            simp [hu, hv, GateOp.eval]
          · apply min_no_copy q v hv
            intro x
            rw [valE_gate C (noneEnv n) q x, hins, ho]
            simp [hu, hv, GateOp.eval]
        · apply min_nonconst q
          refine ⟨false, fun x => ?_⟩
          rw [valE_gate C (noneEnv n) q x, hins]
          rcases hop with ho | ho <;> rw [ho] <;> simp [hu, hv, GateOp.eval]
    · rw [hins] at hlen
      simp at hlen
  have hex_ao : ∃ idx : ℕ, ∃ h : idx < C.gates.length, (C.gates.get ⟨idx, h⟩).op ≠ GateOp.not := by
    by_contra hall_not
    push Not at hall_not
    have hlit : ∀ w : ℕ, w < n + C.gates.length →
        ∃ (v : Fin n) (fl : Bool), ∀ x : Fin n → Bool, valE C (noneEnv n) w x = xor fl (x v) := by
      intro w
      induction w using Nat.strong_induction_on with
      | ind w ih =>
        intro hw
        by_cases hwn : w < n
        · refine ⟨⟨w, hwn⟩, false, fun x => ?_⟩
          rw [valE_input C (noneEnv n) w hwn x, applyEnv_none]
          simp
        · obtain ⟨q, rfl⟩ : ∃ q : Fin C.gates.length, w = n + q.val := ⟨⟨w - n, by omega⟩, by dsimp; omega⟩
          have hop := hall_not q.val q.isLt
          obtain ⟨u, hu, hult⟩ := min_not_in q hop
          obtain ⟨v, fl, hv⟩ := ih u hult (by omega)
          refine ⟨v, !fl, fun x => ?_⟩
          rw [valE_gate C (noneEnv n) q x, hop, hu]
          simp only [List.map_cons, List.map_nil, hult, ite_true, GateOp.eval, List.headD_cons, hv x]
          cases fl <;> cases x v <;> rfl
    by_cases ho : C.output < n + C.gates.length
    · obtain ⟨v, fl, hv⟩ := hlit C.output ho
      let v2 : Fin n := if v.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hvne : v ≠ v2 := by
        intro e
        unfold v2 at e
        by_cases h0 : v.val = 0
        · simp only [h0, ite_true] at e
          have := congrArg Fin.val e
          simp at this
          omega
        · simp only [h0, ite_false] at e
          have := congrArg Fin.val e
          simp at this
          exact h0 this
      have heq_f : ∀ x : Fin n → Bool, f x = xor fl (x v) := by
        intro x
        rw [← hev x]
        have hx := hv x
        unfold valE at hx
        rw [applyEnv_none] at hx
        exact hx
      rcases lt_or_gt_of_ne hvne with hlt | hgt
      · have h := hpf v v2 hlt false false false true (by
          funext x
          rw [heq_f, heq_f, Function.update_of_ne hvne, Function.update_of_ne hvne])
        exact Bool.noConfusion h.2
      · have h := hpf v2 v hgt false false true false (by
          funext x
          rw [heq_f, heq_f, Function.update_self, Function.update_self])
        exact Bool.noConfusion h.1
    · apply hnonconst
      refine ⟨false, fun x => ?_⟩
      rw [← hev x]
      have hge := valE_ge C (noneEnv n) C.output (by omega) x
      unfold valE at hge
      rw [applyEnv_none] at hge
      exact hge
  let q0_idx := Nat.find hex_ao
  have hq0_spec := Nat.find_spec hex_ao
  obtain ⟨hq0_lt, hq0_ne⟩ := hq0_spec
  let q0 : Fin C.gates.length := ⟨q0_idx, hq0_lt⟩
  have hq0_first : ∀ q : Fin C.gates.length, q.val < q0.val → (C.gates.get q).op = GateOp.not := by
    intro q hq
    by_contra hne
    exact Nat.find_min hex_ao hq ⟨q.isLt, hne⟩
  have hq0_ao : (C.gates.get q0).op = GateOp.and ∨ (C.gates.get q0).op = GateOp.or := by
    have hop := (hfan (C.gates.get q0) (List.get_mem _ _)).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hq0_ne
  have hpre : ∀ w : ℕ, w < n + q0.val →
      ∃ (v : Fin n) (fl : Bool),
        (∀ x : Fin n → Bool, valE C (noneEnv n) w x = xor fl (x v)) ∧
        (∀ (i j : Fin n), (v = i ∨ v = j) → (wsWires n C i j).getD w false = true) := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw
      by_cases hwn : w < n
      · refine ⟨⟨w, hwn⟩, false, fun x => ?_, fun i j hij => ?_⟩
        · rw [valE_input C (noneEnv n) w hwn x, applyEnv_none]
          simp
        · rw [wsWires_input C i j w hwn]
          simp only [decide_eq_true_eq]
          rcases hij with h | h <;> [left; right] <;> exact congrArg Fin.val h
      · obtain ⟨q, rfl⟩ : ∃ q : Fin C.gates.length, w = n + q.val := ⟨⟨w - n, by omega⟩, by dsimp; omega⟩
        have hqlt : q.val < q0.val := by omega
        have hop := hq0_first q hqlt
        obtain ⟨u, hu, hult⟩ := min_not_in q hop
        obtain ⟨v, fl, hv, hws⟩ := ih u hult (by omega)
        refine ⟨v, !fl, fun x => ?_, fun i j hij => ?_⟩
        · rw [valE_gate C (noneEnv n) q x, hop, hu]
          simp only [List.map_cons, List.map_nil, hult, ite_true, GateOp.eval, List.headD_cons, hv x]
          cases fl <;> cases x v <;> rfl
        · rw [wsWires_gate C i j q, hu]
          simp only [List.all_cons, List.all_nil, Bool.and_true, hult, ite_true]
          exact hws i j hij
  obtain ⟨w1, w2, hq0_in, hw1, hw2, hw12⟩ := min_ao_in q0 hq0_ao
  obtain ⟨v1, fl1, hv1, hws1⟩ := hpre w1 hw1
  obtain ⟨v2, fl2, hv2, hws2⟩ := hpre w2 hw2
  have hv12 : v1 ≠ v2 := by
    intro e
    subst e
    rcases hq0_ao with ho | ho
    · by_cases hfl : fl1 = fl2
      · subst hfl
        apply min_no_copy q0 w1 hw1
        intro x
        rw [valE_gate C (noneEnv n) q0 x, hq0_in, ho]
        simp only [List.map_cons, List.map_nil, hw1, hw2, ite_true, eval_and2, hv1 x, hv2 x, Bool.and_self]
      · apply min_nonconst q0
        refine ⟨false, fun x => ?_⟩
        rw [valE_gate C (noneEnv n) q0 x, hq0_in, ho]
        simp only [List.map_cons, List.map_nil, hw1, hw2, ite_true, eval_and2, hv1 x, hv2 x]
        cases fl1 <;> cases fl2 <;> cases x v1 <;> first | exact absurd rfl hfl | rfl
    · by_cases hfl : fl1 = fl2
      · subst hfl
        apply min_no_copy q0 w1 hw1
        intro x
        rw [valE_gate C (noneEnv n) q0 x, hq0_in, ho]
        simp only [List.map_cons, List.map_nil, hw1, hw2, ite_true, eval_or2, hv1 x, hv2 x, Bool.or_self]
      · apply min_nonconst q0
        refine ⟨true, fun x => ?_⟩
        rw [valE_gate C (noneEnv n) q0 x, hq0_in, ho]
        simp only [List.map_cons, List.map_nil, hw1, hw2, ite_true, eval_or2, hv1 x, hv2 x]
        cases fl1 <;> cases fl2 <;> cases x v1 <;> first | exact absurd rfl hfl | rfl
  let i : Fin n := if v1 < v2 then v1 else v2
  let j : Fin n := if v1 < v2 then v2 else v1
  have hij : i < j := by
    unfold i j
    rcases lt_or_gt_of_ne hv12 with h | h
    · simp [h]
    · have h' : ¬ (v1 < v2) := not_lt_of_gt h
      simp [h', h]
  have hv1_mem : v1 = i ∨ v1 = j := by
    unfold i j
    by_cases h : v1 < v2 <;> simp [h]
  have hv2_mem : v2 = i ∨ v2 = j := by
    unfold i j
    by_cases h : v1 < v2 <;> simp [h]
  have hq0_ws : (wsWires n C i j).getD (n + q0.val) false = true := by
    rw [wsWires_gate C i j q0, hq0_in]
    simp only [List.all_cons, List.all_nil, Bool.and_true, hw1, hw2, ite_true,
      hws1 i j hv1_mem, hws2 i j hv2_mem]
  let S : Finset (Fin C.gates.length) :=
    Finset.univ.filter (fun q => (wsWires n C i j).getD (n + q.val) false = true)
  let E : Finset (Fin C.gates.length) :=
    Finset.univ.filter (fun q => (wsWires n C i j).getD (n + q.val) false = false ∧
      (C.gates.get q).inputs.any (fun u => decide (u < n + q.val) && (wsWires n C i j).getD u false))
  have hq0S : q0 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hq0_ws⟩
  have hdisjSE : Disjoint S E := by
    rw [Finset.disjoint_left]
    intro q hqS hqE
    simp only [S, E, Finset.mem_filter, Finset.mem_univ, true_and] at hqS hqE
    rw [hqS] at hqE
    exact Bool.noConfusion hqE.1
  let phi (w : ℕ) (a b : Bool) : Bool := valE C (pairEnv i j a b) w (fun _ => false)
  have hphi_eq : ∀ w, (wsWires n C i j).getD w false = true →
      ∀ a b x, valE C (pairEnv i j a b) w x = phi w a b :=
    fun w hw a b x => wsWires_const C i j a b w hw x
  have hE_ao : ∀ q ∈ E, ((C.gates.get q).op = GateOp.and ∨ (C.gates.get q).op = GateOp.or) ∧
      ∃ u v : ℕ, ((C.gates.get q).inputs = [u, v] ∨ (C.gates.get q).inputs = [v, u]) ∧
        u < n + q.val ∧ v < n + q.val ∧
        (wsWires n C i j).getD u false = true ∧ (wsWires n C i j).getD v false = false := by
    intro q hqE
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hqE
    obtain ⟨hwsF, hany⟩ := hqE
    have hop := (hfan (C.gates.get q) (List.get_mem _ _)).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have hao : (C.gates.get q).op = GateOp.and ∨ (C.gates.get q).op = GateOp.or := by
      rcases hop with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        obtain ⟨u, hu, hult⟩ := min_not_in q h
        rw [hu] at hany
        simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at hany
        rw [wsWires_gate C i j q, hu] at hwsF
        simp only [List.all_cons, List.all_nil, Bool.and_true, hult, ite_true, hany.2] at hwsF
        exact Bool.noConfusion hwsF
    refine ⟨hao, ?_⟩
    obtain ⟨u1, u2, hins, hu1, hu2, _⟩ := min_ao_in q hao
    rw [hins] at hany
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hany
    rw [wsWires_gate C i j q, hins] at hwsF
    simp only [List.all_cons, List.all_nil, Bool.and_true, hu1, hu2, ite_true, Bool.and_eq_false_iff] at hwsF
    rcases hany with ⟨_, h1⟩ | ⟨_, h2⟩
    · rcases hwsF with h1f | h2f
      · rw [h1] at h1f; exact Bool.noConfusion h1f
      · exact ⟨u1, u2, Or.inl hins, hu1, hu2, h1, h2f⟩
    · rcases hwsF with h1f | h2f
      · exact ⟨u2, u1, Or.inr hins, hu2, hu1, h2, h1f⟩
      · rw [h2] at h2f; exact Bool.noConfusion h2f
  have hout_not_ws : (wsWires n C i j).getD C.output false = false := by
    by_contra hne
    have htrue : (wsWires n C i j).getD C.output false = true := by
      cases h : (wsWires n C i j).getD C.output false
      · exact absurd h hne
      · rfl
    have hcof : ∀ a b x, f (Function.update (Function.update x i a) j b) = phi C.output a b := by
      intro a b x
      rw [← hev, ← applyEnv_pair]
      exact hphi_eq C.output htrue a b x
    have hpig : ∃ (a1 b1 a2 b2 : Bool), (a1 ≠ a2 ∨ b1 ≠ b2) ∧ phi C.output a1 b1 = phi C.output a2 b2 := by
      have h : ∀ (x00 x01 x10 x11 : Bool),
          ∃ (a1 b1 a2 b2 : Bool), (a1 ≠ a2 ∨ b1 ≠ b2) ∧
          (match a1, b1 with | false, false => x00 | false, true => x01 | true, false => x10 | true, true => x11) =
          (match a2, b2 with | false, false => x00 | false, true => x01 | true, false => x10 | true, true => x11) := by
        decide
      obtain ⟨a1, b1, a2, b2, hne2, heq2⟩ := h (phi C.output false false) (phi C.output false true) (phi C.output true false) (phi C.output true true)
      refine ⟨a1, b1, a2, b2, hne2, ?_⟩
      cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> exact heq2
    obtain ⟨a1, b1, a2, b2, hne2, heq2⟩ := hpig
    have heq_fn := hpf i j hij a1 b1 a2 b2 (by funext x; rw [hcof, hcof, heq2])
    rcases hne2 with h1 | h2
    · exact h1 heq_fn.1
    · exact h2 heq_fn.2
  have hbdry_inj : ∀ (a1 b1 a2 b2 : Bool),
      (∀ q ∈ E, ∀ u ∈ (C.gates.get q).inputs, u < n + q.val →
        (wsWires n C i j).getD u false = true → phi u a1 b1 = phi u a2 b2) →
      a1 = a2 ∧ b1 = b2 := by
    intro a1 b1 a2 b2 hEeq
    have hagree : ∀ w : ℕ, (wsWires n C i j).getD w false = false →
        ∀ x : Fin n → Bool, valE C (pairEnv i j a1 b1) w x = valE C (pairEnv i j a2 b2) w x := by
      intro w
      induction w using Nat.strong_induction_on with
      | ind w ih =>
        intro hwF x
        by_cases hwn : w < n
        · rw [wsWires_input C i j w hwn] at hwF
          simp only [decide_eq_false_iff_not, not_or] at hwF
          rw [valE_input C (pairEnv i j a1 b1) w hwn x, valE_input C (pairEnv i j a2 b2) w hwn x]
          unfold applyEnv pairEnv
          have h1 : (⟨w, hwn⟩ : Fin n) ≠ i := fun e => hwF.1 (congrArg Fin.val e)
          have h2 : (⟨w, hwn⟩ : Fin n) ≠ j := fun e => hwF.2 (congrArg Fin.val e)
          simp [h1, h2]
        · by_cases hwg : w < n + C.gates.length
          · obtain ⟨q, rfl⟩ : ∃ q : Fin C.gates.length, w = n + q.val := ⟨⟨w - n, by omega⟩, by dsimp; omega⟩
            rw [valE_gate C (pairEnv i j a1 b1) q x, valE_gate C (pairEnv i j a2 b2) q x]
            congr 1
            apply List.map_congr_left
            intro u hu
            by_cases hlt : u < n + q.val
            · simp only [hlt, ite_true]
              cases huws : (wsWires n C i j).getD u false with
              | false => exact ih u hlt huws x
              | true =>
                have hqE : q ∈ E := by
                  simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
                  refine ⟨hwF, List.any_eq_true.2 ⟨u, hu, ?_⟩⟩
                  simp only [Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨hlt, huws⟩
                rw [hphi_eq u huws a1 b1 x, hphi_eq u huws a2 b2 x]
                exact hEeq q hqE u hu hlt huws
            · simp only [hlt, ite_false]
          · rw [valE_ge C (pairEnv i j a1 b1) w (by omega) x, valE_ge C (pairEnv i j a2 b2) w (by omega) x]
    apply hpf i j hij a1 b1 a2 b2
    funext x
    rw [← hev, ← hev, ← applyEnv_pair, ← applyEnv_pair]
    exact hagree C.output hout_not_ws x
  let uOf (q : Fin C.gates.length) : ℕ :=
    if h : q ∈ E then (hE_ao q h).2.choose else 0
  have huOf_spec : ∀ q (hq : q ∈ E),
      uOf q ∈ (C.gates.get q).inputs ∧ uOf q < n + q.val ∧ (wsWires n C i j).getD (uOf q) false = true ∧
      ∀ u ∈ (C.gates.get q).inputs, u < n + q.val → (wsWires n C i j).getD u false = true → u = uOf q := by
    intro q hq
    have hch := (hE_ao q hq).2.choose_spec
    obtain ⟨v, hins, hu, hv, hwsU, hwsV⟩ := hch
    dsimp only [uOf]
    simp only [hq, dite_true]
    refine ⟨?_, hu, hwsU, ?_⟩
    · have hmem : ∀ {l : List ℕ} {a b : ℕ}, (l = [a, b] ∨ l = [b, a]) → a ∈ l := by
        intro l a b h; rcases h with rfl | rfl <;> simp
      exact hmem hins
    · intro u huin _ huws
      rcases hins with h1 | h1 <;> rw [h1] at huin <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at huin
      · rcases huin with rfl | rfl
        · rfl
        · rw [hwsV] at huws; exact Bool.noConfusion huws
      · rcases huin with rfl | rfl
        · rw [hwsV] at huws; exact Bool.noConfusion huws
        · rfl
  have hE_inj : ∀ a1 b1 a2 b2 : Bool,
      (∀ q ∈ E, phi (uOf q) a1 b1 = phi (uOf q) a2 b2) → a1 = a2 ∧ b1 = b2 := by
    intro a1 b1 a2 b2 h
    apply hbdry_inj a1 b1 a2 b2
    intro q hq u hu hlt huws
    have heq := (huOf_spec q hq).2.2.2 u hu hlt huws
    rw [heq]
    exact h q hq
  have hSE_elim : ∀ (a b : Bool) (q : Fin C.gates.length), q ∈ S ∪ E →
      (∃ c : Bool, ∀ x : Fin n → Bool, valE C (pairEnv i j a b) (n + q.val) x = c) ∨
      (∃ w ∈ (C.gates.get q).inputs, ∃ c : Bool, ∀ x : Fin n → Bool, valE C (pairEnv i j a b) w x = c) ∨
      (∃ w : ℕ, w < n + q.val ∧ ∀ x : Fin n → Bool, valE C (pairEnv i j a b) (n + q.val) x = valE C (pairEnv i j a b) w x) := by
    intro a b q hq
    rcases Finset.mem_union.1 hq with hqS | hqE
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hqS
      exact Or.inl ⟨phi (n + q.val) a b, hphi_eq (n + q.val) hqS a b⟩
    · obtain ⟨huin, _, huws, _⟩ := huOf_spec q hqE
      exact Or.inr (Or.inl ⟨uOf q, huin, phi (uOf q) a b, hphi_eq (uOf q) huws a b⟩)
  have hE_ge2 : 2 ≤ E.card := by
    by_contra hlt
    have hle1 : E.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle1 with h0 | h1
    · have hempty : E = ∅ := Finset.card_eq_zero.1 h0
      have h := hE_inj false false false true (by intro q hq; rw [hempty] at hq; simp at hq)
      exact Bool.noConfusion h.2
    · obtain ⟨e, hEeq⟩ := Finset.card_eq_one.1 h1
      have h : ∀ (x00 x01 x10 x11 : Bool),
          ∃ (a1 b1 a2 b2 : Bool), (a1 ≠ a2 ∨ b1 ≠ b2) ∧
          (match a1, b1 with | false, false => x00 | false, true => x01 | true, false => x10 | true, true => x11) =
          (match a2, b2 with | false, false => x00 | false, true => x01 | true, false => x10 | true, true => x11) := by
        decide
      obtain ⟨a1, b1, a2, b2, hne, heq⟩ := h (phi (uOf e) false false) (phi (uOf e) false true) (phi (uOf e) true false) (phi (uOf e) true true)
      have hcol := hE_inj a1 b1 a2 b2 (by
        intro q hq
        rw [hEeq] at hq
        rw [Finset.mem_singleton.1 hq]
        cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> exact heq)
      rcases hne with h1 | h2
      · exact h1 hcol.1
      · exact h2 hcol.2
  have hS_ge1 : 1 ≤ S.card := Finset.one_le_card.2 ⟨q0, hq0S⟩
  have h_apply_K : ∀ (a b : Bool) (K : Finset (Fin C.gates.length)),
      5 ≤ K.card →
      (∀ q ∈ K,
        (∃ c : Bool, ∀ x : Fin n → Bool, valE C (pairEnv i j a b) (n + q.val) x = c) ∨
        (∃ w ∈ (C.gates.get q).inputs, ∃ c : Bool, ∀ x : Fin n → Bool, valE C (pairEnv i j a b) w x = c) ∨
        (∃ w : ℕ, w < n + q.val ∧ ∀ x : Fin n → Bool, valE C (pairEnv i j a b) (n + q.val) x = valE C (pairEnv i j a b) w x)) →
      HasCircuitSize n (fun x : Fin n → Bool => f (Function.update (Function.update x i a) j b)) k := by
    intro a b K hK5 hKcond
    rcases elimK C (pairEnv i j a b) K hfan hnot hKcond with ⟨c, hc⟩ | ⟨D, hD, hDsz, hDev⟩
    · have hEq : (fun x : Fin n → Bool => f (Function.update (Function.update x i a) j b)) = fun _ => c := by
        funext x
        rw [← hev, ← applyEnv_pair]
        exact hc x
      rw [hEq]
      exact hasCircuitSize_const n c k hk
    · refine ⟨D, hD, by omega, fun x => ?_⟩
      rw [hDev x, applyEnv_pair, hev]
  refine ⟨i, j, hij, ?_⟩
  by_cases hSE5 : 5 ≤ S.card + E.card
  · refine ⟨false, false, fun a b _ => h_apply_K a b (S ∪ E) ?_ (hSE_elim a b)⟩
    rw [Finset.card_union_of_disjoint hdisjSE]
    exact hSE5
  · have hSE4 : S.card + E.card ≤ 4 := by omega
    by_cases hE2 : E.card = 2
    · exfalso
      obtain ⟨e1, e2, he12, hEeq⟩ := Finset.card_eq_two.1 hE2
      have hbal_E : ∀ q ∈ E, isBal (phi (uOf q)) = true := by
        have hbal12 := bal_of_inj2 (phi (uOf e1)) (phi (uOf e2)) (by
          intro a1 b1 a2 b2 h1 h2
          apply hE_inj a1 b1 a2 b2
          intro q hq
          rw [hEeq] at hq
          rcases Finset.mem_insert.1 hq with rfl | hq2
          · exact h1
          · rw [Finset.mem_singleton.1 hq2]; exact h2)
        intro q hq
        rw [hEeq] at hq
        rcases Finset.mem_insert.1 hq with rfl | hq2
        · exact hbal12.1
        · rw [Finset.mem_singleton.1 hq2]; exact hbal12.2
      have hq0_not_bal : isBal (phi (n + q0.val)) = false := by
        have hphi_q0 : ∀ a b, phi (n + q0.val) a b =
            (C.gates.get q0).op.eval [xor fl1 (applyEnv (pairEnv i j a b) (fun _ => false) v1),
                                      xor fl2 (applyEnv (pairEnv i j a b) (fun _ => false) v2)] := by
          intro a b
          change valE C (pairEnv i j a b) (n + q0.val) (fun _ => false) = _
          rw [valE_gate C (pairEnv i j a b) q0, hq0_in]
          simp only [List.map_cons, List.map_nil, hw1, hw2, ite_true]
          have h1 : valE C (pairEnv i j a b) w1 (fun _ => false) =
              xor fl1 (applyEnv (pairEnv i j a b) (fun _ => false) v1) := by
            have := hv1 (applyEnv (pairEnv i j a b) (fun _ => false))
            unfold valE at this ⊢
            rw [applyEnv_none] at this
            exact this
          have h2 : valE C (pairEnv i j a b) w2 (fun _ => false) =
              xor fl2 (applyEnv (pairEnv i j a b) (fun _ => false) v2) := by
            have := hv2 (applyEnv (pairEnv i j a b) (fun _ => false))
            unfold valE at this ⊢
            rw [applyEnv_none] at this
            exact this
          rw [h1, h2]
        have hfn : phi (n + q0.val) = (fun a b => (C.gates.get q0).op.eval
            [xor fl1 (if v1 < v2 then a else b), xor fl2 (if v1 < v2 then b else a)]) := by
          funext a b
          rw [hphi_q0 a b]
          unfold applyEnv pairEnv i j
          by_cases hlt : v1 < v2
          · have hne : v1 ≠ v2 := ne_of_lt hlt
            simp [hlt, hne]
          · have hgt : v2 < v1 := lt_of_le_of_ne (le_of_not_gt hlt) hv12.symm
            have hne : v2 ≠ v1 := ne_of_lt hgt
            simp [hlt, hne]
        rw [hfn]
        by_cases hlt : v1 < v2
        · simp only [hlt, ite_true]
          exact not_bal_and_or _ hq0_ao fl1 fl2
        · simp only [hlt, ite_false]
          exact not_bal_and_or_swap _ hq0_ao fl2 fl1
      have hnot_read_by_E : ∀ q : Fin C.gates.length, q ∈ S → isBal (phi (n + q.val)) = false →
          ∀ m ∈ E, n + q.val ∉ (C.gates.get m).inputs := by
        intro q hqS hnb m hmE hin
        have hwsQ : (wsWires n C i j).getD (n + q.val) false = true := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hqS; exact hqS
        have hlt_qm : n + q.val < n + m.val := by
          by_contra hge
          obtain ⟨hao, u, v, hins, hu, hv, _, _⟩ := hE_ao m hmE
          rcases hins with h1 | h1 <;> rw [h1] at hin <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hin <;> omega
        have heq := (huOf_spec m hmE).2.2.2 (n + q.val) hin hlt_qm hwsQ
        have hb := hbal_E m hmE
        rw [← heq, hnb] at hb
        exact Bool.noConfusion hb
      have hnot_read_outside : ∀ q : Fin C.gates.length, q ∈ S →
          ∀ m : Fin C.gates.length, m ∉ S → m ∉ E → q.val < m.val → n + q.val ∉ (C.gates.get m).inputs := by
        intro q hqS m hmS hmE hlt hin
        have hwsQ : (wsWires n C i j).getD (n + q.val) false = true := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hqS; exact hqS
        have hwsM : (wsWires n C i j).getD (n + m.val) false = false := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmS
          cases h : (wsWires n C i j).getD (n + m.val) false
          · rfl
          · exact absurd h hmS
        apply hmE
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hwsM, List.any_eq_true.2 ⟨n + q.val, hin, ?_⟩⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, hwsQ⟩
      have hS_le2 : S.card ≤ 2 := by omega
      by_cases hS1 : S.card = 1
      · have hSeq : S = {q0} := Finset.eq_singleton_iff_unique_mem.2 ⟨hq0S, fun q hq => by
          obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hS1
          rw [ha] at hq hq0S
          rw [Finset.mem_singleton.1 hq, Finset.mem_singleton.1 hq0S]⟩
        have ho0 : n + q0.val ≠ C.output := by
          intro e; rw [← e, hq0_ws] at hout_not_ws; exact Bool.noConfusion hout_not_ws
        obtain ⟨m, hlt, hin⟩ := min_no_dead q0 ho0
        by_cases hmS : m ∈ S
        · rw [hSeq, Finset.mem_singleton] at hmS; subst hmS; omega
        · by_cases hmE : m ∈ E
          · exact hnot_read_by_E q0 hq0S hq0_not_bal m hmE hin
          · exact hnot_read_outside q0 hq0S m hmS hmE hlt hin
      · have hS2 : S.card = 2 := by omega
        obtain ⟨q1, hq1S, hq1_ne⟩ : ∃ q1 ∈ S, q1 ≠ q0 := by
          have hcard : (S.erase q0).card = 1 := by rw [Finset.card_erase_of_mem hq0S]; omega
          obtain ⟨q1, hq1⟩ := Finset.card_eq_one.1 hcard
          have hmem : q1 ∈ S.erase q0 := by rw [hq1]; exact Finset.mem_singleton_self q1
          exact ⟨q1, Finset.mem_of_mem_erase hmem, Finset.ne_of_mem_erase hmem⟩
        have hSeq : S = {q0, q1} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            rw [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hq0S
            · exact hq1S
          · rw [hS2, Finset.card_pair hq1_ne.symm]
        rcases lt_or_gt_of_ne hq1_ne with h1lt0 | h0lt1
        · have ho0 : n + q0.val ≠ C.output := by
            intro e; rw [← e, hq0_ws] at hout_not_ws; exact Bool.noConfusion hout_not_ws
          obtain ⟨m, hlt, hin⟩ := min_no_dead q0 ho0
          by_cases hmS : m ∈ S
          · rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at hmS
            rcases hmS with rfl | rfl
            · omega
            · exact absurd hlt (not_lt_of_gt h1lt0)
          · by_cases hmE : m ∈ E
            · exact hnot_read_by_E q0 hq0S hq0_not_bal m hmE hin
            · exact hnot_read_outside q0 hq0S m hmS hmE hlt hin
        · have hno_lt_q0 : ∀ w : ℕ, w < n + q0.val → (wsWires n C i j).getD w false = true →
              w = i.val ∨ w = j.val := by
            intro w hw hwsW
            by_cases hwn : w < n
            · rw [wsWires_input C i j w hwn] at hwsW
              simpa using hwsW
            · exfalso
              let qw : Fin C.gates.length := ⟨w - n, by omega⟩
              have hqwS : qw ∈ S := by
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, qw]
                have heq : n + (w - n) = w := by omega
                rw [heq]; exact hwsW
              rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at hqwS
              rcases hqwS with h | h
              · have := congrArg Fin.val h; simp [qw] at this; omega
              · have := congrArg Fin.val h; simp [qw] at this; exact absurd (show q0.val < q1.val from h0lt1) (by omega)
          have hw1_ij : w1 = i.val ∨ w1 = j.val := hno_lt_q0 w1 hw1 (hws1 i j hv1_mem)
          have hw2_ij : w2 = i.val ∨ w2 = j.val := hno_lt_q0 w2 hw2 (hws2 i j hv2_mem)
          have hq0_eval_ij : ∀ x : Fin n → Bool,
              valE C (noneEnv n) (n + q0.val) x = (C.gates.get q0).op.eval [x i, x j] := by
            intro x
            rw [valE_gate C (noneEnv n) q0 x, hq0_in]
            simp only [List.map_cons, List.map_nil, hw1, hw2, ite_true]
            rcases hw1_ij with h1 | h1 <;> rcases hw2_ij with h2 | h2
            · exact absurd (h1.trans h2.symm) hw12
            · rw [h1, h2, valE_input C (noneEnv n) i.val i.isLt x, valE_input C (noneEnv n) j.val j.isLt x, applyEnv_none]
            · rw [h1, h2, valE_input C (noneEnv n) j.val j.isLt x, valE_input C (noneEnv n) i.val i.isLt x, applyEnv_none]
              rcases hq0_ao with ho | ho <;> rw [ho] <;> simp [GateOp.eval, Bool.and_comm, Bool.or_comm]
            · exact absurd (h1.trans h2.symm) hw12
          have hq1_ws : (wsWires n C i j).getD (n + q1.val) false = true := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq1S; exact hq1S
          have hws_lt_q1 : ∀ u : ℕ, u < n + q1.val → (wsWires n C i j).getD u false = true →
              u = i.val ∨ u = j.val ∨ u = n + q0.val := by
            intro u hu huws
            by_cases hun : u < n
            · rw [wsWires_input C i j u hun] at huws
              simp only [decide_eq_true_eq] at huws
              rcases huws with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
            · let qu : Fin C.gates.length := ⟨u - n, by omega⟩
              have hquS : qu ∈ S := by
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, qu]
                have heq : n + (u - n) = u := by omega
                rw [heq]; exact huws
              rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at hquS
              rcases hquS with h | h
              · have := congrArg Fin.val h; simp [qu] at this; exact Or.inr (Or.inr (by omega))
              · have := congrArg Fin.val h; simp [qu] at this; omega
          have hq1_dead : isBal (phi (n + q1.val)) = false → False := by
            intro hnb1
            have ho1 : n + q1.val ≠ C.output := by
              intro e; rw [← e, hq1_ws] at hout_not_ws; exact Bool.noConfusion hout_not_ws
            obtain ⟨m, hlt, hin⟩ := min_no_dead q1 ho1
            by_cases hmS : m ∈ S
            · rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at hmS
              rcases hmS with rfl | rfl
              · exact absurd hlt (not_lt_of_gt h0lt1)
              · omega
            · by_cases hmE : m ∈ E
              · exact hnot_read_by_E q1 hq1S hnb1 m hmE hin
              · exact hnot_read_outside q1 hq1S m hmS hmE hlt hin
          have hop1 := (hfan (C.gates.get q1) (List.get_mem _ _)).1
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop1
          rcases hop1 with ho1 | ho1 | ho1
          · have hq1_ao : (C.gates.get q1).op = GateOp.and ∨ (C.gates.get q1).op = GateOp.or := Or.inl ho1
            obtain ⟨u1, u2, hins1, hu1, hu2, hu12⟩ := min_ao_in q1 hq1_ao
            rw [wsWires_gate C i j q1, hins1] at hq1_ws
            simp only [List.all_cons, List.all_nil, Bool.and_true, hu1, hu2, ite_true, Bool.and_eq_true] at hq1_ws
            have h1 := hws_lt_q1 u1 hu1 hq1_ws.1
            have h2 := hws_lt_q1 u2 hu2 hq1_ws.2
            rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
            · exact hu12 rfl
            · apply hq1_dead
              have hfn : phi (n + q1.val) = fun a b => GateOp.and.eval [xor false a, xor false b] := by
                funext a b
                change valE C (pairEnv i j a b) (n + q1.val) (fun _ => false) = _
                rw [valE_gate C (pairEnv i j a b) q1, hins1, ho1]
                simp only [List.map_cons, List.map_nil, hu1, hu2, ite_true, valE_input C _ i.val i.isLt, valE_input C _ j.val j.isLt]
                have hne : i ≠ j := ne_of_lt hij
                simp [applyEnv, pairEnv, hne]
              rw [hfn]; exact not_bal_and_or GateOp.and (Or.inl rfl) false false
            · rcases absorb_and_or GateOp.and (C.gates.get q0).op (Or.inl rfl) hq0_ao with ha | hq
              · exact min_no_copy q1 i.val hu1 (fun x => by
                  rw [valE_gate C (noneEnv n) q1 x, hins1, ho1]
                  simp only [List.map_cons, List.map_nil, hu1, hu2, ite_true, valE_input C _ i.val i.isLt, applyEnv_none, hq0_eval_ij x]
                  exact ha (x i) (x j))
              · exact min_no_copy q1 (n + q0.val) hu2 (fun x => by
                  rw [valE_gate C (noneEnv n) q1 x, hins1, ho1]
                  simp only [List.map_cons, List.map_nil, hu1, hu2, ite_true, valE_input C _ i.val i.isLt, applyEnv_none, hq0_eval_ij x]
                  exact hq (x i) (x j))
            · apply hq1_dead
              have hfn : phi (n + q1.val) = fun a b => GateOp.and.eval [xor false b, xor false a] := by
                funext a b
                change valE C (pairEnv i j a b) (n + q1.val) (fun _ => false) = _
                rw [valE_gate C (pairEnv i j a b) q1, hins1, ho1]
                simp only [List.map_cons, List.map_nil, hu1, hu2, ite_true, valE_input C _ i.val i.isLt, valE_input C _ j.val j.isLt]
                have hne : i ≠ j := ne_of_lt hij
                simp [applyEnv, pairEnv, hne]
              rw [hfn]; exact not_bal_and_or_swap GateOp.and (Or.inl rfl) false false
            · exact hu12 rfl
            · rcases absorb_and_or GateOp.and (C.gates.get q0).op (Or.inl rfl) hq0_ao with ha | hq
              · exact min_no_copy q1 j.val hu1 (fun x => by
                  rw [valE_gate C (noneEnv n) q1 x, hins1, ho1]
                  simp only [List.map_cons, List.map_nil, hu1, hu2, ite_true, valE_input C _ j.val j.isLt, applyEnv_none, hq0_eval_ij x]
                  have hcomm : (C.gates.get q0).op.eval [x i, x j] = (C.gates.get q0).op.eval [x j, x i] := by
                    rcases hq0_ao with h | h <;> rw [h] <;> simp [GateOp.eval, Bool.and_comm, Bool.or_comm]
                  rw [hcomm]; exact ha (x j) (x i))
              · exact min_no_copy q1 (n + q0.val) hu2 (fun x => by
                  rw [valE_gate C (noneEnv n) q1 x, hins1, ho1]
                  simp only [List.map_cons, List.map_nil, hu1, hu2, ite_true, valE_input C _ j.val j.isLt, applyEnv_none, hq0_eval_ij x]
                  have hcomm : (C.gates.get q0).op.eval [x i, x j] = (C.gates.get q0).op.eval [x j, x i] := by
                    rcases hq0_ao with h | h <;> rw [h] <;> simp [GateOp.eval, Bool.and_comm, Bool.or_comm]
                  rw [hcomm]; exact hq (x j) (x i))
            · rcases absorb_and_or GateOp.and (C.gates.get q0).op (Or.inl rfl) hq0_ao with ha | hq
              · exact min_no_copy q1 i.val hu2 (fun x => by
                  rw [valE_gate C (noneEnv n) q1 x, hins1, ho1]
                  simp only [List.map_cons, List.map_nil, hu1, hu2, ite_true, valE_input C _ i.val i.isLt, applyEnv_none, hq0_eval_ij x, eval_and2, Bool.and_comm]
                  rw [← eval_and2]; exact ha (x i) (x j))
              · exact min_no_copy q1 (n + q0.val) hu1 (fun x => by
                  rw [valE_gate C (noneEnv n) q1 x, hins1, ho1]
                  simp only [List.map_cons, List.map_nil, hu1, hu2, ite_true, valE_input C _ i.val i.isLt, applyEnv_none, hq0_eval_ij x, eval_and2, Bool.and_comm]
                  rw [← eval_and2]; exact hq (x i) (x j))
            · rcases absorb_and_or GateOp.and (C.gates.get q0).op (Or.inl rfl) hq0_ao with ha | hq
              · exact min_no_copy q1 j.val hu2 (fun x => by
                  rw [valE_gate C (noneEnv n) q1 x, hins1, ho1]
                  simp only [List.map_cons, List.map_nil, hu1, hu2, ite_true, valE_input C _ j.val j.isLt, applyEnv_none, hq0_eval_ij x, eval_and2, Bool.and_comm]
                  have hcomm : (C.gates.get q0).op.eval [x i, x j] = (C.gates.get q0).op.eval [x j, x i] := by
                    rcases hq0_ao with h | h <;> rw [h] <;> simp [GateOp.eval, Bool.and_comm, Bool.or_comm]
                  rw [hcomm, ← eval_and2]; exact ha (x j) (x i))
              · exact min_no_copy q1 (n + q0.val) hu1 (fun x => by
                  rw [valE_gate C (noneEnv n) q1 x, hins1, ho1]
                  simp only [List.map_cons, List.map_nil, hu1, hu2, ite_true, valE_input C _ j.val j.isLt, applyEnv_none, hq0_eval_ij x, eval_and2, Bool.and_comm]
                  have hcomm : (C.gates.get q0).op.eval [x i, x j] = (C.gates.get q0).op.eval [x j, x i] := by
                    rcases hq0_ao with h | h <;> rw [h] <;> simp [GateOp.eval, Bool.and_comm, Bool.or_comm]
                  rw [hcomm, ← eval_and2]; exact hq (x j) (x i))
            · exact hu12 rfl
          · have hq1_ao : (C.gates.get q1).op = GateOp.and ∨ (C.gates.get q1).op = GateOp.or := Or.inr ho1
            obtain ⟨u1, u2, hins1, hu1, hu2, hu12⟩ := min_ao_in q1 hq1_ao
            rw [wsWires_gate C i j q1, hins1] at hq1_ws
            simp only [List.all_cons, List.all_nil, Bool.and_true, hu1, hu2, ite_true, Bool.and_eq_true] at hq1_ws
            have h1 := hws_lt_q1 u1 hu1 hq1_ws.1
            have h2 := hws_lt_q1 u2 hu2 hq1_ws.2
            rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
            · exact hu12 rfl
            · apply hq1_dead
              have hfn : phi (n + q1.val) = fun a b => GateOp.or.eval [xor false a, xor false b] := by
                funext a b
                change valE C (pairEnv i j a b) (n + q1.val) (fun _ => false) = _
                rw [valE_gate C (pairEnv i j a b) q1, hins1, ho1]
                simp only [List.map_cons, List.map_nil, hu1, hu2, ite_true, valE_input C _ i.val i.isLt, valE_input C _ j.val j.isLt]
                have hne : i ≠ j := ne_of_lt hij
                simp [applyEnv, pairEnv, hne]
              rw [hfn]; exact not_bal_and_or GateOp.or (Or.inr rfl) false false
            · rcases absorb_and_or GateOp.or (C.gates.get q0).op (Or.inr rfl) hq0_ao with ha | hq
              · exact min_no_copy q1 i.val hu1 (fun x => by
                  rw [valE_gate C (noneEnv n) q1 x, hins1, ho1]
                  simp only [List.map_cons, List.map_nil, hu1, hu2, ite_true, valE_input C _ i.val i.isLt, applyEnv_none, hq0_eval_ij x]
                  exact ha (x i) (x j))
              · exact min_no_copy q1 (n + q0.val) hu2 (fun x => by
                  rw [valE_gate C (noneEnv n) q1 x, hins1, ho1]
                  simp only [List.map_cons, List.map_nil, hu1, hu2, ite_true, valE_input C _ i.val i.isLt, applyEnv_none, hq0_eval_ij x]
                  exact hq (x i) (x j))
            · apply hq1_dead
              have hfn : phi (n + q1.val) = fun a b => GateOp.or.eval [xor false b, xor false a] := by
                funext a b
                change valE C (pairEnv i j a b) (n + q1.val) (fun _ => false) = _
                rw [valE_gate C (pairEnv i j a b) q1, hins1, ho1]
                simp only [List.map_cons, List.map_nil, hu1, hu2, ite_true, valE_input C _ i.val i.isLt, valE_input C _ j.val j.isLt]
                have hne : i ≠ j := ne_of_lt hij
                simp [applyEnv, pairEnv, hne]
              rw [hfn]; exact not_bal_and_or_swap GateOp.or (Or.inr rfl) false false
            · exact hu12 rfl
            · rcases absorb_and_or GateOp.or (C.gates.get q0).op (Or.inr rfl) hq0_ao with ha | hq
              · exact min_no_copy q1 j.val hu1 (fun x => by
                  rw [valE_gate C (noneEnv n) q1 x, hins1, ho1]
                  simp only [List.map_cons, List.map_nil, hu1, hu2, ite_true, valE_input C _ j.val j.isLt, applyEnv_none, hq0_eval_ij x]
                  have hcomm : (C.gates.get q0).op.eval [x i, x j] = (C.gates.get q0).op.eval [x j, x i] := by
                    rcases hq0_ao with h | h <;> rw [h] <;> simp [GateOp.eval, Bool.and_comm, Bool.or_comm]
                  rw [hcomm]; exact ha (x j) (x i))
              · exact min_no_copy q1 (n + q0.val) hu2 (fun x => by
                  rw [valE_gate C (noneEnv n) q1 x, hins1, ho1]
                  simp only [List.map_cons, List.map_nil, hu1, hu2, ite_true, valE_input C _ j.val j.isLt, applyEnv_none, hq0_eval_ij x]
                  have hcomm : (C.gates.get q0).op.eval [x i, x j] = (C.gates.get q0).op.eval [x j, x i] := by
                    rcases hq0_ao with h | h <;> rw [h] <;> simp [GateOp.eval, Bool.and_comm, Bool.or_comm]
                  rw [hcomm]; exact hq (x j) (x i))
            · rcases absorb_and_or GateOp.or (C.gates.get q0).op (Or.inr rfl) hq0_ao with ha | hq
              · exact min_no_copy q1 i.val hu2 (fun x => by
                  rw [valE_gate C (noneEnv n) q1 x, hins1, ho1]
                  simp only [List.map_cons, List.map_nil, hu1, hu2, ite_true, valE_input C _ i.val i.isLt, applyEnv_none, hq0_eval_ij x, eval_or2, Bool.or_comm]
                  rw [← eval_or2]; exact ha (x i) (x j))
              · exact min_no_copy q1 (n + q0.val) hu1 (fun x => by
                  rw [valE_gate C (noneEnv n) q1 x, hins1, ho1]
                  simp only [List.map_cons, List.map_nil, hu1, hu2, ite_true, valE_input C _ i.val i.isLt, applyEnv_none, hq0_eval_ij x, eval_or2, Bool.or_comm]
                  rw [← eval_or2]; exact hq (x i) (x j))
            · rcases absorb_and_or GateOp.or (C.gates.get q0).op (Or.inr rfl) hq0_ao with ha | hq
              · exact min_no_copy q1 j.val hu2 (fun x => by
                  rw [valE_gate C (noneEnv n) q1 x, hins1, ho1]
                  simp only [List.map_cons, List.map_nil, hu1, hu2, ite_true, valE_input C _ j.val j.isLt, applyEnv_none, hq0_eval_ij x, eval_or2, Bool.or_comm]
                  have hcomm : (C.gates.get q0).op.eval [x i, x j] = (C.gates.get q0).op.eval [x j, x i] := by
                    rcases hq0_ao with h | h <;> rw [h] <;> simp [GateOp.eval, Bool.and_comm, Bool.or_comm]
                  rw [hcomm, ← eval_or2]; exact ha (x j) (x i))
              · exact min_no_copy q1 (n + q0.val) hu1 (fun x => by
                  rw [valE_gate C (noneEnv n) q1 x, hins1, ho1]
                  simp only [List.map_cons, List.map_nil, hu1, hu2, ite_true, valE_input C _ j.val j.isLt, applyEnv_none, hq0_eval_ij x, eval_or2, Bool.or_comm]
                  have hcomm : (C.gates.get q0).op.eval [x i, x j] = (C.gates.get q0).op.eval [x j, x i] := by
                    rcases hq0_ao with h | h <;> rw [h] <;> simp [GateOp.eval, Bool.and_comm, Bool.or_comm]
                  rw [hcomm, ← eval_or2]; exact hq (x j) (x i))
            · exact hu12 rfl
          · obtain ⟨u, hu, hult⟩ := min_not_in q1 ho1
            rw [wsWires_gate C i j q1, hu] at hq1_ws
            simp only [List.all_cons, List.all_nil, Bool.and_true, hult, ite_true] at hq1_ws
            rcases hws_lt_q1 u hult hq1_ws with rfl | rfl | rfl
            · have ho0 : n + q0.val ≠ C.output := by
                intro e; rw [← e, hq0_ws] at hout_not_ws; exact Bool.noConfusion hout_not_ws
              obtain ⟨m, hlt, hin⟩ := min_no_dead q0 ho0
              by_cases hmS : m ∈ S
              · rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at hmS
                rcases hmS with rfl | rfl
                · omega
                · rw [hu] at hin; simp only [List.mem_singleton] at hin; omega
              · by_cases hmE : m ∈ E
                · exact hnot_read_by_E q0 hq0S hq0_not_bal m hmE hin
                · exact hnot_read_outside q0 hq0S m hmS hmE hlt hin
            · have ho0 : n + q0.val ≠ C.output := by
                intro e; rw [← e, hq0_ws] at hout_not_ws; exact Bool.noConfusion hout_not_ws
              obtain ⟨m, hlt, hin⟩ := min_no_dead q0 ho0
              by_cases hmS : m ∈ S
              · rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at hmS
                rcases hmS with rfl | rfl
                · omega
                · rw [hu] at hin; simp only [List.mem_singleton] at hin; omega
              · by_cases hmE : m ∈ E
                · exact hnot_read_by_E q0 hq0S hq0_not_bal m hmE hin
                · exact hnot_read_outside q0 hq0S m hmS hmE hlt hin
            · apply hq1_dead
              have hfn : phi (n + q1.val) = fun a b => !(phi (n + q0.val) a b) := by
                funext a b
                change valE C (pairEnv i j a b) (n + q1.val) (fun _ => false) = _
                rw [valE_gate C (pairEnv i j a b) q1, hu, ho1]
                simp [hult, GateOp.eval, phi]
              rw [hfn, isBal_not, hq0_not_bal]
    · have hS1 : S.card = 1 := by omega
      have hE3 : E.card = 3 := by omega
      have hSeq : S = {q0} := Finset.eq_singleton_iff_unique_mem.2 ⟨hq0S, fun q hq => by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hS1
        rw [ha] at hq hq0S
        rw [Finset.mem_singleton.1 hq, Finset.mem_singleton.1 hq0S]⟩
      have hws_only : ∀ u : ℕ, (wsWires n C i j).getD u false = true →
          u = i.val ∨ u = j.val ∨ u = n + q0.val := by
        intro u huws
        by_cases hun : u < n
        · rw [wsWires_input C i j u hun] at huws
          simp only [decide_eq_true_eq] at huws
          rcases huws with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · by_cases hug : u < n + C.gates.length
          · let qu : Fin C.gates.length := ⟨u - n, by omega⟩
            have hquS : qu ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, qu]
              have heq : n + (u - n) = u := by omega
              rw [heq]; exact huws
            rw [hSeq, Finset.mem_singleton] at hquS
            have := congrArg Fin.val hquS; simp [qu] at this
            exact Or.inr (Or.inr (by omega))
          · rw [wsWires_ge C i j u (by omega)] at huws
            exact Bool.noConfusion huws
      have hw1_ij : w1 = i.val ∨ w1 = j.val := by
        rcases hws_only w1 (hws1 i j hv1_mem) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · omega
      have hw2_ij : w2 = i.val ∨ w2 = j.val := by
        rcases hws_only w2 (hws2 i j hv2_mem) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · omega
      have hphi_i : ∀ a b, phi i.val a b = a := by
        intro a b
        change valE C (pairEnv i j a b) i.val (fun _ => false) = a
        rw [valE_input C (pairEnv i j a b) i.val i.isLt]
        have hne : i ≠ j := ne_of_lt hij
        simp [applyEnv, pairEnv, hne]
      have hphi_j : ∀ a b, phi j.val a b = b := by
        intro a b
        change valE C (pairEnv i j a b) j.val (fun _ => false) = b
        rw [valE_input C (pairEnv i j a b) j.val j.isLt]
        simp [applyEnv, pairEnv]
      have hphi_q0 : ∀ a b, phi (n + q0.val) a b = (C.gates.get q0).op.eval [a, b] := by
        intro a b
        change valE C (pairEnv i j a b) (n + q0.val) (fun _ => false) = _
        rw [valE_gate C (pairEnv i j a b) q0, hq0_in]
        simp only [List.map_cons, List.map_nil, hw1, hw2, ite_true]
        rcases hw1_ij with h1 | h1 <;> rcases hw2_ij with h2 | h2
        · exact absurd (h1.trans h2.symm) hw12
        · rw [h1, h2]
          change (C.gates.get q0).op.eval [phi i.val a b, phi j.val a b] = _
          rw [hphi_i, hphi_j]
        · rw [h1, h2]
          change (C.gates.get q0).op.eval [phi j.val a b, phi i.val a b] = _
          rw [hphi_i, hphi_j]
          rcases hq0_ao with ho | ho <;> rw [ho] <;> simp [GateOp.eval, Bool.and_comm, Bool.or_comm]
        · exact absurd (h1.trans h2.symm) hw12
      have hex_ei : ∃ e1 ∈ E, uOf e1 = i.val := by
        by_contra hno
        push Not at hno
        rcases hq0_ao with ho | ho
        · have h := hE_inj false false true false (by
            intro q hq
            rcases hws_only (uOf q) (huOf_spec q hq).2.2.1 with hu | hu | hu
            · exact absurd hu (hno q hq)
            · rw [hu, hphi_j, hphi_j]
            · rw [hu, hphi_q0, hphi_q0, ho]; rfl)
          exact Bool.noConfusion h.1
        · have h := hE_inj false true true true (by
            intro q hq
            rcases hws_only (uOf q) (huOf_spec q hq).2.2.1 with hu | hu | hu
            · exact absurd hu (hno q hq)
            · rw [hu, hphi_j, hphi_j]
            · rw [hu, hphi_q0, hphi_q0, ho]; rfl)
          exact Bool.noConfusion h.1
      have hex_ej : ∃ e2 ∈ E, uOf e2 = j.val := by
        by_contra hno
        push Not at hno
        rcases hq0_ao with ho | ho
        · have h := hE_inj false false false true (by
            intro q hq
            rcases hws_only (uOf q) (huOf_spec q hq).2.2.1 with hu | hu | hu
            · rw [hu, hphi_i, hphi_i]
            · exact absurd hu (hno q hq)
            · rw [hu, hphi_q0, hphi_q0, ho]; rfl)
          exact Bool.noConfusion h.2
        · have h := hE_inj true false true true (by
            intro q hq
            rcases hws_only (uOf q) (huOf_spec q hq).2.2.1 with hu | hu | hu
            · rw [hu, hphi_i, hphi_i]
            · exact absurd hu (hno q hq)
            · rw [hu, hphi_q0, hphi_q0, ho]; rfl)
          exact Bool.noConfusion h.2
      obtain ⟨ei, heiE, hei_u⟩ := hex_ei
      obtain ⟨ej, hejE, hej_u⟩ := hex_ej
      let a0 : Bool := decide ((C.gates.get ei).op = GateOp.and)
      let b0 : Bool := decide ((C.gates.get ej).op = GateOp.and)
      refine ⟨a0, b0, fun a b hab => ?_⟩
      have hconst_E : ∃ e ∈ E, ∃ c : Bool, ∀ x : Fin n → Bool, valE C (pairEnv i j a b) (n + e.val) x = c := by
        rcases hab with ha | hb
        · obtain ⟨hao, u, v, hins, hu, hv, hwsU, hwsV⟩ := hE_ao ei heiE
          have hu_eq : u = i.val := by
            have h1 := (huOf_spec ei heiE).2.2.2 u (by rcases hins with h | h <;> rw [h] <;> simp) hu hwsU
            exact h1.trans hei_u
          have hkill : ((C.gates.get ei).op = GateOp.and ∧ a = false) ∨ ((C.gates.get ei).op = GateOp.or ∧ a = true) := by
            rcases hao with ho | ho
            · left
              refine ⟨ho, ?_⟩
              have ha0 : a0 = true := by dsimp only [a0]; rw [ho]; simp
              rw [ha0] at ha
              cases a <;> first | rfl | exact absurd rfl ha
            · right
              refine ⟨ho, ?_⟩
              have ha0 : a0 = false := by dsimp only [a0]; rw [ho]; simp
              rw [ha0] at ha
              cases a <;> first | rfl | exact absurd rfl ha
          rcases hkill with ⟨ho, ha_eq⟩ | ⟨ho, ha_eq⟩
          · refine ⟨ei, heiE, false, fun x => ?_⟩
            rw [valE_gate C (pairEnv i j a b) ei x, ho]
            rcases hins with h | h <;> rw [h] <;>
              (simp only [List.map_cons, List.map_nil, hu, hv, ite_true];
               rw [hphi_eq u hwsU a b x, hu_eq, hphi_i, ha_eq];
               simp [eval_and2])
          · refine ⟨ei, heiE, true, fun x => ?_⟩
            rw [valE_gate C (pairEnv i j a b) ei x, ho]
            rcases hins with h | h <;> rw [h] <;>
              (simp only [List.map_cons, List.map_nil, hu, hv, ite_true];
               rw [hphi_eq u hwsU a b x, hu_eq, hphi_i, ha_eq];
               simp [eval_or2])
        · obtain ⟨hao, u, v, hins, hu, hv, hwsU, hwsV⟩ := hE_ao ej hejE
          have hu_eq : u = j.val := by
            have h1 := (huOf_spec ej hejE).2.2.2 u (by rcases hins with h | h <;> rw [h] <;> simp) hu hwsU
            exact h1.trans hej_u
          have hkill : ((C.gates.get ej).op = GateOp.and ∧ b = false) ∨ ((C.gates.get ej).op = GateOp.or ∧ b = true) := by
            rcases hao with ho | ho
            · left
              refine ⟨ho, ?_⟩
              have hb0 : b0 = true := by dsimp only [b0]; rw [ho]; simp
              rw [hb0] at hb
              cases b <;> first | rfl | exact absurd rfl hb
            · right
              refine ⟨ho, ?_⟩
              have hb0 : b0 = false := by dsimp only [b0]; rw [ho]; simp
              rw [hb0] at hb
              cases b <;> first | rfl | exact absurd rfl hb
          rcases hkill with ⟨ho, hb_eq⟩ | ⟨ho, hb_eq⟩
          · refine ⟨ej, hejE, false, fun x => ?_⟩
            rw [valE_gate C (pairEnv i j a b) ej x, ho]
            rcases hins with h | h <;> rw [h] <;>
              (simp only [List.map_cons, List.map_nil, hu, hv, ite_true];
               rw [hphi_eq u hwsU a b x, hu_eq, hphi_j, hb_eq];
               simp [eval_and2])
          · refine ⟨ej, hejE, true, fun x => ?_⟩
            rw [valE_gate C (pairEnv i j a b) ej x, ho]
            rcases hins with h | h <;> rw [h] <;>
              (simp only [List.map_cons, List.map_nil, hu, hv, ite_true];
               rw [hphi_eq u hwsU a b x, hu_eq, hphi_j, hb_eq];
               simp [eval_or2])
      let ConstE : Finset (Fin C.gates.length) :=
        E.filter (fun q => ∃ c : Bool, ∀ x : Fin n → Bool, valE C (pairEnv i j a b) (n + q.val) x = c)
      have hCE_ne : ConstE.Nonempty := by
        obtain ⟨e, heE, hc⟩ := hconst_E
        exact ⟨e, Finset.mem_filter.2 ⟨heE, hc⟩⟩
      let emax := ConstE.max' hCE_ne
      have hemax_mem : emax ∈ ConstE := Finset.max'_mem ConstE hCE_ne
      have hemax_E : emax ∈ E := (Finset.mem_filter.1 hemax_mem).1
      obtain ⟨cmax, hcmax⟩ := (Finset.mem_filter.1 hemax_mem).2
      by_cases ho_max : n + emax.val = C.output
      · have hEq : (fun x : Fin n → Bool => f (Function.update (Function.update x i a) j b)) = fun _ => cmax := by
          funext x
          rw [← hev, ← applyEnv_pair]
          change valE C (pairEnv i j a b) C.output x = cmax
          rw [← ho_max]
          exact hcmax x
        rw [hEq]
        exact hasCircuitSize_const n cmax k hk
      · obtain ⟨h, hh_gt, hh_in⟩ := min_no_dead emax ho_max
        have hemax_not_ws : (wsWires n C i j).getD (n + emax.val) false = false := by
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hemax_E
          exact hemax_E.1
        have hh_not_S : h ∉ S := by
          intro hhS
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hhS
          rw [wsWires_gate C i j h] at hhS
          have h1 := List.all_eq_true.1 hhS (n + emax.val) hh_in
          simp only [show n + emax.val < n + h.val by omega, ite_true, hemax_not_ws] at h1
          exact Bool.noConfusion h1
        have hh_not_E : h ∉ E := by
          intro hhE
          obtain ⟨hao, u, v, hins, hu, hv, hwsU, hwsV⟩ := hE_ao h hhE
          have hv_eq : v = n + emax.val := by
            rcases hins with h1 | h1 <;> rw [h1] at hh_in <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hh_in
            · rcases hh_in with h2 | h2
              · rw [← h2, hemax_not_ws] at hwsU; exact Bool.noConfusion hwsU
              · exact h2.symm
            · rcases hh_in with h2 | h2
              · exact h2.symm
              · rw [← h2, hemax_not_ws] at hwsU; exact Bool.noConfusion hwsU
          have hh_const : ∃ ch : Bool, ∀ x : Fin n → Bool, valE C (pairEnv i j a b) (n + h.val) x = ch := by
            rcases hins with h1 | h1
            · refine ⟨(C.gates.get h).op.eval [phi u a b, cmax], fun x => ?_⟩
              rw [valE_gate C (pairEnv i j a b) h x, h1]
              simp only [List.map_cons, List.map_nil, hu, hv, ite_true]
              rw [hphi_eq u hwsU a b x, hv_eq, hcmax x]
            · refine ⟨(C.gates.get h).op.eval [cmax, phi u a b], fun x => ?_⟩
              rw [valE_gate C (pairEnv i j a b) h x, h1]
              simp only [List.map_cons, List.map_nil, hu, hv, ite_true]
              rw [hphi_eq u hwsU a b x, hv_eq, hcmax x]
          have hhCE : h ∈ ConstE := Finset.mem_filter.2 ⟨hhE, hh_const⟩
          have hle := Finset.le_max' ConstE h hhCE
          exact absurd hh_gt (not_lt_of_ge hle)
        have hh_not_SE : h ∉ S ∪ E := by
          simp only [Finset.mem_union, not_or]
          exact ⟨hh_not_S, hh_not_E⟩
        apply h_apply_K a b (insert h (S ∪ E))
        · rw [Finset.card_insert_of_notMem hh_not_SE, Finset.card_union_of_disjoint hdisjSE]
          omega
        · intro q hq
          rcases Finset.mem_insert.1 hq with rfl | hqSE
          · exact Or.inr (Or.inl ⟨n + emax.val, hh_in, cmax, hcmax⟩)
          · exact hSE_elim a b q hqSE

theorem tableIndex_succ {n : ℕ} (x : Fin (n + 1) → Bool) :
    tableIndex x = tableIndex (fun i : Fin n => x i.castSucc)
      + (if x (Fin.last n) = true then 2 ^ n else 0) := by
  unfold tableIndex
  rw [Fin.sum_univ_castSucc]
  rfl

theorem tableIndex_lt : ∀ {n : ℕ} (x : Fin n → Bool), tableIndex x < 2 ^ n := by
  intro n
  induction n with
  | zero => intro x; simp [tableIndex]
  | succ n ih =>
    intro x
    rw [tableIndex_succ, pow_succ]
    have := ih (fun i : Fin n => x i.castSucc)
    split <;> omega

theorem testBit_tableIndex : ∀ {n : ℕ} (x : Fin n → Bool) (i : Fin n),
    Nat.testBit (tableIndex x) i = x i := by
  intro n
  induction n with
  | zero => intro x i; exact i.elim0
  | succ n ih =>
    intro x i
    have hlt := tableIndex_lt (fun i : Fin n => x i.castSucc)
    rw [tableIndex_succ]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.val_last]
      by_cases h : x (Fin.last n) = true
      · simp only [h, ↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        rfl
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero, Nat.testBit_lt_two_pow hlt]
    · have hj : (j.castSucc : ℕ) = (j : ℕ) := rfl
      rw [hj]
      by_cases h : x (Fin.last n) = true
      · simp only [h, ↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_gt j.isLt]
        exact ih _ j
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero]
        exact ih _ j

def f4 (x : Fin 4 → Bool) : Bool := (27337 : ℕ).testBit (tableIndex x)

def f6 (x : Fin 6 → Bool) : Bool := (10843663642625950102 : ℕ).testBit (tableIndex x)

def pt6 (m : ℕ) (k : Fin 6) : Bool := m.testBit k.val

def pt4 (m : ℕ) (k : Fin 4) : Bool := m.testBit k.val

theorem f6_eq_pt6 (x : Fin 6 → Bool) : x = pt6 (tableIndex x) := by
  funext k
  exact (testBit_tableIndex x k).symm

theorem f4_eq_pt4 (x : Fin 4 → Bool) : x = pt4 (tableIndex x) := by
  funext k
  exact (testBit_tableIndex x k).symm

def setBit6 (m : ℕ) (i : ℕ) (b : Bool) : ℕ :=
  if b then m ||| (2 ^ i) else m &&& (63 ^^^ (2 ^ i))

theorem tableIndex_update6 (m : ℕ) (hm : m < 64) (i : Fin 6) (b : Bool) :
    tableIndex (Function.update (pt6 m) i b) = setBit6 m i.val b := by
  revert m hm i b
  decide

theorem f6_pairFull : PairFull 6 f6 := by
  intro i j hij a1 b1 a2 b2 heq
  have hcheck : ∀ (i j : Fin 6), i < j → ∀ (a1 b1 a2 b2 : Bool),
      (∀ m : Fin 64, (10843663642625950102 : ℕ).testBit (setBit6 (setBit6 m.val i.val a1) j.val b1) =
                     (10843663642625950102 : ℕ).testBit (setBit6 (setBit6 m.val i.val a2) j.val b2)) →
      a1 = a2 ∧ b1 = b2 := by
    decide
  apply hcheck i j hij a1 b1 a2 b2
  intro m
  have hm := congrFun heq (pt6 m.val)
  unfold f6 at hm
  have h1 : Function.update (Function.update (pt6 m.val) i a1) j b1 =
      Function.update (pt6 (setBit6 m.val i.val a1)) j b1 := by
    congr 1
    funext k
    rw [← testBit_tableIndex (Function.update (pt6 m.val) i a1) k, tableIndex_update6 m.val m.isLt i a1]
    rfl
  have h2 : Function.update (Function.update (pt6 m.val) i a2) j b2 =
      Function.update (pt6 (setBit6 m.val i.val a2)) j b2 := by
    congr 1
    funext k
    rw [← testBit_tableIndex (Function.update (pt6 m.val) i a2) k, tableIndex_update6 m.val m.isLt i a2]
    rfl
  have hlt_sb : ∀ (m : Fin 64) (i : Fin 6) (a : Bool), setBit6 m.val i.val a < 64 := by decide
  rw [h1, h2, tableIndex_update6 _ (hlt_sb m i a1) j b1, tableIndex_update6 _ (hlt_sb m i a2) j b2] at hm
  exact hm

def tauFn : Fin 6 → Fin 6 → Bool → Bool → Fin 6 → Fin 4
  | 0, 1, false, true => ![0, 0, 2, 1, 3, 0]
  | 0, 1, true, false => ![0, 0, 2, 0, 3, 1]
  | 0, 2, false, true => ![0, 2, 0, 1, 0, 3]
  | 0, 2, true, false => ![0, 2, 0, 0, 1, 3]
  | 0, 3, false, true => ![0, 0, 1, 0, 2, 3]
  | 0, 3, true, false => ![0, 0, 1, 0, 3, 2]
  | 0, 4, false, true => ![0, 2, 0, 3, 0, 1]
  | 0, 4, true, false => ![0, 2, 1, 3, 0, 0]
  | 0, 5, false, true => ![0, 0, 2, 3, 1, 0]
  | 0, 5, true, false => ![0, 0, 3, 2, 1, 0]
  | 1, 2, false, true => ![2, 0, 0, 3, 0, 1]
  | 1, 2, true, false => ![2, 0, 0, 3, 1, 0]
  | 1, 3, false, true => ![0, 0, 2, 0, 1, 3]
  | 1, 3, true, false => ![0, 0, 3, 0, 1, 2]
  | 1, 4, false, true => ![2, 0, 0, 1, 0, 3]
  | 1, 4, true, false => ![2, 0, 1, 0, 0, 3]
  | 1, 5, false, true => ![0, 0, 1, 3, 2, 0]
  | 1, 5, true, false => ![0, 0, 1, 2, 3, 0]
  | 2, 3, false, true => ![0, 2, 0, 0, 3, 1]
  | 2, 3, true, false => ![0, 3, 0, 0, 2, 1]
  | 2, 4, false, true => ![0, 1, 0, 3, 0, 2]
  | 2, 4, true, false => ![0, 1, 0, 2, 0, 3]
  | 2, 5, false, true => ![2, 0, 0, 1, 3, 0]
  | 2, 5, true, false => ![2, 1, 0, 0, 3, 0]
  | 3, 4, false, true => ![2, 1, 3, 0, 0, 0]
  | 3, 4, true, false => ![2, 0, 3, 0, 0, 1]
  | 3, 5, false, true => ![2, 3, 1, 0, 0, 0]
  | 3, 5, true, false => ![2, 3, 0, 0, 1, 0]
  | 4, 5, false, true => ![0, 2, 3, 1, 0, 0]
  | 4, 5, true, false => ![0, 3, 2, 1, 0, 0]
  | _, _, _, _ => fun _ => 0

theorem f6_copy_f4 (i j : Fin 6) (hij : i < j) (a b : Bool) (hab : a ≠ b) (y : Fin 4 → Bool) :
    f6 (Function.update (Function.update (fun m => y (tauFn i j a b m)) i a) j b) = f4 y := by
  have hy := f4_eq_pt4 y
  have hlt : tableIndex y < 16 := tableIndex_lt y
  let m : Fin 16 := ⟨tableIndex y, hlt⟩
  have hym : y = pt4 m.val := hy
  rw [hym]
  have hdec : ∀ (i j : Fin 6), i < j → ∀ (a b : Bool), a ≠ b → ∀ (m : Fin 16),
      (10843663642625950102 : ℕ).testBit
        (tableIndex (Function.update (Function.update (fun r => pt4 m.val (tauFn i j a b r)) i a) j b)) =
      (27337 : ℕ).testBit (tableIndex (pt4 m.val)) := by
    decide
  exact hdec i j hij a b hab m

def remapWire (τ : Fin 6 → Fin 4) (s : ℕ) (w : ℕ) : ℕ :=
  if h : w < 6 then (τ ⟨w, h⟩).val
  else if w < 6 + s then w - 2
  else 4 + s

def remapGate (τ : Fin 6 → Fin 4) (s : ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (remapWire τ s)⟩

def remapCircuit (τ : Fin 6 → Fin 4) (C : Circuit) : Circuit :=
  ⟨C.gates.map (remapGate τ C.gates.length), remapWire τ C.gates.length C.output⟩

theorem remapCircuit_fan (τ : Fin 6 → Fin 4) (C : Circuit) (h : FanInTwo C) :
    FanInTwo (remapCircuit τ C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  obtain ⟨hop, hlen⟩ := h g0 hg0
  exact ⟨hop, by simp [remapGate, hlen]⟩

theorem remapCircuit_size (τ : Fin 6 → Fin 4) (C : Circuit) :
    (remapCircuit τ C).size = C.size := List.length_map _

theorem remapCircuit_eval (τ : Fin 6 → Fin 4) (C : Circuit) (y : Fin 4 → Bool) :
    (remapCircuit τ C).eval (List.ofFn y) = C.eval (List.ofFn fun m : Fin 6 => y (τ m)) := by
  let s := C.gates.length
  let x : Fin 6 → Bool := fun m => y (τ m)
  have hwire : ∀ w : ℕ, w < 6 + s →
      (run (C.gates.map (remapGate τ s)) (List.ofFn y)).getD (remapWire τ s w) false =
      (run C.gates (List.ofFn x)).getD w false := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw
      by_cases hw6 : w < 6
      · have hr : remapWire τ s w = (τ ⟨w, hw6⟩).val := by
          unfold remapWire
          simp only [hw6, dite_true]
        rw [hr, run_getD_lt _ _ _ (by simp [(τ ⟨w, hw6⟩).isLt]), run_getD_lt _ _ _ (by simp [hw6])]
        rw [List.getD_eq_getElem _ _ (by simp [(τ ⟨w, hw6⟩).isLt]), List.getD_eq_getElem _ _ (by simp [hw6])]
        simp only [List.getElem_ofFn, x]
      · obtain ⟨q, rfl⟩ : ∃ q : Fin C.gates.length, w = 6 + q.val := ⟨⟨w - 6, by omega⟩, by dsimp; omega⟩
        have hr : remapWire τ s (6 + q.val) = 4 + q.val := by
          unfold remapWire
          have h1 : ¬ (6 + q.val < 6) := by omega
          have h2 : 6 + q.val < 6 + s := by omega
          simp only [h1, dite_false, h2, ite_true]
          omega
        rw [hr]
        have hL := run_getD_gate (C.gates.map (remapGate τ s)) (List.ofFn y) q.val (by simp)
        have hR := run_getD_gate C.gates (List.ofFn x) q.val q.isLt
        simp only [List.length_ofFn] at hL hR
        rw [hL, hR]
        simp only [List.get_eq_getElem, List.getElem_map, remapGate, List.map_map]
        congr 1
        apply List.map_congr_left
        intro u _
        simp only [Function.comp_apply]
        by_cases hu : u < 6 + q.val
        · have hur : remapWire τ s u < 4 + q.val := by
            unfold remapWire
            by_cases hu6 : u < 6
            · simp only [hu6, dite_true]
              have := (τ ⟨u, hu6⟩).isLt
              omega
            · have hu2 : u < 6 + s := by omega
              simp only [hu6, dite_false, hu2, ite_true]
              omega
          simp only [hu, hur, ite_true]
          exact ih u hu (by omega)
        · have hur : ¬ (remapWire τ s u < 4 + q.val) := by
            unfold remapWire
            have hu6 : ¬ (u < 6) := by omega
            simp only [hu6, dite_false]
            by_cases hu2 : u < 6 + s
            · simp only [hu2, ite_true]; omega
            · simp only [hu2, ite_false]; omega
          simp only [hu, hur, ite_false]
  show (run (C.gates.map (remapGate τ s)) (List.ofFn y)).getD (remapWire τ s C.output) false =
       (run C.gates (List.ofFn x)).getD C.output false
  by_cases ho : C.output < 6 + s
  · exact hwire C.output ho
  · have hro : remapWire τ s C.output = 4 + s := by
      unfold remapWire
      have h1 : ¬ (C.output < 6) := by omega
      simp [h1, ho]
    rw [hro, getD_ge _ _ (by rw [run_length]; simp [s]), getD_ge _ _ (by rw [run_length]; simp; omega)]

theorem main_130721 (h4 : ¬ HasCircuitSize 4 f4 11) : ¬ HasCircuitSize 6 f6 16 := by
  intro h6
  obtain ⟨i, j, hij, a0, b0, h3⟩ := pairFull_elim5 f6 (by omega) f6_pairFull 11 (by omega) h6
  have hpick : ∃ a b : Bool, a ≠ b ∧ (a ≠ a0 ∨ b ≠ b0) := by
    cases a0 <;> cases b0
    · exact ⟨false, true, by decide, Or.inr (by decide)⟩
    · exact ⟨true, false, by decide, Or.inl (by decide)⟩
    · exact ⟨false, true, by decide, Or.inl (by decide)⟩
    · exact ⟨false, true, by decide, Or.inl (by decide)⟩
  obtain ⟨a, b, hab, hne⟩ := hpick
  obtain ⟨C, hfan, hsz, hev⟩ := h3 a b hne
  apply h4
  refine ⟨remapCircuit (tauFn i j a b) C, remapCircuit_fan _ _ hfan, by rw [remapCircuit_size]; exact hsz, fun y => ?_⟩
  rw [remapCircuit_eval, hev]
  exact f6_copy_f4 i j hij a b hab y

end PEqualNP.Outside.L_meta_130721_aux

theorem PEqualNP.Outside.L_meta_130721 : (¬ PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (27337 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) → ¬ PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10843663642625950102 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 16 :=
  PEqualNP.Outside.L_meta_130721_aux.main_130721
