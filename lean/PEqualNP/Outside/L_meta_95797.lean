import PEqualNP.Defs
import PEqualNP.Defs.ComparatorBank

namespace PEqualNP.Outside.L_meta_95797

namespace Sorting32

open PEqualNP.ComparatorBank

def pulse {n : ℕ} (b : Bool) (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun j => if j = i then b else x j

def route {n : ℕ} (b : Bool) (x : Fin n → Bool) (c : Fin n × Fin n) (i : Fin n) :
    Fin n :=
  if i = c.1 ∨ i = c.2 then
    if (if b then x c.1 || x c.2 else x c.1 && x c.2) then c.1 else c.2
  else i

theorem pulseComp {n : ℕ} (b : Bool) (x : Fin n → Bool) (c : Fin n × Fin n)
    (i : Fin n) (hi : x i = !b) :
    applyComp (pulse b x i) c = pulse b (applyComp x c) (route b x c i) ∧
      applyComp x c (route b x c i) = !b := by
  rcases c with ⟨a, c⟩
  by_cases same : a = c
  · subst c
    have keep (y : Fin n → Bool) : applyComp y (a, a) = y := by
      funext l
      by_cases eq : l = a <;> simp [applyComp, eq]
    have position : route b x (a, a) i = i := by
      by_cases eq : i = a
      · subst i
        simp [route]
      · simp [route, eq]
    rw [keep, keep, position]
    exact ⟨rfl, hi⟩
  · have rev : c ≠ a := Ne.symm same
    by_cases ia : i = a
    · subst i
      cases b <;> cases hc : x c <;>
        refine ⟨?_, ?_⟩ <;>
        first
        | (funext l
           by_cases la : l = a <;> by_cases lc : l = c <;>
             simp [applyComp, pulse, route, same, rev, hi, hc, la, lc])
        | (simp [applyComp, route, same, rev, hi, hc])
    · by_cases ic : i = c
      · subst i
        cases b <;> cases ha : x a <;>
          refine ⟨?_, ?_⟩ <;>
          first
          | (funext l
             by_cases la : l = a <;> by_cases lc : l = c <;>
               simp [applyComp, pulse, route, same, rev, hi, ha, la, lc])
          | (simp [applyComp, route, same, rev, hi, ha])
      · refine ⟨?_, by simp [applyComp, route, ia, ic, hi]⟩
        funext l
        by_cases la : l = a <;> by_cases lc : l = c <;>
          simp [applyComp, pulse, route, ia, ic, Ne.symm ia, Ne.symm ic, la, lc]

private def trackStep {n : ℕ} (b : Bool) (state : (Fin n → Bool) × Fin n)
    (c : Fin n × Fin n) : (Fin n → Bool) × Fin n :=
  (applyComp state.1 c, route b state.1 c state.2)

private def trackState {n : ℕ} (b : Bool) (N : Network n) (x : Fin n → Bool)
    (i : Fin n) : (Fin n → Bool) × Fin n :=
  N.foldl (trackStep b) (x, i)

def tracked {n : ℕ} (b : Bool) (N : Network n) (x : Fin n → Bool) (i : Fin n) : Fin n :=
  (trackState b N x i).2

private theorem trackState_fst {n : ℕ} (b : Bool) (N : Network n)
    (x : Fin n → Bool) (i : Fin n) :
    (trackState b N x i).1 = run N x := by
  induction N generalizing x i with
  | nil => rfl
  | cons c N ih => exact ih (applyComp x c) (route b x c i)

theorem pulseRun {n : ℕ} (b : Bool) (N : Network n) (x : Fin n → Bool)
    (i : Fin n) (hi : x i = !b) :
    run N (pulse b x i) = pulse b (run N x) (tracked b N x i) ∧
      run N x (tracked b N x i) = !b := by
  induction N generalizing x i with
  | nil => exact ⟨rfl, hi⟩
  | cons c N ih =>
    obtain ⟨move, free⟩ := pulseComp b x c i hi
    simpa only [run, tracked, trackState, List.foldl_cons, trackStep, move] using
      ih (applyComp x c) (route b x c i) free

theorem laterRoute {n : ℕ} (b : Bool) (A B : Network n) (x : Fin n → Bool) (i j : Fin n)
    (equal : tracked b A x i = tracked b A x j) :
    tracked b (A ++ B) x i = tracked b (A ++ B) x j := by
  have eq : trackState b A x i = trackState b A x j :=
    Prod.ext ((trackState_fst b A x i).trans (trackState_fst b A x j).symm) equal
  simp only [tracked, trackState, List.foldl_append]
  change (B.foldl (trackStep b) (trackState b A x i)).2 =
    (B.foldl (trackStep b) (trackState b A x j)).2
  rw [eq]

private theorem compFirst {n : ℕ} (v : Fin n → Bool) (c : Fin n × Fin n) :
    applyComp v c c.1 = (v c.1 && v c.2) := by
  simp [applyComp]

private theorem compSecond {n : ℕ} (v : Fin n → Bool) (c : Fin n × Fin n) :
    applyComp v c c.2 = (v c.1 || v c.2) := by
  rcases c with ⟨a, c⟩
  by_cases equal : c = a
  · subst c
    simp [applyComp]
  · simp [applyComp, equal]

theorem bankPrefix {n : ℕ} (N : Network n) (f : (Fin n → Bool) → Bool)
    (mem : f ∈ bank N) :
    ∃ t ≤ N.length, ∃ l, f = fun x => run (N.take t) x l := by
  rcases List.mem_append.mp mem with raw | saved
  · obtain ⟨l, _, rfl⟩ := List.mem_map.mp raw
    exact ⟨0, Nat.zero_le _, l, rfl⟩
  · obtain ⟨t, _, out⟩ := List.mem_flatMap.mp saved
    have hstep : N.take (t.val + 1) = N.take t.val ++ [N[t]] :=
      List.take_succ_eq_append_getElem t.isLt
    simp only [compOut, List.mem_cons, List.not_mem_nil, or_false] at out
    rcases out with rfl | rfl
    · refine ⟨t.val + 1, t.isLt, N[t].1, ?_⟩
      funext x
      simpa only [run, hstep, List.foldl_append, List.foldl_cons, List.foldl_nil] using
        (compFirst (run (N.take t.val) x) N[t]).symm
    · refine ⟨t.val + 1, t.isLt, N[t].2, ?_⟩
      funext x
      simpa only [run, hstep, List.foldl_append, List.foldl_cons, List.foldl_nil] using
        (compSecond (run (N.take t.val) x) N[t]).symm

def support {n : ℕ} (b : Bool) (x : Fin n → Bool) (f : (Fin n → Bool) → Bool) :
    Set (Fin n) :=
  {j | x j = !b ∧ f x ≠ b ∧ f (pulse b x j) = b}

theorem prefixFiber {n : ℕ} (b : Bool) (x : Fin n → Bool) (A : Network n) (l : Fin n)
    (background : run A x l ≠ b) :
    support b x (fun y => run A y l) =
      {j | x j = !b ∧ tracked b A x j = l} := by
  ext j
  change (x j = !b ∧ run A x l ≠ b ∧ run A (pulse b x j) l = b) ↔
    (x j = !b ∧ tracked b A x j = l)
  by_cases free : x j = !b
  · rw [congrFun (pulseRun b A x j free).1 l]
    by_cases here : tracked b A x j = l
    · simp [pulse, background, free, here]
    · simp [pulse, background, free, here, Ne.symm here]
  · simp [free]

private theorem earlierFiberSubset {n : ℕ} (b : Bool) (x : Fin n → Bool)
    (A B : Network n) (l m j : Fin n)
    (first : j ∈ support b x (fun y => run A y l))
    (second : j ∈ support b x (fun y => run (A ++ B) y m)) :
    support b x (fun y => run A y l) ⊆ support b x (fun y => run (A ++ B) y m) := by
  have backA := first.2.1
  have backB := second.2.1
  rw [prefixFiber b x A l backA] at first ⊢
  rw [prefixFiber b x (A ++ B) m backB] at second ⊢
  intro k hk
  exact ⟨hk.1, (laterRoute b A B x k j (hk.2.trans first.2.symm)).trans second.2⟩

private theorem earlierPrefixSubset {n : ℕ} (b : Bool) (x : Fin n → Bool)
    (N : Network n) (s t : ℕ) (le : s ≤ t) (l m j : Fin n)
    (first : j ∈ support b x (fun y => run (N.take s) y l))
    (second : j ∈ support b x (fun y => run (N.take t) y m)) :
    support b x (fun y => run (N.take s) y l) ⊆
      support b x (fun y => run (N.take t) y m) := by
  have split : N.take t = N.take s ++ (N.take t).drop s := by
    calc
      N.take t = (N.take t).take s ++ (N.take t).drop s := (List.take_append_drop _ _).symm
      _ = _ := by rw [List.take_take, Nat.min_eq_left le]
  rw [split] at second ⊢
  exact earlierFiberSubset b x _ _ _ _ _ first second

theorem bankLaminar {n : ℕ} (b : Bool) (x : Fin n → Bool) (N : Network n)
    (f g : (Fin n → Bool) → Bool) (hf : f ∈ bank N) (hg : g ∈ bank N) (j : Fin n)
    (first : j ∈ support b x f) (second : j ∈ support b x g) :
    support b x f ⊆ support b x g ∨ support b x g ⊆ support b x f := by
  obtain ⟨s, _, l, rfl⟩ := bankPrefix N f hf
  obtain ⟨t, _, m, rfl⟩ := bankPrefix N g hg
  rcases Nat.le_total s t with le | le
  · exact Or.inl (earlierPrefixSubset b x N s t le l m j first second)
  · exact Or.inr (earlierPrefixSubset b x N t s le m l j second first)

private def appendValue (vals : List Bool) (g : Gate) : List Bool :=
  vals ++ [gateVal vals g]

private theorem fold_length (gs : List Gate) (vals : List Bool) :
    (gs.foldl appendValue vals).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, appendValue, List.length_append, List.length_cons,
      List.length_nil]
    omega

private theorem fold_extends (gs : List Gate) (vals : List Bool) :
    ∃ tail, gs.foldl appendValue vals = vals ++ tail := by
  induction gs generalizing vals with
  | nil => exact ⟨[], by simp⟩
  | cons g gs ih =>
    obtain ⟨tail, equation⟩ := ih (appendValue vals g)
    exact ⟨gateVal vals g :: tail, by simpa [appendValue, List.append_assoc] using equation⟩

theorem wireLength {n : ℕ} (B : List ((Fin n → Bool) → Bool))
    (gs : List Gate) (x : Fin n → Bool) :
    (wireVals B gs x).length = B.length + gs.length := by
  change (gs.foldl appendValue (B.map (fun f => f x))).length = _
  rw [fold_length, List.length_map]

private theorem evalAppended {n : ℕ} (B : List ((Fin n → Bool) → Bool))
    (gs more : List Gate) (x : Fin n → Bool) (w : ℕ) (inside : w < B.length + gs.length) :
    evalWire B (gs ++ more) x w = evalWire B gs x w := by
  obtain ⟨tail, equation⟩ := fold_extends more (wireVals B gs x)
  unfold evalWire
  rw [wireVals, List.foldl_append]
  change (more.foldl appendValue (wireVals B gs x)).getD w false = _
  rw [equation]
  exact List.getD_append _ _ _ _ (by rwa [wireLength])

theorem baseValue {n : ℕ} (B : List ((Fin n → Bool) → Bool))
    (gs : List Gate) (x : Fin n → Bool) (w : ℕ) (inside : w < B.length) :
    evalWire B gs x w = B[w] x := by
  obtain ⟨tail, equation⟩ := fold_extends gs (B.map (fun f => f x))
  unfold evalWire
  change (gs.foldl appendValue (B.map (fun f => f x))).getD w false = _
  have hm : w < (B.map (fun f => f x)).length := by simpa using inside
  rw [equation, List.getD_append _ _ _ _ hm, List.getD_eq_getElem _ _ hm, List.getElem_map]

def opValue (op : Op) (a c : Bool) : Bool :=
  match op with
  | .and => a && c
  | .or => a || c
  | .not => !a

theorem gateValue {n : ℕ} (B : List ((Fin n → Bool) → Bool))
    (gs : List Gate) (formed : WellFormed B gs) (x : Fin n → Bool) (k : Fin gs.length) :
    evalWire B gs x (B.length + k.val) =
      opValue gs[k].op (evalWire B gs x gs[k].a) (evalWire B gs x gs[k].b) := by
  let pre := gs.take k.val
  let g := gs[k]
  have length : pre.length = k.val :=
    List.length_take.trans (Nat.min_eq_left (Nat.le_of_lt k.isLt))
  have before (j : ℕ) (hj : j < B.length + k.val) :
      evalWire B gs x j = evalWire B pre x j := by
    have step := evalAppended B pre (gs.drop k.val) x j (by rwa [length])
    simpa only [pre, List.take_append_drop] using step
  have eq : gs = (pre ++ [g]) ++ gs.drop (k.val + 1) := by
    calc
      gs = gs.take (k.val + 1) ++ gs.drop (k.val + 1) := (List.take_append_drop _ _).symm
      _ = (pre ++ [g]) ++ gs.drop (k.val + 1) :=
        congrArg (fun tail => tail ++ gs.drop (k.val + 1))
          (List.take_succ_eq_append_getElem k.isLt)
  have suffix : evalWire B gs x (B.length + k.val) =
      evalWire B (pre ++ [g]) x (B.length + k.val) := by
    refine (congrArg (fun ls => evalWire B ls x (B.length + k.val)) eq).trans ?_
    exact evalAppended B (pre ++ [g]) (gs.drop (k.val + 1)) x _ (by simp [length])
  have atGate : evalWire B (pre ++ [g]) x (B.length + k.val) =
      gateVal (wireVals B pre x) g := by
    unfold evalWire
    change ((pre ++ [g]).foldl appendValue (B.map (fun f => f x))).getD _ false = _
    rw [List.foldl_append]
    change (wireVals B pre x ++ [gateVal (wireVals B pre x) g]).getD _ false = _
    rw [List.getD_append_right _ _ _ _ (by simp [wireLength, length]), wireLength, length]
    simp
  have a := before g.a (formed k).1
  have c := before g.b (formed k).2
  change _ = opValue g.op (evalWire B gs x g.a) (evalWire B gs x g.b)
  rw [suffix, atGate, a, c]
  cases h : g.op <;> simp [gateVal, evalWire, opValue, h]

theorem gateIndex {n : ℕ} (B : List ((Fin n → Bool) → Bool)) (gs : List Gate)
    (w : ℕ) (below : B.length ≤ w) (above : w < B.length + gs.length) :
    ∃ k : Fin gs.length, w = B.length + k.val :=
  ⟨⟨w - B.length, by omega⟩, by dsimp; omega⟩

private theorem opMonotone (o : Op) (allowed : o ≠ Op.not)
    {a a' c c' : Bool} (ab : a ≤ a') (cd : c ≤ c') :
    opValue o a c ≤ opValue o a' c' := by
  cases o with
  | not => exact False.elim (allowed rfl)
  | and =>
    cases a <;> cases a' <;> cases c <;> cases c' <;>
      simp_all [opValue, Bool.le_iff_imp]
  | or =>
    cases a <;> cases a' <;> cases c <;> cases c' <;>
      simp_all [opValue, Bool.le_iff_imp]

private theorem compMonotone {n : ℕ} (a : Fin n × Fin n)
    (x y : Fin n → Bool) (ordered : ∀ w, x w ≤ y w) (w : Fin n) :
    applyComp x a w ≤ applyComp y a w := by
  by_cases left : w = a.1
  · simpa [applyComp, left, opValue] using
      opMonotone Op.and (by decide) (ordered a.1) (ordered a.2)
  · by_cases right : w = a.2
    · have apart : a.2 ≠ a.1 := fun h => left (right.trans h)
      simpa [applyComp, right, apart, opValue] using
        opMonotone Op.or (by decide) (ordered a.1) (ordered a.2)
    · simpa [applyComp, left, right] using ordered w

private theorem runMonotone {n : ℕ} (N : Network n) (x y : Fin n → Bool)
    (ordered : ∀ w, x w ≤ y w) (w : Fin n) : run N x w ≤ run N y w := by
  induction N generalizing x y with
  | nil => exact ordered w
  | cons c N ih =>
    exact ih (applyComp x c) (applyComp y c) (compMonotone c x y ordered)

theorem evalMonotone {n : ℕ} (N : Network n) (gs : List Gate)
    (formed : WellFormed (bank N) gs) (positive : Positive gs)
    (x y : Fin n → Bool) (ordered : ∀ j, x j ≤ y j)
    (w : ℕ) (inside : w < (bank N).length + gs.length) :
    evalWire (bank N) gs x w ≤ evalWire (bank N) gs y w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases base : w < (bank N).length
    · rw [baseValue _ _ _ _ base, baseValue _ _ _ _ base]
      obtain ⟨t, _, l, eq⟩ := bankPrefix N _ (List.getElem_mem base)
      rw [eq]
      exact runMonotone (N.take t) x y ordered l
    · obtain ⟨k, rfl⟩ := gateIndex (bank N) gs w (Nat.le_of_not_gt base) inside
      rw [gateValue _ _ formed, gateValue _ _ formed]
      have ha := (formed k).1
      have hc := (formed k).2
      exact opMonotone gs[k].op (positive _ (List.getElem_mem k.isLt))
        (ih _ ha (ha.trans inside)) (ih _ hc (hc.trans inside))

theorem backgroundSafe {n : ℕ} (N : Network n) (gs : List Gate)
    (formed : WellFormed (bank N) gs) (positive : Positive gs)
    (b : Bool) (x : Fin n → Bool) (i : Fin n) (w : ℕ)
    (inside : w < (bank N).length + gs.length)
    (safe : evalWire (bank N) gs (pulse b x i) w ≠ b) :
    evalWire (bank N) gs x w ≠ b := by
  cases b with
  | false =>
    have order (j : Fin n) : pulse false x i j ≤ x j := by
      by_cases equal : j = i <;> simp [pulse, equal]
    have monotone := evalMonotone N gs formed positive _ _ order w inside
    cases a : evalWire (bank N) gs (pulse false x i) w <;>
      cases c : evalWire (bank N) gs x w <;> simp_all [Bool.le_iff_imp]
  | true =>
    have order (j : Fin n) : x j ≤ pulse true x i j := by
      by_cases equal : j = i <;> simp [pulse, equal]
    have monotone := evalMonotone N gs formed positive _ _ order w inside
    cases a : evalWire (bank N) gs x w <;>
      cases c : evalWire (bank N) gs (pulse true x i) w <;> simp_all [Bool.le_iff_imp]

def live {n : ℕ} (b : Bool) (x : Fin n → Bool) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => j ≠ i ∧ x j = !b

def phaseInput {n : ℕ} (b : Bool) (S : Finset (Fin n)) : Fin n → Bool :=
  fun j => if j ∈ S then b else !b

theorem pulse_phaseInput {n : ℕ} (b : Bool) (S : Finset (Fin n)) (j : Fin n) :
    pulse b (phaseInput b S) j = phaseInput b (insert j S) := by
  funext k
  by_cases equal : k = j <;> simp [pulse, phaseInput, equal, Finset.mem_insert]

theorem live_phaseInput {n : ℕ} (b : Bool) (S : Finset (Fin n)) (i : Fin n) :
    live b (phaseInput b S) i = (Finset.univ \ S).erase i := by
  ext j
  by_cases known : j ∈ S <;> cases b <;> simp [live, phaseInput, known]

theorem live_card_phaseInput {n : ℕ} (b : Bool) (S : Finset (Fin n)) (i : Fin n)
    (outside : i ∉ S) : (live b (phaseInput b S) i).card = n - 1 - S.card := by
  rw [live_phaseInput]
  have mem : i ∈ (Finset.univ \ S) := by simp [outside]
  rw [Finset.card_erase_of_mem mem, Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  simp only [Finset.card_univ, Fintype.card_fin]
  omega

private theorem flagCount {n : ℕ} (p : Fin n → Bool) :
    (List.finRange n).countP p = (Finset.univ.filter (fun j => p j = true)).card := by
  rw [List.countP_eq_length_filter]
  calc
    _ = ((List.finRange n).filter p).toFinset.card :=
      (List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)).symm
    _ = _ := by
      congr 1
      ext j
      simp [List.mem_finRange]

private theorem countPhaseOn {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (List.finRange n).countP (fun j => decide (j ≠ i) && phaseInput true S j) =
      (S.erase i).card := by
  rw [flagCount]
  congr 1
  ext j
  by_cases known : j ∈ S <;> simp [phaseInput, known, Finset.mem_erase]

private theorem countPhaseOff {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (List.finRange n).countP (fun j => decide (j ≠ i) && phaseInput false S j) =
      ((Finset.univ.erase i) \ S).card := by
  rw [flagCount]
  congr 1
  ext j
  by_cases known : j ∈ S <;> simp [phaseInput, known, Finset.mem_erase]

private theorem countPhase {n : ℕ} (b : Bool) (S : Finset (Fin n)) (i : Fin n)
    (outside : i ∉ S) :
    (List.finRange n).countP (fun j => decide (j ≠ i) && phaseInput b S j) =
      if b then S.card else n - 1 - S.card := by
  cases b with
  | false =>
    have subset : S ⊆ (Finset.univ : Finset (Fin n)).erase i := by
      intro j mem
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      exact outside mem
    rw [countPhaseOff, Finset.card_sdiff_of_subset subset,
      Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  | true =>
    rw [countPhaseOn, Finset.erase_eq_of_notMem outside]
    rfl

theorem del_ignores_pulse {n : ℕ} (b : Bool) (x : Fin n → Bool) (i : Fin n) (k : ℕ) :
    del i k (pulse b x i) = del i k x := by
  have pred : (fun j => decide (j ≠ i) && pulse b x i j) = (fun j => decide (j ≠ i) && x j) := by
    funext j
    by_cases equal : j = i <;> simp [pulse, equal]
  simp only [del, pred]

def stepRank (b : Bool) (n s : ℕ) : ℕ :=
  if b then s + 1 else n - 1 - s

theorem del_phase_hole {n : ℕ} (b : Bool) (S : Finset (Fin n)) (i : Fin n)
    (outside : i ∉ S) :
    del i (stepRank b n S.card) (pulse b (phaseInput b S) i) ≠ b := by
  rw [del_ignores_pulse, del, countPhase b S i outside]
  cases b <;> simp [stepRank]

theorem del_phase_hit {n : ℕ} (b : Bool) (S : Finset (Fin n)) (i j : Fin n)
    (outside : i ∉ S) (room : S.card + 1 < n) (active : j ∈ live b (phaseInput b S) i) :
    del i (stepRank b n S.card) (pulse b (phaseInput b S) j) = b := by
  have mem : j ≠ i ∧ j ∉ S := by simpa [live_phaseInput] using active
  have stillOutside : i ∉ insert j S := by simp [Ne.symm mem.1, outside]
  rw [pulse_phaseInput, del, countPhase b (insert j S) i stillOutside,
    Finset.card_insert_of_notMem mem.2]
  cases b <;> simp [stepRank] <;> omega

end Sorting32
namespace LaminarPacking

open Finset

def Good {α : Type*} (F : Finset (Finset α)) : Prop :=
  ∀ s ∈ F, ∀ t ∈ F, ∀ a ∈ s, a ∈ t → s ⊆ t ∨ t ⊆ s

def Barrier {α : Type*} (F : Finset (Finset α)) (U A B : Finset α) : Prop :=
  ∀ s ∈ F, ∀ a ∈ A, ∀ b ∈ B, a ∈ s → b ∈ s → U ⊆ s

lemma splitSet {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (h : Good F)
    (U : Finset α) (hu : 1 < U.card) : ∃ A B : Finset α,
    A.Nonempty ∧ B.Nonempty ∧ A ⊆ U ∧ B ⊆ U ∧ Disjoint A B ∧
    A.card + B.card = U.card ∧ Barrier F U A B := by
  classical
  let candidates := U.powerset.filter fun A => A ≠ U ∧
    (A.card = 1 ∨ ∃ s ∈ F, A = U ∩ s)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  have singleton : {x} ∈ candidates := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (by simpa using hx), ?_, Or.inl (by simp)⟩
    intro eq
    rw [← eq] at hu
    simp at hu
  obtain ⟨A,ha,maximal⟩ := Finset.exists_max_image candidates Finset.card ⟨_,singleton⟩
  have size := maximal _ singleton
  have sub := Finset.mem_powerset.mp (Finset.mem_filter.mp ha).1
  obtain ⟨ne,form⟩ := (Finset.mem_filter.mp ha).2
  have ap : A.Nonempty := Finset.card_pos.mp (by simpa using size)
  have bp : (U \ A).Nonempty := by
    obtain ⟨y,hy,hn⟩ := Finset.not_subset.mp (fun h => ne (Finset.Subset.antisymm sub h))
    exact ⟨y,Finset.mem_sdiff.mpr ⟨hy,hn⟩⟩
  refine ⟨A,U \ A,ap,bp,sub,Finset.sdiff_subset,Finset.disjoint_sdiff,
    ?_, ?_⟩
  · have := Finset.card_sdiff_add_card_eq_card sub
    omega
  · intro s hs a ha' b hb has hbs
    by_contra hn
    have proper : U ∩ s ≠ U := by
      intro eq
      exact hn (eq ▸ Finset.inter_subset_right (s₁ := U) (s₂ := s))
    have member : U ∩ s ∈ candidates := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_left,proper,Or.inr ⟨s,hs,rfl⟩⟩
    have ass : A ⊆ s := by
      rcases form with one | ⟨t,ht,eq⟩
      · obtain ⟨u,eu⟩ := Finset.card_eq_one.mp one
        subst A
        exact Finset.singleton_subset_iff.mpr ((Finset.mem_singleton.mp ha') ▸ has)
      · have hat : a ∈ t := (Finset.mem_inter.mp (eq ▸ ha')).2
        rcases h t ht s hs a hat has with sm | lg
        · exact eq ▸ fun _ hi => sm (Finset.mem_inter.mp hi).2
        · exact False.elim ((Finset.mem_sdiff.mp hb).2 (eq ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hb).1,lg hbs⟩))
    have lt : A ⊂ U ∩ s := Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => Finset.mem_inter.mpr ⟨sub hi,ass hi⟩,by
      intro eq
      exact (Finset.mem_sdiff.mp hb).2 (eq ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hb).1,hbs⟩)⟩
    exact (Nat.not_lt_of_ge (maximal _ member)) (Finset.card_lt_card lt)

def Sparse {α : Type*} (F : Finset (Finset α)) (i : α) (W : Finset α) : Prop :=
  ∀ s ∈ F, i ∉ s → ∀ a ∈ W, ∀ b ∈ W, a ∈ s → b ∈ s → a = b

lemma packed {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (h : Good F)
    (U : Finset α) (hu : U.Nonempty) : ∃ i ∈ U, ∃ W ⊆ U,
    i ∉ W ∧ U.card ≤ 2 ^ W.card ∧ Sparse F i W := by
  classical
  by_cases small : U.card ≤ 1
  · obtain ⟨i,hi⟩ := hu
    exact ⟨i,hi,∅,Finset.empty_subset _,by simp,by simpa using small,by simp [Sparse]⟩
  · obtain ⟨A,B,ha,hb,au,bu,dj,size,bar⟩ := splitSet F h U (by omega)
    have extend (V Z : Finset α) (hv : V.Nonempty) (hz : Z.Nonempty) (vu : V ⊆ U)
        (zu : Z ⊆ U) (apart : Disjoint V Z) (two : U.card ≤ V.card + V.card)
        (ltu : V.card < U.card) (barrier : Barrier F U V Z) :
        ∃ i ∈ U, ∃ W ⊆ U, i ∉ W ∧ U.card ≤ 2 ^ W.card ∧ Sparse F i W := by
      obtain ⟨i,hi,W,wv,noti,pow,sparse⟩ := packed F h V hv
      obtain ⟨z,hz'⟩ := hz
      have az (x : α) (hx : x ∈ V) : x ≠ z := fun e => Finset.disjoint_left.mp apart (e ▸ hx) hz'
      have fresh : z ∉ W := fun hw => az z (wv hw) rfl
      refine ⟨i,vu hi,insert z W,Finset.insert_subset (zu hz') (wv.trans vu),by simp [az i hi,noti],?_,?_⟩
      · rw [Finset.card_insert_of_notMem fresh,pow_succ]
        omega
      · intro s hs hno a hwa b hwb has hbs
        rcases Finset.mem_insert.mp hwa with rfl | wa <;> rcases Finset.mem_insert.mp hwb with rfl | wb
        · rfl
        · exact (hno (barrier s hs b (wv wb) _ hz' hbs has (vu hi))).elim
        · exact (hno (barrier s hs a (wv wa) _ hz' has hbs (vu hi))).elim
        · exact sparse s hs hno a wa b wb has hbs
    have pa := Finset.card_pos.mpr ha
    have pb := Finset.card_pos.mpr hb
    by_cases heavy : B.card ≤ A.card
    · exact extend A B ha hb au bu dj (by omega) (by omega) bar
    · exact extend B A hb ha bu au dj.symm (by omega) (by omega)
        (fun s hs b hb' a ha' hbs has => bar s hs a ha' b hb' has hbs)
termination_by U.card

end LaminarPacking

namespace GatePacking

lemma trace {α : Type*} (base n : ℕ) (R : α → ℕ → Prop) (a b : ℕ → ℕ)
    (bounds : ∀ k < n, a k < base + k ∧ b k < base + k)
    (step : ∀ k < n, ∀ j, R j (base+k) → R j (a k) ∨ R j (b k))
    (m : ℕ) (mle : m ≤ n) (V : Finset ℕ) (vb : ∀ q ∈ V, q < base + m) :
    ∃ B : Finset ℕ, (∀ q ∈ B, q < base) ∧ B.card ≤ V.card + m ∧
      ∀ j, (∃ q ∈ V, R j q) → ∃ q ∈ B, R j q := by
  classical
  induction m generalizing V with
  | zero => exact ⟨V,by simpa using vb,by simp,fun _ e => e⟩
  | succ k ih =>
    by_cases hw : base+k ∈ V
    · let V' := insert (a k) (insert (b k) (V.erase (base+k)))
      have hn : k < n := by omega
      have small : ∀ q ∈ V', q < base + k := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact (bounds _ hn).1
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact (bounds _ hn).2
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
        have := vb _ mem
        omega
      obtain ⟨B,hB,sz,replay⟩ := ih (by omega) V' small
      refine ⟨B,hB,?_,?_⟩
      · have h₁ := Finset.card_insert_le (a k) (insert (b k) (V.erase (base+k)))
        have h₂ := Finset.card_insert_le (b k) (V.erase (base+k))
        have h₃ := Finset.card_erase_add_one hw
        dsimp only [V'] at sz
        omega
      · rintro j ⟨q,hq,r⟩
        apply replay
        by_cases eq : q = base+k
        · rcases step k hn j (eq ▸ r) with ra | rb
          · exact ⟨_,Finset.mem_insert_self _ _,ra⟩
          · exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),rb⟩
        · exact ⟨q,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨eq,hq⟩)),r⟩
    · obtain ⟨B,hB,sz,hr⟩ := ih (by omega) V (by
        intro q hq
        have := vb q hq
        have ne : q ≠ base+k := fun eq => hw (eq ▸ hq)
        omega)
      exact ⟨B,hB,by omega,hr⟩

lemma lower {α : Type*} [DecidableEq α] (base n : ℕ) (R : α → ℕ → Prop) (a b : ℕ → ℕ)
    (bounds : ∀ k < n, a k < base + k ∧ b k < base + k)
    (step : ∀ k < n, ∀ j, R j (base+k) → R j (a k) ∨ R j (b k))
    (W : Finset α) (w : ℕ) (hw : w < base+n) (full : ∀ j ∈ W, R j w)
    (thin : ∀ q < base, ∀ j ∈ W, ∀ k ∈ W, R j q → R k q → j = k) : W.card ≤ n+1 := by
  classical
  obtain ⟨B,hB,count,cover⟩ := trace base n R a b bounds step n le_rfl {w}
    (fun q hq => Finset.mem_singleton.mp hq ▸ hw)
  have choice (j : ↥W) : ∃ q ∈ B, R j q := cover j ⟨w,by simp,full _ j.property⟩
  choose pick member hits using choice
  let sel (j : ↥W) : ↥B := ⟨pick j,member j⟩
  have inj : Function.Injective sel := by
    intro j k eq
    have same : pick j = pick k := congrArg Subtype.val eq
    exact Subtype.ext (thin _ (hB _ (member k)) j j.property k k.property (same ▸ hits j) (hits k))
  have card : W.card ≤ B.card := by simpa using Fintype.card_le_of_injective sel inj
  simp only [Finset.card_singleton] at count
  omega

end GatePacking

open PEqualNP.ComparatorBank Sorting32

private lemma passes (b : Bool) (op : Op) (pos : op ≠ .not) : ∀ a c d e : Bool,
    opValue op a c ≠ b → opValue op d e = b → (a ≠ b ∧ d = b) ∨ (c ≠ b ∧ e = b) := by
  cases op <;> cases b <;> first | decide | contradiction

lemma phaseBound {n : ℕ} (N : Network n) (b : Bool) (S : Finset (Fin n))
    (room : S.card + 1 < n) : ∃ i : Fin n, ∀ gs : List Gate,
      WellFormed (bank N) gs → Positive gs → Computes (bank N) gs (del i (stepRank b n S.card)) →
      Nat.clog 2 (n-S.card) - 1 ≤ gs.length := by
  classical
  let x := phaseInput b S
  let U := (Finset.univ : Finset (Fin n)) \ S
  let mask := fun f => (support b x f).toFinset
  let F := (bank N).toFinset.image mask
  have good : LaminarPacking.Good F := by
    rintro a ha c hc j hj hj'
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hc
    simpa [mask] using bankLaminar b x N f g (List.mem_toFinset.mp hf) (List.mem_toFinset.mp hg) j
      (Set.mem_toFinset.mp hj) (Set.mem_toFinset.mp hj')
  have ucard : U.card = n-S.card := by simp [U,Finset.card_sdiff_of_subset]
  obtain ⟨i,hi,W,wu,iw,pow,thin⟩ := LaminarPacking.packed F good U (Finset.card_pos.mp (by omega))
  have outside : i ∉ S := (Finset.mem_sdiff.mp hi).2
  refine ⟨i,?_⟩
  intro gs formed positive computes
  obtain ⟨o,ho,output⟩ := computes
  let v (j : Fin n) (w : ℕ) := evalWire (bank N) gs (pulse b x j) w
  let R (j : Fin n) (w : ℕ) := v i w ≠ b ∧ v j w = b
  let G (j : ℕ) := gs.getD j ⟨.and,0,0⟩
  have get (k : ℕ) (hk : k < gs.length) : G k = gs[k] := List.getD_eq_getElem _ _ hk
  have bound (k : ℕ) (hk : k < gs.length) : (G k).a < (bank N).length + k ∧ (G k).b < (bank N).length + k := by
    rw [get k hk]; exact formed ⟨k,hk⟩
  have step (k : ℕ) (hk : k < gs.length) (j : Fin n) (r : R j ((bank N).length+k)) :
      R j (G k).a ∨ R j (G k).b := by
    have gate (l : Fin n) : v l ((bank N).length + k) = opValue gs[k].op (v l gs[k].a) (v l gs[k].b) :=
      gateValue _ gs formed _ ⟨k,hk⟩
    have left := r.1; have right := r.2
    change v i _ ≠ b at left; change v j _ = b at right
    rw [gate] at left right
    rw [get k hk]
    exact passes b _ (positive _ (List.getElem_mem hk)) _ _ _ _ left right
  have full (j) (hj : j ∈ W) : R j o := by
    have livej : j ∈ live b x i := by
      rw [live_phaseInput]; exact Finset.mem_erase.mpr ⟨fun eq => iw (eq ▸ hj),wu hj⟩
    change evalWire _ _ _ o ≠ b ∧ evalWire _ _ _ o = b
    rw [output,output]
    exact ⟨del_phase_hole b S i outside,del_phase_hit b S i j outside room livej⟩
  have each (q) (hq : q < (bank N).length) (j) (hj : j ∈ W) (r : R j q) :
      i ∉ mask (bank N)[q] ∧ j ∈ mask (bank N)[q] := by
    have a := r.1; have c := r.2
    change evalWire _ _ _ _ ≠ b at a; change evalWire _ _ _ _ = b at c
    have bg := backgroundSafe N gs formed positive b x i q (by omega) a
    rw [baseValue _ _ _ _ hq] at a c bg
    have free : x j = !b := by simp [x,phaseInput,(Finset.mem_sdiff.mp (wu hj)).2]
    exact ⟨fun hm => a (Set.mem_toFinset.mp hm).2.2,Set.mem_toFinset.mpr ⟨free,bg,c⟩⟩
  have count := GatePacking.lower _ gs.length R (fun j => (G j).a) (fun j => (G j).b) bound step W o ho full (by
    intro q hq j hj k hk rj rk
    exact thin _ (Finset.mem_image.mpr ⟨(bank N)[q],List.mem_toFinset.mpr (List.getElem_mem hq),rfl⟩)
      (each q hq j hj rj).1 j hj k hk (each q hq j hj rj).2 (each q hq k hk rk).2)
  have low := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr pow
  rw [ucard] at low
  omega

lemma ranks {n : ℕ} (N : Network n) (k : ℕ) (hk : 1 ≤ k) (kn : k ≤ n-1) (hn : 0 < n) :
    ∃ i : Fin n, ∀ gs : List Gate, WellFormed (bank N) gs → Positive gs → Computes (bank N) gs (del i k) →
      Nat.clog 2 (max (n-k+1) (k+1)) - 1 ≤ gs.length := by
  classical
  have run (b : Bool) (t : ℕ) (room : t + 1 < n) (rank : stepRank b n t = k)
      (width : n-t = max (n-k+1) (k+1)) :
      ∃ i : Fin n, ∀ gs : List Gate, WellFormed (bank N) gs → Positive gs → Computes (bank N) gs (del i k) →
        Nat.clog 2 (max (n-k+1) (k+1)) - 1 ≤ gs.length := by
    obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := t) (by simp; omega)
    have proof := phaseBound N b S (by omega)
    rw [hs, rank, width] at proof
    exact proof
  by_cases side : k+1 ≤ n-k+1
  · apply run true (k-1) (by omega) (by simp [stepRank]; omega)
    rw [max_eq_left side]; omega
  · apply run false (n-1-k) (by omega) (by simp [stepRank]; omega)
    rw [max_eq_right (by omega)]; omega

end PEqualNP.Outside.L_meta_95797

theorem PEqualNP.Outside.L_meta_95797 : (∀ (n : Nat) (N : PEqualNP.ComparatorBank.Network n), PEqualNP.ComparatorBank.Sorts N →
  ∀ k : Nat, 1 ≤ k → k ≤ n - 1 →
    ∃ i : Fin n, ∀ gates : List PEqualNP.ComparatorBank.Gate,
      PEqualNP.ComparatorBank.WellFormed (PEqualNP.ComparatorBank.bank N) gates →
      PEqualNP.ComparatorBank.Positive gates →
      PEqualNP.ComparatorBank.Computes (PEqualNP.ComparatorBank.bank N) gates (PEqualNP.ComparatorBank.del i k) →
      Nat.clog 2 (max (n - k + 1) (k + 1)) - 1 ≤ gates.length) := by
  intro n N _ k hk kn
  exact PEqualNP.Outside.L_meta_95797.ranks N k hk kn (by omega)
