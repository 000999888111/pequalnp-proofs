import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126859__k12.Local
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (x : Fin 6 → Bool) : Bool :=
  (14699760182566916437 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [9]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [11]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [16, 15]⟩], 17⟩

set_option maxHeartbeats 15000000 in
theorem upper12 : HasCircuitSize 6 target 12 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · simp [FanInTwo, witness]
  · exact (by decide +kernel :
      ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x)

end PEqualNP.Outside.V_meta_126859__k12.Local

namespace PEqualNP.Outside.V_meta_126859__k12.Local

open PEqualNP.Library.LRAT.LinkN

def falls (x y : Bool) : Prop := x = true ∧ y = false

def inputsOrdered (n r t : Nat) : Prop :=
  ∀ i : Fin n, r.testBit i.val = true → t.testBit i.val = true

theorem falls_at_monotone_gate {op : Nat} (hop : op ≠ 3) {a b c d : Bool}
    (h : falls (gfun op a b) (gfun op c d)) : falls a c ∨ falls b d := by
  by_cases h0 : op = 0
  · subst op
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all [falls, gfun]
  by_cases h1 : op = 1
  · subst op
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all [falls, gfun]
  simp [gfun, h0, h1, hop, falls] at h

theorem falling_not_before {n s : Nat} {g : Nat → Bool} {R : Nat → Prop} {M : Model}
    (v : Valid n s g R M) {r t : Nat} (hr : R r) (ht : R t) (hrows : inputsOrdered n r t)
    (bound k : Nat) (hs : bound ≤ s)
    (hd : falls (M.sv n bound k r) (M.sv n bound k t)) :
    ∃ p, p < bound ∧ M.op p = 3 ∧ falls (M.w p r) (M.w p t) := by
  induction bound using Nat.strong_induction_on generalizing k with
  | ind bound ih =>
    by_cases hk : k < n
    · have hh : r.testBit k = true ∧ t.testBit k = false := by
        simpa [Model.sv, hk, falls] using hd
      have htrue := hrows ⟨k, hk⟩ hh.1
      simp [hh.2] at htrue
    by_cases hb : k < n + bound
    · let j := k - n
      have hj : j < bound := by dsimp [j]; omega
      have hjs : j < s := by omega
      have hgate : falls (M.w j r) (M.w j t) := by
        simpa [Model.sv, hk, hb, j] using hd
      by_cases hop : M.op j = 3
      · exact ⟨j, hj, hop, hgate⟩
      rw [v.w_eq j hjs r hr, v.w_eq j hjs t ht] at hgate
      rcases falls_at_monotone_gate hop hgate with hleft | hright
      · obtain ⟨p, hp, hn, hf⟩ := ih j hj (M.s1 j) (by omega) hleft
        exact ⟨p, lt_trans hp hj, hn, hf⟩
      · obtain ⟨p, hp, hn, hf⟩ := ih j hj (M.s2 j) (by omega) hright
        exact ⟨p, lt_trans hp hj, hn, hf⟩
    · simp [Model.sv, hk, hb, falls] at hd

theorem two_nots_of_drops {n s : Nat} {g : Nat → Bool} {R : Nat → Prop} {M : Model}
    (v : Valid n s g R M) {a b c d : Nat} (ha : R a) (hb : R b) (hc : R c) (hd : R d)
    (hab : inputsOrdered n a b) (hbc : inputsOrdered n b c) (hcd : inputsOrdered n c d)
    (hfirst : falls (g a) (g b)) (hsecond : falls (g c) (g d)) :
    ∃ i j, i < j ∧ j < s ∧ M.op i = 3 ∧ M.op j = 3 := by
  have firstOut : falls (M.sv n s M.so a) (M.sv n s M.so b) := by
    simpa only [v.out_eq a ha, v.out_eq b hb] using hfirst
  have secondOut : falls (M.sv n s M.so c) (M.sv n s M.so d) := by
    simpa only [v.out_eq c hc, v.out_eq d hd] using hsecond
  obtain ⟨p, hps, hp, hpf⟩ := falling_not_before v ha hb hab s M.so (by omega) firstOut
  obtain ⟨q, hqs, hq, hqf⟩ := falling_not_before v hc hd hcd s M.so (by omega) secondOut
  rcases lt_trichotomy p q with hpq | heq | hqp
  · exact ⟨p, q, hpq, hqs, hp, hq⟩
  · subst q
    have hlow := hpf.2
    have hhigh := hqf.1
    rw [v.w_eq p hps b hb, hp] at hlow
    rw [v.w_eq p hps c hc, hp] at hhigh
    have middle : falls (M.sv n p (M.s1 p) b) (M.sv n p (M.s1 p) c) :=
      ⟨by simpa [gfun] using hlow, by simpa [gfun] using hhigh⟩
    obtain ⟨i, hi, hop, _⟩ := falling_not_before v hb hc hbc p (M.s1 p) (by omega) middle
    exact ⟨i, p, hi, hps, hop, hp⟩
  · exact ⟨q, p, hqp, hps, hq, hp⟩

def circuitRows (r : Nat) : Bool :=
  rowFun 6 (fun x => (14699760182566916437 : Nat).testBit
    (PEqualNP.MetaComplexity.tableIndex x)) r

theorem model_two_nots {s : Nat} {M : Model} (v : Valid 6 s circuitRows (fun _ => True) M) :
    ∃ i j, i < j ∧ j < s ∧ M.op i = 3 ∧ M.op j = 3 := by
  apply two_nots_of_drops v (a := 0) (b := 1) (c := 43) (d := 47)
  all_goals first | trivial | (unfold inputsOrdered; decide +kernel)

theorem normal_model_of_size {s : Nat}
    (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x =>
      (14699760182566916437 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) s) :
    ∃ M, Valid 6 s circuitRows (fun _ => True) M ∧ NF 6 s M := by
  obtain ⟨C, hC, hs, hev⟩ := h
  apply exists_nf
  exact ⟨_, valid_ofCirc 6 s circuitRows (fun _ => True) C hC hs (fun r _ => hev _)⟩

end PEqualNP.Outside.V_meta_126859__k12.Local

namespace PEqualNP.Outside.V_meta_126859__k12.Local

open PEqualNP.Library.LRAT.LinkN

def parents (n : Nat) (M : Model) (j : Nat) : Finset Nat :=
  ({M.s1 j, M.s2 j} : Finset Nat).filter (fun k => k < n + j)

def readEdge (n s : Nat) (M : Model) (u w : Nat) : Prop :=
  ∃ j, j < s ∧ w = n + j ∧ u ∈ parents n M j

def wireValue (n : Nat) (M : Model) (k row : Nat) : Bool :=
  if k < n then row.testBit k else M.w (k - n) row

theorem source_value (n : Nat) (M : Model) (j k r : Nat) :
    M.sv n j k r = if k < n + j then wireValue n M k r else false := by
  by_cases hi : k < n
  · have hj : k < n + j := by omega
    simp [Model.sv, wireValue, hi, hj]
  · simp [Model.sv, wireValue, hi]

theorem parent_properties {n : Nat} {M : Model} {j k : Nat} :
    k ∈ parents n M j ↔ (k = M.s1 j ∨ k = M.s2 j) ∧ k < n + j := by
  simp [parents]

theorem edge_increases {n s : Nat} {M : Model} {u w : Nat} (he : readEdge n s M u w) : u < w := by
  obtain ⟨j, _, rfl, hj⟩ := he
  exact (parent_properties.mp hj).2

theorem source_difference {n : Nat} {M : Model} {j k r t : Nat}
    (h : M.sv n j k r ≠ M.sv n j k t) :
    k < n + j ∧ wireValue n M k r ≠ wireValue n M k t := by
  by_cases hk : k < n + j
  · exact ⟨hk, by simpa [source_value, hk] using h⟩
  · simp [source_value, hk] at h

theorem different_parent {n s : Nat} {g : Nat → Bool} {R : Nat → Prop} {M : Model}
    (v : Valid n s g R M) {r t : Nat} (hr : R r) (ht : R t)
    {j : Nat} (hj : j < s) (hd : M.w j r ≠ M.w j t) :
    ∃ u ∈ parents n M j, wireValue n M u r ≠ wireValue n M u t := by
  by_cases h1 : M.sv n j (M.s1 j) r = M.sv n j (M.s1 j) t
  · have h2 : M.sv n j (M.s2 j) r ≠ M.sv n j (M.s2 j) t := by
      intro h2
      apply hd
      rw [v.w_eq j hj r hr, v.w_eq j hj t ht, h1, h2]
    obtain ⟨hlt, hdiff⟩ := source_difference h2
    exact ⟨_, parent_properties.mpr ⟨Or.inr rfl, hlt⟩, hdiff⟩
  · obtain ⟨hlt, hdiff⟩ := source_difference h1
    exact ⟨_, parent_properties.mpr ⟨Or.inl rfl, hlt⟩, hdiff⟩

def pathAfterCut (n s : Nat) (M : Model) (cut : Nat → Prop) : Nat → Nat → Prop :=
  Relation.ReflTransGen (fun u w => readEdge n s M u w ∧ ¬ cut w)

theorem trace_wire {n s : Nat} {M : Model} (cut property : Nat → Prop)
    (back : ∀ w, property w → ¬ cut w → ∃ u, readEdge n s M u w ∧ property u)
    (w : Nat) (hw : property w) :
    ∃ u, cut u ∧ property u ∧ pathAfterCut n s M cut u w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hc : cut w
    · exact ⟨w, hc, hw, .refl⟩
    obtain ⟨z, he, hz⟩ := back w hw hc
    obtain ⟨u, hu, hp, hpath⟩ := ih z (edge_increases he) hz
    exact ⟨u, hu, hp, hpath.tail ⟨he, hc⟩⟩

theorem trace_difference {n s : Nat} {M : Model} {g : Nat → Bool} {R : Nat → Prop}
    (v : Valid n s g R M) {r t : Nat} (hr : R r) (ht : R t) (cut : Nat → Prop)
    {w : Nat} (hw : w < n + s) (hd : wireValue n M w r ≠ wireValue n M w t) :
    ∃ u, (u < n ∨ cut u) ∧ wireValue n M u r ≠ wireValue n M u t ∧
      pathAfterCut n s M (fun k => k < n ∨ cut k) u w := by
  let P := fun k => k < n + s ∧ wireValue n M k r ≠ wireValue n M k t
  have back : ∀ k, P k → ¬ (k < n ∨ cut k) → ∃ u, readEdge n s M u k ∧ P u := by
    intro k h hk
    obtain ⟨hs, hne⟩ := h
    have hn : ¬ k < n := fun h => hk (Or.inl h)
    have hj : k - n < s := by omega
    have hg : M.w (k - n) r ≠ M.w (k - n) t := by simpa [wireValue, hn] using hne
    obtain ⟨u, hpar, hu⟩ := different_parent v hr ht hj hg
    have he : readEdge n s M u k := ⟨k - n, hj, by omega, hpar⟩
    exact ⟨u, he, lt_trans (edge_increases he) hs, hu⟩
  obtain ⟨u, hcut, hprop, hpath⟩ := trace_wire (fun k => k < n ∨ cut k) P back w ⟨hw, hd⟩
  exact ⟨u, hcut, hprop.2, hpath⟩

def readerCount (n s : Nat) (M : Model) (k : Nat) : Nat :=
  ∑ j ∈ Finset.range s, if k ∈ parents n M j then 1 else 0

def negations (s : Nat) (M : Model) : Nat :=
  ∑ j ∈ Finset.range s, if M.op j = 3 then 1 else 0

def paddingCount (n s : Nat) (M : Model) : Nat :=
  ∑ j ∈ Finset.range s, if M.pad n j then 1 else 0

theorem count_edges (n s : Nat) (M : Model) :
    (∑ k ∈ Finset.range (n + s), readerCount n s M k) =
      ∑ j ∈ Finset.range s, (parents n M j).card := by
  unfold readerCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hfilter : (Finset.range (n + s)).filter (fun k => k ∈ parents n M j) = parents n M j := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hk
    have hk' := (parent_properties.mp hk).2
    have hj' := Finset.mem_range.mp hj
    omega
  calc
    (∑ k ∈ Finset.range (n + s), if k ∈ parents n M j then 1 else 0) =
        ∑ _ ∈ (Finset.range (n + s)).filter (fun k => k ∈ parents n M j), 1 := by
          rw [Finset.sum_filter]
    _ = (parents n M j).card := by rw [hfilter]; simp

theorem parent_count {n s : Nat} {g : Nat → Bool} {R : Nat → Prop} {M : Model}
    (v : Valid n s g R M) (nf : NF n s M) {j : Nat} (hj : j < s) :
    (parents n M j).card + (if M.op j = 3 then 1 else 0) +
      (if M.pad n j then 1 else 0) + (if M.pad n j then 1 else 0) = 2 := by
  by_cases hpad : M.pad n j
  · obtain ⟨hop, h1, h2⟩ := hpad
    simp [parents, Model.pad, hop, h1, h2]
  obtain ⟨hne1, hne2⟩ := nf.noF j hj hpad
  have h1 : M.s1 j < n + j := lt_of_le_of_ne (v.s1_le j hj) hne1
  have h2 : M.s2 j < n + j := lt_of_le_of_ne (v.s2_le j hj) hne2
  have par : parents n M j = {M.s1 j, M.s2 j} := by
    ext k
    rw [parent_properties]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact And.left
    · intro h
      refine ⟨h, ?_⟩
      rcases h with rfl | rfl
      · exact h1
      · exact h2
  by_cases hnot : M.op j = 3
  · simp [par, v.not_eq j hj hnot, hnot, hpad]
  have hne : M.s1 j ≠ M.s2 j := by
    rcases nf.ord j hj hpad with h | h
    · exact ne_of_lt h
    · exact (hnot h.1).elim
  simp [par, hne, hnot, hpad]

theorem wiring_count {n s : Nat} {M : Model} {g : Nat → Bool} {R : Nat → Prop}
    (v : Valid n s g R M) (nf : NF n s M) :
    (∑ k ∈ Finset.range (n + s), readerCount n s M k) + negations s M +
      paddingCount n s M + paddingCount n s M = 2 * s := by
  rw [count_edges]
  unfold negations paddingCount
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _j ∈ Finset.range s, 2 := Finset.sum_congr rfl
      (fun j hj => parent_count v nf (Finset.mem_range.mp hj))
    _ = 2 * s := by simp [Nat.mul_comm]

end PEqualNP.Outside.V_meta_126859__k12.Local

namespace PEqualNP.Outside.V_meta_126859__k12.Local

open PEqualNP.Library.LRAT.LinkN

def essentialInputs (n : Nat) (g : Nat → Bool) (R : Nat → Prop) : Prop :=
  ∀ i : Fin n, ∃ r t, R r ∧ R t ∧ g r ≠ g t ∧
    ∀ k : Fin n, k ≠ i → r.testBit k.val = t.testBit k.val

def flipBase (i : Fin 6) : Nat := [0, 8, 41, 2, 41, 0].getD i.val 0

theorem target_essential : essentialInputs 6 circuitRows (fun _ => True) := by
  have h : ∀ i : Fin 6, circuitRows (flipBase i) ≠ circuitRows (flipBase i + 2 ^ i.val) ∧
      ∀ k : Fin 6, k ≠ i → (flipBase i).testBit k.val = (flipBase i + 2 ^ i.val).testBit k.val :=
    by decide +kernel
  intro i
  exact ⟨_, _, trivial, trivial, (h i).1, (h i).2⟩

theorem reader_positive {n s : Nat} {M : Model} {k j : Nat} (hj : j < s)
    (hk : k ∈ parents n M j) : 1 ≤ readerCount n s M k := by
  unfold readerCount
  have h := Finset.single_le_sum (f := fun q => if k ∈ parents n M q then 1 else 0)
    (fun q _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
  simpa [hk] using h

theorem every_input_read {n s : Nat} {g : Nat → Bool} {R : Nat → Prop} {M : Model}
    (v : Valid n s g R M) (hess : essentialInputs n g R) {i : Nat} (hi : i < n) :
    i = M.so ∨ 1 ≤ readerCount n s M i := by
  obtain ⟨r, t, hr, ht, hd, hbits⟩ := hess ⟨i, hi⟩
  have hout : M.sv n s M.so r ≠ M.sv n s M.so t := by
    rw [v.out_eq r hr, v.out_eq t ht]
    exact hd
  obtain ⟨hs, hdiff⟩ := source_difference hout
  obtain ⟨u, hu, hval, hp⟩ := trace_difference v hr ht (fun _ => False) hs hdiff
  have hun : u < n := hu.elim id False.elim
  have hui : u = i := by
    by_contra hne
    have hh := hbits ⟨u, hun⟩ (fun he => hne (congrArg Fin.val he))
    exact hval (by simpa [wireValue, hun] using hh)
  subst u
  rcases hp.cases_head with heq | ⟨w, he, _⟩
  · exact Or.inl heq
  · obtain ⟨j, hj, _, hpar⟩ := he.1
    exact Or.inr (reader_positive hj hpar)

def accountedReaders (n s : Nat) (M : Model) (k : Nat) : Nat :=
  readerCount n s M k + (if k = M.so then 1 else 0) +
    if n ≤ k ∧ M.pad n (k - n) then 1 else 0

theorem all_wires_accounted {n s : Nat} {M : Model} {g : Nat → Bool} {R : Nat → Prop}
    (v : Valid n s g R M) (nf : NF n s M) (hess : essentialInputs n g R)
    {k : Nat} (hk : k < n + s) : 1 ≤ accountedReaders n s M k := by
  unfold accountedReaders
  by_cases hi : k < n
  · rcases every_input_read v hess hi with h | h
    · simp [h] <;> omega
    · omega
  let j := k - n
  have hj : j < s := by dsimp [j]; omega
  have hwire : k = n + j := by dsimp [j]; omega
  by_cases hpad : M.pad n j
  · have hh : n ≤ k ∧ M.pad n (k - n) := ⟨by omega, hpad⟩
    simp [hh]
  by_cases hearly : j + 1 < s
  · obtain ⟨q, hjq, hqs, hread⟩ := nf.used j hearly hpad
    have hpar : k ∈ parents n M q := by
      apply parent_properties.mpr
      refine ⟨?_, by omega⟩
      rw [hwire]
      exact hread.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
    have hpos := reader_positive hqs hpar
    omega
  have hlast : s - 1 = j := by omega
  rcases nf.out (by omega : 0 < s) with hout | hpadLast
  · have h : k = M.so := by omega
    simp [h] <;> omega
  · exact (hpad (hlast ▸ hpadLast)).elim

theorem sum_accounted (n s : Nat) (M : Model) (hs : M.so < n + s) :
    (∑ k ∈ Finset.range (n + s), accountedReaders n s M k) =
    (∑ k ∈ Finset.range (n + s), readerCount n s M k) + 1 + paddingCount n s M := by
  unfold accountedReaders
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hout : (∑ k ∈ Finset.range (n + s), if k = M.so then 1 else 0) = 1 := by simp [hs]
  rw [hout]
  congr 1
  rw [Finset.sum_range_add]
  have raw : (∑ k ∈ Finset.range n, if n ≤ k ∧ M.pad n (k - n) then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [Nat.not_le.mpr (Finset.mem_range.mp hk)]
  simp [raw, paddingCount]

def totalExcess (n s : Nat) (M : Model) : Nat :=
  ∑ k ∈ Finset.range (n + s), (accountedReaders n s M k - 1)

theorem circuit_budget {n s : Nat} {g : Nat → Bool} {R : Nat → Prop} {M : Model}
    (v : Valid n s g R M) (nf : NF n s M) (hess : essentialInputs n g R)
    (hout : M.so < n + s) :
    n + negations s M + paddingCount n s M + totalExcess n s M = s + 1 := by
  have balance : totalExcess n s M + (n + s) =
      ∑ k ∈ Finset.range (n + s), accountedReaders n s M k := by
    have h : (∑ k ∈ Finset.range (n + s), ((accountedReaders n s M k - 1) + 1)) =
        ∑ k ∈ Finset.range (n + s), accountedReaders n s M k := by
      apply Finset.sum_congr rfl
      intro k hk
      have := all_wires_accounted v nf hess (Finset.mem_range.mp hk)
      omega
    rw [Finset.sum_add_distrib] at h
    simpa [totalExcess] using h
  have wired := wiring_count v nf
  rw [sum_accounted n s M hout] at balance
  omega

theorem two_negations_count {s : Nat} {M : Model} (v : Valid 6 s circuitRows (fun _ => True) M) :
    2 ≤ negations s M := by
  obtain ⟨i, j, hij, hjs, hi, hj⟩ := model_two_nots v
  let gates := (Finset.range s).filter (fun k => M.op k = 3)
  have count : negations s M = gates.card := by
    unfold negations gates
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hsub : ({i, j} : Finset Nat) ⊆ gates := by
    intro k hk
    have his := lt_trans hij hjs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [gates, *]
  rw [count]
  simpa [ne_of_lt hij] using Finset.card_le_card hsub

theorem four_excess_at_eleven {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M)
    (nf : NF 6 11 M) : totalExcess 6 11 M + paddingCount 6 11 M ≤ 4 := by
  have hout : M.sv 6 11 M.so 0 ≠ M.sv 6 11 M.so 1 := by
    rw [v.out_eq 0 trivial, v.out_eq 1 trivial]
    decide +kernel
  have budget := circuit_budget v nf target_essential (source_difference hout).1
  have nots := two_negations_count v
  omega

end PEqualNP.Outside.V_meta_126859__k12.Local

namespace PEqualNP.Outside.V_meta_126859__k12.Local

open PEqualNP.Library.LRAT.LinkN

def passBit (op : Nat) (b : Bool) : Bool := if op = 3 then !b else b

def signedEdge (n s : Nat) (M : Model) (p q : Nat × Bool) : Prop :=
  readEdge n s M p.1 q.1 ∧ q.2 = passBit (M.op (q.1 - n)) p.2

abbrev signedPath (n s : Nat) (M : Model) := Relation.ReflTransGen (signedEdge n s M)

def forcedEdge (n s : Nat) (M : Model) (u w : Nat) : Prop :=
  readEdge n s M u w ∧ ∀ y, readEdge n s M u y → y = w

abbrev forcedPath (n s : Nat) (M : Model) := Relation.ReflTransGen (forcedEdge n s M)

def branchesAt (n s : Nat) (M : Model) (u : Nat) : Prop :=
  ∃ v w, readEdge n s M u v ∧ readEdge n s M u w ∧ v ≠ w

theorem gate_change (op : Nat) {a b c d : Bool} (h : gfun op a b ≠ gfun op c d) :
    (a ≠ c ∧ gfun op a b = passBit op a) ∨ (b ≠ d ∧ gfun op a b = passBit op b) := by
  by_cases h0 : op = 0
  · subst op
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all [gfun, passBit]
  by_cases h1 : op = 1
  · subst op
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all [gfun, passBit]
  by_cases h3 : op = 3
  · subst op
    simp_all [gfun, passBit]
  simp [gfun, h0, h1, h3] at h

theorem signed_parent {n s : Nat} {g : Nat → Bool} {R : Nat → Prop} {M : Model}
    (v : Valid n s g R M) {r t : Nat} (hr : R r) (ht : R t)
    {j : Nat} (hj : j < s) (h : M.w j r ≠ M.w j t) :
    ∃ u, signedEdge n s M (u, wireValue n M u r) (n+j, M.w j r) ∧
      wireValue n M u r ≠ wireValue n M u t := by
  have hgate := h
  rw [v.w_eq j hj r hr, v.w_eq j hj t ht] at hgate
  rcases gate_change (M.op j) hgate with ⟨ha, hbit⟩ | ⟨hb, hbit⟩
  · obtain ⟨hlt, hdiff⟩ := source_difference ha
    refine ⟨M.s1 j, ⟨⟨j, hj, rfl, parent_properties.mpr ⟨Or.inl rfl, hlt⟩⟩, ?_⟩, hdiff⟩
    rw [← v.w_eq j hj r hr] at hbit
    simpa [source_value, hlt] using hbit
  · obtain ⟨hlt, hdiff⟩ := source_difference hb
    refine ⟨M.s2 j, ⟨⟨j, hj, rfl, parent_properties.mpr ⟨Or.inr rfl, hlt⟩⟩, ?_⟩, hdiff⟩
    rw [← v.w_eq j hj r hr] at hbit
    simpa [source_value, hlt] using hbit

theorem trace_signed {n s : Nat} {g : Nat → Bool} {R : Nat → Prop} {M : Model}
    (v : Valid n s g R M) {r t : Nat} (hr : R r) (ht : R t)
    (w : Nat) (hw : w < n+s) (hd : wireValue n M w r ≠ wireValue n M w t) :
    ∃ i, i < n ∧ r.testBit i ≠ t.testBit i ∧
      signedPath n s M (i, r.testBit i) (w, wireValue n M w r) := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hraw : w < n
    · have hp : signedPath n s M (w, r.testBit w) (w, r.testBit w) := .refl
      exact ⟨w, hraw, by simpa [wireValue, hraw] using hd, by simpa [wireValue, hraw] using hp⟩
    have hj : w - n < s := by omega
    have eqw : n + (w - n) = w := by omega
    have hgate : M.w (w-n) r ≠ M.w (w-n) t := by simpa [wireValue, hraw] using hd
    obtain ⟨u, he, hu⟩ := signed_parent v hr ht hj hgate
    rw [eqw] at he
    have hlt := edge_increases he.1
    obtain ⟨i, hi, hbits, hp⟩ := ih u hlt (by omega) hu
    refine ⟨i, hi, hbits, hp.tail ?_⟩
    simpa [wireValue, hraw] using he

theorem signed_index_le {n s : Nat} {M : Model} {p q : Nat × Bool}
    (h : signedPath n s M p q) : p.1 ≤ q.1 := by
  induction h with
  | refl => exact le_rfl
  | tail _ he ih => exact le_trans ih (edge_increases he.1).le

theorem signed_same_index {n s : Nat} {M : Model} {p q : Nat × Bool}
    (h : signedPath n s M p q) (hindex : p.1 = q.1) : p = q := by
  rcases h.cases_tail with heq | ⟨z, hp, he⟩
  · exact heq.symm
  · have hle := signed_index_le hp
    have hlt := edge_increases he.1
    omega

theorem forced_le {n s : Nat} {M : Model} {u w : Nat} (h : forcedPath n s M u w) : u ≤ w := by
  induction h with
  | refl => exact le_rfl
  | tail _ he ih => exact le_trans ih (edge_increases he.1).le

theorem forced_sign {n s : Nat} {M : Model} {u w : Nat} (h : forcedPath n s M u w) :
    ∀ a : Bool, ∃ b : Bool, ∀ c : Bool, signedPath n s M (u,a) (w,c) → c = b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro a
    exact ⟨a, fun c hp => (congrArg Prod.snd (signed_same_index hp rfl)).symm⟩
  | @head x y he htail ih =>
    intro a
    obtain ⟨b, hb⟩ := ih (passBit (M.op (y-n)) a)
    refine ⟨b, ?_⟩
    intro c hp
    rcases hp.cases_head with hsame | ⟨m, hfirst, hrest⟩
    · have hxw : x = w := congrArg Prod.fst hsame
      have hxy := edge_increases he.1
      have hyw := forced_le htail
      omega
    · have hx : m.1 = y := he.2 _ hfirst.1
      have hy : m.2 = passBit (M.op (y-n)) a := by simpa [hx] using hfirst.2
      have hm : m = (y, passBit (M.op (y-n)) a) := Prod.ext hx hy
      exact hb c (hm ▸ hrest)

theorem signed_to_unsigned {n s : Nat} {M : Model} {p q : Nat × Bool}
    (h : signedPath n s M p q) : Relation.ReflTransGen (readEdge n s M) p.1 q.1 := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.tail he.1

theorem maximal_forced_path {n s : Nat} {M : Model} (x : Nat) (hx : x < n+s) :
    ∃ t, t < n+s ∧ forcedPath n s M x t ∧ (branchesAt n s M t ∨ ∀ z, ¬readEdge n s M t z) := by
  induction fuel : n+s-x using Nat.strong_induction_on generalizing x with
  | ind fuel ih =>
    by_cases hb : branchesAt n s M x
    · exact ⟨x, hx, .refl, Or.inl hb⟩
    by_cases hnext : ∃ y, readEdge n s M x y
    · obtain ⟨y, he⟩ := hnext
      have hunique : ∀ z, readEdge n s M x z → z = y := by
        intro z hz
        by_contra hne
        exact hb ⟨z, y, hz, he, hne⟩
      have hlt := edge_increases he
      have hy : y < n+s := by obtain ⟨j, hj, rfl, _⟩ := he; omega
      obtain ⟨t, ht, hpath, hstop⟩ := ih (n+s-y) (by omega) y hy rfl
      exact ⟨t, ht, hpath.head ⟨he, hunique⟩, hstop⟩
    · exact ⟨x, hx, .refl, Or.inr (fun z hz => hnext ⟨z, hz⟩)⟩

theorem forced_until_dead {n s : Nat} {M : Model} {x t y : Nat}
    (hxt : forcedPath n s M x t) (dead : ∀ z, ¬readEdge n s M t z)
    (route : Relation.ReflTransGen (readEdge n s M) x y) :
    forcedPath n s M x y ∧ forcedPath n s M y t := by
  induction route with
  | refl => exact ⟨.refl, hxt⟩
  | @tail a b _ he ih =>
    obtain ⟨hxa, hat⟩ := ih
    rcases hat.cases_head with ha | ⟨nextWire, hnext, hrest⟩
    · exact (dead b (ha ▸ he)).elim
    · have hb := hnext.2 _ he
      subst b
      exact ⟨hxa.tail hnext, hrest⟩

theorem incompatible_signs_force_branch {n s : Nat} {M : Model} {x out : Nat} (hx : x < n+s)
    {a : Bool} (h0 : signedPath n s M (x,a) (out,false))
    (h1 : signedPath n s M (x,a) (out,true)) :
    ∃ t, t < n+s ∧ forcedPath n s M x t ∧ branchesAt n s M t := by
  obtain ⟨t, ht, hp, hfork | hdead⟩ := maximal_forced_path x hx
  · exact ⟨t, ht, hp, hfork⟩
  have hforced := (forced_until_dead hp hdead (signed_to_unsigned h0)).1
  obtain ⟨b, hb⟩ := forced_sign hforced a
  exact Bool.false_ne_true ((hb false h0).trans (hb true h1).symm) |>.elim

end PEqualNP.Outside.V_meta_126859__k12.Local

namespace PEqualNP.Outside.V_meta_126859__k12.Local

open PEqualNP.Library.LRAT.LinkN

abbrev reaches (n s : Nat) (M : Model) := Relation.ReflTransGen (readEdge n s M)

theorem forced_reaches {n s : Nat} {M : Model} {x y : Nat} (h : forcedPath n s M x y) :
    reaches n s M x y := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.tail he.1

theorem input_endpoint {n s : Nat} {M : Model} {x y : Nat} (hp : reaches n s M x y)
    (hy : y < n) : x = y := by
  rcases hp.cases_tail with h | ⟨_, _, j, _, hj, _⟩
  · exact h.symm
  · omega

theorem forced_prefix {n s : Nat} {M : Model} {x t y : Nat}
    (stem : forcedPath n s M x t) (route : reaches n s M x y) (hy : y ≤ t) :
    forcedPath n s M x y ∧ forcedPath n s M y t := by
  induction route with
  | refl => exact ⟨.refl, stem⟩
  | @tail a b _ he ih =>
    have hab := edge_increases he
    obtain ⟨hxa, hat⟩ := ih (by omega)
    rcases hat.cases_head with hend | ⟨w, hw, hrest⟩
    · omega
    · have heq := hw.2 _ he
      subst b
      exact ⟨hxa.tail hw, hrest⟩

theorem below_forced_cut {n s : Nat} {M : Model} {x t y : Nat} {cut : Nat → Prop}
    (stem : forcedPath n s M x t) (hx : x ≠ t) (hc : cut t)
    (route : pathAfterCut n s M cut x y) : y < t := by
  have h : forcedPath n s M y t ∧ y ≠ t := by
    induction route with
    | refl => exact ⟨stem, hx⟩
    | @tail a b _ he ih =>
      obtain ⟨hat, hne⟩ := ih
      rcases hat.cases_head with h | ⟨w, hw, hrest⟩
      · exact (hne h).elim
      · have heq := hw.2 _ he.1
        exact ⟨heq.symm ▸ hrest, fun h => he.2 (h ▸ hc)⟩
  exact lt_of_le_of_ne (forced_le h.1) h.2

theorem first_merge {n s : Nat} {M : Model} {i j t : Nat} (hi : i < n) (hj : j < n)
    (hne : i ≠ j) (ht : t < n+s) (hit : forcedPath n s M i t) (hjt : forcedPath n s M j t) :
    ∃ w p q, w < n+s ∧ forcedPath n s M i p ∧ forcedPath n s M j q ∧
      forcedEdge n s M p w ∧ forcedEdge n s M q w ∧ p ≠ q ∧
      ¬reaches n s M j p ∧ ¬reaches n s M i q := by
  classical
  let common := fun k => forcedPath n s M i k ∧ forcedPath n s M j k
  have hex : ∃ k, common k := ⟨t, hit, hjt⟩
  let w := Nat.find hex
  have hw : common w := Nat.find_spec hex
  have hmin : ∀ k, k < w → ¬common k := fun k hk => Nat.find_min hex hk
  have hwt : w ≤ t := Nat.find_min' hex ⟨hit, hjt⟩
  rcases hw.1.cases_tail with hwi | ⟨p, hip, hpw⟩
  · have hji := input_endpoint (forced_reaches hw.2) (hwi ▸ hi)
    omega
  rcases hw.2.cases_tail with hwj | ⟨q, hjq, hqw⟩
  · have hij := input_endpoint (forced_reaches hw.1) (hwj ▸ hj)
    omega
  have hp := edge_increases hpw.1
  have hq := edge_increases hqw.1
  have hnoJP : ¬reaches n s M j p := by
    intro h
    exact hmin p hp ⟨hip, (forced_prefix hw.2 h hp.le).1⟩
  have hnoIQ : ¬reaches n s M i q := by
    intro h
    exact hmin q hq ⟨(forced_prefix hw.1 h hq.le).1, hjq⟩
  have hpq : p ≠ q := fun h => hnoJP (h.symm ▸ forced_reaches hjq)
  exact ⟨w, p, q, by omega, hip, hjq, hpw, hqw, hpq, hnoJP, hnoIQ⟩

theorem signed_from_one_input {n s : Nat} {M : Model} {g : Nat → Bool} {R : Nat → Prop}
    (v : Valid n s g R M) {r t : Nat} (hr : R r) (ht : R t) {i w : Nat} (hw : w < n+s)
    (hsame : ∀ k : Fin n, k.val ≠ i → r.testBit k.val = t.testBit k.val)
    (hd : wireValue n M w r ≠ wireValue n M w t) :
    signedPath n s M (i, r.testBit i) (w, wireValue n M w r) := by
  obtain ⟨k, hk, hdiff, hp⟩ := trace_signed v hr ht w hw hd
  have hki : k = i := by
    by_contra h
    exact hdiff (hsame ⟨k, hk⟩ h)
  exact hki ▸ hp

theorem equal_without_path {n s : Nat} {M : Model} {g : Nat → Bool} {R : Nat → Prop}
    (v : Valid n s g R M) {r t : Nat} (hr : R r) (ht : R t) {i w : Nat} (hw : w < n+s)
    (hsame : ∀ k : Fin n, k.val ≠ i → r.testBit k.val = t.testBit k.val)
    (hno : ¬reaches n s M i w) : wireValue n M w r = wireValue n M w t := by
  by_contra hd
  exact hno (signed_to_unsigned (signed_from_one_input v hr ht hw hsame hd))

theorem equal_after_pair_cut {n s : Nat} {M : Model} {g : Nat → Bool} {R : Nat → Prop}
    (v : Valid n s g R M) {r t : Nat} (hr : R r) (ht : R t) {i j cut out : Nat}
    (hout : out < n+s) (horder : cut ≤ out) (hi : i ≠ cut) (hj : j ≠ cut)
    (hif : forcedPath n s M i cut) (hjf : forcedPath n s M j cut)
    (hsame : ∀ k : Fin n, k.val ≠ i → k.val ≠ j → r.testBit k.val = t.testBit k.val)
    (hval : wireValue n M cut r = wireValue n M cut t) :
    wireValue n M out r = wireValue n M out t := by
  by_contra hd
  obtain ⟨u, hus, hud, hp⟩ := trace_difference v hr ht (fun k => k = cut) hout hd
  rcases hus with hraw | rfl
  · have hcut : cut < n ∨ cut = cut := Or.inr rfl
    by_cases hei : u = i
    · subst u
      exact (Nat.not_lt.mpr horder) (below_forced_cut hif hi hcut hp)
    by_cases hej : u = j
    · subst u
      exact (Nat.not_lt.mpr horder) (below_forced_cut hjf hj hcut hp)
    exact hud (by simpa [wireValue, hraw] using hsame ⟨u, hraw⟩ hei hej)
  · exact hud hval

end PEqualNP.Outside.V_meta_126859__k12.Local

namespace PEqualNP.Outside.V_meta_126859__k12.Local

open PEqualNP.Library.LRAT.LinkN

abbrev Corner := Bool × Bool

def boxRows (i j base : Nat) (z : Corner) : Nat :=
  base + (if z.1 then 2 ^ i else 0) + (if z.2 then 2 ^ j else 0)

def cleanBox (n i j : Nat) (Q : Corner → Nat) : Prop :=
  (∀ z, (Q z).testBit i = z.1 ∧ (Q z).testBit j = z.2) ∧
  ∀ k : Fin n, k.val ≠ i → k.val ≠ j → ∀ z, (Q z).testBit k.val = (Q (false,false)).testBit k.val

def bothEssential (F : Corner → Bool) : Prop :=
  (∃ b, F (false,b) ≠ F (true,b)) ∧ (∃ a, F (a,false) ≠ F (a,true))

def sameFibres (F G : Corner → Bool) : Prop := ∀ x y, F x = F y ↔ G x = G y

theorem box_outside {n i j : Nat} {Q : Corner → Nat} (hc : cleanBox n i j Q) (z w : Corner)
    (k : Fin n) (hi : k.val ≠ i) (hj : k.val ≠ j) : (Q z).testBit k.val = (Q w).testBit k.val :=
  (hc.2 k hi hj z).trans (hc.2 k hi hj w).symm

theorem box_change_first {n i j : Nat} {Q : Corner → Nat} (hc : cleanBox n i j Q)
    (a a' b : Bool) (k : Fin n) (hi : k.val ≠ i) :
    (Q (a,b)).testBit k.val = (Q (a',b)).testBit k.val := by
  by_cases hj : k.val = j
  · rw [hj, (hc.1 (a,b)).2, (hc.1 (a',b)).2]
  · exact box_outside hc _ _ k hi hj

theorem box_change_second {n i j : Nat} {Q : Corner → Nat} (hc : cleanBox n i j Q)
    (a b b' : Bool) (k : Fin n) (hj : k.val ≠ j) :
    (Q (a,b)).testBit k.val = (Q (a,b')).testBit k.val := by
  by_cases hi : k.val = i
  · rw [hi, (hc.1 (a,b)).1, (hc.1 (a,b')).1]
  · exact box_outside hc _ _ k hi hj

theorem gate_from_parents {n s : Nat} {M : Model} {g : Nat → Bool} {R : Nat → Prop}
    (v : Valid n s g R M) {p q w : Nat} (hp : readEdge n s M p w) (hq : readEdge n s M q w)
    (hne : p ≠ q) : ∃ G : Bool → Bool → Bool, ∀ r, R r →
      wireValue n M w r = G (wireValue n M p r) (wireValue n M q r) := by
  obtain ⟨j, hj, rfl, h1⟩ := hp
  obtain ⟨k, _, heq, h2⟩ := hq
  have hkj : k = j := by omega
  subst k
  obtain ⟨h1, hpLt⟩ := parent_properties.mp h1
  obtain ⟨h2, hqLt⟩ := parent_properties.mp h2
  rcases h1 with ha | ha <;> rcases h2 with hb | hb
  · exact (hne (ha.trans hb.symm)).elim
  · refine ⟨gfun (M.op j), ?_⟩
    intro r hr
    have hw := v.w_eq j hj r hr
    simpa [wireValue, source_value, ← ha, ← hb, hpLt, hqLt] using hw
  · refine ⟨fun a b => gfun (M.op j) b a, ?_⟩
    intro r hr
    have hw := v.w_eq j hj r hr
    simpa [wireValue, source_value, ← ha, ← hb, hpLt, hqLt] using hw
  · exact (hne (ha.trans hb.symm)).elim

theorem reverse_fibres {F G : Corner → Bool} (h : ∀ x y, G x = G y → F x = F y)
    (hF : bothEssential F) : sameFibres F G := by
  intro x y
  refine ⟨?_, h x y⟩
  intro hxy
  by_contra hne
  have cover : ∀ a : Bool, a = G x ∨ a = G y := by
    intro a
    cases hx : G x <;> cases hy : G y <;> cases a <;> simp_all
  have fixedValue (z : Corner) : F z = F x := by
    rcases cover (G z) with hz | hz
    · exact h z x hz
    · exact (h z y hz).trans hxy.symm
  obtain ⟨b, hb⟩ := hF.1
  exact hb ((fixedValue (false,b)).trans (fixedValue (true,b)).symm)

def literalAt (start input : Bool) := if input then !start else start

theorem literal_of_change (f : Bool → Bool) (h : f false ≠ f true) (x : Bool) :
    f x = literalAt (f false) x := by
  cases x <;> cases h0 : f false <;> cases h1 : f true <;> simp_all [literalAt]

theorem context_literals {n s : Nat} {M : Model} {g : Nat → Bool} {R : Nat → Prop}
    (v : Valid n s g R M) {i j p q w out : Nat}
    (hilt : i < w) (hjlt : j < w) (hw : w < n+s) (hwo : w ≤ out) (hout : out < n+s)
    (hip : forcedPath n s M i p) (hjq : forcedPath n s M j q)
    (hpw : forcedEdge n s M p w) (hqw : forcedEdge n s M q w)
    (hjp : ¬reaches n s M j p) (hiq : ¬reaches n s M i q)
    {G : Bool → Bool → Bool} (hgate : ∀ r, R r →
      wireValue n M w r = G (wireValue n M p r) (wireValue n M q r))
    {pi pj : Bool} (hpi : ∀ b, signedPath n s M (i,false) (p,b) → b = pi)
    (hpj : ∀ b, signedPath n s M (j,false) (q,b) → b = pj)
    {Q : Corner → Nat} (hc : cleanBox n i j Q) (hr : ∀ z, R (Q z))
    (he : bothEssential (fun z => wireValue n M out (Q z))) :
    (∀ z, wireValue n M p (Q z) = literalAt pi z.1) ∧
    (∀ z, wireValue n M q (Q z) = literalAt pj z.2) ∧
    sameFibres (fun z => wireValue n M out (Q z)) (fun z => G (literalAt pi z.1) (literalAt pj z.2)) := by
  have hpLt := lt_trans (edge_increases hpw.1) hw
  have hqLt := lt_trans (edge_increases hqw.1) hw
  let P := fun a => wireValue n M p (Q (a,false))
  let T := fun b => wireValue n M q (Q (false,b))
  have hP (z : Corner) : wireValue n M p (Q z) = P z.1 :=
    equal_without_path v (hr z) (hr _) hpLt (box_change_second hc z.1 z.2 false) hjp
  have hT (z : Corner) : wireValue n M q (Q z) = T z.2 :=
    equal_without_path v (hr z) (hr _) hqLt (box_change_first hc z.1 false z.2) hiq
  have hwval (z : Corner) : wireValue n M w (Q z) = G (P z.1) (T z.2) := by
    rw [hgate _ (hr z), hP z, hT z]
  have hcut (x y : Corner) (hxy : G (P x.1) (T x.2) = G (P y.1) (T y.2)) :
      wireValue n M out (Q x) = wireValue n M out (Q y) := by
    apply equal_after_pair_cut v (hr x) (hr y) hout hwo hilt.ne hjlt.ne (hip.tail hpw) (hjq.tail hqw)
      (box_outside hc x y)
    simpa only [hwval x, hwval y] using hxy
  have pdiff : P false ≠ P true := by
    intro heq
    obtain ⟨b, hb⟩ := he.1
    exact hb (hcut (false,b) (true,b) (congrArg (fun a => G a (T b)) heq))
  have tdiff : T false ≠ T true := by
    intro heq
    obtain ⟨a, ha⟩ := he.2
    exact ha (hcut (a,false) (a,true) (congrArg (G (P a)) heq))
  have pstart : P false = pi := by
    have hpath := signed_from_one_input v (hr (false,false)) (hr (true,false)) hpLt
      (box_change_first hc false true false) pdiff
    apply hpi
    simpa only [(hc.1 (false,false)).1] using hpath
  have tstart : T false = pj := by
    have hpath := signed_from_one_input v (hr (false,false)) (hr (false,true)) hqLt
      (box_change_second hc false false true) tdiff
    apply hpj
    simpa only [(hc.1 (false,false)).2] using hpath
  have pv (a : Bool) : P a = literalAt pi a := by
    simpa only [pstart] using literal_of_change P pdiff a
  have tv (b : Bool) : T b = literalAt pj b := by
    simpa only [tstart] using literal_of_change T tdiff b
  refine ⟨fun z => (hP z).trans (pv z.1), fun z => (hT z).trans (tv z.2), ?_⟩
  apply reverse_fibres (hF := he)
  intro x y heq
  apply hcut
  simpa only [pv, tv] using heq

theorem shared_pair_fibres {n s : Nat} {M : Model} {g : Nat → Bool} {R : Nat → Prop}
    (v : Valid n s g R M) {i j t : Nat} (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (ht : t < n+s) (hit : forcedPath n s M i t) (hjt : forcedPath n s M j t)
    (hout : M.so < n+s) (hlast : ∀ k < n+s, k ≤ M.so) {Q U : Corner → Nat}
    (cq : cleanBox n i j Q) (cu : cleanBox n i j U) (rq : ∀ z, R (Q z)) (ru : ∀ z, R (U z))
    (eqQ : bothEssential (g ∘ Q)) (eqU : bothEssential (g ∘ U)) : sameFibres (g ∘ Q) (g ∘ U) := by
  obtain ⟨w, p, q, hw, hip, hjq, hpw, hqw, hpq, hjp, hiq⟩ := first_merge hi hj hij ht hit hjt
  obtain ⟨G, hgate⟩ := gate_from_parents v hpw.1 hqw.1 hpq
  obtain ⟨pi, hpi⟩ := forced_sign hip false
  obtain ⟨pj, hpj⟩ := forced_sign hjq false
  have heval (r : Nat) (hr : R r) : wireValue n M M.so r = g r := by
    simpa [source_value, hout] using v.out_eq r hr
  have one (Z : Corner → Nat) (clean : cleanBox n i j Z) (ok : ∀ z, R (Z z))
      (matters : bothEssential (g ∘ Z)) : sameFibres (g ∘ Z)
      (fun z => G (literalAt pi z.1) (literalAt pj z.2)) := by
    have ev : (fun z => wireValue n M M.so (Z z)) = g ∘ Z := funext (fun z => heval _ (ok z))
    rw [← ev] at matters ⊢
    exact (context_literals v (lt_of_le_of_lt (forced_le hip) (edge_increases hpw.1))
      (lt_of_le_of_lt (forced_le hjq) (edge_increases hqw.1)) hw (hlast w hw) hout
      hip hjq hpw hqw hjp hiq hgate hpi hpj clean ok matters).2.2
  intro a b
  exact ((one Q cq rq eqQ) a b).trans ((one U cu ru eqU) a b).symm

end PEqualNP.Outside.V_meta_126859__k12.Local

namespace PEqualNP.Outside.V_meta_126859__k12.Local

open PEqualNP.Library.LRAT.LinkN PEqualNP.MetaComplexity

def firstBranch (n s : Nat) (M : Model) (i w : Nat) : Prop :=
  w < n+s ∧ forcedPath n s M i w ∧ branchesAt n s M w

def riseBase (i : Fin 6) : Nat := [40, 25, 0, 19, 10, 9].getD i.val 0

theorem target_opposite_paths {s : Nat} {M : Model} (v : Valid 6 s circuitRows (fun _ => True) M)
    (i : Fin 6) (hi : i.val ≠ 2) : signedPath 6 s M (i.val,false) (M.so,false) ∧
      signedPath 6 s M (i.val,false) (M.so,true) := by
  have witnesses : ∀ k : Fin 6, k.val ≠ 2 →
      (riseBase k).testBit k.val = false ∧ (flipBase k).testBit k.val = false ∧
      circuitRows (riseBase k) = false ∧ circuitRows (riseBase k + 2 ^ k.val) = true ∧
      circuitRows (flipBase k) = true ∧ circuitRows (flipBase k + 2 ^ k.val) = false ∧
      (∀ q : Fin 6, q.val ≠ k.val → (riseBase k).testBit q.val = (riseBase k + 2 ^ k.val).testBit q.val) ∧
      (∀ q : Fin 6, q.val ≠ k.val → (flipBase k).testBit q.val = (flipBase k + 2 ^ k.val).testBit q.val) :=
    by decide +kernel
  obtain ⟨r0, f0, ra, rb, fa, fb, rbits, fbits⟩ := witnesses i hi
  have signPath (r t : Nat) (start : Bool) (hbit : r.testBit i.val = false)
      (hs : circuitRows r = start) (hd : circuitRows r ≠ circuitRows t)
      (same : ∀ q : Fin 6, q.val ≠ i.val → r.testBit q.val = t.testBit q.val) :
      signedPath 6 s M (i.val,false) (M.so,start) := by
    have hout : M.sv 6 s M.so r ≠ M.sv 6 s M.so t := by simpa only [v.out_eq r trivial, v.out_eq t trivial] using hd
    obtain ⟨hlt, hdiff⟩ := source_difference hout
    have heval : wireValue 6 M M.so r = start := by
      simpa [source_value, hlt, hs] using v.out_eq r trivial
    simpa only [hbit, heval] using signed_from_one_input v trivial trivial hlt same hdiff
  have h0 := signPath _ _ false r0 ra (by simp [ra, rb]) rbits
  have h1 := signPath _ _ true f0 fa (by simp [fa, fb]) fbits
  exact ⟨h0, h1⟩

theorem target_has_branch {s : Nat} {M : Model} (v : Valid 6 s circuitRows (fun _ => True) M)
    (i : Fin 6) (hi : i.val ≠ 2) : ∃ w, firstBranch 6 s M i w := by
  obtain ⟨h0, h1⟩ := target_opposite_paths v i hi
  have bound := i.isLt
  exact incompatible_signs_force_branch (by omega) h0 h1

theorem padding_propagates {n s : Nat} {M : Model} (nf : NF n s M) {a b : Nat}
    (hab : a ≤ b) (hb : b < s) (hp : M.pad n b) : M.pad n a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    simpa [ha] using hp
  | succ b ih =>
    by_cases h : a = b+1
    · simpa [h] using hp
    · exact ih (by omega) (by omega) (nf.pre b hb hp)

theorem target_output_last {s : Nat} {M : Model} (v : Valid 6 s circuitRows (fun _ => True) M)
    (nf : NF 6 s M) : M.so = 6+s-1 := by
  obtain ⟨i, j, hij, hjs, _, hop⟩ := model_two_nots v
  rcases nf.out (by omega : 0 < s) with h | h
  · exact h
  · have hp := padding_propagates nf (a := j) (b := s-1) (by omega) (by omega) h
    have hbad := hp.1
    omega

def pairBases : Nat → Nat → Nat × Nat
  | 0, 1 => (8,24)
  | 0, 3 => (2,18)
  | 0, 4 => (42,40)
  | 0, 5 => (0,8)
  | 1, 4 => (8,41)
  | 1, 5 => (8,24)
  | 2, 4 => (41,43)
  | 3, 4 => (33,3)
  | 3, 5 => (2,18)
  | 4, 5 => (11,9)
  | _, _ => (0,0)

def incompatiblePair (i j : Nat) : Prop :=
  (i < j ∧ i ≠ 2 ∧ j ≠ 2 ∧ (i ≠ 1 ∨ j ≠ 3)) ∨ (i = 2 ∧ j = 4)

set_option maxHeartbeats 15000000 in
theorem pair_table : ∀ i j : Fin 6, incompatiblePair i.val j.val →
    let Q := boxRows i j (pairBases i j).1
    let U := boxRows i j (pairBases i j).2
    cleanBox 6 i j Q ∧ cleanBox 6 i j U ∧ bothEssential (circuitRows ∘ Q) ∧
      bothEssential (circuitRows ∘ U) ∧ ¬sameFibres (circuitRows ∘ Q) (circuitRows ∘ U) := by
  unfold incompatiblePair cleanBox bothEssential sameFibres
  simp only [Prod.forall, Function.comp_apply]
  decide +kernel

theorem separated_first_branches {s : Nat} {M : Model} (v : Valid 6 s circuitRows (fun _ => True) M)
    (nf : NF 6 s M) {i j : Fin 6} (hij : incompatiblePair i.val j.val) {x y : Nat}
    (hx : firstBranch 6 s M i x) (hy : firstBranch 6 s M j y) : x ≠ y := by
  intro h
  subst y
  obtain ⟨cq, cu, eqQ, eqU, hbad⟩ := pair_table i j hij
  have hne : i.val ≠ j.val := by unfold incompatiblePair at hij; omega
  have hlast := target_output_last v nf
  exact hbad (shared_pair_fibres v i.isLt j.isLt hne hx.1 hx.2.1 hy.2.1
    (by omega) (by omega) cq cu (fun _ => trivial) (fun _ => trivial) eqQ eqU)

theorem branching_cost {n s : Nat} {M : Model} {k : Nat} (hb : branchesAt n s M k) :
    2 ≤ readerCount n s M k := by
  obtain ⟨v, w, ⟨i, hi, rfl, hpi⟩, ⟨j, hj, rfl, hpj⟩, hdiff⟩ := hb
  have hne : i ≠ j := by omega
  let users := (Finset.range s).filter (fun j => k ∈ parents n M j)
  have hread : readerCount n s M k = users.card := by
    unfold readerCount users
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hsub : ({i,j} : Finset Nat) ⊆ users := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> simp [users, *]
  rw [hread]
  simpa [hne] using Finset.card_le_card hsub

theorem branch_set_cost {n s : Nat} {M : Model} (S : Finset Nat)
    (hS : ∀ k ∈ S, k < n+s ∧ branchesAt n s M k) : S.card ≤ totalExcess n s M := by
  calc
    S.card = ∑ _ ∈ S, 1 := Finset.card_eq_sum_ones S
    _ ≤ ∑ k ∈ S, (accountedReaders n s M k - 1) := by
      apply Finset.sum_le_sum
      intro k hk
      have h := branching_cost (hS k hk).2
      unfold accountedReaders
      omega
    _ ≤ totalExcess n s M := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun k hk => Finset.mem_range.mpr (hS k hk).1
      · intros; omega

theorem four_first_branches {s : Nat} {M : Model} (v : Valid 6 s circuitRows (fun _ => True) M)
    (nf : NF 6 s M) : ∃ a b e z, firstBranch 6 s M 0 a ∧ firstBranch 6 s M 1 b ∧
      firstBranch 6 s M 4 e ∧ firstBranch 6 s M 5 z ∧ [a,b,e,z].Nodup := by
  obtain ⟨a, ha⟩ := target_has_branch v (0 : Fin 6) (by decide)
  obtain ⟨b, hb⟩ := target_has_branch v (1 : Fin 6) (by decide)
  obtain ⟨e, he⟩ := target_has_branch v (4 : Fin 6) (by decide)
  obtain ⟨z, hz⟩ := target_has_branch v (5 : Fin 6) (by decide)
  have h01 := separated_first_branches v nf (i := 0) (j := 1) (by unfold incompatiblePair; decide) ha hb
  have h04 := separated_first_branches v nf (i := 0) (j := 4) (by unfold incompatiblePair; decide) ha he
  have h05 := separated_first_branches v nf (i := 0) (j := 5) (by unfold incompatiblePair; decide) ha hz
  have h14 := separated_first_branches v nf (i := 1) (j := 4) (by unfold incompatiblePair; decide) hb he
  have h15 := separated_first_branches v nf (i := 1) (j := 5) (by unfold incompatiblePair; decide) hb hz
  have h45 := separated_first_branches v nf (i := 4) (j := 5) (by unfold incompatiblePair; decide) he hz
  exact ⟨a, b, e, z, ha, hb, he, hz, by simp [h01, h04, h05, h14, h15, h45]⟩

theorem need_four_excess {s : Nat} {M : Model} (v : Valid 6 s circuitRows (fun _ => True) M)
    (nf : NF 6 s M) : 4 ≤ totalExcess 6 s M := by
  obtain ⟨a,b,e,z,ha,hb,he,hz,hnd⟩ := four_first_branches v nf
  let S := [a,b,e,z].toFinset
  have hcard : S.card = 4 := by simpa [S] using List.toFinset_card_of_nodup hnd
  rw [← hcard]
  apply branch_set_cost
  intro k hk
  simp [S] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact ⟨ha.1, ha.2.2⟩
  · exact ⟨hb.1, hb.2.2⟩
  · exact ⟨he.1, he.2.2⟩
  · exact ⟨hz.1, hz.2.2⟩

theorem at_least_eleven {s : Nat} (h : HasCircuitSize 6 (fun x =>
    (14699760182566916437 : Nat).testBit (tableIndex x)) s) : 11 ≤ s := by
  obtain ⟨M, v, nf⟩ := normal_model_of_size h
  have hlast := target_output_last v nf
  have budget := circuit_budget v nf target_essential (by omega)
  have nots := two_negations_count v
  have forks := need_four_excess v nf
  omega

end PEqualNP.Outside.V_meta_126859__k12.Local

namespace PEqualNP.Outside.V_meta_126859__k12.Local

open PEqualNP.Library.LRAT.LinkN

theorem eleven_counts {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M) (nf : NF 6 11 M) :
    negations 11 M = 2 ∧ paddingCount 6 11 M = 0 ∧ totalExcess 6 11 M = 4 := by
  have last := target_output_last v nf
  have budget := circuit_budget v nf target_essential (by omega)
  have nots := two_negations_count v
  have forks := need_four_excess v nf
  omega

theorem branch_lt_size {n s : Nat} {M : Model} {u : Nat} (hu : branchesAt n s M u) : u < n+s := by
  obtain ⟨v, _, he, _, _⟩ := hu
  have hlt := edge_increases he
  obtain ⟨j, hj, rfl, _⟩ := he
  omega

theorem all_forks_list {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M) (nf : NF 6 11 M)
    {a h e z : Nat} (ha : firstBranch 6 11 M 0 a) (hh : firstBranch 6 11 M 1 h)
    (he : firstBranch 6 11 M 4 e) (hz : firstBranch 6 11 M 5 z) (nd : [a,h,e,z].Nodup)
    {u : Nat} (hb : branchesAt 6 11 M u) : u ∈ [a,h,e,z] := by
  by_contra hnew
  have nd5 := List.nodup_cons.mpr ⟨hnew, nd⟩
  let S := [u,a,h,e,z].toFinset
  have hcard : S.card = 5 := by simpa [S] using List.toFinset_card_of_nodup nd5
  have hS : ∀ k ∈ S, k < 6+11 ∧ branchesAt 6 11 M k := by
    intro k hk
    simp [S] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact ⟨branch_lt_size hb, hb⟩
    · exact ⟨ha.1, ha.2.2⟩
    · exact ⟨hh.1, hh.2.2⟩
    · exact ⟨he.1, he.2.2⟩
    · exact ⟨hz.1, hz.2.2⟩
  have low := branch_set_cost S hS
  have bound := (eleven_counts v nf).2.2
  omega

theorem eleven_layout {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M) (nf : NF 6 11 M) :
    ∃ a h e z, firstBranch 6 11 M 0 a ∧ firstBranch 6 11 M 1 h ∧ firstBranch 6 11 M 3 h ∧
      firstBranch 6 11 M 4 e ∧ firstBranch 6 11 M 5 z ∧ [a,h,e,z].Nodup := by
  obtain ⟨a,h,e,z,ha,hh,he,hz,hnd⟩ := four_first_branches v nf
  obtain ⟨k,hk⟩ := target_has_branch v (3 : Fin 6) (by decide)
  have h0 := separated_first_branches v nf (i := 0) (j := 3) (by unfold incompatiblePair; decide) ha hk
  have h4 := separated_first_branches v nf (i := 3) (j := 4) (by unfold incompatiblePair; decide) hk he
  have h5 := separated_first_branches v nf (i := 3) (j := 5) (by unfold incompatiblePair; decide) hk hz
  have hlist := all_forks_list v nf ha hh he hz hnd hk.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlist
  have eqh : k = h := by omega
  exact ⟨a,h,e,z,ha,hh,eqh ▸ hk,he,hz,hnd⟩

theorem readers_at_most_two {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M)
    (nf : NF 6 11 M) {k : Nat} (hk : branchesAt 6 11 M k) : readerCount 6 11 M k ≤ 2 := by
  obtain ⟨a,h,e,z,ha,hh,he,hz,hnd⟩ := four_first_branches v nf
  let S := [a,h,e,z].toFinset
  have hcard : S.card = 4 := by simpa [S] using List.toFinset_card_of_nodup hnd
  have hmem : k ∈ S := List.mem_toFinset.mpr (all_forks_list v nf ha hh he hz hnd hk)
  have props : ∀ u ∈ S, u < 6+11 ∧ branchesAt 6 11 M u := by
    intro u hu
    simp [S] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨ha.1, ha.2.2⟩
    · exact ⟨hh.1, hh.2.2⟩
    · exact ⟨he.1, he.2.2⟩
    · exact ⟨hz.1, hz.2.2⟩
  by_contra! hlarge
  have lower : (∑ u ∈ S, (1 + (if u = k then 1 else 0))) ≤
      ∑ u ∈ S, (accountedReaders 6 11 M u - 1) := by
    apply Finset.sum_le_sum
    intro u hu
    have base := branching_cost (props u hu).2
    unfold accountedReaders
    by_cases heq : u = k
    · subst u
      simp only [ite_true, Nat.reduceAdd]
      omega
    · simp [heq]
      omega
  have heq : (∑ u ∈ S, (1 + (if u = k then 1 else 0))) = S.card + 1 := by
    simp [Finset.sum_add_distrib, hmem]
  have upper : (∑ u ∈ S, (accountedReaders 6 11 M u - 1)) ≤ totalExcess 6 11 M := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact fun u hu => Finset.mem_range.mpr (props u hu).1
    · intros; omega
  have exactCost := (eleven_counts v nf).2.2
  omega

theorem two_successors_exhaust {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M)
    (nf : NF 6 11 M) {k x y : Nat} (hx : readEdge 6 11 M k x) (hy : readEdge 6 11 M k y)
    (hxy : x ≠ y) {w : Nat} (hw : readEdge 6 11 M k w) : w = x ∨ w = y := by
  by_contra! hnew
  have upper := readers_at_most_two v nf ⟨x,y,hx,hy,hxy⟩
  obtain ⟨i, hi, rfl, hpi⟩ := hx
  obtain ⟨j, hj, rfl, hpj⟩ := hy
  obtain ⟨l, hl, rfl, hpl⟩ := hw
  let users := (Finset.range 11).filter (fun j => k ∈ parents 6 M j)
  have count : readerCount 6 11 M k = users.card := by
    unfold readerCount users
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hsub : ({i,j,l} : Finset Nat) ⊆ users := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> simp [users, *]
  have hij : i ≠ j := by omega
  have hil : i ≠ l := by omega
  have hjl : j ≠ l := by omega
  have lower : 3 ≤ users.card := by simpa [hij, hil, hjl] using Finset.card_le_card hsub
  omega

theorem two_nots_exhaust {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M)
    (nf : NF 6 11 M) {i j k : Nat} (hi : i < 11) (hj : j < 11) (hk : k < 11)
    (ni : M.op i = 3) (nj : M.op j = 3) (nk : M.op k = 3) (hne : i ≠ j) : k = i ∨ k = j := by
  by_contra! hnew
  let nots := (Finset.range 11).filter (fun t => M.op t = 3)
  have bound : nots.card = 2 := by
    have count := (eleven_counts v nf).1
    unfold nots
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact count
  have hsub : ({k,i,j} : Finset Nat) ⊆ nots := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> simp [nots, *]
  have lower : 3 ≤ nots.card := by simpa [hnew.1, hnew.2, hne] using Finset.card_le_card hsub
  omega

end PEqualNP.Outside.V_meta_126859__k12.Local

namespace PEqualNP.Outside.V_meta_126859__k12.Local

open PEqualNP.Library.LRAT.LinkN

theorem reach_le {n s : Nat} {M : Model} {x y : Nat} (hp : reaches n s M x y) : x ≤ y := by
  induction hp with
  | refl => exact le_rfl
  | tail _ he ih => exact le_trans ih (edge_increases he).le

theorem forget_cut {n s : Nat} {M : Model} {P : Nat → Prop} {a b : Nat}
    (h : pathAfterCut n s M P a b) : reaches n s M a b := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail e.1

theorem weaken_cut {n s : Nat} {M : Model} {P Q : Nat → Prop} {a b : Nat}
    (h : pathAfterCut n s M P a b) (included : ∀ k, Q k → P k) : pathAfterCut n s M Q a b := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail ⟨e.1, fun hk => e.2 (included _ hk)⟩

theorem fork_excludes_forced_edge {n s : Nat} {M : Model} {u v : Nat} (hb : branchesAt n s M u)
    (he : forcedEdge n s M u v) : False := by
  obtain ⟨x,y,hx,hy,hne⟩ := hb
  exact hne ((he.2 _ hx).trans (he.2 _ hy).symm)

theorem before_first_fork {n s : Nat} {M : Model} {x t y : Nat}
    (stem : forcedPath n s M x t) (hb : branchesAt n s M t) (hy : forcedPath n s M x y) :
    forcedPath n s M y t := by
  induction hy with
  | refl => exact stem
  | @tail a b _ he ih =>
    rcases ih.cases_head with ha | ⟨w, hnext, hrest⟩
    · exact (fork_excludes_forced_edge hb (ha ▸ he)).elim
    · have hbw := hnext.2 _ he.1
      exact hbw.symm ▸ hrest

theorem split_signed_at_stem {n s : Nat} {M : Model} {x t o : Nat} {a c : Bool}
    (stem : forcedPath n s M x t) (hto : t ≤ o) (hp : signedPath n s M (x,a) (o,c)) :
    ∃ b, signedPath n s M (x,a) (t,b) ∧ signedPath n s M (t,b) (o,c) := by
  induction stem using Relation.ReflTransGen.head_induction_on generalizing a with
  | refl => exact ⟨a, .refl, hp⟩
  | @head u w he htail ih =>
    rcases hp.cases_head with h | ⟨m, hm, hrest⟩
    · have hu : u = o := congrArg Prod.fst h
      have h1 := edge_increases he.1
      have h2 := forced_le htail
      omega
    · have hi : m.1 = w := he.2 _ hm.1
      have hpair : m = (w,m.2) := Prod.ext hi rfl
      obtain ⟨b, hb1, hb2⟩ := ih (hpair ▸ hrest)
      exact ⟨b, hb1.head (hpair ▸ hm), hb2⟩

theorem sign_change_has_not {n s : Nat} {M : Model} {p q : Nat × Bool}
    (hp : signedPath n s M p q) (hd : p.2 ≠ q.2) :
    ∃ j, j < s ∧ M.op j = 3 ∧ p.1 < n+j ∧ reaches n s M p.1 (n+j) ∧ reaches n s M (n+j) q.1 := by
  induction hp with
  | refl => exact (hd rfl).elim
  | @tail a b path e ih =>
    by_cases hmid : p.2 = a.2
    · have hab : a.2 ≠ b.2 := fun h => hd (hmid.trans h)
      have hbit := e.2
      have hedge := e.1
      obtain ⟨j, hj, hbj, _⟩ := e.1
      have hop : M.op j = 3 := by
        by_contra hn
        rw [hbj] at hbit
        simp [passBit, hn] at hbit
        exact hab hbit.symm
      have hl := signed_index_le path
      have he := edge_increases hedge
      refine ⟨j, hj, hop, by omega, ?_, ?_⟩
      · exact hbj ▸ (signed_to_unsigned path).tail hedge
      · rw [hbj]
    · obtain ⟨j, hj, hop, hl, h1, h2⟩ := ih hmid
      exact ⟨j, hj, hop, hl, h1, h2.tail e.1⟩

theorem opposite_tails_need_not {n s : Nat} {M : Model} {x t out : Nat} {a : Bool}
    (stem : forcedPath n s M x t) (hto : t ≤ out)
    (p : signedPath n s M (x,a) (out,false)) (q : signedPath n s M (x,a) (out,true)) :
    ∃ j, j < s ∧ M.op j = 3 ∧ t < n+j ∧ reaches n s M t (n+j) ∧ reaches n s M (n+j) out := by
  obtain ⟨b, p1, p2⟩ := split_signed_at_stem stem hto p
  obtain ⟨c, q1, q2⟩ := split_signed_at_stem stem hto q
  obtain ⟨v, hv⟩ := forced_sign stem a
  have hbc := (hv _ p1).trans (hv _ q1).symm
  subst c
  cases b
  · exact sign_change_has_not q2 Bool.false_ne_true
  · exact sign_change_has_not p2 Bool.false_ne_true.symm

theorem trace_fall {n s : Nat} {M : Model} {g : Nat → Bool} {R : Nat → Prop}
    (v : Valid n s g R M) {r t : Nat} (hr : R r) (ht : R t) (cut : Nat → Prop)
    {w : Nat} (hw : w < n+s) (hd : falls (wireValue n M w r) (wireValue n M w t)) :
    ∃ u, (u < n ∨ cut u ∨ (n ≤ u ∧ u < n+s ∧ M.op (u-n) = 3)) ∧
      falls (wireValue n M u r) (wireValue n M u t) ∧ pathAfterCut n s M cut u w := by
  let stop := fun k => k < n ∨ cut k ∨ (n ≤ k ∧ k < n+s ∧ M.op (k-n) = 3)
  let P := fun k => k < n+s ∧ falls (wireValue n M k r) (wireValue n M k t)
  have back : ∀ k, P k → ¬stop k → ∃ u, readEdge n s M u k ∧ P u := by
    intro k h hstop
    obtain ⟨hs, hfall⟩ := h
    have hn : ¬ k < n := fun hk => hstop (Or.inl hk)
    have hj : k-n < s := by omega
    have hnot : M.op (k-n) ≠ 3 := fun h => hstop (Or.inr (Or.inr ⟨by omega, hs, h⟩))
    have hg : falls (M.w (k-n) r) (M.w (k-n) t) := by simpa [wireValue, hn] using hfall
    rw [v.w_eq (k-n) hj r hr, v.w_eq (k-n) hj t ht] at hg
    have step (u : Nat) (hsrc : u = M.s1 (k-n) ∨ u = M.s2 (k-n))
        (hf : falls (M.sv n (k-n) u r) (M.sv n (k-n) u t)) :
        ∃ z, readEdge n s M z k ∧ P z := by
      have hne : M.sv n (k-n) u r ≠ M.sv n (k-n) u t := by rw [hf.1, hf.2]; decide
      obtain ⟨hlt, _⟩ := source_difference hne
      have he : readEdge n s M u k := ⟨k-n, hj, by omega, parent_properties.mpr ⟨hsrc, hlt⟩⟩
      exact ⟨u, he, lt_trans (edge_increases he) hs, by simpa [source_value, hlt] using hf⟩
    rcases falls_at_monotone_gate hnot hg with h1 | h2
    · exact step _ (Or.inl rfl) h1
    · exact step _ (Or.inr rfl) h2
  obtain ⟨u, hu, hp, route⟩ := trace_wire stop P back w ⟨hw, hd⟩
  exact ⟨u, hu, hp.2, weaken_cut route (fun _ h => Or.inr (Or.inl h))⟩

theorem falling_not_in_cone {n s : Nat} {M : Model} {g : Nat → Bool} {R : Nat → Prop}
    (v : Valid n s g R M) {r t : Nat} (hr : R r) (ht : R t) (order : inputsOrdered n r t)
    {w : Nat} (hw : w < n+s) (hd : falls (wireValue n M w r) (wireValue n M w t)) :
    ∃ j, j < s ∧ M.op j = 3 ∧ falls (M.w j r) (M.w j t) ∧ reaches n s M (n+j) w := by
  obtain ⟨u, hs, hf, path⟩ := trace_fall v hr ht (fun _ => False) hw hd
  rcases hs with hi | hc | ⟨hlo, hhi, hop⟩
  · have hbits : falls (r.testBit u) (t.testBit u) := by simpa [wireValue, hi] using hf
    have h := order ⟨u,hi⟩ hbits.1
    simp [hbits.2] at h
  · exact hc.elim
  · have hsum : n+(u-n) = u := by omega
    exact ⟨u-n, by omega, hop, by simpa [wireValue, Nat.not_lt.mpr hlo] using hf,
      by simpa [hsum] using forget_cut path⟩

end PEqualNP.Outside.V_meta_126859__k12.Local

namespace PEqualNP.Outside.V_meta_126859__k12.Local

open PEqualNP.Library.LRAT.LinkN

theorem output_value {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M) (nf : NF 6 11 M)
    (r : Nat) : wireValue 6 M M.so r = circuitRows r := by
  have last := target_output_last v nf
  have hout : M.so < 6+11 := by omega
  simpa [source_value, hout] using v.out_eq r trivial

theorem shared_wire_is_gate {n s : Nat} {M : Model} {i j h : Nat} (hij : i ≠ j)
    (hp : forcedPath n s M i h) (hq : forcedPath n s M j h) : n ≤ h := by
  by_contra! hraw
  exact hij ((input_endpoint (forced_reaches hp) hraw).trans (input_endpoint (forced_reaches hq) hraw).symm)

theorem pair_cut_changes {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M) (nf : NF 6 11 M)
    {h : Nat} (hb : firstBranch 6 11 M 1 h) (hd : firstBranch 6 11 M 3 h)
    {r t : Nat} (hF : circuitRows r ≠ circuitRows t)
    (same : ∀ k : Fin 6, k.val ≠ 1 → k.val ≠ 3 → r.testBit k.val = t.testBit k.val) :
    wireValue 6 M h r ≠ wireValue 6 M h t := by
  intro heq
  have gate := shared_wire_is_gate (by decide : 1 ≠ 3) hb.2.1 hd.2.1
  have last := target_output_last v nf
  have bound := hb.1
  have hout := equal_after_pair_cut v trivial trivial (out := M.so) (by omega) (by omega)
    (by omega : 1 ≠ h) (by omega : 3 ≠ h) hb.2.1 hd.2.1 same heq
  exact hF (by simpa only [output_value v nf] using hout)

theorem ordered_two_changes {a b c d : Bool} (h1 : a ≠ b) (h2 : c ≠ d) :
    falls a b ∨ falls b c ∨ falls c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [falls]

theorem nots_around_shared_branch {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M)
    (nf : NF 6 11 M) {h : Nat} (hb : firstBranch 6 11 M 1 h) (hd : firstBranch 6 11 M 3 h) :
    ∃ t l, t < 11 ∧ l < 11 ∧ M.op t = 3 ∧ M.op l = 3 ∧ reaches 6 11 M (6+t) h ∧
      h < 6+l ∧ reaches 6 11 M h (6+l) ∧ reaches 6 11 M (6+l) M.so ∧
      ∀ j, j < 11 → M.op j = 3 → j = t ∨ j = l := by
  have hfirst := pair_cut_changes v nf hb hd (r := 33) (t := 41) (by decide +kernel) (by decide +kernel)
  have hsecond := pair_cut_changes v nf hb hd (r := 57) (t := 59) (by decide +kernel) (by decide +kernel)
  have upstream (r t : Nat) (order : inputsOrdered 6 r t)
      (hf : falls (wireValue 6 M h r) (wireValue 6 M h t)) :
      ∃ i, i < 11 ∧ M.op i = 3 ∧ reaches 6 11 M (6+i) h := by
    obtain ⟨i, hi, hop, _, path⟩ := falling_not_in_cone v trivial trivial order hb.1 hf
    exact ⟨i,hi,hop,path⟩
  have hbefore : ∃ i, i < 11 ∧ M.op i = 3 ∧ reaches 6 11 M (6+i) h := by
    rcases ordered_two_changes hfirst hsecond with h1 | h2 | h3
    · exact upstream 33 41 (by unfold inputsOrdered; decide +kernel) h1
    · exact upstream 41 57 (by unfold inputsOrdered; decide +kernel) h2
    · exact upstream 57 59 (by unfold inputsOrdered; decide +kernel) h3
  obtain ⟨t, ht, nt, patht⟩ := hbefore
  obtain ⟨p, q⟩ := target_opposite_paths v (3 : Fin 6) (by decide)
  have last := target_output_last v nf
  have hbound := hd.1
  obtain ⟨l, hl, nl, hlt, pathl, pathout⟩ := opposite_tails_need_not hd.2.1 (by omega) p q
  have hle := reach_le patht
  exact ⟨t,l,ht,hl,nt,nl,patht,hlt,pathl,pathout,fun j hj hn =>
    two_nots_exhaust v nf ht hl hj nt nl hn (by omega)⟩

end PEqualNP.Outside.V_meta_126859__k12.Local

namespace PEqualNP.Outside.V_meta_126859__k12.Local

open PEqualNP.Library.LRAT.LinkN

def binaryValue (isOr x y : Bool) : Bool := if isOr then x || y else x && y

theorem binary_gate_parents {n s : Nat} {M : Model} {f : Nat → Bool} {R : Nat → Prop}
    (v : Valid n s f R M) (nf : NF n s M) {p q w : Nat}
    (hp : readEdge n s M p w) (hq : readEdge n s M q w) (hne : p ≠ q) :
    ∃ isOr : Bool, ∀ r, R r → wireValue n M w r =
      binaryValue isOr (wireValue n M p r) (wireValue n M q r) := by
  obtain ⟨j, hj, rfl, h1⟩ := hp
  obtain ⟨k, _, heq, h2⟩ := hq
  have hkj : k = j := by omega
  subst k
  obtain ⟨sp, lp⟩ := parent_properties.mp h1
  obtain ⟨sq, lq⟩ := parent_properties.mp h2
  have hsrc : M.s1 j ≠ M.s2 j := by
    intro eq
    apply hne
    rcases sp with a | a <;> rcases sq with b | b <;> omega
  have n2 : M.op j ≠ 2 := by
    intro hop
    have pad := nf.padOp j hj hop
    exact hsrc (pad.2.1.trans pad.2.2.symm)
  have n3 : M.op j ≠ 3 := fun hop => hsrc (v.not_eq j hj hop)
  have ops := v.op_lt j hj
  have choices : M.op j = 0 ∨ M.op j = 1 := by omega
  refine ⟨decide (M.op j = 1), fun r hr => ?_⟩
  have ev := v.w_eq j hj r hr
  rcases sp with a | a <;> rcases sq with b | b
  · exact (hne (a.trans b.symm)).elim
  · rcases choices with hop | hop <;>
      simpa [wireValue, source_value, ← a, ← b, lp, lq, hop, gfun, binaryValue] using ev
  · rcases choices with hop | hop <;>
      simpa [wireValue, source_value, ← a, ← b, lp, lq, hop, gfun, binaryValue,
        Bool.and_comm, Bool.or_comm] using ev
  · exact (hne (a.trans b.symm)).elim

theorem shape_at_zero (isOr pi pj : Bool)
    (h : sameFibres (circuitRows ∘ boxRows 1 3 0)
      (fun z => binaryValue isOr (literalAt pi z.1) (literalAt pj z.2))) :
    (isOr = false ∧ pi = false ∧ pj = false) ∨ (isOr = true ∧ pi = true ∧ pj = true) := by
  revert h
  unfold sameFibres
  simp only [Prod.forall]
  cases isOr <;> cases pi <;> cases pj <;> decide +kernel

theorem shared_and_inputs {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M)
    (nf : NF 6 11 M) {h : Nat} (hb : firstBranch 6 11 M 1 h) (hd : firstBranch 6 11 M 3 h) :
    ∃ w p q, w < 17 ∧ forcedPath 6 11 M w h ∧ forcedPath 6 11 M 1 p ∧
      forcedPath 6 11 M 3 q ∧ forcedEdge 6 11 M p w ∧ forcedEdge 6 11 M q w ∧ p ≠ q ∧
      ¬reaches 6 11 M 3 p ∧ ¬reaches 6 11 M 1 q ∧
      (∀ r, wireValue 6 M w r = (wireValue 6 M p r && wireValue 6 M q r)) ∧
      (∀ b, signedPath 6 11 M (1,false) (p,b) → b = false) ∧
      (∀ b, signedPath 6 11 M (3,false) (q,b) → b = false) := by
  obtain ⟨w,p,q,hw,hip,hjq,hpw,hqw,hpq,hjp,hiq⟩ := first_merge (by decide : 1 < 6)
    (by decide : 3 < 6) (by decide : 1 ≠ 3) hb.1 hb.2.1 hd.2.1
  have wh := before_first_fork hb.2.1 hb.2.2 (hip.tail hpw)
  obtain ⟨op, ev⟩ := binary_gate_parents v nf hpw.1 hqw.1 hpq
  obtain ⟨pi, spi⟩ := forced_sign hip false
  obtain ⟨pj, spj⟩ := forced_sign hjq false
  let Q := boxRows 1 3 0
  have clean : cleanBox 6 1 3 Q := by unfold Q cleanBox; decide +kernel
  have essential : bothEssential (fun z => wireValue 6 M M.so (Q z)) := by
    simp only [output_value v nf]
    unfold bothEssential Q
    decide +kernel
  have last := target_output_last v nf
  have ip := forced_le hip
  have jq := forced_le hjq
  have pw := edge_increases hpw.1
  have qw := edge_increases hqw.1
  obtain ⟨ep, eq, kernel⟩ := context_literals v (by omega : 1 < w) (by omega : 3 < w) hw
    (by omega : w ≤ M.so) (by omega) hip hjq hpw hqw hjp hiq ev spi spj clean
    (fun _ => trivial) essential
  have hs := shape_at_zero op pi pj (by
    change sameFibres (fun z => circuitRows (Q z)) _
    simpa only [output_value v nf] using kernel)
  rcases hs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨w,p,q,hw,wh,hip,hjq,hpw,hqw,hpq,hjp,hiq,fun r => ev r trivial,spi,spj⟩
  · have pchange : wireValue 6 M p (Q (false,false)) ≠ wireValue 6 M p (Q (true,false)) := by
      rw [ep, ep]; decide
    have qchange : wireValue 6 M q (Q (false,false)) ≠ wireValue 6 M q (Q (false,true)) := by
      rw [eq, eq]; decide
    have sp := signed_from_one_input v trivial trivial (by omega : p < 6+11)
      (box_change_first clean false true false) pchange
    have sq := signed_from_one_input v trivial trivial (by omega : q < 6+11)
      (box_change_second clean false false true) qchange
    rw [(clean.1 (false,false)).1, ep] at sp
    rw [(clean.1 (false,false)).2, eq] at sq
    obtain ⟨u,hu,nu,_,bu,up⟩ := sign_change_has_not sp (by change false ≠ true; decide)
    obtain ⟨k,hk,nk,_,dk,kq⟩ := sign_change_has_not sq (by change false ≠ true; decide)
    obtain ⟨_,l,_,hl,_,nl,_,hlt,_,_,_⟩ := nots_around_shared_branch v nf hb hd
    have ne : u ≠ k := by
      intro he
      subst k
      exact hjp (dk.trans up)
    have hwh := forced_le wh
    have h1 := reach_le up
    have h2 := reach_le kq
    rcases two_nots_exhaust v nf hu hk hl nu nk nl ne with h | h <;> omega

end PEqualNP.Outside.V_meta_126859__k12.Local

namespace PEqualNP.Outside.V_meta_126859__k12.Local

open PEqualNP.Library.LRAT.LinkN

def bdBox (base : Nat) := boxRows 1 3 base

def baseOK (base : Nat) : Prop := base = 0 ∨ base = 17 ∨ base = 33 ∨ base = 49 ∨ base = 48

def atBit (v0 v1 bit : Bool) : Bool := if bit then v1 else v0

theorem base_clean {base : Nat} (ok : baseOK base) : cleanBox 6 1 3 (bdBox base) := by
  rcases ok with rfl | rfl | rfl | rfl | rfl <;> unfold cleanBox <;> decide +kernel

theorem bd_forced_values {base : Nat} (ok : baseOK base) (b0 b1 d0 d1 : Bool)
    (bp : b0 = true → b1 = true) (dp : d0 = true → d1 = true)
    (fib : ∀ x y : Corner,
      (atBit b0 b1 x.1 && atBit d0 d1 x.2) = (atBit b0 b1 y.1 && atBit d0 d1 y.2) →
      circuitRows (bdBox base x) = circuitRows (bdBox base y)) :
    ∀ x : Corner, atBit b0 b1 x.1 = (decide (base = 33) || x.1) ∧ atBit d0 d1 x.2 = x.2 := by
  rcases ok with rfl | rfl | rfl | rfl | rfl <;> revert b0 b1 d0 d1 <;>
    simp only [Prod.forall] <;> decide +kernel

theorem sign_transmits_rise {n s i k r t : Nat} {M : Model} {g : Nat → Bool} {R : Nat → Prop}
    (v : Valid n s g R M) (hr : R r) (ht : R t) (hk : k < n+s)
    (same : ∀ j : Fin n, j.val ≠ i → r.testBit j.val = t.testBit j.val)
    (start : r.testBit i = false) (pos : ∀ b, signedPath n s M (i,false) (k,b) → b = false)
    (one : wireValue n M k r = true) : wireValue n M k t = true := by
  by_contra hn
  have hd : wireValue n M k r ≠ wireValue n M k t := fun h => hn (h.symm.trans one)
  have path := signed_from_one_input v hr ht hk same hd
  rw [start, one] at path
  exact Bool.false_ne_true (pos _ path).symm

theorem prefix_values {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M)
    (nf : NF 6 11 M) {w p q : Nat} (hw : w < 17)
    (hip : forcedPath 6 11 M 1 p) (hjq : forcedPath 6 11 M 3 q)
    (hpw : forcedEdge 6 11 M p w) (hqw : forcedEdge 6 11 M q w)
    (hjp : ¬reaches 6 11 M 3 p) (hiq : ¬reaches 6 11 M 1 q)
    (ev : ∀ r, wireValue 6 M w r = (wireValue 6 M p r && wireValue 6 M q r))
    (posp : ∀ b, signedPath 6 11 M (1,false) (p,b) → b = false)
    (posq : ∀ b, signedPath 6 11 M (3,false) (q,b) → b = false)
    {base : Nat} (ok : baseOK base) (x : Corner) :
    wireValue 6 M p (bdBox base x) = (decide (base = 33) || x.1) ∧
      wireValue 6 M q (bdBox base x) = x.2 := by
  let Q := bdBox base
  have clean := base_clean ok
  have pw := edge_increases hpw.1
  have qw := edge_increases hqw.1
  have ip := forced_le hip
  have jq := forced_le hjq
  let P := fun b => wireValue 6 M p (Q (b,false))
  let D := fun d => wireValue 6 M q (Q (false,d))
  have ep (z : Corner) : wireValue 6 M p (Q z) = atBit (P false) (P true) z.1 := by
    have aux := equal_without_path v trivial trivial (by omega : p < 6+11)
      (box_change_second clean z.1 z.2 false) hjp
    rcases z with ⟨b,d⟩; cases b <;> exact aux
  have ed (z : Corner) : wireValue 6 M q (Q z) = atBit (D false) (D true) z.2 := by
    have aux := equal_without_path v trivial trivial (by omega : q < 6+11)
      (box_change_first clean z.1 false z.2) hiq
    rcases z with ⟨b,d⟩; cases d <;> exact aux
  have pm : P false = true → P true = true := sign_transmits_rise v trivial trivial (by omega)
    (box_change_first clean false true false) (clean.1 (false,false)).1 posp
  have dm : D false = true → D true = true := sign_transmits_rise v trivial trivial (by omega)
    (box_change_second clean false false true) (clean.1 (false,false)).2 posq
  have last := target_output_last v nf
  obtain ⟨bx,dx⟩ := bd_forced_values ok (P false) (P true) (D false) (D true) pm dm (by
    intro a b hab
    rw [← ep a, ← ed a, ← ep b, ← ed b, ← ev, ← ev] at hab
    have out := equal_after_pair_cut v trivial trivial (out := M.so) (by omega) (by omega)
      (by omega : 1 ≠ w) (by omega : 3 ≠ w) (hip.tail hpw) (hjq.tail hqw) (box_outside clean a b) hab
    simpa only [output_value v nf] using out) x
  exact ⟨(ep x).trans bx, (ed x).trans dx⟩

theorem forced_avoids_one_not {n s i k ti : Nat} {M : Model} (hi : i < n)
    (ht : ti < s) (nt : M.op ti = 3) (bound : n+ti ≤ k) (stem : forcedPath n s M i k)
    (pos : signedPath n s M (i,false) (k,false))
    (unique : ∀ j, j < s → M.op j = 3 → n+j ≤ k → j = ti) : ¬reaches n s M i (n+ti) := by
  intro reachesT
  have first := (forced_prefix stem reachesT bound).1
  obtain ⟨b, before, after⟩ := split_signed_at_stem first bound pos
  have zero : b = false := by
    cases b with
    | false => rfl
    | true =>
      obtain ⟨j,hj,nj,strict,_,path⟩ := sign_change_has_not after (by change true ≠ false; decide)
      have eq := unique j hj nj (reach_le path)
      dsimp at strict
      omega
  subst b
  rcases before.cases_tail with heq | ⟨z, path, edge⟩
  · have hbad := congrArg Prod.fst heq
    dsimp at hbad
    omega
  · have flip := edge.2
    have zpos : z.2 = true := by simpa [passBit, nt] using flip
    obtain ⟨j,hj,nj,_,_,route⟩ := sign_change_has_not path (by simpa only [zpos] using Bool.false_ne_true)
    have hlt := edge_increases edge.1
    have hle := reach_le route
    have eq := unique j hj nj (by dsimp at hlt hle; omega)
    dsimp at hlt hle
    omega

end PEqualNP.Outside.V_meta_126859__k12.Local

namespace PEqualNP.Outside.V_meta_126859__k12.Local

open PEqualNP.Library.LRAT.LinkN

def mergeData (M : Model) (h w p q : Nat) : Prop :=
  w < 17 ∧ forcedPath 6 11 M w h ∧ forcedPath 6 11 M 1 p ∧ forcedPath 6 11 M 3 q ∧
  forcedEdge 6 11 M p w ∧ forcedEdge 6 11 M q w ∧ p ≠ q ∧ ¬reaches 6 11 M 3 p ∧
  ¬reaches 6 11 M 1 q ∧ (∀ r, wireValue 6 M w r = (wireValue 6 M p r && wireValue 6 M q r)) ∧
  (∀ b, signedPath 6 11 M (1,false) (p,b) → b = false) ∧
  (∀ b, signedPath 6 11 M (3,false) (q,b) → b = false)

theorem merge_values {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M)
    (nf : NF 6 11 M) {h w p q : Nat} (m : mergeData M h w p q) {base : Nat}
    (ok : baseOK base) (x : Corner) :
    wireValue 6 M p (bdBox base x) = (decide (base = 33) || x.1) ∧
    wireValue 6 M q (bdBox base x) = x.2 ∧
    wireValue 6 M w (bdBox base x) = ((decide (base = 33) || x.1) && x.2) := by
  obtain ⟨hw,_,ip,jq,pw,qw,_,jp,iq,ev,pi,pj⟩ := m
  obtain ⟨vp,vq⟩ := prefix_values v nf hw ip jq pw qw jp iq ev pi pj ok x
  exact ⟨vp,vq,by rw [ev, vp, vq]⟩

def inverterPosition (M : Model) (h p t l : Nat) : Prop :=
  t < 11 ∧ l < 11 ∧ M.op t = 3 ∧ M.op l = 3 ∧ reaches 6 11 M (6+t) p ∧
  h < 6+l ∧ reaches 6 11 M h (6+l) ∧ (∀ j, j < 11 → M.op j = 3 → j = t ∨ j = l) ∧
  ¬reaches 6 11 M 1 (6+t) ∧ ¬reaches 6 11 M 3 (6+t) ∧ falls (M.w t 33) (M.w t 49)

theorem upstream_inverter {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M)
    (nf : NF 6 11 M) {h w p q : Nat} (hb : firstBranch 6 11 M 1 h)
    (hd : firstBranch 6 11 M 3 h) (m : mergeData M h w p q) : ∃ t l, inverterPosition M h p t l := by
  have base (b : Nat) (ok : baseOK b) := (merge_values v nf m ok (false,false)).1
  have vp0 : wireValue 6 M p 0 = false := base 0 (Or.inl rfl)
  have vp2 : wireValue 6 M p 2 = true := (merge_values v nf m (base := 0) (Or.inl rfl) (true,false)).1
  have vp33 : wireValue 6 M p 33 = true := base 33 (Or.inr (Or.inr (Or.inl rfl)))
  have vp49 : wireValue 6 M p 49 = false := base 49 (by unfold baseOK; decide)
  obtain ⟨hw,wh,ip,_,pw,_,_,jp,_,_,_,_⟩ := m
  have lp := edge_increases pw.1
  have lh := forced_le wh
  obtain ⟨t,l,ht,hl,nt,nl,_,hlt,hlpath,_,unique⟩ := nots_around_shared_branch v nf hb hd
  obtain ⟨j,hj,nj,fallj,jpPath⟩ := falling_not_in_cone v trivial trivial (r := 33) (t := 49)
    (by unfold inputsOrdered; decide +kernel) (by omega : p < 6+11) ⟨vp33,vp49⟩
  have jle := reach_le jpPath
  have eqjt : j = t := (unique j hj nj).resolve_right (by omega)
  subst j
  have pchange : wireValue 6 M p 0 ≠ wireValue 6 M p 2 := by rw [vp0,vp2]; decide
  have pp := signed_from_one_input v trivial trivial (by omega : p < 6+11) (i := 1)
    (by decide +kernel) pchange
  rw [vp0] at pp
  have noB := forced_avoids_one_not (by decide : 1 < 6) ht nt jle ip pp (fun k hk nk kbound =>
    (unique k hk nk).resolve_right (by omega))
  exact ⟨t,l,ht,hl,nt,nl,jpPath,hlt,hlpath,unique,noB,fun route => jp (route.trans jpPath),fallj⟩

theorem equal_without_two_paths {n s : Nat} {M : Model} {g : Nat → Bool} {R : Nat → Prop}
    (v : Valid n s g R M) {r t : Nat} (hr : R r) (ht : R t) {w i j : Nat} (hw : w < n+s)
    (same : ∀ k : Fin n, k.val ≠ i → k.val ≠ j → r.testBit k.val = t.testBit k.val)
    (pi : ¬reaches n s M i w) (pj : ¬reaches n s M j w) : wireValue n M w r = wireValue n M w t := by
  by_contra diff
  obtain ⟨k,hk,dk,path⟩ := trace_signed v hr ht w hw diff
  have reach := signed_to_unsigned path
  exact dk (same ⟨k,hk⟩ (fun h => pi (h ▸ reach)) (fun h => pj (h ▸ reach)))

theorem earliest_inverter_antitone {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M)
    {t : Nat} (ht : t < 11) (nt : M.op t = 3) (early : ∀ i < t, M.op i ≠ 3)
    {a b : Nat} (ord : inputsOrdered 6 a b) (one : M.w t b = true) : M.w t a = true := by
  by_contra h
  have za : M.w t a = false := Bool.eq_false_iff.mpr h
  rw [v.w_eq t ht a trivial, nt] at za
  rw [v.w_eq t ht b trivial, nt] at one
  have drop : falls (M.sv 6 t (M.s1 t) a) (M.sv 6 t (M.s1 t) b) :=
    ⟨by simpa [gfun] using za, by simpa [gfun] using one⟩
  obtain ⟨i,hi,ni,_⟩ := falling_not_before v trivial trivial ord t (M.s1 t) ht.le drop
  exact early i hi ni

theorem first_not_low_at_47 {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M)
    {t l : Nat} (ht : t < 11) (nt : M.op t = 3) (nl : M.op l = 3) (order : t < l)
    (unique : ∀ j, j < 11 → M.op j = 3 → j = t ∨ j = l) : M.w t 47 = false := by
  by_contra h
  have one : M.w t 47 = true := by cases z : M.w t 47 <;> simp_all
  have early : ∀ i < t, M.op i ≠ 3 := by
    intro i it ni
    rcases unique i (by omega) ni with h | h <;> omega
  have upper (r : Nat) (ord : inputsOrdered 6 r 47) := earliest_inverter_antitone v ht nt early ord one
  have o1 := upper 1 (by unfold inputsOrdered; decide +kernel)
  have o43 := upper 43 (by unfold inputsOrdered; decide +kernel)
  have other (a b : Nat) (ord : inputsOrdered 6 a b) (f : falls (circuitRows a) (circuitRows b))
      (tval : M.w t b = true) : falls (M.w l a) (M.w l b) := by
    have fd : falls (M.sv 6 11 M.so a) (M.sv 6 11 M.so b) := by
      simpa only [v.out_eq a trivial, v.out_eq b trivial] using f
    obtain ⟨j,hj,nj,fj⟩ := falling_not_before v trivial trivial ord 11 M.so le_rfl fd
    rcases unique j hj nj with rfl | rfl
    · exact (Bool.false_ne_true (fj.2.symm.trans tval)).elim
    · exact fj
  have first := other 0 1 (by unfold inputsOrdered; decide +kernel) (by unfold falls; decide +kernel) o1
  have second := other 43 47 (by unfold inputsOrdered; decide +kernel) (by unfold falls; decide +kernel) one
  have hl : l < 11 := by
    obtain ⟨i,j,ij,hj,ni,nj⟩ := model_two_nots v
    rcases unique i (by omega) ni with h | h <;> rcases unique j hj nj with h' | h' <;> omega
  have low := first.2
  have high := second.1
  rw [v.w_eq l hl 1 trivial, nl] at low
  rw [v.w_eq l hl 43 trivial, nl] at high
  have inputDrop : falls (M.sv 6 l (M.s1 l) 1) (M.sv 6 l (M.s1 l) 43) :=
    ⟨by simpa [gfun] using low, by simpa [gfun] using high⟩
  obtain ⟨j,hj,nj,drop⟩ := falling_not_before v trivial trivial (by unfold inputsOrdered; decide +kernel)
    l (M.s1 l) hl.le inputDrop
  rcases unique j (by omega) nj with rfl | bad
  · exact Bool.false_ne_true (drop.2.symm.trans o43)
  · omega

end PEqualNP.Outside.V_meta_126859__k12.Local

namespace PEqualNP.Outside.V_meta_126859__k12.Local

open PEqualNP.Library.LRAT.LinkN

theorem inverter_order {M : Model} {h w p q t l : Nat} (m : mergeData M h w p q)
    (inv : inverterPosition M h p t l) : 6+t ≤ p ∧ p < w ∧ w ≤ h ∧ h < 6+l :=
  ⟨reach_le inv.2.2.2.2.1, edge_increases m.2.2.2.2.1.1, forced_le m.2.1, inv.2.2.2.2.2.1⟩

theorem inverter_antitone {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M)
    {h w p q t l : Nat} (m : mergeData M h w p q) (inv : inverterPosition M h p t l)
    {a b : Nat} (ord : inputsOrdered 6 a b) (one : M.w t b = true) : M.w t a = true := by
  obtain ⟨tp,pw,wh,hl⟩ := inverter_order m inv
  obtain ⟨ht,_,nt,_,_,_,_,unique,_,_,_⟩ := inv
  apply earliest_inverter_antitone v ht nt _ ord one
  intro i it ni
  rcases unique i (by omega) ni with eq | eq <;> omega

theorem inverter_ignores_bd {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M)
    {h p t l : Nat} (inv : inverterPosition M h p t l) {a b : Nat}
    (same : ∀ k : Fin 6, k.val ≠ 1 → k.val ≠ 3 → a.testBit k.val = b.testBit k.val) : M.w t a = M.w t b := by
  obtain ⟨ht,_,_,_,_,_,_,_,noB,noD,_⟩ := inv
  have eq := equal_without_two_paths v trivial trivial (by omega : 6+t < 6+11) same noB noD
  simpa [wireValue] using eq

theorem inverter_rows {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M)
    {h w p q t l : Nat} (m : mergeData M h w p q) (inv : inverterPosition M h p t l) :
    (∀ r : Fin 64, r.val.testBit 2 = false → r.val.testBit 4 = false → M.w t r.val = true) ∧
    M.w t 47 = false ∧ reaches 6 11 M 2 (6+t) ∧ reaches 6 11 M 4 (6+t) := by
  obtain ⟨tp,pw,wh,hl⟩ := inverter_order m inv
  have saved := inv
  obtain ⟨ht,_,nt,nl,_,_,_,unique,_,_,fall⟩ := saved
  have r43 := (inverter_ignores_bd v inv (a := 43) (b := 33) (by decide +kernel)).trans fall.1
  have r47 := first_not_low_at_47 v ht nt nl (by omega) unique
  have all_low : ∀ r : Fin 64, r.val.testBit 2 = false → r.val.testBit 4 = false → inputsOrdered 6 r.val 43 := by
    unfold inputsOrdered
    decide +kernel
  have path (i a b : Nat) (same : ∀ k : Fin 6, k.val ≠ i → a.testBit k.val = b.testBit k.val)
      (diff : M.w t a ≠ M.w t b) : reaches 6 11 M i (6+t) := by
    apply signed_to_unsigned (signed_from_one_input v trivial trivial (by omega : 6+t < 6+11) same _)
    simpa [wireValue] using diff
  exact ⟨fun r r2 r4 => inverter_antitone v m inv (all_low r r2 r4) r43, r47,
    path 2 43 47 (by decide +kernel) (by rw [r43,r47]; decide),
    path 4 33 49 (by decide +kernel) (by rw [fall.1,fall.2]; decide)⟩

theorem fall_above_inputs {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M)
    {h p t l k a b : Nat} (inv : inverterPosition M h p t l) (hk : k ≤ h) (hs : k < 6+11)
    (ord : inputsOrdered 6 a b) (fall : falls (wireValue 6 M k a) (wireValue 6 M k b)) :
    falls (M.w t a) (M.w t b) ∧ reaches 6 11 M (6+t) k := by
  obtain ⟨_,_,_,_,_,hl,_,unique,_,_,_⟩ := inv
  obtain ⟨j,hj,nj,drop,path⟩ := falling_not_in_cone v trivial trivial ord hs fall
  have bound := reach_le path
  rcases unique j hj nj with rfl | eq
  · exact ⟨drop,path⟩
  · omega

theorem shared_base_values {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M)
    (nf : NF 6 11 M) {h w p q t l : Nat} (hb : firstBranch 6 11 M 1 h)
    (hd : firstBranch 6 11 M 3 h) (m : mergeData M h w p q) (inv : inverterPosition M h p t l)
    {base : Nat} (ok : baseOK base) (x : Corner) :
    wireValue 6 M h (bdBox base x) = ((decide (base = 33) || x.1) && x.2) := by
  let Q := bdBox base
  have clean := base_clean ok
  have ends : circuitRows (Q (false,false)) ≠ circuitRows (Q (true,true)) ∧
      inputsOrdered 6 (Q (false,false)) (Q (true,true)) := by
    rcases ok with rfl | rfl | rfl | rfl | rfl <;> unfold inputsOrdered Q <;> decide +kernel
  have diff := pair_cut_changes v nf hb hd ends.1 (box_outside clean _ _)
  have eqT := inverter_ignores_bd v inv (box_outside clean (false,false) (true,true))
  have mono : ¬falls (wireValue 6 M h (Q (false,false))) (wireValue 6 M h (Q (true,true))) := by
    intro bad
    have f := (fall_above_inputs v inv le_rfl hb.1 ends.2 bad).1
    exact Bool.false_ne_true (f.2.symm.trans (eqT.symm.trans f.1))
  have corners : wireValue 6 M h (Q (false,false)) = false ∧ wireValue 6 M h (Q (true,true)) = true := by
    cases v0 : wireValue 6 M h (Q (false,false)) <;> cases v1 : wireValue 6 M h (Q (true,true)) <;>
      simp_all [falls]
  have value (z : Corner) := (merge_values v nf m ok z).2.2
  obtain ⟨hw,wh,ip,jq,pw,qw,_⟩ := m
  have iplt := forced_le ip
  have jqlt := forced_le jq
  have pwlt := edge_increases pw.1
  have qwlt := edge_increases qw.1
  have cut (z y : Corner) (eq : wireValue 6 M w (Q z) = wireValue 6 M w (Q y)) :
      wireValue 6 M h (Q z) = wireValue 6 M h (Q y) :=
    equal_after_pair_cut v trivial trivial hb.1 (forced_le wh) (by omega : 1 ≠ w) (by omega : 3 ≠ w)
      (ip.tail pw) (jq.tail qw) (box_outside clean z y) eq
  cases bit : (decide (base = 33) || x.1) && x.2 with
  | false => exact (cut x (false,false) (by rw [value, value]; simp [bit])).trans corners.1
  | true => exact (cut x (true,true) (by rw [value, value]; simp [bit])).trans corners.2

end PEqualNP.Outside.V_meta_126859__k12.Local

namespace PEqualNP.Outside.V_meta_126859__k12.Local

open PEqualNP.Library.LRAT.LinkN

theorem through_stem {n s x t y : Nat} {M : Model} (stem : forcedPath n s M x t)
    (route : reaches n s M x y) (hy : t ≤ y) : reaches n s M t y := by
  induction stem using Relation.ReflTransGen.head_induction_on with
  | refl => exact route
  | @head u w he rest ih =>
    rcases route.cases_head with eq | ⟨z,hz,tail⟩
    · have lt := edge_increases he.1
      have le := forced_le rest
      omega
    · exact ih (he.2 _ hz ▸ tail)

theorem first_on_path {n s x y : Nat} {M : Model} (route : reaches n s M x y)
    (hy : y < n+s) (fork : branchesAt n s M y) : ∃ k, firstBranch n s M x k ∧ reaches n s M k y := by
  induction route using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨y,⟨hy,.refl,fork⟩,.refl⟩
  | @head x z edge tail ih =>
    by_cases atX : branchesAt n s M x
    · exact ⟨x,⟨branch_lt_size atX,.refl,atX⟩,tail.head edge⟩
    · obtain ⟨k,⟨hk,stem,branch⟩,suffix⟩ := ih
      have unique : ∀ other, readEdge n s M x other → other = z := by
        intro other use
        by_contra ne
        exact atX ⟨other,z,use,edge,ne⟩
      exact ⟨k,⟨hk,stem.head ⟨edge,unique⟩,branch⟩,suffix⟩

theorem disjoint_parents {n s : Nat} {M : Model} {x y w : Nat} (hx : forcedEdge n s M x w)
    (hy : readEdge n s M y w) (hne : x ≠ y) : ¬reaches n s M x y := by
  intro path
  rcases path.cases_head with eq | ⟨z,edge,tail⟩
  · exact hne eq
  · have eq := hx.2 _ edge
    have hzy := reach_le tail
    have hyw := edge_increases hy
    omega

theorem independent_merge {n s : Nat} {M : Model} {i j t : Nat} (hij : ¬reaches n s M i j)
    (hji : ¬reaches n s M j i) (ht : t < n+s) (hit : forcedPath n s M i t) (hjt : forcedPath n s M j t) :
    ∃ w p q, w < n+s ∧ forcedPath n s M w t ∧ forcedPath n s M i p ∧ forcedPath n s M j q ∧
      forcedEdge n s M p w ∧ forcedEdge n s M q w ∧ p ≠ q ∧ ¬reaches n s M j p ∧ ¬reaches n s M i q := by
  classical
  let common := fun k => forcedPath n s M i k ∧ forcedPath n s M j k
  have ex : ∃ k, common k := ⟨t,hit,hjt⟩
  let w := Nat.find ex
  have h : common w := Nat.find_spec ex
  have min : ∀ k, k < w → ¬common k := fun k hk => Nat.find_min ex hk
  have wt : w ≤ t := Nat.find_min' ex ⟨hit,hjt⟩
  have rest := (forced_prefix hit (forced_reaches h.1) wt).2
  rcases h.1.cases_tail with eq | ⟨p,ip,pw⟩
  · exact (hji (eq ▸ forced_reaches h.2)).elim
  rcases h.2.cases_tail with eq | ⟨q,jq,qw⟩
  · exact (hij (eq ▸ forced_reaches h.1)).elim
  have lp := edge_increases pw.1
  have lq := edge_increases qw.1
  have jp : ¬reaches n s M j p := fun path => min p lp ⟨ip,(forced_prefix h.2 path lp.le).1⟩
  have iq : ¬reaches n s M i q := fun path => min q lq ⟨(forced_prefix h.1 path lq.le).1,jq⟩
  exact ⟨w,p,q,by omega,rest,ip,jq,pw,qw,fun eq => jp (eq.symm ▸ forced_reaches jq),jp,iq⟩

theorem equal_after_stems {n s : Nat} {M : Model} {g : Nat → Bool} {R : Nat → Prop}
    (v : Valid n s g R M) {r t : Nat} (hr : R r) (ht : R t) {cut out : Nat}
    (ls : out < n+s) (co : cut ≤ out)
    (stems : ∀ i : Fin n, r.testBit i.val ≠ t.testBit i.val → i.val ≠ cut ∧ forcedPath n s M i.val cut)
    (eq : wireValue n M cut r = wireValue n M cut t) : wireValue n M out r = wireValue n M out t := by
  by_contra diff
  obtain ⟨u,hs,du,path⟩ := trace_difference v hr ht (fun k => k = cut) ls diff
  rcases hs with raw | rfl
  · obtain ⟨ne,stem⟩ := stems ⟨u,raw⟩ (by simpa [wireValue, raw] using du)
    exact (Nat.not_lt.mpr co) (below_forced_cut stem ne (Or.inr rfl) path)
  · exact du eq

theorem single_wire_changes {n s i k out : Nat} {M : Model} {g : Nat → Bool} {R : Nat → Prop}
    (v : Valid n s g R M) {r t : Nat} (hr : R r) (ht : R t) (lo : out < n+s) (ko : k ≤ out)
    (ik : i ≠ k) (stem : forcedPath n s M i k)
    (same : ∀ j : Fin n, j.val ≠ i → r.testBit j.val = t.testBit j.val)
    (diff : wireValue n M out r ≠ wireValue n M out t) : wireValue n M k r ≠ wireValue n M k t := by
  intro eq
  apply diff (equal_after_stems v hr ht lo ko _ eq)
  intro j bits
  have ji : j.val = i := by by_contra ne; exact bits (same j ne)
  exact ji ▸ ⟨ik,stem⟩

end PEqualNP.Outside.V_meta_126859__k12.Local

namespace PEqualNP.Outside.V_meta_126859__k12.Local

open PEqualNP.Library.LRAT.LinkN

theorem left_forced_by_c {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M)
    (nf : NF 6 11 M) {h w p q t l : Nat} (m : mergeData M h w p q)
    (inv : inverterPosition M h p t l) (ch : forcedPath 6 11 M 2 h) :
    falls (wireValue 6 M p 41) (wireValue 6 M p 45) ∧ falls (wireValue 6 M p 43) (wireValue 6 M p 47) := by
  have ct := (inverter_rows v m inv).2.2.1
  have cp := ct.trans inv.2.2.2.2.1
  obtain ⟨tp,pwlt,whlt,hl⟩ := inverter_order m inv
  have cto := (forced_prefix ch cp (by omega)).1
  have pw := m.2.2.2.2.1
  have qw := m.2.2.2.2.2.1
  have pq := m.2.2.2.2.2.2.1
  have last := target_output_last v nf
  have hw := m.1
  have lq := edge_increases qw.1
  have ncq : ¬reaches 6 11 M 2 q := by
    intro cq
    rcases le_total p q with pqle | qple
    · exact disjoint_parents pw qw.1 pq (through_stem cto cq pqle)
    · exact disjoint_parents qw pw.1 pq.symm (forced_reaches (forced_prefix cto cq qple).2)
  have one (a b : Nat) (same : ∀ k : Fin 6, k.val ≠ 2 → a.testBit k.val = b.testBit k.val)
      (fd : circuitRows a ≠ circuitRows b) (pa : wireValue 6 M p a = true) (qa : wireValue 6 M q a = true) :
      falls (wireValue 6 M p a) (wireValue 6 M p b) := by
    have qb := (equal_without_path v trivial trivial (by omega : q < 6+11) same ncq).symm.trans qa
    have out : wireValue 6 M M.so a ≠ wireValue 6 M M.so b := by simpa only [output_value v nf] using fd
    have wd := single_wire_changes v trivial trivial (by omega) (by omega : w ≤ M.so) (by omega : 2 ≠ w)
      (cto.tail pw) same out
    have ev := m.2.2.2.2.2.2.2.2.2.1
    rw [ev, ev, pa, qa, qb] at wd
    exact ⟨pa, by cases bit : wireValue 6 M p b <;> simp_all⟩
  have bv := merge_values v nf m (base := 33) (Or.inr (Or.inr (Or.inl rfl)))
  exact ⟨one 41 45 (by decide +kernel) (by decide +kernel) (bv (false,true)).1 (bv (false,true)).2.1,
    one 43 47 (by decide +kernel) (by decide +kernel) (bv (true,true)).1 (bv (true,true)).2.1⟩

theorem impossible_shared_c {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M)
    (nf : NF 6 11 M) {h w p q t l : Nat} (m : mergeData M h w p q)
    (inv : inverterPosition M h p t l) (ch : forcedPath 6 11 M 2 h) : False := by
  obtain ⟨c41,c43⟩ := left_forced_by_c v nf m inv ch
  obtain ⟨tp,pw,wh,hl⟩ := inverter_order m inv
  have ct := (inverter_rows v m inv).2.2.1
  have cT := (forced_prefix ch ct (by omega)).1
  have Th := (forced_prefix ch ct (by omega)).2
  have Tp := (forced_prefix Th inv.2.2.2.2.1 (by omega)).1
  have bT := inv.2.2.2.2.2.2.2.2.1
  have Tb : ¬reaches 6 11 M (6+t) 1 := fun path => by have eq := input_endpoint path (by decide); omega
  have hp := lt_trans pw m.1
  obtain ⟨k,u,z,hk,kp,bu,Tz,uk,zk,uz,Tu,bz⟩ := independent_merge bT Tb hp m.2.2.1 Tp
  obtain ⟨op, gate⟩ := binary_gate_parents v nf uk.1 zk.1 uz
  have uK := edge_increases uk.1
  have zK := edge_increases zk.1
  have kP := forced_le kp
  have Ub := forced_le bu
  have Tzle := forced_le Tz
  have buPath := forced_reaches bu
  have noC : ¬reaches 6 11 M 2 u := by
    intro route
    rcases le_total u (6+t) with le | le
    · exact bT (buPath.trans (forced_reaches (forced_prefix cT route le).2))
    · exact Tu (through_stem cT route le)
  have noFall (a b : Nat) (ord : inputsOrdered 6 a b) : ¬falls (wireValue 6 M u a) (wireValue 6 M u b) :=
    fun bad => Tu (fall_above_inputs v inv (by omega) (by omega) ord bad).2
  have transmitted (a b : Nat) (ord : inputsOrdered 6 a b)
      (same : ∀ j : Fin 6, j.val ≠ 1 → a.testBit j.val = b.testBit j.val)
      (change : wireValue 6 M p a ≠ wireValue 6 M p b) :
      wireValue 6 M u a = false ∧ wireValue 6 M u b = true := by
    have kd := single_wire_changes v trivial trivial hp kP (by omega : 1 ≠ k) (bu.tail uk) same change
    have zsame := equal_without_path v trivial trivial (by omega : z < 6+11) same bz
    have ud : wireValue 6 M u a ≠ wireValue 6 M u b := by
      intro eq
      apply kd
      rw [gate a trivial,gate b trivial,eq,zsame]
    have no := noFall a b ord
    cases va : wireValue 6 M u a <;> cases vb : wireValue 6 M u b <;> simp_all [falls]
  have neutral (a b : Nat) (same : ∀ j : Fin 6, j.val ≠ 2 → a.testBit j.val = b.testBit j.val)
      (change : falls (wireValue 6 M p a) (wireValue 6 M p b)) : wireValue 6 M u a = !op := by
    have pd : wireValue 6 M p a ≠ wireValue 6 M p b := by rw [change.1,change.2]; decide
    have kd := single_wire_changes v trivial trivial hp kP (by omega : 2 ≠ k) ((cT.trans Tz).tail zk) same pd
    have usame := equal_without_path v trivial trivial (by omega : u < 6+11) same noC
    rw [gate a trivial,gate b trivial,← usame] at kd
    cases op <;> cases hu : wireValue 6 M u a <;> simp_all [binaryValue]
  have b0 := merge_values v nf m (base := 0) (Or.inl rfl)
  have b49 := merge_values v nf m (base := 49) (by unfold baseOK; decide)
  have rise0 : wireValue 6 M p 8 = false ∧ wireValue 6 M p 10 = true :=
    ⟨(b0 (false,true)).1,(b0 (true,true)).1⟩
  have rise49 : wireValue 6 M p 57 = false ∧ wireValue 6 M p 59 = true :=
    ⟨(b49 (false,true)).1,(b49 (true,true)).1⟩
  have u0 := transmitted 8 10 (by unfold inputsOrdered; decide +kernel) (by decide +kernel)
    (by rw [rise0.1,rise0.2]; decide)
  have u49 := transmitted 57 59 (by unfold inputsOrdered; decide +kernel) (by decide +kernel)
    (by rw [rise49.1,rise49.2]; decide)
  have u41 := neutral 41 45 (by decide +kernel) c41
  have u43 := neutral 43 47 (by decide +kernel) c43
  cases op with
  | false => exact noFall 41 57 (by unfold inputsOrdered; decide +kernel) ⟨u41,u49.1⟩
  | true => exact noFall 10 43 (by unfold inputsOrdered; decide +kernel) ⟨u0.2,u43⟩

end PEqualNP.Outside.V_meta_126859__k12.Local

namespace PEqualNP.Outside.V_meta_126859__k12.Local

open PEqualNP.Library.LRAT.LinkN

def sideIndex (swap : Bool) : Nat := if swap then 5 else 0

def sideRow (swap : Bool) (r : Nat) : Nat :=
  if swap then r / 2 % 16 * 2 + r % 2 * 32 + r / 32 % 2 else r

theorem fork_cannot_continue {n s x y : Nat} {M : Model} (fork : branchesAt n s M x)
    (stem : forcedPath n s M x y) : x = y := by
  rcases stem.cases_head with eq | ⟨_,edge,_⟩
  · exact eq
  · exact (fork_excludes_forced_edge fork edge).elim

theorem first_unique {n s i x y : Nat} {M : Model} (hx : firstBranch n s M i x)
    (hy : firstBranch n s M i y) : x = y :=
  fork_cannot_continue hx.2.2 (before_first_fork hy.2.1 hy.2.2 hx.2.1)

theorem earlier_fork_unreachable {n s i x y : Nat} {M : Model} (first : firstBranch n s M i x)
    (fork : branchesAt n s M y) (earlier : y < x) : ¬reaches n s M i y := by
  intro reach
  have stem := (forced_prefix first.2.1 reach earlier.le).2
  exact earlier.ne (fork_cannot_continue fork stem)

theorem alternating_values {a b c : Bool} (ab : a ≠ b) (bc : b ≠ c) :
    (falls a b ∨ falls b c) ∧ (falls b a ∨ falls c b) := by
  cases a <;> cases b <;> cases c <;> simp_all [falls]

theorem common_side_after_inverter {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M)
    (nf : NF 6 11 M) {h w p q t l k : Nat} (m : mergeData M h w p q) (inv : inverterPosition M h p t l)
    (swap : Bool) (hk : k < 17) (side : forcedPath 6 11 M (sideIndex swap) k) (c : forcedPath 6 11 M 2 k) :
    6+t < k := by
  have si : sideIndex swap < 6 := by cases swap <;> decide
  have sc : sideIndex swap ≠ 2 := by cases swap <;> decide
  have gate := shared_wire_is_gate sc side c
  have last := target_output_last v nf
  let r := sideRow swap 40
  have tab : (∀ j : Fin 6, j.val ≠ sideIndex swap → r.testBit j.val = (41:Nat).testBit j.val) ∧
      circuitRows r ≠ circuitRows 41 ∧ inputsOrdered 6 r 41 := by
    cases swap <;> unfold inputsOrdered r <;> decide +kernel
  have tab2 : (∀ j : Fin 6, j.val ≠ 2 → (41:Nat).testBit j.val = (45:Nat).testBit j.val) ∧
      circuitRows 41 ≠ circuitRows 45 ∧ inputsOrdered 6 41 45 := by unfold inputsOrdered; decide +kernel
  have changed (i x y : Nat) (hi : i < 6) (stem : forcedPath 6 11 M i k)
      (same : ∀ j : Fin 6, j.val ≠ i → x.testBit j.val = y.testBit j.val)
      (diff : circuitRows x ≠ circuitRows y) : wireValue 6 M k x ≠ wireValue 6 M k y :=
    single_wire_changes v trivial trivial (by omega) (by omega : k ≤ M.so) (by omega) stem same
      (by simpa only [output_value v nf] using diff)
  obtain ⟨fall,rise⟩ := alternating_values (changed _ _ _ si side tab.1 tab.2.1)
    (changed _ _ _ (by decide : 2 < 6) c tab2.1 tab2.2.1)
  obtain ⟨tp,pw,wh,hl⟩ := inverter_order m inv
  by_contra! le
  have notEarlier (x y : Nat) (ord : inputsOrdered 6 x y) (fd : falls (wireValue 6 M k x) (wireValue 6 M k y)) :=
    reach_le (fall_above_inputs v inv (by omega) hk ord fd).2
  have ge : 6+t ≤ k := fall.elim (notEarlier r 41 tab.2.2) (notEarlier 41 45 tab2.2.2)
  have eq : k = 6+t := by omega
  subst k
  have noRise (x y : Nat) (ord : inputsOrdered 6 x y) (up : falls (wireValue 6 M (6+t) y) (wireValue 6 M (6+t) x)) : False := by
    have rev : falls (M.w t y) (M.w t x) := by simpa [wireValue] using up
    exact Bool.false_ne_true (rev.2.symm.trans (inverter_antitone v m inv ord rev.1))
  exact rise.elim (noRise r 41 tab.2.2) (noRise 41 45 tab2.2.2)

def sideLayout (M : Model) (swap : Bool) (a h e z : Nat) : Prop :=
  firstBranch 6 11 M (sideIndex swap) a ∧ firstBranch 6 11 M (sideIndex (!swap)) z ∧
  firstBranch 6 11 M 4 e ∧ firstBranch 6 11 M 2 a ∧ a ≠ h ∧ e ≠ a ∧ e ≠ h ∧
  ∀ k, branchesAt 6 11 M k → k = a ∨ k = h ∨ k = e ∨ k = z

theorem choose_side {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M) (nf : NF 6 11 M)
    {a h e z w p q t l : Nat} (a0 : firstBranch 6 11 M 0 a) (hb : firstBranch 6 11 M 1 h)
    (e0 : firstBranch 6 11 M 4 e) (z0 : firstBranch 6 11 M 5 z) (nd : [a,h,e,z].Nodup)
    (m : mergeData M h w p q) (inv : inverterPosition M h p t l) (ch : ¬forcedPath 6 11 M 2 h) :
    ∃ swap a' z', sideLayout M swap a' h e z' := by
  have ct := (inverter_rows v m inv).2.2.1
  have route := ((ct.trans inv.2.2.2.2.1).tail m.2.2.2.2.1.1).trans (forced_reaches m.2.1)
  obtain ⟨k,ck,_⟩ := first_on_path route hb.1 hb.2.2
  have clash := separated_first_branches v nf (i := 2) (j := 4) (by unfold incompatiblePair; decide) ck e0
  have all (i : Nat) (fork : branchesAt 6 11 M i) : i = a ∨ i = h ∨ i = e ∨ i = z := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using all_forks_list v nf a0 hb e0 z0 nd fork
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  rcases all k ck.2.2 with rfl | rfl | rfl | rfl
  · exact ⟨false,_,_,a0,z0,e0,ck,nd.1.1,Ne.symm nd.1.2.1,Ne.symm nd.2.1.1,all⟩
  · exact (ch ck.2.1).elim
  · exact (clash rfl).elim
  · refine ⟨true,_,_,z0,a0,e0,ck,Ne.symm nd.2.1.2,nd.2.2.1,Ne.symm nd.2.1.1,?_⟩
    intro i fork
    rcases all i fork with h | h | h | h <;> tauto

theorem side_order {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M) (nf : NF 6 11 M)
    {swap : Bool} {a h e z w p q t l : Nat} (sd : sideLayout M swap a h e z)
    (hb : firstBranch 6 11 M 1 h) (m : mergeData M h w p q) (inv : inverterPosition M h p t l) :
    e < 6+t ∧ 6+t < a ∧ a < p ∧ forcedPath 6 11 M (6+t) a ∧ reaches 6 11 M a p ∧
      ¬reaches 6 11 M (sideIndex swap) (6+t) := by
  obtain ⟨sa,_,fe,ca,ah,ea,_,_⟩ := sd
  have hv := inverter_rows v m inv
  have ct := hv.2.2.1
  have et := hv.2.2.2
  have ta := common_side_after_inverter v nf m inv swap ca.1 sa.2.1 ca.2.1
  have stem := (forced_prefix ca.2.1 ct ta.le).2
  have cp := ct.trans inv.2.2.2.2.1
  have ap : a < p := by
    by_contra! le
    have pa := (forced_prefix ca.2.1 cp le).2
    exact ah (first_unique (i := 1) ⟨ca.1,m.2.2.1.trans pa,ca.2.2⟩ hb)
  have before : e < 6+t := by
    by_contra! le
    have ef := (forced_prefix fe.2.1 et le).1
    exact ea (first_unique fe ⟨ca.1,ef.trans stem,ca.2.2⟩)
  refine ⟨before,ta,ap,stem,through_stem ca.2.1 cp ap.le,?_⟩
  intro st
  have ht := inv.1
  exact (Nat.lt_irrefl (6+t)) (common_side_after_inverter v nf m inv swap (by omega : 6+t < 17)
    (forced_prefix sa.2.1 st ta.le).1 (forced_prefix ca.2.1 ct ta.le).1)

end PEqualNP.Outside.V_meta_126859__k12.Local

namespace PEqualNP.Outside.V_meta_126859__k12.Local

open PEqualNP.Library.LRAT.LinkN

def terminalRoute (n s : Nat) (M : Model) (stop : Nat → Prop) : Nat → Nat → Prop :=
  Relation.ReflTransGen (fun x y => readEdge n s M x y ∧ ¬stop x)

theorem route_stays_at_terminal {n s x y : Nat} {M : Model} {stop : Nat → Prop}
    (sx : stop x) (route : terminalRoute n s M stop x y) : x = y := by
  rcases route.cases_head with eq | ⟨_,edge,_⟩
  · exact eq
  · exact (edge.2 sx).elim

theorem cut_at_destination {n s x y : Nat} {M : Model} {cut : Nat → Prop}
    (route : pathAfterCut n s M cut x y) (start : ¬cut x) : ¬cut y := by
  rcases route.cases_tail with eq | ⟨_,_,edge⟩
  · exact eq.symm ▸ start
  · exact edge.2

theorem terminal_from_cut {n s x y : Nat} {M : Model} {cut stop : Nat → Prop}
    (route : pathAfterCut n s M cut x y) (start : ¬cut x)
    (clear : ∀ k < y, ¬cut k → ¬stop k) : terminalRoute n s M stop x y := by
  induction route with
  | refl => exact .refl
  | @tail a b prior edge ih =>
    have ab := edge_increases edge.1
    exact (ih (fun k hk => clear k (lt_trans hk ab))).tail
      ⟨edge.1, clear a ab (cut_at_destination prior start)⟩

theorem cut_before_source {n s x y : Nat} {M : Model} {cut : Nat → Prop} (route : reaches n s M x y)
    (clear : ∀ u, x < u → ¬cut u) : pathAfterCut n s M cut x y := by
  induction route with
  | refl => exact .refl
  | @tail a b prior edge ih => exact ih.tail ⟨edge,clear b (lt_of_le_of_lt (reach_le prior) (edge_increases edge))⟩

theorem fork_for_two_terminals {n s x a b : Nat} {M : Model} {stop : Nat → Prop}
    (sa : stop a) (sb : stop b) (ab : a ≠ b) (ra : terminalRoute n s M stop x a)
    (rb : terminalRoute n s M stop x b) : ∃ k, x ≤ k ∧ ¬stop k ∧ branchesAt n s M k := by
  induction ra using Relation.ReflTransGen.head_induction_on with
  | refl => exact (ab (route_stays_at_terminal sa rb)).elim
  | @head x u eu _ ih =>
    rcases rb.cases_head with eq | ⟨v,ev,tail⟩
    · exact (eu.2 (eq.symm ▸ sb)).elim
    · by_cases uv : u = v
      · subst v
        obtain ⟨k,hk,sk,fork⟩ := ih tail
        exact ⟨k,(edge_increases eu.1).le.trans hk,sk,fork⟩
      · exact ⟨x,le_rfl,eu.2,u,v,eu.1,ev.1,uv⟩

theorem no_three_terminals {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M) (nf : NF 6 11 M)
    {x z a b c : Nat} {stop : Nat → Prop} (forks : ∀ k, branchesAt 6 11 M k → ¬stop k → k = z)
    (sa : stop a) (sb : stop b) (sc : stop c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ra : terminalRoute 6 11 M stop x a) (rb : terminalRoute 6 11 M stop x b)
    (rc : terminalRoute 6 11 M stop x c) : False := by
  induction ra using Relation.ReflTransGen.head_induction_on with
  | refl => exact ab (route_stays_at_terminal sa rb)
  | @head x u eu tailA ih =>
    rcases rb.cases_head with eq | ⟨v',ev,tailB⟩
    · exact eu.2 (eq.symm ▸ sb)
    rcases rc.cases_head with eq | ⟨w,ew,tailC⟩
    · exact eu.2 (eq.symm ▸ sc)
    have noPair {y i j : Nat} (xy : readEdge 6 11 M x y) (fx : branchesAt 6 11 M x)
        (si : stop i) (sj : stop j) (ne : i ≠ j) (pi : terminalRoute 6 11 M stop y i)
        (pj : terminalRoute 6 11 M stop y j) : False := by
      obtain ⟨k,yk,sk,fk⟩ := fork_for_two_terminals si sj ne pi pj
      have eqx := forks x fx eu.2
      have eqk := forks k fk sk
      have lt := edge_increases xy
      omega
    by_cases uv : u = v'
    · subst v'
      by_cases uw : u = w
      · subst w
        exact ih tailB tailC
      · exact noPair eu.1 ⟨u,w,eu.1,ew.1,uw⟩ sa sb ab tailA tailB
    · have fx : branchesAt 6 11 M x := ⟨u,v',eu.1,ev.1,uv⟩
      rcases two_successors_exhaust v nf eu.1 ev.1 uv ew.1 with eq | eq
      · subst w
        exact noPair eu.1 fx sa sc ac tailA tailC
      · subst w
        exact noPair ev.1 fx sb sc bc tailB tailC

end PEqualNP.Outside.V_meta_126859__k12.Local

namespace PEqualNP.Outside.V_meta_126859__k12.Local

open PEqualNP.Library.LRAT.LinkN

abbrev singleInput (i x y : Nat) : Prop := ∀ k : Fin 6, k.val ≠ i → x.testBit k.val = y.testBit k.val

theorem equal_on_sources {n s k x y : Nat} {M : Model} {f : Nat → Bool} {R : Nat → Prop}
    (v : Valid n s f R M) (rx : R x) (ry : R y) (hk : k < n+s)
    (same : ∀ i : Fin n, reaches n s M i.val k → x.testBit i.val = y.testBit i.val) :
    wireValue n M k x = wireValue n M k y := by
  by_contra diff
  obtain ⟨i,hi,bits,path⟩ := trace_signed v rx ry k hk diff
  exact bits (same ⟨i,hi⟩ (signed_to_unsigned path))

theorem nondecreasing_side {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M)
    {h p t l i k x y : Nat} (inv : inverterPosition M h p t l) (noPath : ¬reaches 6 11 M i (6+t))
    (kh : k ≤ h) (hk : k < 17) (same : singleInput i x y) (order : inputsOrdered 6 x y) :
    ¬falls (wireValue 6 M k x) (wireValue 6 M k y) := by
  intro fall
  have drop := (fall_above_inputs v inv kh hk order fall).1
  have ht := inv.1
  have eq : M.w t x = M.w t y := by
    simpa [wireValue] using equal_without_path v trivial trivial (by omega : 6+t < 6+11) same noPath
  exact Bool.false_ne_true (drop.2.symm.trans (eq.symm.trans drop.1))

theorem earlier_e_value {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M) (nf : NF 6 11 M)
    {swap : Bool} {a h e z w p q t l : Nat} (sd : sideLayout M swap a h e z)
    (hb : firstBranch 6 11 M 1 h) (hd : firstBranch 6 11 M 3 h)
    (m : mergeData M h w p q) (inv : inverterPosition M h p t l) (r : Nat) : wireValue 6 M e r = r.testBit 4 := by
  by_cases raw : e = 4
  · subst e; rfl
  obtain ⟨et,ta,ap,_,_,_⟩ := side_order v nf sd hb m inv
  obtain ⟨_,pw,wh,_⟩ := inverter_order m inv
  obtain ⟨sa,_,fe,ca,_,_,_,_⟩ := sd
  have options : ∀ k : Fin 6, k.val ≠ 4 → k.val ≠ sideIndex (!swap) →
      k.val = sideIndex swap ∨ k.val = 2 ∨ k.val = 1 ∨ k.val = 3 := by cases swap <;> decide +kernel
  have eqOn (x y : Nat) (eEq : x.testBit 4 = y.testBit 4)
      (zEq : x.testBit (sideIndex (!swap)) = y.testBit (sideIndex (!swap))) :
      wireValue 6 M e x = wireValue 6 M e y := by
    apply equal_on_sources v trivial trivial fe.1
    intro j path
    by_cases je : j.val = 4
    · simpa only [je] using eEq
    by_cases jz : j.val = sideIndex (!swap)
    · simpa only [jz] using zEq
    rcases options j je jz with js | js | js | js
    · exact (earlier_fork_unreachable sa fe.2.2 (by omega) (js ▸ path)).elim
    · exact (earlier_fork_unreachable ca fe.2.2 (by omega) (js ▸ path)).elim
    · exact (earlier_fork_unreachable hb fe.2.2 (by omega) (js ▸ path)).elim
    · exact (earlier_fork_unreachable hd fe.2.2 (by omega) (js ▸ path)).elim
  let lo (bit : Bool) := sideRow swap (if bit then 42 else 11)
  let hi (bit : Bool) := sideRow swap (if bit then 58 else 27)
  have tab : ∀ b : Bool, (lo b).testBit 4 = false ∧ (hi b).testBit 4 = true ∧
      (lo b).testBit (sideIndex (!swap)) = b ∧ (hi b).testBit (sideIndex (!swap)) = b ∧
      inputsOrdered 6 (lo b) (hi b) ∧ singleInput 4 (lo b) (hi b) ∧ circuitRows (lo b) ≠ circuitRows (hi b) := by
    cases swap <;> unfold inputsOrdered singleInput lo hi <;> decide +kernel
  let bit := r.testBit (sideIndex (!swap))
  obtain ⟨loE,hiE,loZ,hiZ,ord,same,fd⟩ := tab bit
  have last := target_output_last v nf
  have he := fe.1
  have diff := single_wire_changes v trivial trivial (by omega) (by omega : e ≤ M.so) (Ne.symm raw) fe.2.1 same
    (by simpa only [output_value v nf] using fd)
  have mono : ¬falls (wireValue 6 M e (lo bit)) (wireValue 6 M e (hi bit)) := by
    intro drop
    have bound := reach_le (fall_above_inputs v inv (by omega) he ord drop).2
    omega
  have vals : wireValue 6 M e (lo bit) = false ∧ wireValue 6 M e (hi bit) = true := by
    cases v0 : wireValue 6 M e (lo bit) <;> cases v1 : wireValue 6 M e (hi bit) <;> simp_all [falls]
  cases er : r.testBit 4 with
  | false => exact (eqOn r (lo bit) (er.trans loE.symm) loZ.symm).trans vals.1
  | true => exact (eqOn r (hi bit) (er.trans hiE.symm) hiZ.symm).trans vals.2

theorem side_samples {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M) (nf : NF 6 11 M)
    {swap : Bool} {a h e z w p q t l : Nat} (sd : sideLayout M swap a h e z)
    (hb : firstBranch 6 11 M 1 h) (m : mergeData M h w p q) (inv : inverterPosition M h p t l)
    {b : Nat} (ok : b = 0 ∨ b = 16 ∨ b = 40 ∨ b = 12) :
    wireValue 6 M a (sideRow swap b) = false ∧ wireValue 6 M a (sideRow swap (b+1)) = true := by
  obtain ⟨_,ta,ap,_,_,noSide⟩ := side_order v nf sd hb m inv
  obtain ⟨_,pw,wh,_⟩ := inverter_order m inv
  obtain ⟨sa,_,_,ca,_,_,_,_⟩ := sd
  have sat : sideIndex swap < 6 := by cases swap <;> decide
  have sc : sideIndex swap ≠ 2 := by cases swap <;> decide
  have gate := shared_wire_is_gate sc sa.2.1 ca.2.1
  have last := target_output_last v nf
  have ha := sa.1
  have fact : singleInput (sideIndex swap) (sideRow swap b) (sideRow swap (b+1)) ∧
      inputsOrdered 6 (sideRow swap b) (sideRow swap (b+1)) ∧
      circuitRows (sideRow swap b) ≠ circuitRows (sideRow swap (b+1)) := by
    rcases ok with rfl | rfl | rfl | rfl <;> cases swap <;> unfold singleInput inputsOrdered <;> decide +kernel
  have diff := single_wire_changes v trivial trivial (by omega) (by omega : a ≤ M.so) (by omega) sa.2.1 fact.1
    (by simpa only [output_value v nf] using fact.2.2)
  have no := nondecreasing_side v inv noSide (by omega : a ≤ h) ha fact.1 fact.2.1
  cases v0 : wireValue 6 M a (sideRow swap b) <;> cases v1 : wireValue 6 M a (sideRow swap (b+1)) <;> simp_all [falls]

theorem side_at_boundary {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M) (nf : NF 6 11 M)
    {swap : Bool} {a h e z w p q t l : Nat} (sd : sideLayout M swap a h e z)
    (hb : firstBranch 6 11 M 1 h) (hd : firstBranch 6 11 M 3 h)
    (m : mergeData M h w p q) (inv : inverterPosition M h p t l) :
    wireValue 6 M a 0 = false ∧ wireValue 6 M a (sideRow swap 32) = false ∧
      wireValue 6 M a 33 = true ∧ wireValue 6 M a (sideRow swap 17) = true := by
  obtain ⟨_,_,ap,_,_,_⟩ := side_order v nf sd hb m inv
  obtain ⟨_,pw,wh,_⟩ := inverter_order m inv
  have noB := earlier_fork_unreachable hb sd.1.2.2 (by omega)
  have noD := earlier_fork_unreachable hd sd.1.2.2 (by omega)
  have eq (x y : Nat) (same : ∀ j : Fin 6, j.val ≠ 1 → j.val ≠ 3 → x.testBit j.val = y.testBit j.val) :=
    equal_without_two_paths v trivial trivial sd.1.1 same noB noD
  have s0 := side_samples v nf sd hb m inv (b := 0) (Or.inl rfl)
  have s16 := side_samples v nf sd hb m inv (b := 16) (Or.inr (Or.inl rfl))
  have s40 := side_samples v nf sd hb m inv (b := 40) (by decide)
  exact ⟨(eq 0 (sideRow swap 0) (by cases swap <;> decide +kernel)).trans s0.1,
    (eq (sideRow swap 32) (sideRow swap 40) (by cases swap <;> decide +kernel)).trans s40.1,
    (eq 33 (sideRow swap 41) (by cases swap <;> decide +kernel)).trans s40.2,s16.2⟩

end PEqualNP.Outside.V_meta_126859__k12.Local

namespace PEqualNP.Outside.V_meta_126859__k12.Local

open PEqualNP.Library.LRAT.LinkN

theorem cut_route_from_one {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M)
    {i k x y : Nat} {cut : Nat → Prop} (hk : k < 17) (diff : wireValue 6 M k x ≠ wireValue 6 M k y)
    (same : singleInput i x y) (stable : ∀ u, cut u → wireValue 6 M u x = wireValue 6 M u y) :
    pathAfterCut 6 11 M cut i k := by
  obtain ⟨u,raw | stop,du,path⟩ := trace_difference v trivial trivial cut hk diff
  · have bits : x.testBit u ≠ y.testBit u := by simpa [wireValue,raw] using du
    have ui : u = i := by by_contra ne; exact bits (same ⟨u,raw⟩ ne)
    exact ui ▸ weaken_cut path (fun _ h => Or.inr h)
  · exact (du (stable u stop)).elim

theorem other_reaches_side {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M) (nf : NF 6 11 M)
    {swap : Bool} {a h e z w p q t l : Nat} (sd : sideLayout M swap a h e z)
    (hb : firstBranch 6 11 M 1 h) (hd : firstBranch 6 11 M 3 h)
    (m : mergeData M h w p q) (inv : inverterPosition M h p t l) :
    pathAfterCut 6 11 M (fun u => u = e) (sideIndex (!swap)) a := by
  have a41 := (side_samples v nf sd hb m inv (b := 40) (by decide)).2
  have a13 := (side_samples v nf sd hb m inv (b := 12) (by decide)).2
  have ca := sd.2.2.2.1
  have ha := ca.1
  have ta := (side_order v nf sd hb m inv).2.1
  have last := target_output_last v nf
  have f41 : circuitRows (sideRow swap 41) ≠ circuitRows (sideRow swap 45) := by cases swap <;> decide +kernel
  have diff := single_wire_changes v trivial trivial (by omega) (by omega : a ≤ M.so) (by omega : 2 ≠ a) ca.2.1
    (by cases swap <;> decide +kernel : singleInput 2 (sideRow swap 41) (sideRow swap 45))
    (by simpa only [output_value v nf] using f41)
  have a45 : wireValue 6 M a (sideRow swap 45) = false := by
    cases z45 : wireValue 6 M a (sideRow swap 45) <;> simp_all
  apply cut_route_from_one v ha (x := sideRow swap 13) (y := sideRow swap 45)
  · change wireValue 6 M a (sideRow swap 13) = true at a13
    rw [a13,a45]; decide
  · cases swap <;> unfold singleInput <;> decide +kernel
  · intro u eq
    change u = e at eq
    subst u
    rw [earlier_e_value v nf sd hb hd m inv,earlier_e_value v nf sd hb hd m inv]
    cases swap <;> decide +kernel

theorem other_reaches_left {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M) (nf : NF 6 11 M)
    {swap : Bool} {a h e z w p q t l : Nat} (sd : sideLayout M swap a h e z)
    (hb : firstBranch 6 11 M 1 h) (hd : firstBranch 6 11 M 3 h)
    (m : mergeData M h w p q) (inv : inverterPosition M h p t l) :
    pathAfterCut 6 11 M (fun u => u = a ∨ u = e) (sideIndex (!swap)) p := by
  obtain ⟨et,ta,ap,TtoA,_,_⟩ := side_order v nf sd hb m inv
  obtain ⟨_,pw,wh,hl⟩ := inverter_order m inv
  obtain ⟨_,_,a33,a17⟩ := side_at_boundary v nf sd hb hd m inv
  have hw := m.1
  have p33 : wireValue 6 M p 33 = true := (merge_values v nf m (base := 33) (by unfold baseOK; decide) (false,false)).1
  have p17 : wireValue 6 M p (sideRow swap 17) = false := by
    cases swap
    · exact (merge_values v nf m (base := 17) (by unfold baseOK; decide) (false,false)).1
    · exact (merge_values v nf m (base := 48) (by unfold baseOK; decide) (false,false)).1
  obtain ⟨u,raw | cut | ⟨lo,hi,op⟩,drop,path⟩ := trace_fall v trivial trivial (fun u => u = a ∨ u = e)
    (by omega : p < 6+11) (show falls (wireValue 6 M p 33) (wireValue 6 M p (sideRow swap 17)) from ⟨p33,p17⟩)
  · have test : ∀ j : Fin 6, falls ((33:Nat).testBit j.val) ((sideRow swap 17).testBit j.val) →
        j.val = sideIndex (!swap) := by cases swap <;> unfold falls <;> decide +kernel
    have eq := test ⟨u,raw⟩ (by simpa [wireValue,raw] using drop)
    exact eq ▸ path
  · rcases cut with rfl | rfl
    · exact (Bool.false_ne_true (drop.2.symm.trans a17)).elim
    · have e0 : wireValue 6 M u 33 = false := earlier_e_value v nf sd hb hd m inv 33
      exact (Bool.false_ne_true (e0.symm.trans drop.1)).elim
  · have uniq := inv.2.2.2.2.2.2.2.1 (u-6) (by omega) op
    rcases uniq with eq | eq
    · have ut : u = 6+t := by omega
      have shorter := below_forced_cut TtoA ta.ne (Or.inl rfl : a = a ∨ a = e) (ut ▸ path)
      omega
    · have below := reach_le (forget_cut path)
      omega

end PEqualNP.Outside.V_meta_126859__k12.Local

namespace PEqualNP.Outside.V_meta_126859__k12.Local

open PEqualNP.Library.LRAT.LinkN

theorem no_hidden_exit {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M) (nf : NF 6 11 M)
    {swap : Bool} {a h e z w p q t l : Nat} (sd : sideLayout M swap a h e z)
    (hb : firstBranch 6 11 M 1 h) (m : mergeData M h w p q) (inv : inverterPosition M h p t l)
    (toA : pathAfterCut 6 11 M (fun u => u = e) (sideIndex (!swap)) a)
    (toP : pathAfterCut 6 11 M (fun u => u = a ∨ u = e) (sideIndex (!swap)) p)
    (escape : pathAfterCut 6 11 M (fun u => u = a ∨ u = e ∨ u = h) (sideIndex (!swap)) M.so) : False := by
  obtain ⟨et,ta,ap,_,_,_⟩ := side_order v nf sd hb m inv
  obtain ⟨_,pw,wh,hl⟩ := inverter_order m inv
  have last := target_output_last v nf
  have ll := inv.2.1
  have raw : sideIndex (!swap) < 6 := by cases swap <;> decide
  have ne4 : 4 ≠ sideIndex (!swap) := by cases swap <;> decide
  have neq : sideIndex (!swap) ≠ e := by
    intro eq
    exact ne4 ((input_endpoint (forced_reaches sd.2.2.1.2.1) (eq ▸ raw)).trans eq.symm)
  let stop := fun u => u = a ∨ u = e ∨ u = h ∨ u = M.so
  have routeA : terminalRoute 6 11 M stop (sideIndex (!swap)) a := by
    apply terminal_from_cut toA neq
    intro k ka ne
    dsimp only [stop] at ⊢
    change k ≠ e at ne
    omega
  have ph := (forced_reaches m.2.1).head m.2.2.2.2.1.1
  have phClean : pathAfterCut 6 11 M (fun u => u = a ∨ u = e) p h := cut_before_source ph (by
    intro u pu; omega)
  have routeH : terminalRoute 6 11 M stop (sideIndex (!swap)) h := by
    apply terminal_from_cut (toP.trans phClean)
    · omega
    · intro k kh ne
      dsimp only [stop] at ⊢
      change ¬(k = a ∨ k = e) at ne
      omega
  have routeOut : terminalRoute 6 11 M stop (sideIndex (!swap)) M.so := by
    apply terminal_from_cut escape
    · omega
    · intro k kout ne
      dsimp only [stop] at ⊢
      change ¬(k = a ∨ k = e ∨ k = h) at ne
      omega
  apply no_three_terminals v nf (z := z) _ (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))
    (Or.inr (Or.inr (Or.inr rfl))) (by omega) (by omega) (by omega) routeA routeH routeOut
  intro k fork interior
  have opts := sd.2.2.2.2.2.2.2 k fork
  change ¬(k = a ∨ k = e ∨ k = h ∨ k = M.so) at interior
  tauto

theorem determined_by_boundary {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M) (nf : NF 6 11 M)
    {swap : Bool} {a h e z w p q t l : Nat} (sd : sideLayout M swap a h e z)
    (hb : firstBranch 6 11 M 1 h) (hd : firstBranch 6 11 M 3 h)
    (m : mergeData M h w p q) (inv : inverterPosition M h p t l) {r s : Nat}
    (va : wireValue 6 M a r = wireValue 6 M a s) (ve : wireValue 6 M e r = wireValue 6 M e s)
    (vh : wireValue 6 M h r = wireValue 6 M h s) : circuitRows r = circuitRows s := by
  have toA := other_reaches_side v nf sd hb hd m inv
  have toP := other_reaches_left v nf sd hb hd m inv
  have last := target_output_last v nf
  have options : ∀ i : Fin 6, i.val = sideIndex (!swap) ∨ i.val = sideIndex swap ∨
      i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by cases swap <;> decide +kernel
  let cut := fun u => u = a ∨ u = e ∨ u = h
  have fixed (u : Nat) (hu : cut u) : wireValue 6 M u r = wireValue 6 M u s := by
    rcases hu with rfl | rfl | rfl
    · exact va
    · exact ve
    · exact vh
  by_contra diff
  have out : wireValue 6 M M.so r ≠ wireValue 6 M M.so s := by simpa only [output_value v nf] using diff
  obtain ⟨u,raw | atCut,du,path⟩ := trace_difference v trivial trivial cut (by omega) out
  · have escape : pathAfterCut 6 11 M cut u M.so := weaken_cut path (fun _ h => Or.inr h)
    have blocked {i k : Nat} (eq : u = i) (first : firstBranch 6 11 M i k) (member : cut k) : False := by
      have stem : forcedPath 6 11 M u k := eq.symm ▸ first.2.1
      by_cases same : u = k
      · exact du (same.symm ▸ fixed k member)
      · have lt := below_forced_cut stem same member escape
        have bound := first.1
        omega
    rcases options ⟨u,raw⟩ with eq | eq | eq | eq | eq | eq
    · exact no_hidden_exit v nf sd hb m inv toA toP (eq ▸ escape)
    · exact blocked eq sd.1 (Or.inl rfl)
    · exact blocked eq hb (Or.inr (Or.inr rfl))
    · exact blocked eq sd.2.2.2.1 (Or.inl rfl)
    · exact blocked eq hd (Or.inr (Or.inr rfl))
    · exact blocked eq sd.2.2.1 (Or.inr (Or.inl rfl))
  · exact du (fixed u atCut)

theorem impossible_side {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M) (nf : NF 6 11 M)
    {swap : Bool} {a h e z w p q t l : Nat} (sd : sideLayout M swap a h e z)
    (hb : firstBranch 6 11 M 1 h) (hd : firstBranch 6 11 M 3 h)
    (m : mergeData M h w p q) (inv : inverterPosition M h p t l) : False := by
  let r := sideRow swap 32
  have tab : circuitRows 0 ≠ circuitRows r ∧ (0:Nat).testBit 4 = r.testBit 4 ∧
      singleInput (sideIndex swap) r 33 ∧ inputsOrdered 6 r 33 := by
    cases swap <;> unfold inputsOrdered singleInput r <;> decide +kernel
  obtain ⟨a0,ar,_,_⟩ := side_at_boundary v nf sd hb hd m inv
  have h0 : wireValue 6 M h 0 = false := shared_base_values v nf hb hd m inv (base := 0) (Or.inl rfl) (false,false)
  have h33 : wireValue 6 M h 33 = false := shared_base_values v nf hb hd m inv (base := 33)
    (by unfold baseOK; decide) (false,false)
  have hr : wireValue 6 M h r = true := by
    cases bit : wireValue 6 M h r with
    | true => rfl
    | false =>
      exfalso
      apply tab.1 (determined_by_boundary v nf sd hb hd m inv (a0.trans ar.symm) _ (h0.trans bit.symm))
      rw [earlier_e_value v nf sd hb hd m inv,earlier_e_value v nf sd hb hd m inv]
      exact tab.2.1
  have noSide := (side_order v nf sd hb m inv).2.2.2.2.2
  exact nondecreasing_side v inv noSide le_rfl hb.1 tab.2.2.1 tab.2.2.2 ⟨hr,h33⟩

end PEqualNP.Outside.V_meta_126859__k12.Local

namespace PEqualNP.Outside.V_meta_126859__k12.Local

open PEqualNP.Library.LRAT.LinkN

theorem no_eleven_model {M : Model} (v : Valid 6 11 circuitRows (fun _ => True) M) (nf : NF 6 11 M) : False := by
  obtain ⟨a,h,e,z,ha,hb,hd,he,hz,nd⟩ := eleven_layout v nf
  obtain ⟨w,p,q,data⟩ := shared_and_inputs v nf hb hd
  have m : mergeData M h w p q := data
  obtain ⟨t,l,inv⟩ := upstream_inverter v nf hb hd m
  by_cases ch : forcedPath 6 11 M 2 h
  · exact impossible_shared_c v nf m inv ch
  · obtain ⟨swap,s,other,sd⟩ := choose_side v nf ha hb he hz nd m inv ch
    exact impossible_side v nf sd hb hd m inv

end PEqualNP.Outside.V_meta_126859__k12.Local

theorem PEqualNP.Outside.V_meta_126859__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699760182566916437 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699760182566916437 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := by
  refine ⟨PEqualNP.Outside.V_meta_126859__k12.Local.upper12, ?_⟩
  intro t used
  have lower := PEqualNP.Outside.V_meta_126859__k12.Local.at_least_eleven used
  by_contra! small
  have exactSize : t = 11 := by omega
  subst t
  obtain ⟨M, valid, normal⟩ := PEqualNP.Outside.V_meta_126859__k12.Local.normal_model_of_size used
  exact PEqualNP.Outside.V_meta_126859__k12.Local.no_eleven_model valid normal
