import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1533

open PEqualNP.CircuitLowerBounds

def nextWires (wires : List Bool) (gate : Gate) :=
  wires ++ [gate.op.eval (gate.inputs.map (fun index => wires.getD index false))]

def Positive (base : Nat) (gates : List Gate) : Prop :=
  ∀ pos : Fin gates.length, let gate := gates[pos];
    (gate.op = GateOp.and ∨ gate.op = GateOp.or) ∧ gate.inputs.length ≤ 2 ∧
    ∀ index ∈ gate.inputs, index < base + pos.val

def Available {Query : Type} (word : Query → List Bool) (base : Nat) (gates : List Gate)
    (value : Query → Prop) : Prop :=
  ∃ wire < base + gates.length, ∀ query,
    ((gates.foldl nextWires (word query)).getD wire false = true ↔ value query)

lemma length_fold (gates : List Gate) (wires : List Bool) :
    (gates.foldl nextWires wires).length = wires.length + gates.length := by
  induction gates generalizing wires with
  | nil => simp
  | cons gate tail ih => simp [ih, nextWires, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

lemma positive_append {base : Nat} {first rest : List Gate} (hf : Positive base first)
    (hr : Positive (base + first.length) rest) : Positive base (first ++ rest) := by
  intro pos
  by_cases before : pos.val < first.length
  · simpa [List.getElem_append_left before] using hf ⟨pos.val, before⟩
  · have remaining : pos.val - first.length < rest.length := by have := pos.isLt; simp at this; omega
    have eqn : base + first.length + (pos.val - first.length) = base + pos.val := by omega
    simpa [List.getElem_append_right (by omega : first.length ≤ pos.val), eqn] using
      hr ⟨pos.val - first.length, remaining⟩

lemma getD_old (wires more : List Bool) {wire : Nat} (bound : wire < wires.length) :
    (wires ++ more).getD wire false = wires.getD wire false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append, bound]

lemma available_append {Query : Type} {word : Query → List Bool} {base : Nat}
    (length_word : ∀ query, (word query).length = base) {first : List Gate}
    {value : Query → Prop} (found : Available word base first value) (more : List Gate) :
    Available word base (first ++ more) value := by
  induction more using List.reverseRecOn with
  | nil => simpa using found
  | append_singleton tail gate ih =>
    obtain ⟨wire, bound, eval⟩ := ih
    refine ⟨wire, by simp at bound ⊢; omega, fun query => ?_⟩
    rw [← List.append_assoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (((first ++ tail).foldl nextWires (word query)) ++ [_]).getD wire false = true ↔ _
    rw [getD_old _ _ (by simpa only [length_fold, length_word] using bound)]
    exact eval query

lemma available_congr {Query : Type} {word : Query → List Bool} {base : Nat} {gates : List Gate}
    {a b : Query → Prop} (ha : Available word base gates a) (hab : ∀ q, a q ↔ b q) :
    Available word base gates b := by
  obtain ⟨idx, bound, eval⟩ := ha
  exact ⟨idx, bound, fun q => (eval q).trans (hab q)⟩

lemma single_gate {Query : Type} {word : Query → List Bool} {base : Nat} {gates : List Gate}
    (hlen : ∀ q, (word q).length = base) {a b : Query → Prop}
    (ha : Available word base gates a) (hb : Available word base gates b) (isAnd : Bool) :
    ∃ gate : Gate, Positive (base + gates.length) [gate] ∧
      Available word base (gates ++ [gate])
        (fun q => if isAnd then a q ∧ b q else a q ∨ b q) := by
  obtain ⟨left, bl, el⟩ := ha
  obtain ⟨right, br, er⟩ := hb
  let gate : Gate := ⟨if isAnd then GateOp.and else GateOp.or, [left, right]⟩
  refine ⟨gate, ?_, base + gates.length, by simp, fun q => ?_⟩
  · intro pos
    cases isAnd <;> simp [gate, bl, br]
  · let wires := gates.foldl nextWires (word q)
    have hwlen : wires.length = base + gates.length := by simp [wires, length_fold, hlen]
    change ((gates ++ [gate]).foldl nextWires (word q)).getD _ _ = _ ↔ _
    rw [List.foldl_append]
    change (wires ++ [_]).getD (base + gates.length) false = _ ↔ _
    rw [← hwlen]
    have last_val (bit : Bool) : (wires ++ [bit]).getD wires.length false = bit := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append]
    rw [last_val]
    cases isAnd <;> simp [gate, GateOp.eval] <;> first | exact or_congr (el q) (er q) | exact and_congr (el q) (er q)

lemma accumulate {Query Item : Type} {word : Query → List Bool} {base : Nat}
    (hlen : ∀ q, (word q).length = base) (items : List Item) (value : Item → Query → Prop)
    {gates : List Gate} (seed : Query → Prop) (hs : Available word base gates seed)
    (hsources : ∀ item ∈ items, Available word base gates (value item)) (isAnd : Bool) :
    ∃ more : List Gate, more.length ≤ items.length ∧ Positive (base + gates.length) more ∧
      Available word base (gates ++ more)
        (fun q => if isAnd then seed q ∧ ∀ item ∈ items, value item q
          else seed q ∨ ∃ item ∈ items, value item q) := by
  induction items with
  | nil =>
    refine ⟨[], by simp, fun pos => Fin.elim0 pos, ?_⟩
    simp only [List.append_nil]
    exact available_congr hs (fun q => by cases isAnd <;> simp)
  | cons item tail ih =>
    obtain ⟨first, bf, pf, vf⟩ := ih (fun x hx => hsources x (by simp [hx]))
    obtain ⟨gate, pg, vg⟩ := single_gate hlen vf
      (available_append hlen (hsources item (by simp)) first) isAnd
    refine ⟨first ++ [gate], by simp; omega, positive_append pf (by simpa [Nat.add_assoc] using pg), ?_⟩
    rw [← List.append_assoc]
    apply available_congr vg
    intro q
    cases isAnd <;> simp only [Bool.false_eq_true, Bool.true_eq, if_false, if_true, List.mem_cons] <;> grind

lemma ordered_build {Query Node : Type} [DecidableEq Node] {word : Query → List Bool} {base : Nat}
    (hlen : ∀ q, (word q).length = base) (nodes : Finset Node) (rank cost : Node → Nat)
    (result : Node → Query → Prop) (gates : List Gate)
    (step : ∀ node ∈ nodes, ∀ pre : List Gate,
      (∀ other ∈ nodes, rank other < rank node → Available word base (gates ++ pre) (result other)) →
      ∃ added : List Gate, added.length ≤ cost node ∧ Positive (base + (gates ++ pre).length) added ∧
        Available word base ((gates ++ pre) ++ added) (result node)) :
    ∃ more : List Gate, more.length ≤ nodes.sum cost ∧ Positive (base + gates.length) more ∧
      ∀ node ∈ nodes, Available word base (gates ++ more) (result node) := by
  classical
  induction nodes using Finset.strongInductionOn with
  | _ nodes ih =>
    by_cases hne : nodes.Nonempty
    · obtain ⟨last, hm, hmax⟩ := nodes.exists_max_image rank hne
      have smaller := Finset.erase_ssubset hm
      obtain ⟨first, bf, pf, vf⟩ := ih (nodes.erase last) smaller (by
        intro node hn pre hprev
        apply step node (Finset.mem_of_mem_erase hn) pre
        intro other ho hlt
        apply hprev other (Finset.mem_erase.mpr ⟨?_, ho⟩) hlt
        rintro rfl
        exact (Nat.not_lt_of_ge (hmax _ (Finset.mem_of_mem_erase hn))) hlt)
      obtain ⟨more, bm, pm, vm⟩ := step last hm first (by
        intro other ho hlt
        exact vf other (Finset.mem_erase.mpr ⟨fun he => by subst other; omega, ho⟩))
      refine ⟨first ++ more, ?_, positive_append pf (by simpa [Nat.add_assoc] using pm), ?_⟩
      · rw [List.length_append]
        exact (Nat.add_le_add bf bm).trans_eq (Finset.sum_erase_add _ cost hm)
      · intro node hn
        by_cases eqn : node = last
        · subst node; simpa [List.append_assoc] using vm
        · simpa [List.append_assoc] using available_append hlen (vf node (Finset.mem_erase.mpr ⟨eqn, hn⟩)) more
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨[], by simp, fun pos => Fin.elim0 pos, by simp⟩

def Requires {Node : Type} (edges : Finset (Node × Node)) (a b : Node) : Prop :=
  Relation.ReflTransGen (fun u v => (u,v) ∈ edges) a b

def Survives {Node Query : Type} (edges : Finset (Node × Node)) (allow : Node → Query → Prop)
    (node : Node) (q : Query) : Prop := ∀ other, Requires edges node other → allow other q

lemma survives_step {Node Query : Type} (edges : Finset (Node × Node)) (allow : Node → Query → Prop)
    (node : Node) (q : Query) :
    Survives edges allow node q ↔ allow node q ∧ ∀ other, (node,other) ∈ edges → Survives edges allow other q := by
  constructor
  · intro all
    exact ⟨all _ .refl, fun other he target path => all target (.head he path)⟩
  · rintro ⟨here, next⟩ target path
    rcases path.cases_head with rfl | ⟨other, he, rest⟩
    · exact here
    · exact next other he _ rest

lemma compile_sweep {Node Query : Type} [Fintype Node] [DecidableEq Node] (edges : Finset (Node × Node))
    (rank : Node → Nat) (order : ∀ edge ∈ edges, rank edge.2 < rank edge.1)
    {word : Query → List Bool} {base : Nat} (hlen : ∀ q, (word q).length = base)
    (allow : Node → Query → Prop) (gates : List Gate) (hav : ∀ node, Available word base gates (allow node)) :
    ∃ more : List Gate, more.length ≤ edges.card ∧ Positive (base + gates.length) more ∧
      ∀ node, Available word base (gates ++ more) (Survives edges allow node) := by
  classical
  let bucket := fun node : Node => edges.filter (fun edge => edge.1 = node)
  obtain ⟨more, bound, valid, computed⟩ := ordered_build hlen Finset.univ rank
    (fun node => (bucket node).card) (Survives edges allow) gates (by
      intro node _ pre prev
      obtain ⟨extra, be, pe, ve⟩ := accumulate hlen (bucket node).toList
        (fun edge => Survives edges allow edge.2) (allow node) (available_append hlen (hav node) pre) (by
          intro edge he
          have hm := Finset.mem_filter.mp (Finset.mem_toList.mp he)
          apply prev _ (Finset.mem_univ _) (hm.2 ▸ order edge hm.1)) true
      refine ⟨extra, by simpa using be, pe, available_congr ve (fun q => ?_)⟩
      rw [survives_step]
      simp only [if_true, Finset.mem_toList, bucket, Finset.mem_filter, Bool.true_eq]
      constructor
      · rintro ⟨here, all⟩; exact ⟨here, fun other ho => all (node,other) ⟨ho, rfl⟩⟩
      · rintro ⟨here, all⟩; exact ⟨here, fun edge ⟨he, hx⟩ => all _ (hx ▸ he)⟩)
  refine ⟨more, ?_, valid, fun node => computed node (Finset.mem_univ _)⟩
  have count := Finset.sum_fiberwise edges Prod.fst (fun _ => (1 : Nat))
  simpa [bucket] using bound.trans_eq (by simpa using count)

lemma swap_reach {Node : Type} (edges : Finset (Node × Node)) (a b : Node) :
    Requires (edges.map (Equiv.prodComm Node Node).toEmbedding) a b ↔ Requires edges b a := by
  classical
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail prev step ih => exact ih.head (by simpa using step)
  · intro h
    induction h with
    | refl => exact .refl
    | tail prev step ih => exact ih.head (by simpa using step)

def Realizes {Node : Type} (edges : Finset (Node × Node)) (allow : Node → Bool → Prop)
    (choice : Node → Prop) : Prop :=
  (∀ n, (choice n → allow n true) ∧ (¬choice n → allow n false)) ∧
    ∀ e ∈ edges, choice e.1 → choice e.2

lemma propagation {Node : Type} (edges : Finset (Node × Node)) (allow : Node → Bool → Prop) :
    let one := fun n => ∀ t, Requires edges n t → allow t true
    let zero := fun n => ∀ s, Requires edges s n → allow s false
    let ok := ∀ n, one n ∨ zero n
    (ok ↔ ∃ choice, Realizes edges allow choice) ∧
      ∀ n b, (ok ∧ (if b then one n else zero n) ↔
        ∃ choice, Realizes edges allow choice ∧ (choice n ↔ b = true)) := by
  classical
  intro one zero ok
  have mono {choice} (hc : Realizes edges allow choice) {a b} (h : Requires edges a b) : choice a → choice b := by
    induction h with
    | refl => exact id
    | tail prev step ih => exact fun x => hc.2 _ step (ih x)
  have necessary {choice} (hc : Realizes edges allow choice) (n : Node) :
      (choice n → one n) ∧ (¬choice n → zero n) :=
    ⟨fun hx t ht => (hc.1 t).1 (mono hc ht hx), fun hn s hs => (hc.1 s).2 (fun hx => hn (mono hc hs hx))⟩
  have valid {choice} (hc : Realizes edges allow choice) : ok := fun n => by
    by_cases h : choice n
    · exact .inl ((necessary hc n).1 h)
    · exact .inr ((necessary hc n).2 h)
  have largest (h : ok) : Realizes edges allow one := by
    refine ⟨fun n => ⟨fun hn => hn n .refl, fun hn => (h n).resolve_left hn n .refl⟩, ?_⟩
    exact fun e he hn t ht => hn t (.head he ht)
  have smallest (h : ok) : Realizes edges allow (fun n => ¬zero n) := by
    refine ⟨fun n => ⟨fun hn => (h n).resolve_right hn n .refl, fun hn => (not_not.mp hn) n .refl⟩, ?_⟩
    exact fun e he hn hz => hn (fun s hs => hz s (.tail hs he))
  refine ⟨⟨fun h => ⟨_, largest h⟩, fun ⟨_, hc⟩ => valid hc⟩, fun n b => ?_⟩
  cases b
  · simp only [Bool.false_eq_true, ite_false, iff_false]
    exact ⟨fun ⟨h, hz⟩ => ⟨_, smallest h, fun hn => hn hz⟩, fun ⟨_, hc, hn⟩ => ⟨valid hc, (necessary hc n).2 hn⟩⟩
  · simp only [ite_true, iff_true]
    exact ⟨fun ⟨h, ho⟩ => ⟨_, largest h, ho⟩, fun ⟨_, hc, hn⟩ => ⟨valid hc, (necessary hc n).1 hn⟩⟩

noncomputable def slots (size : Nat) (chosen : Prop) : Finset Nat := by
  classical
  exact if chosen then Finset.range size else (Finset.range size).image Nat.succ

lemma slots_card (size : Nat) (chosen : Prop) : (slots size chosen).card = size := by
  classical
  by_cases h : chosen <;> simp [slots, h, Finset.card_image_of_injective _ Nat.succ_injective]

lemma slots_mem (size row : Nat) (chosen : Prop) : row ∈ slots size chosen ↔
    (if row = 0 then chosen ∧ 0 < size else row < size ∨ (row = size ∧ ¬chosen)) := by
  classical
  cases row with
  | zero => by_cases h : chosen <;> simp [slots, h]
  | succ row =>
    by_cases h : chosen <;> simp [slots, h] <;> omega

lemma slots_bound (size total : Nat) (chosen : Prop) (bound : size ≤ total) (full : size = total → chosen) :
    slots size chosen ⊆ Finset.range total := by
  intro row hrow
  rw [slots_mem] at hrow
  simp only [Finset.mem_range]; split at hrow <;> grind

lemma slots_mono {a b : Nat} {left right : Prop} (order : a ≤ b) (imp : left → right)
    (ties : a = b → (left ↔ right)) : slots a left ⊆ slots b right := by
  intro row hrow; rw [slots_mem] at hrow ⊢
  split at hrow <;> split <;> grind

def Signed {Node : Type} [DecidableEq Node] (side cover : Finset Node) (v : Node) : Prop :=
  (v ∈ side ↔ v ∉ cover)

noncomputable def signature {Node : Type} [DecidableEq Node] (side : Finset Node)
    (family : Finset (Finset Node)) (v : Node) : Finset (Finset Node) := by
  classical
  exact family.filter (fun cover => Signed side cover v)

lemma signature_mem {Node : Type} [DecidableEq Node] {side : Finset Node}
    {family : Finset (Finset Node)} {cover : Finset Node} {v : Node} :
    cover ∈ signature side family v ↔ cover ∈ family ∧ Signed side cover v := by
  classical
  simp [signature]

def IsCover {N : Nat} (graph : Finset (Fin N × Fin N)) (cover : Finset (Fin N)) : Prop :=
  ∀ edge ∈ graph, edge.1 ∈ cover ∨ edge.2 ∈ cover

lemma transfer_weight {N : Nat} (family : Finset (Finset (Fin N))) (w : Fin N → Nat)
    (row : Nat → Finset (Fin N)) (cost : Nat)
    (homog : ∀ c ∈ family, c.sum w = cost) (hpos : family.Nonempty)
    (lower : ∀ j < family.card, cost ≤ (row j).sum w)
    (cols : ∀ v, ((Finset.range family.card).filter (fun j => v ∈ row j)).card =
      (family.filter (fun c => v ∈ c)).card) : (row 0).sum w = cost := by
  classical
  let rows := Finset.range family.card
  have dbl {Index : Type} (s : Finset Index) (f : Index → Finset (Fin N)) :
      s.sum (fun j => (f j).sum w) = ∑ v : Fin N, (s.filter (fun j => v ∈ f j)).card * w v := by
    calc
      _ = s.sum (fun j => ∑ v : Fin N, if v ∈ f j then w v else 0) := by
        apply Finset.sum_congr rfl; intro j _; simp [← Finset.sum_filter]
      _ = _ := by rw [Finset.sum_comm]; simp [← Finset.sum_filter]
  have total : rows.sum (fun j => (row j).sum w) = rows.sum (fun _ => cost) := by
    rw [dbl]; simp only [rows, cols]
    rw [← (show family.sum (fun c => c.sum w) = _ from dbl family (fun c => c))]
    rw [Finset.sum_congr rfl homog]; simp
  have hz : 0 ∈ rows := Finset.mem_range.mpr (Finset.card_pos.mpr hpos)
  exact le_antisymm (by
    by_contra! lt
    have strict : rows.sum (fun _ => cost) < rows.sum (fun j => (row j).sum w) :=
      Finset.sum_lt_sum (fun j hj => lower j (Finset.mem_range.mp hj)) ⟨0,hz,lt⟩
    omega) (lower 0 (Finset.mem_range.mp hz))

def orient {N : Nat} (side : Finset (Fin N)) (e : Fin N × Fin N) : Fin N × Fin N :=
  if e.1 ∈ side then e else e.swap

def Crosses {N : Nat} (side : Finset (Fin N)) (e : Fin N × Fin N) : Prop :=
  (e.1 ∈ side ↔ e.2 ∉ side)

lemma cross_cover {N : Nat} {side c : Finset (Fin N)} {e : Fin N × Fin N} (hc : Crosses side e) :
    (e.1 ∈ c ∨ e.2 ∈ c) ↔ (Signed side c (orient side e).1 → Signed side c (orient side e).2) := by
  unfold Crosses at hc; unfold Signed orient; split <;> simp_all <;> tauto

lemma cover_mix {N : Nat} (graph : Finset (Fin N × Fin N)) (side : Finset (Fin N))
    (fam : Finset (Finset (Fin N))) (w : Fin N → Nat) (cost : Nat) (hne : fam.Nonempty)
    (hopt : ∀ c ∈ fam, IsCover graph c ∧ c.sum w = cost)
    (lower : ∀ c, IsCover graph c → cost ≤ c.sum w)
    (hflat : ∀ e ∈ graph, ¬Crosses side e → ∃ v, (v = e.1 ∨ v = e.2) ∧ ∀ c ∈ fam, v ∈ c)
    (choice : Finset (Finset (Fin N)) → Prop)
    (lo : ∀ v, choice (signature side fam v) → (signature side fam v).Nonempty)
    (hi : ∀ v, signature side fam v = fam → choice (signature side fam v))
    (imp : ∀ e ∈ graph, Crosses side e → choice (signature side fam (orient side e).1) →
      choice (signature side fam (orient side e).2)) :
    ∃ c, IsCover graph c ∧ c.sum w = cost ∧ ∀ v, Signed side c v ↔ choice (signature side fam v) := by
  classical
  let sig := signature side fam
  let col := fun v => slots (sig v).card (choice (sig v))
  let rows := Finset.range fam.card
  let row := fun j : Nat => Finset.univ.filter fun v => (v ∈ side ↔ j ∉ col v)
  have hmem (v) (j) : v ∈ row j ↔ (v ∈ side ↔ j ∉ col v) := by simp [row]
  have hsg (v) (j) : Signed side (row j) v ↔ j ∈ col v := by rw [Signed, hmem]; tauto
  have sub (v) : sig v ⊆ fam := Finset.filter_subset _ _
  have bound (v) : col v ⊆ rows := slots_bound _ _ _ (Finset.card_le_card (sub v))
    (fun h => hi v (Finset.eq_of_subset_of_card_le (sub v) h.ge))
  have preserves (v) {a : Prop} (ha : ∀ c ∈ fam, (v ∈ c ↔ a)) (j) (hj : j ∈ rows) : v ∈ row j ↔ a := by
    have ha' : ∀ c ∈ fam, Signed side c v ↔ (v ∈ side ↔ ¬a) := fun c hc => by rw [Signed, ha c hc]
    rw [hmem]
    by_cases hs : (v ∈ side ↔ ¬a)
    · have eqf : sig v = fam := Finset.Subset.antisymm (sub v) (fun c hc => signature_mem.mpr ⟨hc,(ha' c hc).mpr hs⟩)
      have hchosen := hi v eqf
      have yes : j ∈ col v := by
        change j ∈ slots (sig v).card (choice (sig v))
        rw [slots, if_pos hchosen, eqf]; exact hj
      tauto
    · have empty : sig v = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc =>
        hs ((ha' c (signature_mem.mp hc).1).mp (signature_mem.mp hc).2)
      have no : j ∉ col v := by
        have z : (col v).card = 0 := by simp [col, slots_card, empty]
        simp [Finset.card_eq_zero.mp z]
      tauto
  have covers (j) (hj : j ∈ rows) : IsCover graph (row j) := by
    intro e he
    by_cases cross : Crosses side e
    · apply (cross_cover cross).mpr
      rw [hsg, hsg]
      let a := (orient side e).1
      let b := (orient side e).2
      have hs : sig a ⊆ sig b := by
        intro c hc
        obtain ⟨hm, hval⟩ := signature_mem.mp hc
        exact signature_mem.mpr ⟨hm, (cross_cover cross).mp ((hopt c hm).1 e he) hval⟩
      intro hjcol
      exact slots_mono (Finset.card_le_card hs) (imp e he cross) (fun eqn => by
        have := Finset.eq_of_subset_of_card_le hs eqn.ge
        exact iff_of_eq (congrArg choice this)) hjcol
    · obtain ⟨v, hv, all⟩ := hflat e he cross
      have h := (preserves v (a := True) (fun c hc => iff_true_intro (all c hc)) j hj).mpr trivial
      rcases hv with rfl | rfl <;> tauto
  have cols (v) : (rows.filter (fun j => v ∈ row j)).card = (fam.filter (fun c => v ∈ c)).card := by
    by_cases hs : v ∈ side
    · have lhs : rows.filter (fun j => v ∈ row j) = rows \ col v := by ext; simp [hmem, hs]
      have rhs : fam.filter (fun c => v ∈ c) = fam \ sig v := by ext; simp [sig, signature_mem, Signed, hs]; tauto
      rw [lhs, rhs, Finset.card_sdiff_of_subset (bound v), Finset.card_sdiff_of_subset (sub v)]
      simp [rows, col, slots_card]
    · have lhs : rows.filter (fun j => v ∈ row j) = col v := by
        ext j; simp [hmem, hs]; exact fun h => bound v h
      have rhs : fam.filter (fun c => v ∈ c) = sig v := by ext; simp [sig, signature_mem, Signed, hs]
      rw [lhs, rhs]; apply slots_card
  refine ⟨row 0, covers 0 (Finset.mem_range.mpr (Finset.card_pos.mpr hne)),
    transfer_weight fam w row cost (fun c hc => (hopt c hc).2) hne
      (fun j hj => lower _ (covers j (Finset.mem_range.mpr hj))) cols, fun v => ?_⟩
  rw [hsg, show 0 ∈ col v ↔ _ from slots_mem _ _ _]; simp; exact ⟨And.left, fun h => ⟨h, lo v h⟩⟩

def Extend (base : Nat) (old : List Gate) (budget : Nat) (goal : List Gate → Prop) : Prop :=
  ∃ extra : List Gate, extra.length ≤ budget ∧ Positive (base + old.length) extra ∧ goal (old ++ extra)

lemma then_build {Query : Type} {word : Query → List Bool} {base : Nat} (hlen : ∀ q, (word q).length = base)
    {old : List Gate} {a b : Nat} {first final : List Gate → Prop} (built : Extend base old a first)
    (next : ∀ cur, first cur → (∀ f, Available word base old f → Available word base cur f) → Extend base cur b final) :
    Extend base old (a+b) final := by
  obtain ⟨g, bg, pg, hg⟩ := built
  obtain ⟨h, bh, ph, hh⟩ := next _ hg (fun _ hv => available_append hlen hv g)
  exact ⟨g ++ h, by simpa using Nat.add_le_add bg bh,
    positive_append pg (by simpa [Nat.add_assoc] using ph), by simpa [List.append_assoc] using hh⟩

lemma extend_map {base a b : Nat} {old : List Gate} {first final : List Gate → Prop}
    (h : Extend base old a first) (le : a ≤ b) (imp : ∀ cur, first cur → final cur) : Extend base old b final := by
  obtain ⟨g, bg, pg, hg⟩ := h; exact ⟨g, bg.trans le, pg, imp _ hg⟩

lemma batch {Query Key : Type} [Fintype Key] {word : Query → List Bool} {base : Nat}
    (hlen : ∀ q, (word q).length = base) (old : List Gate) (cost : Key → Nat) (vals : Key → Query → Prop)
    (one : ∀ key cur, (∀ f, Available word base old f → Available word base cur f) →
      Extend base cur (cost key) (fun next => Available word base next (vals key))) :
    Extend base old (∑ key, cost key) (fun next => ∀ key, Available word base next (vals key)) := by
  classical
  obtain ⟨g,bg,pg,hg⟩ := ordered_build hlen Finset.univ (fun _ => 0) cost vals old (by
    intro key _ pre _; exact one key _ (fun _ hv => available_append hlen hv pre))
  exact ⟨g,bg,pg,fun key => hg key (Finset.mem_univ _)⟩

lemma compile_inputs {Query Key Lit : Type} [Fintype Key] [Fintype Lit] [DecidableEq Key]
    {word : Query → List Bool} {base : Nat} (hlen : ∀ q, (word q).length = base) (old : List Gate)
    (key : Lit → Key) (seed : Key → Query → Prop) (literal : Lit → Query → Prop)
    (hseed : ∀ n, Available word base old (seed n)) (hlit : ∀ i, Available word base old (literal i)) :
    Extend base old (Fintype.card Lit) (fun next => ∀ n, Available word base next
      (fun q => seed n q ∧ ∀ i, key i = n → literal i q)) := by
  classical
  let fiber := fun n => Finset.univ.filter (fun i => key i = n)
  apply extend_map (a := ∑ n, (fiber n).card) (first := fun next => ∀ n, Available word base next
    (fun q => seed n q ∧ ∀ i, key i = n → literal i q)) _ _ (fun _ => id)
  · apply batch hlen old (fun n => (fiber n).card)
    intro n cur lift
    obtain ⟨g,bg,pg,hg⟩ := accumulate hlen (fiber n).toList literal (seed n) (lift _ (hseed n))
      (fun i _ => lift _ (hlit i)) true
    exact ⟨g, by simpa using bg, pg, available_congr hg (fun q => by simp [fiber])⟩
  · have count := Finset.sum_fiberwise (Finset.univ : Finset Lit) key (fun _ => (1 : Nat))
    simpa [fiber] using count.le

abbrev Query (k : Nat) := Finset (Fin k) × Finset (Fin k)

def inputWord {k : Nat} (q : Query k) :=
  List.ofFn (fun i : Fin k => decide (i ∈ q.1)) ++ List.ofFn (fun i : Fin k => decide (i ∈ q.2)) ++ [false,true]

def port {k : Nat} (i : Fin k) (b : Bool) (q : Query k) : Prop := if b then i ∈ q.1 else i ∈ q.2

lemma word_length {k : Nat} (q : Query k) : (inputWord q).length = 2*k+2 := by simp [inputWord]; omega

lemma constant_available {k : Nat} (old : List Gate) (s : Prop) :
    Available (@inputWord k) (2*k+2) old (fun _ => s) := by
  apply (by simpa using (fun hv => available_append (@word_length k) (first := []) hv old) :
    Available (@inputWord k) (2*k+2) [] (fun _ => s) → Available _ _ old _)
  by_cases h : s
  · refine ⟨2*k+1, by simp, fun q => ?_⟩
    simp [inputWord, h, List.getD_eq_getElem?_getD, List.getElem?_append, two_mul,
      show ¬k+k+1<k by omega, show k+k+1-k=k+1 by omega, show ¬k+1<k by omega]
  · refine ⟨2*k, by simp, fun q => ?_⟩
    simp [inputWord, h, List.getD_eq_getElem?_getD, List.getElem?_append, two_mul]

lemma port_available {k : Nat} (old : List Gate) (i : Fin k) (b : Bool) :
    Available (@inputWord k) (2*k+2) old (port i b) := by
  suffices hv : Available (@inputWord k) (2*k+2) [] (port i b) by simpa using available_append word_length hv old
  cases b
  · refine ⟨k+i.val, by have := i.isLt; simp; omega, fun q => ?_⟩
    simp [inputWord, port, List.getD_eq_getElem?_getD, List.getElem?_append, i.isLt, show k+i.val < k+k by omega]
  · refine ⟨i.val, by have := i.isLt; simp; omega, fun q => ?_⟩
    simp [inputWord, port, List.getD_eq_getElem?_getD, List.getElem?_append, i.isLt, show i.val < k+k by omega]

abbrev Output (k : Nat) := Option (Fin k × Bool)

def support {k : Nat} (feas : Query k → Prop) (active : Fin k → Bool → Query k → Prop) : Output k → Query k → Prop
  | none, q => feas q
  | some (i,b), q => feas q ∧ active i b q

def Live {Node Query : Type} (edges : Finset (Node × Node)) (allow : Node → Bool → Query → Prop)
    (n : Node) (b : Bool) (q : Query) : Prop :=
  if b then ∀ t, Requires edges n t → allow t true q else ∀ t, Requires edges t n → allow t false q

lemma sweeps {Node Query : Type} [Fintype Node] [DecidableEq Node] (edges : Finset (Node × Node))
    (rank : Node → Nat) (hord : ∀ e ∈ edges, rank e.1 < rank e.2)
    {word : Query → List Bool} {base : Nat} (hlen : ∀ q, (word q).length = base) (old : List Gate)
    (allow : Node → Bool → Query → Prop) (avail : ∀ n b, Available word base old (allow n b)) :
    Extend base old (edges.card + edges.card) (fun cur => ∀ n b, Available word base cur (Live edges allow n b)) := by
  classical
  let top := Finset.univ.sup rank
  have hinv : ∀ e ∈ edges, top - rank e.2 < top - rank e.1 := by
    intro e he
    have hb : rank e.2 ≤ top := Finset.le_sup (f := rank) (Finset.mem_univ e.2)
    have := hord e he; omega
  apply then_build hlen (first := fun cur => ∀ n, Available word base cur (Survives edges (fun t => allow t true) n))
    (compile_sweep edges (fun v => top - rank v) hinv hlen _ old (fun n => avail n true))
  intro cur forward lift
  let rev := edges.map (Equiv.prodComm Node Node).toEmbedding
  have hrev : ∀ e ∈ rev, rank e.2 < rank e.1 := by
    intro e he; obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp he; exact hord _ hp
  obtain ⟨g,bg,pg,vg⟩ := compile_sweep rev rank hrev hlen (fun t => allow t false) cur (fun n => lift _ (avail n false))
  refine ⟨g, by simpa [rev] using bg, pg, fun n b => ?_⟩
  cases b
  · apply available_congr (vg n); intro q; simp [Survives, Live, rev, swap_reach]
  · exact available_append hlen (forward n) g

lemma finish_ports {Node : Type} [Fintype Node] {k : Nat} (old : List Gate)
    (lives : Node → Bool → Query k → Prop) (avail : ∀ n b, Available inputWord (2*k+2) old (lives n b))
    (node : Fin k → Node) (orientBit : Fin k → Bool → Bool) :
    let ok := fun q => ∀ n, lives n true q ∨ lives n false q
    Extend (2*k+2) old (2*Fintype.card Node+2*k) (fun cur => ∀ o, Available inputWord (2*k+2) cur
      (support ok (fun i b => lives (node i) (orientBit i b)) o)) := by
  classical
  intro ok
  let either := fun n q => lives n true q ∨ lives n false q
  obtain ⟨a,ba,pa,va⟩ := batch word_length old (fun _ : Node => 1) either (by
    intro n cur lift
    obtain ⟨g,pg,vg⟩ := single_gate word_length (lift _ (avail n true)) (lift _ (avail n false)) false
    exact ⟨[g],by simp,pg,vg⟩)
  obtain ⟨b,bb,pb,vb⟩ := accumulate (@word_length k) (Finset.univ : Finset Node).toList either (fun _ => True)
    (constant_available (old ++ a) _) (fun n _ => va n) true
  have h_ok : Available inputWord (2*k+2) ((old ++ a) ++ b) ok := available_congr vb (fun _ => by simp [ok,either])
  obtain ⟨c,bc,pc,vc⟩ := batch word_length ((old ++ a) ++ b) (fun _ : Fin k × Bool => 1)
    (fun x => support ok (fun i bit => lives (node i) (orientBit i bit)) (some x)) (by
      intro x cur lift
      obtain ⟨g,pg,vg⟩ := single_gate word_length (lift _ h_ok)
        (lift _ (available_append word_length (available_append word_length (avail (node x.1) (orientBit x.1 x.2)) a) b)) true
      exact ⟨[g],by simp,pg,vg⟩)
  refine ⟨(a ++ b) ++ c, ?_, positive_append (positive_append pa ?_) ?_, fun o => ?_⟩
  · simp at ba bb bc ⊢; omega
  · simpa [Nat.add_assoc] using pb
  · simpa [Nat.add_assoc] using pc
  · cases o with
    | none => apply available_congr (by simpa only [List.append_assoc] using available_append word_length h_ok c); exact fun q => Iff.rfl
    | some x => simpa [List.append_assoc] using vc x

def GraphQuery {Node : Type} {k : Nat} (edges : Finset (Node × Node)) (allow : Node → Bool → Query k → Prop)
    (node : Fin k → Node) (orientBit : Fin k → Bool → Bool) (o : Output k) (q : Query k) : Prop :=
  ∃ choice, Realizes edges (fun n b => allow n b q) choice ∧
    ∀ x, o = some x → (choice (node x.1) ↔ orientBit x.1 x.2 = true)

lemma compile_graph {Node : Type} [Fintype Node] [DecidableEq Node] {k : Nat}
    (edges : Finset (Node × Node)) (rank : Node → Nat) (hord : ∀ e ∈ edges, rank e.1 < rank e.2)
    (node : Fin k → Node) (orientBit : Fin k → Bool → Bool) (seed : Node → Bool → Prop) (old : List Gate) :
    let allow := fun n b q => seed n b ∧ ∀ x : Fin k × Bool, (node x.1,orientBit x.1 x.2) = (n,b) → port x.1 x.2 q
    Extend (2*k+2) old (2*edges.card+2*Fintype.card Node+4*k) (fun cur => ∀ o,
      Available inputWord (2*k+2) cur (GraphQuery edges allow node orientBit o)) := by
  classical
  intro allow
  let ok := fun q => ∀ n, Live edges allow n true q ∨ Live edges allow n false q
  have eqv (o : Output k) (q : Query k) : support ok (fun i b => Live edges allow (node i) (orientBit i b)) o q ↔
      GraphQuery edges allow node orientBit o q := by
    have h := propagation edges (fun n b => allow n b q)
    cases o with
    | none => simpa [support,GraphQuery,ok,Live] using h.1
    | some x =>
      simpa [support,GraphQuery,ok,Live] using h.2 (node x.1) (orientBit x.1 x.2)
  have stage := compile_inputs word_length old (fun x : Fin k × Bool => (node x.1,orientBit x.1 x.2))
    (fun x _ => seed x.1 x.2) (fun x => port x.1 x.2) (fun x => constant_available old _) (fun x => port_available old _ _)
  apply extend_map (a := Fintype.card (Fin k × Bool) + ((edges.card + edges.card) + (2*Fintype.card Node+2*k)))
    (first := fun cur => ∀ o, Available inputWord (2*k+2) cur (support ok (fun i b => Live edges allow (node i) (orientBit i b)) o))
    _ (by simp; omega) (fun cur hg o => available_congr (hg o) (eqv o))
  apply then_build word_length stage; intro cur usable _
  apply then_build word_length (sweeps edges rank hord word_length cur allow (fun n b => usable (n,b)))
  exact fun next live _ => finish_ports next _ live node orientBit

def Selected {N : Nat} (G : Finset (Fin N × Fin N)) (w : Fin N → Nat) (I O c : Finset (Fin N)) : Prop :=
  IsCover G c ∧ (∀ t, IsCover G t → c.sum w ≤ t.sum w) ∧ I ⊆ c ∧ Disjoint O c

def Answer {N k : Nat} (fam : Finset (Finset (Fin N))) (p : Fin k → Fin N) (o : Output k) (q : Query k) : Prop :=
  ∃ c ∈ fam, (∀ i, port i (decide (p i ∈ c)) q) ∧ ∀ x, o = some x → decide (p x.1 ∈ c) = x.2

def flip {N : Nat} (side : Finset (Fin N)) (v : Fin N) (b : Bool) := if v ∈ side then !b else b

lemma flip_eq {N : Nat} (side c : Finset (Fin N)) (v : Fin N) (b : Bool) :
    (Signed side c v ↔ flip side v b = true) ↔ decide (v ∈ c) = b := by
  by_cases hv : v ∈ side <;> by_cases hc : v ∈ c <;> cases b <;> simp [Signed,flip,hv,hc]

noncomputable def branchFamily {N : Nat} (G : Finset (Fin N × Fin N)) (w : Fin N → Nat) (D I O Z : Finset (Fin N)) :=
  Finset.univ.filter (fun c => @decide (Selected G w I O c ∧ c ∩ D = Z) (Classical.propDecidable _))

lemma mem_branch {N : Nat} {G : Finset (Fin N × Fin N)} {w : Fin N → Nat} {D I O Z c : Finset (Fin N)} :
    c ∈ branchFamily G w D I O Z ↔ Selected G w I O c ∧ c ∩ D = Z := by simp [branchFamily]

lemma fixed_mem {N : Nat} {fam : Finset (Finset (Fin N))} {side c : Finset (Fin N)}
    {choice : Finset (Finset (Fin N)) → Prop} (lo : ∀ v, choice (signature side fam v) → (signature side fam v).Nonempty)
    (hi : ∀ v, signature side fam v = fam → choice (signature side fam v))
    (repr : ∀ v, Signed side c v ↔ choice (signature side fam v))
    {v : Fin N} {bit : Prop} (frozen : ∀ t ∈ fam, v ∈ t ↔ bit) : v ∈ c ↔ bit := by
  classical
  have fr (t) (ht : t ∈ fam) : Signed side t v ↔ (v ∈ side ↔ ¬bit) := by rw [Signed, frozen t ht]
  have h : Signed side c v ↔ (v ∈ side ↔ ¬bit) := by
    rw [repr]
    constructor
    · intro hc; obtain ⟨t,ht⟩ := lo v hc; obtain ⟨hm,hs⟩ := signature_mem.mp ht; exact (fr t hm).mp hs
    · intro hc; apply hi; ext t; rw [signature_mem]; exact ⟨And.left, fun hm => ⟨hm,(fr t hm).mpr hc⟩⟩
  unfold Signed at h; tauto

lemma compile_branch {N k : Nat} (G : Finset (Fin N × Fin N)) (w : Fin N → Nat) (p : Fin k → Fin N)
    (D S I O Z : Finset (Fin N)) (bip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → Crosses S e) (old : List Gate) :
    Extend (2*k+2) old (2*G.card+2*N+4*k) (fun cur => ∀ o, Available inputWord (2*k+2) cur
      (Answer (branchFamily G w D I O Z) p o)) := by
  classical
  let fam := branchFamily G w D I O Z
  by_cases hne : fam.Nonempty
  case neg =>
    refine ⟨[],by simp,fun pos => Fin.elim0 pos,fun o => ?_⟩
    exact available_congr (constant_available _ False) (fun q => by change False ↔ Answer fam p o q; simp [Answer,Finset.not_nonempty_iff_eq_empty.mp hne])
  let sample := hne.choose
  have hm : sample ∈ fam := hne.choose_spec
  have hopt (c) (hc : c ∈ fam) := (mem_branch.mp hc).1
  have lower := (hopt sample hm).2.1
  let sig := signature S fam
  let nodes := Finset.univ.image sig
  let node := fun v => (⟨sig v, Finset.mem_image_of_mem sig (Finset.mem_univ v)⟩ : nodes)
  let arc := fun e : Fin N × Fin N => (node (orient S e).1, node (orient S e).2)
  let edges := (G.filter (fun e => Crosses S e ∧ (arc e).1 ≠ (arc e).2)).image arc
  let rank := fun n : nodes => n.val.card
  let seed := fun (n : nodes) (b : Bool) => if b then n.val.Nonempty else n.val ≠ fam
  let bit := fun i => flip S (p i)
  let allow := fun (n : nodes) (b : Bool) (q : Query k) => seed n b ∧
    ∀ x : Fin k × Bool, (node (p x.1),bit x.1 x.2) = (n,b) → port x.1 x.2 q
  have alim (e) (he : e ∈ G) (cross : Crosses S e) : (arc e).1.val ⊆ (arc e).2.val := by
    intro c hc; obtain ⟨hc,hv⟩ := signature_mem.mp hc
    exact signature_mem.mpr ⟨hc,(cross_cover cross).mp ((hopt c hc).1 e he) hv⟩
  have hord : ∀ e ∈ edges, rank e.1 < rank e.2 := by
    intro edge he; obtain ⟨e,hein,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hg,hc,hn⟩ := Finset.mem_filter.mp hein
    exact Finset.card_lt_card ((alim e hg hc).ssubset_of_ne (fun eqn => hn (Subtype.ext eqn)))
  have build := compile_graph edges rank hord (fun i => node (p i)) bit seed old
  apply extend_map build (by
    have hcount : Fintype.card nodes ≤ N := by rw [Fintype.card_coe]; exact Finset.card_image_le.trans_eq (Finset.card_fin N)
    have hecount : edges.card ≤ G.card := Finset.card_image_le.trans (Finset.card_filter_le _ _)
    omega)
  intro cur outputs o
  apply available_congr (outputs o); intro q
  change GraphQuery edges allow (fun i => node (p i)) bit o q ↔ Answer fam p o q
  constructor
  · rintro ⟨pick, hp, tap⟩
    let chosen := fun s => ∃ n : nodes, n.val = s ∧ pick n
    have eqpick (v) : chosen (sig v) ↔ pick (node v) := by
      constructor
      · rintro ⟨n,eqn,h⟩; exact (show n = node v from Subtype.ext eqn) ▸ h
      · exact fun h => ⟨_,rfl,h⟩
    have lo (v) (hc : chosen (sig v)) : (sig v).Nonempty := ((hp.1 (node v)).1 ((eqpick v).mp hc)).1
    have hi (v) (hv : sig v = fam) : chosen (sig v) := by
      apply (eqpick v).mpr; by_contra h; exact ((hp.1 (node v)).2 h).1 hv
    have flat (e) (he : e ∈ G) (nc : ¬Crosses S e) : ∃ v, (v = e.1 ∨ v = e.2) ∧ ∀ c ∈ fam, v ∈ c := by
      have same (v) (hd : v ∈ D) (c) (hc : c ∈ fam) : v ∈ c ↔ v ∈ sample := by
        have eqn := (mem_branch.mp hc).2.trans (mem_branch.mp hm).2.symm
        simpa [hd] using Finset.ext_iff.mp eqn v
      have touch : e.1 ∈ D ∨ e.2 ∈ D := by by_contra! h; exact nc (bip e he h.1 h.2)
      rcases touch with hd | hd
      · by_cases hs : e.1 ∈ sample
        · exact ⟨_,Or.inl rfl,fun c hc => (same _ hd _ hc).mpr hs⟩
        · exact ⟨_,Or.inr rfl,fun c hc => ((hopt c hc).1 e he).resolve_left (fun h => hs ((same _ hd _ hc).mp h))⟩
      · by_cases hs : e.2 ∈ sample
        · exact ⟨_,Or.inr rfl,fun c hc => (same _ hd _ hc).mpr hs⟩
        · exact ⟨_,Or.inl rfl,fun c hc => ((hopt c hc).1 e he).resolve_right (fun h => hs ((same _ hd _ hc).mp h))⟩
    obtain ⟨c,cov,weight,repr⟩ := cover_mix G S fam w (sample.sum w) hne (fun c hc =>
      ⟨(hopt c hc).1,le_antisymm ((hopt c hc).2.1 _ (hopt sample hm).1) (lower _ (hopt c hc).1)⟩) lower flat chosen lo hi (by
        intro e he hc hsrc; apply (eqpick _).mpr
        have src : pick (arc e).1 := (eqpick _).mp hsrc
        by_cases eqn : (arc e).1 = (arc e).2
        · exact Eq.mp (congrArg pick eqn) src
        · exact hp.2 _ (Finset.mem_image_of_mem arc (Finset.mem_filter.mpr ⟨he,hc,eqn⟩)) src)
    have actual (i b) : (pick (node (p i)) ↔ bit i b = true) ↔ decide (p i ∈ c) = b := by
      rw [← eqpick, ← repr]; exact flip_eq S c (p i) b
    refine ⟨c,mem_branch.mpr ⟨⟨cov,fun t ht => weight ▸ lower t ht,?_,?_⟩,?_⟩,?_,fun x hx => (actual _ _).mp (tap x hx)⟩
    · intro v hv; exact (fixed_mem lo hi repr (bit := True) (fun t ht => iff_true_intro ((hopt t ht).2.2.1 hv))).mpr trivial
    · apply Finset.disjoint_left.mpr; intro v hv
      exact fun h => (fixed_mem lo hi repr (bit := False) (fun t ht => iff_false_intro (Finset.disjoint_left.mp (hopt t ht).2.2.2 hv))).mp h
    · rw [← (mem_branch.mp hm).2]; ext v; simp only [Finset.mem_inter]; by_cases hd : v ∈ D
      · have same (t) (ht : t ∈ fam) : v ∈ t ↔ v ∈ sample := by
          simpa [hd] using Finset.ext_iff.mp ((mem_branch.mp ht).2.trans (mem_branch.mp hm).2.symm) v
        simp [fixed_mem lo hi repr same]
      · simp [hd]
    · intro i; let b := decide (p i ∈ c); have eqn := (actual i b).mpr rfl
      have hal : allow (node (p i)) (bit i b) q := by
        cases h : bit i b
        · exact (hp.1 _).2 (by simp [h] at eqn; exact eqn)
        · exact (hp.1 _).1 (by simp [h] at eqn; exact eqn)
      exact hal.2 (i,b) rfl
  · rintro ⟨c,hc,fits,tap⟩
    let pick := fun n : nodes => c ∈ n.val
    have actual (i b) : (pick (node (p i)) ↔ bit i b = true) ↔ decide (p i ∈ c) = b := by
      change (c ∈ signature S fam (p i) ↔ _ ) ↔ _; rw [signature_mem]; simp only [hc,true_and]; exact flip_eq S c _ _
    refine ⟨pick,⟨?_,?_⟩,fun x hx => (actual _ _).mpr (tap _ hx)⟩
    · intro n
      have valid (b) (hb : pick n ↔ b = true) (hs : seed n b) : allow n b q := by
        refine ⟨hs,?_⟩; rintro ⟨i,bitval⟩ heq
        have hn := congrArg Prod.fst heq; have hbit := congrArg Prod.snd heq
        change node (p i) = n at hn; change bit i bitval = b at hbit
        have raw := (actual i bitval).mp (by rw [hn,hbit]; exact hb)
        rw [← raw]; exact fits i
      exact ⟨fun hn => valid true (by simp [hn]) ⟨c,hn⟩,
        fun hn => valid false (by simp [hn]) (fun heq => hn (show c ∈ n.val from heq.symm ▸ hc))⟩
    · intro edge he; obtain ⟨e,hein,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hg,hx,_⟩ := Finset.mem_filter.mp hein; exact fun h => alim e hg hx h

lemma union_build {Key : Type} [DecidableEq Key] {k : Nat} (keys : Finset Key) (budget : Nat)
    (val : Key → Output k → Query k → Prop) (old : List Gate)
    (make : ∀ key cur, Extend (2*k+2) cur budget (fun next => ∀ o, Available inputWord (2*k+2) next (val key o))) :
    Extend (2*k+2) old (keys.card * (budget+(2*k+1))) (fun cur => ∀ o, Available inputWord (2*k+2) cur
      (fun q => ∃ key ∈ keys, val key o q)) := by
  classical
  induction keys using Finset.induction_on with
  | empty =>
    exact ⟨[], by simp, fun pos => Fin.elim0 pos, fun o => available_congr (constant_available _ False) (fun q => by simp)⟩
  | @insert key keys fresh ih =>
    rw [Finset.card_insert_of_notMem fresh, Nat.add_mul, Nat.one_mul]
    apply then_build word_length ih; intro cur prev _
    apply then_build word_length (make key cur); intro next added lift
    have h := batch word_length next (fun _ : Output k => 1)
      (fun o q => val key o q ∨ ∃ other ∈ keys, val other o q) (by
        intro o cur' lift'
        obtain ⟨g,pg,vg⟩ := single_gate word_length (lift' _ (added o)) (lift' _ (lift _ (prev o))) false
        exact ⟨[g],by simp,pg,vg⟩)
    exact extend_map h (by simp [Output]; omega) (fun cur' bits o => available_congr (bits o) (fun q => by simp))

lemma positive_spec {base : Nat} {gates : List Gate} (hp : Positive base gates) (out : Nat) :
    PEqualNP.MetaComplexity.FanInTwo ⟨gates,out⟩ ∧ PEqualNP.NotBracket.notCount ⟨gates,out⟩ = 0 ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack base ⟨gates,out⟩ := by
  have each (gate) (hm : gate ∈ gates) : (gate.op = GateOp.and ∨ gate.op = GateOp.or) ∧ gate.inputs.length ≤ 2 := by
    obtain ⟨i,hi,eqn⟩ := List.getElem_of_mem hm
    have h := hp ⟨i,hi⟩; exact eqn ▸ And.intro h.1 h.2.1
  refine ⟨fun gate hm => ⟨?_,(each gate hm).2⟩,?_,?_⟩
  · rcases (each gate hm).1 with h|h <;> simp [h]
  · unfold PEqualNP.NotBracket.notCount
    apply List.length_eq_zero_iff.mpr; apply List.filter_eq_nil_iff.mpr
    intro gate hm; rcases (each gate hm).1 with h|h <;> simp [h]
  · intro j hj idx hi
    apply (hp ⟨j,hj⟩).2.2
    simpa [PEqualNP.MetaComplexity.NestedCover.gateAt,List.getD_eq_getElem?_getD,hj] using hi

lemma get_circuit {N k : Nat} (G : Finset (Fin N × Fin N)) (w : Fin N → Nat) (p : Fin k → Fin N)
    (D S I O : Finset (Fin N)) (bip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → Crosses S e) :
    ∃ (E : Circuit) (idx : Output k → Nat), E.output = idx none ∧
    PEqualNP.MetaComplexity.FanInTwo E ∧ PEqualNP.NotBracket.notCount E = 0 ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*k+2) E ∧
    (∀ o, idx o < 2*k+2+E.size) ∧ E.size ≤ 2^D.card * (2*G.card+2*N+6*k+1) ∧
    ∀ o q, (E.wires (inputWord q)).getD (idx o) false = true ↔
      ∃ c, Selected G w I O c ∧ (∀ i, port i (decide (p i ∈ c)) q) ∧ ∀ x, o = some x → decide (p x.1 ∈ c) = x.2 := by
  classical
  obtain ⟨gates,bound,pos,output⟩ := union_build D.powerset (2*G.card+2*N+4*k)
    (fun z => Answer (branchFamily G w D I O z) p) [] (fun z cur => compile_branch G w p D S I O z bip cur)
  choose idx bounded ev using output
  let E : Circuit := ⟨gates,idx none⟩
  obtain ⟨fanin,neg,back⟩ := positive_spec (base := 2*k+2) (by simpa using pos) (idx none)
  refine ⟨E,idx,rfl,fanin,neg,back,fun o => by simpa [E,Circuit.size] using bounded o,?_,?_⟩
  · rw [Finset.card_powerset] at bound
    exact bound.trans_eq (congrArg (fun n => 2^D.card*n) (by omega))
  · intro o q
    change (gates.foldl nextWires (inputWord q)).getD _ _ = true ↔ _
    rw [show (gates.foldl nextWires (inputWord q)).getD (idx o) false = true ↔ _ from ev o q]
    constructor
    · rintro ⟨z,_,c,hc,hf,ht⟩; exact ⟨c,(mem_branch.mp hc).1,hf,ht⟩
    · rintro ⟨c,hc,hf,ht⟩
      exact ⟨c ∩ D,Finset.mem_powerset.mpr Finset.inter_subset_right,c,mem_branch.mpr ⟨hc,rfl⟩,hf,ht⟩

end PEqualNP.Outside.L_lib_1533

theorem PEqualNP.Outside.L_lib_1533 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (N k : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat) (p : Fin k → Fin N)
    (D S I O : Finset (Fin N)),
  (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) →
  let cover := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
  let sel := fun (C : Finset (Fin N)) =>
    cover C ∧ (∀ B, cover B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
  let word := fun (T F : Finset (Fin k)) =>
    List.ofFn (fun i : Fin k => decide (i ∈ T)) ++
    List.ofFn (fun i : Fin k => decide (i ∈ F)) ++ [false,true]
  let fits := fun (C : Finset (Fin N)) (T F : Finset (Fin k)) =>
    ∀ i, (p i ∈ C → i ∈ T) ∧ (p i ∉ C → i ∈ F)
  ∃ (E : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → Bool → Nat),
    PEqualNP.MetaComplexity.FanInTwo E ∧ PEqualNP.NotBracket.notCount E = 0 ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*k+2) E ∧
    E.output < 2*k+2+E.size ∧ (∀ i b, tap i b < 2*k+2+E.size) ∧
    E.size ≤ 2^D.card * (2*G.card+2*N+6*k+1) ∧
    ∀ T F, let ws := E.wires (word T F)
      (ws.getD E.output false = true ↔ ∃ C, sel C ∧ fits C T F) ∧
      ∀ i b, (ws.getD (tap i b) false = true ↔
        ∃ C, sel C ∧ fits C T F ∧ decide (p i ∈ C) = b)) := by
  classical
  intro N k G w p D S I O bip cover sel word fits
  open PEqualNP.Outside.L_lib_1533 in
    obtain ⟨E,idx,hout,hfanin,hneg,hback,hbound,hsize,heval⟩ := get_circuit G w p D S I O bip
    refine ⟨E,fun i b => idx (some (i,b)),hfanin,hneg,hback,hout ▸ hbound none,fun i b => hbound _,hsize,?_⟩
    intro T F
    have hword : word T F = inputWord (T,F) := by
      dsimp only [word,inputWord]; congr 2 <;> (apply List.ofFn_inj.mpr; funext i; exact decide_eq_decide.mpr Iff.rfl)
    have hfit (c) : (∀ i, port i (decide (p i ∈ c)) (T,F)) ↔ fits c T F := by
      dsimp only [fits]; apply forall_congr'; intro i; by_cases h : p i ∈ c <;> simp [port,h]
    have hsel (c) : Selected G w I O c ↔ sel c := Iff.rfl
    rw [hword,hout]
    constructor
    · rw [heval]; simp [hsel,hfit]
    · intro i b
      rw [heval]; simp only [hsel,hfit,Option.some.injEq,forall_eq']
      constructor <;> rintro ⟨c,hc,hf,hb⟩
      · exact ⟨c,hc,hf,by convert hb using 1; exact decide_eq_decide.mpr Iff.rfl⟩
      · exact ⟨c,hc,hf,by convert hb using 1; exact decide_eq_decide.mpr Iff.rfl⟩
