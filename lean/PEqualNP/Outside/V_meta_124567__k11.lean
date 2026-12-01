import PEqualNP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FinCases

namespace PEqualNP.Outside.V_meta_124567__k11_aux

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

private theorem build_more_inputs (ops : α → α → Finset α) (goal : α) (fuel : ℕ)
    {t s : Finset α} (within : t ⊆ s) (h : build ops goal fuel t) :
    build ops goal fuel s := by
  induction fuel generalizing t s with
  | zero => exact within h
  | succ fuel ih =>
    rcases h with fewer | ⟨a, a_mem, b, b_mem, different, z, valid, next⟩
    · exact Or.inl (ih within fewer)
    · refine Or.inr ⟨a, within a_mem, b, within b_mem, different, z, valid, ?_⟩
      exact ih (Finset.insert_subset_insert _ within) next

private theorem build_more_fuel (ops : α → α → Finset α) (goal : α) (available : Finset α)
    {fuel limit : ℕ} (bound : fuel ≤ limit) (h : build ops goal fuel available) :
    build ops goal limit available := by
  induction limit with
  | zero =>
    have eq : fuel = 0 := by omega
    rwa [← eq]
  | succ limit ih =>
    by_cases last : fuel = limit + 1
    · rwa [← last]
    · exact Or.inl (ih (by omega))

private theorem build_mono_ops {ops1 ops2 : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (hsub : ∀ a b, ops1 a b ⊆ ops2 a b) (h : build ops1 goal k s) : build ops2 goal k s := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr ⟨a, ha, b, hb, hab, z, hsub a b hz, ih tail⟩

private def predecessor (after : Finset α) (a b z : α) : Finset α :=
  insert a (insert b (after.erase z))

private def Used (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, before => before = {goal}
  | n + 1, before => ∃ (after : Finset α) (a b z : α),
      a ≠ b ∧ z ≠ a ∧ z ≠ b ∧ z ∈ ops a b ∧ z ∈ after ∧
      Used ops goal n after ∧ before = predecessor after a b z

private theorem Used.to_build {ops : α → α → Finset α} {goal : α} {n : ℕ} {s : Finset α}
    (used : Used ops goal n s) : build ops goal n s := by
  induction n generalizing s with
  | zero => change s = {goal} at used; subst s; exact Finset.mem_singleton_self goal
  | succ n ih =>
    obtain ⟨after, a, b, z, different, newA, newB, valid, consumed, rest, rfl⟩ := used
    refine Or.inr ⟨a, by simp [predecessor], b, by simp [predecessor], different, z, valid, ?_⟩
    apply build_more_inputs ops goal n _ (ih rest)
    intro w hw
    by_cases new : w = z
    · subst w; exact Finset.mem_insert_self _ _
    · simp [predecessor, Finset.mem_insert, Finset.mem_erase, new, hw]

private theorem extract_used (ops : α → α → Finset α) (goal : α) (fuel : ℕ)
    (available : Finset α) (derived : build ops goal fuel available) :
    ∃ n ≤ fuel, ∃ inputs ⊆ available, Used ops goal n inputs := by
  induction fuel generalizing available with
  | zero => exact ⟨0, Nat.le_refl _, {goal}, Finset.singleton_subset_iff.mpr derived, rfl⟩
  | succ fuel ih =>
    rcases derived with fewer | ⟨a, a_mem, b, b_mem, different, z, valid, next⟩
    · obtain ⟨n, hn, inputs, included, used⟩ := ih available fewer
      exact ⟨n, by omega, inputs, included, used⟩
    · obtain ⟨n, hn, inputs, included, used⟩ := ih (insert z available) next
      by_cases needsZ : z ∈ inputs ∧ z ∉ available
      · rcases needsZ with ⟨consumed, fresh⟩
        refine ⟨n + 1, by omega, predecessor inputs a b z, ?_,
          ⟨inputs, a, b, z, different, fun h => fresh (h.symm ▸ a_mem),
            fun h => fresh (h.symm ▸ b_mem), valid, consumed, used, rfl⟩⟩
        intro w hw
        simp only [predecessor, Finset.mem_insert, Finset.mem_erase] at hw
        rcases hw with rfl | rfl | ⟨neq, mem⟩
        · exact a_mem
        · exact b_mem
        · exact (Finset.mem_insert.mp (included mem)).resolve_left neq
      · refine ⟨n, by omega, inputs, ?_, used⟩
        intro w hw
        rcases Finset.mem_insert.mp (included hw) with rfl | old
        · exact Classical.byContradiction fun fresh => needsZ ⟨hw, fresh⟩
        · exact old

private theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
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

section Projection

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

private abbrev Wire36 := BitVec 36
private def goodOps {n : ℕ} (a b : BitVec n) : Finset (BitVec n) :=
  ({a &&& b, a ||| b} : Finset (BitVec n)).filter (fun z => z ≠ 0 ∧ z ≠ BitVec.allOnes n)
private abbrev ops36 (a b : Wire36) : Finset Wire36 := goodOps a b

private def in36 (k : Fin 12) : Wire36 :=
  ([63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] : List Wire36).getD k.val 0
private def initial36 : Finset Wire36 := insert 0 (Finset.univ.image in36)

private def gateValue {ι : Type*} (g : Gate) (wires : ι → List Bool) : ι → Bool := fun i =>
  g.op.eval (g.inputs.map fun j => (wires i).getD j false)
private def advance {ι : Type*} (g : Gate) (wires : ι → List Bool) (i : ι) : List Bool :=
  wires i ++ [gateValue g wires i]
private def Supported (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2
private abbrev full36 : Wire36 := BitVec.allOnes 36
private def Available (wires : Finset Wire36) (word : Wire36) : Prop :=
  word = full36 ∨ word ∈ wires
private def Covers (available : Finset Wire36) (wires : Fin 36 → List Bool) : Prop :=
  ∀ j, ∃ word, Available available word ∧ ∀ r : Fin 36, word.getLsbD r.val = (wires r).getD j false
private def Step (before after : Finset Wire36) : Prop :=
  after = before ∨ ∃ a ∈ before, ∃ b ∈ before, a ≠ b ∧ ∃ z ∈ ops36 a b, after = insert z before

private theorem step_subset {before after : Finset Wire36} (step : Step before after) : before ⊆ after := by
  rcases step with rfl | ⟨_, _, _, _, _, z, _, rfl⟩
  · exact Finset.Subset.rfl
  · exact Finset.subset_insert z before

private theorem step_build {before after : Finset Wire36} (step : Step before after)
    (g : Wire36) (n : ℕ) (w : build ops36 g n after) : build ops36 g (n + 1) before := by
  rcases step with rfl | ⟨a, aMem, b, bMem, distinct, z, hz, rfl⟩
  · exact Or.inl w
  · exact Or.inr ⟨a, aMem, b, bMem, distinct, z, hz, w⟩

private theorem emit_same {available : Finset Wire36} {z : Wire36} (h : Available available z) :
    ∃ after, Step available after ∧ Available after z := ⟨available, Or.inl rfl, h⟩
private theorem emit_zero {available : Finset Wire36} (anchor : 0 ∈ available) :
    ∃ after, Step available after ∧ Available after 0 := emit_same (Or.inr anchor)
private theorem emit_full (available : Finset Wire36) :
    ∃ after, Step available after ∧ Available after full36 := emit_same (Or.inl rfl)

private theorem emit_regular {available : Finset Wire36} (anchor : 0 ∈ available)
    {a b z : Wire36} (ha : a ∈ available) (hb : b ∈ available) (distinct : a ≠ b)
    (generated : z ≠ 0 → z ≠ full36 → z ∈ ops36 a b) :
    ∃ after, Step available after ∧ Available after z := by
  by_cases zero : z = 0
  · subst z; exact emit_zero anchor
  by_cases one : z = full36
  · subst z; exact emit_full available
  by_cases already : z ∈ available
  · exact emit_same (Or.inr already)
  exact ⟨insert z available, Or.inr ⟨a, ha, b, hb, distinct, z, generated zero one, rfl⟩,
    Or.inr (Finset.mem_insert_self _ _)⟩

private theorem emit_and {available : Finset Wire36} (anchor : 0 ∈ available)
    {a b : Wire36} (ha : Available available a) (hb : Available available b) :
    ∃ after, Step available after ∧ Available after (a &&& b) := by
  rcases ha with rfl | ha
  · simpa only [BitVec.allOnes_and] using emit_same hb
  rcases hb with rfl | hb
  · simpa only [BitVec.and_allOnes] using emit_same (Or.inr ha)
  by_cases equal : a = b
  · subst b; simpa only [BitVec.and_self] using emit_same (Or.inr ha)
  by_cases az : a = 0
  · subst a; rw [show (0 : Wire36) &&& b = 0 from BitVec.zero_and]; exact emit_zero anchor
  by_cases bz : b = 0
  · subst b; rw [show a &&& (0 : Wire36) = 0 from BitVec.and_zero]; exact emit_zero anchor
  apply emit_regular anchor ha hb equal
  intro nz nf; unfold ops36 goodOps; exact Finset.mem_filter.mpr ⟨by simp, nz, nf⟩

private theorem emit_or {available : Finset Wire36} (anchor : 0 ∈ available)
    {a b : Wire36} (ha : Available available a) (hb : Available available b) :
    ∃ after, Step available after ∧ Available after (a ||| b) := by
  rcases ha with rfl | ha
  · simpa only [BitVec.allOnes_or] using emit_full available
  rcases hb with rfl | hb
  · simpa only [BitVec.or_allOnes] using emit_full available
  by_cases equal : a = b
  · subst b; simpa only [BitVec.or_self] using emit_same (Or.inr ha)
  by_cases az : a = 0
  · subst a; rw [show (0 : Wire36) ||| b = b from BitVec.zero_or]; exact emit_same (Or.inr hb)
  by_cases bz : b = 0
  · subst b; rw [show a ||| (0 : Wire36) = a from BitVec.or_zero]; exact emit_same (Or.inr ha)
  apply emit_regular anchor ha hb equal
  intro nz nf; unfold ops36 goodOps; exact Finset.mem_filter.mpr ⟨by simp, nz, nf⟩

private theorem emit_gate (g : Gate) (supported : Supported g)
    (available : Finset Wire36) (anchor : 0 ∈ available)
    (wires : Fin 36 → List Bool) (covers : Covers available wires) :
    ∃ after word, Step available after ∧ Available after word ∧
      ∀ r : Fin 36, word.getLsbD r.val = gateValue g wires r := by
  rcases g with ⟨op, inputs⟩
  rcases supported with ⟨ops, arity⟩
  change inputs.length ≤ 2 at arity
  have falseWord : ∀ r : Fin 36, (0 : Wire36).getLsbD r.val = false := by simp
  have trueWord : ∀ r : Fin 36, full36.getLsbD r.val = true := by intro r; simp [r.isLt]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ops
  rcases ops with rfl | rfl
  · rcases inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · exact ⟨available, full36, Or.inl rfl, Or.inl rfl, trueWord⟩
    · obtain ⟨u, hu, val⟩ := covers a
      exact ⟨available, u, Or.inl rfl, hu, by simpa [gateValue, GateOp.eval] using val⟩
    · obtain ⟨u, hu, vu⟩ := covers a
      obtain ⟨v, hv, vv⟩ := covers b
      obtain ⟨after, step, adm⟩ := emit_and anchor hu hv
      exact ⟨after, u &&& v, step, adm, by intro r; rw [BitVec.getLsbD_and, vu r, vv r]; simp [gateValue, GateOp.eval]⟩
    · simp at arity
  · rcases inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · exact ⟨available, 0, Or.inl rfl, Or.inr anchor, falseWord⟩
    · obtain ⟨u, hu, val⟩ := covers a
      exact ⟨available, u, Or.inl rfl, hu, by simpa [gateValue, GateOp.eval] using val⟩
    · obtain ⟨u, hu, vu⟩ := covers a
      obtain ⟨v, hv, vv⟩ := covers b
      obtain ⟨after, step, adm⟩ := emit_or anchor hu hv
      exact ⟨after, u ||| v, step, adm, by intro r; rw [BitVec.getLsbD_or, vu r, vv r]; simp [gateValue, GateOp.eval]⟩
    · simp at arity

private theorem advance_covers (g : Gate) (available after : Finset Wire36)
    (wires : Fin 36 → List Bool) (size : ℕ) (lengths : ∀ i, (wires i).length = size)
    (covers : Covers available wires) (sub : available ⊆ after) (anchor : 0 ∈ after)
    (word : Wire36) (adm : Available after word)
    (value : ∀ r : Fin 36, word.getLsbD r.val = gateValue g wires r) :
    Covers after (advance g wires) := by
  intro j
  by_cases earlier : j < size
  · obtain ⟨w, hw, vw⟩ := covers j
    refine ⟨w, hw.imp_right (fun member => sub member), ?_⟩
    intro r; rw [vw r]; simp [advance, List.getD_eq_getElem?_getD, List.getElem?_append, lengths, earlier]
  · by_cases current : j = size
    · subst j; refine ⟨word, adm, ?_⟩
      intro r; rw [value r]; simp [advance, List.getD_eq_getElem?_getD, lengths]
    · refine ⟨0, Or.inr anchor, ?_⟩
      intro r
      have out : (advance g wires r).length ≤ j := by simp [advance, lengths]; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none out]

private theorem fold36 (gates : List Gate) (supported : ∀ g ∈ gates, Supported g)
    (available : Finset Wire36) (anchor : 0 ∈ available) (wires : Fin 36 → List Bool)
    (size : ℕ) (lengths : ∀ r, (wires r).length = size) (covers : Covers available wires)
    (output : ℕ) (wanted : Wire36) (nonfull : wanted ≠ full36)
    (matchRows : ∀ r : Fin 36, wanted.getLsbD r.val = (gates.foldl
      (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)])
      (wires r)).getD output false) :
    build ops36 wanted gates.length available := by
  induction gates generalizing available wires size with
  | nil =>
    obtain ⟨word, adm, val⟩ := covers output
    have eq : word = wanted := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; exact (val ⟨i, hi⟩).trans (matchRows ⟨i, hi⟩).symm
    subst word; exact adm.resolve_left nonfull
  | cons g gates ih =>
    obtain ⟨after, word, step, adm, val⟩ := emit_gate g (supported g (by simp)) available anchor wires covers
    have sub := step_subset step
    have nextAnchor := sub anchor
    have next := ih (fun g hg => supported g (by simp [hg])) after nextAnchor (advance g wires)
      (size + 1) (fun r => by simp [advance, lengths])
      (advance_covers g available after wires size lengths covers sub nextAnchor word adm val)
      (by simpa only [List.foldl_cons, advance, gateValue] using matchRows)
    exact step_build step wanted gates.length next

private def row36 (r : Fin 36) : List Bool :=
  oneEach (⟨r.val / 6, by have := r.isLt; omega⟩ : Fin 6) (⟨r.val % 6, by omega⟩ : Fin 6)

private theorem rows_cover36 : Covers initial36 row36 := by
  intro j
  by_cases inside : j < 12
  · let k : Fin 12 := ⟨j, inside⟩
    refine ⟨in36 k, Or.inr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))), ?_⟩
    change ∀ r : Fin 36, (in36 k).getLsbD r.val = (row36 r).getD k.val false
    clear_value k; clear inside j
    fin_cases k <;> decide +kernel
  · refine ⟨0, Or.inr (Finset.mem_insert_self _ _), ?_⟩
    intro r
    have hl : (row36 r).length = 12 := by simp [row36, oneEach]
    have late : (row36 r).length ≤ j := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none late]

private def goal36 : Wire36 := 18689634688

private theorem full_build36 (C : Circuit) (basis : Monotone2 C)
    (fits : Represents (fun (i j : Fin 6) => (18689634688 : ℕ).testBit (6 * i.val + j.val)) C) :
    build ops36 goal36 C.size initial36 := by
  apply fold36 C.gates basis initial36 (Finset.mem_insert_self _ _) row36 12
    (fun r => by simp [row36, oneEach]) rows_cover36 C.output goal36 (by decide)
  intro r
  change goal36.getLsbD r.val = C.eval (row36 r)
  unfold row36
  rw [fits]
  have hb : r.val < 36 := r.isLt
  have hdiv : 6 * (r.val / 6) + r.val % 6 = r.val := by omega
  dsimp only
  rw [hdiv]
  simp only [goal36, show (18689634688 : Wire36) = BitVec.ofNat 36 18689634688 from rfl, BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and]

private abbrev Good {w : ℕ} (x : BitVec w) : Prop := x ≠ 0 ∧ x ≠ BitVec.allOnes w
private def kept {u v : ℕ} (f : BitVec u → BitVec v) (s : Finset (BitVec u)) : Finset (BitVec v) :=
  (s.image f).filter Good
private def lost {u v : ℕ} (f : BitVec u → BitVec v) (s : Finset (BitVec u)) : Finset (BitVec u) :=
  s.filter fun x => f x = 0

private theorem kept_mem {u v : ℕ} {f : BitVec u → BitVec v} {s : Finset (BitVec u)} {x : BitVec u}
    (member : x ∈ s) (good : Good (f x)) : f x ∈ kept f s :=
  Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ member, good⟩

private theorem after_to_before {u v : ℕ} {f : BitVec u → BitVec v}
    (after : Finset (BitVec u)) (a b z : BitVec u)
    (produced : Good (f z) → f z ∈ kept f (predecessor after a b z)) :
    kept f after ⊆ kept f (predecessor after a b z) := by
  intro w hw
  obtain ⟨himage, good⟩ := Finset.mem_filter.mp hw
  obtain ⟨original, present, rfl⟩ := Finset.mem_image.mp himage
  by_cases eq : original = z
  · subst original; exact produced good
  · exact kept_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨eq, present⟩))) good

private theorem after_with_new {u v : ℕ} {f : BitVec u → BitVec v}
    (after : Finset (BitVec u)) (a b z : BitVec u) :
    kept f after ⊆ insert (f z) (kept f (predecessor after a b z)) := by
  intro w hw
  obtain ⟨himage, good⟩ := Finset.mem_filter.mp hw
  obtain ⟨original, present, rfl⟩ := Finset.mem_image.mp himage
  by_cases eq : original = z
  · subst original; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (kept_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨eq, present⟩))) good)

private theorem proj_cases {v : ℕ} {a b z : BitVec v}
    (rel : z = a &&& b ∨ z = a ||| b)
    (skip : ¬ (Good a ∧ Good b ∧ a ≠ b ∧ Good z))
    (nz : Good z) : z = a ∨ z = b := by
  by_cases aa : Good a
  · by_cases bb : Good b
    · have eq : a = b := by by_contra diff; exact skip ⟨aa, bb, diff, nz⟩
      subst b; rcases rel with h | h
      · exact Or.inl (h.trans BitVec.and_self)
      · exact Or.inr (h.trans BitVec.or_self)
    · have bad : b = 0 ∨ b = BitVec.allOnes v := by
        by_contra h; exact h (Or.inl (by by_contra b0; exact bb ⟨b0, fun bf => h (Or.inr bf)⟩))
      rcases bad with rfl | rfl
      · rcases rel with h | h
        · exact False.elim (nz.1 (h.trans BitVec.and_zero))
        · exact Or.inl (h.trans BitVec.or_zero)
      · rcases rel with h | h
        · exact Or.inl (h.trans BitVec.and_allOnes)
        · exact False.elim (nz.2 (h.trans BitVec.or_allOnes))
  · have bad : a = 0 ∨ a = BitVec.allOnes v := by
      by_contra h; exact h (Or.inl (by by_contra a0; exact aa ⟨a0, fun af => h (Or.inr af)⟩))
    rcases bad with rfl | rfl
    · rcases rel with h | h
      · exact False.elim (nz.1 (h.trans BitVec.zero_and))
      · exact Or.inr (h.trans BitVec.zero_or)
    · rcases rel with h | h
      · exact Or.inr (h.trans BitVec.allOnes_and)
      · exact False.elim (nz.2 (h.trans BitVec.allOnes_or))

private theorem lost_allowed {u v : ℕ} {f : BitVec u → BitVec v}
    {after : Finset (BitVec u)} {a b z : BitVec u} (notA : f a ≠ 0) (notB : f b ≠ 0) :
    (lost f (predecessor after a b z)).card ≤ (lost f after).card := by
  apply Finset.card_le_card; intro w hw
  obtain ⟨mem, eq⟩ := Finset.mem_filter.mp hw
  refine Finset.mem_filter.mpr ⟨?_, eq⟩
  rcases Finset.mem_insert.mp mem with rfl | mem
  · exact False.elim (notA eq)
  rcases Finset.mem_insert.mp mem with rfl | mem
  · exact False.elim (notB eq)
  · exact (Finset.mem_erase.mp mem).2

private theorem lost_bound {u v : ℕ} {f : BitVec u → BitVec v}
    {after : Finset (BitVec u)} {a b z : BitVec u}
    (consumed : z ∈ after) (zeroResult : f a = 0 → f b = 0 → f z = 0) :
    (lost f (predecessor after a b z)).card ≤ (lost f after).card + 1 := by
  classical
  by_cases az : f a = 0
  · by_cases bz : f b = 0
    · have zz := zeroResult az bz
      have contain : lost f (predecessor after a b z) ⊆ insert a (insert b ((lost f after).erase z)) := by
        intro w mem; obtain ⟨old, eq⟩ := Finset.mem_filter.mp mem
        rcases Finset.mem_insert.mp old with rfl | old
        · exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp old with rfl | old
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · obtain ⟨ne, prior⟩ := Finset.mem_erase.mp old
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne, Finset.mem_filter.mpr ⟨prior, eq⟩⟩))
      have c₀ := Finset.card_le_card contain
      have c₁ := Finset.card_insert_le (s := insert b ((lost f after).erase z)) (a := a)
      have c₂ := Finset.card_insert_le (s := (lost f after).erase z) (a := b)
      have c₃ : ((lost f after).erase z).card + 1 = (lost f after).card :=
        Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨consumed, zz⟩ : z ∈ lost f after)
      omega
    · have sub : lost f (predecessor after a b z) ⊆ insert a (lost f after) := by
        intro w mem; obtain ⟨old, eq⟩ := Finset.mem_filter.mp mem
        rcases Finset.mem_insert.mp old with rfl | old
        · exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp old with rfl | old
        · exact False.elim (bz eq)
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp old).2, eq⟩)
      exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  · have sub : lost f (predecessor after a b z) ⊆ insert b (lost f after) := by
      intro w mem; obtain ⟨old, eq⟩ := Finset.mem_filter.mp mem
      rcases Finset.mem_insert.mp old with rfl | old
      · exact False.elim (az eq)
      rcases Finset.mem_insert.mp old with rfl | old
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp old).2, eq⟩)
    exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

private theorem project_used {u v : ℕ} (f : BitVec u → BitVec v)
    (fAnd : ∀ a b, f (a &&& b) = f a &&& f b)
    (fOr : ∀ a b, f (a ||| b) = f a ||| f b)
    {g : BitVec u} (good : Good (f g)) {n : ℕ} {s : Finset (BitVec u)}
    (used : Used goodOps g n s) :
    ∃ k, k + (lost f s).card ≤ n ∧ build goodOps (f g) k (kept f s) := by
  induction n generalizing s with
  | zero =>
    change s = {g} at used; subst s
    have empty : lost f ({g} : Finset (BitVec u)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr; intro w hw
      obtain ⟨mem, h0⟩ := Finset.mem_filter.mp hw
      exact good.1 ((Finset.mem_singleton.mp mem) ▸ h0)
    exact ⟨0, by rw [empty]; simp, kept_mem (Finset.mem_singleton_self _) good⟩
  | succ n ih =>
    obtain ⟨after, a, b, z, ab, za, zb, valid, consumed, rest, rfl⟩ := used
    obtain ⟨k, size, derivation⟩ := ih rest
    have rel : f z = f a &&& f b ∨ f z = f a ||| f b := by
      have first := (Finset.mem_filter.mp valid).1
      rcases Finset.mem_insert.mp first with eq | eq
      · exact Or.inl (by rw [eq, fAnd])
      · exact Or.inr (by rw [Finset.mem_singleton.mp eq, fOr])
    by_cases charge : Good (f a) ∧ Good (f b) ∧ f a ≠ f b ∧ Good (f z)
    · obtain ⟨ag, bg, neq, zg⟩ := charge
      have count := lost_allowed (after := after) (z := z) ag.1 bg.1
      refine ⟨k + 1, by omega, Or.inr ⟨f a, ?_, f b, ?_, neq, f z, ?_, ?_⟩⟩
      · exact kept_mem (Finset.mem_insert_self _ _) ag
      · exact kept_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) bg
      · exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (rel.imp_right Finset.mem_singleton.mpr), zg⟩
      · exact build_more_inputs _ _ _ (after_with_new after a b z) derivation
    · have count : (lost f (predecessor after a b z)).card ≤ (lost f after).card + 1 := by
        apply lost_bound consumed; intro az bz
        rcases rel with r | r
        · rw [r, az, bz]; exact BitVec.zero_and
        · rw [r, az, bz]; exact BitVec.zero_or
      refine ⟨k, by omega, build_more_inputs _ _ _ (after_to_before after a b z ?_) derivation⟩
      intro nz
      rcases proj_cases rel charge nz with eq | eq
      · rw [eq] at nz ⊢; exact kept_mem (Finset.mem_insert_self _ _) nz
      · rw [eq] at nz ⊢; exact kept_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) nz

private theorem build_order {w p q : ℕ} {target : BitVec w} {n : ℕ} {s : Finset (BitVec w)}
    (h : build goodOps target n s)
    (ord : ∀ x ∈ s, x.getLsbD p ≤ x.getLsbD q) :
    target.getLsbD p ≤ target.getLsbD q := by
  induction n generalizing s with
  | zero => exact ord target h
  | succ n ih =>
    rcases h with smaller | ⟨a, ma, b, mb, _, z, zop, rest⟩
    · exact ih smaller ord
    · apply ih rest; intro wire member
      rcases Finset.mem_insert.mp member with rfl | old
      · have comp : ∀ a b c d : Bool, a ≤ c → b ≤ d → (a && b) ≤ (c && d) ∧ (a || b) ≤ (c || d) := by decide +kernel
        have both := comp _ _ _ _ (ord a ma) (ord b mb)
        rcases Finset.mem_insert.mp (Finset.mem_filter.mp zop).1 with eq | eq
        · rw [eq]; simpa only [BitVec.getLsbD_and] using both.1
        · rw [Finset.mem_singleton.mp eq]; simpa only [BitVec.getLsbD_or] using both.2
      · exact ord wire old

private theorem input_forced {p q : ℕ} {x : Wire36} {s : Finset Wire36} {n : ℕ}
    (b : build ops36 goal36 n s) (sub : s ⊆ initial36)
    (ptrue : goal36.getLsbD p = true) (qfalse : goal36.getLsbD q = false)
    (only : ∀ w ∈ initial36, w ≠ x → w.getLsbD p ≤ w.getLsbD q) :
    x ∈ s := by
  by_contra absent
  have contra := build_order b (fun w mem => only w (sub mem) (fun eq => absent (eq ▸ mem)))
  rw [ptrue, qfalse] at contra
  exact (by decide : ¬ true ≤ false) contra

private def packBy {width n : ℕ} (pick : Fin n → Fin width) (x : BitVec width) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun j => x.getLsbD (pick j).val))).cast List.length_ofFn

private theorem packBy_get {width n : ℕ} (pick : Fin n → Fin width) (x : BitVec width)
    (j : Fin n) : (packBy pick x).getLsbD j.val = x.getLsbD (pick j).val := by
  have inside : j.val < (List.ofFn (fun i => x.getLsbD (pick i).val)).length := by simp
  simp only [packBy, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, List.getElem_ofFn, Option.getD_some]

end Projection

private abbrev W := BitVec 110

private def ops (x y : W) : List W := [x &&& y, x ||| y]

private abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

private def sep (x : W) : BitVec 55 := ((x >>> 55) &&& ~~~x).setWidth 55

private def cuts (ws : List W) : BitVec 55 := ws.foldr (fun w v => sep w ||| v) 0

private def allP : BitVec 55 := BitVec.allOnes 55

private def goal : W := (BitVec.allOnes 55) ++ (0 : BitVec 55)

private def pos36 : List (Fin 36) := [13, 16, 27, 28, 34]
private def neg36 : List (Fin 36) := [1, 3, 4, 5, 15, 17, 25, 29, 31, 33, 35]

private def sampIdx (i : Fin 110) : Fin 36 :=
  if i.val < 55 then neg36.getD (i.val % 11) 0
  else pos36.getD ((i.val - 55) / 11) 0

private def project (x : Wire36) : W := packBy sampIdx x

private theorem project_and (a b : Wire36) : project (a &&& b) = project a &&& project b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  let j : Fin 110 := ⟨i, hi⟩
  change (project (a &&& b)).getLsbD j.val = (project a &&& project b).getLsbD j.val
  simp only [project, packBy_get, BitVec.getLsbD_and]

private theorem project_or (a b : Wire36) : project (a ||| b) = project a ||| project b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  let j : Fin 110 := ⟨i, hi⟩
  change (project (a ||| b)).getLsbD j.val = (project a ||| project b).getLsbD j.val
  simp only [project, packBy_get, BitVec.getLsbD_or]

private def rawInputs : List W := [0xf01e03c0780f, 0x1fffff8300600c018030, 0x7ffffe000000c0180300600c0, 0x3ff80000000000700e01c0380700, 0x3ff941282504a0941, 0xffe0000021242484909212, 0x3fffff001ffc0000400801002004, 0x4a89512a2544a8]

private theorem goal_proj : project goal36 = goal := by decide +kernel

private theorem initial_proj : kept project initial36 ⊆ rawInputs.toFinset := by
  have listed : ∀ k : Fin 12, project (in36 k) = 0 ∨ project (in36 k) ∈ rawInputs.toFinset := by
    intro k; fin_cases k <;> decide +kernel
  have zeroP : project 0 = 0 := by decide +kernel
  intro w mem
  obtain ⟨him, hw⟩ := Finset.mem_filter.mp mem
  obtain ⟨orig, ori, rfl⟩ := Finset.mem_image.mp him
  rcases Finset.mem_insert.mp ori with rfl | raw
  · exact False.elim (hw.1 zeroP)
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp raw
    exact (listed k).resolve_left hw.1

private def dropped_0 : Wire36 := in36 ⟨1, by decide⟩
private def dropped_1 : Wire36 := in36 ⟨3, by decide⟩
private def dropped_2 : Wire36 := in36 ⟨6, by decide⟩
private def dropped_3 : Wire36 := in36 ⟨8, by decide⟩

private def droppedList : List Wire36 := [dropped_0, dropped_1, dropped_2, dropped_3]

private theorem need_drop_0 {s : Finset Wire36} {n : ℕ}
    (b : build ops36 goal36 n s) (sub : s ⊆ initial36) : dropped_0 ∈ s := by
  apply input_forced (p := 7) (q := 1) b sub (by decide) (by decide)
  have individual : ∀ k : Fin 12, in36 k ≠ dropped_0 → (in36 k).getLsbD 7 ≤ (in36 k).getLsbD 1 := by
    intro k; fin_cases k <;> decide +kernel
  intro w mem diff
  rcases Finset.mem_insert.mp mem with rfl | raw
  · decide
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp raw
    exact individual k diff
private theorem need_drop_1 {s : Finset Wire36} {n : ℕ}
    (b : build ops36 goal36 n s) (sub : s ⊆ initial36) : dropped_1 ∈ s := by
  apply input_forced (p := 18) (q := 0) b sub (by decide) (by decide)
  have individual : ∀ k : Fin 12, in36 k ≠ dropped_1 → (in36 k).getLsbD 18 ≤ (in36 k).getLsbD 0 := by
    intro k; fin_cases k <;> decide +kernel
  intro w mem diff
  rcases Finset.mem_insert.mp mem with rfl | raw
  · decide
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp raw
    exact individual k diff
private theorem need_drop_2 {s : Finset Wire36} {n : ℕ}
    (b : build ops36 goal36 n s) (sub : s ⊆ initial36) : dropped_2 ∈ s := by
  apply input_forced (p := 12) (q := 14) b sub (by decide) (by decide)
  have individual : ∀ k : Fin 12, in36 k ≠ dropped_2 → (in36 k).getLsbD 12 ≤ (in36 k).getLsbD 14 := by
    intro k; fin_cases k <;> decide +kernel
  intro w mem diff
  rcases Finset.mem_insert.mp mem with rfl | raw
  · decide
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp raw
    exact individual k diff
private theorem need_drop_3 {s : Finset Wire36} {n : ℕ}
    (b : build ops36 goal36 n s) (sub : s ⊆ initial36) : dropped_3 ∈ s := by
  apply input_forced (p := 8) (q := 6) b sub (by decide) (by decide)
  have individual : ∀ k : Fin 12, in36 k ≠ dropped_3 → (in36 k).getLsbD 8 ≤ (in36 k).getLsbD 6 := by
    intro k; fin_cases k <;> decide +kernel
  intro w mem diff
  rcases Finset.mem_insert.mp mem with rfl | raw
  · decide
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp raw
    exact individual k diff

private theorem projected_build {n : ℕ} (bound : n ≤ 10)
    (b : build ops36 goal36 n initial36) :
    build basicOps goal 6 rawInputs.toFinset := by
  obtain ⟨m0, hm0, s, sub, use⟩ := extract_used ops36 goal36 n initial36 b
  have hgood : Good (project goal36) := by rw [goal_proj]; decide +kernel
  obtain ⟨m, hm, out⟩ := project_used project project_and project_or hgood use
  have h0 : dropped_0 ∈ lost project s := Finset.mem_filter.mpr ⟨need_drop_0 use.to_build sub, by decide +kernel⟩
  have h1 : dropped_1 ∈ lost project s := Finset.mem_filter.mpr ⟨need_drop_1 use.to_build sub, by decide +kernel⟩
  have h2 : dropped_2 ∈ lost project s := Finset.mem_filter.mpr ⟨need_drop_2 use.to_build sub, by decide +kernel⟩
  have h3 : dropped_3 ∈ lost project s := Finset.mem_filter.mpr ⟨need_drop_3 use.to_build sub, by decide +kernel⟩
  have hsubDrop : droppedList.toFinset ⊆ lost project s := by
    intro w hw
    simp only [droppedList, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hcard : 4 ≤ (lost project s).card := by
    have hc : droppedList.toFinset.card = 4 := by decide +kernel
    rw [← hc]; exact Finset.card_le_card hsubDrop
  have hkept : kept project s ⊆ rawInputs.toFinset :=
    (Finset.filter_subset_filter _ (Finset.image_subset_image sub)).trans initial_proj
  have out2 : build goodOps goal 6 rawInputs.toFinset := by
    rw [goal_proj] at out
    exact build_more_fuel goodOps goal rawInputs.toFinset (by omega)
      (build_more_inputs goodOps goal m hkept out)
  exact build_mono_ops (fun a b z hz => by
    have h1 := (Finset.mem_filter.mp hz).1
    simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    simpa [Finset.mem_insert, Finset.mem_singleton] using h1) out2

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

private def differs (i : Fin 55) (w : W) : Prop :=
  w.getLsbD (55 + i.val) = true ∧ w.getLsbD i.val = false

private theorem ops_differs (i : Fin 55) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (55 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (55 + i.val) <;> cases b.getLsbD i.val <;> simp

private theorem goal_differs : ∀ i : Fin 55, differs i goal := by intro i; unfold differs; revert i; decide +kernel

private theorem cuts_spec (ws : List W) (i : Fin 55) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 110 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

private theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = allP := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 55)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

private theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z; simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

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
    ext v; simp [hpW.mem_iff]
  have henne : ∀ v, v ∈ rIds.map f ↔ v ∈ needed ∧ v ≠ f aId ∧ v ≠ f bId := by
    intro v
    have he : (v ∈ insert (f aId) (insert (f bId) (rIds.map f).toFinset)) ↔
        v ∈ insert (f aId) (insert (f bId) needed) := by rw [← hbase, ← hs]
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
    · have : x = v := beq_iff_eq.mp h1; exact this ▸ ha.1.1
    · exact ihl ha.1.2 hm
    · exact ihr ha.2 hm

private inductive WArr
  | l (w : W)
  | b (lo hi : WArr)

private def wGet : ℕ → ℕ → WArr → W
  | _, _, .l w => w
  | 0, _, .b lo _ => wGet 0 0 lo
  | d + 1, i, .b lo hi => if i % 2 == 0 then wGet d (i / 2) lo else wGet d (i / 2) hi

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
  (.b (.b (.b (.b (.b (.b (.b (.l 0xf01e03c0780f) (.l 0x0)) (.b (.l 0x3fffff001ffc0000f01e03c0780f) (.l 0x0))) (.b (.b (.l 0x7ffffe003ff8c0180300600c0) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))) (.b (.b (.b (.l 0xffe0000000000000000000) (.l 0x0)) (.b (.l 0x3ffffffffffc0021642c8590b216) (.l 0x0))) (.b (.b (.l 0x3ff800001fffff8300600c018030) (.l 0x0)) (.b (.l 0x0) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3ff94f29e53ca794f) (.l 0x0)) (.b (.l 0x3fffffffe000007c0f81f03e07c0) (.l 0x0))) (.b (.b (.l 0x3ff800000000007a8f51ea3d47a8) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))) (.b (.b (.b (.l 0xffffffffa324648c919232) (.l 0x0)) (.b (.l 0x0) (.l 0x0))) (.b (.b (.l 0x3ff800ffe00000712e25c4b89712) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x3ff80000000000000) (.l 0x0)) (.b (.l 0x3fffff001fffff94528a514a2945) (.l 0x0))) (.b (.b (.l 0x3ff8000000000000000000000000) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))) (.b (.b (.b (.l 0xffe0000021f43e87d0fa1f) (.l 0x0)) (.b (.l 0x0) (.l 0x0))) (.b (.b (.l 0x3ff800ffe0000021242484909212) (.l 0x0)) (.b (.l 0x0) (.l 0x0))))) (.b (.b (.b (.b (.l 0x1fffff8300600c018030) (.l 0x0)) (.b (.l 0x3fffffffe003fffc1f83f07e0fc1) (.l 0x0))) (.b (.b (.l 0x3ff800000003fff00e01c0380700) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))) (.b (.b (.b (.l 0x7ffffe000000c0180300600c0) (.l 0x0)) (.b (.l 0x0) (.l 0x0))) (.b (.b (.l 0x3ff800fffffffff32e65ccb99732) (.l 0x0)) (.b (.l 0x0) (.l 0x0))))))) (.b (.b (.b (.b (.b (.b (.l 0x4a89512a2544a8) (.l 0x0)) (.b (.l 0x3fffff001fffff80400801002004) (.l 0x0))) (.b (.b (.l 0x7ffffe003ff9c1382704e09c1) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))) (.b (.b (.b (.l 0xffe0000021242484909212) (.l 0x0)) (.b (.l 0x0) (.l 0x0))) (.b (.b (.l 0x3ff800001ffffff30e61cc398730) (.l 0x0)) (.b (.l 0x0) (.l 0x0))))) (.b (.b (.b (.b (.l 0x1fffff80000000000000) (.l 0x0)) (.b (.l 0x3fffffffe003ff9c1382704e09c1) (.l 0x0))) (.b (.b (.l 0x3ff800000003ff941282504a0941) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))) (.b (.b (.b (.l 0x7ffffe0000000000000000000) (.l 0x0)) (.b (.l 0x0) (.l 0x0))) (.b (.b (.l 0x3ff800ffffffffa324648c919232) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x3ff941282504a0941) (.l 0x0)) (.b (.l 0x3fffffffe000000c0180300600c0) (.l 0x0))) (.b (.b (.l 0x3ff80000000000700e01c0380700) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))) (.b (.b (.b (.l 0xffffffff8300600c018030) (.l 0x0)) (.b (.l 0x0) (.l 0x0))) (.b (.b (.l 0x3ff800ffe00000700e01c0380700) (.l 0x0)) (.b (.l 0x0) (.l 0x0))))) (.b (.b (.b (.b (.l 0x1fffffcb89712e25c4b8) (.l 0x0)) (.b (.l 0x3ffffffffffc0000400801002004) (.l 0x0))) (.b (.b (.l 0x3ff800000003fff41e83d07a0f41) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))) (.b (.b (.b (.l 0x7ffffe000004e89d13a2744e8) (.l 0x0)) (.b (.l 0x0) (.l 0x0))) (.b (.b (.l 0x3fffff001ffc0000400801002004) (.l 0x0)) (.b (.l 0x0) (.l 0x0))))))))

private def wireW (i : ℕ) : W := wGet 7 i wireArr

private def wireIdTree : IdBST :=
  (.n 0x3ff800000000007a8f51ea3d47a8 20 (.n 0xffe0000021f43e87d0fa1f 10 (.n 0x1fffff80000000000000 5 (.n 0x3ff80000000000000 2 (.n 0x4a89512a2544a8 1 (.n 0xf01e03c0780f 0 .e .e) .e) (.n 0x3ff94f29e53ca794f 4 (.n 0x3ff941282504a0941 3 .e .e) .e)) (.n 0xffe0000000000000000000 8 (.n 0x1fffffcb89712e25c4b8 7 (.n 0x1fffff8300600c018030 6 .e .e) .e) (.n 0xffe0000021242484909212 9 .e .e))) (.n 0x7ffffe000004e89d13a2744e8 15 (.n 0x7ffffe0000000000000000000 13 (.n 0xffffffffa324648c919232 12 (.n 0xffffffff8300600c018030 11 .e .e) .e) (.n 0x7ffffe000000c0180300600c0 14 .e .e)) (.n 0x3ff8000000000000000000000000 18 (.n 0x7ffffe003ff9c1382704e09c1 17 (.n 0x7ffffe003ff8c0180300600c0 16 .e .e) .e) (.n 0x3ff80000000000700e01c0380700 19 .e .e)))) (.n 0x3fffff001ffc0000400801002004 31 (.n 0x3ff800ffe0000021242484909212 26 (.n 0x3ff800000003fff41e83d07a0f41 23 (.n 0x3ff800000003fff00e01c0380700 22 (.n 0x3ff800000003ff941282504a0941 21 .e .e) .e) (.n 0x3ff800001ffffff30e61cc398730 25 (.n 0x3ff800001fffff8300600c018030 24 .e .e) .e)) (.n 0x3ff800ffffffffa324648c919232 29 (.n 0x3ff800ffe00000712e25c4b89712 28 (.n 0x3ff800ffe00000700e01c0380700 27 .e .e) .e) (.n 0x3ff800fffffffff32e65ccb99732 30 .e .e))) (.n 0x3fffffffe000007c0f81f03e07c0 36 (.n 0x3fffff001fffff94528a514a2945 34 (.n 0x3fffff001fffff80400801002004 33 (.n 0x3fffff001ffc0000f01e03c0780f 32 .e .e) .e) (.n 0x3fffffffe000000c0180300600c0 35 .e .e)) (.n 0x3ffffffffffc0000400801002004 39 (.n 0x3fffffffe003fffc1f83f07e0fc1 38 (.n 0x3fffffffe003ff9c1382704e09c1 37 .e .e) .e) (.n 0x3ffffffffffc0021642c8590b216 40 .e .e)))))

private def encode : List ℕ → ℕ
  | [] => 0
  | x :: xs => (x + 1) + 128 * encode xs

private def decode : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, c =>
    if c == 0 then []
    else ((c % 128) - 1) :: decode fuel (c / 128)

private theorem decode_encode : ∀ (fuel : ℕ) (xs : List ℕ),
    xs.length ≤ fuel → (∀ x ∈ xs, x + 1 < 128) → decode fuel (encode xs) = xs := by
  intro fuel
  induction fuel with
  | zero => intro xs hl _; cases xs with | nil => rfl | cons => simp at hl
  | succ fuel ih =>
    intro xs hl hb
    cases xs with
    | nil => simp [encode, decode]
    | cons x xs =>
      have hx : x + 1 < 128 := hb x (by simp)
      have hne : (x + 1) + 128 * encode xs ≠ 0 := by omega
      have hmod : ((x + 1) + 128 * encode xs) % 128 = x + 1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      have hdiv : ((x + 1) + 128 * encode xs) / 128 = encode xs := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 128), Nat.div_eq_of_lt hx, Nat.zero_add]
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
  | cons y ys ih => simp only [insertNat]; split_ifs <;> simp [ih]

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
    decide (wid + 1 < 128) &&
    let nxt := sortNat (wid :: keptIds)
    decide (nxt.length ≤ 8) &&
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
  let ids := decode 8 code
  let ws := ids.map wireW
  strictSorted ws &&
  !(ws == [goal]) &&
  ids.all (fun i => decide (i + 1 < 128)) &&
  (pairs ids).all (fun (aId, bId, rIds) => checkPair tbl rem aId bId rIds)

private def dead_0 : BST :=
  .e
private def dead_1 : BST :=
  .e
private def dead_2 : BST :=
  (.n 0x9900d (.n 0x80f91 (.n 0x80f12 .e .e) (.n 0x88f8f .e .e)) (.n 0xa1387 (.n 0x9d00c .e .e) .e))
private def dead_3 : BST :=
  (.n 0x4078784 (.n 0x406090d (.n 0x405490d (.n 0x405088d (.n 0x404c90d .e .e) (.n 0x405090c .e .e)) (.n 0x4060707 (.n 0x405878d .e .e) (.n 0x406078c .e .e))) (.n 0x406c907 (.n 0x406888a (.n 0x406490a .e .e) (.n 0x406890d .e .e)) (.n 0x4074887 (.n 0x4074786 .e .e) (.n 0x407490d .e .e)))) (.n 0x4a8090d (.n 0x446878a (.n 0x407c90d (.n 0x407c783 .e .e) (.n 0x445078d .e .e)) (.n 0x4880684 (.n 0x4474787 .e .e) (.n 0x4a80604 .e .e))) (.n 0x5050907 (.n 0x4e80487 (.n 0x4c80507 .e .e) (.n 0x4e8090d .e .e)) (.n 0x5094384 (.n 0x5060787 .e .e) .e))))
private def dead_4 : BST :=
  (.n 0x20343c503 (.n 0x20284868a (.n 0x20283c683 (.n 0x202838384 (.n 0x20263c684 (.n 0x405090d .e .e) (.n 0x202648507 .e .e)) (.n 0x20283c604 (.n 0x20283c506 .e .e) .e)) (.n 0x202848682 (.n 0x202848487 (.n 0x202844507 .e .e) (.n 0x202848681 .e .e)) (.n 0x202848687 (.n 0x202848684 .e .e) .e))) (.n 0x20303c587 (.n 0x202c3c507 (.n 0x202a3c684 (.n 0x20284878d .e .e) (.n 0x202a48507 .e .e)) (.n 0x20303c487 (.n 0x202e3c507 .e .e) .e)) (.n 0x203040507 (.n 0x20303c687 (.n 0x20303c684 .e .e) .e) (.n 0x20323c504 (.n 0x203048507 .e .e) .e)))) (.n 0x22283c507 (.n 0x203a3c404 (.n 0x20383c384 (.n 0x203448507 (.n 0x20343c684 .e .e) (.n 0x20363c384 .e .e)) (.n 0x203a3c385 (.n 0x203a3c383 .e .e) .e)) (.n 0x203a60787 (.n 0x203a48507 (.n 0x203a3c684 .e .e) (.n 0x203a48787 .e .e)) (.n 0x203e3c684 (.n 0x203e3c384 .e .e) .e))) (.n 0x27403c507 (.n 0x254024384 (.n 0x234074787 (.n 0x23405078d .e .e) (.n 0x244028384 .e .e)) (.n 0x254048507 (.n 0x25403c684 .e .e) .e)) (.n 0x294050907 (.n 0x28283c384 (.n 0x274048507 .e .e) .e) (.n 0x294650787 (.n 0x294060787 .e .e) .e)))))
private def dead_5 : BST :=
  (.n 0x10142428382 (.n 0x10141e28404 (.n 0x10131e28384 (.n 0x20303c507 (.n 0x202848507 (.n 0x20283c684 .e .e) .e) (.n 0x203a3c384 .e .e)) (.n 0x10141e28383 (.n 0x10141e24384 .e .e) (.n 0x10141e28385 .e .e))) (.n 0x10141e34384 (.n 0x10141e34201 (.n 0x10141e2c384 .e .e) (.n 0x10141e34202 .e .e)) (.n 0x10142028384 (.n 0x10141e34504 .e .e) (.n 0x10142428381 .e .e)))) (.n 0x101d1e1c201 (.n 0x10181e28382 (.n 0x10151e28384 (.n 0x1014243c507 (.n 0x10142428384 .e .e) .e) (.n 0x10181e28381 .e .e)) (.n 0x1018283c507 (.n 0x10181e28384 .e .e) (.n 0x101a1e28384 .e .e))) (.n 0x10941e28384 (.n 0x101d1e28384 (.n 0x101d1e1c202 .e .e) (.n 0x101d283c384 .e .e)) (.n 0x12a01e28384 (.n 0x11a0283c507 .e .e) (.n 0x14a0283c384 .e .e)))))
private def dead_6 : BST :=
  (.n 0x80a0f141c201 (.n 0x10141e28384 .e .e) (.n 0x80a0f141c202 .e .e))

private def dead : ℕ → BST
  | 0 => dead_0
  | 1 => dead_1
  | 2 => dead_2
  | 3 => dead_3
  | 4 => dead_4
  | 5 => dead_5
  | 6 => dead_6
  | _ => .e

private theorem hvalid_0 : allBST (checkState dead_0 0) dead_1 = true := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_1 : allBST (checkState dead_1 1) dead_2 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_2 : allBST (checkState dead_2 2) dead_3 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_3 : allBST (checkState dead_3 3) dead_4 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4 : allBST (checkState dead_4 4) dead_5 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5 : allBST (checkState dead_5 5) dead_6 = true := by
  decide +kernel

private theorem hvalid_all (r : ℕ) (hr : r < 6) :
    allBST (checkState (dead r) r) (dead (r + 1)) = true := by
  match r with
  | 0 => exact hvalid_0
  | 1 => exact hvalid_1
  | 2 => exact hvalid_2
  | 3 => exact hvalid_3
  | 4 => exact hvalid_4
  | 5 => exact hvalid_5
  | n + 6 => omega

private def DeadCode (r : ℕ) (S : Finset W) : Prop :=
  ∃ code : ℕ, bstMem code (dead r) = true ∧ ((decode 8 code).map wireW).toFinset = S

private theorem inDead_sound {r : ℕ} {w : W} {keptIds : List ℕ}
    (hb : ∀ i ∈ keptIds, i + 1 < 128)
    (h : inDead (dead r) w keptIds = true) :
    DeadCode r (insert w (keptIds.map wireW).toFinset) := by
  unfold inDead at h
  cases hid : idOf w wireIdTree with
  | none => simp [hid] at h
  | some wid =>
    simp only [hid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨hw, hwid⟩, hlen, hmem⟩
    refine ⟨encode (sortNat (wid :: keptIds)), hmem, ?_⟩
    have hball : ∀ i ∈ sortNat (wid :: keptIds), i + 1 < 128 := by
      intro i hi; rw [mem_sortNat] at hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hwid
      · exact hb i hi
    rw [decode_encode 8 _ hlen hball]
    ext u
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_insert]
    constructor
    · rintro ⟨i, hi, rfl⟩; rw [mem_sortNat] at hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Or.inl hw
      · exact Or.inr ⟨i, hi, rfl⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨wid, (mem_sortNat _ _).mpr (by simp), hw⟩
      · exact ⟨i, (mem_sortNat _ _).mpr (List.mem_cons_of_mem _ hi), rfl⟩

private theorem checkPair_sound {r aId bId : ℕ} {rIds keptIds : List ℕ} {z : W}
    (hcp : checkPair (dead r) r aId bId rIds = true)
    (hb : ∀ i ∈ aId :: bId :: rIds, i + 1 < 128)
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
  have hbk : ∀ i ∈ keptIds, i + 1 < 128 := by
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

private theorem dead_sound : ∀ r ≤ 6, ∀ S : Finset W, DeadCode r S → ¬ live basicOps goal r S := by
  intro r
  induction r with
  | zero => intro _ S ⟨code, hmem, _⟩ _; simp [dead, dead_0, bstMem] at hmem
  | succ r ih =>
    intro hr S ⟨code, hmem, hS⟩ hl
    have hchk := allBST_mem (hvalid_all r (by omega)) hmem
    unfold checkState at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hchk
    rcases hchk with ⟨⟨⟨hsort, hnegoal⟩, hallB⟩, hpairs⟩
    set ids := decode 8 code
    have hndW : (ids.map wireW).Nodup := strictSorted_nodup hsort
    have hallB' : ∀ i ∈ ids, i + 1 < 128 := fun i hi =>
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
          intro hu; apply hout; rw [← hS, hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hndZ : (z :: keptIds.map wireW).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl' : live basicOps goal r (z :: keptIds.map wireW).toFinset := by simpa [hfin] using tail
        have hc := live_card hl'
        rw [List.toFinset_card_of_nodup hndZ, List.length_cons, List.length_map] at hc
        have hnot : z ≠ wireW xId ∧ z ≠ wireW yId ∧ z ∉ rIds.map wireW := by
          have hzout : z ∉ ids.map wireW := fun hu => hout (hS ▸ List.mem_toFinset.mpr hu)
          have hpW := (perm.map wireW).mem_iff (a := z)
          simp only [List.map_cons, List.mem_cons] at hpW
          exact ⟨fun e => hzout (hpW.mpr (.inl e)),
                 fun e => hzout (hpW.mpr (.inr (.inl e))),
                 fun hu => hzout (hpW.mpr (.inr (.inr hu)))⟩
        have hbx : ∀ i ∈ xId :: yId :: rIds, i + 1 < 128 := fun i hi =>
          hallB' i (perm.mem_iff.mpr hi)
        have hcp := List.all_eq_true.mp hpairs (xId, yId, rIds) hpair
        have hdc := checkPair_sound hcp hbx hop hnot hk (by omega) (cuts_full hl')
        exact ih (by omega) _ hdc (hfin ▸ tail)
      rcases hm with direct | swap
      · exact go hp (hS.trans hs) hz direct
      · exact go (hp.trans (.swap _ _ _)) (by rw [hS, hs, Finset.insert_comm])
          (ops_swap (wireW aId) (wireW bId) ▸ hz) swap

private theorem inputs_nodup : rawInputs.Nodup := by decide +kernel

private def inDeadList (tbl : BST) (l : List W) : Bool :=
  match l.mapM (fun w => idOf w wireIdTree) with
  | none => false
  | some ids =>
    ids.map wireW == l &&
    ids.all (fun i => decide (i + 1 < 128)) &&
    let s := sortNat ids
    decide (s.length ≤ 8) &&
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
    have hb : ∀ i ∈ sortNat ids, i + 1 < 128 := fun i hi =>
      decide_eq_true_eq.mp (List.all_eq_true.mp hallB i ((mem_sortNat i ids).mp hi))
    rw [decode_encode 8 _ hlen hb]
    rw [← hmap]
    ext u
    simp only [List.mem_toFinset, List.mem_map, mem_sortNat]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem all_front : rawInputs.sublists.all
    (fun l => decide (7 < l.length) || (cuts l != allP) || inDeadList (dead 6) l) = true := by
  decide +kernel

private theorem no_small (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hm : PEqualNP.MetaComplexity.Monotone2 C) (hs : C.size ≤ 10)
    (hr : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18689634688 (6 * i.val + j.val)) C) : False := by
  have hb := projected_build hs (full_build36 C hm hr)
  obtain ⟨S, hsub, hl⟩ := compress hb
  let l := rawInputs.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩
  have hnd : l.Nodup := inputs_nodup.filter _
  have hcard := live_card hl
  rw [← hlS, List.toFinset_card_of_nodup hnd] at hcard
  have hcut := cuts_full (hlS ▸ hl)
  have hmem : l ∈ rawInputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hrow := List.all_eq_true.mp all_front l hmem
  have hlen : decide (7 < l.length) = false := by simp; omega
  have hcutf : (cuts l != allP) = false := by simp [hcut]
  rw [hlen, hcutf] at hrow
  simp only [Bool.false_or] at hrow
  have hdc := inDeadList_sound hrow
  exact dead_sound 6 (le_refl _) S (hlS ▸ hdc) hl

end PEqualNP.Outside.V_meta_124567__k11_aux

theorem PEqualNP.Outside.V_meta_124567__k11 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18689634688 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18689634688 (6 * i.val + j.val)) C →
  11 ≤ C.size) := by
  refine ⟨?_, ?_⟩
  · exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [9, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [14, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [17, 18] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [13, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [20, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [19, 21] }], output := 22 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.Monotone2], by decide, by decide, by decide +kernel⟩
  · intro C hm _ hr
    by_contra hlt
    exact PEqualNP.Outside.V_meta_124567__k11_aux.no_small C hm (by omega) hr
