import PEqualNP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FinCases

namespace PEqualNP.Outside.V_meta_124316__k14_aux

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

private def goal36 : Wire36 := 8959695723

private theorem full_build36 (C : Circuit) (basis : Monotone2 C)
    (fits : Represents (fun (i j : Fin 6) => (8959695723 : ℕ).testBit (6 * i.val + j.val)) C) :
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
  simp only [goal36, show (8959695723 : Wire36) = BitVec.ofNat 36 8959695723 from rfl, BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and]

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

private abbrev W := BitVec 126

private def ops (x y : W) : List W := [x &&& y, x ||| y]

private abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

private def sep (x : W) : BitVec 63 := ((x >>> 63) &&& ~~~x).setWidth 63

private def cuts (ws : List W) : BitVec 63 := ws.foldr (fun w v => sep w ||| v) 0

private def allP : BitVec 63 := BitVec.allOnes 63

private def goal : W := (BitVec.allOnes 63) ++ (0 : BitVec 63)

private def pos36 : List (Fin 36) := [1, 3, 5, 8, 9, 11, 17, 25, 26]
private def neg36 : List (Fin 36) := [2, 7, 13, 14, 15, 27, 29]

private def sampIdx (i : Fin 126) : Fin 36 :=
  if i.val < 63 then neg36.getD (i.val % 7) 0
  else pos36.getD ((i.val - 63) / 7) 0

private def project (x : Wire36) : W := packBy sampIdx x

private theorem project_and (a b : Wire36) : project (a &&& b) = project a &&& project b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  let j : Fin 126 := ⟨i, hi⟩
  change (project (a &&& b)).getLsbD j.val = (project a &&& project b).getLsbD j.val
  simp only [project, packBy_get, BitVec.getLsbD_and]

private theorem project_or (a b : Wire36) : project (a ||| b) = project a ||| project b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  let j : Fin 126 := ⟨i, hi⟩
  change (project (a ||| b)).getLsbD j.val = (project a ||| project b).getLsbD j.val
  simp only [project, packBy_get, BitVec.getLsbD_or]

private def rawInputs : List W := [0xfffff8102040810204081, 0x1fffff000000204081020408102, 0xfe00000000001c3870e1c3870e1c, 0x3fff00000000000060c183060c183060, 0x7f00000000003f860c183060c18306, 0x3f80000007f000000912244891224489, 0x3f8001fc03060c183060c1830, 0xfffc000fe0004081020408102040]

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

private def dropped_0 : Wire36 := in36 ⟨3, by decide⟩
private def dropped_1 : Wire36 := in36 ⟨5, by decide⟩
private def dropped_2 : Wire36 := in36 ⟨6, by decide⟩
private def dropped_3 : Wire36 := in36 ⟨10, by decide⟩

private def droppedList : List Wire36 := [dropped_0, dropped_1, dropped_2, dropped_3]

private theorem need_drop_0 {s : Finset Wire36} {n : ℕ}
    (b : build ops36 goal36 n s) (sub : s ⊆ initial36) : dropped_0 ∈ s := by
  apply input_forced (p := 19) (q := 7) b sub (by decide) (by decide)
  have individual : ∀ k : Fin 12, in36 k ≠ dropped_0 → (in36 k).getLsbD 19 ≤ (in36 k).getLsbD 7 := by
    intro k; fin_cases k <;> decide +kernel
  intro w mem diff
  rcases Finset.mem_insert.mp mem with rfl | raw
  · decide
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp raw
    exact individual k diff
private theorem need_drop_1 {s : Finset Wire36} {n : ℕ}
    (b : build ops36 goal36 n s) (sub : s ⊆ initial36) : dropped_1 ∈ s := by
  apply input_forced (p := 33) (q := 15) b sub (by decide) (by decide)
  have individual : ∀ k : Fin 12, in36 k ≠ dropped_1 → (in36 k).getLsbD 33 ≤ (in36 k).getLsbD 15 := by
    intro k; fin_cases k <;> decide +kernel
  intro w mem diff
  rcases Finset.mem_insert.mp mem with rfl | raw
  · decide
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp raw
    exact individual k diff
private theorem need_drop_2 {s : Finset Wire36} {n : ℕ}
    (b : build ops36 goal36 n s) (sub : s ⊆ initial36) : dropped_2 ∈ s := by
  apply input_forced (p := 0) (q := 2) b sub (by decide) (by decide)
  have individual : ∀ k : Fin 12, in36 k ≠ dropped_2 → (in36 k).getLsbD 0 ≤ (in36 k).getLsbD 2 := by
    intro k; fin_cases k <;> decide +kernel
  intro w mem diff
  rcases Finset.mem_insert.mp mem with rfl | raw
  · decide
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp raw
    exact individual k diff
private theorem need_drop_3 {s : Finset Wire36} {n : ℕ}
    (b : build ops36 goal36 n s) (sub : s ⊆ initial36) : dropped_3 ∈ s := by
  apply input_forced (p := 28) (q := 24) b sub (by decide) (by decide)
  have individual : ∀ k : Fin 12, in36 k ≠ dropped_3 → (in36 k).getLsbD 28 ≤ (in36 k).getLsbD 24 := by
    intro k; fin_cases k <;> decide +kernel
  intro w mem diff
  rcases Finset.mem_insert.mp mem with rfl | raw
  · decide
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp raw
    exact individual k diff

private theorem projected_build {n : ℕ} (bound : n ≤ 13)
    (b : build ops36 goal36 n initial36) :
    build basicOps goal 9 rawInputs.toFinset := by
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
  have out2 : build goodOps goal 9 rawInputs.toFinset := by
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

private def differs (i : Fin 63) (w : W) : Prop :=
  w.getLsbD (63 + i.val) = true ∧ w.getLsbD i.val = false

private theorem ops_differs (i : Fin 63) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (63 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (63 + i.val) <;> cases b.getLsbD i.val <;> simp

private theorem goal_differs : ∀ i : Fin 63, differs i goal := by intro i; unfold differs; revert i; decide +kernel

private theorem cuts_spec (ws : List W) (i : Fin 63) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 126 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

private theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = allP := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 63)[j]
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
  (.b (.b (.b (.b (.b (.b (.b (.b (.b (.l 0x0) (.l 0x3fff01fffff0003fe6cd9b366cd9b366)) (.b (.l 0x7ffe00000fffff8102040810204081) (.l 0x0))) (.b (.b (.l 0xfe03f80fffffbd7af5ebd7af5ebd) (.l 0x0)) (.b (.l 0x3f80fe0007f01fc01d3a74e9d3a74e9d) (.l 0x0)))) (.b (.b (.b (.l 0x1fffff00000060c183060c18306) (.l 0x3ffffffc07ffe0007dfbf7efdfbf7efd)) (.b (.l 0x3f80000007f00000193264c993264c99) (.l 0x0))) (.b (.b (.l 0x7f000000001fff860c183060c18306) (.l 0x0)) (.b (.l 0x3fff0000000fe03f860c183060c18306) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3f80000000000000000000000) (.l 0x3ffffe0007ffffff8912244891224489)) (.b (.l 0x7ffffff80fe0004081020408102040) (.l 0x0))) (.b (.b (.l 0xfffff80fe0004081020408102040) (.l 0x0)) (.b (.l 0x3f80fffc07ffe0005dbb76eddbb76edd) (.l 0x0)))) (.b (.b (.b (.l 0xfe00000fe0000000000000000000) (.l 0x0)) (.b (.l 0x3f8001fffff01fc00204081020408102) (.l 0x0))) (.b (.b (.l 0x7f01fffff0003f860c183060c18306) (.l 0x0)) (.b (.l 0x3fff0003f8001ffff6eddbb76eddbb76) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x3f8000000000000000) (.l 0x3ffffe000000003f860c183060c18306)) (.b (.l 0x7ffffc000000000000000000000000) (.l 0x0))) (.b (.b (.l 0xfffc000fe03fc081020408102040) (.l 0x0)) (.b (.l 0x3f80fe03fff000001d3a74e9d3a74e9d) (.l 0x0)))) (.b (.b (.b (.l 0xfe00000000000810204081020408) (.l 0x3ffffffff80fffc07cf9f3e7cf9f3e7c)) (.b (.l 0x3f800003fff000000912244891224489) (.l 0x0))) (.b (.b (.l 0x7f0003f8001fffb66cd9b366cd9b36) (.l 0x0)) (.b (.l 0x3fff000007ffffff8f1e3c78f1e3c78f) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3f80fffff8102040810204081) (.l 0x3ffffffc000fe03fe0c183060c183060)) (.b (.l 0x7fffffffffffff9f3e7cf9f3e7cf9f) (.l 0x0))) (.b (.b (.l 0xffffffffe0000204081020408102) (.l 0x0)) (.b (.l 0x3fff00000000000060c183060c183060) (.l 0x0)))) (.b (.b (.b (.l 0xfe03f8001fc01c3870e1c3870e1c) (.l 0x0)) (.b (.l 0x3f80fe00000fffff8102040810204081) (.l 0x0))) (.b (.b (.l 0x7ffe000000003f860c183060c18306) (.l 0x0)) (.b (.l 0x3fff0003fffffffff9f3e7cf9f3e7cf9) (.l 0x0))))))) (.b (.b (.b (.b (.b (.b (.l 0x810204081020408) (.l 0x3fff01ffffffe03f860c183060c18306)) (.b (.l 0x7ffe03f800003f9e3c78f1e3c78f1e) (.l 0x0))) (.b (.b (.l 0xfffc000fe0000000000000000000) (.l 0x0)) (.b (.l 0x3f80fe0007ffffff8912244891224489) (.l 0x0)))) (.b (.b (.b (.l 0x1ffffffe0000204081020408102) (.l 0x3ffffffff80fe00060c183060c183060)) (.b (.l 0x3f80000007ffffff8102040810204081) (.l 0x0))) (.b (.b (.l 0x7f000007f0003f860c183060c18306) (.l 0x0)) (.b (.l 0x3fff000007f0000069d3a74e9d3a74e9) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3f8001fc03870e1c3870e1c38) (.l 0x3ffffffc000fe0000000000000000000)) (.b (.l 0x7ffffffff0003f9e3c78f1e3c78f1e) (.l 0x0))) (.b (.b (.l 0xfffffff000000204081020408102) (.l 0x0)) (.b (.l 0x3f80fffffff000001f3e7cf9f3e7cf9f) (.l 0x0)))) (.b (.b (.b (.l 0xfe00000fffff9d3a74e9d3a74e9d) (.l 0x0)) (.b (.l 0x3f80fe00000000001c3870e1c3870e1c) (.l 0x0))) (.b (.b (.l 0x7f01ffffffffff870e1c3870e1c387) (.l 0x0)) (.b (.l 0x3fff0003fff01fc070e1c3870e1c3870) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0xfffff8912244891224489) (.l 0x3ffffe0007f000000912244891224489)) (.b (.l 0x7ffffc000fe0004081020408102040) (.l 0x0))) (.b (.b (.l 0xfffc07ffe0004081020408102040) (.l 0x0)) (.b (.l 0x3f80fffc000fffc04081020408102040) (.l 0x0)))) (.b (.b (.b (.l 0xfe00000000001e3c78f1e3c78f1e) (.l 0x3fffffffffffe03f860c183060c18306)) (.b (.l 0x3f8001fc07f000000912244891224489) (.l 0x0))) (.b (.b (.l 0x7f01fc000fffff8102040810204081) (.l 0x0)) (.b (.l 0x3fff0003f8001fc03060c183060c1830) (.l 0x0))))) (.b (.b (.b (.b (.l 0x1fc000000000000000000000000) (.l 0x3ffffffc000fffffe1c3870e1c3870e1)) (.b (.l 0x3f800000000fffff8102040810204081) (.l 0x0))) (.b (.b (.l 0x7f00000000003f8000000000000000) (.l 0x0)) (.b (.l 0x3fff00000000003fe6cd9b366cd9b366) (.l 0x0)))) (.b (.b (.b (.l 0xfe03f8001fc03c78f1e3c78f1e3c) (.l 0x0)) (.b (.l 0x3f80fe0007f00000193264c993264c99) (.l 0x0))) (.b (.b (.l 0x7ffe000000003f9e3c78f1e3c78f1e) (.l 0x0)) (.b (.l 0x3fff01fff8001fc070e1c3870e1c3870) (.l 0x0)))))))) (.b (.b (.b (.b (.b (.b (.b (.l 0x204081020408102) (.l 0x3fff01fffff01fff860c183060c18306)) (.b (.l 0x7ffe0007f0003f9e3c78f1e3c78f1e) (.l 0x0))) (.b (.b (.l 0xfffc000000000000000000000000) (.l 0x0)) (.b (.l 0x3f80fe0007ffe0001d3a74e9d3a74e9d) (.l 0x0)))) (.b (.b (.b (.l 0x1fffff01fc00204081020408102) (.l 0x3ffffffc07ffffff8912244891224489)) (.b (.l 0x3f80000007f01fc00912244891224489) (.l 0x0))) (.b (.b (.l 0x7f0000000fffff8102040810204081) (.l 0x0)) (.b (.l 0x3fff000007f000000912244891224489) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3f8001fc03060c183060c1830) (.l 0x3ffffe03f8001fc070e1c3870e1c3870)) (.b (.l 0x7ffffffff0003f8204081020408102) (.l 0x0))) (.b (.b (.l 0xfffff80fffc070e1c3870e1c3870) (.l 0x0)) (.b (.l 0x3f80fffc07ffffffc993264c993264c9) (.l 0x0)))) (.b (.b (.b (.l 0xfe00000fffff8102040810204081) (.l 0x0)) (.b (.l 0x3f8001ffffffffff8b162c58b162c58b) (.l 0x0))) (.b (.b (.l 0x7f01fffff01fffb66cd9b366cd9b36) (.l 0x0)) (.b (.l 0x3fff0003f80ffffff1e3c78f1e3c78f1) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0xfe0000000000000000000) (.l 0x3ffffe000000003ffefdfbf7efdfbf7e)) (.b (.l 0x7ffffc0000003f860c183060c18306) (.l 0x0))) (.b (.b (.l 0xfffc000fffff8102040810204081) (.l 0x0)) (.b (.l 0x3f80fe03ffffffffbd7af5ebd7af5ebd) (.l 0x0)))) (.b (.b (.b (.l 0xfe00000000001c3870e1c3870e1c) (.l 0x3ffffffffff0003f9f3e7cf9f3e7cf9f)) (.b (.l 0x3f800003ffffffff8912244891224489) (.l 0x0))) (.b (.b (.l 0x7f01fc000000000000000000000000) (.l 0x0)) (.b (.l 0x3fff0003f800000060c183060c183060) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3fff01fc03060c183060c1830) (.l 0x3ffffffc000fe03ffefdfbf7efdfbf7e)) (.b (.l 0x3f80000000001fc00000000000000000) (.l 0x0))) (.b (.b (.l 0xffffffffffff9f3e7cf9f3e7cf9f) (.l 0x0)) (.b (.l 0x3fff00000000003f860c183060c18306) (.l 0x0)))) (.b (.b (.b (.l 0xfe03f8001fc03468d1a3468d1a34) (.l 0x0)) (.b (.l 0x3f80fe0007f000000912244891224489) (.l 0x0))) (.b (.b (.l 0x7ffe000000003f962c58b162c58b16) (.l 0x0)) (.b (.l 0x3fff01fc07f000000912244891224489) (.l 0x0))))))) (.b (.b (.b (.b (.b (.b (.l 0x2040810204081020) (.l 0x3ffffe000000000060c183060c183060)) (.b (.l 0x7ffe03f8001fc03c78f1e3c78f1e3c) (.l 0x0))) (.b (.b (.l 0xfffc000fe0005cb972e5cb972e5c) (.l 0x0)) (.b (.l 0x3f80fe03f8001fc03060c183060c1830) (.l 0x0)))) (.b (.b (.b (.l 0xfe00000000000000000000000000) (.l 0x3ffffffff80fffc060c183060c183060)) (.b (.l 0x3f800003f8001fc03060c183060c1830) (.l 0x0))) (.b (.b (.l 0x7f0003f800003f860c183060c18306) (.l 0x0)) (.b (.l 0x3fff000007f0003fe0c183060c183060) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3f8001fffb060c183060c1830) (.l 0x3ffffffc000fe00060c183060c183060)) (.b (.l 0x7fffffffffe03f860c183060c18306) (.l 0x0))) (.b (.b (.l 0xfffffff000001e3c78f1e3c78f1e) (.l 0x0)) (.b (.l 0x3f80ffffffffffff9f3e7cf9f3e7cf9f) (.l 0x0)))) (.b (.b (.b (.l 0xfe0007f0003f9c3870e1c3870e1c) (.l 0x0)) (.b (.l 0x3f80fe00000fe0000000000000000000) (.l 0x0))) (.b (.b (.l 0x7ffe00000000001c3870e1c3870e1c) (.l 0x0)) (.b (.l 0x3fff0003fff01ffff0e1c3870e1c3870) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x7f0003f8000000000000000) (.l 0x3ffffe0007f000007dfbf7efdfbf7efd)) (.b (.l 0x7ffffc000fe03fdebd7af5ebd7af5e) (.l 0x0))) (.b (.b (.l 0xfffff8001fc03060c183060c1830) (.l 0x0)) (.b (.l 0x3f80fffc07f000001d3a74e9d3a74e9d) (.l 0x0)))) (.b (.b (.b (.l 0xfe000000003f9c3870e1c3870e1c) (.l 0x3fffffffffffffff9f3e7cf9f3e7cf9f)) (.b (.l 0x3f8001fffff000000204081020408102) (.l 0x0))) (.b (.b (.l 0x7f01fffff000000204081020408102) (.l 0x0)) (.b (.l 0x3fff0003f8001fc070e1c3870e1c3870) (.l 0x0))))) (.b (.b (.b (.b (.l 0x1fff8001fc03060c183060c1830) (.l 0x3ffffffc07ffe00060c183060c183060)) (.b (.l 0x3f80000007f000000912244891224489) (.l 0x0))) (.b (.b (.l 0x7f00000000003f8e1c3870e1c3870e) (.l 0x0)) (.b (.l 0x3fff000000001fff860c183060c18306) (.l 0x0)))) (.b (.b (.b (.l 0xfe03f80fffc03060c183060c1830) (.l 0x0)) (.b (.l 0x3f80fe0007f000001d3a74e9d3a74e9d) (.l 0x0))) (.b (.b (.l 0x7ffe00000fe03f860c183060c18306) (.l 0x0)) (.b (.l 0x3fff01fffff0003f860c183060c18306) (.l 0x0))))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.l 0x102040810204081) (.l 0x3fff01fffff01fc072e5cb972e5cb972)) (.b (.l 0x7ffe00000fffff9f3e7cf9f3e7cf9f) (.l 0x0))) (.b (.b (.l 0xfe03fff01fc03c78f1e3c78f1e3c) (.l 0x0)) (.b (.l 0x3f80fe0007ffe0000912244891224489) (.l 0x0)))) (.b (.b (.b (.l 0x1fffff0003f8204081020408102) (.l 0x3ffffffc07ffe03fe0c183060c183060)) (.b (.l 0x3f80000007f0003f8912244891224489) (.l 0x0))) (.b (.b (.l 0x7f0000000fe03f860c183060c18306) (.l 0x0)) (.b (.l 0x3fff0000000fffffe1c3870e1c3870e1) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3f8001fc00000000000000000) (.l 0x3ffffe0007ffffff9f3e7cf9f3e7cf9f)) (.b (.l 0x7ffffffff000000204081020408102) (.l 0x0))) (.b (.b (.l 0xfffff80fffc04081020408102040) (.l 0x0)) (.b (.l 0x3f80fffc07ffffff8912244891224489) (.l 0x0)))) (.b (.b (.b (.l 0xfe00000fe0001c3870e1c3870e1c) (.l 0x0)) (.b (.l 0x3f8001ffffffe0000204081020408102) (.l 0x0))) (.b (.b (.l 0x7f01fffff01fff860c183060c18306) (.l 0x0)) (.b (.l 0x3fff0003f80fffc070e1c3870e1c3870) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x1fc00000000000000000) (.l 0x3ffffe000000003f9e3c78f1e3c78f1e)) (.b (.l 0x7ffffc000000001c3870e1c3870e1c) (.l 0x0))) (.b (.b (.l 0xfffc000fffc04081020408102040) (.l 0x0)) (.b (.l 0x3f80fe03fff01fc03d7af5ebd7af5ebd) (.l 0x0)))) (.b (.b (.b (.l 0xfe00000000001020408102040810) (.l 0x3ffffffffff0003f860c183060c18306)) (.b (.l 0x3f800003fff01fc03972e5cb972e5cb9) (.l 0x0))) (.b (.b (.l 0x7f0003f80fffff8102040810204081) (.l 0x0)) (.b (.l 0x3fff000007ffffffe9d3a74e9d3a74e9) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3f80fffffb162c58b162c58b1) (.l 0x3ffffffc000fe03fe6cd9b366cd9b366)) (.b (.l 0x3f800000000000000000000000000000) (.l 0x0))) (.b (.b (.l 0xffffffffe00042850a142850a142) (.l 0x0)) (.b (.l 0x3fff00000000000070e1c3870e1c3870) (.l 0x0)))) (.b (.b (.b (.l 0xfe03f8001fc03060c183060c1830) (.l 0x0)) (.b (.l 0x3f80fe0007f000000000000000000000) (.l 0x0))) (.b (.b (.l 0x7ffe000000003f8e1c3870e1c3870e) (.l 0x0)) (.b (.l 0x3fff01fc0000000060c183060c183060) (.l 0x0))))))) (.b (.b (.b (.b (.b (.b (.l 0x1020408102040810) (.l 0x3fff01ffffffffff8f1e3c78f1e3c78f)) (.b (.l 0x7ffe03f8001fc03060c183060c1830) (.l 0x0))) (.b (.b (.l 0xfffc000fe0004081020408102040) (.l 0x0)) (.b (.l 0x3f80fe0007ffffff9d3a74e9d3a74e9d) (.l 0x0)))) (.b (.b (.b (.l 0x1ffffffffff83060c183060c183) (.l 0x3ffffffff80fffc04081020408102040)) (.b (.l 0x3f80000007ffffff8912244891224489) (.l 0x0))) (.b (.b (.l 0x7f0003f80000000000000000000000) (.l 0x0)) (.b (.l 0x3fff000007f0003f8f1e3c78f1e3c78f) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3f8001fc070e1c3870e1c3870) (.l 0x3ffffffc000fe0004081020408102040)) (.b (.l 0x7ffffffff01fffbe7cf9f3e7cf9f3e) (.l 0x0))) (.b (.b (.l 0xfffffff00000060c183060c18306) (.l 0x0)) (.b (.l 0x3f80ffffffffe0000204081020408102) (.l 0x0)))) (.b (.b (.b (.l 0xfe0007f000001c3870e1c3870e1c) (.l 0x0)) (.b (.l 0x3f80fe0000001fc01c3870e1c3870e1c) (.l 0x0))) (.b (.b (.l 0x7ffe00000000000000000000000000) (.l 0x0)) (.b (.l 0x3fff0003fff01fc079f3e7cf9f3e7cf9) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x7f000000000000000000000) (.l 0x3ffffe0007f000001d3a74e9d3a74e9d)) (.b (.l 0x7ffffc000fe03fc68d1a3468d1a346) (.l 0x0))) (.b (.b (.l 0xfffc07ffe03fc081020408102040) (.l 0x0)) (.b (.l 0x3f80fffc07f000000912244891224489) (.l 0x0)))) (.b (.b (.b (.l 0xfe00000000003c78f1e3c78f1e3c) (.l 0x3fffffffffffe03fe6cd9b366cd9b366)) (.b (.l 0x3f8001fc07ffffff8912244891224489) (.l 0x0))) (.b (.b (.l 0x7f01fff8001fc03060c183060c1830) (.l 0x0)) (.b (.l 0x3fff0003f8001fc060c183060c183060) (.l 0x0))))) (.b (.b (.b (.b (.l 0x1fc000fffff8102040810204081) (.l 0x3ffffffc07f000000912244891224489)) (.b (.l 0x3f80000007f000000000000000000000) (.l 0x0))) (.b (.b (.l 0x7f00000000003f860c183060c18306) (.l 0x0)) (.b (.l 0x3fff000000001fc060c183060c183060) (.l 0x0)))) (.b (.b (.b (.l 0xfe03f8001fffbc78f1e3c78f1e3c) (.l 0x0)) (.b (.l 0x3f80fe0007f000001c3870e1c3870e1c) (.l 0x0))) (.b (.b (.l 0x7ffe0000001fff9e3c78f1e3c78f1e) (.l 0x0)) (.b (.l 0x3fff01fffff0000062c58b162c58b162) (.l 0x0)))))))) (.b (.b (.b (.b (.b (.b (.b (.l 0x408102040810204) (.l 0x3fff01fffff01ffff6eddbb76eddbb76)) (.b (.l 0x7ffe03f80000001c3870e1c3870e1c) (.l 0x0))) (.b (.b (.l 0xfffc000000001c3870e1c3870e1c) (.l 0x0)) (.b (.l 0x3f80fe0007ffffff8102040810204081) (.l 0x0)))) (.b (.b (.b (.l 0x1fffff01fc03264c993264c9932) (.l 0x3ffffffc07ffffffe9d3a74e9d3a74e9)) (.b (.l 0x3f80000007ffe0000912244891224489) (.l 0x0))) (.b (.b (.l 0x7f0000000fffff870e1c3870e1c387) (.l 0x0)) (.b (.l 0x3fff000007f0000060c183060c183060) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3f8001fc03468d1a3468d1a34) (.l 0x3ffffe03f8001fc07cf9f3e7cf9f3e7c)) (.b (.l 0x7ffffffff0003f860c183060c18306) (.l 0x0))) (.b (.b (.l 0xfffff80fffc07cf9f3e7cf9f3e7c) (.l 0x0)) (.b (.l 0x3f80fffffff000000204081020408102) (.l 0x0)))) (.b (.b (.b (.l 0xfe00000fffff8912244891224489) (.l 0x0)) (.b (.l 0x3f80fe00000000000000000000000000) (.l 0x0))) (.b (.b (.l 0x7f01ffffffe03f860c183060c18306) (.l 0x0)) (.b (.l 0x3fff0003fff000000912244891224489) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0xfffff8102040810204081) (.l 0x3ffffe00000fe03f860c183060c18306)) (.b (.l 0x7ffffc0000003f9e3c78f1e3c78f1e) (.l 0x0))) (.b (.b (.l 0xfffc000fffffc183060c183060c1) (.l 0x0)) (.b (.l 0x3f80fffc000fe0004081020408102040) (.l 0x0)))) (.b (.b (.b (.l 0xfe00000000001d3a74e9d3a74e9d) (.l 0x3fffffffffffe00062c58b162c58b162)) (.b (.l 0x3f800003ffffffffb972e5cb972e5cb9) (.l 0x0))) (.b (.b (.l 0x7f01fc0000003f860c183060c18306) (.l 0x0)) (.b (.l 0x3fff0003f8001fc00000000000000000) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3fff01fffb060c183060c1830) (.l 0x3ffffffc000fffc060c183060c183060)) (.b (.l 0x3f800000000fe0000000000000000000) (.l 0x0))) (.b (.b (.l 0x7f0000000000000000000000000000) (.l 0x0)) (.b (.l 0x3fff00000000003fe0c183060c183060) (.l 0x0)))) (.b (.b (.b (.l 0xfe03f8001fc03870e1c3870e1c38) (.l 0x0)) (.b (.l 0x3f80fe0007f000000d1a3468d1a3468d) (.l 0x0))) (.b (.b (.l 0x7ffe000000003f9c3870e1c3870e1c) (.l 0x0)) (.b (.l 0x3fff01fc07ffffff8912244891224489) (.l 0x0))))))) (.b (.b (.b (.b (.b (.b (.l 0x4081020408102040) (.l 0x3ffffe00000000007cf9f3e7cf9f3e7c)) (.b (.l 0x7ffe03f8001fffbe7cf9f3e7cf9f3e) (.l 0x0))) (.b (.b (.l 0xfffc000fe00060c183060c183060) (.l 0x0)) (.b (.l 0x3f80fe03f8001fc03c78f1e3c78f1e3c) (.l 0x0)))) (.b (.b (.b (.l 0xfe00000000000408102040810204) (.l 0x3ffffffff80fffc070e1c3870e1c3870)) (.b (.l 0x3f800003f80fffc03060c183060c1830) (.l 0x0))) (.b (.b (.l 0x7f0003f8001fc03060c183060c1830) (.l 0x0)) (.b (.l 0x3fff000007ffffff8912244891224489) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3f80fffc03060c183060c1830) (.l 0x3ffffffc000fe0007cf9f3e7cf9f3e7c)) (.b (.l 0x7fffffffffe03fc68d1a3468d1a346) (.l 0x0))) (.b (.b (.l 0xfffffff01fc03e7cf9f3e7cf9f3e) (.l 0x0)) (.b (.l 0x3fff0000000000000000000000000000) (.l 0x0)))) (.b (.b (.b (.l 0xfe03f80000001c3870e1c3870e1c) (.l 0x0)) (.b (.l 0x3f80fe00000fe0001c3870e1c3870e1c) (.l 0x0))) (.b (.b (.l 0x7ffe000000003f8000000000000000) (.l 0x0)) (.b (.l 0x3fff0003ffffffff8912244891224489) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x7ffffff8102040810204081) (.l 0x3ffffe0007f0003f9f3e7cf9f3e7cf9f)) (.b (.l 0x7ffffc000fffff8102040810204081) (.l 0x0))) (.b (.b (.l 0xfffff8001fc03c78f1e3c78f1e3c) (.l 0x0)) (.b (.l 0x3f80fffc07ffe0004993264c993264c9) (.l 0x0)))) (.b (.b (.b (.l 0xfe0000001fc01c3870e1c3870e1c) (.l 0x0)) (.b (.l 0x3f8001fffff000000b162c58b162c58b) (.l 0x0))) (.b (.b (.l 0x7f01fffff0003f8204081020408102) (.l 0x0)) (.b (.l 0x3fff0003f8001ffff0e1c3870e1c3870) (.l 0x0))))) (.b (.b (.b (.b (.l 0x1fffff000000204081020408102) (.l 0x3ffffffc07ffe00069d3a74e9d3a74e9)) (.b (.l 0x3f80000007f000000d1a3468d1a3468d) (.l 0x0))) (.b (.b (.l 0x7f00000000003f962c58b162c58b16) (.l 0x0)) (.b (.l 0x3fff0000000fe00060c183060c183060) (.l 0x0)))) (.b (.b (.b (.l 0xfe03f80fffc03c78f1e3c78f1e3c) (.l 0x0)) (.b (.l 0x3f80fe0007f0003f9d3a74e9d3a74e9d) (.l 0x0))) (.b (.b (.l 0x7ffe00000fe03f9e3c78f1e3c78f1e) (.l 0x0)) (.b (.l 0x3fff01fffff0003f8f1e3c78f1e3c78f) (.l 0x0))))))))))

private def wireW (i : ℕ) : W := wGet 9 i wireArr

private def wireIdTree : IdBST :=
  (.n 0x7fffffffffe03fc68d1a3468d1a346 151 (.n 0xfffc000fffffc183060c183060c1 75 (.n 0x1ffffffffff83060c183060c183 37 (.n 0x3f8001fc03060c183060c1830 18 (.n 0x1fc00000000000000000 9 (.n 0x810204081020408 4 (.n 0x204081020408102 2 (.n 0x102040810204081 1 (.n 0x0 0 .e .e) .e) (.n 0x408102040810204 3 .e .e)) (.n 0x4081020408102040 7 (.n 0x2040810204081020 6 (.n 0x1020408102040810 5 .e .e) .e) (.n 0x3f8000000000000000 8 .e .e))) (.n 0x7f0003f8000000000000000 14 (.n 0xfffff8912244891224489 12 (.n 0xfffff8102040810204081 11 (.n 0xfe0000000000000000000 10 .e .e) .e) (.n 0x7f000000000000000000000 13 .e .e)) (.n 0x3f80000000000000000000000 16 (.n 0x7ffffff8102040810204081 15 .e .e) (.n 0x3f8001fc00000000000000000 17 .e .e)))) (.n 0x1fc000000000000000000000000 28 (.n 0x3f80fffc03060c183060c1830 23 (.n 0x3f8001fc070e1c3870e1c3870 21 (.n 0x3f8001fc03870e1c3870e1c38 20 (.n 0x3f8001fc03468d1a3468d1a34 19 .e .e) .e) (.n 0x3f8001fffb060c183060c1830 22 .e .e)) (.n 0x3fff01fc03060c183060c1830 26 (.n 0x3f80fffffb162c58b162c58b1 25 (.n 0x3f80fffff8102040810204081 24 .e .e) .e) (.n 0x3fff01fffb060c183060c1830 27 .e .e))) (.n 0x1fffff0003f8204081020408102 33 (.n 0x1fffff000000204081020408102 31 (.n 0x1fff8001fc03060c183060c1830 30 (.n 0x1fc000fffff8102040810204081 29 .e .e) .e) (.n 0x1fffff00000060c183060c18306 32 .e .e)) (.n 0x1fffff01fc03264c993264c9932 35 (.n 0x1fffff01fc00204081020408102 34 .e .e) (.n 0x1ffffffe0000204081020408102 36 .e .e))))) (.n 0xfe03f8001fc01c3870e1c3870e1c 56 (.n 0xfe0000001fc01c3870e1c3870e1c 47 (.n 0xfe00000000001c3870e1c3870e1c 42 (.n 0xfe00000000000810204081020408 40 (.n 0xfe00000000000408102040810204 39 (.n 0xfe00000000000000000000000000 38 .e .e) .e) (.n 0xfe00000000001020408102040810 41 .e .e)) (.n 0xfe00000000003c78f1e3c78f1e3c 45 (.n 0xfe00000000001e3c78f1e3c78f1e 44 (.n 0xfe00000000001d3a74e9d3a74e9d 43 .e .e) .e) (.n 0xfe000000003f9c3870e1c3870e1c 46 .e .e))) (.n 0xfe00000fffff9d3a74e9d3a74e9d 52 (.n 0xfe00000fffff8102040810204081 50 (.n 0xfe00000fe0001c3870e1c3870e1c 49 (.n 0xfe00000fe0000000000000000000 48 .e .e) .e) (.n 0xfe00000fffff8912244891224489 51 .e .e)) (.n 0xfe0007f0003f9c3870e1c3870e1c 54 (.n 0xfe0007f000001c3870e1c3870e1c 53 .e .e) (.n 0xfe03f80000001c3870e1c3870e1c 55 .e .e)))) (.n 0xfffc000000000000000000000000 66 (.n 0xfe03f8001fffbc78f1e3c78f1e3c 61 (.n 0xfe03f8001fc03870e1c3870e1c38 59 (.n 0xfe03f8001fc03468d1a3468d1a34 58 (.n 0xfe03f8001fc03060c183060c1830 57 .e .e) .e) (.n 0xfe03f8001fc03c78f1e3c78f1e3c 60 .e .e)) (.n 0xfe03f80fffffbd7af5ebd7af5ebd 64 (.n 0xfe03f80fffc03c78f1e3c78f1e3c 63 (.n 0xfe03f80fffc03060c183060c1830 62 .e .e) .e) (.n 0xfe03fff01fc03c78f1e3c78f1e3c 65 .e .e))) (.n 0xfffc000fe00060c183060c183060 71 (.n 0xfffc000fe0004081020408102040 69 (.n 0xfffc000fe0000000000000000000 68 (.n 0xfffc000000001c3870e1c3870e1c 67 .e .e) .e) (.n 0xfffc000fe0005cb972e5cb972e5c 70 .e .e)) (.n 0xfffc000fffc04081020408102040 73 (.n 0xfffc000fe03fc081020408102040 72 .e .e) (.n 0xfffc000fffff8102040810204081 74 .e .e)))))) (.n 0x7f01fffff01fff860c183060c18306 113 (.n 0x7f00000000003f8e1c3870e1c3870e 94 (.n 0xfffffff00000060c183060c18306 85 (.n 0xfffff80fe0004081020408102040 80 (.n 0xfffff8001fc03060c183060c1830 78 (.n 0xfffc07ffe03fc081020408102040 77 (.n 0xfffc07ffe0004081020408102040 76 .e .e) .e) (.n 0xfffff8001fc03c78f1e3c78f1e3c 79 .e .e)) (.n 0xfffff80fffc07cf9f3e7cf9f3e7c 83 (.n 0xfffff80fffc070e1c3870e1c3870 82 (.n 0xfffff80fffc04081020408102040 81 .e .e) .e) (.n 0xfffffff000000204081020408102 84 .e .e))) (.n 0xffffffffffff9f3e7cf9f3e7cf9f 90 (.n 0xffffffffe0000204081020408102 88 (.n 0xfffffff01fc03e7cf9f3e7cf9f3e 87 (.n 0xfffffff000001e3c78f1e3c78f1e 86 .e .e) .e) (.n 0xffffffffe00042850a142850a142 89 .e .e)) (.n 0x7f00000000003f8000000000000000 92 (.n 0x7f0000000000000000000000000000 91 .e .e) (.n 0x7f00000000003f860c183060c18306 93 .e .e)))) (.n 0x7f0003f8001fffb66cd9b366cd9b36 104 (.n 0x7f0000000fffff870e1c3870e1c387 99 (.n 0x7f0000000fe03f860c183060c18306 97 (.n 0x7f000000001fff860c183060c18306 96 (.n 0x7f00000000003f962c58b162c58b16 95 .e .e) .e) (.n 0x7f0000000fffff8102040810204081 98 .e .e)) (.n 0x7f0003f800003f860c183060c18306 102 (.n 0x7f0003f80000000000000000000000 101 (.n 0x7f000007f0003f860c183060c18306 100 .e .e) .e) (.n 0x7f0003f8001fc03060c183060c1830 103 .e .e))) (.n 0x7f01fff8001fc03060c183060c1830 109 (.n 0x7f01fc0000003f860c183060c18306 107 (.n 0x7f01fc000000000000000000000000 106 (.n 0x7f0003f80fffff8102040810204081 105 .e .e) .e) (.n 0x7f01fc000fffff8102040810204081 108 .e .e)) (.n 0x7f01fffff0003f8204081020408102 111 (.n 0x7f01fffff000000204081020408102 110 .e .e) (.n 0x7f01fffff0003f860c183060c18306 112 .e .e))))) (.n 0x7ffe03f800003f9e3c78f1e3c78f1e 132 (.n 0x7ffe000000003f9c3870e1c3870e1c 123 (.n 0x7ffe00000000001c3870e1c3870e1c 118 (.n 0x7f01ffffffffff870e1c3870e1c387 116 (.n 0x7f01ffffffe03f860c183060c18306 115 (.n 0x7f01fffff01fffb66cd9b366cd9b36 114 .e .e) .e) (.n 0x7ffe00000000000000000000000000 117 .e .e)) (.n 0x7ffe000000003f8e1c3870e1c3870e 121 (.n 0x7ffe000000003f860c183060c18306 120 (.n 0x7ffe000000003f8000000000000000 119 .e .e) .e) (.n 0x7ffe000000003f962c58b162c58b16 122 .e .e))) (.n 0x7ffe00000fffff8102040810204081 128 (.n 0x7ffe00000fe03f860c183060c18306 126 (.n 0x7ffe0000001fff9e3c78f1e3c78f1e 125 (.n 0x7ffe000000003f9e3c78f1e3c78f1e 124 .e .e) .e) (.n 0x7ffe00000fe03f9e3c78f1e3c78f1e 127 .e .e)) (.n 0x7ffe0007f0003f9e3c78f1e3c78f1e 130 (.n 0x7ffe00000fffff9f3e7cf9f3e7cf9f 129 .e .e) (.n 0x7ffe03f80000001c3870e1c3870e1c 131 .e .e)))) (.n 0x7ffffc000fe03fdebd7af5ebd7af5e 142 (.n 0x7ffffc000000001c3870e1c3870e1c 137 (.n 0x7ffe03f8001fffbe7cf9f3e7cf9f3e 135 (.n 0x7ffe03f8001fc03c78f1e3c78f1e3c 134 (.n 0x7ffe03f8001fc03060c183060c1830 133 .e .e) .e) (.n 0x7ffffc000000000000000000000000 136 .e .e)) (.n 0x7ffffc000fe0004081020408102040 140 (.n 0x7ffffc0000003f9e3c78f1e3c78f1e 139 (.n 0x7ffffc0000003f860c183060c18306 138 .e .e) .e) (.n 0x7ffffc000fe03fc68d1a3468d1a346 141 .e .e))) (.n 0x7ffffffff0003f860c183060c18306 147 (.n 0x7ffffffff000000204081020408102 145 (.n 0x7ffffff80fe0004081020408102040 144 (.n 0x7ffffc000fffff8102040810204081 143 .e .e) .e) (.n 0x7ffffffff0003f8204081020408102 146 .e .e)) (.n 0x7ffffffff01fffbe7cf9f3e7cf9f3e 149 (.n 0x7ffffffff0003f9e3c78f1e3c78f1e 148 .e .e) (.n 0x7fffffffffe03f860c183060c18306 150 .e .e))))))) (.n 0x3fff000007f0000060c183060c183060 227 (.n 0x3f80fe0007f000001c3870e1c3870e1c 189 (.n 0x3f800003ffffffff8912244891224489 170 (.n 0x3f80000007f0003f8912244891224489 161 (.n 0x3f800000000fffff8102040810204081 156 (.n 0x3f80000000001fc00000000000000000 154 (.n 0x3f800000000000000000000000000000 153 (.n 0x7fffffffffffff9f3e7cf9f3e7cf9f 152 .e .e) .e) (.n 0x3f800000000fe0000000000000000000 155 .e .e)) (.n 0x3f80000007f000000d1a3468d1a3468d 159 (.n 0x3f80000007f000000912244891224489 158 (.n 0x3f80000007f000000000000000000000 157 .e .e) .e) (.n 0x3f80000007f00000193264c993264c99 160 .e .e))) (.n 0x3f800003f8001fc03060c183060c1830 166 (.n 0x3f80000007ffffff8102040810204081 164 (.n 0x3f80000007ffe0000912244891224489 163 (.n 0x3f80000007f01fc00912244891224489 162 .e .e) .e) (.n 0x3f80000007ffffff8912244891224489 165 .e .e)) (.n 0x3f800003fff000000912244891224489 168 (.n 0x3f800003f80fffc03060c183060c1830 167 .e .e) (.n 0x3f800003fff01fc03972e5cb972e5cb9 169 .e .e)))) (.n 0x3f80fe00000000001c3870e1c3870e1c 180 (.n 0x3f8001fffff000000b162c58b162c58b 175 (.n 0x3f8001fc07ffffff8912244891224489 173 (.n 0x3f8001fc07f000000912244891224489 172 (.n 0x3f800003ffffffffb972e5cb972e5cb9 171 .e .e) .e) (.n 0x3f8001fffff000000204081020408102 174 .e .e)) (.n 0x3f8001ffffffffff8b162c58b162c58b 178 (.n 0x3f8001ffffffe0000204081020408102 177 (.n 0x3f8001fffff01fc00204081020408102 176 .e .e) .e) (.n 0x3f80fe00000000000000000000000000 179 .e .e))) (.n 0x3f80fe0007f000000000000000000000 185 (.n 0x3f80fe00000fe0001c3870e1c3870e1c 183 (.n 0x3f80fe00000fe0000000000000000000 182 (.n 0x3f80fe0000001fc01c3870e1c3870e1c 181 .e .e) .e) (.n 0x3f80fe00000fffff8102040810204081 184 .e .e)) (.n 0x3f80fe0007f000000d1a3468d1a3468d 187 (.n 0x3f80fe0007f000000912244891224489 186 .e .e) (.n 0x3f80fe0007f00000193264c993264c99 188 .e .e))))) (.n 0x3f80fffc07ffe0005dbb76eddbb76edd 208 (.n 0x3f80fe03f8001fc03c78f1e3c78f1e3c 199 (.n 0x3f80fe0007ffe0001d3a74e9d3a74e9d 194 (.n 0x3f80fe0007f01fc01d3a74e9d3a74e9d 192 (.n 0x3f80fe0007f0003f9d3a74e9d3a74e9d 191 (.n 0x3f80fe0007f000001d3a74e9d3a74e9d 190 .e .e) .e) (.n 0x3f80fe0007ffe0000912244891224489 193 .e .e)) (.n 0x3f80fe0007ffffff9d3a74e9d3a74e9d 197 (.n 0x3f80fe0007ffffff8912244891224489 196 (.n 0x3f80fe0007ffffff8102040810204081 195 .e .e) .e) (.n 0x3f80fe03f8001fc03060c183060c1830 198 .e .e))) (.n 0x3f80fffc000fffc04081020408102040 204 (.n 0x3f80fe03ffffffffbd7af5ebd7af5ebd 202 (.n 0x3f80fe03fff01fc03d7af5ebd7af5ebd 201 (.n 0x3f80fe03fff000001d3a74e9d3a74e9d 200 .e .e) .e) (.n 0x3f80fffc000fe0004081020408102040 203 .e .e)) (.n 0x3f80fffc07f000001d3a74e9d3a74e9d 206 (.n 0x3f80fffc07f000000912244891224489 205 .e .e) (.n 0x3f80fffc07ffe0004993264c993264c9 207 .e .e)))) (.n 0x3fff00000000003f860c183060c18306 218 (.n 0x3f80ffffffffe0000204081020408102 213 (.n 0x3f80fffffff000000204081020408102 211 (.n 0x3f80fffc07ffffffc993264c993264c9 210 (.n 0x3f80fffc07ffffff8912244891224489 209 .e .e) .e) (.n 0x3f80fffffff000001f3e7cf9f3e7cf9f 212 .e .e)) (.n 0x3fff00000000000060c183060c183060 216 (.n 0x3fff0000000000000000000000000000 215 (.n 0x3f80ffffffffffff9f3e7cf9f3e7cf9f 214 .e .e) .e) (.n 0x3fff00000000000070e1c3870e1c3870 217 .e .e))) (.n 0x3fff0000000fe00060c183060c183060 223 (.n 0x3fff000000001fc060c183060c183060 221 (.n 0x3fff00000000003fe6cd9b366cd9b366 220 (.n 0x3fff00000000003fe0c183060c183060 219 .e .e) .e) (.n 0x3fff000000001fff860c183060c18306 222 .e .e)) (.n 0x3fff0000000fffffe1c3870e1c3870e1 225 (.n 0x3fff0000000fe03f860c183060c18306 224 .e .e) (.n 0x3fff000007f000000912244891224489 226 .e .e)))))) (.n 0x3ffffe000000003f9e3c78f1e3c78f1e 265 (.n 0x3fff0003fff01ffff0e1c3870e1c3870 246 (.n 0x3fff0003f8001fc060c183060c183060 237 (.n 0x3fff000007ffffff8f1e3c78f1e3c78f 232 (.n 0x3fff000007f0003fe0c183060c183060 230 (.n 0x3fff000007f0003f8f1e3c78f1e3c78f 229 (.n 0x3fff000007f0000069d3a74e9d3a74e9 228 .e .e) .e) (.n 0x3fff000007ffffff8912244891224489 231 .e .e)) (.n 0x3fff0003f8001fc00000000000000000 235 (.n 0x3fff0003f800000060c183060c183060 234 (.n 0x3fff000007ffffffe9d3a74e9d3a74e9 233 .e .e) .e) (.n 0x3fff0003f8001fc03060c183060c1830 236 .e .e))) (.n 0x3fff0003f80ffffff1e3c78f1e3c78f1 242 (.n 0x3fff0003f8001ffff6eddbb76eddbb76 240 (.n 0x3fff0003f8001ffff0e1c3870e1c3870 239 (.n 0x3fff0003f8001fc070e1c3870e1c3870 238 .e .e) .e) (.n 0x3fff0003f80fffc070e1c3870e1c3870 241 .e .e)) (.n 0x3fff0003fff01fc070e1c3870e1c3870 244 (.n 0x3fff0003fff000000912244891224489 243 .e .e) (.n 0x3fff0003fff01fc079f3e7cf9f3e7cf9 245 .e .e)))) (.n 0x3fff01fffff0003fe6cd9b366cd9b366 256 (.n 0x3fff01fc07ffffff8912244891224489 251 (.n 0x3fff01fc0000000060c183060c183060 249 (.n 0x3fff0003fffffffff9f3e7cf9f3e7cf9 248 (.n 0x3fff0003ffffffff8912244891224489 247 .e .e) .e) (.n 0x3fff01fc07f000000912244891224489 250 .e .e)) (.n 0x3fff01fffff0003f860c183060c18306 254 (.n 0x3fff01fffff0000062c58b162c58b162 253 (.n 0x3fff01fff8001fc070e1c3870e1c3870 252 .e .e) .e) (.n 0x3fff01fffff0003f8f1e3c78f1e3c78f 255 .e .e))) (.n 0x3fff01ffffffffff8f1e3c78f1e3c78f 261 (.n 0x3fff01fffff01ffff6eddbb76eddbb76 259 (.n 0x3fff01fffff01fff860c183060c18306 258 (.n 0x3fff01fffff01fc072e5cb972e5cb972 257 .e .e) .e) (.n 0x3fff01ffffffe03f860c183060c18306 260 .e .e)) (.n 0x3ffffe00000000007cf9f3e7cf9f3e7c 263 (.n 0x3ffffe000000000060c183060c183060 262 .e .e) (.n 0x3ffffe000000003f860c183060c18306 264 .e .e))))) (.n 0x3ffffffc000fffffe1c3870e1c3870e1 284 (.n 0x3ffffe03f8001fc07cf9f3e7cf9f3e7c 275 (.n 0x3ffffe0007f000007dfbf7efdfbf7efd 270 (.n 0x3ffffe0007f000000912244891224489 268 (.n 0x3ffffe00000fe03f860c183060c18306 267 (.n 0x3ffffe000000003ffefdfbf7efdfbf7e 266 .e .e) .e) (.n 0x3ffffe0007f000001d3a74e9d3a74e9d 269 .e .e)) (.n 0x3ffffe0007ffffff9f3e7cf9f3e7cf9f 273 (.n 0x3ffffe0007ffffff8912244891224489 272 (.n 0x3ffffe0007f0003f9f3e7cf9f3e7cf9f 271 .e .e) .e) (.n 0x3ffffe03f8001fc070e1c3870e1c3870 274 .e .e))) (.n 0x3ffffffc000fe03fe0c183060c183060 280 (.n 0x3ffffffc000fe00060c183060c183060 278 (.n 0x3ffffffc000fe0004081020408102040 277 (.n 0x3ffffffc000fe0000000000000000000 276 .e .e) .e) (.n 0x3ffffffc000fe0007cf9f3e7cf9f3e7c 279 .e .e)) (.n 0x3ffffffc000fe03ffefdfbf7efdfbf7e 282 (.n 0x3ffffffc000fe03fe6cd9b366cd9b366 281 .e .e) (.n 0x3ffffffc000fffc060c183060c183060 283 .e .e)))) (.n 0x3ffffffff80fffc060c183060c183060 294 (.n 0x3ffffffc07ffe03fe0c183060c183060 289 (.n 0x3ffffffc07ffe00069d3a74e9d3a74e9 287 (.n 0x3ffffffc07ffe00060c183060c183060 286 (.n 0x3ffffffc07f000000912244891224489 285 .e .e) .e) (.n 0x3ffffffc07ffe0007dfbf7efdfbf7efd 288 .e .e)) (.n 0x3ffffffff80fe00060c183060c183060 292 (.n 0x3ffffffc07ffffffe9d3a74e9d3a74e9 291 (.n 0x3ffffffc07ffffff8912244891224489 290 .e .e) .e) (.n 0x3ffffffff80fffc04081020408102040 293 .e .e))) (.n 0x3fffffffffffe00062c58b162c58b162 299 (.n 0x3ffffffffff0003f860c183060c18306 297 (.n 0x3ffffffff80fffc07cf9f3e7cf9f3e7c 296 (.n 0x3ffffffff80fffc070e1c3870e1c3870 295 .e .e) .e) (.n 0x3ffffffffff0003f9f3e7cf9f3e7cf9f 298 .e .e)) (.n 0x3fffffffffffe03fe6cd9b366cd9b366 301 (.n 0x3fffffffffffe03f860c183060c18306 300 .e .e) (.n 0x3fffffffffffffff9f3e7cf9f3e7cf9f 302 .e .e))))))))

private def encode : List ℕ → ℕ
  | [] => 0
  | x :: xs => (x + 1) + 512 * encode xs

private def decode : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, c =>
    if c == 0 then []
    else ((c % 512) - 1) :: decode fuel (c / 512)

private theorem decode_encode : ∀ (fuel : ℕ) (xs : List ℕ),
    xs.length ≤ fuel → (∀ x ∈ xs, x + 1 < 512) → decode fuel (encode xs) = xs := by
  intro fuel
  induction fuel with
  | zero => intro xs hl _; cases xs with | nil => rfl | cons => simp at hl
  | succ fuel ih =>
    intro xs hl hb
    cases xs with
    | nil => simp [encode, decode]
    | cons x xs =>
      have hx : x + 1 < 512 := hb x (by simp)
      have hne : (x + 1) + 512 * encode xs ≠ 0 := by omega
      have hmod : ((x + 1) + 512 * encode xs) % 512 = x + 1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      have hdiv : ((x + 1) + 512 * encode xs) / 512 = encode xs := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 512), Nat.div_eq_of_lt hx, Nat.zero_add]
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
    decide (wid + 1 < 512) &&
    let nxt := sortNat (wid :: keptIds)
    decide (nxt.length ≤ 11) &&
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
  let ids := decode 11 code
  let ws := ids.map wireW
  strictSorted ws &&
  !(ws == [goal]) &&
  ids.all (fun i => decide (i + 1 < 512)) &&
  (pairs ids).all (fun (aId, bId, rIds) => checkPair tbl rem aId bId rIds)

private def dead_0 : BST :=
  .e
private def dead_1 : BST :=
  .e
private def dead_2 : BST :=
  (.n 0x4a18a94 (.n 0x4a14c97 (.n 0x4a14c94 (.n 0x4a14c93 .e .e) .e) (.n 0x4a18a71 (.n 0x4a18871 .e .e) .e)) (.n 0x4a24671 (.n 0x4a22271 (.n 0x4a1a471 .e .e) .e) (.n 0x4b650a6 (.n 0x4aa50a6 .e .e) .e)))
private def dead_3_c0 : BST :=
  (.n 0x9427ce234 (.n 0x8aa98e213 (.n 0x77a992e46 (.n 0x6cb152853 (.n 0x6ca992853 (.n 0x4a18a71 (.n 0x4a14c94 .e .e) .e) (.n 0x6cb14e253 (.n 0x6ca992e53 .e .e) .e)) (.n 0x77a992846 (.n 0x77a98e245 (.n 0x6cb48e253 .e .e) .e) (.n 0x77a992853 .e .e))) (.n 0x833dc8c2b (.n 0x77b152846 (.n 0x77b14e253 (.n 0x77b14e246 .e .e) .e) (.n 0x833bc9c2b (.n 0x77b48e246 .e .e) .e)) (.n 0x89a992846 (.n 0x83b14e253 (.n 0x83a992853 .e .e) .e) (.n 0x89b14e246 .e .e)))) (.n 0x8bb48e213 (.n 0x8bb10e213 (.n 0x8ba99283a (.n 0x8ba992813 (.n 0x8ba992613 .e .e) .e) (.n 0x8ba992e13 (.n 0x8ba992853 .e .e) .e)) (.n 0x8bb14e253 (.n 0x8bb14e23a (.n 0x8bb14e213 .e .e) .e) (.n 0x8bb152813 .e .e))) (.n 0x914185613 (.n 0x8bc18561c (.n 0x8bbbd8a71 (.n 0x8bbbd4c94 .e .e) .e) (.n 0x8bc44e213 .e .e)) (.n 0x93a98e22b (.n 0x93298e22b (.n 0x91c5ce213 .e .e) .e) (.n 0x9427ce233 .e .e))))) (.n 0x94298f271 (.n 0x94298e227 (.n 0x9427d2833 (.n 0x9427d2071 (.n 0x9427d0271 (.n 0x9427ce24b .e .e) .e) (.n 0x9427d280c (.n 0x9427d260c .e .e) .e)) (.n 0x94298bc56 (.n 0x94298bc55 (.n 0x9427d2e0c .e .e) .e) (.n 0x94298bc59 .e .e))) (.n 0x94298e255 (.n 0x94298e231 (.n 0x94298e229 (.n 0x94298e228 .e .e) .e) (.n 0x94298e243 (.n 0x94298e233 .e .e) .e)) (.n 0x94298f220 (.n 0x94298f020 (.n 0x94298ec71 .e .e) .e) (.n 0x94298f255 .e .e)))) (.n 0x942992853 (.n 0x942992813 (.n 0x942991620 (.n 0x942991271 (.n 0x94298fe20 .e .e) .e) (.n 0x94299280c (.n 0x94299245e .e .e) .e)) (.n 0x94299282b (.n 0x942992827 (.n 0x942992820 .e .e) .e) (.n 0x942992846 .e .e))) (.n 0x942993095 (.n 0x942992871 (.n 0x94299285e (.n 0x942992855 .e .e) .e) (.n 0x942992879 .e .e)) (.n 0x942dd4c71 (.n 0x942d14c71 (.n 0x942993e94 .e .e) .e) (.n 0x942e53e71 .e .e))))))
private def dead_3_c1 : BST :=
  (.n 0x94338e20c (.n 0x94314e220 (.n 0x94310bc20 (.n 0x942ed280c (.n 0x942ece233 (.n 0x942ece20c .e .e) .e) (.n 0x94308e20c (.n 0x942ed4c71 .e .e) .e)) (.n 0x94314e20c (.n 0x94314bc55 (.n 0x94314bc20 .e .e) .e) (.n 0x94314e213 .e .e))) (.n 0x94314e25e (.n 0x94314e233 (.n 0x94314e22b (.n 0x94314e227 .e .e) .e) (.n 0x94314e253 (.n 0x94314e246 .e .e) .e)) (.n 0x943154c71 (.n 0x943153e71 (.n 0x94314f220 .e .e) .e) (.n 0x943157671 .e .e)))) (.n 0x94434e20c (.n 0x943658a71 (.n 0x943514c5e (.n 0x9434d8c71 (.n 0x94348bc20 .e .e) .e) (.n 0x943654c94 (.n 0x943594c5e .e .e) .e)) (.n 0x944254c20 (.n 0x943bd8a71 (.n 0x943bd4c94 .e .e) .e) (.n 0x944314c20 .e .e))) (.n 0x944918c71 (.n 0x9445d8a71 (.n 0x9445d4c94 (.n 0x94444bc20 .e .e) .e) (.n 0x94478e20c .e .e)) (.n 0x96c5d4c13 (.n 0x954a13e0c (.n 0x9545d4c13 .e .e) .e) (.n 0x974a14c95 .e .e)))))
private def dead_3 : BST :=
  (.n 0x942e8e20c dead_3_c0 dead_3_c1)
private def dead_4_c0 : BST :=
  (.n 0xd9532508c13 (.n 0xd953178aa53 (.n 0x94298f220 (.n 0x8bb14e213 (.n 0x77a992846 (.n 0x6cb14e253 (.n 0x6ca992853 .e .e) .e) (.n 0x8ba992813 (.n 0x77b14e246 .e .e) .e)) (.n 0x94298bc55 (.n 0x9427d280c (.n 0x9427ce233 .e .e) .e) (.n 0x94298e227 .e .e))) (.n 0xd94f9c4a64b (.n 0xd94f9c4983f (.n 0x94314bc20 (.n 0x942ece20c .e .e) .e) (.n 0xd94f9c4a634 (.n 0xd94f9c4a633 .e .e) .e)) (.n 0xd94fa5c9813 (.n 0xd94fa50a633 (.n 0xd94fa50a60c .e .e) .e) (.n 0xd94fa5ca60c .e .e)))) (.n 0xd9531c4a629 (.n 0xd9531c48c3f (.n 0xd953178b44f (.n 0xd953178b253 (.n 0xd953178ac53 .e .e) .e) (.n 0xd9531c48c3a (.n 0xd9531c48a13 .e .e) .e)) (.n 0xd9531c4a627 (.n 0xd9531c4a42b (.n 0xd9531c49e46 .e .e) .e) (.n 0xd9531c4a628 .e .e))) (.n 0xd9531e4a620 (.n 0xd9531c4a643 (.n 0xd9531c4a633 (.n 0xd9531c4a631 .e .e) .e) (.n 0xd9531c4aa53 .e .e)) (.n 0xd9531fca620 (.n 0xd9531e4e253 (.n 0xd9531e4aa53 .e .e) .e) (.n 0xd95322ca620 .e .e))))) (.n 0xd9629c48c13 (.n 0xd953250f253 (.n 0xd953250a62b (.n 0xd953250a613 (.n 0xd953250a60c (.n 0xd9532508c3a .e .e) .e) (.n 0xd953250a627 (.n 0xd953250a620 .e .e) .e)) (.n 0xd953250bc53 (.n 0xd953250aa53 (.n 0xd953250a646 .e .e) .e) (.n 0xd953250e253 .e .e))) (.n 0xd95da50a60c (.n 0xd95327d2853 (.n 0xd9532612a53 (.n 0xd95325c8c13 .e .e) .e) (.n 0xd95d9c4a633 (.n 0xd95d9c4a60c .e .e) .e)) (.n 0xd962978a620 (.n 0xd9611c4a60c (.n 0xd95da98e253 .e .e) .e) (.n 0xd962978aa53 .e .e)))) (.n 0xd962a508c13 (.n 0xd9629c4a62b (.n 0xd9629c4a613 (.n 0xd9629c4a60c (.n 0xd9629c48c3a .e .e) .e) (.n 0xd9629c4a627 (.n 0xd9629c4a620 .e .e) .e)) (.n 0xd9629c4bc53 (.n 0xd9629c4a646 (.n 0xd9629c4a633 .e .e) .e) (.n 0xd9629e4a620 .e .e))) (.n 0xd969178a620 (.n 0xd962aece253 (.n 0xd962a98e253 (.n 0xd962a7ce253 .e .e) .e) (.n 0xd9671c4a60c .e .e)) (.n 0xd969b18e253 (.n 0xd9691c48c13 (.n 0xd969178b413 .e .e) .e) (.n 0xec531c48c2b .e .e))))))
private def dead_4_c1 : BST :=
  (.n 0xef531c4a22b (.n 0xef531c48c2b (.n 0xef529c48c2b (.n 0xef4f9c4a633 (.n 0xef4f9c48c33 (.n 0xef4f9c48a0c (.n 0xee531c48c2b .e .e) .e) (.n 0xef4f9c49646 (.n 0xef4f9c48c34 .e .e) .e)) (.n 0xef4fa50a60c (.n 0xef4fa508c33 (.n 0xef4fa508c0c .e .e) .e) (.n 0xef4fa5c8c0c .e .e))) (.n 0xef531c08c2b (.n 0xef53178aa53 (.n 0xef53178aa46 (.n 0xef531788a20 .e .e) .e) (.n 0xef53178b246 (.n 0xef53178ac46 .e .e) .e)) (.n 0xef531c48c29 (.n 0xef531c48c28 (.n 0xef531c48c27 .e .e) .e) (.n 0xef531c48c2a .e .e)))) (.n 0xef531c48c38 (.n 0xef531c48c31 (.n 0xef531c48c2e (.n 0xef531c48c2d (.n 0xef531c48c2c .e .e) .e) (.n 0xef531c48c30 (.n 0xef531c48c2f .e .e) .e)) (.n 0xef531c48c36 (.n 0xef531c48c33 (.n 0xef531c48c32 .e .e) .e) (.n 0xef531c48c37 .e .e))) (.n 0xef531c4902b (.n 0xef531c48c43 (.n 0xef531c48c41 (.n 0xef531c48c3a .e .e) .e) (.n 0xef531c48c44 .e .e)) (.n 0xef531c49a2b (.n 0xef531c4942b (.n 0xef531c4922b .e .e) .e) (.n 0xef531c49c2b .e .e))))) (.n 0xef532508c27 (.n 0xef531e4e246 (.n 0xef531d08c2b (.n 0xef531c4b046 (.n 0xef531c4aa46 (.n 0xef531c4a627 .e .e) .e) (.n 0xef531c88c2b (.n 0xef531c4b646 .e .e) .e)) (.n 0xef531e4a620 (.n 0xef531e48c20 (.n 0xef531dce246 .e .e) .e) (.n 0xef531e4aa46 .e .e))) (.n 0xef53234e22b (.n 0xef53210e246 (.n 0xef53208e246 (.n 0xef531fc8c20 .e .e) .e) (.n 0xef5322c8c20 (.n 0xef53220e246 .e .e) .e)) (.n 0xef532508c13 (.n 0xef532508c0c (.n 0xef53244e22b .e .e) .e) (.n 0xef532508c20 .e .e)))) (.n 0xef5327d2846 (.n 0xef53254e246 (.n 0xef53250bc46 (.n 0xef53250aa46 (.n 0xef532508c2b .e .e) .e) (.n 0xef53250f246 (.n 0xef53250e246 .e .e) .e)) (.n 0xef532612a46 (.n 0xef53258e246 (.n 0xef53254ea46 .e .e) .e) (.n 0xef53264e246 .e .e))) (.n 0xef5d9c48c0c (.n 0xef5aa98e246 (.n 0xef571c48c2b (.n 0xef559c48c2b .e .e) .e) (.n 0xef5b298e246 .e .e)) (.n 0xef5da508c0c (.n 0xef5d9c4a60c (.n 0xef5d9c48c33 .e .e) .e) (.n 0xef5da98e246 .e .e))))))
private def dead_4_c2 : BST :=
  (.n 0x1074f9c4a633 (.n 0xef691788c20 (.n 0xef629e48c20 (.n 0xef629c48c20 (.n 0xef62978aa46 (.n 0xef62978a620 (.n 0xef629788c20 .e .e) .e) (.n 0xef629c48c13 (.n 0xef629c48c0c .e .e) .e)) (.n 0xef629c48c33 (.n 0xef629c48c2b (.n 0xef629c48c27 .e .e) .e) (.n 0xef629c4bc46 .e .e))) (.n 0xef65298e246 (.n 0xef62aece246 (.n 0xef62a98e246 (.n 0xef62a7ce246 .e .e) .e) (.n 0xef632cce246 (.n 0xef63298e246 .e .e) .e)) (.n 0xef66a98e22b (.n 0xef66298e22b (.n 0xef65a98e246 .e .e) .e) (.n 0xef671c48c0c .e .e)))) (.n 0xf7531c48c2b (.n 0xef741c48c2b (.n 0xef6ba98e246 (.n 0xef6aa98e246 (.n 0xef69b18e246 .e .e) .e) (.n 0xef6cb14e246 (.n 0xef6ca992846 .e .e) .e)) (.n 0xf2531c48c2b (.n 0xf0531c48c2b (.n 0xef75318e246 .e .e) .e) (.n 0xf5531c48c2b .e .e))) (.n 0x10377a988c2b (.n 0xff77a988c2b (.n 0xfd531c48c2b (.n 0xf8779c48c2b .e .e) .e) (.n 0x10177a992a46 .e .e)) (.n 0x106739185613 (.n 0x1066c9385613 (.n 0x1066c918561c .e .e) .e) (.n 0x10677918560f .e .e))))) (.n 0x116531c45613 (.n 0x11077a98e246 (.n 0x107531e4a620 (.n 0x107531c48c3a (.n 0x10753178aa53 (.n 0x1074fa50a60c .e .e) .e) (.n 0x107531c4a62b (.n 0x107531c4a627 .e .e) .e)) (.n 0x10762978a620 (.n 0x1075d9c4a60c (.n 0x107532508c13 .e .e) .e) (.n 0x107629c48c13 .e .e))) (.n 0x113531c48c2b (.n 0x1134fa508c0c (.n 0x1134f9c48c33 (.n 0x11277a98e246 .e .e) .e) (.n 0x113531c48c27 (.n 0x11353178aa46 .e .e) .e)) (.n 0x1135d9c48c0c (.n 0x113531e48c20 (.n 0x113531c48c3a .e .e) .e) (.n 0x113629788c20 .e .e)))) (.n 0x1174fa50740c (.n 0x1174fa04e213 (.n 0x1174f9c47433 (.n 0x1174f9c46813 (.n 0x1174f9c46613 .e .e) .e) (.n 0x1174f9c4a633 (.n 0x1174f9c49613 .e .e) .e)) (.n 0x1174fa50260c (.n 0x1174fa4c260c (.n 0x1174fa40e213 .e .e) .e) (.n 0x1174fa506613 .e .e))) (.n 0x11753178aa13 (.n 0x117529c45613 (.n 0x1174fa5c260c (.n 0x1174fa50a60c .e .e) .e) (.n 0x117529f44013 .e .e)) (.n 0x11753178ac13 (.n 0x11753178aa53 (.n 0x11753178aa3a .e .e) .e) (.n 0x11753178b213 .e .e))))))
private def dead_4_c3 : BST :=
  (.n 0x117531e4a620 (.n 0x117531c47013 (.n 0x117531c4561c (.n 0x117531c45613 (.n 0x117531c45213 (.n 0x117531c45013 (.n 0x117531c44e13 .e .e) .e) (.n 0x117531c45612 (.n 0x117531c45413 .e .e) .e)) (.n 0x117531c45618 (.n 0x117531c45617 (.n 0x117531c45616 .e .e) .e) (.n 0x117531c4561b .e .e))) (.n 0x117531c46213 (.n 0x117531c45a13 (.n 0x117531c45813 (.n 0x117531c4561f .e .e) .e) (.n 0x117531c46013 (.n 0x117531c45e13 .e .e) .e)) (.n 0x117531c46c13 (.n 0x117531c46613 (.n 0x117531c46413 .e .e) .e) (.n 0x117531c46e13 .e .e)))) (.n 0x117531c4b613 (.n 0x117531c4a627 (.n 0x117531c48613 (.n 0x117531c4742b (.n 0x117531c47427 .e .e) .e) (.n 0x117531c48c3a (.n 0x117531c48813 .e .e) .e)) (.n 0x117531c4aa13 (.n 0x117531c4a635 (.n 0x117531c4a62a .e .e) .e) (.n 0x117531c4ae53 .e .e))) (.n 0x117531d8e213 (.n 0x117531c85613 (.n 0x117531c4dc2b (.n 0x117531c4d02b .e .e) .e) (.n 0x117531d05613 .e .e)) (.n 0x117531e44013 (.n 0x117531e04013 (.n 0x117531dce213 .e .e) .e) (.n 0x117531e47420 .e .e))))) (.n 0x11753250f213 (.n 0x11753228e213 (.n 0x117531f44413 (.n 0x117531ec4013 (.n 0x117531e4e213 (.n 0x117531e4aa13 .e .e) .e) (.n 0x117531f44017 (.n 0x117531eca620 .e .e) .e)) (.n 0x11753208e213 (.n 0x117531fc4013 (.n 0x117531f4e253 .e .e) .e) (.n 0x11753224e213 .e .e))) (.n 0x117532505613 (.n 0x11753250260c (.n 0x11753248bc13 (.n 0x1175322c4013 .e .e) .e) (.n 0x117532504e13 (.n 0x117532504013 .e .e) .e)) (.n 0x11753250bc13 (.n 0x11753250aa13 (.n 0x117532508c13 .e .e) .e) (.n 0x11753250e213 .e .e)))) (.n 0x117571c45613 (.n 0x11753264e213 (.n 0x11753254e253 (.n 0x11753254e213 (.n 0x117532544c13 .e .e) .e) (.n 0x117532612a13 (.n 0x11753254ea13 .e .e) .e)) (.n 0x11754298e22b (.n 0x11753a98e22b (.n 0x1175327d2813 .e .e) .e) (.n 0x117559c45613 .e .e))) (.n 0x1175c298e213 (.n 0x1175aa98e213 (.n 0x1175a298e213 (.n 0x117581f4360c .e .e) .e) (.n 0x1175ba98e213 .e .e)) (.n 0x1175d9c4260c (.n 0x1175d1c4260c (.n 0x1175ca7ce213 .e .e) .e) (.n 0x1175d9c46613 .e .e))))))
private def dead_4_c4 : BST :=
  (.n 0x11777a7ce233 (.n 0x117629c48c13 (.n 0x117611c4260c (.n 0x1175f9904017 (.n 0x1175da98e213 (.n 0x1175da50260c (.n 0x1175d9c4a60c .e .e) .e) (.n 0x1175e9c4a60c (.n 0x1175e9c4260c .e .e) .e)) (.n 0x1175f9c4360c (.n 0x1175f9c42610 (.n 0x1175f9c0260c .e .e) .e) (.n 0x1175fa98e253 .e .e))) (.n 0x117629c4260c (.n 0x117629787420 (.n 0x117629784013 (.n 0x117621784013 .e .e) .e) (.n 0x11762978aa13 (.n 0x11762978a620 .e .e) .e)) (.n 0x117629c45613 (.n 0x117629c44e13 (.n 0x117629c44013 .e .e) .e) (.n 0x117629c46613 .e .e)))) (.n 0x117691784013 (.n 0x117631c44c13 (.n 0x11762a7ce213 (.n 0x117629e44013 (.n 0x117629c4bc13 .e .e) .e) (.n 0x11762aece213 (.n 0x11762a98e213 .e .e) .e)) (.n 0x117632cce213 (.n 0x11763298e253 (.n 0x11763298e213 .e .e) .e) (.n 0x117671c4260c .e .e))) (.n 0x1176ba98e213 (.n 0x1176aa98e213 (.n 0x1176a298bc13 (.n 0x11769b18e213 .e .e) .e) (.n 0x1176b298bc13 .e .e)) (.n 0x117741c45613 (.n 0x1176cb14e213 (.n 0x1176ca992813 .e .e) .e) (.n 0x11775318e213 .e .e))))) (.n 0x117889784013 (.n 0x11777b14bc20 (.n 0x11777a98f220 (.n 0x11777a98e227 (.n 0x11777a98bc55 (.n 0x11777a7d280c .e .e) .e) (.n 0x11777a98e257 (.n 0x11777a98e235 .e .e) .e)) (.n 0x11777aece20c (.n 0x11777a992a71 (.n 0x11777a98fa71 .e .e) .e) (.n 0x11777afd4c71 .e .e))) (.n 0x117830ac260f (.n 0x1177fa985613 (.n 0x1177e1c45613 (.n 0x11777b194c71 .e .e) .e) (.n 0x11782a985613 (.n 0x11780a992a13 .e .e) .e)) (.n 0x117869c4260c (.n 0x117862984013 (.n 0x11784a984013 .e .e) .e) (.n 0x11788298e213 .e .e)))) (.n 0x1248bb18e213 (.n 0x11e8b9c4260c (.n 0x119531f44013 (.n 0x119531c45613 (.n 0x11789298e213 .e .e) .e) (.n 0x11c531c45613 (.n 0x1195f9904013 .e .e) .e)) (.n 0x11f5f9c4260c (.n 0x11f581f4260c (.n 0x11f531c45613 .e .e) .e) (.n 0x122531c45613 .e .e))) (.n 0x1275f978400c (.n 0x1274f9f4400c (.n 0x1274f9c4560c (.n 0x125531c45613 .e .e) .e) (.n 0x127531785620 .e .e)) (.n 0x1284f9789620 (.n 0x1284f9786820 (.n 0x1284f9786620 .e .e) .e) (.n 0x1284f978aa0c .e .e))))))
private def dead_4_c5 : BST :=
  (.n 0x128531784e20 (.n 0x1284f9e4aa0c (.n 0x1284f9c4662b (.n 0x1284f9c4620c (.n 0x1284f9c44e0c (.n 0x1284f978b20c (.n 0x1284f978ac0c .e .e) .e) (.n 0x1284f9c4520c (.n 0x1284f9c4500c .e .e) .e)) (.n 0x1284f9c46620 (.n 0x1284f9c46613 (.n 0x1284f9c4660c .e .e) .e) (.n 0x1284f9c46627 .e .e))) (.n 0x1284f9c4bc33 (.n 0x1284f9c49835 (.n 0x1284f9c48c33 (.n 0x1284f9c4860c .e .e) .e) (.n 0x1284f9c4aa0c (.n 0x1284f9c4a633 .e .e) .e)) (.n 0x1284f9e4400c (.n 0x1284f9e0400c (.n 0x1284f9d8e20c .e .e) .e) (.n 0x1284f9e46620 .e .e)))) (.n 0x1284fa50400c (.n 0x1284fa24e20c (.n 0x1284f9fc400c (.n 0x1284f9e8400c (.n 0x1284f9e4e20c .e .e) .e) (.n 0x1284fa04fa20 (.n 0x1284fa04bc20 .e .e) .e)) (.n 0x1284fa48fa0c (.n 0x1284fa48bc0c (.n 0x1284fa2c400c .e .e) .e) (.n 0x1284fa50260c .e .e))) (.n 0x1284fa50aa0c (.n 0x1284fa508c0c (.n 0x1284fa50560c (.n 0x1284fa504e0c .e .e) .e) (.n 0x1284fa50a60c .e .e)) (.n 0x1284fa50f20c (.n 0x1284fa50e20c (.n 0x1284fa50bc0c .e .e) .e) (.n 0x1284fa612a0c .e .e))))) (.n 0x128531c48c3d (.n 0x12853178aa46 (.n 0x12853178aa0c (.n 0x128531786220 (.n 0x128531785220 (.n 0x128531785020 .e .e) .e) (.n 0x128531788620 (.n 0x128531786620 .e .e) .e)) (.n 0x12853178aa27 (.n 0x12853178aa20 (.n 0x12853178aa13 .e .e) .e) (.n 0x12853178aa2b .e .e))) (.n 0x128531c45627 (.n 0x128531c44e0c (.n 0x12853178b457 (.n 0x12853178aa53 .e .e) .e) (.n 0x128531c44e20 (.n 0x128531c44e13 .e .e) .e)) (.n 0x128531c48c2b (.n 0x128531c48c2a (.n 0x128531c48c27 .e .e) .e) (.n 0x128531c48c35 .e .e)))) (.n 0x128531e48c20 (.n 0x128531d8bc20 (.n 0x128531c4ae46 (.n 0x128531c4a627 (.n 0x128531c4982b .e .e) .e) (.n 0x128531c4bc27 (.n 0x128531c4b42b .e .e) .e)) (.n 0x128531e44e20 (.n 0x128531e44013 (.n 0x128531e4400c .e .e) .e) (.n 0x128531e45620 .e .e))) (.n 0x12853238fa20 (.n 0x128531f4e246 (.n 0x128531e4bc20 (.n 0x128531e4a620 .e .e) .e) (.n 0x12853238e22b .e .e)) (.n 0x1285327cbc55 (.n 0x12853260e22b (.n 0x12853254e246 .e .e) .e) (.n 0x1285327ce227 .e .e))))))
private def dead_4_c6 : BST :=
  (.n 0x12877a7d280c (.n 0x128629784e20 (.n 0x1285d9c48c0c (.n 0x1285d9786620 (.n 0x1285ca7cbc20 (.n 0x1285a298bc20 (.n 0x1285a27ce20c .e .e) (.n 0x1285ba98bc20 .e .e)) (.n 0x1285d978400c (.n 0x1285d178400c .e .e) .e)) (.n 0x1285d9c4400c (.n 0x1285d9c4260c (.n 0x1285d978aa0c .e .e) .e) (.n 0x1285d9c4560c (.n 0x1285d9c44e0c .e .e) .e))) (.n 0x1285e178400c (.n 0x1285d9e4400c (.n 0x1285d9c4bc0c (.n 0x1285d9c4a60c .e .e) .e) (.n 0x1285da98bc20 (.n 0x1285da7ce20c .e .e) .e)) (.n 0x12861178400c (.n 0x1285fae4bc20 (.n 0x1285fa98e246 .e .e) .e) (.n 0x128629784013 (.n 0x12862978400c .e .e) .e)))) (.n 0x12869a98e22b (.n 0x12862a98bc20 (.n 0x128629788c20 (.n 0x128629786620 (.n 0x128629785620 .e .e) .e) (.n 0x12862a7cbc20 (.n 0x12862978a620 .e .e) .e)) (.n 0x12867178400c (.n 0x12863298e246 (.n 0x12862aecbc20 .e .e) .e) (.n 0x128682fce20c (.n 0x12868298e22b .e .e) .e))) (.n 0x1286ca98bc55 (.n 0x1286a2fcbc0c (.n 0x1286a27cbc0c (.n 0x12869b18bc20 .e .e) .e) (.n 0x1286ca7d280c (.n 0x1286ca7ce233 .e .e) .e)) (.n 0x1286caece20c (.n 0x1286ca98f220 (.n 0x1286ca98e227 .e .e) .e) (.n 0x12877a7ce233 (.n 0x1286cb14bc20 .e .e) .e))))) (.n 0x1288bb14bc20 (.n 0x1288ba98e227 (.n 0x12884afc400c (.n 0x12877aece20c (.n 0x12877a98e227 (.n 0x12877a98bc55 .e .e) (.n 0x12877a98f220 .e .e)) (.n 0x12884a7c400c (.n 0x12877b14bc20 .e .e) .e)) (.n 0x1288ba7ce233 (.n 0x128869f4400c (.n 0x12886978400c .e .e) .e) (.n 0x1288ba98bc55 (.n 0x1288ba7d280c .e .e) .e))) (.n 0x1288ba98f620 (.n 0x1288ba98e235 (.n 0x1288ba98e22b (.n 0x1288ba98e22a .e .e) .e) (.n 0x1288ba98f220 (.n 0x1288ba98e257 .e .e) .e)) (.n 0x1288baece20c (.n 0x1288ba992a71 (.n 0x1288ba98fa71 .e .e) .e) (.n 0x1288bafd4c71 (.n 0x1288baf4e20c .e .e) .e)))) (.n 0x12a8ba7c260c (.n 0x1288ea98fa20 (.n 0x1288d298fa20 (.n 0x1288d298e22b (.n 0x1288bb194c71 .e .e) .e) (.n 0x1288ea98e22b (.n 0x1288ea7ce235 .e .e) .e)) (.n 0x128902fce20c (.n 0x12890298e22b (.n 0x1288eb18bc20 .e .e) .e) (.n 0x12892318bc20 (.n 0x12892298e22b .e .e) .e))) (.n 0x12c942fce20c (.n 0x12c9427d2a0c (.n 0x12b8ba98e213 (.n 0x12b77a98e246 .e .e) .e) (.n 0x12c94298e22b (.n 0x12c94298bc57 .e .e) .e)) (.n 0x12e94298e22b (.n 0x12e9427d2a0c (.n 0x12e8ba992a13 .e .e) .e) (.n 0x12f8ba98e213 (.n 0x12f77a98e246 .e .e) .e))))))
private def dead_4 : BST :=
  (.n 0x1175d9c4740c (.n 0xef611c48c0c (.n 0xed531c48c2b dead_4_c0 dead_4_c1) (.n 0x117531c05613 dead_4_c2 dead_4_c3)) (.n 0x1285327cf220 (.n 0x1284f978aa33 dead_4_c4 dead_4_c5) dead_4_c6))
private def dead_5_c0 : BST :=
  (.n 0x1284f9e4400c (.n 0xef5fa98e246 (.n 0xef4f9c48c33 (.n 0xd9531e4a620 (.n 0xd953178aa53 (.n 0xd94fa50a60c (.n 0xd94f9c4a633 .e .e) .e) (.n 0xd9531c4a627 (.n 0xd9531c48c3a .e .e) .e)) (.n 0xd962978a620 (.n 0xd95d9c4a60c (.n 0xd9532508c13 .e .e) .e) (.n 0xd9629c48c13 .e .e))) (.n 0xef531c4ae46 (.n 0xef531c48c27 (.n 0xef53178aa46 (.n 0xef4fa508c0c .e .e) .e) (.n 0xef531c48c3d (.n 0xef531c48c35 .e .e) .e)) (.n 0xef53254e246 (.n 0xef531f4e246 (.n 0xef531e48c20 .e .e) .e) (.n 0xef5d9c48c0c .e .e)))) (.n 0x117531f4e213 (.n 0x117531c44e13 (.n 0x1174f9c46613 (.n 0xef63298e246 (.n 0xef629788c20 .e .e) .e) (.n 0x11753178aa13 (.n 0x1174fa50260c .e .e) .e)) (.n 0x117531c4ae13 (.n 0x117531c4a62b (.n 0x117531c46a13 .e .e) .e) (.n 0x117531e44013 .e .e))) (.n 0x11763298e213 (.n 0x1175fa98e213 (.n 0x1175d9c4260c (.n 0x11753254e213 .e .e) .e) (.n 0x117629784013 .e .e)) (.n 0x1284f978aa0c (.n 0x1284f9786620 (.n 0x11777a98e22b .e .e) .e) (.n 0x1284f9c44e0c .e .e))))) (.n 0x1b29f2f168a00c (.n 0x1b29f2f14c9620 (.n 0x1b29f2f1307a25 (.n 0x1285d978400c (.n 0x128531c48c2b (.n 0x128531784e20 .e .e) .e) (.n 0x1b0a6389185613 (.n 0x1288ba98e22b .e .e) .e)) (.n 0x1b29f2f14c6620 (.n 0x1b29f2f1308020 (.n 0x1b29f2f1307e20 .e .e) .e) (.n 0x1b29f2f14c6820 .e .e))) (.n 0x1b29f2f1649813 (.n 0x1b29f2f154a633 (.n 0x1b29f2f154a60c (.n 0x1b29f2f1506620 .e .e) .e) (.n 0x1b29f2f158a60c (.n 0x1b29f2f154a80c .e .e) .e)) (.n 0x1b29f2f1689613 (.n 0x1b29f2f1687a1e (.n 0x1b29f2f164a60c .e .e) .e) (.n 0x1b29f2f1689e0c .e .e)))) (.n 0x1b29f38928561a (.n 0x1b29f38918740c (.n 0x1b29f38914260c (.n 0x1b29f381187a0c (.n 0x1b29f311307a20 .e .e) .e) (.n 0x1b29f389186813 (.n 0x1b29f389186613 .e .e) .e)) (.n 0x1b29f389187a19 (.n 0x1b29f38918780c (.n 0x1b29f389187433 .e .e) .e) (.n 0x1b29f389187e0c .e .e))) (.n 0x1b29f3893c8c0c (.n 0x1b29f389306213 (.n 0x1b29f389305618 (.n 0x1b29f3892c8c13 .e .e) .e) (.n 0x1b29f389306413 .e .e)) (.n 0x1b29f3894c4e0c (.n 0x1b29f38948560c (.n 0x1b29f389447a0c .e .e) .e) (.n 0x1b29f3894c500c .e .e))))))
private def dead_5_c1 : BST :=
  (.n 0x1b29f4b918260c (.n 0x1b29f3e944480c (.n 0x1b29f38978a633 (.n 0x1b29f3894c662b (.n 0x1b29f3894c6613 (.n 0x1b29f3894c660c (.n 0x1b29f3894c620c .e .e) .e) (.n 0x1b29f3894c6627 (.n 0x1b29f3894c6620 .e .e) .e)) (.n 0x1b29f3894c9835 (.n 0x1b29f3894c8c33 (.n 0x1b29f3894c860c .e .e) .e) (.n 0x1b29f38954a60c .e .e))) (.n 0x1b29f3c9c4a60c (.n 0x1b29f3c94c400c (.n 0x1b29f3a1305613 (.n 0x1b29f39118561a .e .e) .e) (.n 0x1b29f3c954a60c (.n 0x1b29f3c94c6620 .e .e) .e)) (.n 0x1b29f3e9304018 (.n 0x1b29f3e9184819 (.n 0x1b29f3d14c400c .e .e) .e) (.n 0x1b29f3e9304a13 .e .e)))) (.n 0x1b29f4a14c260c (.n 0x1b29f401304013 (.n 0x1b29f3e954a60c (.n 0x1b29f3e94c6620 (.n 0x1b29f3e948400c .e .e) .e) (.n 0x1b29f3f94c400c (.n 0x1b29f3f9304013 .e .e) .e)) (.n 0x1b29f4a1186613 (.n 0x1b29f4a118260c (.n 0x1b29f4594c400c .e .e) .e) (.n 0x1b29f4a118740c .e .e))) (.n 0x1b29f4a154a60c (.n 0x1b29f4a14c560c (.n 0x1b29f4a14c4e0c (.n 0x1b29f4a14c400c .e .e) .e) (.n 0x1b29f4a14c8c0c .e .e)) (.n 0x1b29f4a1e4a60c (.n 0x1b29f4a1c4a60c (.n 0x1b29f4a178a60c .e .e) .e) (.n 0x1b29f4a968a60c .e .e))))) (.n 0x1b2a62f154a60c (.n 0x1b2a62f13c8c20 (.n 0x1b2a62f1187420 (.n 0x1b2a5389185613 (.n 0x1b2a52f1187a20 (.n 0x1b29f4c254a60c .e .e) .e) (.n 0x1b2a62f1144013 (.n 0x1b2a53e9184013 .e .e) .e)) (.n 0x1b2a62f1187e20 (.n 0x1b2a62f1187a23 (.n 0x1b2a62f1187620 .e .e) .e) (.n 0x1b2a62f1287a20 .e .e))) (.n 0x1b2a62f14c6220 (.n 0x1b2a62f14c4e20 (.n 0x1b2a62f1485620 (.n 0x1b2a62f1445624 .e .e) .e) (.n 0x1b2a62f14c5220 (.n 0x1b2a62f14c5020 .e .e) .e)) (.n 0x1b2a62f1548c13 (.n 0x1b2a62f14c8620 (.n 0x1b2a62f14c6620 .e .e) .e) (.n 0x1b2a62f1548c3a .e .e)))) (.n 0x1b2a62f168ae53 (.n 0x1b2a62f1588c13 (.n 0x1b2a62f154a627 (.n 0x1b2a62f154a620 (.n 0x1b2a62f154a613 .e .e) .e) (.n 0x1b2a62f154a646 (.n 0x1b2a62f154a62b .e .e) .e)) (.n 0x1b2a62f1688613 (.n 0x1b2a62f168561f (.n 0x1b2a62f1648c13 .e .e) .e) (.n 0x1b2a62f1688813 .e .e))) (.n 0x1b2a6389185213 (.n 0x1b2a6389184e13 (.n 0x1b2a6381185613 (.n 0x1b2a6309187a20 .e .e) .e) (.n 0x1b2a6389185013 .e .e)) (.n 0x1b2a6389185613 (.n 0x1b2a6389185612 (.n 0x1b2a6389185413 .e .e) .e) (.n 0x1b2a6389185616 .e .e))))))
private def dead_5_c2 : BST :=
  (.n 0x1b2a63895ca646 (.n 0x1b2a6389187a24 (.n 0x1b2a6389186413 (.n 0x1b2a6389185a13 (.n 0x1b2a638918561c (.n 0x1b2a638918561b (.n 0x1b2a6389185618 .e .e) .e) (.n 0x1b2a6389185813 (.n 0x1b2a638918561f .e .e) .e)) (.n 0x1b2a6389186013 (.n 0x1b2a6389185e13 (.n 0x1b2a6389185c13 .e .e) .e) (.n 0x1b2a6389186213 .e .e))) (.n 0x1b2a6389187413 (.n 0x1b2a6389186e13 (.n 0x1b2a6389186c13 (.n 0x1b2a6389186613 .e .e) .e) (.n 0x1b2a638918740c (.n 0x1b2a6389187013 .e .e) .e)) (.n 0x1b2a638918742b (.n 0x1b2a6389187427 (.n 0x1b2a6389187420 .e .e) .e) (.n 0x1b2a6389187a1a .e .e)))) (.n 0x1b2a63894c4e0c (.n 0x1b2a6389245613 (.n 0x1b2a6389188613 (.n 0x1b2a6389188213 (.n 0x1b2a6389187a26 .e .e) .e) (.n 0x1b2a6389205613 (.n 0x1b2a6389188813 .e .e) .e)) (.n 0x1b2a6389385613 (.n 0x1b2a6389345613 (.n 0x1b2a6389285613 .e .e) .e) (.n 0x1b2a6389445613 .e .e))) (.n 0x1b2a63894c8c2a (.n 0x1b2a63894c5627 (.n 0x1b2a63894c4e20 (.n 0x1b2a63894c4e13 .e .e) .e) (.n 0x1b2a63894c8c27 .e .e)) (.n 0x1b2a63894c982b (.n 0x1b2a63894c8c3d (.n 0x1b2a63894c8c35 .e .e) .e) (.n 0x1b2a6389548c13 .e .e))))) (.n 0x1b2a63e9184017 (.n 0x1b2a63c9187420 (.n 0x1b2a6389a08c2b (.n 0x1b2a63896c8c13 (.n 0x1b2a638968a62b (.n 0x1b2a6389608c13 .e .e) .e) (.n 0x1b2a638978a627 (.n 0x1b2a6389788c3a .e .e) .e)) (.n 0x1b2a63b9c48c13 (.n 0x1b2a63a1185613 (.n 0x1b2a6391185613 .e .e) .e) (.n 0x1b2a63c9184013 .e .e))) (.n 0x1b2a63c9548c13 (.n 0x1b2a63c94c4e20 (.n 0x1b2a63c94c4013 (.n 0x1b2a63c94c400c .e .e) .e) (.n 0x1b2a63c94c8c20 (.n 0x1b2a63c94c5620 .e .e) .e)) (.n 0x1b2a63d9184013 (.n 0x1b2a63c9c48c13 (.n 0x1b2a63c978a620 .e .e) .e) (.n 0x1b2a63d94c8c20 .e .e)))) (.n 0x1b2a6471f4a620 (.n 0x1b2a6411c48c13 (.n 0x1b2a63e94c9820 (.n 0x1b2a63e9244013 (.n 0x1b2a63e9184413 .e .e) .e) (.n 0x1b2a63f9184013 (.n 0x1b2a63e9c4a646 .e .e) .e)) (.n 0x1b2a6469c45613 (.n 0x1b2a6459184013 (.n 0x1b2a6441c48c13 .e .e) .e) (.n 0x1b2a6471c4a62b .e .e))) (.n 0x1b2a64a1548c13 (.n 0x1b2a64a1184e13 (.n 0x1b2a64a1184013 (.n 0x1b2a64a118260c .e .e) .e) (.n 0x1b2a64a1185613 .e .e)) (.n 0x1b2a64a1e48c13 (.n 0x1b2a64a1c48c13 (.n 0x1b2a64a1788c13 .e .e) .e) (.n 0x1b2a64a9184c13 .e .e))))))
private def dead_5_c3 : BST :=
  (.n 0x1b2bd3894c8c0c (.n 0x1b2b5531c48c13 (.n 0x1b2a64fa508c13 (.n 0x1b2a64c9c48c13 (.n 0x1b2a64b1c48c13 (.n 0x1b2a64a9d48c13 (.n 0x1b2a64a9c4a646 .e .e) .e) (.n 0x1b2a64c2548c13 (.n 0x1b2a64c1c4a62b .e .e) .e)) (.n 0x1b2a64f9c4a627 (.n 0x1b2a64f9c48c3a (.n 0x1b2a64f978aa53 .e .e) .e) (.n 0x1b2a64f9e4a620 .e .e))) (.n 0x1b2ad2f1687a0c (.n 0x1b2a93e918480c (.n 0x1b2a9389187a0c (.n 0x1b2a7531c48c2b .e .e) .e) (.n 0x1b2ab389185613 (.n 0x1b2ab2f1185624 .e .e) .e)) (.n 0x1b2b03e918360c (.n 0x1b2ae389185613 (.n 0x1b2ae2f1685613 .e .e) .e) (.n 0x1b2b03e934260c .e .e)))) (.n 0x1b2bb3894c8c0c (.n 0x1b2bb38918740c (.n 0x1b2bb2f154a60c (.n 0x1b2bb2f14c6620 (.n 0x1b2bb2f14c400c .e .e) .e) (.n 0x1b2bb389186613 (.n 0x1b2bb38918260c .e .e) .e)) (.n 0x1b2bb3894c4e0c (.n 0x1b2bb3894c400c (.n 0x1b2bb3894c260c .e .e) .e) (.n 0x1b2bb3894c560c .e .e))) (.n 0x1b2bb4f9c4a60c (.n 0x1b2bb3e94c400c (.n 0x1b2bb3c94c400c (.n 0x1b2bb38978a60c .e .e) .e) (.n 0x1b2bb4a118260c .e .e)) (.n 0x1b2bc2f14c400c (.n 0x1b2bb531c48c13 (.n 0x1b2bb53178a620 .e .e) .e) (.n 0x1b2bd38918260c .e .e))))) (.n 0x1b2c52f14c400c (.n 0x1b2bf38118260c (.n 0x1b2bf2f1683c13 (.n 0x1b2bf2f148400c (.n 0x1b2bf2f128401a (.n 0x1b2bf2f118461a .e .e) .e) (.n 0x1b2bf2f154a60c (.n 0x1b2bf2f14c6620 .e .e) .e)) (.n 0x1b2bf321184017 (.n 0x1b2bf30918401a (.n 0x1b2bf2f1683e0c .e .e) .e) (.n 0x1b2bf321244013 .e .e))) (.n 0x1b2bf531c4a646 (.n 0x1b2bf38934260c (.n 0x1b2bf38918360c (.n 0x1b2bf389182610 .e .e) .e) (.n 0x1b2bf3c94c400c (.n 0x1b2bf38968a60c .e .e) .e)) (.n 0x1b2c52f1184013 (.n 0x1b2c238918260c (.n 0x1b2c22f14c400c .e .e) .e) (.n 0x1b2c52f1187420 .e .e)))) (.n 0x1b2c5389186613 (.n 0x1b2c52f1548c13 (.n 0x1b2c52f14c5620 (.n 0x1b2c52f14c4e20 (.n 0x1b2c52f14c4013 .e .e) .e) (.n 0x1b2c52f14c8c20 (.n 0x1b2c52f14c6620 .e .e) .e)) (.n 0x1b2c5389184e13 (.n 0x1b2c5389184013 (.n 0x1b2c538918260c .e .e) .e) (.n 0x1b2c5389185613 .e .e))) (.n 0x1b2c553178a620 (.n 0x1b2c54f978a620 (.n 0x1b2c53c9184013 (.n 0x1b2c5389788c13 .e .e) .e) (.n 0x1b2c54f9c48c13 .e .e)) (.n 0x1b2c55d9c48c13 (.n 0x1b2c55d978a620 (.n 0x1b2c5531c48c13 .e .e) .e) (.n 0x1b2c62f14c9820 .e .e))))))
private def dead_5_c4 : BST :=
  (.n 0x1dca62f1185620 (.n 0x1b8bf321184013 (.n 0x1b2d0531c4a62b (.n 0x1b2cc531c45613 (.n 0x1b2c6599c48c13 (.n 0x1b2c6531c4a646 (.n 0x1b2c6531c48c13 .e .e) .e) (.n 0x1b2cb531c48c13 (.n 0x1b2ca531c48c13 .e .e) .e)) (.n 0x1b2ce38918260c (.n 0x1b2ce2f168260c (.n 0x1b2ce2f14c400c .e .e) .e) (.n 0x1b2cf2f168260c .e .e))) (.n 0x1b2d5531c48c13 (.n 0x1b2d3531c4a62b (.n 0x1b2d22f1184013 (.n 0x1b2d05f9c4a60c .e .e) .e) (.n 0x1b2d3631c48c13 (.n 0x1b2d363178a620 .e .e) .e)) (.n 0x1b8a6389185613 (.n 0x1b4a6389185613 (.n 0x1b2d7531c48c13 .e .e) .e) (.n 0x1b8a63e9184013 .e .e)))) (.n 0x1cea6389185613 (.n 0x1c8a6389185613 (.n 0x1bca6389185613 (.n 0x1bca62f1187a20 (.n 0x1ba9f319187a20 .e .e) .e) (.n 0x1c6dd230f4400c (.n 0x1c0a6389185613 .e .e) .e)) (.n 0x1caaf2f1187a0c (.n 0x1c8bf38918260c (.n 0x1c8b03e918260c .e .e) .e) (.n 0x1cadb230f4400c .e .e))) (.n 0x1d6a6389185613 (.n 0x1d4d9631c48c13 (.n 0x1d0dd230ac4013 (.n 0x1d0d9389185613 .e .e) .e) (.n 0x1d69f389187a0c .e .e)) (.n 0x1dc9f38918560c (.n 0x1daa62f1185620 (.n 0x1da9f38918560c .e .e) .e) (.n 0x1dc9f3e918400c .e .e))))) (.n 0x1de9f38918560d (.n 0x1de9f2f1548e0c (.n 0x1de9f2f11c6620 (.n 0x1de9f2f114400c (.n 0x1de9e38918560c (.n 0x1dcbf2f118400c .e .e) .e) (.n 0x1de9f2f1186820 (.n 0x1de9f2f1186620 .e .e) .e)) (.n 0x1de9f2f1548c0c (.n 0x1de9f2f14c6620 (.n 0x1de9f2f12c8c20 .e .e) .e) (.n 0x1de9f2f1548c33 .e .e))) (.n 0x1de9f389184e0c (.n 0x1de9f2f1648c0c (.n 0x1de9f2f1588c0c (.n 0x1de9f2f154a60c .e .e) .e) (.n 0x1de9f38118560c (.n 0x1de9f321245620 .e .e) .e)) (.n 0x1de9f38918540c (.n 0x1de9f38918520c (.n 0x1de9f38918500c .e .e) .e) (.n 0x1de9f38918560c .e .e)))) (.n 0x1de9f38918660c (.n 0x1de9f389185c0c (.n 0x1de9f38918561e (.n 0x1de9f389185619 (.n 0x1de9f389185610 .e .e) .e) (.n 0x1de9f389185a0c (.n 0x1de9f38918580c .e .e) .e)) (.n 0x1de9f38918620c (.n 0x1de9f38918600c (.n 0x1de9f389185e0c .e .e) .e) (.n 0x1de9f38918640c .e .e))) (.n 0x1de9f389186a26 (.n 0x1de9f389186627 (.n 0x1de9f389186620 (.n 0x1de9f389186613 .e .e) .e) (.n 0x1de9f38918662b .e .e)) (.n 0x1de9f38918740c (.n 0x1de9f38918700c (.n 0x1de9f389186c0c .e .e) .e) (.n 0x1de9f38918820c .e .e))))))
private def dead_5_c5 : BST :=
  (.n 0x1de9f4a9d48c0c (.n 0x1de9f3c9c48c0c (.n 0x1de9f3896c8c0c (.n 0x1de9f38934560c (.n 0x1de9f38924560c (.n 0x1de9f38920560c (.n 0x1de9f38918880c .e .e) .e) (.n 0x1de9f389308c35 (.n 0x1de9f38928560c .e .e) .e)) (.n 0x1de9f389548c0c (.n 0x1de9f3894c4e0c (.n 0x1de9f38944560c .e .e) .e) (.n 0x1de9f389608c0c .e .e))) (.n 0x1de9f3b9c48c0c (.n 0x1de9f389a88c2b (.n 0x1de9f3898c8c2b (.n 0x1de9f389788c33 .e .e) .e) (.n 0x1de9f3a118560c (.n 0x1de9f39118560c .e .e) .e)) (.n 0x1de9f3c94c400c (.n 0x1de9f3c9186620 (.n 0x1de9f3c918400c .e .e) .e) (.n 0x1de9f3c9548c0c .e .e)))) (.n 0x1de9f489c4560c (.n 0x1de9f421c48c0c (.n 0x1de9f3e9bc8c0c (.n 0x1de9f3e98c8c20 (.n 0x1de9f3d118400c .e .e) .e) (.n 0x1de9f411c48c0c (.n 0x1de9f3f918400c .e .e) .e)) (.n 0x1de9f469c4560c (.n 0x1de9f45918400c (.n 0x1de9f441c48c0c .e .e) .e) (.n 0x1de9f469f4400c .e .e))) (.n 0x1de9f4a1548c0c (.n 0x1de9f4a1184e0c (.n 0x1de9f4a118400c (.n 0x1de9f4a118260c .e .e) .e) (.n 0x1de9f4a118560c .e .e)) (.n 0x1de9f4a1e48c0c (.n 0x1de9f4a1c48c0c (.n 0x1de9f4a1788c0c .e .e) .e) (.n 0x1de9f4a9c48c0c .e .e))))) (.n 0x1dea62f1185e20 (.n 0x1dea62f1185020 (.n 0x1dea338918560c (.n 0x1de9f4c9c48c0c (.n 0x1de9f4c2548c0c (.n 0x1de9f4b1c48c0c .e .e) .e) (.n 0x1dea238918560c (.n 0x1de9f4e9c48c2b .e .e) .e)) (.n 0x1dea62e9185620 (.n 0x1dea52f1185620 (.n 0x1dea438918560c .e .e) .e) (.n 0x1dea62f1184e20 .e .e))) (.n 0x1dea62f1185623 (.n 0x1dea62f1185620 (.n 0x1dea62f1185420 (.n 0x1dea62f1185220 .e .e) .e) (.n 0x1dea62f1185622 (.n 0x1dea62f1185621 .e .e) .e)) (.n 0x1dea62f1185a20 (.n 0x1dea62f1185820 (.n 0x1dea62f1185625 .e .e) .e) (.n 0x1dea62f1185c20 .e .e)))) (.n 0x1dea62f1205620 (.n 0x1dea62f1187020 (.n 0x1dea62f1186420 (.n 0x1dea62f1186220 (.n 0x1dea62f1186020 .e .e) .e) (.n 0x1dea62f1186c20 (.n 0x1dea62f1186620 .e .e) .e)) (.n 0x1dea62f1188620 (.n 0x1dea62f1188220 (.n 0x1dea62f1187420 .e .e) .e) (.n 0x1dea62f1188820 .e .e))) (.n 0x1dea62f14c4e20 (.n 0x1dea62f1345620 (.n 0x1dea62f1285620 (.n 0x1dea62f1245620 .e .e) .e) (.n 0x1dea62f1445620 .e .e)) (.n 0x1dea62f1548c20 (.n 0x1dea62f1548c13 (.n 0x1dea62f1548c0c .e .e) .e) (.n 0x1dea62f1548c27 .e .e))))))
private def dead_5_c6 : BST :=
  (.n 0x1dea63894c8c2b (.n 0x1dea6389185609 (.n 0x1dea6389184e0c (.n 0x1dea6311185620 (.n 0x1dea62f168ae46 (.n 0x1dea62f1608c20 (.n 0x1dea62f15c8c26 .e .e) .e) (.n 0x1dea6309185620 (.n 0x1dea62f16c8c20 .e .e) .e)) (.n 0x1dea6361185620 (.n 0x1dea6339185620 (.n 0x1dea6329185620 .e .e) .e) (.n 0x1dea6379788c2b .e .e))) (.n 0x1dea6389185604 (.n 0x1dea6389185601 (.n 0x1dea6389184e20 (.n 0x1dea6389184e13 .e .e) .e) (.n 0x1dea6389185603 (.n 0x1dea6389185602 .e .e) .e)) (.n 0x1dea6389185607 (.n 0x1dea6389185606 (.n 0x1dea6389185605 .e .e) .e) (.n 0x1dea6389185608 .e .e)))) (.n 0x1dea6389186a0c (.n 0x1dea638918561a (.n 0x1dea638918560e (.n 0x1dea638918560b (.n 0x1dea638918560a .e .e) .e) (.n 0x1dea6389185611 (.n 0x1dea638918560f .e .e) .e)) (.n 0x1dea6389185626 (.n 0x1dea6389185624 (.n 0x1dea638918561d .e .e) .e) (.n 0x1dea6389185627 .e .e))) (.n 0x1dea6389187a13 (.n 0x1dea6389186a2b (.n 0x1dea6389186a20 (.n 0x1dea6389186a13 .e .e) .e) (.n 0x1dea6389187a0c .e .e)) (.n 0x1dea63891c8c2b (.n 0x1dea6389187a2b (.n 0x1dea6389187a20 .e .e) .e) (.n 0x1dea6389308c2b .e .e))))) (.n 0x1dea63e9908c20 (.n 0x1dea6389908c2b (.n 0x1dea6389708c2b (.n 0x1dea63895c8c20 (.n 0x1dea63895c8c13 (.n 0x1dea63895c8c0c .e .e) .e) (.n 0x1dea6389688c2b (.n 0x1dea63895c8c2b .e .e) .e)) (.n 0x1dea6389788c3d (.n 0x1dea6389788c35 (.n 0x1dea6389788c27 .e .e) .e) (.n 0x1dea638978ae46 .e .e))) (.n 0x1dea63c918400c (.n 0x1dea6399c48c2b (.n 0x1dea6389a48c2b (.n 0x1dea6389988c2b .e .e) .e) (.n 0x1dea63b9788c20 (.n 0x1dea63a9c48c2b .e .e) .e)) (.n 0x1dea63c9185620 (.n 0x1dea63c9184e20 (.n 0x1dea63c9184013 .e .e) .e) (.n 0x1dea63c9788c20 .e .e)))) (.n 0x1dea64a9788c20 (.n 0x1dea6411788c20 (.n 0x1dea63e9c48c20 (.n 0x1dea63e9c48c13 (.n 0x1dea63e9c48c0c .e .e) .e) (.n 0x1dea63e9c4bc46 (.n 0x1dea63e9c48c2b .e .e) .e)) (.n 0x1dea6471c48c2b (.n 0x1dea6469785620 (.n 0x1dea6441788c20 .e .e) .e) (.n 0x1dea6471f48c20 .e .e))) (.n 0x1dea64a9c4bc46 (.n 0x1dea64a9c48c20 (.n 0x1dea64a9c48c13 (.n 0x1dea64a9c48c0c .e .e) .e) (.n 0x1dea64a9c48c2b .e .e)) (.n 0x1dea64d9c48c2b (.n 0x1dea64d1c48c2b (.n 0x1dea64c1c48c2b .e .e) .e) (.n 0x1dea64f978aa46 .e .e))))))
private def dead_5_c7 : BST :=
  (.n 0x1dec22f118400c (.n 0x1debb2f1186620 (.n 0x1dead38918560c (.n 0x1dea64fa54e246 (.n 0x1dea64f9c4ae46 (.n 0x1dea64f9c48c3d (.n 0x1dea64f9c48c35 .e .e) .e) (.n 0x1dea64f9f4e246 (.n 0x1dea64f9e48c20 .e .e) .e)) (.n 0x1deab2f1185620 (.n 0x1deaa531c48c2b (.n 0x1dea938918560c .e .e) .e) (.n 0x1deac531c48c2b .e .e))) (.n 0x1deb3531c48c2b (.n 0x1deb02f134560c (.n 0x1deaf531788c2b (.n 0x1deae2f1185620 .e .e) .e) (.n 0x1deb1531788c2b (.n 0x1deb0531c48c2b .e .e) .e)) (.n 0x1deb6531788c20 (.n 0x1deb5531788c20 (.n 0x1deb54f9c48c0c .e .e) .e) (.n 0x1debb2f118400c .e .e)))) (.n 0x1debc2f118400c (.n 0x1debb38918560c (.n 0x1debb38918260c (.n 0x1debb2f1548c0c (.n 0x1debb2f14c400c .e .e) .e) (.n 0x1debb389184e0c (.n 0x1debb38918400c .e .e) .e)) (.n 0x1debb4f9c48c0c (.n 0x1debb3c918400c (.n 0x1debb389788c0c .e .e) .e) (.n 0x1debb531788c20 .e .e))) (.n 0x1debf531c48c2b (.n 0x1debf531c48c13 (.n 0x1debf531c48c0c (.n 0x1debf4e9788c20 .e .e) .e) (.n 0x1debf531c48c20 .e .e)) (.n 0x1debf579788c0c (.n 0x1debf5327ce246 (.n 0x1debf531c4bc46 .e .e) .e) (.n 0x1debf581c48c0c .e .e))))) (.n 0x1decc531785620 (.n 0x1dec6531c48c0c (.n 0x1dec54f9788c20 (.n 0x1dec52f1184e20 (.n 0x1dec52f1184013 (.n 0x1dec52f118400c .e .e) .e) (.n 0x1dec52f1186620 (.n 0x1dec52f1185620 .e .e) .e)) (.n 0x1dec64f9c48c0c (.n 0x1dec55d9788c20 (.n 0x1dec5531788c20 .e .e) .e) (.n 0x1dec6531788c20 .e .e))) (.n 0x1dec6599788c20 (.n 0x1dec6531c48c2b (.n 0x1dec6531c48c20 (.n 0x1dec6531c48c13 .e .e) .e) (.n 0x1dec65327ce246 (.n 0x1dec6531c4bc46 .e .e) .e)) (.n 0x1decb531788c20 (.n 0x1deca531788c20 (.n 0x1deca4f9c48c0c .e .e) .e) (.n 0x1decc4f9c4560c .e .e)))) (.n 0x1ded94f9c48c33 (.n 0x1ded3531c48c2b (.n 0x1dece2f118400c (.n 0x1decd531785620 (.n 0x1decc5f978400c .e .e) .e) (.n 0x1ded05f9c48c0c (.n 0x1ded0531c48c2b .e .e) .e)) (.n 0x1ded5531788c20 (.n 0x1ded54f9c48c0c (.n 0x1ded3631788c20 .e .e) .e) (.n 0x1ded7531788c20 .e .e))) (.n 0x1ded9531c48c3d (.n 0x1ded9531c48c27 (.n 0x1ded953178aa46 (.n 0x1ded94fa508c0c .e .e) .e) (.n 0x1ded9531c48c35 .e .e)) (.n 0x1ded9531f4e246 (.n 0x1ded9531e48c20 (.n 0x1ded9531c4ae46 .e .e) .e) (.n 0x1ded953254e246 .e .e))))))
private def dead_5_c8 : BST :=
  (.n 0x1fee5230ac260c (.n 0x1e09f321185620 (.n 0x1dee2531f48c20 (.n 0x1dedd531c48c2b (.n 0x1ded963298e246 (.n 0x1ded9629788c20 (.n 0x1ded95fa98e246 .e .e) .e) (.n 0x1dedb5f918400c (.n 0x1dedb531185620 .e .e) .e)) (.n 0x1dee24f9c48c35 (.n 0x1dedf531185620 (.n 0x1dedd531f48c20 .e .e) .e) (.n 0x1dee2531c48c2b .e .e))) (.n 0x1dee6531c48c2b (.n 0x1dee33e918400c (.n 0x1dee338918560c (.n 0x1dee2631788c20 .e .e) .e) (.n 0x1dee55f9c48c0c (.n 0x1dee5531c48c2b .e .e) .e)) (.n 0x1deea531c48c2b (.n 0x1dee9531c48c2b (.n 0x1dee82f1185620 .e .e) .e) (.n 0x1deea631788c20 .e .e)))) (.n 0x1ecef531c48c2b (.n 0x1e6ef531c48c2b (.n 0x1e2ef531c48c2b (.n 0x1e0a62f1185620 (.n 0x1e09f38918560c .e .e) .e) (.n 0x1e4a62f1185620 (.n 0x1e49f38918560c .e .e) .e)) (.n 0x1eaa62f1185620 (.n 0x1ea9f38918560c (.n 0x1e8ef38918560c .e .e) .e) (.n 0x1eab02f118560c .e .e))) (.n 0x1fcef4fa548c0c (.n 0x1fa9f38918560c (.n 0x1f4a6389185613 (.n 0x1f2ef531c48c2b .e .e) .e) (.n 0x1faa62f1185620 .e .e)) (.n 0x1fcef5f9c48c0c (.n 0x1fcef531c48c2b (.n 0x1fcef53178ae46 .e .e) .e) (.n 0x1fed9531185613 .e .e))))) (.n 0x20ea62f1548c13 (.n 0x20e9f2f154a60c (.n 0x204ef531c48c2b (.n 0x202d9532548c13 (.n 0x200ef531c48c2b (.n 0x1feef4f918560c .e .e) .e) (.n 0x202ef531c48c2b (.n 0x202ef4fa548c0c .e .e) .e)) (.n 0x20cef531c48c2b (.n 0x20cd9230ac260f (.n 0x208ef531c48c2b .e .e) .e) (.n 0x20e9f2f14c6620 .e .e))) (.n 0x20e9f3e94c400c (.n 0x20e9f3894c4e0c (.n 0x20e9f38918740c (.n 0x20e9f389186613 .e .e) .e) (.n 0x20e9f3c94c400c (.n 0x20e9f3894c560c .e .e) .e)) (.n 0x20ea62f14c4e20 (.n 0x20ea62f1187420 (.n 0x20e9f4a118260c .e .e) .e) (.n 0x20ea62f14c5620 .e .e)))) (.n 0x220ef531788c20 (.n 0x20ebf2f14c400c (.n 0x20ea63c9184013 (.n 0x20ea6389185613 (.n 0x20ea6389184e13 .e .e) .e) (.n 0x20ebb38918260c (.n 0x20ebb2f14c400c .e .e) .e)) (.n 0x220d9531c48c13 (.n 0x210ef531c48c2b (.n 0x20ec52f1184013 .e .e) .e) (.n 0x220ef4f9c48c0c .e .e))) (.n 0x2269f389184e0c (.n 0x2269f2f1186620 (.n 0x224ef531788c20 (.n 0x224d9531c48c13 .e .e) .e) (.n 0x2269f2f1548c0c .e .e)) (.n 0x2269f3c918400c (.n 0x2269f38918740c (.n 0x2269f38918560c .e .e) .e) (.n 0x226a62f1184e20 .e .e))))))
private def dead_5_c9 : BST :=
  (.n 0x22e9f388b0260c (.n 0x22e9f2f154a60c (.n 0x22e9f2f0cc4013 (.n 0x22c9f3e880260c (.n 0x228ef531c48c2b (.n 0x226bb2f118400c (.n 0x226a62f1187420 .e .e) .e) (.n 0x22c9f388ac260c (.n 0x22c9f2f0f4400c .e .e) .e)) (.n 0x22e9e388ac260c (.n 0x22cbf2f080260c (.n 0x22ca62f0ac4013 .e .e) .e) (.n 0x22e9e3e880260c .e .e))) (.n 0x22e9f2f14c6620 (.n 0x22e9f2f0e86620 (.n 0x22e9f2f0e4400c (.n 0x22e9f2f0d04013 .e .e) .e) (.n 0x22e9f2f12c4013 (.n 0x22e9f2f0f46620 .e .e) .e)) (.n 0x22e9f2f154740c (.n 0x22e9f2f1546613 (.n 0x22e9f2f154260c .e .e) .e) (.n 0x22e9f2f1547a0c .e .e)))) (.n 0x22e9f388ac260d (.n 0x22e9f388a0260c (.n 0x22e9f320ac4017 (.n 0x22e9f2f164260c (.n 0x22e9f2f158260c .e .e) .e) (.n 0x22e9f3889c260c (.n 0x22e9f380ac260c .e .e) .e)) (.n 0x22e9f388ac240c (.n 0x22e9f388a8260c (.n 0x22e9f388a4260c .e .e) .e) (.n 0x22e9f388ac260c .e .e))) (.n 0x22e9f388ac300c (.n 0x22e9f388ac2c0c (.n 0x22e9f388ac2a0c (.n 0x22e9f388ac2610 .e .e) .e) (.n 0x22e9f388ac2e0c .e .e)) (.n 0x22e9f388ac3c13 (.n 0x22e9f388ac360c (.n 0x22e9f388ac3213 .e .e) .e) (.n 0x22e9f388ac3e0c .e .e))))) (.n 0x22e9f3894c6a0c (.n 0x22e9f388d8260c (.n 0x22e9f388cc260c (.n 0x22e9f388c0260c (.n 0x22e9f388bc260c (.n 0x22e9f388b4260c .e .e) .e) (.n 0x22e9f388c8260c (.n 0x22e9f388c4260c .e .e) .e)) (.n 0x22e9f388cc5613 (.n 0x22e9f388cc4e13 (.n 0x22e9f388cc4013 .e .e) .e) (.n 0x22e9f388d44c13 .e .e))) (.n 0x22e9f389186613 (.n 0x22e9f388e8560c (.n 0x22e9f388e84e0c (.n 0x22e9f388e0260c .e .e) .e) (.n 0x22e9f38910260c (.n 0x22e9f3890c260c .e .e) .e)) (.n 0x22e9f3894c4e0c (.n 0x22e9f389306a13 (.n 0x22e9f38918740c .e .e) .e) (.n 0x22e9f3894c540c .e .e)))) (.n 0x22e9f3a0ac260c (.n 0x22e9f3898c5613 (.n 0x22e9f389687a0c (.n 0x22e9f3895ca60c (.n 0x22e9f38954260c .e .e) .e) (.n 0x22e9f389786613 (.n 0x22e9f3896c260c .e .e) .e)) (.n 0x22e9f389b8560c (.n 0x22e9f389b45613 (.n 0x22e9f389a0560c .e .e) .e) (.n 0x22e9f390ac260c .e .e))) (.n 0x22e9f3c8cc4013 (.n 0x22e9f3c080260c (.n 0x22e9f3b9c4260c (.n 0x22e9f3b1c4260c .e .e) .e) (.n 0x22e9f3c880260c .e .e)) (.n 0x22e9f3c94c400c (.n 0x22e9f3c8f4400c (.n 0x22e9f3c8e8400c .e .e) .e) (.n 0x22e9f3c954260c .e .e))))))
private def dead_5_c10 : BST :=
  (.n 0x22e9f491f4260c (.n 0x22e9f3e8e8400c (.n 0x22e9f3e8802e0c (.n 0x22e9f3e880260c (.n 0x22e9f3d94c400c (.n 0x22e9f3d880260c (.n 0x22e9f3d080260c .e .e) .e) (.n 0x22e9f3e880240c (.n 0x22e9f3e080260c .e .e) .e)) (.n 0x22e9f3e8802a0c (.n 0x22e9f3e880280c (.n 0x22e9f3e8802610 .e .e) .e) (.n 0x22e9f3e8802c0c .e .e))) (.n 0x22e9f3e884260c (.n 0x22e9f3e880360c (.n 0x22e9f3e8803213 (.n 0x22e9f3e880300c .e .e) .e) (.n 0x22e9f3e8803e0c (.n 0x22e9f3e8803c13 .e .e) .e)) (.n 0x22e9f3e894260c (.n 0x22e9f3e88c260c (.n 0x22e9f3e888260c .e .e) .e) (.n 0x22e9f3e8cc4013 .e .e)))) (.n 0x22e9f409f44013 (.n 0x22e9f3e9c4a60c (.n 0x22e9f3e98c4013 (.n 0x22e9f3e954260c (.n 0x22e9f3e950400c .e .e) .e) (.n 0x22e9f3e9bc260c (.n 0x22e9f3e9a0400c .e .e) .e)) (.n 0x22e9f40080260c (.n 0x22e9f3f880260c (.n 0x22e9f3f080260c .e .e) .e) (.n 0x22e9f409784013 .e .e))) (.n 0x22e9f449c4260c (.n 0x22e9f42880260c (.n 0x22e9f41880260c (.n 0x22e9f411c4260c .e .e) .e) (.n 0x22e9f431f4400c .e .e)) (.n 0x22e9f46080260c (.n 0x22e9f45880260c (.n 0x22e9f451c4260c .e .e) .e) (.n 0x22e9f49178260c .e .e))))) (.n 0x22ea1388ac260c (.n 0x22e9f4a8f4400c (.n 0x22e9f4a178260c (.n 0x22e9f4a0ac260c (.n 0x22e9f4a09c260c (.n 0x22e9f4a080260c .e .e) .e) (.n 0x22e9f4a154260c (.n 0x22e9f4a118260c .e .e) .e)) (.n 0x22e9f4a880260c (.n 0x22e9f4a1e4260c (.n 0x22e9f4a1c4260c .e .e) .e) (.n 0x22e9f4a898260c .e .e))) (.n 0x22e9f4c254260c (.n 0x22e9f4a9c4260c (.n 0x22e9f4a968260c (.n 0x22e9f4a94c400c .e .e) .e) (.n 0x22e9f4a9d4260c (.n 0x22e9f4a9c4a60c .e .e) .e)) (.n 0x22e9f4e9f44013 (.n 0x22e9f4e9c45613 (.n 0x22e9f4c9c4260c .e .e) .e) (.n 0x22ea03e880260c .e .e)))) (.n 0x22ea62f0a04013 (.n 0x22ea4388ac260c (.n 0x22ea23e880260c (.n 0x22ea2388ac260c (.n 0x22ea13e880260c .e .e) .e) (.n 0x22ea33e880260c (.n 0x22ea3388ac260c .e .e) .e)) (.n 0x22ea62e8ac4013 (.n 0x22ea52f0ac4013 (.n 0x22ea43e880260c .e .e) .e) (.n 0x22ea62f09c4013 .e .e))) (.n 0x22ea62f0ac4014 (.n 0x22ea62f0ac4012 (.n 0x22ea62f0a84013 (.n 0x22ea62f0a44013 .e .e) .e) (.n 0x22ea62f0ac4013 .e .e)) (.n 0x22ea62f0ac4018 (.n 0x22ea62f0ac4017 (.n 0x22ea62f0ac4016 .e .e) .e) (.n 0x22ea62f0ac401b .e .e))))))
private def dead_5_c11 : BST :=
  (.n 0x22ea6388ac2602 (.n 0x22ea62f14c6a20 (.n 0x22ea62f0cc4013 (.n 0x22ea62f0b44013 (.n 0x22ea62f0ac4613 (.n 0x22ea62f0ac4413 (.n 0x22ea62f0ac4213 .e .e) .e) (.n 0x22ea62f0b04013 (.n 0x22ea62f0ac4a13 .e .e) .e)) (.n 0x22ea62f0c44013 (.n 0x22ea62f0c04013 (.n 0x22ea62f0bc4013 .e .e) .e) (.n 0x22ea62f0c84013 .e .e))) (.n 0x22ea62f1104013 (.n 0x22ea62f0e84e20 (.n 0x22ea62f0e04013 (.n 0x22ea62f0d84013 .e .e) .e) (.n 0x22ea62f10c4013 (.n 0x22ea62f0e85620 .e .e) .e)) (.n 0x22ea62f14c4e20 (.n 0x22ea62f1307a20 (.n 0x22ea62f1187420 .e .e) .e) (.n 0x22ea62f14c5420 .e .e)))) (.n 0x22ea6308ac4013 (.n 0x22ea62f15c4c13 (.n 0x22ea62f1544e13 (.n 0x22ea62f1544013 (.n 0x22ea62f154260c .e .e) .e) (.n 0x22ea62f1548c13 (.n 0x22ea62f1545613 .e .e) .e)) (.n 0x22ea62f16c4013 (.n 0x22ea62f168ae13 (.n 0x22ea62f15ca620 .e .e) .e) (.n 0x22ea6300ac4013 .e .e))) (.n 0x22ea6360ac4013 (.n 0x22ea6338ac4013 (.n 0x22ea6328ac4013 (.n 0x22ea6310ac4013 .e .e) .e) (.n 0x22ea6341785620 .e .e)) (.n 0x22ea63889c4013 (.n 0x22ea63889c260c (.n 0x22ea6379785613 .e .e) .e) (.n 0x22ea6388ac2601 .e .e))))) (.n 0x22ea6389184e13 (.n 0x22ea6388ac260f (.n 0x22ea6388ac2608 (.n 0x22ea6388ac2605 (.n 0x22ea6388ac2604 (.n 0x22ea6388ac2603 .e .e) .e) (.n 0x22ea6388ac2607 (.n 0x22ea6388ac2606 .e .e) .e)) (.n 0x22ea6388ac260b (.n 0x22ea6388ac260a (.n 0x22ea6388ac2609 .e .e) .e) (.n 0x22ea6388ac260e .e .e))) (.n 0x22ea6388ac4e13 (.n 0x22ea6388ac3a13 (.n 0x22ea6388ac3413 (.n 0x22ea6388ac2611 .e .e) .e) (.n 0x22ea6388ac4c13 (.n 0x22ea6388ac4813 .e .e) .e)) (.n 0x22ea6388d45613 (.n 0x22ea6388d44013 (.n 0x22ea6388d4260c .e .e) .e) (.n 0x22ea6388f45613 .e .e)))) (.n 0x22ea63895c5613 (.n 0x22ea63894c5613 (.n 0x22ea63891c5613 (.n 0x22ea6389187a13 (.n 0x22ea6389186a13 .e .e) .e) (.n 0x22ea63894c560c (.n 0x22ea6389305613 .e .e) .e)) (.n 0x22ea63895c260c (.n 0x22ea63894c8c2b (.n 0x22ea63894c5620 .e .e) .e) (.n 0x22ea63895c4013 .e .e))) (.n 0x22ea6389786a13 (.n 0x22ea6389705613 (.n 0x22ea6389685613 (.n 0x22ea63895c8c13 .e .e) .e) (.n 0x22ea6389784e13 .e .e)) (.n 0x22ea6389905613 (.n 0x22ea638978ae13 (.n 0x22ea638978a62b .e .e) .e) (.n 0x22ea6389a45613 .e .e))))))
private def dead_5_c12 : BST :=
  (.n 0x22ea64f9f4e213 (.n 0x22ea63e9c48c13 (.n 0x22ea63e8803413 (.n 0x22ea63c89c4013 (.n 0x22ea63b1784013 (.n 0x22ea63a9c45613 (.n 0x22ea6399c45613 .e .e) .e) (.n 0x22ea63c880260c (.n 0x22ea63b9784013 .e .e) .e)) (.n 0x22ea63c9784013 (.n 0x22ea63c9184013 (.n 0x22ea63c8ac4013 .e .e) .e) (.n 0x22ea63e8802609 .e .e))) (.n 0x22ea63e9904013 (.n 0x22ea63e9304013 (.n 0x22ea63e8f4400c (.n 0x22ea63e8984013 .e .e) .e) (.n 0x22ea63e978a620 (.n 0x22ea63e94c400c .e .e) .e)) (.n 0x22ea63e9c44013 (.n 0x22ea63e9c4260c (.n 0x22ea63e9a44013 .e .e) .e) (.n 0x22ea63e9c45613 .e .e)))) (.n 0x22ea64a9c4bc13 (.n 0x22ea64a9784013 (.n 0x22ea6471c45613 (.n 0x22ea6411784013 (.n 0x22ea63e9c4bc13 .e .e) .e) (.n 0x22ea64a880260c (.n 0x22ea6471f44013 .e .e) .e)) (.n 0x22ea64a9c45613 (.n 0x22ea64a9c44013 (.n 0x22ea64a9c4260c .e .e) .e) (.n 0x22ea64a9c48c13 .e .e))) (.n 0x22ea64f9c44e13 (.n 0x22ea64e1c45613 (.n 0x22ea64d1c45613 (.n 0x22ea64c1c45613 .e .e) .e) (.n 0x22ea64f978aa13 .e .e)) (.n 0x22ea64f9c4ae13 (.n 0x22ea64f9c4a62b (.n 0x22ea64f9c46a13 .e .e) .e) (.n 0x22ea64f9e44013 .e .e))))) (.n 0x22eb4531784013 (.n 0x22ead388ac260c (.n 0x22ea9388ac260c (.n 0x22ea74f9f4400c (.n 0x22ea74f9c4560c (.n 0x22ea64fa54e213 .e .e) .e) (.n 0x22ea8531785620 (.n 0x22ea7531785620 .e .e) .e)) (.n 0x22eab2f0ac4013 (.n 0x22eaa531c45613 (.n 0x22ea93e880260c .e .e) .e) (.n 0x22eac531c45613 .e .e))) (.n 0x22eb03e84c1c0c (.n 0x22eaf4f9f4260c (.n 0x22eae2f0ac4013 (.n 0x22ead3e880260c .e .e) .e) (.n 0x22eb02f0ac360c (.n 0x22eaf531785613 .e .e) .e)) (.n 0x22eb3531c45613 (.n 0x22eb2531785613 (.n 0x22eb0531c45613 .e .e) .e) (.n 0x22eb44f9c4260c .e .e)))) (.n 0x22ebb2f14c400c (.n 0x22eba2f080260c (.n 0x22eb7531784013 (.n 0x22eb5531784013 (.n 0x22eb54f9c4260c .e .e) .e) (.n 0x22eb94f9784013 (.n 0x22eb8531784013 .e .e) .e)) (.n 0x22ebb2f0e8400c (.n 0x22ebb2f0cc4013 (.n 0x22ebb2f080260c .e .e) .e) (.n 0x22ebb2f0f4400c .e .e))) (.n 0x22ebb38918260c (.n 0x22ebb3889c260c (.n 0x22ebb38880260c (.n 0x22ebb2f154260c .e .e) .e) (.n 0x22ebb388ac260c .e .e)) (.n 0x22ebb3e880260c (.n 0x22ebb3c880260c (.n 0x22ebb38978260c .e .e) .e) (.n 0x22ebb4f9c4260c .e .e))))))
private def dead_5_c13 : BST :=
  (.n 0x22ebf3c880260c (.n 0x22ebf2f0cc4013 (.n 0x22ebf2f0802a0c (.n 0x22ebf2f080240c (.n 0x22ebd2f14c400c (.n 0x22ebd2f080260c (.n 0x22ebc2f080260c .e .e) .e) (.n 0x22ebf2e880260c (.n 0x22ebe2f080260c .e .e) .e)) (.n 0x22ebf2f0802610 (.n 0x22ebf2f080260d (.n 0x22ebf2f080260c .e .e) .e) (.n 0x22ebf2f080280c .e .e))) (.n 0x22ebf2f0803c13 (.n 0x22ebf2f080300c (.n 0x22ebf2f0802e0c (.n 0x22ebf2f0802c0c .e .e) .e) (.n 0x22ebf2f080360c (.n 0x22ebf2f0803213 .e .e) .e)) (.n 0x22ebf2f08c260c (.n 0x22ebf2f088260c (.n 0x22ebf2f0803e0c .e .e) .e) (.n 0x22ebf2f094260c .e .e)))) (.n 0x22ebf33880260c (.n 0x22ebf30880260c (.n 0x22ebf2f154260c (.n 0x22ebf2f150400c (.n 0x22ebf2f0e8400c .e .e) .e) (.n 0x22ebf30080260c (.n 0x22ebf2f880260c .e .e) .e)) (.n 0x22ebf320802609 (.n 0x22ebf319784013 (.n 0x22ebf31080260c .e .e) .e) (.n 0x22ebf32880260c .e .e))) (.n 0x22ebf38890260c (.n 0x22ebf37978260c (.n 0x22ebf36080260c (.n 0x22ebf34178400c .e .e) .e) (.n 0x22ebf3884c1c0c .e .e)) (.n 0x22ebf3894c400c (.n 0x22ebf388f4400c (.n 0x22ebf38898260c .e .e) .e) (.n 0x22ebf38968260c .e .e))))) (.n 0x22ec52f080260c (.n 0x22ebf531c4bc13 (.n 0x22ebf53178a620 (.n 0x22ebf4a880260c (.n 0x22ebf3e94c400c (.n 0x22ebf3e8f4400c .e .e) .e) (.n 0x22ebf4f9c4a60c (.n 0x22ebf4e9784013 .e .e) .e)) (.n 0x22ebf531c45613 (.n 0x22ebf531c44013 (.n 0x22ebf531c4260c .e .e) .e) (.n 0x22ebf531c48c13 .e .e))) (.n 0x22ebf5c9784013 (.n 0x22ebf551c4260c (.n 0x22ebf53978400c (.n 0x22ebf5327ce213 .e .e) .e) (.n 0x22ebf581c4260c (.n 0x22ebf57978260c .e .e) .e)) (.n 0x22ec22f080260c (.n 0x22ec12f080260c (.n 0x22ec02f080260c .e .e) .e) (.n 0x22ec32f080260c .e .e)))) (.n 0x22ec62f1304013 (.n 0x22ec5531784013 (.n 0x22ec52f0cc4013 (.n 0x22ec52f0ac4013 (.n 0x22ec52f09c4013 .e .e) .e) (.n 0x22ec54f9784013 (.n 0x22ec52f1184013 .e .e) .e)) (.n 0x22ec62f0984013 (.n 0x22ec62f080260c (.n 0x22ec55d9784013 .e .e) .e) (.n 0x22ec62f0f4400c .e .e))) (.n 0x22ec6531784013 (.n 0x22ec63e880260c (.n 0x22ec638880260c (.n 0x22ec62f14c400c .e .e) .e) (.n 0x22ec64f9c4260c .e .e)) (.n 0x22ec6531c44013 (.n 0x22ec6531c4260c (.n 0x22ec653178a620 .e .e) .e) (.n 0x22ec6531c45613 .e .e))))))
private def dead_5_c14 : BST :=
  (.n 0x22ee55f9c4260c (.n 0x22ed9531c4a62b (.n 0x22ed3631784013 (.n 0x22ece2f080260c (.n 0x22ec6599784013 (.n 0x22ec65327ce213 (.n 0x22ec6531c4bc13 .e .e) .e) (.n 0x22ec92f080260c (.n 0x22ec75f978400c .e .e) .e)) (.n 0x22ed05f9c4260c (.n 0x22ed0531c45613 (.n 0x22ecf2f080260c .e .e) .e) (.n 0x22ed3531c45613 .e .e))) (.n 0x22ed94f9c46613 (.n 0x22ed54f9c4260c (.n 0x22ed45f978260c (.n 0x22ed44f978260c .e .e) .e) (.n 0x22ed7531784013 (.n 0x22ed5531784013 .e .e) .e)) (.n 0x22ed9531c44e13 (.n 0x22ed953178aa13 (.n 0x22ed94fa50260c .e .e) .e) (.n 0x22ed9531c46a13 .e .e)))) (.n 0x22edd531c45613 (.n 0x22ed95fa98e213 (.n 0x22ed9531f4e213 (.n 0x22ed9531e44013 (.n 0x22ed9531c4ae13 .e .e) .e) (.n 0x22ed95d9c4260c (.n 0x22ed953254e213 .e .e) .e)) (.n 0x22edb530ac4013 (.n 0x22ed963298e213 (.n 0x22ed9629784013 .e .e) .e) (.n 0x22edb5f880260c .e .e))) (.n 0x22ee2531f44013 (.n 0x22ee24f9c46a13 (.n 0x22ee1530ac4013 (.n 0x22edd531f44013 .e .e) .e) (.n 0x22ee2531c45613 .e .e)) (.n 0x22ee33e880260c (.n 0x22ee3388ac260c (.n 0x22ee2631784013 .e .e) .e) (.n 0x22ee5531c45613 .e .e))))) (.n 0x22eef531c4bc2b (.n 0x22eef4f9e4400c (.n 0x22eef4f9786620 (.n 0x22ee9531c45613 (.n 0x22ee82f0ac4013 (.n 0x22ee6531c45613 .e .e) .e) (.n 0x22eea631784013 (.n 0x22eea531c45613 .e .e) .e)) (.n 0x22eef4f9c46a0c (.n 0x22eef4f9c44e0c (.n 0x22eef4f978aa0c .e .e) .e) (.n 0x22eef4f9c4ae0c .e .e))) (.n 0x22eef53178ae20 (.n 0x22eef4fa54e20c (.n 0x22eef4fa54400c (.n 0x22eef4f9f4e20c .e .e) .e) (.n 0x22eef531786a20 (.n 0x22eef531784e20 .e .e) .e)) (.n 0x22eef531c45620 (.n 0x22eef531c45613 (.n 0x22eef531c4560c .e .e) .e) (.n 0x22eef531c48c2b .e .e)))) (.n 0x22eef6ca98e22b (.n 0x22eef5f9f4400c (.n 0x22eef5327ce22b (.n 0x22eef531f4bc20 (.n 0x22eef531f4400c .e .e) .e) (.n 0x22eef5f9c4400c (.n 0x22eef5d978400c .e .e) .e)) (.n 0x22eef63178400c (.n 0x22eef5fa98bc20 (.n 0x22eef5fa7ce20c .e .e) .e) (.n 0x22eef63298bc20 .e .e))) (.n 0x22efe5f9c4260c (.n 0x22efe53178ae13 (.n 0x22efe4fa54260c (.n 0x22efb388ac260c .e .e) .e) (.n 0x22efe531c45613 .e .e)) (.n 0x22f014fa54260c (.n 0x22f00531c45613 (.n 0x22eff4f8ac260c .e .e) .e) (.n 0x22f01531c45613 .e .e))))))
private def dead_5_c15 : BST :=
  (.n 0x2509f2f09c400c (.n 0x2389f3e880260c (.n 0x22f144f9f4400c (.n 0x22f0d3e880260c (.n 0x22f095f880260c (.n 0x22f094f880260c (.n 0x22f08531c45613 .e .e) .e) (.n 0x22f0d2f080260c (.n 0x22f0a4f880260c .e .e) .e)) (.n 0x22f10531784013 (.n 0x22f104f9c4260c (.n 0x22f0e2f080260c .e .e) .e) (.n 0x22f12531784013 .e .e))) (.n 0x232a62f0ac4013 (.n 0x2329f320ac4013 (.n 0x23117531c45613 (.n 0x22f145f978400c .e .e) .e) (.n 0x2329f3e880260c (.n 0x2329f388ac260c .e .e) .e)) (.n 0x23517531f44013 (.n 0x23517531c45613 (.n 0x232bf2f080260c .e .e) .e) (.n 0x2389f388ac260c .e .e)))) (.n 0x23ebf2f080260c (.n 0x23b17631784013 (.n 0x23b174f9c46a13 (.n 0x238bf2f080260c (.n 0x238a62f0ac4013 .e .e) .e) (.n 0x23b17531f44013 (.n 0x23b17531c45613 .e .e) .e)) (.n 0x23ea62f0ac4013 (.n 0x23e9f3e880260c (.n 0x23e9f388ac260c .e .e) .e) (.n 0x23eb02f0ac260c .e .e))) (.n 0x24a9f388ac260c (.n 0x24917531c45613 (.n 0x241175f9c4260c (.n 0x24117531c45613 .e .e) .e) (.n 0x24917631784013 .e .e)) (.n 0x24abf2f080260c (.n 0x24aa62f0ac4013 (.n 0x24a9f3e880260c .e .e) .e) (.n 0x24e9f2f0ac400c .e .e))))) (.n 0x2509f389184e0c (.n 0x2509f2f14c6620 (.n 0x2509f2f0cc4e20 (.n 0x2509f2f0c4400c (.n 0x2509f2f0a4400c (.n 0x2509f2f0a0400c .e .e) .e) (.n 0x2509f2f0cc4013 (.n 0x2509f2f0cc400c .e .e) .e)) (.n 0x2509f2f1186620 (.n 0x2509f2f10c400c (.n 0x2509f2f0cc5620 .e .e) .e) (.n 0x2509f2f1306a20 .e .e))) (.n 0x2509f2f154a60c (.n 0x2509f2f1544e0c (.n 0x2509f2f154400c (.n 0x2509f2f154260c .e .e) .e) (.n 0x2509f2f1548c0c (.n 0x2509f2f154560c .e .e) .e)) (.n 0x2509f3889c400c (.n 0x2509f3889c260c (.n 0x2509f2f168ae0c .e .e) .e) (.n 0x2509f388ac4e0c .e .e)))) (.n 0x2509f3c880260c (.n 0x2509f3894c4e0c (.n 0x2509f389186a0c (.n 0x2509f38918560c (.n 0x2509f38918540c .e .e) .e) (.n 0x2509f38930560c (.n 0x2509f389187a0c .e .e) .e)) (.n 0x2509f389784e0c (.n 0x2509f38968560c (.n 0x2509f3895c8c0c .e .e) .e) (.n 0x2509f3b178400c .e .e))) (.n 0x2509f3c978400c (.n 0x2509f3c918400c (.n 0x2509f3c8ac400c (.n 0x2509f3c89c400c .e .e) .e) (.n 0x2509f3c94c400c .e .e)) (.n 0x2509f471c4560c (.n 0x2509f3e9d8400c (.n 0x2509f3e9c48c0c .e .e) .e) (.n 0x2509f471f4400c .e .e))))))
private def dead_5_c16 : BST :=
  (.n 0x250d9531c48c2b (.n 0x250a64f9c48c2b (.n 0x250a62f14c4e20 (.n 0x250a62f1185420 (.n 0x250a62f09c4013 (.n 0x250a62f09c400c (.n 0x2509f4c1c4560c .e .e) .e) (.n 0x250a62f1184e20 (.n 0x250a62f0ac4e20 .e .e) .e)) (.n 0x250a62f1187a20 (.n 0x250a62f1186a20 (.n 0x250a62f1185620 .e .e) .e) (.n 0x250a62f1305620 .e .e))) (.n 0x250a63894c8c2b (.n 0x250a638918560c (.n 0x250a62f1685620 (.n 0x250a62f15c8c20 .e .e) .e) (.n 0x250a6389185620 (.n 0x250a6389185613 .e .e) .e)) (.n 0x250a6471785620 (.n 0x250a63e9788c20 (.n 0x250a6389788c2b .e .e) .e) (.n 0x250a64f9784e20 .e .e)))) (.n 0x250c6531788c20 (.n 0x250bb2f14c400c (.n 0x250bb2f09c400c (.n 0x250bb2f080260c (.n 0x250b44f978400c .e .e) .e) (.n 0x250bb2f118400c (.n 0x250bb2f0ac400c .e .e) .e)) (.n 0x250bf531788c20 (.n 0x250bf4f9c48c0c (.n 0x250bb4f978400c .e .e) .e) (.n 0x250bf5a178400c .e .e))) (.n 0x250d94f9786620 (.n 0x250d05f978400c (.n 0x250d0531785620 (.n 0x250d04f9c4560c .e .e) .e) (.n 0x250d3531785620 .e .e)) (.n 0x250d94f9e4400c (.n 0x250d94f9c44e0c (.n 0x250d94f978aa0c .e .e) .e) (.n 0x250d9531784e20 .e .e))))) (.n 0x25117531784e20 (.n 0x251174f9c44e0c (.n 0x250ef531784e20 (.n 0x250ef4f978aa0c (.n 0x250ef4f9786620 (.n 0x250d95d978400c .e .e) .e) (.n 0x250ef4f9e4400c (.n 0x250ef4f9c44e0c .e .e) .e)) (.n 0x251174f9786620 (.n 0x250ef5d978400c (.n 0x250ef531c48c2b .e .e) .e) (.n 0x251174f978aa0c .e .e))) (.n 0x251174f9ec400c (.n 0x251174f9c46a0c (.n 0x251174f9c4560c (.n 0x251174f9c4540c .e .e) .e) (.n 0x251174f9e4400c (.n 0x251174f9c4ae0c .e .e) .e)) (.n 0x251174fa54400c (.n 0x251174f9f4e20c (.n 0x251174f9f4400c .e .e) .e) (.n 0x251174fa54e20c .e .e)))) (.n 0x25117531f4bc20 (.n 0x25117531c45613 (.n 0x25117531786a20 (.n 0x25117531785620 (.n 0x25117531785420 .e .e) .e) (.n 0x25117531c4560c (.n 0x2511753178ae20 .e .e) .e)) (.n 0x25117531c4bc2b (.n 0x25117531c48c2b (.n 0x25117531c45620 .e .e) .e) (.n 0x25117531f4400c .e .e))) (.n 0x251175f9c4400c (.n 0x251175e978400c (.n 0x251175d978400c (.n 0x251175327ce22b .e .e) .e) (.n 0x251175f978400c .e .e)) (.n 0x251175fa98bc20 (.n 0x251175fa7ce20c (.n 0x251175f9f4400c .e .e) .e) (.n 0x2511763178400c .e .e))))))
private def dead_5_c17 : BST :=
  (.n 0x253175f978400c (.n 0x2511d531785620 (.n 0x2511a5f978400c (.n 0x2511a4f9f4400c (.n 0x2511a4f9c4560c (.n 0x251176ca98e22b .e .e) .e) (.n 0x2511a531785620 .e .e)) (.n 0x2511d4f9c4560c (.n 0x2511d4f9786a20 .e .e) (.n 0x2511d4f9f4400c .e .e))) (.n 0x25120531785620 (.n 0x251204f9c4560c (.n 0x2511d5f978400c .e .e) (.n 0x251204f9f4400c .e .e)) (.n 0x25124531785620 (.n 0x251205f978400c .e .e) (.n 0x253174f9f4400c .e .e)))) (.n 0x259284f9c4560c (.n 0x2591753178ae13 (.n 0x257174f9c4260c (.n 0x256ef4f9c48c0c (.n 0x256d9531c48c13 .e .e) .e) (.n 0x259174fa54260c .e .e)) (.n 0x259175f9c4260c (.n 0x25917531c45613 .e .e) (.n 0x259284f978ae0c .e .e))) (.n 0x25d174fa54260c (.n 0x25928531785620 (.n 0x259284f9f4400c .e .e) (.n 0x259285f978400c .e .e)) (.n 0x25d284f9c4560c (.n 0x25d17531c45613 .e .e) (.n 0x25ed9531c48c13 .e .e)))))
private def dead_5 : BST :=
  (.n 0x226a62f1185620 (.n 0x1de9f38918860c (.n 0x1b2a64a9c48c13 (.n 0x1b2a6389185617 (.n 0x1b29f3894c520c dead_5_c0 dead_5_c1) dead_5_c2) (.n 0x1b2c6389184c13 dead_5_c3 dead_5_c4)) (.n 0x1dea64f9c48c27 (.n 0x1dea62f1548c2b dead_5_c5 dead_5_c6) (.n 0x1ded95d9c48c0c dead_5_c7 dead_5_c8))) (.n 0x22ec6531c48c13 (.n 0x22ea6389ac5613 (.n 0x22ea62f0ac401f (.n 0x22e9f3c9c4260c dead_5_c9 dead_5_c10) dead_5_c11) (.n 0x22ebb531784013 dead_5_c12 dead_5_c13)) (.n 0x2509f4a9c48c0c (.n 0x22f06531c45613 dead_5_c14 dead_5_c15) (.n 0x2511763298bc20 dead_5_c16 dead_5_c17))))
private def dead_6_c0 : BST :=
  (.n 0x1dea63e9788c20 (.n 0x1b2bb38918260c (.n 0x1b2a62f14c4e20 (.n 0x1b29f38918740c (.n 0x1b29f2f14c6620 (.n 0x117531c45613 (.n 0xef531c48c2b .e .e) .e) (.n 0x1b29f389186613 (.n 0x1b29f2f154a60c .e .e) .e)) (.n 0x1b29f4a118260c (.n 0x1b29f3c94c400c (.n 0x1b29f3894c4e0c .e .e) .e) (.n 0x1b2a62f1187420 .e .e))) (.n 0x1b2a63895c8c13 (.n 0x1b2a6389186a13 (.n 0x1b2a6389184e13 (.n 0x1b2a62f1548c13 .e .e) .e) (.n 0x1b2a63894c8c2b (.n 0x1b2a6389187a13 .e .e) .e)) (.n 0x1b2a64a9c48c13 (.n 0x1b2a63e9c48c13 (.n 0x1b2a63c9184013 .e .e) .e) (.n 0x1b2bb2f14c400c .e .e)))) (.n 0x1de9f3e9c48c0c (.n 0x1de9f389184e0c (.n 0x1b2c6531c48c13 (.n 0x1b2c52f1184013 (.n 0x1b2bf531c48c13 .e .e) .e) (.n 0x1de9f2f1548c0c (.n 0x1de9f2f1186620 .e .e) .e)) (.n 0x1de9f3895c8c0c (.n 0x1de9f389187a0c (.n 0x1de9f389186a0c .e .e) .e) (.n 0x1de9f3c918400c .e .e))) (.n 0x1dea62f15c8c20 (.n 0x1dea62f1186a20 (.n 0x1dea62f1184e20 (.n 0x1de9f4a9c48c0c .e .e) .e) (.n 0x1dea62f1187a20 .e .e)) (.n 0x1dea6389185620 (.n 0x1dea6389185613 (.n 0x1dea638918560c .e .e) .e) (.n 0x1dea6389788c2b .e .e))))) (.n 0x22ea62f15c4013 (.n 0x22e9f3894c560c (.n 0x1ded9531c48c2b (.n 0x1debf4f9c48c0c (.n 0x1debb2f118400c (.n 0x1dea64f9c48c2b .e .e) .e) (.n 0x1dec6531788c20 (.n 0x1debf531788c20 .e .e) .e)) (.n 0x22e9f3889c260c (.n 0x22e9f2f154260c (.n 0x22e9f2f0cc4013 .e .e) .e) (.n 0x22e9f388d4260c .e .e))) (.n 0x22e9f4a880260c (.n 0x22e9f3e8f4400c (.n 0x22e9f3c880260c (.n 0x22e9f3895c260c .e .e) .e) (.n 0x22e9f3e9c4260c (.n 0x22e9f3e94c400c .e .e) .e)) (.n 0x22ea62f0d44013 (.n 0x22ea62f09c4013 (.n 0x22e9f4a9c4260c .e .e) .e) (.n 0x22ea62f14c5620 .e .e)))) (.n 0x22ebf38880260c (.n 0x22ea63e9784013 (.n 0x22ea6389185613 (.n 0x22ea6388ac4013 (.n 0x22ea6388ac260c .e .e) .e) (.n 0x22ea63e880260c (.n 0x22ea6389785613 .e .e) .e)) (.n 0x22ebf2f0f4400c (.n 0x22ebb2f080260c (.n 0x22ea64f9c45613 .e .e) .e) (.n 0x22ebf2f14c400c .e .e))) (.n 0x22ec6531784013 (.n 0x22ebf531784013 (.n 0x22ebf4f9c4260c (.n 0x22ebf3e880260c .e .e) .e) (.n 0x22ec62f080260c .e .e)) (.n 0x22eef4f9f4400c (.n 0x22eef4f9c4560c (.n 0x22ed9531c45613 .e .e) .e) (.n 0x22eef531785620 .e .e))))))
private def dead_6_c1 : BST :=
  (.n 0x3653e5e259184013 (.n 0x3653e5e230e4400c (.n 0x3614c5e230ac4013 (.n 0x25117531785620 (.n 0x250a62f1185620 (.n 0x2509f38918560c (.n 0x2509f2f09c400c .e .e) .e) (.n 0x251174f9f4400c (.n 0x251174f9c4560c .e .e) .e)) (.n 0x3613e71230ac260c (.n 0x3613e5e230f4400c (.n 0x251175f978400c .e .e) .e) (.n 0x3613e7d23080260c .e .e))) (.n 0x3653e5e22880260c (.n 0x3653c71230ac260c (.n 0x3653c5e230f4400c (.n 0x3617e5e23080260c .e .e) .e) (.n 0x3653e5d230f4400c (.n 0x3653c7d23080260c .e .e) .e)) (.n 0x3653e5e230cc4013 (.n 0x3653e5e230ac4819 (.n 0x3653e5e230ac461a .e .e) .e) (.n 0x3653e5e230d04013 .e .e)))) (.n 0x3653e5e230f44a0c (.n 0x3653e5e230f44010 (.n 0x3653e5e230ec400c (.n 0x3653e5e230e86620 (.n 0x3653e5e230e8400c .e .e) .e) (.n 0x3653e5e230f4400c (.n 0x3653e5e230f0400c .e .e) .e)) (.n 0x3653e5e230f4440c (.n 0x3653e5e230f4401e (.n 0x3653e5e230f44019 .e .e) .e) (.n 0x3653e5e230f4460c .e .e))) (.n 0x3653e5e23108400c (.n 0x3653e5e230fc400c (.n 0x3653e5e230f8400c (.n 0x3653e5e230f46620 .e .e) .e) (.n 0x3653e5e23100400c .e .e)) (.n 0x3653e5e250ac401a (.n 0x3653e5e248f4400c (.n 0x3653e5e238cc4013 .e .e) .e) (.n 0x3653e5e250f4400c .e .e))))) (.n 0x3653e5e299306a20 (.n 0x3653e5e290ac400c (.n 0x3653e5e268f4400c (.n 0x3653e5e260c44013 (.n 0x3653e5e260ac4a13 (.n 0x3653e5e260ac4018 .e .e) .e) (.n 0x3653e5e260f4400b (.n 0x3653e5e260c84013 .e .e) .e)) (.n 0x3653e5e288ac480c (.n 0x3653e5e28118400c (.n 0x3653e5e27918400c .e .e) .e) (.n 0x3653e5e288f4400c .e .e))) (.n 0x3653e5e298cc4013 (.n 0x3653e5e298a4400c (.n 0x3653e5e298a0400c (.n 0x3653e5e2989c400c .e .e) .e) (.n 0x3653e5e298cc400c (.n 0x3653e5e298c4400c .e .e) .e)) (.n 0x3653e5e2990c400c (.n 0x3653e5e298cc5620 (.n 0x3653e5e298cc4e20 .e .e) .e) (.n 0x3653e5e299186620 .e .e)))) (.n 0x3653e5e2a94c8c0c (.n 0x3653e5e2a91c260c (.n 0x3653e5e2a9186613 (.n 0x3653e5e2a918260c (.n 0x3653e5e2a09c400c .e .e) .e) (.n 0x3653e5e2a9187a0c (.n 0x3653e5e2a918740c .e .e) .e)) (.n 0x3653e5e2a94c4e0c (.n 0x3653e5e2a94c400c (.n 0x3653e5e2a94c260c .e .e) .e) (.n 0x3653e5e2a94c560c .e .e))) (.n 0x3653e5e2d0f43a0c (.n 0x3653e5e2d0ac3c13 (.n 0x3653e5e2c918260c (.n 0x3653e5e2b118260c .e .e) .e) (.n 0x3653e5e2d0ac3e0c .e .e)) (.n 0x3653e5e2d15ca60c (.n 0x3653e5e2d110260c (.n 0x3653e5e2d10c260c .e .e) .e) (.n 0x3653e5f230f4400c .e .e))))))
private def dead_6_c2 : BST :=
  (.n 0x3653e71230e0260c (.n 0x3653e71230ac2c0c (.n 0x3653e6f2f1187a0c (.n 0x3653e64230ac4017 (.n 0x3653e62230f4400c (.n 0x3653e61230f4400c (.n 0x3653e61230ac401a .e .e) .e) (.n 0x3653e632f1187a20 (.n 0x3653e62260ac4013 .e .e) .e)) (.n 0x3653e67230f4400c (.n 0x3653e65230f4400c (.n 0x3653e64248ac4013 .e .e) .e) (.n 0x3653e6c230f4400c .e .e))) (.n 0x3653e71230ac240c (.n 0x3653e71230a0260c (.n 0x3653e712309c260c (.n 0x3653e70230ac260c .e .e) .e) (.n 0x3653e71230a8260c (.n 0x3653e71230a4260c .e .e) .e)) (.n 0x3653e71230ac2610 (.n 0x3653e71230ac260d (.n 0x3653e71230ac260c .e .e) .e) (.n 0x3653e71230ac2a0c .e .e)))) (.n 0x3653e71230bc260c (.n 0x3653e71230ac3c13 (.n 0x3653e71230ac3213 (.n 0x3653e71230ac300c (.n 0x3653e71230ac2e0c .e .e) .e) (.n 0x3653e71230ac360c (.n 0x3653e71230ac340a .e .e) .e)) (.n 0x3653e71230b4260c (.n 0x3653e71230b0260c (.n 0x3653e71230ac3e0c .e .e) .e) (.n 0x3653e71230b8260c .e .e))) (.n 0x3653e71230cc4013 (.n 0x3653e71230c8260c (.n 0x3653e71230c4260c (.n 0x3653e71230c0260c .e .e) .e) (.n 0x3653e71230cc260c .e .e)) (.n 0x3653e71230d44c13 (.n 0x3653e71230cc5613 (.n 0x3653e71230cc4e13 .e .e) .e) (.n 0x3653e71230d8260c .e .e))))) (.n 0x3653e71299184e0c (.n 0x3653e7123110260c (.n 0x3653e71230f4340c (.n 0x3653e71230e84e0c (.n 0x3653e71230e8400c (.n 0x3653e71230e8260c .e .e) .e) (.n 0x3653e71230f4220c (.n 0x3653e71230e8560c .e .e) .e)) (.n 0x3653e7123104260c (.n 0x3653e71230f44c0c (.n 0x3653e71230f4480c .e .e) .e) (.n 0x3653e712310c260c .e .e))) (.n 0x3653e71268ac260c (.n 0x3653e71250ac260c (.n 0x3653e71248ac260c (.n 0x3653e71240ac260c .e .e) .e) (.n 0x3653e71261186a13 (.n 0x3653e71260ac260b .e .e) .e)) (.n 0x3653e712989c400c (.n 0x3653e712989c260c (.n 0x3653e71288ac260c .e .e) .e) (.n 0x3653e71298ac4e0c .e .e)))) (.n 0x3653e712f1186613 (.n 0x3653e712b94c8c0c (.n 0x3653e71299187a0c (.n 0x3653e71299186a0c (.n 0x3653e7129918540c .e .e) .e) (.n 0x3653e712a918260c (.n 0x3653e7129930560c .e .e) .e)) (.n 0x3653e712d14c560c (.n 0x3653e712d1187a0c (.n 0x3653e712c118260c .e .e) .e) (.n 0x3653e712d918260c .e .e))) (.n 0x3653e72230ac260c (.n 0x3653e71319185613 (.n 0x3653e712f14c4e0c (.n 0x3653e712f118740c .e .e) .e) (.n 0x3653e7134118560c .e .e)) (.n 0x3653e7923080260c (.n 0x3653e7738918260c (.n 0x3653e74230ac260c .e .e) .e) (.n 0x3653e79230cc4013 .e .e))))))
private def dead_6_c3 : BST :=
  (.n 0x3653e7d319184013 (.n 0x3653e7d23080360c (.n 0x3653e7b29918400c (.n 0x3653e792a918260c (.n 0x3653e792989c400c (.n 0x3653e7929880260c (.n 0x3653e79230f4400c .e .e) .e) (.n 0x3653e7929918400c (.n 0x3653e79298ac400c .e .e) .e)) (.n 0x3653e7a23080260c (.n 0x3653e7938918260c (.n 0x3653e792f14c400c .e .e) .e) (.n 0x3653e7b23080260c .e .e))) (.n 0x3653e7d230802a0c (.n 0x3653e7d23080260c (.n 0x3653e7d23080240c (.n 0x3653e7c23080260c .e .e) .e) (.n 0x3653e7d23080280c (.n 0x3653e7d230802610 .e .e) .e)) (.n 0x3653e7d23080300c (.n 0x3653e7d230802e0c (.n 0x3653e7d230802c0c .e .e) .e) (.n 0x3653e7d230803213 .e .e)))) (.n 0x3653e7d24880260c (.n 0x3653e7d23090220c (.n 0x3653e7d23084260c (.n 0x3653e7d230803e0c (.n 0x3653e7d230803c13 .e .e) .e) (.n 0x3653e7d2308c260c (.n 0x3653e7d23088260c .e .e) .e)) (.n 0x3653e7d230e8400c (.n 0x3653e7d230cc4013 (.n 0x3653e7d23094260c .e .e) .e) (.n 0x3653e7d24080260c .e .e))) (.n 0x3653e7d2989c400c (.n 0x3653e7d26880260c (.n 0x3653e7d26080260b (.n 0x3653e7d25080260c .e .e) .e) (.n 0x3653e7d28880260c .e .e)) (.n 0x3653e7d2a918260c (.n 0x3653e7d2a118400c (.n 0x3653e7d29930400c .e .e) .e) (.n 0x3653e7d2d14c400c .e .e))))) (.n 0x3653e942a918260c (.n 0x3653e8838918260c (.n 0x3653e8023080260c (.n 0x3653e7d3894c8c0c (.n 0x3653e7d37918260c (.n 0x3653e7d34118400c .e .e) .e) (.n 0x3653e7f23080260c (.n 0x3653e7e23080260c .e .e) .e)) (.n 0x3653e8523080260c (.n 0x3653e8323080260c (.n 0x3653e8238918260c .e .e) .e) (.n 0x3653e872f118400c .e .e))) (.n 0x3653e8e3894c560c (.n 0x3653e8d2f0f4400c (.n 0x3653e8c23080260c (.n 0x3653e8b23080260c .e .e) .e) (.n 0x3653e8d3e880260c (.n 0x3653e8d388ac260c .e .e) .e)) (.n 0x3653e942309c260c (.n 0x3653e9423080260c (.n 0x3653e8e3e94c400c .e .e) .e) (.n 0x3653e94230ac260c .e .e)))) (.n 0x3653e953a918260c (.n 0x3653e95230f4400c (.n 0x3653e943c918260c (.n 0x3653e9438918260c (.n 0x3653e942f118260c .e .e) .e) (.n 0x3653e9523098260c (.n 0x3653e9523080260c .e .e) .e)) (.n 0x3653e9538918260c (.n 0x3653e952d118260c (.n 0x3653e9529918400c .e .e) .e) (.n 0x3653e953894c8c0c .e .e))) (.n 0x3653e9d2f1187a20 (.n 0x3653e984a918260c (.n 0x3653e983894c560c (.n 0x3653e9638918260c .e .e) .e) (.n 0x3653e9938918260c .e .e)) (.n 0x365405e230f4400c (.n 0x3653e9d3e9184013 (.n 0x3653e9d389185613 .e .e) .e) (.n 0x365407d23080260c .e .e))))))
private def dead_6_c4 : BST :=
  (.n 0x3654c5e230e84e20 (.n 0x3654c5e230ac4017 (.n 0x365487d23080260c (.n 0x365465e230f4400c (.n 0x365445e230f4400c (.n 0x365427d23080260c (.n 0x3654271230ac260c .e .e) .e) (.n 0x365447d23080260c (.n 0x3654471230ac260c .e .e) .e)) (.n 0x365485e230f4400c (.n 0x365467d23080260c (.n 0x3654671230ac260c .e .e) .e) (.n 0x3654871230ac260c .e .e))) (.n 0x3654c5e230a84013 (.n 0x3654c5e2309c4013 (.n 0x3654c5d230ac4013 (.n 0x3654a5e230ac4013 .e .e) .e) (.n 0x3654c5e230a44013 (.n 0x3654c5e230a04013 .e .e) .e)) (.n 0x3654c5e230ac4014 (.n 0x3654c5e230ac4013 (.n 0x3654c5e230ac4012 .e .e) .e) (.n 0x3654c5e230ac4016 .e .e)))) (.n 0x3654c5e230b84013 (.n 0x3654c5e230ac4613 (.n 0x3654c5e230ac401f (.n 0x3654c5e230ac401b (.n 0x3654c5e230ac4018 .e .e) .e) (.n 0x3654c5e230ac4413 (.n 0x3654c5e230ac4213 .e .e) .e)) (.n 0x3654c5e230b04013 (.n 0x3654c5e230ac4a13 (.n 0x3654c5e230ac4811 .e .e) .e) (.n 0x3654c5e230b44013 .e .e))) (.n 0x3654c5e230cc4013 (.n 0x3654c5e230c44013 (.n 0x3654c5e230c04013 (.n 0x3654c5e230bc4013 .e .e) .e) (.n 0x3654c5e230c84013 .e .e)) (.n 0x3654c5e230e8400c (.n 0x3654c5e230e04013 (.n 0x3654c5e230d84013 .e .e) .e) (.n 0x3654c5e230e84013 .e .e))))) (.n 0x3654c5e299305620 (.n 0x3654c5e250ac4013 (.n 0x3654c5e231044013 (.n 0x3654c5e230f4401a (.n 0x3654c5e230f4400a (.n 0x3654c5e230e85620 .e .e) .e) (.n 0x3654c5e230f44c20 (.n 0x3654c5e230f44820 .e .e) .e)) (.n 0x3654c5e240ac4013 (.n 0x3654c5e231104013 (.n 0x3654c5e2310c4013 .e .e) .e) (.n 0x3654c5e248ac4013 .e .e))) (.n 0x3654c5e298ac4e20 (.n 0x3654c5e288ac4013 (.n 0x3654c5e268ac4013 (.n 0x3654c5e261187a20 .e .e) .e) (.n 0x3654c5e2989c4013 (.n 0x3654c5e2989c400c .e .e) .e)) (.n 0x3654c5e299186a20 (.n 0x3654c5e299185420 (.n 0x3654c5e299184e20 .e .e) .e) (.n 0x3654c5e299187a20 .e .e)))) (.n 0x3654c5e2d9184013 (.n 0x3654c5e2b94c8c20 (.n 0x3654c5e2a9184e13 (.n 0x3654c5e2a9184013 (.n 0x3654c5e2a918260c .e .e) .e) (.n 0x3654c5e2b9184c13 (.n 0x3654c5e2a9185613 .e .e) .e)) (.n 0x3654c5e2d14c5620 (.n 0x3654c5e2d0ac3a13 (.n 0x3654c5e2c1184013 .e .e) .e) (.n 0x3654c5e2d15c8c13 .e .e))) (.n 0x3654c65230ac4013 (.n 0x3654c62230ac4013 (.n 0x3654c61230ac4013 (.n 0x3654c60230ac4013 .e .e) .e) (.n 0x3654c642f1187a20 .e .e)) (.n 0x3654c692f1187a20 (.n 0x3654c682f1185620 (.n 0x3654c67230ac4013 .e .e) .e) (.n 0x3654c6c230ac4013 .e .e))))))
private def dead_6_c5 : BST :=
  (.n 0x3654c712f15c8c13 (.n 0x3654c71230d4260c (.n 0x3654c71230ac2609 (.n 0x3654c71230ac2604 (.n 0x3654c71230ac2601 (.n 0x3654c712309c4013 (.n 0x3654c712309c260c .e .e) .e) (.n 0x3654c71230ac2603 (.n 0x3654c71230ac2602 .e .e) .e)) (.n 0x3654c71230ac2607 (.n 0x3654c71230ac2606 (.n 0x3654c71230ac2605 .e .e) .e) (.n 0x3654c71230ac2608 .e .e))) (.n 0x3654c71230ac3413 (.n 0x3654c71230ac260e (.n 0x3654c71230ac260b (.n 0x3654c71230ac260a .e .e) .e) (.n 0x3654c71230ac2611 (.n 0x3654c71230ac260f .e .e) .e)) (.n 0x3654c71230ac4c13 (.n 0x3654c71230ac4813 (.n 0x3654c71230ac3a13 .e .e) .e) (.n 0x3654c71230ac4e13 .e .e)))) (.n 0x3654c71299185620 (.n 0x3654c71230f45613 (.n 0x3654c71230f4260c (.n 0x3654c71230d45613 (.n 0x3654c71230d44013 .e .e) .e) (.n 0x3654c71230f44013 (.n 0x3654c71230f4400c .e .e) .e)) (.n 0x3654c7129918560c (.n 0x3654c71261185613 (.n 0x3654c71239185613 .e .e) .e) (.n 0x3654c71299185613 .e .e))) (.n 0x3654c712e1185613 (.n 0x3654c712b9185613 (.n 0x3654c712b9184013 (.n 0x3654c712b918260c .e .e) .e) (.n 0x3654c712d1185613 .e .e)) (.n 0x3654c712f1187a13 (.n 0x3654c712f1186a13 (.n 0x3654c712f1184e13 .e .e) .e) (.n 0x3654c712f14c8c2b .e .e))))) (.n 0x3654c7d389788c13 (.n 0x3654c7d230803413 (.n 0x3654c7923080260c (.n 0x3654c73389185613 (.n 0x3654c71349185613 (.n 0x3654c71321185613 .e .e) .e) (.n 0x3654c772f1184013 (.n 0x3654c75389185613 .e .e) .e)) (.n 0x3654c792f1184013 (.n 0x3654c79230ac4013 (.n 0x3654c792309c4013 .e .e) .e) (.n 0x3654c7d230802609 .e .e))) (.n 0x3654c7d321184013 (.n 0x3654c7d261184013 (.n 0x3654c7d230f4400c (.n 0x3654c7d230984013 .e .e) .e) (.n 0x3654c7d2f14c8c20 (.n 0x3654c7d29918400c .e .e) .e)) (.n 0x3654c7d389184013 (.n 0x3654c7d38918260c (.n 0x3654c7d349184013 .e .e) .e) (.n 0x3654c7d389185613 .e .e)))) (.n 0x3654c95389185613 (.n 0x3654c8e3e9184013 (.n 0x3654c8d2f0ac4013 (.n 0x3654c882f1184013 (.n 0x3654c822f1184013 .e .e) .e) (.n 0x3654c8e389185613 (.n 0x3654c8e2f14c5620 .e .e) .e)) (.n 0x3654c9538918260c (.n 0x3654c952f1184013 (.n 0x3654c9523080260c .e .e) .e) (.n 0x3654c95389184013 .e .e))) (.n 0x3654c9f2f14c4e20 (.n 0x3654c9a389185613 (.n 0x3654c98389185613 (.n 0x3654c95389788c13 .e .e) .e) (.n 0x3654c9f2f1187420 .e .e)) (.n 0x3654c9f389186a13 (.n 0x3654c9f389184e13 (.n 0x3654c9f2f1548c13 .e .e) .e) (.n 0x3654c9f389187a13 .e .e))))))
private def dead_6_c6 : BST :=
  (.n 0x3657671230ac260c (.n 0x3655e9f3e918260c (.n 0x365527d23080260c (.n 0x3654e9f3e918400c (.n 0x3654c9f3e9c48c13 (.n 0x3654c9f3c9184013 (.n 0x3654c9f3895c8c13 .e .e) .e) (.n 0x3654e9f38918560c (.n 0x3654c9f4a9c48c13 .e .e) .e)) (.n 0x365525e230f4400c (.n 0x365525e230ac480c (.n 0x3654ea62f1185620 .e .e) .e) (.n 0x3655271230ac260c .e .e))) (.n 0x3655a5e2d0ac260c (.n 0x365565e230ac4013 (.n 0x36554a6389185613 (.n 0x365549f389187a0c .e .e) .e) (.n 0x3655a5e230f4400c (.n 0x36558a6389185613 .e .e) .e)) (.n 0x3655c5e230ac4013 (.n 0x3655a7d23080260c (.n 0x3655a71230ac260c .e .e) .e) (.n 0x3655e9f2f1187a0c .e .e)))) (.n 0x365765e230cc4013 (.n 0x36560a6389185613 (.n 0x365605e268ac260c (.n 0x365605e230ac360c (.n 0x3655ea62f1185613 .e .e) .e) (.n 0x365609f389187a0c (.n 0x365607d2304c1c0c .e .e) .e)) (.n 0x3656aa62f1184013 (.n 0x3656a9f38918260c (.n 0x36566a6389185613 .e .e) .e) (.n 0x365765e23080260c .e .e))) (.n 0x365765e298ac400c (.n 0x365765e29880260c (.n 0x365765e230f4400c (.n 0x365765e230e8400c .e .e) .e) (.n 0x365765e2989c400c .e .e)) (.n 0x365767123080260c (.n 0x365765e2a918260c (.n 0x365765e29918400c .e .e) .e) (.n 0x36576712309c260c .e .e))))) (.n 0x3657e5e23080340a (.n 0x3657e5d23080260c (.n 0x36576a62f1184013 (.n 0x365767d23080260c (.n 0x365767923080260c (.n 0x36576712f118260c .e .e) .e) (.n 0x365769f38918260c (.n 0x365769f2f14c400c .e .e) .e)) (.n 0x3657a5e29918400c (.n 0x3657a5e23080260c (.n 0x365785e23080260c .e .e) .e) (.n 0x3657c5e23080260c .e .e))) (.n 0x3657e5e230802a0c (.n 0x3657e5e23080260d (.n 0x3657e5e23080260c (.n 0x3657e5e23080240c .e .e) .e) (.n 0x3657e5e23080280c (.n 0x3657e5e230802610 .e .e) .e)) (.n 0x3657e5e23080300c (.n 0x3657e5e230802e0c (.n 0x3657e5e230802c0c .e .e) .e) (.n 0x3657e5e230803213 .e .e)))) (.n 0x3657e5e25080260c (.n 0x3657e5e23094260c (.n 0x3657e5e230803e0c (.n 0x3657e5e230803c13 (.n 0x3657e5e23080360c .e .e) .e) (.n 0x3657e5e2308c260c (.n 0x3657e5e23088260c .e .e) .e)) (.n 0x3657e5e24080260c (.n 0x3657e5e230e8400c (.n 0x3657e5e230cc4013 .e .e) .e) (.n 0x3657e5e24880260c .e .e))) (.n 0x3657e5e2a118400c (.n 0x3657e5e2989c400c (.n 0x3657e5e28880260c (.n 0x3657e5e26880260c .e .e) .e) (.n 0x3657e5e29930400c .e .e)) (.n 0x3657e5e2d14c400c (.n 0x3657e5e2d074260c (.n 0x3657e5e2a918260c .e .e) .e) (.n 0x3657e5f23080260c .e .e))))))
private def dead_6_c7 : BST :=
  (.n 0x3658aa62f1184013 (.n 0x3657e9d2f1184013 (.n 0x3657e7123090260c (.n 0x3657e6723080260c (.n 0x3657e632f1184013 (.n 0x3657e6223080260c (.n 0x3657e6123080260c .e .e) .e) (.n 0x3657e6523080260c (.n 0x3657e64230802609 .e .e) .e)) (.n 0x3657e6f2f118260c (.n 0x3657e6c23080260c (.n 0x3657e682f118400c .e .e) .e) (.n 0x3657e712304c1c0c .e .e))) (.n 0x3657e7d230f4400c (.n 0x3657e7129918400c (.n 0x3657e71230f4400c (.n 0x3657e7123098260c .e .e) .e) (.n 0x3657e7923080260c (.n 0x3657e712d118260c .e .e) .e)) (.n 0x3657e8e2f14c400c (.n 0x3657e8d2f080260c (.n 0x3657e7d29918400c .e .e) .e) (.n 0x3657e9523080260c .e .e)))) (.n 0x3657eb038918260c (.n 0x3657ea6389788c13 (.n 0x3657ea638918260c (.n 0x3657ea62f14c8c20 (.n 0x3657e9f3894c8c0c .e .e) .e) (.n 0x3657ea6389185613 (.n 0x3657ea6389184013 .e .e) .e)) (.n 0x3657eaa38918260c (.n 0x3657ea72f118400c (.n 0x3657ea64f9c48c13 .e .e) .e) (.n 0x3657eaf2f118260c .e .e))) (.n 0x3658a5e23080260c (.n 0x365845e23080260c (.n 0x365825e23080260c (.n 0x365805e23080260c .e .e) .e) (.n 0x365865e23080260c .e .e)) (.n 0x3658a5e230cc4013 (.n 0x3658a5e230ac4013 (.n 0x3658a5e2309c4013 .e .e) .e) (.n 0x3658a9f2f1184013 .e .e))))) (.n 0x36596a62f1184013 (.n 0x3658ca62f14c8c20 (.n 0x3658c5e29918400c (.n 0x3658c5e230984013 (.n 0x3658c5e23080260c (.n 0x3658abb2f1184013 .e .e) .e) (.n 0x3658c5e261184013 (.n 0x3658c5e230f4400c .e .e) .e)) (.n 0x3658c9f38918260c (.n 0x3658c7d23080260c (.n 0x3658c7123080260c .e .e) .e) (.n 0x3658ca62f1184013 .e .e))) (.n 0x3658cb32f1184013 (.n 0x3658ca6389185613 (.n 0x3658ca6389184013 (.n 0x3658ca638918260c .e .e) .e) (.n 0x3658ca64f9c48c13 (.n 0x3658ca6389788c13 .e .e) .e)) (.n 0x365949f38918260c (.n 0x365925e23080260c (.n 0x365909f2f118400c .e .e) .e) (.n 0x36594a62f1184013 .e .e)))) (.n 0x365a0a6389185613 (.n 0x3659c5e23080260c (.n 0x365989f3e880260c (.n 0x365989f388ac260c (.n 0x365989f2f0f4400c .e .e) .e) (.n 0x36598bf2f080260c (.n 0x36598a62f0ac4013 .e .e) .e)) (.n 0x365a09f3e94c400c (.n 0x365a09f3894c560c (.n 0x3659e5e23080260c .e .e) .e) (.n 0x365a0a62f14c5620 .e .e))) (.n 0x365a6c62f1184013 (.n 0x365a6a62f14c5620 (.n 0x365a0bf38918260c (.n 0x365a0bf2f14c400c .e .e) .e) (.n 0x365a6a6389185613 .e .e)) (.n 0x365aea62f1184013 (.n 0x365aaa62f1184013 (.n 0x365aa9f38918260c .e .e) .e) (.n 0x3693e5e230f4400c .e .e))))))
private def dead_6_c8 : BST :=
  (.n 0x3955e5e230ac260c (.n 0x3813e71230ac260c (.n 0x3753e5c230f4400c (.n 0x3713e64230ac4013 (.n 0x36db2a6230ac4013 (.n 0x36db29f230f4400c (.n 0x3694c5e230ac4013 .e .e) .e) (.n 0x3713e5e230f4400c (.n 0x36db2bf23080260c .e .e) .e)) (.n 0x3714c5e230ac4013 (.n 0x3713e7d23080260c (.n 0x3713e71230ac260c .e .e) .e) (.n 0x3717e5e23080260c .e .e))) (.n 0x3793e71230ac260c (.n 0x375b2a6389185613 (.n 0x3754c5c230ac4013 (.n 0x3753e63230ac4013 .e .e) .e) (.n 0x3793e5e230f4400c (.n 0x375b2a63e9184013 .e .e) .e)) (.n 0x3797e5e23080260c (.n 0x3794c5e230ac4013 (.n 0x3793e7d23080260c .e .e) .e) (.n 0x3813e5e230f4400c .e .e)))) (.n 0x38db27d23080260c (.n 0x389b2a6389185613 (.n 0x3817e5e23080260c (.n 0x3814c5e230ac4013 (.n 0x3813e7d23080260c .e .e) .e) (.n 0x389b2a62f1187a20 (.n 0x389b29f389186a13 .e .e) .e)) (.n 0x38db25e230f4400c (.n 0x389b2c62f1184013 (.n 0x389b2a63e9184013 .e .e) .e) (.n 0x38db271230ac260c .e .e))) (.n 0x3914c5e230ac4013 (.n 0x3913e71230ac260c (.n 0x3913e5e230f4400c (.n 0x38dba4615880260c .e .e) .e) (.n 0x3913e7d23080260c .e .e)) (.n 0x395345e230f4400c (.n 0x3917e5e23080260c (.n 0x391605e230ac260c .e .e) .e) (.n 0x3953471230ac260c .e .e))))) (.n 0x3bd3e5e230ac400c (.n 0x3ad3e7d23080260c (.n 0x3a5b2a6389185613 (.n 0x395b64615880260c (.n 0x395b2bf38918260c (.n 0x395b2a6389185613 .e .e) .e) (.n 0x3a1b25e230ac4013 (.n 0x399b2a6389185613 .e .e) .e)) (.n 0x3ad3e5e230f4400c (.n 0x3a9b2c62f1184013 (.n 0x3a9b2a6389185613 .e .e) .e) (.n 0x3ad3e71230ac260c .e .e))) (.n 0x3bd3e5d230ac400c (.n 0x3b53e5e230ac400c (.n 0x3ad7e5e23080260c (.n 0x3ad4c5e230ac4013 .e .e) .e) (.n 0x3bd3c5e230ac400c (.n 0x3b93e5e230ac400c .e .e) .e)) (.n 0x3bd3e5e230a4400c (.n 0x3bd3e5e230a0400c (.n 0x3bd3e5e2309c400c .e .e) .e) (.n 0x3bd3e5e230a8400c .e .e)))) (.n 0x3bd3e5e230b8400c (.n 0x3bd3e5e230ac440c (.n 0x3bd3e5e230ac4019 (.n 0x3bd3e5e230ac4010 (.n 0x3bd3e5e230ac400d .e .e) .e) (.n 0x3bd3e5e230ac420c (.n 0x3bd3e5e230ac401e .e .e) .e)) (.n 0x3bd3e5e230b0400c (.n 0x3bd3e5e230ac4a0c (.n 0x3bd3e5e230ac460c .e .e) .e) (.n 0x3bd3e5e230b4400c .e .e))) (.n 0x3bd3e5e230cc400c (.n 0x3bd3e5e230c4400c (.n 0x3bd3e5e230c0400c (.n 0x3bd3e5e230bc400c .e .e) .e) (.n 0x3bd3e5e230c8400c .e .e)) (.n 0x3bd3e5e230cc5620 (.n 0x3bd3e5e230cc4e20 (.n 0x3bd3e5e230cc4013 .e .e) .e) (.n 0x3bd3e5e230d44c20 .e .e))))))
private def dead_6_c9 : BST :=
  (.n 0x3bd3e71230ac180b (.n 0x3bd3e5f230ac400c (.n 0x3bd3e5e268ac400c (.n 0x3bd3e5e2389c400c (.n 0x3bd3e5e23104400c (.n 0x3bd3e5e230e8400c (.n 0x3bd3e5e230e0400c .e .e) .e) (.n 0x3bd3e5e23110400c (.n 0x3bd3e5e2310c400c .e .e) .e)) (.n 0x3bd3e5e250ac400c (.n 0x3bd3e5e248ac400c (.n 0x3bd3e5e240ac400c .e .e) .e) (.n 0x3bd3e5e261186a20 .e .e))) (.n 0x3bd3e5e2a918560c (.n 0x3bd3e5e2a918260c (.n 0x3bd3e5e2989c400c (.n 0x3bd3e5e288ac400c .e .e) .e) (.n 0x3bd3e5e2a9184e0c (.n 0x3bd3e5e2a918400c .e .e) .e)) (.n 0x3bd3e5e2d15c8c0c (.n 0x3bd3e5e2c118400c (.n 0x3bd3e5e2b9184c0c .e .e) .e) (.n 0x3bd3e5e2d918400c .e .e)))) (.n 0x3bd3e71230ac1801 (.n 0x3bd3e67230ac400c (.n 0x3bd3e632f1185620 (.n 0x3bd3e62230ac400c (.n 0x3bd3e61230ac400c .e .e) .e) (.n 0x3bd3e65230ac400c (.n 0x3bd3e64230ac4009 .e .e) .e)) (.n 0x3bd3e712309c260c (.n 0x3bd3e6f2f118560c (.n 0x3bd3e6c230ac400c .e .e) .e) (.n 0x3bd3e712309c400c .e .e))) (.n 0x3bd3e71230ac1806 (.n 0x3bd3e71230ac1804 (.n 0x3bd3e71230ac1803 (.n 0x3bd3e71230ac1802 .e .e) .e) (.n 0x3bd3e71230ac1805 .e .e)) (.n 0x3bd3e71230ac1809 (.n 0x3bd3e71230ac1808 (.n 0x3bd3e71230ac1807 .e .e) .e) (.n 0x3bd3e71230ac180a .e .e))))) (.n 0x3bd3e712f1184e0c (.n 0x3bd3e71230f4260c (.n 0x3bd3e71230ac4c0c (.n 0x3bd3e71230ac340c (.n 0x3bd3e71230ac220c (.n 0x3bd3e71230ac1c0c .e .e) .e) (.n 0x3bd3e71230ac480c (.n 0x3bd3e71230ac3a0c .e .e) .e)) (.n 0x3bd3e71230d4400c (.n 0x3bd3e71230d4260c (.n 0x3bd3e71230ac4e0c .e .e) .e) (.n 0x3bd3e71230d4560c .e .e))) (.n 0x3bd3e712b918260c (.n 0x3bd3e7123918560c (.n 0x3bd3e71230f4560c (.n 0x3bd3e71230f4400c .e .e) .e) (.n 0x3bd3e7129918560c (.n 0x3bd3e7126118560c .e .e) .e)) (.n 0x3bd3e712d118560c (.n 0x3bd3e712b918560c (.n 0x3bd3e712b918400c .e .e) .e) (.n 0x3bd3e712e118560c .e .e)))) (.n 0x3bd3e792309c400c (.n 0x3bd3e7134918560c (.n 0x3bd3e712f15c8c0c (.n 0x3bd3e712f1187a0c (.n 0x3bd3e712f1186a0c .e .e) .e) (.n 0x3bd3e7133118560c (.n 0x3bd3e7132118560c .e .e) .e)) (.n 0x3bd3e772f118400c (.n 0x3bd3e7538918560c (.n 0x3bd3e7338918560c .e .e) .e) (.n 0x3bd3e7923080260c .e .e))) (.n 0x3bd3e7d38918260c (.n 0x3bd3e7d2e118400c (.n 0x3bd3e792f118400c (.n 0x3bd3e79230ac400c .e .e) .e) (.n 0x3bd3e7d32118400c .e .e)) (.n 0x3bd3e7d389788c0c (.n 0x3bd3e7d38918560c (.n 0x3bd3e7d38918400c .e .e) .e) (.n 0x3bd3e822f118400c .e .e))))))
private def dead_6_c10 : BST :=
  (.n 0x3bd4c5e261185620 (.n 0x3bd4c5e230ac4005 (.n 0x3bd3e9d2f1185620 (.n 0x3bd3e9538918400c (.n 0x3bd3e8e3e918400c (.n 0x3bd3e8e38918560c (.n 0x3bd3e8d2f0ac400c .e .e) .e) (.n 0x3bd3e9538918260c (.n 0x3bd3e952f118400c .e .e) .e)) (.n 0x3bd3e9838918560c (.n 0x3bd3e95389788c0c (.n 0x3bd3e9538918560c .e .e) .e) (.n 0x3bd3e9a38918560c .e .e))) (.n 0x3bd4c5e2309c4013 (.n 0x3bd465e230ac400c (.n 0x3bd445e230ac400c (.n 0x3bd405e230ac400c .e .e) .e) (.n 0x3bd4c5e2309c400c (.n 0x3bd485e230ac400c .e .e) .e)) (.n 0x3bd4c5e230ac4003 (.n 0x3bd4c5e230ac4002 (.n 0x3bd4c5e230ac4001 .e .e) .e) (.n 0x3bd4c5e230ac4004 .e .e)))) (.n 0x3bd4c5e230ac4820 (.n 0x3bd4c5e230ac400b (.n 0x3bd4c5e230ac4008 (.n 0x3bd4c5e230ac4007 (.n 0x3bd4c5e230ac4006 .e .e) .e) (.n 0x3bd4c5e230ac400a (.n 0x3bd4c5e230ac4009 .e .e) .e)) (.n 0x3bd4c5e230ac401a (.n 0x3bd4c5e230ac4011 (.n 0x3bd4c5e230ac400e .e .e) .e) (.n 0x3bd4c5e230ac401d .e .e))) (.n 0x3bd4c5e230d45620 (.n 0x3bd4c5e230d4400c (.n 0x3bd4c5e230ac4e20 (.n 0x3bd4c5e230ac4c20 .e .e) .e) (.n 0x3bd4c5e230d44013 .e .e)) (.n 0x3bd4c5e230f45620 (.n 0x3bd4c5e230f44013 (.n 0x3bd4c5e230f4400c .e .e) .e) (.n 0x3bd4c5e239185620 .e .e))))) (.n 0x3bd4c9f2f1186a20 (.n 0x3bd4c71230ac4013 (.n 0x3bd4c5e2e1185620 (.n 0x3bd4c5e2b9184013 (.n 0x3bd4c5e2b918400c (.n 0x3bd4c5e299185620 .e .e) .e) (.n 0x3bd4c5e2d1185620 (.n 0x3bd4c5e2b9185620 .e .e) .e)) (.n 0x3bd4c71230ac260c (.n 0x3bd4c692f1185620 (.n 0x3bd4c642f1185620 .e .e) .e) (.n 0x3bd4c71230ac400c .e .e))) (.n 0x3bd4c7d2f1185620 (.n 0x3bd4c712f1185620 (.n 0x3bd4c712f1185613 (.n 0x3bd4c712f118560c .e .e) .e) (.n 0x3bd4c7d2f1184013 (.n 0x3bd4c7d2f118400c .e .e) .e)) (.n 0x3bd4c9b2f1185620 (.n 0x3bd4c9a2f1185620 (.n 0x3bd4c8e2f1185620 .e .e) .e) (.n 0x3bd4c9f2f1184e20 .e .e)))) (.n 0x3bd58a62f1185620 (.n 0x3bd4c9f389788c2b (.n 0x3bd4c9f38918560c (.n 0x3bd4c9f2f15c8c20 (.n 0x3bd4c9f2f1187a20 .e .e) .e) (.n 0x3bd4c9f389185620 (.n 0x3bd4c9f389185613 .e .e) .e)) (.n 0x3bd549f38918560c (.n 0x3bd525e230ac400c (.n 0x3bd4c9f3e9788c20 .e .e) .e) (.n 0x3bd54a62f1185620 .e .e))) (.n 0x3bd60a62f1185620 (.n 0x3bd605e230ac1c0c (.n 0x3bd5e9f2f118560c (.n 0x3bd5a5e230ac400c .e .e) .e) (.n 0x3bd609f38918560c .e .e)) (.n 0x3bd765e23080260c (.n 0x3bd6a9f2f118400c (.n 0x3bd66a62f1185620 .e .e) .e) (.n 0x3bd765e2309c400c .e .e))))))
private def dead_6_c11 : BST :=
  (.n 0x3bdb2a63e9788c20 (.n 0x3bda6a62f1185620 (.n 0x3bd7eb02f118400c (.n 0x3bd7e9f389788c0c (.n 0x3bd7e9f38918260c (.n 0x3bd7e9a2f118400c (.n 0x3bd769f2f118400c .e .e) .e) (.n 0x3bd7e9f38918560c (.n 0x3bd7e9f38918400c .e .e) .e)) (.n 0x3bd7ea62f1185620 (.n 0x3bd7ea62f1184013 (.n 0x3bd7ea62f118400c .e .e) .e) (.n 0x3bd7ea64f9788c20 .e .e))) (.n 0x3bd949f2f118400c (.n 0x3bd8ca62f1184013 (.n 0x3bd8ca62f118400c (.n 0x3bd8c9f2f118400c .e .e) .e) (.n 0x3bd8ca64f9788c20 (.n 0x3bd8ca62f1185620 .e .e) .e)) (.n 0x3bda0a62f1185620 (.n 0x3bda09f38918560c (.n 0x3bd989f2f0ac400c .e .e) .e) (.n 0x3bda0bf2f118400c .e .e)))) (.n 0x3bdb29f4a9c48c0c (.n 0x3bdb29f389187a0c (.n 0x3bdb29f2f1548c0c (.n 0x3bdb29f2f1186620 (.n 0x3bdaa9f2f118400c .e .e) .e) (.n 0x3bdb29f389186a0c (.n 0x3bdb29f389184e0c .e .e) .e)) (.n 0x3bdb29f3e9c48c0c (.n 0x3bdb29f3c918400c (.n 0x3bdb29f3895c8c0c .e .e) .e) (.n 0x3bdb29f4a918400c .e .e))) (.n 0x3bdb2a638918560c (.n 0x3bdb2a62f1187a20 (.n 0x3bdb2a62f1186a20 (.n 0x3bdb2a62f1184e20 .e .e) .e) (.n 0x3bdb2a62f15c8c20 .e .e)) (.n 0x3bdb2a6389788c2b (.n 0x3bdb2a6389185620 (.n 0x3bdb2a6389185613 .e .e) .e) (.n 0x3bdb2a63e918400c .e .e))))) (.n 0x3bdcaa62f1185620 (.n 0x3bdba9f3e918400c (.n 0x3bdb2bf531788c20 (.n 0x3bdb2bf38918400c (.n 0x3bdb2bb2f118400c (.n 0x3bdb2a64f9c48c2b .e .e) .e) (.n 0x3bdb2bf4f9c48c0c (.n 0x3bdb2bf3e918400c .e .e) .e)) (.n 0x3bdb69f230ac400c (.n 0x3bdb2c6531788c20 (.n 0x3bdb2c62f118400c .e .e) .e) (.n 0x3bdba9f38918560c .e .e))) (.n 0x3bdc4a62f1185620 (.n 0x3bdc49f2f1186a20 (.n 0x3bdbabf2f118400c (.n 0x3bdbaa62f1185620 .e .e) .e) (.n 0x3bdc49f3e918400c (.n 0x3bdc49f38918560c .e .e) .e)) (.n 0x3bdca9f38918560c (.n 0x3bdc65e230ac400c (.n 0x3bdc4bf2f118400c .e .e) .e) (.n 0x3bdca9f3e918400c .e .e)))) (.n 0x3c93e5e230ac400c (.n 0x3bdd2a62f1185620 (.n 0x3bdcc9f3e918400c (.n 0x3bdcc9f38918560c (.n 0x3bdcabf2f118400c .e .e) .e) (.n 0x3bdccbf2f118400c (.n 0x3bdcca62f1185620 .e .e) .e)) (.n 0x3c5de9f38918560c (.n 0x3c13e5e230ac400c (.n 0x3bdd4a62f1185620 .e .e) .e) (.n 0x3c5dea62f1185620 .e .e))) (.n 0x3d9dea62f1185620 (.n 0x3d53e5e230ac400c (.n 0x3cddea62f1185620 (.n 0x3cdde9f38918560c .e .e) .e) (.n 0x3d9de9f38918560c .e .e)) (.n 0x3e93e71230ac260c (.n 0x3e93e5e230f4400c (.n 0x3e5dea62f1185620 .e .e) .e) (.n 0x3e93e7d23080260c .e .e))))))
private def dead_6_c12 : BST :=
  (.n 0x441b2a62f1184013 (.n 0x419b2a6389185613 (.n 0x3f9dea62f1185620 (.n 0x3f9b2a6389185613 (.n 0x3f9b29f389187a0c (.n 0x3f53e5e230ac400c (.n 0x3e97e5e23080260c .e .e) .e) (.n 0x3f9b2a62f15c8c13 (.n 0x3f9b29f4a918260c .e .e) .e)) (.n 0x3f9de9f38918560c (.n 0x3f9de9f2f15c8c0c (.n 0x3f9b2bf38918260c .e .e) .e) (.n 0x3f9de9f3e918400c .e .e))) (.n 0x405b2a6389185613 (.n 0x401b2a6389185613 (.n 0x3fdb29f230ac260c (.n 0x3f9debf2f118400c .e .e) .e) (.n 0x405b29f4a918260c (.n 0x401de9f38918560c .e .e) .e)) (.n 0x409dea62f1185620 (.n 0x409de9f38918560c (.n 0x405de9f38918560c .e .e) .e) (.n 0x411de9f38918560c .e .e)))) (.n 0x41d4c5e2309c4013 (.n 0x41d3e5e2a918260c (.n 0x41d3e5e230f4400c (.n 0x41d3e5e230e8400c (.n 0x41d3e5e230cc4013 .e .e) .e) (.n 0x41d3e5e298ac400c (.n 0x41d3e5e2989c400c .e .e) .e)) (.n 0x41d3e7923080260c (.n 0x41d3e71230ac260c (.n 0x41d3e712309c260c .e .e) .e) (.n 0x41d3e7d23080260c .e .e))) (.n 0x421de9f38918560c (.n 0x41d7e5e23080260c (.n 0x41d765e23080260c (.n 0x41d4c5e230ac4013 .e .e) .e) (.n 0x421b2a6389185613 .e .e)) (.n 0x439b25e23080260c (.n 0x429b29f23080260c (.n 0x421dea62f1185620 .e .e) .e) (.n 0x441b29f38918260c .e .e))))) (.n 0x45d3e5e158802a0c (.n 0x45d3c5e15880260c (.n 0x451b29f3e918400c (.n 0x44d3e5e2309c400c (.n 0x449b2a62f1184013 (.n 0x441de9f2f118400c .e .e) .e) (.n 0x44d3e5e230e8400c (.n 0x44d3e5e230ac400c .e .e) .e)) (.n 0x451dea62f1185620 (.n 0x451de9f38918560c (.n 0x451b2bf2f118400c .e .e) .e) (.n 0x4593e5e15880260c .e .e))) (.n 0x45d3e5e15880240c (.n 0x45d3e5e14080260c (.n 0x45d3e5e13880260c (.n 0x45d3e5d15880260c .e .e) .e) (.n 0x45d3e5e15080260c (.n 0x45d3e5e14880260c .e .e) .e)) (.n 0x45d3e5e158802610 (.n 0x45d3e5e15880260d (.n 0x45d3e5e15880260c .e .e) .e) (.n 0x45d3e5e15880280c .e .e)))) (.n 0x45d3e5e15894260c (.n 0x45d3e5e158803c13 (.n 0x45d3e5e15880300c (.n 0x45d3e5e158802e0c (.n 0x45d3e5e158802c0c .e .e) .e) (.n 0x45d3e5e15880360c (.n 0x45d3e5e158803213 .e .e) .e)) (.n 0x45d3e5e15888260c (.n 0x45d3e5e15884260c (.n 0x45d3e5e158803e0c .e .e) .e) (.n 0x45d3e5e1588c260c .e .e))) (.n 0x45d3e5e18880260c (.n 0x45d3e5e17880260c (.n 0x45d3e5e16880260c (.n 0x45d3e5e16080260c .e .e) .e) (.n 0x45d3e5e18080260c .e .e)) (.n 0x45d3e5e1989c4013 (.n 0x45d3e5e19880260c (.n 0x45d3e5e19080260c .e .e) .e) (.n 0x45d3e5e198ac4013 .e .e))))))
private def dead_6_c13 : BST :=
  (.n 0x45d3e711584c1804 (.n 0x45d3e5e2b898260c (.n 0x45d3e5e238f4400c (.n 0x45d3e5e1e8d4400c (.n 0x45d3e5e1d09c400c (.n 0x45d3e5e1c080260c (.n 0x45d3e5e1b080260c .e .e) .e) (.n 0x45d3e5e1e89c400c (.n 0x45d3e5e1d0ac400c .e .e) .e)) (.n 0x45d3e5e230cc4013 (.n 0x45d3e5e22080260c (.n 0x45d3e5e21880260c .e .e) .e) (.n 0x45d3e5e230e8400c .e .e))) (.n 0x45d3e5e2a0ac400c (.n 0x45d3e5e2989c400c (.n 0x45d3e5e260f4400c (.n 0x45d3e5e260d44013 .e .e) .e) (.n 0x45d3e5e298d4400c (.n 0x45d3e5e298a8400c .e .e) .e)) (.n 0x45d3e5e2a8ac260c (.n 0x45d3e5e2a89c260c (.n 0x45d3e5e2a880260c .e .e) .e) (.n 0x45d3e5e2a918260c .e .e)))) (.n 0x45d3e64158802609 (.n 0x45d3e5f15880260c (.n 0x45d3e5e2d0f4400c (.n 0x45d3e5e2b94c400c (.n 0x45d3e5e2b8f4400c .e .e) .e) (.n 0x45d3e5e2d880260c (.n 0x45d3e5e2d15c260c .e .e) .e)) (.n 0x45d3e6215880260c (.n 0x45d3e6115880260c (.n 0x45d3e6015880260c .e .e) .e) (.n 0x45d3e632f0ac4013 .e .e))) (.n 0x45d3e6f2f0ac260c (.n 0x45d3e682f0ac400c (.n 0x45d3e6715880260c (.n 0x45d3e6515880260c .e .e) .e) (.n 0x45d3e6c15880260c .e .e)) (.n 0x45d3e711584c1802 (.n 0x45d3e711584c1801 (.n 0x45d3e7113880260c .e .e) .e) (.n 0x45d3e711584c1803 .e .e))))) (.n 0x45d3e71230f4400c (.n 0x45d3e7115874260c (.n 0x45d3e711584c180a (.n 0x45d3e711584c1807 (.n 0x45d3e711584c1806 (.n 0x45d3e711584c1805 .e .e) .e) (.n 0x45d3e711584c1809 (.n 0x45d3e711584c1808 .e .e) .e)) (.n 0x45d3e711584c220c (.n 0x45d3e711584c1c0c (.n 0x45d3e711584c180b .e .e) .e) (.n 0x45d3e7115868260c .e .e))) (.n 0x45d3e711e8ac260c (.n 0x45d3e711589c260c (.n 0x45d3e7115898260c (.n 0x45d3e7115890260c .e .e) .e) (.n 0x45d3e711a8ac260c (.n 0x45d3e711a880260c .e .e) .e)) (.n 0x45d3e71230d4260c (.n 0x45d3e712309c260c (.n 0x45d3e711e8ac400c .e .e) .e) (.n 0x45d3e71230f4260c .e .e)))) (.n 0x45d3e712f09c260c (.n 0x45d3e712b880260c (.n 0x45d3e71298ac260c (.n 0x45d3e71260ac260c (.n 0x45d3e71238ac260c .e .e) .e) (.n 0x45d3e7129918560c (.n 0x45d3e71298ac400c .e .e) .e)) (.n 0x45d3e712d0ac260c (.n 0x45d3e712b918260c (.n 0x45d3e712b8ac260c .e .e) .e) (.n 0x45d3e712e0ac260c .e .e))) (.n 0x45d3e71348ac260c (.n 0x45d3e712f15c260c (.n 0x45d3e712f14c560c (.n 0x45d3e712f0d4260c .e .e) .e) (.n 0x45d3e71320ac260c .e .e)) (.n 0x45d3e75388ac260c (.n 0x45d3e73388ac260c (.n 0x45d3e71358ac260c .e .e) .e) (.n 0x45d3e762f080260c .e .e))))))
private def dead_6_c14 : BST :=
  (.n 0x45d3e7d3b080260c (.n 0x45d3e7d13880260c (.n 0x45d3e7d1004c1807 (.n 0x45d3e7d1004c1802 (.n 0x45d3e7923080260c (.n 0x45d3e7915880260c (.n 0x45d3e7913880260c .e .e) .e) (.n 0x45d3e7d1004c1801 (.n 0x45d3e792f080260c .e .e) .e)) (.n 0x45d3e7d1004c1805 (.n 0x45d3e7d1004c1804 (.n 0x45d3e7d1004c1803 .e .e) .e) (.n 0x45d3e7d1004c1806 .e .e))) (.n 0x45d3e7d1004c220c (.n 0x45d3e7d1004c180a (.n 0x45d3e7d1004c1809 (.n 0x45d3e7d1004c1808 .e .e) .e) (.n 0x45d3e7d1004c1c0c (.n 0x45d3e7d1004c180b .e .e) .e)) (.n 0x45d3e7d12080260c (.n 0x45d3e7d10074260c (.n 0x45d3e7d10068260c .e .e) .e) (.n 0x45d3e7d13080260c .e .e)))) (.n 0x45d3e7d2d080260c (.n 0x45d3e7d26080260c (.n 0x45d3e7d1e8ac400c (.n 0x45d3e7d1e880260c (.n 0x45d3e7d1a880260c .e .e) .e) (.n 0x45d3e7d23880260c (.n 0x45d3e7d230f4400c .e .e) .e)) (.n 0x45d3e7d29918400c (.n 0x45d3e7d298ac400c (.n 0x45d3e7d29880260c .e .e) .e) (.n 0x45d3e7d2b880260c .e .e))) (.n 0x45d3e7d34880260c (.n 0x45d3e7d2f14c400c (.n 0x45d3e7d2f0f4400c (.n 0x45d3e7d2e080260c .e .e) .e) (.n 0x45d3e7d32080260c .e .e)) (.n 0x45d3e7d38918260c (.n 0x45d3e7d388ac260c (.n 0x45d3e7d38880260c .e .e) .e) (.n 0x45d3e7d38978260c .e .e))))) (.n 0x45d425e15880260c (.n 0x45d3e952f080260c (.n 0x45d3e8e3e880260c (.n 0x45d3e883e880260c (.n 0x45d3e823e880260c (.n 0x45d3e822f080260c .e .e) .e) (.n 0x45d3e8e388ac260c (.n 0x45d3e8e2f0f4400c .e .e) .e)) (.n 0x45d3e9523080260c (.n 0x45d3e9515880260c (.n 0x45d3e8f3e880260c .e .e) .e) (.n 0x45d3e952b880260c .e .e))) (.n 0x45d3e98388ac260c (.n 0x45d3e9538918260c (.n 0x45d3e95388ac260c (.n 0x45d3e9538880260c .e .e) .e) (.n 0x45d3e953e880260c (.n 0x45d3e9538978260c .e .e) .e)) (.n 0x45d3e9d2f0ac4013 (.n 0x45d3e9a3e880260c (.n 0x45d3e9a388ac260c .e .e) .e) (.n 0x45d405e15880260c .e .e)))) (.n 0x45d4c5e158802607 (.n 0x45d4c5e158802602 (.n 0x45d485e15880260c (.n 0x45d465e15880260c (.n 0x45d445e15880260c .e .e) .e) (.n 0x45d4c5e158802601 (.n 0x45d4c5e13880260c .e .e) .e)) (.n 0x45d4c5e158802605 (.n 0x45d4c5e158802604 (.n 0x45d4c5e158802603 .e .e) .e) (.n 0x45d4c5e158802606 .e .e))) (.n 0x45d4c5e15880260e (.n 0x45d4c5e15880260a (.n 0x45d4c5e158802609 (.n 0x45d4c5e158802608 .e .e) .e) (.n 0x45d4c5e15880260b .e .e)) (.n 0x45d4c5e158803a13 (.n 0x45d4c5e158803413 (.n 0x45d4c5e158802611 .e .e) .e) (.n 0x45d4c5e158904013 .e .e))))))
private def dead_6_c15 : BST :=
  (.n 0x45d4c9f389785613 (.n 0x45d4c7115880260c (.n 0x45d4c5e260ac4013 (.n 0x45d4c5e2309c4013 (.n 0x45d4c5e1a8ac4013 (.n 0x45d4c5e1a880260c (.n 0x45d4c5e1589c4013 .e .e) .e) (.n 0x45d4c5e1e8ac4013 (.n 0x45d4c5e1e8ac400c .e .e) .e)) (.n 0x45d4c5e230f44013 (.n 0x45d4c5e230f4400c (.n 0x45d4c5e230d44013 .e .e) .e) (.n 0x45d4c5e238ac4013 .e .e))) (.n 0x45d4c5e2b9184013 (.n 0x45d4c5e299185620 (.n 0x45d4c5e298ac4013 (.n 0x45d4c5e298ac400c .e .e) .e) (.n 0x45d4c5e2b8ac4013 (.n 0x45d4c5e2b880260c .e .e) .e)) (.n 0x45d4c642f0ac4013 (.n 0x45d4c5e2e0ac4013 (.n 0x45d4c5e2d0ac4013 .e .e) .e) (.n 0x45d4c692f0ac4013 .e .e)))) (.n 0x45d4c8e2f0ac4013 (.n 0x45d4c7d15880260c (.n 0x45d4c712f0ac260c (.n 0x45d4c71230ac4013 (.n 0x45d4c71230ac260c .e .e) .e) (.n 0x45d4c712f1185613 (.n 0x45d4c712f0ac4013 .e .e) .e)) (.n 0x45d4c7d2f0ac4013 (.n 0x45d4c7d2f080260c (.n 0x45d4c7d23080260c .e .e) .e) (.n 0x45d4c7d2f1184013 .e .e))) (.n 0x45d4c9f2f14c5620 (.n 0x45d4c9f2f09c4013 (.n 0x45d4c9c2f0ac4013 (.n 0x45d4c9a2f0ac4013 .e .e) .e) (.n 0x45d4c9f2f0d44013 .e .e)) (.n 0x45d4c9f388ac4013 (.n 0x45d4c9f388ac260c (.n 0x45d4c9f2f15c4013 .e .e) .e) (.n 0x45d4c9f389185613 .e .e))))) (.n 0x45d7e5e1004c1801 (.n 0x45d605e1584c1c0c (.n 0x45d549f3e880260c (.n 0x45d4e9f2f0ac400c (.n 0x45d4c9f3e9784013 (.n 0x45d4c9f3e880260c .e .e) .e) (.n 0x45d549f388ac260c (.n 0x45d525e15880260c .e .e) .e)) (.n 0x45d5a5e15880260c (.n 0x45d58a62f0ac4013 (.n 0x45d54a62f0ac4013 .e .e) .e) (.n 0x45d5e9f2f0ac260c .e .e))) (.n 0x45d6a9f2f080260c (.n 0x45d60a62f0ac4013 (.n 0x45d609f3e880260c (.n 0x45d609f388ac260c .e .e) .e) (.n 0x45d689f2f080260c (.n 0x45d66a62f0ac4013 .e .e) .e)) (.n 0x45d765e23080260c (.n 0x45d765e15880260c (.n 0x45d765e13880260c .e .e) .e) (.n 0x45d769f2f080260c .e .e)))) (.n 0x45d7e5e1004c1c0c (.n 0x45d7e5e1004c1807 (.n 0x45d7e5e1004c1804 (.n 0x45d7e5e1004c1803 (.n 0x45d7e5e1004c1802 .e .e) .e) (.n 0x45d7e5e1004c1806 (.n 0x45d7e5e1004c1805 .e .e) .e)) (.n 0x45d7e5e1004c180a (.n 0x45d7e5e1004c1809 (.n 0x45d7e5e1004c1808 .e .e) .e) (.n 0x45d7e5e1004c180b .e .e))) (.n 0x45d7e5e13080260c (.n 0x45d7e5e10074260c (.n 0x45d7e5e10068260c (.n 0x45d7e5e1004c220c .e .e) .e) (.n 0x45d7e5e12080260c .e .e)) (.n 0x45d7e5e1e880260c (.n 0x45d7e5e1a880260c (.n 0x45d7e5e13880260c .e .e) .e) (.n 0x45d7e5e1e8ac400c .e .e))))))
private def dead_6_c16 : BST :=
  (.n 0x45da09f2f0f4400c (.n 0x45d7e9f388ac260c (.n 0x45d7e7115880260c (.n 0x45d7e5e2b880260c (.n 0x45d7e5e29880260c (.n 0x45d7e5e26080260c (.n 0x45d7e5e23880260c .e .e) .e) (.n 0x45d7e5e29918400c (.n 0x45d7e5e298ac400c .e .e) .e)) (.n 0x45d7e642f080260c (.n 0x45d7e5e2e080260c (.n 0x45d7e5e2d080260c .e .e) .e) (.n 0x45d7e692f080260c .e .e))) (.n 0x45d7e8e2f080260c (.n 0x45d7e7d15880260c (.n 0x45d7e712f080260c (.n 0x45d7e7123080260c .e .e) .e) (.n 0x45d7e7d2f080260c (.n 0x45d7e7d23080260c .e .e) .e)) (.n 0x45d7e9f2f14c400c (.n 0x45d7e9f2f0f4400c (.n 0x45d7e9a2f080260c .e .e) .e) (.n 0x45d7e9f38880260c .e .e)))) (.n 0x45d8c5e15880260c (.n 0x45d7ea62f1184013 (.n 0x45d7e9f3e880260c (.n 0x45d7e9f38978260c (.n 0x45d7e9f38918260c .e .e) .e) (.n 0x45d7ea62f0ac4013 (.n 0x45d7ea62f080260c .e .e) .e)) (.n 0x45d7eb02f080260c (.n 0x45d7eaa2f080260c (.n 0x45d7ea64f9784013 .e .e) .e) (.n 0x45d7eb42f080260c .e .e))) (.n 0x45d8ca62f0ac4013 (.n 0x45d8c9f2f080260c (.n 0x45d8c5e23080260c (.n 0x45d8c5e1a880260c .e .e) .e) (.n 0x45d8ca62f080260c .e .e)) (.n 0x45d8cbf2f080260c (.n 0x45d8ca64f9784013 (.n 0x45d8ca62f1184013 .e .e) .e) (.n 0x45d94bf2f080260c .e .e))))) (.n 0x45db2a62f0d44013 (.n 0x45db29f3889c260c (.n 0x45da6a62f0ac4013 (.n 0x45da0a62f0ac4013 (.n 0x45da09f3e880260c (.n 0x45da09f388ac260c .e .e) .e) (.n 0x45da2bf2f080260c (.n 0x45da0bf2f080260c .e .e) .e)) (.n 0x45db29f2f0cc4013 (.n 0x45daabf2f080260c (.n 0x45daa9f2f080260c .e .e) .e) (.n 0x45db29f2f154260c .e .e))) (.n 0x45db29f3e94c400c (.n 0x45db29f3895c260c (.n 0x45db29f3894c560c (.n 0x45db29f388d4260c .e .e) .e) (.n 0x45db29f3e8f4400c (.n 0x45db29f3c880260c .e .e) .e)) (.n 0x45db29f4a9c4260c (.n 0x45db29f4a880260c (.n 0x45db29f3e9c4260c .e .e) .e) (.n 0x45db2a62f09c4013 .e .e)))) (.n 0x45db2bf2f0f4400c (.n 0x45db2a6389785613 (.n 0x45db2a6388ac260c (.n 0x45db2a62f15c4013 (.n 0x45db2a62f14c5620 .e .e) .e) (.n 0x45db2a6389185613 (.n 0x45db2a6388ac4013 .e .e) .e)) (.n 0x45db2a64f9c45613 (.n 0x45db2a63e9784013 (.n 0x45db2a63e880260c .e .e) .e) (.n 0x45db2bb2f080260c .e .e))) (.n 0x45db2bf531784013 (.n 0x45db2bf3e880260c (.n 0x45db2bf38880260c (.n 0x45db2bf2f14c400c .e .e) .e) (.n 0x45db2bf4f9c4260c .e .e)) (.n 0x45db69f15880260c (.n 0x45db2c6531784013 (.n 0x45db2c62f080260c .e .e) .e) (.n 0x45dba9f388ac260c .e .e))))))
private def dead_6_c17 : BST :=
  (.n 0x45dfc9f388ac260c (.n 0x45dde9f388ac260c (.n 0x45dcaa62f0ac4013 (.n 0x45dc4a62f0ac4013 (.n 0x45dc49f2f0d44013 (.n 0x45dbabf2f080260c (.n 0x45dbaa62f0ac4013 .e .e) .e) (.n 0x45dc49f3e880260c (.n 0x45dc49f388ac260c .e .e) .e)) (.n 0x45dca9f388ac260c (.n 0x45dc65e15880260c (.n 0x45dc4bf2f080260c .e .e) .e) (.n 0x45dca9f3e880260c .e .e))) (.n 0x45dd2a62f0ac4013 (.n 0x45dcc9f3e880260c (.n 0x45dcc9f388ac260c (.n 0x45dcabf2f080260c .e .e) .e) (.n 0x45dccbf2f080260c (.n 0x45dcca62f0ac4013 .e .e) .e)) (.n 0x45dde9f2f0d4400c (.n 0x45dde9f2f09c400c (.n 0x45dd4a62f0ac4013 .e .e) .e) (.n 0x45dde9f2f15c400c .e .e)))) (.n 0x45ddea64f9785620 (.n 0x45dde9f3e918400c (.n 0x45dde9f38978560c (.n 0x45dde9f38918560c (.n 0x45dde9f388ac400c .e .e) .e) (.n 0x45dde9f3e8ac400c (.n 0x45dde9f3e880260c .e .e) .e)) (.n 0x45ddea62f0ac4013 (.n 0x45ddea62f0ac400c (.n 0x45dde9f3e978400c .e .e) .e) (.n 0x45ddea62f1185620 .e .e))) (.n 0x45dded94f9c4560c (.n 0x45ddebf2f118400c (.n 0x45ddebf2f0ac400c (.n 0x45ddebf2f080260c .e .e) .e) (.n 0x45ddebf4f978400c .e .e)) (.n 0x45dded95f978400c (.n 0x45dded9531785620 (.n 0x45dded94f9f4400c .e .e) .e) (.n 0x45dfc9f2f15c260c .e .e))))) (.n 0x46a2e9f3e880260c (.n 0x45e1ebf2f080260c (.n 0x45e109f388ac260c (.n 0x45dfcbf2f080260c (.n 0x45dfca62f0ac4013 (.n 0x45dfc9f3e880260c .e .e) .e) (.n 0x45e029f388ac260c (.n 0x45e009f388ac260c .e .e) .e)) (.n 0x45e10bf2f080260c (.n 0x45e10a62f0ac4013 (.n 0x45e109f3e880260c .e .e) .e) (.n 0x45e169f3e880260c .e .e))) (.n 0x4622e9f3e880260c (.n 0x45e20bf2f080260c (.n 0x45e209f3e880260c (.n 0x45e209f2f080260c .e .e) .e) (.n 0x4622e9f388ac260c (.n 0x45e289f2f0ac400c .e .e) .e)) (.n 0x4653e5e15880260c (.n 0x4622ebf2f080260c (.n 0x4622ea62f0ac4013 .e .e) .e) (.n 0x46a2e9f388ac260c .e .e)))) (.n 0x4822e9f388ac260c (.n 0x4762e9f388ac260c (.n 0x46e2e9f3e880260c (.n 0x46a2ebf2f080260c (.n 0x46a2ea62f0ac4013 .e .e) .e) (.n 0x4762e9f2f0d44013 (.n 0x4713e5e15880260c .e .e) .e)) (.n 0x4762ebf2f080260c (.n 0x4762ea62f0ac4013 (.n 0x4762e9f3e880260c .e .e) .e) (.n 0x47d3e5e15880260c .e .e))) (.n 0x4922ea62f0ac4013 (.n 0x4822ebf2f080260c (.n 0x4822ea62f0ac4013 (.n 0x4822e9f3e880260c .e .e) .e) (.n 0x4862ebf2f080260c .e .e)) (.n 0x4a13e5e1589c400c (.n 0x4a13e5e13880260c (.n 0x4953e5e15880260c .e .e) .e) (.n 0x4a13e5e2309c400c .e .e))))))
private def dead_6_c18 : BST :=
  (.n 0x4a22e9f388ac260c (.n 0x4a14c9f2f1185620 (.n 0x4a13e71230ac400c (.n 0x4a13e5e2989c400c (.n 0x4a13e5e230f4400c (.n 0x4a13e5e230d4400c (.n 0x4a13e5e230ac400c .e .e) .e) (.n 0x4a13e5e260ac400c .e .e)) (.n 0x4a13e5e2d0ac400c (.n 0x4a13e5e2b918400c .e .e) (.n 0x4a13e71230ac260c .e .e))) (.n 0x4a13e8e2f0ac400c (.n 0x4a13e712f118560c (.n 0x4a13e7129918560c .e .e) (.n 0x4a13e7d2f118400c .e .e)) (.n 0x4a14c5e230ac4013 (.n 0x4a14c5e230ac400c .e .e) (.n 0x4a14c5e299185620 .e .e)))) (.n 0x4a1de9f2f09c400c (.n 0x4a1b29f38918560c (.n 0x4a1a09f2f0ac400c (.n 0x4a17e9f2f118400c .e .e) (.n 0x4a1b29f2f09c400c .e .e)) (.n 0x4a1b2a62f1185620 (.n 0x4a1b29f3e918400c .e .e) (.n 0x4a1b2bf2f118400c .e .e))) (.n 0x4a22e9f2f0a8400c (.n 0x4a1dea62f1185620 (.n 0x4a1de9f38918560c .e .e) (.n 0x4a22e9f2f09c400c .e .e)) (.n 0x4a22e9f2f0d4400c (.n 0x4a22e9f2f0ac400c .e .e) (.n 0x4a22e9f2f15c400c .e .e))))) (.n 0x4a22ed94f9c4560c (.n 0x4a22ea62f0ac400c (.n 0x4a22e9f3e880260c (.n 0x4a22e9f38918560c (.n 0x4a22e9f388ac400c .e .e) (.n 0x4a22e9f38978560c .e .e)) (.n 0x4a22e9f3e918400c (.n 0x4a22e9f3e8ac400c .e .e) (.n 0x4a22e9f3e978400c .e .e))) (.n 0x4a22ebf2f080260c (.n 0x4a22ea62f1185620 (.n 0x4a22ea62f0ac4013 .e .e) (.n 0x4a22ea64f9785620 .e .e)) (.n 0x4a22ebf2f118400c (.n 0x4a22ebf2f0ac400c .e .e) (.n 0x4a22ebf4f978400c .e .e)))) (.n 0x4adb29f38918260c (.n 0x4a2349f2f0ac400c (.n 0x4a22ed9531785620 (.n 0x4a22ed94f9f4400c .e .e) (.n 0x4a22ed95f978400c .e .e)) (.n 0x4a2409f2f0ac400c (.n 0x4a23a9f2f0ac400c .e .e) (.n 0x4a62e9f2f0ac400c .e .e))) (.n 0x4b22ea62f0ac4013 (.n 0x4b22e9f388ac260c (.n 0x4b22e9f2f15c260c .e .e) (.n 0x4b22e9f3e880260c .e .e)) (.n 0x4b2509f2f0ac400c (.n 0x4b22ebf2f080260c .e .e) (.n 0x4ba2e9f388ac260c .e .e))))))
private def dead_6 : BST :=
  (.n 0x3bd3e882f118400c (.n 0x3654c6f2f1185613 (.n 0x3653e79230e8400c (.n 0x3653e60230f4400c (.n 0x22eef5f978400c dead_6_c0 dead_6_c1) dead_6_c2) (.n 0x365425e230f4400c dead_6_c3 dead_6_c4)) (.n 0x3693e71230ac260c (.n 0x3657e6023080260c (.n 0x3654c9f3894c8c2b dead_6_c5 dead_6_c6) dead_6_c7) (.n 0x3bd3e5e230d8400c dead_6_c8 dead_6_c9))) (.n 0x45d4c5e158984013 (.n 0x45d3e5e1a8984013 (.n 0x3e94c5e230ac4013 (.n 0x3bd765e230ac400c dead_6_c10 dead_6_c11) dead_6_c12) (.n 0x45d3e772f080260c dead_6_c13 dead_6_c14)) (.n 0x45dba9f3e880260c (.n 0x45d7e5e230f4400c dead_6_c15 dead_6_c16) (.n 0x4a13e5e230a8400c dead_6_c17 dead_6_c18))))
private def dead_7_c0 : BST :=
  (.n 0x3658c5e23080260c (.n 0x3653e9523080260c (.n 0x3653e5e2a918260c (.n 0x22ea62f0ac4013 (.n 0x1dea62f1185620 (.n 0x1de9f38918560c (.n 0x1b2a6389185613 .e .e) .e) (.n 0x22e9f3e880260c (.n 0x22e9f388ac260c .e .e) .e)) (.n 0x3653e5e230e8400c (.n 0x3653e5e230cc4013 (.n 0x22ebf2f080260c .e .e) .e) (.n 0x3653e5e2989c400c .e .e))) (.n 0x3653e712b918260c (.n 0x3653e71230f4260c (.n 0x3653e71230d4260c (.n 0x3653e712309c260c .e .e) .e) (.n 0x3653e7129918560c (.n 0x3653e71230f4400c .e .e) .e)) (.n 0x3653e7d29918400c (.n 0x3653e7d230f4400c (.n 0x3653e7923080260c .e .e) .e) (.n 0x3653e7d38918260c .e .e)))) (.n 0x3654c7d23080260c (.n 0x3654c5e299185620 (.n 0x3654c5e230d44013 (.n 0x3654c5e2309c4013 (.n 0x3653e9538918260c .e .e) .e) (.n 0x3654c5e230f44013 (.n 0x3654c5e230f4400c .e .e) .e)) (.n 0x3654c71230ac4013 (.n 0x3654c71230ac260c (.n 0x3654c5e2b9184013 .e .e) .e) (.n 0x3654c712f1185613 .e .e))) (.n 0x3657e5e29918400c (.n 0x365765e23080260c (.n 0x3654c9f389185613 (.n 0x3654c7d2f1184013 .e .e) .e) (.n 0x3657e5e230f4400c .e .e)) (.n 0x3657e9f38918260c (.n 0x3657e7d23080260c (.n 0x3657e7123080260c .e .e) .e) (.n 0x3657ea62f1184013 .e .e))))) (.n 0x45d3e5e298ac400c (.n 0x3bd4c5e230ac4013 (.n 0x3bd3e71230ac260c (.n 0x3bd3e5e230d4400c (.n 0x3bd3e5e2309c400c (.n 0x3658ca62f1184013 .e .e) .e) (.n 0x3bd3e5e2b918400c (.n 0x3bd3e5e230f4400c .e .e) .e)) (.n 0x3bd3e7d2f118400c (.n 0x3bd3e712f118560c (.n 0x3bd3e71230ac400c .e .e) .e) (.n 0x3bd4c5e230ac400c .e .e))) (.n 0x3bdb2bf2f118400c (.n 0x3bdb29f38918560c (.n 0x3bd7e9f2f118400c (.n 0x3bd4c9f2f1185620 .e .e) .e) (.n 0x3bdb2a62f1185620 (.n 0x3bdb29f3e918400c .e .e) .e)) (.n 0x45d3e5e1e8ac400c (.n 0x45d3e5e1a880260c (.n 0x45d3e5e13880260c .e .e) .e) (.n 0x45d3e5e230f4400c .e .e)))) (.n 0x45d7e5e15880260c (.n 0x45d3e7d23080260c (.n 0x45d3e71230ac260c (.n 0x45d3e7115880260c (.n 0x45d3e5e2b880260c .e .e) .e) (.n 0x45d3e7d15880260c (.n 0x45d3e712f0ac260c .e .e) .e)) (.n 0x45d4c5e230ac4013 (.n 0x45d4c5e15880260c (.n 0x45d3e7d2f080260c .e .e) .e) (.n 0x45d4c9f2f0ac4013 .e .e))) (.n 0x45db2a62f0ac4013 (.n 0x45db29f388ac260c (.n 0x45d7e9f2f080260c (.n 0x45d7e5e23080260c .e .e) .e) (.n 0x45db29f3e880260c .e .e)) (.n 0x4a13e5e230ac400c (.n 0x45dde9f2f0ac400c (.n 0x45db2bf2f080260c .e .e) .e) (.n 0x4a22e9f2f0ac400c .e .e))))))
private def dead_7_c1 : BST :=
  (.n 0x6ca7cbc461e8801803 (.n 0x6ca7cbc461588c260c (.n 0x6ca7cbc46158802a0c (.n 0x6ca7cbc4615080260c (.n 0x6ca7cbc4613880260c (.n 0x6ca7cba4615880260c (.n 0x6ca78bc4615880260c .e .e) .e) (.n 0x6ca7cbc4614880260c (.n 0x6ca7cbc4614080260c .e .e) .e)) (.n 0x6ca7cbc46158802610 (.n 0x6ca7cbc4615880260d (.n 0x6ca7cbc4615880240c .e .e) .e) (.n 0x6ca7cbc4615880280c .e .e))) (.n 0x6ca7cbc4615880360c (.n 0x6ca7cbc4615880300c (.n 0x6ca7cbc46158802e0c (.n 0x6ca7cbc46158802c0c .e .e) .e) (.n 0x6ca7cbc4615880340a (.n 0x6ca7cbc46158803213 .e .e) .e)) (.n 0x6ca7cbc4615884260c (.n 0x6ca7cbc46158803e0c (.n 0x6ca7cbc46158803c13 .e .e) .e) (.n 0x6ca7cbc4615888260c .e .e)))) (.n 0x6ca7cbc461989c4013 (.n 0x6ca7cbc4617880260c (.n 0x6ca7cbc4616080260c (.n 0x6ca7cbc4615894260c (.n 0x6ca7cbc4615890220c .e .e) .e) (.n 0x6ca7cbc4617080260c (.n 0x6ca7cbc4616880260c .e .e) .e)) (.n 0x6ca7cbc4619080260c (.n 0x6ca7cbc4618880260c (.n 0x6ca7cbc4618080260c .e .e) .e) (.n 0x6ca7cbc4619880260c .e .e))) (.n 0x6ca7cbc461d080260c (.n 0x6ca7cbc461b080260c (.n 0x6ca7cbc461a8984013 (.n 0x6ca7cbc46198ac4013 .e .e) .e) (.n 0x6ca7cbc461c080260c .e .e)) (.n 0x6ca7cbc461e8801801 (.n 0x6ca7cbc461d0ac400c (.n 0x6ca7cbc461d09c400c .e .e) .e) (.n 0x6ca7cbc461e8801802 .e .e))))) (.n 0x6ca7cbc47230f4400c (.n 0x6ca7cbc461e880340c (.n 0x6ca7cbc461e8801809 (.n 0x6ca7cbc461e8801806 (.n 0x6ca7cbc461e8801805 (.n 0x6ca7cbc461e8801804 .e .e) .e) (.n 0x6ca7cbc461e8801808 (.n 0x6ca7cbc461e8801807 .e .e) .e)) (.n 0x6ca7cbc461e8801c0c (.n 0x6ca7cbc461e880180b (.n 0x6ca7cbc461e880180a .e .e) .e) (.n 0x6ca7cbc461e880220c .e .e))) (.n 0x6ca7cbc4620880260c (.n 0x6ca7cbc461e898400c (.n 0x6ca7cbc461e890400c (.n 0x6ca7cbc461e8803a0c .e .e) .e) (.n 0x6ca7cbc461e8d4400c (.n 0x6ca7cbc461e89c400c .e .e) .e)) (.n 0x6ca7cbc4622080260c (.n 0x6ca7cbc4621880260c (.n 0x6ca7cbc46208f4400c .e .e) .e) (.n 0x6ca7cbc4713880260c .e .e)))) (.n 0x6ca7cbc532309c400c (.n 0x6ca7cbc4c230f4400c (.n 0x6ca7cbc4a15880260c (.n 0x6ca7cbc4915880260c (.n 0x6ca7cbc4815880260c .e .e) .e) (.n 0x6ca7cbc4c230d44013 (.n 0x6ca7cbc4c15880260b .e .e) .e)) (.n 0x6ca7cbc5313880260c (.n 0x6ca7cbc5115880260c (.n 0x6ca7cbc4d15880260c .e .e) .e) (.n 0x6ca7cbc531589c400c .e .e))) (.n 0x6ca7cbc54230ac400c (.n 0x6ca7cbc53230f4400c (.n 0x6ca7cbc53230d4400c (.n 0x6ca7cbc53230a8400c .e .e) .e) (.n 0x6ca7cbc53260ac400c .e .e)) (.n 0x6ca7cbc552309c260c (.n 0x6ca7cbc5523080260c (.n 0x6ca7cbc54230f4400c .e .e) .e) (.n 0x6ca7cbc55230ac260c .e .e))))))
private def dead_7_c2 : BST :=
  (.n 0x6ca7ce2461a880260c (.n 0x6ca7cd84615880260c (.n 0x6ca7cbe4615880260c (.n 0x6ca7cbc5a230f4400c (.n 0x6ca7cbc5823080260c (.n 0x6ca7cbc5729918400c (.n 0x6ca7cbc57230f4400c .e .e) .e) (.n 0x6ca7cbc5a15874260c (.n 0x6ca7cbc58230f4400c .e .e) .e)) (.n 0x6ca7cbc5b23080260c (.n 0x6ca7cbc5a2b918260c (.n 0x6ca7cbc5a298ac400c .e .e) .e) (.n 0x6ca7cbc5c230f4400c .e .e))) (.n 0x6ca7cc85e230f4400c (.n 0x6ca7cc44615880260c (.n 0x6ca7cc24615880260c (.n 0x6ca7cc04615880260c .e .e) .e) (.n 0x6ca7cc846158802609 (.n 0x6ca7cc65e230ac4013 .e .e) .e)) (.n 0x6ca7cd05e230ac400c (.n 0x6ca7cce4615880260c (.n 0x6ca7cca4615880260c .e .e) .e) (.n 0x6ca7cd25e230f4400c .e .e)))) (.n 0x6ca7ce2461584c1809 (.n 0x6ca7ce2461584c1804 (.n 0x6ca7ce2461584c1801 (.n 0x6ca7ce24613880260c (.n 0x6ca7cde5e230ac260c .e .e) .e) (.n 0x6ca7ce2461584c1803 (.n 0x6ca7ce2461584c1802 .e .e) .e)) (.n 0x6ca7ce2461584c1807 (.n 0x6ca7ce2461584c1806 (.n 0x6ca7ce2461584c1805 .e .e) .e) (.n 0x6ca7ce2461584c1808 .e .e))) (.n 0x6ca7ce24615868260c (.n 0x6ca7ce2461584c1c0c (.n 0x6ca7ce2461584c180b (.n 0x6ca7ce2461584c180a .e .e) .e) (.n 0x6ca7ce2461584c220c .e .e)) (.n 0x6ca7ce24615898260c (.n 0x6ca7ce24615890260c (.n 0x6ca7ce24615874260c .e .e) .e) (.n 0x6ca7ce2461589c260c .e .e))))) (.n 0x6ca7cea71230ac260c (.n 0x6ca7ce25a230ac260c (.n 0x6ca7ce24c230ac260c (.n 0x6ca7ce2461e8ac260c (.n 0x6ca7ce2461e880260c (.n 0x6ca7ce2461a8ac260c .e .e) .e) (.n 0x6ca7ce247230ac260c (.n 0x6ca7ce2461e8ac400c .e .e) .e)) (.n 0x6ca7ce25723080260c (.n 0x6ca7ce253230ac400c (.n 0x6ca7ce253230ac260c .e .e) .e) (.n 0x6ca7ce257230ac260c .e .e))) (.n 0x6ca7ce25e29918560c (.n 0x6ca7ce25e230d4260c (.n 0x6ca7ce25e2309c260c (.n 0x6ca7ce25c230ac260c .e .e) .e) (.n 0x6ca7ce25e230f4400c (.n 0x6ca7ce25e230f4260c .e .e) .e)) (.n 0x6ca7ce269230ac260c (.n 0x6ca7ce264230ac260c (.n 0x6ca7ce25e2b918260c .e .e) .e) (.n 0x6ca7ce671230ac260c .e .e)))) (.n 0x6ca7cfa461004c1807 (.n 0x6ca7cfa461004c1802 (.n 0x6ca7cf24615880260c (.n 0x6ca7cf24613880260c (.n 0x6ca7cee5e23080260c .e .e) .e) (.n 0x6ca7cfa461004c1801 (.n 0x6ca7cf25e23080260c .e .e) .e)) (.n 0x6ca7cfa461004c1805 (.n 0x6ca7cfa461004c1804 (.n 0x6ca7cfa461004c1803 .e .e) .e) (.n 0x6ca7cfa461004c1806 .e .e))) (.n 0x6ca7cfa461004c1c0c (.n 0x6ca7cfa461004c180a (.n 0x6ca7cfa461004c1809 (.n 0x6ca7cfa461004c1808 .e .e) .e) (.n 0x6ca7cfa461004c180b .e .e)) (.n 0x6ca7cfa4610074260c (.n 0x6ca7cfa4610068260c (.n 0x6ca7cfa461004c220c .e .e) .e) (.n 0x6ca7cfa4612080260c .e .e))))))
private def dead_7_c3 : BST :=
  (.n 0x6ca84bc4615880260c (.n 0x6ca7d105e230f4400c (.n 0x6ca7cfa5c23080260c (.n 0x6ca7cfa4c23080260c (.n 0x6ca7cfa461e880260c (.n 0x6ca7cfa461a880260c (.n 0x6ca7cfa4613880260c .e .e) .e) (.n 0x6ca7cfa4723080260c (.n 0x6ca7cfa461e8ac400c .e .e) .e)) (.n 0x6ca7cfa5723080260c (.n 0x6ca7cfa53230ac400c (.n 0x6ca7cfa5323080260c .e .e) .e) (.n 0x6ca7cfa5a23080260c .e .e))) (.n 0x6ca7cfa71230ac260c (.n 0x6ca7cfa6423080260c (.n 0x6ca7cfa5e29918400c (.n 0x6ca7cfa5e230f4400c .e .e) .e) (.n 0x6ca7cfa7123080260c (.n 0x6ca7cfa6923080260c .e .e) .e)) (.n 0x6ca7d047d23080260c (.n 0x6ca7d045e23080260c (.n 0x6ca7cfa712f118260c .e .e) .e) (.n 0x6ca7d105e23080260c .e .e)))) (.n 0x6ca7d2a7123080260c (.n 0x6ca7d1c7d23080260c (.n 0x6ca7d1c5e230f4400c (.n 0x6ca7d1a5e15880260c (.n 0x6ca7d107d23080260c .e .e) .e) (.n 0x6ca7d1c71230ac260c (.n 0x6ca7d1c5e298ac400c .e .e) .e)) (.n 0x6ca7d2a5723080260c (.n 0x6ca7d2a4615880260c (.n 0x6ca7d1e7d23080260c .e .e) .e) (.n 0x6ca7d2a5e23080260c .e .e))) (.n 0x6ca7d345e230f4400c (.n 0x6ca7d2a7d23080260c (.n 0x6ca7d2a712f118260c (.n 0x6ca7d2a71230ac260c .e .e) .e) (.n 0x6ca7d3071230ac260c .e .e)) (.n 0x6ca7d3a5e230ac4013 (.n 0x6ca7d347d23080260c (.n 0x6ca7d3471230ac260c .e .e) .e) (.n 0x6ca80bc4615880260c .e .e))))) (.n 0x6ca98bc461589c4013 (.n 0x6ca98bc46158802607 (.n 0x6ca98bc46158802602 (.n 0x6ca90bc4615880260c (.n 0x6ca8cbc4615880260c (.n 0x6ca88bc4615880260c .e .e) .e) (.n 0x6ca98bc46158802601 (.n 0x6ca98bc4613880260c .e .e) .e)) (.n 0x6ca98bc46158802605 (.n 0x6ca98bc46158802604 (.n 0x6ca98bc46158802603 .e .e) .e) (.n 0x6ca98bc46158802606 .e .e))) (.n 0x6ca98bc46158802611 (.n 0x6ca98bc4615880260a (.n 0x6ca98bc46158802609 (.n 0x6ca98bc46158802608 .e .e) .e) (.n 0x6ca98bc4615880260e (.n 0x6ca98bc4615880260b .e .e) .e)) (.n 0x6ca98bc46158904013 (.n 0x6ca98bc46158803a13 (.n 0x6ca98bc46158803413 .e .e) .e) (.n 0x6ca98bc46158984013 .e .e)))) (.n 0x6ca98bc57230ac4013 (.n 0x6ca98bc47230ac4013 (.n 0x6ca98bc461e880260c (.n 0x6ca98bc461a8ac4013 (.n 0x6ca98bc461a880260c .e .e) .e) (.n 0x6ca98bc461e8ac4013 (.n 0x6ca98bc461e8ac400c .e .e) .e)) (.n 0x6ca98bc53230ac4013 (.n 0x6ca98bc53230ac400c (.n 0x6ca98bc4c230ac4013 .e .e) .e) (.n 0x6ca98bc5723080260c .e .e))) (.n 0x6ca98e24615880260c (.n 0x6ca98c85e230ac4013 (.n 0x6ca98bc5c230ac4013 (.n 0x6ca98bc5a230ac4013 .e .e) .e) (.n 0x6ca98d25e230ac4013 .e .e)) (.n 0x6ca98fa4615880260c (.n 0x6ca98e25e230ac4013 (.n 0x6ca98e25e230ac260c .e .e) .e) (.n 0x6ca98fa5e23080260c .e .e))))))
private def dead_7_c4 : BST :=
  (.n 0x6cafcbc461004c180b (.n 0x6cabd3e5e230ac260c (.n 0x6ca993e712f1185613 (.n 0x6ca993e5e230f44013 (.n 0x6ca993e5e2309c4013 (.n 0x6ca99345e230ac4013 (.n 0x6ca991c5e230ac4013 .e .e) .e) (.n 0x6ca993e5e230f4400c (.n 0x6ca993e5e230d44013 .e .e) .e)) (.n 0x6ca993e71230ac260c (.n 0x6ca993e5e2b9184013 (.n 0x6ca993e5e299185620 .e .e) .e) (.n 0x6ca993e71230ac4013 .e .e))) (.n 0x6caa93e71230ac260c (.n 0x6ca9d3e5e230ac400c (.n 0x6ca993e7d2f1184013 (.n 0x6ca993e7d23080260c .e .e) .e) (.n 0x6caa93e5e230f4400c (.n 0x6caa4bc4615880260c .e .e) .e)) (.n 0x6cab14c5e230ac4013 (.n 0x6caa94c5e230ac4013 (.n 0x6caa93e7d23080260c .e .e) .e) (.n 0x6cab4bc4615880260c .e .e)))) (.n 0x6cafcbc461004c1801 (.n 0x6cacd4c5e230ac4013 (.n 0x6cac13e71230ac260c (.n 0x6cac13e5e230f4400c (.n 0x6cac0bc461584c1c0c .e .e) .e) (.n 0x6cac14c5e230ac4013 (.n 0x6cac13e7d23080260c .e .e) .e)) (.n 0x6caecbc4615880260c (.n 0x6caecbc4613880260c (.n 0x6cad53e5e23080260c .e .e) .e) (.n 0x6caed3e5e23080260c .e .e))) (.n 0x6cafcbc461004c1806 (.n 0x6cafcbc461004c1804 (.n 0x6cafcbc461004c1803 (.n 0x6cafcbc461004c1802 .e .e) .e) (.n 0x6cafcbc461004c1805 .e .e)) (.n 0x6cafcbc461004c1809 (.n 0x6cafcbc461004c1808 (.n 0x6cafcbc461004c1807 .e .e) .e) (.n 0x6cafcbc461004c180a .e .e))))) (.n 0x6cafcfa4615880260c (.n 0x6cafcbc4723080260c (.n 0x6cafcbc4613080260c (.n 0x6cafcbc4610068260c (.n 0x6cafcbc461004c220c (.n 0x6cafcbc461004c1c0c .e .e) .e) (.n 0x6cafcbc4612080260c (.n 0x6cafcbc4610074260c .e .e) .e)) (.n 0x6cafcbc461e880260c (.n 0x6cafcbc461a880260c (.n 0x6cafcbc4613880260c .e .e) .e) (.n 0x6cafcbc461e8ac400c .e .e))) (.n 0x6cafcbc5c23080260c (.n 0x6cafcbc53230ac400c (.n 0x6cafcbc5323080260c (.n 0x6cafcbc4c23080260c .e .e) .e) (.n 0x6cafcbc5a23080260c (.n 0x6cafcbc5723080260c .e .e) .e)) (.n 0x6cafce24615880260c (.n 0x6cafcd25e23080260c (.n 0x6cafcc85e23080260c .e .e) .e) (.n 0x6cafce25e23080260c .e .e)))) (.n 0x6cafd4c5e230ac4013 (.n 0x6cafd3e7123080260c (.n 0x6cafd345e23080260c (.n 0x6cafd1c5e23080260c (.n 0x6cafcfa5e23080260c .e .e) .e) (.n 0x6cafd3e5e29918400c (.n 0x6cafd3e5e230f4400c .e .e) .e)) (.n 0x6cafd3e7d23080260c (.n 0x6cafd3e712f118260c (.n 0x6cafd3e71230ac260c .e .e) .e) (.n 0x6cafd4c5e23080260c .e .e))) (.n 0x6cb18bc461a880260c (.n 0x6cafd605e23080260c (.n 0x6cafd545e23080260c (.n 0x6cafd4c9f2f1184013 .e .e) .e) (.n 0x6cb18bc4615880260c .e .e)) (.n 0x6cb194c5e230ac4013 (.n 0x6cb194c5e23080260c (.n 0x6cb193e5e23080260c .e .e) .e) (.n 0x6cb194c9f2f1184013 .e .e))))))
private def dead_7_c5 : BST :=
  (.n 0x733654c5e230ac4013 (.n 0x6eb654c5e230ac4013 (.n 0x6cb457e5e23080260c (.n 0x6cb413e5e298ac400c (.n 0x6cb297e5e23080260c (.n 0x6cb293e5e230f4400c (.n 0x6cb293e5e23080260c .e .e) .e) (.n 0x6cb413e5e230f4400c (.n 0x6cb313e5e15880260c .e .e) .e)) (.n 0x6cb414c5e230ac4013 (.n 0x6cb413e7d23080260c (.n 0x6cb413e71230ac260c .e .e) .e) (.n 0x6cb417e5e23080260c .e .e))) (.n 0x6e27cbc4615880260c (.n 0x6cb557e5e23080260c (.n 0x6cb553e5e23080260c (.n 0x6cb4d4c5e230ac4013 .e .e) .e) (.n 0x6db653e4615880260c (.n 0x6d27cbc4615880260c .e .e) .e)) (.n 0x6eb653e71230ac260c (.n 0x6eb653e5e230f4400c (.n 0x6ea7cb84615880260c .e .e) .e) (.n 0x6eb653e7d23080260c .e .e)))) (.n 0x7227cbc4615880260c (.n 0x713653e71230ac260c (.n 0x7027cbc4615880260c (.n 0x6f27cbc4615880260c (.n 0x6eb657e5e23080260c .e .e) .e) (.n 0x713653e5e230f4400c (.n 0x713653e5e230d44013 .e .e) .e)) (.n 0x713657e5e23080260c (.n 0x713654c5e230ac4013 (.n 0x713653e7d23080260c .e .e) .e) (.n 0x71b64bc4615880260c .e .e))) (.n 0x72b654c5e230ac4013 (.n 0x72b653e71230ac260c (.n 0x72b653e5e230f4400c (.n 0x72a68bc4615880260c .e .e) .e) (.n 0x72b653e7d23080260c .e .e)) (.n 0x733653e71230ac260c (.n 0x733653e5e230f4400c (.n 0x72b657e5e23080260c .e .e) .e) (.n 0x733653e7d23080260c .e .e))))) (.n 0x77a7cbc4615898400c (.n 0x77a7cbc46158801806 (.n 0x77a7cbc46158801801 (.n 0x753654c5e230ac4013 (.n 0x74b654c5e230ac4013 (.n 0x733657e5e23080260c .e .e) .e) (.n 0x77a7cbc4613880260c (.n 0x75a7cbc4615880260c .e .e) .e)) (.n 0x77a7cbc46158801804 (.n 0x77a7cbc46158801803 (.n 0x77a7cbc46158801802 .e .e) .e) (.n 0x77a7cbc46158801805 .e .e))) (.n 0x77a7cbc46158801c0c (.n 0x77a7cbc46158801809 (.n 0x77a7cbc46158801808 (.n 0x77a7cbc46158801807 .e .e) .e) (.n 0x77a7cbc4615880180b (.n 0x77a7cbc4615880180a .e .e) .e)) (.n 0x77a7cbc46158803a0c (.n 0x77a7cbc4615880340c (.n 0x77a7cbc4615880220c .e .e) .e) (.n 0x77a7cbc4615890400c .e .e)))) (.n 0x77a7cbc5a230ac400c (.n 0x77a7cbc47230ac400c (.n 0x77a7cbc461a8ac400c (.n 0x77a7cbc461a880260c (.n 0x77a7cbc461589c400c .e .e) .e) (.n 0x77a7cbc461e8ac400c (.n 0x77a7cbc461e880260c .e .e) .e)) (.n 0x77a7cbc5723080260c (.n 0x77a7cbc53230ac400c (.n 0x77a7cbc4c230ac400c .e .e) .e) (.n 0x77a7cbc57230ac400c .e .e))) (.n 0x77a7ce25e230ac260c (.n 0x77a7cd25e230ac400c (.n 0x77a7cc85e230ac400c (.n 0x77a7cbc5c230ac400c .e .e) .e) (.n 0x77a7ce24615880260c .e .e)) (.n 0x77a7cfa5e230ac400c (.n 0x77a7cfa5e23080260c (.n 0x77a7ce25e230ac400c .e .e) .e) (.n 0x77a7d1c5e230ac400c .e .e))))))
private def dead_7_c6 : BST :=
  (.n 0x83a7cbc4613880260c (.n 0x77b657e5e23080260c (.n 0x77b653e5e230f4400c (.n 0x77afd3e5e23080260c (.n 0x77a993e5e230ac4013 (.n 0x77a993e5e230ac400c (.n 0x77a98bc4615880260c .e .e) .e) (.n 0x77ac13e5e230ac400c (.n 0x77aa93e5e230ac400c .e .e) .e)) (.n 0x77b653e5e2309c400c (.n 0x77b413e5e230ac400c (.n 0x77afd3e5e230ac400c .e .e) .e) (.n 0x77b653e5e230d4400c .e .e))) (.n 0x77b653e7d230ac400c (.n 0x77b653e71230ac400c (.n 0x77b653e71230ac260c (.n 0x77b653e5e2b918400c .e .e) .e) (.n 0x77b653e7d23080260c (.n 0x77b653e712f118560c .e .e) .e)) (.n 0x77b654c5e230ac4013 (.n 0x77b654c5e230ac400c (.n 0x77b653e7d2f118400c .e .e) .e) (.n 0x77b654c9f2f1185620 .e .e)))) (.n 0x7f3653e5e230f4400c (.n 0x77b993e5e230ac400c (.n 0x77b753e5e230ac400c (.n 0x77b657e9f2f118400c (.n 0x77b657e5e230ac400c .e .e) .e) (.n 0x77b953e5e230ac400c (.n 0x77b893e5e230ac400c .e .e) .e)) (.n 0x7b3bd3e5e230ac400c (.n 0x79bbd3e5e230ac400c (.n 0x78bbd3e5e230ac400c .e .e) .e) (.n 0x7d27cbc4615880260c .e .e))) (.n 0x7f3657e5e23080260c (.n 0x7f3653e7d23080260c (.n 0x7f3653e71230ac260c (.n 0x7f3653e5e2b918260c .e .e) .e) (.n 0x7f3654c5e230ac4013 .e .e)) (.n 0x80b653e71230ac260c (.n 0x803653e71230ac260c (.n 0x7f3bd3e5e230ac400c .e .e) .e) (.n 0x813bd3e5e230ac400c .e .e))))) (.n 0x8ba7cbc2b1004c1807 (.n 0x883653e7d23080260c (.n 0x843657e5e23080260c (.n 0x843653e71230ac260c (.n 0x843653e5e230f4400c (.n 0x83a7cbc4615880260c .e .e) .e) (.n 0x843654c5e230ac4013 (.n 0x843653e7d23080260c .e .e) .e)) (.n 0x87b657e5e23080260c (.n 0x85b653e7d23080260c (.n 0x843bd3e5e230ac400c .e .e) .e) (.n 0x883653e5e23080260c .e .e))) (.n 0x8ba7cbc2b1004c1802 (.n 0x8a3653e5e230f4400c (.n 0x8a3653e5e230ac400c (.n 0x883657e5e23080260c .e .e) .e) (.n 0x8ba7cbc2b1004c1801 (.n 0x8a3bd3e5e230ac400c .e .e) .e)) (.n 0x8ba7cbc2b1004c1805 (.n 0x8ba7cbc2b1004c1804 (.n 0x8ba7cbc2b1004c1803 .e .e) .e) (.n 0x8ba7cbc2b1004c1806 .e .e)))) (.n 0x8ba7cbc2b13880260c (.n 0x8ba7cbc2b1004c220c (.n 0x8ba7cbc2b1004c180a (.n 0x8ba7cbc2b1004c1809 (.n 0x8ba7cbc2b1004c1808 .e .e) .e) (.n 0x8ba7cbc2b1004c1c0c (.n 0x8ba7cbc2b1004c180b .e .e) .e)) (.n 0x8ba7cbc2b12080260c (.n 0x8ba7cbc2b10074260c (.n 0x8ba7cbc2b10068260c .e .e) .e) (.n 0x8ba7cbc2b13080260c .e .e))) (.n 0x8ba7cbc461e880260c (.n 0x8ba7cbc4613880260c (.n 0x8ba7cbc3d15880260c (.n 0x8ba7cbc3515880260c .e .e) .e) (.n 0x8ba7cbc461a880260c .e .e)) (.n 0x8ba7cbc4c15880260c (.n 0x8ba7cbc4715880260c (.n 0x8ba7cbc461e8ac400c .e .e) .e) (.n 0x8ba7cbc5315880260c .e .e))))))
private def dead_7_c7 : BST :=
  (.n 0x8bb653e712f0ac260c (.n 0x8ba993e5e15880260c (.n 0x8ba7ce25e15880260c (.n 0x8ba7cbc5c15880260c (.n 0x8ba7cbc5723080260c (.n 0x8ba7cbc5715880260c .e .e) (.n 0x8ba7cbc5a15880260c .e .e)) (.n 0x8ba7cd25e15880260c (.n 0x8ba7cc85e15880260c .e .e) (.n 0x8ba7ce24615880260c .e .e))) (.n 0x8ba7cfa5e23080260c (.n 0x8ba7cfa4615880260c (.n 0x8ba7ce25e230ac260c .e .e) (.n 0x8ba7cfa5e15880260c .e .e)) (.n 0x8ba7d345e15880260c (.n 0x8ba7d1c5e15880260c .e .e) (.n 0x8ba98bc4615880260c .e .e)))) (.n 0x8bb653e5e13880260c (.n 0x8bafcbc4615880260c (.n 0x8baa93e5e15880260c (.n 0x8ba993e5e230ac4013 .e .e) (.n 0x8bac13e5e15880260c .e .e)) (.n 0x8bafd3e5e23080260c (.n 0x8bafd3e5e15880260c .e .e) (.n 0x8bb413e5e15880260c .e .e))) (.n 0x8bb653e5e298ac400c (.n 0x8bb653e5e1e8ac400c (.n 0x8bb653e5e1a880260c .e .e) (.n 0x8bb653e5e230f4400c .e .e)) (.n 0x8bb653e7115880260c (.n 0x8bb653e5e2b880260c .e .e) (.n 0x8bb653e71230ac260c .e .e))))) (.n 0x8bbbdb29f2f0ac400c (.n 0x8bb657e5e23080260c (.n 0x8bb654c5e15880260c (.n 0x8bb653e7d23080260c (.n 0x8bb653e7d15880260c .e .e) (.n 0x8bb653e7d2f080260c .e .e)) (.n 0x8bb654c9f2f0ac4013 (.n 0x8bb654c5e230ac4013 .e .e) (.n 0x8bb657e5e15880260c .e .e))) (.n 0x8bb953e5e15880260c (.n 0x8bb753e5e15880260c (.n 0x8bb657e9f2f080260c .e .e) (.n 0x8bb893e5e15880260c .e .e)) (.n 0x8bbbd3e5e15880260c (.n 0x8bb993e5e15880260c .e .e) (.n 0x8bbbd3e5e230ac400c .e .e)))) (.n 0x9427cbc53230ac400c (.n 0x8d45d3e5e15880260c (.n 0x8bc213e5e15880260c (.n 0x8bbf93e5e15880260c .e .e) (.n 0x8c45d3e5e15880260c .e .e)) (.n 0x9045d3e5e15880260c (.n 0x8ec5d3e5e15880260c .e .e) (.n 0x9427cbc4615880260c .e .e))) (.n 0x9445d3e5e230ac400c (.n 0x943bd3e5e230ac400c (.n 0x943653e5e230ac400c .e .e) (.n 0x9445d3e5e15880260c .e .e)) (.n 0x9645d3e5e15880260c (.n 0x9445db29f2f0ac400c .e .e) .e)))))
private def dead_7 : BST :=
  (.n 0x6ca98fa5e230ac4013 (.n 0x6ca7cbc5723098260c (.n 0x6c27cbc4615880260c dead_7_c0 dead_7_c1) (.n 0x6ca7cfa4613080260c dead_7_c2 dead_7_c3)) (.n 0x77a7d345e230ac400c (.n 0x6cb197e5e23080260c dead_7_c4 dead_7_c5) (.n 0x8ba7cbc53230ac400c dead_7_c6 dead_7_c7)))
private def dead_8 : BST :=
  (.n 0xd94f9788c2b1004c180b (.n 0x6ca98bc4615880260c (.n 0x6ca7cbc461a880260c (.n 0x3657e5e23080260c (.n 0x3653e7d23080260c (.n 0x3653e71230ac260c (.n 0x3653e5e230f4400c .e .e) .e) (.n 0x3654c5e230ac4013 .e .e)) (.n 0x45d3e5e15880260c (.n 0x3bd3e5e230ac400c .e .e) (.n 0x6ca7cbc4613880260c .e .e))) (.n 0x6ca7ce24615880260c (.n 0x6ca7cbc53230ac400c (.n 0x6ca7cbc461e8ac400c (.n 0x6ca7cbc461e880260c .e .e) .e) (.n 0x6ca7cbc5723080260c .e .e)) (.n 0x6ca7cfa4615880260c (.n 0x6ca7ce25e230ac260c .e .e) (.n 0x6ca7cfa5e23080260c .e .e)))) (.n 0xd94f9788c2b1004c1802 (.n 0x77b653e5e230ac400c (.n 0x6cafd3e5e23080260c (.n 0x6cafcbc4615880260c (.n 0x6ca993e5e230ac4013 .e .e) .e) (.n 0x77a7cbc4615880260c .e .e)) (.n 0x8bb653e5e15880260c (.n 0x8ba7cbc4615880260c .e .e) (.n 0xd94f9788c2b1004c1801 .e .e))) (.n 0xd94f9788c2b1004c1807 (.n 0xd94f9788c2b1004c1805 (.n 0xd94f9788c2b1004c1804 (.n 0xd94f9788c2b1004c1803 .e .e) .e) (.n 0xd94f9788c2b1004c1806 .e .e)) (.n 0xd94f9788c2b1004c1809 (.n 0xd94f9788c2b1004c1808 .e .e) (.n 0xd94f9788c2b1004c180a .e .e))))) (.n 0xd94f9c4bc4615880260c (.n 0xd94f9788c3d15880260c (.n 0xd94f9788c2b12080260c (.n 0xd94f9788c2b10068260c (.n 0xd94f9788c2b1004c220c (.n 0xd94f9788c2b1004c1c0c .e .e) .e) (.n 0xd94f9788c2b10074260c .e .e)) (.n 0xd94f9788c2b13880260c (.n 0xd94f9788c2b13080260c .e .e) (.n 0xd94f9788c3515880260c .e .e))) (.n 0xd94f978b44615880260c (.n 0xd94f978a64615880260c (.n 0xd94f978984615880260c (.n 0xd94f9788e4615880260c .e .e) .e) (.n 0xd94f978ae4615880260c .e .e)) (.n 0xd94f990bc4615880260c (.n 0xd94f978b84615880260c .e .e) (.n 0xd94f9a4bc4615880260c .e .e)))) (.n 0xdd6ca7cbc4615880260c (.n 0xd95527cbc4615880260c (.n 0xd94fa68bc4615880260c (.n 0xd94fa38bc4615880260c (.n 0xd94f9f4bc4615880260c .e .e) .e) (.n 0xd95327cbc4615880260c .e .e)) (.n 0xd95fa7cbc4615880260c (.n 0xd95827cbc4615880260c .e .e) (.n 0xd96827cbc4615880260c .e .e))) (.n 0xef6ca7cbc4615880260c (.n 0xe56ca7cbc4615880260c (.n 0xe26ca7cbc4615880260c .e .e) (.n 0xe66ca7cbc4615880260c .e .e)) (.n 0x1086ca7cbc4615880260c (.n 0xfe6ca7cbc4615880260c .e .e) (.n 0x1176ca7cbc4615880260c .e .e))))))
private def dead_9 : BST :=
  (.n 0x6ca7cbc4615880260c .e .e)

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
  | 9 => dead_9
  | _ => .e

private theorem hvalid_0 : allBST (checkState dead_0 0) dead_1 = true := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_1 : allBST (checkState dead_1 1) dead_2 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_2_c0 : allBST (checkState dead_2 2) dead_3_c0 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_2_c1 : allBST (checkState dead_2 2) dead_3_c1 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_2 : allBST (checkState dead_2 2) dead_3 = true := by
  simp only [dead_3, allBST, hvalid_2_c0, hvalid_2_c1, Bool.and_true]
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_3_c0 : allBST (checkState dead_3 3) dead_4_c0 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_3_c1 : allBST (checkState dead_3 3) dead_4_c1 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_3_c2 : allBST (checkState dead_3 3) dead_4_c2 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_3_c3 : allBST (checkState dead_3 3) dead_4_c3 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_3_c4 : allBST (checkState dead_3 3) dead_4_c4 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_3_c5 : allBST (checkState dead_3 3) dead_4_c5 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_3_c6 : allBST (checkState dead_3 3) dead_4_c6 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_3 : allBST (checkState dead_3 3) dead_4 = true := by
  simp only [dead_4, allBST, hvalid_3_c0, hvalid_3_c1, hvalid_3_c2, hvalid_3_c3, hvalid_3_c4, hvalid_3_c5, hvalid_3_c6, Bool.and_true]
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c0 : allBST (checkState dead_4 4) dead_5_c0 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c1 : allBST (checkState dead_4 4) dead_5_c1 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c2 : allBST (checkState dead_4 4) dead_5_c2 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c3 : allBST (checkState dead_4 4) dead_5_c3 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c4 : allBST (checkState dead_4 4) dead_5_c4 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c5 : allBST (checkState dead_4 4) dead_5_c5 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c6 : allBST (checkState dead_4 4) dead_5_c6 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c7 : allBST (checkState dead_4 4) dead_5_c7 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c8 : allBST (checkState dead_4 4) dead_5_c8 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c9 : allBST (checkState dead_4 4) dead_5_c9 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c10 : allBST (checkState dead_4 4) dead_5_c10 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c11 : allBST (checkState dead_4 4) dead_5_c11 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c12 : allBST (checkState dead_4 4) dead_5_c12 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c13 : allBST (checkState dead_4 4) dead_5_c13 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c14 : allBST (checkState dead_4 4) dead_5_c14 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c15 : allBST (checkState dead_4 4) dead_5_c15 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c16 : allBST (checkState dead_4 4) dead_5_c16 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c17 : allBST (checkState dead_4 4) dead_5_c17 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4 : allBST (checkState dead_4 4) dead_5 = true := by
  simp only [dead_5, allBST, hvalid_4_c0, hvalid_4_c1, hvalid_4_c2, hvalid_4_c3, hvalid_4_c4, hvalid_4_c5, hvalid_4_c6, hvalid_4_c7, hvalid_4_c8, hvalid_4_c9, hvalid_4_c10, hvalid_4_c11, hvalid_4_c12, hvalid_4_c13, hvalid_4_c14, hvalid_4_c15, hvalid_4_c16, hvalid_4_c17, Bool.and_true]
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c0 : allBST (checkState dead_5 5) dead_6_c0 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c1 : allBST (checkState dead_5 5) dead_6_c1 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c2 : allBST (checkState dead_5 5) dead_6_c2 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c3 : allBST (checkState dead_5 5) dead_6_c3 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c4 : allBST (checkState dead_5 5) dead_6_c4 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c5 : allBST (checkState dead_5 5) dead_6_c5 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c6 : allBST (checkState dead_5 5) dead_6_c6 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c7 : allBST (checkState dead_5 5) dead_6_c7 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c8 : allBST (checkState dead_5 5) dead_6_c8 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c9 : allBST (checkState dead_5 5) dead_6_c9 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c10 : allBST (checkState dead_5 5) dead_6_c10 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c11 : allBST (checkState dead_5 5) dead_6_c11 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c12 : allBST (checkState dead_5 5) dead_6_c12 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c13 : allBST (checkState dead_5 5) dead_6_c13 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c14 : allBST (checkState dead_5 5) dead_6_c14 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c15 : allBST (checkState dead_5 5) dead_6_c15 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c16 : allBST (checkState dead_5 5) dead_6_c16 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c17 : allBST (checkState dead_5 5) dead_6_c17 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c18 : allBST (checkState dead_5 5) dead_6_c18 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5 : allBST (checkState dead_5 5) dead_6 = true := by
  simp only [dead_6, allBST, hvalid_5_c0, hvalid_5_c1, hvalid_5_c2, hvalid_5_c3, hvalid_5_c4, hvalid_5_c5, hvalid_5_c6, hvalid_5_c7, hvalid_5_c8, hvalid_5_c9, hvalid_5_c10, hvalid_5_c11, hvalid_5_c12, hvalid_5_c13, hvalid_5_c14, hvalid_5_c15, hvalid_5_c16, hvalid_5_c17, hvalid_5_c18, Bool.and_true]
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c0 : allBST (checkState dead_6 6) dead_7_c0 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c1 : allBST (checkState dead_6 6) dead_7_c1 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c2 : allBST (checkState dead_6 6) dead_7_c2 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c3 : allBST (checkState dead_6 6) dead_7_c3 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c4 : allBST (checkState dead_6 6) dead_7_c4 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c5 : allBST (checkState dead_6 6) dead_7_c5 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c6 : allBST (checkState dead_6 6) dead_7_c6 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c7 : allBST (checkState dead_6 6) dead_7_c7 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6 : allBST (checkState dead_6 6) dead_7 = true := by
  simp only [dead_7, allBST, hvalid_6_c0, hvalid_6_c1, hvalid_6_c2, hvalid_6_c3, hvalid_6_c4, hvalid_6_c5, hvalid_6_c6, hvalid_6_c7, Bool.and_true]
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_7 : allBST (checkState dead_7 7) dead_8 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_8 : allBST (checkState dead_8 8) dead_9 = true := by
  decide +kernel

private theorem hvalid_all (r : ℕ) (hr : r < 9) :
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
  | 8 => exact hvalid_8
  | n + 9 => omega

private def DeadCode (r : ℕ) (S : Finset W) : Prop :=
  ∃ code : ℕ, bstMem code (dead r) = true ∧ ((decode 11 code).map wireW).toFinset = S

private theorem inDead_sound {r : ℕ} {w : W} {keptIds : List ℕ}
    (hb : ∀ i ∈ keptIds, i + 1 < 512)
    (h : inDead (dead r) w keptIds = true) :
    DeadCode r (insert w (keptIds.map wireW).toFinset) := by
  unfold inDead at h
  cases hid : idOf w wireIdTree with
  | none => simp [hid] at h
  | some wid =>
    simp only [hid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨hw, hwid⟩, hlen, hmem⟩
    refine ⟨encode (sortNat (wid :: keptIds)), hmem, ?_⟩
    have hball : ∀ i ∈ sortNat (wid :: keptIds), i + 1 < 512 := by
      intro i hi; rw [mem_sortNat] at hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hwid
      · exact hb i hi
    rw [decode_encode 11 _ hlen hball]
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
    (hb : ∀ i ∈ aId :: bId :: rIds, i + 1 < 512)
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
  have hbk : ∀ i ∈ keptIds, i + 1 < 512 := by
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

private theorem dead_sound : ∀ r ≤ 9, ∀ S : Finset W, DeadCode r S → ¬ live basicOps goal r S := by
  intro r
  induction r with
  | zero => intro _ S ⟨code, hmem, _⟩ _; simp [dead, dead_0, bstMem] at hmem
  | succ r ih =>
    intro hr S ⟨code, hmem, hS⟩ hl
    have hchk := allBST_mem (hvalid_all r (by omega)) hmem
    unfold checkState at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hchk
    rcases hchk with ⟨⟨⟨hsort, hnegoal⟩, hallB⟩, hpairs⟩
    set ids := decode 11 code
    have hndW : (ids.map wireW).Nodup := strictSorted_nodup hsort
    have hallB' : ∀ i ∈ ids, i + 1 < 512 := fun i hi =>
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
        have hbx : ∀ i ∈ xId :: yId :: rIds, i + 1 < 512 := fun i hi =>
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
    ids.all (fun i => decide (i + 1 < 512)) &&
    let s := sortNat ids
    decide (s.length ≤ 11) &&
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
    have hb : ∀ i ∈ sortNat ids, i + 1 < 512 := fun i hi =>
      decide_eq_true_eq.mp (List.all_eq_true.mp hallB i ((mem_sortNat i ids).mp hi))
    rw [decode_encode 11 _ hlen hb]
    rw [← hmap]
    ext u
    simp only [List.mem_toFinset, List.mem_map, mem_sortNat]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem all_front : rawInputs.sublists.all
    (fun l => decide (10 < l.length) || (cuts l != allP) || inDeadList (dead 9) l) = true := by
  decide +kernel

private theorem no_small (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hm : PEqualNP.MetaComplexity.Monotone2 C) (hs : C.size ≤ 13)
    (hr : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8959695723 (6 * i.val + j.val)) C) : False := by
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
  have hlen : decide (10 < l.length) = false := by simp; omega
  have hcutf : (cuts l != allP) = false := by simp [hcut]
  rw [hlen, hcutf] at hrow
  simp only [Bool.false_or] at hrow
  have hdc := inDeadList_sound hrow
  exact dead_sound 9 (le_refl _) S (hlS ▸ hdc) hl

end PEqualNP.Outside.V_meta_124316__k14_aux

theorem PEqualNP.Outside.V_meta_124316__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8959695723 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8959695723 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨?_, ?_⟩
  · exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [12, 16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 18] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [14, 19] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [18, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [22, 20] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [21, 23] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [24, 17] }], output := 25 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.Monotone2], by decide, by decide, by decide +kernel⟩
  · intro C hm _ hr
    by_contra hlt
    exact PEqualNP.Outside.V_meta_124316__k14_aux.no_small C hm (by omega) hr
