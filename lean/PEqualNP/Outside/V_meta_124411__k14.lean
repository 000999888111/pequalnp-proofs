import PEqualNP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FinCases

namespace PEqualNP.Outside.V_meta_124411__k14_aux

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

private def goal36 : Wire36 := 12652335299

private theorem full_build36 (C : Circuit) (basis : Monotone2 C)
    (fits : Represents (fun (i j : Fin 6) => (12652335299 : ℕ).testBit (6 * i.val + j.val)) C) :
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
  simp only [goal36, show (12652335299 : Wire36) = BitVec.ofNat 36 12652335299 from rfl, BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and]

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

private def pos36 : List (Fin 36) := [6, 7, 12, 17, 25, 29, 30, 31, 33]
private def neg36 : List (Fin 36) := [9, 11, 13, 15, 24, 27, 35]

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

private def rawInputs : List W := [0x1fff83060c183060c183, 0x7ffe0000c183060c183060c, 0x1fff80000003060c183060c1830, 0x3ffffe00000000004081020408102040, 0xfe00000fe03f9020408102040810, 0x7f0003f8001fc00408102040810204, 0x3f800000000000002952a54a952a54a9, 0x1fc07f0000042850a142850a142]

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

private def dropped_0 : Wire36 := in36 ⟨0, by decide⟩
private def dropped_1 : Wire36 := in36 ⟨3, by decide⟩
private def dropped_2 : Wire36 := in36 ⟨8, by decide⟩
private def dropped_3 : Wire36 := in36 ⟨10, by decide⟩

private def droppedList : List Wire36 := [dropped_0, dropped_1, dropped_2, dropped_3]

private theorem need_drop_0 {s : Finset Wire36} {n : ℕ}
    (b : build ops36 goal36 n s) (sub : s ⊆ initial36) : dropped_0 ∈ s := by
  apply input_forced (p := 0) (q := 18) b sub (by decide) (by decide)
  have individual : ∀ k : Fin 12, in36 k ≠ dropped_0 → (in36 k).getLsbD 0 ≤ (in36 k).getLsbD 18 := by
    intro k; fin_cases k <;> decide +kernel
  intro w mem diff
  rcases Finset.mem_insert.mp mem with rfl | raw
  · decide
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp raw
    exact individual k diff
private theorem need_drop_1 {s : Finset Wire36} {n : ℕ}
    (b : build ops36 goal36 n s) (sub : s ⊆ initial36) : dropped_1 ∈ s := by
  apply input_forced (p := 21) (q := 3) b sub (by decide) (by decide)
  have individual : ∀ k : Fin 12, in36 k ≠ dropped_1 → (in36 k).getLsbD 21 ≤ (in36 k).getLsbD 3 := by
    intro k; fin_cases k <;> decide +kernel
  intro w mem diff
  rcases Finset.mem_insert.mp mem with rfl | raw
  · decide
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp raw
    exact individual k diff
private theorem need_drop_2 {s : Finset Wire36} {n : ℕ}
    (b : build ops36 goal36 n s) (sub : s ⊆ initial36) : dropped_2 ∈ s := by
  apply input_forced (p := 14) (q := 13) b sub (by decide) (by decide)
  have individual : ∀ k : Fin 12, in36 k ≠ dropped_2 → (in36 k).getLsbD 14 ≤ (in36 k).getLsbD 13 := by
    intro k; fin_cases k <;> decide +kernel
  intro w mem diff
  rcases Finset.mem_insert.mp mem with rfl | raw
  · decide
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp raw
    exact individual k diff
private theorem need_drop_3 {s : Finset Wire36} {n : ℕ}
    (b : build ops36 goal36 n s) (sub : s ⊆ initial36) : dropped_3 ∈ s := by
  apply input_forced (p := 16) (q := 13) b sub (by decide) (by decide)
  have individual : ∀ k : Fin 12, in36 k ≠ dropped_3 → (in36 k).getLsbD 16 ≤ (in36 k).getLsbD 13 := by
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
  (.b (.b (.b (.b (.b (.b (.b (.b (.b (.l 0x0) (.l 0x3ffffe00000fe03f9020408102040810)) (.b (.l 0x7ffe03f80fffff942850a142850a14) (.l 0x0))) (.b (.b (.l 0x1ffffffe0003c78f1e3c78f1e3c) (.l 0x0)) (.b (.l 0x3f8001fff8001fffbb76eddbb76eddbb) (.l 0x0)))) (.b (.b (.b (.l 0x1fc000000000000000000000000) (.l 0x3ffffffff800000079f3e7cf9f3e7cf9)) (.b (.l 0x3f80000007ffe0000c183060c183060c) (.l 0x0))) (.b (.b (.l 0x7f0000000000000000000000000000) (.l 0x0)) (.b (.l 0x3fff000000001fff83060c183060c183) (.l 0x0))))) (.b (.b (.b (.b (.l 0xfffff83060c183060c183) (.l 0x3ffffffc0000003fc081020408102040)) (.b (.l 0x3f800000000000003972e5cb972e5cb9) (.l 0x0))) (.b (.b (.l 0xfffc000fe03f9020408102040810) (.l 0x0)) (.b (.l 0x3f80fe0007ffe03f9020408102040810) (.l 0x0)))) (.b (.b (.b (.l 0x1fc07ffffffc3870e1c3870e1c3) (.l 0x0)) (.b (.l 0x3f8001fc00001fffab56ad5ab56ad5ab) (.l 0x0))) (.b (.b (.l 0x7f01fc07f01fffc3870e1c3870e1c3) (.l 0x0)) (.b (.l 0x3fff01fff80000003972e5cb972e5cb9) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x3f8000000000000000) (.l 0x3ffffe03f8001fc00408102040810204)) (.b (.l 0x7fffffffffffffbc78f1e3c78f1e3c) (.l 0x0))) (.b (.b (.l 0xfe00000fffff93264c993264c993) (.l 0x0)) (.b (.l 0x3f80fe0000001fff83060c183060c183) (.l 0x0)))) (.b (.b (.b (.l 0x1fc07f01fff8000000000000000) (.l 0x3ffffffffff01fc0468d1a3468d1a346)) (.b (.l 0x3f800003f80000002952a54a952a54a9) (.l 0x0))) (.b (.b (.l 0x7f0003f8001fff870e1c3870e1c387) (.l 0x0)) (.b (.l 0x3fff0003f8001fc02d5ab56ad5ab56ad) (.l 0x0))))) (.b (.b (.b (.b (.l 0x7ffe03f8c183060c183060c) (.l 0x3ffffffc07f01fffc2850a142850a142)) (.b (.l 0x3f800000000fe0002952a54a952a54a9) (.l 0x0))) (.b (.b (.l 0xfffff80fe03fb060c183060c1830) (.l 0x0)) (.b (.l 0x3f80fffff80fe03f9020408102040810) (.l 0x0)))) (.b (.b (.b (.l 0x1fff8001fffb366cd9b366cd9b3) (.l 0x0)) (.b (.l 0x3f8001fff80000000000000000000000) (.l 0x0))) (.b (.b (.l 0x7f01ffffffffc00c183060c183060c) (.l 0x0)) (.b (.l 0x3ffffe000000000042850a142850a142) (.l 0x0))))))) (.b (.b (.b (.b (.b (.b (.l 0x810204081020408) (.l 0x3ffffe0007ffe0004c993264c993264c)) (.b (.l 0x7ffffff80fe03fb060c183060c1830) (.l 0x0))) (.b (.b (.l 0xfe0000001fff83060c183060c183) (.l 0x0)) (.b (.l 0x3f8001fffff000007bf7efdfbf7efdfb) (.l 0x0)))) (.b (.b (.b (.l 0x1fc07f0000042850a142850a142) (.l 0x3ffffffff80fffffbd7af5ebd7af5ebd)) (.b (.l 0x3f80000007ffe0002d5ab56ad5ab56ad) (.l 0x0))) (.b (.b (.l 0x7f000007ffe0000c183060c183060c) (.l 0x0)) (.b (.l 0x3fff000007ffe0000c183060c183060c) (.l 0x0))))) (.b (.b (.b (.b (.l 0x7ffe0000000000000000000) (.l 0x3ffffffc07f000006bd7af5ebd7af5eb)) (.b (.l 0x3f80000000001fff8b162c58b162c58b) (.l 0x0))) (.b (.b (.l 0xfffc07ffe03fd2a54a952a54a952) (.l 0x0)) (.b (.l 0x3f80fffc000fe03f9020408102040810) (.l 0x0)))) (.b (.b (.b (.l 0x1fff80000003162c58b162c58b1) (.l 0x0)) (.b (.l 0x3f8001fc07f01fffebd7af5ebd7af5eb) (.l 0x0))) (.b (.b (.l 0x7f01fff8001fff8408102040810204) (.l 0x0)) (.b (.l 0x3fff01ffffffffc00c183060c183060c) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x1fff8b162c58b162c58b) (.l 0x3ffffe03ffffffc00c183060c183060c)) (.b (.l 0x3f800000000000002040810204081020) (.l 0x0))) (.b (.b (.l 0xfe0007ffffff9020408102040810) (.l 0x0)) (.b (.l 0x3f80fe00000fe03fb972e5cb972e5cb9) (.l 0x0)))) (.b (.b (.b (.l 0x1fc07ffe0000c183060c183060c) (.l 0x3fffffffffffffc00c183060c183060c)) (.b (.l 0x3f8001fc000000000000000000000000) (.l 0x0))) (.b (.b (.l 0x7f0003ffffffc00c183060c183060c) (.l 0x0)) (.b (.l 0x3fff0003ffffffc00c183060c183060c) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3f8001fff83060c183060c183) (.l 0x3ffffffc07ffe0004e9d3a74e9d3a74e)) (.b (.l 0x3f80000007f01fc02952a54a952a54a9) (.l 0x0))) (.b (.b (.l 0xffffffffe03fbc78f1e3c78f1e3c) (.l 0x0)) (.b (.l 0x3f80ffffffffe03fb060c183060c1830) (.l 0x0)))) (.b (.b (.b (.l 0x1fffff0000072e5cb972e5cb972) (.l 0x0)) (.b (.l 0x3f8001fff80000003870e1c3870e1c38) (.l 0x0))) (.b (.b (.l 0x7f01ffffffffffcf9f3e7cf9f3e7cf) (.l 0x0)) (.b (.l 0x3ffffe0000001fffc081020408102040) (.l 0x0)))))))) (.b (.b (.b (.b (.b (.b (.b (.l 0x204081020408102) (.l 0x3ffffe0007f000004081020408102040)) (.b (.l 0x7ffe03ffffffff9c3870e1c3870e1c) (.l 0x0))) (.b (.b (.l 0x1ffffffffffc3870e1c3870e1c3) (.l 0x0)) (.b (.l 0x3f8001fffff000003060c183060c1830) (.l 0x0)))) (.b (.b (.b (.l 0x1fc00001fff83060c183060c183) (.l 0x3ffffffff80fe03fb060c183060c1830)) (.b (.l 0x3f80000007ffe0002952a54a952a54a9) (.l 0x0))) (.b (.b (.l 0x7f000007f000000000000000000000) (.l 0x0)) (.b (.l 0x3fff000007f000000000000000000000) (.l 0x0))))) (.b (.b (.b (.b (.l 0x7f01fc00000000000000000) (.l 0x3ffffffc07f000004081020408102040)) (.b (.l 0x3f80000000001fc02952a54a952a54a9) (.l 0x0))) (.b (.b (.l 0xfffc07f01fffc3870e1c3870e1c3) (.l 0x0)) (.b (.l 0x3f80fffc000000000000000000000000) (.l 0x0)))) (.b (.b (.b (.l 0x1fff80000000000000000000000) (.l 0x0)) (.b (.l 0x3f8001fc07f000006bd7af5ebd7af5eb) (.l 0x0))) (.b (.b (.l 0x7f01fff8001fc00408102040810204) (.l 0x0)) (.b (.l 0x3fff01fff8001fc03d7af5ebd7af5ebd) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x1fff8000000000000000) (.l 0x3ffffe03f80fe0004081020408102040)) (.b (.l 0x3f800000000000000102040810204081) (.l 0x0))) (.b (.b (.l 0xfe0007ffe03f9020408102040810) (.l 0x0)) (.b (.l 0x3f80fe00000fe03f9020408102040810) (.l 0x0)))) (.b (.b (.b (.l 0x1fc07f01fffc2850a142850a142) (.l 0x3fffffffffffe03fb060c183060c1830)) (.b (.l 0x3f800003f80fe0002952a54a952a54a9) (.l 0x0))) (.b (.b (.l 0x7f0003fff01fc00408102040810204) (.l 0x0)) (.b (.l 0x3fff0003fff01fc00408102040810204) (.l 0x0))))) (.b (.b (.b (.b (.l 0x7ffffff8f1e3c78f1e3c78f) (.l 0x3ffffffc07f01fffebd7af5ebd7af5eb)) (.b (.l 0x3f80000007f000000000000000000000) (.l 0x0))) (.b (.b (.l 0xfffff80fffffb366cd9b366cd9b3) (.l 0x0)) (.b (.l 0x3f80fffff80fe03fb972e5cb972e5cb9) (.l 0x0)))) (.b (.b (.b (.l 0x1fffff000003060c183060c1830) (.l 0x0)) (.b (.l 0x3f8001fff80000003060c183060c1830) (.l 0x0))) (.b (.b (.l 0x7f01ffffffffc04e9d3a74e9d3a74e) (.l 0x0)) (.b (.l 0x3ffffe000000003fc081020408102040) (.l 0x0))))))) (.b (.b (.b (.b (.b (.b (.l 0x2040810204081020) (.l 0x3ffffe0007ffe03f9020408102040810)) (.b (.l 0x7fffffffffe03fb060c183060c1830) (.l 0x0))) (.b (.b (.l 0xfe00000fe03fb060c183060c1830) (.l 0x0)) (.b (.l 0x3f80fe00000000000000000000000000) (.l 0x0)))) (.b (.b (.b (.l 0x1fc07f0003fc2850a142850a142) (.l 0x3ffffffffff0000072e5cb972e5cb972)) (.b (.l 0x3f80000007ffffc02d5ab56ad5ab56ad) (.l 0x0))) (.b (.b (.l 0x7f0003f8001fc00c183060c183060c) (.l 0x0)) (.b (.l 0x3fff0003f8001fc00408102040810204) (.l 0x0))))) (.b (.b (.b (.b (.l 0x7ffe0000d1a3468d1a3468d) (.l 0x3ffffffc07f01fc042850a142850a142)) (.b (.l 0x3f80000000001fffa952a54a952a54a9) (.l 0x0))) (.b (.b (.l 0xfffff80000003060c183060c1830) (.l 0x0)) (.b (.l 0x3f80fffff80000003060c183060c1830) (.l 0x0)))) (.b (.b (.b (.l 0x1fff800003fb060c183060c1830) (.l 0x0)) (.b (.l 0x3f8001fc07ffe0002d5ab56ad5ab56ad) (.l 0x0))) (.b (.b (.l 0x7f01fffff01fc0468d1a3468d1a346) (.l 0x0)) (.b (.l 0x3ffffe00000000000000000000000000) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x1fffc3870e1c3870e1c3) (.l 0x3ffffe03ffffffffbd7af5ebd7af5ebd)) (.b (.l 0x3f800000000000002b56ad5ab56ad5ab) (.l 0x0))) (.b (.b (.l 0xfffc000000000000000000000000) (.l 0x0)) (.b (.l 0x3f80fe0007ffe0000c183060c183060c) (.l 0x0)))) (.b (.b (.b (.l 0x1fc07ffe0004e9d3a74e9d3a74e) (.l 0x3fffffffffffffffbd7af5ebd7af5ebd)) (.b (.l 0x3f8001fc0000003fa952a54a952a54a9) (.l 0x0))) (.b (.b (.l 0x7f0003ffffffff8f1e3c78f1e3c78f) (.l 0x0)) (.b (.l 0x3fff0003ffffffffaf5ebd7af5ebd7af) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3f80fffff83060c183060c183) (.l 0x3ffffffc07ffe03fd2a54a952a54a952)) (.b (.l 0x3f80000007f01fffab56ad5ab56ad5ab) (.l 0x0))) (.b (.b (.l 0xffffffffffffb060c183060c1830) (.l 0x0)) (.b (.l 0x3fff0000000000000000000000000000) (.l 0x0)))) (.b (.b (.b (.l 0x1fffff01fffc3870e1c3870e1c3) (.l 0x0)) (.b (.l 0x3f8001fff800003fb972e5cb972e5cb9) (.l 0x0))) (.b (.b (.l 0x7ffe0007ffe03f9020408102040810) (.l 0x0)) (.b (.l 0x3ffffe0000001fffebd7af5ebd7af5eb) (.l 0x0))))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.l 0x102040810204081) (.l 0x3ffffe00000fe03fd0a142850a142850)) (.b (.l 0x7ffe03ffffffc00c183060c183060c) (.l 0x0))) (.b (.b (.l 0x1ffffffe00042850a142850a142) (.l 0x0)) (.b (.l 0x3f8001fff80fe0003972e5cb972e5cb9) (.l 0x0)))) (.b (.b (.b (.l 0x1fc0000003f8000000000000000) (.l 0x3ffffffff8001fc00408102040810204)) (.b (.l 0x3f80000007ffe0000d1a3468d1a3468d) (.l 0x0))) (.b (.b (.l 0x7f000000001fff83060c183060c183) (.l 0x0)) (.b (.l 0x3fff000000001fffab56ad5ab56ad5ab) (.l 0x0))))) (.b (.b (.b (.b (.l 0x7f000000000000000000000) (.l 0x3ffffffc07f000000000000000000000)) (.b (.l 0x3f8000000000003fa952a54a952a54a9) (.l 0x0))) (.b (.b (.l 0xfffc07f0000042850a142850a142) (.l 0x0)) (.b (.l 0x3f80fe0007ffe03fbd7af5ebd7af5ebd) (.l 0x0)))) (.b (.b (.b (.l 0x1fc07ffffffcf9f3e7cf9f3e7cf) (.l 0x0)) (.b (.l 0x3f8001fc07f0000042850a142850a142) (.l 0x0))) (.b (.b (.l 0x7f01fff80000003060c183060c1830) (.l 0x0)) (.b (.l 0x3fff01fff8001fc00408102040810204) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x1fc00000000000000000) (.l 0x3ffffe03f8001fc04489122448912244)) (.b (.l 0x3f800000000000000000000000000000) (.l 0x0))) (.b (.b (.l 0xfe0007ffe0000c183060c183060c) (.l 0x0)) (.b (.l 0x3f80fe0000001fffab56ad5ab56ad5ab) (.l 0x0)))) (.b (.b (.b (.l 0x1fc07f01fff83060c183060c183) (.l 0x3fffffffffffe00042850a142850a142)) (.b (.l 0x3f800003f8001fffab56ad5ab56ad5ab) (.l 0x0))) (.b (.b (.l 0x7f0003f80fffc00408102040810204) (.l 0x0)) (.b (.l 0x3fff0003f8001fffaf5ebd7af5ebd7af) (.l 0x0))))) (.b (.b (.b (.b (.l 0x7ffffc00c183060c183060c) (.l 0x3ffffffc07f01fffc3870e1c3870e1c3)) (.b (.l 0x3f800000000fffffab56ad5ab56ad5ab) (.l 0x0))) (.b (.b (.l 0xfffff80fffffb060c183060c1830) (.l 0x0)) (.b (.l 0x3f80fffff80fe03fb060c183060c1830) (.l 0x0)))) (.b (.b (.b (.l 0x1fff80fe0003060c183060c1830) (.l 0x0)) (.b (.l 0x3f8001fff80000002952a54a952a54a9) (.l 0x0))) (.b (.b (.l 0x7f01ffffffffc03c78f1e3c78f1e3c) (.l 0x0)) (.b (.l 0x3ffffe000000000069d3a74e9d3a74e9) (.l 0x0))))))) (.b (.b (.b (.b (.b (.b (.l 0x1020408102040810) (.l 0x3ffffe0007ffe0006ddbb76eddbb76ed)) (.b (.l 0x7ffffff80fffffb468d1a3468d1a34) (.l 0x0))) (.b (.b (.l 0xfe00000fe03f9020408102040810) (.l 0x0)) (.b (.l 0x3f8001ffffffe0003d7af5ebd7af5ebd) (.l 0x0)))) (.b (.b (.b (.l 0x1fc07f0000043870e1c3870e1c3) (.l 0x3ffffffffff0000042850a142850a142)) (.b (.l 0x3f80000007ffe03fad5ab56ad5ab56ad) (.l 0x0))) (.b (.b (.l 0x7f0003f8001fc00408102040810204) (.l 0x0)) (.b (.l 0x3fff000007ffe0002d5ab56ad5ab56ad) (.l 0x0))))) (.b (.b (.b (.b (.l 0x7ffe0000c183060c183060c) (.l 0x3ffffffc07f0003fc2850a142850a142)) (.b (.l 0x3f80000000001fffa3468d1a3468d1a3) (.l 0x0))) (.b (.b (.l 0xfffc07ffffffd3a74e9d3a74e9d3) (.l 0x0)) (.b (.l 0x3f80fffc07ffe0000c183060c183060c) (.l 0x0)))) (.b (.b (.b (.l 0x1fff80000003870e1c3870e1c38) (.l 0x0)) (.b (.l 0x3f8001fc07ffe0000c183060c183060c) (.l 0x0))) (.b (.b (.l 0x7f01fffff000003060c183060c1830) (.l 0x0)) (.b (.l 0x3fff01ffffffffc03d7af5ebd7af5ebd) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x1fffa3468d1a3468d1a3) (.l 0x3ffffe03ffffffc04c993264c993264c)) (.b (.l 0x3f800000000000002952a54a952a54a9) (.l 0x0))) (.b (.b (.l 0xfe03f80fe03f9020408102040810) (.l 0x0)) (.b (.l 0x3f80fe00000fffffbb76eddbb76eddbb) (.l 0x0)))) (.b (.b (.b (.l 0x1fc07ffe00042850a142850a142) (.l 0x3fffffffffffffc04e9d3a74e9d3a74e)) (.b (.l 0x3f8001fc000000002952a54a952a54a9) (.l 0x0))) (.b (.b (.l 0x7f0003ffffffff8c183060c183060c) (.l 0x0)) (.b (.l 0x3fff0003ffffffc02d5ab56ad5ab56ad) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3f80fe0000000000000000000) (.l 0x3ffffffc07ffe0006fdfbf7efdfbf7ef)) (.b (.l 0x3f80000007f01fff83060c183060c183) (.l 0x0))) (.b (.b (.l 0xffffffffe03ff2e5cb972e5cb972) (.l 0x0)) (.b (.l 0x3f80ffffffffe03fbd7af5ebd7af5ebd) (.l 0x0)))) (.b (.b (.b (.l 0x1fffff01fc03060c183060c1830) (.l 0x0)) (.b (.l 0x3f8001fff80000003972e5cb972e5cb9) (.l 0x0))) (.b (.b (.l 0x7ffe00000fe03f9020408102040810) (.l 0x0)) (.b (.l 0x3ffffe0000001fffc3870e1c3870e1c3) (.l 0x0)))))))) (.b (.b (.b (.b (.b (.b (.b (.l 0x408102040810204) (.l 0x3ffffe0007f01fc04081020408102040)) (.b (.l 0x7ffffff8001fc00408102040810204) (.l 0x0))) (.b (.b (.l 0xfe00000000000000000000000000) (.l 0x0)) (.b (.l 0x3f8001fffff000003972e5cb972e5cb9) (.l 0x0)))) (.b (.b (.b (.l 0x1fc07f000000000000000000000) (.l 0x3ffffffff80fe03ff0e1c3870e1c3870)) (.b (.l 0x3f80000007ffe0002c58b162c58b162c) (.l 0x0))) (.b (.b (.l 0x7f000007f01fff83060c183060c183) (.l 0x0)) (.b (.l 0x3fff000007f000002952a54a952a54a9) (.l 0x0))))) (.b (.b (.b (.b (.l 0x7f01fff83060c183060c183) (.l 0x3ffffffc07f0000042850a142850a142)) (.b (.l 0x3f80000000001fff83060c183060c183) (.l 0x0))) (.b (.b (.l 0xfffc07ffe0000c183060c183060c) (.l 0x0)) (.b (.l 0x3f80fffc000000002952a54a952a54a9) (.l 0x0)))) (.b (.b (.b (.l 0x1fff80000003060c183060c1830) (.l 0x0)) (.b (.l 0x3f8001fc07f01fffc3870e1c3870e1c3) (.l 0x0))) (.b (.b (.l 0x7f01fff8001fc03468d1a3468d1a34) (.l 0x0)) (.b (.l 0x3fff01fffff000003060c183060c1830) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x1fff83060c183060c183) (.l 0x3ffffe03f80fffffbd7af5ebd7af5ebd)) (.b (.l 0x3f800000000000000810204081020408) (.l 0x0))) (.b (.b (.l 0xfe0007ffe03f9c3870e1c3870e1c) (.l 0x0)) (.b (.l 0x3f80fe00000fe03fb060c183060c1830) (.l 0x0)))) (.b (.b (.b (.l 0x1fc07f01fffc3870e1c3870e1c3) (.l 0x3fffffffffffe03ff2e5cb972e5cb972)) (.b (.l 0x3f800003ffffe0002d5ab56ad5ab56ad) (.l 0x0))) (.b (.b (.l 0x7f0003ffffffc00408102040810204) (.l 0x0)) (.b (.l 0x3fff0003ffffffc00408102040810204) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3f80000000000000000000000) (.l 0x3ffffffc07ffe00042850a142850a142)) (.b (.l 0x3f80000007f000002952a54a952a54a9) (.l 0x0))) (.b (.b (.l 0xffffffffe03fb060c183060c1830) (.l 0x0)) (.b (.l 0x3f80fffff80fffffbb76eddbb76eddbb) (.l 0x0)))) (.b (.b (.b (.l 0x1fffff0000042850a142850a142) (.l 0x0)) (.b (.l 0x3f8001fff80000003162c58b162c58b1) (.l 0x0))) (.b (.b (.l 0x7f01ffffffffff8c183060c183060c) (.l 0x0)) (.b (.l 0x3ffffe0000001fc04081020408102040) (.l 0x0))))))) (.b (.b (.b (.b (.b (.b (.l 0x4081020408102040) (.l 0x3ffffe03f80000004081020408102040)) (.b (.l 0x7fffffffffffc00c183060c183060c) (.l 0x0))) (.b (.b (.l 0xfe00000fffff9020408102040810) (.l 0x0)) (.b (.l 0x3f80fe00000000002952a54a952a54a9) (.l 0x0)))) (.b (.b (.b (.l 0x1fc07f01fc042850a142850a142) (.l 0x3ffffffffff000007bf7efdfbf7efdfb)) (.b (.l 0x3f80000007ffffffaf5ebd7af5ebd7af) (.l 0x0))) (.b (.b (.l 0x7f0003f8001fff8408102040810204) (.l 0x0)) (.b (.l 0x3fff0003f8001fc00c183060c183060c) (.l 0x0))))) (.b (.b (.b (.b (.l 0x7ffe0002c58b162c58b162c) (.l 0x3ffffffc07f01fffc081020408102040)) (.b (.l 0x3f80000000001fffab56ad5ab56ad5ab) (.l 0x0))) (.b (.b (.l 0xfffff80fe03f9020408102040810) (.l 0x0)) (.b (.l 0x3f80fffff80000003972e5cb972e5cb9) (.l 0x0)))) (.b (.b (.b (.l 0x1fff8001fc03060c183060c1830) (.l 0x0)) (.b (.l 0x3f8001fc07ffe0006fdfbf7efdfbf7ef) (.l 0x0))) (.b (.b (.l 0x7f01fffff01fffc78f1e3c78f1e3c7) (.l 0x0)) (.b (.l 0x3ffffe00000000004081020408102040) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0xfe0000000000000000000) (.l 0x3ffffffc000000004081020408102040)) (.b (.l 0x3f800000000000002d5ab56ad5ab56ad) (.l 0x0))) (.b (.b (.l 0xfffc00001fff83060c183060c183) (.l 0x0)) (.b (.l 0x3f80fe0007ffe0002d5ab56ad5ab56ad) (.l 0x0)))) (.b (.b (.b (.l 0x1fc07ffe03f8c183060c183060c) (.l 0x0)) (.b (.l 0x3f8001fc00001fff83060c183060c183) (.l 0x0))) (.b (.b (.l 0x7f01fc07f0000042850a142850a142) (.l 0x0)) (.b (.l 0x3fff01fff80000003060c183060c1830) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3ffffe0000c183060c183060c) (.l 0x3ffffffff800000070e1c3870e1c3870)) (.b (.l 0x3f80000007ffe0000000000000000000) (.l 0x0))) (.b (.b (.l 0xfffffffffffff3e7cf9f3e7cf9f3) (.l 0x0)) (.b (.l 0x3fff0000000000002952a54a952a54a9) (.l 0x0)))) (.b (.b (.b (.l 0x1fffff01ffff3e7cf9f3e7cf9f3) (.l 0x0)) (.b (.l 0x3f8001fff8001fc03972e5cb972e5cb9) (.l 0x0))) (.b (.b (.l 0x7ffe03f8001fc00408102040810204) (.l 0x0)) (.b (.l 0x3ffffe00000fe0004081020408102040) (.l 0x0))))))))))

private def wireW (i : ℕ) : W := wGet 9 i wireArr

private def wireIdTree : IdBST :=
  (.n 0x3f80000000001fffab56ad5ab56ad5ab 151 (.n 0xfe0007ffe03f9c3870e1c3870e1c 75 (.n 0x1fc07f0000043870e1c3870e1c3 37 (.n 0x7f01fc00000000000000000 18 (.n 0x1fc00000000000000000 9 (.n 0x810204081020408 4 (.n 0x204081020408102 2 (.n 0x102040810204081 1 (.n 0x0 0 .e .e) .e) (.n 0x408102040810204 3 .e .e)) (.n 0x4081020408102040 7 (.n 0x2040810204081020 6 (.n 0x1020408102040810 5 .e .e) .e) (.n 0x3f8000000000000000 8 .e .e))) (.n 0x1fffc3870e1c3870e1c3 14 (.n 0x1fff8b162c58b162c58b 12 (.n 0x1fff83060c183060c183 11 (.n 0x1fff8000000000000000 10 .e .e) .e) (.n 0x1fffa3468d1a3468d1a3 13 .e .e)) (.n 0xfffff83060c183060c183 16 (.n 0xfe0000000000000000000 15 .e .e) (.n 0x7f000000000000000000000 17 .e .e)))) (.n 0x3f8001fff83060c183060c183 28 (.n 0x7ffe0002c58b162c58b162c 23 (.n 0x7ffe0000c183060c183060c 21 (.n 0x7ffe0000000000000000000 20 (.n 0x7f01fff83060c183060c183 19 .e .e) .e) (.n 0x7ffe0000d1a3468d1a3468d 22 .e .e)) (.n 0x7ffffff8f1e3c78f1e3c78f 26 (.n 0x7ffffc00c183060c183060c 25 (.n 0x7ffe03f8c183060c183060c 24 .e .e) .e) (.n 0x3f80000000000000000000000 27 .e .e))) (.n 0x1fc0000003f8000000000000000 33 (.n 0x3ffffe0000c183060c183060c 31 (.n 0x3f80fffff83060c183060c183 30 (.n 0x3f80fe0000000000000000000 29 .e .e) .e) (.n 0x1fc000000000000000000000000 32 .e .e)) (.n 0x1fc07f000000000000000000000 35 (.n 0x1fc00001fff83060c183060c183 34 .e .e) (.n 0x1fc07f0000042850a142850a142 36 .e .e))))) (.n 0x1fff8001fffb366cd9b366cd9b3 56 (.n 0x1fc07ffe03f8c183060c183060c 47 (.n 0x1fc07f01fffc2850a142850a142 42 (.n 0x1fc07f01fff8000000000000000 40 (.n 0x1fc07f01fc042850a142850a142 39 (.n 0x1fc07f0003fc2850a142850a142 38 .e .e) .e) (.n 0x1fc07f01fff83060c183060c183 41 .e .e)) (.n 0x1fc07ffe00042850a142850a142 45 (.n 0x1fc07ffe0000c183060c183060c 44 (.n 0x1fc07f01fffc3870e1c3870e1c3 43 .e .e) .e) (.n 0x1fc07ffe0004e9d3a74e9d3a74e 46 .e .e))) (.n 0x1fff80000003162c58b162c58b1 52 (.n 0x1fff80000000000000000000000 50 (.n 0x1fc07ffffffcf9f3e7cf9f3e7cf 49 (.n 0x1fc07ffffffc3870e1c3870e1c3 48 .e .e) .e) (.n 0x1fff80000003060c183060c1830 51 .e .e)) (.n 0x1fff800003fb060c183060c1830 54 (.n 0x1fff80000003870e1c3870e1c38 53 .e .e) (.n 0x1fff8001fc03060c183060c1830 55 .e .e)))) (.n 0x1ffffffffffc3870e1c3870e1c3 66 (.n 0x1fffff01fc03060c183060c1830 61 (.n 0x1fffff0000042850a142850a142 59 (.n 0x1fffff000003060c183060c1830 58 (.n 0x1fff80fe0003060c183060c1830 57 .e .e) .e) (.n 0x1fffff0000072e5cb972e5cb972 60 .e .e)) (.n 0x1ffffffe0003c78f1e3c78f1e3c 64 (.n 0x1fffff01ffff3e7cf9f3e7cf9f3 63 (.n 0x1fffff01fffc3870e1c3870e1c3 62 .e .e) .e) (.n 0x1ffffffe00042850a142850a142 65 .e .e))) (.n 0xfe00000fffff9020408102040810 71 (.n 0xfe00000fe03f9020408102040810 69 (.n 0xfe0000001fff83060c183060c183 68 (.n 0xfe00000000000000000000000000 67 .e .e) .e) (.n 0xfe00000fe03fb060c183060c1830 70 .e .e)) (.n 0xfe0007ffe0000c183060c183060c 73 (.n 0xfe00000fffff93264c993264c993 72 .e .e) (.n 0xfe0007ffe03f9020408102040810 74 .e .e)))))) (.n 0x7f01fff80000003060c183060c1830 113 (.n 0xffffffffffffb060c183060c1830 94 (.n 0xfffc07ffffffd3a74e9d3a74e9d3 85 (.n 0xfffc000fe03f9020408102040810 80 (.n 0xfffc000000000000000000000000 78 (.n 0xfe03f80fe03f9020408102040810 77 (.n 0xfe0007ffffff9020408102040810 76 .e .e) .e) (.n 0xfffc00001fff83060c183060c183 79 .e .e)) (.n 0xfffc07ffe0000c183060c183060c 83 (.n 0xfffc07f01fffc3870e1c3870e1c3 82 (.n 0xfffc07f0000042850a142850a142 81 .e .e) .e) (.n 0xfffc07ffe03fd2a54a952a54a952 84 .e .e))) (.n 0xfffff80fffffb366cd9b366cd9b3 90 (.n 0xfffff80fe03fb060c183060c1830 88 (.n 0xfffff80fe03f9020408102040810 87 (.n 0xfffff80000003060c183060c1830 86 .e .e) .e) (.n 0xfffff80fffffb060c183060c1830 89 .e .e)) (.n 0xffffffffe03fbc78f1e3c78f1e3c 92 (.n 0xffffffffe03fb060c183060c1830 91 .e .e) (.n 0xffffffffe03ff2e5cb972e5cb972 93 .e .e)))) (.n 0x7f0003f8001fff870e1c3870e1c387 104 (.n 0x7f000007f01fff83060c183060c183 99 (.n 0x7f000000001fff83060c183060c183 97 (.n 0x7f0000000000000000000000000000 96 (.n 0xfffffffffffff3e7cf9f3e7cf9f3 95 .e .e) .e) (.n 0x7f000007f000000000000000000000 98 .e .e)) (.n 0x7f0003f8001fc00c183060c183060c 102 (.n 0x7f0003f8001fc00408102040810204 101 (.n 0x7f000007ffe0000c183060c183060c 100 .e .e) .e) (.n 0x7f0003f8001fff8408102040810204 103 .e .e))) (.n 0x7f0003ffffffff8c183060c183060c 109 (.n 0x7f0003ffffffc00408102040810204 107 (.n 0x7f0003fff01fc00408102040810204 106 (.n 0x7f0003f80fffc00408102040810204 105 .e .e) .e) (.n 0x7f0003ffffffc00c183060c183060c 108 .e .e)) (.n 0x7f01fc07f0000042850a142850a142 111 (.n 0x7f0003ffffffff8f1e3c78f1e3c78f 110 .e .e) (.n 0x7f01fc07f01fffc3870e1c3870e1c3 112 .e .e))))) (.n 0x7ffffff80fe03fb060c183060c1830 132 (.n 0x7f01ffffffffff8c183060c183060c 123 (.n 0x7f01fffff01fc0468d1a3468d1a346 118 (.n 0x7f01fff8001fff8408102040810204 116 (.n 0x7f01fff8001fc03468d1a3468d1a34 115 (.n 0x7f01fff8001fc00408102040810204 114 .e .e) .e) (.n 0x7f01fffff000003060c183060c1830 117 .e .e)) (.n 0x7f01ffffffffc03c78f1e3c78f1e3c 121 (.n 0x7f01ffffffffc00c183060c183060c 120 (.n 0x7f01fffff01fffc78f1e3c78f1e3c7 119 .e .e) .e) (.n 0x7f01ffffffffc04e9d3a74e9d3a74e 122 .e .e))) (.n 0x7ffe03f80fffff942850a142850a14 128 (.n 0x7ffe0007ffe03f9020408102040810 126 (.n 0x7ffe00000fe03f9020408102040810 125 (.n 0x7f01ffffffffffcf9f3e7cf9f3e7cf 124 .e .e) .e) (.n 0x7ffe03f8001fc00408102040810204 127 .e .e)) (.n 0x7ffe03ffffffff9c3870e1c3870e1c 130 (.n 0x7ffe03ffffffc00c183060c183060c 129 .e .e) (.n 0x7ffffff8001fc00408102040810204 131 .e .e)))) (.n 0x3f800000000000002b56ad5ab56ad5ab 142 (.n 0x3f800000000000000000000000000000 137 (.n 0x7fffffffffffc00c183060c183060c 135 (.n 0x7fffffffffe03fb060c183060c1830 134 (.n 0x7ffffff80fffffb468d1a3468d1a34 133 .e .e) .e) (.n 0x7fffffffffffffbc78f1e3c78f1e3c 136 .e .e)) (.n 0x3f800000000000002040810204081020 140 (.n 0x3f800000000000000810204081020408 139 (.n 0x3f800000000000000102040810204081 138 .e .e) .e) (.n 0x3f800000000000002952a54a952a54a9 141 .e .e))) (.n 0x3f80000000001fff83060c183060c183 147 (.n 0x3f8000000000003fa952a54a952a54a9 145 (.n 0x3f800000000000003972e5cb972e5cb9 144 (.n 0x3f800000000000002d5ab56ad5ab56ad 143 .e .e) .e) (.n 0x3f80000000001fc02952a54a952a54a9 146 .e .e)) (.n 0x3f80000000001fffa3468d1a3468d1a3 149 (.n 0x3f80000000001fff8b162c58b162c58b 148 .e .e) (.n 0x3f80000000001fffa952a54a952a54a9 150 .e .e))))))) (.n 0x3fff000007f000002952a54a952a54a9 227 (.n 0x3f8001fff80000003972e5cb972e5cb9 189 (.n 0x3f800003f80fe0002952a54a952a54a9 170 (.n 0x3f80000007ffe0000d1a3468d1a3468d 161 (.n 0x3f80000007f01fc02952a54a952a54a9 156 (.n 0x3f80000007f000000000000000000000 154 (.n 0x3f800000000fffffab56ad5ab56ad5ab 153 (.n 0x3f800000000fe0002952a54a952a54a9 152 .e .e) .e) (.n 0x3f80000007f000002952a54a952a54a9 155 .e .e)) (.n 0x3f80000007ffe0000000000000000000 159 (.n 0x3f80000007f01fffab56ad5ab56ad5ab 158 (.n 0x3f80000007f01fff83060c183060c183 157 .e .e) .e) (.n 0x3f80000007ffe0000c183060c183060c 160 .e .e))) (.n 0x3f80000007ffffc02d5ab56ad5ab56ad 166 (.n 0x3f80000007ffe0002d5ab56ad5ab56ad 164 (.n 0x3f80000007ffe0002c58b162c58b162c 163 (.n 0x3f80000007ffe0002952a54a952a54a9 162 .e .e) .e) (.n 0x3f80000007ffe03fad5ab56ad5ab56ad 165 .e .e)) (.n 0x3f800003f80000002952a54a952a54a9 168 (.n 0x3f80000007ffffffaf5ebd7af5ebd7af 167 .e .e) (.n 0x3f800003f8001fffab56ad5ab56ad5ab 169 .e .e)))) (.n 0x3f8001fc07f01fffebd7af5ebd7af5eb 180 (.n 0x3f8001fc00001fff83060c183060c183 175 (.n 0x3f8001fc000000002952a54a952a54a9 173 (.n 0x3f8001fc000000000000000000000000 172 (.n 0x3f800003ffffe0002d5ab56ad5ab56ad 171 .e .e) .e) (.n 0x3f8001fc0000003fa952a54a952a54a9 174 .e .e)) (.n 0x3f8001fc07f000006bd7af5ebd7af5eb 178 (.n 0x3f8001fc07f0000042850a142850a142 177 (.n 0x3f8001fc00001fffab56ad5ab56ad5ab 176 .e .e) .e) (.n 0x3f8001fc07f01fffc3870e1c3870e1c3 179 .e .e))) (.n 0x3f8001fff80000002952a54a952a54a9 185 (.n 0x3f8001fc07ffe0006fdfbf7efdfbf7ef 183 (.n 0x3f8001fc07ffe0002d5ab56ad5ab56ad 182 (.n 0x3f8001fc07ffe0000c183060c183060c 181 .e .e) .e) (.n 0x3f8001fff80000000000000000000000 184 .e .e)) (.n 0x3f8001fff80000003162c58b162c58b1 187 (.n 0x3f8001fff80000003060c183060c1830 186 .e .e) (.n 0x3f8001fff80000003870e1c3870e1c38 188 .e .e))))) (.n 0x3f80fe0007ffe03f9020408102040810 208 (.n 0x3f80fe00000000002952a54a952a54a9 199 (.n 0x3f8001fffff000003060c183060c1830 194 (.n 0x3f8001fff8001fffbb76eddbb76eddbb 192 (.n 0x3f8001fff8001fc03972e5cb972e5cb9 191 (.n 0x3f8001fff800003fb972e5cb972e5cb9 190 .e .e) .e) (.n 0x3f8001fff80fe0003972e5cb972e5cb9 193 .e .e)) (.n 0x3f8001ffffffe0003d7af5ebd7af5ebd 197 (.n 0x3f8001fffff000007bf7efdfbf7efdfb 196 (.n 0x3f8001fffff000003972e5cb972e5cb9 195 .e .e) .e) (.n 0x3f80fe00000000000000000000000000 198 .e .e))) (.n 0x3f80fe00000fe03fb972e5cb972e5cb9 204 (.n 0x3f80fe00000fe03f9020408102040810 202 (.n 0x3f80fe0000001fffab56ad5ab56ad5ab 201 (.n 0x3f80fe0000001fff83060c183060c183 200 .e .e) .e) (.n 0x3f80fe00000fe03fb060c183060c1830 203 .e .e)) (.n 0x3f80fe0007ffe0000c183060c183060c 206 (.n 0x3f80fe00000fffffbb76eddbb76eddbb 205 .e .e) (.n 0x3f80fe0007ffe0002d5ab56ad5ab56ad 207 .e .e)))) (.n 0x3f80fffff80fe03fb972e5cb972e5cb9 218 (.n 0x3f80fffc07ffe0000c183060c183060c 213 (.n 0x3f80fffc000000002952a54a952a54a9 211 (.n 0x3f80fffc000000000000000000000000 210 (.n 0x3f80fe0007ffe03fbd7af5ebd7af5ebd 209 .e .e) .e) (.n 0x3f80fffc000fe03f9020408102040810 212 .e .e)) (.n 0x3f80fffff80fe03f9020408102040810 216 (.n 0x3f80fffff80000003972e5cb972e5cb9 215 (.n 0x3f80fffff80000003060c183060c1830 214 .e .e) .e) (.n 0x3f80fffff80fe03fb060c183060c1830 217 .e .e))) (.n 0x3fff0000000000002952a54a952a54a9 223 (.n 0x3f80ffffffffe03fbd7af5ebd7af5ebd 221 (.n 0x3f80ffffffffe03fb060c183060c1830 220 (.n 0x3f80fffff80fffffbb76eddbb76eddbb 219 .e .e) .e) (.n 0x3fff0000000000000000000000000000 222 .e .e)) (.n 0x3fff000000001fffab56ad5ab56ad5ab 225 (.n 0x3fff000000001fff83060c183060c183 224 .e .e) (.n 0x3fff000007f000000000000000000000 226 .e .e)))))) (.n 0x3ffffe03f8001fc04489122448912244 265 (.n 0x3ffffe00000000000000000000000000 246 (.n 0x3fff0003ffffffc02d5ab56ad5ab56ad 237 (.n 0x3fff0003f8001fc02d5ab56ad5ab56ad 232 (.n 0x3fff0003f8001fc00408102040810204 230 (.n 0x3fff000007ffe0002d5ab56ad5ab56ad 229 (.n 0x3fff000007ffe0000c183060c183060c 228 .e .e) .e) (.n 0x3fff0003f8001fc00c183060c183060c 231 .e .e)) (.n 0x3fff0003ffffffc00408102040810204 235 (.n 0x3fff0003fff01fc00408102040810204 234 (.n 0x3fff0003f8001fffaf5ebd7af5ebd7af 233 .e .e) .e) (.n 0x3fff0003ffffffc00c183060c183060c 236 .e .e))) (.n 0x3fff01fff8001fc03d7af5ebd7af5ebd 242 (.n 0x3fff01fff80000003972e5cb972e5cb9 240 (.n 0x3fff01fff80000003060c183060c1830 239 (.n 0x3fff0003ffffffffaf5ebd7af5ebd7af 238 .e .e) .e) (.n 0x3fff01fff8001fc00408102040810204 241 .e .e)) (.n 0x3fff01ffffffffc00c183060c183060c 244 (.n 0x3fff01fffff000003060c183060c1830 243 .e .e) (.n 0x3fff01ffffffffc03d7af5ebd7af5ebd 245 .e .e)))) (.n 0x3ffffe00000fe03f9020408102040810 256 (.n 0x3ffffe0000001fc04081020408102040 251 (.n 0x3ffffe000000000069d3a74e9d3a74e9 249 (.n 0x3ffffe000000000042850a142850a142 248 (.n 0x3ffffe00000000004081020408102040 247 .e .e) .e) (.n 0x3ffffe000000003fc081020408102040 250 .e .e)) (.n 0x3ffffe0000001fffebd7af5ebd7af5eb 254 (.n 0x3ffffe0000001fffc3870e1c3870e1c3 253 (.n 0x3ffffe0000001fffc081020408102040 252 .e .e) .e) (.n 0x3ffffe00000fe0004081020408102040 255 .e .e))) (.n 0x3ffffe0007ffe0006ddbb76eddbb76ed 261 (.n 0x3ffffe0007f01fc04081020408102040 259 (.n 0x3ffffe0007f000004081020408102040 258 (.n 0x3ffffe00000fe03fd0a142850a142850 257 .e .e) .e) (.n 0x3ffffe0007ffe0004c993264c993264c 260 .e .e)) (.n 0x3ffffe03f80000004081020408102040 263 (.n 0x3ffffe0007ffe03f9020408102040810 262 .e .e) (.n 0x3ffffe03f8001fc00408102040810204 264 .e .e))))) (.n 0x3ffffffc07ffe0004e9d3a74e9d3a74e 284 (.n 0x3ffffffc07f0000042850a142850a142 275 (.n 0x3ffffe03ffffffffbd7af5ebd7af5ebd 270 (.n 0x3ffffe03ffffffc00c183060c183060c 268 (.n 0x3ffffe03f80fffffbd7af5ebd7af5ebd 267 (.n 0x3ffffe03f80fe0004081020408102040 266 .e .e) .e) (.n 0x3ffffe03ffffffc04c993264c993264c 269 .e .e)) (.n 0x3ffffffc07f000000000000000000000 273 (.n 0x3ffffffc0000003fc081020408102040 272 (.n 0x3ffffffc000000004081020408102040 271 .e .e) .e) (.n 0x3ffffffc07f000004081020408102040 274 .e .e))) (.n 0x3ffffffc07f01fffc2850a142850a142 280 (.n 0x3ffffffc07f01fc042850a142850a142 278 (.n 0x3ffffffc07f0003fc2850a142850a142 277 (.n 0x3ffffffc07f000006bd7af5ebd7af5eb 276 .e .e) .e) (.n 0x3ffffffc07f01fffc081020408102040 279 .e .e)) (.n 0x3ffffffc07f01fffebd7af5ebd7af5eb 282 (.n 0x3ffffffc07f01fffc3870e1c3870e1c3 281 .e .e) (.n 0x3ffffffc07ffe00042850a142850a142 283 .e .e)))) (.n 0x3ffffffffff0000072e5cb972e5cb972 294 (.n 0x3ffffffff8001fc00408102040810204 289 (.n 0x3ffffffff800000070e1c3870e1c3870 287 (.n 0x3ffffffc07ffe03fd2a54a952a54a952 286 (.n 0x3ffffffc07ffe0006fdfbf7efdfbf7ef 285 .e .e) .e) (.n 0x3ffffffff800000079f3e7cf9f3e7cf9 288 .e .e)) (.n 0x3ffffffff80fffffbd7af5ebd7af5ebd 292 (.n 0x3ffffffff80fe03ff0e1c3870e1c3870 291 (.n 0x3ffffffff80fe03fb060c183060c1830 290 .e .e) .e) (.n 0x3ffffffffff0000042850a142850a142 293 .e .e))) (.n 0x3fffffffffffe03ff2e5cb972e5cb972 299 (.n 0x3fffffffffffe00042850a142850a142 297 (.n 0x3ffffffffff01fc0468d1a3468d1a346 296 (.n 0x3ffffffffff000007bf7efdfbf7efdfb 295 .e .e) .e) (.n 0x3fffffffffffe03fb060c183060c1830 298 .e .e)) (.n 0x3fffffffffffffc04e9d3a74e9d3a74e 301 (.n 0x3fffffffffffffc00c183060c183060c 300 .e .e) (.n 0x3fffffffffffffffbd7af5ebd7af5ebd 302 .e .e))))))))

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
  (.n 0x469dada (.n 0x469ba6d (.n 0x469b46d (.n 0x469b26d .e .e) .e) (.n 0x469da59 (.n 0x469d859 .e .e) .e)) (.n 0x48e346d (.n 0x46a1a59 (.n 0x469ea59 .e .e) .e) (.n 0x4b63459 (.n 0x4ae346d .e .e) .e)))
private def dead_3_c0 : BST :=
  (.n 0x8d284cc59 (.n 0x8a364da0c (.n 0x7f368da2c (.n 0x7c369686d (.n 0x7b9b4b22c (.n 0x469da59 (.n 0x469b46d .e .e) .e) (.n 0x7c368da2c (.n 0x7c2391243 .e .e) .e)) (.n 0x7c3b5b42c (.n 0x7c3b56859 (.n 0x7c3b4b22c .e .e) .e) (.n 0x7f368da25 .e .e))) (.n 0x85a39122c (.n 0x7f3b4b22c (.n 0x7f3b4b225 (.n 0x7f369646d .e .e) .e) (.n 0x7f3b5b425 (.n 0x7f3b56459 .e .e) .e)) (.n 0x891b4b20c (.n 0x86bf8b225 (.n 0x86be0b22c .e .e) .e) (.n 0x8a239121f .e .e)))) (.n 0x8a3f9b46d (.n 0x8a3b4b20c (.n 0x8a369286d (.n 0x8a368da2c (.n 0x8a368da0c .e .e) .e) (.n 0x8a3b0b20c (.n 0x8a374da0c .e .e) .e)) (.n 0x8a3b5b40c (.n 0x8a3b52859 (.n 0x8a3b4b22c .e .e) .e) (.n 0x8a3d4b20c .e .e))) (.n 0x8d228da59 (.n 0x8c238da59 (.n 0x8a434b20c (.n 0x8a3f9da59 .e .e) .e) (.n 0x8ca38da59 .e .e)) (.n 0x8d26cda59 (.n 0x8d234da59 (.n 0x8d230da59 .e .e) .e) (.n 0x8d280cc59 .e .e))))) (.n 0x8d368da16 (.n 0x8d32d766d (.n 0x8d2ecda59 (.n 0x8d2d8cc59 (.n 0x8d2b4da59 (.n 0x8d284da59 .e .e) .e) (.n 0x8d2ecda46 (.n 0x8d2e4da46 .e .e) .e)) (.n 0x8d32cda34 (.n 0x8d31cda59 (.n 0x8d30cda46 .e .e) .e) (.n 0x8d32cda59 .e .e))) (.n 0x8d358cc59 (.n 0x8d344da34 (.n 0x8d33ccc59 (.n 0x8d330da34 .e .e) .e) (.n 0x8d354da34 (.n 0x8d34cda59 .e .e) .e)) (.n 0x8d368cc16 (.n 0x8d364cc16 (.n 0x8d35cda46 .e .e) .e) (.n 0x8d368da0c .e .e)))) (.n 0x8d369966d (.n 0x8d368da66 (.n 0x8d368da34 (.n 0x8d368da2c (.n 0x8d368da25 .e .e) .e) (.n 0x8d368da59 (.n 0x8d368da46 .e .e) .e)) (.n 0x8d3694266 (.n 0x8d3691c6d (.n 0x8d369146d .e .e) .e) (.n 0x8d369766d .e .e))) (.n 0x8d39cb216 (.n 0x8d38cda59 (.n 0x8d37cda59 (.n 0x8d374cc16 .e .e) .e) (.n 0x8d394cc59 .e .e)) (.n 0x8d39db416 (.n 0x8d39d4259 (.n 0x8d39cda59 .e .e) .e) (.n 0x8d3a0b216 .e .e))))))
private def dead_3_c1 : BST :=
  (.n 0x8d3e1da59 (.n 0x8d3b51459 (.n 0x8d3b4b22c (.n 0x8d3b4b20c (.n 0x8d3b48c34 (.n 0x8d3b08c34 .e .e) .e) (.n 0x8d3b4b225 (.n 0x8d3b4b216 .e .e) .e)) (.n 0x8d3b4cc59 (.n 0x8d3b4b246 (.n 0x8d3b4b234 .e .e) .e) (.n 0x8d3b4da59 .e .e))) (.n 0x8d3c0da46 (.n 0x8d3b57646 (.n 0x8d3b54259 (.n 0x8d3b51c59 .e .e) .e) (.n 0x8d3b5ce59 (.n 0x8d3b59634 .e .e) .e)) (.n 0x8d3d48c34 (.n 0x8d3d0da46 (.n 0x8d3c8b216 .e .e) .e) (.n 0x8d3e1b46d .e .e)))) (.n 0x91be0da2c (.n 0x8d4348c34 (.n 0x8d404da34 (.n 0x8d3f9da59 (.n 0x8d3f9b46d .e .e) .e) (.n 0x8d424b216 (.n 0x8d41cda34 .e .e) .e)) (.n 0x8d451da59 (.n 0x8d451b46d (.n 0x8d439dc59 .e .e) .e) (.n 0x91468b216 .e .e))) (.n 0x95239120c (.n 0x91c68cc16 (.n 0x91c50da0c (.n 0x91bf8da25 .e .e) .e) (.n 0x92469b66d .e .e)) (.n 0x96c50b20c (.n 0x96469b66d (.n 0x95c50da0c .e .e) .e) (.n 0x97469dc59 .e .e)))))
private def dead_3 : BST :=
  (.n 0x8d3acb216 dead_3_c0 dead_3_c1)
private def dead_4_c0 : BST :=
  (.n 0xf8479b4b22c (.n 0xf8471b4b02c (.n 0x8d368cc16 (.n 0x8a3b4b20c (.n 0x7f368da25 (.n 0x7c3b4b22c (.n 0x7c368da2c .e .e) .e) (.n 0x8a368da0c (.n 0x7f3b4b225 .e .e) .e)) (.n 0x8d2ecda46 (.n 0x8d284cc59 (.n 0x8d228da59 .e .e) .e) (.n 0x8d32cda34 .e .e))) (.n 0xf8451b4b22c (.n 0xf7331645816 (.n 0x8d3b48c34 (.n 0x8d39cb216 .e .e) .e) (.n 0xf7369644a0c (.n 0xf736918682c .e .e) .e)) (.n 0xf8469b4b22c (.n 0xf8461b4b22c (.n 0xf8459b4b22c .e .e) .e) (.n 0xf8471b0b22c .e .e)))) (.n 0xf8471b4be2c (.n 0xf8471b4b23f (.n 0xf8471b4b22b (.n 0xf8471b4b22a (.n 0xf8471b4b229 .e .e) .e) (.n 0xf8471b4b231 (.n 0xf8471b4b22c .e .e) .e)) (.n 0xf8471b4b42c (.n 0xf8471b4b253 (.n 0xf8471b4b243 .e .e) .e) (.n 0xf8471b4b82c .e .e))) (.n 0xf847208b22c (.n 0xf8471e4b22c (.n 0xf8471c4da59 (.n 0xf8471b8b22c .e .e) .e) (.n 0xf8471f0b22c .e .e)) (.n 0xf847224581e (.n 0xf8472244a1f (.n 0xf847214da2c .e .e) .e) (.n 0xf847224840c .e .e))))) (.n 0xf85d9b48c2c (.n 0xf8509b4b22c (.n 0xf84a1b4b22c (.n 0xf8491b4b22c (.n 0xf8489b4b22c (.n 0xf8481b4b22c .e .e) .e) (.n 0xf84a1b4b225 (.n 0xf8499b4b22c .e .e) .e)) (.n 0xf84e9b4b22c (.n 0xf84e1b4b22c (.n 0xf84c9b4b22c .e .e) .e) (.n 0xf850998b22c .e .e))) (.n 0xf859250da59 (.n 0xf8559b4b22c (.n 0xf8549b4b22c (.n 0xf8541b4b22c .e .e) .e) (.n 0xf8579b4b22c (.n 0xf8571b4b22c .e .e) .e)) (.n 0xf85a250da59 (.n 0xf85a238da59 (.n 0xf85a228da59 .e .e) .e) (.n 0xf85a284cc59 .e .e)))) (.n 0xf865aecda2c (.n 0xf8641b4b22c (.n 0xf8609b4b22c (.n 0xf85dad0da46 (.n 0xf85d9b4b22c .e .e) .e) (.n 0xf8639b4b22c (.n 0xf8631b4b22c .e .e) .e)) (.n 0xf8659b4b22c (.n 0xf8659b4682c (.n 0xf8649b4b225 .e .e) .e) (.n 0xf865ad0da34 .e .e))) (.n 0xf86b9b48c2c (.n 0xf867998b22c (.n 0xf8671b4b22c (.n 0xf8661b4682c .e .e) .e) (.n 0xf8691b4b22c .e .e)) (.n 0xf86d1b4580c (.n 0xf86d1b44a0c (.n 0xf86d1985816 .e .e) .e) (.n 0xf86d1b45816 .e .e))))))
private def dead_4_c1 : BST :=
  (.n 0xf876ad08c34 (.n 0xf8739645816 (.n 0xf86d2ecda2c (.n 0xf86d238da2c (.n 0xf86d1b4b22c (.n 0xf86d1b48c2c (.n 0xf86d1b4682c .e .e) .e) (.n 0xf86d228da2c (.n 0xf86d1b4cc2c .e .e) .e)) (.n 0xf86d2c8da0c (.n 0xf86d284cc2c (.n 0xf86d250da25 .e .e) .e) (.n 0xf86d2d0cc16 .e .e))) (.n 0xf86f1b4b22c (.n 0xf86d9b4bc2c (.n 0xf86d9b4b22c (.n 0xf86d32cda2c .e .e) .e) (.n 0xf86e1b4b22c (.n 0xf86da18da2c .e .e) .e)) (.n 0xf8709b4b225 (.n 0xf8701b4b22c (.n 0xf86f9b4b22c .e .e) .e) (.n 0xf872998b22c .e .e)))) (.n 0xf8769645825 (.n 0xf8751b4b22c (.n 0xf873ad0b216 (.n 0xf873a84b22c (.n 0xf8739b4b22c .e .e) .e) (.n 0xf8741645816 (.n 0xf873b685816 .e .e) .e)) (.n 0xf876964580c (.n 0xf8769644a0c (.n 0xf876918682c .e .e) .e) (.n 0xf8769645816 .e .e))) (.n 0xf876a28b22c (.n 0xf876998b22c (.n 0xf8769648c2c (.n 0xf876964682c .e .e) .e) (.n 0xf8769b4b22c .e .e)) (.n 0xf876a84b22c (.n 0xf876a50b225 (.n 0xf876a38b22c .e .e) .e) (.n 0xf876ac8b20c .e .e))))) (.n 0xfe509b4b225 (.n 0xf87b1b4b22c (.n 0xf8771ecb22c (.n 0xf876b684a0c (.n 0xf876b2c682c (.n 0xf876aec8c2c .e .e) .e) (.n 0xf8771b4b22c (.n 0xf876b9cb22c .e .e) .e)) (.n 0xf8781b48c2c (.n 0xf8779b4b22c (.n 0xf87720cb22c .e .e) .e) (.n 0xf8799b4b22c .e .e))) (.n 0xfe451b4b22c (.n 0xfc471b4b22c (.n 0xfb471b4b22c (.n 0xf9471b4b22c .e .e) .e) (.n 0xfe451b4b225 (.n 0xfd471b4b225 .e .e) .e)) (.n 0xfe50998b225 (.n 0xfe469b4b225 (.n 0xfe461b4b225 .e .e) .e) (.n 0xfe50998b22c .e .e)))) (.n 0xfe659b4b225 (.n 0xfe5d9b4b225 (.n 0xfe59284cc59 (.n 0xfe59238da59 (.n 0xfe59228da59 .e .e) .e) (.n 0xfe5d9b48c2c (.n 0xfe5d9b48c25 .e .e) .e)) (.n 0xfe659b46825 (.n 0xfe639b4b225 (.n 0xfe5dac8da46 .e .e) .e) (.n 0xfe659b4682c .e .e))) (.n 0xfe6b9b48c25 (.n 0xfe661b46825 (.n 0xfe65aecda25 (.n 0xfe65ac8da34 .e .e) .e) (.n 0xfe67998b225 .e .e)) (.n 0xfe6d1b44a0c (.n 0xfe6d1985816 (.n 0xfe6d1984a16 .e .e) .e) (.n 0xfe6d1b44a16 .e .e))))))
private def dead_4_c2 : BST :=
  (.n 0x108471b4b22c (.n 0xfe769644a16 (.n 0xfe72998b225 (.n 0xfe6d284cc25 (.n 0xfe6d1b4cc25 (.n 0xfe6d1b4b225 (.n 0xfe6d1b48c25 .e .e) .e) (.n 0xfe6d238da25 (.n 0xfe6d228da25 .e .e) .e)) (.n 0xfe6d32cda25 (.n 0xfe6d2ecda25 (.n 0xfe6d2c8cc16 .e .e) .e) (.n 0xfe6f9b4b225 .e .e))) (.n 0xfe73b684a16 (.n 0xfe739b4b225 (.n 0xfe739645816 (.n 0xfe739644a16 .e .e) .e) (.n 0xfe73ac8b216 (.n 0xfe73a84b225 .e .e) .e)) (.n 0xfe76918682c (.n 0xfe769186825 (.n 0xfe741644a16 .e .e) .e) (.n 0xfe769644a0c .e .e)))) (.n 0xfe76b9cb225 (.n 0xfe76a38b225 (.n 0xfe76998b225 (.n 0xfe769648c25 (.n 0xfe769646825 .e .e) .e) (.n 0xfe76a28b225 (.n 0xfe769b4b225 .e .e) .e)) (.n 0xfe76aec8c25 (.n 0xfe76ac88c34 (.n 0xfe76a84b225 .e .e) .e) (.n 0xfe76b2c6825 .e .e))) (.n 0x1017c1b4682c (.n 0xfe7c3b4b225 (.n 0xfe7c368da25 (.n 0xfe781b48c25 .e .e) .e) (.n 0x100471b4b22c .e .e)) (.n 0x103471b4b22c (.n 0x102649b46825 (.n 0x1017f1b46825 .e .e) .e) (.n 0x104471b4b22c .e .e))))) (.n 0x114471b0b20c (.n 0x10e7c3b8b22c (.n 0x10c7c1b4b22c (.n 0x10a709644a16 (.n 0x1097f1644a16 (.n 0x1097c1645816 .e .e) .e) (.n 0x10b472244a0c (.n 0x10b471b4b22c .e .e) .e)) (.n 0x10d7f1186825 (.n 0x10d7c1644a0c (.n 0x10d7c118682c .e .e) .e) (.n 0x10d810d04a0c .e .e))) (.n 0x114451b4b20c (.n 0x110471b4b22c (.n 0x10f7c1b4b22c (.n 0x10e7f3b8b225 .e .e) .e) (.n 0x113471b4b20c (.n 0x111471b4b22c .e .e) .e)) (.n 0x114461b4b20c (.n 0x114459b4b20c (.n 0x114451b4b22c .e .e) .e) (.n 0x114469b4b20c .e .e)))) (.n 0x114471b4b250 (.n 0x114471b4b214 (.n 0x114471b4b20c (.n 0x114471b4b20b (.n 0x114471b4b00c .e .e) .e) (.n 0x114471b4b211 (.n 0x114471b4b20f .e .e) .e)) (.n 0x114471b4b223 (.n 0x114471b4b21f (.n 0x114471b4b21d .e .e) .e) (.n 0x114471b4b245 .e .e))) (.n 0x114471b8b20c (.n 0x114471b4c459 (.n 0x114471b4b80c (.n 0x114471b4b40c .e .e) .e) (.n 0x114471b4c859 .e .e)) (.n 0x11447214da0c (.n 0x11447208b20c (.n 0x114471e4b20c .e .e) .e) (.n 0x1144721cda0c .e .e))))))
private def dead_4_c3 : BST :=
  (.n 0x114659b4682c (.n 0x114549b4b20c (.n 0x11450198b20c (.n 0x1144a228da59 (.n 0x114489b4b20c (.n 0x114481b4b20c (.n 0x114472243c0c .e .e) .e) (.n 0x114499b4b20c (.n 0x114491b4b20c .e .e) .e)) (.n 0x1144d9b4b20c (.n 0x1144c9b4b20c (.n 0x1144a238da59 .e .e) .e) (.n 0x1144e1b4b20c .e .e))) (.n 0x11452998b00c (.n 0x114509b4b20c (.n 0x11450998b22c (.n 0x11450998b20c .e .e) .e) (.n 0x11451198b20c (.n 0x11450a50cc59 .e .e) .e)) (.n 0x114529b4b22c (.n 0x114529a8b20c (.n 0x11452998b211 .e .e) .e) (.n 0x114529d08c1d .e .e)))) (.n 0x1145f1989811 (.n 0x1145d9b48c0c (.n 0x114571b4b20c (.n 0x114569b4b20c (.n 0x114559b4b20c .e .e) .e) (.n 0x1145c9b48c0c (.n 0x1145b198b20c .e .e) .e)) (.n 0x1145da50da46 (.n 0x1145d9b4b20c (.n 0x1145d9b48c2c .e .e) .e) (.n 0x1145e1b48c0c .e .e))) (.n 0x114619b48c0c (.n 0x1145f1b49c0c (.n 0x1145f1b48c1d (.n 0x1145f1b08c0c .e .e) .e) (.n 0x1145f1b4b22c .e .e)) (.n 0x114641b4b20c (.n 0x114639b4b20c (.n 0x114631b4b20c .e .e) .e) (.n 0x114659b4680c .e .e))))) (.n 0x1146d1b4cc0c (.n 0x1146a9b4680c (.n 0x11467998b20c (.n 0x11465aecda0c (.n 0x11465a50da34 (.n 0x114659b4b20c .e .e) .e) (.n 0x114669b4b22c (.n 0x114661b4680c .e .e) .e)) (.n 0x114699b4b20c (.n 0x114691b4b20c (.n 0x114689b4680c .e .e) .e) (.n 0x1146a1b4b20c .e .e))) (.n 0x1146d1b42c0c (.n 0x1146c9982c0c (.n 0x1146b9b48c0c (.n 0x1146b198b20c .e .e) .e) (.n 0x1146d1985816 (.n 0x1146d1982c0c .e .e) .e)) (.n 0x1146d1b48c0c (.n 0x1146d1b4680c (.n 0x1146d1b44a0c .e .e) .e) (.n 0x1146d1b4b20c .e .e)))) (.n 0x1146da18da0c (.n 0x1146d32cda0c (.n 0x1146d250cc16 (.n 0x1146d238da0c (.n 0x1146d228da0c .e .e) .e) (.n 0x1146d2ecda0c (.n 0x1146d284cc0c .e .e) .e)) (.n 0x1146d9b4bc0c (.n 0x1146d9b4b22c (.n 0x1146d9b4b20c .e .e) .e) (.n 0x1146da04da0c .e .e))) (.n 0x114719b4b20c (.n 0x1146f9b4b20c (.n 0x1146f1b4b20c (.n 0x1146e9982c0c .e .e) .e) (.n 0x114701b4b20c .e .e)) (.n 0x114739642c0c (.n 0x11472998b20c (.n 0x114721b4b20c .e .e) .e) (.n 0x114739645816 .e .e))))))
private def dead_4_c4 : BST :=
  (.n 0x1147f2f0da46 (.n 0x11476b9cb20c (.n 0x114769644a0c (.n 0x114759642c0c (.n 0x11473b682c0c (.n 0x11473a84b20c (.n 0x11473a50b216 .e .e) .e) (.n 0x114749b4b22c (.n 0x114741642c0c .e .e) .e)) (.n 0x11476918682c (.n 0x11476918680c (.n 0x11476118680c .e .e) .e) (.n 0x114769642c0c .e .e))) (.n 0x11476a38b20c (.n 0x11476998b20c (.n 0x114769648c0c (.n 0x11476964680c .e .e) .e) (.n 0x11476a28b20c (.n 0x114769b4b20c .e .e) .e)) (.n 0x11476aec8c0c (.n 0x11476a84b20c (.n 0x11476a508c34 .e .e) .e) (.n 0x11476b2c680c .e .e)))) (.n 0x1147b1b4b20c (.n 0x114781b48c0c (.n 0x114771ecb20c (.n 0x114771b4b22c (.n 0x114771b4b20c .e .e) .e) (.n 0x1147720cb20c (.n 0x11477204b20c .e .e) .e)) (.n 0x1147a1b48c0c (.n 0x114799b4b20c (.n 0x114791642c0c .e .e) .e) (.n 0x1147a918680c .e .e))) (.n 0x1147f22cda59 (.n 0x1147c3b4b20c (.n 0x1147c368da0c (.n 0x1147c250da59 .e .e) .e) (.n 0x1147f228da59 .e .e)) (.n 0x1147f294da59 (.n 0x1147f288cc59 (.n 0x1147f284cc59 .e .e) .e) (.n 0x1147f2ecda46 .e .e))))) (.n 0x1195f1988c16 (.n 0x114839b4680c (.n 0x1147f39cb216 (.n 0x1147f334da59 (.n 0x1147f32cda34 (.n 0x1147f2f8da59 .e .e) .e) (.n 0x1147f36cda59 (.n 0x1147f368cc16 .e .e) .e)) (.n 0x1147f3b8da59 (.n 0x1147f3b48c34 (.n 0x1147f3a4da59 .e .e) .e) (.n 0x114809b4680c .e .e))) (.n 0x116471b4b20c (.n 0x11486918680c (.n 0x114861b4b20c (.n 0x114849642c0c .e .e) .e) (.n 0x114879b4b20c (.n 0x114873b8b20c .e .e) .e)) (.n 0x119471b48c34 (.n 0x11947198b216 (.n 0x117471b4b20c .e .e) .e) (.n 0x119529988c34 .e .e)))) (.n 0x11a461b48c34 (.n 0x11a451b4b22c (.n 0x11a451b4b20c (.n 0x11a451b48c34 (.n 0x11a45198b216 .e .e) .e) (.n 0x11a451b4b225 (.n 0x11a451b4b216 .e .e) .e)) (.n 0x11a451b4cc59 (.n 0x11a451b4b246 (.n 0x11a451b4b234 .e .e) .e) (.n 0x11a46198b216 .e .e))) (.n 0x11a4d9b48c34 (.n 0x11a47228da59 (.n 0x11a469b48c34 (.n 0x11a46998b216 .e .e) .e) (.n 0x11a4d998b216 .e .e)) (.n 0x11a50998b20c (.n 0x11a509988c34 (.n 0x11a501988c34 .e .e) .e) (.n 0x11a50998b216 .e .e))))))
private def dead_4_c5 : BST :=
  (.n 0x11a689986816 (.n 0x11a5da84cc46 (.n 0x11a5c9988c16 (.n 0x11a50a38cc59 (.n 0x11a50998b246 (.n 0x11a50998b234 (.n 0x11a50998b22c .e .e) .e) (.n 0x11a50a28cc59 (.n 0x11a509b48c34 .e .e) .e)) (.n 0x11a569b48c34 (.n 0x11a56998b216 (.n 0x11a521988c34 .e .e) .e) (.n 0x11a5b1988c34 .e .e))) (.n 0x11a5d9b48c2c (.n 0x11a5d9b48c0c (.n 0x11a5d998b216 (.n 0x11a5d9988c16 .e .e) .e) (.n 0x11a5d9b48c25 (.n 0x11a5d9b48c16 .e .e) .e)) (.n 0x11a5da28da46 (.n 0x11a5d9b4cc46 (.n 0x11a5d9b48c34 .e .e) .e) (.n 0x11a5da38da46 .e .e)))) (.n 0x11a659b46825 (.n 0x11a639b48c34 (.n 0x11a619988c16 (.n 0x11a5f2d8cc46 (.n 0x11a5e9988c16 .e .e) .e) (.n 0x11a63998b216 (.n 0x11a61a94cc46 .e .e) .e)) (.n 0x11a659b4680c (.n 0x11a65998b216 (.n 0x11a659986816 .e .e) .e) (.n 0x11a659b46816 .e .e))) (.n 0x11a65a38da34 (.n 0x11a659b4cc34 (.n 0x11a659b48c34 (.n 0x11a659b4682c .e .e) .e) (.n 0x11a65a28da34 .e .e)) (.n 0x11a661986816 (.n 0x11a65aeccc16 (.n 0x11a65a84cc34 .e .e) .e) (.n 0x11a679988c34 .e .e))))) (.n 0x11a739644a16 (.n 0x11a6d198b216 (.n 0x11a6d1982c0c (.n 0x11a6a9986816 (.n 0x11a69998b216 (.n 0x11a68a94cc34 .e .e) .e) (.n 0x11a6b9988c16 (.n 0x11a6aaf8cc16 .e .e) .e)) (.n 0x11a6d1986816 (.n 0x11a6d1985816 (.n 0x11a6d1984a16 .e .e) .e) (.n 0x11a6d1988c16 .e .e))) (.n 0x11a6f9b48c34 (.n 0x11a6d2eccc16 (.n 0x11a6d238cc16 (.n 0x11a6d228cc16 .e .e) .e) (.n 0x11a6f998b216 (.n 0x11a6d32ccc16 .e .e) .e)) (.n 0x11a739186816 (.n 0x11a729988c34 (.n 0x11a719b48c34 .e .e) .e) (.n 0x11a739642c0c .e .e)))) (.n 0x11a741186816 (.n 0x11a73a28b216 (.n 0x11a739648c16 (.n 0x11a739646816 (.n 0x11a739645816 .e .e) .e) (.n 0x11a739b48c34 (.n 0x11a73998b216 .e .e) .e)) (.n 0x11a73aec8c16 (.n 0x11a73a848c34 (.n 0x11a73a38b216 .e .e) .e) (.n 0x11a73b2c6816 .e .e))) (.n 0x11a769186825 (.n 0x11a76918680c (.n 0x11a75a948c34 (.n 0x11a759186816 .e .e) .e) (.n 0x11a769186816 .e .e)) (.n 0x11a769b48c34 (.n 0x11a769988c34 (.n 0x11a76918682c .e .e) .e) (.n 0x11a76a288c34 .e .e))))))
private def dead_4_c6 : BST :=
  (.n 0x11a8a334da59 (.n 0x11a7f32cda34 (.n 0x11a7c2f8da59 (.n 0x11a7c22cda59 (.n 0x11a791186816 (.n 0x11a76b9c8c34 (.n 0x11a76a848c34 .e .e) (.n 0x11a781988c16 .e .e)) (.n 0x11a7c228da59 (.n 0x11a792f88c16 .e .e) .e)) (.n 0x11a7c284cc59 (.n 0x11a7c260da59 (.n 0x11a7c238da59 .e .e) .e) (.n 0x11a7c2ecda46 (.n 0x11a7c294da59 .e .e) .e))) (.n 0x11a7c3a4da59 (.n 0x11a7c368cc16 (.n 0x11a7c334da59 (.n 0x11a7c32cda34 .e .e) .e) (.n 0x11a7c39cb216 (.n 0x11a7c36cda59 .e .e) .e)) (.n 0x11a7f228da59 (.n 0x11a7c3b8da59 (.n 0x11a7c3b48c34 .e .e) .e) (.n 0x11a7f2ecda46 (.n 0x11a7f284cc59 .e .e) .e)))) (.n 0x11a87238da59 (.n 0x11a81334da34 (.n 0x11a7f3b48c34 (.n 0x11a7f39cb216 (.n 0x11a7f368cc16 .e .e) .e) (.n 0x11a81238da59 (.n 0x11a809986816 .e .e) .e)) (.n 0x11a849186816 (.n 0x11a82a94cc59 (.n 0x11a82a38da59 .e .e) .e) (.n 0x11a853a4b216 (.n 0x11a85238da59 .e .e) .e))) (.n 0x11a8a288cc59 (.n 0x11a8a22cda59 (.n 0x11a8a228da59 (.n 0x11a873b88c34 .e .e) .e) (.n 0x11a8a284cc59 (.n 0x11a8a238da59 .e .e) .e)) (.n 0x11a8a2f0da46 (.n 0x11a8a2ecda46 (.n 0x11a8a294da59 .e .e) .e) (.n 0x11a8a32cda34 (.n 0x11a8a2f8da59 .e .e) .e))))) (.n 0x1247f36cda25 (.n 0x11f8d294cc59 (.n 0x11c471b4b20c (.n 0x11a8a3a4da59 (.n 0x11a8a36cda59 (.n 0x11a8a368cc16 .e .e) (.n 0x11a8a39cb216 .e .e)) (.n 0x11a8a3b8da59 (.n 0x11a8a3b48c34 .e .e) .e)) (.n 0x11d8d238da59 (.n 0x11c5f198980c (.n 0x11c52998b20c .e .e) .e) (.n 0x11f8d238da59 (.n 0x11d8d294cc59 .e .e) .e))) (.n 0x1237c1985816 (.n 0x1208d238da59 (.n 0x11f8d36ccc16 (.n 0x11f8d334da34 .e .e) .e) (.n 0x1228a1642c0c (.n 0x1208d2f8da46 .e .e) .e)) (.n 0x123850942c0c (.n 0x1237f1984a16 (.n 0x1237c1b44a0c .e .e) .e) (.n 0x1247c36cda2c (.n 0x1238a1982c0c .e .e) .e)))) (.n 0x1298d2f8da46 (.n 0x126471b4b20c (.n 0x1248d36ccc16 (.n 0x1248d238da59 (.n 0x1248a36cda0c .e .e) .e) (.n 0x1258a1b4b20c (.n 0x1257c1b4b22c .e .e) .e)) (.n 0x1278d238da59 (.n 0x1265f1b48c0c (.n 0x126529d08c0c .e .e) .e) (.n 0x1298d238da59 (.n 0x1278d2f8da46 .e .e) .e))) (.n 0x12c8d36ccc16 (.n 0x12a471b4b20c (.n 0x1298d3b88c34 (.n 0x1298d3a4b216 .e .e) .e) (.n 0x12c8d238da59 (.n 0x12c8a36cda0c .e .e) .e)) (.n 0x12e8d3b88c34 (.n 0x12e8d238da59 (.n 0x12e8a3b8b20c .e .e) .e) (.n 0x12f8a1b4b20c (.n 0x12f7c1b4b22c .e .e) .e))))))
private def dead_4 : BST :=
  (.n 0x114739b4b20c (.n 0xfe6d1b46825 (.n 0xf86d1b45825 dead_4_c0 dead_4_c1) (.n 0x11447220b20c dead_4_c2 dead_4_c3)) (.n 0x11a76a388c34 (.n 0x11a50998b225 dead_4_c4 dead_4_c5) dead_4_c6))
private def dead_5_c0 : BST :=
  (.n 0x11a5d9988c16 (.n 0xfe6d1984a16 (.n 0xf86d1b44a0c (.n 0xf85d9b48c2c (.n 0xf84c1b4b22c (.n 0xf84a1b4b225 (.n 0xf8451b4b22c .e .e) .e) (.n 0xf8529b4b22c (.n 0xf850998b22c .e .e) .e)) (.n 0xf8669b4b22c (.n 0xf8659b4682c (.n 0xf85f1b4b22c .e .e) .e) (.n 0xf86d1985816 .e .e))) (.n 0xf8771b4b22c (.n 0xf8749b4b22c (.n 0xf8739645816 (.n 0xf86d9b4b22c .e .e) .e) (.n 0xf8769644a0c (.n 0xf876918682c .e .e) .e)) (.n 0xfe5d9b48c25 (.n 0xfe50998b225 (.n 0xfe451b4b225 .e .e) .e) (.n 0xfe659b46825 .e .e)))) (.n 0x1146d1982c0c (.n 0x114529b4b20c (.n 0x114451b4b20c (.n 0xfe769186825 (.n 0xfe739644a16 .e .e) .e) (.n 0x11450998b20c (.n 0x114471b4b22c .e .e) .e)) (.n 0x114659b4680c (.n 0x1145f1b4b20c (.n 0x1145d9b48c0c .e .e) .e) (.n 0x114669b4b20c .e .e))) (.n 0x114771b4b20c (.n 0x114749b4b20c (.n 0x114739642c0c (.n 0x1146d9b4b20c .e .e) .e) (.n 0x11476918680c .e .e)) (.n 0x11a451b48c34 (.n 0x11a45198b216 (.n 0x1147f238da59 .e .e) .e) (.n 0x11a509988c34 .e .e))))) (.n 0x1f08c369644a0c (.n 0x1f08a36964580c (.n 0x1ee662c8942c0c (.n 0x11a7c238da59 (.n 0x11a739186816 (.n 0x11a659986816 .e .e) .e) (.n 0x1ee66230d05816 (.n 0x11a8a238da59 .e .e) .e)) (.n 0x1f08a36918682c (.n 0x1f08a331645816 (.n 0x1ee6d230d04a0c .e .e) .e) (.n 0x1f08a369644a0c .e .e))) (.n 0x1f08b331645816 (.n 0x1f08a36964682c (.n 0x1f08a369645825 (.n 0x1f08a369645816 .e .e) .e) (.n 0x1f08a36998b22c (.n 0x1f08a369648c2c .e .e) .e)) (.n 0x1f08c331645816 (.n 0x1f08b369644a0c (.n 0x1f08b36918682c .e .e) .e) (.n 0x1f08c36918682c .e .e)))) (.n 0x1f08e33164581a (.n 0x1f08e331645416 (.n 0x1f08d369644a0c (.n 0x1f08d36918682c (.n 0x1f08d331645816 .e .e) .e) (.n 0x1f08e331605816 (.n 0x1f08e331306831 .e .e) .e)) (.n 0x1f08e331645816 (.n 0x1f08e331645815 (.n 0x1f08e331645616 .e .e) .e) (.n 0x1f08e331645819 .e .e))) (.n 0x1f08e331647e16 (.n 0x1f08e33164602c (.n 0x1f08e331645a2c (.n 0x1f08e331645820 .e .e) .e) (.n 0x1f08e331646216 .e .e)) (.n 0x1f08e331685816 (.n 0x1f08e33164a616 (.n 0x1f08e33164942c .e .e) .e) (.n 0x1f08e331705816 .e .e))))))
private def dead_5_c1 : BST :=
  (.n 0x1f08e369645803 (.n 0x1f08e3692c682c (.n 0x1f08e36918682b (.n 0x1f08e359645816 (.n 0x1f08e341645816 (.n 0x1f08e339645816 (.n 0x1f08e33194b22c .e .e) .e) (.n 0x1f08e351645816 (.n 0x1f08e349684a16 .e .e) .e)) (.n 0x1f08e36918662c (.n 0x1f08e361644a0c (.n 0x1f08e36118682c .e .e) .e) (.n 0x1f08e36918682a .e .e))) (.n 0x1f08e36918762c (.n 0x1f08e369186e2c (.n 0x1f08e369186831 (.n 0x1f08e36918682c .e .e) .e) (.n 0x1f08e36918742c (.n 0x1f08e36918702c .e .e) .e)) (.n 0x1f08e3691c682c (.n 0x1f08e369187e34 (.n 0x1f08e369187c2c .e .e) .e) (.n 0x1f08e36920682c .e .e)))) (.n 0x1f08e369644a11 (.n 0x1f08e369604a0c (.n 0x1f08e36944682c (.n 0x1f08e36938682c (.n 0x1f08e36934682c .e .e) .e) (.n 0x1f08e3695c8c2c (.n 0x1f08e3694c8c34 .e .e) .e)) (.n 0x1f08e369644a0c (.n 0x1f08e369644a0b (.n 0x1f08e36964480c .e .e) .e) (.n 0x1f08e369644a0f .e .e))) (.n 0x1f08e369644c0c (.n 0x1f08e369644a1f (.n 0x1f08e369644a1d (.n 0x1f08e369644a14 .e .e) .e) (.n 0x1f08e369644a23 .e .e)) (.n 0x1f08e369645801 (.n 0x1f08e36964500c (.n 0x1f08e369644e0c .e .e) .e) (.n 0x1f08e369645802 .e .e))))) (.n 0x1f08e36964802c (.n 0x1f08e36964581b (.n 0x1f08e369645809 (.n 0x1f08e369645806 (.n 0x1f08e369645805 (.n 0x1f08e369645804 .e .e) .e) (.n 0x1f08e369645808 (.n 0x1f08e369645807 .e .e) .e)) (.n 0x1f08e369645812 (.n 0x1f08e369645810 (.n 0x1f08e36964580a .e .e) .e) (.n 0x1f08e369645813 .e .e))) (.n 0x1f08e369645e2c (.n 0x1f08e369645821 (.n 0x1f08e36964581e (.n 0x1f08e36964581c .e .e) .e) (.n 0x1f08e369645c0c (.n 0x1f08e369645822 .e .e) .e)) (.n 0x1f08e36964780c (.n 0x1f08e36964722c (.n 0x1f08e36964642c .e .e) .e) (.n 0x1f08e369647a2c .e .e)))) (.n 0x1f08e3696cb22c (.n 0x1f08e36964982c (.n 0x1f08e36964882c (.n 0x1f08e36964840c (.n 0x1f08e36964822c .e .e) .e) (.n 0x1f08e36964922c (.n 0x1f08e369648a25 .e .e) .e)) (.n 0x1f08e36964ac2c (.n 0x1f08e36964aa2c (.n 0x1f08e36964a40c .e .e) .e) (.n 0x1f08e369684a0c .e .e))) (.n 0x1f08e36984b22c (.n 0x1f08e36978b22c (.n 0x1f08e36974b22c (.n 0x1f08e369704a0c .e .e) .e) (.n 0x1f08e36980b22c .e .e)) (.n 0x1f08e37118682c (.n 0x1f08e369a4b22c (.n 0x1f08e36988b225 .e .e) .e) (.n 0x1f08e371246825 .e .e))))))
private def dead_5_c2 : BST :=
  (.n 0x1f09336918682c (.n 0x1f08e411644a0c (.n 0x1f08e3c1b4b22c (.n 0x1f08e399645816 (.n 0x1f08e38998b216 (.n 0x1f08e381b4b20c (.n 0x1f08e379b4b22c .e .e) .e) (.n 0x1f08e391b48c2c (.n 0x1f08e389b48c34 .e .e) .e)) (.n 0x1f08e3a9645816 (.n 0x1f08e3a1b4b22c (.n 0x1f08e3a1187e16 .e .e) .e) (.n 0x1f08e3b9b4b22c .e .e))) (.n 0x1f08e3e9b4b22c (.n 0x1f08e3c9644a0c (.n 0x1f08e3c9187a0c (.n 0x1f08e3c918682c .e .e) .e) (.n 0x1f08e3d9b4b22c (.n 0x1f08e3d1b4b22c .e .e) .e)) (.n 0x1f08e409b4b22c (.n 0x1f08e401645816 (.n 0x1f08e3f1b4682c .e .e) .e) (.n 0x1f08e41118682c .e .e)))) (.n 0x1f090331645816 (.n 0x1f08e449b4b22c (.n 0x1f08e429b44a0c (.n 0x1f08e429985816 (.n 0x1f08e419b4b22c .e .e) .e) (.n 0x1f08e448943c0c (.n 0x1f08e431b4b22c .e .e) .e)) (.n 0x1f08f36918682c (.n 0x1f08f331645816 (.n 0x1f08e451b4b22c .e .e) .e) (.n 0x1f08f369644a0c .e .e))) (.n 0x1f091369644a0c (.n 0x1f091331645816 (.n 0x1f090369644a0c (.n 0x1f09036918682c .e .e) .e) (.n 0x1f09136918682c .e .e)) (.n 0x1f092369644a0c (.n 0x1f09236918682c (.n 0x1f092331645816 .e .e) .e) (.n 0x1f093331645816 .e .e))))) (.n 0x1f098361186825 (.n 0x1f094451b4b225 (.n 0x1f094369644a0c (.n 0x1f094331645816 (.n 0x1f094331644a16 (.n 0x1f093369644a0c .e .e) .e) (.n 0x1f09436918682c (.n 0x1f094369186825 .e .e) .e)) (.n 0x1f094369648c25 (.n 0x1f094369646825 (.n 0x1f094369644a16 .e .e) .e) (.n 0x1f09436998b225 .e .e))) (.n 0x1f0983312c682f (.n 0x1f096369186825 (.n 0x1f095331644a16 (.n 0x1f094471b4b225 .e .e) .e) (.n 0x1f098331187a2d (.n 0x1f09833118762f .e .e) .e)) (.n 0x1f098331644e16 (.n 0x1f098331644a19 (.n 0x1f098331604a16 .e .e) .e) (.n 0x1f098341644a16 .e .e)))) (.n 0x1f098369a4b225 (.n 0x1f098369645825 (.n 0x1f098369206825 (.n 0x1f098369187025 (.n 0x1f098369186828 .e .e) .e) (.n 0x1f098369645816 (.n 0x1f09836964580c .e .e) .e)) (.n 0x1f098369649225 (.n 0x1f098369648c2c (.n 0x1f09836964682c .e .e) .e) (.n 0x1f09836998b22c .e .e))) (.n 0x1f09936918682c (.n 0x1f098471b4b22c (.n 0x1f098409b4b225 (.n 0x1f098399187a16 .e .e) .e) (.n 0x1f099331645816 .e .e)) (.n 0x1f09c36918682c (.n 0x1f09c331645816 (.n 0x1f099369644a0c .e .e) .e) (.n 0x1f09c369644a0c .e .e))))))
private def dead_5_c3 : BST :=
  (.n 0x1f0ab369644a0c (.n 0x1f0a533164982c (.n 0x1f0a147198b22c (.n 0x1f0a133164682c (.n 0x1f0a133164580c (.n 0x1f0a1331644a0c (.n 0x1f0a133118682c .e .e) .e) (.n 0x1f0a1331645825 (.n 0x1f0a1331645816 .e .e) .e)) (.n 0x1f0a1369644a0c (.n 0x1f0a136918682c (.n 0x1f0a1331648c2c .e .e) .e) (.n 0x1f0a145198b22c .e .e))) (.n 0x1f0a53312c682c (.n 0x1f0a433118682c (.n 0x1f0a2331644a0c (.n 0x1f0a14a198b225 .e .e) .e) (.n 0x1f0a533118762c (.n 0x1f0a533118682b .e .e) .e)) (.n 0x1f0a5331645c0c (.n 0x1f0a5331644a11 (.n 0x1f0a5331604a0c .e .e) .e) (.n 0x1f0a5331645e2c .e .e)))) (.n 0x1f0a536998b22c (.n 0x1f0a536964580c (.n 0x1f0a5349206825 (.n 0x1f0a5349187025 (.n 0x1f0a533164aa2c .e .e) .e) (.n 0x1f0a535918682c (.n 0x1f0a5351644a0c .e .e) .e)) (.n 0x1f0a536964682c (.n 0x1f0a5369645825 (.n 0x1f0a5369645816 .e .e) .e) (.n 0x1f0a5369648c2c .e .e))) (.n 0x1f0a836918682c (.n 0x1f0a5471b4b22c (.n 0x1f0a53a118780c (.n 0x1f0a53a1184a1d .e .e) .e) (.n 0x1f0a8331645816 .e .e)) (.n 0x1f0a936918682c (.n 0x1f0a9331645816 (.n 0x1f0a8369644a0c .e .e) .e) (.n 0x1f0a9369644a0c .e .e))))) (.n 0x1f0bb36918580c (.n 0x1f0b445198b216 (.n 0x1f0b2471b4b20c (.n 0x1f0ae369644a0c (.n 0x1f0ae36918682c (.n 0x1f0ae331645816 .e .e) .e) (.n 0x1f0b2451b4b20c (.n 0x1f0af331645816 .e .e) .e)) (.n 0x1f0b250998b20c (.n 0x1f0b24a1b48c34 (.n 0x1f0b24a198b216 .e .e) .e) (.n 0x1f0b3471b4b22c .e .e))) (.n 0x1f0b4509988c34 (.n 0x1f0b4471b48c34 (.n 0x1f0b447198b216 (.n 0x1f0b4451b48c34 .e .e) .e) (.n 0x1f0b44a1b48c34 (.n 0x1f0b44a198b216 .e .e) .e)) (.n 0x1f0bb331645816 (.n 0x1f0bb331185816 (.n 0x1f0b5471b4b22c .e .e) .e) (.n 0x1f0bb369184a0c .e .e)))) (.n 0x1f0bb5a1988c16 (.n 0x1f0bb451b48c2c (.n 0x1f0bb36918682c (.n 0x1f0bb369185825 (.n 0x1f0bb369185816 .e .e) .e) (.n 0x1f0bb369988c2c (.n 0x1f0bb369644a0c .e .e) .e)) (.n 0x1f0bb509988c2c (.n 0x1f0bb4a1b48c25 (.n 0x1f0bb471b48c2c .e .e) .e) (.n 0x1f0bb591b48c0c .e .e))) (.n 0x1f0be331244a19 (.n 0x1f0be331185616 (.n 0x1f0bd331185816 (.n 0x1f0bc369184a0c .e .e) .e) (.n 0x1f0be331185a2c .e .e)) (.n 0x1f0be331445816 (.n 0x1f0be331305c0c (.n 0x1f0be331304a11 .e .e) .e) (.n 0x1f0be341244a16 .e .e))))))
private def dead_5_c4 : BST :=
  (.n 0x1f0cb5a1986816 (.n 0x1f0c736918682c (.n 0x1f0be399185816 (.n 0x1f0be369645816 (.n 0x1f0be369187a2c (.n 0x1f0be36918780c (.n 0x1f0be369184a1d .e .e) .e) (.n 0x1f0be36964580c (.n 0x1f0be369384a0c .e .e) .e)) (.n 0x1f0be369648c2c (.n 0x1f0be36964682c (.n 0x1f0be369645825 .e .e) .e) (.n 0x1f0be36998b22c .e .e))) (.n 0x1f0c1369644a0c (.n 0x1f0be471b4b22c (.n 0x1f0be3b9b48c2c (.n 0x1f0be3a1b48c2c .e .e) .e) (.n 0x1f0c136918682c (.n 0x1f0c1331645816 .e .e) .e)) (.n 0x1f0c6369644a0c (.n 0x1f0c636918682c (.n 0x1f0c6331645816 .e .e) .e) (.n 0x1f0c7331645816 .e .e)))) (.n 0x1f0cb368d05816 (.n 0x1f0c9369186825 (.n 0x1f0c836918682c (.n 0x1f0c8331645816 (.n 0x1f0c7369644a0c .e .e) .e) (.n 0x1f0c9331644a16 (.n 0x1f0c8369644a0c .e .e) .e)) (.n 0x1f0cb368d04a0c (.n 0x1f0cb331645816 (.n 0x1f0cb330d05816 .e .e) .e) (.n 0x1f0cb368d0580c .e .e))) (.n 0x1f0cb451b4682c (.n 0x1f0cb369644a0c (.n 0x1f0cb36918682c (.n 0x1f0cb368d05825 .e .e) .e) (.n 0x1f0cb36998682c .e .e)) (.n 0x1f0cb50998682c (.n 0x1f0cb4a1b46825 (.n 0x1f0cb471b4682c .e .e) .e) (.n 0x1f0cb591b4680c .e .e))))) (.n 0x1f0d7331185816 (.n 0x1f0cd36998b22c (.n 0x1f0cd36964580c (.n 0x1f0cc330d05816 (.n 0x1f0cb5d9b44a0c (.n 0x1f0cb5d9985816 .e .e) .e) (.n 0x1f0cd36954682c (.n 0x1f0cc368d04a0c .e .e) .e)) (.n 0x1f0cd36964682c (.n 0x1f0cd369645825 (.n 0x1f0cd369645816 .e .e) .e) (.n 0x1f0cd369648c2c .e .e))) (.n 0x1f0cf33118682c (.n 0x1f0ce331645816 (.n 0x1f0cd471b4b22c (.n 0x1f0cd409b4682c .e .e) .e) (.n 0x1f0ce369644a0c (.n 0x1f0ce36918682c .e .e) .e)) (.n 0x1f0d236918682c (.n 0x1f0d2331645816 (.n 0x1f0cf331644a0c .e .e) .e) (.n 0x1f0d2369644a0c .e .e)))) (.n 0x1f0da369644a0c (.n 0x1f0da331185816 (.n 0x1f0da330b02c0c (.n 0x1f0da330942c0c (.n 0x1f0d7369184a0c .e .e) .e) (.n 0x1f0da330d05816 (.n 0x1f0da330b04a16 .e .e) .e)) (.n 0x1f0da368d04a0c (.n 0x1f0da368942c0c (.n 0x1f0da331645816 .e .e) .e) (.n 0x1f0da369184a0c .e .e))) (.n 0x1f0da471b44a0c (.n 0x1f0da451b44a0c (.n 0x1f0da451985816 (.n 0x1f0da369984a0c .e .e) .e) (.n 0x1f0da471985816 .e .e)) (.n 0x1f0da591982c0c (.n 0x1f0da509984a0c (.n 0x1f0da4a1984a16 .e .e) .e) (.n 0x1f0da5d9985816 .e .e))))))
private def dead_5_c5 : BST :=
  (.n 0x1f0e7471645816 (.n 0x1f0de369644a0c (.n 0x1f0db36964682c (.n 0x1f0db36918682c (.n 0x1f0db331545816 (.n 0x1f0da659b44a0c (.n 0x1f0da659985816 .e .e) .e) (.n 0x1f0db331785816 (.n 0x1f0db331645816 .e .e) .e)) (.n 0x1f0db369645816 (.n 0x1f0db36964580c (.n 0x1f0db369644a0c .e .e) .e) (.n 0x1f0db369645825 .e .e))) (.n 0x1f0db431b44a0c (.n 0x1f0db36998b22c (.n 0x1f0db369784a0c (.n 0x1f0db369648c2c .e .e) .e) (.n 0x1f0db431985816 (.n 0x1f0db409b44a0c .e .e) .e)) (.n 0x1f0dc369644a0c (.n 0x1f0dc331645816 (.n 0x1f0db471b4b22c .e .e) .e) (.n 0x1f0de331645816 .e .e)))) (.n 0x1f0e7230d05816 (.n 0x1f0e0369644a0c (.n 0x1f0df369644a0c (.n 0x1f0df36918682c (.n 0x1f0df331645816 .e .e) .e) (.n 0x1f0e036918682c (.n 0x1f0e0331645816 .e .e) .e)) (.n 0x1f0e533118682c (.n 0x1f0e1369186825 (.n 0x1f0e1331644a16 .e .e) .e) (.n 0x1f0e5331644a0c .e .e))) (.n 0x1f0e72c9185816 (.n 0x1f0e72c8b04a16 (.n 0x1f0e72c8b02c0c (.n 0x1f0e72c8942c0c .e .e) .e) (.n 0x1f0e72c8d05816 .e .e)) (.n 0x1f0e7369644a0c (.n 0x1f0e736918682c (.n 0x1f0e7331645816 .e .e) .e) (.n 0x1f0e7451645816 .e .e))))) (.n 0x1f0ea369644a0c (.n 0x1f0e936964580c (.n 0x1f0e75d9185816 (.n 0x1f0e7509644a0c (.n 0x1f0e750918682c (.n 0x1f0e74a1644a16 .e .e) .e) (.n 0x1f0e75a1186816 (.n 0x1f0e7591642c0c .e .e) .e)) (.n 0x1f0e8230d05816 (.n 0x1f0e76d0942c0c (.n 0x1f0e7658d05816 .e .e) .e) (.n 0x1f0e82c8942c0c .e .e))) (.n 0x1f0e93b9645816 (.n 0x1f0e936964682c (.n 0x1f0e9369645825 (.n 0x1f0e9369645816 .e .e) .e) (.n 0x1f0e936998b22c (.n 0x1f0e9369648c2c .e .e) .e)) (.n 0x1f0ea331645816 (.n 0x1f0e9471b4b22c (.n 0x1f0e9409645816 .e .e) .e) (.n 0x1f0ea36918682c .e .e)))) (.n 0x1f0ed369644a0c (.n 0x1f0ed2c8d04a0c (.n 0x1f0ed230d05816 (.n 0x1f0ed230d0580c (.n 0x1f0ed230d04a0c .e .e) .e) (.n 0x1f0ed2c8942c0c (.n 0x1f0ed230d05825 .e .e) .e)) (.n 0x1f0ed331644a0c (.n 0x1f0ed33118682c (.n 0x1f0ed2c9184a0c .e .e) .e) (.n 0x1f0ed36918682c .e .e))) (.n 0x1f0ed4a1186825 (.n 0x1f0ed47118682c (.n 0x1f0ed451644a0c (.n 0x1f0ed45118682c .e .e) .e) (.n 0x1f0ed471644a0c .e .e)) (.n 0x1f0ed59118680c (.n 0x1f0ed509644a0c (.n 0x1f0ed50918682c .e .e) .e) (.n 0x1f0ed5d9184a0c .e .e))))))
private def dead_5_c6 : BST :=
  (.n 0x1f88e369644a0c (.n 0x1f0f0369184a0c (.n 0x1f0ee36998b22c (.n 0x1f0ee36964580c (.n 0x1f0ee331645816 (.n 0x1f0ed739644a0c (.n 0x1f0ed73918682c .e .e) .e) (.n 0x1f0ee369644a0c (.n 0x1f0ee36918682c .e .e) .e)) (.n 0x1f0ee36964682c (.n 0x1f0ee369645825 (.n 0x1f0ee369645816 .e .e) .e) (.n 0x1f0ee369648c2c .e .e))) (.n 0x1f0ee419644a0c (.n 0x1f0ee3d9644a0c (.n 0x1f0ee3d918682c (.n 0x1f0ee3b918682c .e .e) .e) (.n 0x1f0ee41918682c (.n 0x1f0ee409644a0c .e .e) .e)) (.n 0x1f0ef369644a0c (.n 0x1f0ef36918682c (.n 0x1f0ee471b4b22c .e .e) .e) (.n 0x1f0f0331185816 .e .e)))) (.n 0x1f4f8471b4b22c (.n 0x1f28e331645816 (.n 0x1f0f3369644a0c (.n 0x1f0f336918682c (.n 0x1f0f3331645816 .e .e) .e) (.n 0x1f0f6369644a0c (.n 0x1f0f636918682c .e .e) .e)) (.n 0x1f4cb330d05816 (.n 0x1f28e369644a0c (.n 0x1f28e36918682c .e .e) .e) (.n 0x1f4e7230d05816 .e .e))) (.n 0x1f698331644a16 (.n 0x1f68e369246825 (.n 0x1f68e36918682c (.n 0x1f68e331645816 .e .e) .e) (.n 0x1f68e369644a0c .e .e)) (.n 0x1f88e349644a16 (.n 0x1f88e331645816 (.n 0x1f6be331244a16 .e .e) .e) (.n 0x1f88e36918682c .e .e))))) (.n 0x1fca133118682c (.n 0x1fc8a369644a0c (.n 0x1fabe331184a16 (.n 0x1fa8e331644a16 (.n 0x1f8a5349186825 (.n 0x1f898369186825 .e .e) .e) (.n 0x1faa5331186825 (.n 0x1fa8e369186825 .e .e) .e)) (.n 0x1fc8a369186825 (.n 0x1fc8a331645816 (.n 0x1fc8a331644a16 .e .e) .e) (.n 0x1fc8a36918682c .e .e))) (.n 0x1fc8c369186825 (.n 0x1fc8a369648c25 (.n 0x1fc8a369646825 (.n 0x1fc8a369644a16 .e .e) .e) (.n 0x1fc8c331644a16 (.n 0x1fc8a36998b225 .e .e) .e)) (.n 0x1fc8e451b4b225 (.n 0x1fc8d369186825 (.n 0x1fc8d331644a16 .e .e) .e) (.n 0x1fca1331186825 .e .e)))) (.n 0x1fcb247198b216 (.n 0x1fca145198b225 (.n 0x1fca1331646825 (.n 0x1fca1331644a16 (.n 0x1fca1331644a0c .e .e) .e) (.n 0x1fca1369186825 (.n 0x1fca1331648c25 .e .e) .e)) (.n 0x1fcb245198b216 (.n 0x1fca4331186825 (.n 0x1fca147198b225 .e .e) .e) (.n 0x1fcb2451b48c34 .e .e))) (.n 0x1fcbb331185816 (.n 0x1fcb2529988c34 (.n 0x1fcb2509988c34 (.n 0x1fcb2471b48c34 .e .e) .e) (.n 0x1fcbb331184a16 .e .e)) (.n 0x1fcbb369184a16 (.n 0x1fcbb369184a0c (.n 0x1fcbb331644a16 .e .e) .e) (.n 0x1fcbb369186825 .e .e))))))
private def dead_5_c7 : BST :=
  (.n 0x1fce72c9184a16 (.n 0x1fccb591986816 (.n 0x1fccb330d04a16 (.n 0x1fcbd331184a16 (.n 0x1fcbb509988c25 (.n 0x1fcbb471b48c25 (.n 0x1fcbb451b48c25 .e .e) .e) (.n 0x1fcbb591988c16 (.n 0x1fcbb529988c25 .e .e) .e)) (.n 0x1fcc7331644a16 (.n 0x1fcbe591988c16 (.n 0x1fcbe509988c25 .e .e) .e) (.n 0x1fcc7369186825 .e .e))) (.n 0x1fccb369986825 (.n 0x1fccb368d04a0c (.n 0x1fccb331644a16 (.n 0x1fccb330d05816 .e .e) .e) (.n 0x1fccb369186825 (.n 0x1fccb368d04a16 .e .e) .e)) (.n 0x1fccb509986825 (.n 0x1fccb471b46825 (.n 0x1fccb451b46825 .e .e) .e) (.n 0x1fccb529986825 .e .e)))) (.n 0x1fcda471984a16 (.n 0x1fcda330942c0c (.n 0x1fccc330d04a16 (.n 0x1fccb5f1984a16 (.n 0x1fccb5d9984a16 .e .e) .e) (.n 0x1fcd7331184a16 (.n 0x1fccf331186825 .e .e) .e)) (.n 0x1fcda331644a16 (.n 0x1fcda331184a16 (.n 0x1fcda330d04a16 .e .e) .e) (.n 0x1fcda451984a16 .e .e))) (.n 0x1fce5331186825 (.n 0x1fcdf331644a16 (.n 0x1fcda659984a16 (.n 0x1fcda5d9984a16 .e .e) .e) (.n 0x1fcdf369186825 .e .e)) (.n 0x1fce72c8942c0c (.n 0x1fce7230d05816 (.n 0x1fce7230d04a16 .e .e) .e) (.n 0x1fce72c8d04a16 .e .e))))) (.n 0x1fcf8459b4b225 (.n 0x1fce8230d04a16 (.n 0x1fce7529186825 (.n 0x1fce7451644a16 (.n 0x1fce7369186825 (.n 0x1fce7331644a16 .e .e) .e) (.n 0x1fce7509186825 (.n 0x1fce7471644a16 .e .e) .e)) (.n 0x1fce75f1184a16 (.n 0x1fce75d9184a16 (.n 0x1fce7591186816 .e .e) .e) (.n 0x1fce7658d04a16 .e .e))) (.n 0x1fced471186825 (.n 0x1fced331186825 (.n 0x1fced230d04a16 (.n 0x1fced230d04a0c .e .e) .e) (.n 0x1fced451186825 (.n 0x1fced369186825 .e .e) .e)) (.n 0x1fcf0331184a16 (.n 0x1fced739186825 (.n 0x1fced509186825 .e .e) .e) (.n 0x1fcf8451b4b225 .e .e)))) (.n 0x1fcf86d1984a16 (.n 0x1fcf85d9b48c25 (.n 0x1fcf850998b225 (.n 0x1fcf84c1b4b225 (.n 0x1fcf8471b4b22c .e .e) .e) (.n 0x1fcf8529b4b225 (.n 0x1fcf851198b225 .e .e) .e)) (.n 0x1fcf8659b46825 (.n 0x1fcf85f1b4b225 (.n 0x1fcf85e1b48c25 .e .e) .e) (.n 0x1fcf8669b4b225 .e .e))) (.n 0x1fcf8771b4b225 (.n 0x1fcf8749b4b225 (.n 0x1fcf8739644a16 (.n 0x1fcf86d9b4b225 .e .e) .e) (.n 0x1fcf8769186825 .e .e)) (.n 0x2008e33130682c (.n 0x1fee7230d04a16 (.n 0x1fecb330d04a16 .e .e) .e) (.n 0x2008e331645816 .e .e))))))
private def dead_5_c8 : BST :=
  (.n 0x213021a0942c0c (.n 0x204fe52998b225 (.n 0x204a5331146825 (.n 0x202fe330d04a16 (.n 0x200be331304a0c (.n 0x200a5331644a0c (.n 0x2008e369644a0c .e .e) .e) (.n 0x202f8368d04a0c (.n 0x202f8330d05816 .e .e) .e)) (.n 0x20498331286825 (.n 0x2048e410d04a0c (.n 0x2048e369146825 .e .e) .e) (.n 0x20498400d04a16 .e .e))) (.n 0x204cf330d04a0c (.n 0x204c8368d04a0c (.n 0x204c7368d04a0c (.n 0x204a5400d04a0c .e .e) .e) (.n 0x204ca330d04a16 (.n 0x204c9330d04a16 .e .e) .e)) (.n 0x204f8669b4682c (.n 0x204f8471b4b22c (.n 0x204d0330d04a0c .e .e) .e) (.n 0x204fe471b4b225 .e .e)))) (.n 0x20afe52998b225 (.n 0x206a533118682c (.n 0x2068e331645816 (.n 0x204fe6d9984a16 (.n 0x204fe669b46825 .e .e) .e) (.n 0x2068e369644a0c (.n 0x2068e36918682c .e .e) .e)) (.n 0x20af852998b22c (.n 0x20af8471b4b22c (.n 0x2088e36918682c .e .e) .e) (.n 0x20afe471b4b225 .e .e))) (.n 0x210a53a1184a0c (.n 0x2108e369644a0c (.n 0x2108e36918682c (.n 0x2108e331645816 .e .e) .e) (.n 0x2108e3a1185816 .e .e)) (.n 0x212f82c8942c0c (.n 0x212f8230d05816 (.n 0x210be369184a0c .e .e) .e) (.n 0x212fe230d04a16 .e .e))))) (.n 0x218f836918682c (.n 0x214f0230942c0c (.n 0x214be3f0942c0c (.n 0x21498391184a16 (.n 0x2148e428942c0c (.n 0x2148e311644a16 .e .e) .e) (.n 0x214be311184a16 (.n 0x214983f0d04a16 .e .e) .e)) (.n 0x214e1230d04a16 (.n 0x214e02c8942c0c (.n 0x214df2c8942c0c .e .e) .e) (.n 0x214e2230d04a16 .e .e))) (.n 0x214fe749644a16 (.n 0x214f8749645816 (.n 0x214f8471b4b22c (.n 0x214f1230942c0c .e .e) .e) (.n 0x214fe5f1b48c25 (.n 0x214fe471b4b225 .e .e) .e)) (.n 0x2168e369644a0c (.n 0x215011a0942c0c (.n 0x214fe771186825 .e .e) .e) (.n 0x218f8331645816 .e .e)))) (.n 0x2208e36918682c (.n 0x21cfe471b4b225 (.n 0x21cf8471b4b22c (.n 0x21af8230d04a0c (.n 0x218f8369644a0c .e .e) .e) (.n 0x21cf8771644a0c (.n 0x21cf877118682c .e .e) .e)) (.n 0x21ef8369644a0c (.n 0x21ef836918682c (.n 0x21cfe771186825 .e .e) .e) (.n 0x2208e331645816 .e .e))) (.n 0x2268e36918680c (.n 0x2228e331645816 (.n 0x220be331185816 (.n 0x2208e369644a0c .e .e) .e) (.n 0x2268e331642c0c .e .e)) (.n 0x226be331182c0c (.n 0x226a533118680c (.n 0x22698331186816 .e .e) .e) (.n 0x2288a331642c0c .e .e))))))
private def dead_5_c9 : BST :=
  (.n 0x2288e36918660c (.n 0x2288e331642c14 (.n 0x2288c36918680c (.n 0x2288a369648c0c (.n 0x2288a369642c0c (.n 0x2288a36918682c (.n 0x2288a36918680c .e .e) .e) (.n 0x2288a36964680c (.n 0x2288a369644a0c .e .e) .e)) (.n 0x2288b36918680c (.n 0x2288b331642c0c (.n 0x2288a36998b20c .e .e) .e) (.n 0x2288c331642c0c .e .e))) (.n 0x2288e331642c0b (.n 0x2288e331306811 (.n 0x2288d36918680c (.n 0x2288d331642c0c .e .e) .e) (.n 0x2288e331642a0c (.n 0x2288e331602c0c .e .e) .e)) (.n 0x2288e331642c0f (.n 0x2288e331642c0d (.n 0x2288e331642c0c .e .e) .e) (.n 0x2288e331642c11 .e .e)))) (.n 0x2288e33164a80c (.n 0x2288e331644616 (.n 0x2288e33164340c (.n 0x2288e33164320c (.n 0x2288e331642e0c .e .e) .e) (.n 0x2288e33164400c (.n 0x2288e331643a16 .e .e) .e)) (.n 0x2288e33164940c (.n 0x2288e331648a16 (.n 0x2288e331645a0c .e .e) .e) (.n 0x2288e33164a016 .e .e))) (.n 0x2288e339642c0c (.n 0x2288e33188b216 (.n 0x2288e331702c0c (.n 0x2288e331682c0c .e .e) .e) (.n 0x2288e33194b20c .e .e)) (.n 0x2288e359642c0c (.n 0x2288e351642c0c (.n 0x2288e341642c0c .e .e) .e) (.n 0x2288e36118680c .e .e))))) (.n 0x2288e369641802 (.n 0x2288e36918700c (.n 0x2288e369186814 (.n 0x2288e36918680e (.n 0x2288e36918680c (.n 0x2288e36918680b .e .e) .e) (.n 0x2288e369186811 (.n 0x2288e36918680f .e .e) .e)) (.n 0x2288e369186a0c (.n 0x2288e369186823 (.n 0x2288e36918681d .e .e) .e) (.n 0x2288e369186e0c .e .e))) (.n 0x2288e3692c680c (.n 0x2288e369188a34 (.n 0x2288e36918760c (.n 0x2288e36918740c .e .e) .e) (.n 0x2288e36920680c (.n 0x2288e3691c680c .e .e) .e)) (.n 0x2288e3695c8c0c (.n 0x2288e36944680c (.n 0x2288e36938680c .e .e) .e) (.n 0x2288e369641801 .e .e)))) (.n 0x2288e36964360c (.n 0x2288e369641808 (.n 0x2288e369641805 (.n 0x2288e369641804 (.n 0x2288e369641803 .e .e) .e) (.n 0x2288e369641807 (.n 0x2288e369641806 .e .e) .e)) (.n 0x2288e36964200c (.n 0x2288e36964180a (.n 0x2288e369641809 .e .e) .e) (.n 0x2288e36964240c .e .e))) (.n 0x2288e369645816 (.n 0x2288e36964420c (.n 0x2288e369643c0c (.n 0x2288e36964380c .e .e) .e) (.n 0x2288e36964580c .e .e)) (.n 0x2288e36964682c (.n 0x2288e369645e0c (.n 0x2288e369645825 .e .e) .e) (.n 0x2288e36964720c .e .e))))))
private def dead_5_c10 : BST :=
  (.n 0x22892331642c0c (.n 0x2288e3a1b4b20c (.n 0x2288e36984b20c (.n 0x2288e369649e0c (.n 0x2288e369648c2c (.n 0x2288e36964880c (.n 0x2288e36964820c .e .e) .e) (.n 0x2288e36964980c (.n 0x2288e36964920c .e .e) .e)) (.n 0x2288e36974b20c (.n 0x2288e3696cb20c (.n 0x2288e36964aa0c .e .e) .e) (.n 0x2288e36978b20c .e .e))) (.n 0x2288e37118680c (.n 0x2288e369908c34 (.n 0x2288e3698cb20c (.n 0x2288e369888c34 .e .e) .e) (.n 0x2288e369a4b20c (.n 0x2288e36998b22c .e .e) .e)) (.n 0x2288e399642c0c (.n 0x2288e391b48c0c (.n 0x2288e379b4b20c .e .e) .e) (.n 0x2288e3a1183a16 .e .e)))) (.n 0x2288e419b4b20c (.n 0x2288e3f1b4680c (.n 0x2288e3c918680c (.n 0x2288e3b9b4b20c (.n 0x2288e3b1b48c0c .e .e) .e) (.n 0x2288e3d9b4b20c (.n 0x2288e3d1b4b20c .e .e) .e)) (.n 0x2288e409b4b20c (.n 0x2288e401642c0c (.n 0x2288e3f9b4680c .e .e) .e) (.n 0x2288e41118680c .e .e))) (.n 0x2288e451b4b20c (.n 0x2288e431b4b20c (.n 0x2288e429982c0c (.n 0x2288e421642c0c .e .e) .e) (.n 0x2288e449b4b20c .e .e)) (.n 0x22891331642c0c (.n 0x2289036918680c (.n 0x22890331642c0c .e .e) .e) (.n 0x2289136918680c .e .e))))) (.n 0x228a1331648c0c (.n 0x2289936918680c (.n 0x2289447198b216 (.n 0x2289336918680c (.n 0x22893331642c0c (.n 0x2289236918680c .e .e) .e) (.n 0x22894451b48c34 (.n 0x2289445198b216 .e .e) .e)) (.n 0x22898471b4b20c (.n 0x22897331186816 (.n 0x22894471b48c34 .e .e) .e) (.n 0x22899331642c0c .e .e))) (.n 0x228a133118680c (.n 0x2289c331642c0c (.n 0x2289b36918680c (.n 0x2289b331642c0c .e .e) .e) (.n 0x228a033118680c (.n 0x2289c36918680c .e .e) .e)) (.n 0x228a1331644a0c (.n 0x228a1331642c0c (.n 0x228a133118682c .e .e) .e) (.n 0x228a133164680c .e .e)))) (.n 0x228a533118680c (.n 0x228a233118680c (.n 0x228a147198b20c (.n 0x228a145198b20c (.n 0x228a136918680c .e .e) .e) (.n 0x228a14c1988c34 (.n 0x228a14a1988c34 .e .e) .e)) (.n 0x228a533118660c (.n 0x228a433118680c (.n 0x228a333118680c .e .e) .e) (.n 0x228a533118680b .e .e))) (.n 0x228a5331186814 (.n 0x228a533118680f (.n 0x228a533118680e (.n 0x228a533118680d .e .e) .e) (.n 0x228a5331186811 .e .e)) (.n 0x228a5331186a0c (.n 0x228a5331186823 (.n 0x228a533118681d .e .e) .e) (.n 0x228a5331186c0c .e .e))))))
private def dead_5_c11 : BST :=
  (.n 0x228ac33118680c (.n 0x228a535918680c (.n 0x228a533164360c (.n 0x228a53312c680c (.n 0x228a533118760c (.n 0x228a533118740c (.n 0x228a533118700c .e .e) .e) (.n 0x228a533120680c (.n 0x228a5331188a34 .e .e) .e)) (.n 0x228a53315c8c0c (.n 0x228a533144680c (.n 0x228a533138680c .e .e) .e) (.n 0x228a533164200c .e .e))) (.n 0x228a533164aa0c (.n 0x228a5331648c2c (.n 0x228a5331645e0c (.n 0x228a5331645816 .e .e) .e) (.n 0x228a533164980c (.n 0x228a533164920c .e .e) .e)) (.n 0x228a534118680c (.n 0x228a533918680c (.n 0x228a5331888c34 .e .e) .e) (.n 0x228a535118680c .e .e)))) (.n 0x228a540118680c (.n 0x228a536998b20c (.n 0x228a5369644a0c (.n 0x228a5369642c0c (.n 0x228a536918682c .e .e) .e) (.n 0x228a5369648c0c (.n 0x228a536964680c .e .e) .e)) (.n 0x228a53a118380c (.n 0x228a539918680c (.n 0x228a5391988c0c .e .e) .e) (.n 0x228a53f198680c .e .e))) (.n 0x228a54f1988c34 (.n 0x228a54a1988c34 (.n 0x228a5471b4b20c (.n 0x228a540998b20c .e .e) .e) (.n 0x228a54c198b246 .e .e)) (.n 0x228a9331642c0c (.n 0x228a733118680c (.n 0x228a633118680c .e .e) .e) (.n 0x228a936918680c .e .e))))) (.n 0x228bb509988c0c (.n 0x228bb331182c0c (.n 0x228b5529988c34 (.n 0x228ae331642c0c (.n 0x228ad36918680c (.n 0x228ad331642c0c .e .e) .e) (.n 0x228b3471b4b20c (.n 0x228ae36918680c .e .e) .e)) (.n 0x228b9331182c0c (.n 0x228b733118680c (.n 0x228b633118680c .e .e) .e) (.n 0x228ba331182c0c .e .e))) (.n 0x228bb369988c0c (.n 0x228bb369182c0c (.n 0x228bb331642c0c (.n 0x228bb331185816 .e .e) .e) (.n 0x228bb36918680c (.n 0x228bb369184a0c .e .e) .e)) (.n 0x228bb4a1988c16 (.n 0x228bb471b48c0c (.n 0x228bb451b48c0c .e .e) .e) (.n 0x228bb4c1988c16 .e .e)))) (.n 0x228be331182c14 (.n 0x228be331182c0c (.n 0x228bd331182c0c (.n 0x228bc331182c0c (.n 0x228bb529988c0c .e .e) .e) (.n 0x228be331182c0b (.n 0x228be331182a0c .e .e) .e)) (.n 0x228be331182c0f (.n 0x228be331182c0e (.n 0x228be331182c0d .e .e) .e) (.n 0x228be331182c11 .e .e))) (.n 0x228be331183a16 (.n 0x228be33118320c (.n 0x228be33118300c (.n 0x228be331182e0c .e .e) .e) (.n 0x228be33118340c .e .e)) (.n 0x228be331185a0c (.n 0x228be331184616 (.n 0x228be33118400c .e .e) .e) (.n 0x228be331188a16 .e .e))))))
private def dead_5_c12 : BST :=
  (.n 0x228c3529988c0c (.n 0x228be36998b20c (.n 0x228be351182c0c (.n 0x228be331442c0c (.n 0x228be3312c2c0c (.n 0x228be331288c0c (.n 0x228be331202c0c .e .e) .e) (.n 0x228be331382c0c (.n 0x228be33130200c .e .e) .e)) (.n 0x228be331948c0c (.n 0x228be331888c16 (.n 0x228be331645816 .e .e) .e) (.n 0x228be341182c0c .e .e))) (.n 0x228be369642c0c (.n 0x228be36918682c (.n 0x228be36918380c (.n 0x228be359182c0c .e .e) .e) (.n 0x228be369187a0c (.n 0x228be36918720c .e .e) .e)) (.n 0x228be369648c0c (.n 0x228be36964680c (.n 0x228be369644a0c .e .e) .e) (.n 0x228be369988c2c .e .e)))) (.n 0x228be509988c0c (.n 0x228be401182c0c (.n 0x228be3a1b48c0c (.n 0x228be399182c0c (.n 0x228be369a48c0c .e .e) .e) (.n 0x228be3f1982c0c (.n 0x228be3b9b48c0c .e .e) .e)) (.n 0x228be4a1988c16 (.n 0x228be471b4b20c (.n 0x228be409b48c0c .e .e) .e) (.n 0x228be4c1b4cc46 .e .e))) (.n 0x228be5b1988c0c (.n 0x228be581988c16 (.n 0x228be52a60cc46 (.n 0x228be529988c2c .e .e) .e) (.n 0x228be5a9988c16 .e .e)) (.n 0x228c2331182c0c (.n 0x228c0331182c0c (.n 0x228bf331182c0c .e .e) .e) (.n 0x228c3331182c0c .e .e))))) (.n 0x228cb5f1982c0c (.n 0x228cb368d02c0c (.n 0x228c8331642c0c (.n 0x228c636918680c (.n 0x228c6331642c0c (.n 0x228c4331182c0c .e .e) .e) (.n 0x228c736918680c (.n 0x228c7331642c0c .e .e) .e)) (.n 0x228cb330d05816 (.n 0x228cb330d02c0c (.n 0x228c836918680c .e .e) .e) (.n 0x228cb331642c0c .e .e))) (.n 0x228cb4a1986816 (.n 0x228cb36998680c (.n 0x228cb36918680c (.n 0x228cb368d04a0c .e .e) .e) (.n 0x228cb471b4680c (.n 0x228cb451b4680c .e .e) .e)) (.n 0x228cb52998680c (.n 0x228cb50998680c (.n 0x228cb4c1986816 .e .e) .e) (.n 0x228cb5d9982c0c .e .e)))) (.n 0x228cd471b4b20c (.n 0x228cd369644a0c (.n 0x228cd36918682c (.n 0x228cd331645816 (.n 0x228cc330d02c0c .e .e) .e) (.n 0x228cd369642c0c (.n 0x228cd36954680c .e .e) .e)) (.n 0x228cd36998b20c (.n 0x228cd369648c0c (.n 0x228cd36964680c .e .e) .e) (.n 0x228cd409b4680c .e .e))) (.n 0x228d2331642c0c (.n 0x228d1330d02c0c (.n 0x228d033118680c (.n 0x228cf33118680c .e .e) .e) (.n 0x228d152998680c .e .e)) (.n 0x228d4331642c0c (.n 0x228d3331642c0c (.n 0x228d236918680c .e .e) .e) (.n 0x228d5330d02c0c .e .e))))))
private def dead_5_c13 : BST :=
  (.n 0x228e7331642c0c (.n 0x228db369988c0c (.n 0x228db331182c0c (.n 0x228da331642c0c (.n 0x228da330942c0c (.n 0x228d8331182c0c (.n 0x228d7331182c0c .e .e) .e) (.n 0x228da331182c0c (.n 0x228da330d02c0c .e .e) .e)) (.n 0x228da5d9982c0c (.n 0x228da471982c0c (.n 0x228da451982c0c .e .e) .e) (.n 0x228da659982c0c .e .e))) (.n 0x228db36918680c (.n 0x228db331642c0c (.n 0x228db331542c0c (.n 0x228db331185816 .e .e) .e) (.n 0x228db331782c0c (.n 0x228db331645816 .e .e) .e)) (.n 0x228db36964680c (.n 0x228db369644a0c (.n 0x228db369642c0c .e .e) .e) (.n 0x228db369648c0c .e .e)))) (.n 0x228e036918680c (.n 0x228db529988c0c (.n 0x228db431982c0c (.n 0x228db409982c0c (.n 0x228db36998b20c .e .e) .e) (.n 0x228db4c1988c16 (.n 0x228db471b4b20c .e .e) .e)) (.n 0x228df36918680c (.n 0x228df331642c0c (.n 0x228de331642c0c .e .e) .e) (.n 0x228e0331642c0c .e .e))) (.n 0x228e7230d02c0c (.n 0x228e533118680c (.n 0x228e436918680c (.n 0x228e336918680c .e .e) .e) (.n 0x228e633118680c .e .e)) (.n 0x228e72c8d02c0c (.n 0x228e72c8942c0c (.n 0x228e7230d05816 .e .e) .e) (.n 0x228e72c9182c0c .e .e))))) (.n 0x228eb230d02c0c (.n 0x228e8230d02c0c (.n 0x228e750918680c (.n 0x228e7471642c0c (.n 0x228e7451642c0c (.n 0x228e736918680c .e .e) .e) (.n 0x228e74c1186816 (.n 0x228e74a1186816 .e .e) .e)) (.n 0x228e75f1182c0c (.n 0x228e75d9182c0c (.n 0x228e752918680c .e .e) .e) (.n 0x228e7658d02c0c .e .e))) (.n 0x228e9369648c0c (.n 0x228e9369642c0c (.n 0x228e936918682c (.n 0x228e9331645816 .e .e) .e) (.n 0x228e936964680c (.n 0x228e9369644a0c .e .e) .e)) (.n 0x228e9409642c0c (.n 0x228e93b9642c0c (.n 0x228e936998b20c .e .e) .e) (.n 0x228e9471b4b20c .e .e)))) (.n 0x228ee33118682c (.n 0x228ed45118680c (.n 0x228ed230d04a0c (.n 0x228ed230d02c0c (.n 0x228eb52918680c .e .e) .e) (.n 0x228ed36918680c (.n 0x228ed33118680c .e .e) .e)) (.n 0x228ed73918680c (.n 0x228ed50918680c (.n 0x228ed47118680c .e .e) .e) (.n 0x228ee33118680c .e .e))) (.n 0x228ee369642c0c (.n 0x228ee36918680c (.n 0x228ee331648c0c (.n 0x228ee331642c0c .e .e) .e) (.n 0x228ee36918682c .e .e)) (.n 0x228ee369648c0c (.n 0x228ee36964680c (.n 0x228ee369644a0c .e .e) .e) (.n 0x228ee36998b20c .e .e))))))
private def dead_5_c14 : BST :=
  (.n 0x228fe511988c34 (.n 0x228f85f1b4b20c (.n 0x228f3331642c0c (.n 0x228ee5f1988c0c (.n 0x228ee41918680c (.n 0x228ee40918680c (.n 0x228ee3d918680c .e .e) .e) (.n 0x228ee4c1988c34 (.n 0x228ee471b4b20c .e .e) .e)) (.n 0x228f2230d02c0c (.n 0x228f1331182c0c (.n 0x228f0331182c0c .e .e) .e) (.n 0x228f25f1182c0c .e .e))) (.n 0x228f84a1b48c34 (.n 0x228f8451b4b20c (.n 0x228f636918680c (.n 0x228f336918680c .e .e) .e) (.n 0x228f84a198b216 (.n 0x228f8471b4b22c .e .e) .e)) (.n 0x228f8529b4b20c (.n 0x228f850998b20c (.n 0x228f84c1b4b20c .e .e) .e) (.n 0x228f85d9b48c0c .e .e)))) (.n 0x228fe451b48c34 (.n 0x228f8749b4b20c (.n 0x228f86d1982c0c (.n 0x228f8669b4b20c (.n 0x228f8659b4680c .e .e) .e) (.n 0x228f8739642c0c (.n 0x228f86d9b4b20c .e .e) .e)) (.n 0x228fa471b4b20c (.n 0x228f8771b4b20c (.n 0x228f876918680c .e .e) .e) (.n 0x228fe45198b216 .e .e))) (.n 0x228fe471b4b225 (.n 0x228fe471b4b20c (.n 0x228fe459b48c34 (.n 0x228fe45998b216 .e .e) .e) (.n 0x228fe471b4b216 .e .e)) (.n 0x228fe471b4cc59 (.n 0x228fe471b4b246 (.n 0x228fe471b4b234 .e .e) .e) (.n 0x228fe509988c34 .e .e))))) (.n 0x228ff5f1988c16 (.n 0x228fe66998b216 (.n 0x228fe5f198b216 (.n 0x228fe529b48c34 (.n 0x228fe52998b246 (.n 0x228fe52998b216 .e .e) .e) (.n 0x228fe5e1988c16 (.n 0x228fe5d9988c16 .e .e) .e)) (.n 0x228fe5f294cc46 (.n 0x228fe5f1b4cc46 (.n 0x228fe5f1b48c34 .e .e) .e) (.n 0x228fe659986816 .e .e))) (.n 0x228fe749b48c34 (.n 0x228fe6d998b216 (.n 0x228fe6d9988c16 (.n 0x228fe669b48c34 .e .e) .e) (.n 0x228fe74998b216 (.n 0x228fe739186816 .e .e) .e)) (.n 0x228fe7c238da59 (.n 0x228fe771b48c34 (.n 0x228fe771988c34 .e .e) .e) (.n 0x228ff529988c34 .e .e)))) (.n 0x2290a4c1b48c34 (.n 0x229026d9982c0c (.n 0x229024c198b216 (.n 0x22902471b4b20c (.n 0x22901330d02c0c .e .e) .e) (.n 0x22902669b4680c (.n 0x2290252998b20c .e .e) .e)) (.n 0x22909230d02c0c (.n 0x2290552998b20c (.n 0x22905471b4b20c .e .e) .e) (.n 0x2290a471b4b20c .e .e))) (.n 0x2290c36918680c (.n 0x2290a77118680c (.n 0x2290a749642c0c (.n 0x2290a5f1b48c0c .e .e) .e) (.n 0x2290c331642c0c .e .e)) (.n 0x2290f36918680c (.n 0x2290e77118680c (.n 0x2290e471b4b20c .e .e) .e) (.n 0x22b14471b4b20c .e .e))))))
private def dead_5_c15 : BST :=
  (.n 0x234cb330d05816 (.n 0x2348e45198b216 (.n 0x2348a331644a16 (.n 0x22ea533118680c (.n 0x22cbe331182c0c (.n 0x22ca533118680c (.n 0x22c8e36918680c .e .e) .e) (.n 0x22e8e36918680c (.n 0x22e8e331642c0c .e .e) .e)) (.n 0x2348a331186816 (.n 0x2328e331186816 (.n 0x22ebe331182c0c .e .e) .e) (.n 0x2348a331642c0c .e .e))) (.n 0x2348a369186825 (.n 0x2348a331648c16 (.n 0x2348a331646816 (.n 0x2348a331645816 .e .e) .e) (.n 0x2348a369186816 (.n 0x2348a36918680c .e .e) .e)) (.n 0x2348c331186816 (.n 0x2348a369988c34 (.n 0x2348a36918682c .e .e) .e) (.n 0x2348d331186816 .e .e)))) (.n 0x234bb331182c0c (.n 0x234a133118682c (.n 0x234a133118680c (.n 0x2349b331186816 (.n 0x2348e451b48c34 .e .e) .e) (.n 0x234a1331186825 (.n 0x234a1331186816 .e .e) .e)) (.n 0x234a54d9988c34 (.n 0x234a1471988c34 (.n 0x234a1451988c34 .e .e) .e) (.n 0x234ad331186816 .e .e))) (.n 0x234bb471988c16 (.n 0x234bb331186816 (.n 0x234bb331185816 (.n 0x234bb331184a16 .e .e) .e) (.n 0x234bb451988c16 .e .e)) (.n 0x234cb330d02c0c (.n 0x234c7331186816 (.n 0x234be569988c16 .e .e) .e) (.n 0x234cb330d04a16 .e .e))))) (.n 0x234f8471b4b246 (.n 0x234f845198b216 (.n 0x234e7230d04a16 (.n 0x234cb471986816 (.n 0x234cb451986816 (.n 0x234cb331186816 .e .e) .e) (.n 0x234e7230d02c0c (.n 0x234df331186816 .e .e) .e)) (.n 0x234e7451186816 (.n 0x234e7331186816 (.n 0x234e7230d05816 .e .e) .e) (.n 0x234e7471186816 .e .e))) (.n 0x234f8471b4b20c (.n 0x234f8459b48c34 (.n 0x234f845998b216 (.n 0x234f8451b48c34 .e .e) .e) (.n 0x234f8471b48c34 (.n 0x234f847198b216 .e .e) .e)) (.n 0x234f8471b4b22c (.n 0x234f8471b4b225 (.n 0x234f8471b4b216 .e .e) .e) (.n 0x234f8471b4b234 .e .e)))) (.n 0x234f866998b216 (.n 0x234f8529b48c34 (.n 0x234f84c1b48c34 (.n 0x234f84c198b216 (.n 0x234f8471b4cc59 .e .e) .e) (.n 0x234f852998b216 (.n 0x234f8509988c34 .e .e) .e)) (.n 0x234f85f1b48c34 (.n 0x234f85f198b216 (.n 0x234f85d9988c16 .e .e) .e) (.n 0x234f8659986816 .e .e))) (.n 0x234f8749b48c34 (.n 0x234f8739186816 (.n 0x234f86d998b216 (.n 0x234f8669b48c34 .e .e) .e) (.n 0x234f874998b216 .e .e)) (.n 0x234fe451b48c34 (.n 0x234fe45198b216 (.n 0x234f8771b48c34 .e .e) .e) (.n 0x234fe509988c34 .e .e))))))
private def dead_5_c16 : BST :=
  (.n 0x235146d998b216 (.n 0x23514471b4b225 (.n 0x2350a471b48c34 (.n 0x23502669986816 (.n 0x234fe7c238da59 (.n 0x234fe739186816 (.n 0x234fe659986816 .e .e) .e) (.n 0x23502471b48c34 (.n 0x2350247198b216 .e .e) .e)) (.n 0x23505529988c34 (.n 0x23505471b48c34 (.n 0x2350547198b216 .e .e) .e) (.n 0x2350a47198b216 .e .e))) (.n 0x23514459b48c34 (.n 0x2351445198b216 (.n 0x2350e471b48c34 (.n 0x2350a749186816 .e .e) .e) (.n 0x2351445998b216 (.n 0x23514451b48c34 .e .e) .e)) (.n 0x23514471b4b20c (.n 0x23514471b48c34 (.n 0x2351447198b216 .e .e) .e) (.n 0x23514471b4b216 .e .e)))) (.n 0x235145e1988c16 (.n 0x23514529988c34 (.n 0x23514471b4cc59 (.n 0x23514471b4b246 (.n 0x23514471b4b234 .e .e) .e) (.n 0x23514511988c34 (.n 0x23514509988c34 .e .e) .e)) (.n 0x23514529b48c34 (.n 0x2351452998b246 (.n 0x2351452998b216 .e .e) .e) (.n 0x235145d9988c16 .e .e))) (.n 0x235145f294cc46 (.n 0x235145f1b48c34 (.n 0x235145f198b216 (.n 0x235145f1988c16 .e .e) .e) (.n 0x235145f1b4cc46 .e .e)) (.n 0x23514669b48c34 (.n 0x2351466998b216 (.n 0x23514659986816 .e .e) .e) (.n 0x235146d9988c16 .e .e))))) (.n 0x23f14669b4680c (.n 0x2388e36918680c (.n 0x235147c238da59 (.n 0x23514749b48c34 (.n 0x2351474998b216 (.n 0x23514739186816 .e .e) .e) (.n 0x23514771b48c34 (.n 0x23514771988c34 .e .e) .e)) (.n 0x2388e33130680c (.n 0x237145f1988c16 (.n 0x23714529988c34 .e .e) .e) (.n 0x2388e331642c0c .e .e))) (.n 0x23b1a471b48c34 (.n 0x23b14471b4b20c (.n 0x238be331182c0c (.n 0x238a533118680c .e .e) .e) (.n 0x23b1a47198b216 (.n 0x23b1452998b20c .e .e) .e)) (.n 0x23f14471b4b20c (.n 0x23b1a5f1988c16 (.n 0x23b1a529988c34 .e .e) .e) (.n 0x23f1452998b20c .e .e)))) (.n 0x24114471b4b20c (.n 0x23f1a669986816 (.n 0x23f1a471b48c34 (.n 0x23f1a47198b216 (.n 0x23f146d9982c0c .e .e) .e) (.n 0x23f1a5f1988c16 (.n 0x23f1a529988c34 .e .e) .e)) (.n 0x240fe471b4b225 (.n 0x240f85f1b48c2c (.n 0x240f8471b4b22c .e .e) .e) (.n 0x240fe5f1b48c25 .e .e))) (.n 0x246f8330942c0c (.n 0x2411a471b48c34 (.n 0x2411a47198b216 (.n 0x241145f1b48c0c .e .e) .e) (.n 0x2411a5f1988c16 .e .e)) (.n 0x248f86d9b44a0c (.n 0x248f86d9985816 (.n 0x248f8471b4b22c .e .e) .e) (.n 0x248fe471b4b225 .e .e))))))
private def dead_5_c17 : BST :=
  (.n 0x24f1a5f1988c16 (.n 0x24c8e3a1182c0c (.n 0x24af8369644a0c (.n 0x2491a47198b216 (.n 0x249146d9982c0c (.n 0x24914471b4b20c .e .e) .e) (.n 0x24af8331645816 .e .e)) (.n 0x24c8e331642c0c (.n 0x24b14331642c0c .e .e) (.n 0x24c8e36918680c .e .e))) (.n 0x24f145f1b48c0c (.n 0x24cbe331182c0c (.n 0x24ca533118680c .e .e) (.n 0x24f14471b4b20c .e .e)) (.n 0x24f1a471b48c34 (.n 0x24f1a47198b216 .e .e) (.n 0x24f1a529988c34 .e .e)))) (.n 0x2531a749186816 (.n 0x2531a47198b216 (.n 0x25314749642c0c (.n 0x253145f1b48c0c (.n 0x25314471b4b20c .e .e) .e) (.n 0x2531477118680c .e .e)) (.n 0x2531a529988c34 (.n 0x2531a471b48c34 .e .e) (.n 0x2531a5f1988c16 .e .e))) (.n 0x25d14471b4b20c (.n 0x259146d9982c0c (.n 0x25914471b4b20c .e .e) (.n 0x2591a47198b216 .e .e)) (.n 0x25d1a471b48c34 (.n 0x25d1477118680c .e .e) (.n 0x25ef8369644a0c .e .e)))))
private def dead_5 : BST :=
  (.n 0x2288a331645816 (.n 0x1f0da5d9b44a0c (.n 0x1f09d36918682c (.n 0x1f08e371644a0c (.n 0x1f08e331705e0c dead_5_c0 dead_5_c1) dead_5_c2) (.n 0x1f0be361184a0c dead_5_c3 dead_5_c4)) (.n 0x1fcbb369988c25 (.n 0x1f0ed658d04a0c dead_5_c5 dead_5_c6) (.n 0x2008e36918682c dead_5_c7 dead_5_c8))) (.n 0x228ee3b918680c (.n 0x228be3311c2c0c (.n 0x228a5331186e0c (.n 0x2288e369647a0c dead_5_c9 dead_5_c10) dead_5_c11) (.n 0x228d55f1982c0c dead_5_c12 dead_5_c13)) (.n 0x234fe5d9988c16 (.n 0x22c8e331642c0c dead_5_c14 dead_5_c15) (.n 0x248fe6d9984a16 dead_5_c16 dead_5_c17))))
private def dead_6_c0 : BST :=
  (.n 0x1fc8a331644a16 (.n 0x1f0bb331185816 (.n 0x1f08e36998b22c (.n 0x1f08e36964580c (.n 0x1f08a331645816 (.n 0x114471b4b20c (.n 0xf8471b4b22c .e .e) .e) (.n 0x1f08a369644a0c (.n 0x1f08a36918682c .e .e) .e)) (.n 0x1f08e36964682c (.n 0x1f08e369645825 (.n 0x1f08e369645816 .e .e) .e) (.n 0x1f08e369648c2c .e .e))) (.n 0x1f0a133118682c (.n 0x1f098331645816 (.n 0x1f094369186825 (.n 0x1f094331644a16 .e .e) .e) (.n 0x1f098369644a0c (.n 0x1f09836918682c .e .e) .e)) (.n 0x1f0a536918682c (.n 0x1f0a5331645816 (.n 0x1f0a1331644a0c .e .e) .e) (.n 0x1f0a5369644a0c .e .e)))) (.n 0x1f0db331645816 (.n 0x1f0cb368d04a0c (.n 0x1f0be36918682c (.n 0x1f0be331645816 (.n 0x1f0bb369184a0c .e .e) .e) (.n 0x1f0cb330d05816 (.n 0x1f0be369644a0c .e .e) .e)) (.n 0x1f0cd369644a0c (.n 0x1f0cd36918682c (.n 0x1f0cd331645816 .e .e) .e) (.n 0x1f0da330942c0c .e .e))) (.n 0x1f0e936918682c (.n 0x1f0e72c8942c0c (.n 0x1f0e7230d05816 (.n 0x1f0db369644a0c .e .e) .e) (.n 0x1f0e9331645816 .e .e)) (.n 0x1f0ee36918682c (.n 0x1f0ed230d04a0c (.n 0x1f0e9369644a0c .e .e) .e) (.n 0x1f0ee369644a0c .e .e))))) (.n 0x228bb331182c0c (.n 0x2288e369642c0c (.n 0x1fcf8471b4b225 (.n 0x1fcbb331184a16 (.n 0x1fca1331186825 (.n 0x1fc8a369186825 .e .e) .e) (.n 0x1fce7230d04a16 (.n 0x1fccb330d04a16 .e .e) .e)) (.n 0x2288e331645816 (.n 0x2288a36918680c (.n 0x2288a331642c0c .e .e) .e) (.n 0x2288e36918682c .e .e))) (.n 0x228a533118682c (.n 0x2288e369648c0c (.n 0x2288e36964680c (.n 0x2288e369644a0c .e .e) .e) (.n 0x228a133118680c (.n 0x2288e36998b20c .e .e) .e)) (.n 0x228a536918680c (.n 0x228a5331648c0c (.n 0x228a5331642c0c .e .e) .e) (.n 0x228a54c1988c34 .e .e)))) (.n 0x228db331642c0c (.n 0x228be529988c0c (.n 0x228be36918680c (.n 0x228be331642c0c (.n 0x228be331185816 .e .e) .e) (.n 0x228be4c1988c16 (.n 0x228be369988c0c .e .e) .e)) (.n 0x228cd36918680c (.n 0x228cd331642c0c (.n 0x228cb330d02c0c .e .e) .e) (.n 0x228db331182c0c .e .e))) (.n 0x228ee36918680c (.n 0x228e936918680c (.n 0x228e9331642c0c (.n 0x228e7230d02c0c .e .e) .e) (.n 0x228ee33118680c .e .e)) (.n 0x228fe471b48c34 (.n 0x228fe47198b216 (.n 0x228f8471b4b20c .e .e) .e) (.n 0x228fe529988c34 .e .e))))))
private def dead_6_c1 : BST :=
  (.n 0x3e11c66230d06216 (.n 0x3e1146d33118682c (.n 0x3e114662c8b02c0c (.n 0x23514529988c34 (.n 0x234f8471b48c34 (.n 0x234f847198b216 (.n 0x2348a331186816 .e .e) .e) (.n 0x23514471b48c34 (.n 0x2351447198b216 .e .e) .e)) (.n 0x3e11466230d05816 (.n 0x3dccc461a0942c0c (.n 0x235145f1988c16 .e .e) .e) (.n 0x3e114662c8942c0c .e .e))) (.n 0x3e1146d230d05816 (.n 0x3e114662c9185816 (.n 0x3e114662c8d05816 (.n 0x3e114662c8b04a16 .e .e) .e) (.n 0x3e1146d230d0580c (.n 0x3e1146d230d04a0c .e .e) .e)) (.n 0x3e1146d2c8d04a0c (.n 0x3e1146d2c8942c0c (.n 0x3e1146d230d05825 .e .e) .e) (.n 0x3e1146d2c9184a0c .e .e)))) (.n 0x3e11c66230cc5816 (.n 0x3e118662c8942c0c (.n 0x3e116662c8942c0c (.n 0x3e11666230d05816 (.n 0x3e1146d331644a0c .e .e) .e) (.n 0x3e11866230d05816 (.n 0x3e1166d230d04a0c .e .e) .e)) (.n 0x3e11a662c8942c0c (.n 0x3e11a66230d05816 (.n 0x3e1186d230d04a0c .e .e) .e) (.n 0x3e11a6d230d04a0c .e .e))) (.n 0x3e11c66230d05818 (.n 0x3e11c66230d05815 (.n 0x3e11c66230d05616 (.n 0x3e11c66230d05416 .e .e) .e) (.n 0x3e11c66230d05816 .e .e)) (.n 0x3e11c66230d05820 (.n 0x3e11c66230d0581a (.n 0x3e11c66230d05819 .e .e) .e) (.n 0x3e11c66230d05a2c .e .e))))) (.n 0x3e11c662c0942c0c (.n 0x3e11c66248d04a19 (.n 0x3e11c66230ec5e0c (.n 0x3e11c66230e05816 (.n 0x3e11c66230dc5816 (.n 0x3e11c66230d85816 .e .e) .e) (.n 0x3e11c66230ec5816 (.n 0x3e11c66230e85816 .e .e) .e)) (.n 0x3e11c66238d05816 (.n 0x3e11c66230fc6816 (.n 0x3e11c66230f45a0c .e .e) .e) (.n 0x3e11c66240d05816 .e .e))) (.n 0x3e11c66260d05c0c (.n 0x3e11c66258d05e0c (.n 0x3e11c66258d05816 (.n 0x3e11c6625118682c .e .e) .e) (.n 0x3e11c66260d05810 (.n 0x3e11c66260d04a11 .e .e) .e)) (.n 0x3e11c66299186816 (.n 0x3e11c66288d05816 (.n 0x3e11c66270d05816 .e .e) .e) (.n 0x3e11c662b9185816 .e .e)))) (.n 0x3e11c662c894340c (.n 0x3e11c662c8942c0f (.n 0x3e11c662c8942c0b (.n 0x3e11c662c8942a0c (.n 0x3e11c662c8902c0c .e .e) .e) (.n 0x3e11c662c8942c0d (.n 0x3e11c662c8942c0c .e .e) .e)) (.n 0x3e11c662c8942e0c (.n 0x3e11c662c8942c14 (.n 0x3e11c662c8942c11 .e .e) .e) (.n 0x3e11c662c894320c .e .e))) (.n 0x3e11c662c89c2c0c (.n 0x3e11c662c8944616 (.n 0x3e11c662c894400c (.n 0x3e11c662c8943a16 .e .e) .e) (.n 0x3e11c662c8982c0c .e .e)) (.n 0x3e11c662c8b02c02 (.n 0x3e11c662c8b02c01 (.n 0x3e11c662c8a02c0c .e .e) .e) (.n 0x3e11c662c8b02c03 .e .e))))))
private def dead_6_c2 : BST :=
  (.n 0x3e11c68230d05816 (.n 0x3e11c662c9045816 (.n 0x3e11c662c8b04216 (.n 0x3e11c662c8b02c0a (.n 0x3e11c662c8b02c07 (.n 0x3e11c662c8b02c06 (.n 0x3e11c662c8b02c05 .e .e) .e) (.n 0x3e11c662c8b02c09 (.n 0x3e11c662c8b02c08 .e .e) .e)) (.n 0x3e11c662c8b03616 (.n 0x3e11c662c8b02c12 (.n 0x3e11c662c8b02c10 .e .e) .e) (.n 0x3e11c662c8b03816 .e .e))) (.n 0x3e11c662c8c85816 (.n 0x3e11c662c8b82c0c (.n 0x3e11c662c8b44a0c (.n 0x3e11c662c8b04416 .e .e) .e) (.n 0x3e11c662c8bc5816 (.n 0x3e11c662c8bc240c .e .e) .e)) (.n 0x3e11c662c8f45816 (.n 0x3e11c662c8f02c0c (.n 0x3e11c662c8e45816 .e .e) .e) (.n 0x3e11c662c9005816 .e .e)))) (.n 0x3e11c662e0942c0c (.n 0x3e11c662c9482c0c (.n 0x3e11c662c9245816 (.n 0x3e11c662c9144a16 (.n 0x3e11c662c9105816 .e .e) .e) (.n 0x3e11c662c9305816 (.n 0x3e11c662c9284a0c .e .e) .e)) (.n 0x3e11c662d0942c0c (.n 0x3e11c662c9585816 (.n 0x3e11c662c9545816 .e .e) .e) (.n 0x3e11c662d9645816 .e .e))) (.n 0x3e11c66311644a16 (.n 0x3e11c66301645816 (.n 0x3e11c662f1645816 (.n 0x3e11c662e9645816 .e .e) .e) (.n 0x3e11c66309645816 .e .e)) (.n 0x3e11c67230d05816 (.n 0x3e11c66329644a0c (.n 0x3e11c6632918682c .e .e) .e) (.n 0x3e11c672c8942c0c .e .e))))) (.n 0x3e11c6d230d04c0c (.n 0x3e11c6c230d04a0c (.n 0x3e11c69331645816 (.n 0x3e11c69230e04a16 (.n 0x3e11c682c8942c0c (.n 0x3e11c68248d04a16 .e .e) .e) (.n 0x3e11c692c8942c0a (.n 0x3e11c69240d04a16 .e .e) .e)) (.n 0x3e11c6b230d05816 (.n 0x3e11c6a2c8942c0c (.n 0x3e11c6a230d05816 .e .e) .e) (.n 0x3e11c6b2c8942c0c .e .e))) (.n 0x3e11c6d230d04a0f (.n 0x3e11c6d230d04a0b (.n 0x3e11c6d230d0480c (.n 0x3e11c6d230cc4a0c .e .e) .e) (.n 0x3e11c6d230d04a0e (.n 0x3e11c6d230d04a0c .e .e) .e)) (.n 0x3e11c6d230d04a1d (.n 0x3e11c6d230d04a14 (.n 0x3e11c6d230d04a11 .e .e) .e) (.n 0x3e11c6d230d04a23 .e .e)))) (.n 0x3e11c6d230d05809 (.n 0x3e11c6d230d05804 (.n 0x3e11c6d230d05801 (.n 0x3e11c6d230d0500c (.n 0x3e11c6d230d04e0c .e .e) .e) (.n 0x3e11c6d230d05803 (.n 0x3e11c6d230d05802 .e .e) .e)) (.n 0x3e11c6d230d05807 (.n 0x3e11c6d230d05806 (.n 0x3e11c6d230d05805 .e .e) .e) (.n 0x3e11c6d230d05808 .e .e))) (.n 0x3e11c6d230d0581b (.n 0x3e11c6d230d05812 (.n 0x3e11c6d230d05810 (.n 0x3e11c6d230d0580a .e .e) .e) (.n 0x3e11c6d230d05813 .e .e)) (.n 0x3e11c6d230d05c0c (.n 0x3e11c6d230d05821 (.n 0x3e11c6d230d0581c .e .e) .e) (.n 0x3e11c6d230d05e2c .e .e))))))
private def dead_6_c3 : BST :=
  (.n 0x3e11c6d2c8b04a0c (.n 0x3e11c6d29118680c (.n 0x3e11c6d23104682c (.n 0x3e11c6d230ec4a0c (.n 0x3e11c6d230e04a0c (.n 0x3e11c6d230dc4a0c (.n 0x3e11c6d230d44a0c .e .e) .e) (.n 0x3e11c6d230e84a0c (.n 0x3e11c6d230e4682c .e .e) .e)) (.n 0x3e11c6d230f4682c (.n 0x3e11c6d230f4420c (.n 0x3e11c6d230f0680c .e .e) .e) (.n 0x3e11c6d23100682c .e .e))) (.n 0x3e11c6d24918682c (.n 0x3e11c6d238d04a0c (.n 0x3e11c6d231146825 (.n 0x3e11c6d23110682c .e .e) .e) (.n 0x3e11c6d248d04a09 (.n 0x3e11c6d240d04a0c .e .e) .e)) (.n 0x3e11c6d270d04a0c (.n 0x3e11c6d26118682c (.n 0x3e11c6d258d04a0c .e .e) .e) (.n 0x3e11c6d288d04a0c .e .e)))) (.n 0x3e11c6d2c8941808 (.n 0x3e11c6d2c8941803 (.n 0x3e11c6d2b9184a0c (.n 0x3e11c6d2b118682c (.n 0x3e11c6d2a918682c .e .e) .e) (.n 0x3e11c6d2c8941802 (.n 0x3e11c6d2c8941801 .e .e) .e)) (.n 0x3e11c6d2c8941806 (.n 0x3e11c6d2c8941805 (.n 0x3e11c6d2c8941804 .e .e) .e) (.n 0x3e11c6d2c8941807 .e .e))) (.n 0x3e11c6d2c894360c (.n 0x3e11c6d2c894200c (.n 0x3e11c6d2c894180a (.n 0x3e11c6d2c8941809 .e .e) .e) (.n 0x3e11c6d2c894240c .e .e)) (.n 0x3e11c6d2c894420c (.n 0x3e11c6d2c8943c0c (.n 0x3e11c6d2c894380c .e .e) .e) (.n 0x3e11c6d2c8b02c0c .e .e))))) (.n 0x3e11c6d311186825 (.n 0x3e11c6d2c9185816 (.n 0x3e11c6d2c8e44a0c (.n 0x3e11c6d2c8d0580c (.n 0x3e11c6d2c8bc4a0c (.n 0x3e11c6d2c8b04a16 .e .e) .e) (.n 0x3e11c6d2c8d05825 (.n 0x3e11c6d2c8d05816 .e .e) .e)) (.n 0x3e11c6d2c9104a0c (.n 0x3e11c6d2c9044a0c (.n 0x3e11c6d2c8f44a0c .e .e) .e) (.n 0x3e11c6d2c918580c .e .e))) (.n 0x3e11c6d2d9644a0c (.n 0x3e11c6d2c9244a0c (.n 0x3e11c6d2c918682c (.n 0x3e11c6d2c9185825 .e .e) .e) (.n 0x3e11c6d2c9544a0c (.n 0x3e11c6d2c9304a0c .e .e) .e)) (.n 0x3e11c6d30918682c (.n 0x3e11c6d2f1644a0c (.n 0x3e11c6d2e9644a0c .e .e) .e) (.n 0x3e11c6d309644a0c .e .e)))) (.n 0x3e11c70331642c0c (.n 0x3e11c6d34918682c (.n 0x3e11c6d331645825 (.n 0x3e11c6d331645816 (.n 0x3e11c6d33164580c .e .e) .e) (.n 0x3e11c6d331648c2c (.n 0x3e11c6d33164682c .e .e) .e)) (.n 0x3e11c6f36918682c (.n 0x3e11c6e230d04a0c (.n 0x3e11c6d349644a0c .e .e) .e) (.n 0x3e11c6f369644a0c .e .e))) (.n 0x3e11c73230d05816 (.n 0x3e11c72331185816 (.n 0x3e11c71331186816 (.n 0x3e11c7036918680c .e .e) .e) (.n 0x3e11c72369184a0c .e .e)) (.n 0x3e11c74230943a16 (.n 0x3e11c732c8942c0c (.n 0x3e11c73230f42c0c .e .e) .e) (.n 0x3e11c74230b03816 .e .e))))))
private def dead_6_c4 : BST :=
  (.n 0x3e1246d230d04a0c (.n 0x3e11c82230d04a0c (.n 0x3e11c7a369644a0c (.n 0x3e11c77369644a0c (.n 0x3e11c74369644a0c (.n 0x3e11c7436918682c (.n 0x3e11c74331645816 .e .e) .e) (.n 0x3e11c7736918682c (.n 0x3e11c77331645816 .e .e) .e)) (.n 0x3e11c79230d04a0c (.n 0x3e11c7836918682c (.n 0x3e11c78331645816 .e .e) .e) (.n 0x3e11c7a36918682c .e .e))) (.n 0x3e11c80230d05816 (.n 0x3e11c7d36918682c (.n 0x3e11c7b369644a0c (.n 0x3e11c7b36918682c .e .e) .e) (.n 0x3e11c7e368d04a0c (.n 0x3e11c7e330d05816 .e .e) .e)) (.n 0x3e11c8136918682c (.n 0x3e11c81331645816 (.n 0x3e11c802c8942c0c .e .e) .e) (.n 0x3e11c81369644a0c .e .e)))) (.n 0x3e11e662c8942c0c (.n 0x3e11c89369644a0c (.n 0x3e11c85330942c0c (.n 0x3e11c83369644a0c (.n 0x3e11c8336918682c .e .e) .e) (.n 0x3e11c86369644a0c (.n 0x3e11c86331645816 .e .e) .e)) (.n 0x3e11c8a369644a0c (.n 0x3e11c8a36918682c (.n 0x3e11c8a331645816 .e .e) .e) (.n 0x3e11e66230d05816 .e .e))) (.n 0x3e12266230d05816 (.n 0x3e120662c8942c0c (.n 0x3e12066230d05816 (.n 0x3e11e6d230d04a0c .e .e) .e) (.n 0x3e1206d230d04a0c .e .e)) (.n 0x3e12466230d05816 (.n 0x3e1226d230d04a0c (.n 0x3e122662c8942c0c .e .e) .e) (.n 0x3e124662c8942c0c .e .e))))) (.n 0x3e13066230d04a16 (.n 0x3e1286d331186825 (.n 0x3e128662c8942c0c (.n 0x3e1266d230d04a0c (.n 0x3e126662c8942c0c (.n 0x3e12666230d05816 .e .e) .e) (.n 0x3e12866230d05816 (.n 0x3e12866230d04a16 .e .e) .e)) (.n 0x3e1286d230d04a0c (.n 0x3e128662c9184a16 (.n 0x3e128662c8d04a16 .e .e) .e) (.n 0x3e1286d230d04a16 .e .e))) (.n 0x3e12c66230d04a16 (.n 0x3e1288e331644a16 (.n 0x3e1288a369186825 (.n 0x3e1288a331644a16 .e .e) .e) (.n 0x3e12a66230d04a16 (.n 0x3e1288e369186825 .e .e) .e)) (.n 0x3e13066230d04816 (.n 0x3e13066230cc4a16 (.n 0x3e12e66230d04a16 .e .e) .e) (.n 0x3e13066230d04a15 .e .e)))) (.n 0x3e13066230d05e12 (.n 0x3e13066230d04c16 (.n 0x3e13066230d04a19 (.n 0x3e13066230d04a18 (.n 0x3e13066230d04a17 .e .e) .e) (.n 0x3e13066230d04a20 (.n 0x3e13066230d04a1a .e .e) .e)) (.n 0x3e13066230d05a25 (.n 0x3e13066230d05016 (.n 0x3e13066230d04e16 .e .e) .e) (.n 0x3e13066230d05c16 .e .e))) (.n 0x3e13066230e84a16 (.n 0x3e13066230dc4a16 (.n 0x3e13066230d84a16 (.n 0x3e13066230d44a16 .e .e) .e) (.n 0x3e13066230e04a16 .e .e)) (.n 0x3e13066230f44216 (.n 0x3e13066230f06816 (.n 0x3e13066230ec4a16 .e .e) .e) (.n 0x3e13066240d04a16 .e .e))))))
private def dead_6_c5 : BST :=
  (.n 0x3e1308e36918682c (.n 0x3e1306d230d05816 (.n 0x3e130662c9185816 (.n 0x3e130662c8942c09 (.n 0x3e13066288d04a16 (.n 0x3e13066270d04a16 (.n 0x3e13066258d04a16 .e .e) .e) (.n 0x3e130662b9184a16 (.n 0x3e13066291186816 .e .e) .e)) (.n 0x3e130662c8b04a16 (.n 0x3e130662c8b02c0c (.n 0x3e130662c8943616 .e .e) .e) (.n 0x3e130662c8d05816 .e .e))) (.n 0x3e13069331644a16 (.n 0x3e130662c9544a16 (.n 0x3e130662c9304a16 (.n 0x3e130662c9244a16 .e .e) .e) (.n 0x3e13068230d04a16 (.n 0x3e13066329186825 .e .e) .e)) (.n 0x3e1306d230d04a0a (.n 0x3e1306b230d04a16 (.n 0x3e1306a230d04a16 .e .e) .e) (.n 0x3e1306d230d0580c .e .e)))) (.n 0x3e13070331186816 (.n 0x3e1306d2c9184a0c (.n 0x3e1306d249186825 (.n 0x3e1306d230e46825 (.n 0x3e1306d230d05825 .e .e) .e) (.n 0x3e1306d2c8d04a0c (.n 0x3e1306d2c8942c0c .e .e) .e)) (.n 0x3e1306d331648c25 (.n 0x3e1306d331644a0c (.n 0x3e1306d33118682c .e .e) .e) (.n 0x3e1306d349186825 .e .e))) (.n 0x3e1307e330d04a16 (.n 0x3e13074369186825 (.n 0x3e13073230d04a16 (.n 0x3e13072331184a16 .e .e) .e) (.n 0x3e13077369186825 .e .e)) (.n 0x3e13081369186825 (.n 0x3e13081331644a16 (.n 0x3e13080230d04a16 .e .e) .e) (.n 0x3e1308e331645816 .e .e))))) (.n 0x3e14294331186825 (.n 0x3e14266230d0580c (.n 0x3e13866230d05816 (.n 0x3e132662c8942c0c (.n 0x3e13266230d05816 (.n 0x3e1308e369644a0c .e .e) .e) (.n 0x3e13466230d04a16 (.n 0x3e1326d230d04a0c .e .e) .e)) (.n 0x3e13e66230d04a16 (.n 0x3e1386d230d04a0c (.n 0x3e138662c8942c0c .e .e) .e) (.n 0x3e14266230d04a0c .e .e))) (.n 0x3e1426d230d04a0c (.n 0x3e142662c8942c0c (.n 0x3e14266230d05825 (.n 0x3e14266230d05816 .e .e) .e) (.n 0x3e142662c9184a0c (.n 0x3e142662c8d04a0c .e .e) .e)) (.n 0x3e1428e33118682c (.n 0x3e1428a331644a0c (.n 0x3e1428a33118682c .e .e) .e) (.n 0x3e1428e331644a0c .e .e)))) (.n 0x3e14a66230d04a0f (.n 0x3e14a66230d0480c (.n 0x3e14666230d04a0c (.n 0x3e14466230d04a0c (.n 0x3e14298331186825 .e .e) .e) (.n 0x3e14a66230cc4a0c (.n 0x3e14866230d04a0c .e .e) .e)) (.n 0x3e14a66230d04a0d (.n 0x3e14a66230d04a0c (.n 0x3e14a66230d04a0b .e .e) .e) (.n 0x3e14a66230d04a0e .e .e))) (.n 0x3e14a66230d04e0c (.n 0x3e14a66230d04a1d (.n 0x3e14a66230d04a14 (.n 0x3e14a66230d04a11 .e .e) .e) (.n 0x3e14a66230d04a23 .e .e)) (.n 0x3e14a66230d05c0c (.n 0x3e14a66230d05812 (.n 0x3e14a66230d0500c .e .e) .e) (.n 0x3e14a66230d05e2c .e .e))))))
private def dead_6_c6 : BST :=
  (.n 0x3e14a7033118680c (.n 0x3e14a662c8bc4a0c (.n 0x3e14a66258d04a0c (.n 0x3e14a66230f0680c (.n 0x3e14a66230e04a0c (.n 0x3e14a66230dc4a0c (.n 0x3e14a66230d84a0c .e .e) .e) (.n 0x3e14a66230ec4a0c (.n 0x3e14a66230e84a0c .e .e) .e)) (.n 0x3e14a66231146825 (.n 0x3e14a6623104682c (.n 0x3e14a66230f4682c .e .e) .e) (.n 0x3e14a66240d04a0c .e .e))) (.n 0x3e14a662b9184a0c (.n 0x3e14a66288d04a0c (.n 0x3e14a66270d04a0c (.n 0x3e14a6626118682c .e .e) .e) (.n 0x3e14a662a918682c (.n 0x3e14a6629118680c .e .e) .e)) (.n 0x3e14a662c8b02c0c (.n 0x3e14a662c894360c (.n 0x3e14a662c894200c .e .e) .e) (.n 0x3e14a662c8b04a16 .e .e)))) (.n 0x3e14a6a230d04a0c (.n 0x3e14a662c9544a0c (.n 0x3e14a662c9185825 (.n 0x3e14a662c9185816 (.n 0x3e14a662c8d05816 .e .e) .e) (.n 0x3e14a662c9304a0c (.n 0x3e14a662c9244a0c .e .e) .e)) (.n 0x3e14a68230d04a0c (.n 0x3e14a67230d04a0c (.n 0x3e14a66311186825 .e .e) .e) (.n 0x3e14a69230d04a0a .e .e))) (.n 0x3e14a6d2c8942c0c (.n 0x3e14a6d230d05816 (.n 0x3e14a6d230d0580c (.n 0x3e14a6b230d04a0c .e .e) .e) (.n 0x3e14a6d230d05825 .e .e)) (.n 0x3e14a6d33118682c (.n 0x3e14a6d2c9184a0c (.n 0x3e14a6d2c8d04a0c .e .e) .e) (.n 0x3e14a6d331644a0c .e .e))))) (.n 0x3e15866230d04a0c (.n 0x3e14a94331186825 (.n 0x3e14a80230d04a0c (.n 0x3e14a7423094380c (.n 0x3e14a73230d04a0c (.n 0x3e14a72331184a0c .e .e) .e) (.n 0x3e14a7e330d04a0c (.n 0x3e14a7733118682c .e .e) .e)) (.n 0x3e14a8e36918682c (.n 0x3e14a8e331645816 (.n 0x3e14a81331644a0c .e .e) .e) (.n 0x3e14a8e369644a0c .e .e))) (.n 0x3e1506d230d04a0c (.n 0x3e14e66230d04a0c (.n 0x3e14c66230d04a0c (.n 0x3e14a98331648c25 .e .e) .e) (.n 0x3e150662c8942c0c (.n 0x3e15066230d05816 .e .e) .e)) (.n 0x3e1526d230d04a0c (.n 0x3e152662c8942c0c (.n 0x3e15266230d05816 .e .e) .e) (.n 0x3e15466230d04a16 .e .e)))) (.n 0x3e164a133118680c (.n 0x3e1648a36918680c (.n 0x3e15c6d230d04a0c (.n 0x3e15c662c8942c0c (.n 0x3e15c66230d05816 .e .e) .e) (.n 0x3e1648a331642c0c (.n 0x3e16266230d04a16 .e .e) .e)) (.n 0x3e16494331186816 (.n 0x3e1648e36918680c (.n 0x3e1648e331642c0c .e .e) .e) (.n 0x3e16498331186816 .e .e))) (.n 0x3e1688a331186816 (.n 0x3e1668e36918682c (.n 0x3e1668e331645816 (.n 0x3e164a533118680c .e .e) .e) (.n 0x3e1668e369644a0c .e .e)) (.n 0x3e16a8e331645816 (.n 0x3e16894331186816 (.n 0x3e1688e331186816 .e .e) .e) (.n 0x3e16a8e36918682c .e .e))))))
private def dead_6_c7 : BST :=
  (.n 0x3e17c66230bc5816 (.n 0x3e17c66230902c0c (.n 0x3e1768a331185816 (.n 0x3e17666230d05816 (.n 0x3e17666230942c0c (.n 0x3e17466230942c0c (.n 0x3e16e66230d04a0c .e .e) .e) (.n 0x3e17666230b04a16 (.n 0x3e17666230b02c0c .e .e) .e)) (.n 0x3e1766d230d04a0c (.n 0x3e1766d230942c0c (.n 0x3e176662c8942c0c .e .e) .e) (.n 0x3e1766d331184a0c .e .e))) (.n 0x3e176a1331184a0c (.n 0x3e1768e369184a0c (.n 0x3e1768e331185816 (.n 0x3e1768a369184a0c .e .e) .e) (.n 0x3e17698331184a16 (.n 0x3e17694331184a16 .e .e) .e)) (.n 0x3e17866230942c0c (.n 0x3e176b2331182c0c (.n 0x3e176a5331184a0c .e .e) .e) (.n 0x3e17a66230942c0c .e .e)))) (.n 0x3e17c6623094320c (.n 0x3e17c66230942c0f (.n 0x3e17c66230942c0c (.n 0x3e17c66230942c0b (.n 0x3e17c66230942a0c .e .e) .e) (.n 0x3e17c66230942c0e (.n 0x3e17c66230942c0d .e .e) .e)) (.n 0x3e17c66230942e0c (.n 0x3e17c66230942c14 (.n 0x3e17c66230942c11 .e .e) .e) (.n 0x3e17c6623094300c .e .e))) (.n 0x3e17c662309c2c0c (.n 0x3e17c6623094400c (.n 0x3e17c66230943a16 (.n 0x3e17c6623094340c .e .e) .e) (.n 0x3e17c66230944616 .e .e)) (.n 0x3e17c66230b44a0c (.n 0x3e17c66230b04216 (.n 0x3e17c66230a02c0c .e .e) .e) (.n 0x3e17c66230b82c0c .e .e))))) (.n 0x3e17c6a230942c0c (.n 0x3e17c66270942c0c (.n 0x3e17c66240942c0c (.n 0x3e17c66231045816 (.n 0x3e17c66230f45816 (.n 0x3e17c66230f02c0c .e .e) .e) (.n 0x3e17c66238942c0c (.n 0x3e17c66231144a16 .e .e) .e)) (.n 0x3e17c66258942c0c (.n 0x3e17c66251184a0c (.n 0x3e17c66248942c09 .e .e) .e) (.n 0x3e17c6626094200c .e .e))) (.n 0x3e17c662c8d05816 (.n 0x3e17c662a9185816 (.n 0x3e17c66291182c0c (.n 0x3e17c66288942c0c .e .e) .e) (.n 0x3e17c662c8b04a16 (.n 0x3e17c662c8b02c0c .e .e) .e)) (.n 0x3e17c66329184a0c (.n 0x3e17c66311184a16 (.n 0x3e17c662c9185816 .e .e) .e) (.n 0x3e17c68230942c0c .e .e)))) (.n 0x3e17c6d331185825 (.n 0x3e17c6d230e44a0c (.n 0x3e17c6d230d0580c (.n 0x3e17c6d23094380c (.n 0x3e17c6b230942c0c .e .e) .e) (.n 0x3e17c6d230d05825 (.n 0x3e17c6d230d05816 .e .e) .e)) (.n 0x3e17c6d2c8d04a0c (.n 0x3e17c6d2c8942c0c (.n 0x3e17c6d230f44a0c .e .e) .e) (.n 0x3e17c6d2c9184a0c .e .e))) (.n 0x3e17c73230942c0c (.n 0x3e17c6d349184a0c (.n 0x3e17c6d331644a0c (.n 0x3e17c6d33118682c .e .e) .e) (.n 0x3e17c70331182c0c .e .e)) (.n 0x3e17c77331185816 (.n 0x3e17c74369184a0c (.n 0x3e17c74331185816 .e .e) .e) (.n 0x3e17c77369184a0c .e .e))))))
private def dead_6_c8 : BST :=
  (.n 0x3e19694330d04a16 (.n 0x3e18c6d230d04a0c (.n 0x3e17cb2331182c0c (.n 0x3e17c94331184a16 (.n 0x3e17c8e331645816 (.n 0x3e17c81369184a0c (.n 0x3e17c80230942c0c .e .e) .e) (.n 0x3e17c8e369644a0c (.n 0x3e17c8e36918682c .e .e) .e)) (.n 0x3e17ca5331185825 (.n 0x3e17ca1331184a0c (.n 0x3e17c98369988c25 .e .e) .e) (.n 0x3e17ca54c1988c25 .e .e))) (.n 0x3e1826d230d04a0c (.n 0x3e18066230942c0c (.n 0x3e17e66230942c0c (.n 0x3e17cb5331184a16 .e .e) .e) (.n 0x3e182662c8942c0c (.n 0x3e18266230d05816 .e .e) .e)) (.n 0x3e18c66230d05816 (.n 0x3e18866230942c0c (.n 0x3e18466230942c0c .e .e) .e) (.n 0x3e18c662c8942c0c .e .e)))) (.n 0x3e196661a0b04a16 (.n 0x3e1906d230d04a0c (.n 0x3e18e6d230d04a0c (.n 0x3e18e662c8942c0c (.n 0x3e18e66230d05816 .e .e) .e) (.n 0x3e190662c8942c0c (.n 0x3e19066230d05816 .e .e) .e)) (.n 0x3e196661a0942c0c (.n 0x3e19466230d04a16 (.n 0x3e19266230d04a16 .e .e) .e) (.n 0x3e196661a0b02c0c .e .e))) (.n 0x3e1966d330d04a0c (.n 0x3e1966d1a0942c0c (.n 0x3e196662c8942c0c (.n 0x3e19666230d05816 .e .e) .e) (.n 0x3e1966d230d04a0c .e .e)) (.n 0x3e1968e330d05816 (.n 0x3e1968a368d04a0c (.n 0x3e1968a330d05816 .e .e) .e) (.n 0x3e1968e368d04a0c .e .e))))) (.n 0x3e19a81330d05816 (.n 0x3e19a662c8d05816 (.n 0x3e196be330942c0c (.n 0x3e196a5330d04a0c (.n 0x3e196a1330d04a0c (.n 0x3e19698330d04a16 .e .e) .e) (.n 0x3e196bb330942c0c (.n 0x3e196b2330d02c0c .e .e) .e)) (.n 0x3e19a662c8b02c0c (.n 0x3e19a662a8d05816 (.n 0x3e198661a0942c0c .e .e) .e) (.n 0x3e19a662c8b04a16 .e .e))) (.n 0x3e19a6d2c8942c0c (.n 0x3e19a6d230d05816 (.n 0x3e19a6d230d0580c (.n 0x3e19a662c9185816 .e .e) .e) (.n 0x3e19a6d2a8d04a0c (.n 0x3e19a6d230d05825 .e .e) .e)) (.n 0x3e19a6d33118682c (.n 0x3e19a6d2c9184a0c (.n 0x3e19a6d2c8d04a0c .e .e) .e) (.n 0x3e19a6d331644a0c .e .e)))) (.n 0x3e1a4662c8942c0c (.n 0x3e19c662c8942c0c (.n 0x3e19a8e36918682c (.n 0x3e19a8e331645816 (.n 0x3e19a81368d04a0c .e .e) .e) (.n 0x3e19c66230d05816 (.n 0x3e19a8e369644a0c .e .e) .e)) (.n 0x3e1a066230d04a0c (.n 0x3e19e66230d04a0c (.n 0x3e19c6d230d04a0c .e .e) .e) (.n 0x3e1a466230d05816 .e .e))) (.n 0x3e1b466230942c0c (.n 0x3e1b066230942c0c (.n 0x3e1ae66230942c0c (.n 0x3e1a46d230d04a0c .e .e) .e) (.n 0x3e1b4661a0942c0c .e .e)) (.n 0x3e1b48e330942c0c (.n 0x3e1b48a330942c0c (.n 0x3e1b4662c8942c0c .e .e) .e) (.n 0x3e1b4bb330942c0c .e .e))))))
private def dead_6_c9 : BST :=
  (.n 0x3e1ce8a230d05816 (.n 0x3e1b6a5331184a0c (.n 0x3e1b66d230d04a0c (.n 0x3e1b6662c8b02c0c (.n 0x3e1b666230d05816 (.n 0x3e1b666230b04a16 (.n 0x3e1b666230942c0c .e .e) .e) (.n 0x3e1b6662c8942c0c (.n 0x3e1b6662a8942c0c .e .e) .e)) (.n 0x3e1b6662c9185816 (.n 0x3e1b6662c8d05816 (.n 0x3e1b6662c8b04a16 .e .e) .e) (.n 0x3e1b6662f0942c0c .e .e))) (.n 0x3e1b681330942c0c (.n 0x3e1b66d2c9184a0c (.n 0x3e1b66d2c8d04a0c (.n 0x3e1b66d2c8942c0c .e .e) .e) (.n 0x3e1b66d331644a0c (.n 0x3e1b66d331184a0c .e .e) .e)) (.n 0x3e1b68e369644a0c (.n 0x3e1b68e331645816 (.n 0x3e1b686330942c0c .e .e) .e) (.n 0x3e1b698331184a16 .e .e)))) (.n 0x3e1ca66230d04a0c (.n 0x3e1c066230d05816 (.n 0x3e1be66230d05816 (.n 0x3e1bc662c8942c0c (.n 0x3e1b8662c8942c0c .e .e) .e) (.n 0x3e1be6d230d04a0c (.n 0x3e1be662c8942c0c .e .e) .e)) (.n 0x3e1c266230d04a16 (.n 0x3e1c06d230d04a0c (.n 0x3e1c0662c8942c0c .e .e) .e) (.n 0x3e1c466230d04a16 .e .e))) (.n 0x3e1ce591a0942c0c (.n 0x3e1ce461a0b02c0c (.n 0x3e1ce461a0942c0c (.n 0x3e1cc66230d04a0c .e .e) .e) (.n 0x3e1ce461a0b04a16 .e .e)) (.n 0x3e1ce662c8942c0c (.n 0x3e1ce66230d05816 (.n 0x3e1ce59230942c0c .e .e) .e) (.n 0x3e1ce6d230d04a0c .e .e))))) (.n 0x3e1d26d2c9184a0c (.n 0x3e1cecb1a0942c0c (.n 0x3e1cea1230d04a0c (.n 0x3e1ce8e2c8942c0c (.n 0x3e1ce8e230d05816 (.n 0x3e1ce8a2c8942c0c .e .e) .e) (.n 0x3e1ce98230d04a16 (.n 0x3e1ce94230d04a16 .e .e) .e)) (.n 0x3e1cebb230942c0c (.n 0x3e1ceb2230d02c0c (.n 0x3e1cea5230d04a0c .e .e) .e) (.n 0x3e1cebe230942c0c .e .e))) (.n 0x3e1d26d230d0580c (.n 0x3e1d2662c8b04a16 (.n 0x3e1d2662c8b02c0c (.n 0x3e1d0461a0942c0c .e .e) .e) (.n 0x3e1d2662c9185816 (.n 0x3e1d2662c8d05816 .e .e) .e)) (.n 0x3e1d26d2c8942c0c (.n 0x3e1d26d230d05825 (.n 0x3e1d26d230d05816 .e .e) .e) (.n 0x3e1d26d2c8d04a0c .e .e)))) (.n 0x3e1d4662c8942c0c (.n 0x3e1d2812c8942c0c (.n 0x3e1d277230d05816 (.n 0x3e1d26d331644a0c (.n 0x3e1d26d33118682c .e .e) .e) (.n 0x3e1d281230d05816 (.n 0x3e1d2772c8942c0c .e .e) .e)) (.n 0x3e1d28e369644a0c (.n 0x3e1d28e36918682c (.n 0x3e1d28e331645816 .e .e) .e) (.n 0x3e1d466230d05816 .e .e))) (.n 0x3e1da8a230d04a0c (.n 0x3e1da66230d04a0c (.n 0x3e1da461a0942c0c (.n 0x3e1d46d230d04a0c .e .e) .e) (.n 0x3e1da6d230d04a0c .e .e)) (.n 0x3e1dae7230d04a0c (.n 0x3e1daa1230d04a0c (.n 0x3e1da8e230d04a0c .e .e) .e) (.n 0x3e1dc66230d04a0c .e .e))))))
private def dead_6_c10 : BST :=
  (.n 0x3ed3066230d04a16 (.n 0x3e1e066230942c0c (.n 0x3e1dc6d33118682c (.n 0x3e1dc6d230d05816 (.n 0x3e1dc662c9184a0c (.n 0x3e1dc662c8942c0c (.n 0x3e1dc66230d05825 .e .e) .e) (.n 0x3e1dc6d230d0580c (.n 0x3e1dc6d230d04a0c .e .e) .e)) (.n 0x3e1dc6d2c8d04a0c (.n 0x3e1dc6d2c8942c0c (.n 0x3e1dc6d230d05825 .e .e) .e) (.n 0x3e1dc6d2c9184a0c .e .e))) (.n 0x3e1dc8e36918682c (.n 0x3e1dc7b230d04a0c (.n 0x3e1dc77230d04a0c (.n 0x3e1dc6d331644a0c .e .e) .e) (.n 0x3e1dc83230d04a0c (.n 0x3e1dc81230d04a0c .e .e) .e)) (.n 0x3e1dcbe331184a0c (.n 0x3e1dc98331186825 (.n 0x3e1dc8e369644a0c .e .e) .e) (.n 0x3e1de6d230d04a0c .e .e)))) (.n 0x3e91466230d05816 (.n 0x3e51c66230d05816 (.n 0x3e1e6662c8942c0c (.n 0x3e1e666230d05816 (.n 0x3e1e266230942c0c .e .e) .e) (.n 0x3e1ec6d230d04a0c (.n 0x3e1e66d230d04a0c .e .e) .e)) (.n 0x3e54a66230d04a0c (.n 0x3e51c6d230d04a0c (.n 0x3e51c662c8942c0c .e .e) .e) (.n 0x3e57c66230942c0c .e .e))) (.n 0x3e9f08e369644a0c (.n 0x3e9f08e331645816 (.n 0x3e9ce461a0942c0c (.n 0x3e996661a0942c0c .e .e) .e) (.n 0x3e9f08e36918682c .e .e)) (.n 0x3ed1c662c8942c0c (.n 0x3ed1c66248d04a16 (.n 0x3ed1c66230d05816 .e .e) .e) (.n 0x3ed1c6d230d04a0c .e .e))))) (.n 0x3f91c8a369186825 (.n 0x3f91466230d04a16 (.n 0x3f11c6d230d04a0c (.n 0x3f11c66230d05816 (.n 0x3ed7c66230942c0c (.n 0x3ed4a66230d04a0c .e .e) .e) (.n 0x3f11c69230d04a16 (.n 0x3f11c662c8942c0c .e .e) .e)) (.n 0x3f17c66230942c0c (.n 0x3f14a66230d04a0c (.n 0x3f13066230d04a16 .e .e) .e) (.n 0x3f51c66230d04a16 .e .e))) (.n 0x3f9146d230d04a16 (.n 0x3f914662c8d04a16 (.n 0x3f914662c8942c0c (.n 0x3f91466230d05816 .e .e) .e) (.n 0x3f9146d230d04a0c (.n 0x3f914662c9184a16 .e .e) .e)) (.n 0x3f91a66230d04a16 (.n 0x3f91866230d04a16 (.n 0x3f9146d331186825 .e .e) .e) (.n 0x3f91c8a331644a16 .e .e)))) (.n 0x3f9768e331184a16 (.n 0x3f9648a331186816 (.n 0x3f9428a331186825 (.n 0x3f94266230d04a16 (.n 0x3f94266230d04a0c .e .e) .e) (.n 0x3f94a8a331186825 (.n 0x3f9428e331186825 .e .e) .e)) (.n 0x3f97666230d04a16 (.n 0x3f97666230942c0c (.n 0x3f9648e331186816 .e .e) .e) (.n 0x3f9768a331184a16 .e .e))) (.n 0x3f9968a330d04a16 (.n 0x3f996661a0942c0c (.n 0x3f98e66230d04a16 (.n 0x3f97c8a331184a16 .e .e) .e) (.n 0x3f99666230d04a16 .e .e)) (.n 0x3f9ce461a0942c0c (.n 0x3f9be66230d04a16 (.n 0x3f9968e330d04a16 .e .e) .e) (.n 0x3f9ce66230d04a16 .e .e))))))
private def dead_6_c11 : BST :=
  (.n 0x4013066230d04a16 (.n 0x3f9f0be331644a16 (.n 0x3f9f08e369648c25 (.n 0x3f9f08e331645816 (.n 0x3f9f08a369186825 (.n 0x3f9f08a331644a16 (.n 0x3f9ce8e230d04a16 .e .e) .e) (.n 0x3f9f08b369186825 (.n 0x3f9f08b331644a16 .e .e) .e)) (.n 0x3f9f08e369644a16 (.n 0x3f9f08e369644a0c (.n 0x3f9f08e36918682c .e .e) .e) (.n 0x3f9f08e369646825 .e .e))) (.n 0x3f9f0a5331644a16 (.n 0x3f9f098369186825 (.n 0x3f9f098331644a16 (.n 0x3f9f08e36998b225 .e .e) .e) (.n 0x3f9f0a2331186825 (.n 0x3f9f0a1331186825 .e .e) .e)) (.n 0x3f9f0bb331184a16 (.n 0x3f9f0a5369186825 (.n 0x3f9f0a5331648c25 .e .e) .e) (.n 0x3f9f0bc331184a16 .e .e)))) (.n 0x3f9f0e9369186825 (.n 0x3f9f0cd369186825 (.n 0x3f9f0be529988c25 (.n 0x3f9f0be369988c25 (.n 0x3f9f0be369186825 .e .e) .e) (.n 0x3f9f0cd331644a16 (.n 0x3f9f0cb330d04a16 .e .e) .e)) (.n 0x3f9f0e7230d04a16 (.n 0x3f9f0db331644a16 (.n 0x3f9f0db331184a16 .e .e) .e) (.n 0x3f9f0e9331644a16 .e .e))) (.n 0x3fdf0be331184a16 (.n 0x3fd1466230d04a16 (.n 0x3f9f0ee369186825 (.n 0x3f9f0ee331186825 .e .e) .e) (.n 0x3fdf0a5331186825 .e .e)) (.n 0x4011c662c8942c0c (.n 0x4011c66260d04a0c (.n 0x4011c66230d05816 .e .e) .e) (.n 0x4011c6d230d04a0c .e .e))))) (.n 0x409fca5331186825 (.n 0x40990661a0942c0c (.n 0x4091c6d220d04a0c (.n 0x405f0661a0942c0c (.n 0x4017c66230942c0c (.n 0x4014a66230d04a0c .e .e) .e) (.n 0x4091c66250d04a0c (.n 0x4091c66228d04a16 .e .e) .e)) (.n 0x4094a66220d04a0c (.n 0x4093066220d04a16 (.n 0x4091c801a0942c0c .e .e) .e) (.n 0x4098e661a0942c0c .e .e))) (.n 0x409f0cd330d05816 (.n 0x409f08e369644a0c (.n 0x409f08e36918682c (.n 0x409f08e331645816 .e .e) .e) (.n 0x409f0a5331644a0c (.n 0x409f098331644a16 .e .e) .e)) (.n 0x409fc8e331644a16 (.n 0x409f0db330942c0c (.n 0x409f0cd368d04a0c .e .e) .e) (.n 0x409fc8e369186825 .e .e)))) (.n 0x415f08e369644a0c (.n 0x40d3066230d04a16 (.n 0x40d1c66230d05816 (.n 0x409fccd330d04a16 (.n 0x409fcbe331184a16 .e .e) .e) (.n 0x40d1c6d230d04a0c (.n 0x40d1c662c8942c0c .e .e) .e)) (.n 0x415f08e331645816 (.n 0x40d7c66230942c0c (.n 0x40d4a66230d04a0c .e .e) .e) (.n 0x415f08e36918682c .e .e))) (.n 0x415fca5331186825 (.n 0x415fc8e331644a16 (.n 0x415f0a5331644a0c (.n 0x415f0a533118682c .e .e) .e) (.n 0x415fc8e369186825 .e .e)) (.n 0x4211c662c8942c0c (.n 0x4211c66230d05816 (.n 0x415fcbe331184a16 .e .e) .e) (.n 0x4211c6d230d04a0c .e .e))))))
private def dead_6_c12 : BST :=
  (.n 0x45114662c8942c0c (.n 0x429fc8e369186825 (.n 0x429be461a0942c0c (.n 0x4291c62230d04a16 (.n 0x4217c66230942c0c (.n 0x4214a66230d04a0c (.n 0x4213066230d04a16 .e .e) .e) (.n 0x4291c612c8942c0c (.n 0x425f0461a0942c0c .e .e) .e)) (.n 0x4293061230d04a16 (.n 0x4291c7e1a0942c0c (.n 0x4291c72230942c0c .e .e) .e) (.n 0x4297c61230942c0c .e .e))) (.n 0x429f0be369184a0c (.n 0x429f08e36918682c (.n 0x429f08e331645816 (.n 0x429c0461a0942c0c .e .e) .e) (.n 0x429f098369186825 (.n 0x429f08e369644a0c .e .e) .e)) (.n 0x429f0ee230d04a0c (.n 0x429f0e92c8942c0c (.n 0x429f0e9230d05816 .e .e) .e) (.n 0x429fc8e331644a16 .e .e)))) (.n 0x43df06d230d04a0c (.n 0x431f06d230d04a0c (.n 0x429fce9230d04a16 (.n 0x429fcbe331184a16 (.n 0x429fca5331186825 .e .e) .e) (.n 0x431f0662c8942c0c (.n 0x431f066230d05816 .e .e) .e)) (.n 0x439f0ee230d04a0c (.n 0x439f08e369644a0c (.n 0x439f08e36918682c .e .e) .e) (.n 0x439fc8e369186825 .e .e))) (.n 0x4414a66230d04a0c (.n 0x4411c6d230d04a0c (.n 0x4411c662c8942c0c (.n 0x4411c66230d05816 .e .e) .e) (.n 0x4413066230d04a16 .e .e)) (.n 0x4511466230d02c0c (.n 0x44d1c66230d02c0c (.n 0x4417c66230942c0c .e .e) .e) (.n 0x4511466230d05816 .e .e))))) (.n 0x4511c66230d03a16 (.n 0x4511c66230d02c0b (.n 0x4511666230d02c0c (.n 0x451146d230d02c0c (.n 0x45114662c9182c0c (.n 0x45114662c8d02c0c .e .e) .e) (.n 0x451146d33118680c (.n 0x451146d230d04a0c .e .e) .e)) (.n 0x4511c66230cc2c0c (.n 0x4511a66230d02c0c (.n 0x4511866230d02c0c .e .e) .e) (.n 0x4511c66230d02a0c .e .e))) (.n 0x4511c66230d02c14 (.n 0x4511c66230d02c0e (.n 0x4511c66230d02c0d (.n 0x4511c66230d02c0c .e .e) .e) (.n 0x4511c66230d02c11 (.n 0x4511c66230d02c0f .e .e) .e)) (.n 0x4511c66230d0320c (.n 0x4511c66230d0300c (.n 0x4511c66230d02e0c .e .e) .e) (.n 0x4511c66230d0340c .e .e)))) (.n 0x4511c66238d02c0c (.n 0x4511c66230dc2c0c (.n 0x4511c66230d05a0c (.n 0x4511c66230d04616 (.n 0x4511c66230d0400c .e .e) .e) (.n 0x4511c66230d82c0c (.n 0x4511c66230d42c0c .e .e) .e)) (.n 0x4511c66230ec2c0c (.n 0x4511c66230e82c0c (.n 0x4511c66230e02c0c .e .e) .e) (.n 0x4511c66231146816 .e .e))) (.n 0x4511c66270d02c0c (.n 0x4511c66258d02c0c (.n 0x4511c6625118680c (.n 0x4511c66240d02c0c .e .e) .e) (.n 0x4511c66260d0200c .e .e)) (.n 0x4511c662c8581801 (.n 0x4511c662b9182c0c (.n 0x4511c66288d02c0c .e .e) .e) (.n 0x4511c662c8581802 .e .e))))))
private def dead_6_c13 : BST :=
  (.n 0x4511c6d230d01807 (.n 0x4511c662c9242c0c (.n 0x4511c662c8702c0c (.n 0x4511c662c8581809 (.n 0x4511c662c8581806 (.n 0x4511c662c8581805 (.n 0x4511c662c8581804 .e .e) .e) (.n 0x4511c662c8581808 (.n 0x4511c662c8581807 .e .e) .e)) (.n 0x4511c662c858240c (.n 0x4511c662c858200c (.n 0x4511c662c858180a .e .e) .e) (.n 0x4511c662c86c2c0c .e .e))) (.n 0x4511c662c8e42c0c (.n 0x4511c662c8b04a16 (.n 0x4511c662c8b02c0c (.n 0x4511c662c8842c0c .e .e) .e) (.n 0x4511c662c8d05816 (.n 0x4511c662c8bc2c0c .e .e) .e)) (.n 0x4511c662c9102c0c (.n 0x4511c662c9042c0c (.n 0x4511c662c8f42c0c .e .e) .e) (.n 0x4511c662c9185816 .e .e)))) (.n 0x4511c68230d02c0c (.n 0x4511c662f1642c0c (.n 0x4511c662c9542c0c (.n 0x4511c662c93c2c0c (.n 0x4511c662c9302c0c .e .e) .e) (.n 0x4511c662e9642c0c (.n 0x4511c662d9642c0c .e .e) .e)) (.n 0x4511c6632918680c (.n 0x4511c66311186816 (.n 0x4511c66309642c0c .e .e) .e) (.n 0x4511c67230d02c0c .e .e))) (.n 0x4511c6d230d01802 (.n 0x4511c6b230d02c0c (.n 0x4511c6a230d02c0c (.n 0x4511c69331642c0c .e .e) .e) (.n 0x4511c6d230d01801 .e .e)) (.n 0x4511c6d230d01805 (.n 0x4511c6d230d01804 (.n 0x4511c6d230d01803 .e .e) .e) (.n 0x4511c6d230d01806 .e .e))))) (.n 0x4511c6d2c8d04a0c (.n 0x4511c6d230d05825 (.n 0x4511c6d230d0360c (.n 0x4511c6d230d0180a (.n 0x4511c6d230d01809 (.n 0x4511c6d230d01808 .e .e) .e) (.n 0x4511c6d230d0240c (.n 0x4511c6d230d0200c .e .e) .e)) (.n 0x4511c6d230d0580c (.n 0x4511c6d230d0420c (.n 0x4511c6d230d0380c .e .e) .e) (.n 0x4511c6d230d05816 .e .e))) (.n 0x4511c6d24918680c (.n 0x4511c6d230f4680c (.n 0x4511c6d230e4680c (.n 0x4511c6d230d05e0c .e .e) .e) (.n 0x4511c6d23110680c (.n 0x4511c6d23104680c .e .e) .e)) (.n 0x4511c6d2c8942c0c (.n 0x4511c6d2a918680c (.n 0x4511c6d26118680c .e .e) .e) (.n 0x4511c6d2c8d02c0c .e .e)))) (.n 0x4511c6d34918680c (.n 0x4511c6d33118682c (.n 0x4511c6d2c918680c (.n 0x4511c6d2c9184a0c (.n 0x4511c6d2c9182c0c .e .e) .e) (.n 0x4511c6d31918680c (.n 0x4511c6d30918680c .e .e) .e)) (.n 0x4511c6d33164680c (.n 0x4511c6d331644a0c (.n 0x4511c6d331642c0c .e .e) .e) (.n 0x4511c6d331648c0c .e .e))) (.n 0x4511c74331642c0c (.n 0x4511c73230d02c0c (.n 0x4511c72331182c0c (.n 0x4511c6f36918680c .e .e) .e) (.n 0x4511c74230702c0c .e .e)) (.n 0x4511c7736918680c (.n 0x4511c77331642c0c (.n 0x4511c7436918680c .e .e) .e) (.n 0x4511c7a36918680c .e .e))))))
private def dead_6_c14 : BST :=
  (.n 0x4514a66230d05816 (.n 0x4513866230d02c0c (.n 0x4512466230d02c0c (.n 0x4511c86331642c0c (.n 0x4511c81331642c0c (.n 0x4511c80230d02c0c (.n 0x4511c7e330d02c0c .e .e) .e) (.n 0x4511c8336918680c (.n 0x4511c8136918680c .e .e) .e)) (.n 0x4512066230d02c0c (.n 0x4511c8a36918680c (.n 0x4511c8a331642c0c .e .e) .e) (.n 0x4512266230d02c0c .e .e))) (.n 0x451308e331648c16 (.n 0x451288e331186816 (.n 0x451288a331186816 (.n 0x4512666230d02c0c .e .e) .e) (.n 0x451308e331642c0c (.n 0x451308a331186816 .e .e) .e)) (.n 0x4513266230d02c0c (.n 0x451308e369988c34 (.n 0x451308e36918680c .e .e) .e) (.n 0x4513666230d02c0c .e .e)))) (.n 0x4514a66230d01807 (.n 0x4514a66230d01802 (.n 0x451428a33118680c (.n 0x4514266230d04a0c (.n 0x4514266230d02c0c .e .e) .e) (.n 0x4514a66230d01801 (.n 0x451428e33118680c .e .e) .e)) (.n 0x4514a66230d01805 (.n 0x4514a66230d01804 (.n 0x4514a66230d01803 .e .e) .e) (.n 0x4514a66230d01806 .e .e))) (.n 0x4514a66230d0240c (.n 0x4514a66230d0180a (.n 0x4514a66230d01809 (.n 0x4514a66230d01808 .e .e) .e) (.n 0x4514a66230d0200c .e .e)) (.n 0x4514a66230d0420c (.n 0x4514a66230d0380c (.n 0x4514a66230d0360c .e .e) .e) (.n 0x4514a66230d0580c .e .e))))) (.n 0x4514a8133118680c (.n 0x4514a662c8d02c0c (.n 0x4514a6623110680c (.n 0x4514a66230e4680c (.n 0x4514a66230d05e0c (.n 0x4514a66230d05825 .e .e) .e) (.n 0x4514a6623104680c (.n 0x4514a66230f4680c .e .e) .e)) (.n 0x4514a662a918680c (.n 0x4514a6626118680c (.n 0x4514a6624918680c .e .e) .e) (.n 0x4514a662c8942c0c .e .e))) (.n 0x4514a6d230d02c0c (.n 0x4514a662c918680c (.n 0x4514a662c9184a0c (.n 0x4514a662c9182c0c .e .e) .e) (.n 0x4514a6933118680c (.n 0x4514a6630918680c .e .e) .e)) (.n 0x4514a7433118680c (.n 0x4514a6d33118680c (.n 0x4514a6d230d04a0c .e .e) .e) (.n 0x4514a7733118680c .e .e)))) (.n 0x45150a533118680c (.n 0x4514a9833118680c (.n 0x4514a8e331642c0c (.n 0x4514a8e33118682c (.n 0x4514a8a33118680c .e .e) .e) (.n 0x4514a8e36918680c (.n 0x4514a8e331648c0c .e .e) .e)) (.n 0x4514a98471988c34 (.n 0x4514a98331186825 (.n 0x4514a98331186816 .e .e) .e) (.n 0x4514a9b33118680c .e .e))) (.n 0x451668e36918680c (.n 0x4515c66230d02c0c (.n 0x4515a66230d02c0c (.n 0x4515266230d02c0c .e .e) .e) (.n 0x451668e331642c0c .e .e)) (.n 0x45170a533118680c (.n 0x4516a8e331186816 (.n 0x45166a533118680c .e .e) .e) (.n 0x4517666230942c0c .e .e))))))
private def dead_6_c15 : BST :=
  (.n 0x4517c8e331185816 (.n 0x4517c66230e42c0c (.n 0x4517c66230581809 (.n 0x4517c66230581804 (.n 0x4517c66230581801 (.n 0x451768e331182c0c (.n 0x451768a331182c0c .e .e) .e) (.n 0x4517c66230581803 (.n 0x4517c66230581802 .e .e) .e)) (.n 0x4517c66230581807 (.n 0x4517c66230581806 (.n 0x4517c66230581805 .e .e) .e) (.n 0x4517c66230581808 .e .e))) (.n 0x4517c66230842c0c (.n 0x4517c6623058240c (.n 0x4517c6623058200c (.n 0x4517c6623058180a .e .e) .e) (.n 0x4517c66230702c0c (.n 0x4517c662306c2c0c .e .e) .e)) (.n 0x4517c66230bc2c0c (.n 0x4517c66230b04a16 (.n 0x4517c66230b02c0c .e .e) .e) (.n 0x4517c66230d05816 .e .e)))) (.n 0x4517c69331182c0c (.n 0x4517c662a9182c0c (.n 0x4517c66231102c0c (.n 0x4517c66231042c0c (.n 0x4517c66230f42c0c .e .e) .e) (.n 0x4517c66261182c0c (.n 0x4517c66249182c0c .e .e) .e)) (.n 0x4517c662c9182c0c (.n 0x4517c662c8d02c0c (.n 0x4517c662c8942c0c .e .e) .e) (.n 0x4517c66309182c0c .e .e))) (.n 0x4517c6d33118680c (.n 0x4517c6d331182c0c (.n 0x4517c6d230d04a0c (.n 0x4517c6d230d02c0c .e .e) .e) (.n 0x4517c6d331184a0c .e .e)) (.n 0x4517c81331182c0c (.n 0x4517c77331182c0c (.n 0x4517c74331182c0c .e .e) .e) (.n 0x4517c8a331182c0c .e .e))))) (.n 0x4519666230d02c0c (.n 0x4517ca5471988c0c (.n 0x4517c98331186816 (.n 0x4517c8e369988c0c (.n 0x4517c8e36918680c (.n 0x4517c8e331642c0c .e .e) .e) (.n 0x4517c98331184a16 (.n 0x4517c98331182c0c .e .e) .e)) (.n 0x4517ca5331184a0c (.n 0x4517ca5331182c0c (.n 0x4517c98471988c16 .e .e) .e) (.n 0x4517ca533118680c .e .e))) (.n 0x4518ca533118680c (.n 0x45182be331182c0c (.n 0x4517cb3331182c0c (.n 0x4517cad331182c0c .e .e) .e) (.n 0x4518c66230d02c0c (.n 0x4518abe331182c0c .e .e) .e)) (.n 0x4519066230d02c0c (.n 0x4518e66230d02c0c (.n 0x4518cbe331182c0c .e .e) .e) (.n 0x45196661a0942c0c .e .e)))) (.n 0x4519a81330d02c0c (.n 0x4519a662c8d02c0c (.n 0x4519a66230d05816 (.n 0x451968e330d02c0c (.n 0x451968a330d02c0c .e .e) .e) (.n 0x4519a662c8942c0c (.n 0x4519a662a8d02c0c .e .e) .e)) (.n 0x4519a6d230d04a0c (.n 0x4519a6d230d02c0c (.n 0x4519a662c9182c0c .e .e) .e) (.n 0x4519a6d33118680c .e .e))) (.n 0x4519abe331182c0c (.n 0x4519a98331186816 (.n 0x4519a8e36918680c (.n 0x4519a8e331642c0c .e .e) .e) (.n 0x4519aa533118680c .e .e)) (.n 0x451b666230942c0c (.n 0x451a4a533118680c (.n 0x451a466230d02c0c .e .e) .e) (.n 0x451b666230d02c0c .e .e))))))
private def dead_6_c16 : BST :=
  (.n 0x451f08e369644a0c (.n 0x451d28e331642c0c (.n 0x451ce8a230d02c0c (.n 0x451b6cd331182c0c (.n 0x451b68e331182c0c (.n 0x451b6662c9182c0c (.n 0x451b6662c8d02c0c .e .e) .e) (.n 0x451b6be331182c0c (.n 0x451b68e331642c0c .e .e) .e)) (.n 0x451ce461a0942c0c (.n 0x451c066230d02c0c (.n 0x451be66230d02c0c .e .e) .e) (.n 0x451ce66230d02c0c .e .e))) (.n 0x451d26d230d02c0c (.n 0x451d2662c8942c0c (.n 0x451d266230d05816 (.n 0x451ce8e230d02c0c .e .e) .e) (.n 0x451d2662c9182c0c (.n 0x451d2662c8d02c0c .e .e) .e)) (.n 0x451d277230d02c0c (.n 0x451d26d33118680c (.n 0x451d26d230d04a0c .e .e) .e) (.n 0x451d281230d02c0c .e .e)))) (.n 0x451dc8e36918680c (.n 0x451dc66230d04a0c (.n 0x451d2a533118680c (.n 0x451d298331186816 (.n 0x451d28e36918680c .e .e) .e) (.n 0x451dc66230d02c0c (.n 0x451d2be331182c0c .e .e) .e)) (.n 0x451dc6d33118680c (.n 0x451dc6d230d04a0c (.n 0x451dc6d230d02c0c .e .e) .e) (.n 0x451dc8e33118680c .e .e))) (.n 0x451f08a331642c0c (.n 0x451e666230d02c0c (.n 0x451dce933118680c (.n 0x451dca533118680c .e .e) .e) (.n 0x451e6be331182c0c .e .e)) (.n 0x451f08e36918682c (.n 0x451f08e331645816 (.n 0x451f08a36918680c .e .e) .e) (.n 0x451f08e369642c0c .e .e))))) (.n 0x451f0cb330d02c0c (.n 0x451f0a5331642c0c (.n 0x451f098331648c16 (.n 0x451f08e36998b20c (.n 0x451f08e369648c0c (.n 0x451f08e36964680c .e .e) .e) (.n 0x451f098331642c0c (.n 0x451f094331186816 .e .e) .e)) (.n 0x451f0a133118680c (.n 0x451f098369988c34 (.n 0x451f09836918680c .e .e) .e) (.n 0x451f0a533118682c .e .e))) (.n 0x451f0be331642c0c (.n 0x451f0a54c1988c34 (.n 0x451f0a536918680c (.n 0x451f0a5331648c0c .e .e) .e) (.n 0x451f0be331185816 (.n 0x451f0bb331182c0c .e .e) .e)) (.n 0x451f0be4c1988c16 (.n 0x451f0be369988c0c (.n 0x451f0be36918680c .e .e) .e) (.n 0x451f0be529988c0c .e .e)))) (.n 0x451f48e36918680c (.n 0x451f0e9331642c0c (.n 0x451f0db331182c0c (.n 0x451f0cd36918680c (.n 0x451f0cd331642c0c .e .e) .e) (.n 0x451f0e7230d02c0c (.n 0x451f0db331642c0c .e .e) .e)) (.n 0x451f0ee36918680c (.n 0x451f0ee33118680c (.n 0x451f0e936918680c .e .e) .e) (.n 0x451f48e331642c0c .e .e))) (.n 0x451fc8b331186816 (.n 0x451f4be331182c0c (.n 0x451f4a533118680c (.n 0x451f498331186816 .e .e) .e) (.n 0x451fc8a331186816 .e .e)) (.n 0x451fc8e331646816 (.n 0x451fc8e331644a16 (.n 0x451fc8e331642c0c .e .e) .e) (.n 0x451fc8e331648c16 .e .e))))))
private def dead_6_c17 : BST :=
  (.n 0x4591c66230d02c0c (.n 0x45204a533118680c (.n 0x451fcbe471988c16 (.n 0x451fca5331186825 (.n 0x451fc8e369988c34 (.n 0x451fc8e369186825 (.n 0x451fc8e369186816 .e .e) .e) (.n 0x451fca5331186816 (.n 0x451fca533118680c .e .e) .e)) (.n 0x451fcbe331184a16 (.n 0x451fcbe331182c0c (.n 0x451fca5471988c34 .e .e) .e) (.n 0x451fcbe331186816 .e .e))) (.n 0x451fcf85f1988c16 (.n 0x451fcf847198b216 (.n 0x451fce9331186816 (.n 0x451fccd331186816 .e .e) .e) (.n 0x451fcf8529988c34 (.n 0x451fcf8471b48c34 .e .e) .e)) (.n 0x452048e36918680c (.n 0x452048e331642c0c (.n 0x451fe8e331186816 .e .e) .e) (.n 0x4520498331186816 .e .e)))) (.n 0x4521498331186816 (.n 0x4520aa533118680c (.n 0x4520a8e331642c0c (.n 0x45204cd330d02c0c (.n 0x45204be331182c0c .e .e) .e) (.n 0x4520a98331186816 (.n 0x4520a8e36918680c .e .e) .e)) (.n 0x452148e331642c0c (.n 0x4520ca533118680c (.n 0x4520abe331182c0c .e .e) .e) (.n 0x452148e36918680c .e .e))) (.n 0x4521c8e36918680c (.n 0x45214e9230d02c0c (.n 0x45214be331182c0c (.n 0x45214a533118680c .e .e) .e) (.n 0x4521866230d02c0c .e .e)) (.n 0x45628a533118680c (.n 0x456288e36918680c (.n 0x456288e331642c0c .e .e) .e) (.n 0x45628be331182c0c .e .e))))) (.n 0x469f0be331184a16 (.n 0x469f08e331645816 (.n 0x469f08a331186816 (.n 0x4691466230d04a16 (.n 0x4691466230d02c0c (.n 0x45d1c66230d02c0c .e .e) .e) (.n 0x4691c8a331186816 (.n 0x4691466230d05816 .e .e) .e)) (.n 0x469f08e331642c0c (.n 0x469f08e331186816 (.n 0x469f08b331186816 .e .e) .e) (.n 0x469f08e331644a16 .e .e))) (.n 0x469f08e36918682c (.n 0x469f08e36918680c (.n 0x469f08e331648c16 (.n 0x469f08e331646816 .e .e) .e) (.n 0x469f08e369186825 (.n 0x469f08e369186816 .e .e) .e)) (.n 0x469f0a5331186816 (.n 0x469f098331186816 (.n 0x469f08e369988c34 .e .e) .e) (.n 0x469f0a5331186825 .e .e)))) (.n 0x46a288b331186816 (.n 0x469fcf8471b48c34 (.n 0x469f0e9331186816 (.n 0x469f0cd331186816 (.n 0x469f0be331186816 .e .e) .e) (.n 0x469fcf847198b216 (.n 0x469fc8a331186816 .e .e) .e)) (.n 0x46a148e331186816 (.n 0x46a0a8e331186816 (.n 0x46a048e331186816 .e .e) .e) (.n 0x46a288a331186816 .e .e))) (.n 0x46a288e331648c16 (.n 0x46a288e331644a16 (.n 0x46a288e331642c0c (.n 0x46a288e331186816 .e .e) .e) (.n 0x46a288e331646816 .e .e)) (.n 0x46a288e369186825 (.n 0x46a288e369186816 (.n 0x46a288e36918680c .e .e) .e) (.n 0x46a288e369988c34 .e .e))))))
private def dead_6_c18 : BST :=
  (.n 0x481fc8e331644a16 (.n 0x476288e36918680c (.n 0x46a28e9331186816 (.n 0x46a28be331184a16 (.n 0x46a28a5471988c34 (.n 0x46a28a5331186825 (.n 0x46a28a5331186816 .e .e) .e) (.n 0x46a28be331182c0c .e .e)) (.n 0x46a28be471988c16 (.n 0x46a28be331186816 .e .e) (.n 0x46a28cd331186816 .e .e))) (.n 0x46a28f85f1988c16 (.n 0x46a28f8471b48c34 (.n 0x46a28f847198b216 .e .e) (.n 0x46a28f8529988c34 .e .e)) (.n 0x4711c66230d02c0c (.n 0x46e288e331186816 .e .e) (.n 0x476288e331642c0c .e .e)))) (.n 0x47e28be331182c0c (.n 0x47a28a533118680c (.n 0x47628be331182c0c (.n 0x47628a533118680c .e .e) (.n 0x476348e331186816 .e .e)) (.n 0x47e288e36918680c (.n 0x47e288e331642c0c .e .e) (.n 0x47e28a533118680c .e .e))) (.n 0x481f08e36918682c (.n 0x47e348e331186816 (.n 0x47e28cd330d02c0c .e .e) (.n 0x481f08e331645816 .e .e)) (.n 0x481f0be331185816 (.n 0x481f08e369644a0c .e .e) (.n 0x481f0be369184a0c .e .e))))) (.n 0x495f0662c8942c0c (.n 0x48228be331182c0c (.n 0x482288e331642c0c (.n 0x481fca5331186825 (.n 0x481fc8e369186825 .e .e) (.n 0x481fcbe331184a16 .e .e)) (.n 0x4822898331186816 (.n 0x482288e36918680c .e .e) (.n 0x48228a533118680c .e .e))) (.n 0x491f08e369644a0c (.n 0x48628be331182c0c (.n 0x482348e331186816 .e .e) (.n 0x491f08e331645816 .e .e)) (.n 0x491fc8e331644a16 (.n 0x491f0db330942c0c .e .e) (.n 0x492288e331642c0c .e .e)))) (.n 0x4a6288e331642c0c (.n 0x49e28a533118680c (.n 0x49e288e331642c0c (.n 0x4991c66230d02c0c .e .e) (.n 0x49e288e36918680c .e .e)) (.n 0x49e348e331186816 (.n 0x49e28be331182c0c .e .e) (.n 0x4a228be331182c0c .e .e))) (.n 0x4a628e9230d02c0c (.n 0x4a628a533118680c (.n 0x4a6288e36918680c .e .e) (.n 0x4a628be331182c0c .e .e)) (.n 0x4b2288e331642c0c (.n 0x4a6348e331186816 .e .e) (.n 0x4ba288e36918680c .e .e))))))
private def dead_6 : BST :=
  (.n 0x3e1dc66230d05816 (.n 0x3e13066251186825 (.n 0x3e11c6d230d0642c (.n 0x3e11c662c8b02c04 (.n 0x228fe5f1988c16 dead_6_c0 dead_6_c1) dead_6_c2) (.n 0x3e11c74230f02c0c dead_6_c3 dead_6_c4)) (.n 0x3e17c7e330942c0c (.n 0x3e16aa5331186825 (.n 0x3e14a66230d44a0c dead_6_c5 dead_6_c6) dead_6_c7) (.n 0x3e1b4cb330942c0c dead_6_c8 dead_6_c9))) (.n 0x4517666230d02c0c (.n 0x4511c662c8581803 (.n 0x4211c74230942c0c (.n 0x3f9ce8a230d04a16 dead_6_c10 dead_6_c11) dead_6_c12) (.n 0x4511c7b36918680c dead_6_c13 dead_6_c14)) (.n 0x451fc8e36918680c (.n 0x451b6662c8942c0c dead_6_c15 dead_6_c16) (.n 0x46a28a533118680c dead_6_c17 dead_6_c18))))
private def dead_7_c0 : BST :=
  (.n 0x3e17ca5331184a0c (.n 0x3e11c6d331644a0c (.n 0x3e11c662c8b02c0c (.n 0x228a533118680c (.n 0x1f08e369644a0c (.n 0x1f08e36918682c (.n 0x1f08e331645816 .e .e) .e) (.n 0x2288e36918680c (.n 0x2288e331642c0c .e .e) .e)) (.n 0x3e114662c8942c0c (.n 0x3e11466230d05816 (.n 0x228be331182c0c .e .e) .e) (.n 0x3e1146d230d04a0c .e .e))) (.n 0x3e11c6d230d05825 (.n 0x3e11c662c9185816 (.n 0x3e11c662c8d05816 (.n 0x3e11c662c8b04a16 .e .e) .e) (.n 0x3e11c6d230d05816 (.n 0x3e11c6d230d0580c .e .e) .e)) (.n 0x3e11c6d2c9184a0c (.n 0x3e11c6d2c8d04a0c (.n 0x3e11c6d2c8942c0c .e .e) .e) (.n 0x3e11c6d33118682c .e .e)))) (.n 0x3e14a662c9184a0c (.n 0x3e1306d331186825 (.n 0x3e130662c8942c0c (.n 0x3e13066230d05816 (.n 0x3e12866230d04a16 .e .e) .e) (.n 0x3e1306d230d04a0c (.n 0x3e130662c9184a16 .e .e) .e)) (.n 0x3e14a66230d05825 (.n 0x3e14a66230d05816 (.n 0x3e14266230d04a0c .e .e) .e) (.n 0x3e14a662c8942c0c .e .e))) (.n 0x3e17c66230d05816 (.n 0x3e17666230942c0c (.n 0x3e14a98331186825 (.n 0x3e14a6d230d04a0c .e .e) .e) (.n 0x3e17c66230b04a16 .e .e)) (.n 0x3e17c6d331184a0c (.n 0x3e17c6d230d04a0c (.n 0x3e17c662c8942c0c .e .e) .e) (.n 0x3e17c98331184a16 .e .e))))) (.n 0x4511c662c9182c0c (.n 0x3e1dc66230d04a0c (.n 0x3e1b6662c8942c0c (.n 0x3e19a662c8942c0c (.n 0x3e19a66230d05816 (.n 0x3e196661a0942c0c .e .e) .e) (.n 0x3e1b666230942c0c (.n 0x3e19a6d230d04a0c .e .e) .e)) (.n 0x3e1d2662c8942c0c (.n 0x3e1d266230d05816 (.n 0x3e1ce461a0942c0c .e .e) .e) (.n 0x3e1d26d230d04a0c .e .e))) (.n 0x3f9f0be331184a16 (.n 0x3f9f08e331644a16 (.n 0x3f91466230d04a16 (.n 0x3e1dc6d230d04a0c .e .e) .e) (.n 0x3f9f0a5331186825 (.n 0x3f9f08e369186825 .e .e) .e)) (.n 0x4511c662c8942c0c (.n 0x4511c66230d05816 (.n 0x4511466230d02c0c .e .e) .e) (.n 0x4511c662c8d02c0c .e .e)))) (.n 0x4519a66230d02c0c (.n 0x4514a66230d04a0c (.n 0x4511c6d33118680c (.n 0x4511c6d230d04a0c (.n 0x4511c6d230d02c0c .e .e) .e) (.n 0x4514a66230d02c0c (.n 0x451308e331186816 .e .e) .e)) (.n 0x4517c66230d02c0c (.n 0x4517c66230942c0c (.n 0x4514a8e33118680c .e .e) .e) (.n 0x4517c8e331182c0c .e .e))) (.n 0x451f0a533118680c (.n 0x451f08e36918680c (.n 0x451f08e331642c0c (.n 0x451d266230d02c0c .e .e) .e) (.n 0x451f098331186816 .e .e)) (.n 0x469f08e331186816 (.n 0x451fc8e331186816 (.n 0x451f0be331182c0c .e .e) .e) (.n 0x46a288e331186816 .e .e))))))
private def dead_7_c1 : BST :=
  (.n 0x7c238cc461a0b04216 (.n 0x7c238cc461a094340c (.n 0x7c238cc461a0902c0c (.n 0x7c228da66230d04a0c (.n 0x7c228cc591a0942c0c (.n 0x7c228cc461a0b04a16 (.n 0x7c228cc461a0b02c0c .e .e) .e) (.n 0x7c228da461a0942c0c (.n 0x7c228cc59230942c0c .e .e) .e)) (.n 0x7c234cc461a0942c0c (.n 0x7c230cc461a0942c0c (.n 0x7c22ccc461a0942c0c .e .e) .e) (.n 0x7c238cc46198942c0c .e .e))) (.n 0x7c238cc461a0942c11 (.n 0x7c238cc461a0942c0d (.n 0x7c238cc461a0942c0b (.n 0x7c238cc461a0942a0c .e .e) .e) (.n 0x7c238cc461a0942c0f (.n 0x7c238cc461a0942c0e .e .e) .e)) (.n 0x7c238cc461a094300c (.n 0x7c238cc461a0942e0c (.n 0x7c238cc461a0942c14 .e .e) .e) (.n 0x7c238cc461a094320c .e .e)))) (.n 0x7c238cc461a0b02c05 (.n 0x7c238cc461a0a02c0c (.n 0x7c238cc461a0944616 (.n 0x7c238cc461a094400c (.n 0x7c238cc461a0943a16 .e .e) .e) (.n 0x7c238cc461a09c2c0c (.n 0x7c238cc461a0982c0c .e .e) .e)) (.n 0x7c238cc461a0b02c03 (.n 0x7c238cc461a0b02c02 (.n 0x7c238cc461a0b02c01 .e .e) .e) (.n 0x7c238cc461a0b02c04 .e .e))) (.n 0x7c238cc461a0b02c0a (.n 0x7c238cc461a0b02c08 (.n 0x7c238cc461a0b02c07 (.n 0x7c238cc461a0b02c06 .e .e) .e) (.n 0x7c238cc461a0b02c09 .e .e)) (.n 0x7c238cc461a0b03616 (.n 0x7c238cc461a0b02c12 (.n 0x7c238cc461a0b02c10 .e .e) .e) (.n 0x7c238cc461a0b03816 .e .e))))) (.n 0x7c238cc491a0942c09 (.n 0x7c238cc461d0942c0c (.n 0x7c238cc461a8942c0c (.n 0x7c238cc461a0bc240c (.n 0x7c238cc461a0b82c0c (.n 0x7c238cc461a0b44a0c .e .e) .e) (.n 0x7c238cc461a0c85816 (.n 0x7c238cc461a0bc5816 .e .e) .e)) (.n 0x7c238cc461c0942c0c (.n 0x7c238cc461b8942c0c (.n 0x7c238cc461b0942c0c .e .e) .e) (.n 0x7c238cc461c8d05816 .e .e))) (.n 0x7c238cc46208d05816 (.n 0x7c238cc461e8842c0c (.n 0x7c238cc461e0d02c0c (.n 0x7c238cc461d8942c0c .e .e) .e) (.n 0x7c238cc46200d05816 (.n 0x7c238cc461e8d05816 .e .e) .e)) (.n 0x7c238cc471a0942c0c (.n 0x7c238cc46228d04a16 (.n 0x7c238cc46220d05816 .e .e) .e) (.n 0x7c238cc481a0942c0c .e .e)))) (.n 0x7c238cc57230942c0c (.n 0x7c238cc4e1a0942c0c (.n 0x7c238cc4b1a0942c0c (.n 0x7c238cc4a230d04a0c (.n 0x7c238cc49230d05816 .e .e) .e) (.n 0x7c238cc4c230d05816 (.n 0x7c238cc4c1a094200c .e .e) .e)) (.n 0x7c238cc55230d05816 (.n 0x7c238cc52230d02c0c (.n 0x7c238cc511a0942c0c .e .e) .e) (.n 0x7c238cc56230d05816 .e .e))) (.n 0x7c238cc59128581805 (.n 0x7c238cc59128581803 (.n 0x7c238cc59128581802 (.n 0x7c238cc59128581801 .e .e) .e) (.n 0x7c238cc59128581804 .e .e)) (.n 0x7c238cc59128581808 (.n 0x7c238cc59128581807 (.n 0x7c238cc59128581806 .e .e) .e) (.n 0x7c238cc59128581809 .e .e))))))
private def dead_7_c2 : BST :=
  (.n 0x7c238da461a094180a (.n 0x7c238cc5e2c8942c0c (.n 0x7c238cc591e8942c0c (.n 0x7c238cc59160942c0c (.n 0x7c238cc591286c2c0c (.n 0x7c238cc5912858240c (.n 0x7c238cc5912858200c .e .e) .e) (.n 0x7c238cc59128842c0c (.n 0x7c238cc59128702c0c .e .e) .e)) (.n 0x7c238cc591a0b04a16 (.n 0x7c238cc591a0b02c0c (.n 0x7c238cc59178942c0c .e .e) .e) (.n 0x7c238cc591c8942c0c .e .e))) (.n 0x7c238cc59248942c0c (.n 0x7c238cc59230b02c0c (.n 0x7c238cc59220942c0c (.n 0x7c238cc59208942c0c .e .e) .e) (.n 0x7c238cc59230d05816 (.n 0x7c238cc59230b04a16 .e .e) .e)) (.n 0x7c238cc5b2c8942c0c (.n 0x7c238cc592a8942c0c (.n 0x7c238cc59260942c0c .e .e) .e) (.n 0x7c238cc5d2c8942c0c .e .e)))) (.n 0x7c238d6461a0942c0c (.n 0x7c238d0461a0942c0c (.n 0x7c238cc62230d04a16 (.n 0x7c238cc612c8942c0c (.n 0x7c238cc61230d05816 .e .e) .e) (.n 0x7c238ce461a0942c0c (.n 0x7c238cc65230d04a0c .e .e) .e)) (.n 0x7c238d2662c8942c0c (.n 0x7c238d266230d05816 (.n 0x7c238d2461a0942c0a .e .e) .e) (.n 0x7c238d4461a0942c0c .e .e))) (.n 0x7c238da461a0941805 (.n 0x7c238da461a0941803 (.n 0x7c238da461a0941802 (.n 0x7c238da461a0941801 .e .e) .e) (.n 0x7c238da461a0941804 .e .e)) (.n 0x7c238da461a0941808 (.n 0x7c238da461a0941807 (.n 0x7c238da461a0941806 .e .e) .e) (.n 0x7c238da461a0941809 .e .e))))) (.n 0x7c238da66230d05816 (.n 0x7c238da461e8d04a0c (.n 0x7c238da461a0b02c0c (.n 0x7c238da461a094360c (.n 0x7c238da461a094240c (.n 0x7c238da461a094200c .e .e) .e) (.n 0x7c238da461a094420c (.n 0x7c238da461a094380c .e .e) .e)) (.n 0x7c238da461a0bc4a0c (.n 0x7c238da461a0b04a16 (.n 0x7c238da461a0b04a0c .e .e) .e) (.n 0x7c238da461c8d04a0c .e .e))) (.n 0x7c238da591a0942c0c (.n 0x7c238da49230d04a0c (.n 0x7c238da46220d04a0c (.n 0x7c238da46208d04a0c .e .e) .e) (.n 0x7c238da55230d04a0c (.n 0x7c238da4c230d04a0c .e .e) .e)) (.n 0x7c238da61230d04a0c (.n 0x7c238da59230d04a0c (.n 0x7c238da59230942c0c .e .e) .e) (.n 0x7c238da66230d0580c .e .e)))) (.n 0x7c238e866230d05816 (.n 0x7c238de6d230d04a0c (.n 0x7c238da662c8d04a0c (.n 0x7c238da662c8942c0c (.n 0x7c238da66230d05825 .e .e) .e) (.n 0x7c238da69230d04a0c (.n 0x7c238da662c9184a0c .e .e) .e)) (.n 0x7c238e6461a0942c0c (.n 0x7c238e466230942c0c (.n 0x7c238e066230d02c0c .e .e) .e) (.n 0x7c238e846128702c0c .e .e))) (.n 0x7c238ee6d230d04a0c (.n 0x7c238ee66230d05816 (.n 0x7c238e86d230d04a0c (.n 0x7c238e8662c8942c0c .e .e) .e) (.n 0x7c238ee662c8942c0c .e .e)) (.n 0x7c238f66d230d04a0c (.n 0x7c238f46d230d04a0c (.n 0x7c238f066230d05816 .e .e) .e) (.n 0x7c238fc661a0942c0c .e .e))))))
private def dead_7_c3 : BST :=
  (.n 0x7c260cc59230942c0c (.n 0x7c260cc461a0942c06 (.n 0x7c244cc461a0942c0c (.n 0x7c2391466230d05816 (.n 0x7c239026d230d04a0c (.n 0x7c23902662c8942c0c (.n 0x7c2390266230d05816 .e .e) .e) (.n 0x7c2390c662c8942c0c (.n 0x7c239066d230d04a0c .e .e) .e)) (.n 0x7c23ccc461a0942c0c (.n 0x7c239146d230d04a0c (.n 0x7c23914662c8942c0c .e .e) .e) (.n 0x7c240cc461a0942c0c .e .e))) (.n 0x7c260cc461a0942c01 (.n 0x7c250cc461a0942c0c (.n 0x7c24ccc461a0942c0c (.n 0x7c248cc461a0942c0c .e .e) .e) (.n 0x7c2511c66230d04a16 (.n 0x7c2511466230d04a16 .e .e) .e)) (.n 0x7c260cc461a0942c04 (.n 0x7c260cc461a0942c03 (.n 0x7c260cc461a0942c02 .e .e) .e) (.n 0x7c260cc461a0942c05 .e .e)))) (.n 0x7c260cc461a0b04a16 (.n 0x7c260cc461a0942c12 (.n 0x7c260cc461a0942c09 (.n 0x7c260cc461a0942c08 (.n 0x7c260cc461a0942c07 .e .e) .e) (.n 0x7c260cc461a0942c10 (.n 0x7c260cc461a0942c0a .e .e) .e)) (.n 0x7c260cc461a0944216 (.n 0x7c260cc461a0943816 (.n 0x7c260cc461a0943616 .e .e) .e) (.n 0x7c260cc461a0b02c0c .e .e))) (.n 0x7c260cc46220d04a16 (.n 0x7c260cc461e8d04a16 (.n 0x7c260cc461c8d04a16 (.n 0x7c260cc461a0bc4a16 .e .e) .e) (.n 0x7c260cc46208d04a16 .e .e)) (.n 0x7c260cc55230d04a16 (.n 0x7c260cc4c230d04a16 (.n 0x7c260cc49230d04a16 .e .e) .e) (.n 0x7c260cc591a0942c0c .e .e))))) (.n 0x7c294cc461a0941802 (.n 0x7c2611c66230d05816 (.n 0x7c260da66230d04a16 (.n 0x7c260d266230d04a16 (.n 0x7c260cc61230d04a16 (.n 0x7c260cc59230d04a16 .e .e) .e) (.n 0x7c260da66230d04a0c (.n 0x7c260da461a0942c0c .e .e) .e)) (.n 0x7c2610266230d04a16 (.n 0x7c260ee66230d04a16 (.n 0x7c260e866230d04a16 .e .e) .e) (.n 0x7c2611466230d04a16 .e .e))) (.n 0x7c270cc461a0942c0c (.n 0x7c2611c6d230d04a0c (.n 0x7c2611c662c9184a16 (.n 0x7c2611c662c8942c0c .e .e) .e) (.n 0x7c264cc461a0942c0c (.n 0x7c2611c6d331186825 .e .e) .e)) (.n 0x7c2851c66230d04a0c (.n 0x7c2851466230d04a0c (.n 0x7c284cc461a0942c0c .e .e) .e) (.n 0x7c294cc461a0941801 .e .e)))) (.n 0x7c294cc461a094360c (.n 0x7c294cc461a0941808 (.n 0x7c294cc461a0941805 (.n 0x7c294cc461a0941804 (.n 0x7c294cc461a0941803 .e .e) .e) (.n 0x7c294cc461a0941807 (.n 0x7c294cc461a0941806 .e .e) .e)) (.n 0x7c294cc461a094200c (.n 0x7c294cc461a094180a (.n 0x7c294cc461a0941809 .e .e) .e) (.n 0x7c294cc461a094240c .e .e))) (.n 0x7c294cc461a0b04a16 (.n 0x7c294cc461a0b02c0c (.n 0x7c294cc461a094420c (.n 0x7c294cc461a094380c .e .e) .e) (.n 0x7c294cc461a0b04a0c .e .e)) (.n 0x7c294cc461e8d04a0c (.n 0x7c294cc461c8d04a0c (.n 0x7c294cc461a0bc4a0c .e .e) .e) (.n 0x7c294cc46208d04a0c .e .e))))))
private def dead_7_c4 : BST :=
  (.n 0x7c2f8cc46128581802 (.n 0x7c295308e331186825 (.n 0x7c294e866230d04a0c (.n 0x7c294cc59230d04a0c (.n 0x7c294cc55230d04a0c (.n 0x7c294cc4c230d04a0c (.n 0x7c294cc49230d04a0c .e .e) .e) (.n 0x7c294cc59230942c0c (.n 0x7c294cc591a0942c0c .e .e) .e)) (.n 0x7c294da461a0942c0c (.n 0x7c294d266230d04a0c (.n 0x7c294cc61230d04a0c .e .e) .e) (.n 0x7c294da66230d04a0c .e .e))) (.n 0x7c2951c662c8942c0c (.n 0x7c2951466230d04a0c (.n 0x7c2950266230d04a0c (.n 0x7c294ee66230d04a0c .e .e) .e) (.n 0x7c2951c66230d05825 (.n 0x7c2951c66230d05816 .e .e) .e)) (.n 0x7c2953066230d04a0c (.n 0x7c2951c6d230d04a0c (.n 0x7c2951c662c9184a0c .e .e) .e) (.n 0x7c2953066230d04a16 .e .e)))) (.n 0x7c2cd3066230d04a16 (.n 0x7c2c91466230d02c0c (.n 0x7c2a14a66230d04a0c (.n 0x7c2a13066230d04a16 (.n 0x7c2a0cc461a0942c0c .e .e) .e) (.n 0x7c2b8cc461a0942c0c (.n 0x7c2a4cc461a0942c0c .e .e) .e)) (.n 0x7c2cd1c662c8942c0c (.n 0x7c2cd1c66230d05816 (.n 0x7c2c91c66230d02c0c .e .e) .e) (.n 0x7c2cd1c6d230d04a0c .e .e))) (.n 0x7c2e14a66230d04a0c (.n 0x7c2d51c66230d05816 (.n 0x7c2d51c66230d04a16 (.n 0x7c2cd4a66230d04a0c .e .e) .e) (.n 0x7c2d53066230d04a16 .e .e)) (.n 0x7c2ed1c66230942c0c (.n 0x7c2ed1466230942c0c (.n 0x7c2eccc461a0942c0c .e .e) .e) (.n 0x7c2f8cc46128581801 .e .e))))) (.n 0x7c2f8cc49230942c0c (.n 0x7c2f8cc461286c2c0c (.n 0x7c2f8cc46128581808 (.n 0x7c2f8cc46128581805 (.n 0x7c2f8cc46128581804 (.n 0x7c2f8cc46128581803 .e .e) .e) (.n 0x7c2f8cc46128581807 (.n 0x7c2f8cc46128581806 .e .e) .e)) (.n 0x7c2f8cc4612858200c (.n 0x7c2f8cc4612858180a (.n 0x7c2f8cc46128581809 .e .e) .e) (.n 0x7c2f8cc4612858240c .e .e))) (.n 0x7c2f8cc461a0b04a16 (.n 0x7c2f8cc46160942c0c (.n 0x7c2f8cc46128842c0c (.n 0x7c2f8cc46128702c0c .e .e) .e) (.n 0x7c2f8cc461a0b02c0c (.n 0x7c2f8cc46178942c0c .e .e) .e)) (.n 0x7c2f8cc46208942c0c (.n 0x7c2f8cc461e8942c0c (.n 0x7c2f8cc461c8942c0c .e .e) .e) (.n 0x7c2f8cc46220942c0c .e .e)))) (.n 0x7c2f8ee66230942c0c (.n 0x7c2f8d266230942c0c (.n 0x7c2f8cc591a0942c0c (.n 0x7c2f8cc55230942c0c (.n 0x7c2f8cc4c230942c0c .e .e) .e) (.n 0x7c2f8cc61230942c0c (.n 0x7c2f8cc59230942c0c .e .e) .e)) (.n 0x7c2f8da66230d04a0c (.n 0x7c2f8da66230942c0c (.n 0x7c2f8da461a0942c0c .e .e) .e) (.n 0x7c2f8e866230942c0c .e .e))) (.n 0x7c2f91c662c8942c0c (.n 0x7c2f91c66230b04a16 (.n 0x7c2f91466230942c0c (.n 0x7c2f90266230942c0c .e .e) .e) (.n 0x7c2f91c66230d05816 .e .e)) (.n 0x7c2f93066230942c0c (.n 0x7c2f91c6d331184a0c (.n 0x7c2f91c6d230d04a0c .e .e) .e) (.n 0x7c2f93066230d04a16 .e .e))))))
private def dead_7_c5 : BST :=
  (.n 0x7c380cc461a0942c0c (.n 0x7c334da461a0942c0c (.n 0x7c3197c66230942c0c (.n 0x7c3053066230d04a16 (.n 0x7c2f94a8e331184a0c (.n 0x7c2f94a66230d04a0c (.n 0x7c2f94a66230942c0c .e .e) .e) (.n 0x7c304cc461a0942c0c (.n 0x7c2f96666230942c0c .e .e) .e)) (.n 0x7c318cc461a0942c0c (.n 0x7c3157c66230942c0c (.n 0x7c3057c66230942c0c .e .e) .e) (.n 0x7c3194a66230d04a0c .e .e))) (.n 0x7c334cc461a0b02c0c (.n 0x7c32ccc461a0942c0c (.n 0x7c320cc461a0942c0c (.n 0x7c31ccc461a0942c0c .e .e) .e) (.n 0x7c32d1c661a0942c0c (.n 0x7c32d14661a0942c0c .e .e) .e)) (.n 0x7c334cc591a0942c0c (.n 0x7c334cc551a0942c0c (.n 0x7c334cc461a0b04a16 .e .e) .e) (.n 0x7c334cc59230942c0c .e .e)))) (.n 0x7c348cc461a0942c0c (.n 0x7c3353066230d04a16 (.n 0x7c3351c66230d05816 (.n 0x7c33502661a0942c0c (.n 0x7c334da66230d04a0c .e .e) .e) (.n 0x7c3351c6d230d04a0c (.n 0x7c3351c662c8942c0c .e .e) .e)) (.n 0x7c338cc461a0942c0c (.n 0x7c3357c66230942c0c (.n 0x7c3354a66230d04a0c .e .e) .e) (.n 0x7c3393066230d04a16 .e .e))) (.n 0x7c36d1c66230942c0c (.n 0x7c36ccc591a0942c0c (.n 0x7c36ccc461a0942c0c (.n 0x7c3494a66230d04a0c .e .e) .e) (.n 0x7c36ccc59230942c0c .e .e)) (.n 0x7c36d9a66230942c0c (.n 0x7c36d7c66230942c0c (.n 0x7c36d1c662c8942c0c .e .e) .e) (.n 0x7c37ccc461a0942c0c .e .e))))) (.n 0x7c3b8da66230d04a0c (.n 0x7c3a502461a0942c0c (.n 0x7c3a4cc591a0942c0c (.n 0x7c39d1c461a0942c0c (.n 0x7c39d14461a0942c0c (.n 0x7c39ccc461a0942c0c .e .e) .e) (.n 0x7c3a4cc461a0b04a16 (.n 0x7c3a4cc461a0b02c0c .e .e) .e)) (.n 0x7c3a4da66230d04a0c (.n 0x7c3a4da461a0942c0c (.n 0x7c3a4cc59230942c0c .e .e) .e) (.n 0x7c3a4ee461a0942c0c .e .e))) (.n 0x7c3a57c66230942c0c (.n 0x7c3a51c6d230d04a0c (.n 0x7c3a51c662c8942c0c (.n 0x7c3a51c66230d05816 .e .e) .e) (.n 0x7c3a54a66230d04a0c (.n 0x7c3a53066230d04a16 .e .e) .e)) (.n 0x7c3b8cc461a0942c0c (.n 0x7c3a93066230d04a16 (.n 0x7c3a8cc461a0942c0c .e .e) .e) (.n 0x7c3b8da461a0942c0c .e .e)))) (.n 0x7d3e11c6d230d04a0c (.n 0x7c3cd7c66230942c0c (.n 0x7c3b94a66230d04a0c (.n 0x7c3b91c6d230d04a0c (.n 0x7c3b91c66230d04a0c .e .e) .e) (.n 0x7c3cccc461a0942c0c (.n 0x7c3b9d266230d04a0c .e .e) .e)) (.n 0x7d3e11c66230d05816 (.n 0x7d228cc461a0942c0c (.n 0x7ca38cc461a0942c0c .e .e) .e) (.n 0x7d3e11c662c8942c0c .e .e))) (.n 0x7e238cc461a0942c0c (.n 0x7d3e17c66230942c0c (.n 0x7d3e14a66230d04a0c (.n 0x7d3e13066230d04a16 .e .e) .e) (.n 0x7da38cc461a0942c0c .e .e)) (.n 0x7f3e11466230d04a16 (.n 0x7f2391466230d04a16 (.n 0x7f228cc461a0942c0c .e .e) .e) (.n 0x7f3e11666230d04a16 .e .e))))))
private def dead_7_c6 : BST :=
  (.n 0x853e14a66230d04a0c (.n 0x813e11c6d230d04a0c (.n 0x7f3e17c66230942c0c (.n 0x7f3e11c6d331186825 (.n 0x7f3e11c662c9184a16 (.n 0x7f3e11c662c8d04a16 (.n 0x7f3e11c662c8942c0c .e .e) .e) (.n 0x7f3e11c6d230d04a16 (.n 0x7f3e11c6d230d04a0c .e .e) .e)) (.n 0x7f3e14a66230d04a16 (.n 0x7f3e14a66230d04a0c (.n 0x7f3e13066230d04a16 .e .e) .e) (.n 0x7f3e14a8e331186825 .e .e))) (.n 0x7fbe13066230d04a16 (.n 0x7f3e19a66230d04a16 (.n 0x7f3e17c8e331184a16 (.n 0x7f3e17c66230d04a16 .e .e) .e) (.n 0x7fbe11c66230d04a16 (.n 0x7f3e1d266230d04a16 .e .e) .e)) (.n 0x813e11c66230d05816 (.n 0x81238cc441a0942c0c (.n 0x80238cc461a0942c0c .e .e) .e) (.n 0x813e11c662c8942c0c .e .e)))) (.n 0x82be14a66230d04a0c (.n 0x81a38cc461a0942c0c (.n 0x813e17c66230942c0c (.n 0x813e14a66230d04a0c (.n 0x813e13066230d04a16 .e .e) .e) (.n 0x813f91c66230d04a16 (.n 0x813e19a661a0942c0c .e .e) .e)) (.n 0x82be11c6d230d04a0c (.n 0x82be11c662c8942c0c (.n 0x82be11c66230d05816 .e .e) .e) (.n 0x82be13066230d04a16 .e .e))) (.n 0x85238c2461a0942c0c (.n 0x833e14a66230d04a0c (.n 0x82bf91c66230d04a16 (.n 0x82be17c66230942c0c .e .e) .e) (.n 0x84238cc461a0942c0c .e .e)) (.n 0x853e11c6d230d04a0c (.n 0x853e11c662c8942c0c (.n 0x853e11c66230d05816 .e .e) .e) (.n 0x853e13066230d04a16 .e .e))))) (.n 0x8a238cc461a0842c0c (.n 0x8a238cc461a0581804 (.n 0x88238cc461a0942c0c (.n 0x853f91c66230d04a16 (.n 0x853e1d2461a0942c0c (.n 0x853e17c66230942c0c .e .e) .e) (.n 0x873e11c6d230d04a0c (.n 0x863e0cc461a0942c0c .e .e) .e)) (.n 0x8a238cc461a0581802 (.n 0x8a238cc461a0581801 (.n 0x8a228cc461a0942c0c .e .e) .e) (.n 0x8a238cc461a0581803 .e .e))) (.n 0x8a238cc461a058180a (.n 0x8a238cc461a0581807 (.n 0x8a238cc461a0581806 (.n 0x8a238cc461a0581805 .e .e) .e) (.n 0x8a238cc461a0581809 (.n 0x8a238cc461a0581808 .e .e) .e)) (.n 0x8a238cc461a06c2c0c (.n 0x8a238cc461a058240c (.n 0x8a238cc461a058200c .e .e) .e) (.n 0x8a238cc461a0702c0c .e .e)))) (.n 0x8a238cc591a0942c0c (.n 0x8a238cc46208d02c0c (.n 0x8a238cc461a0bc2c0c (.n 0x8a238cc461a0b04a16 (.n 0x8a238cc461a0b02c0c .e .e) .e) (.n 0x8a238cc461e8d02c0c (.n 0x8a238cc461c8d02c0c .e .e) .e)) (.n 0x8a238cc4c230d02c0c (.n 0x8a238cc49230d02c0c (.n 0x8a238cc46220d02c0c .e .e) .e) (.n 0x8a238cc55230d02c0c .e .e))) (.n 0x8a238da461a0942c0c (.n 0x8a238cc61230d02c0c (.n 0x8a238cc59230d02c0c (.n 0x8a238cc59230942c0c .e .e) .e) (.n 0x8a238d266230d02c0c .e .e)) (.n 0x8a238e866230d02c0c (.n 0x8a238da66230d04a0c (.n 0x8a238da66230d02c0c .e .e) .e) (.n 0x8a238ee66230d02c0c .e .e))))))
private def dead_7_c7 : BST :=
  (.n 0x8a3e19a66230d02c0c (.n 0x8a3e11c66230d05816 (.n 0x8a2f8cc461a0942c0c (.n 0x8a294cc461a0942c0c (.n 0x8a2611c66230d02c0c (.n 0x8a2391466230d02c0c .e .e) (.n 0x8a2611c66230d04a16 .e .e)) (.n 0x8a2951c66230d04a0c (.n 0x8a2951c66230d02c0c .e .e) (.n 0x8a2cd1c66230d02c0c .e .e))) (.n 0x8a3351c66230d02c0c (.n 0x8a2f91c66230d02c0c (.n 0x8a2f91c66230942c0c .e .e) (.n 0x8a334cc461a0942c0c .e .e)) (.n 0x8a3a51c66230d02c0c (.n 0x8a3a4cc461a0942c0c .e .e) (.n 0x8a3e11466230d02c0c .e .e)))) (.n 0x8a3e13066230d04a16 (.n 0x8a3e11c6d230d02c0c (.n 0x8a3e11c662c8d02c0c (.n 0x8a3e11c662c8942c0c .e .e) (.n 0x8a3e11c662c9182c0c .e .e)) (.n 0x8a3e11c6d33118680c (.n 0x8a3e11c6d230d04a0c .e .e) (.n 0x8a3e13066230d02c0c .e .e))) (.n 0x8a3e14a8e33118680c (.n 0x8a3e14a66230d02c0c (.n 0x8a3e1308e331186816 .e .e) (.n 0x8a3e14a66230d04a0c .e .e)) (.n 0x8a3e17c66230d02c0c (.n 0x8a3e17c66230942c0c .e .e) (.n 0x8a3e17c8e331182c0c .e .e))))) (.n 0x8d451f08e331186816 (.n 0x8a4291c66230d02c0c (.n 0x8a3f91c66230d04a16 (.n 0x8a3e91c66230d02c0c (.n 0x8a3e1d266230d02c0c .e .e) (.n 0x8a3f91c66230d02c0c .e .e)) (.n 0x8a4091c66230d02c0c (.n 0x8a3f9f08e331186816 .e .e) (.n 0x8a4151c66230d02c0c .e .e))) (.n 0x8d3e11c66230d05816 (.n 0x8d3e11c66230d02c0c (.n 0x8ac511c66230d02c0c .e .e) (.n 0x8d3e11c66230d04a16 .e .e)) (.n 0x8d4511c66230d02c0c (.n 0x8d3f9f08e331186816 .e .e) (.n 0x8d4511c66230d04a16 .e .e)))) (.n 0x903e17c66230942c0c (.n 0x903e11c662c8942c0c (.n 0x8fc511c66230d02c0c (.n 0x8ec511c66230d02c0c .e .e) (.n 0x903e11c66230d05816 .e .e)) (.n 0x903e13066230d04a16 (.n 0x903e11c6d230d04a0c .e .e) (.n 0x903e14a66230d04a0c .e .e))) (.n 0x923e11c662c8942c0c (.n 0x904511c66230d02c0c (.n 0x903f91c66230d04a16 .e .e) (.n 0x90be17c66230942c0c .e .e)) (.n 0x94c511c66230d02c0c (.n 0x93c511c66230d02c0c .e .e) .e)))))
private def dead_7 : BST :=
  (.n 0x7c294cc46220d04a0c (.n 0x7c238cc5912858180a (.n 0x7c228cc461a0942c0c dead_7_c0 dead_7_c1) (.n 0x7c23900461a0942c0c dead_7_c2 dead_7_c3)) (.n 0x7f3e11c66230d05816 (.n 0x7c2f9308e331184a16 dead_7_c4 dead_7_c5) (.n 0x8a2390266230d02c0c dead_7_c6 dead_7_c7)))
private def dead_8 : BST :=
  (.n 0xf8471988c3412858200c (.n 0x7c2951c66230d04a0c (.n 0x7c238cc461a0b02c0c (.n 0x3e14a66230d04a0c (.n 0x3e11c6d230d04a0c (.n 0x3e11c662c8942c0c (.n 0x3e11c66230d05816 .e .e) .e) (.n 0x3e13066230d04a16 .e .e)) (.n 0x4511c66230d02c0c (.n 0x3e17c66230942c0c .e .e) (.n 0x7c228cc461a0942c0c .e .e))) (.n 0x7c238da66230d04a0c (.n 0x7c238cc59230942c0c (.n 0x7c238cc591a0942c0c (.n 0x7c238cc461a0b04a16 .e .e) .e) (.n 0x7c238da461a0942c0c .e .e)) (.n 0x7c2611c66230d04a16 (.n 0x7c260cc461a0942c0c .e .e) (.n 0x7c294cc461a0942c0c .e .e)))) (.n 0xf8471988c34128581802 (.n 0x7f3e11c66230d04a16 (.n 0x7c334cc461a0942c0c (.n 0x7c2f91c66230942c0c (.n 0x7c2f8cc461a0942c0c .e .e) .e) (.n 0x7c3a4cc461a0942c0c .e .e)) (.n 0x8a3e11c66230d02c0c (.n 0x8a238cc461a0942c0c .e .e) (.n 0xf8471988c34128581801 .e .e))) (.n 0xf8471988c34128581807 (.n 0xf8471988c34128581805 (.n 0xf8471988c34128581804 (.n 0xf8471988c34128581803 .e .e) .e) (.n 0xf8471988c34128581806 .e .e)) (.n 0xf8471988c34128581809 (.n 0xf8471988c34128581808 .e .e) (.n 0xf8471988c3412858180a .e .e))))) (.n 0xf8471d0cc461a0942c0c (.n 0xf8471988c411a0942c0c (.n 0xf8471988c34160942c0c (.n 0xf8471988c34128702c0c (.n 0xf8471988c341286c2c0c (.n 0xf8471988c3412858240c .e .e) .e) (.n 0xf8471988c34128842c0c .e .e)) (.n 0xf8471988c391a0942c0c (.n 0xf8471988c34178942c0c .e .e) (.n 0xf8471988c3d1a0942c0c .e .e))) (.n 0xf847198b2461a0942c0c (.n 0xf84719898461a0942c0c (.n 0xf84719892461a0942c0c (.n 0xf8471988c441a0942c0c .e .e) .e) (.n 0xf847198aa461a0942c0c .e .e)) (.n 0xf8471a4cc461a0942c0c (.n 0xf847198c2461a0942c0c .e .e) (.n 0xf8471b4cc461a0942c0c .e .e)))) (.n 0xf874a38cc461a0942c0c (.n 0xf852a38cc461a0942c0c (.n 0xf847228cc461a0942c0c (.n 0xf847204cc461a0942c0c (.n 0xf8471dccc461a0942c0c .e .e) .e) (.n 0xf84c238cc461a0942c0c .e .e)) (.n 0xf85f238cc461a0942c0c (.n 0xf859a38cc461a0942c0c .e .e) (.n 0xf866a38cc461a0942c0c .e .e))) (.n 0x1057c238cc461a0942c0c (.n 0xfe7c238cc461a0942c0c (.n 0xfa7c238cc461a0942c0c .e .e) (.n 0x1027c238cc461a0942c0c .e .e)) (.n 0x1147c238cc461a0942c0c (.n 0x10a7c238cc461a0942c0c .e .e) (.n 0x1207c238cc461a0942c0c .e .e))))))
private def dead_9 : BST :=
  (.n 0x7c238cc461a0942c0c .e .e)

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
    (hr : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12652335299 (6 * i.val + j.val)) C) : False := by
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

end PEqualNP.Outside.V_meta_124411__k14_aux

theorem PEqualNP.Outside.V_meta_124411__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12652335299 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12652335299 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨?_, ?_⟩
  · exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [12, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [15, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 18] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [20, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [21, 22] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [23, 19] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [16, 24] }], output := 25 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.Monotone2], by decide, by decide, by decide +kernel⟩
  · intro C hm _ hr
    by_contra hlt
    exact PEqualNP.Outside.V_meta_124411__k14_aux.no_small C hm (by omega) hr
