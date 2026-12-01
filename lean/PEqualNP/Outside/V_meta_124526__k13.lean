import PEqualNP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FinCases

namespace PEqualNP.Outside.V_meta_124526__k13_aux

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

private def goal36 : Wire36 := 17335651080

private theorem full_build36 (C : Circuit) (basis : Monotone2 C)
    (fits : Represents (fun (i j : Fin 6) => (17335651080 : ℕ).testBit (6 * i.val + j.val)) C) :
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
  simp only [goal36, show (17335651080 : Wire36) = BitVec.ofNat 36 17335651080 from rfl, BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and]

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

private abbrev W := BitVec 120

private def ops (x y : W) : List W := [x &&& y, x ||| y]

private abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

private def sep (x : W) : BitVec 60 := ((x >>> 60) &&& ~~~x).setWidth 60

private def cuts (ws : List W) : BitVec 60 := ws.foldr (fun w v => sep w ||| v) 0

private def allP : BitVec 60 := BitVec.allOnes 60

private def goal : W := (BitVec.allOnes 60) ++ (0 : BitVec 60)

private def pos36 : List (Fin 36) := [3, 9, 11, 16, 24, 27]
private def neg36 : List (Fin 36) := [0, 4, 5, 6, 10, 12, 15, 17, 28, 29]

private def sampIdx (i : Fin 120) : Fin 36 :=
  if i.val < 60 then neg36.getD (i.val % 10) 0
  else pos36.getD ((i.val - 60) / 10) 0

private def project (x : Wire36) : W := packBy sampIdx x

private theorem project_and (a b : Wire36) : project (a &&& b) = project a &&& project b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  let j : Fin 120 := ⟨i, hi⟩
  change (project (a &&& b)).getLsbD j.val = (project a &&& project b).getLsbD j.val
  simp only [project, packBy_get, BitVec.getLsbD_and]

private theorem project_or (a b : Wire36) : project (a ||| b) = project a ||| project b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  let j : Fin 120 := ⟨i, hi⟩
  change (project (a ||| b)).getLsbD j.val = (project a ||| project b).getLsbD j.val
  simp only [project, packBy_get, BitVec.getLsbD_or]

private def rawInputs : List W := [0x3ff01c0701c0701c07, 0x3ffffc00060180601806018, 0xffc0000000380e0380e0380e0, 0xfffff0000000000c0300c0300c0300, 0x3ff00000000000a4290a4290a429, 0xffc0000000fffff100401004010040, 0xffc0000000449124491244912, 0x3ff00000a1284a1284a1284]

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
private def dropped_2 : Wire36 := in36 ⟨7, by decide⟩
private def dropped_3 : Wire36 := in36 ⟨8, by decide⟩

private def droppedList : List Wire36 := [dropped_0, dropped_1, dropped_2, dropped_3]

private theorem need_drop_0 {s : Finset Wire36} {n : ℕ}
    (b : build ops36 goal36 n s) (sub : s ⊆ initial36) : dropped_0 ∈ s := by
  apply input_forced (p := 19) (q := 1) b sub (by decide) (by decide)
  have individual : ∀ k : Fin 12, in36 k ≠ dropped_0 → (in36 k).getLsbD 19 ≤ (in36 k).getLsbD 1 := by
    intro k; fin_cases k <;> decide +kernel
  intro w mem diff
  rcases Finset.mem_insert.mp mem with rfl | raw
  · decide
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp raw
    exact individual k diff
private theorem need_drop_1 {s : Finset Wire36} {n : ℕ}
    (b : build ops36 goal36 n s) (sub : s ⊆ initial36) : dropped_1 ∈ s := by
  apply input_forced (p := 34) (q := 4) b sub (by decide) (by decide)
  have individual : ∀ k : Fin 12, in36 k ≠ dropped_1 → (in36 k).getLsbD 34 ≤ (in36 k).getLsbD 4 := by
    intro k; fin_cases k <;> decide +kernel
  intro w mem diff
  rcases Finset.mem_insert.mp mem with rfl | raw
  · decide
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp raw
    exact individual k diff
private theorem need_drop_2 {s : Finset Wire36} {n : ℕ}
    (b : build ops36 goal36 n s) (sub : s ⊆ initial36) : dropped_2 ∈ s := by
  apply input_forced (p := 19) (q := 18) b sub (by decide) (by decide)
  have individual : ∀ k : Fin 12, in36 k ≠ dropped_2 → (in36 k).getLsbD 19 ≤ (in36 k).getLsbD 18 := by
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

private theorem projected_build {n : ℕ} (bound : n ≤ 12)
    (b : build ops36 goal36 n initial36) :
    build basicOps goal 8 rawInputs.toFinset := by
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
  have out2 : build goodOps goal 8 rawInputs.toFinset := by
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

private def differs (i : Fin 60) (w : W) : Prop :=
  w.getLsbD (60 + i.val) = true ∧ w.getLsbD i.val = false

private theorem ops_differs (i : Fin 60) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (60 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (60 + i.val) <;> cases b.getLsbD i.val <;> simp

private theorem goal_differs : ∀ i : Fin 60, differs i goal := by intro i; unfold differs; revert i; decide +kernel

private theorem cuts_spec (ws : List W) (i : Fin 60) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 120 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

private theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = allP := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 60)[j]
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
  (.b (.b (.b (.b (.b (.b (.b (.l 0x3ff000000000000000) (.l 0xfffffffc0000000c4b12c4b12c4b12)) (.b (.l 0x3ff00000003ff0a4290a4290a429) (.l 0x0))) (.b (.b (.l 0xffc00003ff449124491244912) (.l 0x0)) (.b (.l 0xffc00ffc00fffff380e0380e0380e0) (.l 0x0)))) (.b (.b (.b (.l 0x3ffffc00060180601806018) (.l 0x0)) (.b (.l 0x3ffffc0000000380e0380e0380e0) (.l 0x0))) (.b (.b (.l 0xfffffffc00060180601806018) (.l 0x0)) (.b (.l 0xfffff00000fffff100401004010040) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3ff003ff01c0701c0701c07) (.l 0xfffffffc00fffff100401004010040)) (.b (.l 0x3ff003fffffff0e4390e4390e439) (.l 0x0))) (.b (.b (.l 0xfffff00000a1284a1284a1284) (.l 0x0)) (.b (.l 0xfffff0000000000000000000000000) (.l 0x0)))) (.b (.b (.b (.l 0xffc0000000380e0380e0380e0) (.l 0x0)) (.b (.l 0xffc0000000fffff100401004010040) (.l 0x0))) (.b (.b (.l 0xffffffffff47d1f47d1f47d1f) (.l 0x0)) (.b (.l 0xfffff003ff003ffe1384e1384e1384) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x3ff00000000000000000000) (.l 0xfffffffc00003ffc4b12c4b12c4b12)) (.b (.l 0x3ff003ffffc00060180601806018) (.l 0x0))) (.b (.b (.l 0xfffff00000000000000000000) (.l 0x0)) (.b (.l 0xffc00ffffffffff380e0380e0380e0) (.l 0x0)))) (.b (.b (.b (.l 0x3fffffff07c1f07c1f07c1f) (.l 0x0)) (.b (.l 0x3ffffc00003ff0bc2f0bc2f0bc2f) (.l 0x0))) (.b (.b (.l 0xffffffffff060180601806018) (.l 0x0)) (.b (.l 0xfffff003ff00000c0300c0300c0300) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3ff003ffa1e87a1e87a1e87) (.l 0xfffffffc00fffff3a4e93a4e93a4e9)) (.b (.l 0x3ffffc0000000000000000000000) (.l 0x0))) (.b (.b (.l 0xfffff003ffa1e87a1e87a1e87) (.l 0x0)) (.b (.l 0xfffff00000003ffc0300c0300c0300) (.l 0x0)))) (.b (.b (.b (.l 0xffc00003ff000000000000000) (.l 0x0)) (.b (.l 0xffc00003fffffffb12c4b12c4b12c4) (.l 0x0))) (.b (.b (.l 0x3ff00000000000a4290a4290a429) (.l 0x0)) (.b (.l 0xfffffffc0000000000000000000000) (.l 0x0))))))) (.b (.b (.b (.b (.b (.b (.l 0x3ff01c0701c0701c07) (.l 0xfffffffc00003ffc0300c0300c0300)) (.b (.l 0x3ff00000003ff0bc2f0bc2f0bc2f) (.l 0x0))) (.b (.b (.l 0xffc00003ff45d1745d1745d17) (.l 0x0)) (.b (.l 0xffc00ffffffffff100401004010040) (.l 0x0)))) (.b (.b (.b (.l 0x3fffffff060180601806018) (.l 0x0)) (.b (.l 0x3ffffc00000003a4e93a4e93a4e9) (.l 0x0))) (.b (.b (.l 0xfffffffc004691a4691a4691a) (.l 0x0)) (.b (.l 0xfffff00000fffff1a4691a4691a469) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3ff003ffa1284a1284a1284) (.l 0xfffffffc00fffff380e0380e0380e0)) (.b (.l 0x3ff003fffffff0fc3f0fc3f0fc3f) (.l 0x0))) (.b (.b (.l 0xfffff00000b92e4b92e4b92e4) (.l 0x0)) (.b (.l 0xfffff0000000000c0300c0300c0300) (.l 0x0)))) (.b (.b (.b (.l 0xffc0000000449124491244912) (.l 0x0)) (.b (.l 0xffc00003fffffff100401004010040) (.l 0x0))) (.b (.b (.l 0x3ff0000000000000000000000000) (.l 0x0)) (.b (.l 0xfffff003ff003ffe1f87e1f87e1f87) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x3ff00000a1284a1284a1284) (.l 0xfffffffc00003ffc5f17c5f17c5f17)) (.b (.l 0x3ff003ffffc000e4390e4390e439) (.l 0x0))) (.b (.b (.l 0xfffff00000380e0380e0380e0) (.l 0x0)) (.b (.l 0xffc00ffffffffffb92e4b92e4b92e4) (.l 0x0)))) (.b (.b (.b (.l 0xffc0000000000000000000000) (.l 0x0)) (.b (.l 0x3fffffffffc000e4390e4390e439) (.l 0x0))) (.b (.b (.l 0xffffffffff4691a4691a4691a) (.l 0x0)) (.b (.l 0xfffff003ff00000e1384e1384e1384) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3ffffc00000000000000000) (.l 0xffffffffff00000e1384e1384e1384)) (.b (.l 0x3ffffc00000000a4290a4290a429) (.l 0x0))) (.b (.b (.l 0xfffffffc00000000000000000) (.l 0x0)) (.b (.l 0xfffff00000003ffc1f07c1f07c1f07) (.l 0x0)))) (.b (.b (.b (.l 0xffc00003ff01c0701c0701c07) (.l 0x0)) (.b (.l 0xffc00ffc00fffff100401004010040) (.l 0x0))) (.b (.b (.l 0x3ff00000003ff01c0701c0701c07) (.l 0x0)) (.b (.l 0xfffffffc0000000c0300c0300c0300) (.l 0x0))))))))

private def wireW (i : ℕ) : W := wGet 7 i wireArr

private def wireIdTree : IdBST :=
  (.n 0x3ff003fffffff0e4390e4390e439 36 (.n 0xfffff00000000000000000000 18 (.n 0x3fffffff060180601806018 9 (.n 0x3ff003ff01c0701c0701c07 4 (.n 0x3ff00000000000000000000 2 (.n 0x3ff01c0701c0701c07 1 (.n 0x3ff000000000000000 0 .e .e) .e) (.n 0x3ff00000a1284a1284a1284 3 .e .e)) (.n 0x3ffffc00000000000000000 7 (.n 0x3ff003ffa1e87a1e87a1e87 6 (.n 0x3ff003ffa1284a1284a1284 5 .e .e) .e) (.n 0x3ffffc00060180601806018 8 .e .e))) (.n 0xffc00003ff000000000000000 14 (.n 0xffc0000000380e0380e0380e0 12 (.n 0xffc0000000000000000000000 11 (.n 0x3fffffff07c1f07c1f07c1f 10 .e .e) .e) (.n 0xffc0000000449124491244912 13 .e .e)) (.n 0xffc00003ff449124491244912 16 (.n 0xffc00003ff01c0701c0701c07 15 .e .e) (.n 0xffc00003ff45d1745d1745d17 17 .e .e)))) (.n 0xffffffffff4691a4691a4691a 27 (.n 0xfffffffc00000000000000000 23 (.n 0xfffff00000b92e4b92e4b92e4 21 (.n 0xfffff00000a1284a1284a1284 20 (.n 0xfffff00000380e0380e0380e0 19 .e .e) .e) (.n 0xfffff003ffa1e87a1e87a1e87 22 .e .e)) (.n 0xfffffffc004691a4691a4691a 25 (.n 0xfffffffc00060180601806018 24 .e .e) (.n 0xffffffffff060180601806018 26 .e .e))) (.n 0x3ff00000003ff0a4290a4290a429 32 (.n 0x3ff00000000000a4290a4290a429 30 (.n 0x3ff0000000000000000000000000 29 (.n 0xffffffffff47d1f47d1f47d1f 28 .e .e) .e) (.n 0x3ff00000003ff01c0701c0701c07 31 .e .e)) (.n 0x3ff003ffffc00060180601806018 34 (.n 0x3ff00000003ff0bc2f0bc2f0bc2f 33 .e .e) (.n 0x3ff003ffffc000e4390e4390e439 35 .e .e))))) (.n 0xfffff00000003ffc0300c0300c0300 54 (.n 0xffc00003fffffff100401004010040 45 (.n 0x3ffffc00000003a4e93a4e93a4e9 41 (.n 0x3ffffc00000000a4290a4290a429 39 (.n 0x3ffffc0000000000000000000000 38 (.n 0x3ff003fffffff0fc3f0fc3f0fc3f 37 .e .e) .e) (.n 0x3ffffc0000000380e0380e0380e0 40 .e .e)) (.n 0x3fffffffffc000e4390e4390e439 43 (.n 0x3ffffc00003ff0bc2f0bc2f0bc2f 42 .e .e) (.n 0xffc0000000fffff100401004010040 44 .e .e))) (.n 0xffc00ffffffffff380e0380e0380e0 50 (.n 0xffc00ffc00fffff380e0380e0380e0 48 (.n 0xffc00ffc00fffff100401004010040 47 (.n 0xffc00003fffffffb12c4b12c4b12c4 46 .e .e) .e) (.n 0xffc00ffffffffff100401004010040 49 .e .e)) (.n 0xfffff0000000000000000000000000 52 (.n 0xffc00ffffffffffb92e4b92e4b92e4 51 .e .e) (.n 0xfffff0000000000c0300c0300c0300 53 .e .e)))) (.n 0xfffffffc0000000c0300c0300c0300 63 (.n 0xfffff003ff00000e1384e1384e1384 59 (.n 0xfffff00000fffff1a4691a4691a469 57 (.n 0xfffff00000fffff100401004010040 56 (.n 0xfffff00000003ffc1f07c1f07c1f07 55 .e .e) .e) (.n 0xfffff003ff00000c0300c0300c0300 58 .e .e)) (.n 0xfffff003ff003ffe1f87e1f87e1f87 61 (.n 0xfffff003ff003ffe1384e1384e1384 60 .e .e) (.n 0xfffffffc0000000000000000000000 62 .e .e))) (.n 0xfffffffc00fffff100401004010040 68 (.n 0xfffffffc00003ffc4b12c4b12c4b12 66 (.n 0xfffffffc00003ffc0300c0300c0300 65 (.n 0xfffffffc0000000c4b12c4b12c4b12 64 .e .e) .e) (.n 0xfffffffc00003ffc5f17c5f17c5f17 67 .e .e)) (.n 0xfffffffc00fffff3a4e93a4e93a4e9 70 (.n 0xfffffffc00fffff380e0380e0380e0 69 .e .e) (.n 0xffffffffff00000e1384e1384e1384 71 .e .e))))))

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
    decide (nxt.length ≤ 10) &&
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
  let ids := decode 10 code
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
  .e
private def dead_3 : BST :=
  (.n 0x7ab520c (.n 0x72e0d16 (.n 0x6cc8f9d (.n 0x6cb5313 (.n 0x6cb5118 .e .e) (.n 0x6cb930c .e .e)) (.n 0x6cccf9d (.n 0x6cc911a .e .e) .e)) (.n 0x78c1210 (.n 0x78b520f (.n 0x76b530c .e .e) (.n 0x78b528c .e .e)) (.n 0x78c1602 (.n 0x78c1212 .e .e) .e))) (.n 0x8b04487 (.n 0x7eb4487 (.n 0x7cb5389 (.n 0x7cb518c .e .e) (.n 0x7ce4609 .e .e)) (.n 0x82ccf8b (.n 0x82b950b .e .e) .e)) (.n 0x8d10484 (.n 0x8ce0d04 (.n 0x8b10484 .e .e) .e) (.n 0x90c1202 (.n 0x90b5602 .e .e) .e))))
private def dead_4_c0 : BST :=
  (.n 0x366090904 (.n 0x365a90784 (.n 0x365a80d16 (.n 0x365a7cc02 (.n 0x356248484 (.n 0x355a68b02 (.n 0x355a30487 .e .e) .e) (.n 0x365a7c98b (.n 0x356268202 .e .e) .e)) (.n 0x365a7ce93 (.n 0x365a7ce16 (.n 0x365a7cc97 .e .e) .e) (.n 0x365a7ce94 .e .e))) (.n 0x365a88d13 (.n 0x365a88989 (.n 0x365a88608 (.n 0x365a84d16 .e .e) .e) (.n 0x365a88c96 (.n 0x365a88c95 .e .e) .e)) (.n 0x365a8c607 (.n 0x365a88d15 (.n 0x365a88d14 .e .e) .e) (.n 0x365a90606 .e .e)))) (.n 0x365c90602 (.n 0x365ab0a82 (.n 0x365a98603 (.n 0x365a94604 (.n 0x365a90982 .e .e) .e) (.n 0x365a9c487 (.n 0x365a98d16 .e .e) .e)) (.n 0x365c88609 (.n 0x365c7ce8d (.n 0x365c7c60b .e .e) .e) (.n 0x365c88d0d .e .e))) (.n 0x36607cc87 (.n 0x365ca870b (.n 0x365c9870d (.n 0x365c9090d .e .e) .e) (.n 0x36607cb89 .e .e)) (.n 0x366088d04 (.n 0x366088c84 (.n 0x366088a89 .e .e) .e) (.n 0x366090804 .e .e))))) (.n 0x37627cd04 (.n 0x36628c904 (.n 0x36627cc02 (.n 0x3660ac484 (.n 0x3660a0487 (.n 0x366090a82 .e .e) .e) (.n 0x36627c908 (.n 0x3660b0202 .e .e) .e)) (.n 0x36627ce83 (.n 0x36627ce04 (.n 0x36627cd84 .e .e) .e) (.n 0x366280d04 .e .e))) (.n 0x36667c909 (.n 0x3662bd212 (.n 0x3662bd11a (.n 0x366290e84 .e .e) .e) (.n 0x36667c70b (.n 0x36647cd02 .e .e) .e)) (.n 0x375a7cd16 (.n 0x3668b511a (.n 0x36667cd02 .e .e) .e) (.n 0x375a90604 .e .e)))) (.n 0x397058709 (.n 0x386278d04 (.n 0x385a8cb0e (.n 0x385a8c604 (.n 0x385a78d16 .e .e) .e) (.n 0x385aa4d04 (.n 0x385a9c484 .e .e) .e)) (.n 0x396c68b02 (.n 0x396c30487 (.n 0x38628c704 .e .e) .e) (.n 0x397030484 .e .e))) (.n 0x3b5a90602 (.n 0x3b5a7c60b (.n 0x3a6cd0d02 (.n 0x397068684 .e .e) .e) (.n 0x3b5a88609 .e .e)) (.n 0x3b5aa870b (.n 0x3b5a9870d (.n 0x3b5a9090d .e .e) .e) (.n 0x3b627c70b .e .e))))))
private def dead_4_c1 : BST :=
  (.n 0x40607c487 (.n 0x3c6090602 (.n 0x3c5a9080d (.n 0x3c5a8c90d (.n 0x3c5a7cc90 (.n 0x3c5a7c789 (.n 0x3c5a7c60a .e .e) .e) (.n 0x3c5a8c602 (.n 0x3c5a84609 .e .e) .e)) (.n 0x3c5a90607 (.n 0x3c5a90602 (.n 0x3c5a90601 .e .e) .e) (.n 0x3c5a9080c (.n 0x3c5a9060b .e .e) .e))) (.n 0x3c5a9920c (.n 0x3c5a90e8d (.n 0x3c5a9090c (.n 0x3c5a9088d .e .e) .e) (.n 0x3c5a9470d (.n 0x3c5a9110c .e .e) .e)) (.n 0x3c607c809 (.n 0x3c5ab0602 (.n 0x3c5a9c482 .e .e) .e) (.n 0x3c607cc82 (.n 0x3c607c909 .e .e) .e)))) (.n 0x3e7238689 (.n 0x3c7248689 (.n 0x3c62b5212 (.n 0x3c60a0482 (.n 0x3c6090702 .e .e) .e) (.n 0x3c7230482 (.n 0x3c70b520c .e .e) .e)) (.n 0x3d5a9070d (.n 0x3d5a7c609 (.n 0x3c74c4909 .e .e) .e) (.n 0x3e5a8c70d (.n 0x3e5a78609 .e .e) .e))) (.n 0x405a90804 (.n 0x3f6224202 (.n 0x3f5a24202 (.n 0x3e78b520c .e .e) .e) (.n 0x405a88c84 (.n 0x405a7cc87 .e .e) .e)) (.n 0x405aac484 (.n 0x405aa8487 (.n 0x405aa0487 .e .e) .e) (.n 0x405ab0202 .e .e))))) (.n 0x42627c484 (.n 0x415c7c68b (.n 0x415aa4487 (.n 0x415a7ca0b (.n 0x406090202 (.n 0x406088484 .e .e) .e) (.n 0x415aa0487 (.n 0x415a9c487 .e .e) .e)) (.n 0x415aa8486 (.n 0x415aa8485 (.n 0x415aa8402 .e .e) .e) (.n 0x415aa8583 (.n 0x415aa8504 .e .e) .e))) (.n 0x41627c583 (.n 0x41627c402 (.n 0x41607c487 (.n 0x415ca8482 .e .e) .e) (.n 0x41627c504 (.n 0x41627c485 .e .e) .e)) (.n 0x4174c4487 (.n 0x417234487 (.n 0x41667c482 .e .e) .e) (.n 0x417cb5509 .e .e)))) (.n 0x467038484 (.n 0x447234484 (.n 0x445a9c484 (.n 0x43627c484 (.n 0x435aa8484 .e .e) .e) (.n 0x446278484 (.n 0x445aa4484 .e .e) .e)) (.n 0x458224202 (.n 0x4478c4f89 (.n 0x4478b520d .e .e) .e) (.n 0x466c68202 (.n 0x466c48484 .e .e) .e))) (.n 0x4782d0482 (.n 0x476cd0d02 (.n 0x476cd0909 (.n 0x468224202 .e .e) .e) (.n 0x4782bc482 (.n 0x4782b4487 .e .e) .e)) (.n 0x485aa0482 (.n 0x485a90602 (.n 0x485a7cc82 .e .e) .e) (.n 0x48607c482 .e .e))))))
private def dead_4 : BST :=
  (.n 0x3b627c909 dead_4_c0 dead_4_c1)
private def dead_5_c0 : BST :=
  (.n 0x1b2d4030484 (.n 0x1b2d3e5070b (.n 0x1b2d3c30487 (.n 0x1aad1c34487 (.n 0x3c5a9090d (.n 0x3c5a90602 (.n 0x365a88d16 .e .e) .e) (.n 0x1aad1824202 (.n 0x415aa8487 .e .e) .e)) (.n 0x1aad3434202 (.n 0x1aad2c38482 (.n 0x1aad2434484 .e .e) .e) (.n 0x1ab11c24202 .e .e))) (.n 0x1b2d3e30504 (.n 0x1b2d3e30485 (.n 0x1b2d3e30402 (.n 0x1b2d3c68b02 .e .e) .e) (.n 0x1b2d3e30487 (.n 0x1b2d3e30486 .e .e) .e)) (.n 0x1b2d3e48688 (.n 0x1b2d3e3c484 (.n 0x1b2d3e30583 .e .e) .e) (.n 0x1b2d3e4c482 .e .e)))) (.n 0x1b2d3e68982 (.n 0x1b2d3e64687 (.n 0x1b2d3e58889 (.n 0x1b2d3e5870a (.n 0x1b2d3e50909 .e .e) .e) (.n 0x1b2d3e64607 (.n 0x1b2d3e5c609 .e .e) .e)) (.n 0x1b2d3e64b02 (.n 0x1b2d3e64a82 (.n 0x1b2d3e64804 .e .e) .e) (.n 0x1b2d3e68686 .e .e))) (.n 0x1b2d3e68b0b (.n 0x1b2d3e68b01 (.n 0x1b2d3e68a82 (.n 0x1b2d3e68a02 .e .e) .e) (.n 0x1b2d3e68b07 .e .e)) (.n 0x1b2d3e74683 (.n 0x1b2d3e70684 (.n 0x1b2d3e68b12 .e .e) .e) (.n 0x1b2d3e74d16 .e .e))))) (.n 0x1b2d4468b0e (.n 0x1b2d4454609 (.n 0x1b2d4430483 (.n 0x1b2d4230484 (.n 0x1b2d4068684 (.n 0x1b2d4058709 .e .e) .e) (.n 0x1b2d4268684 (.n 0x1b2d4258709 .e .e) .e)) (.n 0x1b2d4438688 (.n 0x1b2d4430487 (.n 0x1b2d4430484 .e .e) .e) (.n 0x1b2d4450709 .e .e))) (.n 0x1b2d4468683 (.n 0x1b2d4464604 (.n 0x1b2d4458609 (.n 0x1b2d4454709 .e .e) .e) (.n 0x1b2d4468604 (.n 0x1b2d4464684 .e .e) .e)) (.n 0x1b2d4468b09 (.n 0x1b2d4468b04 (.n 0x1b2d4468b02 .e .e) .e) (.n 0x1b2d4468b0d .e .e)))) (.n 0x1b2d4830584 (.n 0x1b2d4830182 (.n 0x1b2d4638687 (.n 0x1b2d4630202 (.n 0x1b2d447cd16 .e .e) .e) (.n 0x1b2d4658702 (.n 0x1b2d4648684 .e .e) .e)) (.n 0x1b2d4830384 (.n 0x1b2d4830202 (.n 0x1b2d4830201 .e .e) .e) (.n 0x1b2d4830487 .e .e))) (.n 0x1b2d4848604 (.n 0x1b2d4840684 (.n 0x1b2d4840604 (.n 0x1b2d4838686 .e .e) .e) (.n 0x1b2d4844684 .e .e)) (.n 0x1b2d4854702 (.n 0x1b2d4854602 (.n 0x1b2d4848683 .e .e) .e) (.n 0x1b2d4858707 .e .e))))))
private def dead_5_c1 : BST :=
  (.n 0x1b303e40484 (.n 0x1b2d5438504 (.n 0x1b2d4e24202 (.n 0x1b2d4c30484 (.n 0x1b2d4874684 (.n 0x1b2d4868b02 (.n 0x1b2d4868687 .e .e) .e) (.n 0x1b2d4a38684 (.n 0x1b2d4888604 .e .e) .e)) (.n 0x1b2d4c68684 (.n 0x1b2d4c58709 (.n 0x1b2d4c38683 .e .e) .e) (.n 0x1b2d4c90604 .e .e))) (.n 0x1b2d5268202 (.n 0x1b2d5054482 (.n 0x1b2d5038487 (.n 0x1b2d5030487 .e .e) .e) (.n 0x1b2d5248484 (.n 0x1b2d5238487 .e .e) .e)) (.n 0x1b2d5438485 (.n 0x1b2d5438402 (.n 0x1b2d5430487 .e .e) .e) (.n 0x1b2d5438486 .e .e)))) (.n 0x1b2e3e68682 (.n 0x1b2d5630484 (.n 0x1b2d5458909 (.n 0x1b2d5444484 (.n 0x1b2d5438583 .e .e) .e) (.n 0x1b2d5468b02 (.n 0x1b2d5468904 .e .e) .e)) (.n 0x1b2e3e3868b (.n 0x1b2e3e30482 (.n 0x1b2d5830202 .e .e) .e) (.n 0x1b2e3e48689 .e .e))) (.n 0x1b2f5a88d0d (.n 0x1b2e5438482 (.n 0x1b2e4838682 (.n 0x1b2e4438689 .e .e) .e) (.n 0x1b2f5a88609 .e .e)) (.n 0x1b303e30487 (.n 0x1b2f5a9090d (.n 0x1b2f5a90602 .e .e) .e) (.n 0x1b303e38487 .e .e))))) (.n 0x1b313e64202 (.n 0x1b313c68202 (.n 0x1b304438484 (.n 0x1b303e64202 (.n 0x1b303e54482 (.n 0x1b303e48484 .e .e) .e) (.n 0x1b304430484 (.n 0x1b303e68202 .e .e) .e)) (.n 0x1b305024202 (.n 0x1b304838202 (.n 0x1b304830202 .e .e) .e) (.n 0x1b313c48484 .e .e))) (.n 0x1b313e40484 (.n 0x1b313e38504 (.n 0x1b313e38485 (.n 0x1b313e38402 .e .e) .e) (.n 0x1b313e3c484 (.n 0x1b313e38583 .e .e) .e)) (.n 0x1b313e48487 (.n 0x1b313e48483 (.n 0x1b313e44484 .e .e) .e) (.n 0x1b313e58909 .e .e)))) (.n 0x1b314468202 (.n 0x1b313e74484 (.n 0x1b313e68584 (.n 0x1b313e68201 (.n 0x1b313e68182 .e .e) .e) (.n 0x1b313e68b02 (.n 0x1b313e68904 .e .e) .e)) (.n 0x1b314438487 (.n 0x1b314038484 (.n 0x1b313e74d04 .e .e) .e) (.n 0x1b314448484 .e .e))) (.n 0x1b315448484 (.n 0x1b314848484 (.n 0x1b314838584 (.n 0x1b314638202 .e .e) .e) (.n 0x1b314868202 .e .e)) (.n 0x1b315a90904 (.n 0x1b315a88d04 (.n 0x1b315468202 .e .e) .e) (.n 0x1b315e7c909 .e .e))))))
private def dead_5_c2 : BST :=
  (.n 0x1dad5438482 (.n 0x1c36627cd04 (.n 0x1bad4838684 (.n 0x1b34627c909 (.n 0x1b333e38482 (.n 0x1b315e90702 (.n 0x1b315e88709 .e .e) .e) (.n 0x1b345a88709 (.n 0x1b345a7cd02 .e .e) .e)) (.n 0x1bad3e58709 (.n 0x1bad3e30484 (.n 0x1b34627cd02 .e .e) .e) (.n 0x1bad3e68684 .e .e))) (.n 0x1c2d4638684 (.n 0x1c2d3c30484 (.n 0x1bb13e38484 (.n 0x1bad5438484 .e .e) .e) (.n 0x1c2d3c68684 (.n 0x1c2d3c58709 .e .e) .e)) (.n 0x1c365a7cd16 (.n 0x1c313c38484 (.n 0x1c2d5238484 .e .e) .e) (.n 0x1c365a90604 .e .e)))) (.n 0x1d365e68682 (.n 0x1cb81c34484 (.n 0x1cb62434484 (.n 0x1cb61c34487 (.n 0x1cb61824202 .e .e) .e) (.n 0x1cb63434202 (.n 0x1cb62c38482 .e .e) .e)) (.n 0x1d365e30482 (.n 0x1d365a68b02 (.n 0x1d365a30487 .e .e) .e) (.n 0x1d365e48689 .e .e))) (.n 0x1dad3e30482 (.n 0x1d366268202 (.n 0x1d366248484 (.n 0x1d366238487 .e .e) .e) (.n 0x1d366838482 .e .e)) (.n 0x1dad4438689 (.n 0x1dad3e48689 (.n 0x1dad3e3868b .e .e) .e) (.n 0x1dad4838682 .e .e))))) (.n 0x1e2d4830202 (.n 0x1e2d3e44689 (.n 0x1e2d3e30487 (.n 0x1e2d3c48689 (.n 0x1e2d3c30482 (.n 0x1db13e38482 .e .e) .e) (.n 0x1e2d3e30482 (.n 0x1e2d3e30481 .e .e) .e)) (.n 0x1e2d3e40609 (.n 0x1e2d3e3868a (.n 0x1e2d3e30589 .e .e) .e) (.n 0x1e2d3e40689 .e .e))) (.n 0x1e2d3e68b02 (.n 0x1e2d3e64682 (.n 0x1e2d3e64602 (.n 0x1e2d3e48609 .e .e) .e) (.n 0x1e2d3e6868b (.n 0x1e2d3e68687 .e .e) .e)) (.n 0x1e2d447c609 (.n 0x1e2d4238689 (.n 0x1e2d3e74689 .e .e) .e) (.n 0x1e2d4638682 .e .e)))) (.n 0x1e2d4858702 (.n 0x1e2d483868b (.n 0x1e2d4838602 (.n 0x1e2d4834602 (.n 0x1e2d4830482 .e .e) .e) (.n 0x1e2d4838687 (.n 0x1e2d4838681 .e .e) .e)) (.n 0x1e2d4848689 (.n 0x1e2d4848684 (.n 0x1e2d4848682 .e .e) .e) (.n 0x1e2d484870d .e .e))) (.n 0x1e2d4c9070d (.n 0x1e2d487c90d (.n 0x1e2d487c602 (.n 0x1e2d4868682 .e .e) .e) (.n 0x1e2d488870d .e .e)) (.n 0x1e2d5488709 (.n 0x1e2d5038482 (.n 0x1e2d5030482 .e .e) .e) (.n 0x1e2d5490702 .e .e))))))
private def dead_5_c3 : BST :=
  (.n 0x20ad3e68b02 (.n 0x202d3e30487 (.n 0x1e38627c709 (.n 0x1e365a9090d (.n 0x1e315a90702 (.n 0x1e315a7c909 (.n 0x1e303e38482 .e .e) .e) (.n 0x1e365a90602 (.n 0x1e365a88609 .e .e) .e)) (.n 0x1e385a9070d (.n 0x1e385a7c609 (.n 0x1e36627c909 .e .e) .e) (.n 0x1e385aa8709 .e .e))) (.n 0x1f2d3c38689 (.n 0x1e3a5a48689 (.n 0x1e3a5a30482 (.n 0x1e391c34482 .e .e) .e) (.n 0x1ead3e38689 (.n 0x1e3a6238482 .e .e) .e)) (.n 0x1f3c5a7c609 (.n 0x1f365aa8709 (.n 0x1f365a7c609 .e .e) .e) (.n 0x1f3c5a9070d .e .e)))) (.n 0x20313e24202 (.n 0x202d4830202 (.n 0x202d3e64202 (.n 0x202d3e40484 (.n 0x202d3e34487 .e .e) .e) (.n 0x202d4434484 (.n 0x202d4430484 .e .e) .e)) (.n 0x202d5424202 (.n 0x202d5024202 (.n 0x202d4834202 .e .e) .e) (.n 0x20303e24202 .e .e))) (.n 0x20ad3e34486 (.n 0x20ad3e34402 (.n 0x20ad3e30487 (.n 0x20ad3c34487 .e .e) .e) (.n 0x20ad3e34485 .e .e)) (.n 0x20ad3e50482 (.n 0x20ad3e34583 (.n 0x20ad3e34504 .e .e) .e) (.n 0x20ad3e58909 .e .e))))) (.n 0x20b13c24202 (.n 0x20ad5434487 (.n 0x20ad5424182 (.n 0x20ad4e24202 (.n 0x20ad4888684 (.n 0x20ad4234484 .e .e) .e) (.n 0x20ad5224202 (.n 0x20ad5024202 .e .e) .e)) (.n 0x20ad5424384 (.n 0x20ad5424382 (.n 0x20ad5424201 .e .e) .e) (.n 0x20ad542c484 .e .e))) (.n 0x20ad5488484 (.n 0x20ad5458482 (.n 0x20ad5448484 (.n 0x20ad5438487 .e .e) .e) (.n 0x20ad547c487 (.n 0x20ad5468202 .e .e) .e)) (.n 0x20af5aa8482 (.n 0x20ae3e34482 (.n 0x20ad5490202 .e .e) .e) (.n 0x20b03e24202 .e .e)))) (.n 0x20b4627c482 (.n 0x20b13e58482 (.n 0x20b13e24382 (.n 0x20b13e24201 (.n 0x20b13e24182 .e .e) .e) (.n 0x20b13e48484 (.n 0x20b13e2c484 .e .e) .e)) (.n 0x20b15a7c487 (.n 0x20b15424202 (.n 0x20b13e68202 .e .e) .e) (.n 0x20b15e7c482 .e .e))) (.n 0x20b91a24202 (.n 0x20b85aa8484 (.n 0x20b85a90684 (.n 0x20b65aa8487 .e .e) .e) (.n 0x20b8627c484 .e .e)) (.n 0x20ba6224202 (.n 0x20ba5e34482 (.n 0x20ba5a34487 .e .e) .e) (.n 0x20bc5a88689 .e .e))))))
private def dead_5_c4 : BST :=
  (.n 0x2241627c484 (.n 0x222d3c34484 (.n 0x20be5a7c689 (.n 0x20bc627c482 (.n 0x20bc5aa8482 .e .e) .e) (.n 0x21ad3e34484 .e .e)) (.n 0x223c5a7c689 (.n 0x2236627c484 (.n 0x22365a90684 .e .e) .e) (.n 0x22415aa8484 .e .e))) (.n 0x23b66268202 (.n 0x23b65e38482 (.n 0x23b65a38487 (.n 0x23361c24202 .e .e) .e) (.n 0x23b66248484 .e .e)) (.n 0x23c16224202 (.n 0x23c15a24202 (.n 0x23b66838482 .e .e) .e) (.n 0x242d3e30482 .e .e))))
private def dead_5 : BST :=
  (.n 0x1e303e30482 (.n 0x1b315e7cd02 (.n 0x1b2d485870b dead_5_c0 dead_5_c1) dead_5_c2) (.n 0x20bc5a90682 dead_5_c3 dead_5_c4))
private def dead_6_c0 : BST :=
  (.n 0xd969f2a30482 (.n 0xd969e3434202 (.n 0x1e2d3e30482 (.n 0x1b2d4830202 (.n 0x1b2d4430484 (.n 0x1b2d3e68b02 (.n 0x1b2d3e30487 .e .e) .e) (.n 0x1b2d4468684 (.n 0x1b2d4458709 .e .e) .e)) (.n 0x1b313e48484 (.n 0x1b2d5438487 (.n 0x1b2d4848684 .e .e) .e) (.n 0x1b313e68202 .e .e))) (.n 0xd568e1a24202 (.n 0x20ad3e34487 (.n 0x1e2d4838682 (.n 0x1e2d3e48689 .e .e) .e) (.n 0x20b13e24202 (.n 0x20ad5424202 .e .e) .e)) (.n 0xd969e2434484 (.n 0xd969e1c34487 (.n 0xd969e1824202 .e .e) .e) (.n 0xd969e2c38482 .e .e)))) (.n 0xd969f1c34486 (.n 0xd969f182c484 (.n 0xd969f1824202 (.n 0xd969f1824201 (.n 0xd969f1824182 .e .e) .e) (.n 0xd969f1824384 (.n 0xd969f1824382 .e .e) .e)) (.n 0xd969f1c34402 (.n 0xd969f1c30487 (.n 0xd969f1a30487 .e .e) .e) (.n 0xd969f1c34485 .e .e))) (.n 0xd969f2234484 (.n 0xd969f2030484 (.n 0xd969f1c34583 (.n 0xd969f1c34504 .e .e) .e) (.n 0xd969f2034484 .e .e)) (.n 0xd969f2434487 (.n 0xd969f2434483 (.n 0xd969f2430484 .e .e) .e) (.n 0xd969f2838482 .e .e))))) (.n 0xd969f3a68684 (.n 0xd969f3434182 (.n 0xd969f2c48689 (.n 0xd969f2c38481 (.n 0xd969f2c30482 (.n 0xd969f2a38482 .e .e) .e) (.n 0xd969f2c38589 (.n 0xd969f2c38487 .e .e) .e)) (.n 0xd969f3234202 (.n 0xd969f3230202 (.n 0xd969f2c48709 .e .e) .e) (.n 0xd969f3430202 .e .e))) (.n 0xd969f3458202 (.n 0xd969f3434487 (.n 0xd969f3434384 (.n 0xd969f3434201 .e .e) .e) (.n 0xd969f3448684 (.n 0xd969f3434584 .e .e) .e)) (.n 0xd969f3458702 (.n 0xd969f3458682 (.n 0xd969f3458482 .e .e) .e) (.n 0xd969f3a34484 .e .e)))) (.n 0xd96a22c38689 (.n 0xd96a21c34483 (.n 0xd96a21824202 (.n 0xd96a11c34484 (.n 0xd96a01c34484 .e .e) .e) (.n 0xd96a21c30484 (.n 0xd96a21a30484 .e .e) .e)) (.n 0xd96a22c38482 (.n 0xd96a22434484 (.n 0xd96a21c34487 .e .e) .e) (.n 0xd96a22c38484 .e .e))) (.n 0xd96a23e58709 (.n 0xd96a23438684 (.n 0xd96a23434484 (.n 0xd96a23434202 .e .e) .e) (.n 0xd96a23e30484 .e .e)) (.n 0xd96a41824202 (.n 0xd96a31c34202 (.n 0xd96a23e68684 .e .e) .e) (.n 0xd96a41a30202 .e .e))))))
private def dead_6_c1 : BST :=
  (.n 0xd981f1c24202 (.n 0xd96aa1c24201 (.n 0xd96a43434202 (.n 0xd96a42434202 (.n 0xd96a41c34384 (.n 0xd96a41c34201 (.n 0xd96a41c34182 .e .e) .e) (.n 0xd96a41c34584 (.n 0xd96a41c34487 .e .e) .e)) (.n 0xd96a42c38202 (.n 0xd96a42438684 (.n 0xd96a42434484 .e .e) .e) (.n 0xd96a42c38482 .e .e))) (.n 0xd96a81824202 (.n 0xd96a44438684 (.n 0xd96a43e48684 (.n 0xd96a43e30202 .e .e) .e) (.n 0xd96a64838684 (.n 0xd96a61c34484 .e .e) .e)) (.n 0xd96aa1824202 (.n 0xd96a91c24202 (.n 0xd96a81c24202 .e .e) .e) (.n 0xd96aa1c24182 .e .e)))) (.n 0xd96aa4438484 (.n 0xd96aa2438484 (.n 0xd96aa1c2c484 (.n 0xd96aa1c24384 (.n 0xd96aa1c24382 .e .e) .e) (.n 0xd96aa2434484 (.n 0xd96aa1c34487 .e .e) .e)) (.n 0xd96aa3438202 (.n 0xd96aa3434202 (.n 0xd96aa2c38482 .e .e) .e) (.n 0xd96aa3e38487 .e .e))) (.n 0xd97ad3e68682 (.n 0xd97ad3e30482 (.n 0xd971f1c34482 (.n 0xd96aa4838202 .e .e) .e) (.n 0xd97ad3e48689 .e .e)) (.n 0xd97ad5438482 (.n 0xd97ad4838682 (.n 0xd97ad4438689 .e .e) .e) (.n 0xd981f1824202 .e .e))))) (.n 0xd98af3e38482 (.n 0xd989f3424202 (.n 0xd989f1c2c484 (.n 0xd989f1c24182 (.n 0xd989f1824202 (.n 0xd989e1c24202 .e .e) .e) (.n 0xd989f1c24382 (.n 0xd989f1c24201 .e .e) .e)) (.n 0xd989f2438484 (.n 0xd989f2434484 (.n 0xd989f2424202 .e .e) .e) (.n 0xd989f2c38482 .e .e))) (.n 0xd98ad3e38487 (.n 0xd98a21c24202 (.n 0xd989f3438202 (.n 0xd989f3434202 .e .e) .e) (.n 0xd98aa1c24202 (.n 0xd98a41c24202 .e .e) .e)) (.n 0xd98ad4438484 (.n 0xd98ad3e68202 (.n 0xd98ad3e48484 .e .e) .e) (.n 0xd98ad4838202 .e .e)))) (.n 0xe5b0e1a24202 (.n 0xe1b2d3e58709 (.n 0xdd69f1c34484 (.n 0xd9a313e38482 (.n 0xd9a2d3e38482 .e .e) .e) (.n 0xe1b2d3e30484 (.n 0xe169e1c34484 .e .e) .e)) (.n 0xe1b2d5438484 (.n 0xe1b2d4838684 (.n 0xe1b2d3e68684 .e .e) .e) (.n 0xe1b313e38484 .e .e))) (.n 0xe9b2d3434202 (.n 0xe9b2d2434484 (.n 0xe9b2d1c34487 (.n 0xe9b2d1824202 .e .e) .e) (.n 0xe9b2d2c38482 .e .e)) (.n 0xed69f1c34482 (.n 0xe9b311c24202 (.n 0xe9b2f1c34482 .e .e) .e) (.n 0xf169e1c34482 .e .e))))))
private def dead_6_c2 : BST :=
  (.n 0x10569f1a24182 (.n 0xf16aa3e38482 (.n 0xf169f2438689 (.n 0xf169f1c34487 (.n 0xf169f1c30482 (.n 0xf169f1a30482 .e .e) (.n 0xf169f1c34481 .e .e)) (.n 0xf169f2434482 (.n 0xf169f1c34589 .e .e) (.n 0xf169f2434484 .e .e))) (.n 0xf16a23e38689 (.n 0xf169f3434202 (.n 0xf169f2c38482 .e .e) (.n 0xf169f3434482 .e .e)) (.n 0xf16a41c34482 (.n 0xf16a41c34202 .e .e) (.n 0xf16a43e38682 .e .e)))) (.n 0xf1c2d3e38689 (.n 0xf1b2d4438689 (.n 0xf1b2d3e30482 (.n 0xf18ad3e38482 .e .e) (.n 0xf1b2d3e48689 .e .e)) (.n 0xf1b2d5438482 (.n 0xf1b2d4838682 .e .e) (.n 0xf1b313e38482 .e .e))) (.n 0x10169f1824202 (.n 0xf9b2d3e38689 (.n 0xf1d2d1c34482 .e .e) (.n 0xf9e2d3e38689 .e .e)) (.n 0x10569e1a24202 (.n 0x10169f1a24202 .e .e) (.n 0x10569f1824202 .e .e))))) (.n 0x10589f1a24202 (.n 0x10569f2c38482 (.n 0x10569f1a2c484 (.n 0x10569f1a24382 (.n 0x10569f1a24201 .e .e) (.n 0x10569f1a24384 .e .e)) (.n 0x10569f2434484 (.n 0x10569f1c34487 .e .e) (.n 0x10569f2c34482 .e .e))) (.n 0x1056aa1a24202 (.n 0x1056a23e34484 (.n 0x10569f3434202 .e .e) (.n 0x1056a43e34202 .e .e)) (.n 0x1056aa3e24202 (.n 0x1056aa1c24202 .e .e) (.n 0x1057ad3e34482 .e .e)))) (.n 0x105c2d3e34484 (.n 0x105b2d4434484 (.n 0x1058ad3e24202 (.n 0x10589f1c24202 .e .e) (.n 0x105b2d3e34487 .e .e)) (.n 0x105b2d5424202 (.n 0x105b2d4834202 .e .e) (.n 0x105b313e24202 .e .e))) (.n 0x1120ad3e34484 (.n 0x105e2d3e34482 (.n 0x105d2d1a24202 .e .e) (.n 0x111b2d3e34484 .e .e)) (.n 0x11db311c24202 (.n 0x11db2d1c24202 .e .e) .e)))))
private def dead_6 : BST :=
  (.n 0xf169f1824202 (.n 0xd96a41c30202 dead_6_c0 dead_6_c1) dead_6_c2)
private def dead_7 : BST :=
  (.n 0x6cb4f921c34484 (.n 0x10569f1a24202 (.n 0xd96a21c34484 (.n 0xd969f2434484 (.n 0xd969f1c34487 (.n 0xd969f1824202 .e .e) .e) (.n 0xd969f3434202 (.n 0xd969f2c38482 .e .e) .e)) (.n 0xd989f1c24202 (.n 0xd96aa1c24202 (.n 0xd96a41c34202 .e .e) .e) (.n 0xf169f1c34482 .e .e))) (.n 0x6cb4f8e1a24201 (.n 0x6cb4f8e1824202 (.n 0x6cb4f8d1824202 (.n 0x6cb4f0e1a24202 .e .e) .e) (.n 0x6cb4f8e1a24182 .e .e)) (.n 0x6cb4f8e1a2c484 (.n 0x6cb4f8e1a24384 (.n 0x6cb4f8e1a24382 .e .e) .e) (.n 0x6cb4f921a24202 .e .e)))) (.n 0x6cb551f1c24202 (.n 0x6cb510e1a24202 (.n 0x6cb4f9a1a24202 (.n 0x6cb4f961c34482 (.n 0x6cb4f961c24202 .e .e) .e) (.n 0x6cb4f9a1c34202 .e .e)) (.n 0x6cb521f1c34202 (.n 0x6cb520e1a24202 (.n 0x6cb511f1c34484 .e .e) .e) (.n 0x6cb550e1a24202 .e .e))) (.n 0x74d968e1a24202 (.n 0x6cc569f1c24202 (.n 0x6cc4f8e1a24202 (.n 0x6cbd69f1c34482 .e .e) .e) (.n 0x70d969f1c34484 .e .e)) (.n 0x82b4f8e1a24202 (.n 0x78d969f1c34482 (.n 0x78b4f8e1a24202 .e .e) .e) (.n 0x82d969f1a24202 .e .e)))))
private def dead_8 : BST :=
  (.n 0x6cb4f8e1a24202 .e .e)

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
  | _ => .e

private theorem hvalid_0 : allBST (checkState dead_0 0) dead_1 = true := rfl
private theorem hvalid_1 : allBST (checkState dead_1 1) dead_2 = true := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_2 : allBST (checkState dead_2 2) dead_3 = true := by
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
private theorem hvalid_3 : allBST (checkState dead_3 3) dead_4 = true := by
  simp only [dead_4, allBST, hvalid_3_c0, hvalid_3_c1, Bool.and_true]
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
private theorem hvalid_4 : allBST (checkState dead_4 4) dead_5 = true := by
  simp only [dead_5, allBST, hvalid_4_c0, hvalid_4_c1, hvalid_4_c2, hvalid_4_c3, hvalid_4_c4, Bool.and_true]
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
private theorem hvalid_5 : allBST (checkState dead_5 5) dead_6 = true := by
  simp only [dead_6, allBST, hvalid_5_c0, hvalid_5_c1, hvalid_5_c2, Bool.and_true]
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6 : allBST (checkState dead_6 6) dead_7 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_7 : allBST (checkState dead_7 7) dead_8 = true := by
  decide +kernel

private theorem hvalid_all (r : ℕ) (hr : r < 8) :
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
  | n + 8 => omega

private def DeadCode (r : ℕ) (S : Finset W) : Prop :=
  ∃ code : ℕ, bstMem code (dead r) = true ∧ ((decode 10 code).map wireW).toFinset = S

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
    rw [decode_encode 10 _ hlen hball]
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

private theorem dead_sound : ∀ r ≤ 8, ∀ S : Finset W, DeadCode r S → ¬ live basicOps goal r S := by
  intro r
  induction r with
  | zero => intro _ S ⟨code, hmem, _⟩ _; simp [dead, dead_0, bstMem] at hmem
  | succ r ih =>
    intro hr S ⟨code, hmem, hS⟩ hl
    have hchk := allBST_mem (hvalid_all r (by omega)) hmem
    unfold checkState at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hchk
    rcases hchk with ⟨⟨⟨hsort, hnegoal⟩, hallB⟩, hpairs⟩
    set ids := decode 10 code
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
    decide (s.length ≤ 10) &&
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
    rw [decode_encode 10 _ hlen hb]
    rw [← hmap]
    ext u
    simp only [List.mem_toFinset, List.mem_map, mem_sortNat]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem all_front : rawInputs.sublists.all
    (fun l => decide (9 < l.length) || (cuts l != allP) || inDeadList (dead 8) l) = true := by
  decide +kernel

private theorem no_small (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hm : PEqualNP.MetaComplexity.Monotone2 C) (hs : C.size ≤ 12)
    (hr : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17335651080 (6 * i.val + j.val)) C) : False := by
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
  have hlen : decide (9 < l.length) = false := by simp; omega
  have hcutf : (cuts l != allP) = false := by simp [hcut]
  rw [hlen, hcutf] at hrow
  simp only [Bool.false_or] at hrow
  have hdc := inDeadList_sound hrow
  exact dead_sound 8 (le_refl _) S (hlS ▸ hdc) hl

end PEqualNP.Outside.V_meta_124526__k13_aux

theorem PEqualNP.Outside.V_meta_124526__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17335651080 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17335651080 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  refine ⟨?_, ?_⟩
  · exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [4, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [14, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [9, 18] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [20, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [16, 19] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [14, 21] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [22, 23] }], output := 24 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.Monotone2], by decide, by decide, by decide +kernel⟩
  · intro C hm _ hr
    by_contra hlt
    exact PEqualNP.Outside.V_meta_124526__k13_aux.no_small C hm (by omega) hr
