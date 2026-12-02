import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

/- Value unit L-meta-124961: the six-by-six table 18876303679 on one active row and one active column needs exactly 14
AND/OR/NOT gates of fan-in at most two with at most one NOT (FanInTwo, ReadsBack 12, notCount at most 1, Represents on
the 36 promised inputs).
* At most 14: the circuit `witness` below (14 gates, 1 NOT), found by our replica of the live-set search of this engine restricted to at most one
  NOT gate: 13 gates for rows 1 to 5, then one OR with the row-0 input (row 0 of the table is all ones), checked by decide.
* At least 14: no AND/OR/NOT circuit (any number of NOT gates) of at most 13 gates computes the table. The engine below
  is copied unchanged from the merged file PEqualNP.Outside.V_meta_125018__k14 (nsgnoah, pull request 140131), whose
  node forms are: SubRefuteFrom (a bound on a sub-rectangle from a subset of the input wires), RootFree with required
  root wires, rootFree_split (case split on whether one input wire is used), subRefuteFrom_mono, the cell-permutation
  transport transportA, checkNodeS, and the bOneG/bOneL/uOneG/uOneL factoring of the search step. It is built on the
  engine of the merged V_meta_125090__k12 (Caliko06, pull request 138251; the prove_node DAG of sub-rectangle nodes
  first in V_meta_124929__k13, Caliko06, pull request 137363), whose parts and the first merged file of each are:
  live sets with pair cuts (lewiswatson55, L_meta_515, pull request 539); NOT gates and tight cuts (jxtcman,
  L_meta_25630, pull request 38820); the kernel-search skeleton and the slack-one split cut (aenkod, L_meta_61005 /
  L_meta_62773 / L_meta_61869, pull requests 66046, 67580, 67525); the list-form live traces, the gate-order
  reduction of independent gates (liveStepPor, livePor, swap_or_shorten, exists_min_por), noptF and the packed
  sub-rectangle lanes (NlkIas9,
  V_meta_123978__k11, pull request 135372). Also studied for this generator: draj1e's merged V_meta_124785__k13 (pull
  request 140075: pair-row encoding, canonical-order search, per-root restriction plans, explicit tree expansion).
* The certificate (which sub-rectangle bounds, under which input subsets, which wire splits, which lanes) was made by
  our own generator (a replica of this search in C++ that chooses the splits and lanes); it has 266 search nodes and 31
  split nodes; roots of large nodes are checked in chunks (all_first / all_next).
* The top of the certificate follows the design of nsgnoah's V_meta_125018__k14: the full table is split on the
  wires of row 4 and column 1, and each of the four branches is closed by one 5x5 lane (bounded from the branch's own
  inputs), whose flat wires and the pair cuts leave no root.
-/
namespace PEqualNP.Outside.V_meta_124961__k14_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def reachAv : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => reachAv u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, reachAv u (insert z av0) av)

def stepOk (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)

def liveStep (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', liveStep bop uop s z s' ∧ liveTrace zs s'

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_subset {k : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u av0 av) (hb : build bop uop goal m av) :
    build bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using build_subset hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av := Or.inl h

theorem reachAv_snoc_bop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAv bop uop u av0 s) (hs : liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem compress_trace {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal zs s := by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    build bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)

theorem liveTrace_card {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ := ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPor (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', liveStepPor bop uop ls s z s' ∧ livePor z zs s'

variable {bop uop goal}

theorem livePor_to_trace {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal ls zs s) :
    liveTrace bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩

lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 z1 s1) (h2 : liveStep bop uop s1 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 z2 sm ∧ liveStep bop uop sm z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]

def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False

lemma listLex_irrefl : ∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl

lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩

lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'

def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, liveStep bop uop s0 z sm ∧ traceReach bop uop zs sm s

lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : traceReach bop uop q s1 s2) :
    traceReach bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveStep bop uop s1 z s2) :
    traceReach bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩

lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveTrace bop uop goal q s1) :
    liveTrace bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p s0 s) :
    reachAv bop uop p.length av0 s := by
  have h0 : reachAv bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u av0 s1 → traceReach bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h

lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx s0 s →
      liveTrace bop uop goal sfx s →
      livePor bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ s_prev, traceReach bop uop prev_rev.reverse s0 s_prev ∧ liveStep bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, traceReach bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, traceReach bop uop L s_cur s_prev ∧ liveStep bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold traceReach at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold traceReach at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, liveStep bop uop s_cur u sm ∧ traceReach bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : reachAv bop uop prev_rev.reverse.length av0 s' :=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : liveTrace bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : build bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : liveTrace bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩

theorem exists_min_por {k : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor

end Por

section Lists

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

theorem all_map_eq {α β : Type} (L : List α) (g : α → β) (f : β → Bool)
    (h : (L.map g).all f = true) : L.all (fun x => f (g x)) = true := by
  simpa [List.all_map] using h

theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h

theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)

theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc

lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

end Lists

section BitPacked

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63

lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]

lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp

lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

lemma laneVal_lt64 (x l : ℕ) : laneVal x l < 64 := by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)

lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : laneVal x l = 0 := by
  rw [laneVal_eq]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]

lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L

def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest

lemma packedGuard_lt (L : ℕ) : packedGuard L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold packedGuard; rw [Nat.pow_succ, Nat.mul_comm]; omega

lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (packedGuard L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold packedGuard
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩

lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx

lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy

end BitPacked

section MaskOps

def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av

lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp

lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp

lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩

lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩

def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')

lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp

theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a', ha', z &&& M', hz', hb'⟩)⟩

end MaskOps

section Encoding

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)

lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]

lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]

lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]

lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩

end Encoding

structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

structure St where
  ls : ℕ
  pz : ℕ
  ws : List W
  deriving DecidableEq

section FastEval

def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n

def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl

def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d

def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws

def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)

def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws

theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp

def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)

theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]

def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc

theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws

theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]

def reach1W (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
           (orB (Nat.beq ab ngoal)
           (orB (Nat.beq aob ngoal)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) target)
                (orB (Nat.beq (Nat.lor na b.tt) target)
                (orB (Nat.beq (Nat.land a.tt nb) target)
                     (Nat.beq (Nat.lor a.tt nb) target))))))))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws

def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]

def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT

def bOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))

def bOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (bOneG m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (bOneL cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (porOk ls a.tt b.tt tt)

def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut

def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))

def uOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (uOneG m60 guard d maxNext sz next a preCut pre post tt pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (uOneL cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (porOk1 ls a.tt tt)

def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut

def stepF (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ => stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)

def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)

def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]

theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp

def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])

def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)

def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])

def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))

def kidsL (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne bOneL bOneG kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]

theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne uOneL uOneG kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]

theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws = true
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsL cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws

def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)

end FastEval

section Soundness

def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)

structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
  sub : w.tt &&& M = w.tt
  hlo : w.lo = loOf pairs w.tt
  hhi : w.hi = hiOf pairs w.tt
  hs1 : w.s1 = w.lo ^^^ w.hi
  hs0 : w.s0 = w.lo &&& w.s1
  ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
  hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
  hc : w.c = w.a ||| w.b

lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)

lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]

lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]

lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]

lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4

lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp

lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩

lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]

lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma reach1W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {target} at htl
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hx, hae]

lemma reach2W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {target} at htl
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard : rest1.card ≤ 1 := by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega

def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum

lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht

def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAv_build hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega

lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq

lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, av, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := livePor_to_trace htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInv avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes k pz ws →
      livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws = true
        have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest

def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest

lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩

end Soundness

section CircP

def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 18876303679

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM M)

def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)

def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩

def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)

def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 13 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (18 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (18876303679 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

def swapGateWord (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))

theorem swapGateWord_bit (i j w k : Nat) :
    (swapGateWord i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [swapGateWord]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h.symm
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold swapGateWord
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]

def permGateWord : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => swapGateWord i j (permGateWord xs w)

def permGateIndex : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (permGateIndex xs)

theorem permGateWord_bit (xs : List (Nat × Nat)) (w k : Nat) :
    (permGateWord xs w).testBit k = w.testBit (permGateIndex xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)

theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (permGateWord xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (permGateIndex xs).surjective k
  simpa only [permGateWord_bit] using congrArg (fun z : Nat => z.testBit j) eq

theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a &&& b) = permGateWord xs a &&& permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_land]

theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_lor]

theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_xor]

theorem permGateWord_zero (xs : List (Nat × Nat)) : permGateWord xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [permGateWord_bit]

theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    build (bopM m) (uopM m) g k s →
    build (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k (s.image (permGateWord xs)) := by
  let f := permGateWord xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : Nat} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩)
    · exact Or.inl (ih s skip)
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih _ next
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih _ next

def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefuteFrom (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avMA M A)

def maskList : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: maskList xs (am / 2) else maskList xs (am / 2)

def inpA (am : ℕ) : List ℕ := maskList INP_ALL am

theorem subRefuteFrom_all {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M INP_ALL k := h

theorem subRefute_of_all {M k : ℕ} (h : SubRefuteFrom M INP_ALL k) : SubRefute M k := h

theorem avMA_mono {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA M A ⊆ avMA M A' := by
  intro x hx
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
  exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩

theorem subRefuteFrom_mono' {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  fun hb => h' (build_subset hb (avMA_mono h))

theorem subRefuteFrom_mono {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  subRefuteFrom_mono' (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'

theorem maskList_sub (L : List ℕ) : ∀ (am a : ℕ), a ∈ maskList L am → a ∈ L := by
  induction L with
  | nil => intro am a ha; simp [maskList] at ha
  | cons x xs ih =>
    intro am a ha
    simp only [maskList] at ha
    split_ifs at ha
    · rcases List.mem_cons.mp ha with rfl | h'
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
    · exact List.mem_cons.mpr (Or.inr (ih _ _ ha))

theorem subRefuteFrom_of_full (am : ℕ) {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M (inpA am) k :=
  subRefuteFrom_mono' (fun a ha => maskList_sub INP_ALL am a ha) h

theorem ball_full (am : ℕ) {lanes : List (ℕ × ℕ)} (h : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1)) :
    ∀ p ∈ lanes, SubRefuteFrom p.1 (inpA am) (p.2 - 1) :=
  fun p hp => subRefuteFrom_of_full am (h p hp)

def RootFree (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) 0 zs S

theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : RootFree M A K []) :
    SubRefuteFrom M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor

theorem rootFree_split (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
    (hA : A.all (fun a => a == w || A'.contains a) = true)
    (h1 : RootFree M A' K req) (h2 : RootFree M A K (w :: req)) : RootFree M A K req := by
  intro zs S hle hS hreq hpor
  by_cases hw : w &&& M ∈ S
  · refine h2 zs S hle hS ?_ hpor
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hw
    · exact hreq r hr'
  · refine h1 zs S hle ?_ hreq hpor
    intro x hx
    have hxA := hS hx
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hxA ⊢
    obtain ⟨⟨a, ha, rfl⟩, h0, h1'⟩ := hxA
    refine ⟨⟨a, ?_, rfl⟩, h0, h1'⟩
    have hb := List.all_eq_true.mp hA a ha
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hb
    rcases hb with rfl | hmem
    · exact absurd hx hw
    · exact hmem

def reqIn (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))

def mkInpwA (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNodeA (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 13 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (18 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)

theorem prove_rootFree {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 18 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

theorem filter_reqIn_nil (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => reqIn M [] l && p l) = L.filter p := by
  have h : (fun l => reqIn M [] l && p l) = p := by
    funext l; simp [reqIn]
  rw [h]

theorem prove_submatA {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K := by
  refine subRefuteFrom_of_rootFree (prove_rootFree (req := []) hchk hL ?_)
  rw [filter_reqIn_nil]; exact hRoots

theorem transportA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : permGateWord xs M = M')
    (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMA M A).image (permGateWord xs) = avMA M' A')
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  intro hb
  have hb' := permGateWord_build xs M (TARGET_FULL &&& M) k (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'

theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) hchk hL hRoots

def checkNodeS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 13 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (18 + K))

theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    checkNodeA M target ngoal m60 guard binit K lanes inpw A =
      (checkNodeS M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl

theorem dedupNat_mem : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ dedupNat xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [dedupNat]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [dedupNat, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [dedupNat, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto

theorem dedupNat_nodup : ∀ (xs acc : List ℕ), acc.Nodup → (dedupNat xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [dedupNat]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [dedupNat, if_pos hc]; exact ih acc h
    · rw [dedupNat, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)

theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl

theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]

theorem mkInpwA_tt (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (mkInpwA M target lanes A).map W.tt =
      dedupNat ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _

theorem checkW_mkW {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    checkW M pairs lanes (mkW pairs lanes y) = true := by
  have e : checkW M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (packFlatA y lanes) (packFlatA y lanes) && Nat.beq (packFlatB y lanes) (packFlatB y lanes) &&
      Nat.beq (Nat.lor (packFlatA y lanes) (packFlatB y lanes))
        (Nat.lor (packFlatA y lanes) (packFlatB y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]

theorem mem_mkInpwA {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ mkInpwA M target lanes A) :
    ∃ x ∈ A, w = mkW (mkPairs M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [mkInpwA, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (dedupNat_mem _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩

theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : checkNodeS M target ngoal m60 guard binit K lanes = true) :
    checkNodeA M target ngoal m60 guard binit K lanes (mkInpwA M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((mkInpwA M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem prove_submatS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes INP_ALL).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) (checkNodeA_mk hchk) hL hRoots

theorem prove_submatAS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  prove_submatA (checkNodeA_mk hchk) hL hRoots

theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots

theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl

theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)

-- shorthands for the root list and the search of a node (reducible, unfolded to the merged file's own forms)
abbrev RR (M : ℕ) (req : List ℕ) (m60 guard binit K : ℕ) (I : List W) : List St :=
  (I.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map (fun l => ⟨0, Nat.sub binit (sumC l), l⟩)
abbrev FF (M t ng m60 guard k : ℕ) (s : St) : Bool := !noptF M t ng m60 guard k s.ls s.pz s.ws
abbrev L296 : List (ℕ × ℕ) := []
abbrev f296 : ℕ → St → Bool := FF 52357693440 17716805632 34640887808 32767 0
abbrev r296 : List St := RR 52357693440 [] 32767 0 0 5 (mkInpwA 52357693440 17716805632 L296 (inpA 3055))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c296 : checkNodeS 52357693440 17716805632 34640887808 32767 0 0 5 L296 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o296 : r296.all (f296 5) = true := by decide +kernel
lemma u296 : RootFree 52357693440 (inpA 3055) 5 [] := prove_rootFreeS c296 ball_nil o296
lemma s296 : SubRefuteFrom 52357693440 (inpA 3055) 5 := subRefuteFrom_of_rootFree u296
abbrev L295 : List (ℕ × ℕ) := []
abbrev f295 : ℕ → St → Bool := FF 43631411200 536903680 43094507520 4095 0
abbrev r295 : List St := RR 43631411200 [] 4095 0 0 5 (mkInpwA 43631411200 536903680 L295 (inpA 3567))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c295 : checkNodeS 43631411200 536903680 43094507520 4095 0 0 5 L295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o295 : r295.all (f295 5) = true := by decide +kernel
lemma u295 : RootFree 43631411200 (inpA 3567) 5 [] := prove_rootFreeS c295 ball_nil o295
lemma s295 : SubRefuteFrom 43631411200 (inpA 3567) 5 := subRefuteFrom_of_rootFree u295
abbrev L294 : List (ℕ × ℕ) := []
abbrev f294 : ℕ → St → Bool := FF 12884951820 33036 12884918784 65535 0
abbrev r294 : List St := RR 12884951820 [] 65535 0 0 5 (mkInpwA 12884951820 33036 L294 (inpA 3838))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c294 : checkNodeS 12884951820 33036 12884918784 65535 0 0 5 L294 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o294 : r294.all (f294 5) = true := by decide +kernel
lemma u294 : RootFree 12884951820 (inpA 3838) 5 [] := prove_rootFreeS c294 ball_nil o294
lemma s294 : SubRefuteFrom 12884951820 (inpA 3838) 5 := subRefuteFrom_of_rootFree u294
abbrev L293 : List (ℕ × ℕ) := []
abbrev f293 : ℕ → St → Bool := FF 5368729925 1073742085 4294987840 65535 0
abbrev r293 : List St := RR 5368729925 [] 65535 0 0 5 (mkInpwA 5368729925 1073742085 L293 (inpA 3838))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c293 : checkNodeS 5368729925 1073742085 4294987840 65535 0 0 5 L293 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o293 : r293.all (f293 5) = true := by decide +kernel
lemma u293 : RootFree 5368729925 (inpA 3838) 5 [] := prove_rootFreeS c293 ball_nil o293
lemma s293 : SubRefuteFrom 5368729925 (inpA 3838) 5 := subRefuteFrom_of_rootFree u293
abbrev L292 : List (ℕ × ℕ) := []
abbrev f292 : ℕ → St → Bool := FF 12782640 67632 12715008 65535 0
abbrev r292 : List St := RR 12782640 [] 65535 0 0 5 (mkInpwA 12782640 67632 L292 (inpA 3070))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c292 : checkNodeS 12782640 67632 12715008 65535 0 0 5 L292 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o292 : r292.all (f292 5) = true := by decide +kernel
lemma u292 : RootFree 12782640 (inpA 3070) 5 [] := prove_rootFreeS c292 ball_nil o292
lemma s292 : SubRefuteFrom 12782640 (inpA 3070) 5 := subRefuteFrom_of_rootFree u292
abbrev L291 : List (ℕ × ℕ) := []
abbrev f291 : ℕ → St → Bool := FF 9054370 526370 8528000 65535 0
abbrev r291 : List St := RR 9054370 [] 65535 0 0 5 (mkInpwA 9054370 526370 L291 (inpA 3966))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c291 : checkNodeS 9054370 526370 8528000 65535 0 0 5 L291 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o291 : r291.all (f291 5) = true := by decide +kernel
lemma u291 : RootFree 9054370 (inpA 3966) 5 [] := prove_rootFreeS c291 ball_nil o291
lemma s291 : SubRefuteFrom 9054370 (inpA 3966) 5 := subRefuteFrom_of_rootFree u291
abbrev L290 : List (ℕ × ℕ) := []
abbrev f290 : ℕ → St → Bool := FF 4527185 327697 4199488 65535 0
abbrev r290 : List St := RR 4527185 [] 65535 0 0 5 (mkInpwA 4527185 327697 L290 (inpA 3070))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c290 : checkNodeS 4527185 327697 4199488 65535 0 0 5 L290 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o290 : r290.all (f290 5) = true := by decide +kernel
lemma u290 : RootFree 4527185 (inpA 3070) 5 [] := prove_rootFreeS c290 ball_nil o290
lemma s290 : SubRefuteFrom 4527185 (inpA 3070) 5 := subRefuteFrom_of_rootFree u290
abbrev L289 : List (ℕ × ℕ) := []
abbrev f289 : ℕ → St → Bool := FF 2663050 557066 2105984 65535 0
abbrev r289 : List St := RR 2663050 [] 65535 0 0 5 (mkInpwA 2663050 557066 L289 (inpA 3966))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c289 : checkNodeS 2663050 557066 2105984 65535 0 0 5 L289 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o289 : r289.all (f289 5) = true := by decide +kernel
lemma u289 : RootFree 2663050 (inpA 3966) 5 [] := prove_rootFreeS c289 ball_nil o289
lemma s289 : SubRefuteFrom 2663050 (inpA 3966) 5 := subRefuteFrom_of_rootFree u289
abbrev L288 : List (ℕ × ℕ) := []
abbrev f288 : ℕ → St → Bool := FF 52357693440 17716805632 34640887808 32767 0
abbrev r288 : List St := RR 52357693440 [] 32767 0 0 5 (mkInpwA 52357693440 17716805632 L288 (inpA 4079))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c288 : checkNodeS 52357693440 17716805632 34640887808 32767 0 0 5 L288 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288 : r288.all (f288 5) = true := by decide +kernel
lemma u288 : RootFree 52357693440 (inpA 4079) 5 [] := prove_rootFreeS c288 ball_nil o288
lemma s288 : SubRefuteFrom 52357693440 (inpA 4079) 5 := subRefuteFrom_of_rootFree u288
abbrev L287 : List (ℕ × ℕ) := []
abbrev f287 : ℕ → St → Bool := FF 43631411200 536903680 43094507520 4095 0
abbrev r287 : List St := RR 43631411200 [] 4095 0 0 5 (mkInpwA 43631411200 536903680 L287 (inpA 4079))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c287 : checkNodeS 43631411200 536903680 43094507520 4095 0 0 5 L287 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o287 : r287.all (f287 5) = true := by decide +kernel
lemma u287 : RootFree 43631411200 (inpA 4079) 5 [] := prove_rootFreeS c287 ball_nil o287
lemma s287 : SubRefuteFrom 43631411200 (inpA 4079) 5 := subRefuteFrom_of_rootFree u287
abbrev L286 : List (ℕ × ℕ) := []
abbrev f286 : ℕ → St → Bool := FF 62292230144 17180393472 45111836672 4095 0
abbrev r286 : List St := RR 62292230144 [] 4095 0 0 5 (mkInpwA 62292230144 17180393472 L286 (inpA 3967))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c286 : checkNodeS 62292230144 17180393472 45111836672 4095 0 0 5 L286 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o286 : r286.all (f286 5) = true := by decide +kernel
lemma u286 : RootFree 62292230144 (inpA 3967) 5 [] := prove_rootFreeS c286 ball_nil o286
lemma s286 : SubRefuteFrom 62292230144 (inpA 3967) 5 := subRefuteFrom_of_rootFree u286
abbrev L285 : List (ℕ × ℕ) := []
abbrev f285 : ℕ → St → Bool := FF 15441920 622592 14819328 32767 0
abbrev r285 : List St := RR 15441920 [] 32767 0 0 5 (mkInpwA 15441920 622592 L285 (inpA 3967))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c285 : checkNodeS 15441920 622592 14819328 32767 0 0 5 L285 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o285 : r285.all (f285 5) = true := by decide +kernel
lemma u285 : RootFree 15441920 (inpA 3967) 5 [] := prove_rootFreeS c285 ball_nil o285
lemma s285 : SubRefuteFrom 15441920 (inpA 3967) 5 := subRefuteFrom_of_rootFree u285
abbrev L284 : List (ℕ × ℕ) := []
abbrev f284 : ℕ → St → Bool := FF 15208064 526336 14681728 4095 0
abbrev r284 : List St := RR 15208064 [] 4095 0 0 5 (mkInpwA 15208064 526336 L284 (inpA 3967))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c284 : checkNodeS 15208064 526336 14681728 4095 0 0 5 L284 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o284 : r284.all (f284 5) = true := by decide +kernel
lemma u284 : RootFree 15208064 (inpA 3967) 5 [] := prove_rootFreeS c284 ball_nil o284
lemma s284 : SubRefuteFrom 15208064 (inpA 3967) 5 := subRefuteFrom_of_rootFree u284
abbrev L283 : List (ℕ × ℕ) := []
abbrev f283 : ℕ → St → Bool := FF 61083746304 17716740096 43367006208 16383 0
abbrev r283 : List St := RR 61083746304 [] 16383 0 0 5 (mkInpwA 61083746304 17716740096 L283 (inpA 3055))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c283 : checkNodeS 61083746304 17716740096 43367006208 16383 0 0 5 L283 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o283 : r283.all (f283 5) = true := by decide +kernel
lemma u283 : RootFree 61083746304 (inpA 3055) 5 [] := prove_rootFreeS c283 ball_nil o283
lemma s283 : SubRefuteFrom 61083746304 (inpA 3055) 5 := subRefuteFrom_of_rootFree u283
abbrev L282 : List (ℕ × ℕ) := []
abbrev f282 : ℕ → St → Bool := FF 56720621568 17784897536 38935724032 1048575 0
abbrev r282 : List St := RR 56720621568 [] 1048575 0 0 6 (mkInpwA 56720621568 17784897536 L282 (inpA 3055))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c282 : checkNodeS 56720621568 17784897536 38935724032 1048575 0 0 6 L282 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o282 : r282.all (f282 6) = true := by decide +kernel
lemma u282 : RootFree 56720621568 (inpA 3055) 6 [] := prove_rootFreeS c282 ball_nil o282
lemma s282 : SubRefuteFrom 56720621568 (inpA 3055) 6 := subRefuteFrom_of_rootFree u282
abbrev L281 : List (ℕ × ℕ) := []
abbrev f281 : ℕ → St → Bool := FF 61069295616 17716838400 43352457216 1048575 0
abbrev r281 : List St := RR 61069295616 [] 1048575 0 0 6 (mkInpwA 61069295616 17716838400 L281 (inpA 3567))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c281 : checkNodeS 61069295616 17716838400 43352457216 1048575 0 0 6 L281 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o281 : r281.all (f281 6) = true := by decide +kernel
lemma u281 : RootFree 61069295616 (inpA 3567) 6 [] := prove_rootFreeS c281 ball_nil o281
lemma s281 : SubRefuteFrom 61069295616 (inpA 3567) 6 := subRefuteFrom_of_rootFree u281
abbrev L280 : List (ℕ × ℕ) := []
abbrev f280 : ℕ → St → Bool := FF 61069295616 17716838400 43352457216 1048575 0
abbrev r280 : List St := RR 61069295616 [] 1048575 0 0 6 (mkInpwA 61069295616 17716838400 L280 (inpA 3055))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c280 : checkNodeS 61069295616 17716838400 43352457216 1048575 0 0 6 L280 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o280 : r280.all (f280 6) = true := by decide +kernel
lemma u280 : RootFree 61069295616 (inpA 3055) 6 [] := prove_rootFreeS c280 ball_nil o280
lemma s280 : SubRefuteFrom 61069295616 (inpA 3055) 6 := subRefuteFrom_of_rootFree u280
abbrev L279 : List (ℕ × ℕ) := []
abbrev f279 : ℕ → St → Bool := FF 61069295616 17716838400 43352457216 1048575 0
abbrev r279 : List St := RR 61069295616 [] 1048575 0 0 7 (mkInpwA 61069295616 17716838400 L279 (inpA 2031))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c279 : checkNodeS 61069295616 17716838400 43352457216 1048575 0 0 7 L279 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o279 : r279.all (f279 7) = true := by decide +kernel
lemma u279 : RootFree 61069295616 (inpA 2031) 7 [] := prove_rootFreeS c279 ball_nil o279
lemma s279 : SubRefuteFrom 61069295616 (inpA 2031) 7 := subRefuteFrom_of_rootFree u279
abbrev L278 : List (ℕ × ℕ) := []
abbrev f278 : ℕ → St → Bool := FF 56707203072 17783914496 38923288576 1048575 0
abbrev r278 : List St := RR 56707203072 [] 1048575 0 0 5 (mkInpwA 56707203072 17783914496 L278 (inpA 3055))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c278 : checkNodeS 56707203072 17783914496 38923288576 1048575 0 0 5 L278 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o278 : r278.all (f278 5) = true := by decide +kernel
lemma u278 : RootFree 56707203072 (inpA 3055) 5 [] := prove_rootFreeS c278 ball_nil o278
lemma s278 : SubRefuteFrom 56707203072 (inpA 3055) 5 := subRefuteFrom_of_rootFree u278
abbrev L277 : List (ℕ × ℕ) := []
abbrev f277 : ℕ → St → Bool := FF 30534647808 17247076352 13287571456 1048575 0
abbrev r277 : List St := RR 30534647808 [] 1048575 0 0 7 (mkInpwA 30534647808 17247076352 L277 (inpA 3823))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c277 : checkNodeS 30534647808 17247076352 13287571456 1048575 0 0 7 L277 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o277 : r277.all (f277 7) = true := by decide +kernel
lemma u277 : RootFree 30534647808 (inpA 3823) 7 [] := prove_rootFreeS c277 ball_nil o277
lemma s277 : SubRefuteFrom 30534647808 (inpA 3823) 7 := subRefuteFrom_of_rootFree u277
abbrev L276 : List (ℕ × ℕ) := []
abbrev f276 : ℕ → St → Bool := FF 30534647808 17247076352 13287571456 1048575 0
abbrev r276 : List St := RR 30534647808 [] 1048575 0 0 6 (mkInpwA 30534647808 17247076352 L276 (inpA 3567))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c276 : checkNodeS 30534647808 17247076352 13287571456 1048575 0 0 6 L276 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o276 : r276.all (f276 6) = true := by decide +kernel
lemma u276 : RootFree 30534647808 (inpA 3567) 6 [] := prove_rootFreeS c276 ball_nil o276
lemma s276 : SubRefuteFrom 30534647808 (inpA 3567) 6 := subRefuteFrom_of_rootFree u276
abbrev L275 : List (ℕ × ℕ) := []
abbrev f275 : ℕ → St → Bool := FF 30534647808 17247076352 13287571456 1048575 0
abbrev r275 : List St := RR 30534647808 [] 1048575 0 0 6 (mkInpwA 30534647808 17247076352 L275 (inpA 3055))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c275 : checkNodeS 30534647808 17247076352 13287571456 1048575 0 0 6 L275 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o275 : r275.all (f275 6) = true := by decide +kernel
lemma u275 : RootFree 30534647808 (inpA 3055) 6 [] := prove_rootFreeS c275 ball_nil o275
lemma s275 : SubRefuteFrom 30534647808 (inpA 3055) 6 := subRefuteFrom_of_rootFree u275
abbrev L274 : List (ℕ × ℕ) := []
abbrev f274 : ℕ → St → Bool := FF 27924209664 17180491776 10743717888 1048575 0
abbrev r274 : List St := RR 27924209664 [] 1048575 0 0 7 (mkInpwA 27924209664 17180491776 L274 (inpA 3959))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c274 : checkNodeS 27924209664 17180491776 10743717888 1048575 0 0 7 L274 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o274 : r274.all (f274 7) = true := by decide +kernel
lemma u274 : RootFree 27924209664 (inpA 3959) 7 [] := prove_rootFreeS c274 ball_nil o274
lemma s274 : SubRefuteFrom 27924209664 (inpA 3959) 7 := subRefuteFrom_of_rootFree u274
abbrev L273 : List (ℕ × ℕ) := []
abbrev f273 : ℕ → St → Bool := FF 53700201600 17180395520 36519806080 262143 0
abbrev r273 : List St := RR 53700201600 [] 262143 0 0 7 (mkInpwA 53700201600 17180395520 L273 (inpA 3935))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c273 : checkNodeS 53700201600 17180395520 36519806080 262143 0 0 7 L273 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o273 : r273.all (f273 7) = true := by decide +kernel
lemma u273 : RootFree 53700201600 (inpA 3935) 7 [] := prove_rootFreeS c273 ball_nil o273
lemma s273 : SubRefuteFrom 53700201600 (inpA 3935) 7 := subRefuteFrom_of_rootFree u273
abbrev L272 : List (ℕ × ℕ) := []
abbrev f272 : ℕ → St → Bool := FF 52613553216 18253678592 34359874624 1048575 0
abbrev r272 : List St := RR 52613553216 [] 1048575 0 0 7 (mkInpwA 52613553216 18253678592 L272 (inpA 2045))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c272 : checkNodeS 52613553216 18253678592 34359874624 1048575 0 0 7 L272 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o272 : r272.all (f272 7) = true := by decide +kernel
lemma u272 : RootFree 52613553216 (inpA 2045) 7 [] := prove_rootFreeS c272 ball_nil o272
lemma s272 : SubRefuteFrom 52613553216 (inpA 2045) 7 := subRefuteFrom_of_rootFree u272
abbrev L271 : List (ℕ × ℕ) := []
abbrev f271 : ℕ → St → Bool := FF 13958697792 1073774848 12884922944 262143 0
abbrev r271 : List St := RR 13958697792 [] 262143 0 0 7 (mkInpwA 13958697792 1073774848 L271 (inpA 3581))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c271 : checkNodeS 13958697792 1073774848 12884922944 262143 0 0 7 L271 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o271 : r271.all (f271 7) = true := by decide +kernel
lemma u271 : RootFree 13958697792 (inpA 3581) 7 [] := prove_rootFreeS c271 ball_nil o271
lemma s271 : SubRefuteFrom 13958697792 (inpA 3581) 7 := subRefuteFrom_of_rootFree u271
abbrev L270 : List (ℕ × ℕ) := []
abbrev f270 : ℕ → St → Bool := FF 13958697792 1073774848 12884922944 262143 0
abbrev r270 : List St := RR 13958697792 [] 262143 0 0 7 (mkInpwA 13958697792 1073774848 L270 (inpA 3551))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c270 : checkNodeS 13958697792 1073774848 12884922944 262143 0 0 7 L270 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o270 : r270.all (f270 7) = true := by decide +kernel
lemma u270 : RootFree 13958697792 (inpA 3551) 7 [] := prove_rootFreeS c270 ball_nil o270
lemma s270 : SubRefuteFrom 13958697792 (inpA 3551) 7 := subRefuteFrom_of_rootFree u270
abbrev L269 : List (ℕ × ℕ) := []
abbrev f269 : ℕ → St → Bool := FF 13958644557 1073742093 12884902464 1048575 0
abbrev r269 : List St := RR 13958644557 [] 1048575 0 0 5 (mkInpwA 13958644557 1073742093 L269 (inpA 3838))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c269 : checkNodeS 13958644557 1073742093 12884902464 1048575 0 0 5 L269 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o269 : r269.all (f269 5) = true := by decide +kernel
lemma u269 : RootFree 13958644557 (inpA 3838) 5 [] := prove_rootFreeS c269 ball_nil o269
lemma s269 : SubRefuteFrom 13958644557 (inpA 3838) 5 := subRefuteFrom_of_rootFree u269
abbrev L268 : List (ℕ × ℕ) := []
abbrev f268 : ℕ → St → Bool := FF 886259712 605093888 281165824 1048575 0
abbrev r268 : List St := RR 886259712 [] 1048575 0 0 6 (mkInpwA 886259712 605093888 L268 (inpA 3055))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c268 : checkNodeS 886259712 605093888 281165824 1048575 0 0 6 L268 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o268 : r268.all (f268 6) = true := by decide +kernel
lemma u268 : RootFree 886259712 (inpA 3055) 6 [] := prove_rootFreeS c268 ball_nil o268
lemma s268 : SubRefuteFrom 886259712 (inpA 3055) 6 := subRefuteFrom_of_rootFree u268
abbrev L267 : List (ℕ × ℕ) := []
abbrev f267 : ℕ → St → Bool := FF 749912064 605061120 144850944 1048575 0
abbrev r267 : List St := RR 749912064 [] 1048575 0 0 6 (mkInpwA 749912064 605061120 L267 (inpA 3567))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c267 : checkNodeS 749912064 605061120 144850944 1048575 0 0 6 L267 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o267 : r267.all (f267 6) = true := by decide +kernel
lemma u267 : RootFree 749912064 (inpA 3567) 6 [] := prove_rootFreeS c267 ball_nil o267
lemma s267 : SubRefuteFrom 749912064 (inpA 3567) 6 := subRefuteFrom_of_rootFree u267
abbrev L266 : List (ℕ × ℕ) := []
abbrev f266 : ℕ → St → Bool := FF 715825152 537427968 178397184 262143 0
abbrev r266 : List St := RR 715825152 [] 262143 0 0 7 (mkInpwA 715825152 537427968 L266 (inpA 3951))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c266 : checkNodeS 715825152 537427968 178397184 262143 0 0 7 L266 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o266 : r266.all (f266 7) = true := by decide +kernel
lemma u266 : RootFree 715825152 (inpA 3951) 7 [] := prove_rootFreeS c266 ball_nil o266
lemma s266 : SubRefuteFrom 715825152 (inpA 3951) 7 := subRefuteFrom_of_rootFree u266
abbrev L265 : List (ℕ × ℕ) := []
abbrev f265 : ℕ → St → Bool := FF 13048896 329728 12719168 262143 0
abbrev r265 : List St := RR 13048896 [] 262143 0 0 7 (mkInpwA 13048896 329728 L265 (inpA 2043))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c265 : checkNodeS 13048896 329728 12719168 262143 0 0 7 L265 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o265 : r265.all (f265 7) = true := by decide +kernel
lemma u265 : RootFree 13048896 (inpA 2043) 7 [] := prove_rootFreeS c265 ball_nil o265
lemma s265 : SubRefuteFrom 13048896 (inpA 2043) 7 := subRefuteFrom_of_rootFree u265
abbrev L264 : List (ℕ × ℕ) := []
abbrev f264 : ℕ → St → Bool := FF 13048896 329728 12719168 262143 0
abbrev r264 : List St := RR 13048896 [] 262143 0 0 7 (mkInpwA 13048896 329728 L264 (inpA 2039))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c264 : checkNodeS 13048896 329728 12719168 262143 0 0 7 L264 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o264 : r264.all (f264 7) = true := by decide +kernel
lemma u264 : RootFree 13048896 (inpA 2039) 7 [] := prove_rootFreeS c264 ball_nil o264
lemma s264 : SubRefuteFrom 13048896 (inpA 2039) 7 := subRefuteFrom_of_rootFree u264
abbrev L263 : List (ℕ × ℕ) := []
abbrev f263 : ℕ → St → Bool := FF 11184768 559104 10625664 262143 0
abbrev r263 : List St := RR 11184768 [] 262143 0 0 7 (mkInpwA 11184768 559104 L263 (inpA 3965))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c263 : checkNodeS 11184768 559104 10625664 262143 0 0 7 L263 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o263 : r263.all (f263 7) = true := by decide +kernel
lemma u263 : RootFree 11184768 (inpA 3965) 7 [] := prove_rootFreeS c263 ball_nil o263
lemma s263 : SubRefuteFrom 11184768 (inpA 3965) 7 := subRefuteFrom_of_rootFree u263
abbrev L262 : List (ℕ × ℕ) := []
abbrev f262 : ℕ → St → Bool := FF 11184768 559104 10625664 262143 0
abbrev r262 : List St := RR 11184768 [] 262143 0 0 7 (mkInpwA 11184768 559104 L262 (inpA 3963))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c262 : checkNodeS 11184768 559104 10625664 262143 0 0 7 L262 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o262 : r262.all (f262 7) = true := by decide +kernel
lemma u262 : RootFree 11184768 (inpA 3963) 7 [] := prove_rootFreeS c262 ball_nil o262
lemma s262 : SubRefuteFrom 11184768 (inpA 3963) 7 := subRefuteFrom_of_rootFree u262
abbrev L261 : List (ℕ × ℕ) := []
abbrev f261 : ℕ → St → Bool := FF 3461952 1343744 2118208 1048575 0
abbrev r261 : List St := RR 3461952 [] 1048575 0 0 7 (mkInpwA 3461952 1343744 L261 (inpA 3579))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c261 : checkNodeS 3461952 1343744 2118208 1048575 0 0 7 L261 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o261 : r261.all (f261 7) = true := by decide +kernel
lemma u261 : RootFree 3461952 (inpA 3579) 7 [] := prove_rootFreeS c261 ball_nil o261
lemma s261 : SubRefuteFrom 3461952 (inpA 3579) 7 := subRefuteFrom_of_rootFree u261
abbrev L260 : List (ℕ × ℕ) := []
abbrev f260 : ℕ → St → Bool := FF 13045809 327729 12718080 1048575 0
abbrev r260 : List St := RR 13045809 [] 1048575 0 0 5 (mkInpwA 13045809 327729 L260 (inpA 3070))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c260 : checkNodeS 13045809 327729 12718080 1048575 0 0 5 L260 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o260 : r260.all (f260 5) = true := by decide +kernel
lemma u260 : RootFree 13045809 (inpA 3070) 5 [] := prove_rootFreeS c260 ball_nil o260
lemma s260 : SubRefuteFrom 13045809 (inpA 3070) 5 := subRefuteFrom_of_rootFree u260
abbrev L259 : List (ℕ × ℕ) := []
abbrev f259 : ℕ → St → Bool := FF 11182122 557098 10625024 1048575 0
abbrev r259 : List St := RR 11182122 [] 1048575 0 0 5 (mkInpwA 11182122 557098 L259 (inpA 3966))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c259 : checkNodeS 11182122 557098 10625024 1048575 0 0 5 L259 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o259 : r259.all (f259 5) = true := by decide +kernel
lemma u259 : RootFree 11182122 (inpA 3966) 5 [] := prove_rootFreeS c259 ball_nil o259
lemma s259 : SubRefuteFrom 11182122 (inpA 3966) 5 := subRefuteFrom_of_rootFree u259
abbrev L258 : List (ℕ × ℕ) := []
abbrev f258 : ℕ → St → Bool := FF 11012778 526378 10486400 1048575 0
abbrev r258 : List St := RR 11012778 [] 1048575 0 0 5 (mkInpwA 11012778 526378 L258 (inpA 3966))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c258 : checkNodeS 11012778 526378 10486400 1048575 0 0 5 L258 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o258 : r258.all (f258 5) = true := by decide +kernel
lemma u258 : RootFree 11012778 (inpA 3966) 5 [] := prove_rootFreeS c258 ball_nil o258
lemma s258 : SubRefuteFrom 11012778 (inpA 3966) 5 := subRefuteFrom_of_rootFree u258
abbrev L257 : List (ℕ × ℕ) := []
abbrev f257 : ℕ → St → Bool := FF 203889 67633 136256 1048575 0
abbrev r257 : List St := RR 203889 [] 1048575 0 0 5 (mkInpwA 203889 67633 L257 (inpA 3070))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c257 : checkNodeS 203889 67633 136256 1048575 0 0 5 L257 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o257 : r257.all (f257 5) = true := by decide +kernel
lemma u257 : RootFree 203889 (inpA 3070) 5 [] := prove_rootFreeS c257 ball_nil o257
lemma s257 : SubRefuteFrom 203889 (inpA 3070) 5 := subRefuteFrom_of_rootFree u257
abbrev L256 : List (ℕ × ℕ) := []
abbrev f256 : ℕ → St → Bool := FF 54093 33037 21056 1048575 0
abbrev r256 : List St := RR 54093 [] 1048575 0 0 5 (mkInpwA 54093 33037 L256 (inpA 3838))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c256 : checkNodeS 54093 33037 21056 1048575 0 0 5 L256 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o256 : r256.all (f256 5) = true := by decide +kernel
lemma u256 : RootFree 54093 (inpA 3838) 5 [] := prove_rootFreeS c256 ball_nil o256
lemma s256 : SubRefuteFrom 54093 (inpA 3838) 5 := subRefuteFrom_of_rootFree u256
abbrev L255 : List (ℕ × ℕ) := []
abbrev f255 : ℕ → St → Bool := FF 53448278016 18807521280 34640756736 1048575 0
abbrev r255 : List St := RR 53448278016 [] 1048575 0 0 5 (mkInpwA 53448278016 18807521280 L255 (inpA 4079))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c255 : checkNodeS 53448278016 18807521280 34640756736 1048575 0 0 5 L255 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o255 : r255.all (f255 5) = true := by decide +kernel
lemma u255 : RootFree 53448278016 (inpA 4079) 5 [] := prove_rootFreeS c255 ball_nil o255
lemma s255 : SubRefuteFrom 53448278016 (inpA 4079) 5 := subRefuteFrom_of_rootFree u255
abbrev L254 : List (ℕ × ℕ) := []
abbrev f254 : ℕ → St → Bool := FF 61069295616 17716838400 43352457216 1048575 0
abbrev r254 : List St := RR 61069295616 [] 1048575 0 0 6 (mkInpwA 61069295616 17716838400 L254 (inpA 4079))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c254 : checkNodeS 61069295616 17716838400 43352457216 1048575 0 0 6 L254 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o254 : r254.all (f254 6) = true := by decide +kernel
lemma u254 : RootFree 61069295616 (inpA 4079) 6 [] := prove_rootFreeS c254 ball_nil o254
lemma s254 : SubRefuteFrom 61069295616 (inpA 4079) 6 := subRefuteFrom_of_rootFree u254
abbrev L253 : List (ℕ × ℕ) := []
abbrev f253 : ℕ → St → Bool := FF 53435633664 18807324672 34628308992 1048575 0
abbrev r253 : List St := RR 53435633664 [] 1048575 0 0 6 (mkInpwA 53435633664 18807324672 L253 (inpA 4079))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c253 : checkNodeS 53435633664 18807324672 34628308992 1048575 0 0 6 L253 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o253 : r253.all (f253 6) = true := by decide +kernel
lemma u253 : RootFree 53435633664 (inpA 4079) 6 [] := prove_rootFreeS c253 ball_nil o253
lemma s253 : SubRefuteFrom 53435633664 (inpA 4079) 6 := subRefuteFrom_of_rootFree u253
abbrev L252 : List (ℕ × ℕ) := []
abbrev f252 : ℕ → St → Bool := FF 30534647808 17247076352 13287571456 1048575 0
abbrev r252 : List St := RR 30534647808 [] 1048575 0 0 6 (mkInpwA 30534647808 17247076352 L252 (inpA 4079))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c252 : checkNodeS 30534647808 17247076352 13287571456 1048575 0 0 6 L252 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o252 : r252.all (f252 6) = true := by decide +kernel
lemma u252 : RootFree 30534647808 (inpA 4079) 6 [] := prove_rootFreeS c252 ball_nil o252
lemma s252 : SubRefuteFrom 30534647808 (inpA 4079) 6 := subRefuteFrom_of_rootFree u252
abbrev L251 : List (ℕ × ℕ) := []
abbrev f251 : ℕ → St → Bool := FF 27924209664 17180491776 10743717888 1048575 0
abbrev r251 : List St := RR 27924209664 [] 1048575 0 0 6 (mkInpwA 27924209664 17180491776 L251 (inpA 3967))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c251 : checkNodeS 27924209664 17180491776 10743717888 1048575 0 0 6 L251 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o251 : r251.all (f251 6) = true := by decide +kernel
lemma u251 : RootFree 27924209664 (inpA 3967) 6 [] := prove_rootFreeS c251 ball_nil o251
lemma s251 : SubRefuteFrom 27924209664 (inpA 3967) 6 := subRefuteFrom_of_rootFree u251
abbrev L250 : List (ℕ × ℕ) := []
abbrev f250 : ℕ → St → Bool := FF 13962104832 1075085312 12887019520 1048575 0
abbrev r250 : List St := RR 13962104832 [] 1048575 0 0 6 (mkInpwA 13962104832 1075085312 L250 (inpA 3583))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c250 : checkNodeS 13962104832 1075085312 12887019520 1048575 0 0 6 L250 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o250 : r250.all (f250 6) = true := by decide +kernel
lemma u250 : RootFree 13962104832 (inpA 3583) 6 [] := prove_rootFreeS c250 ball_nil o250
lemma s250 : SubRefuteFrom 13962104832 (inpA 3583) 6 := subRefuteFrom_of_rootFree u250
abbrev L249 : List (ℕ × ℕ) := []
abbrev f249 : ℕ → St → Bool := FF 53700201600 17180395520 36519806080 262143 0
abbrev r249 : List St := RR 53700201600 [] 262143 0 0 5 (mkInpwA 53700201600 17180395520 L249 (inpA 3967))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c249 : checkNodeS 53700201600 17180395520 36519806080 262143 0 0 5 L249 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o249 : r249.all (f249 5) = true := by decide +kernel
lemma u249 : RootFree 53700201600 (inpA 3967) 5 [] := prove_rootFreeS c249 ball_nil o249
lemma s249 : SubRefuteFrom 53700201600 (inpA 3967) 5 := subRefuteFrom_of_rootFree u249
abbrev L248 : List (ℕ × ℕ) := []
abbrev f248 : ℕ → St → Bool := FF 52626197568 18253875200 34372322368 1048575 0
abbrev r248 : List St := RR 52626197568 [] 1048575 0 0 6 (mkInpwA 52626197568 18253875200 L248 (inpA 2047))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c248 : checkNodeS 52626197568 18253875200 34372322368 1048575 0 0 6 L248 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o248 : r248.all (f248 6) = true := by decide +kernel
lemma u248 : RootFree 52626197568 (inpA 2047) 6 [] := prove_rootFreeS c248 ball_nil o248
lemma s248 : SubRefuteFrom 52626197568 (inpA 2047) 6 := subRefuteFrom_of_rootFree u248
abbrev L247 : List (ℕ × ℕ) := []
abbrev f247 : ℕ → St → Bool := FF 52613553216 18253678592 34359874624 1048575 0
abbrev r247 : List St := RR 52613553216 [] 1048575 0 0 6 (mkInpwA 52613553216 18253678592 L247 (inpA 2047))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c247 : checkNodeS 52613553216 18253678592 34359874624 1048575 0 0 6 L247 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o247 : r247.all (f247 6) = true := by decide +kernel
lemma u247 : RootFree 52613553216 (inpA 2047) 6 [] := prove_rootFreeS c247 ball_nil o247
lemma s247 : SubRefuteFrom 52613553216 (inpA 2047) 6 := subRefuteFrom_of_rootFree u247
abbrev L246 : List (ℕ × ℕ) := []
abbrev f246 : ℕ → St → Bool := FF 13958697792 1073774848 12884922944 262143 0
abbrev r246 : List St := RR 13958697792 [] 262143 0 0 5 (mkInpwA 13958697792 1073774848 L246 (inpA 3839))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c246 : checkNodeS 13958697792 1073774848 12884922944 262143 0 0 5 L246 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o246 : r246.all (f246 5) = true := by decide +kernel
lemma u246 : RootFree 13958697792 (inpA 3839) 5 [] := prove_rootFreeS c246 ball_nil o246
lemma s246 : SubRefuteFrom 13958697792 (inpA 3839) 5 := subRefuteFrom_of_rootFree u246
abbrev L245 : List (ℕ × ℕ) := []
abbrev f245 : ℕ → St → Bool := FF 13958697792 1073774848 12884922944 262143 0
abbrev r245 : List St := RR 13958697792 [] 262143 0 0 5 (mkInpwA 13958697792 1073774848 L245 (inpA 3583))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c245 : checkNodeS 13958697792 1073774848 12884922944 262143 0 0 5 L245 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o245 : r245.all (f245 5) = true := by decide +kernel
lemma u245 : RootFree 13958697792 (inpA 3583) 5 [] := prove_rootFreeS c245 ball_nil o245
lemma s245 : SubRefuteFrom 13958697792 (inpA 3583) 5 := subRefuteFrom_of_rootFree u245
abbrev L244 : List (ℕ × ℕ) := []
abbrev f244 : ℕ → St → Bool := FF 13315200 591872 12723328 262143 0
abbrev r244 : List St := RR 13315200 [] 262143 0 0 5 (mkInpwA 13315200 591872 L244 (inpA 3967))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c244 : checkNodeS 13315200 591872 12723328 262143 0 0 5 L244 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o244 : r244.all (f244 5) = true := by decide +kernel
lemma u244 : RootFree 13315200 (inpA 3967) 5 [] := prove_rootFreeS c244 ball_nil o244
lemma s244 : SubRefuteFrom 13315200 (inpA 3967) 5 := subRefuteFrom_of_rootFree u244
abbrev L243 : List (ℕ × ℕ) := []
abbrev f243 : ℕ → St → Bool := FF 13048896 329728 12719168 262143 0
abbrev r243 : List St := RR 13048896 [] 262143 0 0 5 (mkInpwA 13048896 329728 L243 (inpA 3071))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c243 : checkNodeS 13048896 329728 12719168 262143 0 0 5 L243 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o243 : r243.all (f243 5) = true := by decide +kernel
lemma u243 : RootFree 13048896 (inpA 3071) 5 [] := prove_rootFreeS c243 ball_nil o243
lemma s243 : SubRefuteFrom 13048896 (inpA 3071) 5 := subRefuteFrom_of_rootFree u243
abbrev L242 : List (ℕ × ℕ) := []
abbrev f242 : ℕ → St → Bool := FF 13048896 329728 12719168 262143 0
abbrev r242 : List St := RR 13048896 [] 262143 0 0 5 (mkInpwA 13048896 329728 L242 (inpA 2047))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c242 : checkNodeS 13048896 329728 12719168 262143 0 0 5 L242 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o242 : r242.all (f242 5) = true := by decide +kernel
lemma u242 : RootFree 13048896 (inpA 2047) 5 [] := prove_rootFreeS c242 ball_nil o242
lemma s242 : SubRefuteFrom 13048896 (inpA 2047) 5 := subRefuteFrom_of_rootFree u242
abbrev L241 : List (ℕ × ℕ) := []
abbrev f241 : ℕ → St → Bool := FF 11184768 559104 10625664 262143 0
abbrev r241 : List St := RR 11184768 [] 262143 0 0 5 (mkInpwA 11184768 559104 L241 (inpA 3967))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c241 : checkNodeS 11184768 559104 10625664 262143 0 0 5 L241 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o241 : r241.all (f241 5) = true := by decide +kernel
lemma u241 : RootFree 11184768 (inpA 3967) 5 [] := prove_rootFreeS c241 ball_nil o241
lemma s241 : SubRefuteFrom 11184768 (inpA 3967) 5 := subRefuteFrom_of_rootFree u241
abbrev L240 : List (ℕ × ℕ) := []
abbrev f240 : ℕ → St → Bool := FF 3461952 1343744 2118208 1048575 0
abbrev r240 : List St := RR 3461952 [] 1048575 0 0 6 (mkInpwA 3461952 1343744 L240 (inpA 3583))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c240 : checkNodeS 3461952 1343744 2118208 1048575 0 0 6 L240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o240 : r240.all (f240 6) = true := by decide +kernel
lemma u240 : RootFree 3461952 (inpA 3583) 6 [] := prove_rootFreeS c240 ball_nil o240
lemma s240 : SubRefuteFrom 3461952 (inpA 3583) 6 := subRefuteFrom_of_rootFree u240
abbrev L239 : List (ℕ × ℕ) := []
abbrev f239 : ℕ → St → Bool := FF 56720621568 17784897536 38935724032 1048575 0
abbrev r239 : List St := RR 56720621568 [] 1048575 0 0 5 (mkInpwA 56720621568 17784897536 L239 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c239 : checkNodeS 56720621568 17784897536 38935724032 1048575 0 0 5 L239 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o239 : r239.all (f239 5) = true := by decide +kernel
lemma u239 : RootFree 56720621568 (inpA 4095) 5 [] := prove_rootFreeS c239 ball_nil o239
lemma s239 : SubRefuteFrom 56720621568 (inpA 4095) 5 := subRefuteFrom_of_rootFree u239
abbrev L238 : List (ℕ × ℕ) := []
abbrev f238 : ℕ → St → Bool := FF 61069295616 17716838400 43352457216 1048575 0
abbrev r238 : List St := RR 61069295616 [] 1048575 0 0 5 (mkInpwA 61069295616 17716838400 L238 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c238 : checkNodeS 61069295616 17716838400 43352457216 1048575 0 0 5 L238 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o238 : r238.all (f238 5) = true := by decide +kernel
lemma u238 : RootFree 61069295616 (inpA 4095) 5 [] := prove_rootFreeS c238 ball_nil o238
lemma s238 : SubRefuteFrom 61069295616 (inpA 4095) 5 := subRefuteFrom_of_rootFree u238
abbrev L237 : List (ℕ × ℕ) := []
abbrev f237 : ℕ → St → Bool := FF 53435633664 18807324672 34628308992 1048575 0
abbrev r237 : List St := RR 53435633664 [] 1048575 0 0 5 (mkInpwA 53435633664 18807324672 L237 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c237 : checkNodeS 53435633664 18807324672 34628308992 1048575 0 0 5 L237 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o237 : r237.all (f237 5) = true := by decide +kernel
lemma u237 : RootFree 53435633664 (inpA 4095) 5 [] := prove_rootFreeS c237 ball_nil o237
lemma s237 : SubRefuteFrom 53435633664 (inpA 4095) 5 := subRefuteFrom_of_rootFree u237
abbrev L236 : List (ℕ × ℕ) := []
abbrev f236 : ℕ → St → Bool := FF 44711448576 1627422720 43084025856 1048575 0
abbrev r236 : List St := RR 44711448576 [] 1048575 0 0 5 (mkInpwA 44711448576 1627422720 L236 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c236 : checkNodeS 44711448576 1627422720 43084025856 1048575 0 0 5 L236 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o236 : r236.all (f236 5) = true := by decide +kernel
lemma u236 : RootFree 44711448576 (inpA 4095) 5 [] := prove_rootFreeS c236 ball_nil o236
lemma s236 : SubRefuteFrom 44711448576 (inpA 4095) 5 := subRefuteFrom_of_rootFree u236
abbrev L235 : List (ℕ × ℕ) := []
abbrev f235 : ℕ → St → Bool := FF 30534647808 17247076352 13287571456 1048575 0
abbrev r235 : List St := RR 30534647808 [] 1048575 0 0 5 (mkInpwA 30534647808 17247076352 L235 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c235 : checkNodeS 30534647808 17247076352 13287571456 1048575 0 0 5 L235 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o235 : r235.all (f235 5) = true := by decide +kernel
lemma u235 : RootFree 30534647808 (inpA 4095) 5 [] := prove_rootFreeS c235 ball_nil o235
lemma s235 : SubRefuteFrom 30534647808 (inpA 4095) 5 := subRefuteFrom_of_rootFree u235
abbrev L234 : List (ℕ × ℕ) := []
abbrev f234 : ℕ → St → Bool := FF 27263078400 18270486528 8992591872 1048575 0
abbrev r234 : List St := RR 27263078400 [] 1048575 0 0 5 (mkInpwA 27263078400 18270486528 L234 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c234 : checkNodeS 27263078400 18270486528 8992591872 1048575 0 0 5 L234 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o234 : r234.all (f234 5) = true := by decide +kernel
lemma u234 : RootFree 27263078400 (inpA 4095) 5 [] := prove_rootFreeS c234 ball_nil o234
lemma s234 : SubRefuteFrom 27263078400 (inpA 4095) 5 := subRefuteFrom_of_rootFree u234
abbrev L233 : List (ℕ × ℕ) := []
abbrev f233 : ℕ → St → Bool := FF 30072225792 17181016064 12891209728 1048575 0
abbrev r233 : List St := RR 30072225792 [] 1048575 0 0 5 (mkInpwA 30072225792 17181016064 L233 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c233 : checkNodeS 30072225792 17181016064 12891209728 1048575 0 0 5 L233 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o233 : r233.all (f233 5) = true := by decide +kernel
lemma u233 : RootFree 30072225792 (inpA 4095) 5 [] := prove_rootFreeS c233 ball_nil o233
lemma s233 : SubRefuteFrom 30072225792 (inpA 4095) 5 := subRefuteFrom_of_rootFree u233
abbrev L232 : List (ℕ × ℕ) := []
abbrev f232 : ℕ → St → Bool := FF 27924209664 17180491776 10743717888 1048575 0
abbrev r232 : List St := RR 27924209664 [] 1048575 0 0 5 (mkInpwA 27924209664 17180491776 L232 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c232 : checkNodeS 27924209664 17180491776 10743717888 1048575 0 0 5 L232 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o232 : r232.all (f232 5) = true := by decide +kernel
lemma u232 : RootFree 27924209664 (inpA 4095) 5 [] := prove_rootFreeS c232 ball_nil o232
lemma s232 : SubRefuteFrom 27924209664 (inpA 4095) 5 := subRefuteFrom_of_rootFree u232
abbrev L231 : List (ℕ × ℕ) := []
abbrev f231 : ℕ → St → Bool := FF 26850201600 18253971456 8596230144 1048575 0
abbrev r231 : List St := RR 26850201600 [] 1048575 0 0 5 (mkInpwA 26850201600 18253971456 L231 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c231 : checkNodeS 26850201600 18253971456 8596230144 1048575 0 0 5 L231 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o231 : r231.all (f231 5) = true := by decide +kernel
lemma u231 : RootFree 26850201600 (inpA 4095) 5 [] := prove_rootFreeS c231 ball_nil o231
lemma s231 : SubRefuteFrom 26850201600 (inpA 4095) 5 := subRefuteFrom_of_rootFree u231
abbrev L230 : List (ℕ × ℕ) := []
abbrev f230 : ℕ → St → Bool := FF 22554169344 18254987264 4299182080 1048575 0
abbrev r230 : List St := RR 22554169344 [] 1048575 0 0 5 (mkInpwA 22554169344 18254987264 L230 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c230 : checkNodeS 22554169344 18254987264 4299182080 1048575 0 0 5 L230 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o230 : r230.all (f230 5) = true := by decide +kernel
lemma u230 : RootFree 22554169344 (inpA 4095) 5 [] := prove_rootFreeS c230 ball_nil o230
lemma s230 : SubRefuteFrom 22554169344 (inpA 4095) 5 := subRefuteFrom_of_rootFree u230
abbrev L229 : List (ℕ × ℕ) := []
abbrev f229 : ℕ → St → Bool := FF 13962104832 1075085312 12887019520 1048575 0
abbrev r229 : List St := RR 13962104832 [] 1048575 0 0 5 (mkInpwA 13962104832 1075085312 L229 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c229 : checkNodeS 13962104832 1075085312 12887019520 1048575 0 0 5 L229 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o229 : r229.all (f229 5) = true := by decide +kernel
lemma u229 : RootFree 13962104832 (inpA 4095) 5 [] := prove_rootFreeS c229 ball_nil o229
lemma s229 : SubRefuteFrom 13962104832 (inpA 4095) 5 := subRefuteFrom_of_rootFree u229
abbrev L228 : List (ℕ × ℕ) := []
abbrev f228 : ℕ → St → Bool := FF 55848209664 17180920064 38667289600 1048575 0
abbrev r228 : List St := RR 55848209664 [] 1048575 0 0 5 (mkInpwA 55848209664 17180920064 L228 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c228 : checkNodeS 55848209664 17180920064 38667289600 1048575 0 0 5 L228 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o228 : r228.all (f228 5) = true := by decide +kernel
lemma u228 : RootFree 55848209664 (inpA 4095) 5 [] := prove_rootFreeS c228 ball_nil o228
lemma s228 : SubRefuteFrom 55848209664 (inpA 4095) 5 := subRefuteFrom_of_rootFree u228
abbrev L227 : List (ℕ × ℕ) := []
abbrev f227 : ℕ → St → Bool := FF 52626197568 18253875200 34372322368 1048575 0
abbrev r227 : List St := RR 52626197568 [] 1048575 0 0 5 (mkInpwA 52626197568 18253875200 L227 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c227 : checkNodeS 52626197568 18253875200 34372322368 1048575 0 0 5 L227 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o227 : r227.all (f227 5) = true := by decide +kernel
lemma u227 : RootFree 52626197568 (inpA 4095) 5 [] := prove_rootFreeS c227 ball_nil o227
lemma s227 : SubRefuteFrom 52626197568 (inpA 4095) 5 := subRefuteFrom_of_rootFree u227
abbrev L226 : List (ℕ × ℕ) := []
abbrev f226 : ℕ → St → Bool := FF 39738149184 1075054848 38663094336 1048575 0
abbrev r226 : List St := RR 39738149184 [] 1048575 0 0 5 (mkInpwA 39738149184 1075054848 L226 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c226 : checkNodeS 39738149184 1075054848 38663094336 1048575 0 0 5 L226 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o226 : r226.all (f226 5) = true := by decide +kernel
lemma u226 : RootFree 39738149184 (inpA 4095) 5 [] := prove_rootFreeS c226 ball_nil o226
lemma s226 : SubRefuteFrom 39738149184 (inpA 4095) 5 := subRefuteFrom_of_rootFree u226
abbrev L225 : List (ℕ × ℕ) := []
abbrev f225 : ℕ → St → Bool := FF 22554084672 18254921984 4299162688 1048575 0
abbrev r225 : List St := RR 22554084672 [] 1048575 0 0 5 (mkInpwA 22554084672 18254921984 L225 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c225 : checkNodeS 22554084672 18254921984 4299162688 1048575 0 0 5 L225 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o225 : r225.all (f225 5) = true := by decide +kernel
lemma u225 : RootFree 22554084672 (inpA 4095) 5 [] := prove_rootFreeS c225 ball_nil o225
lemma s225 : SubRefuteFrom 22554084672 (inpA 4095) 5 := subRefuteFrom_of_rootFree u225
abbrev L224 : List (ℕ × ℕ) := []
abbrev f224 : ℕ → St → Bool := FF 60129775104 17179969536 42949805568 1048575 0
abbrev r224 : List St := RR 60129775104 [] 1048575 0 0 5 (mkInpwA 60129775104 17179969536 L224 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c224 : checkNodeS 60129775104 17179969536 42949805568 1048575 0 0 5 L224 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o224 : r224.all (f224 5) = true := by decide +kernel
lemma u224 : RootFree 60129775104 (inpA 4095) 5 [] := prove_rootFreeS c224 ball_nil o224
lemma s224 : SubRefuteFrom 60129775104 (inpA 4095) 5 := subRefuteFrom_of_rootFree u224
abbrev L223 : List (ℕ × ℕ) := []
abbrev f223 : ℕ → St → Bool := FF 52613553216 18253678592 34359874624 1048575 0
abbrev r223 : List St := RR 52613553216 [] 1048575 0 0 5 (mkInpwA 52613553216 18253678592 L223 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c223 : checkNodeS 52613553216 18253678592 34359874624 1048575 0 0 5 L223 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o223 : r223.all (f223 5) = true := by decide +kernel
lemma u223 : RootFree 52613553216 (inpA 4095) 5 [] := prove_rootFreeS c223 ball_nil o223
lemma s223 : SubRefuteFrom 52613553216 (inpA 4095) 5 := subRefuteFrom_of_rootFree u223
abbrev L222 : List (ℕ × ℕ) := []
abbrev f222 : ℕ → St → Bool := FF 30064887552 17179967744 12884919808 1048575 0
abbrev r222 : List St := RR 30064887552 [] 1048575 0 0 5 (mkInpwA 30064887552 17179967744 L222 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c222 : checkNodeS 30064887552 17179967744 12884919808 1048575 0 0 5 L222 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o222 : r222.all (f222 5) = true := by decide +kernel
lemma u222 : RootFree 30064887552 (inpA 4095) 5 [] := prove_rootFreeS c222 ball_nil o222
lemma s222 : SubRefuteFrom 30064887552 (inpA 4095) 5 := subRefuteFrom_of_rootFree u222
abbrev L221 : List (ℕ × ℕ) := []
abbrev f221 : ℕ → St → Bool := FF 22548665664 18253676800 4294988864 1048575 0
abbrev r221 : List St := RR 22548665664 [] 1048575 0 0 5 (mkInpwA 22548665664 18253676800 L221 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c221 : checkNodeS 22548665664 18253676800 4294988864 1048575 0 0 5 L221 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o221 : r221.all (f221 5) = true := by decide +kernel
lemma u221 : RootFree 22548665664 (inpA 4095) 5 [] := prove_rootFreeS c221 ball_nil o221
lemma s221 : SubRefuteFrom 22548665664 (inpA 4095) 5 := subRefuteFrom_of_rootFree u221
abbrev L220 : List (ℕ × ℕ) := []
abbrev f220 : ℕ → St → Bool := FF 886259712 605093888 281165824 1048575 0
abbrev r220 : List St := RR 886259712 [] 1048575 0 0 5 (mkInpwA 886259712 605093888 L220 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c220 : checkNodeS 886259712 605093888 281165824 1048575 0 0 5 L220 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o220 : r220.all (f220 5) = true := by decide +kernel
lemma u220 : RootFree 886259712 (inpA 4095) 5 [] := prove_rootFreeS c220 ball_nil o220
lemma s220 : SubRefuteFrom 886259712 (inpA 4095) 5 := subRefuteFrom_of_rootFree u220
abbrev L219 : List (ℕ × ℕ) := []
abbrev f219 : ℕ → St → Bool := FF 835129344 553975808 281153536 1048575 0
abbrev r219 : List St := RR 835129344 [] 1048575 0 0 5 (mkInpwA 835129344 553975808 L219 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c219 : checkNodeS 835129344 553975808 281153536 1048575 0 0 5 L219 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o219 : r219.all (f219 5) = true := by decide +kernel
lemma u219 : RootFree 835129344 (inpA 4095) 5 [] := prove_rootFreeS c219 ball_nil o219
lemma s219 : SubRefuteFrom 835129344 (inpA 4095) 5 := subRefuteFrom_of_rootFree u219
abbrev L218 : List (ℕ × ℕ) := []
abbrev f218 : ℕ → St → Bool := FF 749912064 605061120 144850944 1048575 0
abbrev r218 : List St := RR 749912064 [] 1048575 0 0 5 (mkInpwA 749912064 605061120 L218 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c218 : checkNodeS 749912064 605061120 144850944 1048575 0 0 5 L218 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o218 : r218.all (f218 5) = true := by decide +kernel
lemma u218 : RootFree 749912064 (inpA 4095) 5 [] := prove_rootFreeS c218 ball_nil o218
lemma s218 : SubRefuteFrom 749912064 (inpA 4095) 5 := subRefuteFrom_of_rootFree u218
abbrev L217 : List (ℕ × ℕ) := []
abbrev f217 : ℕ → St → Bool := FF 698781696 553943040 144838656 1048575 0
abbrev r217 : List St := RR 698781696 [] 1048575 0 0 5 (mkInpwA 698781696 553943040 L217 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c217 : checkNodeS 698781696 553943040 144838656 1048575 0 0 5 L217 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o217 : r217.all (f217 5) = true := by decide +kernel
lemma u217 : RootFree 698781696 (inpA 4095) 5 [] := prove_rootFreeS c217 ball_nil o217
lemma s217 : SubRefuteFrom 698781696 (inpA 4095) 5 := subRefuteFrom_of_rootFree u217
abbrev L216 : List (ℕ × ℕ) := []
abbrev f216 : ℕ → St → Bool := FF 13847808 1116416 12731392 1048575 0
abbrev r216 : List St := RR 13847808 [] 1048575 0 0 5 (mkInpwA 13847808 1116416 L216 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c216 : checkNodeS 13847808 1116416 12731392 1048575 0 0 5 L216 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o216 : r216.all (f216 5) = true := by decide +kernel
lemma u216 : RootFree 13847808 (inpA 4095) 5 [] := prove_rootFreeS c216 ball_nil o216
lemma s216 : SubRefuteFrom 13847808 (inpA 4095) 5 := subRefuteFrom_of_rootFree u216
abbrev L215 : List (ℕ × ℕ) := []
abbrev f215 : ℕ → St → Bool := FF 11717376 1083648 10633728 1048575 0
abbrev r215 : List St := RR 11717376 [] 1048575 0 0 5 (mkInpwA 11717376 1083648 L215 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c215 : checkNodeS 11717376 1083648 10633728 1048575 0 0 5 L215 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o215 : r215.all (f215 5) = true := by decide +kernel
lemma u215 : RootFree 11717376 (inpA 4095) 5 [] := prove_rootFreeS c215 ball_nil o215
lemma s215 : SubRefuteFrom 11717376 (inpA 4095) 5 := subRefuteFrom_of_rootFree u215
abbrev L214 : List (ℕ × ℕ) := []
abbrev f214 : ℕ → St → Bool := FF 5592384 1376512 4215872 1048575 0
abbrev r214 : List St := RR 5592384 [] 1048575 0 0 5 (mkInpwA 5592384 1376512 L214 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c214 : checkNodeS 5592384 1376512 4215872 1048575 0 0 5 L214 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o214 : r214.all (f214 5) = true := by decide +kernel
lemma u214 : RootFree 5592384 (inpA 4095) 5 [] := prove_rootFreeS c214 ball_nil o214
lemma s214 : SubRefuteFrom 5592384 (inpA 4095) 5 := subRefuteFrom_of_rootFree u214
abbrev L213 : List (ℕ × ℕ) := []
abbrev f213 : ℕ → St → Bool := FF 3461952 1343744 2118208 1048575 0
abbrev r213 : List St := RR 3461952 [] 1048575 0 0 5 (mkInpwA 3461952 1343744 L213 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c213 : checkNodeS 3461952 1343744 2118208 1048575 0 0 5 L213 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o213 : r213.all (f213 5) = true := by decide +kernel
lemma u213 : RootFree 3461952 (inpA 4095) 5 [] := prove_rootFreeS c213 ball_nil o213
lemma s213 : SubRefuteFrom 3461952 (inpA 4095) 5 := subRefuteFrom_of_rootFree u213
abbrev L212 : List (ℕ × ℕ) := []
abbrev f212 : ℕ → St → Bool := FF 51552390192 17179936816 34372453376 33554431 0
abbrev r212 : List St := RR 51552390192 [] 33554431 0 0 5 (mkInpwA 51552390192 17179936816 L212 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c212 : checkNodeS 51552390192 17179936816 34372453376 33554431 0 0 5 L212 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o212 : r212.all (f212 5) = true := by decide +kernel
lemma u212 : RootFree 51552390192 (inpA 4094) 5 [] := prove_rootFreeS c212 ball_nil o212
lemma s212 : SubRefuteFrom 51552390192 (inpA 4094) 5 := subRefuteFrom_of_rootFree u212
abbrev L211 : List (ℕ × ℕ) := []
abbrev f211 : ℕ → St → Bool := FF 42960325160 34856 42960290304 16777215 0
abbrev r211 : List St := RR 42960325160 [] 16777215 0 0 5 (mkInpwA 42960325160 34856 L211 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c211 : checkNodeS 42960325160 34856 42960290304 16777215 0 0 5 L211 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o211 : r211.all (f211 5) = true := by decide +kernel
lemma u211 : RootFree 42960325160 (inpA 4094) 5 [] := prove_rootFreeS c211 ball_nil o211
lemma s211 : SubRefuteFrom 42960325160 (inpA 4094) 5 := subRefuteFrom_of_rootFree u211
abbrev L210 : List (ℕ × ℕ) := []
abbrev f210 : ℕ → St → Bool := FF 12888097548 1081612 12887015936 33554431 0
abbrev r210 : List St := RR 12888097548 [] 33554431 0 0 5 (mkInpwA 12888097548 1081612 L210 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c210 : checkNodeS 12888097548 1081612 12887015936 33554431 0 0 5 L210 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o210 : r210.all (f210 5) = true := by decide +kernel
lemma u210 : RootFree 12888097548 (inpA 4094) 5 [] := prove_rootFreeS c210 ball_nil o210
lemma s210 : SubRefuteFrom 12888097548 (inpA 4094) 5 := subRefuteFrom_of_rootFree u210
abbrev L209 : List (ℕ × ℕ) := [(61069295616,7)]
abbrev f209 : ℕ → St → Bool := FF 61083975680 17716838400 43367137280 4294967295 32
abbrev r209 : List St := RR 61083975680 [] 4294967295 32 32 7 (mkInpwA 61083975680 17716838400 L209 (inpA 3567))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c209 : checkNodeS 61083975680 17716838400 43367137280 4294967295 32 32 7 L209 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o209 : r209.all (f209 7) = true := by decide +kernel
lemma u209 : RootFree 61083975680 (inpA 3567) 7 [] := prove_rootFreeS c209 (bc s281 ball_nil) o209
lemma s209 : SubRefuteFrom 61083975680 (inpA 3567) 7 := subRefuteFrom_of_rootFree u209
abbrev L208 : List (ℕ × ℕ) := [(61069295616,7)]
abbrev f208 : ℕ → St → Bool := FF 61083975680 17716838400 43367137280 4294967295 32
abbrev r208 : List St := RR 61083975680 [] 4294967295 32 32 7 (mkInpwA 61083975680 17716838400 L208 (inpA 3055))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c208 : checkNodeS 61083975680 17716838400 43367137280 4294967295 32 32 7 L208 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o208 : r208.all (f208 7) = true := by decide +kernel
lemma u208 : RootFree 61083975680 (inpA 3055) 7 [] := prove_rootFreeS c208 (bc s280 ball_nil) o208
lemma s208 : SubRefuteFrom 61083975680 (inpA 3055) 7 := subRefuteFrom_of_rootFree u208
abbrev L207 : List (ℕ × ℕ) := [(61069295616,8)]
abbrev f207 : ℕ → St → Bool := FF 61083975680 17716838400 43367137280 4294967295 32
abbrev r207 : List St := RR 61083975680 [] 4294967295 32 32 8 (mkInpwA 61083975680 17716838400 L207 (inpA 2031))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c207 : checkNodeS 61083975680 17716838400 43367137280 4294967295 32 32 8 L207 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o207 : r207.all (f207 8) = true := by decide +kernel
lemma u207 : RootFree 61083975680 (inpA 2031) 8 [] := prove_rootFreeS c207 (bc s279 ball_nil) o207
lemma s207 : SubRefuteFrom 61083975680 (inpA 2031) 8 := subRefuteFrom_of_rootFree u207
abbrev L206 : List (ℕ × ℕ) := [(886259712,7)]
abbrev f206 : ℕ → St → Bool := FF 56720834560 17784963072 38935871488 34359738367 32
abbrev r206 : List St := RR 56720834560 [] 34359738367 32 32 7 (mkInpwA 56720834560 17784963072 L206 (inpA 3055))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c206 : checkNodeS 56720834560 17784963072 38935871488 34359738367 32 32 7 L206 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o206 : r206.all (f206 7) = true := by decide +kernel
lemma u206 : RootFree 56720834560 (inpA 3055) 7 [] := prove_rootFreeS c206 (bc s268 ball_nil) o206
lemma s206 : SubRefuteFrom 56720834560 (inpA 3055) 7 := subRefuteFrom_of_rootFree u206
abbrev L205 : List (ℕ × ℕ) := [(749912064,7)]
abbrev f205 : ℕ → St → Bool := FF 47994552320 605061120 47389491200 4294967295 32
abbrev r205 : List St := RR 47994552320 [] 4294967295 32 32 7 (mkInpwA 47994552320 605061120 L205 (inpA 3567))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c205 : checkNodeS 47994552320 605061120 47389491200 4294967295 32 32 7 L205 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o205 : r205.all (f205 7) = true := by decide +kernel
lemma u205 : RootFree 47994552320 (inpA 3567) 7 [] := prove_rootFreeS c205 (bc s267 ball_nil) o205
lemma s205 : SubRefuteFrom 47994552320 (inpA 3567) 7 := subRefuteFrom_of_rootFree u205
abbrev L204 : List (ℕ × ℕ) := [(56720621568,6)]
abbrev f204 : ℕ → St → Bool := FF 65446871040 17784897536 47661973504 4294967295 32
abbrev r204 : List St := RR 65446871040 [] 4294967295 32 32 6 (mkInpwA 65446871040 17784897536 L204 (inpA 3567))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c204 : checkNodeS 65446871040 17784897536 47661973504 4294967295 32 32 6 L204 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o204 : r204.all (f204 6) = true := by decide +kernel
lemma u204 : RootFree 65446871040 (inpA 3567) 6 [] := prove_rootFreeS c204 (bc (subRefuteFrom_mono (by decide +kernel) s239) ball_nil) o204
lemma s204 : SubRefuteFrom 65446871040 (inpA 3567) 6 := subRefuteFrom_of_rootFree u204
abbrev L203 : List (ℕ × ℕ) := [(30534647808,7)]
abbrev f203 : ℕ → St → Bool := FF 65431388160 17783947264 47647440896 34359738367 32
abbrev r203 : List St := RR 65431388160 [] 34359738367 32 32 7 (mkInpwA 65431388160 17783947264 L203 (inpA 3567))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c203 : checkNodeS 65431388160 17783947264 47647440896 34359738367 32 32 7 L203 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o203 : r203.all (f203 7) = true := by decide +kernel
lemma u203 : RootFree 65431388160 (inpA 3567) 7 [] := prove_rootFreeS c203 (bc s276 ball_nil) o203
lemma s203 : SubRefuteFrom 65431388160 (inpA 3567) 7 := subRefuteFrom_of_rootFree u203
abbrev L202 : List (ℕ × ℕ) := []
abbrev f202 : ℕ → St → Bool := FF 52626395185 18253938737 34372456448 34359738367 0
abbrev r202 : List St := RR 52626395185 [] 34359738367 0 0 7 (mkInpwA 52626395185 18253938737 L202 (inpA 3070))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c202 : checkNodeS 52626395185 18253938737 34372456448 34359738367 0 0 7 L202 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o202 : r202.all (f202 7) = true := by decide +kernel
lemma u202 : RootFree 52626395185 (inpA 3070) 7 [] := prove_rootFreeS c202 ball_nil o202
lemma s202 : SubRefuteFrom 52626395185 (inpA 3070) 7 := subRefuteFrom_of_rootFree u202
abbrev L201 : List (ℕ × ℕ) := []
abbrev f201 : ℕ → St → Bool := FF 52626395185 18253938737 34372456448 34359738367 0
abbrev r201 : List St := RR 52626395185 [] 34359738367 0 0 7 (mkInpwA 52626395185 18253938737 L201 (inpA 2046))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c201 : checkNodeS 52626395185 18253938737 34372456448 34359738367 0 0 7 L201 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o201 : r201.all (f201 7) = true := by decide +kernel
lemma u201 : RootFree 52626395185 (inpA 2046) 7 [] := prove_rootFreeS c201 ball_nil o201
lemma s201 : SubRefuteFrom 52626395185 (inpA 2046) 7 := subRefuteFrom_of_rootFree u201
abbrev L200 : List (ℕ × ℕ) := []
abbrev f200 : ℕ → St → Bool := FF 26850201625 18253971481 8596230144 4294967295 0
abbrev r200 : List St := RR 26850201625 [] 4294967295 0 0 7 (mkInpwA 26850201625 18253971481 L200 (inpA 3582))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c200 : checkNodeS 26850201625 18253971481 8596230144 4294967295 0 0 7 L200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o200 : r200.all (f200 7) = true := by decide +kernel
lemma u200 : RootFree 26850201625 (inpA 3582) 7 [] := prove_rootFreeS c200 ball_nil o200
lemma s200 : SubRefuteFrom 26850201625 (inpA 3582) 7 := subRefuteFrom_of_rootFree u200
abbrev L199 : List (ℕ × ℕ) := [(27924209664,8)]
abbrev f199 : ℕ → St → Bool := FF 62292467712 17180491776 45111975936 4294967295 32
abbrev r199 : List St := RR 62292467712 [] 4294967295 32 32 8 (mkInpwA 62292467712 17180491776 L199 (inpA 3959))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c199 : checkNodeS 62292467712 17180491776 45111975936 4294967295 32 32 8 L199 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o199 : r199.all (f199 8) = true := by decide +kernel
lemma u199 : RootFree 62292467712 (inpA 3959) 8 [] := prove_rootFreeS c199 (bc s274 ball_nil) o199
lemma s199 : SubRefuteFrom 62292467712 (inpA 3959) 8 := subRefuteFrom_of_rootFree u199
abbrev L198 : List (ℕ × ℕ) := []
abbrev f198 : ℕ → St → Bool := FF 39738149221 1075054885 38663094336 4294967295 0
abbrev r198 : List St := RR 39738149221 [] 4294967295 0 0 7 (mkInpwA 39738149221 1075054885 L198 (inpA 2046))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c198 : checkNodeS 39738149221 1075054885 38663094336 4294967295 0 0 7 L198 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o198 : r198.all (f198 7) = true := by decide +kernel
lemma u198 : RootFree 39738149221 (inpA 2046) 7 [] := prove_rootFreeS c198 ball_nil o198
lemma s198 : SubRefuteFrom 39738149221 (inpA 2046) 7 := subRefuteFrom_of_rootFree u198
abbrev L197 : List (ℕ × ℕ) := []
abbrev f197 : ℕ → St → Bool := FF 13962052429 1075052813 12886999616 34359738367 0
abbrev r197 : List St := RR 13962052429 [] 34359738367 0 0 7 (mkInpwA 13962052429 1075052813 L197 (inpA 3838))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c197 : checkNodeS 13962052429 1075052813 12886999616 34359738367 0 0 7 L197 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o197 : r197.all (f197 7) = true := by decide +kernel
lemma u197 : RootFree 13962052429 (inpA 3838) 7 [] := prove_rootFreeS c197 ball_nil o197
lemma s197 : SubRefuteFrom 13962052429 (inpA 3838) 7 := subRefuteFrom_of_rootFree u197
abbrev L196 : List (ℕ × ℕ) := []
abbrev f196 : ℕ → St → Bool := FF 13962052429 1075052813 12886999616 34359738367 0
abbrev r196 : List St := RR 13962052429 [] 34359738367 0 0 7 (mkInpwA 13962052429 1075052813 L196 (inpA 3582))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c196 : checkNodeS 13962052429 1075052813 12886999616 34359738367 0 0 7 L196 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o196 : r196.all (f196 7) = true := by decide +kernel
lemma u196 : RootFree 13962052429 (inpA 3582) 7 [] := prove_rootFreeS c196 ball_nil o196
lemma s196 : SubRefuteFrom 13962052429 (inpA 3582) 7 := subRefuteFrom_of_rootFree u196
abbrev L195 : List (ℕ × ℕ) := [(53700201600,8)]
abbrev f195 : ℕ → St → Bool := FF 62292233856 17180395520 45111838336 134217727 32
abbrev r195 : List St := RR 62292233856 [] 134217727 32 32 8 (mkInpwA 62292233856 17180395520 L195 (inpA 3935))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c195 : checkNodeS 62292233856 17180395520 45111838336 134217727 32 32 8 L195 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o195 : r195.all (f195 8) = true := by decide +kernel
lemma u195 : RootFree 62292233856 (inpA 3935) 8 [] := prove_rootFreeS c195 (bc s273 ball_nil) o195
lemma s195 : SubRefuteFrom 62292233856 (inpA 3935) 8 := subRefuteFrom_of_rootFree u195
abbrev L194 : List (ℕ × ℕ) := []
abbrev f194 : ℕ → St → Bool := FF 60129775160 17179969592 42949805568 34359738367 0
abbrev r194 : List St := RR 60129775160 [] 34359738367 0 0 7 (mkInpwA 60129775160 17179969592 L194 (inpA 3070))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c194 : checkNodeS 60129775160 17179969592 42949805568 34359738367 0 0 7 L194 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o194 : r194.all (f194 7) = true := by decide +kernel
lemma u194 : RootFree 60129775160 (inpA 3070) 7 [] := prove_rootFreeS c194 ball_nil o194
lemma s194 : SubRefuteFrom 60129775160 (inpA 3070) 7 := subRefuteFrom_of_rootFree u194
abbrev L193 : List (ℕ × ℕ) := [(54093,6),(13958644557,6),(13958697792,6),(5368729925,6),(12884951820,6)]
abbrev f193 : ℕ → St → Bool := FF 13958697805 1073774861 12884922944 68719476735 545392672
abbrev r193 : List St := RR 13958697805 [] 68719476735 545392672 579479714 8 (mkInpwA 13958697805 1073774861 L193 (inpA 3838))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c193 : checkNodeS 13958697805 1073774861 12884922944 68719476735 545392672 579479714 8 L193 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o193 : r193.all (f193 8) = true := by decide +kernel
lemma u193 : RootFree 13958697805 (inpA 3838) 8 [] := prove_rootFreeS c193 (bc s256 (bc s269 (bc (subRefuteFrom_mono (by decide +kernel) s246) (bc s293 (bc s294 ball_nil))))) o193
lemma s193 : SubRefuteFrom 13958697805 (inpA 3838) 8 := subRefuteFrom_of_rootFree u193
abbrev L192 : List (ℕ × ℕ) := [(715825152,8)]
abbrev f192 : ℕ → St → Bool := FF 732868608 554467328 178401280 34359738367 32
abbrev r192 : List St := RR 732868608 [] 34359738367 32 32 8 (mkInpwA 732868608 554467328 L192 (inpA 3951))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c192 : checkNodeS 732868608 554467328 178401280 34359738367 32 32 8 L192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o192 : r192.all (f192 8) = true := by decide +kernel
lemma u192 : RootFree 732868608 (inpA 3951) 8 [] := prove_rootFreeS c192 (bc s266 ball_nil) o192
lemma s192 : SubRefuteFrom 732868608 (inpA 3951) 8 := subRefuteFrom_of_rootFree u192
abbrev L191 : List (ℕ × ℕ) := [(203889,6),(13045809,6),(13048896,6),(4527185,6),(12782640,6)]
abbrev f191 : ℕ → St → Bool := FF 13048945 329777 12719168 68719476735 545392672
abbrev r191 : List St := RR 13048945 [] 68719476735 545392672 579479714 8 (mkInpwA 13048945 329777 L191 (inpA 3070))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c191 : checkNodeS 13048945 329777 12719168 68719476735 545392672 579479714 8 L191 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o191 : r191.all (f191 8) = true := by decide +kernel
lemma u191 : RootFree 13048945 (inpA 3070) 8 [] := prove_rootFreeS c191 (bc s257 (bc s260 (bc (subRefuteFrom_mono (by decide +kernel) s243) (bc s290 (bc s292 ball_nil))))) o191
lemma s191 : SubRefuteFrom 13048945 (inpA 3070) 8 := subRefuteFrom_of_rootFree u191
abbrev L190 : List (ℕ × ℕ) := []
abbrev f190 : ℕ → St → Bool := FF 11717420 1083692 10633728 34359738367 0
abbrev r190 : List St := RR 11717420 [] 34359738367 0 0 7 (mkInpwA 11717420 1083692 L190 (inpA 3838))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c190 : checkNodeS 11717420 1083692 10633728 34359738367 0 0 7 L190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o190 : r190.all (f190 7) = true := by decide +kernel
lemma u190 : RootFree 11717420 (inpA 3838) 7 [] := prove_rootFreeS c190 ball_nil o190
lemma s190 : SubRefuteFrom 11717420 (inpA 3838) 7 := subRefuteFrom_of_rootFree u190
abbrev L189 : List (ℕ × ℕ) := [(11012778,6),(11182122,6),(11184768,6),(2663050,6),(9054370,6)]
abbrev f189 : ℕ → St → Bool := FF 11184810 559146 10625664 68719476735 545392672
abbrev r189 : List St := RR 11184810 [] 68719476735 545392672 579479714 8 (mkInpwA 11184810 559146 L189 (inpA 3966))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c189 : checkNodeS 11184810 559146 10625664 68719476735 545392672 579479714 8 L189 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o189 : r189.all (f189 8) = true := by decide +kernel
lemma u189 : RootFree 11184810 (inpA 3966) 8 [] := prove_rootFreeS c189 (bc s258 (bc s259 (bc (subRefuteFrom_mono (by decide +kernel) s241) (bc s289 (bc s291 ball_nil))))) o189
lemma s189 : SubRefuteFrom 11184810 (inpA 3966) 8 := subRefuteFrom_of_rootFree u189
abbrev L188 : List (ℕ × ℕ) := [(11184768,8)]
abbrev f188 : ℕ → St → Bool := FF 15445632 624640 14820992 4294967295 32
abbrev r188 : List St := RR 15445632 [] 4294967295 32 32 8 (mkInpwA 15445632 624640 L188 (inpA 3965))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c188 : checkNodeS 15445632 624640 14820992 4294967295 32 32 8 L188 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o188 : r188.all (f188 8) = true := by decide +kernel
lemma u188 : RootFree 15445632 (inpA 3965) 8 [] := prove_rootFreeS c188 (bc s263 ball_nil) o188
lemma s188 : SubRefuteFrom 15445632 (inpA 3965) 8 := subRefuteFrom_of_rootFree u188
abbrev L187 : List (ℕ × ℕ) := [(11184768,8)]
abbrev f187 : ℕ → St → Bool := FF 15445632 624640 14820992 4294967295 32
abbrev r187 : List St := RR 15445632 [] 4294967295 32 32 8 (mkInpwA 15445632 624640 L187 (inpA 3963))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c187 : checkNodeS 15445632 624640 14820992 4294967295 32 32 8 L187 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o187 : r187.all (f187 8) = true := by decide +kernel
lemma u187 : RootFree 15445632 (inpA 3963) 8 [] := prove_rootFreeS c187 (bc s262 ball_nil) o187
lemma s187 : SubRefuteFrom 15445632 (inpA 3963) 8 := subRefuteFrom_of_rootFree u187
abbrev L186 : List (ℕ × ℕ) := [(61069295616,7)]
abbrev f186 : ℕ → St → Bool := FF 61083975680 17716838400 43367137280 4294967295 32
abbrev r186 : List St := RR 61083975680 [] 4294967295 32 32 7 (mkInpwA 61083975680 17716838400 L186 (inpA 4079))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c186 : checkNodeS 61083975680 17716838400 43367137280 4294967295 32 32 7 L186 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o186 : r186.all (f186 7) = true := by decide +kernel
lemma u186 : RootFree 61083975680 (inpA 4079) 7 [] := prove_rootFreeS c186 (bc s254 ball_nil) o186
lemma s186 : SubRefuteFrom 61083975680 (inpA 4079) 7 := subRefuteFrom_of_rootFree u186
abbrev L185 : List (ℕ × ℕ) := [(53435633664,7)]
abbrev f185 : ℕ → St → Bool := FF 53448478720 18807586816 34640891904 68719476735 32
abbrev r185 : List St := RR 53448478720 [] 68719476735 32 32 7 (mkInpwA 53448478720 18807586816 L185 (inpA 4079))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c185 : checkNodeS 53448478720 18807586816 34640891904 68719476735 32 32 7 L185 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o185 : r185.all (f185 7) = true := by decide +kernel
lemma u185 : RootFree 53448478720 (inpA 4079) 7 [] := prove_rootFreeS c185 (bc s253 ball_nil) o185
lemma s185 : SubRefuteFrom 53448478720 (inpA 4079) 7 := subRefuteFrom_of_rootFree u185
abbrev L184 : List (ℕ × ℕ) := [(749912064,6)]
abbrev f184 : ℕ → St → Bool := FF 47994552320 605061120 47389491200 4294967295 32
abbrev r184 : List St := RR 47994552320 [] 4294967295 32 32 6 (mkInpwA 47994552320 605061120 L184 (inpA 4079))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c184 : checkNodeS 47994552320 605061120 47389491200 4294967295 32 32 6 L184 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o184 : r184.all (f184 6) = true := by decide +kernel
lemma u184 : RootFree 47994552320 (inpA 4079) 6 [] := prove_rootFreeS c184 (bc (subRefuteFrom_mono (by decide +kernel) s218) ball_nil) o184
lemma s184 : SubRefuteFrom 47994552320 (inpA 4079) 6 := subRefuteFrom_of_rootFree u184
abbrev L183 : List (ℕ × ℕ) := [(698781696,6)]
abbrev f183 : ℕ → St → Bool := FF 44722196480 1627684864 43094511616 34359738367 32
abbrev r183 : List St := RR 44722196480 [] 34359738367 32 32 6 (mkInpwA 44722196480 1627684864 L183 (inpA 4079))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c183 : checkNodeS 44722196480 1627684864 43094511616 34359738367 32 32 6 L183 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o183 : r183.all (f183 6) = true := by decide +kernel
lemma u183 : RootFree 44722196480 (inpA 4079) 6 [] := prove_rootFreeS c183 (bc (subRefuteFrom_mono (by decide +kernel) s217) ball_nil) o183
lemma s183 : SubRefuteFrom 44722196480 (inpA 4079) 6 := subRefuteFrom_of_rootFree u183
abbrev L182 : List (ℕ × ℕ) := [(56720621568,6)]
abbrev f182 : ℕ → St → Bool := FF 65446871040 17784897536 47661973504 4294967295 32
abbrev r182 : List St := RR 65446871040 [] 4294967295 32 32 6 (mkInpwA 65446871040 17784897536 L182 (inpA 4079))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c182 : checkNodeS 65446871040 17784897536 47661973504 4294967295 32 32 6 L182 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o182 : r182.all (f182 6) = true := by decide +kernel
lemma u182 : RootFree 65446871040 (inpA 4079) 6 [] := prove_rootFreeS c182 (bc (subRefuteFrom_mono (by decide +kernel) s239) ball_nil) o182
lemma s182 : SubRefuteFrom 65446871040 (inpA 4079) 6 := subRefuteFrom_of_rootFree u182
abbrev L181 : List (ℕ × ℕ) := []
abbrev f181 : ℕ → St → Bool := FF 62174527488 18807521280 43367006208 34359738367 0
abbrev r181 : List St := RR 62174527488 [] 34359738367 0 0 5 (mkInpwA 62174527488 18807521280 L181 (inpA 4079))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c181 : checkNodeS 62174527488 18807521280 43367006208 34359738367 0 0 5 L181 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o181 : r181.all (f181 5) = true := by decide +kernel
lemma u181 : RootFree 62174527488 (inpA 4079) 5 [] := prove_rootFreeS c181 ball_nil o181
lemma s181 : SubRefuteFrom 62174527488 (inpA 4079) 5 := subRefuteFrom_of_rootFree u181
abbrev L180 : List (ℕ × ℕ) := [(30534647808,7),(61069295616,7)]
abbrev f180 : ℕ → St → Bool := FF 65431388160 17783947264 47647440896 34359738367 2080
abbrev r180 : List St := RR 65431388160 [] 34359738367 2080 2080 7 (mkInpwA 65431388160 17783947264 L180 (inpA 4079))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c180 : checkNodeS 65431388160 17783947264 47647440896 34359738367 2080 2080 7 L180 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o180 : r180.all (f180 7) = true := by decide +kernel
lemma u180 : RootFree 65431388160 (inpA 4079) 7 [] := prove_rootFreeS c180 (bc s252 (bc s254 ball_nil)) o180
lemma s180 : SubRefuteFrom 65431388160 (inpA 4079) 7 := subRefuteFrom_of_rootFree u180
abbrev L179 : List (ℕ × ℕ) := [(13315200,6)]
abbrev f179 : ℕ → St → Bool := FF 53700406400 17180461056 36519945344 4294967295 32
abbrev r179 : List St := RR 53700406400 [] 4294967295 32 32 6 (mkInpwA 53700406400 17180461056 L179 (inpA 3967))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c179 : checkNodeS 53700406400 17180461056 36519945344 4294967295 32 32 6 L179 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o179 : r179.all (f179 6) = true := by decide +kernel
lemma u179 : RootFree 53700406400 (inpA 3967) 6 [] := prove_rootFreeS c179 (bc s244 ball_nil) o179
lemma s179 : SubRefuteFrom 53700406400 (inpA 3967) 6 := subRefuteFrom_of_rootFree u179
abbrev L172 : List (ℕ × ℕ) := [(13048896,8)]
abbrev f172 : ℕ → St → Bool := FF 52626398272 18253940736 34372457536 34359738367 32
abbrev r172 : List St := RR 52626398272 [] 34359738367 32 32 8 (mkInpwA 52626398272 18253940736 L172 (inpA 2043))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c172 : checkNodeS 52626398272 18253940736 34372457536 34359738367 32 32 8 L172 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o172 : r172.all (f172 8) = true := by decide +kernel
lemma u172 : RootFree 52626398272 (inpA 2043) 8 [] := prove_rootFreeS c172 (bc s265 ball_nil) o172
abbrev L173 : List (ℕ × ℕ) := [(13048896,8)]
abbrev f173 : ℕ → St → Bool := FF 52626398272 18253940736 34372457536 34359738367 32
abbrev r173 : List St := RR 52626398272 [258048] 34359738367 32 32 8 (mkInpwA 52626398272 18253940736 L173 (inpA 2039))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c173 : checkNodeS 52626398272 18253940736 34372457536 34359738367 32 32 8 L173 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o173 : r173.all (f173 8) = true := by decide +kernel
lemma u173 : RootFree 52626398272 (inpA 2039) 8 [258048] := prove_rootFreeS c173 (bc s264 ball_nil) o173
abbrev L174 : List (ℕ × ℕ) := [(52613553216,8)]
abbrev f174 : ℕ → St → Bool := FF 52626398272 18253940736 34372457536 34359738367 32
abbrev r174 : List St := RR 52626398272 [16515072,258048] 34359738367 32 32 8 (mkInpwA 52626398272 18253940736 L174 (inpA 2045))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c174 : checkNodeS 52626398272 18253940736 34372457536 34359738367 32 32 8 L174 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o174 : r174.all (f174 8) = true := by decide +kernel
lemma u174 : RootFree 52626398272 (inpA 2045) 8 [16515072,258048] := prove_rootFreeS c174 (bc s272 ball_nil) o174
abbrev L175 : List (ℕ × ℕ) := [(52613553216,7),(52626197568,7),(13048896,6)]
abbrev f175 : ℕ → St → Bool := FF 52626398272 18253940736 34372457536 34359738367 133152
abbrev r175 : List St := RR 52626398272 [4032,16515072,258048] 34359738367 133152 141409 8 (mkInpwA 52626398272 18253940736 L175 (inpA 2047))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c175 : checkNodeS 52626398272 18253940736 34372457536 34359738367 133152 141409 8 L175 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o175 : r175.all (f175 8) = true := by decide +kernel
lemma u175 : RootFree 52626398272 (inpA 2047) 8 [4032,16515072,258048] := prove_rootFreeS c175 (bc s247 (bc s248 (bc s242 ball_nil))) o175
set_option maxRecDepth 100000 in
lemma u176 : RootFree 52626398272 (inpA 2047) 8 [16515072,258048] := rootFree_split 4032 (by decide +kernel) u174 u175
set_option maxRecDepth 100000 in
lemma u177 : RootFree 52626398272 (inpA 2047) 8 [258048] := rootFree_split 16515072 (by decide +kernel) u173 u176
set_option maxRecDepth 100000 in
lemma u178 : RootFree 52626398272 (inpA 2047) 8 [] := rootFree_split 258048 (by decide +kernel) u172 u177
lemma s178 : SubRefuteFrom 52626398272 (inpA 2047) 8 := subRefuteFrom_of_rootFree u178
abbrev L171 : List (ℕ × ℕ) := [(11184768,6)]
abbrev f171 : ℕ → St → Bool := FF 45108341376 559104 45107782272 134217727 32
abbrev r171 : List St := RR 45108341376 [] 134217727 32 32 6 (mkInpwA 45108341376 559104 L171 (inpA 3967))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c171 : checkNodeS 45108341376 559104 45107782272 134217727 32 32 6 L171 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o171 : r171.all (f171 6) = true := by decide +kernel
lemma u171 : RootFree 45108341376 (inpA 3967) 6 [] := prove_rootFreeS c171 (bc s241 ball_nil) o171
lemma s171 : SubRefuteFrom 45108341376 (inpA 3967) 6 := subRefuteFrom_of_rootFree u171
abbrev L170 : List (ℕ × ℕ) := [(27924209664,6)]
abbrev f170 : ℕ → St → Bool := FF 27924211328 17180491776 10743719552 4294967295 32
abbrev r170 : List St := RR 27924211328 [] 4294967295 32 32 6 (mkInpwA 27924211328 17180491776 L170 (inpA 3967))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c170 : checkNodeS 27924211328 17180491776 10743719552 4294967295 32 32 6 L170 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o170 : r170.all (f170 6) = true := by decide +kernel
lemma u170 : RootFree 27924211328 (inpA 3967) 6 [] := prove_rootFreeS c170 (bc (subRefuteFrom_mono (by decide +kernel) s232) ball_nil) o170
lemma s170 : SubRefuteFrom 27924211328 (inpA 3967) 6 := subRefuteFrom_of_rootFree u170
abbrev L163 : List (ℕ × ℕ) := [(13958697792,8)]
abbrev f163 : ℕ → St → Bool := FF 13962105664 1075085568 12887020096 34359738367 32
abbrev r163 : List St := RR 13962105664 [] 34359738367 32 32 8 (mkInpwA 13962105664 1075085568 L163 (inpA 3581))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c163 : checkNodeS 13962105664 1075085568 12887020096 34359738367 32 32 8 L163 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o163 : r163.all (f163 8) = true := by decide +kernel
lemma u163 : RootFree 13962105664 (inpA 3581) 8 [] := prove_rootFreeS c163 (bc s271 ball_nil) o163
abbrev L164 : List (ℕ × ℕ) := [(13958697792,8)]
abbrev f164 : ℕ → St → Bool := FF 13962105664 1075085568 12887020096 34359738367 32
abbrev r164 : List St := RR 13962105664 [4032] 34359738367 32 32 8 (mkInpwA 13962105664 1075085568 L164 (inpA 3551))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c164 : checkNodeS 13962105664 1075085568 12887020096 34359738367 32 32 8 L164 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o164 : r164.all (f164 8) = true := by decide +kernel
lemma u164 : RootFree 13962105664 (inpA 3551) 8 [4032] := prove_rootFreeS c164 (bc s270 ball_nil) o164
abbrev L165 : List (ℕ × ℕ) := [(3461952,8)]
abbrev f165 : ℕ → St → Bool := FF 13962105664 1075085568 12887020096 34359738367 32
abbrev r165 : List St := RR 13962105664 [67645734912,4032] 34359738367 32 32 8 (mkInpwA 13962105664 1075085568 L165 (inpA 3579))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c165 : checkNodeS 13962105664 1075085568 12887020096 34359738367 32 32 8 L165 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o165 : r165.all (f165 8) = true := by decide +kernel
lemma u165 : RootFree 13962105664 (inpA 3579) 8 [67645734912,4032] := prove_rootFreeS c165 (bc s261 ball_nil) o165
abbrev L166 : List (ℕ × ℕ) := [(3461952,7),(13962104832,7),(13958697792,6)]
abbrev f166 : ℕ → St → Bool := FF 13962105664 1075085568 12887020096 34359738367 133152
abbrev r166 : List St := RR 13962105664 [258048,67645734912,4032] 34359738367 133152 141409 8 (mkInpwA 13962105664 1075085568 L166 (inpA 3583))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c166 : checkNodeS 13962105664 1075085568 12887020096 34359738367 133152 141409 8 L166 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o166 : r166.all (f166 8) = true := by decide +kernel
lemma u166 : RootFree 13962105664 (inpA 3583) 8 [258048,67645734912,4032] := prove_rootFreeS c166 (bc s240 (bc s250 (bc s245 ball_nil))) o166
set_option maxRecDepth 100000 in
lemma u167 : RootFree 13962105664 (inpA 3583) 8 [67645734912,4032] := rootFree_split 258048 (by decide +kernel) u165 u166
set_option maxRecDepth 100000 in
lemma u168 : RootFree 13962105664 (inpA 3583) 8 [4032] := rootFree_split 67645734912 (by decide +kernel) u164 u167
set_option maxRecDepth 100000 in
lemma u169 : RootFree 13962105664 (inpA 3583) 8 [] := rootFree_split 4032 (by decide +kernel) u163 u168
lemma s169 : SubRefuteFrom 13962105664 (inpA 3583) 8 := subRefuteFrom_of_rootFree u169
abbrev L162 : List (ℕ × ℕ) := []
abbrev f162 : ℕ → St → Bool := FF 60144451640 17179967544 42964484096 68719476735 0
abbrev r162 : List St := RR 60144451640 [] 68719476735 0 0 5 (mkInpwA 60144451640 17179967544 L162 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c162 : checkNodeS 60144451640 17179967544 42964484096 68719476735 0 0 5 L162 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o162 : r162.all (f162 5) = true := by decide +kernel
lemma u162 : RootFree 60144451640 (inpA 4094) 5 [] := prove_rootFreeS c162 ball_nil o162
lemma s162 : SubRefuteFrom 60144451640 (inpA 4094) 5 := subRefuteFrom_of_rootFree u162
abbrev L161 : List (ℕ × ℕ) := []
abbrev f161 : ℕ → St → Bool := FF 52626395185 18253938737 34372456448 34359738367 0
abbrev r161 : List St := RR 52626395185 [] 34359738367 0 0 6 (mkInpwA 52626395185 18253938737 L161 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c161 : checkNodeS 52626395185 18253938737 34372456448 34359738367 0 0 6 L161 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o161 : r161.all (f161 6) = true := by decide +kernel
lemma u161 : RootFree 52626395185 (inpA 4094) 6 [] := prove_rootFreeS c161 ball_nil o161
lemma s161 : SubRefuteFrom 52626395185 (inpA 4094) 6 := subRefuteFrom_of_rootFree u161
abbrev L160 : List (ℕ × ℕ) := []
abbrev f160 : ℕ → St → Bool := FF 47256354860 1081388 47255273472 34359738367 0
abbrev r160 : List St := RR 47256354860 [] 34359738367 0 0 6 (mkInpwA 47256354860 1081388 L160 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c160 : checkNodeS 47256354860 1081388 47255273472 34359738367 0 0 6 L160 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o160 : r160.all (f160 6) = true := by decide +kernel
lemma u160 : RootFree 47256354860 (inpA 4094) 6 [] := prove_rootFreeS c160 ball_nil o160
lemma s160 : SubRefuteFrom 47256354860 (inpA 4094) 6 := subRefuteFrom_of_rootFree u160
abbrev L159 : List (ℕ × ℕ) := []
abbrev f159 : ℕ → St → Bool := FF 44034330665 1074036777 42960293888 68719476735 0
abbrev r159 : List St := RR 44034330665 [] 68719476735 0 0 5 (mkInpwA 44034330665 1074036777 L159 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c159 : checkNodeS 44034330665 1074036777 42960293888 68719476735 0 0 5 L159 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o159 : r159.all (f159 5) = true := by decide +kernel
lemma u159 : RootFree 44034330665 (inpA 4094) 5 [] := prove_rootFreeS c159 ball_nil o159
lemma s159 : SubRefuteFrom 44034330665 (inpA 4094) 5 := subRefuteFrom_of_rootFree u159
abbrev L158 : List (ℕ × ℕ) := [(30072225792,6)]
abbrev f158 : ℕ → St → Bool := FF 64440483840 17181016064 47259467776 4294967295 32
abbrev r158 : List St := RR 64440483840 [] 4294967295 32 32 6 (mkInpwA 64440483840 17181016064 L158 (inpA 3583))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c158 : checkNodeS 64440483840 17181016064 47259467776 4294967295 32 32 6 L158 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o158 : r158.all (f158 6) = true := by decide +kernel
lemma u158 : RootFree 64440483840 (inpA 3583) 6 [] := prove_rootFreeS c158 (bc (subRefuteFrom_mono (by decide +kernel) s233) ball_nil) o158
lemma s158 : SubRefuteFrom 64440483840 (inpA 3583) 6 := subRefuteFrom_of_rootFree u158
abbrev L157 : List (ℕ × ℕ) := [(27924209664,7)]
abbrev f157 : ℕ → St → Bool := FF 62292467712 17180491776 45111975936 4294967295 32
abbrev r157 : List St := RR 62292467712 [] 4294967295 32 32 7 (mkInpwA 62292467712 17180491776 L157 (inpA 3967))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c157 : checkNodeS 62292467712 17180491776 45111975936 4294967295 32 32 7 L157 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o157 : r157.all (f157 7) = true := by decide +kernel
lemma u157 : RootFree 62292467712 (inpA 3967) 7 [] := prove_rootFreeS c157 (bc s251 ball_nil) o157
lemma s157 : SubRefuteFrom 62292467712 (inpA 3967) 7 := subRefuteFrom_of_rootFree u157
abbrev L156 : List (ℕ × ℕ) := []
abbrev f156 : ℕ → St → Bool := FF 60144225848 17179871288 42964354560 34359738367 0
abbrev r156 : List St := RR 60144225848 [] 34359738367 0 0 6 (mkInpwA 60144225848 17179871288 L156 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c156 : checkNodeS 60144225848 17179871288 42964354560 34359738367 0 0 6 L156 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o156 : r156.all (f156 6) = true := by decide +kernel
lemma u156 : RootFree 60144225848 (inpA 4094) 6 [] := prove_rootFreeS c156 ball_nil o156
lemma s156 : SubRefuteFrom 60144225848 (inpA 4094) 6 := subRefuteFrom_of_rootFree u156
abbrev L155 : List (ℕ × ℕ) := []
abbrev f155 : ℕ → St → Bool := FF 47256177452 1050924 47255126528 68719476735 0
abbrev r155 : List St := RR 47256177452 [] 68719476735 0 0 5 (mkInpwA 47256177452 1050924 L155 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c155 : checkNodeS 47256177452 1050924 47255126528 68719476735 0 0 5 L155 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o155 : r155.all (f155 5) = true := by decide +kernel
lemma u155 : RootFree 47256177452 (inpA 4094) 5 [] := prove_rootFreeS c155 ball_nil o155
lemma s155 : SubRefuteFrom 47256177452 (inpA 4094) 5 := subRefuteFrom_of_rootFree u155
abbrev L154 : List (ℕ × ℕ) := []
abbrev f154 : ℕ → St → Bool := FF 44034165353 1074006057 42960159296 68719476735 0
abbrev r154 : List St := RR 44034165353 [] 68719476735 0 0 5 (mkInpwA 44034165353 1074006057 L154 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c154 : checkNodeS 44034165353 1074006057 42960159296 68719476735 0 0 5 L154 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o154 : r154.all (f154 5) = true := by decide +kernel
lemma u154 : RootFree 44034165353 (inpA 4094) 5 [] := prove_rootFreeS c154 ball_nil o154
lemma s154 : SubRefuteFrom 44034165353 (inpA 4094) 5 := subRefuteFrom_of_rootFree u154
abbrev L153 : List (ℕ × ℕ) := []
abbrev f153 : ℕ → St → Bool := FF 13962052429 1075052813 12886999616 34359738367 0
abbrev r153 : List St := RR 13962052429 [] 34359738367 0 0 6 (mkInpwA 13962052429 1075052813 L153 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c153 : checkNodeS 13962052429 1075052813 12886999616 34359738367 0 0 6 L153 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o153 : r153.all (f153 6) = true := by decide +kernel
lemma u153 : RootFree 13962052429 (inpA 4094) 6 [] := prove_rootFreeS c153 ball_nil o153
lemma s153 : SubRefuteFrom 13962052429 (inpA 4094) 6 := subRefuteFrom_of_rootFree u153
abbrev L152 : List (ℕ × ℕ) := [(15208064,6)]
abbrev f152 : ℕ → St → Bool := FF 62292233856 17180395520 45111838336 134217727 32
abbrev r152 : List St := RR 62292233856 [] 134217727 32 32 6 (mkInpwA 62292233856 17180395520 L152 (inpA 3967))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c152 : checkNodeS 62292233856 17180395520 45111838336 134217727 32 32 6 L152 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o152 : r152.all (f152 6) = true := by decide +kernel
lemma u152 : RootFree 62292233856 (inpA 3967) 6 [] := prove_rootFreeS c152 (bc s284 ball_nil) o152
lemma s152 : SubRefuteFrom 62292233856 (inpA 3967) 6 := subRefuteFrom_of_rootFree u152
abbrev L151 : List (ℕ × ℕ) := []
abbrev f151 : ℕ → St → Bool := FF 47244823340 35116 47244788224 68719476735 0
abbrev r151 : List St := RR 47244823340 [] 68719476735 0 0 5 (mkInpwA 47244823340 35116 L151 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c151 : checkNodeS 47244823340 35116 47244788224 68719476735 0 0 5 L151 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o151 : r151.all (f151 5) = true := by decide +kernel
lemma u151 : RootFree 47244823340 (inpA 4094) 5 [] := prove_rootFreeS c151 ball_nil o151
lemma s151 : SubRefuteFrom 47244823340 (inpA 4094) 5 := subRefuteFrom_of_rootFree u151
abbrev L150 : List (ℕ × ℕ) := []
abbrev f150 : ℕ → St → Bool := FF 44023585385 1073776681 42949808704 68719476735 0
abbrev r150 : List St := RR 44023585385 [] 68719476735 0 0 7 (mkInpwA 44023585385 1073776681 L150 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c150 : checkNodeS 44023585385 1073776681 42949808704 68719476735 0 0 7 L150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o150 : r150.all (f150 7) = true := by decide +kernel
lemma u150 : RootFree 44023585385 (inpA 4094) 7 [] := prove_rootFreeS c150 ball_nil o150
lemma s150 : SubRefuteFrom 44023585385 (inpA 4094) 7 := subRefuteFrom_of_rootFree u150
abbrev L149 : List (ℕ × ℕ) := []
abbrev f149 : ℕ → St → Bool := FF 39728601445 1073744165 38654857280 68719476735 0
abbrev r149 : List St := RR 39728601445 [] 68719476735 0 0 5 (mkInpwA 39728601445 1073744165 L149 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c149 : checkNodeS 39728601445 1073744165 38654857280 68719476735 0 0 5 L149 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o149 : r149.all (f149 5) = true := by decide +kernel
lemma u149 : RootFree 39728601445 (inpA 4094) 5 [] := prove_rootFreeS c149 ball_nil o149
lemma s149 : SubRefuteFrom 39728601445 (inpA 4094) 5 := subRefuteFrom_of_rootFree u149
abbrev L148 : List (ℕ × ℕ) := []
abbrev f148 : ℕ → St → Bool := FF 13958697805 1073774861 12884922944 68719476735 0
abbrev r148 : List St := RR 13958697805 [] 68719476735 0 0 7 (mkInpwA 13958697805 1073774861 L148 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c148 : checkNodeS 13958697805 1073774861 12884922944 68719476735 0 0 7 L148 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o148 : r148.all (f148 7) = true := by decide +kernel
lemma u148 : RootFree 13958697805 (inpA 4094) 7 [] := prove_rootFreeS c148 ball_nil o148
lemma s148 : SubRefuteFrom 13958697805 (inpA 4094) 7 := subRefuteFrom_of_rootFree u148
abbrev L147 : List (ℕ × ℕ) := []
abbrev f147 : ℕ → St → Bool := FF 48318385005 1073744173 47244640832 34359738367 0
abbrev r147 : List St := RR 48318385005 [] 34359738367 0 0 5 (mkInpwA 48318385005 1073744173 L147 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c147 : checkNodeS 48318385005 1073744173 47244640832 34359738367 0 0 5 L147 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o147 : r147.all (f147 5) = true := by decide +kernel
lemma u147 : RootFree 48318385005 (inpA 4094) 5 [] := prove_rootFreeS c147 ball_nil o147
lemma s147 : SubRefuteFrom 48318385005 (inpA 4094) 5 := subRefuteFrom_of_rootFree u147
abbrev L146 : List (ℕ × ℕ) := []
abbrev f146 : ℕ → St → Bool := FF 14913080 100408 14812672 68719476735 0
abbrev r146 : List St := RR 14913080 [] 68719476735 0 0 5 (mkInpwA 14913080 100408 L146 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c146 : checkNodeS 14913080 100408 14812672 68719476735 0 0 5 L146 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o146 : r146.all (f146 5) = true := by decide +kernel
lemma u146 : RootFree 14913080 (inpA 4094) 5 [] := prove_rootFreeS c146 ball_nil o146
lemma s146 : SubRefuteFrom 14913080 (inpA 4094) 5 := subRefuteFrom_of_rootFree u146
abbrev L145 : List (ℕ × ℕ) := []
abbrev f145 : ℕ → St → Bool := FF 13048945 329777 12719168 68719476735 0
abbrev r145 : List St := RR 13048945 [] 68719476735 0 0 7 (mkInpwA 13048945 329777 L145 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c145 : checkNodeS 13048945 329777 12719168 68719476735 0 0 7 L145 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o145 : r145.all (f145 7) = true := by decide +kernel
lemma u145 : RootFree 13048945 (inpA 4094) 7 [] := prove_rootFreeS c145 ball_nil o145
lemma s145 : SubRefuteFrom 13048945 (inpA 4094) 7 := subRefuteFrom_of_rootFree u145
abbrev L144 : List (ℕ × ℕ) := []
abbrev f144 : ℕ → St → Bool := FF 10918505 297001 10621504 68719476735 0
abbrev r144 : List St := RR 10918505 [] 68719476735 0 0 7 (mkInpwA 10918505 297001 L144 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c144 : checkNodeS 10918505 297001 10621504 68719476735 0 0 7 L144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o144 : r144.all (f144 7) = true := by decide +kernel
lemma u144 : RootFree 10918505 (inpA 4094) 7 [] := prove_rootFreeS c144 ball_nil o144
lemma s144 : SubRefuteFrom 10918505 (inpA 4094) 7 := subRefuteFrom_of_rootFree u144
abbrev L143 : List (ℕ × ℕ) := []
abbrev f143 : ℕ → St → Bool := FF 6657625 360473 6297152 68719476735 0
abbrev r143 : List St := RR 6657625 [] 68719476735 0 0 5 (mkInpwA 6657625 360473 L143 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c143 : checkNodeS 6657625 360473 6297152 68719476735 0 0 5 L143 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o143 : r143.all (f143 5) = true := by decide +kernel
lemma u143 : RootFree 6657625 (inpA 4094) 5 [] := prove_rootFreeS c143 ball_nil o143
lemma s143 : SubRefuteFrom 6657625 (inpA 4094) 5 := subRefuteFrom_of_rootFree u143
abbrev L142 : List (ℕ × ℕ) := [(15208064,6)]
abbrev f142 : ℕ → St → Bool := FF 15445632 624640 14820992 4294967295 32
abbrev r142 : List St := RR 15445632 [] 4294967295 32 32 6 (mkInpwA 15445632 624640 L142 (inpA 3967))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c142 : checkNodeS 15445632 624640 14820992 4294967295 32 32 6 L142 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o142 : r142.all (f142 6) = true := by decide +kernel
lemma u142 : RootFree 15445632 (inpA 3967) 6 [] := prove_rootFreeS c142 (bc s284 ball_nil) o142
lemma s142 : SubRefuteFrom 15445632 (inpA 3967) 6 := subRefuteFrom_of_rootFree u142
abbrev L141 : List (ℕ × ℕ) := []
abbrev f141 : ℕ → St → Bool := FF 15175737 360505 14815232 34359738367 0
abbrev r141 : List St := RR 15175737 [] 34359738367 0 0 5 (mkInpwA 15175737 360505 L141 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c141 : checkNodeS 15175737 360505 14815232 34359738367 0 0 5 L141 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o141 : r141.all (f141 5) = true := by decide +kernel
lemma u141 : RootFree 15175737 (inpA 4094) 5 [] := prove_rootFreeS c141 ball_nil o141
lemma s141 : SubRefuteFrom 15175737 (inpA 4094) 5 := subRefuteFrom_of_rootFree u141
abbrev L140 : List (ℕ × ℕ) := []
abbrev f140 : ℕ → St → Bool := FF 11799405 1313069 10486336 4294967295 0
abbrev r140 : List St := RR 11799405 [] 4294967295 0 0 5 (mkInpwA 11799405 1313069 L140 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c140 : checkNodeS 11799405 1313069 10486336 4294967295 0 0 5 L140 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o140 : r140.all (f140 5) = true := by decide +kernel
lemma u140 : RootFree 11799405 (inpA 4094) 5 [] := prove_rootFreeS c140 ball_nil o140
lemma s140 : SubRefuteFrom 11799405 (inpA 4094) 5 := subRefuteFrom_of_rootFree u140
abbrev L139 : List (ℕ × ℕ) := []
abbrev f139 : ℕ → St → Bool := FF 237177 100409 136768 34359738367 0
abbrev r139 : List St := RR 237177 [] 34359738367 0 0 5 (mkInpwA 237177 100409 L139 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c139 : checkNodeS 237177 100409 136768 34359738367 0 0 5 L139 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o139 : r139.all (f139 5) = true := by decide +kernel
lemma u139 : RootFree 237177 (inpA 4094) 5 [] := prove_rootFreeS c139 ball_nil o139
lemma s139 : SubRefuteFrom 237177 (inpA 4094) 5 := subRefuteFrom_of_rootFree u139
abbrev L138 : List (ℕ × ℕ) := []
abbrev f138 : ℕ → St → Bool := FF 187245 35117 152128 34359738367 0
abbrev r138 : List St := RR 187245 [] 34359738367 0 0 5 (mkInpwA 187245 35117 L138 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c138 : checkNodeS 187245 35117 152128 34359738367 0 0 5 L138 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o138 : r138.all (f138 5) = true := by decide +kernel
lemma u138 : RootFree 187245 (inpA 4094) 5 [] := prove_rootFreeS c138 ball_nil o138
lemma s138 : SubRefuteFrom 187245 (inpA 4094) 5 := subRefuteFrom_of_rootFree u138
abbrev L137 : List (ℕ × ℕ) := [(886259712,6),(56720621568,6)]
abbrev f137 : ℕ → St → Bool := FF 56720834560 17784963072 38935871488 34359738367 2080
abbrev r137 : List St := RR 56720834560 [] 34359738367 2080 2080 6 (mkInpwA 56720834560 17784963072 L137 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c137 : checkNodeS 56720834560 17784963072 38935871488 34359738367 2080 2080 6 L137 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o137 : r137.all (f137 6) = true := by decide +kernel
lemma u137 : RootFree 56720834560 (inpA 4095) 6 [] := prove_rootFreeS c137 (bc s220 (bc s239 ball_nil)) o137
lemma s137 : SubRefuteFrom 56720834560 (inpA 4095) 6 := subRefuteFrom_of_rootFree u137
abbrev L136 : List (ℕ × ℕ) := [(30072225792,6),(30534647808,6)]
abbrev f136 : ℕ → St → Bool := FF 30541987840 17248124928 13293862912 34359738367 2080
abbrev r136 : List St := RR 30541987840 [] 34359738367 2080 2080 6 (mkInpwA 30541987840 17248124928 L136 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c136 : checkNodeS 30541987840 17248124928 13293862912 34359738367 2080 2080 6 L136 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o136 : r136.all (f136 6) = true := by decide +kernel
lemma u136 : RootFree 30541987840 (inpA 4095) 6 [] := prove_rootFreeS c136 (bc s233 (bc s235 ball_nil)) o136
lemma s136 : SubRefuteFrom 30541987840 (inpA 4095) 6 := subRefuteFrom_of_rootFree u136
abbrev L135 : List (ℕ × ℕ) := []
abbrev f135 : ℕ → St → Bool := FF 27269632000 18270748672 8998883328 68719476735 0
abbrev r135 : List St := RR 27269632000 [] 68719476735 0 0 5 (mkInpwA 27269632000 18270748672 L135 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c135 : checkNodeS 27269632000 18270748672 8998883328 68719476735 0 0 5 L135 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o135 : r135.all (f135 5) = true := by decide +kernel
lemma u135 : RootFree 27269632000 (inpA 4095) 5 [] := prove_rootFreeS c135 ball_nil o135
lemma s135 : SubRefuteFrom 27269632000 (inpA 4095) 5 := subRefuteFrom_of_rootFree u135
abbrev L134 : List (ℕ × ℕ) := [(27263078400,6),(44711448576,6),(53435633664,6),(61069295616,6)]
abbrev f134 : ℕ → St → Bool := FF 62159818752 18807357440 43352461312 68719476735 8521760
abbrev r134 : List St := RR 62159818752 [] 68719476735 8521760 8788065 7 (mkInpwA 62159818752 18807357440 L134 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c134 : checkNodeS 62159818752 18807357440 43352461312 68719476735 8521760 8788065 7 L134 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o134 : r134.all (f134 7) = true := by decide +kernel
lemma u134 : RootFree 62159818752 (inpA 4095) 7 [] := prove_rootFreeS c134 (bc s234 (bc s236 (bc s237 (bc s238 ball_nil)))) o134
lemma s134 : SubRefuteFrom 62159818752 (inpA 4095) 7 := subRefuteFrom_of_rootFree u134
abbrev L133 : List (ℕ × ℕ) := []
abbrev f133 : ℕ → St → Bool := FF 60144455168 17179969536 42964485632 4294967295 0
abbrev r133 : List St := RR 60144455168 [] 4294967295 0 0 5 (mkInpwA 60144455168 17179969536 L133 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c133 : checkNodeS 60144455168 17179969536 42964485632 4294967295 0 0 5 L133 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o133 : r133.all (f133 5) = true := by decide +kernel
lemma u133 : RootFree 60144455168 (inpA 4095) 5 [] := prove_rootFreeS c133 ball_nil o133
lemma s133 : SubRefuteFrom 60144455168 (inpA 4095) 5 := subRefuteFrom_of_rootFree u133
abbrev L132 : List (ℕ × ℕ) := [(13847808,6),(55848209664,6)]
abbrev f132 : ℕ → St → Bool := FF 55848422656 17180985600 38667437056 34359738367 2080
abbrev r132 : List St := RR 55848422656 [] 34359738367 2080 2080 6 (mkInpwA 55848422656 17180985600 L132 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c132 : checkNodeS 55848422656 17180985600 38667437056 34359738367 2080 2080 6 L132 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o132 : r132.all (f132 6) = true := by decide +kernel
lemma u132 : RootFree 55848422656 (inpA 4095) 6 [] := prove_rootFreeS c132 (bc s216 (bc s228 ball_nil)) o132
lemma s132 : SubRefuteFrom 55848422656 (inpA 4095) 6 := subRefuteFrom_of_rootFree u132
abbrev L131 : List (ℕ × ℕ) := [(52613553216,6)]
abbrev f131 : ℕ → St → Bool := FF 52626398272 18253940736 34372457536 34359738367 32
abbrev r131 : List St := RR 52626398272 [] 34359738367 32 32 6 (mkInpwA 52626398272 18253940736 L131 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c131 : checkNodeS 52626398272 18253940736 34372457536 34359738367 32 32 6 L131 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o131 : r131.all (f131 6) = true := by decide +kernel
lemma u131 : RootFree 52626398272 (inpA 4095) 6 [] := prove_rootFreeS c131 (bc s223 ball_nil) o131
lemma s131 : SubRefuteFrom 52626398272 (inpA 4095) 6 := subRefuteFrom_of_rootFree u131
abbrev L130 : List (ℕ × ℕ) := []
abbrev f130 : ℕ → St → Bool := FF 47256357632 1083648 47255273984 4294967295 0
abbrev r130 : List St := RR 47256357632 [] 4294967295 0 0 5 (mkInpwA 47256357632 1083648 L130 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c130 : checkNodeS 47256357632 1083648 47255273984 4294967295 0 0 5 L130 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130 : r130.all (f130 5) = true := by decide +kernel
lemma u130 : RootFree 47256357632 (inpA 4095) 5 [] := prove_rootFreeS c130 ball_nil o130
lemma s130 : SubRefuteFrom 47256357632 (inpA 4095) 5 := subRefuteFrom_of_rootFree u130
abbrev L129 : List (ℕ × ℕ) := []
abbrev f129 : ℕ → St → Bool := FF 44034333248 1074038784 42960294464 4294967295 0
abbrev r129 : List St := RR 44034333248 [] 4294967295 0 0 5 (mkInpwA 44034333248 1074038784 L129 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c129 : checkNodeS 44034333248 1074038784 42960294464 4294967295 0 0 5 L129 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o129 : r129.all (f129 5) = true := by decide +kernel
lemma u129 : RootFree 44034333248 (inpA 4095) 5 [] := prove_rootFreeS c129 ball_nil o129
lemma s129 : SubRefuteFrom 44034333248 (inpA 4095) 5 := subRefuteFrom_of_rootFree u129
abbrev L128 : List (ℕ × ℕ) := [(39738149184,6)]
abbrev f128 : ℕ → St → Bool := FF 39738300736 1075054848 38663245888 34359738367 32
abbrev r128 : List St := RR 39738300736 [] 34359738367 32 32 6 (mkInpwA 39738300736 1075054848 L128 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c128 : checkNodeS 39738300736 1075054848 38663245888 34359738367 32 32 6 L128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o128 : r128.all (f128 6) = true := by decide +kernel
lemma u128 : RootFree 39738300736 (inpA 4095) 6 [] := prove_rootFreeS c128 (bc s226 ball_nil) o128
lemma s128 : SubRefuteFrom 39738300736 (inpA 4095) 6 := subRefuteFrom_of_rootFree u128
abbrev L127 : List (ℕ × ℕ) := [(30064887552,6),(30072225792,6)]
abbrev f127 : ℕ → St → Bool := FF 30072227584 17181016320 12891211264 34359738367 2080
abbrev r127 : List St := RR 30072227584 [] 34359738367 2080 2080 6 (mkInpwA 30072227584 17181016320 L127 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c127 : checkNodeS 30072227584 17181016320 12891211264 34359738367 2080 2080 6 L127 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o127 : r127.all (f127 6) = true := by decide +kernel
lemma u127 : RootFree 30072227584 (inpA 4095) 6 [] := prove_rootFreeS c127 (bc s222 (bc s233 ball_nil)) o127
lemma s127 : SubRefuteFrom 30072227584 (inpA 4095) 6 := subRefuteFrom_of_rootFree u127
abbrev L126 : List (ℕ × ℕ) := [(26850201600,6)]
abbrev f126 : ℕ → St → Bool := FF 26850203200 18253971456 8596231744 34359738367 32
abbrev r126 : List St := RR 26850203200 [] 34359738367 32 32 6 (mkInpwA 26850203200 18253971456 L126 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c126 : checkNodeS 26850203200 18253971456 8596231744 34359738367 32 32 6 L126 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o126 : r126.all (f126 6) = true := by decide +kernel
lemma u126 : RootFree 26850203200 (inpA 4095) 6 [] := prove_rootFreeS c126 (bc s231 ball_nil) o126
lemma s126 : SubRefuteFrom 26850203200 (inpA 4095) 6 := subRefuteFrom_of_rootFree u126
abbrev L125 : List (ℕ × ℕ) := [(5592384,6),(22548665664,6),(22554084672,6),(22554169344,6)]
abbrev f125 : ℕ → St → Bool := FF 22554170688 18254987520 4299183168 68719476735 8521760
abbrev r125 : List St := RR 22554170688 [] 68719476735 8521760 8788065 7 (mkInpwA 22554170688 18254987520 L125 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c125 : checkNodeS 22554170688 18254987520 4299183168 68719476735 8521760 8788065 7 L125 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o125 : r125.all (f125 7) = true := by decide +kernel
lemma u125 : RootFree 22554170688 (inpA 4095) 7 [] := prove_rootFreeS c125 (bc s214 (bc s221 (bc s225 (bc s230 ball_nil)))) o125
lemma s125 : SubRefuteFrom 22554170688 (inpA 4095) 7 := subRefuteFrom_of_rootFree u125
abbrev L124 : List (ℕ × ℕ) := [(3461952,6)]
abbrev f124 : ℕ → St → Bool := FF 13962105664 1075085568 12887020096 34359738367 32
abbrev r124 : List St := RR 13962105664 [] 34359738367 32 32 6 (mkInpwA 13962105664 1075085568 L124 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c124 : checkNodeS 13962105664 1075085568 12887020096 34359738367 32 32 6 L124 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o124 : r124.all (f124 6) = true := by decide +kernel
lemma u124 : RootFree 13962105664 (inpA 4095) 6 [] := prove_rootFreeS c124 (bc s213 ball_nil) o124
lemma s124 : SubRefuteFrom 13962105664 (inpA 4095) 6 := subRefuteFrom_of_rootFree u124
abbrev L123 : List (ℕ × ℕ) := [(26850201600,6)]
abbrev f123 : ℕ → St → Bool := FF 26850201625 18253971481 8596230144 4294967295 32
abbrev r123 : List St := RR 26850201625 [] 4294967295 32 32 6 (mkInpwA 26850201625 18253971481 L123 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c123 : checkNodeS 26850201625 18253971481 8596230144 4294967295 32 32 6 L123 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o123 : r123.all (f123 6) = true := by decide +kernel
lemma u123 : RootFree 26850201625 (inpA 4095) 6 [] := prove_rootFreeS c123 (bc s231 ball_nil) o123
lemma s123 : SubRefuteFrom 26850201625 (inpA 4095) 6 := subRefuteFrom_of_rootFree u123
abbrev L122 : List (ℕ × ℕ) := [(13962104832,6)]
abbrev f122 : ℕ → St → Bool := FF 13962104845 1075085325 12887019520 34359738367 32
abbrev r122 : List St := RR 13962104845 [] 34359738367 32 32 6 (mkInpwA 13962104845 1075085325 L122 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c122 : checkNodeS 13962104845 1075085325 12887019520 34359738367 32 32 6 L122 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o122 : r122.all (f122 6) = true := by decide +kernel
lemma u122 : RootFree 13962104845 (inpA 4095) 6 [] := prove_rootFreeS c122 (bc s229 ball_nil) o122
lemma s122 : SubRefuteFrom 13962104845 (inpA 4095) 6 := subRefuteFrom_of_rootFree u122
abbrev L121 : List (ℕ × ℕ) := []
abbrev f121 : ℕ → St → Bool := FF 64440483840 17181016064 47259467776 4294967295 0
abbrev r121 : List St := RR 64440483840 [] 4294967295 0 0 5 (mkInpwA 64440483840 17181016064 L121 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c121 : checkNodeS 64440483840 17181016064 47259467776 4294967295 0 0 5 L121 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o121 : r121.all (f121 5) = true := by decide +kernel
lemma u121 : RootFree 64440483840 (inpA 4095) 5 [] := prove_rootFreeS c121 ball_nil o121
lemma s121 : SubRefuteFrom 64440483840 (inpA 4095) 5 := subRefuteFrom_of_rootFree u121
abbrev L120 : List (ℕ × ℕ) := [(26850201600,6)]
abbrev f120 : ℕ → St → Bool := FF 61218459648 18253971456 42964488192 34359738367 32
abbrev r120 : List St := RR 61218459648 [] 34359738367 32 32 6 (mkInpwA 61218459648 18253971456 L120 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c120 : checkNodeS 61218459648 18253971456 42964488192 34359738367 32 32 6 L120 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o120 : r120.all (f120 6) = true := by decide +kernel
lemma u120 : RootFree 61218459648 (inpA 4095) 6 [] := prove_rootFreeS c120 (bc s231 ball_nil) o120
lemma s120 : SubRefuteFrom 61218459648 (inpA 4095) 6 := subRefuteFrom_of_rootFree u120
abbrev L119 : List (ℕ × ℕ) := [(22554169344,6)]
abbrev f119 : ℕ → St → Bool := FF 56922427392 18254987264 38667440128 34359738367 32
abbrev r119 : List St := RR 56922427392 [] 34359738367 32 32 6 (mkInpwA 56922427392 18254987264 L119 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c119 : checkNodeS 56922427392 18254987264 38667440128 34359738367 32 32 6 L119 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o119 : r119.all (f119 6) = true := by decide +kernel
lemma u119 : RootFree 56922427392 (inpA 4095) 6 [] := prove_rootFreeS c119 (bc s230 ball_nil) o119
lemma s119 : SubRefuteFrom 56922427392 (inpA 4095) 6 := subRefuteFrom_of_rootFree u119
abbrev L118 : List (ℕ × ℕ) := []
abbrev f118 : ℕ → St → Bool := FF 48330362880 1075085312 47255277568 4294967295 0
abbrev r118 : List St := RR 48330362880 [] 4294967295 0 0 5 (mkInpwA 48330362880 1075085312 L118 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c118 : checkNodeS 48330362880 1075085312 47255277568 4294967295 0 0 5 L118 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o118 : r118.all (f118 5) = true := by decide +kernel
lemma u118 : RootFree 48330362880 (inpA 4095) 5 [] := prove_rootFreeS c118 ball_nil o118
lemma s118 : SubRefuteFrom 48330362880 (inpA 4095) 5 := subRefuteFrom_of_rootFree u118
abbrev L117 : List (ℕ × ℕ) := [(13962104832,6),(22554169344,6),(26850201600,6),(30072225792,6)]
abbrev f117 : ℕ → St → Bool := FF 31146233856 18255020032 12891213824 68719476735 8521760
abbrev r117 : List St := RR 31146233856 [] 68719476735 8521760 8788065 7 (mkInpwA 31146233856 18255020032 L117 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c117 : checkNodeS 31146233856 18255020032 12891213824 68719476735 8521760 8788065 7 L117 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o117 : r117.all (f117 7) = true := by decide +kernel
lemma u117 : RootFree 31146233856 (inpA 4095) 7 [] := prove_rootFreeS c117 (bc s229 (bc s230 (bc s231 (bc s233 ball_nil)))) o117
lemma s117 : SubRefuteFrom 31146233856 (inpA 4095) 7 := subRefuteFrom_of_rootFree u117
abbrev L116 : List (ℕ × ℕ) := [(52626197568,6)]
abbrev f116 : ℕ → St → Bool := FF 52626197617 18253875249 34372322368 34359738367 32
abbrev r116 : List St := RR 52626197617 [] 34359738367 32 32 6 (mkInpwA 52626197617 18253875249 L116 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c116 : checkNodeS 52626197617 18253875249 34372322368 34359738367 32 32 6 L116 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o116 : r116.all (f116 6) = true := by decide +kernel
lemma u116 : RootFree 52626197617 (inpA 4095) 6 [] := prove_rootFreeS c116 (bc s227 ball_nil) o116
lemma s116 : SubRefuteFrom 52626197617 (inpA 4095) 6 := subRefuteFrom_of_rootFree u116
abbrev L115 : List (ℕ × ℕ) := [(39738149184,6)]
abbrev f115 : ℕ → St → Bool := FF 39738149221 1075054885 38663094336 4294967295 32
abbrev r115 : List St := RR 39738149221 [] 4294967295 32 32 6 (mkInpwA 39738149221 1075054885 L115 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c115 : checkNodeS 39738149221 1075054885 38663094336 4294967295 32 32 6 L115 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o115 : r115.all (f115 6) = true := by decide +kernel
lemma u115 : RootFree 39738149221 (inpA 4095) 6 [] := prove_rootFreeS c115 (bc s226 ball_nil) o115
lemma s115 : SubRefuteFrom 39738149221 (inpA 4095) 6 := subRefuteFrom_of_rootFree u115
abbrev L114 : List (ℕ × ℕ) := []
abbrev f114 : ℕ → St → Bool := FF 61218229824 18253875200 42964354624 4294967295 0
abbrev r114 : List St := RR 61218229824 [] 4294967295 0 0 5 (mkInpwA 61218229824 18253875200 L114 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c114 : checkNodeS 61218229824 18253875200 42964354624 4294967295 0 0 5 L114 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o114 : r114.all (f114 5) = true := by decide +kernel
lemma u114 : RootFree 61218229824 (inpA 4095) 5 [] := prove_rootFreeS c114 ball_nil o114
lemma s114 : SubRefuteFrom 61218229824 (inpA 4095) 5 := subRefuteFrom_of_rootFree u114
abbrev L113 : List (ℕ × ℕ) := [(22554084672,6),(39738149184,6),(52626197568,6),(55848209664,6)]
abbrev f113 : ℕ → St → Bool := FF 56922213696 18254924032 38667289664 68719476735 8521760
abbrev r113 : List St := RR 56922213696 [] 68719476735 8521760 8788065 7 (mkInpwA 56922213696 18254924032 L113 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c113 : checkNodeS 56922213696 18254924032 38667289664 68719476735 8521760 8788065 7 L113 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o113 : r113.all (f113 7) = true := by decide +kernel
lemma u113 : RootFree 56922213696 (inpA 4095) 7 [] := prove_rootFreeS c113 (bc s225 (bc s226 (bc s227 (bc s228 ball_nil)))) o113
lemma s113 : SubRefuteFrom 56922213696 (inpA 4095) 7 := subRefuteFrom_of_rootFree u113
abbrev L112 : List (ℕ × ℕ) := [(39738149184,6)]
abbrev f112 : ℕ → St → Bool := FF 48330181440 1075054848 47255126592 34359738367 32
abbrev r112 : List St := RR 48330181440 [] 34359738367 32 32 6 (mkInpwA 48330181440 1075054848 L112 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c112 : checkNodeS 48330181440 1075054848 47255126592 34359738367 32 32 6 L112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o112 : r112.all (f112 6) = true := by decide +kernel
lemma u112 : RootFree 48330181440 (inpA 4095) 6 [] := prove_rootFreeS c112 (bc s226 ball_nil) o112
lemma s112 : SubRefuteFrom 48330181440 (inpA 4095) 6 := subRefuteFrom_of_rootFree u112
abbrev L111 : List (ℕ × ℕ) := [(22554084672,6)]
abbrev f111 : ℕ → St → Bool := FF 31146116928 18254921984 12891194944 34359738367 32
abbrev r111 : List St := RR 31146116928 [] 34359738367 32 32 6 (mkInpwA 31146116928 18254921984 L111 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c111 : checkNodeS 31146116928 18254921984 12891194944 34359738367 32 32 6 L111 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o111 : r111.all (f111 6) = true := by decide +kernel
lemma u111 : RootFree 31146116928 (inpA 4095) 6 [] := prove_rootFreeS c111 (bc s225 ball_nil) o111
lemma s111 : SubRefuteFrom 31146116928 (inpA 4095) 6 := subRefuteFrom_of_rootFree u111
abbrev L110 : List (ℕ × ℕ) := [(60129775104,6)]
abbrev f110 : ℕ → St → Bool := FF 60129775160 17179969592 42949805568 34359738367 32
abbrev r110 : List St := RR 60129775160 [] 34359738367 32 32 6 (mkInpwA 60129775160 17179969592 L110 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c110 : checkNodeS 60129775160 17179969592 42949805568 34359738367 32 32 6 L110 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o110 : r110.all (f110 6) = true := by decide +kernel
lemma u110 : RootFree 60129775160 (inpA 4095) 6 [] := prove_rootFreeS c110 (bc s224 ball_nil) o110
lemma s110 : SubRefuteFrom 60129775160 (inpA 4095) 6 := subRefuteFrom_of_rootFree u110
abbrev L109 : List (ℕ × ℕ) := [(52613553216,6)]
abbrev f109 : ℕ → St → Bool := FF 52613553265 18253678641 34359874624 34359738367 32
abbrev r109 : List St := RR 52613553265 [] 34359738367 32 32 6 (mkInpwA 52613553265 18253678641 L109 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c109 : checkNodeS 52613553265 18253678641 34359874624 34359738367 32 32 6 L109 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o109 : r109.all (f109 6) = true := by decide +kernel
lemma u109 : RootFree 52613553265 (inpA 4095) 6 [] := prove_rootFreeS c109 (bc s223 ball_nil) o109
lemma s109 : SubRefuteFrom 52613553265 (inpA 4095) 6 := subRefuteFrom_of_rootFree u109
abbrev L108 : List (ℕ × ℕ) := [(30064887552,6),(60129775104,6)]
abbrev f108 : ℕ → St → Bool := FF 64424759040 17179969792 47244789248 34359738367 2080
abbrev r108 : List St := RR 64424759040 [] 34359738367 2080 2080 6 (mkInpwA 64424759040 17179969792 L108 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c108 : checkNodeS 64424759040 17179969792 47244789248 34359738367 2080 2080 6 L108 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o108 : r108.all (f108 6) = true := by decide +kernel
lemma u108 : RootFree 64424759040 (inpA 4095) 6 [] := prove_rootFreeS c108 (bc s222 (bc s224 ball_nil)) o108
lemma s108 : SubRefuteFrom 64424759040 (inpA 4095) 6 := subRefuteFrom_of_rootFree u108
abbrev L107 : List (ℕ × ℕ) := []
abbrev f107 : ℕ → St → Bool := FF 62277267072 17179969536 45097297536 4294967295 0
abbrev r107 : List St := RR 62277267072 [] 4294967295 0 0 5 (mkInpwA 62277267072 17179969536 L107 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c107 : checkNodeS 62277267072 17179969536 45097297536 4294967295 0 0 5 L107 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o107 : r107.all (f107 5) = true := by decide +kernel
lemma u107 : RootFree 62277267072 (inpA 4095) 5 [] := prove_rootFreeS c107 ball_nil o107
lemma s107 : SubRefuteFrom 62277267072 (inpA 4095) 5 := subRefuteFrom_of_rootFree u107
abbrev L106 : List (ℕ × ℕ) := [(52613553216,6)]
abbrev f106 : ℕ → St → Bool := FF 61203521088 18253711360 42949809728 34359738367 32
abbrev r106 : List St := RR 61203521088 [] 34359738367 32 32 6 (mkInpwA 61203521088 18253711360 L106 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c106 : checkNodeS 61203521088 18253711360 42949809728 34359738367 32 32 6 L106 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o106 : r106.all (f106 6) = true := by decide +kernel
lemma u106 : RootFree 61203521088 (inpA 4095) 6 [] := prove_rootFreeS c106 (bc s223 ball_nil) o106
lemma s106 : SubRefuteFrom 61203521088 (inpA 4095) 6 := subRefuteFrom_of_rootFree u106
abbrev L105 : List (ℕ × ℕ) := [(22548665664,6),(52613553216,6)]
abbrev f105 : ℕ → St → Bool := FF 56908537152 18253678848 38654858304 34359738367 2080
abbrev r105 : List St := RR 56908537152 [] 34359738367 2080 2080 6 (mkInpwA 56908537152 18253678848 L105 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c105 : checkNodeS 56908537152 18253678848 38654858304 34359738367 2080 2080 6 L105 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o105 : r105.all (f105 6) = true := by decide +kernel
lemma u105 : RootFree 56908537152 (inpA 4095) 6 [] := prove_rootFreeS c105 (bc s221 (bc s223 ball_nil)) o105
lemma s105 : SubRefuteFrom 56908537152 (inpA 4095) 6 := subRefuteFrom_of_rootFree u105
abbrev L104 : List (ℕ × ℕ) := []
abbrev f104 : ℕ → St → Bool := FF 48318569280 1073776896 47244792384 4294967295 0
abbrev r104 : List St := RR 48318569280 [] 4294967295 0 0 5 (mkInpwA 48318569280 1073776896 L104 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c104 : checkNodeS 48318569280 1073776896 47244792384 4294967295 0 0 5 L104 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o104 : r104.all (f104 5) = true := by decide +kernel
lemma u104 : RootFree 48318569280 (inpA 4095) 5 [] := prove_rootFreeS c104 ball_nil o104
lemma s104 : SubRefuteFrom 48318569280 (inpA 4095) 5 := subRefuteFrom_of_rootFree u104
abbrev L103 : List (ℕ × ℕ) := [(22548665664,6)]
abbrev f103 : ℕ → St → Bool := FF 31138633536 18253709568 12884923968 34359738367 32
abbrev r103 : List St := RR 31138633536 [] 34359738367 32 32 6 (mkInpwA 31138633536 18253709568 L103 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c103 : checkNodeS 31138633536 18253709568 12884923968 34359738367 32 32 6 L103 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o103 : r103.all (f103 6) = true := by decide +kernel
lemma u103 : RootFree 31138633536 (inpA 4095) 6 [] := prove_rootFreeS c103 (bc s221 ball_nil) o103
lemma s103 : SubRefuteFrom 31138633536 (inpA 4095) 6 := subRefuteFrom_of_rootFree u103
abbrev L102 : List (ℕ × ℕ) := [(749912064,6),(886259712,6)]
abbrev f102 : ℕ → St → Bool := FF 1022607360 605126656 417480704 34359738367 2080
abbrev r102 : List St := RR 1022607360 [] 34359738367 2080 2080 6 (mkInpwA 1022607360 605126656 L102 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c102 : checkNodeS 1022607360 605126656 417480704 34359738367 2080 2080 6 L102 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o102 : r102.all (f102 6) = true := by decide +kernel
lemma u102 : RootFree 1022607360 (inpA 4095) 6 [] := prove_rootFreeS c102 (bc s218 (bc s220 ball_nil)) o102
lemma s102 : SubRefuteFrom 1022607360 (inpA 4095) 6 := subRefuteFrom_of_rootFree u102
abbrev L101 : List (ℕ × ℕ) := [(698781696,6),(835129344,6)]
abbrev f101 : ℕ → St → Bool := FF 971476992 554008576 417468416 34359738367 2080
abbrev r101 : List St := RR 971476992 [] 34359738367 2080 2080 6 (mkInpwA 971476992 554008576 L101 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c101 : checkNodeS 971476992 554008576 417468416 34359738367 2080 2080 6 L101 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o101 : r101.all (f101 6) = true := by decide +kernel
lemma u101 : RootFree 971476992 (inpA 4095) 6 [] := prove_rootFreeS c101 (bc s217 (bc s219 ball_nil)) o101
lemma s101 : SubRefuteFrom 971476992 (inpA 4095) 6 := subRefuteFrom_of_rootFree u101
abbrev L100 : List (ℕ × ℕ) := [(11717376,6)]
abbrev f100 : ℕ → St → Bool := FF 11717420 1083692 10633728 34359738367 32
abbrev r100 : List St := RR 11717420 [] 34359738367 32 32 6 (mkInpwA 11717420 1083692 L100 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c100 : checkNodeS 11717420 1083692 10633728 34359738367 32 32 6 L100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o100 : r100.all (f100 6) = true := by decide +kernel
lemma u100 : RootFree 11717420 (inpA 4095) 6 [] := prove_rootFreeS c100 (bc s215 ball_nil) o100
lemma s100 : SubRefuteFrom 11717420 (inpA 4095) 6 := subRefuteFrom_of_rootFree u100
abbrev L99 : List (ℕ × ℕ) := [(3461952,6)]
abbrev f99 : ℕ → St → Bool := FF 3461965 1343757 2118208 34359738367 32
abbrev r99 : List St := RR 3461965 [] 34359738367 32 32 6 (mkInpwA 3461965 1343757 L99 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c99 : checkNodeS 3461965 1343757 2118208 34359738367 32 32 6 L99 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o99 : r99.all (f99 6) = true := by decide +kernel
lemma u99 : RootFree 3461965 (inpA 4095) 6 [] := prove_rootFreeS c99 (bc s213 ball_nil) o99
lemma s99 : SubRefuteFrom 3461965 (inpA 4095) 6 := subRefuteFrom_of_rootFree u99
abbrev L98 : List (ℕ × ℕ) := [(11717376,6),(13847808,6)]
abbrev f98 : ℕ → St → Bool := FF 15978240 1149184 14829056 34359738367 2080
abbrev r98 : List St := RR 15978240 [] 34359738367 2080 2080 6 (mkInpwA 15978240 1149184 L98 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c98 : checkNodeS 15978240 1149184 14829056 34359738367 2080 2080 6 L98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o98 : r98.all (f98 6) = true := by decide +kernel
lemma u98 : RootFree 15978240 (inpA 4095) 6 [] := prove_rootFreeS c98 (bc s215 (bc s216 ball_nil)) o98
lemma s98 : SubRefuteFrom 15978240 (inpA 4095) 6 := subRefuteFrom_of_rootFree u98
abbrev L97 : List (ℕ × ℕ) := []
abbrev f97 : ℕ → St → Bool := FF 15179328 362496 14816832 4294967295 0
abbrev r97 : List St := RR 15179328 [] 4294967295 0 0 5 (mkInpwA 15179328 362496 L97 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c97 : checkNodeS 15179328 362496 14816832 4294967295 0 0 5 L97 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o97 : r97.all (f97 5) = true := by decide +kernel
lemma u97 : RootFree 15179328 (inpA 4095) 5 [] := prove_rootFreeS c97 ball_nil o97
lemma s97 : SubRefuteFrom 15179328 (inpA 4095) 5 := subRefuteFrom_of_rootFree u97
abbrev L96 : List (ℕ × ℕ) := [(5592384,6)]
abbrev f96 : ℕ → St → Bool := FF 14114112 1378560 12735552 34359738367 32
abbrev r96 : List St := RR 14114112 [] 34359738367 32 32 6 (mkInpwA 14114112 1378560 L96 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c96 : checkNodeS 14114112 1378560 12735552 34359738367 32 32 6 L96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o96 : r96.all (f96 6) = true := by decide +kernel
lemma u96 : RootFree 14114112 (inpA 4095) 6 [] := prove_rootFreeS c96 (bc s214 ball_nil) o96
lemma s96 : SubRefuteFrom 14114112 (inpA 4095) 6 := subRefuteFrom_of_rootFree u96
abbrev L95 : List (ℕ × ℕ) := [(3461952,6)]
abbrev f95 : ℕ → St → Bool := FF 11983680 1345792 10637888 34359738367 32
abbrev r95 : List St := RR 11983680 [] 34359738367 32 32 6 (mkInpwA 11983680 1345792 L95 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c95 : checkNodeS 11983680 1345792 10637888 34359738367 32 32 6 L95 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o95 : r95.all (f95 6) = true := by decide +kernel
lemma u95 : RootFree 11983680 (inpA 4095) 6 [] := prove_rootFreeS c95 (bc s213 ball_nil) o95
lemma s95 : SubRefuteFrom 11983680 (inpA 4095) 6 := subRefuteFrom_of_rootFree u95
abbrev L94 : List (ℕ × ℕ) := [(3461952,6),(5592384,6)]
abbrev f94 : ℕ → St → Bool := FF 7722816 1409280 6313536 34359738367 2080
abbrev r94 : List St := RR 7722816 [] 34359738367 2080 2080 6 (mkInpwA 7722816 1409280 L94 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c94 : checkNodeS 7722816 1409280 6313536 34359738367 2080 2080 6 L94 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o94 : r94.all (f94 6) = true := by decide +kernel
lemma u94 : RootFree 7722816 (inpA 4095) 6 [] := prove_rootFreeS c94 (bc s213 (bc s214 ball_nil)) o94
lemma s94 : SubRefuteFrom 7722816 (inpA 4095) 6 := subRefuteFrom_of_rootFree u94
abbrev L93 : List (ℕ × ℕ) := [(13048945,9)]
abbrev f93 : ℕ → St → Bool := FF 52626398321 18253940785 34372457536 72057594037927935 32
abbrev r93 : List St := RR 52626398321 [] 72057594037927935 32 32 9 (mkInpwA 52626398321 18253940785 L93 (inpA 3070))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c93 : checkNodeS 52626398321 18253940785 34372457536 72057594037927935 32 32 9 L93 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o93 : r93.all (f93 9) = true := by decide +kernel
lemma u93 : RootFree 52626398321 (inpA 3070) 9 [] := prove_rootFreeS c93 (bc s191 ball_nil) o93
lemma s93 : SubRefuteFrom 52626398321 (inpA 3070) 9 := subRefuteFrom_of_rootFree u93
abbrev L92 : List (ℕ × ℕ) := [(13958697805,9)]
abbrev f92 : ℕ → St → Bool := FF 13962105677 1075085581 12887020096 72057594037927935 32
abbrev r92 : List St := RR 13962105677 [] 72057594037927935 32 32 9 (mkInpwA 13962105677 1075085581 L92 (inpA 3838))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c92 : checkNodeS 13962105677 1075085581 12887020096 72057594037927935 32 32 9 L92 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o92 : r92.all (f92 9) = true := by decide +kernel
lemma u92 : RootFree 13962105677 (inpA 3838) 9 [] := prove_rootFreeS c92 (bc s193 ball_nil) o92
lemma s92 : SubRefuteFrom 13962105677 (inpA 3838) 9 := subRefuteFrom_of_rootFree u92
abbrev L91 : List (ℕ × ℕ) := [(732868608,9)]
abbrev f91 : ℕ → St → Bool := FF 801042432 622624768 178417664 72057594037927935 32
abbrev r91 : List St := RR 801042432 [] 72057594037927935 32 32 9 (mkInpwA 801042432 622624768 L91 (inpA 3951))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c91 : checkNodeS 801042432 622624768 178417664 72057594037927935 32 32 9 L91 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o91 : r91.all (f91 9) = true := by decide +kernel
lemma u91 : RootFree 801042432 (inpA 3951) 9 [] := prove_rootFreeS c91 (bc s192 ball_nil) o91
lemma s91 : SubRefuteFrom 801042432 (inpA 3951) 9 := subRefuteFrom_of_rootFree u91
abbrev L88 : List (ℕ × ℕ) := [(60129775160,8)]
abbrev f88 : ℕ → St → Bool := FF 60144455224 17179969592 42964485632 72057594037927935 32
abbrev r88 : List St := RR 60144455224 [] 72057594037927935 32 32 8 (mkInpwA 60144455224 17179969592 L88 (inpA 3070))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c88 : checkNodeS 60144455224 17179969592 42964485632 72057594037927935 32 32 8 L88 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o88 : r88.all (f88 8) = true := by decide +kernel
lemma u88 : RootFree 60144455224 (inpA 3070) 8 [] := prove_rootFreeS c88 (bc s194 ball_nil) o88
abbrev L89 : List (ℕ × ℕ) := [(42960325160,6),(60129775160,7),(60144225848,7),(14913080,6),(60144451640,6),(60144455168,6),(51552390192,6),(60129775104,6)]
abbrev f89 : ℕ → St → Bool := FF 60144455224 17179969592 42964485632 72057594037927935 142971416741920
abbrev r89 : List St := RR 60144455224 [17452565520] 72057594037927935 142971416741920 151907130284130 8 (mkInpwA 60144455224 17179969592 L89 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c89 : checkNodeS 60144455224 17179969592 42964485632 72057594037927935 142971416741920 151907130284130 8 L89 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o89 : r89.all (f89 8) = true := by decide +kernel
lemma u89 : RootFree 60144455224 (inpA 4094) 8 [17452565520] := prove_rootFreeS c89 (bc s211 (bc (subRefuteFrom_mono (by decide +kernel) s110) (bc s156 (bc s146 (bc s162 (bc (subRefuteFrom_mono (by decide +kernel) s133) (bc s212 (bc (subRefuteFrom_mono (by decide +kernel) s224) ball_nil)))))))) o89
set_option maxRecDepth 100000 in
lemma u90 : RootFree 60144455224 (inpA 4094) 8 [] := rootFree_split 17452565520 (by decide +kernel) u88 u89
lemma s90 : SubRefuteFrom 60144455224 (inpA 4094) 8 := subRefuteFrom_of_rootFree u90
abbrev L87 : List (ℕ × ℕ) := [(13048945,8)]
abbrev f87 : ℕ → St → Bool := FF 52626398321 18253940785 34372457536 72057594037927935 32
abbrev r87 : List St := RR 52626398321 [] 72057594037927935 32 32 8 (mkInpwA 52626398321 18253940785 L87 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c87 : checkNodeS 52626398321 18253940785 34372457536 72057594037927935 32 32 8 L87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o87 : r87.all (f87 8) = true := by decide +kernel
lemma u87 : RootFree 52626398321 (inpA 4094) 8 [] := prove_rootFreeS c87 (bc s145 ball_nil) o87
lemma s87 : SubRefuteFrom 52626398321 (inpA 4094) 8 := subRefuteFrom_of_rootFree u87
abbrev L84 : List (ℕ × ℕ) := [(11717420,8)]
abbrev f84 : ℕ → St → Bool := FF 47256357676 1083692 47255273984 72057594037927935 32
abbrev r84 : List St := RR 47256357676 [] 72057594037927935 32 32 8 (mkInpwA 47256357676 1083692 L84 (inpA 3838))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c84 : checkNodeS 47256357676 1083692 47255273984 72057594037927935 32 32 8 L84 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o84 : r84.all (f84 8) = true := by decide +kernel
lemma u84 : RootFree 47256357676 (inpA 3838) 8 [] := prove_rootFreeS c84 (bc s190 ball_nil) o84
abbrev L85 : List (ℕ × ℕ) := [(42960325160,6),(11717420,7),(47256354860,7),(47244823340,6),(47256177452,6),(47256357632,6),(12888097548,6),(11717376,6)]
abbrev f85 : ℕ → St → Bool := FF 47256357676 1083692 47255273984 72057594037927935 142971416741920
abbrev r85 : List St := RR 47256357676 [4363141380] 72057594037927935 142971416741920 151907130284130 8 (mkInpwA 47256357676 1083692 L85 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c85 : checkNodeS 47256357676 1083692 47255273984 72057594037927935 142971416741920 151907130284130 8 L85 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o85 : r85.all (f85 8) = true := by decide +kernel
lemma u85 : RootFree 47256357676 (inpA 4094) 8 [4363141380] := prove_rootFreeS c85 (bc s211 (bc (subRefuteFrom_mono (by decide +kernel) s100) (bc s160 (bc s151 (bc s155 (bc (subRefuteFrom_mono (by decide +kernel) s130) (bc s210 (bc (subRefuteFrom_mono (by decide +kernel) s215) ball_nil)))))))) o85
set_option maxRecDepth 100000 in
lemma u86 : RootFree 47256357676 (inpA 4094) 8 [] := rootFree_split 4363141380 (by decide +kernel) u84 u85
lemma s86 : SubRefuteFrom 47256357676 (inpA 4094) 8 := subRefuteFrom_of_rootFree u86
abbrev L83 : List (ℕ × ℕ) := [(10918505,8)]
abbrev f83 : ℕ → St → Bool := FF 44034333289 1074038825 42960294464 72057594037927935 32
abbrev r83 : List St := RR 44034333289 [] 72057594037927935 32 32 8 (mkInpwA 44034333289 1074038825 L83 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c83 : checkNodeS 44034333289 1074038825 42960294464 72057594037927935 32 32 8 L83 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o83 : r83.all (f83 8) = true := by decide +kernel
lemma u83 : RootFree 44034333289 (inpA 4094) 8 [] := prove_rootFreeS c83 (bc s144 ball_nil) o83
lemma s83 : SubRefuteFrom 44034333289 (inpA 4094) 8 := subRefuteFrom_of_rootFree u83
abbrev L82 : List (ℕ × ℕ) := [(13958697805,8)]
abbrev f82 : ℕ → St → Bool := FF 13962105677 1075085581 12887020096 72057594037927935 32
abbrev r82 : List St := RR 13962105677 [] 72057594037927935 32 32 8 (mkInpwA 13962105677 1075085581 L82 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c82 : checkNodeS 13962105677 1075085581 12887020096 72057594037927935 32 32 8 L82 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o82 : r82.all (f82 8) = true := by decide +kernel
lemma u82 : RootFree 13962105677 (inpA 4094) 8 [] := prove_rootFreeS c82 (bc s148 ball_nil) o82
lemma s82 : SubRefuteFrom 13962105677 (inpA 4094) 8 := subRefuteFrom_of_rootFree u82
abbrev L81 : List (ℕ × ℕ) := [(39738149221,7),(39738300736,7)]
abbrev f81 : ℕ → St → Bool := FF 39738300773 1075054885 38663245888 72057594037927935 2080
abbrev r81 : List St := RR 39738300773 [] 72057594037927935 2080 2080 7 (mkInpwA 39738300773 1075054885 L81 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c81 : checkNodeS 39738300773 1075054885 38663245888 72057594037927935 2080 2080 7 L81 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o81 : r81.all (f81 7) = true := by decide +kernel
lemma u81 : RootFree 39738300773 (inpA 4095) 7 [] := prove_rootFreeS c81 (bc s115 (bc s128 ball_nil)) o81
lemma s81 : SubRefuteFrom 39738300773 (inpA 4095) 7 := subRefuteFrom_of_rootFree u81
abbrev L80 : List (ℕ × ℕ) := [(26850201625,7),(26850203200,7)]
abbrev f80 : ℕ → St → Bool := FF 26850203225 18253971481 8596231744 72057594037927935 2080
abbrev r80 : List St := RR 26850203225 [] 72057594037927935 2080 2080 7 (mkInpwA 26850203225 18253971481 L80 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c80 : checkNodeS 26850203225 18253971481 8596231744 72057594037927935 2080 2080 7 L80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o80 : r80.all (f80 7) = true := by decide +kernel
lemma u80 : RootFree 26850203225 (inpA 4095) 7 [] := prove_rootFreeS c80 (bc s123 (bc s126 ball_nil)) o80
lemma s80 : SubRefuteFrom 26850203225 (inpA 4095) 7 := subRefuteFrom_of_rootFree u80
abbrev L79 : List (ℕ × ℕ) := [(56922427392,7)]
abbrev f79 : ℕ → St → Bool := FF 65514491904 18255020032 47259471872 18014398509481983 32
abbrev r79 : List St := RR 65514491904 [] 18014398509481983 32 32 7 (mkInpwA 65514491904 18255020032 L79 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c79 : checkNodeS 65514491904 18255020032 47259471872 18014398509481983 32 32 7 L79 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o79 : r79.all (f79 7) = true := by decide +kernel
lemma u79 : RootFree 65514491904 (inpA 4095) 7 [] := prove_rootFreeS c79 (bc s119 ball_nil) o79
lemma s79 : SubRefuteFrom 65514491904 (inpA 4095) 7 := subRefuteFrom_of_rootFree u79
abbrev L78 : List (ℕ × ℕ) := [(31146116928,7)]
abbrev f78 : ℕ → St → Bool := FF 65514245952 18254924032 47259321920 18014398509481983 32
abbrev r78 : List St := RR 65514245952 [] 18014398509481983 32 32 7 (mkInpwA 65514245952 18254924032 L78 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c78 : checkNodeS 65514245952 18254924032 47259321920 18014398509481983 32 32 7 L78 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o78 : r78.all (f78 7) = true := by decide +kernel
lemma u78 : RootFree 65514245952 (inpA 4095) 7 [] := prove_rootFreeS c78 (bc s111 ball_nil) o78
lemma s78 : SubRefuteFrom 65514245952 (inpA 4095) 7 := subRefuteFrom_of_rootFree u78
abbrev L77 : List (ℕ × ℕ) := [(56908537152,7)]
abbrev f77 : ℕ → St → Bool := FF 65498505024 18253711616 47244793408 18014398509481983 32
abbrev r77 : List St := RR 65498505024 [] 18014398509481983 32 32 7 (mkInpwA 65498505024 18253711616 L77 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c77 : checkNodeS 65498505024 18253711616 47244793408 18014398509481983 32 32 7 L77 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o77 : r77.all (f77 7) = true := by decide +kernel
lemma u77 : RootFree 65498505024 (inpA 4095) 7 [] := prove_rootFreeS c77 (bc s105 ball_nil) o77
lemma s77 : SubRefuteFrom 65498505024 (inpA 4095) 7 := subRefuteFrom_of_rootFree u77
abbrev L76 : List (ℕ × ℕ) := [(7722816,7)]
abbrev f76 : ℕ → St → Bool := FF 16244544 1411328 14833216 18014398509481983 32
abbrev r76 : List St := RR 16244544 [] 18014398509481983 32 32 7 (mkInpwA 16244544 1411328 L76 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c76 : checkNodeS 16244544 1411328 14833216 18014398509481983 32 32 7 L76 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o76 : r76.all (f76 7) = true := by decide +kernel
lemma u76 : RootFree 16244544 (inpA 4095) 7 [] := prove_rootFreeS c76 (bc s94 ball_nil) o76
lemma s76 : SubRefuteFrom 16244544 (inpA 4095) 7 := subRefuteFrom_of_rootFree u76
abbrev L75 : List (ℕ × ℕ) := [(11184810,9)]
abbrev f75 : ℕ → St → Bool := FF 15445690 624698 14820992 18446744073709551615 32
abbrev r75 : List St := RR 15445690 [] 18446744073709551615 32 32 9 (mkInpwA 15445690 624698 L75 (inpA 3966))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c75 : checkNodeS 15445690 624698 14820992 18446744073709551615 32 32 9 L75 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o75 : r75.all (f75 9) = true := by decide +kernel
lemma u75 : RootFree 15445690 (inpA 3966) 9 [] := prove_rootFreeS c75 (bc s189 ball_nil) o75
lemma s75 : SubRefuteFrom 15445690 (inpA 3966) 9 := subRefuteFrom_of_rootFree u75
abbrev L66 : List (ℕ × ℕ) := [(61083975680,9)]
abbrev f66 : ℕ → St → Bool := FF 65447116800 17784995840 47662120960 1152921504606846975 32
abbrev r66 : List St := RR 65447116800 [] 1152921504606846975 32 32 9 (mkInpwA 65447116800 17784995840 L66 (inpA 2031))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c66 : checkNodeS 65447116800 17784995840 47662120960 1152921504606846975 32 32 9 L66 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o66 : r66.all (f66 9) = true := by decide +kernel
lemma u66 : RootFree 65447116800 (inpA 2031) 9 [] := prove_rootFreeS c66 (bc s207 ball_nil) o66
abbrev L67 : List (ℕ × ℕ) := [(30534647808,8)]
abbrev f67 : ℕ → St → Bool := FF 65447116800 17784995840 47662120960 1152921504606846975 32
abbrev r67 : List St := RR 65447116800 [34905131040] 1152921504606846975 32 33 9 (mkInpwA 65447116800 17784995840 L67 (inpA 3823))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c67 : checkNodeS 65447116800 17784995840 47662120960 1152921504606846975 32 33 9 L67 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o67 : r67.all (f67 9) = true := by decide +kernel
lemma u67 : RootFree 65447116800 (inpA 3823) 9 [34905131040] := prove_rootFreeS c67 (bc s277 ball_nil) o67
def N0 : ℕ := 0x20820820820820820820820
def N1 : ℕ := 0x238a28a28a18638e38a28a1
abbrev L68 : List (ℕ × ℕ) := [(61083975680,8),(30541987840,7),(30534647808,7),(61069295616,7),(30072225792,6),(43631411200,6),(52357693440,6),(65431388160,8),(47994552320,8),(1022607360,7),(64440483840,7),(65446871040,7),(56720834560,7),(749912064,7),(886259712,6)]
abbrev f68 : ℕ → St → Bool := FF 65447116800 17784995840 47662120960 1152921504606846975 N0
abbrev r68 : List St := RR 65447116800 [4363141380,34905131040] 1152921504606846975 N0 N1 9 (mkInpwA 65447116800 17784995840 L68 (inpA 3567))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c68 : checkNodeS 65447116800 17784995840 47662120960 1152921504606846975 N0 N1 9 L68 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o68 : r68.all (f68 9) = true := by decide +kernel
lemma u68 : RootFree 65447116800 (inpA 3567) 9 [4363141380,34905131040] := prove_rootFreeS c68 (bc s209 (bc (subRefuteFrom_mono (by decide +kernel) s136) (bc s276 (bc s281 (bc (subRefuteFrom_mono (by decide +kernel) s233) (bc s295 (bc (subRefuteFrom_mono (by decide +kernel) s288) (bc s203 (bc s205 (bc (subRefuteFrom_mono (by decide +kernel) s102) (bc (subRefuteFrom_mono (by decide +kernel) s158) (bc s204 (bc (subRefuteFrom_mono (by decide +kernel) s137) (bc s267 (bc (subRefuteFrom_mono (by decide +kernel) s220) ball_nil))))))))))))))) o68
def N2 : ℕ := 0x820820820820820820
def N3 : ℕ := 0x8e38e38e28a28a2861
abbrev L69 : List (ℕ × ℕ) := [(56720834560,8),(61083975680,8),(30541987840,7),(886259712,7),(30534647808,7),(61069295616,7),(56720621568,7),(30072225792,6),(56707203072,6),(61083746304,6),(43631411200,6),(52357693440,6)]
abbrev f69 : ℕ → St → Bool := FF 65447116800 17784995840 47662120960 1152921504606846975 N2
abbrev r69 : List St := RR 65447116800 [8726282760,4363141380,34905131040] 1152921504606846975 N2 N3 9 (mkInpwA 65447116800 17784995840 L69 (inpA 3055))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c69 : checkNodeS 65447116800 17784995840 47662120960 1152921504606846975 N2 N3 9 L69 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o69 : r69.all (f69 9) = true := by decide +kernel
lemma u69 : RootFree 65447116800 (inpA 3055) 9 [8726282760,4363141380,34905131040] := prove_rootFreeS c69 (bc s206 (bc s208 (bc (subRefuteFrom_mono (by decide +kernel) s136) (bc s268 (bc s275 (bc s280 (bc s282 (bc (subRefuteFrom_mono (by decide +kernel) s233) (bc s278 (bc s283 (bc (subRefuteFrom_mono (by decide +kernel) s287) (bc s296 ball_nil)))))))))))) o69
def N4 : ℕ := 0x820820820820820820820820
def N5 : ℕ := 0x8e28a18e38e38e38a28a28a1
abbrev L70 : List (ℕ × ℕ) := [(61083975680,8),(30541987840,7),(47994552320,7),(56720834560,7),(30534647808,7),(61069295616,7),(749912064,6),(886259712,6),(30072225792,6),(56720621568,6),(43631411200,6),(52357693440,6),(65431388160,8),(1022607360,7),(65446871040,7),(64440483840,6)]
abbrev f70 : ℕ → St → Bool := FF 65447116800 17784995840 47662120960 1152921504606846975 N4
abbrev r70 : List St := RR 65447116800 [17452565520,8726282760,4363141380,34905131040] 1152921504606846975 N4 N5 9 (mkInpwA 65447116800 17784995840 L70 (inpA 4079))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c70 : checkNodeS 65447116800 17784995840 47662120960 1152921504606846975 N4 N5 9 L70 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o70 : r70.all (f70 9) = true := by decide +kernel
lemma u70 : RootFree 65447116800 (inpA 4079) 9 [17452565520,8726282760,4363141380,34905131040] := prove_rootFreeS c70 (bc s186 (bc (subRefuteFrom_mono (by decide +kernel) s136) (bc s184 (bc (subRefuteFrom_mono (by decide +kernel) s137) (bc s252 (bc s254 (bc (subRefuteFrom_mono (by decide +kernel) s218) (bc (subRefuteFrom_mono (by decide +kernel) s220) (bc (subRefuteFrom_mono (by decide +kernel) s233) (bc (subRefuteFrom_mono (by decide +kernel) s239) (bc s287 (bc s288 (bc s180 (bc (subRefuteFrom_mono (by decide +kernel) s102) (bc s182 (bc (subRefuteFrom_mono (by decide +kernel) s121) ball_nil)))))))))))))))) o70
set_option maxRecDepth 100000 in
lemma u71 : RootFree 65447116800 (inpA 4079) 9 [8726282760,4363141380,34905131040] := rootFree_split 17452565520 (by decide +kernel) u69 u70
set_option maxRecDepth 100000 in
lemma u72 : RootFree 65447116800 (inpA 4079) 9 [4363141380,34905131040] := rootFree_split 8726282760 (by decide +kernel) u68 u71
set_option maxRecDepth 100000 in
lemma u73 : RootFree 65447116800 (inpA 4079) 9 [34905131040] := rootFree_split 4363141380 (by decide +kernel) u67 u72
set_option maxRecDepth 100000 in
lemma u74 : RootFree 65447116800 (inpA 4079) 9 [] := rootFree_split 34905131040 (by decide +kernel) u66 u73
lemma s74 : SubRefuteFrom 65447116800 (inpA 4079) 9 := subRefuteFrom_of_rootFree u74
def N6 : ℕ := 0x820820820820820820820820820
def N7 : ℕ := 0x8e38e38e38e38e38a28a28a1861
abbrev L65 : List (ℕ × ℕ) := [(62159818752,8),(53448478720,8),(61083975680,8),(971476992,7),(61218459648,7),(44722196480,7),(53435633664,7),(61069295616,7),(62174527488,6),(27269632000,6),(698781696,6),(835129344,6),(26850201600,6),(27263078400,6),(44711448576,6),(53448278016,6),(43631411200,6),(52357693440,6)]
abbrev f65 : ℕ → St → Bool := FF 62174760960 18807619584 43367141376 9223372036854775807 N6
abbrev r65 : List St := RR 62174760960 [] 9223372036854775807 N6 N7 9 (mkInpwA 62174760960 18807619584 L65 (inpA 4079))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c65 : checkNodeS 62174760960 18807619584 43367141376 9223372036854775807 N6 N7 9 L65 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o65 : r65.all (f65 9) = true := by decide +kernel
lemma u65 : RootFree 62174760960 (inpA 4079) 9 [] := prove_rootFreeS c65 (bc (subRefuteFrom_mono (by decide +kernel) s134) (bc s185 (bc s186 (bc (subRefuteFrom_mono (by decide +kernel) s101) (bc (subRefuteFrom_mono (by decide +kernel) s120) (bc s183 (bc s253 (bc s254 (bc s181 (bc (subRefuteFrom_mono (by decide +kernel) s135) (bc (subRefuteFrom_mono (by decide +kernel) s217) (bc (subRefuteFrom_mono (by decide +kernel) s219) (bc (subRefuteFrom_mono (by decide +kernel) s231) (bc (subRefuteFrom_mono (by decide +kernel) s234) (bc (subRefuteFrom_mono (by decide +kernel) s236) (bc s255 (bc s287 (bc s288 ball_nil)))))))))))))))))) o65
lemma s65 : SubRefuteFrom 62174760960 (inpA 4079) 9 := subRefuteFrom_of_rootFree u65
abbrev L56 : List (ℕ × ℕ) := [(62292467712,9)]
abbrev f56 : ℕ → St → Bool := FF 62292471424 17180493824 45111977600 36028797018963967 32
abbrev r56 : List St := RR 62292471424 [] 36028797018963967 32 32 9 (mkInpwA 62292471424 17180493824 L56 (inpA 3959))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c56 : checkNodeS 62292471424 17180493824 45111977600 36028797018963967 32 32 9 L56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o56 : r56.all (f56 9) = true := by decide +kernel
lemma u56 : RootFree 62292471424 (inpA 3959) 9 [] := prove_rootFreeS c56 (bc s199 ball_nil) o56
abbrev L57 : List (ℕ × ℕ) := [(62292233856,9)]
abbrev f57 : ℕ → St → Bool := FF 62292471424 17180493824 45111977600 36028797018963967 32
abbrev r57 : List St := RR 62292471424 [16515072] 36028797018963967 32 32 9 (mkInpwA 62292471424 17180493824 L57 (inpA 3935))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c57 : checkNodeS 62292471424 17180493824 45111977600 36028797018963967 32 32 9 L57 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o57 : r57.all (f57 9) = true := by decide +kernel
lemma u57 : RootFree 62292471424 (inpA 3935) 9 [16515072] := prove_rootFreeS c57 (bc s195 ball_nil) o57
abbrev L58 : List (ℕ × ℕ) := [(15445632,9)]
abbrev f58 : ℕ → St → Bool := FF 62292471424 17180493824 45111977600 36028797018963967 32
abbrev r58 : List St := RR 62292471424 [67645734912,16515072] 36028797018963967 32 32 9 (mkInpwA 62292471424 17180493824 L58 (inpA 3965))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c58 : checkNodeS 62292471424 17180493824 45111977600 36028797018963967 32 32 9 L58 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o58 : r58.all (f58 9) = true := by decide +kernel
lemma u58 : RootFree 62292471424 (inpA 3965) 9 [67645734912,16515072] := prove_rootFreeS c58 (bc s188 ball_nil) o58
abbrev L59 : List (ℕ × ℕ) := [(15445632,9)]
abbrev f59 : ℕ → St → Bool := FF 62292471424 17180493824 45111977600 36028797018963967 32
abbrev r59 : List St := RR 62292471424 [4032,67645734912,16515072] 36028797018963967 32 32 9 (mkInpwA 62292471424 17180493824 L59 (inpA 3963))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c59 : checkNodeS 62292471424 17180493824 45111977600 36028797018963967 32 32 9 L59 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o59 : r59.all (f59 9) = true := by decide +kernel
lemma u59 : RootFree 62292471424 (inpA 3963) 9 [4032,67645734912,16515072] := prove_rootFreeS c59 (bc s187 ball_nil) o59
def N8 : ℕ := 0x8e28a28e38e38e38e38a28a1
abbrev L60 : List (ℕ × ℕ) := [(62292467712,8),(15445632,7),(62292233856,7),(27924209664,7),(62277267072,6),(15208064,6),(15441920,6),(11184768,6),(13315200,6),(60129775104,6),(62292230144,6),(53700201600,6),(27924211328,7),(45108341376,7),(53700406400,7),(60144455168,6)]
abbrev f60 : ℕ → St → Bool := FF 62292471424 17180493824 45111977600 36028797018963967 N4
abbrev r60 : List St := RR 62292471424 [258048,4032,67645734912,16515072] 36028797018963967 N4 N8 9 (mkInpwA 62292471424 17180493824 L60 (inpA 3967))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c60 : checkNodeS 62292471424 17180493824 45111977600 36028797018963967 N4 N8 9 L60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o60 : r60.all (f60 9) = true := by decide +kernel
lemma u60 : RootFree 62292471424 (inpA 3967) 9 [258048,4032,67645734912,16515072] := prove_rootFreeS c60 (bc s157 (bc s142 (bc s152 (bc s251 (bc (subRefuteFrom_mono (by decide +kernel) s107) (bc s284 (bc s285 (bc s241 (bc s244 (bc (subRefuteFrom_mono (by decide +kernel) s224) (bc s286 (bc s249 (bc s170 (bc s171 (bc s179 (bc (subRefuteFrom_mono (by decide +kernel) s133) ball_nil)))))))))))))))) o60
set_option maxRecDepth 100000 in
lemma u61 : RootFree 62292471424 (inpA 3967) 9 [4032,67645734912,16515072] := rootFree_split 258048 (by decide +kernel) u59 u60
set_option maxRecDepth 100000 in
lemma u62 : RootFree 62292471424 (inpA 3967) 9 [67645734912,16515072] := rootFree_split 4032 (by decide +kernel) u58 u61
set_option maxRecDepth 100000 in
lemma u63 : RootFree 62292471424 (inpA 3967) 9 [16515072] := rootFree_split 67645734912 (by decide +kernel) u57 u62
set_option maxRecDepth 100000 in
lemma u64 : RootFree 62292471424 (inpA 3967) 9 [] := rootFree_split 16515072 (by decide +kernel) u56 u63
lemma s64 : SubRefuteFrom 62292471424 (inpA 3967) 9 := subRefuteFrom_of_rootFree u64
abbrev L55 : List (ℕ × ℕ) := [(52626398272,9)]
abbrev f55 : ℕ → St → Bool := FF 56922430784 18254989568 38667441216 9223372036854775807 32
abbrev r55 : List St := RR 56922430784 [] 9223372036854775807 32 32 9 (mkInpwA 56922430784 18254989568 L55 (inpA 2047))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c55 : checkNodeS 56922430784 18254989568 38667441216 9223372036854775807 32 32 9 L55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o55 : r55.all (f55 9) = true := by decide +kernel
lemma u55 : RootFree 56922430784 (inpA 2047) 9 [] := prove_rootFreeS c55 (bc s178 ball_nil) o55
lemma s55 : SubRefuteFrom 56922430784 (inpA 2047) 9 := subRefuteFrom_of_rootFree u55
abbrev L54 : List (ℕ × ℕ) := [(13962105664,9)]
abbrev f54 : ℕ → St → Bool := FF 31146235712 18255020288 12891215424 9223372036854775807 32
abbrev r54 : List St := RR 31146235712 [] 9223372036854775807 32 32 9 (mkInpwA 31146235712 18255020288 L54 (inpA 3583))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c54 : checkNodeS 31146235712 18255020288 12891215424 9223372036854775807 32 32 9 L54 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o54 : r54.all (f54 9) = true := by decide +kernel
lemma u54 : RootFree 31146235712 (inpA 3583) 9 [] := prove_rootFreeS c54 (bc s169 ball_nil) o54
lemma s54 : SubRefuteFrom 31146235712 (inpA 3583) 9 := subRefuteFrom_of_rootFree u54
abbrev L47 : List (ℕ × ℕ) := [(52626395185,8)]
abbrev f47 : ℕ → St → Bool := FF 61218459705 18253971513 42964488192 9223372036854775807 32
abbrev r47 : List St := RR 61218459705 [] 9223372036854775807 32 32 8 (mkInpwA 61218459705 18253971513 L47 (inpA 2046))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c47 : checkNodeS 61218459705 18253971513 42964488192 9223372036854775807 32 32 8 L47 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o47 : r47.all (f47 8) = true := by decide +kernel
lemma u47 : RootFree 61218459705 (inpA 2046) 8 [] := prove_rootFreeS c47 (bc s201 ball_nil) o47
abbrev L48 : List (ℕ × ℕ) := [(26850201625,8)]
abbrev f48 : ℕ → St → Bool := FF 61218459705 18253971513 42964488192 9223372036854775807 32
abbrev r48 : List St := RR 61218459705 [34905131040] 9223372036854775807 32 32 8 (mkInpwA 61218459705 18253971513 L48 (inpA 3582))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c48 : checkNodeS 61218459705 18253971513 42964488192 9223372036854775807 32 32 8 L48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o48 : r48.all (f48 8) = true := by decide +kernel
lemma u48 : RootFree 61218459705 (inpA 3582) 8 [34905131040] := prove_rootFreeS c48 (bc s200 ball_nil) o48
abbrev L49 : List (ℕ × ℕ) := [(52626395185,8)]
abbrev f49 : ℕ → St → Bool := FF 61218459705 18253971513 42964488192 9223372036854775807 32
abbrev r49 : List St := RR 61218459705 [8726282760,34905131040] 9223372036854775807 32 32 8 (mkInpwA 61218459705 18253971513 L49 (inpA 3070))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c49 : checkNodeS 61218459705 18253971513 42964488192 9223372036854775807 32 32 8 L49 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o49 : r49.all (f49 8) = true := by decide +kernel
lemma u49 : RootFree 61218459705 (inpA 3070) 8 [8726282760,34905131040] := prove_rootFreeS c49 (bc s202 ball_nil) o49
abbrev L50 : List (ℕ × ℕ) := [(26850201625,7),(52626395185,7),(44034330665,6),(26850201600,6)]
abbrev f50 : ℕ → St → Bool := FF 61218459705 18253971513 42964488192 9223372036854775807 8521760
abbrev r50 : List St := RR 61218459705 [17452565520,8726282760,34905131040] 9223372036854775807 8521760 9054305 8 (mkInpwA 61218459705 18253971513 L50 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c50 : checkNodeS 61218459705 18253971513 42964488192 9223372036854775807 8521760 9054305 8 L50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o50 : r50.all (f50 8) = true := by decide +kernel
lemma u50 : RootFree 61218459705 (inpA 4094) 8 [17452565520,8726282760,34905131040] := prove_rootFreeS c50 (bc (subRefuteFrom_mono (by decide +kernel) s123) (bc s161 (bc s159 (bc (subRefuteFrom_mono (by decide +kernel) s231) ball_nil)))) o50
set_option maxRecDepth 100000 in
lemma u51 : RootFree 61218459705 (inpA 4094) 8 [8726282760,34905131040] := rootFree_split 17452565520 (by decide +kernel) u49 u50
set_option maxRecDepth 100000 in
lemma u52 : RootFree 61218459705 (inpA 4094) 8 [34905131040] := rootFree_split 8726282760 (by decide +kernel) u48 u51
set_option maxRecDepth 100000 in
lemma u53 : RootFree 61218459705 (inpA 4094) 8 [] := rootFree_split 34905131040 (by decide +kernel) u47 u52
lemma s53 : SubRefuteFrom 61218459705 (inpA 4094) 8 := subRefuteFrom_of_rootFree u53
abbrev L46 : List (ℕ × ℕ) := [(47256354860,7)]
abbrev f46 : ℕ → St → Bool := FF 48330362925 1075085357 47255277568 18446744073709551615 32
abbrev r46 : List St := RR 48330362925 [] 18446744073709551615 32 32 7 (mkInpwA 48330362925 1075085357 L46 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c46 : checkNodeS 48330362925 1075085357 47255277568 18446744073709551615 32 32 7 L46 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o46 : r46.all (f46 7) = true := by decide +kernel
lemma u46 : RootFree 48330362925 (inpA 4094) 7 [] := prove_rootFreeS c46 (bc s160 ball_nil) o46
lemma s46 : SubRefuteFrom 48330362925 (inpA 4094) 7 := subRefuteFrom_of_rootFree u46
abbrev L45 : List (ℕ × ℕ) := [(60144225848,7)]
abbrev f45 : ℕ → St → Bool := FF 61218229881 18253875257 42964354624 18446744073709551615 32
abbrev r45 : List St := RR 61218229881 [] 18446744073709551615 32 32 7 (mkInpwA 61218229881 18253875257 L45 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c45 : checkNodeS 61218229881 18253875257 42964354624 18446744073709551615 32 32 7 L45 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o45 : r45.all (f45 7) = true := by decide +kernel
lemma u45 : RootFree 61218229881 (inpA 4094) 7 [] := prove_rootFreeS c45 (bc s156 ball_nil) o45
lemma s45 : SubRefuteFrom 61218229881 (inpA 4094) 7 := subRefuteFrom_of_rootFree u45
abbrev L38 : List (ℕ × ℕ) := [(13962052429,8)]
abbrev f38 : ℕ → St → Bool := FF 48330181485 1075054893 47255126592 9223372036854775807 32
abbrev r38 : List St := RR 48330181485 [] 9223372036854775807 32 32 8 (mkInpwA 48330181485 1075054893 L38 (inpA 3582))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c38 : checkNodeS 48330181485 1075054893 47255126592 9223372036854775807 32 32 8 L38 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o38 : r38.all (f38 8) = true := by decide +kernel
lemma u38 : RootFree 48330181485 (inpA 3582) 8 [] := prove_rootFreeS c38 (bc s196 ball_nil) o38
abbrev L39 : List (ℕ × ℕ) := [(39738149221,8)]
abbrev f39 : ℕ → St → Bool := FF 48330181485 1075054893 47255126592 9223372036854775807 32
abbrev r39 : List St := RR 48330181485 [8726282760] 9223372036854775807 32 32 8 (mkInpwA 48330181485 1075054893 L39 (inpA 2046))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c39 : checkNodeS 48330181485 1075054893 47255126592 9223372036854775807 32 32 8 L39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o39 : r39.all (f39 8) = true := by decide +kernel
lemma u39 : RootFree 48330181485 (inpA 2046) 8 [8726282760] := prove_rootFreeS c39 (bc s198 ball_nil) o39
abbrev L40 : List (ℕ × ℕ) := [(13962052429,8)]
abbrev f40 : ℕ → St → Bool := FF 48330181485 1075054893 47255126592 9223372036854775807 32
abbrev r40 : List St := RR 48330181485 [34905131040,8726282760] 9223372036854775807 32 32 8 (mkInpwA 48330181485 1075054893 L40 (inpA 3838))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c40 : checkNodeS 48330181485 1075054893 47255126592 9223372036854775807 32 32 8 L40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o40 : r40.all (f40 8) = true := by decide +kernel
lemma u40 : RootFree 48330181485 (inpA 3838) 8 [34905131040,8726282760] := prove_rootFreeS c40 (bc s197 ball_nil) o40
abbrev L41 : List (ℕ × ℕ) := [(13962052429,7),(39738149221,7),(44034165353,6),(39738149184,6),(48330181440,7),(11799405,6),(48318385005,6),(47256177452,6)]
abbrev f41 : ℕ → St → Bool := FF 48330181485 1075054893 47255126592 9223372036854775807 142971416741920
abbrev r41 : List St := RR 48330181485 [4363141380,34905131040,8726282760] 9223372036854775807 142971416741920 151907113511009 8 (mkInpwA 48330181485 1075054893 L41 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c41 : checkNodeS 48330181485 1075054893 47255126592 9223372036854775807 142971416741920 151907113511009 8 L41 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o41 : r41.all (f41 8) = true := by decide +kernel
lemma u41 : RootFree 48330181485 (inpA 4094) 8 [4363141380,34905131040,8726282760] := prove_rootFreeS c41 (bc s153 (bc (subRefuteFrom_mono (by decide +kernel) s115) (bc s154 (bc (subRefuteFrom_mono (by decide +kernel) s226) (bc (subRefuteFrom_mono (by decide +kernel) s112) (bc s140 (bc s147 (bc s155 ball_nil)))))))) o41
set_option maxRecDepth 100000 in
lemma u42 : RootFree 48330181485 (inpA 4094) 8 [34905131040,8726282760] := rootFree_split 4363141380 (by decide +kernel) u40 u41
set_option maxRecDepth 100000 in
lemma u43 : RootFree 48330181485 (inpA 4094) 8 [8726282760] := rootFree_split 34905131040 (by decide +kernel) u39 u42
set_option maxRecDepth 100000 in
lemma u44 : RootFree 48330181485 (inpA 4094) 8 [] := rootFree_split 8726282760 (by decide +kernel) u38 u43
lemma s44 : SubRefuteFrom 48330181485 (inpA 4094) 8 := subRefuteFrom_of_rootFree u44
abbrev L37 : List (ℕ × ℕ) := [(44023585385,8)]
abbrev f37 : ℕ → St → Bool := FF 61203521145 18253711417 42949809728 9223372036854775807 32
abbrev r37 : List St := RR 61203521145 [] 9223372036854775807 32 32 8 (mkInpwA 61203521145 18253711417 L37 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c37 : checkNodeS 61203521145 18253711417 42949809728 9223372036854775807 32 32 8 L37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o37 : r37.all (f37 8) = true := by decide +kernel
lemma u37 : RootFree 61203521145 (inpA 4094) 8 [] := prove_rootFreeS c37 (bc s150 ball_nil) o37
lemma s37 : SubRefuteFrom 61203521145 (inpA 4094) 8 := subRefuteFrom_of_rootFree u37
abbrev L36 : List (ℕ × ℕ) := [(13958697805,8),(44023585385,8),(187245,6),(48318385005,6),(48318569280,6),(39728601445,6),(47244823340,6)]
abbrev f36 : ℕ → St → Bool := FF 48318569325 1073776941 47244792384 18446744073709551615 2233928386592
abbrev r36 : List St := RR 48318569325 [] 18446744073709551615 2233928386592 2373548910624 8 (mkInpwA 48318569325 1073776941 L36 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c36 : checkNodeS 48318569325 1073776941 47244792384 18446744073709551615 2233928386592 2373548910624 8 L36 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o36 : r36.all (f36 8) = true := by decide +kernel
lemma u36 : RootFree 48318569325 (inpA 4094) 8 [] := prove_rootFreeS c36 (bc s148 (bc s150 (bc s138 (bc s147 (bc (subRefuteFrom_mono (by decide +kernel) s104) (bc s149 (bc s151 ball_nil))))))) o36
lemma s36 : SubRefuteFrom 48318569325 (inpA 4094) 8 := subRefuteFrom_of_rootFree u36
abbrev L35 : List (ℕ × ℕ) := [(10918505,8),(13048945,8),(237177,6),(15175737,6),(15179328,6),(6657625,6),(14913080,6)]
abbrev f35 : ℕ → St → Bool := FF 15179385 362553 14816832 18446744073709551615 2233928386592
abbrev r35 : List St := RR 15179385 [] 18446744073709551615 2233928386592 2373548910624 8 (mkInpwA 15179385 362553 L35 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35 : checkNodeS 15179385 362553 14816832 18446744073709551615 2233928386592 2373548910624 8 L35 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o35 : r35.all (f35 8) = true := by decide +kernel
lemma u35 : RootFree 15179385 (inpA 4094) 8 [] := prove_rootFreeS c35 (bc s144 (bc s145 (bc s139 (bc s141 (bc (subRefuteFrom_mono (by decide +kernel) s97) (bc s143 (bc s146 ball_nil))))))) o35
lemma s35 : SubRefuteFrom 15179385 (inpA 4094) 8 := subRefuteFrom_of_rootFree u35
abbrev L34 : List (ℕ × ℕ) := [(10918505,8)]
abbrev f34 : ℕ → St → Bool := FF 11983725 1345837 10637888 9223372036854775807 32
abbrev r34 : List St := RR 11983725 [] 9223372036854775807 32 32 8 (mkInpwA 11983725 1345837 L34 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c34 : checkNodeS 11983725 1345837 10637888 9223372036854775807 32 32 8 L34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o34 : r34.all (f34 8) = true := by decide +kernel
lemma u34 : RootFree 11983725 (inpA 4094) 8 [] := prove_rootFreeS c34 (bc s144 ball_nil) o34
lemma s34 : SubRefuteFrom 11983725 (inpA 4094) 8 := subRefuteFrom_of_rootFree u34
abbrev L33 : List (ℕ × ℕ) := [(15978240,7)]
abbrev f33 : ℕ → St → Bool := FF 64440487680 17181018368 47259469312 1152921504606846975 32
abbrev r33 : List St := RR 64440487680 [] 1152921504606846975 32 32 7 (mkInpwA 64440487680 17181018368 L33 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c33 : checkNodeS 64440487680 17181018368 47259469312 1152921504606846975 32 32 7 L33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o33 : r33.all (f33 7) = true := by decide +kernel
lemma u33 : RootFree 64440487680 (inpA 4095) 7 [] := prove_rootFreeS c33 (bc s98 ball_nil) o33
lemma s33 : SubRefuteFrom 64440487680 (inpA 4095) 7 := subRefuteFrom_of_rootFree u33
def N9 : ℕ := 0x8a28a28a28a2861861
abbrev L32 : List (ℕ × ℕ) := [(61203521088,7),(61218459648,7),(26850203200,7),(52626398272,7),(15179328,6),(61218229824,6),(44034333248,6),(60144455168,6),(52613553216,6),(60129775104,6),(52626197568,6),(26850201600,6)]
abbrev f32 : ℕ → St → Bool := FF 61218463296 18253973504 42964489792 1152921504606846975 N2
abbrev r32 : List St := RR 61218463296 [] 1152921504606846975 N2 N9 8 (mkInpwA 61218463296 18253973504 L32 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32 : checkNodeS 61218463296 18253973504 42964489792 1152921504606846975 N2 N9 8 L32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o32 : r32.all (f32 8) = true := by decide +kernel
lemma u32 : RootFree 61218463296 (inpA 4095) 8 [] := prove_rootFreeS c32 (bc s106 (bc s120 (bc s126 (bc s131 (bc s97 (bc s114 (bc s129 (bc s133 (bc s223 (bc s224 (bc s227 (bc s231 ball_nil)))))))))))) o32
lemma s32 : SubRefuteFrom 61218463296 (inpA 4095) 8 := subRefuteFrom_of_rootFree u32
abbrev L31 : List (ℕ × ℕ) := [(56922213696,8),(22554170688,8)]
abbrev f31 : ℕ → St → Bool := FF 56922430784 18254989568 38667441216 9223372036854775807 2080
abbrev r31 : List St := RR 56922430784 [] 9223372036854775807 2080 2080 8 (mkInpwA 56922430784 18254989568 L31 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c31 : checkNodeS 56922430784 18254989568 38667441216 9223372036854775807 2080 2080 8 L31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o31 : r31.all (f31 8) = true := by decide +kernel
lemma u31 : RootFree 56922430784 (inpA 4095) 8 [] := prove_rootFreeS c31 (bc s113 (bc s125 ball_nil)) o31
lemma s31 : SubRefuteFrom 56922430784 (inpA 4095) 8 := subRefuteFrom_of_rootFree u31
abbrev L30 : List (ℕ × ℕ) := [(11983680,7),(48330181440,7),(13962105664,7),(39738300736,7),(48318569280,6),(48330362880,6),(44034333248,6),(47256357632,6),(3461952,6),(11717376,6),(39738149184,6),(13962104832,6)]
abbrev f30 : ℕ → St → Bool := FF 48330365760 1075087616 47255278144 1152921504606846975 N2
abbrev r30 : List St := RR 48330365760 [] 1152921504606846975 N2 N9 8 (mkInpwA 48330365760 1075087616 L30 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30 : checkNodeS 48330365760 1075087616 47255278144 1152921504606846975 N2 N9 8 L30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o30 : r30.all (f30 8) = true := by decide +kernel
lemma u30 : RootFree 48330365760 (inpA 4095) 8 [] := prove_rootFreeS c30 (bc s95 (bc s112 (bc s124 (bc s128 (bc s104 (bc s118 (bc s129 (bc s130 (bc s213 (bc s215 (bc s226 (bc s229 ball_nil)))))))))))) o30
lemma s30 : SubRefuteFrom 48330365760 (inpA 4095) 8 := subRefuteFrom_of_rootFree u30
abbrev L29 : List (ℕ × ℕ) := [(31146233856,8),(22554170688,8)]
abbrev f29 : ℕ → St → Bool := FF 31146235712 18255020288 12891215424 9223372036854775807 2080
abbrev r29 : List St := RR 31146235712 [] 9223372036854775807 2080 2080 8 (mkInpwA 31146235712 18255020288 L29 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c29 : checkNodeS 31146235712 18255020288 12891215424 9223372036854775807 2080 2080 8 L29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o29 : r29.all (f29 8) = true := by decide +kernel
lemma u29 : RootFree 31146235712 (inpA 4095) 8 [] := prove_rootFreeS c29 (bc s117 (bc s125 ball_nil)) o29
lemma s29 : SubRefuteFrom 31146235712 (inpA 4095) 8 := subRefuteFrom_of_rootFree u29
def N10 : ℕ := 0xffffffffffffffffffffffff
abbrev L28 : List (ℕ × ℕ) := [(801042432,10)]
abbrev f28 : ℕ → St → Bool := FF 801042479 622624815 178417664 N10 32
abbrev r28 : List St := RR 801042479 [] N10 32 32 10 (mkInpwA 801042479 622624815 L28 (inpA 3951))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c28 : checkNodeS 801042479 622624815 178417664 N10 32 32 10 L28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o28 : r28.all (f28 10) = true := by decide +kernel
lemma u28 : RootFree 801042479 (inpA 3951) 10 [] := prove_rootFreeS c28 (bc s91 ball_nil) o28
lemma s28 : SubRefuteFrom 801042479 (inpA 3951) 10 := subRefuteFrom_of_rootFree u28
def N11 : ℕ := 0x7ffffffffffffffffffffffff
abbrev L27 : List (ℕ × ℕ) := [(62174760960,10),(65447116800,10)]
abbrev f27 : ℕ → St → Bool := FF 66537902080 18875777024 47662125056 N11 2080
abbrev r27 : List St := RR 66537902080 [] N11 2080 2080 10 (mkInpwA 66537902080 18875777024 L27 (inpA 4079))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c27 : checkNodeS 66537902080 18875777024 47662125056 N11 2080 2080 10 L27 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o27 : r27.all (f27 10) = true := by decide +kernel
lemma u27 : RootFree 66537902080 (inpA 4079) 10 [] := prove_rootFreeS c27 (bc s65 (bc s74 ball_nil)) o27
lemma s27 : SubRefuteFrom 66537902080 (inpA 4079) 10 := subRefuteFrom_of_rootFree u27
abbrev L24 : List (ℕ × ℕ) := [(15445690,10)]
abbrev f24 : ℕ → St → Bool := FF 62292471482 17180493882 45111977600 N11 32
abbrev r24 : List St := RR 62292471482 [] N11 32 32 10 (mkInpwA 62292471482 17180493882 L24 (inpA 3966))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c24 : checkNodeS 62292471482 17180493882 45111977600 N11 32 32 10 L24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o24 : r24.all (f24 10) = true := by decide +kernel
lemma u24 : RootFree 62292471482 (inpA 3966) 10 [] := prove_rootFreeS c24 (bc s75 ball_nil) o24
abbrev L25 : List (ℕ × ℕ) := [(62292471424,10)]
abbrev f25 : ℕ → St → Bool := FF 62292471482 17180493882 45111977600 N11 32
abbrev r25 : List St := RR 62292471482 [63] N11 32 32 10 (mkInpwA 62292471482 17180493882 L25 (inpA 3967))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c25 : checkNodeS 62292471482 17180493882 45111977600 N11 32 32 10 L25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o25 : r25.all (f25 10) = true := by decide +kernel
lemma u25 : RootFree 62292471482 (inpA 3967) 10 [63] := prove_rootFreeS c25 (bc s64 ball_nil) o25
set_option maxRecDepth 100000 in
lemma u26 : RootFree 62292471482 (inpA 3967) 10 [] := rootFree_split 63 (by decide +kernel) u24 u25
lemma s26 : SubRefuteFrom 62292471482 (inpA 3967) 10 := subRefuteFrom_of_rootFree u26
def N12 : ℕ := 0xfffffffffffffffffffffffff
abbrev L21 : List (ℕ × ℕ) := [(52626398321,10)]
abbrev f21 : ℕ → St → Bool := FF 61218463353 18253973561 42964489792 N12 32
abbrev r21 : List St := RR 61218463353 [] N12 32 32 10 (mkInpwA 61218463353 18253973561 L21 (inpA 3070))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c21 : checkNodeS 61218463353 18253973561 42964489792 N12 32 32 10 L21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o21 : r21.all (f21 10) = true := by decide +kernel
lemma u21 : RootFree 61218463353 (inpA 3070) 10 [] := prove_rootFreeS c21 (bc s93 ball_nil) o21
def N13 : ℕ := 0x820820820820820820820820820820820
def N14 : ℕ := 0x8e38e38e38e38e38a28a18618618628a1
abbrev L22 : List (ℕ × ℕ) := [(44034333289,9),(10918505,8),(44023585385,8),(15179385,9),(61203521145,9),(61218459705,9),(61218463296,9),(52626398321,9),(60144455224,9),(61218229881,8),(26850203225,8),(13048945,8),(61203521088,7),(52613553265,7),(60129775160,7),(52626197617,7),(60144225848,7),(61218459648,7),(26850201625,7),(52626395185,7),(26850203200,7),(52626398272,7)]
abbrev f22 : ℕ → St → Bool := FF 61218463353 18253973561 42964489792 N12 N13
abbrev r22 : List St := RR 61218463353 [17452565520] N12 N13 N14 10 (mkInpwA 61218463353 18253973561 L22 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c22 : checkNodeS 61218463353 18253973561 42964489792 N12 N13 N14 10 L22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o22 : r22.all (f22 10) = true := by decide +kernel
lemma u22 : RootFree 61218463353 (inpA 4094) 10 [17452565520] := prove_rootFreeS c22 (bc s83 (bc s144 (bc s150 (bc s35 (bc s37 (bc s53 (bc (subRefuteFrom_mono (by decide +kernel) s32) (bc s87 (bc s90 (bc s45 (bc (subRefuteFrom_mono (by decide +kernel) s80) (bc s145 (bc (subRefuteFrom_mono (by decide +kernel) s106) (bc (subRefuteFrom_mono (by decide +kernel) s109) (bc (subRefuteFrom_mono (by decide +kernel) s110) (bc (subRefuteFrom_mono (by decide +kernel) s116) (bc s156 (bc (subRefuteFrom_mono (by decide +kernel) s120) (bc (subRefuteFrom_mono (by decide +kernel) s123) (bc s161 (bc (subRefuteFrom_mono (by decide +kernel) s126) (bc (subRefuteFrom_mono (by decide +kernel) s131) ball_nil)))))))))))))))))))))) o22
set_option maxRecDepth 100000 in
lemma u23 : RootFree 61218463353 (inpA 4094) 10 [] := rootFree_split 17452565520 (by decide +kernel) u21 u22
lemma s23 : SubRefuteFrom 61218463353 (inpA 4094) 10 := subRefuteFrom_of_rootFree u23
abbrev L18 : List (ℕ × ℕ) := [(13962105677,10)]
abbrev f18 : ℕ → St → Bool := FF 48330365805 1075087661 47255278144 N12 32
abbrev r18 : List St := RR 48330365805 [] N12 32 32 10 (mkInpwA 48330365805 1075087661 L18 (inpA 3838))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c18 : checkNodeS 48330365805 1075087661 47255278144 N12 32 32 10 L18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o18 : r18.all (f18 10) = true := by decide +kernel
lemma u18 : RootFree 48330365805 (inpA 3838) 10 [] := prove_rootFreeS c18 (bc s92 ball_nil) o18
abbrev L19 : List (ℕ × ℕ) := [(44034333289,9),(10918505,8),(44023585385,8),(11983725,9),(48318569325,9),(48330181485,9),(48330365760,9),(13962105677,9),(47256357676,9),(48330362925,8),(39738300773,8),(13958697805,8),(11983680,7),(3461965,7),(11717420,7),(48330181440,7),(13962052429,7),(39738149221,7),(13962104845,7),(47256354860,7),(13962105664,7),(39738300736,7)]
abbrev f19 : ℕ → St → Bool := FF 48330365805 1075087661 47255278144 N12 N13
abbrev r19 : List St := RR 48330365805 [4363141380] N12 N13 N14 10 (mkInpwA 48330365805 1075087661 L19 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c19 : checkNodeS 48330365805 1075087661 47255278144 N12 N13 N14 10 L19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o19 : r19.all (f19 10) = true := by decide +kernel
lemma u19 : RootFree 48330365805 (inpA 4094) 10 [4363141380] := prove_rootFreeS c19 (bc s83 (bc s144 (bc s150 (bc s34 (bc s36 (bc s44 (bc (subRefuteFrom_mono (by decide +kernel) s30) (bc s82 (bc s86 (bc s46 (bc (subRefuteFrom_mono (by decide +kernel) s81) (bc s148 (bc (subRefuteFrom_mono (by decide +kernel) s95) (bc (subRefuteFrom_mono (by decide +kernel) s99) (bc (subRefuteFrom_mono (by decide +kernel) s100) (bc (subRefuteFrom_mono (by decide +kernel) s112) (bc s153 (bc (subRefuteFrom_mono (by decide +kernel) s115) (bc (subRefuteFrom_mono (by decide +kernel) s122) (bc s160 (bc (subRefuteFrom_mono (by decide +kernel) s124) (bc (subRefuteFrom_mono (by decide +kernel) s128) ball_nil)))))))))))))))))))))) o19
set_option maxRecDepth 100000 in
lemma u20 : RootFree 48330365805 (inpA 4094) 10 [] := rootFree_split 4363141380 (by decide +kernel) u18 u19
lemma s20 : SubRefuteFrom 48330365805 (inpA 4094) 10 := subRefuteFrom_of_rootFree u20
abbrev L13 : List (ℕ × ℕ) := [(31146235712,10)]
abbrev f13 : ℕ → St → Bool := FF 65514495808 18255022336 47259473472 N10 32
abbrev r13 : List St := RR 65514495808 [] N10 32 32 10 (mkInpwA 65514495808 18255022336 L13 (inpA 3583))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13 : checkNodeS 65514495808 18255022336 47259473472 N10 32 32 10 L13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o13 : r13.all (f13 10) = true := by decide +kernel
lemma u13 : RootFree 65514495808 (inpA 3583) 10 [] := prove_rootFreeS c13 (bc s54 ball_nil) o13
abbrev L14 : List (ℕ × ℕ) := [(56922430784,10)]
abbrev f14 : ℕ → St → Bool := FF 65514495808 18255022336 47259473472 N10 32
abbrev r14 : List St := RR 65514495808 [8726282760] N10 32 32 10 (mkInpwA 65514495808 18255022336 L14 (inpA 2047))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14 : checkNodeS 65514495808 18255022336 47259473472 N10 32 32 10 L14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o14 : r14.all (f14 10) = true := by decide +kernel
lemma u14 : RootFree 65514495808 (inpA 2047) 10 [8726282760] := prove_rootFreeS c14 (bc s55 ball_nil) o14
def N15 : ℕ := 0x820820820820820820820820820820820820820820820
def N16 : ℕ := 0x8e38e38e38a28a28a18638e38e38e38e38e38e28a2861
abbrev L15 : List (ℕ × ℕ) := [(31146235712,9),(56922430784,9),(56922213696,8),(31146233856,8),(22554170688,8),(7722816,7),(14114112,7),(31138633536,7),(56908537152,7),(31146116928,7),(56922427392,7),(13962105664,7),(26850203200,7),(30072227584,7),(39738300736,7),(52626398272,7),(55848422656,7),(48330365760,9),(61218463296,9),(16244544,8),(65498505024,8),(65514245952,8),(65514491904,8),(64440487680,8),(11983680,7),(15978240,7),(61203521088,7),(64424759040,7),(48330181440,7),(61218459648,7)]
abbrev f15 : ℕ → St → Bool := FF 65514495808 18255022336 47259473472 N10 N15
abbrev r15 : List St := RR 65514495808 [34905131040,8726282760] N10 N15 N16 10 (mkInpwA 65514495808 18255022336 L15 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c15 : checkNodeS 65514495808 18255022336 47259473472 N10 N15 N16 10 L15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j15_0 : (r15.take 16).all (f15 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j15_1 : (r15.drop 16).all (f15 10) = true := by decide +kernel
lemma o15 : r15.all (f15 10) = true :=
  all_first r15 (f15 10) 16 j15_0 j15_1
lemma u15 : RootFree 65514495808 (inpA 4095) 10 [34905131040,8726282760] := prove_rootFreeS c15 (bc s29 (bc s31 (bc s113 (bc s117 (bc s125 (bc s94 (bc s96 (bc s103 (bc s105 (bc s111 (bc s119 (bc s124 (bc s126 (bc s127 (bc s128 (bc s131 (bc s132 (bc s30 (bc s32 (bc s76 (bc s77 (bc s78 (bc s79 (bc s33 (bc s95 (bc s98 (bc s106 (bc s108 (bc s112 (bc s120 ball_nil)))))))))))))))))))))))))))))) o15
set_option maxRecDepth 100000 in
lemma u16 : RootFree 65514495808 (inpA 4095) 10 [8726282760] := rootFree_split 34905131040 (by decide +kernel) u14 u15
set_option maxRecDepth 100000 in
lemma u17 : RootFree 65514495808 (inpA 4095) 10 [] := rootFree_split 8726282760 (by decide +kernel) u13 u16
lemma s17 : SubRefuteFrom 65514495808 (inpA 4095) 10 := subRefuteFrom_of_rootFree u17
def N17 : ℕ := 0xfffffffffffffffffffffffffffffffffffffff
abbrev L12 : List (ℕ × ℕ) := [(801042479,11)]
abbrev f12 : ℕ → St → Bool := FF 51266908207 1696366639 49570541568 N17 32
abbrev r12 : List St := RR 51266908207 [] N17 32 32 11 (mkInpwA 51266908207 1696366639 L12 (inpA 3951))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c12 : checkNodeS 51266908207 1696366639 49570541568 N17 32 32 11 L12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o12 : r12.all (f12 11) = true := by decide +kernel
lemma u12 : RootFree 51266908207 (inpA 3951) 11 [] := prove_rootFreeS c12 (bc s28 ball_nil) o12
lemma s12 : SubRefuteFrom 51266908207 (inpA 3951) 11 := subRefuteFrom_of_rootFree u12
def N18 : ℕ := 0x3ffffffffffffffffffffffffffffffffffffff
abbrev L11 : List (ℕ × ℕ) := [(66537902080,11)]
abbrev f11 : ℕ → St → Bool := FF 66537905984 18875779328 47662126656 N18 32
abbrev r11 : List St := RR 66537905984 [] N18 32 32 11 (mkInpwA 66537905984 18875779328 L11 (inpA 4079))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c11 : checkNodeS 66537905984 18875779328 47662126656 N18 32 32 11 L11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o11 : r11.all (f11 11) = true := by decide +kernel
lemma u11 : RootFree 66537905984 (inpA 4079) 11 [] := prove_rootFreeS c11 (bc s27 ball_nil) o11
lemma s11 : SubRefuteFrom 66537905984 (inpA 4079) 11 := subRefuteFrom_of_rootFree u11
abbrev L10 : List (ℕ × ℕ) := [(62292471482,11)]
abbrev f10 : ℕ → St → Bool := FF 66588503998 17181542718 49406961280 N17 32
abbrev r10 : List St := RR 66588503998 [] N17 32 32 11 (mkInpwA 66588503998 17181542718 L10 (inpA 3967))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c10 : checkNodeS 66588503998 17181542718 49406961280 N17 32 32 11 L10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o10 : r10.all (f10 11) = true := by decide +kernel
lemma u10 : RootFree 66588503998 (inpA 3967) 11 [] := prove_rootFreeS c10 (bc s26 ball_nil) o10
lemma s10 : SubRefuteFrom 66588503998 (inpA 3967) 11 := subRefuteFrom_of_rootFree u10
abbrev L7 : List (ℕ × ℕ) := [(65514495808,11),(48330365805,11),(61218463353,11)]
abbrev f7 : ℕ → St → Bool := FF 65514495869 18255022397 47259473472 N17 133152
abbrev r7 : List St := RR 65514495869 [] N17 133152 133152 11 (mkInpwA 65514495869 18255022397 L7 (inpA 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c7 : checkNodeS 65514495869 18255022397 47259473472 N17 133152 133152 11 L7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o7 : r7.all (f7 11) = true := by decide +kernel
lemma u7 : RootFree 65514495869 (inpA 4094) 11 [] := prove_rootFreeS c7 (bc (subRefuteFrom_mono (by decide +kernel) s17) (bc s20 (bc s23 ball_nil))) o7
abbrev L8 : List (ℕ × ℕ) := [(65514495808,11)]
abbrev f8 : ℕ → St → Bool := FF 65514495869 18255022397 47259473472 N17 32
abbrev r8 : List St := RR 65514495869 [63] N17 32 32 11 (mkInpwA 65514495869 18255022397 L8 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8 : checkNodeS 65514495869 18255022397 47259473472 N17 32 32 11 L8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o8 : r8.all (f8 11) = true := by decide +kernel
lemma u8 : RootFree 65514495869 (inpA 4095) 11 [63] := prove_rootFreeS c8 (bc s17 ball_nil) o8
set_option maxRecDepth 100000 in
lemma u9 : RootFree 65514495869 (inpA 4095) 11 [] := rootFree_split 63 (by decide +kernel) u7 u8
lemma s9 : SubRefuteFrom 65514495869 (inpA 4095) 11 := subRefuteFrom_of_rootFree u9
def N19 : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev L0 : List (ℕ × ℕ) := [(51266908207,12)]
abbrev f0 : ℕ → St → Bool := FF 68719476735 18876303679 49843173056 N19 32
abbrev r0 : List St := RR 68719476735 [] N19 32 33 13 (mkInpwA 68719476735 18876303679 L0 (inpA 3951))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0 : checkNodeS 68719476735 18876303679 49843173056 N19 32 33 13 L0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o0 : r0.all (f0 13) = true := by decide +kernel
lemma u0 : RootFree 68719476735 (inpA 3951) 13 [] := prove_rootFreeS c0 (bc s12 ball_nil) o0
abbrev L1 : List (ℕ × ℕ) := [(66537905984,12)]
abbrev f1 : ℕ → St → Bool := FF 68719476735 18876303679 49843173056 N19 32
abbrev r1 : List St := RR 68719476735 [2181570690] N19 32 33 13 (mkInpwA 68719476735 18876303679 L1 (inpA 4079))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1 : checkNodeS 68719476735 18876303679 49843173056 N19 32 33 13 L1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1 : r1.all (f1 13) = true := by decide +kernel
lemma u1 : RootFree 68719476735 (inpA 4079) 13 [2181570690] := prove_rootFreeS c1 (bc s11 ball_nil) o1
set_option maxRecDepth 100000 in
lemma u2 : RootFree 68719476735 (inpA 4079) 13 [] := rootFree_split 2181570690 (by decide +kernel) u0 u1
abbrev L3 : List (ℕ × ℕ) := [(66588503998,12)]
abbrev f3 : ℕ → St → Bool := FF 68719476735 18876303679 49843173056 N19 32
abbrev r3 : List St := RR 68719476735 [1056964608] N19 32 33 13 (mkInpwA 68719476735 18876303679 L3 (inpA 3967))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c3 : checkNodeS 68719476735 18876303679 49843173056 N19 32 33 13 L3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o3 : r3.all (f3 13) = true := by decide +kernel
lemma u3 : RootFree 68719476735 (inpA 3967) 13 [1056964608] := prove_rootFreeS c3 (bc s10 ball_nil) o3
abbrev L4 : List (ℕ × ℕ) := [(65514495869,12)]
abbrev f4 : ℕ → St → Bool := FF 68719476735 18876303679 49843173056 N19 32
abbrev r4 : List St := RR 68719476735 [2181570690,1056964608] N19 32 33 13 (mkInpwA 68719476735 18876303679 L4 (inpA 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4 : checkNodeS 68719476735 18876303679 49843173056 N19 32 33 13 L4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o4 : r4.all (f4 13) = true := by decide +kernel
lemma u4 : RootFree 68719476735 (inpA 4095) 13 [2181570690,1056964608] := prove_rootFreeS c4 (bc s9 ball_nil) o4
set_option maxRecDepth 100000 in
lemma u5 : RootFree 68719476735 (inpA 4095) 13 [1056964608] := rootFree_split 2181570690 (by decide +kernel) u3 u4
set_option maxRecDepth 100000 in
lemma u6 : RootFree 68719476735 (inpA 4095) 13 [] := rootFree_split 1056964608 (by decide +kernel) u2 u5
lemma s6 : SubRefuteFrom 68719476735 (inpA 4095) 13 := subRefuteFrom_of_rootFree u6
set_option maxRecDepth 100000 in
lemma main_refute : SubRefute 68719476735 13 := subRefute_of_all (subRefuteFrom_mono (by decide +kernel) s6)

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (18876303679 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

end CircP

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C) (_ : PEqualNP.NotBracket.notCount C ≤ 1)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (18876303679 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_124961__k14_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 9]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [15, 13]⟩, ⟨.not, [16]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [18, 14]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [20, 6]⟩, ⟨.or, [17, 5]⟩, ⟨.and, [22, 21]⟩, ⟨.or, [23, 19]⟩, ⟨.or, [0, 24]⟩], 25⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124961__k14_aux

open PEqualNP.Outside.V_meta_124961__k14_aux in
theorem PEqualNP.Outside.V_meta_124961__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 18876303679 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 18876303679 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
  · have h := lower C hb hrb hn hr
    omega
