import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_125440__k14_aux
theorem engine_credit_Doraneko80_V_meta_124854__k14_Apache2 : True := trivial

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
def TARGET_FULL : ℕ := 14708399466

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
lemma hGOAL_eq : enc (allCells.map (fun p => (14708399466 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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

theorem ballMono (A : List ℕ) (F : List (ℕ × ℕ × ℕ))
    (hF : ∀ q ∈ F, SubRefuteFrom q.1 (inpA q.2.2) (q.2.1 - 1))
    (hA : F.all (fun q => A.all (fun x => (inpA q.2.2).contains x)) = true) :
    ∀ p ∈ F.map (fun q => (q.1, q.2.1)), SubRefuteFrom p.1 A (p.2 - 1) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact subRefuteFrom_mono (List.all_eq_true.mp hA q hq) (hF q hq)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1 : RootFree 7454748 (inpA 773) 4 [] := prove_rootFreeS (target := 3162120) (ngoal := 4292628) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s2 : SubRefuteFrom 7454748 (inpA 773) 4 := subRefuteFrom_of_rootFree q1
lemma t3 : SubRefuteFrom 7454748 (inpA 2853) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma t4 : SubRefuteFrom 55848206388 (inpA 2853) 4 := transportA [(32,35),(23,32),(21,23),(16,34),(15,35),(14,32),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q5 : RootFree 60144451584 (inpA 2596) 4 [] := prove_rootFreeS (target := 8600420352) (ngoal := 51544031232) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s6 : SubRefuteFrom 60144451584 (inpA 2596) 4 := subRefuteFrom_of_rootFree q5
lemma t7 : SubRefuteFrom 60144451584 (inpA 2853) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8 : RootFree 64440483900 (inpA 2853) 7 [] := prove_rootFreeS (target := 12896452648) (ngoal := 51544031252) (m60 := 0xffffffffffffffff) (guard := 133152) (binit := 141474) (lanes := [(7454748,5),(55848206388,5),(60144451584,5)]) (by decide +kernel) (bc t3 (bc t4 (bc t7 ball_nil))) (by decide +kernel)
lemma s9 : SubRefuteFrom 64440483900 (inpA 2853) 7 := subRefuteFrom_of_rootFree q8
lemma t10 : SubRefuteFrom 64440483900 (inpA 2981) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s9
lemma t11 : SubRefuteFrom 7454748 (inpA 901) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q12 : RootFree 7987230 (inpA 901) 6 [] := prove_rootFreeS (target := 3162122) (ngoal := 4825108) (m60 := 34359738367) (guard := 32) (binit := 33) (lanes := [(7454748,5)]) (by decide +kernel) (bc t11 ball_nil) (by decide +kernel)
lemma s13 : SubRefuteFrom 7987230 (inpA 901) 6 := subRefuteFrom_of_rootFree q12
lemma t14 : SubRefuteFrom 7987230 (inpA 2981) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s13
lemma t15 : SubRefuteFrom 57996214326 (inpA 2981) 6 := transportA [(32,35),(31,32),(23,31),(21,23),(16,34),(15,35),(14,32),(13,31),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s13
lemma t16 : SubRefuteFrom 60144451584 (inpA 2981) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q17 : RootFree 66588500030 (inpA 2981) 9 [] := prove_rootFreeS (target := 12896452650) (ngoal := 53692047380) (m60 := 0x7ffffffffffffffffffffffff) (guard := 8521760) (binit := 9578657) (lanes := [(64440483900,8),(7987230,7),(57996214326,7),(60144451584,5)]) (by decide +kernel) (bc t10 (bc t14 (bc t15 (bc t16 ball_nil)))) (by decide +kernel)
lemma s18 : SubRefuteFrom 66588500030 (inpA 2981) 9 := subRefuteFrom_of_rootFree q17
lemma t19 : SubRefuteFrom 66588500030 (inpA 3045) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s18
lemma t20 : SubRefuteFrom 7720989 (inpA 965) 6 := transportA [(20,21),(18,19),(12,13),(4,16),(3,14),(2,15),(1,12),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s13
lemma t21 : SubRefuteFrom 7987230 (inpA 965) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q22 : RootFree 8253471 (inpA 965) 8 [] := prove_rootFreeS (target := 3166218) (ngoal := 5087253) (m60 := 0x3fffffffffffff) (guard := 2080) (binit := 2145) (lanes := [(7720989,7),(7987230,7)]) (by decide +kernel) (bc t20 (bc t21 ball_nil)) (by decide +kernel)
lemma s23 : SubRefuteFrom 8253471 (inpA 965) 8 := subRefuteFrom_of_rootFree q22
lemma t24 : SubRefuteFrom 8253471 (inpA 3045) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23
lemma t25 : SubRefuteFrom 59070218295 (inpA 3045) 8 := transportA [(32,35),(31,32),(30,31),(23,30),(21,23),(16,34),(15,35),(14,32),(13,31),(12,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q26 : RootFree 61218459648 (inpA 2660) 7 [] := prove_rootFreeS (target := 9674166272) (ngoal := 51544293376) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s27 : SubRefuteFrom 61218459648 (inpA 2660) 7 := subRefuteFrom_of_rootFree q26
lemma t28 : SubRefuteFrom 61218459648 (inpA 3045) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s27
lemma t29 : SubRefuteFrom 7720989 (inpA 3045) 6 := transportA [(20,21),(18,19),(12,13),(4,16),(3,14),(2,15),(1,12),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s13
lemma t30 : SubRefuteFrom 56922210357 (inpA 3045) 6 := transportA [(34,35),(32,34),(30,35),(23,32),(21,23),(20,23),(19,30),(18,30),(16,34),(15,35),(14,32),(13,30),(5,32),(4,34),(3,32),(2,35),(1,30),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q31 : RootFree 67662508095 (inpA 3045) 11 [] := prove_rootFreeS (target := 13970198570) (ngoal := 53692309525) (m60 := 0x7fffffffffffffffffffffffffffffffffff) (guard := 34905131040) (binit := 39268001953) (lanes := [(66588500030,10),(8253471,9),(59070218295,9),(61218459648,8),(7720989,7),(56922210357,7)]) (by decide +kernel) (bc t19 (bc t24 (bc t25 (bc t28 (bc t29 (bc t30 ball_nil)))))) (by decide +kernel)
lemma s32 : SubRefuteFrom 67662508095 (inpA 3045) 11 := subRefuteFrom_of_rootFree q31
lemma t33 : SubRefuteFrom 67662508095 (inpA 3047) 11 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q34 : RootFree 6292992 (inpA 514) 3 [] := prove_rootFreeS (target := 2098176) (ngoal := 4194816) (m60 := 15) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s35 : SubRefuteFrom 6292992 (inpA 514) 3 := subRefuteFrom_of_rootFree q34
lemma t36 : SubRefuteFrom 6292992 (inpA 770) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q37 : RootFree 7341824 (inpA 770) 4 [] := prove_rootFreeS (target := 3147008) (ngoal := 4194816) (m60 := 255) (guard := 32) (binit := 32) (lanes := [(6292992,4)]) (by decide +kernel) (bc t36 ball_nil) (by decide +kernel)
lemma s38 : SubRefuteFrom 7341824 (inpA 770) 4 := subRefuteFrom_of_rootFree q37
lemma t39 : SubRefuteFrom 7341824 (inpA 2823) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma t40 : SubRefuteFrom 14683648 (inpA 2823) 4 := transportA [(20,23),(8,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma t41 : SubRefuteFrom 13844532 (inpA 2823) 4 := transportA [(21,23),(15,17),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q42 : RootFree 15978300 (inpA 2823) 8 [] := prove_rootFreeS (target := 11554088) (ngoal := 4424212) (m60 := 0x7fffffffffffffff) (guard := 133152) (binit := 145635) (lanes := [(7341824,5),(14683648,5),(13844532,5)]) (by decide +kernel) (bc t39 (bc t40 (bc t41 ball_nil))) (by decide +kernel)
lemma s43 : SubRefuteFrom 15978300 (inpA 2823) 8 := subRefuteFrom_of_rootFree q42
lemma t44 : SubRefuteFrom 15978300 (inpA 2887) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s43
lemma t45 : SubRefuteFrom 6292992 (inpA 582) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q46 : RootFree 6657600 (inpA 582) 6 [] := prove_rootFreeS (target := 2102336) (ngoal := 4555264) (m60 := 1048575) (guard := 32) (binit := 34) (lanes := [(6292992,4)]) (by decide +kernel) (bc t45 ball_nil) (by decide +kernel)
lemma s47 : SubRefuteFrom 6657600 (inpA 582) 6 := subRefuteFrom_of_rootFree q46
lemma t48 : SubRefuteFrom 6657600 (inpA 2887) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s47
lemma t49 : SubRefuteFrom 7720989 (inpA 2887) 6 := transportA [(20,21),(18,19),(12,13),(4,16),(3,14),(2,15),(1,12),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s13
lemma t50 : SubRefuteFrom 14110773 (inpA 2887) 6 := transportA [(21,23),(20,23),(18,19),(15,17),(12,13),(5,14),(4,16),(3,14),(2,17),(1,12),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s13
lemma t51 : SubRefuteFrom 6292992 (inpA 771) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q52 : RootFree 7341852 (inpA 771) 5 [] := prove_rootFreeS (target := 3147016) (ngoal := 4194836) (m60 := 1048575) (guard := 32) (binit := 33) (lanes := [(6292992,4)]) (by decide +kernel) (bc t51 ball_nil) (by decide +kernel)
lemma s53 : SubRefuteFrom 7341852 (inpA 771) 5 := subRefuteFrom_of_rootFree q52
lemma t54 : SubRefuteFrom 7341852 (inpA 2887) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s53
lemma t55 : SubRefuteFrom 6292992 (inpA 2566) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q56 : RootFree 14913024 (inpA 2566) 5 [] := prove_rootFreeS (target := 10488832) (ngoal := 4424192) (m60 := 1048575) (guard := 32) (binit := 33) (lanes := [(6292992,4)]) (by decide +kernel) (bc t55 ball_nil) (by decide +kernel)
lemma s57 : SubRefuteFrom 14913024 (inpA 2566) 5 := subRefuteFrom_of_rootFree q56
lemma t58 : SubRefuteFrom 14913024 (inpA 2887) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s57
lemma t59 : SubRefuteFrom 6292992 (inpA 2818) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q60 : RootFree 15732480 (inpA 2818) 5 [] := prove_rootFreeS (target := 11537664) (ngoal := 4194816) (m60 := 4095) (guard := 32) (binit := 33) (lanes := [(6292992,4)]) (by decide +kernel) (bc t59 ball_nil) (by decide +kernel)
lemma s61 : SubRefuteFrom 15732480 (inpA 2818) 5 := subRefuteFrom_of_rootFree q60
lemma t62 : SubRefuteFrom 15732480 (inpA 2887) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q63 : RootFree 16244605 (inpA 2887) 10 [] := prove_rootFreeS (target := 11558248) (ngoal := 4686357) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x20820820820) (binit := 0x249248e38e1) (lanes := [(15978300,9),(6657600,7),(7720989,7),(14110773,7),(7341852,6),(14913024,6),(15732480,6)]) (by decide +kernel) (bc t44 (bc t48 (bc t49 (bc t50 (bc t54 (bc t58 (bc t62 ball_nil))))))) (by decide +kernel)
lemma s64 : SubRefuteFrom 16244605 (inpA 2887) 10 := subRefuteFrom_of_rootFree q63
lemma t65 : SubRefuteFrom 16244605 (inpA 3047) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s64
lemma t66 : SubRefuteFrom 7341824 (inpA 2851) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma t67 : SubRefuteFrom 14683648 (inpA 2851) 4 := transportA [(20,23),(8,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma t68 : SubRefuteFrom 55848206388 (inpA 2851) 4 := transportA [(32,35),(23,32),(21,23),(16,34),(15,35),(14,32),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q69 : RootFree 64440241980 (inpA 2851) 8 [] := prove_rootFreeS (target := 12896439592) (ngoal := 51543802388) (m60 := 0xfffffffffffffff) (guard := 133152) (binit := 145635) (lanes := [(7341824,5),(14683648,5),(55848206388,5)]) (by decide +kernel) (bc t66 (bc t67 (bc t68 ball_nil))) (by decide +kernel)
lemma s70 : SubRefuteFrom 64440241980 (inpA 2851) 8 := subRefuteFrom_of_rootFree q69
lemma t71 : SubRefuteFrom 64440241980 (inpA 2915) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s70
lemma t72 : SubRefuteFrom 6292992 (inpA 2658) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q73 : RootFree 61218229824 (inpA 2658) 7 [] := prove_rootFreeS (target := 9674165312) (ngoal := 51544064512) (m60 := 34359738367) (guard := 32) (binit := 35) (lanes := [(6292992,4)]) (by decide +kernel) (bc t72 ball_nil) (by decide +kernel)
lemma s74 : SubRefuteFrom 61218229824 (inpA 2658) 7 := subRefuteFrom_of_rootFree q73
lemma t75 : SubRefuteFrom 61218229824 (inpA 2915) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s74
lemma t76 : SubRefuteFrom 56922210357 (inpA 2915) 6 := transportA [(34,35),(32,34),(30,35),(23,32),(21,23),(20,23),(19,30),(18,30),(16,34),(15,35),(14,32),(13,30),(5,32),(4,34),(3,32),(2,35),(1,30),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s13
lemma t77 : SubRefuteFrom 7341852 (inpA 2915) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q78 : RootFree 25776096768 (inpA 546) 3 [] := prove_rootFreeS (target := 8592032768) (ngoal := 17184064000) (m60 := 511) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s79 : SubRefuteFrom 25776096768 (inpA 546) 3 := subRefuteFrom_of_rootFree q78
lemma t80 : SubRefuteFrom 25776096768 (inpA 610) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q81 : RootFree 26850100800 (inpA 610) 5 [] := prove_rootFreeS (target := 9665774656) (ngoal := 17184326144) (m60 := 1048575) (guard := 32) (binit := 33) (lanes := [(25776096768,4)]) (by decide +kernel) (bc t80 ball_nil) (by decide +kernel)
lemma s82 : SubRefuteFrom 26850100800 (inpA 610) 5 := subRefuteFrom_of_rootFree q81
lemma t83 : SubRefuteFrom 26850100800 (inpA 2915) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s82
lemma t84 : SubRefuteFrom 60144225792 (inpA 2915) 5 := transportA [(34,35),(33,34),(23,33),(20,23),(11,35),(8,11),(4,34),(3,33),(2,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s53
lemma t85 : SubRefuteFrom 15732480 (inpA 2915) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s61
lemma t86 : SubRefuteFrom 14683648 (inpA 2563) 4 := transportA [(20,23),(8,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q87 : RootFree 14683704 (inpA 2563) 4 [] := prove_rootFreeS (target := 10488872) (ngoal := 4194832) (m60 := 262143) (guard := 32) (binit := 31) (lanes := [(14683648,5)]) (by decide +kernel) (bc t86 ball_nil) (by decide +kernel)
lemma s88 : SubRefuteFrom 14683704 (inpA 2563) 4 := subRefuteFrom_of_rootFree q87
lemma t89 : SubRefuteFrom 14683704 (inpA 2915) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s88
abbrev L90 : List (ℕ × ℕ) := [(64440241980,9),(61218229824,8),(56922210357,7),(7341852,6),(26850100800,6),(60144225792,6),(15732480,6),(14683704,5)]
abbrev I90 : List W := mkInpwA 65514246013 13970181480 L90 (inpA 2915)
abbrev f90 (k : ℕ) (s : St) : Bool := !noptF 65514246013 13970181480 51544064533 0xffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev r90 : List St := (I90.sublists.filter (fun l => reqIn 65514246013 [] l && okRoot 0xffffffffffffffffffffffff 0x820820820820 0x9649249238a1 10 l)).map (fun l => ⟨0, Nat.sub 0x9649249238a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c90 : checkNodeS 65514246013 13970181480 51544064533 0xffffffffffffffffffffffff 0x820820820820 0x9649249238a1 10 L90 = true := by decide +kernel
def o90k : List St := (r90).flatMap (kidsL 65514246013 0xffffffffffffffffffffffff 0x820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o90s_0 : ((o90k).take 11).all (f90 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o90s_1 : ((o90k).drop 11).all (f90 9) = true := by decide +kernel
lemma o90s : (o90k).all (f90 9) = true := all_first (o90k) (f90 9) 11 o90s_0 o90s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o90 : (r90).all (f90 10) = true := expand_refute 65514246013 13970181480 51544064533 0xffffffffffffffffffffffff 0x820820820820 7 (r90) (by decide +kernel) o90s
lemma q90 : RootFree 65514246013 (inpA 2915) 10 [] := prove_rootFreeS c90 (bc t71 (bc t75 (bc t76 (bc t77 (bc t83 (bc t84 (bc t85 (bc t89 ball_nil)))))))) o90
lemma s91 : SubRefuteFrom 65514246013 (inpA 2915) 10 := subRefuteFrom_of_rootFree q90
lemma t92 : SubRefuteFrom 65514246013 (inpA 3047) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s91
lemma t93 : SubRefuteFrom 61218229824 (inpA 2662) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s74
lemma t94 : SubRefuteFrom 61218459648 (inpA 2662) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s27
lemma t95 : SubRefuteFrom 6657600 (inpA 2662) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q96 : RootFree 6391296 (inpA 518) 4 [] := prove_rootFreeS (target := 2098176) (ngoal := 4293120) (m60 := 255) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s97 : SubRefuteFrom 6391296 (inpA 518) 4 := subRefuteFrom_of_rootFree q96
lemma t98 : SubRefuteFrom 6391296 (inpA 2662) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q99 : RootFree 61218463296 (inpA 2662) 9 [] := prove_rootFreeS (target := 9674169408) (ngoal := 51544293888) (m60 := 0xffffffffffffffff) (guard := 8521760) (binit := 9578593) (lanes := [(61218229824,8),(61218459648,8),(6657600,7),(6391296,5)]) (by decide +kernel) (bc t93 (bc t94 (bc t95 (bc t98 ball_nil)))) (by decide +kernel)
lemma s100 : SubRefuteFrom 61218463296 (inpA 2662) 9 := subRefuteFrom_of_rootFree q99
lemma t101 : SubRefuteFrom 61218463296 (inpA 3047) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s100
lemma t102 : SubRefuteFrom 6817434 (inpA 899) 6 := transportA [(18,19),(16,19),(15,16),(10,21),(7,16),(6,12),(4,15),(3,12),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q103 : RootFree 5768598 (inpA 387) 5 [] := prove_rootFreeS (target := 1049858) (ngoal := 4718740) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s104 : SubRefuteFrom 5768598 (inpA 387) 5 := subRefuteFrom_of_rootFree q103
lemma t105 : SubRefuteFrom 5768598 (inpA 899) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s104
lemma t106 : SubRefuteFrom 6292992 (inpA 899) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q107 : RootFree 7866270 (inpA 899) 8 [] := prove_rootFreeS (target := 3147018) (ngoal := 4719252) (m60 := 68719476735) (guard := 133152) (binit := 149665) (lanes := [(6817434,7),(5768598,6),(6292992,4)]) (by decide +kernel) (bc t102 (bc t105 (bc t106 ball_nil))) (by decide +kernel)
lemma s108 : SubRefuteFrom 7866270 (inpA 899) 8 := subRefuteFrom_of_rootFree q107
lemma t109 : SubRefuteFrom 7866270 (inpA 3047) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s108
lemma t110 : SubRefuteFrom 14377014 (inpA 2439) 6 := transportA [(21,23),(15,17),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s13
lemma t111 : SubRefuteFrom 5768598 (inpA 2439) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s104
lemma t112 : SubRefuteFrom 13844532 (inpA 2439) 4 := transportA [(21,23),(15,17),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q113 : RootFree 14380470 (inpA 2439) 8 [] := prove_rootFreeS (target := 9456930) (ngoal := 4923540) (m60 := 0xffffffffffffffff) (guard := 133152) (binit := 145569) (lanes := [(14377014,7),(5768598,6),(13844532,5)]) (by decide +kernel) (bc t110 (bc t111 (bc t112 ball_nil))) (by decide +kernel)
lemma s114 : SubRefuteFrom 14380470 (inpA 2439) 8 := subRefuteFrom_of_rootFree q113
lemma t115 : SubRefuteFrom 14380470 (inpA 3047) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s114
lemma t116 : SubRefuteFrom 8253471 (inpA 3047) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23
lemma t117 : SubRefuteFrom 61218459648 (inpA 3047) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s27
lemma t118 : SubRefuteFrom 56922210357 (inpA 2407) 6 := transportA [(34,35),(32,34),(30,35),(23,32),(21,23),(20,23),(19,30),(18,30),(16,34),(15,35),(14,32),(13,30),(5,32),(4,34),(3,32),(2,35),(1,30),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q119 : RootFree 56922430837 (inpA 2407) 8 [] := prove_rootFreeS (target := 5378170208) (ngoal := 51544260629) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(56922210357,7)]) (by decide +kernel) (bc t118 ball_nil) (by decide +kernel)
lemma s120 : SubRefuteFrom 56922430837 (inpA 2407) 8 := subRefuteFrom_of_rootFree q119
lemma t121 : SubRefuteFrom 56922430837 (inpA 3047) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s120
lemma t122 : SubRefuteFrom 15732480 (inpA 2982) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q123 : RootFree 66588503936 (inpA 2982) 8 [] := prove_rootFreeS (target := 12896455936) (ngoal := 53692048000) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 34) (lanes := [(15732480,6)]) (by decide +kernel) (bc t122 ball_nil) (by decide +kernel)
lemma s124 : SubRefuteFrom 66588503936 (inpA 2982) 8 := subRefuteFrom_of_rootFree q123
lemma t125 : SubRefuteFrom 66588503936 (inpA 3047) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s124
lemma t126 : SubRefuteFrom 5768598 (inpA 455) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q127 : RootFree 6125015 (inpA 455) 7 [] := prove_rootFreeS (target := 1070402) (ngoal := 5054613) (m60 := 0x7fffffffffffffff) (guard := 32) (binit := 33) (lanes := [(5768598,6)]) (by decide +kernel) (bc t126 ball_nil) (by decide +kernel)
lemma s128 : SubRefuteFrom 6125015 (inpA 455) 7 := subRefuteFrom_of_rootFree q127
lemma t129 : SubRefuteFrom 6125015 (inpA 3047) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s128
abbrev L130 : List (ℕ × ℕ) := [(67662508095,12),(16244605,11),(65514246013,11),(61218463296,10),(7866270,9),(14380470,9),(8253471,9),(61218459648,8),(56922430837,9),(66588503936,9),(6125015,8)]
abbrev I130 : List W := mkInpwA 67662512127 13970201962 L130 (inpA 3047)
abbrev f130 (k : ℕ) (s : St) : Bool := !noptF 67662512127 13970201962 53692310165 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 k s.ls s.pz s.ws
abbrev r130 : List St := (I130.sublists.filter (fun l => reqIn 67662512127 [] l && okRoot 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 0x259249649248e28a1 13 l)).map (fun l => ⟨0, Nat.sub 0x259249649248e28a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c130 : checkNodeS 67662512127 13970201962 53692310165 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 0x259249649248e28a1 13 L130 = true := by decide +kernel
def o130k : List St := (r130).flatMap (kidsL 67662512127 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 12)
def o130s_0k : List St := ((o130k).take 1).flatMap (kidsL 67662512127 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130s_0s_0 : ((o130s_0k).take 3).all (f130 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130s_0s_1 : (((o130s_0k).drop 3).take 2).all (f130 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130s_0s_2 : (((o130s_0k).drop 5).take 3).all (f130 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130s_0s_3 : ((o130s_0k).drop 8).all (f130 11) = true := by decide +kernel
lemma o130s_0s : (o130s_0k).all (f130 11) = true := all_first (o130s_0k) (f130 11) 3 o130s_0s_0 (all_next (o130s_0k) (f130 11) 3 2 o130s_0s_1 (all_next (o130s_0k) (f130 11) 5 3 o130s_0s_2 o130s_0s_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130s_0 : ((o130k).take 1).all (f130 12) = true := expand_refute 67662512127 13970201962 53692310165 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 9 ((o130k).take 1) (by decide +kernel) o130s_0s
def o130s_1k : List St := (((o130k).drop 1).take 1).flatMap (kidsL 67662512127 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130s_1s_0 : ((o130s_1k).take 5).all (f130 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130s_1s_1 : ((o130s_1k).drop 5).all (f130 11) = true := by decide +kernel
lemma o130s_1s : (o130s_1k).all (f130 11) = true := all_first (o130s_1k) (f130 11) 5 o130s_1s_0 o130s_1s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130s_1 : (((o130k).drop 1).take 1).all (f130 12) = true := expand_refute 67662512127 13970201962 53692310165 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 9 (((o130k).drop 1).take 1) (by decide +kernel) o130s_1s
def o130s_2k : List St := (((o130k).drop 2).take 1).flatMap (kidsL 67662512127 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130s_2s_0 : ((o130s_2k).take 5).all (f130 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130s_2s_1 : ((o130s_2k).drop 5).all (f130 11) = true := by decide +kernel
lemma o130s_2s : (o130s_2k).all (f130 11) = true := all_first (o130s_2k) (f130 11) 5 o130s_2s_0 o130s_2s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130s_2 : (((o130k).drop 2).take 1).all (f130 12) = true := expand_refute 67662512127 13970201962 53692310165 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 9 (((o130k).drop 2).take 1) (by decide +kernel) o130s_2s
def o130s_3k : List St := (((o130k).drop 3).take 1).flatMap (kidsL 67662512127 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130s_3s_0 : ((o130s_3k).take 5).all (f130 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130s_3s_1 : ((o130s_3k).drop 5).all (f130 11) = true := by decide +kernel
lemma o130s_3s : (o130s_3k).all (f130 11) = true := all_first (o130s_3k) (f130 11) 5 o130s_3s_0 o130s_3s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130s_3 : (((o130k).drop 3).take 1).all (f130 12) = true := expand_refute 67662512127 13970201962 53692310165 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 9 (((o130k).drop 3).take 1) (by decide +kernel) o130s_3s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130s_4 : (((o130k).drop 4).take 2).all (f130 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130s_5 : (((o130k).drop 6).take 2).all (f130 12) = true := by decide +kernel
def o130s_6k : List St := (((o130k).drop 8).take 1).flatMap (kidsL 67662512127 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130s_6s_0 : ((o130s_6k).take 7).all (f130 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130s_6s_1 : ((o130s_6k).drop 7).all (f130 11) = true := by decide +kernel
lemma o130s_6s : (o130s_6k).all (f130 11) = true := all_first (o130s_6k) (f130 11) 7 o130s_6s_0 o130s_6s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130s_6 : (((o130k).drop 8).take 1).all (f130 12) = true := expand_refute 67662512127 13970201962 53692310165 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 9 (((o130k).drop 8).take 1) (by decide +kernel) o130s_6s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130s_7 : ((o130k).drop 9).all (f130 12) = true := by decide +kernel
lemma o130s : (o130k).all (f130 12) = true := all_first (o130k) (f130 12) 1 o130s_0 (all_next (o130k) (f130 12) 1 1 o130s_1 (all_next (o130k) (f130 12) 2 1 o130s_2 (all_next (o130k) (f130 12) 3 1 o130s_3 (all_next (o130k) (f130 12) 4 2 o130s_4 (all_next (o130k) (f130 12) 6 2 o130s_5 (all_next (o130k) (f130 12) 8 1 o130s_6 o130s_7))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130 : (r130).all (f130 13) = true := expand_refute 67662512127 13970201962 53692310165 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 10 (r130) (by decide +kernel) o130s
lemma q130 : RootFree 67662512127 (inpA 3047) 13 [] := prove_rootFreeS c130 (bc t33 (bc t65 (bc t92 (bc t101 (bc t109 (bc t115 (bc t116 (bc t117 (bc t121 (bc t125 (bc t129 ball_nil))))))))))) o130
lemma t131 : SubRefuteFrom 3993615 (inpA 2983) 8 := transportA [(18,22),(14,15),(13,14),(12,13),(10,12),(9,15),(8,14),(7,13),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s108
lemma t132 : SubRefuteFrom 10383399 (inpA 2983) 8 := transportA [(22,23),(21,23),(18,21),(14,17),(13,14),(12,13),(10,12),(9,17),(8,14),(7,13),(4,5),(3,5),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s108
lemma t133 : SubRefuteFrom 41886154791 (inpA 2983) 8 := transportA [(31,35),(30,35),(23,32),(22,31),(21,23),(18,31),(10,30),(9,35),(8,32),(7,31),(4,5),(3,5),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s108
lemma t134 : SubRefuteFrom 2359872 (inpA 2566) 3 := transportA [(18,22),(6,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s35
lemma t135 : SubRefuteFrom 2396160 (inpA 2566) 3 := transportA [(18,22),(12,15),(10,12),(9,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s35
lemma t136 : SubRefuteFrom 8785920 (inpA 2566) 3 := transportA [(22,23),(21,23),(18,21),(12,17),(10,12),(9,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q137 : RootFree 10918464 (inpA 2566) 7 [] := prove_rootFreeS (target := 10491968) (ngoal := 426496) (m60 := 1048575) (guard := 133152) (binit := 145635) (lanes := [(2359872,4),(2396160,4),(8785920,4)]) (by decide +kernel) (bc t134 (bc t135 (bc t136 ball_nil))) (by decide +kernel)
lemma s138 : SubRefuteFrom 10918464 (inpA 2566) 7 := subRefuteFrom_of_rootFree q137
lemma t139 : SubRefuteFrom 10918464 (inpA 2983) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s138
lemma t140 : SubRefuteFrom 44034330624 (inpA 2983) 7 := transportA [(33,35),(21,23),(15,17),(11,33),(9,35),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s138
lemma t141 : SubRefuteFrom 2884299 (inpA 2983) 6 := transportA [(21,22),(19,22),(18,21),(16,19),(15,16),(10,21),(7,16),(6,15),(3,15),(1,12),(0,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s47
lemma t142 : SubRefuteFrom 37590138915 (inpA 2983) 6 := transportA [(31,35),(30,35),(23,31),(22,23),(21,30),(19,35),(18,23),(16,19),(15,31),(12,35),(10,23),(9,35),(6,10),(5,10),(1,9),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q143 : RootFree 50478382063 (inpA 2983) 12 [] := prove_rootFreeS (target := 13970200938) (ngoal := 36508181125) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 0x20820820820) (binit := 0x259649238e3) (lanes := [(3993615,9),(10383399,9),(41886154791,9),(10918464,8),(44034330624,8),(2884299,7),(37590138915,7)]) (by decide +kernel) (bc t131 (bc t132 (bc t133 (bc t139 (bc t140 (bc t141 (bc t142 ball_nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q144 : RootFree 3408704 (inpA 578) 4 [] := prove_rootFreeS (target := 3146048) (ngoal := 262656) (m60 := 255) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s145 : SubRefuteFrom 3408704 (inpA 578) 4 := subRefuteFrom_of_rootFree q144
lemma t146 : SubRefuteFrom 3408704 (inpA 2630) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s145
lemma t147 : SubRefuteFrom 3461120 (inpA 2630) 4 := transportA [(9,15),(8,14),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s145
lemma t148 : SubRefuteFrom 9850880 (inpA 2630) 4 := transportA [(21,23),(9,17),(8,14),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q149 : RootFree 11983680 (inpA 2630) 7 [] := prove_rootFreeS (target := 11557184) (ngoal := 426496) (m60 := 4294967295) (guard := 133152) (binit := 141474) (lanes := [(3408704,5),(3461120,5),(9850880,5)]) (by decide +kernel) (bc t146 (bc t147 (bc t148 ball_nil))) (by decide +kernel)
lemma s150 : SubRefuteFrom 11983680 (inpA 2630) 7 := subRefuteFrom_of_rootFree q149
lemma t151 : SubRefuteFrom 11983680 (inpA 2662) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s150
lemma t152 : SubRefuteFrom 3408704 (inpA 2658) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s145
lemma t153 : SubRefuteFrom 39738146816 (inpA 2658) 4 := transportA [(32,35),(30,32),(23,30),(21,23),(9,35),(8,32),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q154 : RootFree 48330181440 (inpA 2658) 7 [] := prove_rootFreeS (target := 13970180416) (ngoal := 34360001024) (m60 := 134217727) (guard := 2080) (binit := 2210) (lanes := [(3408704,5),(39738146816,5)]) (by decide +kernel) (bc t152 (bc t153 ball_nil)) (by decide +kernel)
lemma s155 : SubRefuteFrom 48330181440 (inpA 2658) 7 := subRefuteFrom_of_rootFree q154
lemma t156 : SubRefuteFrom 48330181440 (inpA 2662) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s155
lemma t157 : SubRefuteFrom 48330362880 (inpA 2662) 7 := transportA [(33,35),(21,23),(15,17),(11,33),(9,35),(8,32),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s150
lemma t158 : SubRefuteFrom 3461120 (inpA 2662) 4 := transportA [(9,15),(8,14),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s145
lemma t159 : SubRefuteFrom 9850880 (inpA 2662) 4 := transportA [(21,23),(9,17),(8,14),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q160 : RootFree 48330365760 (inpA 2662) 9 [] := prove_rootFreeS (target := 13970200896) (ngoal := 34360164864) (m60 := 0x7fffffffffffff) (guard := 545392672) (binit := 613554273) (lanes := [(11983680,8),(48330181440,8),(48330362880,8),(3461120,5),(9850880,5)]) (by decide +kernel) (bc t151 (bc t156 (bc t157 (bc t158 (bc t159 ball_nil))))) (by decide +kernel)
lemma s161 : SubRefuteFrom 48330365760 (inpA 2662) 9 := subRefuteFrom_of_rootFree q160
lemma t162 : SubRefuteFrom 48330365760 (inpA 2791) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s161
lemma t163 : SubRefuteFrom 47256177452 (inpA 2723) 7 := transportA [(23,32),(11,33),(8,21),(6,18),(5,30),(3,18),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s155
lemma t164 : SubRefuteFrom 3146508 (inpA 643) 4 := transportA [(8,21),(6,18),(3,18),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q165 : RootFree 1572870 (inpA 129) 3 [] := prove_rootFreeS (target := 1048578) (ngoal := 524292) (m60 := 15) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s166 : SubRefuteFrom 1572870 (inpA 129) 3 := subRefuteFrom_of_rootFree q165
lemma t167 : SubRefuteFrom 1572870 (inpA 643) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s166
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q168 : RootFree 3670926 (inpA 643) 6 [] := prove_rootFreeS (target := 3145994) (ngoal := 524932) (m60 := 1048575) (guard := 2080) (binit := 2209) (lanes := [(3146508,5),(1572870,4)]) (by decide +kernel) (bc t164 (bc t167 ball_nil)) (by decide +kernel)
lemma s169 : SubRefuteFrom 3670926 (inpA 643) 6 := subRefuteFrom_of_rootFree q168
lemma t170 : SubRefuteFrom 3670926 (inpA 2723) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s169
lemma t171 : SubRefuteFrom 40812150822 (inpA 2723) 6 := transportA [(32,35),(31,32),(23,31),(21,23),(9,35),(8,32),(7,31),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s169
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q172 : RootFree 3670030 (inpA 641) 4 [] := prove_rootFreeS (target := 3145738) (ngoal := 524292) (m60 := 255) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s173 : SubRefuteFrom 3670030 (inpA 641) 4 := subRefuteFrom_of_rootFree q172
lemma t174 : SubRefuteFrom 3670030 (inpA 2723) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s173
lemma t175 : SubRefuteFrom 9961510 (inpA 2723) 4 := transportA [(21,23),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s173
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q176 : RootFree 49404185518 (inpA 2723) 9 [] := prove_rootFreeS (target := 12896438570) (ngoal := 36507746948) (m60 := 0xfffffffffffffff) (guard := 545392672) (binit := 613558433) (lanes := [(47256177452,8),(3670926,7),(40812150822,7),(3670030,5),(9961510,5)]) (by decide +kernel) (bc t163 (bc t170 (bc t171 (bc t174 (bc t175 ball_nil))))) (by decide +kernel)
lemma s177 : SubRefuteFrom 49404185518 (inpA 2723) 9 := subRefuteFrom_of_rootFree q176
lemma t178 : SubRefuteFrom 49404185518 (inpA 2791) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s177
lemma t179 : SubRefuteFrom 3194892 (inpA 581) 4 := transportA [(18,21),(15,18),(14,15),(9,15),(8,21),(6,8),(3,8),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s145
lemma t180 : SubRefuteFrom 3461120 (inpA 581) 4 := transportA [(9,15),(8,14),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q181 : RootFree 3461133 (inpA 581) 6 [] := prove_rootFreeS (target := 3166216) (ngoal := 294917) (m60 := 1048575) (guard := 2080) (binit := 2145) (lanes := [(3194892,5),(3461120,5)]) (by decide +kernel) (bc t179 (bc t180 ball_nil)) (by decide +kernel)
lemma s182 : SubRefuteFrom 3461133 (inpA 581) 6 := subRefuteFrom_of_rootFree q181
lemma t183 : SubRefuteFrom 3461133 (inpA 709) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s182
lemma t184 : SubRefuteFrom 3727374 (inpA 709) 6 := transportA [(9,15),(8,14),(7,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s169
lemma t185 : SubRefuteFrom 3461120 (inpA 709) 4 := transportA [(9,15),(8,14),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s145
lemma t186 : SubRefuteFrom 1572870 (inpA 709) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s166
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q187 : RootFree 3993615 (inpA 709) 8 [] := prove_rootFreeS (target := 3166218) (ngoal := 827397) (m60 := 68719476735) (guard := 8521760) (binit := 9582689) (lanes := [(3461133,7),(3727374,7),(3461120,5),(1572870,4)]) (by decide +kernel) (bc t183 (bc t184 (bc t185 (bc t186 ball_nil)))) (by decide +kernel)
lemma s188 : SubRefuteFrom 3993615 (inpA 709) 8 := subRefuteFrom_of_rootFree q187
lemma t189 : SubRefuteFrom 3993615 (inpA 2791) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s188
lemma t190 : SubRefuteFrom 10383399 (inpA 2791) 8 := transportA [(21,23),(15,17),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s188
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q191 : RootFree 50478382063 (inpA 2791) 12 [1090785345] := prove_rootFreeS (target := 13970200938) (ngoal := 36508181125) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 8521760) (binit := 9320610) (lanes := [(48330365760,10),(49404185518,10),(3993615,9),(10383399,9)]) (by decide +kernel) (bc t162 (bc t178 (bc t189 (bc t190 ball_nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q192 : RootFree 2359872 (inpA 578) 3 [] := prove_rootFreeS (target := 2097216) (ngoal := 262656) (m60 := 15) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s193 : SubRefuteFrom 2359872 (inpA 578) 3 := subRefuteFrom_of_rootFree q192
lemma t194 : SubRefuteFrom 2359872 (inpA 2626) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q195 : RootFree 10750528 (inpA 2626) 4 [] := prove_rootFreeS (target := 10487872) (ngoal := 262656) (m60 := 255) (guard := 32) (binit := 32) (lanes := [(2359872,4)]) (by decide +kernel) (bc t194 ball_nil) (by decide +kernel)
lemma s196 : SubRefuteFrom 10750528 (inpA 2626) 4 := subRefuteFrom_of_rootFree q195
lemma t197 : SubRefuteFrom 10750528 (inpA 2630) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
lemma t198 : SubRefuteFrom 2396160 (inpA 2630) 3 := transportA [(9,15),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
lemma t199 : SubRefuteFrom 8785920 (inpA 2630) 3 := transportA [(21,23),(9,17),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q200 : RootFree 10918464 (inpA 2630) 6 [] := prove_rootFreeS (target := 10491968) (ngoal := 426496) (m60 := 1048575) (guard := 133152) (binit := 141473) (lanes := [(10750528,5),(2396160,4),(8785920,4)]) (by decide +kernel) (bc t197 (bc t198 (bc t199 ball_nil))) (by decide +kernel)
lemma s201 : SubRefuteFrom 10918464 (inpA 2630) 6 := subRefuteFrom_of_rootFree q200
lemma t202 : SubRefuteFrom 10918464 (inpA 2759) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s201
lemma t203 : SubRefuteFrom 2359872 (inpA 707) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q204 : RootFree 2884299 (inpA 707) 5 [] := prove_rootFreeS (target := 2097226) (ngoal := 787073) (m60 := 1048575) (guard := 32) (binit := 33) (lanes := [(2359872,4)]) (by decide +kernel) (bc t203 ball_nil) (by decide +kernel)
lemma s205 : SubRefuteFrom 2884299 (inpA 707) 5 := subRefuteFrom_of_rootFree q204
lemma t206 : SubRefuteFrom 2884299 (inpA 2759) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s205
lemma t207 : SubRefuteFrom 9318435 (inpA 2759) 5 := transportA [(21,23),(9,17),(7,13),(6,12),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q208 : RootFree 11451115 (inpA 2759) 8 [] := prove_rootFreeS (target := 10492010) (ngoal := 959105) (m60 := 0xffffffffffffffff) (guard := 133152) (binit := 141473) (lanes := [(10918464,7),(2884299,6),(9318435,6)]) (by decide +kernel) (bc t202 (bc t206 (bc t207 ball_nil))) (by decide +kernel)
lemma s209 : SubRefuteFrom 11451115 (inpA 2759) 8 := subRefuteFrom_of_rootFree q208
lemma t210 : SubRefuteFrom 11451115 (inpA 3015) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s209
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q211 : RootFree 11714604 (inpA 2821) 4 [] := prove_rootFreeS (target := 11550760) (ngoal := 163844) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s212 : SubRefuteFrom 11714604 (inpA 2821) 4 := subRefuteFrom_of_rootFree q211
lemma t213 : SubRefuteFrom 11714604 (inpA 2823) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q214 : RootFree 11717420 (inpA 2823) 6 [] := prove_rootFreeS (target := 11553064) (ngoal := 164356) (m60 := 4294967295) (guard := 32) (binit := 33) (lanes := [(11714604,5)]) (by decide +kernel) (bc t213 ball_nil) (by decide +kernel)
lemma s215 : SubRefuteFrom 11717420 (inpA 2823) 6 := subRefuteFrom_of_rootFree q214
lemma t216 : SubRefuteFrom 11717420 (inpA 2951) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s215
lemma t217 : SubRefuteFrom 1572870 (inpA 901) 3 := transportA [(20,21),(18,19),(2,9),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q218 : RootFree 3727374 (inpA 901) 5 [] := prove_rootFreeS (target := 3162122) (ngoal := 565252) (m60 := 1048575) (guard := 32) (binit := 33) (lanes := [(1572870,4)]) (by decide +kernel) (bc t217 ball_nil) (by decide +kernel)
lemma s219 : SubRefuteFrom 3727374 (inpA 901) 5 := subRefuteFrom_of_rootFree q218
lemma t220 : SubRefuteFrom 3727374 (inpA 2949) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s219
lemma t221 : SubRefuteFrom 10117158 (inpA 2949) 5 := transportA [(21,23),(15,17),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q222 : RootFree 12247086 (inpA 2949) 6 [] := prove_rootFreeS (target := 11550762) (ngoal := 696324) (m60 := 34359738367) (guard := 2080) (binit := 2080) (lanes := [(3727374,6),(10117158,6)]) (by decide +kernel) (bc t220 (bc t221 ball_nil)) (by decide +kernel)
lemma s223 : SubRefuteFrom 12247086 (inpA 2949) 6 := subRefuteFrom_of_rootFree q222
lemma t224 : SubRefuteFrom 12247086 (inpA 2951) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s223
lemma t225 : SubRefuteFrom 3670926 (inpA 2951) 5 := transportA [(9,15),(8,14),(7,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s219
lemma t226 : SubRefuteFrom 3727374 (inpA 2951) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s219
lemma t227 : SubRefuteFrom 9961510 (inpA 2951) 4 := transportA [(20,21),(18,19),(5,11),(2,9),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
lemma t228 : SubRefuteFrom 11714604 (inpA 2951) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q229 : RootFree 12250030 (inpA 2951) 8 [] := prove_rootFreeS (target := 11553066) (ngoal := 696964) (m60 := 0x7fffffffffffffff) (guard := 34905131040) (binit := 38177220705) (lanes := [(11717420,7),(12247086,7),(3670926,6),(3727374,6),(9961510,5),(11714604,5)]) (by decide +kernel) (bc t216 (bc t224 (bc t225 (bc t226 (bc t227 (bc t228 ball_nil)))))) (by decide +kernel)
lemma s230 : SubRefuteFrom 12250030 (inpA 2951) 8 := subRefuteFrom_of_rootFree q229
lemma t231 : SubRefuteFrom 12250030 (inpA 3015) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s230
lemma t232 : SubRefuteFrom 1835463 (inpA 963) 5 := transportA [(20,21),(18,19),(8,9),(3,8),(2,3),(1,6),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s205
lemma t233 : SubRefuteFrom 2884299 (inpA 963) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s205
lemma t234 : SubRefuteFrom 3408704 (inpA 963) 4 := transportA [(20,23),(8,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
lemma t235 : SubRefuteFrom 3670030 (inpA 963) 4 := transportA [(21,23),(20,23),(18,19),(3,11),(2,9),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q236 : RootFree 3933135 (inpA 963) 7 [] := prove_rootFreeS (target := 3146058) (ngoal := 787077) (m60 := 68719476735) (guard := 8521760) (binit := 9054305) (lanes := [(1835463,6),(2884299,6),(3408704,5),(3670030,5)]) (by decide +kernel) (bc t232 (bc t233 (bc t234 (bc t235 ball_nil)))) (by decide +kernel)
lemma s237 : SubRefuteFrom 3933135 (inpA 963) 7 := subRefuteFrom_of_rootFree q236
lemma t238 : SubRefuteFrom 3933135 (inpA 3011) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s237
lemma t239 : SubRefuteFrom 9961510 (inpA 3011) 4 := transportA [(20,21),(18,19),(5,11),(2,9),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
lemma t240 : SubRefuteFrom 10750528 (inpA 3011) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q241 : RootFree 12323823 (inpA 3011) 8 [] := prove_rootFreeS (target := 11536746) (ngoal := 787077) (m60 := 0x3fffffffffffff) (guard := 133152) (binit := 145632) (lanes := [(3933135,8),(9961510,5),(10750528,5)]) (by decide +kernel) (bc t238 (bc t239 (bc t240 ball_nil))) (by decide +kernel)
lemma s242 : SubRefuteFrom 12323823 (inpA 3011) 8 := subRefuteFrom_of_rootFree q241
lemma t243 : SubRefuteFrom 12323823 (inpA 3015) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
lemma t244 : SubRefuteFrom 3993615 (inpA 3015) 7 := transportA [(9,15),(8,14),(7,13),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s237
lemma t245 : SubRefuteFrom 10383399 (inpA 3015) 7 := transportA [(21,23),(9,17),(8,14),(7,13),(6,12),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s237
lemma t246 : SubRefuteFrom 10918464 (inpA 2886) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s201
lemma t247 : SubRefuteFrom 3408704 (inpA 2886) 4 := transportA [(20,23),(8,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
lemma t248 : SubRefuteFrom 3461120 (inpA 2886) 4 := transportA [(20,23),(14,15),(11,14),(9,15),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
lemma t249 : SubRefuteFrom 9850880 (inpA 2886) 4 := transportA [(21,23),(20,21),(14,17),(11,14),(9,17),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q250 : RootFree 11983680 (inpA 2886) 7 [] := prove_rootFreeS (target := 11557184) (ngoal := 426496) (m60 := 4294967295) (guard := 8521760) (binit := 9054368) (lanes := [(10918464,7),(3408704,5),(3461120,5),(9850880,5)]) (by decide +kernel) (bc t246 (bc t247 (bc t248 (bc t249 ball_nil)))) (by decide +kernel)
lemma s251 : SubRefuteFrom 11983680 (inpA 2886) 7 := subRefuteFrom_of_rootFree q250
lemma t252 : SubRefuteFrom 11983680 (inpA 3015) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s251
lemma t253 : SubRefuteFrom 3408717 (inpA 2883) 5 := transportA [(20,21),(18,19),(9,15),(8,14),(6,13),(3,8),(2,9),(1,6),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s219
lemma t254 : SubRefuteFrom 10750528 (inpA 2883) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q255 : RootFree 11799405 (inpA 2883) 6 [] := prove_rootFreeS (target := 11536744) (ngoal := 262661) (m60 := 4294967295) (guard := 2080) (binit := 2144) (lanes := [(3408717,6),(10750528,5)]) (by decide +kernel) (bc t253 (bc t254 ball_nil)) (by decide +kernel)
lemma s256 : SubRefuteFrom 11799405 (inpA 2883) 6 := subRefuteFrom_of_rootFree q255
lemma t257 : SubRefuteFrom 11799405 (inpA 3015) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s256
lemma t258 : SubRefuteFrom 2884299 (inpA 3015) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s205
lemma t259 : SubRefuteFrom 2928651 (inpA 3015) 5 := transportA [(9,15),(7,13),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s205
lemma t260 : SubRefuteFrom 3408717 (inpA 3015) 5 := transportA [(20,21),(18,19),(9,15),(8,14),(6,13),(3,8),(2,9),(1,6),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s219
lemma t261 : SubRefuteFrom 3461133 (inpA 3015) 5 := transportA [(20,21),(18,19),(12,13),(3,14),(2,15),(1,12),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s219
lemma t262 : SubRefuteFrom 3461120 (inpA 838) 4 := transportA [(20,23),(14,15),(11,14),(9,15),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q263 : RootFree 3461952 (inpA 838) 5 [] := prove_rootFreeS (target := 3166528) (ngoal := 295424) (m60 := 262143) (guard := 32) (binit := 32) (lanes := [(3461120,5)]) (by decide +kernel) (bc t262 ball_nil) (by decide +kernel)
lemma s264 : SubRefuteFrom 3461952 (inpA 838) 5 := subRefuteFrom_of_rootFree q263
lemma t265 : SubRefuteFrom 3461952 (inpA 3015) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s264
lemma t266 : SubRefuteFrom 9318435 (inpA 3015) 5 := transportA [(21,23),(9,17),(7,13),(6,12),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s205
lemma t267 : SubRefuteFrom 9850917 (inpA 3015) 5 := transportA [(21,23),(20,23),(18,19),(15,17),(12,13),(5,14),(3,14),(2,17),(1,12),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s219
lemma t268 : SubRefuteFrom 9850880 (inpA 2374) 4 := transportA [(21,23),(20,21),(14,17),(11,14),(9,17),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q269 : RootFree 9853248 (inpA 2374) 5 [] := prove_rootFreeS (target := 9460032) (ngoal := 393216) (m60 := 16383) (guard := 32) (binit := 32) (lanes := [(9850880,5)]) (by decide +kernel) (bc t268 ball_nil) (by decide +kernel)
lemma s270 : SubRefuteFrom 9853248 (inpA 2374) 5 := subRefuteFrom_of_rootFree q269
lemma t271 : SubRefuteFrom 9853248 (inpA 3015) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q272 : RootFree 12516335 (inpA 3015) 10 [] := prove_rootFreeS (target := 11557226) (ngoal := 959109) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x20820820820820820820820) (binit := 0x249249249249238a28a1861) (lanes := [(11451115,9),(12250030,9),(12323823,9),(3993615,8),(10383399,8),(11983680,8),(11799405,7),(2884299,6),(2928651,6),(3408717,6),(3461133,6),(3461952,6),(9318435,6),(9850917,6),(9853248,6)]) (by decide +kernel) (bc t210 (bc t231 (bc t243 (bc t244 (bc t245 (bc t252 (bc t257 (bc t258 (bc t259 (bc t260 (bc t261 (bc t265 (bc t266 (bc t267 (bc t271 ball_nil))))))))))))))) (by decide +kernel)
lemma s273 : SubRefuteFrom 12516335 (inpA 3015) 10 := subRefuteFrom_of_rootFree q272
lemma t274 : SubRefuteFrom 12516335 (inpA 3047) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s273
lemma t275 : SubRefuteFrom 47256177452 (inpA 2471) 7 := transportA [(32,33),(30,32),(23,33),(20,21),(18,20),(11,32),(9,20),(8,20),(6,8),(5,30),(3,18),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s155
lemma t276 : SubRefuteFrom 3727374 (inpA 2471) 6 := transportA [(20,21),(18,19),(12,13),(3,14),(2,15),(1,13),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s182
lemma t277 : SubRefuteFrom 3194892 (inpA 2341) 4 := transportA [(20,21),(15,18),(9,14),(8,20),(6,14),(3,8),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q278 : RootFree 47256354860 (inpA 2341) 6 [] := prove_rootFreeS (target := 12896452648) (ngoal := 34359902212) (m60 := 4294967295) (guard := 32) (binit := 33) (lanes := [(3194892,5)]) (by decide +kernel) (bc t277 ball_nil) (by decide +kernel)
lemma s279 : SubRefuteFrom 47256354860 (inpA 2341) 6 := subRefuteFrom_of_rootFree q278
lemma t280 : SubRefuteFrom 47256354860 (inpA 2471) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s279
lemma t281 : SubRefuteFrom 42960161280 (inpA 2210) 4 := transportA [(33,35),(21,33),(20,21),(18,35),(9,35),(8,23),(6,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q282 : RootFree 45108169344 (inpA 2210) 5 [] := prove_rootFreeS (target := 8600422400) (ngoal := 36507746944) (m60 := 1048575) (guard := 32) (binit := 32) (lanes := [(42960161280,5)]) (by decide +kernel) (bc t281 ball_nil) (by decide +kernel)
lemma s283 : SubRefuteFrom 45108169344 (inpA 2210) 5 := subRefuteFrom_of_rootFree q282
lemma t284 : SubRefuteFrom 45108169344 (inpA 2471) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s283
lemma t285 : SubRefuteFrom 42960161280 (inpA 2338) 4 := transportA [(33,35),(21,33),(20,21),(18,35),(9,35),(8,23),(6,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q286 : RootFree 47256177408 (inpA 2338) 5 [] := prove_rootFreeS (target := 12896438528) (ngoal := 34359738880) (m60 := 16383) (guard := 32) (binit := 32) (lanes := [(42960161280,5)]) (by decide +kernel) (bc t285 ball_nil) (by decide +kernel)
lemma s287 : SubRefuteFrom 47256177408 (inpA 2338) 5 := subRefuteFrom_of_rootFree q286
lemma t288 : SubRefuteFrom 47256177408 (inpA 2471) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q289 : RootFree 10652160 (inpA 2054) 3 [] := prove_rootFreeS (target := 10487808) (ngoal := 164352) (m60 := 511) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s290 : SubRefuteFrom 10652160 (inpA 2054) 3 := subRefuteFrom_of_rootFree q289
lemma t291 : SubRefuteFrom 10652160 (inpA 2086) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s290
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q292 : RootFree 42960325120 (inpA 2086) 5 [] := prove_rootFreeS (target := 8600422400) (ngoal := 34359902720) (m60 := 65535) (guard := 32) (binit := 33) (lanes := [(10652160,4)]) (by decide +kernel) (bc t291 ball_nil) (by decide +kernel)
lemma s293 : SubRefuteFrom 42960325120 (inpA 2086) 5 := subRefuteFrom_of_rootFree q292
lemma t294 : SubRefuteFrom 42960325120 (inpA 2471) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s293
lemma t295 : SubRefuteFrom 10652160 (inpA 2182) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s290
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q296 : RootFree 11184768 (inpA 2182) 4 [] := prove_rootFreeS (target := 10487808) (ngoal := 696960) (m60 := 262143) (guard := 32) (binit := 32) (lanes := [(10652160,4)]) (by decide +kernel) (bc t295 ball_nil) (by decide +kernel)
lemma s297 : SubRefuteFrom 11184768 (inpA 2182) 4 := subRefuteFrom_of_rootFree q296
lemma t298 : SubRefuteFrom 11184768 (inpA 2471) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q299 : RootFree 49404373934 (inpA 2471) 10 [] := prove_rootFreeS (target := 12896454954) (ngoal := 36507918980) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x20820820820) (binit := 0x259249238e2) (lanes := [(47256177452,8),(3727374,7),(47256354860,7),(45108169344,6),(47256177408,6),(42960325120,6),(11184768,5)]) (by decide +kernel) (bc t275 (bc t276 (bc t280 (bc t284 (bc t288 (bc t294 (bc t298 ball_nil))))))) (by decide +kernel)
lemma t300 : SubRefuteFrom 47256177452 (inpA 935) 7 := transportA [(33,35),(32,33),(30,33),(21,30),(20,23),(18,35),(11,20),(9,32),(8,20),(6,32),(5,30),(3,18),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s155
lemma t301 : SubRefuteFrom 10117158 (inpA 935) 6 := transportA [(21,23),(20,23),(18,19),(15,17),(12,13),(5,14),(3,14),(2,17),(1,13),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s182
lemma t302 : SubRefuteFrom 11717420 (inpA 935) 6 := transportA [(33,35),(21,23),(15,17),(11,35),(9,33),(8,32),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s279
lemma t303 : SubRefuteFrom 45108169344 (inpA 935) 5 := transportA [(21,23),(11,33),(9,35),(7,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s283
lemma t304 : SubRefuteFrom 47256177408 (inpA 935) 5 := transportA [(21,23),(11,33),(9,35),(8,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s287
lemma t305 : SubRefuteFrom 42960325120 (inpA 935) 5 := transportA [(21,23),(15,17),(11,33),(9,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s293
lemma t306 : SubRefuteFrom 45108338688 (inpA 935) 4 := transportA [(33,35),(21,23),(15,17),(11,33),(9,35),(7,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q307 : RootFree 49404373934 (inpA 935) 10 [8726282760] := prove_rootFreeS (target := 12896454954) (ngoal := 36507918980) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x20820820820) (binit := 0x259249238e2) (lanes := [(47256177452,8),(10117158,7),(11717420,7),(45108169344,6),(47256177408,6),(42960325120,6),(45108338688,5)]) (by decide +kernel) (bc t300 (bc t301 (bc t302 (bc t303 (bc t304 (bc t305 (bc t306 ball_nil))))))) (by decide +kernel)
lemma t308 : SubRefuteFrom 12250030 (inpA 2983) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s230
lemma t309 : SubRefuteFrom 3670030 (inpA 2979) 4 := transportA [(21,23),(20,23),(18,19),(3,11),(2,9),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
lemma t310 : SubRefuteFrom 9961510 (inpA 2979) 4 := transportA [(20,21),(18,19),(5,11),(2,9),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q311 : RootFree 45108169344 (inpA 2722) 4 [] := prove_rootFreeS (target := 8600422400) (ngoal := 36507746944) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s312 : SubRefuteFrom 45108169344 (inpA 2722) 4 := subRefuteFrom_of_rootFree q311
lemma t313 : SubRefuteFrom 45108169344 (inpA 2979) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s312
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q314 : RootFree 49404185518 (inpA 2979) 8 [] := prove_rootFreeS (target := 12896438570) (ngoal := 36507746948) (m60 := 0xfffffffffffffff) (guard := 133152) (binit := 145635) (lanes := [(3670030,5),(9961510,5),(45108169344,5)]) (by decide +kernel) (bc t309 (bc t310 (bc t313 ball_nil))) (by decide +kernel)
lemma s315 : SubRefuteFrom 49404185518 (inpA 2979) 8 := subRefuteFrom_of_rootFree q314
lemma t316 : SubRefuteFrom 49404185518 (inpA 2983) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s315
lemma t317 : SubRefuteFrom 49404370990 (inpA 2983) 8 := transportA [(33,35),(21,23),(15,17),(11,33),(9,35),(8,32),(7,31),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s230
lemma t318 : SubRefuteFrom 11717420 (inpA 2983) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s215
lemma t319 : SubRefuteFrom 47256354860 (inpA 2983) 6 := transportA [(33,35),(21,23),(15,17),(11,33),(9,35),(8,32),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s215
lemma t320 : SubRefuteFrom 3727374 (inpA 2983) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s219
lemma t321 : SubRefuteFrom 10117158 (inpA 2983) 5 := transportA [(21,23),(15,17),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q322 : RootFree 47256357632 (inpA 2854) 5 [] := prove_rootFreeS (target := 12896454912) (ngoal := 34359902720) (m60 := 4294967295) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s323 : SubRefuteFrom 47256357632 (inpA 2854) 5 := subRefuteFrom_of_rootFree q322
lemma t324 : SubRefuteFrom 47256357632 (inpA 2983) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s323
lemma t325 : SubRefuteFrom 45108169344 (inpA 2983) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s312
abbrev L326 : List (ℕ × ℕ) := [(12250030,9),(49404185518,9),(49404370990,9),(11717420,7),(47256354860,7),(3727374,6),(10117158,6),(47256357632,6),(45108169344,5)]
abbrev I326 : List W := mkInpwA 49404373934 12896454954 L326 (inpA 2983)
abbrev f326 (k : ℕ) (s : St) : Bool := !noptF 49404373934 12896454954 36507918980 0x7ffffffffffffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev r326 : List St := (I326.sublists.filter (fun l => reqIn 49404373934 [34905131040, 8726282760] l && okRoot 0x7ffffffffffffffffffffffff 0x20820820820820 0x259249238e1861 10 l)).map (fun l => ⟨0, Nat.sub 0x259249238e1861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c326 : checkNodeS 49404373934 12896454954 36507918980 0x7ffffffffffffffffffffffff 0x20820820820820 0x259249238e1861 10 L326 = true := by decide +kernel
def o326_0k : List St := ((r326).take 1).flatMap (kidsL 49404373934 0x7ffffffffffffffffffffffff 0x20820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o326_0s_0 : ((o326_0k).take 19).all (f326 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o326_0s_1 : ((o326_0k).drop 19).all (f326 9) = true := by decide +kernel
lemma o326_0s : (o326_0k).all (f326 9) = true := all_first (o326_0k) (f326 9) 19 o326_0s_0 o326_0s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o326_0 : ((r326).take 1).all (f326 10) = true := expand_refute 49404373934 12896454954 36507918980 0x7ffffffffffffffffffffffff 0x20820820820820 7 ((r326).take 1) (by decide +kernel) o326_0s
def o326_1k : List St := (((r326).drop 1).take 1).flatMap (kidsL 49404373934 0x7ffffffffffffffffffffffff 0x20820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o326_1s_0 : ((o326_1k).take 13).all (f326 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o326_1s_1 : ((o326_1k).drop 13).all (f326 9) = true := by decide +kernel
lemma o326_1s : (o326_1k).all (f326 9) = true := all_first (o326_1k) (f326 9) 13 o326_1s_0 o326_1s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o326_1 : (((r326).drop 1).take 1).all (f326 10) = true := expand_refute 49404373934 12896454954 36507918980 0x7ffffffffffffffffffffffff 0x20820820820820 7 (((r326).drop 1).take 1) (by decide +kernel) o326_1s
def o326_2k : List St := ((r326).drop 2).flatMap (kidsL 49404373934 0x7ffffffffffffffffffffffff 0x20820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o326_2s_0 : ((o326_2k).take 20).all (f326 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o326_2s_1 : (((o326_2k).drop 20).take 8).all (f326 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o326_2s_2 : ((o326_2k).drop 28).all (f326 9) = true := by decide +kernel
lemma o326_2s : (o326_2k).all (f326 9) = true := all_first (o326_2k) (f326 9) 20 o326_2s_0 (all_next (o326_2k) (f326 9) 20 8 o326_2s_1 o326_2s_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o326_2 : ((r326).drop 2).all (f326 10) = true := expand_refute 49404373934 12896454954 36507918980 0x7ffffffffffffffffffffffff 0x20820820820820 7 ((r326).drop 2) (by decide +kernel) o326_2s
lemma o326 : (r326).all (f326 10) = true := all_first (r326) (f326 10) 1 o326_0 (all_next (r326) (f326 10) 1 1 o326_1 o326_2)
lemma q326 : RootFree 49404373934 (inpA 2983) 10 [34905131040, 8726282760] := prove_rootFreeS c326 (bc t308 (bc t316 (bc t317 (bc t318 (bc t319 (bc t320 (bc t321 (bc t324 (bc t325 ball_nil))))))))) o326
lemma q327 : RootFree 49404373934 (inpA 2983) 10 [8726282760] := rootFree_split 34905131040 (by decide +kernel) q307 q326
lemma q328 : RootFree 49404373934 (inpA 2983) 10 [] := rootFree_split 8726282760 (by decide +kernel) q299 q327
lemma s329 : SubRefuteFrom 49404373934 (inpA 2983) 10 := subRefuteFrom_of_rootFree q328
lemma t330 : SubRefuteFrom 49404373934 (inpA 3047) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s329
lemma t331 : SubRefuteFrom 49404185518 (inpA 2787) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q332 : RootFree 50478189551 (inpA 2787) 10 [] := prove_rootFreeS (target := 13970180458) (ngoal := 36508009093) (m60 := 0xffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(49404185518,10)]) (by decide +kernel) (bc t331 ball_nil) (by decide +kernel)
lemma t333 : SubRefuteFrom 42960161280 (inpA 2146) 4 := transportA [(33,35),(21,33),(20,21),(18,35),(9,35),(8,23),(6,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s145
lemma t334 : SubRefuteFrom 44034162688 (inpA 2146) 4 := transportA [(33,35),(30,33),(23,30),(21,23),(20,21),(9,35),(8,33),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s145
lemma t335 : SubRefuteFrom 2359872 (inpA 2146) 3 := transportA [(20,21),(18,19),(2,9),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s166
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q336 : RootFree 44034165312 (inpA 2146) 7 [] := prove_rootFreeS (target := 9674164288) (ngoal := 34360001024) (m60 := 262143) (guard := 133152) (binit := 145570) (lanes := [(42960161280,5),(44034162688,5),(2359872,4)]) (by decide +kernel) (bc t333 (bc t334 (bc t335 ball_nil))) (by decide +kernel)
lemma s337 : SubRefuteFrom 44034165312 (inpA 2146) 7 := subRefuteFrom_of_rootFree q336
lemma t338 : SubRefuteFrom 44034165312 (inpA 2531) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s337
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q339 : RootFree 50478189551 (inpA 2531) 10 [4363141380] := prove_rootFreeS (target := 13970180458) (ngoal := 36508009093) (m60 := 0xffffffffffffffffffffffff) (guard := 32) (binit := 34) (lanes := [(44034165312,8)]) (by decide +kernel) (bc t338 ball_nil) (by decide +kernel)
lemma t340 : SubRefuteFrom 2359872 (inpA 2786) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
lemma t341 : SubRefuteFrom 35442130944 (inpA 2786) 3 := transportA [(30,35),(23,30),(21,23),(9,35),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q342 : RootFree 46182173376 (inpA 2786) 6 [] := prove_rootFreeS (target := 9674164288) (ngoal := 36508009088) (m60 := 68719476735) (guard := 2080) (binit := 2210) (lanes := [(2359872,4),(35442130944,4)]) (by decide +kernel) (bc t340 (bc t341 ball_nil)) (by decide +kernel)
lemma s343 : SubRefuteFrom 46182173376 (inpA 2786) 6 := subRefuteFrom_of_rootFree q342
lemma t344 : SubRefuteFrom 46182173376 (inpA 2787) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s343
lemma t345 : SubRefuteFrom 2884299 (inpA 2787) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s205
lemma t346 : SubRefuteFrom 37590138915 (inpA 2787) 5 := transportA [(31,35),(30,31),(23,30),(21,23),(9,35),(7,31),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s205
lemma t347 : SubRefuteFrom 10750528 (inpA 2787) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
lemma t348 : SubRefuteFrom 2359872 (inpA 610) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q349 : RootFree 9666036288 (inpA 610) 4 [] := prove_rootFreeS (target := 9665773632) (ngoal := 262656) (m60 := 255) (guard := 32) (binit := 32) (lanes := [(2359872,4)]) (by decide +kernel) (bc t348 ball_nil) (by decide +kernel)
lemma s350 : SubRefuteFrom 9666036288 (inpA 610) 4 := subRefuteFrom_of_rootFree q349
lemma t351 : SubRefuteFrom 9666036288 (inpA 2787) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s350
lemma t352 : SubRefuteFrom 35442133056 (inpA 2787) 4 := transportA [(33,35),(21,23),(11,35),(9,35),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s350
lemma t353 : SubRefuteFrom 44034162688 (inpA 2787) 4 := transportA [(33,35),(21,23),(11,33),(9,35),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q354 : RootFree 46182173419 (inpA 2787) 8 [] := prove_rootFreeS (target := 9674164330) (ngoal := 36508009089) (m60 := 0x7fffffffffffffff) (guard := 0x20820820820) (binit := 0x238e38e28a1) (lanes := [(46182173376,7),(2884299,6),(37590138915,6),(10750528,5),(9666036288,5),(35442133056,5),(44034162688,5)]) (by decide +kernel) (bc t344 (bc t345 (bc t346 (bc t347 (bc t351 (bc t352 (bc t353 ball_nil))))))) (by decide +kernel)
lemma s355 : SubRefuteFrom 46182173419 (inpA 2787) 8 := subRefuteFrom_of_rootFree q354
lemma t356 : SubRefuteFrom 46182173419 (inpA 3043) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s355
lemma t357 : SubRefuteFrom 3408717 (inpA 2915) 5 := transportA [(20,21),(18,19),(9,15),(8,14),(6,13),(3,8),(2,9),(1,6),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s219
lemma t358 : SubRefuteFrom 10750528 (inpA 2915) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
lemma t359 : SubRefuteFrom 9666036288 (inpA 2915) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s350
lemma t360 : SubRefuteFrom 39738146816 (inpA 2915) 4 := transportA [(30,35),(23,30),(21,23),(20,30),(11,32),(9,35),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
lemma t361 : SubRefuteFrom 44034162688 (inpA 2915) 4 := transportA [(33,35),(21,23),(11,33),(9,35),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q362 : RootFree 48330181485 (inpA 2915) 8 [] := prove_rootFreeS (target := 13970180456) (ngoal := 34360001029) (m60 := 0x7fffffffffffff) (guard := 545392672) (binit := 596523234) (lanes := [(3408717,6),(10750528,5),(9666036288,5),(39738146816,5),(44034162688,5)]) (by decide +kernel) (bc t357 (bc t358 (bc t359 (bc t360 (bc t361 ball_nil))))) (by decide +kernel)
lemma s363 : SubRefuteFrom 48330181485 (inpA 2915) 8 := subRefuteFrom_of_rootFree q362
lemma t364 : SubRefuteFrom 48330181485 (inpA 3043) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s363
lemma t365 : SubRefuteFrom 49404185518 (inpA 3043) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s315
lemma t366 : SubRefuteFrom 12323823 (inpA 3043) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
lemma t367 : SubRefuteFrom 3933135 (inpA 3043) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s237
lemma t368 : SubRefuteFrom 41886154791 (inpA 3043) 7 := transportA [(32,35),(31,32),(30,31),(23,30),(21,23),(9,35),(8,32),(7,31),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s237
lemma t369 : SubRefuteFrom 11799405 (inpA 3043) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s256
lemma t370 : SubRefuteFrom 46182173376 (inpA 3043) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s343
lemma t371 : SubRefuteFrom 1835463 (inpA 3043) 5 := transportA [(20,21),(18,19),(8,9),(3,8),(2,3),(1,6),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s205
lemma t372 : SubRefuteFrom 2884299 (inpA 3043) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s205
lemma t373 : SubRefuteFrom 7518027783 (inpA 3043) 5 := transportA [(31,32),(30,31),(21,30),(20,30),(18,19),(9,32),(7,31),(6,30),(3,32),(2,3),(1,30),(0,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s205
lemma t374 : SubRefuteFrom 13962052416 (inpA 3043) 5 := transportA [(32,33),(30,32),(23,30),(21,30),(17,33),(14,32),(12,30),(11,33),(9,11),(8,32),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
lemma t375 : SubRefuteFrom 37590138915 (inpA 3043) 5 := transportA [(31,35),(30,31),(23,30),(21,23),(9,35),(7,31),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s205
lemma t376 : SubRefuteFrom 39738146853 (inpA 3043) 5 := transportA [(32,35),(30,35),(23,32),(21,23),(20,23),(19,30),(18,30),(15,35),(14,32),(13,30),(5,32),(3,32),(2,35),(1,30),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s219
lemma t377 : SubRefuteFrom 39738149184 (inpA 3043) 5 := transportA [(17,35),(14,32),(12,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q378 : RootFree 11799360 (inpA 2882) 4 [] := prove_rootFreeS (target := 11536704) (ngoal := 262656) (m60 := 4095) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s379 : SubRefuteFrom 11799360 (inpA 2882) 4 := subRefuteFrom_of_rootFree q378
lemma t380 : SubRefuteFrom 11799360 (inpA 3043) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s379
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q381 : RootFree 50478189551 (inpA 3043) 10 [8726282760, 4363141380] := prove_rootFreeS (target := 13970180458) (ngoal := 36508009093) (m60 := 0xffffffffffffffffffffffff) (guard := 0x820820820820820820820820) (binit := 0x9649249249248e38a2861861) (lanes := [(46182173419,9),(48330181485,9),(49404185518,9),(12323823,9),(3933135,8),(41886154791,8),(11799405,7),(46182173376,7),(1835463,6),(2884299,6),(7518027783,6),(13962052416,6),(37590138915,6),(39738146853,6),(39738149184,6),(11799360,5)]) (by decide +kernel) (bc t356 (bc t364 (bc t365 (bc t366 (bc t367 (bc t368 (bc t369 (bc t370 (bc t371 (bc t372 (bc t373 (bc t374 (bc t375 (bc t376 (bc t377 (bc t380 ball_nil)))))))))))))))) (by decide +kernel)
lemma q382 : RootFree 50478189551 (inpA 3043) 10 [4363141380] := rootFree_split 8726282760 (by decide +kernel) q339 q381
lemma q383 : RootFree 50478189551 (inpA 3043) 10 [] := rootFree_split 4363141380 (by decide +kernel) q332 q382
lemma s384 : SubRefuteFrom 50478189551 (inpA 3043) 10 := subRefuteFrom_of_rootFree q383
lemma t385 : SubRefuteFrom 50478189551 (inpA 3047) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s384
lemma t386 : SubRefuteFrom 50478379055 (inpA 3047) 10 := transportA [(33,35),(21,23),(15,17),(11,33),(9,35),(8,32),(7,31),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s273
lemma t387 : SubRefuteFrom 11717420 (inpA 2631) 7 := transportA [(14,21),(9,17),(8,23),(6,18),(5,18),(3,12),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s150
lemma t388 : SubRefuteFrom 11983680 (inpA 2631) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s150
lemma t389 : SubRefuteFrom 3408717 (inpA 2631) 6 := transportA [(9,15),(8,14),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s182
lemma t390 : SubRefuteFrom 3461133 (inpA 2631) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s182
lemma t391 : SubRefuteFrom 9850917 (inpA 2631) 6 := transportA [(21,23),(15,17),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q392 : RootFree 11983725 (inpA 2631) 9 [] := prove_rootFreeS (target := 11557224) (ngoal := 426501) (m60 := 0xfffffffffffffff) (guard := 545392672) (binit := 579479649) (lanes := [(11717420,8),(11983680,8),(3408717,7),(3461133,7),(9850917,7)]) (by decide +kernel) (bc t387 (bc t388 (bc t389 (bc t390 (bc t391 ball_nil))))) (by decide +kernel)
lemma t393 : SubRefuteFrom 10918464 (inpA 2823) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q394 : RootFree 11983725 (inpA 2823) 9 [4363141380] := prove_rootFreeS (target := 11557224) (ngoal := 426501) (m60 := 0xfffffffffffffff) (guard := 32) (binit := 33) (lanes := [(10918464,8)]) (by decide +kernel) (bc t393 ball_nil) (by decide +kernel)
lemma t395 : SubRefuteFrom 11983680 (inpA 2887) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s251
lemma t396 : SubRefuteFrom 10918464 (inpA 2887) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s201
lemma t397 : SubRefuteFrom 11717420 (inpA 2887) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s215
lemma t398 : SubRefuteFrom 9850917 (inpA 2885) 5 := transportA [(21,23),(20,23),(18,19),(15,17),(12,13),(5,14),(3,14),(2,17),(1,12),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s219
lemma t399 : SubRefuteFrom 2396160 (inpA 2885) 3 := transportA [(9,15),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
lemma t400 : SubRefuteFrom 11714604 (inpA 2885) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q401 : RootFree 11980845 (inpA 2885) 6 [] := prove_rootFreeS (target := 11554856) (ngoal := 425989) (m60 := 34359738367) (guard := 133152) (binit := 137376) (lanes := [(9850917,6),(2396160,4),(11714604,5)]) (by decide +kernel) (bc t398 (bc t399 (bc t400 ball_nil))) (by decide +kernel)
lemma s402 : SubRefuteFrom 11980845 (inpA 2885) 6 := subRefuteFrom_of_rootFree q401
lemma t403 : SubRefuteFrom 11980845 (inpA 2887) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s402
lemma t404 : SubRefuteFrom 2396160 (inpA 582) 3 := transportA [(9,15),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q405 : RootFree 2396736 (inpA 582) 4 [] := prove_rootFreeS (target := 2101312) (ngoal := 295424) (m60 := 511) (guard := 32) (binit := 32) (lanes := [(2396160,4)]) (by decide +kernel) (bc t404 ball_nil) (by decide +kernel)
lemma s406 : SubRefuteFrom 2396736 (inpA 582) 4 := subRefuteFrom_of_rootFree q405
lemma t407 : SubRefuteFrom 2396736 (inpA 2887) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s406
lemma t408 : SubRefuteFrom 3408704 (inpA 2887) 4 := transportA [(20,23),(8,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
lemma t409 : SubRefuteFrom 3461120 (inpA 2887) 4 := transportA [(20,23),(14,15),(11,14),(9,15),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
lemma t410 : SubRefuteFrom 8788032 (inpA 2887) 4 := transportA [(30,33),(23,33),(21,23),(17,30),(12,21),(11,17),(9,17),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s350
lemma t411 : SubRefuteFrom 9850880 (inpA 2887) 4 := transportA [(21,23),(20,21),(14,17),(11,14),(9,17),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
lemma t412 : SubRefuteFrom 10750528 (inpA 2887) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
lemma t413 : SubRefuteFrom 11714604 (inpA 2887) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q414 : RootFree 8785953 (inpA 2117) 3 [] := prove_rootFreeS (target := 8392736) (ngoal := 393217) (m60 := 511) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s415 : SubRefuteFrom 8785953 (inpA 2117) 3 := subRefuteFrom_of_rootFree q414
lemma t416 : SubRefuteFrom 8785953 (inpA 2887) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s415
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q417 : RootFree 10915840 (inpA 2628) 3 [] := prove_rootFreeS (target := 10489856) (ngoal := 425984) (m60 := 511) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s418 : SubRefuteFrom 10915840 (inpA 2628) 3 := subRefuteFrom_of_rootFree q417
lemma t419 : SubRefuteFrom 10915840 (inpA 2887) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s418
abbrev L420 : List (ℕ × ℕ) := [(11983680,8),(10918464,7),(11717420,7),(11980845,7),(2396736,5),(3408704,5),(3461120,5),(8788032,5),(9850880,5),(10750528,5),(11714604,5),(8785953,4),(10915840,4)]
abbrev I420 : List W := mkInpwA 11983725 11557224 L420 (inpA 2887)
abbrev f420 (k : ℕ) (s : St) : Bool := !noptF 11983725 11557224 426501 0xfffffffffffffff 0x20820820820820820820 k s.ls s.pz s.ws
abbrev r420 : List St := (I420.sublists.filter (fun l => reqIn 11983725 [1090785345, 4363141380] l && okRoot 0xfffffffffffffff 0x20820820820820820820 0x259649249249248a28a1 9 l)).map (fun l => ⟨0, Nat.sub 0x259649249249248a28a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c420 : checkNodeS 11983725 11557224 426501 0xfffffffffffffff 0x20820820820820820820 0x259649249249248a28a1 9 L420 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o420_0 : ((r420).take 2).all (f420 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o420_1 : ((r420).drop 2).all (f420 9) = true := by decide +kernel
lemma o420 : (r420).all (f420 9) = true := all_first (r420) (f420 9) 2 o420_0 o420_1
lemma q420 : RootFree 11983725 (inpA 2887) 9 [1090785345, 4363141380] := prove_rootFreeS c420 (bc t395 (bc t396 (bc t397 (bc t403 (bc t407 (bc t408 (bc t409 (bc t410 (bc t411 (bc t412 (bc t413 (bc t416 (bc t419 ball_nil))))))))))))) o420
lemma q421 : RootFree 11983725 (inpA 2887) 9 [4363141380] := rootFree_split 1090785345 (by decide +kernel) q394 q420
lemma q422 : RootFree 11983725 (inpA 2887) 9 [] := rootFree_split 4363141380 (by decide +kernel) q392 q421
lemma s423 : SubRefuteFrom 11983725 (inpA 2887) 9 := subRefuteFrom_of_rootFree q422
lemma t424 : SubRefuteFrom 11983725 (inpA 3047) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s423
lemma t425 : SubRefuteFrom 10918464 (inpA 2662) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s201
lemma t426 : SubRefuteFrom 44034330624 (inpA 2662) 6 := transportA [(33,35),(21,23),(15,17),(11,33),(9,35),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s201
lemma t427 : SubRefuteFrom 10750528 (inpA 2662) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
lemma t428 : SubRefuteFrom 44034162688 (inpA 2662) 4 := transportA [(33,35),(21,23),(11,33),(9,35),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
lemma t429 : SubRefuteFrom 2359872 (inpA 2662) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
lemma t430 : SubRefuteFrom 2396160 (inpA 2662) 3 := transportA [(9,15),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
lemma t431 : SubRefuteFrom 8785920 (inpA 2662) 3 := transportA [(21,23),(9,17),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
lemma t432 : SubRefuteFrom 35442130944 (inpA 2662) 3 := transportA [(30,35),(23,30),(21,23),(9,35),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q433 : RootFree 44034333248 (inpA 2662) 8 [] := prove_rootFreeS (target := 9674168384) (ngoal := 34360164864) (m60 := 34359738367) (guard := 0x820820820820) (binit := 0x9249248e3861) (lanes := [(10918464,7),(44034330624,7),(10750528,5),(44034162688,5),(2359872,4),(2396160,4),(8785920,4),(35442130944,4)]) (by decide +kernel) (bc t425 (bc t426 (bc t427 (bc t428 (bc t429 (bc t430 (bc t431 (bc t432 ball_nil)))))))) (by decide +kernel)
lemma s434 : SubRefuteFrom 44034333248 (inpA 2662) 8 := subRefuteFrom_of_rootFree q433
lemma t435 : SubRefuteFrom 44034333248 (inpA 2790) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s434
lemma t436 : SubRefuteFrom 10918464 (inpA 2758) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q437 : RootFree 11451072 (inpA 2758) 7 [] := prove_rootFreeS (target := 10491968) (ngoal := 959104) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(10918464,7)]) (by decide +kernel) (bc t436 ball_nil) (by decide +kernel)
lemma s438 : SubRefuteFrom 11451072 (inpA 2758) 7 := subRefuteFrom_of_rootFree q437
lemma t439 : SubRefuteFrom 11451072 (inpA 2790) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s438
lemma t440 : SubRefuteFrom 46182346752 (inpA 2790) 7 := transportA [(33,35),(21,23),(15,17),(11,33),(9,35),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s438
lemma t441 : SubRefuteFrom 46182173376 (inpA 2790) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q442 : RootFree 46182349504 (inpA 2790) 9 [] := prove_rootFreeS (target := 9674168384) (ngoal := 36508181120) (m60 := 0x7fffffffffffffff) (guard := 8521760) (binit := 9050208) (lanes := [(44034333248,9),(11451072,8),(46182346752,8),(46182173376,7)]) (by decide +kernel) (bc t435 (bc t439 (bc t440 (bc t441 ball_nil)))) (by decide +kernel)
lemma s443 : SubRefuteFrom 46182349504 (inpA 2790) 9 := subRefuteFrom_of_rootFree q442
lemma t444 : SubRefuteFrom 46182349504 (inpA 3047) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s443
lemma t445 : SubRefuteFrom 48330362925 (inpA 3047) 9 := transportA [(33,35),(21,23),(15,17),(11,33),(9,35),(8,32),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s423
lemma t446 : SubRefuteFrom 11451115 (inpA 3047) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s209
lemma t447 : SubRefuteFrom 46182173419 (inpA 3047) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s355
lemma t448 : SubRefuteFrom 46182346795 (inpA 3047) 8 := transportA [(33,35),(21,23),(15,17),(11,33),(9,35),(7,31),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s209
lemma t449 : SubRefuteFrom 48330181485 (inpA 3047) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s363
lemma t450 : SubRefuteFrom 3933135 (inpA 3047) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s237
lemma t451 : SubRefuteFrom 3993615 (inpA 3047) 7 := transportA [(9,15),(8,14),(7,13),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s237
lemma t452 : SubRefuteFrom 10383399 (inpA 3047) 7 := transportA [(21,23),(9,17),(8,14),(7,13),(6,12),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s237
lemma t453 : SubRefuteFrom 41886154791 (inpA 3047) 7 := transportA [(32,35),(31,32),(30,31),(23,30),(21,23),(9,35),(8,32),(7,31),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s237
lemma t454 : SubRefuteFrom 2884299 (inpA 2755) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s205
lemma t455 : SubRefuteFrom 10750528 (inpA 2755) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q456 : RootFree 11274987 (inpA 2755) 6 [] := prove_rootFreeS (target := 10487914) (ngoal := 787073) (m60 := 34359738367) (guard := 2080) (binit := 2144) (lanes := [(2884299,6),(10750528,5)]) (by decide +kernel) (bc t454 (bc t455 ball_nil)) (by decide +kernel)
lemma s457 : SubRefuteFrom 11274987 (inpA 2755) 6 := subRefuteFrom_of_rootFree q456
lemma t458 : SubRefuteFrom 11274987 (inpA 3047) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s457
lemma t459 : SubRefuteFrom 11799405 (inpA 3047) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s256
lemma t460 : SubRefuteFrom 35442130944 (inpA 2275) 3 := transportA [(30,35),(23,30),(21,23),(9,35),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q461 : RootFree 37590141155 (inpA 2275) 6 [] := prove_rootFreeS (target := 1082132578) (ngoal := 36508008577) (m60 := 68719476735) (guard := 32) (binit := 34) (lanes := [(35442130944,4)]) (by decide +kernel) (bc t460 ball_nil) (by decide +kernel)
lemma s462 : SubRefuteFrom 37590141155 (inpA 2275) 6 := subRefuteFrom_of_rootFree q461
lemma t463 : SubRefuteFrom 37590141155 (inpA 3047) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s462
lemma t464 : SubRefuteFrom 39738146853 (inpA 2403) 5 := transportA [(32,35),(30,35),(23,32),(21,23),(20,23),(19,30),(18,30),(15,35),(14,32),(13,30),(5,32),(3,32),(2,35),(1,30),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q465 : RootFree 39738149221 (inpA 2403) 6 [] := prove_rootFreeS (target := 5378148704) (ngoal := 34360000517) (m60 := 4294967295) (guard := 32) (binit := 32) (lanes := [(39738146853,6)]) (by decide +kernel) (bc t464 ball_nil) (by decide +kernel)
lemma s466 : SubRefuteFrom 39738149221 (inpA 2403) 6 := subRefuteFrom_of_rootFree q465
lemma t467 : SubRefuteFrom 39738149221 (inpA 3047) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s466
lemma t468 : SubRefuteFrom 46182170667 (inpA 3047) 6 := transportA [(33,35),(21,23),(11,33),(9,35),(7,31),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s457
lemma t469 : SubRefuteFrom 48330178605 (inpA 3047) 6 := transportA [(33,35),(21,23),(11,33),(9,35),(8,32),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s256
lemma t470 : SubRefuteFrom 1863687 (inpA 3047) 5 := transportA [(20,21),(18,19),(9,14),(7,13),(6,12),(3,14),(2,3),(1,12),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s205
lemma t471 : SubRefuteFrom 2884299 (inpA 3047) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s205
lemma t472 : SubRefuteFrom 2928651 (inpA 3047) 5 := transportA [(9,15),(7,13),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s205
lemma t473 : SubRefuteFrom 3408717 (inpA 3047) 5 := transportA [(20,21),(18,19),(9,15),(8,14),(6,13),(3,8),(2,9),(1,6),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s219
lemma t474 : SubRefuteFrom 3461133 (inpA 3047) 5 := transportA [(20,21),(18,19),(12,13),(3,14),(2,15),(1,12),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s219
lemma t475 : SubRefuteFrom 3727374 (inpA 3047) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s219
lemma t476 : SubRefuteFrom 9318435 (inpA 3047) 5 := transportA [(21,23),(9,17),(7,13),(6,12),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s205
lemma t477 : SubRefuteFrom 9853248 (inpA 3047) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
lemma t478 : SubRefuteFrom 10117158 (inpA 3047) 5 := transportA [(21,23),(15,17),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s219
lemma t479 : SubRefuteFrom 13962052416 (inpA 3047) 5 := transportA [(32,33),(30,32),(23,30),(21,30),(17,33),(14,32),(12,30),(11,33),(9,11),(8,32),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
abbrev L480 : List (ℕ × ℕ) := [(12516335,11),(49404373934,11),(50478189551,11),(50478379055,11),(11983725,10),(46182349504,10),(48330362925,10),(11451115,9),(46182173419,9),(46182346795,9),(48330181485,9),(3933135,8),(3993615,8),(10383399,8),(41886154791,8),(11274987,7),(11799405,7),(37590141155,7),(39738149221,7),(46182170667,7),(48330178605,7),(1863687,6),(2884299,6),(2928651,6),(3408717,6),(3461133,6),(3727374,6),(9318435,6),(9853248,6),(10117158,6),(13962052416,6)]
abbrev I480 : List W := mkInpwA 50478382063 13970200938 L480 (inpA 3047)
abbrev f480 (k : ℕ) (s : St) : Bool := !noptF 50478382063 13970200938 36508181125 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820 k s.ls s.pz s.ws
abbrev r480 : List St := (I480.sublists.filter (fun l => reqIn 50478382063 [4363141380, 1090785345] l && okRoot 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820 0x269a69a69a69a69a59659659649249238e38e28a2861861 12 l)).map (fun l => ⟨0, Nat.sub 0x269a69a69a69a69a59659659649249238e38e28a2861861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c480 : checkNodeS 50478382063 13970200938 36508181125 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820 0x269a69a69a69a69a59659659649249238e38e28a2861861 12 L480 = true := by decide +kernel
def o480_0k : List St := ((r480).take 1).flatMap (kidsL 50478382063 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_0s_0 : ((o480_0k).take 3).all (f480 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_0s_1 : ((o480_0k).drop 3).all (f480 11) = true := by decide +kernel
lemma o480_0s : (o480_0k).all (f480 11) = true := all_first (o480_0k) (f480 11) 3 o480_0s_0 o480_0s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_0 : ((r480).take 1).all (f480 12) = true := expand_refute 50478382063 13970200938 36508181125 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820 9 ((r480).take 1) (by decide +kernel) o480_0s
def o480_1k : List St := (((r480).drop 1).take 1).flatMap (kidsL 50478382063 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_1s_0 : ((o480_1k).take 5).all (f480 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_1s_1 : ((o480_1k).drop 5).all (f480 11) = true := by decide +kernel
lemma o480_1s : (o480_1k).all (f480 11) = true := all_first (o480_1k) (f480 11) 5 o480_1s_0 o480_1s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_1 : (((r480).drop 1).take 1).all (f480 12) = true := expand_refute 50478382063 13970200938 36508181125 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820 9 (((r480).drop 1).take 1) (by decide +kernel) o480_1s
def o480_2k : List St := (((r480).drop 2).take 1).flatMap (kidsL 50478382063 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_2s_0 : ((o480_2k).take 7).all (f480 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_2s_1 : ((o480_2k).drop 7).all (f480 11) = true := by decide +kernel
lemma o480_2s : (o480_2k).all (f480 11) = true := all_first (o480_2k) (f480 11) 7 o480_2s_0 o480_2s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_2 : (((r480).drop 2).take 1).all (f480 12) = true := expand_refute 50478382063 13970200938 36508181125 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820 9 (((r480).drop 2).take 1) (by decide +kernel) o480_2s
def o480_3k : List St := ((r480).drop 3).flatMap (kidsL 50478382063 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820 11)
def o480_3s_0k : List St := ((o480_3k).take 1).flatMap (kidsL 50478382063 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_3s_0s_0 : ((o480_3s_0k).take 5).all (f480 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_3s_0s_1 : (((o480_3s_0k).drop 5).take 5).all (f480 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_3s_0s_2 : (((o480_3s_0k).drop 10).take 2).all (f480 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_3s_0s_3 : ((o480_3s_0k).drop 12).all (f480 10) = true := by decide +kernel
lemma o480_3s_0s : (o480_3s_0k).all (f480 10) = true := all_first (o480_3s_0k) (f480 10) 5 o480_3s_0s_0 (all_next (o480_3s_0k) (f480 10) 5 5 o480_3s_0s_1 (all_next (o480_3s_0k) (f480 10) 10 2 o480_3s_0s_2 o480_3s_0s_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_3s_0 : ((o480_3k).take 1).all (f480 11) = true := expand_refute 50478382063 13970200938 36508181125 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820 8 ((o480_3k).take 1) (by decide +kernel) o480_3s_0s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_3s_1 : (((o480_3k).drop 1).take 2).all (f480 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_3s_2 : (((o480_3k).drop 3).take 2).all (f480 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_3s_3 : (((o480_3k).drop 5).take 1).all (f480 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_3s_4 : (((o480_3k).drop 6).take 1).all (f480 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_3s_5 : (((o480_3k).drop 7).take 2).all (f480 11) = true := by decide +kernel
def o480_3s_6k : List St := (((o480_3k).drop 9).take 1).flatMap (kidsL 50478382063 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_3s_6s_0 : ((o480_3s_6k).take 9).all (f480 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_3s_6s_1 : ((o480_3s_6k).drop 9).all (f480 10) = true := by decide +kernel
lemma o480_3s_6s : (o480_3s_6k).all (f480 10) = true := all_first (o480_3s_6k) (f480 10) 9 o480_3s_6s_0 o480_3s_6s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_3s_6 : (((o480_3k).drop 9).take 1).all (f480 11) = true := expand_refute 50478382063 13970200938 36508181125 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820 8 (((o480_3k).drop 9).take 1) (by decide +kernel) o480_3s_6s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_3s_7 : (((o480_3k).drop 10).take 2).all (f480 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_3s_8 : (((o480_3k).drop 12).take 3).all (f480 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_3s_9 : (((o480_3k).drop 15).take 1).all (f480 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_3s_10 : (((o480_3k).drop 16).take 3).all (f480 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_3s_11 : ((o480_3k).drop 19).all (f480 11) = true := by decide +kernel
lemma o480_3s : (o480_3k).all (f480 11) = true := all_first (o480_3k) (f480 11) 1 o480_3s_0 (all_next (o480_3k) (f480 11) 1 2 o480_3s_1 (all_next (o480_3k) (f480 11) 3 2 o480_3s_2 (all_next (o480_3k) (f480 11) 5 1 o480_3s_3 (all_next (o480_3k) (f480 11) 6 1 o480_3s_4 (all_next (o480_3k) (f480 11) 7 2 o480_3s_5 (all_next (o480_3k) (f480 11) 9 1 o480_3s_6 (all_next (o480_3k) (f480 11) 10 2 o480_3s_7 (all_next (o480_3k) (f480 11) 12 3 o480_3s_8 (all_next (o480_3k) (f480 11) 15 1 o480_3s_9 (all_next (o480_3k) (f480 11) 16 3 o480_3s_10 o480_3s_11))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o480_3 : ((r480).drop 3).all (f480 12) = true := expand_refute 50478382063 13970200938 36508181125 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820 9 ((r480).drop 3) (by decide +kernel) o480_3s
lemma o480 : (r480).all (f480 12) = true := all_first (r480) (f480 12) 1 o480_0 (all_next (r480) (f480 12) 1 1 o480_1 (all_next (r480) (f480 12) 2 1 o480_2 o480_3))
lemma q480 : RootFree 50478382063 (inpA 3047) 12 [4363141380, 1090785345] := prove_rootFreeS c480 (bc t274 (bc t330 (bc t385 (bc t386 (bc t424 (bc t444 (bc t445 (bc t446 (bc t447 (bc t448 (bc t449 (bc t450 (bc t451 (bc t452 (bc t453 (bc t458 (bc t459 (bc t463 (bc t467 (bc t468 (bc t469 (bc t470 (bc t471 (bc t472 (bc t473 (bc t474 (bc t475 (bc t476 (bc t477 (bc t478 (bc t479 ball_nil))))))))))))))))))))))))))))))) o480
lemma q481 : RootFree 50478382063 (inpA 3047) 12 [1090785345] := rootFree_split 4363141380 (by decide +kernel) q191 q480
lemma q482 : RootFree 50478382063 (inpA 3047) 12 [] := rootFree_split 1090785345 (by decide +kernel) q143 q481
lemma s483 : SubRefuteFrom 50478382063 (inpA 3047) 12 := subRefuteFrom_of_rootFree q482
lemma t484 : SubRefuteFrom 50478382063 (inpA 4071) 12 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q485 : RootFree 67662512127 (inpA 4071) 13 [17452565520] := prove_rootFreeS (target := 13970201962) (ngoal := 53692310165) (m60 := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(50478382063,13)]) (by decide +kernel) (bc t484 ball_nil) (by decide +kernel)
lemma q486 : RootFree 67662512127 (inpA 4071) 13 [] := rootFree_split 17452565520 (by decide +kernel) q130 q485
lemma s487 : SubRefuteFrom 67662512127 (inpA 4071) 13 := subRefuteFrom_of_rootFree q486
lemma t488 : SubRefuteFrom 67662512127 (inpA 4087) 13 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s487
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q489 : RootFree 68719476735 (inpA 4087) 13 [] := prove_rootFreeS (target := 14708399466) (ngoal := 54011077269) (m60 := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 31) (lanes := [(67662512127,14)]) (by decide +kernel) (bc t488 ball_nil) (by decide +kernel)
lemma t490 : SubRefuteFrom 49164 (inpA 2851) 3 := transportA [(18,21),(15,21),(14,18),(6,9),(3,9),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
lemma t491 : SubRefuteFrom 147492 (inpA 2851) 3 := transportA [(18,21),(17,21),(14,18),(6,9),(5,9),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q492 : RootFree 47244823340 (inpA 2851) 7 [] := prove_rootFreeS (target := 12884920616) (ngoal := 34359902724) (m60 := 34359738367) (guard := 2080) (binit := 2275) (lanes := [(49164,4),(147492,4)]) (by decide +kernel) (bc t490 (bc t491 ball_nil)) (by decide +kernel)
lemma s493 : SubRefuteFrom 47244823340 (inpA 2851) 7 := subRefuteFrom_of_rootFree q492
lemma t494 : SubRefuteFrom 47244823340 (inpA 2995) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s493
lemma t495 : SubRefuteFrom 24582 (inpA 913) 3 := transportA [(14,21),(13,18),(2,9),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
lemma t496 : SubRefuteFrom 49164 (inpA 913) 3 := transportA [(18,21),(15,21),(14,18),(6,9),(3,9),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q497 : RootFree 234938382 (inpA 913) 5 [] := prove_rootFreeS (target := 201342986) (ngoal := 33595396) (m60 := 1048575) (guard := 2080) (binit := 2145) (lanes := [(24582,4),(49164,4)]) (by decide +kernel) (bc t495 (bc t496 ball_nil)) (by decide +kernel)
lemma s498 : SubRefuteFrom 234938382 (inpA 913) 5 := subRefuteFrom_of_rootFree q497
lemma t499 : SubRefuteFrom 234938382 (inpA 2995) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s498
lemma t500 : SubRefuteFrom 637689894 (inpA 2995) 5 := transportA [(27,29),(15,17),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s498
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q501 : RootFree 45801971712 (inpA 2736) 3 [] := prove_rootFreeS (target := 9261023232) (ngoal := 36540948480) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s502 : SubRefuteFrom 45801971712 (inpA 2736) 3 := subRefuteFrom_of_rootFree q501
lemma t503 : SubRefuteFrom 45801971712 (inpA 2995) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s502
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q504 : RootFree 50164067246 (inpA 2995) 9 [] := prove_rootFreeS (target := 13623118122) (ngoal := 36540949124) (m60 := 0x7ffffffffffffffffffffffff) (guard := 8521760) (binit := 9844961) (lanes := [(47244823340,8),(234938382,6),(637689894,6),(45801971712,4)]) (by decide +kernel) (bc t494 (bc t499 (bc t500 (bc t503 ball_nil)))) (by decide +kernel)
lemma s505 : SubRefuteFrom 50164067246 (inpA 2995) 9 := subRefuteFrom_of_rootFree q504
lemma t506 : SubRefuteFrom 50164067246 (inpA 3059) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s505
lemma t507 : SubRefuteFrom 44711451200 (inpA 2930) 7 := transportA [(30,32),(27,29),(24,29),(14,27),(12,27),(8,24),(6,24),(5,29),(3,27),(2,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s493
lemma t508 : SubRefuteFrom 218157056 (inpA 2930) 4 := transportA [(26,27),(24,26),(23,24),(21,27),(18,26),(15,26),(14,24),(12,27),(11,26),(9,24),(6,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
lemma t509 : SubRefuteFrom 620908544 (inpA 2930) 4 := transportA [(26,29),(24,26),(23,24),(21,29),(18,26),(17,26),(14,24),(12,29),(11,26),(9,24),(6,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q510 : RootFree 48318569280 (inpA 2914) 4 [] := prove_rootFreeS (target := 13958666560) (ngoal := 34359902720) (m60 := 4294967295) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s511 : SubRefuteFrom 48318569280 (inpA 2914) 4 := subRefuteFrom_of_rootFree q510
lemma t512 : SubRefuteFrom 48318569280 (inpA 2930) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s511
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q513 : RootFree 49073544000 (inpA 2930) 8 [] := prove_rootFreeS (target := 14696864064) (ngoal := 34376679936) (m60 := 0x7fffffffffffff) (guard := 8521760) (binit := 9320672) (lanes := [(44711451200,8),(218157056,5),(620908544,5),(48318569280,5)]) (by decide +kernel) (bc t507 (bc t508 (bc t509 (bc t512 ball_nil)))) (by decide +kernel)
lemma s514 : SubRefuteFrom 49073544000 (inpA 2930) 8 := subRefuteFrom_of_rootFree q513
lemma t515 : SubRefuteFrom 49073544000 (inpA 3059) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s514
lemma t516 : SubRefuteFrom 44023585385 (inpA 3059) 7 := transportA [(30,32),(12,14),(6,8),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s493
lemma t517 : SubRefuteFrom 47244823340 (inpA 3059) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s493
lemma t518 : SubRefuteFrom 12291 (inpA 721) 3 := transportA [(18,21),(13,21),(12,18),(6,9),(1,9),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
lemma t519 : SubRefuteFrom 36873 (inpA 721) 3 := transportA [(18,21),(15,21),(12,18),(6,9),(3,9),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
lemma t520 : SubRefuteFrom 151031808 (inpA 721) 3 := transportA [(21,27),(18,24),(15,24),(12,27),(9,24),(6,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q521 : RootFree 184594443 (inpA 721) 6 [] := prove_rootFreeS (target := 134221834) (ngoal := 50372609) (m60 := 1048575) (guard := 133152) (binit := 141474) (lanes := [(12291,4),(36873,4),(151031808,4)]) (by decide +kernel) (bc t518 (bc t519 (bc t520 ball_nil))) (by decide +kernel)
lemma s522 : SubRefuteFrom 184594443 (inpA 721) 6 := subRefuteFrom_of_rootFree q521
lemma t523 : SubRefuteFrom 184594443 (inpA 3059) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s522
lemma t524 : SubRefuteFrom 218157069 (inpA 3059) 6 := transportA [(24,27),(23,24),(21,26),(18,27),(17,24),(15,27),(14,17),(12,26),(11,26),(9,24),(6,27),(3,11),(2,9),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s201
lemma t525 : SubRefuteFrom 587345955 (inpA 3059) 6 := transportA [(27,29),(15,17),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s522
lemma t526 : SubRefuteFrom 620908581 (inpA 3059) 6 := transportA [(23,29),(21,26),(18,24),(17,24),(15,29),(14,15),(12,26),(11,26),(9,24),(6,29),(5,11),(2,9),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s201
lemma t527 : SubRefuteFrom 151031808 (inpA 2770) 3 := transportA [(21,27),(18,24),(15,24),(12,27),(9,24),(6,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
lemma t528 : SubRefuteFrom 553783296 (inpA 2770) 3 := transportA [(21,29),(18,24),(17,24),(12,29),(9,24),(6,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q529 : RootFree 721599168 (inpA 2770) 6 [] := prove_rootFreeS (target := 671094848) (ngoal := 50504320) (m60 := 34359738367) (guard := 2080) (binit := 2210) (lanes := [(151031808,4),(553783296,4)]) (by decide +kernel) (bc t527 (bc t528 ball_nil)) (by decide +kernel)
lemma s530 : SubRefuteFrom 721599168 (inpA 2770) 6 := subRefuteFrom_of_rootFree q529
lemma t531 : SubRefuteFrom 721599168 (inpA 3059) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s530
lemma t532 : SubRefuteFrom 46892494848 (inpA 3059) 6 := transportA [(33,35),(27,29),(15,17),(11,33),(9,35),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s530
lemma t533 : SubRefuteFrom 158118 (inpA 3059) 5 := transportA [(26,27),(25,27),(17,27),(15,17),(11,26),(8,25),(7,15),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s498
lemma t534 : SubRefuteFrom 234938382 (inpA 3059) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s498
lemma t535 : SubRefuteFrom 637689894 (inpA 3059) 5 := transportA [(27,29),(15,17),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s498
lemma t536 : SubRefuteFrom 15032442894 (inpA 3059) 5 := transportA [(27,33),(26,32),(25,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s498
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q537 : RootFree 51254590447 (inpA 3059) 11 [] := prove_rootFreeS (target := 14696864106) (ngoal := 36557726341) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 0x820820820820820820820) (binit := 0x9659659249249248e38a1) (lanes := [(50164067246,10),(49073544000,9),(44023585385,8),(47244823340,8),(184594443,7),(218157069,7),(587345955,7),(620908581,7),(721599168,7),(46892494848,7),(158118,6),(234938382,6),(637689894,6),(15032442894,6)]) (by decide +kernel) (bc t506 (bc t515 (bc t516 (bc t517 (bc t523 (bc t524 (bc t525 (bc t526 (bc t531 (bc t532 (bc t533 (bc t534 (bc t535 (bc t536 ball_nil)))))))))))))) (by decide +kernel)
lemma s538 : SubRefuteFrom 51254590447 (inpA 3059) 11 := subRefuteFrom_of_rootFree q537
lemma t539 : SubRefuteFrom 51254590447 (inpA 4091) 11 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s538
lemma t540 : SubRefuteFrom 49073544000 (inpA 2931) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s514
lemma t541 : SubRefuteFrom 44023585385 (inpA 2931) 7 := transportA [(30,32),(12,14),(6,8),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s493
lemma t542 : SubRefuteFrom 47244823340 (inpA 2931) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s493
lemma t543 : SubRefuteFrom 218157069 (inpA 2931) 6 := transportA [(24,27),(23,24),(21,26),(18,27),(17,24),(15,27),(14,17),(12,26),(11,26),(9,24),(6,27),(3,11),(2,9),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s201
lemma t544 : SubRefuteFrom 620908581 (inpA 2931) 6 := transportA [(23,29),(21,26),(18,24),(17,24),(15,29),(14,15),(12,26),(11,26),(9,24),(6,29),(5,11),(2,9),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s201
lemma t545 : SubRefuteFrom 170601 (inpA 2931) 5 := transportA [(26,27),(25,26),(17,27),(15,17),(14,26),(13,15),(12,26),(11,25),(9,14),(6,13),(3,5),(2,3),(1,3),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s498
lemma t546 : SubRefuteFrom 183084 (inpA 2931) 5 := transportA [(26,27),(17,27),(15,17),(13,15),(11,26),(9,25),(8,13),(3,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s498
lemma t547 : SubRefuteFrom 44023582761 (inpA 2931) 5 := transportA [(33,35),(30,35),(27,33),(26,30),(25,35),(14,17),(13,17),(12,13),(2,5),(1,5),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s498
lemma t548 : SubRefuteFrom 47244820524 (inpA 2931) 5 := transportA [(33,35),(32,35),(27,33),(26,32),(25,35),(13,17),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s498
lemma t549 : SubRefuteFrom 553783296 (inpA 2131) 3 := transportA [(21,29),(18,24),(17,24),(12,29),(9,24),(6,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q550 : RootFree 553785441 (inpA 2131) 5 [] := prove_rootFreeS (target := 536877152) (ngoal := 16908289) (m60 := 32767) (guard := 32) (binit := 33) (lanes := [(553783296,4)]) (by decide +kernel) (bc t549 ball_nil) (by decide +kernel)
lemma s551 : SubRefuteFrom 553785441 (inpA 2131) 5 := subRefuteFrom_of_rootFree q550
lemma t552 : SubRefuteFrom 553785441 (inpA 2931) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s551
lemma t553 : SubRefuteFrom 147492 (inpA 2323) 3 := transportA [(18,21),(17,21),(14,18),(6,9),(5,9),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q554 : RootFree 604129572 (inpA 2323) 5 [] := prove_rootFreeS (target := 603998496) (ngoal := 131076) (m60 := 4095) (guard := 32) (binit := 33) (lanes := [(147492,4)]) (by decide +kernel) (bc t553 ball_nil) (by decide +kernel)
lemma s555 : SubRefuteFrom 604129572 (inpA 2323) 5 := subRefuteFrom_of_rootFree q554
lemma t556 : SubRefuteFrom 604129572 (inpA 2931) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s555
lemma t557 : SubRefuteFrom 9814708233 (inpA 2931) 5 := transportA [(29,33),(27,33),(17,30),(15,30),(11,33),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s551
lemma t558 : SubRefuteFrom 13086277644 (inpA 2931) 5 := transportA [(29,33),(26,32),(17,26),(15,26),(11,27),(8,26),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s555
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q559 : RootFree 49073544045 (inpA 2931) 10 [] := prove_rootFreeS (target := 14696864104) (ngoal := 34376679941) (m60 := 0x7ffffffffffffffffffffff) (guard := 0x20820820820820820820) (binit := 0x249249249249238e28a1) (lanes := [(49073544000,9),(44023585385,8),(47244823340,8),(218157069,7),(620908581,7),(170601,6),(183084,6),(44023582761,6),(47244820524,6),(553785441,6),(604129572,6),(9814708233,6),(13086277644,6)]) (by decide +kernel) (bc t540 (bc t541 (bc t542 (bc t543 (bc t544 (bc t545 (bc t546 (bc t547 (bc t548 (bc t552 (bc t556 (bc t557 (bc t558 ball_nil))))))))))))) (by decide +kernel)
lemma s560 : SubRefuteFrom 49073544045 (inpA 2931) 10 := subRefuteFrom_of_rootFree q559
lemma t561 : SubRefuteFrom 49073544045 (inpA 3955) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s560
lemma t562 : SubRefuteFrom 486659933 (inpA 3955) 8 := transportA [(23,28),(21,27),(19,26),(18,24),(17,26),(16,17),(15,24),(14,28),(13,28),(12,27),(11,26),(10,11),(9,24),(8,28),(7,28),(6,27),(5,8),(4,5),(3,6),(2,10),(1,10),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s209
lemma t563 : SubRefuteFrom 44711451200 (inpA 3698) 7 := transportA [(30,32),(27,29),(24,29),(14,27),(12,27),(8,24),(6,24),(5,29),(3,27),(2,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s493
lemma t564 : SubRefuteFrom 62159818752 (inpA 3698) 6 := transportA [(34,35),(30,35),(28,34),(27,29),(25,28),(16,30),(15,17),(13,16),(11,33),(9,35),(7,34),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s530
lemma t565 : SubRefuteFrom 419534400 (inpA 3698) 5 := transportA [(27,28),(24,27),(21,24),(19,28),(18,27),(16,28),(15,27),(12,24),(10,24),(9,24),(7,28),(6,27),(3,6),(1,10),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q566 : RootFree 62159822400 (inpA 3698) 8 [] := prove_rootFreeS (target := 10334772288) (ngoal := 51825050112) (m60 := 0xffffffffffffffff) (guard := 133152) (binit := 141408) (lanes := [(44711451200,8),(62159818752,7),(419534400,6)]) (by decide +kernel) (bc t563 (bc t564 (bc t565 ball_nil))) (by decide +kernel)
lemma s567 : SubRefuteFrom 62159822400 (inpA 3698) 8 := subRefuteFrom_of_rootFree q566
lemma t568 : SubRefuteFrom 62159822400 (inpA 3955) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s567
lemma t569 : SubRefuteFrom 64424759100 (inpA 3955) 8 := transportA [(30,32),(27,29),(24,28),(14,29),(12,14),(8,28),(6,8),(5,27),(4,24),(3,12),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s567
lemma t570 : SubRefuteFrom 889409589 (inpA 3955) 7 := transportA [(28,29),(26,29),(24,28),(23,24),(21,26),(19,29),(18,28),(17,28),(16,29),(15,29),(14,24),(13,24),(12,26),(11,26),(9,24),(7,28),(6,29),(5,11),(4,9),(2,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s438
lemma t571 : SubRefuteFrom 604127268 (inpA 3889) 4 := transportA [(30,33),(29,33),(26,30),(18,21),(17,21),(14,18),(6,9),(5,9),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s350
lemma t572 : SubRefuteFrom 12884951052 (inpA 3889) 4 := transportA [(32,33),(30,33),(18,21),(15,21),(14,18),(6,9),(3,9),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s350
lemma t573 : SubRefuteFrom 61069295616 (inpA 3889) 3 := transportA [(31,34),(25,28),(13,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s502
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q574 : RootFree 65431388220 (inpA 3889) 7 [] := prove_rootFreeS (target := 13623115816) (ngoal := 51808272404) (m60 := 0xffffffffffffffff) (guard := 133152) (binit := 145570) (lanes := [(604127268,5),(12884951052,5),(61069295616,4)]) (by decide +kernel) (bc t571 (bc t572 (bc t573 ball_nil))) (by decide +kernel)
lemma s575 : SubRefuteFrom 65431388220 (inpA 3889) 7 := subRefuteFrom_of_rootFree q574
lemma t576 : SubRefuteFrom 65431388220 (inpA 3955) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s575
lemma t577 : SubRefuteFrom 61203517497 (inpA 3955) 6 := transportA [(34,35),(33,35),(29,34),(27,33),(25,35),(24,30),(15,17),(13,16),(11,33),(9,35),(7,34),(6,30),(5,11),(4,9),(3,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s530
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q578 : RootFree 66521915261 (inpA 3955) 11 [] := prove_rootFreeS (target := 14696865128) (ngoal := 51825050133) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 0x20820820820) (binit := 0x248e38a28a0) (lanes := [(49073544045,11),(486659933,9),(62159822400,9),(64424759100,9),(889409589,8),(65431388220,8),(61203517497,7)]) (by decide +kernel) (bc t561 (bc t562 (bc t568 (bc t569 (bc t570 (bc t576 (bc t577 ball_nil))))))) (by decide +kernel)
lemma s579 : SubRefuteFrom 66521915261 (inpA 3955) 11 := subRefuteFrom_of_rootFree q578
lemma t580 : SubRefuteFrom 66521915261 (inpA 4091) 11 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s579
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q581 : RootFree 68719476735 (inpA 4091) 13 [16515072] := prove_rootFreeS (target := 14708399466) (ngoal := 54011077269) (m60 := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 2080) (binit := 2145) (lanes := [(51254590447,12),(66521915261,12)]) (by decide +kernel) (bc t539 (bc t580 ball_nil)) (by decide +kernel)
lemma t582 : SubRefuteFrom 503318430 (inpA 2979) 8 := transportA [(22,28),(21,27),(20,26),(19,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q583 : RootFree 67612184510 (inpA 2979) 10 [] := prove_rootFreeS (target := 13623102762) (ngoal := 53989081748) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(503318430,9)]) (by decide +kernel) (bc t582 ball_nil) (by decide +kernel)
lemma t584 : SubRefuteFrom 32212256670 (inpA 2963) 8 := transportA [(22,34),(21,33),(20,32),(19,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q585 : RootFree 67612184510 (inpA 2963) 10 [1056964608] := prove_rootFreeS (target := 13623102762) (ngoal := 53989081748) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(32212256670,9)]) (by decide +kernel) (bc t584 ball_nil) (by decide +kernel)
lemma t586 : SubRefuteFrom 64424513340 (inpA 2995) 7 := transportA [(17,34),(14,15),(11,32),(10,15),(5,33),(4,14),(2,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s493
lemma t587 : SubRefuteFrom 436209306 (inpA 2995) 6 := transportA [(24,28),(15,28),(13,28),(12,15),(10,15),(9,13),(7,12),(4,9),(1,27),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s522
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q588 : RootFree 56706990132 (inpA 2353) 4 [] := prove_rootFreeS (target := 4898947104) (ngoal := 51808043028) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s589 : SubRefuteFrom 56706990132 (inpA 2353) 4 := subRefuteFrom_of_rootFree q588
lemma t590 : SubRefuteFrom 56706990132 (inpA 2481) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s589
lemma t591 : SubRefuteFrom 54525952050 (inpA 2481) 3 := transportA [(33,34),(27,28),(25,35),(17,28),(13,34),(5,17),(4,15),(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s502
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q592 : RootFree 58888028214 (inpA 2481) 6 [] := prove_rootFreeS (target := 4898947106) (ngoal := 53989081108) (m60 := 34359738367) (guard := 2080) (binit := 2209) (lanes := [(56706990132,5),(54525952050,4)]) (by decide +kernel) (bc t590 (bc t591 ball_nil)) (by decide +kernel)
lemma s593 : SubRefuteFrom 58888028214 (inpA 2481) 6 := subRefuteFrom_of_rootFree q592
lemma t594 : SubRefuteFrom 58888028214 (inpA 2995) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s593
lemma t595 : SubRefuteFrom 369100182 (inpA 2995) 5 := transportA [(26,28),(25,26),(21,25),(19,28),(18,26),(10,25),(9,25),(8,26),(7,25),(6,26),(4,8),(3,8),(1,26),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s205
lemma t596 : SubRefuteFrom 469763868 (inpA 2995) 5 := transportA [(26,27),(25,28),(15,28),(14,15),(13,27),(10,15),(9,14),(8,13),(4,27),(3,27),(2,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s498
lemma t597 : SubRefuteFrom 23622321558 (inpA 2995) 5 := transportA [(32,34),(31,32),(21,31),(19,34),(18,32),(10,31),(9,31),(8,32),(7,31),(6,32),(4,8),(3,8),(1,32),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s205
lemma t598 : SubRefuteFrom 402654720 (inpA 2706) 3 := transportA [(27,28),(21,27),(18,28),(10,27),(6,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q599 : RootFree 973082240 (inpA 2706) 5 [] := prove_rootFreeS (target := 671091712) (ngoal := 301990528) (m60 := 65535) (guard := 32) (binit := 33) (lanes := [(402654720,4)]) (by decide +kernel) (bc t598 ball_nil) (by decide +kernel)
lemma s600 : SubRefuteFrom 973082240 (inpA 2706) 5 := subRefuteFrom_of_rootFree q599
lemma t601 : SubRefuteFrom 973082240 (inpA 2995) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s600
lemma t602 : SubRefuteFrom 1006636800 (inpA 2995) 5 := transportA [(17,28),(14,27),(11,26),(10,27),(5,27),(2,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s555
lemma t603 : SubRefuteFrom 32212256640 (inpA 2995) 5 := transportA [(33,34),(32,33),(29,32),(28,34),(27,33),(25,31),(8,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s600
lemma t604 : SubRefuteFrom 56706990132 (inpA 2995) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s589
lemma t605 : SubRefuteFrom 3640 (inpA 2819) 4 := transportA [(21,30),(11,33),(10,30),(5,21),(4,18),(3,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s350
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q606 : RootFree 3900 (inpA 2819) 4 [] := prove_rootFreeS (target := 3368) (ngoal := 532) (m60 := 32767) (guard := 32) (binit := 31) (lanes := [(3640,5)]) (by decide +kernel) (bc t605 ball_nil) (by decide +kernel)
lemma s607 : SubRefuteFrom 3900 (inpA 2819) 4 := subRefuteFrom_of_rootFree q606
lemma t608 : SubRefuteFrom 3900 (inpA 2995) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s607
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q609 : RootFree 67612184510 (inpA 2995) 10 [67645734912, 1056964608] := prove_rootFreeS (target := 13623102762) (ngoal := 53989081748) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x20820820820820820) (binit := 0x259649249249238e2) (lanes := [(64424513340,8),(436209306,7),(58888028214,7),(369100182,6),(469763868,6),(23622321558,6),(973082240,6),(1006636800,6),(32212256640,6),(56706990132,5),(3900,5)]) (by decide +kernel) (bc t586 (bc t587 (bc t594 (bc t595 (bc t596 (bc t597 (bc t601 (bc t602 (bc t603 (bc t604 (bc t608 ball_nil))))))))))) (by decide +kernel)
lemma q610 : RootFree 67612184510 (inpA 2995) 10 [1056964608] := rootFree_split 67645734912 (by decide +kernel) q585 q609
lemma q611 : RootFree 67612184510 (inpA 2995) 10 [] := rootFree_split 1056964608 (by decide +kernel) q583 q610
lemma s612 : SubRefuteFrom 67612184510 (inpA 2995) 10 := subRefuteFrom_of_rootFree q611
lemma t613 : SubRefuteFrom 67612184510 (inpA 3059) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s612
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q614 : RootFree 68702703615 (inpA 3059) 11 [] := prove_rootFreeS (target := 14696844650) (ngoal := 54005858965) (m60 := 0x7fffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(67612184510,11)]) (by decide +kernel) (bc t613 ball_nil) (by decide +kernel)
lemma t615 : SubRefuteFrom 51254397935 (inpA 4067) 10 := transportA [(23,29),(21,27),(20,26),(19,25),(18,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q616 : RootFree 68702703615 (inpA 4067) 11 [17452565520] := prove_rootFreeS (target := 14696844650) (ngoal := 54005858965) (m60 := 0x7fffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(51254397935,11)]) (by decide +kernel) (bc t615 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q617 : RootFree 7516192775 (inpA 481) 3 [] := prove_rootFreeS (target := 5368709122) (ngoal := 2147483653) (m60 := 511) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s618 : SubRefuteFrom 7516192775 (inpA 481) 3 := subRefuteFrom_of_rootFree q617
lemma t619 : SubRefuteFrom 7516192775 (inpA 497) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s618
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q620 : RootFree 7633633287 (inpA 497) 5 [] := prove_rootFreeS (target := 5435817986) (ngoal := 2197815301) (m60 := 1048575) (guard := 32) (binit := 33) (lanes := [(7516192775,4)]) (by decide +kernel) (bc t619 ball_nil) (by decide +kernel)
lemma s621 : SubRefuteFrom 7633633287 (inpA 497) 5 := subRefuteFrom_of_rootFree q620
lemma t622 : SubRefuteFrom 7633633287 (inpA 2545) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s621
lemma t623 : SubRefuteFrom 38168166435 (inpA 2545) 5 := transportA [(32,35),(26,29),(24,25),(5,35),(2,35),(1,30),(0,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s621
lemma t624 : SubRefuteFrom 39728447525 (inpA 2417) 3 := transportA [(31,35),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s618
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q625 : RootFree 40349204517 (inpA 2417) 5 [] := prove_rootFreeS (target := 5972688928) (ngoal := 34376515589) (m60 := 1048575) (guard := 32) (binit := 33) (lanes := [(39728447525,4)]) (by decide +kernel) (bc t624 ball_nil) (by decide +kernel)
lemma s626 : SubRefuteFrom 40349204517 (inpA 2417) 5 := subRefuteFrom_of_rootFree q625
lemma t627 : SubRefuteFrom 40349204517 (inpA 2545) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s626
lemma t628 : SubRefuteFrom 41439723558 (inpA 2545) 5 := transportA [(30,31),(26,29),(24,25),(5,32),(2,35),(1,31),(0,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s626
lemma t629 : SubRefuteFrom 7516192775 (inpA 2545) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s618
lemma t630 : SubRefuteFrom 37580963875 (inpA 2545) 3 := transportA [(32,35),(5,35),(2,35),(1,30),(0,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s618
lemma t631 : SubRefuteFrom 39728447525 (inpA 2545) 3 := transportA [(31,35),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s618
lemma t632 : SubRefuteFrom 40802189350 (inpA 2545) 3 := transportA [(32,35),(31,35),(30,32),(5,31),(2,35),(1,32),(0,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s618
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q633 : RootFree 42530242599 (inpA 2545) 7 [] := prove_rootFreeS (target := 5972688930) (ngoal := 36557553669) (m60 := 68719476735) (guard := 0x820820820820) (binit := 0x8e38e3861861) (lanes := [(7633633287,6),(38168166435,6),(40349204517,6),(41439723558,6),(7516192775,4),(37580963875,4),(39728447525,4),(40802189350,4)]) (by decide +kernel) (bc t622 (bc t623 (bc t627 (bc t628 (bc t629 (bc t630 (bc t631 (bc t632 ball_nil)))))))) (by decide +kernel)
lemma s634 : SubRefuteFrom 42530242599 (inpA 2545) 7 := subRefuteFrom_of_rootFree q633
lemma t635 : SubRefuteFrom 42530242599 (inpA 2547) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s634
lemma t636 : SubRefuteFrom 117440967 (inpA 2515) 5 := transportA [(8,32),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s621
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q637 : RootFree 654313959 (inpA 2515) 6 [] := prove_rootFreeS (target := 603982178) (ngoal := 50331781) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(117440967,6)]) (by decide +kernel) (bc t636 ball_nil) (by decide +kernel)
lemma s638 : SubRefuteFrom 654313959 (inpA 2515) 6 := subRefuteFrom_of_rootFree q637
lemma t639 : SubRefuteFrom 654313959 (inpA 2547) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s638
lemma t640 : SubRefuteFrom 40349204517 (inpA 2419) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s626
lemma t641 : SubRefuteFrom 39728447525 (inpA 2403) 3 := transportA [(31,35),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s618
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q642 : RootFree 39728449893 (inpA 2403) 4 [] := prove_rootFreeS (target := 5368711520) (ngoal := 34359738373) (m60 := 262143) (guard := 32) (binit := 32) (lanes := [(39728447525,4)]) (by decide +kernel) (bc t641 ball_nil) (by decide +kernel)
lemma s643 : SubRefuteFrom 39728449893 (inpA 2403) 4 := subRefuteFrom_of_rootFree q642
lemma t644 : SubRefuteFrom 39728449893 (inpA 2419) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s643
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q645 : RootFree 40349206885 (inpA 2419) 6 [] := prove_rootFreeS (target := 5972691296) (ngoal := 34376515589) (m60 := 4294967295) (guard := 2080) (binit := 2144) (lanes := [(40349204517,6),(39728449893,5)]) (by decide +kernel) (bc t640 (bc t644 ball_nil)) (by decide +kernel)
lemma s646 : SubRefuteFrom 40349206885 (inpA 2419) 6 := subRefuteFrom_of_rootFree q645
lemma t647 : SubRefuteFrom 40349206885 (inpA 2547) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s646
lemma t648 : SubRefuteFrom 37580966115 (inpA 2531) 5 := transportA [(32,35),(31,32),(30,35),(26,29),(24,26),(11,29),(7,26),(6,24),(5,30),(2,35),(1,2),(0,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s626
lemma t649 : SubRefuteFrom 40802191782 (inpA 2531) 5 := transportA [(30,31),(26,29),(11,29),(8,26),(7,24),(5,32),(2,35),(1,31),(0,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s626
lemma t650 : SubRefuteFrom 39728449893 (inpA 2531) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s643
lemma t651 : SubRefuteFrom 455 (inpA 2531) 3 := transportA [(8,32),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s618
lemma t652 : SubRefuteFrom 7516192775 (inpA 2531) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s618
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q653 : RootFree 41875933671 (inpA 2531) 6 [] := prove_rootFreeS (target := 5368711522) (ngoal := 36507222149) (m60 := 34359738367) (guard := 545392672) (binit := 579475488) (lanes := [(37580966115,6),(40802191782,6),(39728449893,5),(455,4),(7516192775,4)]) (by decide +kernel) (bc t648 (bc t649 (bc t650 (bc t651 (bc t652 ball_nil))))) (by decide +kernel)
lemma s654 : SubRefuteFrom 41875933671 (inpA 2531) 6 := subRefuteFrom_of_rootFree q653
lemma t655 : SubRefuteFrom 41875933671 (inpA 2547) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s654
lemma t656 : SubRefuteFrom 117440967 (inpA 2547) 5 := transportA [(8,32),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s621
lemma t657 : SubRefuteFrom 37580966115 (inpA 2547) 5 := transportA [(32,35),(31,32),(30,35),(26,29),(24,26),(11,29),(7,26),(6,24),(5,30),(2,35),(1,2),(0,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s626
lemma t658 : SubRefuteFrom 40802191782 (inpA 2547) 5 := transportA [(30,31),(26,29),(11,29),(8,26),(7,24),(5,32),(2,35),(1,31),(0,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s626
lemma t659 : SubRefuteFrom 39728449893 (inpA 2547) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s643
lemma t660 : SubRefuteFrom 6442451334 (inpA 2547) 3 := transportA [(8,30),(2,31),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s618
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q661 : RootFree 42530245095 (inpA 2547) 8 [] := prove_rootFreeS (target := 5972691298) (ngoal := 36557553797) (m60 := 0x7fffffffffffffff) (guard := 0x20820820820820) (binit := 0x248e28a2861860) (lanes := [(42530242599,8),(654313959,7),(40349206885,7),(41875933671,7),(117440967,6),(37580966115,6),(40802191782,6),(39728449893,5),(6442451334,4)]) (by decide +kernel) (bc t635 (bc t639 (bc t647 (bc t655 (bc t656 (bc t657 (bc t658 (bc t659 (bc t660 ball_nil))))))))) (by decide +kernel)
lemma s662 : SubRefuteFrom 42530245095 (inpA 2547) 8 := subRefuteFrom_of_rootFree q661
lemma t663 : SubRefuteFrom 42530245095 (inpA 4083) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s662
lemma t664 : SubRefuteFrom 721423083 (inpA 2803) 6 := transportA [(26,27),(24,25),(8,9),(5,11),(3,9),(2,9),(1,6),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s638
lemma t665 : SubRefuteFrom 46892318763 (inpA 2803) 6 := transportA [(33,35),(31,33),(30,31),(29,30),(27,30),(26,29),(24,25),(11,35),(8,33),(7,31),(6,30),(5,33),(3,35),(2,35),(1,30),(0,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s638
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q666 : RootFree 44711283264 (inpA 2674) 5 [] := prove_rootFreeS (target := 10334767168) (ngoal := 34376516096) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s667 : SubRefuteFrom 44711283264 (inpA 2674) 5 := subRefuteFrom_of_rootFree q666
lemma t668 : SubRefuteFrom 44711283264 (inpA 2802) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s667
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q669 : RootFree 11995710144 (inpA 754) 4 [] := prove_rootFreeS (target := 9797894208) (ngoal := 2197815936) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s670 : SubRefuteFrom 11995710144 (inpA 754) 4 := subRefuteFrom_of_rootFree q669
lemma t671 : SubRefuteFrom 11995710144 (inpA 2802) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s670
lemma t672 : SubRefuteFrom 38168168640 (inpA 2802) 4 := transportA [(33,35),(27,29),(11,35),(9,35),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s670
lemma t673 : SubRefuteFrom 45801802368 (inpA 2802) 4 := transportA [(33,35),(30,33),(29,35),(27,33),(25,31),(24,35),(11,33),(9,35),(7,31),(6,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s670
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q674 : RootFree 46892321472 (inpA 2802) 6 [] := prove_rootFreeS (target := 10334767168) (ngoal := 36557554304) (m60 := 68719476735) (guard := 8521760) (binit := 8788064) (lanes := [(44711283264,6),(11995710144,5),(38168168640,5),(45801802368,5)]) (by decide +kernel) (bc t668 (bc t671 (bc t672 (bc t673 ball_nil)))) (by decide +kernel)
lemma s675 : SubRefuteFrom 46892321472 (inpA 2802) 6 := subRefuteFrom_of_rootFree q674
lemma t676 : SubRefuteFrom 46892321472 (inpA 2803) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s675
lemma t677 : SubRefuteFrom 184550091 (inpA 2803) 5 := transportA [(31,32),(30,32),(27,32),(26,27),(24,25),(9,31),(7,30),(6,26),(3,9),(2,9),(1,6),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s621
lemma t678 : SubRefuteFrom 11811160779 (inpA 2803) 5 := transportA [(33,35),(31,32),(29,30),(26,33),(24,31),(9,29),(7,26),(6,24),(5,6),(3,5),(2,9),(1,2),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s626
lemma t679 : SubRefuteFrom 37580966115 (inpA 2803) 5 := transportA [(32,35),(31,32),(30,35),(26,29),(24,26),(11,29),(7,26),(6,24),(5,30),(2,35),(1,2),(0,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s626
lemma t680 : SubRefuteFrom 38168166435 (inpA 2803) 5 := transportA [(32,35),(26,29),(24,25),(5,35),(2,35),(1,30),(0,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s621
lemma t681 : SubRefuteFrom 44023417449 (inpA 2803) 5 := transportA [(30,33),(11,29),(9,24),(6,27),(5,29),(3,27),(0,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s667
lemma t682 : SubRefuteFrom 44711283264 (inpA 2803) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s667
lemma t683 : SubRefuteFrom 687868521 (inpA 2803) 4 := transportA [(29,35),(27,32),(24,30),(9,29),(8,29),(5,6),(3,24),(2,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s643
lemma t684 : SubRefuteFrom 44711280681 (inpA 2803) 4 := transportA [(32,33),(29,33),(11,33),(8,27),(6,24),(5,30),(3,24),(2,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s643
lemma t685 : SubRefuteFrom 45801802368 (inpA 2803) 4 := transportA [(33,35),(30,33),(29,35),(27,33),(25,31),(24,35),(11,33),(9,35),(7,31),(6,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s670
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q686 : RootFree 46892321515 (inpA 2803) 8 [] := prove_rootFreeS (target := 10334767210) (ngoal := 36557554305) (m60 := 0x7fffffffffffffff) (guard := 0x820820820820820820) (binit := 0x8e38e28a28a28a1861) (lanes := [(721423083,7),(46892318763,7),(46892321472,7),(184550091,6),(11811160779,6),(37580966115,6),(38168166435,6),(44023417449,6),(44711283264,6),(687868521,5),(44711280681,5),(45801802368,5)]) (by decide +kernel) (bc t664 (bc t665 (bc t676 (bc t677 (bc t678 (bc t679 (bc t680 (bc t681 (bc t682 (bc t683 (bc t684 (bc t685 ball_nil)))))))))))) (by decide +kernel)
lemma s687 : SubRefuteFrom 46892321515 (inpA 2803) 8 := subRefuteFrom_of_rootFree q686
lemma t688 : SubRefuteFrom 46892321515 (inpA 4083) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s687
lemma t689 : SubRefuteFrom 1006636860 (inpA 3891) 6 := transportA [(28,35),(27,32),(24,28),(10,30),(9,24),(8,29),(6,10),(5,10),(4,6),(3,4),(2,28),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s646
lemma t690 : SubRefuteFrom 65431146240 (inpA 3891) 6 := transportA [(34,35),(33,35),(30,33),(28,32),(27,28),(26,29),(24,35),(11,26),(10,28),(9,34),(8,26),(6,32),(5,10),(2,28),(0,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s646
lemma t691 : SubRefuteFrom 469763868 (inpA 3891) 5 := transportA [(32,35),(29,32),(28,35),(27,32),(24,28),(10,30),(9,29),(8,24),(4,5),(3,4),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s626
lemma t692 : SubRefuteFrom 30064772892 (inpA 3891) 5 := transportA [(34,35),(32,34),(30,33),(29,33),(26,32),(24,34),(10,29),(9,26),(8,24),(4,5),(3,4),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s626
lemma t693 : SubRefuteFrom 47244643116 (inpA 3891) 5 := transportA [(32,33),(30,33),(27,29),(11,27),(9,24),(8,29),(6,24),(5,27),(3,24),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s667
lemma t694 : SubRefuteFrom 60129545784 (inpA 3891) 5 := transportA [(32,34),(30,33),(29,34),(26,33),(24,35),(11,29),(10,26),(9,24),(5,33),(4,35),(3,34),(2,35),(0,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s626
lemma t695 : SubRefuteFrom 61069069824 (inpA 3891) 5 := transportA [(34,35),(33,35),(32,33),(30,35),(28,29),(27,28),(26,29),(24,28),(11,33),(10,35),(9,34),(5,33),(2,35),(0,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s626
lemma t696 : SubRefuteFrom 56706990132 (inpA 3891) 4 := transportA [(33,35),(31,34),(30,32),(29,35),(28,34),(27,35),(26,32),(25,34),(24,32),(9,35),(7,34),(6,32),(5,9),(4,7),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s670
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q697 : RootFree 65431146300 (inpA 3891) 8 [] := prove_rootFreeS (target := 13623102760) (ngoal := 51808043540) (m60 := 0xfffffffffffffff) (guard := 0x820820820820) (binit := 0x8e28a28a2861) (lanes := [(1006636860,7),(65431146240,7),(469763868,6),(30064772892,6),(47244643116,6),(60129545784,6),(61069069824,6),(56706990132,5)]) (by decide +kernel) (bc t689 (bc t690 (bc t691 (bc t692 (bc t693 (bc t694 (bc t695 (bc t696 ball_nil)))))))) (by decide +kernel)
lemma s698 : SubRefuteFrom 65431146300 (inpA 3891) 8 := subRefuteFrom_of_rootFree q697
lemma t699 : SubRefuteFrom 65431146300 (inpA 4083) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s698
lemma t700 : SubRefuteFrom 251659215 (inpA 3027) 7 := transportA [(32,35),(31,35),(30,35),(29,35),(27,35),(9,32),(8,31),(7,30),(6,29),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s634
lemma t701 : SubRefuteFrom 654313959 (inpA 3027) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s638
lemma t702 : SubRefuteFrom 721423083 (inpA 3027) 6 := transportA [(26,27),(24,25),(8,9),(5,11),(3,9),(2,9),(1,6),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s638
lemma t703 : SubRefuteFrom 754977645 (inpA 3027) 6 := transportA [(32,35),(27,35),(9,32),(8,29),(5,6),(3,30),(2,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s646
lemma t704 : SubRefuteFrom 771754926 (inpA 3027) 6 := transportA [(32,35),(29,30),(27,35),(26,27),(25,32),(24,30),(11,24),(9,30),(8,29),(7,24),(6,11),(5,7),(3,6),(2,25),(1,7),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s646
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q705 : RootFree 788532207 (inpA 3027) 8 [] := prove_rootFreeS (target := 738199914) (ngoal := 50332293) (m60 := 0x3fffffffffffff) (guard := 545392672) (binit := 562436192) (lanes := [(251659215,8),(654313959,7),(721423083,7),(754977645,7),(771754926,7)]) (by decide +kernel) (bc t700 (bc t701 (bc t702 (bc t703 (bc t704 ball_nil))))) (by decide +kernel)
lemma s706 : SubRefuteFrom 788532207 (inpA 3027) 8 := subRefuteFrom_of_rootFree q705
lemma t707 : SubRefuteFrom 788532207 (inpA 4083) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s706
lemma t708 : SubRefuteFrom 51254394927 (inpA 4083) 8 := transportA [(33,35),(27,29),(11,33),(9,35),(8,32),(7,31),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s706
lemma t709 : SubRefuteFrom 503318430 (inpA 4083) 7 := transportA [(31,35),(30,31),(29,32),(28,35),(27,32),(24,28),(10,31),(9,30),(8,29),(7,24),(4,5),(3,4),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s634
lemma t710 : SubRefuteFrom 28991031003 (inpA 4083) 7 := transportA [(34,35),(33,34),(32,34),(30,33),(29,33),(26,30),(25,31),(24,34),(10,29),(9,26),(7,25),(6,24),(4,5),(3,4),(2,4),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s634
lemma t711 : SubRefuteFrom 32212256670 (inpA 4083) 7 := transportA [(34,35),(32,34),(31,34),(30,33),(29,33),(26,32),(25,31),(24,34),(10,29),(9,26),(8,25),(7,24),(4,5),(3,4),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s634
lemma t712 : SubRefuteFrom 42530242599 (inpA 4083) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s634
lemma t713 : SubRefuteFrom 469763868 (inpA 1907) 5 := transportA [(32,35),(29,32),(28,35),(27,32),(24,28),(10,30),(9,29),(8,24),(4,5),(3,4),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s626
lemma t714 : SubRefuteFrom 26843547225 (inpA 1907) 5 := transportA [(34,35),(33,34),(32,34),(30,33),(29,33),(26,30),(24,34),(10,29),(9,26),(6,24),(4,5),(3,4),(2,4),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s626
lemma t715 : SubRefuteFrom 27262977600 (inpA 1907) 5 := transportA [(34,35),(32,33),(29,33),(28,29),(27,30),(26,30),(24,34),(10,27),(9,24),(6,28),(5,27),(2,24),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s626
lemma t716 : SubRefuteFrom 30064772892 (inpA 1907) 5 := transportA [(34,35),(32,34),(30,33),(29,33),(26,32),(24,34),(10,29),(9,26),(8,24),(4,5),(3,4),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s626
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q717 : RootFree 31625054045 (inpA 1907) 7 [] := prove_rootFreeS (target := 14159971656) (ngoal := 17465082389) (m60 := 0x7fffffffffffffff) (guard := 8521760) (binit := 8788065) (lanes := [(469763868,6),(26843547225,6),(27262977600,6),(30064772892,6)]) (by decide +kernel) (bc t713 (bc t714 (bc t715 (bc t716 ball_nil)))) (by decide +kernel)
lemma s718 : SubRefuteFrom 31625054045 (inpA 1907) 7 := subRefuteFrom_of_rootFree q717
lemma t719 : SubRefuteFrom 31625054045 (inpA 4083) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s718
lemma t720 : SubRefuteFrom 184550091 (inpA 1747) 5 := transportA [(31,32),(30,32),(27,32),(26,27),(24,25),(9,31),(7,30),(6,26),(3,9),(2,9),(1,6),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s621
lemma t721 : SubRefuteFrom 436209306 (inpA 1747) 5 := transportA [(28,32),(27,31),(26,27),(25,28),(24,25),(10,30),(9,26),(7,24),(4,9),(3,7),(2,9),(1,10),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s621
lemma t722 : SubRefuteFrom 1235 (inpA 1747) 3 := transportA [(10,32),(7,31),(6,30),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s618
lemma t723 : SubRefuteFrom 1625 (inpA 1747) 3 := transportA [(10,32),(9,31),(6,30),(2,4),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s618
lemma t724 : SubRefuteFrom 419432000 (inpA 1747) 3 := transportA [(28,32),(27,31),(24,30),(10,28),(9,27),(6,24),(2,28),(1,27),(0,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s618
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q725 : RootFree 452986587 (inpA 1747) 6 [] := prove_rootFreeS (target := 134218826) (ngoal := 318767761) (m60 := 34359738367) (guard := 545392672) (binit := 579479584) (lanes := [(184550091,6),(436209306,6),(1235,4),(1625,4),(419432000,4)]) (by decide +kernel) (bc t720 (bc t721 (bc t722 (bc t723 (bc t724 ball_nil))))) (by decide +kernel)
lemma s726 : SubRefuteFrom 452986587 (inpA 1747) 6 := subRefuteFrom_of_rootFree q725
lemma t727 : SubRefuteFrom 452986587 (inpA 4083) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s726
lemma t728 : SubRefuteFrom 654313959 (inpA 4083) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s638
lemma t729 : SubRefuteFrom 754977645 (inpA 4083) 6 := transportA [(32,35),(27,35),(9,32),(8,29),(5,6),(3,30),(2,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s646
lemma t730 : SubRefuteFrom 905973174 (inpA 4083) 6 := transportA [(24,28),(6,10),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s638
lemma t731 : SubRefuteFrom 973082298 (inpA 4083) 6 := transportA [(27,28),(26,27),(25,28),(24,25),(9,10),(8,9),(7,9),(6,10),(5,11),(4,9),(3,7),(2,9),(1,10),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s638
lemma t732 : SubRefuteFrom 16357785615 (inpA 4083) 6 := transportA [(32,33),(31,32),(30,31),(29,30),(27,30),(11,33),(8,32),(7,31),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s638
lemma t733 : SubRefuteFrom 27262977600 (inpA 1778) 5 := transportA [(34,35),(32,33),(29,33),(28,29),(27,30),(26,30),(24,34),(10,27),(9,24),(6,28),(5,27),(2,24),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s626
lemma t734 : SubRefuteFrom 11995710144 (inpA 1778) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s670
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q735 : RootFree 20719862976 (inpA 1266) 3 [] := prove_rootFreeS (target := 1073742912) (ngoal := 19646120064) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s736 : SubRefuteFrom 20719862976 (inpA 1266) 3 := subRefuteFrom_of_rootFree q735
lemma t737 : SubRefuteFrom 20719862976 (inpA 1778) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q738 : RootFree 29444015808 (inpA 1778) 6 [] := prove_rootFreeS (target := 9797895232) (ngoal := 19646120576) (m60 := 34359738367) (guard := 133152) (binit := 141408) (lanes := [(27262977600,6),(11995710144,5),(20719862976,4)]) (by decide +kernel) (bc t733 (bc t734 (bc t737 ball_nil))) (by decide +kernel)
lemma s739 : SubRefuteFrom 29444015808 (inpA 1778) 6 := subRefuteFrom_of_rootFree q738
lemma t740 : SubRefuteFrom 29444015808 (inpA 4083) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s739
lemma t741 : SubRefuteFrom 31625054016 (inpA 4083) 6 := transportA [(34,35),(33,34),(32,33),(30,34),(29,30),(28,32),(27,34),(26,30),(11,32),(10,34),(9,28),(8,32),(6,26),(5,10),(2,34),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s646
lemma t742 : SubRefuteFrom 40349206885 (inpA 4083) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s646
lemma t743 : SubRefuteFrom 41875933671 (inpA 4083) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s654
lemma t744 : SubRefuteFrom 46892318763 (inpA 4083) 6 := transportA [(33,35),(31,33),(30,31),(29,30),(27,30),(26,29),(24,25),(11,35),(8,33),(7,31),(6,30),(5,33),(3,35),(2,35),(1,30),(0,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s638
lemma t745 : SubRefuteFrom 46892321472 (inpA 4083) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s675
lemma t746 : SubRefuteFrom 49073356845 (inpA 4083) 6 := transportA [(29,32),(11,33),(8,27),(5,30),(3,6),(2,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s646
lemma t747 : SubRefuteFrom 15032386446 (inpA 2979) 5 := transportA [(33,35),(32,33),(30,31),(29,32),(26,33),(24,31),(9,29),(8,26),(7,24),(5,8),(3,5),(2,9),(1,7),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s626
lemma t748 : SubRefuteFrom 40802191782 (inpA 2979) 5 := transportA [(30,31),(26,29),(11,29),(8,26),(7,24),(5,32),(2,35),(1,31),(0,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s626
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q749 : RootFree 49392126894 (inpA 2979) 6 [] := prove_rootFreeS (target := 12884904234) (ngoal := 36507222660) (m60 := 34359738367) (guard := 2080) (binit := 2080) (lanes := [(15032386446,6),(40802191782,6)]) (by decide +kernel) (bc t747 (bc t748 ball_nil)) (by decide +kernel)
lemma s750 : SubRefuteFrom 49392126894 (inpA 2979) 6 := subRefuteFrom_of_rootFree q749
lemma t751 : SubRefuteFrom 49392126894 (inpA 4083) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s750
lemma t752 : SubRefuteFrom 50163875886 (inpA 4083) 6 := transportA [(33,35),(32,35),(31,35),(30,32),(29,31),(27,33),(26,29),(25,27),(24,35),(11,33),(8,27),(6,33),(5,31),(3,6),(2,25),(1,31),(0,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s646
lemma t753 : SubRefuteFrom 37580966115 (inpA 3299) 5 := transportA [(32,35),(31,32),(30,35),(26,29),(24,26),(11,29),(7,26),(6,24),(5,30),(2,35),(1,2),(0,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s626
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q754 : RootFree 54760836339 (inpA 3299) 6 [] := prove_rootFreeS (target := 1073744994) (ngoal := 53687091345) (m60 := 68719476735) (guard := 32) (binit := 32) (lanes := [(37580966115,6)]) (by decide +kernel) (bc t753 ball_nil) (by decide +kernel)
lemma s755 : SubRefuteFrom 54760836339 (inpA 3299) 6 := subRefuteFrom_of_rootFree q754
lemma t756 : SubRefuteFrom 54760836339 (inpA 4083) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s755
lemma t757 : SubRefuteFrom 61203287673 (inpA 4083) 6 := transportA [(33,34),(32,33),(31,34),(30,31),(9,10),(8,9),(7,9),(6,7),(5,11),(4,9),(3,6),(2,9),(1,10),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s750
lemma t758 : SubRefuteFrom 63250108032 (inpA 4083) 6 := transportA [(30,35),(29,35),(28,34),(27,33),(25,31),(24,35),(6,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s739
lemma t759 : SubRefuteFrom 64424513340 (inpA 4083) 6 := transportA [(32,33),(31,34),(7,10),(5,11),(4,10),(3,8),(2,9),(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s750
lemma t760 : SubRefuteFrom 65431146240 (inpA 4083) 6 := transportA [(34,35),(33,35),(30,33),(28,32),(27,28),(26,29),(24,35),(11,26),(10,28),(9,34),(8,26),(6,32),(5,10),(2,28),(0,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s646
abbrev L761 : List (ℕ × ℕ) := [(42530245095,9),(46892321515,9),(65431146300,9),(788532207,9),(51254394927,9),(503318430,8),(28991031003,8),(32212256670,8),(42530242599,8),(31625054045,8),(452986587,7),(654313959,7),(754977645,7),(905973174,7),(973082298,7),(16357785615,7),(29444015808,7),(31625054016,7),(40349206885,7),(41875933671,7),(46892318763,7),(46892321472,7),(49073356845,7),(49392126894,7),(50163875886,7),(54760836339,7),(61203287673,7),(63250108032,7),(64424513340,7),(65431146240,7)]
abbrev I761 : List W := mkInpwA 68702703615 14696844650 L761 (inpA 4083)
abbrev f761 (k : ℕ) (s : St) : Bool := !noptF 68702703615 14696844650 54005858965 0x7fffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820 k s.ls s.pz s.ws
abbrev r761 : List St := (I761.sublists.filter (fun l => reqIn 68702703615 [1056964608, 17452565520] l && okRoot 0x7fffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820 0x9249249249249249249249249249248e38e38e28a28a2 11 l)).map (fun l => ⟨0, Nat.sub 0x9249249249249249249249249249248e38e38e28a28a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c761 : checkNodeS 68702703615 14696844650 54005858965 0x7fffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820 0x9249249249249249249249249249248e38e38e28a28a2 11 L761 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o761_0 : ((r761).take 3).all (f761 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o761_1 : (((r761).drop 3).take 8).all (f761 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o761_2 : (((r761).drop 11).take 6).all (f761 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o761_3 : (((r761).drop 17).take 2).all (f761 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o761_4 : (((r761).drop 19).take 2).all (f761 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o761_5 : ((r761).drop 21).all (f761 11) = true := by decide +kernel
lemma o761 : (r761).all (f761 11) = true := all_first (r761) (f761 11) 3 o761_0 (all_next (r761) (f761 11) 3 8 o761_1 (all_next (r761) (f761 11) 11 6 o761_2 (all_next (r761) (f761 11) 17 2 o761_3 (all_next (r761) (f761 11) 19 2 o761_4 o761_5))))
lemma q761 : RootFree 68702703615 (inpA 4083) 11 [1056964608, 17452565520] := prove_rootFreeS c761 (bc t663 (bc t688 (bc t699 (bc t707 (bc t708 (bc t709 (bc t710 (bc t711 (bc t712 (bc t719 (bc t727 (bc t728 (bc t729 (bc t730 (bc t731 (bc t732 (bc t740 (bc t741 (bc t742 (bc t743 (bc t744 (bc t745 (bc t746 (bc t751 (bc t752 (bc t756 (bc t757 (bc t758 (bc t759 (bc t760 ball_nil)))))))))))))))))))))))))))))) o761
lemma q762 : RootFree 68702703615 (inpA 4083) 11 [17452565520] := rootFree_split 1056964608 (by decide +kernel) q616 q761
lemma q763 : RootFree 68702703615 (inpA 4083) 11 [] := rootFree_split 17452565520 (by decide +kernel) q614 q762
lemma s764 : SubRefuteFrom 68702703615 (inpA 4083) 11 := subRefuteFrom_of_rootFree q763
lemma t765 : SubRefuteFrom 68702703615 (inpA 4095) 11 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s764
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q766 : RootFree 68719476735 (inpA 4095) 13 [258048, 16515072] := prove_rootFreeS (target := 14708399466) (ngoal := 54011077269) (m60 := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(68702703615,12)]) (by decide +kernel) (bc t765 ball_nil) (by decide +kernel)
lemma q767 : RootFree 68719476735 (inpA 4095) 13 [16515072] := rootFree_split 258048 (by decide +kernel) q581 q766
lemma q768 : RootFree 68719476735 (inpA 4095) 13 [] := rootFree_split 16515072 (by decide +kernel) q489 q767
lemma sTop : SubRefute 68719476735 13 := subRefute_of_all (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) (subRefuteFrom_of_rootFree q768))
lemma main_refute : SubRefute CELL_FULL 13 := sTop

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (14708399466 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (14708399466 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125440__k14_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [2, 15]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [14, 18]⟩, ⟨.or, [0, 19]⟩, ⟨.or, [9, 20]⟩, ⟨.and, [17, 21]⟩, ⟨.or, [15, 21]⟩, ⟨.not, [22]⟩, ⟨.and, [23, 24]⟩], 25⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.V_meta_125440__k14_aux


namespace PEqualNP.Outside.V_meta_125440__k14

open PEqualNP.Outside.V_meta_125440__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem methodDonorExact : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14708399466 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14708399466 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_⟩, fun C hb hrb hr => lower C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel


def methodWitness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [2, 15]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [14, 18]⟩, ⟨.or, [0, 19]⟩, ⟨.or, [9, 20]⟩, ⟨.and, [17, 21]⟩, ⟨.or, [15, 21]⟩, ⟨.not, [22]⟩, ⟨.and, [23, 24]⟩], 25⟩

end PEqualNP.Outside.V_meta_125440__k14

theorem PEqualNP.Outside.V_meta_125440__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14708399466 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14708399466 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  exact PEqualNP.Outside.V_meta_125440__k14.methodDonorExact
