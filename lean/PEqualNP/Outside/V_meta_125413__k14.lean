import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Card
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_125413__k14_aux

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
def TARGET_FULL : ℕ := 12552429840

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
  Nat.ble K 18 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (13 + K)) &&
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
lemma hGOAL_eq : enc (allCells.map (fun p => (12552429840 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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
  Nat.ble K 18 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (13 + K)) &&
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
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 13 + K := by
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
  Nat.ble K 18 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (13 + K))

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

theorem coverByRoots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ∀ l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K → ¬ livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset) :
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
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 13 + K := by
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
  exact hRoots l hl_root zs hzs_le hpor'

theorem boolAndL {a b : Bool} (h : (a && b) = true) : a = true := ((Bool.and_eq_true _ _).mp h).1
theorem boolAndR {a b : Bool} (h : (a && b) = true) : b = true := ((Bool.and_eq_true _ _).mp h).2
theorem boolAnd40 {a b c d : Bool} (h : ((a && b) && (c && d)) = true) : a = true := boolAndL (boolAndL h)
theorem boolAnd41 {a b c d : Bool} (h : ((a && b) && (c && d)) = true) : b = true := boolAndR (boolAndL h)
theorem boolAnd42 {a b c d : Bool} (h : ((a && b) && (c && d)) = true) : c = true := boolAndL (boolAndR h)
theorem boolAnd43 {a b c d : Bool} (h : ((a && b) && (c && d)) = true) : d = true := boolAndR (boolAndR h)

def avList (M : ℕ) (A : List ℕ) : List ℕ :=
  (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)

def checkTransportA (xs : List (ℕ × ℕ)) (M M' : ℕ) (A A' : List ℕ) : Bool :=
  Nat.beq (permGateWord xs M) M' &&
  Nat.beq (permGateWord xs (Nat.land TARGET_FULL M)) (Nat.land TARGET_FULL M') &&
  let L1 := (avList M A).map (permGateWord xs)
  let L2 := avList M' A'
  L1.all (fun x => L2.contains x) && L2.all (fun x => L1.contains x)

theorem mem_avList_iff_mem_avMA {M : ℕ} {A : List ℕ} {x : ℕ} :
    x ∈ avList M A ↔ x ∈ avMA M A := by
  simp only [avList, avMA, List.mem_filter, List.mem_map, Finset.mem_filter, List.mem_toFinset,
    Bool.and_eq_true, Bool.not_eq_true', land_eq]
  have hne : ∀ a b : ℕ, a.beq b = false ↔ a ≠ b := fun a b => by
    constructor
    · intro h he; subst he; simp at h
    · intro h; cases hb : a.beq b
      · rfl
      · exact absurd (Nat.beq_eq.mp hb) h
  simp only [hne]

theorem transportAFast (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hchk : checkTransportA xs M M' A A' = true)
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  unfold checkTransportA at hchk
  simp only [Bool.and_eq_true, Nat.beq_eq, land_eq, List.all_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨hM, hT⟩, h12, h21⟩ := hchk
  apply transportA xs hM hT ?_ h
  ext y
  simp only [Finset.mem_image, ← mem_avList_iff_mem_avMA]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact h12 _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (h21 y hy)
    exact ⟨x, hx, rfl⟩

theorem sublist_eq_of_map_sub {l inpw : List W}
    (hsub : l.Sublist inpw) (hnd : (inpw.map W.tt).Nodup)
    (hcov : ∀ x ∈ inpw, x.tt ∈ l.map W.tt) : l = inpw := by
  have hle : inpw.length ≤ l.length := by
    have hcard : (inpw.map W.tt).toFinset.card ≤ (l.map W.tt).toFinset.card :=
      Finset.card_le_card (fun y hy => List.mem_toFinset.mpr (by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
        exact hcov x hx))
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at hcard
    exact hcard.trans ((List.toFinset_card_le _).trans (by simp))
  exact List.Sublist.eq_of_length hsub (Nat.le_antisymm hsub.length_le hle)

theorem rootFreeComputed {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hOne : (let inpw := mkInpwA M target lanes A
             if okRoot m60 guard binit K inpw then
               !noptF M target ngoal m60 guard K 0 (Nat.sub binit (sumC inpw)) inpw
             else true) = true) :
    RootFree M A K A := by
  have hchkA := checkNodeA_mk (A := A) hchk
  apply prove_rootFree hchkA hL
  rw [List.all_eq_true]
  intro s hs
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
  rw [List.mem_filter, List.mem_sublists, Bool.and_eq_true] at hl
  obtain ⟨hsub, hreq, hok⟩ := hl
  have hnd : ((mkInpwA M target lanes A).map W.tt).Nodup := by
    unfold checkNodeA at hchkA
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchkA
    exact hchkA.1.1.1.2
  have hsubA : ∀ w ∈ mkInpwA M target lanes A, w.tt ∈ A.map (fun x => Nat.land x M) := by
    unfold checkNodeA at hchkA
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hchkA
    exact hchkA.2
  have hreq' : ∀ r ∈ A, Nat.land r M ∈ l.map W.tt := by
    simp only [reqIn, List.all_eq_true, List.contains_iff_mem] at hreq
    exact hreq
  have hcov : ∀ w ∈ mkInpwA M target lanes A, w.tt ∈ l.map W.tt := fun w hw => by
    obtain ⟨r, hr, heq⟩ := List.mem_map.mp (hsubA w hw)
    exact heq ▸ hreq' r hr
  have hleq : l = mkInpwA M target lanes A := sublist_eq_of_map_sub hsub hnd hcov
  subst hleq
  simpa [hok] using hOne

theorem prove_rootFreeExact {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {input : List W}
    (hchkA : checkNodeA M target ngoal m60 guard binit K lanes input A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hOne : (let inpw := input
             if okRoot m60 guard binit K inpw then
               !noptF M target ngoal m60 guard K 0 (Nat.sub binit (sumC inpw)) inpw
             else true) = true) :
    RootFree M A K A := by
  apply prove_rootFree hchkA hL
  rw [List.all_eq_true]
  intro s hs
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
  rw [List.mem_filter, List.mem_sublists, Bool.and_eq_true] at hl
  obtain ⟨hsub, hreq, hok⟩ := hl
  have hnd : ((input).map W.tt).Nodup := by
    unfold checkNodeA at hchkA
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchkA
    exact hchkA.1.1.1.2
  have hsubA : ∀ w ∈ input, w.tt ∈ A.map (fun x => Nat.land x M) := by
    unfold checkNodeA at hchkA
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hchkA
    exact hchkA.2
  have hreq' : ∀ r ∈ A, Nat.land r M ∈ l.map W.tt := by
    simp only [reqIn, List.all_eq_true, List.contains_iff_mem] at hreq
    exact hreq
  have hcov : ∀ w ∈ input, w.tt ∈ l.map W.tt := fun w hw => by
    obtain ⟨r, hr, heq⟩ := List.mem_map.mp (hsubA w hw)
    exact heq ▸ hreq' r hr
  have hleq : l = input := sublist_eq_of_map_sub hsub hnd hcov
  subst hleq
  simpa [hok] using hOne

theorem noptF_step1 (cell target ngoal m60 guard k : ℕ) (st0 : St)
    (h1 : !isGoalW target st0.ws = true)
    (h2 : (kidsL cell m60 guard (k + 2) st0).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    !noptF cell target ngoal m60 guard (k + 3) st0.ls st0.pz st0.ws = true := by
  have h := expand_refute cell target ngoal m60 guard k [st0] (by simpa using h1) (by simpa using h2)
  simpa using h

theorem prove_rootFreeExactStep1 {M target ngoal m60 guard binit k : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {input : List W}
    (hchk : checkNodeA M target ngoal m60 guard binit (k + 3) lanes input A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (h1 : !isGoalW target (input) = true)
    (h2 : (kidsL M m60 guard (k + 2) ⟨0, Nat.sub binit (sumC (input)), input⟩).all
      (fun s => !noptF M target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    RootFree M A (k + 3) A := by
  apply prove_rootFreeExact hchk hL
  dsimp only
  split_ifs
  · exact noptF_step1 M target ngoal m60 guard k _ h1 h2
  · rfl

theorem subRefuteFrom_le {M k1 k2 : ℕ} {A : List ℕ} (hle : k1 ≤ k2) (h : SubRefuteFrom M A k2) : SubRefuteFrom M A k1 :=
  fun hb => h (build_mono hb hle)

theorem subRefuteFrom_av {M k : ℕ} {A A' : List ℕ}
    (h : (avList M A).all (fun x => (avList M A').contains x) = true)
    (hsub : SubRefuteFrom M A' k) : SubRefuteFrom M A k := by
  intro hb; apply hsub; refine build_subset hb ?_
  intro x hx; rw [← mem_avList_iff_mem_avMA] at hx ⊢
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h x hx)

inductive LaneProofs : List (ℕ × ℕ) → List (List ℕ) → Prop
  | nil : LaneProofs [] []
  | cons {M lb : ℕ} {A' : List ℕ} {ls : List (ℕ × ℕ)} {As : List (List ℕ)}
      (h : SubRefuteFrom M A' (lb - 1)) (hr : LaneProofs ls As) : LaneProofs ((M, lb) :: ls) (A' :: As)

def checkLanesAv (A : List ℕ) : List (ℕ × ℕ) → List (List ℕ) → Bool
  | [], [] => true
  | (M, _) :: ls, A' :: As => (avList M A).all (fun x => (avList M A').contains x) && checkLanesAv A ls As
  | _, _ => false

theorem ball_of_lp {A : List ℕ} {ls : List (ℕ × ℕ)} {As : List (List ℕ)}
    (hp : LaneProofs ls As) (hc : checkLanesAv A ls As = true) :
    ∀ p ∈ ls, SubRefuteFrom p.1 A (p.2 - 1) := by
  induction hp with
  | nil => exact ball_nil
  | cons h hr ih =>
    simp only [checkLanesAv, Bool.and_eq_true] at hc
    exact ball_cons (subRefuteFrom_av hc.1 h) (ih hc.2)

theorem prove_submat1 {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {As : List (List ℕ)}
    (hp : LaneProofs lanes As)
    (hall : (checkNodeS M target ngoal m60 guard binit K lanes && checkLanesAv A lanes As &&
      (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
        (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
        (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws)) = true) :
    SubRefuteFrom M A K :=
  prove_submatAS (boolAndL (boolAndL hall)) (ball_of_lp hp (boolAndR (boolAndL hall))) (boolAndR hall)

theorem prove_rootFree1 {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ} {As : List (List ℕ)}
    (hp : LaneProofs lanes As)
    (hall : (checkNodeS M target ngoal m60 guard binit K lanes && checkLanesAv A lanes As &&
      (((mkInpwA M target lanes A).sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
        (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
        (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws)) = true) :
    RootFree M A K req :=
  prove_rootFreeS (boolAndL (boolAndL hall)) (ball_of_lp hp (boolAndR (boolAndL hall))) (boolAndR hall)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n0 : RootFree 801045440 (inpA 2516) 11 [] := prove_rootFree1 (target := 741269760) (ngoal := 59775680) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n1 : SubRefuteFrom 204473088 (inpA 274) 4 := prove_submat1 (target := 203424000) (ngoal := 1049088) (m60 := 255) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n2 : SubRefuteFrom 238551040 (inpA 400) 4 := prove_submat1 (target := 203948032) (ngoal := 34603008) (m60 := 255) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n3 : SubRefuteFrom 238551936 (inpA 402) 6 := prove_submat1 (target := 203948288) (ngoal := 34603648) (m60 := 1048575) (guard := 2080) (binit := 2145) (lanes := [(204473088,5),(238551040,5)]) (As := [inpA 274,inpA 400]) (LaneProofs.cons n1 (LaneProofs.cons n2 LaneProofs.nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n4 : SubRefuteFrom 749734656 (inpA 2322) 5 := prove_submat1 (target := 740294912) (ngoal := 9439744) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n5 : SubRefuteFrom 715655808 (inpA 2194) 5 := prove_submat1 (target := 673710080) (ngoal := 41945728) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n6 : SubRefuteFrom 783810560 (inpA 2448) 5 := prove_submat1 (target := 740818944) (ngoal := 42991616) (m60 := 32767) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n7 : SubRefuteFrom 12061568 (inpA 2434) 4 := prove_submat1 (target := 2621696) (ngoal := 9439872) (m60 := 32767) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n8 : SubRefuteFrom 783813504 (inpA 2450) 8 := prove_submat1 (target := 740819200) (ngoal := 42994304) (m60 := 68719476735) (guard := 545392672) (binit := 596256929) (lanes := [(238551936,7),(749734656,6),(715655808,6),(783810560,6),(12061568,5)]) (As := [inpA 402,inpA 2322,inpA 2194,inpA 2448,inpA 2434]) (LaneProofs.cons n3 (LaneProofs.cons n4 (LaneProofs.cons n5 (LaneProofs.cons n6 (LaneProofs.cons n7 LaneProofs.nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n9 : SubRefuteFrom 784001920 (inpA 2454) 9 := prove_submat1 (target := 741007616) (ngoal := 42994304) (m60 := 1152921504606846975) (guard := 32) (binit := 32) (lanes := [(783813504,9)]) (As := [inpA 2450]) (LaneProofs.cons n8 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n10 : SubRefuteFrom 3461120 (inpA 324) 4 := transportAFast [(24,18),(23,17),(22,16),(18,15),(18,19),(17,14),(16,13),(15,27),(14,26),(13,12),(12,25)] (by decide +kernel) n2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n11 : SubRefuteFrom 255651840 (inpA 468) 7 := prove_submat1 (target := 204267520) (ngoal := 51384320) (m60 := 4294967295) (guard := 2080) (binit := 2210) (lanes := [(238551040,5),(3461120,5)]) (As := [inpA 400,inpA 324]) (LaneProofs.cons n2 (LaneProofs.cons n10 LaneProofs.nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n12 : SubRefuteFrom 221512512 (inpA 338) 6 := transportAFast [(24,25),(18,19),(6,7)] (by decide +kernel) n3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n13 : SubRefuteFrom 3461952 (inpA 326) 6 := transportAFast [(24,18),(23,17),(22,16),(18,15),(18,19),(17,14),(16,13),(15,27),(14,26),(13,12),(12,25),(6,7)] (by decide +kernel) n3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n14 : SubRefuteFrom 255652800 (inpA 470) 9 := prove_submat1 (target := 204267776) (ngoal := 51385024) (m60 := 9223372036854775807) (guard := 8521760) (binit := 9054306) (lanes := [(238551936,7),(255651840,8),(221512512,7),(3461952,7)]) (As := [inpA 402,inpA 468,inpA 338,inpA 326]) (LaneProofs.cons n3 (LaneProofs.cons n11 (LaneProofs.cons n12 (LaneProofs.cons n13 LaneProofs.nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n15 : SubRefuteFrom 732868608 (inpA 2260) 7 := transportAFast [(26,29),(26,28),(20,23),(20,22),(14,17),(14,16)] (by decide +kernel) n11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n16 : SubRefuteFrom 766774080 (inpA 2386) 8 := transportAFast [(24,25),(18,19),(6,7)] (by decide +kernel) n8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n17 : SubRefuteFrom 11983680 (inpA 2374) 8 := transportAFast [(28,24),(24,17),(24,16),(22,15),(18,14),(18,19),(17,29),(16,13),(15,27),(14,26),(13,12),(12,25),(6,7)] (by decide +kernel) n8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n18 : RootFree 801045440 (inpA 2518) 11 [4032] := prove_rootFree1 (target := 741269760) (ngoal := 59775680) (m60 := 0x7ffffffffffffffffffffffff) (guard := 34905131040) (binit := 37086967905) (lanes := [(784001920,10),(255652800,10),(732868608,8),(255651840,8),(766774080,9),(11983680,9)]) (As := [inpA 2454,inpA 470,inpA 2260,inpA 468,inpA 2386,inpA 2374]) (LaneProofs.cons n9 (LaneProofs.cons n14 (LaneProofs.cons n15 (LaneProofs.cons n11 (LaneProofs.cons n16 (LaneProofs.cons n17 LaneProofs.nil)))))) (by decide +kernel)
lemma n19 : RootFree 801045440 (inpA 2518) 11 [] := rootFree_split 4032 (by decide +kernel) n0 n18
lemma n20 : SubRefuteFrom 801045440 (inpA 2518) 11 := subRefuteFrom_of_rootFree n19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n21 : SubRefuteFrom 801045487 (inpA 2519) 12 := prove_submat1 (target := 741269760) (ngoal := 59775727) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(801045440,12)]) (As := [inpA 2518]) (LaneProofs.cons n20 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n22 : RootFree 1073741823 (inpA 3543) 13 [] := prove_rootFree1 (target := 741269776) (ngoal := 332472047) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(801045487,13)]) (As := [inpA 2519]) (LaneProofs.cons n21 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n23 : SubRefuteFrom 289669137 (inpA 81) 4 := prove_submat1 (target := 262160) (ngoal := 289406977) (m60 := 255) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n24 : SubRefuteFrom 12845105 (inpA 2113) 4 := transportAFast [(27,26),(26,25),(25,23),(23,28),(21,20),(20,19),(19,17),(17,16),(16,15),(15,14),(14,13),(13,12),(12,11),(11,10),(10,9),(9,8),(8,7),(7,6),(6,5),(5,24),(4,18)] (by decide +kernel) n23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n25 : SubRefuteFrom 834928689 (inpA 2129) 7 := prove_submat1 (target := 537133072) (ngoal := 297795617) (m60 := 262143) (guard := 2080) (binit := 2210) (lanes := [(289669137,5),(12845105,5)]) (As := [inpA 81,inpA 2113]) (LaneProofs.cons n23 (LaneProofs.cons n24 LaneProofs.nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n26 : SubRefuteFrom 834931825 (inpA 2131) 8 := prove_submat1 (target := 537133072) (ngoal := 297798753) (m60 := 134217727) (guard := 32) (binit := 32) (lanes := [(834928689,8)]) (As := [inpA 2129]) (LaneProofs.cons n25 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n27 : SubRefuteFrom 13897077 (inpA 2371) 8 := transportAFast [(27,26),(27,25),(26,21),(25,20),(21,19),(21,17),(20,28),(19,16),(17,15),(16,14),(15,13),(14,12),(13,9),(12,8),(10,23),(9,7),(8,29),(7,3),(5,6),(4,18),(3,2),(2,24)] (by decide +kernel) n26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n28 : SubRefuteFrom 357826581 (inpA 337) 7 := transportAFast [(27,26),(26,29),(21,20),(20,23),(3,2),(2,5)] (by decide +kernel) n25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n29 : SubRefuteFrom 886050100 (inpA 2323) 6 := prove_submat1 (target := 603980048) (ngoal := 282070052) (m60 := 4294967295) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n30 : SubRefuteFrom 903089472 (inpA 2386) 6 := transportAFast [(2,24),(20,28),(2,21),(2,19),(4,18),(2,17),(4,16),(2,15),(4,14),(10,23),(2,13),(8,29),(4,12),(2,5),(5,9),(4,7),(2,6),(2,3)] (by decide +kernel) n29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n31 : SubRefuteFrom 903089525 (inpA 2387) 10 := prove_submat1 (target := 604242192) (ngoal := 298847333) (m60 := 36028797018963967) (guard := 545392672) (binit := 596519009) (lanes := [(834931825,9),(13897077,9),(357826581,8),(886050100,7),(903089472,7)]) (As := [inpA 2131,inpA 2371,inpA 337,inpA 2323,inpA 2386]) (LaneProofs.cons n26 (LaneProofs.cons n27 (LaneProofs.cons n28 (LaneProofs.cons n29 (LaneProofs.cons n30 LaneProofs.nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n32 : SubRefuteFrom 903306613 (inpA 2391) 11 := prove_submat1 (target := 604389648) (ngoal := 298916965) (m60 := 0x7ffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(903089525,11)]) (As := [inpA 2387]) (LaneProofs.cons n31 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n33 : RootFree 937393655 (inpA 2519) 12 [] := prove_rootFree1 (target := 604922128) (ngoal := 332471527) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(903306613,12)]) (As := [inpA 2391]) (LaneProofs.cons n32 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n34 : RootFree 664697280 (inpA 2516) 10 [] := prove_rootFree1 (target := 604922112) (ngoal := 59775168) (m60 := 0xffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n35 : RootFree 664697280 (inpA 2514) 10 [4032] := prove_rootFree1 (target := 604922112) (ngoal := 59775168) (m60 := 0xffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n36 : RootFree 664697280 (inpA 2502) 10 [258048,4032] := prove_rootFree1 (target := 604922112) (ngoal := 59775168) (m60 := 0xffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n37 : SubRefuteFrom 8788032 (inpA 2054) 4 := prove_submat1 (target := 393216) (ngoal := 8394816) (m60 := 255) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n38 : SubRefuteFrom 1331520 (inpA 262) 4 := prove_submat1 (target := 278784) (ngoal := 1052736) (m60 := 511) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n39 : SubRefuteFrom 9850880 (inpA 2308) 4 := transportAFast [(12,23),(12,22),(12,6),(6,21),(6,14),(14,19),(6,17),(14,8),(8,16),(12,20),(6,15),(8,13),(6,11),(8,10),(6,9),(6,7)] (by decide +kernel) n38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n40 : SubRefuteFrom 9701696 (inpA 2306) 4 := transportAFast [(12,20),(12,19),(12,10),(10,9),(9,8),(8,17),(6,23)] (by decide +kernel) n37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n41 : SubRefuteFrom 9853248 (inpA 2310) 7 := prove_submat1 (target := 409856) (ngoal := 9443392) (m60 := 1048575) (guard := 8521760) (binit := 9054370) (lanes := [(8788032,5),(1331520,5),(9850880,5),(9701696,5)]) (As := [inpA 2054,inpA 262,inpA 2308,inpA 2306]) (LaneProofs.cons n37 (LaneProofs.cons n38 (LaneProofs.cons n39 (LaneProofs.cons n40 LaneProofs.nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n42 : SubRefuteFrom 10385856 (inpA 2438) 8 := prove_submat1 (target := 942336) (ngoal := 9443520) (m60 := 68719476735) (guard := 32) (binit := 32) (lanes := [(9853248,8)]) (As := [inpA 2310]) (LaneProofs.cons n41 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n43 : SubRefuteFrom 630458688 (inpA 2322) 7 := transportAFast [(17,29),(17,28),(17,14),(14,27),(17,26),(14,25),(12,24),(17,22),(14,21),(12,19),(14,16),(12,15),(12,13)] (by decide +kernel) n41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n44 : SubRefuteFrom 562434048 (inpA 2068) 4 := transportAFast [(14,29),(14,28),(14,27),(14,26),(14,12),(12,25),(14,24),(20,23),(12,22),(14,8),(8,21),(12,19),(14,17),(8,16),(12,6),(6,15),(8,13),(6,11),(8,10),(6,9),(6,7)] (by decide +kernel) n38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n45 : SubRefuteFrom 596520960 (inpA 2196) 6 := prove_submat1 (target := 537796608) (ngoal := 58724352) (m60 := 1048575) (guard := 32) (binit := 33) (lanes := [(562434048,5)]) (As := [inpA 2068]) (LaneProofs.cons n44 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n46 : SubRefuteFrom 119304192 (inpA 404) 6 := transportAFast [(28,27),(27,26),(26,29),(22,21),(21,20),(20,23),(16,15),(15,14),(14,17)] (by decide +kernel) n45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n47 : SubRefuteFrom 10383360 (inpA 2436) 5 := prove_submat1 (target := 942080) (ngoal := 9441280) (m60 := 32767) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n48 : RootFree 664697280 (inpA 2454) 10 [1056964608,258048,4032] := prove_rootFree1 (target := 604922112) (ngoal := 59775168) (m60 := 0xffffffffffffffff) (guard := 545392672) (binit := 613300385) (lanes := [(10385856,9),(630458688,8),(596520960,7),(119304192,7),(10383360,6)]) (As := [inpA 2438,inpA 2322,inpA 2196,inpA 404,inpA 2436]) (LaneProofs.cons n42 (LaneProofs.cons n43 (LaneProofs.cons n45 (LaneProofs.cons n46 (LaneProofs.cons n47 LaneProofs.nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n49 : SubRefuteFrom 10385856 (inpA 2374) 8 := transportAFast [(28,24),(24,22),(22,17),(24,16),(22,15),(18,14),(18,21),(18,19),(17,29),(16,13),(15,12),(14,26),(13,27),(12,25),(6,9),(6,7)] (by decide +kernel) n8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n50 : SubRefuteFrom 647498112 (inpA 2322) 7 := transportAFast [(17,29),(17,28),(17,14),(14,12),(12,27),(17,26),(14,25),(12,18),(18,24),(17,22),(14,21),(12,19),(14,16),(12,15),(12,13),(6,7)] (by decide +kernel) n41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n51 : SubRefuteFrom 596520960 (inpA 2132) 6 := transportAFast [(8,29),(8,28),(8,24),(24,7),(20,23),(20,22),(20,18),(18,21),(18,19),(8,26),(8,17),(8,16),(8,15),(7,27),(9,25),(8,14),(7,13),(9,12),(8,11),(7,10)] (by decide +kernel) n3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n52 : SubRefuteFrom 119304192 (inpA 340) 6 := transportAFast [(24,7),(18,21),(18,19),(8,26),(7,27),(9,25),(8,14),(7,13),(9,12),(8,11),(7,10)] (by decide +kernel) n3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n53 : SubRefuteFrom 647651328 (inpA 2324) 5 := prove_submat1 (target := 604659712) (ngoal := 42991616) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n54 : SubRefuteFrom 10383360 (inpA 2372) 5 := transportAFast [(28,24),(24,22),(22,17),(24,16),(22,15),(18,14),(18,21),(18,19),(17,29),(16,13),(15,12),(14,26),(13,27),(12,25)] (by decide +kernel) n6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n55 : RootFree 664697280 (inpA 2390) 10 [1090785345,1056964608,258048,4032] := prove_rootFree1 (target := 604922112) (ngoal := 59775168) (m60 := 0xffffffffffffffff) (guard := 34905131040) (binit := 39268006049) (lanes := [(10385856,9),(647498112,8),(596520960,7),(119304192,7),(647651328,6),(10383360,6)]) (As := [inpA 2374,inpA 2322,inpA 2132,inpA 340,inpA 2324,inpA 2372]) (LaneProofs.cons n49 (LaneProofs.cons n50 (LaneProofs.cons n51 (LaneProofs.cons n52 (LaneProofs.cons n53 (LaneProofs.cons n54 LaneProofs.nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n56 : SubRefuteFrom 1597824 (inpA 134) 4 := prove_submat1 (target := 549120) (ngoal := 1048704) (m60 := 255) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n57 : SubRefuteFrom 1331520 (inpA 70) 4 := prove_submat1 (target := 278784) (ngoal := 1052736) (m60 := 511) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n58 : SubRefuteFrom 1863680 (inpA 196) 4 := transportAFast [(8,18),(8,17),(8,16),(14,19),(8,7),(7,15),(8,12),(7,11),(8,10),(7,9)] (by decide +kernel) n56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n59 : SubRefuteFrom 1835456 (inpA 194) 4 := transportAFast [(14,19),(14,17),(14,16),(14,15),(11,10),(10,9),(9,7),(8,18),(7,12)] (by decide +kernel) n57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n60 : SubRefuteFrom 1864128 (inpA 198) 7 := prove_submat1 (target := 811264) (ngoal := 1052864) (m60 := 1048575) (guard := 8521760) (binit := 9054370) (lanes := [(1597824,5),(1331520,5),(1863680,5),(1835456,5)]) (As := [inpA 134,inpA 70,inpA 196,inpA 194]) (LaneProofs.cons n56 (LaneProofs.cons n57 (LaneProofs.cons n58 (LaneProofs.cons n59 LaneProofs.nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n61 : SubRefuteFrom 10385856 (inpA 2246) 8 := prove_submat1 (target := 942336) (ngoal := 9443520) (m60 := 68719476735) (guard := 32) (binit := 32) (lanes := [(1864128,8)]) (As := [inpA 198]) (LaneProofs.cons n60 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n62 : SubRefuteFrom 119304192 (inpA 212) 7 := transportAFast [(8,26),(7,25),(6,24),(8,23),(7,22),(6,21),(8,17),(7,16),(6,15),(8,11),(7,10),(6,9)] (by decide +kernel) n60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n63 : SubRefuteFrom 102236544 (inpA 146) 4 := transportAFast [(14,26),(12,25),(14,24),(12,23),(14,18),(18,22),(12,21),(14,19),(12,17),(14,16),(12,15),(12,13),(6,7)] (by decide +kernel) n57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n64 : SubRefuteFrom 647498112 (inpA 2194) 6 := prove_submat1 (target := 604504320) (ngoal := 42993792) (m60 := 1048575) (guard := 32) (binit := 33) (lanes := [(102236544,5)]) (As := [inpA 146]) (LaneProofs.cons n63 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n65 : SubRefuteFrom 630458688 (inpA 2130) 6 := transportAFast [(24,25),(18,19),(6,7)] (by decide +kernel) n64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n66 : SubRefuteFrom 10226112 (inpA 2242) 5 := prove_submat1 (target := 786688) (ngoal := 9439424) (m60 := 32767) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n67 : RootFree 664697280 (inpA 2262) 10 [2181570690,1090785345,1056964608,258048,4032] := prove_rootFree1 (target := 604922112) (ngoal := 59775168) (m60 := 0xffffffffffffffff) (guard := 545392672) (binit := 613300385) (lanes := [(10385856,9),(119304192,8),(647498112,7),(630458688,7),(10226112,6)]) (As := [inpA 2246,inpA 212,inpA 2194,inpA 2130,inpA 2242]) (LaneProofs.cons n61 (LaneProofs.cons n62 (LaneProofs.cons n64 (LaneProofs.cons n65 (LaneProofs.cons n66 LaneProofs.nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n68 : SubRefuteFrom 596520960 (inpA 212) 7 := transportAFast [(8,29),(8,28),(8,27),(8,7),(7,6),(7,20),(6,26),(8,25),(20,24),(8,14),(7,23),(6,22),(14,21),(8,17),(7,16),(6,15),(8,11),(7,10),(6,9)] (by decide +kernel) n60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n69 : SubRefuteFrom 579338240 (inpA 144) 3 := prove_submat1 (target := 537395200) (ngoal := 41943040) (m60 := 15) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n70 : SubRefuteFrom 647498112 (inpA 402) 6 := prove_submat1 (target := 604504320) (ngoal := 42993792) (m60 := 1048575) (guard := 32) (binit := 34) (lanes := [(579338240,4)]) (As := [inpA 144]) (LaneProofs.cons n69 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n71 : SubRefuteFrom 630458688 (inpA 338) 6 := transportAFast [(24,25),(18,19),(6,7)] (by decide +kernel) n70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n72 : SubRefuteFrom 9853248 (inpA 326) 6 := transportAFast [(28,27),(27,24),(24,22),(24,21),(24,18),(22,17),(21,16),(18,15),(18,19),(17,29),(16,14),(15,13),(14,26),(13,12),(12,25),(6,7)] (by decide +kernel) n70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n73 : SubRefuteFrom 596379840 (inpA 210) 5 := prove_submat1 (target := 537657344) (ngoal := 58722496) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n74 : SubRefuteFrom 9320640 (inpA 198) 5 := prove_submat1 (target := 925696) (ngoal := 8394944) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n75 : SubRefuteFrom 562436160 (inpA 86) 5 := transportAFast [(19,29),(19,28),(19,27),(19,26),(19,7),(7,20),(20,25),(19,24),(20,22),(19,21),(8,18),(8,17),(8,16),(8,15),(8,14),(7,6),(6,23),(8,13),(7,12),(8,10),(7,9),(6,11)] (by decide +kernel) n66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n76 : SubRefuteFrom 579479680 (inpA 150) 5 := prove_submat1 (target := 537534464) (ngoal := 41945216) (m60 := 65535) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n77 : RootFree 664697280 (inpA 470) 10 [4363141380,2181570690,1090785345,1056964608,258048,4032] := prove_rootFree1 (target := 604922112) (ngoal := 59775168) (m60 := 0xffffffffffffffff) (guard := 142971416741920) (binit := 160842843568354) (lanes := [(596520960,8),(647498112,7),(630458688,7),(9853248,7),(596379840,6),(9320640,6),(562436160,6),(579479680,6)]) (As := [inpA 212,inpA 402,inpA 338,inpA 326,inpA 210,inpA 198,inpA 86,inpA 150]) (LaneProofs.cons n68 (LaneProofs.cons n70 (LaneProofs.cons n71 (LaneProofs.cons n72 (LaneProofs.cons n73 (LaneProofs.cons n74 (LaneProofs.cons n75 (LaneProofs.cons n76 LaneProofs.nil)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n78 : SubRefuteFrom 1863680 (inpA 452) 4 := prove_submat1 (target := 811008) (ngoal := 1052672) (m60 := 255) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n79 : SubRefuteFrom 1573248 (inpA 386) 3 := prove_submat1 (target := 524544) (ngoal := 1048704) (m60 := 15) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n80 : SubRefuteFrom 1311040 (inpA 322) 3 := transportAFast [(18,19),(6,7)] (by decide +kernel) n79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n81 : SubRefuteFrom 1864128 (inpA 454) 6 := prove_submat1 (target := 811264) (ngoal := 1052864) (m60 := 1048575) (guard := 133152) (binit := 141473) (lanes := [(1863680,5),(1573248,4),(1311040,4)]) (As := [inpA 452,inpA 386,inpA 322]) (LaneProofs.cons n78 (LaneProofs.cons n79 (LaneProofs.cons n80 LaneProofs.nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n82 : SubRefuteFrom 8785920 (inpA 2116) 3 := transportAFast [(20,23),(20,22),(20,21),(18,19),(8,17),(8,16),(8,15),(8,14),(8,7),(7,13),(8,12),(7,11),(8,10),(7,9)] (by decide +kernel) n79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n83 : SubRefuteFrom 1331200 (inpA 324) 3 := transportAFast [(18,19),(8,14),(8,7),(7,13),(8,12),(7,11),(8,10),(7,9)] (by decide +kernel) n79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n84 : SubRefuteFrom 9853248 (inpA 2374) 6 := prove_submat1 (target := 409856) (ngoal := 9443392) (m60 := 1048575) (guard := 133152) (binit := 141474) (lanes := [(1311040,4),(8785920,4),(1331200,4)]) (As := [inpA 322,inpA 2116,inpA 324]) (LaneProofs.cons n80 (LaneProofs.cons n82 (LaneProofs.cons n83 LaneProofs.nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n85 : SubRefuteFrom 630458688 (inpA 2386) 6 := transportAFast [(17,29),(17,28),(17,14),(14,27),(17,26),(14,25),(12,24),(17,22),(14,21),(12,19),(14,16),(12,15),(12,13)] (by decide +kernel) n84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n86 : SubRefuteFrom 647498112 (inpA 2450) 6 := transportAFast [(17,29),(17,28),(17,14),(14,12),(12,27),(17,26),(14,25),(12,18),(18,24),(17,22),(14,21),(12,19),(14,16),(12,15),(12,13),(6,7)] (by decide +kernel) n84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n87 : SubRefuteFrom 119304192 (inpA 468) 6 := transportAFast [(8,26),(7,25),(6,24),(8,23),(7,22),(6,21),(8,17),(7,16),(6,15),(8,11),(7,10),(6,9)] (by decide +kernel) n81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n88 : SubRefuteFrom 596520960 (inpA 2260) 6 := transportAFast [(8,29),(8,28),(8,27),(8,7),(7,6),(7,20),(6,26),(8,25),(20,24),(8,14),(7,23),(6,22),(14,21),(8,17),(7,16),(6,15),(8,11),(7,10),(6,9)] (by decide +kernel) n81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n89 : SubRefuteFrom 9320640 (inpA 2246) 5 := prove_submat1 (target := 925696) (ngoal := 8394944) (m60 := 1048575) (guard := 32) (binit := 33) (lanes := [(8785920,4)]) (As := [inpA 2116]) (LaneProofs.cons n82 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n90 : SubRefuteFrom 85217600 (inpA 342) 5 := prove_submat1 (target := 67387648) (ngoal := 17829952) (m60 := 65535) (guard := 32) (binit := 33) (lanes := [(1331200,4)]) (As := [inpA 324]) (LaneProofs.cons n83 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n91 : SubRefuteFrom 102261120 (inpA 406) 5 := prove_submat1 (target := 67657984) (ngoal := 34603136) (m60 := 32767) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n92 : SubRefuteFrom 562436160 (inpA 2134) 5 := prove_submat1 (target := 537264128) (ngoal := 25172032) (m60 := 32767) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n93 : SubRefuteFrom 579479680 (inpA 2198) 5 := prove_submat1 (target := 537534464) (ngoal := 41945216) (m60 := 65535) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
abbrev Ln94 : List (ℕ × ℕ) := [(1864128,7),(9853248,7),(630458688,7),(647498112,7),(119304192,7),(596520960,7),(9320640,6),(85217600,6),(102261120,6),(562436160,6),(579479680,6)]
abbrev In94 : List W := mkInpwA 664697280 604922112 Ln94 (inpA 2518)
abbrev fn94 (k : ℕ) (s : St) : Bool := !noptF 664697280 604922112 59775168 0xffffffffffffffff 0x20820820820820820 k s.ls s.pz s.ws
abbrev rn94 : List St := (In94.sublists.filter (fun l => reqIn 664697280 [34905131040,4363141380,2181570690,1090785345,1056964608,258048,4032] l && okRoot 0xffffffffffffffff 0x20820820820820820 0x249249248e38e38e3 10 l)).map (fun l => ⟨0, Nat.sub 0x249249248e38e38e3 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cn94 : (checkNodeS 664697280 604922112 59775168 0xffffffffffffffff 0x20820820820820820 0x249249248e38e38e3 10 Ln94 && checkLanesAv (inpA 2518) Ln94 [inpA 454,inpA 2374,inpA 2386,inpA 2450,inpA 468,inpA 2260,inpA 2246,inpA 342,inpA 406,inpA 2134,inpA 2198]) = true := by decide +kernel
def kn94 : List St := (rn94).flatMap (kidsL 664697280 0xffffffffffffffff 0x20820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma on94s_0 : ((kn94).take 11).all (fn94 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma on94s_1 : (((kn94).drop 11).take 11).all (fn94 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma on94s_2 : ((kn94).drop 22).all (fn94 9) = true := by decide +kernel
lemma on94s : (kn94).all (fn94 9) = true :=
  all_first (kn94) (fn94 9) 11 on94s_0 (all_next (kn94) (fn94 9) 11 11 on94s_1 on94s_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma on94 : (rn94).all (fn94 10) = true := expand_refute 664697280 604922112 59775168 0xffffffffffffffff 0x20820820820820820 7 (rn94) (by decide +kernel) on94s
lemma n94 : RootFree 664697280 (inpA 2518) 10 [34905131040,4363141380,2181570690,1090785345,1056964608,258048,4032] := prove_rootFreeS (boolAndL cn94) (ball_of_lp (LaneProofs.cons n81 (LaneProofs.cons n84 (LaneProofs.cons n85 (LaneProofs.cons n86 (LaneProofs.cons n87 (LaneProofs.cons n88 (LaneProofs.cons n89 (LaneProofs.cons n90 (LaneProofs.cons n91 (LaneProofs.cons n92 (LaneProofs.cons n93 LaneProofs.nil))))))))))) (boolAndR cn94)) on94
lemma n95 : RootFree 664697280 (inpA 2518) 10 [4363141380,2181570690,1090785345,1056964608,258048,4032] := rootFree_split 34905131040 (by decide +kernel) n77 n94
lemma n96 : RootFree 664697280 (inpA 2518) 10 [2181570690,1090785345,1056964608,258048,4032] := rootFree_split 4363141380 (by decide +kernel) n67 n95
lemma n97 : RootFree 664697280 (inpA 2518) 10 [1090785345,1056964608,258048,4032] := rootFree_split 2181570690 (by decide +kernel) n55 n96
lemma n98 : RootFree 664697280 (inpA 2518) 10 [1056964608,258048,4032] := rootFree_split 1090785345 (by decide +kernel) n48 n97
lemma n99 : RootFree 664697280 (inpA 2518) 10 [258048,4032] := rootFree_split 1056964608 (by decide +kernel) n36 n98
lemma n100 : RootFree 664697280 (inpA 2518) 10 [4032] := rootFree_split 258048 (by decide +kernel) n35 n99
lemma n101 : RootFree 664697280 (inpA 2518) 10 [] := rootFree_split 4032 (by decide +kernel) n34 n100
lemma n102 : SubRefuteFrom 664697280 (inpA 2518) 10 := subRefuteFrom_of_rootFree n101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n103 : SubRefuteFrom 664697319 (inpA 2519) 11 := prove_submat1 (target := 604922112) (ngoal := 59775207) (m60 := 0xffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(664697280,11)]) (As := [inpA 2518]) (LaneProofs.cons n102 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n104 : RootFree 937393655 (inpA 3543) 12 [17452565520] := prove_rootFree1 (target := 604922128) (ngoal := 332471527) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(664697319,12)]) (As := [inpA 2519]) (LaneProofs.cons n103 LaneProofs.nil) (by decide +kernel)
lemma n105 : RootFree 937393655 (inpA 3543) 12 [] := rootFree_split 17452565520 (by decide +kernel) n33 n104
lemma n106 : SubRefuteFrom 937393655 (inpA 3543) 12 := subRefuteFrom_of_rootFree n105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n107 : RootFree 1073741823 (inpA 4055) 13 [8726282760] := prove_rootFree1 (target := 741269776) (ngoal := 332472047) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(937393655,13)]) (As := [inpA 3543]) (LaneProofs.cons n106 LaneProofs.nil) (by decide +kernel)
lemma n108 : RootFree 1073741823 (inpA 4055) 13 [] := rootFree_split 8726282760 (by decide +kernel) n22 n107
lemma n109 : SubRefuteFrom 1073741823 (inpA 4055) 13 := subRefuteFrom_of_rootFree n108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n110 : RootFree 68719476735 (inpA 4087) 13 [] := prove_rootFree1 (target := 12552429840) (ngoal := 56167046895) (m60 := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 31) (lanes := [(1073741823,14)]) (As := [inpA 4055]) (LaneProofs.cons n109 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n111 : RootFree 59978776055 (inpA 1463) 11 [] := prove_rootFree1 (target := 3825361168) (ngoal := 56153414887) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n112 : RootFree 59978776055 (inpA 1271) 11 [1090785345] := prove_rootFree1 (target := 3825361168) (ngoal := 56153414887) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n113 : RootFree 59978776055 (inpA 503) 11 [4363141380,1090785345] := prove_rootFree1 (target := 3825361168) (ngoal := 56153414887) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n114 : RootFree 59978776055 (inpA 1399) 11 [17452565520,4363141380,1090785345] := prove_rootFree1 (target := 3825361168) (ngoal := 56153414887) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n115 : SubRefuteFrom 54525952050 (inpA 1169) 7 := transportAFast [(22,35),(23,34),(22,18),(18,33),(23,32),(22,31),(18,0),(0,30),(23,27),(22,26),(18,25),(18,21),(18,20),(18,19),(5,28),(4,29),(0,24),(0,1)] (by decide +kernel) n25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n116 : SubRefuteFrom 54526156850 (inpA 1173) 8 := prove_submat1 (target := 2684493840) (ngoal := 51841663010) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(54525952050,8)]) (As := [inpA 1169]) (LaneProofs.cons n115 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n117 : SubRefuteFrom 54526160050 (inpA 1175) 9 := prove_submat1 (target := 2684493840) (ngoal := 51841666210) (m60 := 1125899906842623) (guard := 32) (binit := 32) (lanes := [(54526156850,9)]) (As := [inpA 1173]) (LaneProofs.cons n116 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n118 : RootFree 59978776055 (inpA 1495) 11 [2181570690,17452565520,4363141380,1090785345] := prove_rootFree1 (target := 3825361168) (ngoal := 56153414887) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(54526160050,10)]) (As := [inpA 1175]) (LaneProofs.cons n117 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n119 : SubRefuteFrom 54525952050 (inpA 1200) 7 := transportAFast [(28,24),(24,35),(28,34),(24,33),(29,4),(28,0),(0,32),(4,31),(4,5),(24,30),(0,27),(5,26),(4,25),(4,21),(4,20),(4,19),(5,22),(4,18),(0,23),(0,1)] (by decide +kernel) n25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n120 : SubRefuteFrom 54526156850 (inpA 1204) 8 := prove_submat1 (target := 2684493840) (ngoal := 51841663010) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(54525952050,8)]) (As := [inpA 1200]) (LaneProofs.cons n119 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n121 : SubRefuteFrom 54526160050 (inpA 1206) 9 := prove_submat1 (target := 2684493840) (ngoal := 51841666210) (m60 := 1125899906842623) (guard := 32) (binit := 32) (lanes := [(54526156850,9)]) (As := [inpA 1204]) (LaneProofs.cons n120 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n122 : RootFree 59978776055 (inpA 1526) 11 [67645734912,2181570690,17452565520,4363141380,1090785345] := prove_rootFree1 (target := 3825361168) (ngoal := 56153414887) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(54526160050,10)]) (As := [inpA 1206]) (LaneProofs.cons n121 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n123 : RootFree 42530404800 (inpA 496) 9 [] := prove_rootFree1 (target := 3825361152) (ngoal := 38705043648) (m60 := 0xffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n124 : RootFree 42530404800 (inpA 484) 9 [258048] := prove_rootFree1 (target := 3825361152) (ngoal := 38705043648) (m60 := 0xffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n125 : SubRefuteFrom 38168312000 (inpA 244) 7 := prove_submat1 (target := 3758235648) (ngoal := 34410076352) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n126 : SubRefuteFrom 41439725952 (inpA 432) 5 := prove_submat1 (target := 2751463680) (ngoal := 38688262272) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n127 : SubRefuteFrom 40349206848 (inpA 368) 5 := transportAFast [(30,31),(24,25),(6,7)] (by decide +kernel) n126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n128 : SubRefuteFrom 39728601408 (inpA 356) 5 := transportAFast [(30,31),(28,27),(27,24),(24,23),(24,22),(24,21),(23,20),(22,19),(21,18),(20,17),(19,16),(18,15),(17,29),(16,14),(15,13),(14,26),(13,12),(12,25),(6,7)] (by decide +kernel) n126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n129 : RootFree 42530404800 (inpA 500) 9 [1056964608,258048] := prove_rootFree1 (target := 3825361152) (ngoal := 38705043648) (m60 := 0xffffffffffffffff) (guard := 8521760) (binit := 9320673) (lanes := [(38168312000,8),(41439725952,6),(40349206848,6),(39728601408,6)]) (As := [inpA 244,inpA 432,inpA 368,inpA 356]) (LaneProofs.cons n125 (LaneProofs.cons n126 (LaneProofs.cons n127 (LaneProofs.cons n128 LaneProofs.nil)))) (by decide +kernel)
lemma n130 : RootFree 42530404800 (inpA 500) 9 [258048] := rootFree_split 1056964608 (by decide +kernel) n124 n129
lemma n131 : RootFree 42530404800 (inpA 500) 9 [] := rootFree_split 258048 (by decide +kernel) n123 n130
lemma n132 : SubRefuteFrom 42530404800 (inpA 500) 9 := subRefuteFrom_of_rootFree n131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n133 : RootFree 59978776055 (inpA 1525) 11 [63,67645734912,2181570690,17452565520,4363141380,1090785345] := prove_rootFree1 (target := 3825361168) (ngoal := 56153414887) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(42530404800,10)]) (As := [inpA 500]) (LaneProofs.cons n132 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n134 : RootFree 58888252854 (inpA 1458) 10 [] := prove_rootFree1 (target := 2751619344) (ngoal := 56136633510) (m60 := 0xffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n135 : RootFree 58888252854 (inpA 1457) 10 [63] := prove_rootFree1 (target := 2751619344) (ngoal := 56136633510) (m60 := 0xffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n136 : RootFree 58888252854 (inpA 1443) 10 [4032,63] := prove_rootFree1 (target := 2751619344) (ngoal := 56136633510) (m60 := 0xffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n137 : RootFree 58888252854 (inpA 1427) 10 [1056964608,4032,63] := prove_rootFree1 (target := 2751619344) (ngoal := 56136633510) (m60 := 0xffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n138 : RootFree 58888252854 (inpA 1331) 10 [67645734912,1056964608,4032,63] := prove_rootFree1 (target := 2751619344) (ngoal := 56136633510) (m60 := 0xffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n139 : RootFree 58888252854 (inpA 1203) 10 [2181570690,67645734912,1056964608,4032,63] := prove_rootFree1 (target := 2751619344) (ngoal := 56136633510) (m60 := 0xffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n140 : RootFree 58888252854 (inpA 435) 10 [4363141380,2181570690,67645734912,1056964608,4032,63] := prove_rootFree1 (target := 2751619344) (ngoal := 56136633510) (m60 := 0xffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n141 : SubRefuteFrom 40802347392 (inpA 418) 4 := prove_submat1 (target := 2147639552) (ngoal := 38654707840) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n142 : SubRefuteFrom 38654855460 (inpA 291) 4 := prove_submat1 (target := 147712) (ngoal := 38654707748) (m60 := 32767) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n143 : SubRefuteFrom 36507363490 (inpA 163) 4 := transportAFast [(31,8),(13,14),(11,35),(8,7),(7,32),(1,2)] (by decide +kernel) n142
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n144 : SubRefuteFrom 40802344998 (inpA 417) 3 := prove_submat1 (target := 2147639296) (ngoal := 38654705702) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n145 : SubRefuteFrom 40802347430 (inpA 419) 6 := prove_submat1 (target := 2147639552) (ngoal := 38654707878) (m60 := 34359738367) (guard := 8521760) (binit := 9050209) (lanes := [(40802347392,5),(38654855460,5),(36507363490,5),(40802344998,4)]) (As := [inpA 418,inpA 291,inpA 163,inpA 417]) (LaneProofs.cons n141 (LaneProofs.cons n142 (LaneProofs.cons n143 (LaneProofs.cons n144 LaneProofs.nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n146 : SubRefuteFrom 57982283136 (inpA 1442) 5 := prove_submat1 (target := 2147639552) (ngoal := 55834643584) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n147 : SubRefuteFrom 53687296050 (inpA 1185) 5 := prove_submat1 (target := 2147622928) (ngoal := 51539673122) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n148 : SubRefuteFrom 216372 (inpA 1283) 5 := transportAFast [(33,32),(33,30),(32,29),(30,28),(30,27),(29,26),(28,25),(27,24),(26,23),(25,22),(24,21),(23,20),(22,19),(21,18),(20,15),(19,14),(18,12),(15,11),(14,13),(13,10),(12,9),(11,35),(10,34),(9,8),(8,31),(1,2)] (by decide +kernel) n147
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n149 : SubRefuteFrom 57982283190 (inpA 1443) 8 := prove_submat1 (target := 2147639568) (ngoal := 55834643622) (m60 := 1152921504606846975) (guard := 8521760) (binit := 9054369) (lanes := [(40802347430,7),(57982283136,6),(53687296050,6),(216372,6)]) (As := [inpA 419,inpA 1442,inpA 1185,inpA 1283]) (LaneProofs.cons n145 (LaneProofs.cons n146 (LaneProofs.cons n147 (LaneProofs.cons n148 LaneProofs.nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n150 : SubRefuteFrom 41439881600 (inpA 434) 6 := prove_submat1 (target := 2751619328) (ngoal := 38688262272) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n151 : SubRefuteFrom 637692326 (inpA 403) 5 := prove_submat1 (target := 604135680) (ngoal := 33556646) (m60 := 68719476735) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n152 : SubRefuteFrom 37077786658 (inpA 177) 5 := prove_submat1 (target := 2684493824) (ngoal := 34393292834) (m60 := 65535) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n153 : SubRefuteFrom 39258835236 (inpA 307) 4 := prove_submat1 (target := 604127488) (ngoal := 38654707748) (m60 := 33554431) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n154 : SubRefuteFrom 41439881638 (inpA 435) 8 := prove_submat1 (target := 2751619328) (ngoal := 38688262310) (m60 := 72057594037927935) (guard := 545392672) (binit := 596256865) (lanes := [(40802347430,7),(41439881600,7),(637692326,6),(37077786658,6),(39258835236,5)]) (As := [inpA 419,inpA 434,inpA 403,inpA 177,inpA 307]) (LaneProofs.cons n145 (LaneProofs.cons n150 (LaneProofs.cons n151 (LaneProofs.cons n152 (LaneProofs.cons n153 LaneProofs.nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n155 : SubRefuteFrom 54526156800 (inpA 1200) 5 := transportAFast [(23,11),(11,35),(23,34),(11,33),(29,19),(23,7),(7,32),(19,31),(11,30),(23,28),(19,26),(11,24),(19,22),(19,20),(11,21),(11,9),(9,17),(11,16),(7,27),(9,15),(11,14),(7,13),(9,12),(7,10),(7,8)] (by decide +kernel) n5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n156 : SubRefuteFrom 51539804208 (inpA 1057) 4 := transportAFast [(6,11),(11,35),(6,34),(11,33),(6,32),(11,31),(6,30),(11,29),(6,28),(11,27),(6,26),(11,25),(6,24),(6,22),(6,21),(6,20),(6,19),(6,18),(11,23),(11,16),(11,15),(11,14),(11,13),(11,10),(10,9),(9,8),(8,7),(7,5),(6,4),(5,12),(4,17)] (by decide +kernel) n37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n157 : SubRefuteFrom 54526156850 (inpA 1201) 7 := prove_submat1 (target := 2684493840) (ngoal := 51841663010) (m60 := 34359738367) (guard := 133152) (binit := 141409) (lanes := [(37077786658,6),(54526156800,6),(51539804208,5)]) (As := [inpA 177,inpA 1200,inpA 1057]) (LaneProofs.cons n152 (LaneProofs.cons n155 (LaneProofs.cons n156 LaneProofs.nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n158 : SubRefuteFrom 54526160000 (inpA 1202) 6 := prove_submat1 (target := 2684493824) (ngoal := 51841666176) (m60 := 4294967295) (guard := 32) (binit := 32) (lanes := [(54526156800,6)]) (As := [inpA 1200]) (LaneProofs.cons n155 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n159 : SubRefuteFrom 839065650 (inpA 1169) 5 := prove_submat1 (target := 537010192) (ngoal := 302055458) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n160 : SubRefuteFrom 839068850 (inpA 1171) 6 := prove_submat1 (target := 537010192) (ngoal := 302058658) (m60 := 4294967295) (guard := 32) (binit := 32) (lanes := [(839065650,6)]) (As := [inpA 1169]) (LaneProofs.cons n159 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n161 : SubRefuteFrom 55834791220 (inpA 1315) 6 := prove_submat1 (target := 147728) (ngoal := 55834643492) (m60 := 4294967295) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n162 : SubRefuteFrom 53687299250 (inpA 1187) 6 := transportAFast [(31,8),(13,14),(11,35),(10,34),(8,7),(7,32),(1,2)] (by decide +kernel) n161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n163 : SubRefuteFrom 224694 (inpA 1411) 5 := prove_submat1 (target := 155920) (ngoal := 68774) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n164 : SubRefuteFrom 872631604 (inpA 1299) 5 := prove_submat1 (target := 604127504) (ngoal := 268504100) (m60 := 68719476735) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n165 : SubRefuteFrom 906190902 (inpA 1425) 5 := prove_submat1 (target := 604135440) (ngoal := 302055462) (m60 := 68719476735) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n166 : RootFree 58888252854 (inpA 1459) 10 [17452565520,4363141380,2181570690,67645734912,1056964608,4032,63] := prove_rootFree1 (target := 2751619344) (ngoal := 56136633510) (m60 := 0xffffffffffffffffffffffff) (guard := 0x20820820820820820) (binit := 0x249249238e38e2861) (lanes := [(57982283190,9),(41439881638,9),(54526156850,8),(54526160000,7),(839068850,7),(55834791220,7),(53687299250,7),(224694,6),(872631604,6),(637692326,6),(906190902,6)]) (As := [inpA 1443,inpA 435,inpA 1201,inpA 1202,inpA 1171,inpA 1315,inpA 1187,inpA 1411,inpA 1299,inpA 403,inpA 1425]) (LaneProofs.cons n149 (LaneProofs.cons n154 (LaneProofs.cons n157 (LaneProofs.cons n158 (LaneProofs.cons n160 (LaneProofs.cons n161 (LaneProofs.cons n162 (LaneProofs.cons n163 (LaneProofs.cons n164 (LaneProofs.cons n151 (LaneProofs.cons n165 LaneProofs.nil))))))))))) (by decide +kernel)
lemma n167 : RootFree 58888252854 (inpA 1459) 10 [4363141380,2181570690,67645734912,1056964608,4032,63] := rootFree_split 17452565520 (by decide +kernel) n140 n166
lemma n168 : RootFree 58888252854 (inpA 1459) 10 [2181570690,67645734912,1056964608,4032,63] := rootFree_split 4363141380 (by decide +kernel) n139 n167
lemma n169 : RootFree 58888252854 (inpA 1459) 10 [67645734912,1056964608,4032,63] := rootFree_split 2181570690 (by decide +kernel) n138 n168
lemma n170 : RootFree 58888252854 (inpA 1459) 10 [1056964608,4032,63] := rootFree_split 67645734912 (by decide +kernel) n137 n169
lemma n171 : RootFree 58888252854 (inpA 1459) 10 [4032,63] := rootFree_split 1056964608 (by decide +kernel) n136 n170
lemma n172 : RootFree 58888252854 (inpA 1459) 10 [63] := rootFree_split 4032 (by decide +kernel) n135 n171
lemma n173 : RootFree 58888252854 (inpA 1459) 10 [] := rootFree_split 63 (by decide +kernel) n134 n172
lemma n174 : SubRefuteFrom 58888252854 (inpA 1459) 10 := subRefuteFrom_of_rootFree n173
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n175 : RootFree 59978776055 (inpA 1523) 11 [4032,63,67645734912,2181570690,17452565520,4363141380,1090785345] := prove_rootFree1 (target := 3825361168) (ngoal := 56153414887) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(58888252854,11)]) (As := [inpA 1459]) (LaneProofs.cons n174 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n176 : SubRefuteFrom 38168309760 (inpA 228) 6 := transportAFast [(23,35),(23,34),(23,33),(17,29),(29,18),(23,32),(18,31),(17,30),(23,28),(18,27),(17,26),(18,22),(17,21),(18,20),(17,19),(12,25)] (by decide +kernel) n45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n177 : SubRefuteFrom 38168312000 (inpA 230) 7 := prove_submat1 (target := 3758235648) (ngoal := 34410076352) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(38168309760,7)]) (As := [inpA 228]) (LaneProofs.cons n176 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n178 : SubRefuteFrom 55616683200 (inpA 1254) 8 := prove_submat1 (target := 3758235648) (ngoal := 51858447552) (m60 := 36028797018963967) (guard := 32) (binit := 32) (lanes := [(38168312000,8)]) (As := [inpA 230]) (LaneProofs.cons n177 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n179 : SubRefuteFrom 59978776000 (inpA 1510) 9 := prove_submat1 (target := 3825361152) (ngoal := 56153414848) (m60 := 0xffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(55616683200,9)]) (As := [inpA 1254]) (LaneProofs.cons n178 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n180 : SubRefuteFrom 637692326 (inpA 391) 5 := prove_submat1 (target := 604135680) (ngoal := 33556646) (m60 := 68719476735) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n181 : SubRefuteFrom 906194304 (inpA 1414) 5 := transportAFast [(5,28),(5,27),(5,24),(5,23),(5,22),(5,21),(5,20),(5,19),(17,26),(5,2),(2,18),(5,16),(11,25),(5,1),(2,15),(8,13),(1,12),(5,10),(2,9),(1,6),(2,4),(1,3)] (by decide +kernel) n180
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n182 : SubRefuteFrom 839065650 (inpA 1157) 5 := transportAFast [(33,30),(32,29),(29,28),(30,27),(29,17),(28,5),(27,26),(26,25),(25,35),(17,13),(5,1),(13,31),(5,16),(1,34)] (by decide +kernel) n147
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n183 : SubRefuteFrom 872418612 (inpA 1283) 5 := transportAFast [(33,32),(33,30),(32,29),(29,28),(30,27),(29,17),(28,16),(27,26),(26,13),(17,15),(16,14),(15,12),(14,11),(13,10),(12,9),(11,35),(10,34),(9,8),(8,31),(1,2)] (by decide +kernel) n147
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n184 : SubRefuteFrom 838864050 (inpA 1155) 5 := prove_submat1 (target := 536870928) (ngoal := 301993122) (m60 := 16383) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n185 : SubRefuteFrom 906194358 (inpA 1415) 8 := prove_submat1 (target := 604135696) (ngoal := 302058662) (m60 := 9223372036854775807) (guard := 545392672) (binit := 579479714) (lanes := [(637692326,6),(906194304,6),(839065650,6),(872418612,6),(838864050,6)]) (As := [inpA 391,inpA 1414,inpA 1157,inpA 1283,inpA 1155]) (LaneProofs.cons n180 (LaneProofs.cons n181 (LaneProofs.cons n182 (LaneProofs.cons n183 (LaneProofs.cons n184 LaneProofs.nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n186 : SubRefuteFrom 922975735 (inpA 1479) 9 := prove_submat1 (target := 604135696) (ngoal := 318840039) (m60 := 0x7ffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(906194358,9)]) (As := [inpA 1415]) (LaneProofs.cons n185 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n187 : SubRefuteFrom 42530404839 (inpA 487) 9 := prove_submat1 (target := 3825361152) (ngoal := 38705043687) (m60 := 0xffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(38168312000,8)]) (As := [inpA 230]) (LaneProofs.cons n177 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n188 : SubRefuteFrom 58888252854 (inpA 1447) 9 := prove_submat1 (target := 2751619344) (ngoal := 56136633510) (m60 := 0xffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(906194358,9)]) (As := [inpA 1415]) (LaneProofs.cons n185 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n189 : SubRefuteFrom 55616679987 (inpA 1253) 8 := prove_submat1 (target := 3758235664) (ngoal := 51858444323) (m60 := 1152921504606846975) (guard := 32) (binit := 33) (lanes := [(38168309760,7)]) (As := [inpA 228]) (LaneProofs.cons n176 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n190 : SubRefuteFrom 40349206885 (inpA 355) 6 := transportAFast [(33,31),(31,30),(30,4),(17,29),(17,28),(17,14),(14,27),(14,16),(17,26),(16,25),(14,24),(17,23),(16,22),(14,21),(17,20),(16,19),(14,18),(14,15),(9,7),(7,6),(6,10),(5,35),(4,3),(3,1),(2,32),(1,0),(0,34)] (by decide +kernel) n161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n191 : SubRefuteFrom 57797512512 (inpA 1378) 6 := prove_submat1 (target := 1677721856) (ngoal := 56119790656) (m60 := 4294967295) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n192 : SubRefuteFrom 53435433009 (inpA 1121) 5 := prove_submat1 (target := 1610612752) (ngoal := 51824820257) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n193 : SubRefuteFrom 57797512565 (inpA 1379) 8 := prove_submat1 (target := 1677721872) (ngoal := 56119790693) (m60 := 36028797018963967) (guard := 8521760) (binit := 9050210) (lanes := [(872418612,6),(40349206885,7),(57797512512,7),(53435433009,6)]) (As := [inpA 1283,inpA 355,inpA 1378,inpA 1121]) (LaneProofs.cons n183 (LaneProofs.cons n190 (LaneProofs.cons n191 (LaneProofs.cons n192 LaneProofs.nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n194 : SubRefuteFrom 55616474355 (inpA 1251) 7 := prove_submat1 (target := 3758096400) (ngoal := 51858377955) (m60 := 281474976710655) (guard := 32) (binit := 33) (lanes := [(838864050,6)]) (As := [inpA 1155]) (LaneProofs.cons n184 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n195 : SubRefuteFrom 58888252800 (inpA 1446) 7 := prove_submat1 (target := 2751619328) (ngoal := 56136633472) (m60 := 9223372036854775807) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n196 : SubRefuteFrom 38168309795 (inpA 229) 7 := transportAFast [(10,9),(9,8),(8,5),(4,3),(5,11),(4,2),(3,1),(2,0),(1,7),(0,6)] (by decide +kernel) n177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n197 : SubRefuteFrom 42530402343 (inpA 485) 7 := prove_submat1 (target := 3825360896) (ngoal := 38705041447) (m60 := 9223372036854775807) (guard := 32) (binit := 31) (lanes := [(38168309795,8)]) (As := [inpA 229]) (LaneProofs.cons n196 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n198 : RootFree 59978776055 (inpA 1511) 11 [258048,4032,63,67645734912,2181570690,17452565520,4363141380,1090785345] := prove_rootFree1 (target := 3825361168) (ngoal := 56153414887) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 9150170671482912) (binit := 10007998080882785) (lanes := [(59978776000,10),(922975735,10),(42530404839,10),(58888252854,10),(55616679987,9),(57797512565,9),(55616474355,8),(58888252800,8),(42530402343,8)]) (As := [inpA 1510,inpA 1479,inpA 487,inpA 1447,inpA 1253,inpA 1379,inpA 1251,inpA 1446,inpA 485]) (LaneProofs.cons n179 (LaneProofs.cons n186 (LaneProofs.cons n187 (LaneProofs.cons n188 (LaneProofs.cons n189 (LaneProofs.cons n193 (LaneProofs.cons n194 (LaneProofs.cons n195 (LaneProofs.cons n197 LaneProofs.nil))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n199 : SubRefuteFrom 53687296050 (inpA 1189) 5 := prove_submat1 (target := 2147622928) (ngoal := 51539673122) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n200 : SubRefuteFrom 57982283190 (inpA 1447) 7 := prove_submat1 (target := 2147639568) (ngoal := 55834643622) (m60 := 1152921504606846975) (guard := 32) (binit := 33) (lanes := [(53687296050,6)]) (As := [inpA 1189]) (LaneProofs.cons n199 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n201 : SubRefuteFrom 56707206452 (inpA 1335) 6 := prove_submat1 (target := 604127504) (ngoal := 56103078948) (m60 := 18014398509481983) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n202 : SubRefuteFrom 839065650 (inpA 1173) 5 := prove_submat1 (target := 537010192) (ngoal := 302055458) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n203 : SubRefuteFrom 839068850 (inpA 1175) 6 := prove_submat1 (target := 537010192) (ngoal := 302058658) (m60 := 4294967295) (guard := 32) (binit := 32) (lanes := [(839065650,6)]) (As := [inpA 1173]) (LaneProofs.cons n202 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n204 : SubRefuteFrom 54525952050 (inpA 1201) 5 := prove_submat1 (target := 2684354576) (ngoal := 51841597474) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n205 : SubRefuteFrom 54525955250 (inpA 1203) 6 := prove_submat1 (target := 2684354576) (ngoal := 51841600674) (m60 := 134217727) (guard := 32) (binit := 32) (lanes := [(54525952050,6)]) (As := [inpA 1201]) (LaneProofs.cons n204 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n206 : SubRefuteFrom 54526156850 (inpA 1205) 6 := prove_submat1 (target := 2684493840) (ngoal := 51841663010) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n207 : SubRefuteFrom 41439725952 (inpA 434) 5 := transportAFast [(5,33),(33,32),(32,1),(5,4),(17,29),(17,28),(17,13),(13,27),(17,26),(16,25),(13,24),(17,23),(16,22),(13,21),(17,20),(16,19),(13,18),(13,15),(13,14),(1,35),(1,11),(1,10),(5,31),(4,34),(1,9),(5,8),(4,7),(1,6),(1,3),(1,2)] (by decide +kernel) n199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n208 : SubRefuteFrom 41439881600 (inpA 438) 6 := prove_submat1 (target := 2751619328) (ngoal := 38688262272) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(41439725952,6)]) (As := [inpA 434]) (LaneProofs.cons n207 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n209 : SubRefuteFrom 54526156800 (inpA 1204) 5 := transportAFast [(23,35),(11,34),(23,33),(23,18),(11,32),(17,31),(17,12),(18,30),(23,29),(6,28),(11,27),(12,26),(17,25),(18,24),(17,19),(11,7),(6,22),(7,21),(12,20),(11,16),(6,15),(7,14),(6,10),(7,9),(6,8)] (by decide +kernel) n89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n210 : SubRefuteFrom 54526160000 (inpA 1206) 6 := prove_submat1 (target := 2684493824) (ngoal := 51841666176) (m60 := 4294967295) (guard := 32) (binit := 32) (lanes := [(54526156800,6)]) (As := [inpA 1204]) (LaneProofs.cons n209 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n211 : SubRefuteFrom 58888252854 (inpA 1463) 9 := prove_submat1 (target := 2751619344) (ngoal := 56136633510) (m60 := 0xffffffffffffffffffffffff) (guard := 2233928386592) (binit := 2373548910753) (lanes := [(57982283190,8),(56707206452,7),(839068850,7),(54525955250,7),(54526156850,7),(41439881600,7),(54526160000,7)]) (As := [inpA 1447,inpA 1335,inpA 1175,inpA 1203,inpA 1205,inpA 438,inpA 1206]) (LaneProofs.cons n200 (LaneProofs.cons n201 (LaneProofs.cons n203 (LaneProofs.cons n205 (LaneProofs.cons n206 (LaneProofs.cons n208 (LaneProofs.cons n210 LaneProofs.nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n212 : SubRefuteFrom 38168309760 (inpA 244) 6 := transportAFast [(20,35),(20,34),(20,33),(20,8),(8,18),(18,32),(14,31),(20,30),(8,12),(18,6),(12,29),(6,28),(14,27),(20,26),(8,25),(18,24),(8,19),(12,23),(6,22),(14,21),(12,7),(8,17),(7,16),(6,15),(8,11),(7,10),(6,9)] (by decide +kernel) n81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n213 : SubRefuteFrom 38168312000 (inpA 246) 7 := prove_submat1 (target := 3758235648) (ngoal := 34410076352) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(38168309760,7)]) (As := [inpA 244]) (LaneProofs.cons n212 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n214 : SubRefuteFrom 42530404800 (inpA 502) 8 := prove_submat1 (target := 3825361152) (ngoal := 38705043648) (m60 := 0xffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(38168312000,8)]) (As := [inpA 246]) (LaneProofs.cons n213 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n215 : SubRefuteFrom 38168309795 (inpA 245) 7 := transportAFast [(10,9),(9,8),(8,5),(4,3),(5,11),(4,2),(3,1),(2,0),(1,7),(0,6)] (by decide +kernel) n213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n216 : SubRefuteFrom 42530404839 (inpA 503) 9 := prove_submat1 (target := 3825361152) (ngoal := 38705043687) (m60 := 0xffffffffffffffffffffffff) (guard := 2080) (binit := 2144) (lanes := [(42530404800,9),(38168309795,8)]) (As := [inpA 502,inpA 245]) (LaneProofs.cons n214 (LaneProofs.cons n215 LaneProofs.nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n217 : SubRefuteFrom 55616679987 (inpA 1269) 8 := prove_submat1 (target := 3758235664) (ngoal := 51858444323) (m60 := 1152921504606846975) (guard := 32) (binit := 32) (lanes := [(38168309795,8)]) (As := [inpA 245]) (LaneProofs.cons n215 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n218 : SubRefuteFrom 55616683200 (inpA 1270) 8 := prove_submat1 (target := 3758235648) (ngoal := 51858447552) (m60 := 36028797018963967) (guard := 32) (binit := 32) (lanes := [(38168312000,8)]) (As := [inpA 246]) (LaneProofs.cons n213 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n219 : SubRefuteFrom 55616474355 (inpA 1267) 7 := prove_submat1 (target := 3758096400) (ngoal := 51858377955) (m60 := 281474976710655) (guard := 32) (binit := 32) (lanes := [(54525955250,7)]) (As := [inpA 1203]) (LaneProofs.cons n205 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n220 : SubRefuteFrom 855850227 (inpA 1239) 7 := prove_submat1 (target := 537010192) (ngoal := 318840035) (m60 := 281474976710655) (guard := 32) (binit := 32) (lanes := [(839068850,7)]) (As := [inpA 1175]) (LaneProofs.cons n203 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n221 : SubRefuteFrom 54761045235 (inpA 1255) 7 := prove_submat1 (target := 3221364752) (ngoal := 51539680483) (m60 := 36028797018963967) (guard := 32) (binit := 33) (lanes := [(53687296050,6)]) (As := [inpA 1189]) (LaneProofs.cons n199 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n222 : SubRefuteFrom 52613553265 (inpA 1127) 6 := transportAFast [(30,31),(27,26),(27,24),(26,23),(24,22),(24,21),(23,20),(22,19),(21,18),(20,17),(19,16),(18,15),(17,29),(16,28),(15,14),(14,13),(13,12),(12,25),(6,7),(0,1)] (by decide +kernel) n205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n223 : SubRefuteFrom 56908537205 (inpA 1383) 7 := prove_submat1 (target := 1073889552) (ngoal := 55834647653) (m60 := 36028797018963967) (guard := 32) (binit := 32) (lanes := [(52613553265,7)]) (As := [inpA 1127]) (LaneProofs.cons n222 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n224 : SubRefuteFrom 57797512565 (inpA 1395) 7 := transportAFast [(17,16),(16,29),(17,28),(16,12),(12,27),(14,26),(17,25),(16,24),(12,23),(14,22),(17,21),(16,20),(12,19),(14,18),(12,15),(12,13)] (by decide +kernel) n223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n225 : SubRefuteFrom 42530402343 (inpA 501) 7 := prove_submat1 (target := 3825360896) (ngoal := 38705041447) (m60 := 9223372036854775807) (guard := 32) (binit := 31) (lanes := [(38168309795,8)]) (As := [inpA 245]) (LaneProofs.cons n215 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n226 : SubRefuteFrom 58888252800 (inpA 1462) 7 := prove_submat1 (target := 2751619328) (ngoal := 56136633472) (m60 := 9223372036854775807) (guard := 32) (binit := 32) (lanes := [(54526160000,7)]) (As := [inpA 1206]) (LaneProofs.cons n210 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n227 : RootFree 59978776055 (inpA 1527) 11 [1056964608,258048,4032,63,67645734912,2181570690,17452565520,4363141380,1090785345] := prove_rootFree1 (target := 3825361168) (ngoal := 56153414887) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 0x20820820820820820) (binit := 0x238e38e38e38a2861) (lanes := [(58888252854,10),(42530404839,10),(55616679987,9),(55616683200,9),(55616474355,8),(855850227,8),(54761045235,8),(56908537205,8),(57797512565,8),(42530402343,8),(58888252800,8)]) (As := [inpA 1463,inpA 503,inpA 1269,inpA 1270,inpA 1267,inpA 1239,inpA 1255,inpA 1383,inpA 1395,inpA 501,inpA 1462]) (LaneProofs.cons n211 (LaneProofs.cons n216 (LaneProofs.cons n217 (LaneProofs.cons n218 (LaneProofs.cons n219 (LaneProofs.cons n220 (LaneProofs.cons n221 (LaneProofs.cons n223 (LaneProofs.cons n224 (LaneProofs.cons n225 (LaneProofs.cons n226 LaneProofs.nil))))))))))) (by decide +kernel)
lemma n228 : RootFree 59978776055 (inpA 1527) 11 [258048,4032,63,67645734912,2181570690,17452565520,4363141380,1090785345] := rootFree_split 1056964608 (by decide +kernel) n198 n227
lemma n229 : RootFree 59978776055 (inpA 1527) 11 [4032,63,67645734912,2181570690,17452565520,4363141380,1090785345] := rootFree_split 258048 (by decide +kernel) n175 n228
lemma n230 : RootFree 59978776055 (inpA 1527) 11 [63,67645734912,2181570690,17452565520,4363141380,1090785345] := rootFree_split 4032 (by decide +kernel) n133 n229
lemma n231 : RootFree 59978776055 (inpA 1527) 11 [67645734912,2181570690,17452565520,4363141380,1090785345] := rootFree_split 63 (by decide +kernel) n122 n230
lemma n232 : RootFree 59978776055 (inpA 1527) 11 [2181570690,17452565520,4363141380,1090785345] := rootFree_split 67645734912 (by decide +kernel) n118 n231
lemma n233 : RootFree 59978776055 (inpA 1527) 11 [17452565520,4363141380,1090785345] := rootFree_split 2181570690 (by decide +kernel) n114 n232
lemma n234 : RootFree 59978776055 (inpA 1527) 11 [4363141380,1090785345] := rootFree_split 17452565520 (by decide +kernel) n113 n233
lemma n235 : RootFree 59978776055 (inpA 1527) 11 [1090785345] := rootFree_split 4363141380 (by decide +kernel) n112 n234
lemma n236 : RootFree 59978776055 (inpA 1527) 11 [] := rootFree_split 1090785345 (by decide +kernel) n111 n235
lemma n237 : SubRefuteFrom 59978776055 (inpA 1527) 11 := subRefuteFrom_of_rootFree n236
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n238 : RootFree 68702961663 (inpA 2039) 12 [] := prove_rootFree1 (target := 12549546256) (ngoal := 56153415407) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(59978776055,12)]) (As := [inpA 1527]) (LaneProofs.cons n237 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n239 : RootFree 33806219231 (inpA 2022) 11 [] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n240 : RootFree 33806219231 (inpA 2021) 11 [63] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n241 : RootFree 33806219231 (inpA 2019) 11 [4032,63] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n242 : RootFree 33806219231 (inpA 1991) 11 [258048,4032,63] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n243 : SubRefuteFrom 22900899861 (inpA 1313) 7 := transportAFast [(5,34),(5,0),(0,33),(5,4),(4,32),(0,23),(23,31),(5,18),(18,30),(5,22),(23,27),(22,26),(18,25),(18,21),(18,20),(18,19),(5,3),(4,29),(3,2),(2,24),(0,28)] (by decide +kernel) n25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n244 : SubRefuteFrom 25082032151 (inpA 1445) 9 := prove_submat1 (target := 3288358928) (ngoal := 21793673223) (m60 := 1152921504606846975) (guard := 32) (binit := 33) (lanes := [(22900899861,8)]) (As := [inpA 1313]) (LaneProofs.cons n243 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n245 : SubRefuteFrom 33806217247 (inpA 1957) 10 := prove_submat1 (target := 12012544016) (ngoal := 21793673231) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(25082032151,10)]) (As := [inpA 1445]) (LaneProofs.cons n244 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n246 : RootFree 33806219231 (inpA 1959) 11 [67645734912,258048,4032,63] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(33806217247,11)]) (As := [inpA 1957]) (LaneProofs.cons n245 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n247 : SubRefuteFrom 32715571230 (inpA 1825) 8 := transportAFast [(33,13),(13,25),(13,32),(13,30),(13,17),(17,29),(25,35),(13,27),(17,26),(13,24),(17,23),(13,22),(17,21),(13,20),(17,19),(13,18),(13,12),(12,11),(11,10),(10,9),(9,8),(8,7),(7,6),(6,3),(5,2),(3,16),(2,28),(1,34)] (by decide +kernel) n116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n248 : RootFree 33806219231 (inpA 1895) 11 [1090785345,67645734912,258048,4032,63] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 34) (lanes := [(32715571230,9)]) (As := [inpA 1825]) (LaneProofs.cons n247 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n249 : SubRefuteFrom 15267267456 (inpA 674) 6 := transportAFast [(26,33),(20,32),(8,31),(26,21),(21,30),(20,29),(8,28),(21,24),(20,23),(8,22),(9,25),(8,19)] (by decide +kernel) n3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n250 : SubRefuteFrom 15267324800 (inpA 678) 7 := prove_submat1 (target := 10938802432) (ngoal := 4328522368) (m60 := 4294967295) (guard := 32) (binit := 32) (lanes := [(15267267456,7)]) (As := [inpA 674]) (LaneProofs.cons n249 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n251 : SubRefuteFrom 7633661952 (inpA 228) 6 := transportAFast [(23,17),(17,29),(29,32),(23,31),(17,30),(17,18),(23,28),(18,27),(17,26),(18,22),(17,21),(18,20),(17,16),(16,15),(15,14),(14,19),(12,25)] (by decide +kernel) n45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n252 : SubRefuteFrom 14176748352 (inpA 610) 6 := transportAFast [(26,33),(26,8),(20,32),(8,31),(26,21),(21,30),(21,9),(20,29),(8,28),(21,24),(20,23),(8,22),(9,25),(8,19),(6,7)] (by decide +kernel) n3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n253 : SubRefuteFrom 16357848000 (inpA 742) 9 := prove_submat1 (target := 12012544256) (ngoal := 4345303744) (m60 := 9223372036854775807) (guard := 133152) (binit := 141473) (lanes := [(15267324800,8),(7633661952,7),(14176748352,7)]) (As := [inpA 678,inpA 228,inpA 610]) (LaneProofs.cons n250 (LaneProofs.cons n251 (LaneProofs.cons n252 LaneProofs.nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n254 : SubRefuteFrom 33806219200 (inpA 1766) 10 := prove_submat1 (target := 12012544256) (ngoal := 21793674944) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(16357848000,10)]) (As := [inpA 742]) (LaneProofs.cons n253 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n255 : RootFree 33806219231 (inpA 1767) 11 [2181570690,1090785345,67645734912,258048,4032,63] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(33806219200,11)]) (As := [inpA 1766]) (LaneProofs.cons n254 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n256 : SubRefuteFrom 30534534940 (inpA 1315) 7 := transportAFast [(33,29),(28,25),(28,32),(29,27),(28,16),(27,17),(25,13),(25,26),(17,15),(16,14),(15,12),(14,11),(13,10),(12,9),(11,8),(10,34),(9,35),(8,31),(3,5),(1,2)] (by decide +kernel) n157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n257 : SubRefuteFrom 13086229248 (inpA 290) 4 := transportAFast [(19,25),(25,33),(19,32),(25,31),(19,30),(19,21),(19,27),(25,29),(21,28),(21,24),(21,23),(21,22),(19,18),(19,17),(18,16),(17,15),(16,14),(15,13),(14,12),(13,11),(12,10),(11,9),(10,8),(9,20),(8,26)] (by decide +kernel) n2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n258 : SubRefuteFrom 15267266560 (inpA 416) 4 := transportAFast [(27,33),(25,32),(26,31),(27,21),(26,19),(25,20),(21,30),(20,29),(19,28),(21,24),(20,23),(19,22)] (by decide +kernel) n2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n259 : SubRefuteFrom 15267267456 (inpA 418) 6 := prove_submat1 (target := 10938745088) (ngoal := 4328522368) (m60 := 1048575) (guard := 2080) (binit := 2145) (lanes := [(13086229248,5),(15267266560,5)]) (As := [inpA 290,inpA 416]) (LaneProofs.cons n257 (LaneProofs.cons n258 LaneProofs.nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n260 : SubRefuteFrom 15267267470 (inpA 419) 7 := prove_submat1 (target := 10938745088) (ngoal := 4328522382) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(15267267456,7)]) (As := [inpA 418]) (LaneProofs.cons n259 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n261 : SubRefuteFrom 32715573120 (inpA 1442) 7 := transportAFast [(2,34),(2,30),(2,3),(26,33),(3,29),(2,28),(3,24),(2,23),(3,22),(2,21),(3,20),(2,19),(3,18),(2,17),(3,16),(2,15),(3,14),(2,13),(9,25),(8,31),(3,12),(2,11),(1,10),(3,6),(2,5),(1,4)] (by decide +kernel) n260
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n262 : SubRefuteFrom 32715571230 (inpA 1441) 7 := transportAFast [(33,13),(13,25),(13,32),(13,30),(13,17),(17,29),(25,35),(13,27),(17,26),(13,24),(17,23),(13,22),(17,21),(13,20),(17,19),(13,18),(13,12),(12,11),(11,10),(10,9),(9,8),(8,7),(7,6),(6,3),(5,2),(3,16),(2,28),(1,34)] (by decide +kernel) n157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n263 : SubRefuteFrom 28353496730 (inpA 1187) 6 := transportAFast [(33,26),(32,31),(31,8),(8,27),(27,25),(26,35),(27,29),(26,23),(25,11),(11,22),(23,21),(22,20),(21,19),(20,18),(19,17),(18,16),(17,15),(16,14),(15,13),(14,12),(13,9),(12,7),(11,5),(7,34),(9,28),(8,4),(7,10),(5,3),(5,2),(4,30),(3,24),(2,1),(1,6)] (by decide +kernel) n191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n264 : SubRefuteFrom 503318430 (inpA 1411) 6 := transportAFast [(33,31),(33,27),(31,23),(25,22),(27,21),(25,24),(27,29),(25,28),(24,20),(23,19),(22,18),(21,17),(20,16),(19,15),(18,14),(17,13),(16,12),(15,9),(14,7),(13,5),(12,4),(9,3),(7,6),(9,11),(7,10),(6,2),(5,1),(4,30),(3,35),(2,32),(1,34)] (by decide +kernel) n191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n265 : SubRefuteFrom 32715573150 (inpA 1443) 9 := prove_submat1 (target := 10938745104) (ngoal := 21776828046) (m60 := 1152921504606846975) (guard := 34905131040) (binit := 37086435425) (lanes := [(30534534940,8),(15267267470,8),(32715573120,8),(32715571230,8),(28353496730,7),(503318430,7)]) (As := [inpA 1315,inpA 419,inpA 1442,inpA 1441,inpA 1187,inpA 1411]) (LaneProofs.cons n256 (LaneProofs.cons n260 (LaneProofs.cons n261 (LaneProofs.cons n262 (LaneProofs.cons n263 (LaneProofs.cons n264 LaneProofs.nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n266 : RootFree 33806219231 (inpA 1511) 11 [4363141380,2181570690,1090785345,67645734912,258048,4032,63] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(32715573150,10)]) (As := [inpA 1443]) (LaneProofs.cons n265 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n267 : SubRefuteFrom 23991418902 (inpA 417) 7 := transportAFast [(28,34),(28,24),(28,29),(24,33),(29,32),(28,22),(22,31),(22,18),(18,23),(24,30),(23,27),(22,26),(18,25),(18,21),(18,20),(18,19),(3,2),(2,0),(0,5),(0,1)] (by decide +kernel) n25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n268 : SubRefuteFrom 23991509014 (inpA 421) 8 := prove_submat1 (target := 2214617104) (ngoal := 21776891910) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(23991418902,8)]) (As := [inpA 417]) (LaneProofs.cons n267 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n269 : RootFree 33806219231 (inpA 999) 11 [8726282760,4363141380,2181570690,1090785345,67645734912,258048,4032,63] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 34) (lanes := [(23991509014,9)]) (As := [inpA 421]) (LaneProofs.cons n268 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n270 : SubRefuteFrom 7633661952 (inpA 484) 5 := prove_submat1 (target := 3288358912) (ngoal := 4345303040) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n271 : SubRefuteFrom 7633661959 (inpA 485) 6 := prove_submat1 (target := 3288358912) (ngoal := 4345303047) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(7633661952,6)]) (As := [inpA 484]) (LaneProofs.cons n270 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n272 : SubRefuteFrom 25082032128 (inpA 1508) 6 := prove_submat1 (target := 3288358912) (ngoal := 21793673216) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(7633661952,6)]) (As := [inpA 484]) (LaneProofs.cons n270 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n273 : SubRefuteFrom 23991418902 (inpA 1441) 5 := transportAFast [(33,32),(32,28),(28,35),(27,26),(26,29),(5,3),(4,31),(3,2),(2,25)] (by decide +kernel) n204
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n274 : SubRefuteFrom 22900899861 (inpA 1377) 5 := transportAFast [(33,32),(32,28),(30,4),(28,35),(27,26),(26,29),(24,5),(5,3),(4,31),(3,2),(2,25),(0,1)] (by decide +kernel) n204
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n275 : SubRefuteFrom 7633633287 (inpA 481) 4 := prove_submat1 (target := 3288334336) (ngoal := 4345298951) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n276 : SubRefuteFrom 25081937943 (inpA 1505) 6 := prove_submat1 (target := 3288334352) (ngoal := 21793603591) (m60 := 4294967295) (guard := 133152) (binit := 137248) (lanes := [(23991418902,6),(22900899861,6),(7633633287,5)]) (As := [inpA 1441,inpA 1377,inpA 481]) (LaneProofs.cons n273 (LaneProofs.cons n274 (LaneProofs.cons n275 LaneProofs.nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n277 : SubRefuteFrom 369188886 (inpA 1413) 5 := transportAFast [(33,30),(32,29),(29,28),(30,27),(29,26),(28,5),(27,25),(26,17),(25,35),(17,15),(5,1),(15,14),(14,13),(13,31),(5,3),(3,2),(2,16),(1,34)] (by decide +kernel) n199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n278 : SubRefuteFrom 25082032151 (inpA 1509) 8 := prove_submat1 (target := 3288358928) (ngoal := 21793673223) (m60 := 1152921504606846975) (guard := 34905131040) (binit := 37086697569) (lanes := [(7633661959,7),(25082032128,7),(25081937943,7),(23991418902,6),(22900899861,6),(369188886,6)]) (As := [inpA 485,inpA 1508,inpA 1505,inpA 1441,inpA 1377,inpA 1413]) (LaneProofs.cons n271 (LaneProofs.cons n272 (LaneProofs.cons n276 (LaneProofs.cons n273 (LaneProofs.cons n274 (LaneProofs.cons n277 LaneProofs.nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n279 : SubRefuteFrom 28353495066 (inpA 1697) 5 := transportAFast [(33,13),(13,5),(13,17),(17,28),(5,35),(13,27),(17,26),(5,25),(13,24),(17,23),(5,22),(13,21),(17,20),(5,19),(13,18),(13,15),(13,14),(5,3),(3,16),(1,34)] (by decide +kernel) n199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n280 : SubRefuteFrom 28353601562 (inpA 1701) 6 := prove_submat1 (target := 10871676944) (ngoal := 17481924618) (m60 := 68719476735) (guard := 32) (binit := 32) (lanes := [(28353495066,6)]) (As := [inpA 1697]) (LaneProofs.cons n279 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n281 : SubRefuteFrom 27263078425 (inpA 1637) 5 := prove_submat1 (target := 9797926928) (ngoal := 17465151497) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n282 : SubRefuteFrom 29444124699 (inpA 1765) 7 := prove_submat1 (target := 11945418768) (ngoal := 17498705931) (m60 := 9223372036854775807) (guard := 2080) (binit := 2144) (lanes := [(28353601562,7),(27263078425,6)]) (As := [inpA 1701,inpA 1637]) (LaneProofs.cons n280 (LaneProofs.cons n281 LaneProofs.nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n283 : SubRefuteFrom 32715694110 (inpA 1957) 7 := prove_submat1 (target := 10938802192) (ngoal := 21776891918) (m60 := 0xffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(28353601562,7)]) (As := [inpA 1701]) (LaneProofs.cons n280 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n284 : SubRefuteFrom 6543138816 (inpA 420) 4 := prove_submat1 (target := 2214617088) (ngoal := 4328521728) (m60 := 255) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n285 : SubRefuteFrom 15267323904 (inpA 932) 5 := prove_submat1 (target := 10938802176) (ngoal := 4328521728) (m60 := 16383) (guard := 32) (binit := 32) (lanes := [(6543138816,5)]) (As := [inpA 420]) (LaneProofs.cons n284 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n286 : SubRefuteFrom 15267323918 (inpA 933) 6 := prove_submat1 (target := 10938802176) (ngoal := 4328521742) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(15267323904,6)]) (As := [inpA 932]) (LaneProofs.cons n285 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n287 : SubRefuteFrom 16357847055 (inpA 997) 7 := prove_submat1 (target := 12012544000) (ngoal := 4345303055) (m60 := 0xffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(7633661959,7),(15267323918,7)]) (As := [inpA 485,inpA 933]) (LaneProofs.cons n271 (LaneProofs.cons n286 LaneProofs.nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n288 : SubRefuteFrom 33806217216 (inpA 2020) 7 := prove_submat1 (target := 12012544000) (ngoal := 21793673216) (m60 := 72057594037927935) (guard := 32) (binit := 32) (lanes := [(25082032128,7)]) (As := [inpA 1508]) (LaneProofs.cons n272 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n289 : SubRefuteFrom 31625052189 (inpA 1889) 6 := transportAFast [(33,13),(25,32),(25,31),(25,30),(25,17),(17,29),(25,27),(13,35),(17,26),(13,24),(17,23),(13,22),(17,21),(13,20),(17,19),(13,18),(13,12),(12,11),(11,10),(10,9),(9,8),(8,7),(7,6),(6,3),(5,2),(3,16),(2,28),(1,0),(0,34)] (by decide +kernel) n206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n290 : SubRefuteFrom 33806217247 (inpA 2021) 9 := prove_submat1 (target := 12012544016) (ngoal := 21793673231) (m60 := 0x7ffffffffffffffffffffffff) (guard := 34905131040) (binit := 37069658208) (lanes := [(25082032151,9),(29444124699,8),(32715694110,8),(16357847055,8),(33806217216,8),(31625052189,7)]) (As := [inpA 1509,inpA 1765,inpA 1957,inpA 997,inpA 2020,inpA 1889]) (LaneProofs.cons n278 (LaneProofs.cons n282 (LaneProofs.cons n283 (LaneProofs.cons n287 (LaneProofs.cons n288 (LaneProofs.cons n289 LaneProofs.nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n291 : SubRefuteFrom 30534533148 (inpA 1825) 5 := transportAFast [(1,25),(25,34),(13,33),(1,32),(1,5),(5,29),(25,31),(13,30),(17,27),(5,26),(13,24),(17,23),(5,22),(13,21),(17,20),(5,19),(13,18),(13,15),(13,14),(5,3),(3,16),(1,28),(1,2)] (by decide +kernel) n202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n292 : SubRefuteFrom 469763868 (inpA 1795) 5 := transportAFast [(27,29),(17,26),(17,15),(15,12),(14,11),(11,10),(12,9),(11,8),(10,1),(9,25),(8,13),(5,3),(3,28),(1,16),(1,2)] (by decide +kernel) n202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n293 : SubRefuteFrom 30534534912 (inpA 1826) 4 := prove_submat1 (target := 8791261440) (ngoal := 21743273472) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n294 : SubRefuteFrom 21810380820 (inpA 1313) 4 := prove_submat1 (target := 67108880) (ngoal := 21743271940) (m60 := 255) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n295 : SubRefuteFrom 402654744 (inpA 1539) 4 := transportAFast [(33,31),(31,30),(31,29),(30,27),(29,25),(27,26),(26,24),(25,23),(24,22),(23,21),(22,20),(21,19),(20,18),(19,17),(18,16),(17,15),(16,14),(15,13),(14,12),(13,11),(12,10),(11,9),(10,34),(9,32),(2,3)] (by decide +kernel) n294
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n296 : SubRefuteFrom 30534534940 (inpA 1827) 7 := prove_submat1 (target := 8791261456) (ngoal := 21743273484) (m60 := 34359738367) (guard := 545392672) (binit := 579479649) (lanes := [(30534533148,6),(469763868,6),(30534534912,5),(21810380820,5),(402654744,5)]) (As := [inpA 1825,inpA 1795,inpA 1826,inpA 1313,inpA 1539]) (LaneProofs.cons n291 (LaneProofs.cons n292 (LaneProofs.cons n293 (LaneProofs.cons n294 (LaneProofs.cons n295 LaneProofs.nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n297 : SubRefuteFrom 27262977625 (inpA 1635) 6 := prove_submat1 (target := 9797894160) (ngoal := 17465083465) (m60 := 4294967295) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n298 : SubRefuteFrom 14176748352 (inpA 866) 5 := prove_submat1 (target := 9865003264) (ngoal := 4311745088) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n299 : SubRefuteFrom 31625054016 (inpA 1890) 6 := prove_submat1 (target := 9865003264) (ngoal := 21760050752) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(14176748352,6)]) (As := [inpA 866]) (LaneProofs.cons n298 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n300 : SubRefuteFrom 486541149 (inpA 1859) 6 := transportAFast [(27,29),(5,17),(5,26),(17,11),(17,24),(17,23),(17,22),(17,21),(17,20),(17,19),(17,18),(5,15),(15,14),(14,12),(12,9),(12,8),(11,6),(9,25),(8,13),(6,3),(6,7),(5,2),(3,28),(2,16),(1,0),(0,10)] (by decide +kernel) n203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n301 : SubRefuteFrom 14176747533 (inpA 865) 5 := transportAFast [(13,12),(12,33),(12,17),(13,32),(17,31),(12,19),(13,18),(19,30),(18,23),(23,29),(17,28),(12,27),(13,26),(19,25),(18,24),(17,22),(12,21),(13,20),(12,16),(13,15),(12,14),(10,9),(9,8),(8,5),(5,4),(5,3),(5,2),(4,1),(3,7),(2,6),(1,0),(0,11)] (by decide +kernel) n89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n302 : SubRefuteFrom 31625054045 (inpA 1891) 8 := prove_submat1 (target := 9865003280) (ngoal := 21760050765) (m60 := 1152921504606846975) (guard := 34905131040) (binit := 37069658146) (lanes := [(22900899861,6),(30534534940,8),(27262977625,7),(31625054016,7),(486541149,7),(14176747533,6)]) (As := [inpA 1377,inpA 1827,inpA 1635,inpA 1890,inpA 1859,inpA 865]) (LaneProofs.cons n274 (LaneProofs.cons n296 (LaneProofs.cons n297 (LaneProofs.cons n299 (LaneProofs.cons n300 (LaneProofs.cons n301 LaneProofs.nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n303 : SubRefuteFrom 32715573150 (inpA 1955) 8 := transportAFast [(30,31),(24,25),(6,7),(0,1)] (by decide +kernel) n302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n304 : SubRefuteFrom 520222687 (inpA 1991) 8 := prove_submat1 (target := 201384208) (ngoal := 318838479) (m60 := 0x7ffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(486541149,7)]) (As := [inpA 1859]) (LaneProofs.cons n300 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n305 : SubRefuteFrom 32715696000 (inpA 1958) 7 := prove_submat1 (target := 10938802432) (ngoal := 21776893568) (m60 := 0xffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(15267323904,6)]) (As := [inpA 932]) (LaneProofs.cons n285 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n306 : RootFree 33806219231 (inpA 2023) 11 [17452565520,8726282760,4363141380,2181570690,1090785345,67645734912,258048,4032,63] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 585610922974906400) (binit := 640511946986760353) (lanes := [(33806217247,10),(31625054045,9),(32715573150,9),(25082032151,9),(520222687,9),(32715696000,8),(32715694110,8),(29444124699,8),(16357847055,8),(33806217216,8)]) (As := [inpA 2021,inpA 1891,inpA 1955,inpA 1509,inpA 1991,inpA 1958,inpA 1957,inpA 1765,inpA 997,inpA 2020]) (LaneProofs.cons n290 (LaneProofs.cons n302 (LaneProofs.cons n303 (LaneProofs.cons n278 (LaneProofs.cons n304 (LaneProofs.cons n305 (LaneProofs.cons n283 (LaneProofs.cons n282 (LaneProofs.cons n287 (LaneProofs.cons n288 LaneProofs.nil)))))))))) (by decide +kernel)
lemma n307 : RootFree 33806219231 (inpA 2023) 11 [8726282760,4363141380,2181570690,1090785345,67645734912,258048,4032,63] := rootFree_split 17452565520 (by decide +kernel) n269 n306
lemma n308 : RootFree 33806219231 (inpA 2023) 11 [4363141380,2181570690,1090785345,67645734912,258048,4032,63] := rootFree_split 8726282760 (by decide +kernel) n266 n307
lemma n309 : RootFree 33806219231 (inpA 2023) 11 [2181570690,1090785345,67645734912,258048,4032,63] := rootFree_split 4363141380 (by decide +kernel) n255 n308
lemma n310 : RootFree 33806219231 (inpA 2023) 11 [1090785345,67645734912,258048,4032,63] := rootFree_split 2181570690 (by decide +kernel) n248 n309
lemma n311 : RootFree 33806219231 (inpA 2023) 11 [67645734912,258048,4032,63] := rootFree_split 1090785345 (by decide +kernel) n246 n310
lemma n312 : RootFree 33806219231 (inpA 2023) 11 [258048,4032,63] := rootFree_split 67645734912 (by decide +kernel) n242 n311
lemma n313 : RootFree 33806219231 (inpA 2023) 11 [4032,63] := rootFree_split 258048 (by decide +kernel) n241 n312
lemma n314 : RootFree 33806219231 (inpA 2023) 11 [63] := rootFree_split 4032 (by decide +kernel) n240 n313
lemma n315 : RootFree 33806219231 (inpA 2023) 11 [] := rootFree_split 63 (by decide +kernel) n239 n314
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n316 : RootFree 33806219231 (inpA 1847) 11 [1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n317 : RootFree 33806219231 (inpA 1719) 11 [2181570690,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n318 : RootFree 33806219231 (inpA 1463) 11 [4363141380,2181570690,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n319 : RootFree 33806219231 (inpA 951) 11 [8726282760,4363141380,2181570690,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n320 : SubRefuteFrom 22548664341 (inpA 1316) 7 := transportAFast [(0,34),(0,5),(5,33),(5,4),(0,32),(4,31),(5,30),(5,27),(5,26),(5,25),(5,21),(0,20),(21,19),(20,17),(19,16),(4,15),(17,14),(16,24),(15,13),(14,29),(13,12),(12,28),(5,3),(4,18),(3,2),(2,23),(0,22)] (by decide +kernel) n25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n321 : SubRefuteFrom 22548665685 (inpA 1318) 8 := prove_submat1 (target := 1073758480) (ngoal := 21474907205) (m60 := 4294967295) (guard := 32) (binit := 32) (lanes := [(22548664341,8)]) (As := [inpA 1316]) (LaneProofs.cons n320 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n322 : RootFree 33806219231 (inpA 1974) 11 [17452565520,8726282760,4363141380,2181570690,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 34) (lanes := [(22548665685,9)]) (As := [inpA 1318]) (LaneProofs.cons n321 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n323 : SubRefuteFrom 31138633565 (inpA 1829) 9 := transportAFast [(31,33),(27,23),(23,22),(23,20),(23,19),(22,18),(21,17),(20,15),(19,11),(18,10),(17,9),(15,13),(13,8),(11,7),(10,28),(9,25),(8,26),(7,6),(6,24),(1,3)] (by decide +kernel) n244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n324 : RootFree 33806219231 (inpA 1973) 11 [63,17452565520,8726282760,4363141380,2181570690,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(31138633565,10)]) (As := [inpA 1829]) (LaneProofs.cons n323 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n325 : SubRefuteFrom 31138631709 (inpA 1825) 8 := transportAFast [(33,13),(13,25),(13,32),(13,31),(13,30),(13,27),(27,26),(26,24),(25,23),(24,22),(23,21),(22,20),(21,19),(20,18),(19,15),(18,14),(15,12),(13,5),(15,17),(14,29),(13,11),(12,35),(11,10),(10,9),(9,8),(8,7),(7,6),(6,3),(5,2),(3,16),(2,28),(1,0),(0,34)] (by decide +kernel) n116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n326 : RootFree 33806219231 (inpA 1971) 11 [4032,63,17452565520,8726282760,4363141380,2181570690,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 34) (lanes := [(31138631709,9)]) (As := [inpA 1825]) (LaneProofs.cons n325 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n327 : SubRefuteFrom 7633661952 (inpA 404) 6 := transportAFast [(23,19),(19,32),(23,31),(18,30),(19,29),(23,28),(18,27),(19,26),(18,22),(19,21),(18,20),(16,15),(15,14),(14,17)] (by decide +kernel) n45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n328 : SubRefuteFrom 7633662400 (inpA 406) 7 := prove_submat1 (target := 3288359168) (ngoal := 4345303232) (m60 := 68719476735) (guard := 32) (binit := 32) (lanes := [(7633661952,7)]) (As := [inpA 404]) (LaneProofs.cons n327 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n329 : SubRefuteFrom 16357847040 (inpA 916) 7 := prove_submat1 (target := 12012544000) (ngoal := 4345303040) (m60 := 4294967295) (guard := 32) (binit := 32) (lanes := [(7633661952,7)]) (As := [inpA 404]) (LaneProofs.cons n327 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n330 : SubRefuteFrom 13958697792 (inpA 774) 6 := transportAFast [(19,23),(23,33),(19,18),(18,32),(23,31),(19,30),(23,28),(19,27),(23,26),(23,22),(22,21),(21,20),(20,16),(19,15),(18,14),(14,11),(16,10),(15,13),(14,17),(13,9),(11,8),(10,7),(9,25),(8,29),(7,6),(6,24)] (by decide +kernel) n45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n331 : SubRefuteFrom 16106189760 (inpA 902) 7 := prove_submat1 (target := 11811217664) (ngoal := 4294972096) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(13958697792,7)]) (As := [inpA 774]) (LaneProofs.cons n330 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n332 : SubRefuteFrom 11995754496 (inpA 660) 4 := prove_submat1 (target := 11945418752) (ngoal := 50335744) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n333 : SubRefuteFrom 11811205824 (inpA 646) 4 := prove_submat1 (target := 11811201024) (ngoal := 4800) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n334 : SubRefuteFrom 9814708800 (inpA 534) 4 := prove_submat1 (target := 9797926912) (ngoal := 16781888) (m60 := 65535) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n335 : SubRefuteFrom 11995755200 (inpA 662) 6 := prove_submat1 (target := 11945418752) (ngoal := 50336448) (m60 := 68719476735) (guard := 133152) (binit := 137313) (lanes := [(11995754496,5),(11811205824,5),(9814708800,5)]) (As := [inpA 660,inpA 646,inpA 534]) (LaneProofs.cons n332 (LaneProofs.cons n333 (LaneProofs.cons n334 LaneProofs.nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n336 : SubRefuteFrom 14176748352 (inpA 786) 6 := transportAFast [(19,23),(23,33),(19,32),(23,31),(18,13),(19,17),(13,30),(13,12),(23,28),(18,27),(19,26),(18,22),(19,21),(18,20),(17,16),(16,15),(15,14),(14,11),(13,10),(12,9),(11,8),(10,7),(9,25),(8,29),(7,6),(6,24)] (by decide +kernel) n45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n337 : SubRefuteFrom 16357848000 (inpA 918) 9 := prove_submat1 (target := 12012544256) (ngoal := 4345303744) (m60 := 9223372036854775807) (guard := 545392672) (binit := 579475553) (lanes := [(7633662400,8),(16357847040,8),(16106189760,8),(11995755200,7),(14176748352,7)]) (As := [inpA 406,inpA 916,inpA 902,inpA 662,inpA 786]) (LaneProofs.cons n328 (LaneProofs.cons n329 (LaneProofs.cons n331 (LaneProofs.cons n335 (LaneProofs.cons n336 LaneProofs.nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n338 : RootFree 33806219231 (inpA 1943) 11 [258048,4032,63,17452565520,8726282760,4363141380,2181570690,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(16357848000,10)]) (As := [inpA 918]) (LaneProofs.cons n337 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n339 : SubRefuteFrom 31138633565 (inpA 1831) 8 := transportAFast [(14,33),(26,27),(27,23),(26,22),(23,20),(23,19),(22,18),(21,17),(20,15),(19,11),(18,10),(17,9),(15,13),(14,31),(13,8),(9,25),(11,7),(10,0),(9,12),(8,30),(7,6),(6,24),(1,16),(2,34),(1,3),(0,28)] (by decide +kernel) n278
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n340 : SubRefuteFrom 31625054045 (inpA 1843) 8 := transportAFast [(14,33),(14,26),(14,1),(1,13),(26,31),(1,27),(1,25),(1,15),(15,11),(14,10),(13,9),(9,8),(11,7),(10,0),(9,12),(8,30),(7,6),(6,24),(1,16),(2,34),(1,3),(0,28)] (by decide +kernel) n278
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n341 : SubRefuteFrom 25082032151 (inpA 1461) 8 := transportAFast [(26,30),(14,31),(12,25),(2,34),(1,16),(0,28)] (by decide +kernel) n278
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n342 : SubRefuteFrom 29444124699 (inpA 1717) 7 := transportAFast [(27,30),(15,31),(12,25),(3,34),(1,16),(0,28)] (by decide +kernel) n282
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n343 : SubRefuteFrom 11995755211 (inpA 695) 4 := prove_submat1 (target := 11945418752) (ngoal := 50336459) (m60 := 18014398509481983) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n344 : SubRefuteFrom 29444126427 (inpA 1719) 8 := prove_submat1 (target := 11945418768) (ngoal := 17498707659) (m60 := 0x7ffffffffffffffffffffff) (guard := 2080) (binit := 2272) (lanes := [(29444124699,8),(11995755211,5)]) (As := [inpA 1717,inpA 695]) (LaneProofs.cons n342 (LaneProofs.cons n343 LaneProofs.nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n345 : SubRefuteFrom 13958697805 (inpA 807) 6 := transportAFast [(33,14),(14,29),(29,26),(29,27),(26,23),(27,22),(26,21),(23,20),(21,19),(23,18),(22,17),(21,15),(20,11),(19,10),(18,9),(17,8),(15,13),(14,31),(13,6),(9,25),(11,5),(10,4),(9,12),(8,30),(7,3),(6,24),(5,2),(4,1),(3,16),(2,34),(1,0),(0,28)] (by decide +kernel) n272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n346 : SubRefuteFrom 16106189775 (inpA 935) 7 := prove_submat1 (target := 11811217664) (ngoal := 4294972111) (m60 := 9223372036854775807) (guard := 32) (binit := 32) (lanes := [(13958697805,7)]) (As := [inpA 807]) (LaneProofs.cons n345 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n347 : SubRefuteFrom 7633661959 (inpA 437) 6 := transportAFast [(33,29),(29,27),(27,23),(27,22),(26,30),(23,21),(22,20),(21,19),(20,18),(19,17),(18,15),(17,11),(15,9),(14,31),(12,25),(11,8),(10,7),(9,6),(8,5),(7,4),(6,3),(5,2),(4,1),(3,0),(2,34),(1,16),(0,28)] (by decide +kernel) n272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n348 : SubRefuteFrom 16357847055 (inpA 949) 7 := prove_submat1 (target := 12012544000) (ngoal := 4345303055) (m60 := 0xffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(7633661959,7)]) (As := [inpA 437]) (LaneProofs.cons n347 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n349 : SubRefuteFrom 7633661952 (inpA 436) 5 := transportAFast [(26,30),(14,31),(12,25)] (by decide +kernel) n270
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n350 : SubRefuteFrom 16357847040 (inpA 948) 6 := prove_submat1 (target := 12012544000) (ngoal := 4345303040) (m60 := 4294967295) (guard := 32) (binit := 32) (lanes := [(7633661952,6)]) (As := [inpA 436]) (LaneProofs.cons n349 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n351 : SubRefuteFrom 16357848000 (inpA 950) 7 := prove_submat1 (target := 12012544256) (ngoal := 4345303744) (m60 := 9223372036854775807) (guard := 32) (binit := 32) (lanes := [(16357847040,7)]) (As := [inpA 948]) (LaneProofs.cons n350 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n352 : SubRefuteFrom 22900985877 (inpA 1333) 6 := transportAFast [(29,26),(29,27),(27,23),(26,31),(1,22),(1,25),(23,21),(22,20),(21,19),(20,18),(19,17),(18,16),(17,15),(16,0),(15,14),(14,30),(1,24),(1,12),(1,11),(1,10),(1,9),(1,8),(1,7),(1,6),(1,5),(2,34),(1,3),(0,28)] (by decide +kernel) n276
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n353 : SubRefuteFrom 31625170973 (inpA 1845) 7 := prove_submat1 (target := 9865052176) (ngoal := 21760118797) (m60 := 9223372036854775807) (guard := 32) (binit := 32) (lanes := [(22900985877,7)]) (As := [inpA 1333]) (LaneProofs.cons n352 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n354 : RootFree 33806219231 (inpA 1975) 11 [67645734912,258048,4032,63,17452565520,8726282760,4363141380,2181570690,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 142971416741920) (binit := 156374986795170) (lanes := [(31138633565,9),(31625054045,9),(25082032151,9),(29444126427,9),(16106189775,8),(16357847055,8),(16357848000,8),(31625170973,8)]) (As := [inpA 1831,inpA 1843,inpA 1461,inpA 1719,inpA 935,inpA 949,inpA 950,inpA 1845]) (LaneProofs.cons n339 (LaneProofs.cons n340 (LaneProofs.cons n341 (LaneProofs.cons n344 (LaneProofs.cons n346 (LaneProofs.cons n348 (LaneProofs.cons n351 (LaneProofs.cons n353 LaneProofs.nil)))))))) (by decide +kernel)
lemma n355 : RootFree 33806219231 (inpA 1975) 11 [258048,4032,63,17452565520,8726282760,4363141380,2181570690,1056964608] := rootFree_split 67645734912 (by decide +kernel) n338 n354
lemma n356 : RootFree 33806219231 (inpA 1975) 11 [4032,63,17452565520,8726282760,4363141380,2181570690,1056964608] := rootFree_split 258048 (by decide +kernel) n326 n355
lemma n357 : RootFree 33806219231 (inpA 1975) 11 [63,17452565520,8726282760,4363141380,2181570690,1056964608] := rootFree_split 4032 (by decide +kernel) n324 n356
lemma n358 : RootFree 33806219231 (inpA 1975) 11 [17452565520,8726282760,4363141380,2181570690,1056964608] := rootFree_split 63 (by decide +kernel) n322 n357
lemma n359 : RootFree 33806219231 (inpA 1975) 11 [8726282760,4363141380,2181570690,1056964608] := rootFree_split 17452565520 (by decide +kernel) n319 n358
lemma n360 : RootFree 33806219231 (inpA 1975) 11 [4363141380,2181570690,1056964608] := rootFree_split 8726282760 (by decide +kernel) n318 n359
lemma n361 : RootFree 33806219231 (inpA 1975) 11 [2181570690,1056964608] := rootFree_split 4363141380 (by decide +kernel) n317 n360
lemma n362 : RootFree 33806219231 (inpA 1975) 11 [1056964608] := rootFree_split 2181570690 (by decide +kernel) n316 n361
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n363 : RootFree 33806219231 (inpA 2036) 11 [1090785345,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n364 : RootFree 33806219231 (inpA 2033) 11 [63,1090785345,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n365 : RootFree 33806219231 (inpA 2005) 11 [258048,63,1090785345,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n366 : SubRefuteFrom 32212256670 (inpA 929) 8 := transportAFast [(14,8),(8,33),(14,31),(14,29),(14,28),(14,27),(14,26),(14,25),(14,24),(14,23),(14,22),(14,21),(14,20),(14,19),(14,18),(14,17),(14,13),(13,11),(11,7),(9,12),(8,30),(7,6),(6,5),(5,3),(3,16),(2,34),(0,10),(0,1)] (by decide +kernel) n321
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n367 : RootFree 33806219231 (inpA 1013) 11 [67645734912,258048,63,1090785345,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 34) (lanes := [(32212256670,9)]) (As := [inpA 929]) (LaneProofs.cons n366 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n368 : SubRefuteFrom 32715573150 (inpA 1841) 9 := transportAFast [(31,30),(30,33),(16,13),(13,14),(13,12),(16,27),(16,15),(15,11),(14,10),(13,9),(12,8),(11,7),(10,28),(9,25),(8,26),(7,24),(1,0),(0,3)] (by decide +kernel) n244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n369 : RootFree 33806219231 (inpA 1909) 11 [17452565520,67645734912,258048,63,1090785345,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(32715573150,10)]) (As := [inpA 1841]) (LaneProofs.cons n368 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n370 : SubRefuteFrom 16357848000 (inpA 756) 9 := transportAFast [(26,31),(14,33),(13,27),(9,12),(8,30),(7,24)] (by decide +kernel) n337
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n371 : RootFree 33806219231 (inpA 1781) 11 [2181570690,17452565520,67645734912,258048,63,1090785345,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(16357848000,10)]) (As := [inpA 756]) (LaneProofs.cons n370 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n372 : SubRefuteFrom 30534534940 (inpA 1329) 8 := transportAFast [(33,29),(28,25),(28,32),(29,27),(28,16),(27,17),(25,13),(25,26),(17,15),(16,14),(15,12),(14,11),(13,10),(12,9),(11,8),(10,34),(9,35),(8,31),(3,5),(1,2)] (by decide +kernel) n116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n373 : RootFree 33806219231 (inpA 1525) 11 [4363141380,2181570690,17452565520,67645734912,258048,63,1090785345,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 34) (lanes := [(30534534940,9)]) (As := [inpA 1329]) (LaneProofs.cons n372 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n374 : SubRefuteFrom 32715573150 (inpA 1969) 8 := transportAFast [(31,30),(30,33),(16,13),(13,14),(13,12),(16,27),(16,15),(15,11),(14,10),(13,9),(12,8),(11,7),(10,28),(9,25),(8,26),(7,24),(1,0),(0,3)] (by decide +kernel) n278
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n375 : SubRefuteFrom 24696157655 (inpA 1509) 8 := transportAFast [(27,23),(23,22),(23,21),(21,20),(23,19),(22,18),(21,17),(20,15),(19,11),(18,10),(17,9),(15,8),(11,7),(10,28),(9,6),(8,26),(7,25),(6,24)] (by decide +kernel) n278
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n376 : SubRefuteFrom 31138633565 (inpA 1893) 8 := transportAFast [(31,33),(27,23),(23,22),(23,20),(23,19),(22,18),(21,17),(20,15),(19,11),(18,10),(17,9),(15,13),(13,8),(11,7),(10,28),(9,25),(8,26),(7,6),(6,24),(1,3)] (by decide +kernel) n278
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n377 : SubRefuteFrom 520222687 (inpA 2005) 8 := transportAFast [(32,29),(32,26),(26,23),(23,22),(29,21),(26,31),(23,20),(22,19),(21,18),(20,17),(19,14),(18,11),(17,8),(14,33),(13,27),(11,5),(9,12),(8,30),(7,24),(5,2),(3,16),(2,34),(1,28),(0,10)] (by decide +kernel) n344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n378 : SubRefuteFrom 32212379550 (inpA 1957) 7 := transportAFast [(26,14),(26,31),(26,25),(25,23),(26,22),(25,21),(21,20),(23,19),(22,18),(21,17),(20,13),(19,11),(18,10),(17,9),(10,3),(13,27),(14,33),(13,15),(11,8),(11,7),(10,0),(9,24),(8,30),(7,12),(3,28),(2,34),(0,16),(0,1)] (by decide +kernel) n353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n379 : SubRefuteFrom 16357848000 (inpA 1012) 7 := transportAFast [(26,31),(14,33),(13,27),(9,12),(8,30),(7,24)] (by decide +kernel) n351
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n380 : SubRefuteFrom 31625172800 (inpA 1908) 7 := transportAFast [(2,14),(14,34),(2,3),(3,15),(15,33),(2,28),(15,9),(3,27),(9,26),(2,25),(15,24),(3,23),(9,22),(2,21),(2,1),(15,13),(14,31),(13,20),(9,7),(3,19),(2,0),(9,12),(8,30),(7,18),(1,17),(0,16),(3,11),(2,10),(1,5),(0,4)] (by decide +kernel) n346
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n381 : SubRefuteFrom 32715696000 (inpA 1972) 7 := transportAFast [(2,34),(26,31),(1,28),(1,3),(14,33),(13,27),(1,16),(2,0),(1,12),(0,30),(3,24),(2,10),(1,9),(0,8),(3,7),(2,6),(1,5),(0,4)] (by decide +kernel) n348
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n382 : RootFree 33806219231 (inpA 2037) 11 [8726282760,4363141380,2181570690,17452565520,67645734912,258048,63,1090785345,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 142971416741920) (binit := 156374986795170) (lanes := [(32715573150,9),(24696157655,9),(31138633565,9),(520222687,9),(32212379550,8),(16357848000,8),(31625172800,8),(32715696000,8)]) (As := [inpA 1969,inpA 1509,inpA 1893,inpA 2005,inpA 1957,inpA 1012,inpA 1908,inpA 1972]) (LaneProofs.cons n374 (LaneProofs.cons n375 (LaneProofs.cons n376 (LaneProofs.cons n377 (LaneProofs.cons n378 (LaneProofs.cons n379 (LaneProofs.cons n380 (LaneProofs.cons n381 LaneProofs.nil)))))))) (by decide +kernel)
lemma n383 : RootFree 33806219231 (inpA 2037) 11 [4363141380,2181570690,17452565520,67645734912,258048,63,1090785345,1056964608] := rootFree_split 8726282760 (by decide +kernel) n373 n382
lemma n384 : RootFree 33806219231 (inpA 2037) 11 [2181570690,17452565520,67645734912,258048,63,1090785345,1056964608] := rootFree_split 4363141380 (by decide +kernel) n371 n383
lemma n385 : RootFree 33806219231 (inpA 2037) 11 [17452565520,67645734912,258048,63,1090785345,1056964608] := rootFree_split 2181570690 (by decide +kernel) n369 n384
lemma n386 : RootFree 33806219231 (inpA 2037) 11 [67645734912,258048,63,1090785345,1056964608] := rootFree_split 17452565520 (by decide +kernel) n367 n385
lemma n387 : RootFree 33806219231 (inpA 2037) 11 [258048,63,1090785345,1056964608] := rootFree_split 67645734912 (by decide +kernel) n365 n386
lemma n388 : RootFree 33806219231 (inpA 2037) 11 [63,1090785345,1056964608] := rootFree_split 258048 (by decide +kernel) n364 n387
lemma n389 : RootFree 33806219231 (inpA 2037) 11 [1090785345,1056964608] := rootFree_split 63 (by decide +kernel) n363 n388
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n390 : SubRefuteFrom 30534533148 (inpA 1840) 6 := transportAFast [(8,11),(6,34),(11,33),(8,32),(6,12),(6,17),(12,31),(11,30),(8,29),(17,28),(14,27),(6,26),(12,25),(11,24),(17,22),(14,21),(12,19),(14,16),(12,15),(12,13),(11,10),(10,9),(9,7),(8,5),(7,4),(6,3),(5,2),(4,18),(3,20),(2,23)] (by decide +kernel) n84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n391 : SubRefuteFrom 28353495066 (inpA 1712) 6 := transportAFast [(12,14),(14,34),(12,33),(14,32),(17,6),(14,8),(6,31),(12,11),(11,30),(8,29),(17,28),(14,27),(6,26),(12,25),(11,24),(17,22),(14,21),(12,19),(14,16),(12,15),(12,13),(11,10),(10,9),(9,7),(8,5),(7,4),(6,3),(5,2),(4,18),(3,20),(2,1),(1,23)] (by decide +kernel) n84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n392 : SubRefuteFrom 23991418902 (inpA 1456) 5 := transportAFast [(33,28),(33,32),(32,34),(4,27),(28,25),(27,26),(26,31),(25,1),(1,3),(4,29),(3,2),(2,35),(1,5)] (by decide +kernel) n204
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n393 : SubRefuteFrom 32212254750 (inpA 1952) 4 := prove_submat1 (target := 10737418256) (ngoal := 21474836494) (m60 := 32767) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n394 : SubRefuteFrom 503316510 (inpA 1936) 4 := transportAFast [(30,29),(29,28),(30,27),(30,26),(29,25),(28,34),(27,33),(26,31),(25,32),(1,2)] (by decide +kernel) n393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n395 : SubRefuteFrom 32715571230 (inpA 1968) 8 := prove_submat1 (target := 10938744848) (ngoal := 21776826382) (m60 := 34359738367) (guard := 545392672) (binit := 596519009) (lanes := [(30534533148,7),(28353495066,7),(23991418902,6),(32212254750,5),(503316510,5)]) (As := [inpA 1840,inpA 1712,inpA 1456,inpA 1952,inpA 1936]) (LaneProofs.cons n390 (LaneProofs.cons n391 (LaneProofs.cons n392 (LaneProofs.cons n393 (LaneProofs.cons n394 LaneProofs.nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n396 : SubRefuteFrom 32715694110 (inpA 1972) 9 := prove_submat1 (target := 10938802192) (ngoal := 21776891918) (m60 := 0xffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(32715571230,9)]) (As := [inpA 1968]) (LaneProofs.cons n395 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n397 : RootFree 33806219231 (inpA 2038) 11 [4032,1090785345,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(32715694110,10)]) (As := [inpA 1972]) (LaneProofs.cons n396 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n398 : SubRefuteFrom 7633661952 (inpA 468) 6 := transportAFast [(20,32),(19,31),(18,30),(20,8),(19,7),(18,6),(8,29),(7,28),(6,27),(20,26),(19,25),(18,24),(8,23),(7,22),(6,21),(8,17),(7,16),(6,15),(8,11),(7,10),(6,9)] (by decide +kernel) n81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n399 : SubRefuteFrom 15267266560 (inpA 912) 4 := transportAFast [(19,18),(18,33),(20,32),(19,31),(19,13),(20,14),(19,12),(18,30),(14,29),(13,28),(12,27),(20,26),(19,25),(18,24),(14,23),(13,22),(12,21),(14,17),(13,16),(12,15)] (by decide +kernel) n78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n400 : SubRefuteFrom 13958696960 (inpA 836) 4 := transportAFast [(19,33),(20,32),(19,31),(18,30),(20,29),(19,28),(18,27),(20,26),(19,25),(18,24),(20,23),(19,22),(18,21),(13,15)] (by decide +kernel) n78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n401 : SubRefuteFrom 16357847040 (inpA 980) 7 := prove_submat1 (target := 12012544000) (ngoal := 4345303040) (m60 := 4294967295) (guard := 133152) (binit := 141472) (lanes := [(7633661952,7),(15267266560,5),(13958696960,5)]) (As := [inpA 468,inpA 912,inpA 836]) (LaneProofs.cons n398 (LaneProofs.cons n399 (LaneProofs.cons n400 LaneProofs.nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n402 : SubRefuteFrom 15267267456 (inpA 914) 6 := transportAFast [(19,18),(18,33),(20,32),(19,31),(19,13),(20,14),(19,12),(18,30),(14,29),(13,28),(12,27),(20,26),(19,25),(18,24),(14,23),(13,22),(12,21),(14,17),(13,16),(12,15),(7,6),(6,9)] (by decide +kernel) n81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n403 : SubRefuteFrom 14176748352 (inpA 850) 6 := transportAFast [(19,33),(19,18),(20,32),(18,31),(18,13),(20,14),(19,30),(18,12),(14,29),(13,28),(12,27),(20,26),(19,25),(18,24),(14,23),(13,22),(12,21),(14,17),(13,16),(12,15),(7,9)] (by decide +kernel) n81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n404 : SubRefuteFrom 13958697792 (inpA 838) 6 := transportAFast [(19,33),(20,32),(19,31),(18,30),(20,29),(19,28),(18,27),(20,26),(19,25),(18,24),(20,23),(19,22),(18,21),(13,15),(7,9)] (by decide +kernel) n81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n405 : SubRefuteFrom 7516221888 (inpA 454) 6 := transportAFast [(20,32),(19,31),(18,30),(20,29),(19,28),(18,27),(20,26),(19,25),(18,24),(20,23),(19,22),(18,21)] (by decide +kernel) n81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n406 : SubRefuteFrom 16357848000 (inpA 982) 9 := prove_submat1 (target := 12012544256) (ngoal := 4345303744) (m60 := 9223372036854775807) (guard := 545392672) (binit := 579479713) (lanes := [(16357847040,8),(15267267456,7),(14176748352,7),(13958697792,7),(7516221888,7)]) (As := [inpA 980,inpA 914,inpA 850,inpA 838,inpA 454]) (LaneProofs.cons n401 (LaneProofs.cons n402 (LaneProofs.cons n403 (LaneProofs.cons n404 (LaneProofs.cons n405 LaneProofs.nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n407 : SubRefuteFrom 32715573120 (inpA 1938) 7 := transportAFast [(34,11),(11,17),(17,35),(17,29),(11,33),(29,32),(17,13),(13,31),(7,28),(17,27),(13,26),(17,23),(13,22),(17,21),(13,20),(17,19),(13,18),(13,16),(13,15),(13,14),(11,10),(11,9),(10,6),(9,12),(6,30),(7,24),(6,8)] (by decide +kernel) n213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n408 : SubRefuteFrom 32715696000 (inpA 1942) 8 := prove_submat1 (target := 10938802432) (ngoal := 21776893568) (m60 := 0xffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(32715573120,8)]) (As := [inpA 1938]) (LaneProofs.cons n407 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n409 : SubRefuteFrom 25082032128 (inpA 1492) 7 := transportAFast [(34,11),(11,35),(11,17),(17,29),(29,32),(17,6),(17,28),(6,30),(17,27),(6,26),(17,23),(6,22),(17,21),(6,20),(17,19),(11,7),(6,18),(7,31),(12,25),(11,16),(6,15),(7,14),(6,10),(7,9),(6,8)] (by decide +kernel) n213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n410 : SubRefuteFrom 33806217216 (inpA 2004) 8 := prove_submat1 (target := 12012544000) (ngoal := 21793673216) (m60 := 72057594037927935) (guard := 2080) (binit := 2080) (lanes := [(16357847040,8),(25082032128,8)]) (As := [inpA 980,inpA 1492]) (LaneProofs.cons n401 (LaneProofs.cons n409 LaneProofs.nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n411 : SubRefuteFrom 24696157632 (inpA 1478) 7 := transportAFast [(34,11),(11,35),(11,29),(29,32),(23,21),(22,20),(21,19),(20,18),(19,16),(18,15),(17,14),(16,7),(15,10),(14,31),(7,25),(11,9),(10,6),(9,8),(8,30),(7,12),(6,24)] (by decide +kernel) n213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n412 : SubRefuteFrom 31625054016 (inpA 1874) 7 := transportAFast [(34,11),(11,35),(17,33),(11,29),(29,32),(11,7),(17,13),(13,31),(11,28),(11,25),(17,27),(13,26),(17,23),(13,22),(17,21),(13,20),(17,19),(13,18),(13,16),(13,15),(13,14),(11,10),(11,9),(10,6),(9,12),(7,30),(7,8),(6,24)] (by decide +kernel) n213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n413 : SubRefuteFrom 33806219200 (inpA 2006) 10 := prove_submat1 (target := 12012544256) (ngoal := 21793674944) (m60 := 0x7ffffffffffffffffffffffff) (guard := 545392672) (binit := 579475552) (lanes := [(16357848000,10),(32715696000,9),(33806217216,9),(24696157632,8),(31625054016,8)]) (As := [inpA 982,inpA 1942,inpA 2004,inpA 1478,inpA 1874]) (LaneProofs.cons n406 (LaneProofs.cons n408 (LaneProofs.cons n410 (LaneProofs.cons n411 (LaneProofs.cons n412 LaneProofs.nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n414 : RootFree 33806219231 (inpA 2007) 11 [63,4032,1090785345,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(33806219200,11)]) (As := [inpA 2006]) (LaneProofs.cons n413 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n415 : RootFree 33806219231 (inpA 1655) 11 [67645734912,63,4032,1090785345,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n416 : RootFree 33806219231 (inpA 1399) 11 [4363141380,67645734912,63,4032,1090785345,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n417 : RootFree 33806219231 (inpA 887) 11 [8726282760,4363141380,67645734912,63,4032,1090785345,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n418 : SubRefuteFrom 25082032151 (inpA 1393) 9 := transportAFast [(30,33),(30,31),(10,24),(10,8),(8,9),(24,7),(7,28),(7,16),(10,26),(9,27),(8,25),(7,15),(10,14),(9,13),(8,12),(7,11),(0,3),(0,1)] (by decide +kernel) n265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n419 : RootFree 33806219231 (inpA 1907) 11 [17452565520,8726282760,4363141380,67645734912,63,4032,1090785345,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(25082032151,10)]) (As := [inpA 1393]) (LaneProofs.cons n418 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n420 : SubRefuteFrom 32715696030 (inpA 1847) 9 := transportAFast [(29,23),(26,31),(23,22),(23,21),(22,20),(21,19),(20,18),(19,17),(18,11),(17,10),(14,33),(13,27),(11,8),(10,0),(9,12),(8,30),(0,24),(0,7),(0,6),(3,16),(2,34),(1,28),(0,5)] (by decide +kernel) n290
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n421 : SubRefuteFrom 24696157655 (inpA 1383) 8 := transportAFast [(31,26),(25,23),(26,22),(25,21),(23,20),(23,19),(22,18),(21,17),(20,16),(19,15),(18,14),(17,13),(16,3),(15,12),(14,33),(13,27),(12,9),(9,7),(8,30),(7,24),(3,1),(2,34),(1,28),(0,10)] (by decide +kernel) n302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n422 : SubRefuteFrom 32715573150 (inpA 1843) 8 := transportAFast [(14,33),(14,13),(26,31),(14,27),(14,15),(15,11),(14,10),(13,9),(9,8),(11,7),(10,0),(9,12),(8,30),(7,24),(0,16),(2,34),(1,28),(0,3)] (by decide +kernel) n278
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n423 : SubRefuteFrom 25082032151 (inpA 1397) 8 := transportAFast [(31,26),(26,8),(8,0),(8,25),(26,30),(25,24),(24,6),(6,3),(6,16),(0,33),(8,27),(8,9),(6,15),(0,14),(9,13),(8,12),(6,11),(6,7),(3,1),(2,34),(1,28),(0,10)] (by decide +kernel) n302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n424 : SubRefuteFrom 29444126427 (inpA 1655) 8 := transportAFast [(2,14),(14,34),(14,26),(14,8),(2,33),(26,32),(8,31),(14,30),(2,29),(8,23),(14,22),(2,21),(8,20),(14,19),(13,27),(2,18),(9,12),(8,17),(7,24),(2,11),(3,16),(2,5),(1,28),(0,10)] (by decide +kernel) n304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n425 : SubRefuteFrom 32715696000 (inpA 1846) 7 := transportAFast [(2,34),(26,31),(1,28),(1,3),(14,33),(13,27),(1,16),(2,0),(1,12),(0,30),(3,24),(2,10),(1,9),(0,8),(3,7),(2,6),(1,5),(0,4)] (by decide +kernel) n287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n426 : SubRefuteFrom 503441310 (inpA 1815) 7 := transportAFast [(32,29),(32,26),(26,23),(29,22),(29,21),(26,31),(23,20),(23,19),(22,18),(21,17),(20,14),(19,11),(18,10),(17,9),(14,33),(13,27),(9,8),(11,7),(10,0),(9,12),(8,30),(7,24),(3,16),(0,34),(1,28),(0,2)] (by decide +kernel) n282
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n427 : SubRefuteFrom 32715694110 (inpA 1845) 7 := transportAFast [(26,31),(14,33),(13,27),(3,16),(2,34),(1,28)] (by decide +kernel) n283
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n428 : SubRefuteFrom 16357847055 (inpA 885) 7 := transportAFast [(30,8),(26,31),(24,7),(7,12),(14,33),(13,27),(12,9),(8,6),(9,5),(8,4),(7,3),(6,2),(5,1),(4,0),(3,16),(2,34),(1,28),(0,10)] (by decide +kernel) n305
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n429 : SubRefuteFrom 15267324814 (inpA 823) 7 := transportAFast [(29,22),(23,21),(26,31),(22,20),(23,19),(22,18),(21,17),(20,11),(19,10),(18,9),(17,8),(9,7),(14,33),(13,27),(9,6),(11,5),(10,4),(9,12),(8,30),(7,24),(6,3),(5,2),(4,1),(3,16),(2,34),(1,28)] (by decide +kernel) n288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n430 : RootFree 33806219231 (inpA 1911) 11 [258048,17452565520,8726282760,4363141380,67645734912,63,4032,1090785345,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 585610922974906400) (binit := 640511946986760353) (lanes := [(32715696030,10),(24696157655,9),(32715573150,9),(25082032151,9),(29444126427,9),(32715696000,8),(503441310,8),(32715694110,8),(16357847055,8),(15267324814,8)]) (As := [inpA 1847,inpA 1383,inpA 1843,inpA 1397,inpA 1655,inpA 1846,inpA 1815,inpA 1845,inpA 885,inpA 823]) (LaneProofs.cons n420 (LaneProofs.cons n421 (LaneProofs.cons n422 (LaneProofs.cons n423 (LaneProofs.cons n424 (LaneProofs.cons n425 (LaneProofs.cons n426 (LaneProofs.cons n427 (LaneProofs.cons n428 (LaneProofs.cons n429 LaneProofs.nil)))))))))) (by decide +kernel)
lemma n431 : RootFree 33806219231 (inpA 1911) 11 [17452565520,8726282760,4363141380,67645734912,63,4032,1090785345,1056964608] := rootFree_split 258048 (by decide +kernel) n419 n430
lemma n432 : RootFree 33806219231 (inpA 1911) 11 [8726282760,4363141380,67645734912,63,4032,1090785345,1056964608] := rootFree_split 17452565520 (by decide +kernel) n417 n431
lemma n433 : RootFree 33806219231 (inpA 1911) 11 [4363141380,67645734912,63,4032,1090785345,1056964608] := rootFree_split 8726282760 (by decide +kernel) n416 n432
lemma n434 : RootFree 33806219231 (inpA 1911) 11 [67645734912,63,4032,1090785345,1056964608] := rootFree_split 4363141380 (by decide +kernel) n415 n433
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n435 : SubRefuteFrom 16357848000 (inpA 758) 9 := transportAFast [(26,31),(14,33),(13,27),(9,12),(8,30),(7,24)] (by decide +kernel) n406
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n436 : SubRefuteFrom 33806219200 (inpA 1782) 10 := prove_submat1 (target := 12012544256) (ngoal := 21793674944) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(16357848000,10)]) (As := [inpA 758]) (LaneProofs.cons n435 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n437 : RootFree 33806219231 (inpA 1783) 11 [2181570690,67645734912,63,4032,1090785345,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(33806219200,11)]) (As := [inpA 1782]) (LaneProofs.cons n436 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n438 : SubRefuteFrom 31138633565 (inpA 1379) 9 := transportAFast [(30,31),(24,20),(23,19),(22,18),(21,17),(20,16),(19,15),(18,14),(17,13),(16,28),(15,27),(14,26),(13,12),(12,25),(6,7),(0,1)] (by decide +kernel) n265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n439 : RootFree 33806219231 (inpA 1523) 11 [4363141380,2181570690,67645734912,63,4032,1090785345,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(31138633565,10)]) (As := [inpA 1379]) (LaneProofs.cons n438 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n440 : SubRefuteFrom 32715573150 (inpA 1459) 8 := transportAFast [(8,31),(26,33),(9,25),(9,24),(8,30),(6,7),(3,28),(2,34),(0,10),(0,1)] (by decide +kernel) n302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n441 : SubRefuteFrom 12884951808 (inpA 294) 4 := transportAFast [(18,33),(12,32),(18,31),(12,30),(18,29),(12,28),(18,27),(12,26),(18,25),(12,24),(18,23),(12,22),(18,21),(18,17),(17,16),(16,15),(15,19),(12,13),(13,11),(12,10),(11,9),(10,8),(9,20),(8,14)] (by decide +kernel) n78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n442 : SubRefuteFrom 15267324800 (inpA 438) 6 := prove_submat1 (target := 10938802432) (ngoal := 4328522368) (m60 := 4294967295) (guard := 32) (binit := 33) (lanes := [(12884951808,5)]) (As := [inpA 294]) (LaneProofs.cons n441 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n443 : SubRefuteFrom 32715696000 (inpA 1462) 7 := prove_submat1 (target := 10938802432) (ngoal := 21776893568) (m60 := 0xffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(15267324800,7)]) (As := [inpA 438]) (LaneProofs.cons n442 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n444 : SubRefuteFrom 32715571230 (inpA 1457) 7 := transportAFast [(3,27),(3,33),(3,31),(3,30),(3,2),(27,26),(26,8),(9,32),(2,29),(9,25),(2,24),(9,23),(2,22),(9,21),(2,20),(9,19),(2,18),(9,17),(2,16),(9,15),(2,14),(9,13),(2,12),(9,11),(8,7),(7,6),(6,5),(5,1),(3,28),(2,10),(1,34)] (by decide +kernel) n296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n445 : SubRefuteFrom 32715694110 (inpA 1461) 7 := prove_submat1 (target := 10938802192) (ngoal := 21776891918) (m60 := 0xffffffffffffffff) (guard := 32) (binit := 31) (lanes := [(32715571230,8)]) (As := [inpA 1457]) (LaneProofs.cons n444 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n446 : SubRefuteFrom 15267324814 (inpA 439) 7 := prove_submat1 (target := 10938802432) (ngoal := 4328522382) (m60 := 72057594037927935) (guard := 32) (binit := 32) (lanes := [(15267324800,7)]) (As := [inpA 438]) (LaneProofs.cons n442 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n447 : SubRefuteFrom 30534534940 (inpA 1331) 6 := transportAFast [(33,29),(28,25),(28,32),(29,27),(28,16),(27,17),(25,13),(25,26),(17,15),(16,14),(15,12),(14,11),(13,10),(12,9),(11,8),(10,34),(9,35),(8,31),(3,5),(1,2)] (by decide +kernel) n206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n448 : SubRefuteFrom 30064887580 (inpA 1319) 6 := transportAFast [(33,29),(28,25),(28,32),(29,27),(28,26),(27,24),(26,23),(25,22),(24,21),(23,20),(22,19),(21,18),(20,15),(19,14),(18,12),(15,11),(15,17),(14,13),(13,10),(12,9),(11,8),(10,34),(9,35),(8,31),(3,5),(1,2)] (by decide +kernel) n206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n449 : SubRefuteFrom 30534649600 (inpA 1334) 5 := prove_submat1 (target := 8791310592) (ngoal := 21743339008) (m60 := 68719476735) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n450 : SubRefuteFrom 30534647836 (inpA 1333) 5 := prove_submat1 (target := 8791310352) (ngoal := 21743337484) (m60 := 68719476735) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n451 : SubRefuteFrom 402753048 (inpA 1047) 4 := prove_submat1 (target := 134250512) (ngoal := 268502536) (m60 := 32767) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n452 : SubRefuteFrom 30534649628 (inpA 1335) 7 := prove_submat1 (target := 8791310608) (ngoal := 21743339020) (m60 := 72057594037927935) (guard := 545392672) (binit := 579213344) (lanes := [(30534534940,7),(30064887580,7),(30534649600,6),(30534647836,6),(402753048,5)]) (As := [inpA 1331,inpA 1319,inpA 1334,inpA 1333,inpA 1047]) (LaneProofs.cons n447 (LaneProofs.cons n448 (LaneProofs.cons n449 (LaneProofs.cons n450 (LaneProofs.cons n451 LaneProofs.nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n453 : SubRefuteFrom 436315802 (inpA 1175) 6 := transportAFast [(27,29),(15,17),(9,11),(3,5)] (by decide +kernel) n203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n454 : SubRefuteFrom 32715696030 (inpA 1463) 9 := prove_submat1 (target := 10938802448) (ngoal := 21776893582) (m60 := 0x7ffffffffffffffffffffffff) (guard := 2233928386592) (binit := 2373531867232) (lanes := [(32715573150,9),(32715696000,8),(32715694110,8),(15267324814,8),(30534649628,8),(436315802,7),(30064887580,7)]) (As := [inpA 1459,inpA 1462,inpA 1461,inpA 439,inpA 1335,inpA 1175,inpA 1319]) (LaneProofs.cons n440 (LaneProofs.cons n443 (LaneProofs.cons n445 (LaneProofs.cons n446 (LaneProofs.cons n452 (LaneProofs.cons n453 (LaneProofs.cons n448 LaneProofs.nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n455 : SubRefuteFrom 31138631709 (inpA 1381) 7 := transportAFast [(3,27),(27,9),(3,33),(3,30),(3,29),(27,25),(25,24),(25,23),(24,22),(23,21),(22,20),(21,19),(20,18),(19,17),(18,16),(17,15),(16,2),(15,26),(9,8),(9,14),(2,32),(9,13),(2,12),(9,11),(8,7),(7,6),(6,5),(5,1),(3,28),(2,10),(1,0),(0,34)] (by decide +kernel) n296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n456 : SubRefuteFrom 33806217247 (inpA 1525) 9 := prove_submat1 (target := 12012544016) (ngoal := 21793673231) (m60 := 0x7ffffffffffffffffffffffff) (guard := 2080) (binit := 2145) (lanes := [(32715571230,8),(31138631709,8)]) (As := [inpA 1457,inpA 1381]) (LaneProofs.cons n444 (LaneProofs.cons n455 LaneProofs.nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n457 : SubRefuteFrom 14176748352 (inpA 370) 5 := transportAFast [(26,33),(9,24),(8,30)] (by decide +kernel) n298
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n458 : SubRefuteFrom 14176800768 (inpA 372) 4 := prove_submat1 (target := 9865052160) (ngoal := 4311748608) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n459 : SubRefuteFrom 14176801600 (inpA 374) 6 := prove_submat1 (target := 9865052416) (ngoal := 4311749184) (m60 := 34359738367) (guard := 133152) (binit := 137249) (lanes := [(12884951808,5),(14176748352,6),(14176800768,5)]) (As := [inpA 294,inpA 370,inpA 372]) (LaneProofs.cons n441 (LaneProofs.cons n457 (LaneProofs.cons n458 LaneProofs.nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n460 : SubRefuteFrom 16357847040 (inpA 500) 6 := prove_submat1 (target := 12012544000) (ngoal := 4345303040) (m60 := 4294967295) (guard := 32) (binit := 33) (lanes := [(14176800768,5)]) (As := [inpA 372]) (LaneProofs.cons n458 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n461 : SubRefuteFrom 13958697792 (inpA 358) 5 := transportAFast [(26,23),(25,22),(22,21),(23,20),(22,19),(21,18),(20,17),(19,16),(18,15),(17,14),(16,13),(15,27),(14,33),(13,12),(12,9),(9,24),(8,30)] (by decide +kernel) n298
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n462 : SubRefuteFrom 16357848000 (inpA 502) 8 := prove_submat1 (target := 12012544256) (ngoal := 4345303744) (m60 := 9223372036854775807) (guard := 545392672) (binit := 579475553) (lanes := [(15267324800,7),(14176801600,7),(16357847040,7),(14176748352,6),(13958697792,6)]) (As := [inpA 438,inpA 374,inpA 500,inpA 370,inpA 358]) (LaneProofs.cons n442 (LaneProofs.cons n459 (LaneProofs.cons n460 (LaneProofs.cons n457 (LaneProofs.cons n461 LaneProofs.nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n463 : SubRefuteFrom 33806219200 (inpA 1526) 9 := prove_submat1 (target := 12012544256) (ngoal := 21793674944) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(16357848000,9)]) (As := [inpA 502]) (LaneProofs.cons n462 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n464 : SubRefuteFrom 31138633565 (inpA 1383) 8 := transportAFast [(26,22),(25,21),(21,20),(23,19),(22,18),(21,17),(20,16),(19,15),(18,14),(17,13),(16,3),(15,27),(14,33),(13,12),(12,9),(9,24),(8,30),(3,28),(2,34),(0,10)] (by decide +kernel) n302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n465 : SubRefuteFrom 31625054045 (inpA 1395) 8 := transportAFast [(26,33),(9,24),(8,30),(3,28),(2,34),(0,10)] (by decide +kernel) n302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n466 : SubRefuteFrom 15267267470 (inpA 435) 6 := transportAFast [(31,8),(8,29),(29,25),(25,23),(26,33),(25,9),(9,22),(23,21),(22,20),(21,19),(20,18),(19,17),(18,16),(17,15),(16,14),(15,13),(14,12),(13,11),(12,7),(11,5),(9,24),(8,30),(7,6),(6,3),(5,2),(4,1),(3,28),(2,34),(1,10)] (by decide +kernel) n299
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n467 : SubRefuteFrom 16357786575 (inpA 499) 7 := prove_submat1 (target := 12012486912) (ngoal := 4345299663) (m60 := 1152921504606846975) (guard := 32) (binit := 32) (lanes := [(15267267470,7)]) (As := [inpA 435]) (LaneProofs.cons n466 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n468 : SubRefuteFrom 15267266574 (inpA 433) 4 := transportAFast [(31,27),(31,33),(9,25),(27,26),(26,8),(25,32),(8,7),(9,6),(8,5),(7,4),(6,3),(5,2),(4,1),(3,28),(2,10),(1,34)] (by decide +kernel) n293
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n469 : SubRefuteFrom 13958696973 (inpA 357) 4 := transportAFast [(31,27),(31,30),(30,33),(9,25),(27,24),(24,23),(25,22),(24,21),(23,20),(22,19),(21,18),(20,17),(19,16),(18,15),(17,14),(16,13),(15,26),(14,8),(13,12),(12,32),(8,7),(9,6),(8,5),(7,4),(6,3),(5,2),(4,1),(3,28),(2,10),(1,0),(0,34)] (by decide +kernel) n293
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n470 : SubRefuteFrom 16357847055 (inpA 501) 7 := prove_submat1 (target := 12012544000) (ngoal := 4345303055) (m60 := 0xffffffffffffffff) (guard := 133152) (binit := 141472) (lanes := [(16357847040,7),(15267266574,5),(13958696973,5)]) (As := [inpA 500,inpA 433,inpA 357]) (LaneProofs.cons n460 (LaneProofs.cons n468 (LaneProofs.cons n469 LaneProofs.nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n471 : SubRefuteFrom 218157901 (inpA 343) 4 := prove_submat1 (target := 201376000) (ngoal := 16781901) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n472 : SubRefuteFrom 184595147 (inpA 215) 4 := prove_submat1 (target := 134258688) (ngoal := 50336459) (m60 := 134217727) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n473 : SubRefuteFrom 251720655 (inpA 471) 6 := prove_submat1 (target := 201384192) (ngoal := 50336463) (m60 := 1152921504606846975) (guard := 2080) (binit := 2145) (lanes := [(218157901,5),(184595147,5)]) (As := [inpA 343,inpA 215]) (LaneProofs.cons n471 (LaneProofs.cons n472 LaneProofs.nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n474 : SubRefuteFrom 13958697805 (inpA 359) 6 := transportAFast [(31,26),(31,29),(29,25),(25,22),(26,21),(25,20),(22,19),(23,18),(22,17),(21,16),(20,15),(19,14),(18,13),(17,12),(16,11),(15,27),(14,33),(13,7),(12,9),(11,5),(9,24),(8,30),(7,3),(5,2),(4,1),(3,28),(2,34),(1,0),(0,10)] (by decide +kernel) n299
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n475 : SubRefuteFrom 11995755211 (inpA 247) 5 := prove_submat1 (target := 11945418752) (ngoal := 50336459) (m60 := 18014398509481983) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n476 : SubRefuteFrom 16357848015 (inpA 503) 9 := prove_submat1 (target := 12012544256) (ngoal := 4345303759) (m60 := 0x7ffffffffffffffffffffffff) (guard := 2233928386592) (binit := 2442268121184) (lanes := [(16357848000,9),(15267324814,8),(16357786575,8),(16357847055,8),(251720655,7),(13958697805,7),(11995755211,6)]) (As := [inpA 502,inpA 439,inpA 499,inpA 501,inpA 471,inpA 359,inpA 247]) (LaneProofs.cons n462 (LaneProofs.cons n446 (LaneProofs.cons n467 (LaneProofs.cons n470 (LaneProofs.cons n473 (LaneProofs.cons n474 (LaneProofs.cons n475 LaneProofs.nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n477 : SubRefuteFrom 31625170973 (inpA 1397) 7 := prove_submat1 (target := 9865052176) (ngoal := 21760118797) (m60 := 9223372036854775807) (guard := 32) (binit := 31) (lanes := [(31138631709,8)]) (As := [inpA 1381]) (LaneProofs.cons n455 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n478 : SubRefuteFrom 28353496730 (inpA 1203) 6 := transportAFast [(16,17),(17,34),(16,13),(13,33),(17,32),(17,29),(16,31),(13,30),(17,27),(16,26),(13,24),(17,23),(16,22),(13,21),(17,20),(16,19),(13,18),(13,15),(13,14),(9,11),(3,5)] (by decide +kernel) n203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n479 : SubRefuteFrom 29444015835 (inpA 1267) 7 := prove_submat1 (target := 11945377808) (ngoal := 17498638027) (m60 := 36028797018963967) (guard := 32) (binit := 32) (lanes := [(28353496730,7)]) (As := [inpA 1203]) (LaneProofs.cons n478 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n480 : SubRefuteFrom 453097179 (inpA 1239) 7 := transportAFast [(27,29),(15,17),(9,11),(3,5)] (by decide +kernel) n220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n481 : SubRefuteFrom 503441310 (inpA 1431) 7 := prove_submat1 (target := 201384208) (ngoal := 302057102) (m60 := 9223372036854775807) (guard := 32) (binit := 32) (lanes := [(436315802,7)]) (As := [inpA 1175]) (LaneProofs.cons n453 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n482 : SubRefuteFrom 31625172800 (inpA 1398) 7 := prove_submat1 (target := 9865052416) (ngoal := 21760120384) (m60 := 9223372036854775807) (guard := 32) (binit := 32) (lanes := [(14176801600,7)]) (As := [inpA 374]) (LaneProofs.cons n459 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n483 : RootFree 33806219231 (inpA 1527) 11 [258048,4363141380,2181570690,67645734912,63,4032,1090785345,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 0x20820820820820820820) (binit := 0x238e38e38e38628a1861) (lanes := [(32715696030,10),(33806217247,10),(33806219200,10),(31138633565,9),(31625054045,9),(16357848015,10),(31625170973,8),(29444015835,8),(453097179,8),(503441310,8),(32715694110,8),(31625172800,8),(32715696000,8)]) (As := [inpA 1463,inpA 1525,inpA 1526,inpA 1383,inpA 1395,inpA 503,inpA 1397,inpA 1267,inpA 1239,inpA 1431,inpA 1461,inpA 1398,inpA 1462]) (LaneProofs.cons n454 (LaneProofs.cons n456 (LaneProofs.cons n463 (LaneProofs.cons n464 (LaneProofs.cons n465 (LaneProofs.cons n476 (LaneProofs.cons n477 (LaneProofs.cons n479 (LaneProofs.cons n480 (LaneProofs.cons n481 (LaneProofs.cons n445 (LaneProofs.cons n482 (LaneProofs.cons n443 LaneProofs.nil))))))))))))) (by decide +kernel)
lemma n484 : RootFree 33806219231 (inpA 1527) 11 [4363141380,2181570690,67645734912,63,4032,1090785345,1056964608] := rootFree_split 258048 (by decide +kernel) n439 n483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n485 : SubRefuteFrom 23991509014 (inpA 437) 8 := transportAFast [(30,29),(29,24),(24,23),(26,31),(24,22),(23,21),(22,20),(21,19),(20,18),(19,17),(18,16),(17,15),(16,3),(15,14),(14,33),(3,27),(3,13),(3,12),(3,11),(3,10),(3,9),(3,8),(3,7),(3,6),(3,5),(2,34),(1,28)] (by decide +kernel) n395
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n486 : RootFree 33806219231 (inpA 1015) 11 [8726282760,4363141380,2181570690,67645734912,63,4032,1090785345,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 34) (lanes := [(23991509014,9)]) (As := [inpA 437]) (LaneProofs.cons n485 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n487 : SubRefuteFrom 32715696030 (inpA 1971) 9 := transportAFast [(29,23),(26,31),(23,22),(23,21),(22,20),(21,19),(20,18),(19,17),(18,11),(17,10),(14,33),(13,27),(11,8),(10,0),(9,12),(8,30),(0,24),(0,7),(0,6),(3,16),(2,34),(1,28),(0,5)] (by decide +kernel) n456
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n488 : SubRefuteFrom 33806217247 (inpA 2033) 9 := transportAFast [(8,30),(26,31),(8,7),(7,29),(8,24),(7,23),(8,22),(7,21),(8,20),(7,19),(14,33),(13,27),(8,18),(7,17),(9,12),(8,11),(7,6),(6,5),(5,0),(3,16),(2,34),(1,28),(0,10)] (by decide +kernel) n454
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n489 : SubRefuteFrom 33806219200 (inpA 2034) 9 := transportAFast [(2,34),(2,1),(26,31),(1,29),(2,28),(1,23),(2,22),(1,21),(2,20),(1,19),(2,3),(14,33),(13,27),(3,18),(2,0),(9,12),(8,30),(7,24),(1,17),(0,16),(3,11),(2,10),(1,5),(0,4)] (by decide +kernel) n476
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n490 : SubRefuteFrom 16357848015 (inpA 1011) 9 := transportAFast [(29,23),(23,22),(26,31),(23,21),(22,20),(21,19),(20,18),(19,17),(18,11),(17,5),(11,4),(14,33),(13,27),(11,3),(4,2),(9,12),(8,30),(7,24),(5,1),(4,0),(3,16),(2,34),(1,28),(0,10)] (by decide +kernel) n463
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n491 : SubRefuteFrom 24696157655 (inpA 1507) 8 := transportAFast [(31,33),(25,23),(25,21),(23,20),(23,19),(22,18),(21,17),(20,16),(19,15),(18,14),(17,13),(16,28),(15,12),(14,26),(13,27),(12,24),(7,9),(1,3)] (by decide +kernel) n302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n492 : SubRefuteFrom 31138633565 (inpA 1891) 8 := transportAFast [(25,21),(21,20),(23,19),(22,18),(21,17),(20,16),(19,15),(18,14),(17,13),(16,28),(15,27),(14,26),(13,12),(12,24)] (by decide +kernel) n302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n493 : SubRefuteFrom 16106189775 (inpA 995) 7 := transportAFast [(31,26),(31,14),(26,25),(26,23),(26,22),(25,21),(22,20),(23,19),(22,18),(21,17),(20,13),(19,11),(18,7),(17,5),(5,4),(13,27),(14,33),(13,15),(7,9),(11,3),(4,2),(9,24),(8,30),(7,12),(5,1),(4,0),(3,28),(2,34),(1,16),(0,10)] (by decide +kernel) n482
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n494 : SubRefuteFrom 29444124699 (inpA 1777) 7 := transportAFast [(2,14),(14,34),(14,26),(2,8),(8,33),(26,32),(14,7),(7,31),(2,30),(8,29),(14,24),(7,23),(2,22),(8,21),(14,20),(13,27),(8,9),(7,19),(2,18),(9,17),(8,12),(7,11),(3,16),(2,0),(1,28),(0,10)] (by decide +kernel) n481
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n495 : SubRefuteFrom 32212379550 (inpA 1955) 7 := transportAFast [(26,14),(26,31),(26,25),(25,23),(26,22),(25,21),(21,20),(23,19),(22,18),(21,17),(20,13),(19,11),(18,10),(17,9),(10,3),(13,27),(14,33),(13,15),(11,8),(11,7),(10,0),(9,24),(8,30),(7,12),(3,28),(2,34),(0,16),(0,1)] (by decide +kernel) n477
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n496 : SubRefuteFrom 453097179 (inpA 1747) 7 := transportAFast [(27,13),(15,17),(13,29),(11,9),(9,12),(7,24),(5,3),(3,16),(1,28),(0,10)] (by decide +kernel) n220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n497 : SubRefuteFrom 16357847055 (inpA 1009) 7 := transportAFast [(30,8),(26,31),(24,7),(7,12),(14,33),(13,27),(12,9),(8,6),(9,5),(8,4),(7,3),(6,2),(5,1),(4,0),(3,16),(2,34),(1,28),(0,10)] (by decide +kernel) n443
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n498 : SubRefuteFrom 385971671 (inpA 1491) 7 := transportAFast [(32,29),(32,26),(26,23),(23,22),(29,21),(21,20),(26,31),(23,19),(22,18),(21,17),(20,16),(19,15),(18,14),(17,13),(16,3),(15,12),(14,33),(13,27),(12,9),(9,8),(8,30),(7,24),(3,2),(2,34),(1,28),(0,10)] (by decide +kernel) n479
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n499 : SubRefuteFrom 32715694110 (inpA 1969) 7 := transportAFast [(26,31),(14,33),(13,27),(3,16),(2,34),(1,28)] (by decide +kernel) n445
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n500 : RootFree 33806219231 (inpA 2035) 11 [17452565520,8726282760,4363141380,2181570690,67645734912,63,4032,1090785345,1056964608] := prove_rootFree1 (target := 12012544272) (ngoal := 21793674959) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 0x20820820820820820820) (binit := 0x238e38e38e38a2861861) (lanes := [(32715696030,10),(33806217247,10),(33806219200,10),(16357848015,10),(24696157655,9),(31138633565,9),(16106189775,8),(29444124699,8),(32212379550,8),(453097179,8),(16357847055,8),(385971671,8),(32715694110,8)]) (As := [inpA 1971,inpA 2033,inpA 2034,inpA 1011,inpA 1507,inpA 1891,inpA 995,inpA 1777,inpA 1955,inpA 1747,inpA 1009,inpA 1491,inpA 1969]) (LaneProofs.cons n487 (LaneProofs.cons n488 (LaneProofs.cons n489 (LaneProofs.cons n490 (LaneProofs.cons n491 (LaneProofs.cons n492 (LaneProofs.cons n493 (LaneProofs.cons n494 (LaneProofs.cons n495 (LaneProofs.cons n496 (LaneProofs.cons n497 (LaneProofs.cons n498 (LaneProofs.cons n499 LaneProofs.nil))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n501 : SubRefuteFrom 5452615680 (inpA 372) 3 := prove_submat1 (target := 1140867072) (ngoal := 4311748608) (m60 := 511) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n502 : SubRefuteFrom 7633661952 (inpA 500) 5 := prove_submat1 (target := 3288358912) (ngoal := 4345303040) (m60 := 1048575) (guard := 32) (binit := 33) (lanes := [(5452615680,4)]) (As := [inpA 372]) (LaneProofs.cons n501 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n503 : SubRefuteFrom 7516221447 (inpA 485) 4 := prove_submat1 (target := 3221250048) (ngoal := 4294971399) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n504 : SubRefuteFrom 117469191 (inpA 469) 3 := prove_submat1 (target := 67133440) (ngoal := 50335751) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n505 : SubRefuteFrom 7633661959 (inpA 501) 6 := prove_submat1 (target := 3288358912) (ngoal := 4345303047) (m60 := 34359738367) (guard := 133152) (binit := 141408) (lanes := [(7633661952,6),(7516221447,5),(117469191,4)]) (As := [inpA 500,inpA 485,inpA 469]) (LaneProofs.cons n502 (LaneProofs.cons n503 (LaneProofs.cons n504 LaneProofs.nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n506 : SubRefuteFrom 25082032128 (inpA 1524) 6 := transportAFast [(2,34),(2,33),(2,0),(0,29),(26,30),(2,28),(0,27),(2,23),(0,22),(2,21),(0,20),(2,19),(0,18),(14,31),(12,25),(2,17),(1,16),(0,15),(2,11),(1,10),(0,9),(2,8),(1,7),(0,6),(2,5),(1,4),(0,3)] (by decide +kernel) n505
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n507 : SubRefuteFrom 22900985877 (inpA 1397) 5 := prove_submat1 (target := 1140867088) (ngoal := 21760118789) (m60 := 4294967295) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n508 : SubRefuteFrom 25081937943 (inpA 1521) 5 := transportAFast [(32,2),(26,14),(14,31),(2,34),(14,29),(26,4),(2,28),(2,16),(14,27),(16,25),(14,23),(16,22),(14,21),(16,20),(14,19),(16,18),(14,17),(14,15),(2,11),(11,10),(10,9),(9,8),(8,7),(7,6),(6,5),(5,3),(4,30),(3,1),(2,0),(1,24),(0,12)] (by decide +kernel) n507
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n509 : SubRefuteFrom 19327426578 (inpA 1189) 3 := transportAFast [(24,34),(24,33),(24,26),(24,31),(26,25),(25,23),(24,22),(23,21),(22,20),(21,19),(20,18),(19,17),(18,16),(17,15),(16,12),(15,13),(13,11),(13,14),(12,10),(11,9),(10,8),(9,7),(8,6),(7,5),(6,4),(5,3),(4,30),(3,2),(2,1),(1,32)] (by decide +kernel) n501
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n510 : SubRefuteFrom 23622410262 (inpA 1445) 5 := prove_submat1 (target := 2147508240) (ngoal := 21474902022) (m60 := 1048575) (guard := 32) (binit := 33) (lanes := [(19327426578,4)]) (As := [inpA 1189]) (LaneProofs.cons n509 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n511 : SubRefuteFrom 20401172499 (inpA 1253) 5 := transportAFast [(30,14),(16,34),(14,12),(13,31),(12,32),(0,2)] (by decide +kernel) n510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n512 : SubRefuteFrom 369188886 (inpA 1429) 5 := transportAFast [(33,30),(30,29),(29,28),(30,27),(29,26),(28,34),(27,25),(26,31),(25,32),(13,14),(1,2)] (by decide +kernel) n510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n513 : SubRefuteFrom 25082032151 (inpA 1525) 8 := prove_submat1 (target := 3288358928) (ngoal := 21793673223) (m60 := 1152921504606846975) (guard := 2233928386592) (binit := 2373548910689) (lanes := [(7633661959,7),(25082032128,7),(22900985877,6),(25081937943,6),(23622410262,6),(20401172499,6),(369188886,6)]) (As := [inpA 501,inpA 1524,inpA 1397,inpA 1521,inpA 1445,inpA 1253,inpA 1429]) (LaneProofs.cons n505 (LaneProofs.cons n506 (LaneProofs.cons n507 (LaneProofs.cons n508 (LaneProofs.cons n510 (LaneProofs.cons n511 (LaneProofs.cons n512 LaneProofs.nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n514 : SubRefuteFrom 24696157655 (inpA 1511) 8 := transportAFast [(27,23),(23,22),(23,21),(21,20),(23,19),(22,18),(21,17),(20,15),(19,11),(18,10),(17,9),(15,8),(11,7),(10,28),(9,6),(8,26),(7,25),(6,24)] (by decide +kernel) n513
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n515 : SubRefuteFrom 31138633565 (inpA 1895) 8 := transportAFast [(31,33),(27,23),(23,22),(23,20),(23,19),(22,18),(21,17),(20,15),(19,11),(18,10),(17,9),(15,13),(13,8),(11,7),(10,28),(9,25),(8,26),(7,6),(6,24),(1,3)] (by decide +kernel) n513
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n516 : SubRefuteFrom 32715573150 (inpA 1971) 8 := transportAFast [(31,30),(30,33),(16,13),(13,14),(13,12),(16,27),(16,15),(15,11),(14,10),(13,9),(12,8),(11,7),(10,28),(9,25),(8,26),(7,24),(1,0),(0,3)] (by decide +kernel) n513
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n517 : SubRefuteFrom 31625054045 (inpA 1907) 8 := transportAFast [(31,33),(16,14),(13,27),(16,12),(16,15),(15,11),(14,10),(13,9),(12,8),(11,7),(10,28),(9,25),(8,26),(7,6),(6,24),(1,3)] (by decide +kernel) n513
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n518 : SubRefuteFrom 469763868 (inpA 1811) 5 := transportAFast [(33,30),(30,29),(30,28),(30,27),(29,26),(28,16),(27,14),(26,13),(16,15),(15,12),(14,11),(13,10),(12,9),(11,8),(10,34),(9,32),(8,31),(2,1),(1,3)] (by decide +kernel) n510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n519 : SubRefuteFrom 503441310 (inpA 1943) 7 := prove_submat1 (target := 201384208) (ngoal := 302057102) (m60 := 9223372036854775807) (guard := 2080) (binit := 2145) (lanes := [(369188886,6),(469763868,6)]) (As := [inpA 1429,inpA 1811]) (LaneProofs.cons n512 (LaneProofs.cons n518 LaneProofs.nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n520 : SubRefuteFrom 486659933 (inpA 1879) 6 := prove_submat1 (target := 201376016) (ngoal := 285283917) (m60 := 1152921504606846975) (guard := 32) (binit := 32) (lanes := [(469763868,6)]) (As := [inpA 1811]) (LaneProofs.cons n518 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n521 : SubRefuteFrom 251720655 (inpA 983) 5 := prove_submat1 (target := 201384192) (ngoal := 50336463) (m60 := 1152921504606846975) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n522 : SubRefuteFrom 116508 (inpA 1799) 5 := transportAFast [(33,30),(30,29),(29,28),(30,27),(29,26),(28,25),(27,24),(26,23),(25,22),(24,21),(23,20),(22,19),(21,18),(20,17),(19,15),(18,12),(17,11),(15,14),(14,13),(13,10),(12,9),(11,8),(10,34),(9,32),(8,31),(2,1),(1,3)] (by decide +kernel) n510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n523 : SubRefuteFrom 120669 (inpA 1863) 5 := prove_submat1 (target := 49424) (ngoal := 71245) (m60 := 4294967295) (guard := 32) (binit := 31) (lanes := [(116508,6)]) (As := [inpA 1799]) (LaneProofs.cons n522 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n524 : SubRefuteFrom 486541149 (inpA 1875) 5 := transportAFast [(16,28),(16,12),(15,27),(14,26),(12,25),(16,24),(15,23),(14,22),(12,21),(16,20),(15,19),(14,18),(12,17),(12,13)] (by decide +kernel) n523
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n525 : SubRefuteFrom 385970199 (inpA 1493) 5 := transportAFast [(10,28),(10,8),(8,6),(6,27),(10,26),(9,25),(8,24),(6,23),(10,22),(9,21),(8,20),(8,15),(6,19),(10,18),(9,17),(8,13),(6,11),(6,7),(1,3)] (by decide +kernel) n523
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n526 : SubRefuteFrom 453095451 (inpA 1749) 5 := transportAFast [(10,28),(8,6),(6,27),(10,26),(9,25),(8,24),(6,23),(10,22),(9,21),(8,14),(14,20),(8,15),(6,19),(10,18),(9,17),(8,13),(6,11),(6,7),(2,1),(1,3)] (by decide +kernel) n523
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n527 : SubRefuteFrom 520222656 (inpA 2006) 4 := prove_submat1 (target := 201384192) (ngoal := 318838464) (m60 := 18014398509481983) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n528 : SubRefuteFrom 520222687 (inpA 2007) 8 := prove_submat1 (target := 201384208) (ngoal := 318838479) (m60 := 0x7ffffffffffffffffffffff) (guard := 142971416741920) (binit := 156305176799328) (lanes := [(503441310,8),(486659933,7),(251720655,6),(120669,6),(486541149,6),(385970199,6),(453095451,6),(520222656,5)]) (As := [inpA 1943,inpA 1879,inpA 983,inpA 1863,inpA 1875,inpA 1493,inpA 1749,inpA 2006]) (LaneProofs.cons n519 (LaneProofs.cons n520 (LaneProofs.cons n521 (LaneProofs.cons n523 (LaneProofs.cons n524 (LaneProofs.cons n525 (LaneProofs.cons n526 (LaneProofs.cons n527 LaneProofs.nil)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n529 : SubRefuteFrom 29444126427 (inpA 1783) 8 := transportAFast [(2,14),(14,34),(14,26),(14,8),(2,33),(26,32),(8,31),(14,30),(2,29),(8,23),(14,22),(2,21),(8,20),(14,19),(13,27),(2,18),(9,12),(8,17),(7,24),(2,11),(3,16),(2,5),(1,28),(0,10)] (by decide +kernel) n528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n530 : SubRefuteFrom 14176800768 (inpA 884) 4 := prove_submat1 (target := 9865052160) (ngoal := 4311748608) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (As := []) LaneProofs.nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n531 : SubRefuteFrom 16357847040 (inpA 1012) 6 := prove_submat1 (target := 12012544000) (ngoal := 4345303040) (m60 := 4294967295) (guard := 2080) (binit := 2144) (lanes := [(7633661952,6),(14176800768,5)]) (As := [inpA 500,inpA 884]) (LaneProofs.cons n502 (LaneProofs.cons n530 LaneProofs.nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n532 : SubRefuteFrom 15267266574 (inpA 945) 4 := transportAFast [(31,30),(30,33),(13,12),(12,27),(14,26),(13,25),(12,24),(14,23),(13,22),(12,21),(14,20),(13,19),(12,18),(14,17),(13,16),(12,15),(1,0),(0,3)] (by decide +kernel) n503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n533 : SubRefuteFrom 13958696973 (inpA 869) 4 := transportAFast [(31,33),(13,15),(1,3)] (by decide +kernel) n503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n534 : SubRefuteFrom 16357847055 (inpA 1013) 7 := prove_submat1 (target := 12012544000) (ngoal := 4345303055) (m60 := 0xffffffffffffffff) (guard := 8521760) (binit := 9054240) (lanes := [(7633661959,7),(16357847040,7),(15267266574,5),(13958696973,5)]) (As := [inpA 501,inpA 1012,inpA 945,inpA 869]) (LaneProofs.cons n505 (LaneProofs.cons n531 (LaneProofs.cons n532 (LaneProofs.cons n533 LaneProofs.nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n535 : SubRefuteFrom 30534533148 (inpA 1841) 5 := transportAFast [(31,33),(16,28),(13,27),(14,26),(16,25),(13,24),(14,23),(16,22),(13,21),(14,20),(16,19),(13,18),(14,17),(13,15),(1,3)] (by decide +kernel) n510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n536 : SubRefuteFrom 32715571230 (inpA 1969) 6 := prove_submat1 (target := 10938744848) (ngoal := 21776826382) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(30534533148,6)]) (As := [inpA 1841]) (LaneProofs.cons n535 LaneProofs.nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n537 : SubRefuteFrom 32715694110 (inpA 1973) 7 := prove_submat1 (target := 10938802192) (ngoal := 21776891918) (m60 := 0xffffffffffffffff) (guard := 2080) (binit := 2081) (lanes := [(369188886,6),(32715571230,7)]) (As := [inpA 1429,inpA 1969]) (LaneProofs.cons n512 (LaneProofs.cons n536 LaneProofs.nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n538 : SubRefuteFrom 16357848000 (inpA 1014) 7 := prove_submat1 (target := 12012544256) (ngoal := 4345303744) (m60 := 9223372036854775807) (guard := 2080) (binit := 2144) (lanes := [(16357847040,7),(7633661952,6)]) (As := [inpA 1012,inpA 500]) (LaneProofs.cons n531 (LaneProofs.cons n502 LaneProofs.nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n539 : SubRefuteFrom 32715696000 (inpA 1974) 7 := transportAFast [(2,34),(26,31),(1,28),(1,3),(14,33),(13,27),(1,16),(2,0),(1,12),(0,30),(3,24),(2,10),(1,9),(0,8),(3,7),(2,6),(1,5),(0,4)] (by decide +kernel) n534
abbrev Ln540 : List (ℕ × ℕ) := [(25082032151,9),(24696157655,9),(31138633565,9),(32715573150,9),(31625054045,9),(520222687,9),(29444126427,9),(16357847055,8),(32715694110,8),(16357848000,8),(32715696000,8)]
abbrev In540 : List W := mkInpwA 33806219231 12012544272 Ln540 (inpA 2039)
abbrev fn540 (k : ℕ) (s : St) : Bool := !noptF 33806219231 12012544272 21793674959 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820 k s.ls s.pz s.ws
abbrev rn540 : List St := (In540.sublists.filter (fun l => reqIn 33806219231 [258048,17452565520,8726282760,4363141380,2181570690,67645734912,63,4032,1090785345,1056964608] l && okRoot 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820 0x238e38e28a28a28a2 11 l)).map (fun l => ⟨0, Nat.sub 0x238e38e28a28a28a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cn540 : (checkNodeS 33806219231 12012544272 21793674959 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820 0x238e38e28a28a28a2 11 Ln540 && checkLanesAv (inpA 2039) Ln540 [inpA 1525,inpA 1511,inpA 1895,inpA 1971,inpA 1907,inpA 2007,inpA 1783,inpA 1013,inpA 1973,inpA 1014,inpA 1974]) = true := by decide +kernel
def kn540 : List St := (rn540).flatMap (kidsL 33806219231 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma on540s_0 : ((kn540).take 12).all (fn540 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma on540s_1 : (((kn540).drop 12).take 6).all (fn540 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma on540s_2 : ((kn540).drop 18).all (fn540 10) = true := by decide +kernel
lemma on540s : (kn540).all (fn540 10) = true :=
  all_first (kn540) (fn540 10) 12 on540s_0 (all_next (kn540) (fn540 10) 12 6 on540s_1 on540s_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma on540 : (rn540).all (fn540 11) = true := expand_refute 33806219231 12012544272 21793674959 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820 8 (rn540) (by decide +kernel) on540s
lemma n540 : RootFree 33806219231 (inpA 2039) 11 [258048,17452565520,8726282760,4363141380,2181570690,67645734912,63,4032,1090785345,1056964608] := prove_rootFreeS (boolAndL cn540) (ball_of_lp (LaneProofs.cons n513 (LaneProofs.cons n514 (LaneProofs.cons n515 (LaneProofs.cons n516 (LaneProofs.cons n517 (LaneProofs.cons n528 (LaneProofs.cons n529 (LaneProofs.cons n534 (LaneProofs.cons n537 (LaneProofs.cons n538 (LaneProofs.cons n539 LaneProofs.nil))))))))))) (boolAndR cn540)) on540
lemma n541 : RootFree 33806219231 (inpA 2039) 11 [17452565520,8726282760,4363141380,2181570690,67645734912,63,4032,1090785345,1056964608] := rootFree_split 258048 (by decide +kernel) n500 n540
lemma n542 : RootFree 33806219231 (inpA 2039) 11 [8726282760,4363141380,2181570690,67645734912,63,4032,1090785345,1056964608] := rootFree_split 17452565520 (by decide +kernel) n486 n541
lemma n543 : RootFree 33806219231 (inpA 2039) 11 [4363141380,2181570690,67645734912,63,4032,1090785345,1056964608] := rootFree_split 8726282760 (by decide +kernel) n484 n542
lemma n544 : RootFree 33806219231 (inpA 2039) 11 [2181570690,67645734912,63,4032,1090785345,1056964608] := rootFree_split 4363141380 (by decide +kernel) n437 n543
lemma n545 : RootFree 33806219231 (inpA 2039) 11 [67645734912,63,4032,1090785345,1056964608] := rootFree_split 2181570690 (by decide +kernel) n434 n544
lemma n546 : RootFree 33806219231 (inpA 2039) 11 [63,4032,1090785345,1056964608] := rootFree_split 67645734912 (by decide +kernel) n414 n545
lemma n547 : RootFree 33806219231 (inpA 2039) 11 [4032,1090785345,1056964608] := rootFree_split 63 (by decide +kernel) n397 n546
lemma n548 : RootFree 33806219231 (inpA 2039) 11 [1090785345,1056964608] := rootFree_split 4032 (by decide +kernel) n389 n547
lemma n549 : RootFree 33806219231 (inpA 2039) 11 [1056964608] := rootFree_split 1090785345 (by decide +kernel) n362 n548
lemma n550 : RootFree 33806219231 (inpA 2039) 11 [] := rootFree_split 1056964608 (by decide +kernel) n315 n549
lemma n551 : SubRefuteFrom 33806219231 (inpA 2039) 11 := subRefuteFrom_of_rootFree n550
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n552 : RootFree 68702961663 (inpA 4087) 12 [34905131040] := prove_rootFree1 (target := 12549546256) (ngoal := 56153415407) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(33806219231,12)]) (As := [inpA 2039]) (LaneProofs.cons n551 LaneProofs.nil) (by decide +kernel)
lemma n553 : RootFree 68702961663 (inpA 4087) 12 [] := rootFree_split 34905131040 (by decide +kernel) n238 n552
lemma n554 : SubRefuteFrom 68702961663 (inpA 4087) 12 := subRefuteFrom_of_rootFree n553
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n555 : RootFree 68719476735 (inpA 4095) 13 [16515072] := prove_rootFree1 (target := 12552429840) (ngoal := 56167046895) (m60 := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(68702961663,13)]) (As := [inpA 4087]) (LaneProofs.cons n554 LaneProofs.nil) (by decide +kernel)
lemma n556 : RootFree 68719476735 (inpA 4095) 13 [] := rootFree_split 16515072 (by decide +kernel) n110 n555
lemma n557 : SubRefuteFrom 68719476735 (inpA 4095) 13 := subRefuteFrom_of_rootFree n556
lemma main_refute : SubRefute CELL_FULL 13 := subRefute_of_all (subRefuteFrom_av (by decide +kernel) n557)

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (12552429840 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
      (12552429840 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125413__k14_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 10]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [13, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [15, 9]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [18, 8]⟩, ⟨.or, [19, 17]⟩, ⟨.and, [20, 14]⟩, ⟨.or, [21, 12]⟩, ⟨.or, [19, 2]⟩, ⟨.and, [23, 16]⟩, ⟨.or, [24, 22]⟩], 25⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125413__k14_aux

open PEqualNP.Outside.V_meta_125413__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125413__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12552429840 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12552429840 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_⟩, fun C hb hrb hr => lower C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
