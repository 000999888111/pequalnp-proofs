import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_125246__k14_aux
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

def mkPairs0 (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

def mkPre (P : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if P.length ≤ 64 then [] else (List.range 64).map fun t => P.getD ((t * 37) % P.length) (0, 0)

def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  mkPre (mkPairs0 M target cells) ++ mkPairs0 M target cells

lemma mkPre_length (P : List (ℕ × ℕ)) : (mkPre P).length = if P.length ≤ 64 then 0 else 64 := by
  unfold mkPre; split_ifs <;> simp

lemma mkPre_mem {P : List (ℕ × ℕ)} {x : ℕ × ℕ} (h : x ∈ mkPre P) : x ∈ P := by
  unfold mkPre at h
  split_ifs at h with hl
  · simp at h
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
    have hlt : t * 37 % P.length < P.length := Nat.mod_lt _ (by omega)
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt

lemma valid_mkPairs0 (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs0 M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs0, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩

lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  rcases List.mem_append.mp hpq with h | h
  · exact valid_mkPairs0 M target cells pq (mkPre_mem h)
  · exact valid_mkPairs0 M target cells pq h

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

def KWSpanSpec (step source packed n : ℕ) : Prop :=
  ∀ r, packed.testBit r = true ↔ ∃ j < n, source.testBit (r + j * step) = true

def kwSpanLinear (s x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => kwSpanLinear s x n ||| (x >>> (n*s))

def kwSpanCore (s x : ℕ) : ℕ → ℕ → ℕ
  | 0, n => kwSpanLinear s x n
  | f+1, n =>
    if n ≤ 1 then kwSpanLinear s x n else
    let h := n/2
    let a := kwSpanCore s x f h
    let b := a ||| (a >>> (h*s))
    if n%2 = 0 then b else b ||| (x >>> ((h+h)*s))

def kwSpan (step n x : ℕ) : ℕ := kwSpanCore step x 5 n

def kwRowStarts (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => kwRowStarts d n ||| 2 ^ (n*d)

def kwRowBits (rowStarts d x : ℕ) : ℕ := rowStarts &&& kwSpan 1 d x

def kwColBits (n d x : ℕ) : ℕ := (2^d-1) &&& kwSpan d n x

def kwPairs (ps ns : List ℕ) := ps.flatMap fun p => ns.map (fun q => (p,q))

def kwPos (M t : ℕ) (cells : List ℕ) := cells.filter fun b => M.testBit b && t.testBit b

def kwNeg (M t : ℕ) (cells : List ℕ) := cells.filter fun b => M.testBit b && !t.testBit b

def qUnsignedCovers : List W → ℕ × ℕ
  | [] => (0,0)
  | w :: rest =>
    let c := qUnsignedCovers rest
    (w.s1 ||| c.1, (w.s1 &&& c.1) ||| c.2)

def qSignedMasks (dup : ℕ) (w : W) : ℕ × ℕ :=
  let u := w.s1 ^^^ (w.s1 &&& dup)
  let p := u &&& w.s0
  (p,u ^^^ p)

def qSide (d : Bool) (x : ℕ × ℕ) : ℕ := if d then x.1 else x.2

def qPairOr (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 ||| b.1,a.2 ||| b.2)

def qForceFold (dup : ℕ) : List W → ℕ × ℕ
  | [] => (0,0)
  | w::ws =>
    let x := qSignedMasks dup w
    let tail := qForceFold dup ws
    if x.1 == 0 || x.2 == 0 then tail else qPairOr x tail

def qForceMasks (ws : List W) := qForceFold (qUnsignedCovers ws).2 ws

def QForcePrivate (ws : List W) (w : W) (r : ℕ) (d : Bool) : Prop :=
  w ∈ ws ∧ w.s1.testBit r = true ∧ w.s0.testBit r = d ∧ ∀ u ∈ ws, u.s1.testBit r = true → u = w

def kwForce (n d rowStarts : ℕ) (ws : List W) : Bool :=
  let a := qForceMasks ws
  (kwRowBits rowStarts d a.1 &&& kwRowBits rowStarts d a.2 == 0) &&
  (kwColBits n d a.1 &&& kwColBits n d a.2 == 0)

def kwGuard (cell target k : ℕ) (ws : List W) : Bool :=
  let n := (kwPos cell target (List.range 36)).length
  let d := (kwNeg cell target (List.range 36)).length
  let rows := kwRowStarts d n
  if Nat.beq k (lenW ws + 1) then kwForce n d rows ws
  else true

def stP {β : Type} (p : ℕ × ℕ) (f : ℕ → ℕ → β) : β := Prod.rec (motive := fun _ => β) f p
theorem stP_eq {β : Type} (p : ℕ × ℕ) (f : ℕ → ℕ → β) : stP p f = f p.1 p.2 := by cases p; rfl

def kwSpanS (s x : ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun j ih => stT ih fun a => Nat.lor a (Nat.shiftRight x (Nat.mul j s))) n

def qCovS (ws : List W) : ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
    (fun w _ ih => stP ih fun c1 c2 => stT c1 fun u => stT c2 fun dd => (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd)) ws

def qForceFoldS (dup : ℕ) (ws : List W) : ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
    (fun w _ ih => stP ih fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
        stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u =>
        stT (Nat.land u w.s0) fun p =>
        stT (Nat.xor u p) fun q =>
          Bool.rec (motive := fun _ => ℕ × ℕ)
            (Bool.rec (motive := fun _ => ℕ × ℕ) (Nat.lor p t1, Nat.lor q t2) (t1, t2) (Nat.beq q 0))
            (t1, t2) (Nat.beq p 0)) ws

def kwForceS (n d rowStarts : ℕ) (ws : List W) : Bool :=
  stP (qCovS ws) fun _ dp => stT dp fun dup =>
    stP (qForceFoldS dup ws) fun a1 a2 => stT a1 fun x => stT a2 fun y =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (stT (Nat.sub (Nat.pow 2 d) 1) fun cm =>
            and (Nat.beq (Nat.land (Nat.land rowStarts (kwSpanS 1 x d)) (Nat.land rowStarts (kwSpanS 1 y d))) 0)
                (Nat.beq (Nat.land (Nat.land cm (kwSpanS d x n)) (Nat.land cm (kwSpanS d y n))) 0))
          true (Nat.beq y 0))
        true (Nat.beq x 0)

def kwGuardF (cell target k : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) true
    (stT (kwPos cell target (List.range 36)).length fun n =>
     stT (kwNeg cell target (List.range 36)).length fun d =>
     stT (kwRowStarts d n) fun rows => kwForceS n d rows ws)
    (Nat.beq k (Nat.succ (lenW ws)))

def kwSpanD (s x : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun n => kwSpanS s x n)
    (fun _ ih n =>
      Bool.rec (motive := fun _ => ℕ)
        (stT (Nat.div n 2) fun h =>
         stT (ih h) fun a =>
         stT (Nat.lor a (Nat.shiftRight a (Nat.mul h s))) fun b =>
           Bool.rec (motive := fun _ => ℕ) (Nat.lor b (Nat.shiftRight x (Nat.mul (Nat.add h h) s))) b (Nat.beq (Nat.mod n 2) 0))
        (kwSpanS s x n)
        (Nat.ble n 1))

def kwForceD (n d rowStarts : ℕ) (ws : List W) : Bool :=
  stP (qCovS ws) fun _ dp => stT dp fun dup =>
    stP (qForceFoldS dup ws) fun a1 a2 => stT a1 fun x => stT a2 fun y =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (stT (Nat.sub (Nat.pow 2 d) 1) fun cm =>
            and (Nat.beq (Nat.land (Nat.land rowStarts (kwSpanD 1 x 5 d)) (Nat.land rowStarts (kwSpanD 1 y 5 d))) 0)
                (Nat.beq (Nat.land (Nat.land cm (kwSpanD d x 5 n)) (Nat.land cm (kwSpanD d y 5 n))) 0))
          true (Nat.beq y 0))
        true (Nat.beq x 0)

def kwGuardD (cell target k : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) true
    (stT (kwPos cell target (List.range 36)).length fun n =>
     stT (kwNeg cell target (List.range 36)).length fun d =>
     stT (kwRowStarts d n) fun rows => kwForceD n d rows ws)
    (Nat.beq k (Nat.succ (lenW ws)))

def fdN (a s : ℕ) : ℕ := Nat.lor a (Nat.shiftRight a s)

def rowT (L x : ℕ) : ℕ := Nat.lor (Nat.add (Nat.land x L) L) x

def colT (d x : ℕ) : ℕ :=
  fdN (fdN (fdN (fdN (fdN x (Nat.mul 16 d)) (Nat.mul 8 d)) (Nat.mul 4 d)) (Nat.mul 2 d)) (Nat.mul 1 d)
def kwForceM (d L H cm full : ℕ) (ws : List W) : Bool :=
  stP (qCovS ws) fun _ dp => stT dp fun dup =>
    stP (qForceFoldS dup ws) fun a1 a2 => stT (Nat.land a1 full) fun x => stT (Nat.land a2 full) fun y =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false
            (Nat.beq (Nat.land cm (Nat.land (colT d x) (colT d y))) 0)
            (Nat.beq (Nat.land H (Nat.land (rowT L x) (rowT L y))) 0))
          true (Nat.beq y 0))
        true (Nat.beq x 0)
def kwTop (n d : ℕ) : ℕ := Nat.shiftRight (Nat.mul (kwRowStarts d n) (Nat.pow 2 d)) 1
def kwFull (n d : ℕ) : ℕ := Nat.sub (Nat.pow 2 (Nat.mul n d)) 1
def kwGuardM (cell target k : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) true
    (stT (kwPos cell target (List.range 36)).length fun n =>
     stT (kwNeg cell target (List.range 36)).length fun d =>
     stT (kwTop n d) fun H => stT (kwFull n d) fun full =>
     stT (Nat.xor full H) fun L =>
     stT (Nat.sub (Nat.pow 2 d) 1) fun cm => kwForceM d L H cm full ws)
    (Nat.beq k (Nat.succ (lenW ws)))

def shW (D : ℕ) (ws : List W) : List W :=
  List.rec (motive := fun _ => List W) []
    (fun w _ ih => (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D, Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: ih) ws
def preD (n d : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) 64 0 (Nat.ble (Nat.mul n d) 64)
def qFoldR (B dup : ℕ) (ws : List W) : ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
    (fun w _ ih => stP ih fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
        stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u =>
        stT (Nat.land u w.s0) fun p =>
        stT (Nat.xor u p) fun q =>
          Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2)
            (Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2) (Nat.lor p t1, Nat.lor q t2) (Nat.ble B q))
            (Nat.ble B p)) ws

def kwForceR (d L H cm full D : ℕ) (ws : List W) : Bool :=
  stP (qCovS ws) fun _ dp => stT dp fun dup =>
    stP (qFoldR (Nat.pow 2 D) dup ws) fun a1 a2 =>
    stT (Nat.land (Nat.shiftRight a1 D) full) fun x => stT (Nat.land (Nat.shiftRight a2 D) full) fun y =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false
            (Nat.beq (Nat.land cm (Nat.land (colT d x) (colT d y))) 0)
            (Nat.beq (Nat.land H (Nat.land (rowT L x) (rowT L y))) 0))
          true (Nat.beq y 0))
        true (Nat.beq x 0)

def kwGuardP (cell target k : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) true
    (stT (kwPos cell target (List.range 36)).length fun n =>
     stT (kwNeg cell target (List.range 36)).length fun d =>
     stT (kwTop n d) fun H => stT (kwFull n d) fun full =>
     stT (Nat.xor full H) fun L =>
     stT (Nat.sub (Nat.pow 2 d) 1) fun cm => stT (preD n d) fun D => kwForceR d L H cm full D ws)
    (Nat.beq k (Nat.succ (lenW ws)))

def kwGuardH (m60 cell target k : ℕ) (ws : List W) : Bool := kwGuardP cell target k ws

lemma kwNoReach (c w : Bool) (h : !w = true) : !(c && w) = true := by
  cases c <;> simp_all

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ ls pz ws => kwGuardH m60 cell target (k2+3) ws && stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws)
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
  change !(kwGuardH m60 cell target (k+3) s.ws && stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) = true
  apply kwNoReach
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

theorem kwSpanZero (step source : ℕ) : KWSpanSpec step source 0 0 := by
  intro r
  simp

theorem kwSpanOne (step source : ℕ) : KWSpanSpec step source source 1 := by
  intro r
  simp

theorem kwSpanMerge {step src a b n m : ℕ}
    (ha : KWSpanSpec step src a n) (hb : KWSpanSpec step src b m) :
    KWSpanSpec step src (a ||| (b >>> (n * step))) (n + m) := by
  intro r
  rw [Nat.testBit_lor, Nat.testBit_shiftRight, Bool.or_eq_true, ha r, hb (n*step+r)]
  constructor
  · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
    · exact ⟨j, by omega, h⟩
    · refine ⟨n+j, by omega, ?_⟩
      simpa only [Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  · rintro ⟨j, hj, h⟩
    by_cases hlt : j < n
    · exact Or.inl ⟨j, hlt, h⟩
    · right
      refine ⟨j-n, by omega, ?_⟩
      have he : n + (j-n) = j := by omega
      have hw : r + j*step = n*step+r+(j-n)*step := by
        conv_lhs => rw [← he, Nat.add_mul]
        ac_rfl
      rwa [← hw]

theorem kwSpanLinear_spec (s x n : ℕ) : KWSpanSpec s x (kwSpanLinear s x n) n := by
  induction n with
  | zero => exact kwSpanZero _ _
  | succ n ih => exact kwSpanMerge ih (kwSpanOne _ _)

theorem kwSpanCore_spec (s x f n : ℕ) : KWSpanSpec s x (kwSpanCore s x f n) n := by
  induction f generalizing n with
  | zero => exact kwSpanLinear_spec _ _ _
  | succ f ih =>
    simp only [kwSpanCore]
    split
    · exact kwSpanLinear_spec _ _ _
    · have h := kwSpanMerge (ih (n/2)) (ih (n/2))
      split
      · rename_i hn
        have hn' : n/2+n/2 = n := by omega
        rwa [hn'] at h
      · rename_i hn
        have hn' : n/2+n/2+1 = n := by omega
        have hh := kwSpanMerge h (kwSpanOne s x)
        rwa [hn'] at hh

theorem kwSpan_testBit (step n x r : ℕ) :
    (kwSpan step n x).testBit r = true ↔ ∃ j < n, x.testBit (r+j*step) = true :=
  kwSpanCore_spec step x 5 n r

theorem kwRowStarts_bit (d n r : ℕ) :
    (kwRowStarts d n).testBit r = true ↔ ∃ i < n, r=i*d := by
  induction n with
  | zero => simp [kwRowStarts]
  | succ n ih =>
    rw [kwRowStarts, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi, h⟩ | he)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n, by omega, he.symm⟩
    · rintro ⟨i, hi, h⟩
      by_cases hl : i < n
      · exact Or.inl ⟨i, hl, h⟩
      · have : i = n := by omega
        subst i
        exact Or.inr h.symm

theorem kwRows_overlap {n d x y : ℕ}
    (h : kwRowBits (kwRowStarts d n) d x &&& kwRowBits (kwRowStarts d n) d y ≠ 0) :
    ∃ i < n, (∃ j < d, x.testBit (i*d+j) = true) ∧ (∃ j < d, y.testBit (i*d+j) = true) := by
  obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
  simp only [kwRowBits, Nat.testBit_land, Bool.and_eq_true, kwRowStarts_bit, kwSpan_testBit, Nat.mul_one] at hr
  obtain ⟨⟨⟨i,hi,he⟩, hx⟩, _, hy⟩ := hr
  subst r
  exact ⟨i,hi,hx,hy⟩

theorem kwCols_overlap {n d x y : ℕ}
    (h : kwColBits n d x &&& kwColBits n d y ≠ 0) :
    ∃ j < d, (∃ i < n, x.testBit (i*d+j) = true) ∧ (∃ i < n, y.testBit (i*d+j) = true) := by
  obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
  simp only [kwColBits, Nat.testBit_land, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, kwSpan_testBit] at hr
  obtain ⟨⟨hi, hx⟩, _, hy⟩ := hr
  exact ⟨r,hi, by simpa only [Nat.add_comm r] using hx, by simpa only [Nat.add_comm r] using hy⟩

theorem kwPairs_length (ps ns : List ℕ) : (kwPairs ps ns).length = ps.length * ns.length := by
  induction ps with
  | nil => simp [kwPairs]
  | cons p ps ih => change (ns.map _ ++ kwPairs ps ns).length = _
                    simp only [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem kwPairs_index_lt {ps ns : List ℕ} {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length) :
    i * ns.length + j < (kwPairs ps ns).length := by
  rw [kwPairs_length]
  calc
    _ < i * ns.length + ns.length := Nat.add_lt_add_left hj _
    _ = (i+1) * ns.length := (Nat.succ_mul _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hi

theorem kwPairs_get {ps ns : List ℕ} {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length) :
    (kwPairs ps ns)[i * ns.length + j]'(kwPairs_index_lt hi hj) = (ps[i],ns[j]) := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero =>
      simp only [kwPairs, List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by simpa using hj), List.getElem_map]
    | succ i =>
      have h' : i < ps.length := by simpa using hi
      have hh := ih h'
      simp only [kwPairs, List.flatMap_cons, Nat.succ_mul, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp; omega)]
      simpa only [kwPairs,List.length_map,show i * ns.length + ns.length + j - ns.length = i * ns.length + j by omega] using hh

def QDir (d : Bool) (w i j : ℕ) := w.testBit i = d ∧ w.testBit j = !d

structure Q2Fact (pairs : List (ℕ × ℕ)) (s : Finset ℕ) where
  word : ℕ
  color : ℕ → Option Bool
  mono : ∀ i j, QDir true word i j → ∃ w ∈ s, color w = none ∧ QDir true w i j
  covers : ∀ i j, (i,j) ∈ pairs → word.testBit i ≠ word.testBit j ∨
    ∃ w ∈ s, ∃ d : Bool, color w = some d ∧ QDir d w i j

def QUnate (pairs : List (ℕ × ℕ)) (s : Finset ℕ) (sg : ℕ → Bool) : Prop :=
  ∀ i j, (i,j) ∈ pairs → ∃ w ∈ s, QDir (sg w) w i j

theorem q2_of_unate {ps s sg} (h : QUnate ps s sg) : Nonempty (Q2Fact ps s) := by
  refine ⟨⟨0,fun w => some (sg w), ?_, ?_⟩⟩
  · intro i j hh; simp [QDir] at hh
  · intro i j hij; obtain ⟨w,hw,hd⟩ := h i j hij; exact Or.inr ⟨w,hw,sg w,rfl,hd⟩

theorem qDir_ne {d : Bool} {w i j : ℕ} (h : QDir d w i j) : w.testBit i ≠ w.testBit j := by
  obtain ⟨h1,h2⟩ := h; rw [h1,h2]; cases d <;> decide

theorem qDir_bop {d : Bool} {M a b z i j : ℕ} (hz : z ∈ bopM M a b) (h : QDir d z i j) :
    QDir d a i j ∨ QDir d b i j := by
  cases d
  · exact bopM_anti M i j a b z hz h
  · exact bopM_mon M i j a b z hz h

theorem q2_pure {ps : List (ℕ × ℕ)} {M a b z : ℕ} {r : Finset ℕ}
    (na : a ∉ r) (nb : b ∉ r) (hz : z ∈ bopM M a b) (old : Q2Fact ps (insert z r)) :
    Nonempty (Q2Fact ps (insert a (insert b r))) := by
  let color := fun w => if w = a ∨ w = b then old.color z else old.color w
  have move {d : Bool} {c : Option Bool} {i j w : ℕ} (hw : w ∈ insert z r) (hc : old.color w = c)
      (hd : QDir d w i j) : ∃ v ∈ insert a (insert b r), color v = c ∧ QDir d v i j := by
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases qDir_bop hz hd with ha | hb
      · exact ⟨a,by simp,by simp [color,hc],ha⟩
      · exact ⟨b,by simp,by simp [color,hc],hb⟩
    · have hna : w ≠ a := fun e => na (e ▸ hw)
      have hnb : w ≠ b := fun e => nb (e ▸ hw)
      exact ⟨w,by simp [hw],by simp [color,hna,hnb,hc],hd⟩
  refine ⟨⟨old.word,color,?_,?_⟩⟩
  · intro i j hq
    obtain ⟨w,hw,hc,hd⟩ := old.mono i j hq
    exact move hw hc hd
  · intro i j hij; rcases old.covers i j hij with hq | ⟨w,hw,d,hc,hd⟩
    · exact Or.inl hq
    · obtain ⟨v,hv,vc,vd⟩ := move hw hc hd; exact Or.inr ⟨v,hv,d,vc,vd⟩

theorem q2_unary {ps : List (ℕ × ℕ)} {M a z : ℕ} {r : Finset ℕ} {sg : ℕ → Bool}
    (hm : ∀ p ∈ ps, M.testBit p.1 = true ∧ M.testBit p.2 = true)
    (hz : z ∈ uopM M a) (old : QUnate ps (insert z r) sg) :
    Nonempty (Q2Fact ps (insert a r)) := by
  let c := fun v => if v = a then none else some (sg v)
  refine ⟨⟨a,c,fun _ _ h => ⟨a,by simp,by simp [c],h⟩,?_⟩⟩
  intro i j hij; obtain ⟨v,hv,hd⟩ := old i j hij
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact Or.inl (uopM_sep M i j (hm _ hij).1 (hm _ hij).2 a v hz (qDir_ne hd))
  · by_cases eq : v = a
    · exact Or.inl (eq ▸ qDir_ne hd)
    · exact Or.inr ⟨v,by simp [hv],sg v,by simp [c,eq],hd⟩

theorem q2_shared {ps : List (ℕ × ℕ)} {M a b z : ℕ} {r : Finset ℕ} {sg : ℕ → Bool}
    (hab : a ≠ b) (hz : z ∈ bopM M a b) (hb : b ∈ r → sg b = sg z)
    (old : QUnate ps (insert z r) sg) : Nonempty (Q2Fact ps (insert a (insert b r))) := by
  let c := fun v => if v = a then none else if v = b then some (sg z) else some (sg v)
  refine ⟨⟨a,c,fun _ _ h => ⟨a,by simp,by simp [c],h⟩,?_⟩⟩
  intro i j hij; obtain ⟨v,hv,hd⟩ := old i j hij
  rcases Finset.mem_insert.mp hv with rfl | hv
  · rcases qDir_bop hz hd with ha | hb'
    · exact Or.inl (qDir_ne ha)
    · exact Or.inr ⟨b,by simp,sg v,by simp [c,Ne.symm hab],hb'⟩
  · by_cases ea : v = a
    · exact Or.inl (ea ▸ qDir_ne hd)
    · refine Or.inr ⟨v,by simp [hv],sg v,?_,hd⟩
      by_cases eb : v = b
      · subst v; simp [c,Ne.symm hab,hb hv]
      · simp [c,ea,eb]

theorem qUnate_tight {M target : ℕ} {ps : List (ℕ × ℕ)} {zs : List ℕ} {s : Finset ℕ}
    (hp : ∀ p ∈ ps, target.testBit p.1 = true ∧ target.testBit p.2 = false)
    (h : liveTrace (bopM M) (uopM M) target zs s) (hc : s.card = zs.length+1) :
    QUnate ps s (fun _ => true) := by
  intro i j him
  exact liveTrace_tight (fun w => QDir true w i j) (hp _ him) (fun _ _ _ hz h => qDir_bop hz h) h hc

theorem qUnate_slack {M target : ℕ} {ps : List (ℕ × ℕ)} {zs : List ℕ} {s : Finset ℕ}
    (hp : ∀ pq ∈ ps, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (h : liveTrace (bopM M) (uopM M) target zs s) (hc : zs.length ≤ s.card) : ∃ sg, QUnate ps s sg := by
  have card := liveTrace_card h
  by_cases eq : s.card = zs.length+1
  · exact ⟨_,qUnate_tight (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.2⟩) h eq⟩
  · obtain ⟨R,S,hR,hS,hd,hc'⟩ := liveTrace_slack1_split hp zs s h (by omega)
    refine ⟨fun w => decide (w ∈ R),?_⟩
    intro i j hm
    obtain ⟨idx,hi,he⟩ := List.getElem_of_mem hm
    rcases hc' idx hi with ⟨w,hw,hd'⟩ | ⟨w,hw,hd'⟩
    · exact ⟨w,hR hw,by simpa [QDir,he,hw] using hd'⟩
    · have nr := Finset.disjoint_right.mp hd hw
      exact ⟨w,hS hw,by simpa [QDir,he,nr] using hd'⟩

theorem q2_of_trace {M target : ℕ} {ps : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ ps, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {s : Finset ℕ}
    (h : liveTrace (bopM M) (uopM M) target zs s) (hc : zs.length ≤ s.card+1) :
    Nonempty (Q2Fact ps s) := by
  induction zs generalizing s with
  | nil =>
    obtain ⟨sg,hs⟩ := qUnate_slack hp h (by simp); exact q2_of_unate hs
  | cons z zs ih =>
    by_cases small : (z::zs).length ≤ s.card
    · obtain ⟨sg,hs⟩ := qUnate_slack hp h small; exact q2_of_unate hs
    have exactCard : s.card = zs.length := by simp only [List.length_cons] at hc small; omega
    rcases h with ⟨s',⟨F,r,hok,hout,hs,rfl⟩,ht⟩
    have znot : z ∉ r := fun hz => hout (hs ▸ Finset.mem_union_right _ hz)
    have newCard : (insert z r).card = r.card+1 := Finset.card_insert_of_notMem znot
    rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
    · have hset : s = insert a (insert b r) := by rw [hs]; ext w; simp
      rw [hset] at exactCard ⊢
      by_cases ha : a ∈ r <;> by_cases hb : b ∈ r
      · have rc : r.card = zs.length := by simpa [ha,hb] using exactCard
        exact q2_shared hab hz (fun _ => rfl) (qUnate_tight (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.2⟩) ht (by omega))
      · have rc : r.card+1 = zs.length := by simpa [ha,hb,hab,Finset.card_insert_of_notMem] using exactCard
        obtain ⟨sg,hsg⟩ := qUnate_slack hp ht (by omega)
        exact q2_shared hab hz (fun h => (hb h).elim) hsg
      · have rc : r.card+1 = zs.length := by simpa [ha,hb,hab,Finset.card_insert_of_notMem] using exactCard
        obtain ⟨sg,hsg⟩ := qUnate_slack hp ht (by omega)
        have hz' : z ∈ bopM M b a := by simpa [bopM,Nat.and_comm b a,Nat.or_comm b a] using hz
        rw [Finset.insert_comm a b]
        exact q2_shared (Ne.symm hab) hz' (fun h => (ha h).elim) hsg
      · have rc : r.card+1+1 = zs.length := by simpa [ha,hb,hab,Finset.card_insert_of_notMem] using exactCard
        obtain ⟨ft⟩ := ih ht (by omega)
        exact q2_pure ha hb hz ft
    · have hset : s = insert a r := by rw [hs]; ext; simp
      rw [hset] at exactCard ⊢
      have rc : zs.length ≤ r.card+1 := by rw [← exactCard]; exact Finset.card_insert_le _ _
      obtain ⟨sg,hsg⟩ := qUnate_slack hp ht (by omega)
      exact q2_unary (fun p h => ⟨(hp p h).1,(hp p h).2.2.1⟩) hz hsg

def QUniq (s : Finset ℕ) (w i j : ℕ) : Prop :=
  ∀ v ∈ s, v.testBit i ≠ v.testBit j → v = w

theorem qUniqueQDir {ps s w i j} (q : Q2Fact ps s) (hu : QUniq s w i j)
    (diff : q.word.testBit i ≠ q.word.testBit j) :
    q.color w = none ∧ (q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j) := by
  cases h1 : q.word.testBit i <;> cases h2 : q.word.testBit j <;> simp_all only [ne_eq,not_true_eq_false]
  · obtain ⟨v,hv,vc,v1,v0⟩ := q.mono j i ⟨h2,h1⟩
    have eq := hu v hv (by simp [v0,v1])
    subst w; exact ⟨vc,v0.symm,v1.symm⟩
  · obtain ⟨v,hv,vc,v1,v0⟩ := q.mono i j ⟨h1,h2⟩
    have eq := hu v hv (by simp [v1,v0])
    subst w; exact ⟨vc,v1.symm,v0.symm⟩

theorem qUnique_alt {ps s w i j} (q : Q2Fact ps s) (hp : (i,j) ∈ ps) (hu : QUniq s w i j) :
    (q.color w = none ∧ q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j) ∨
    (∃ d, q.color w = some d ∧ QDir d w i j) := by
  rcases q.covers i j hp with hd | ⟨v,hv,d,vc,vd⟩
  · exact Or.inl (qUniqueQDir q hu hd)
  · have eq := hu v hv (qDir_ne vd)
    subst w; exact Or.inr ⟨d,vc,vd⟩

theorem qShared_forced {ps s w i j i' j'} (q : Q2Fact ps s) (hp : (i,j) ∈ ps) (hp' : (i',j') ∈ ps)
    (hu : QUniq s w i j) (hu' : QUniq s w i' j') (opp : w.testBit i ≠ w.testBit i') :
    q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j := by
  rcases qUnique_alt q hp hu with hh | ⟨d,hd,hi,_⟩
  · exact hh.2
  · rcases qUnique_alt q hp' hu' with hh | ⟨d',hd',hi',_⟩
    · simp [hd] at hh
    · have he : d = d' := Option.some.inj (hd.symm.trans hd')
      exact (opp (hi.trans (he.trans hi'.symm))).elim

theorem qCover_mem {ws : List W} {w : W} {r : ℕ} (hm : w ∈ ws) (hw : w.s1.testBit r = true) :
    (qUnsignedCovers ws).1.testBit r = true := by
  induction ws with
  | nil => simp at hm
  | cons a t ih =>
    rw [qUnsignedCovers, Nat.testBit_lor, Bool.or_eq_true]
    rcases List.mem_cons.mp hm with he | ht
    · subst w; exact Or.inl hw
    · exact Or.inr (ih ht)

theorem qCover_double {ws : List W} {a b : W} {r : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b)
    (h1 : a.s1.testBit r = true) (h2 : b.s1.testBit r = true) : (qUnsignedCovers ws).2.testBit r = true := by
  induction ws with
  | nil => simp at ha
  | cons w t ih =>
    rw [qUnsignedCovers, Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true, Bool.and_eq_true]
    rcases List.mem_cons.mp ha with e1 | t1 <;> rcases List.mem_cons.mp hb with e2 | t2
    · exact False.elim (hne (e1.trans e2.symm))
    · subst a; exact Or.inl ⟨h1,qCover_mem t2 h2⟩
    · subst b; exact Or.inl ⟨h2,qCover_mem t1 h1⟩
    · exact Or.inr (ih t1 t2)

theorem qSigned_true {dup : ℕ} {w : W} {r : ℕ} {d : Bool} (h : (qSide d (qSignedMasks dup w)).testBit r = true) :
    w.s1.testBit r = true ∧ dup.testBit r = false ∧ w.s0.testBit r = d := by
  cases d <;> cases h1 : w.s1.testBit r <;> cases hd : dup.testBit r <;> cases h0 : w.s0.testBit r <;>
    simp_all [qSide,qSignedMasks,Nat.testBit_xor]

theorem qSide_or (d : Bool) (a b : ℕ × ℕ) :
    qSide d (qPairOr a b) = qSide d a ||| qSide d b := by cases d <;> rfl

theorem qForceFold_bit {dup r : ℕ} {ws : List W} {d : Bool} :
    (qSide d (qForceFold dup ws)).testBit r = true →
    ∃ w ∈ ws, (qSide d (qSignedMasks dup w)).testBit r = true ∧ qSide (!d) (qSignedMasks dup w) ≠ 0 := by
  induction ws with
  | nil => cases d <;> simp [qForceFold,qSide]
  | cons w t ih =>
    intro h
    simp only [qForceFold] at h
    split at h
    · obtain ⟨u,ht,hb,hm⟩ := ih h
      exact ⟨u,List.mem_cons_of_mem _ ht,hb,hm⟩
    · rename_i hn
      rw [qSide_or,Nat.testBit_lor,Bool.or_eq_true] at h
      rcases h with hw | ht
      · refine ⟨w,List.mem_cons_self,hw,?_⟩
        cases d <;> simp_all [qSide,Bool.or_eq_true]
      · obtain ⟨u,hu,hb,hm⟩ := ih ht
        exact ⟨u,List.mem_cons_of_mem _ hu,hb,hm⟩

theorem qSigned_private {ws : List W} {w : W} {r : ℕ} {d : Bool} (hm : w ∈ ws)
    (h : (qSide d (qSignedMasks (qUnsignedCovers ws).2 w)).testBit r = true) : QForcePrivate ws w r d := by
  obtain ⟨hw,hd,h0⟩ := qSigned_true h
  refine ⟨hm,hw,h0,?_⟩
  intro u hu hb
  by_contra hn
  have hh := qCover_double hu hm hn hb hw
  simp_all

theorem qForce_private {ws : List W} {r : ℕ} {d : Bool}
    (h : (qSide d (qForceMasks ws)).testBit r = true) :
    ∃ w, QForcePrivate ws w r d ∧ ∃ s, QForcePrivate ws w s (!d) := by
  obtain ⟨w,hm,hw,hn⟩ := qForceFold_bit h
  obtain ⟨s,hs⟩ := Nat.exists_testBit_of_ne_zero hn
  exact ⟨w,qSigned_private hm hw,s,qSigned_private hm hs⟩

theorem kwForce_sound {n d : ℕ} {ws : List W} (rows cols : ℕ → Bool)
    (hp : ∀ i < n, ∀ j < d, (qForceMasks ws).1.testBit (i*d+j) = true → rows i = true ∧ cols j = false)
    (hn : ∀ i < n, ∀ j < d, (qForceMasks ws).2.testBit (i*d+j) = true → rows i = false ∧ cols j = true) :
    kwForce n d (kwRowStarts d n) ws = true := by
  simp only [kwForce,Bool.and_eq_true,beq_iff_eq]
  constructor
  · by_contra h
    obtain ⟨i,hi,⟨j,hj,h1⟩,j',hj',h2⟩ := kwRows_overlap h
    have := (hp i hi j hj h1).1
    have := (hn i hi j' hj' h2).1
    simp_all
  · by_contra h
    obtain ⟨j,hj,⟨i,hi,h1⟩,i',hi',h2⟩ := kwCols_overlap h
    have := (hp i hi j hj h1).2
    have := (hn i' hi' j hj h2).2
    simp_all

theorem qForce_private_data {M : ℕ} {ws : List W} {w : W} {ps lanes : List (ℕ × ℕ)} {r : ℕ} {d : Bool}
    (hf : ∀ v ∈ ws, WWF M ps lanes v) (hp : QForcePrivate ws w r d) :
    ∃ hr : r < ps.length,
      QUniq (ws.map W.tt).toFinset w.tt ps[r].1 ps[r].2 ∧ QDir d w.tt ps[r].1 ps[r].2 := by
  obtain ⟨hm,h1,h0,hu⟩ := hp
  rw [WWF_testBit_s1 (hf w hm)] at h1
  by_cases hr : r < ps.length
  · rw [dite_eq_left hr] at h1
    rw [WWF_testBit_s0 (hf w hm),dite_eq_left hr] at h0
    refine ⟨hr,?_,?_⟩
    · intro v hv hne
      obtain ⟨u,hmu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      have hot : u.s1.testBit r = true := by
        rw [WWF_testBit_s1 (hf u hmu),dite_eq_left hr]
        simpa using hne
      exact congrArg W.tt (hu u hmu hot)
    · unfold QDir
      cases hP : w.tt.testBit ps[r].1 <;> cases hN : w.tt.testBit ps[r].2 <;> cases d <;> simp_all
  · simp [hr] at h1

theorem qForce_endpoints {M : ℕ} {ws : List W} {ps ns : List ℕ} {lanes : List (ℕ × ℕ)} {d : Bool}
    (q : Q2Fact (kwPairs ps ns) (ws.map W.tt).toFinset) (hf : ∀ v ∈ ws, WWF M (kwPairs ps ns) lanes v)
    {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length)
    (h : (qSide d (qForceMasks ws)).testBit (i*ns.length+j) = true) :
    q.word.testBit ps[i] = d ∧ q.word.testBit ns[j] = !d := by
  obtain ⟨v,pv,r,pr⟩ := qForce_private h
  obtain ⟨_,u1,d1⟩ := qForce_private_data hf pv
  obtain ⟨hr,u2,d2⟩ := qForce_private_data hf pr
  rw [kwPairs_get hi hj] at u1 d1
  have hm : (ps[i],ns[j]) ∈ kwPairs ps ns := kwPairs_get hi hj ▸ List.getElem_mem (kwPairs_index_lt hi hj)
  have hm' := List.getElem_mem hr
  have opp : v.tt.testBit ps[i] ≠ v.tt.testBit (kwPairs ps ns)[r].1 := by
    rw [d1.1, d2.1]; cases d <;> decide
  obtain ⟨hpos,hneg⟩ := qShared_forced q hm (by simpa only [Prod.mk.eta] using hm') u1 u2 opp
  exact ⟨hpos.trans d1.1,hneg.trans d1.2⟩

theorem qForce_mkPairs {M t : ℕ} {cells : List ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
    (q : Q2Fact (mkPairs0 M t cells) (ws.map W.tt).toFinset)
    (hf : ∀ v ∈ ws, WWF M (mkPairs0 M t cells) lanes v) :
    kwForce (kwPos M t cells).length (kwNeg M t cells).length
      (kwRowStarts (kwNeg M t cells).length (kwPos M t cells).length) ws = true := by
  let ps := kwPos M t cells; let ns := kwNeg M t cells
  let rows := fun i => if hh : i < ps.length then q.word.testBit ps[i] else false
  let cols := fun j => if hh : j < ns.length then q.word.testBit ns[j] else false
  apply kwForce_sound rows cols
  · intro i hi j hj h
    have hh := qForce_endpoints (ps := ps) (ns := ns) (d := true) q hf hi hj h
    have hi' : i < ps.length := hi
    have hj' : j < ns.length := hj
    simpa [rows,cols,hi',hj'] using hh
  · intro i hi j hj h
    have hh := qForce_endpoints (ps := ps) (ns := ns) (d := false) q hf hi hj h
    have hi' : i < ps.length := hi
    have hj' : j < ns.length := hj
    simpa [rows,cols,hi',hj'] using hh

theorem nbeq0 (a : ℕ) : Nat.beq a 0 = (a == 0) := by
  by_cases h : a = 0
  · subst h; rfl
  · have h1 : Nat.beq a 0 = false := by
      cases hh : Nat.beq a 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hh) h
    rw [h1]; symm; simpa using h

theorem kwSpanS_eq (s x n : ℕ) : kwSpanS s x n = kwSpanLinear s x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : kwSpanS s x (n + 1) = stT (kwSpanS s x n) (fun a => Nat.lor a (Nat.shiftRight x (Nat.mul n s))) := rfl
    rw [e, stT_eq, ih]; rfl

theorem kwSpan_lin (s n x : ℕ) : kwSpan s n x = kwSpanLinear s x n := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Bool.eq_iff_iff]
  exact (kwSpanCore_spec s x 5 n r).trans (kwSpanLinear_spec s x n r).symm

theorem kwSpanLinear_zero (s n : ℕ) : kwSpanLinear s 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [kwSpanLinear, ih]

theorem qCovS_eq (ws : List W) : qCovS ws = qUnsignedCovers ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have e : qCovS (w :: ws) = stP (qCovS ws)
      (fun c1 c2 => stT c1 fun u => stT c2 fun dd => (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd)) := rfl
    rw [e, stP_eq, ih]
    simp only [stT_eq, qUnsignedCovers]
    rfl

theorem qForceFoldS_eq (dup : ℕ) (ws : List W) : qForceFoldS dup ws = qForceFold dup ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have e : qForceFoldS dup (w :: ws) = stP (qForceFoldS dup ws)
      (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
        stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u =>
        stT (Nat.land u w.s0) fun p =>
        stT (Nat.xor u p) fun q =>
          Bool.rec (motive := fun _ => ℕ × ℕ)
            (Bool.rec (motive := fun _ => ℕ × ℕ) (Nat.lor p t1, Nat.lor q t2) (t1, t2) (Nat.beq q 0))
            (t1, t2) (Nat.beq p 0)) := rfl
    rw [e, stP_eq, ih]
    simp only [stT_eq, qForceFold, qSignedMasks, qPairOr, nbeq0]
    generalize qForceFold dup ws = tail
    obtain ⟨t1, t2⟩ := tail
    have e1 : Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0 = (w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0 := rfl
    have e2 : Nat.xor (Nat.xor w.s1 (Nat.land w.s1 dup)) ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0)
        = (w.s1 ^^^ (w.s1 &&& dup)) ^^^ ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0) := rfl
    simp only [e1, e2]
    by_cases hp : ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0) = 0
    · simp [hp]
    · by_cases hq : ((w.s1 ^^^ (w.s1 &&& dup)) ^^^ ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0)) = 0
      · simp [hp, hq]
        cases ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0 == 0) <;> rfl
      · simp [hp, hq]
        rw [beq_false_of_ne hp, beq_false_of_ne hq]

theorem kwForceS_eq (n d rs : ℕ) (ws : List W) : kwForceS n d rs ws = kwForce n d rs ws := by
  unfold kwForceS kwForce kwRowBits kwColBits qForceMasks
  simp only [stP_eq, stT_eq, qCovS_eq, qForceFoldS_eq, kwSpanS_eq, kwSpan_lin, nbeq0]
  generalize qForceFold (qUnsignedCovers ws).2 ws = a
  obtain ⟨x, y⟩ := a
  by_cases hx : x = 0
  · subst hx; simp [kwSpanLinear_zero]
  · by_cases hy : y = 0
    · subst hy
      have ex : (x == 0) = false := by simpa using hx
      simp [ex, kwSpanLinear_zero]
    · have ex : (x == 0) = false := by simpa using hx
      have ey : (y == 0) = false := by simpa using hy
      simp only [ex, ey]
      rfl

theorem kwGuardF_eq (cell target k : ℕ) (ws : List W) : kwGuardF cell target k ws = kwGuard cell target k ws := by
  unfold kwGuardF kwGuard
  simp only [stT_eq, kwForceS_eq]
  cases h : Nat.beq k (Nat.succ (lenW ws)) <;> simp_all

theorem kwSpanD_eq (s x : ℕ) : ∀ (f n : ℕ), kwSpanD s x f n = kwSpanCore s x f n
  | 0, n => by
      show kwSpanS s x n = kwSpanCore s x 0 n
      rw [kwSpanS_eq, kwSpanCore]
  | f+1, n => by
      have e : kwSpanD s x (f+1) n = Bool.rec (motive := fun _ => ℕ)
          (stT (Nat.div n 2) fun h => stT (kwSpanD s x f h) fun a =>
            stT (Nat.lor a (Nat.shiftRight a (Nat.mul h s))) fun b =>
              Bool.rec (motive := fun _ => ℕ) (Nat.lor b (Nat.shiftRight x (Nat.mul (Nat.add h h) s))) b (Nat.beq (Nat.mod n 2) 0))
          (kwSpanS s x n) (Nat.ble n 1) := rfl
      rw [e, kwSpanCore]
      simp only [stT_eq, kwSpanS_eq, kwSpanD_eq s x f]
      by_cases h1 : n ≤ 1
      · rw [Nat.ble_eq_true_of_le h1, if_pos h1]
      · have hb : Nat.ble n 1 = false := by
          cases hh : Nat.ble n 1
          · rfl
          · exact absurd (Nat.le_of_ble_eq_true hh) h1
        rw [hb, if_neg h1]
        by_cases h2 : n % 2 = 0
        · have hm : Nat.beq (Nat.mod n 2) 0 = true := by
            show Nat.beq (n % 2) 0 = true
            rw [h2]; rfl
          rw [hm]; simp only [h2, if_true]; rfl
        · have hm : Nat.beq (Nat.mod n 2) 0 = false := by
            cases hh : Nat.beq (Nat.mod n 2) 0
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true hh) h2
          rw [hm]; simp only [h2, if_false]; rfl

theorem kwSpanD_lin (s x n : ℕ) : kwSpanD s x 5 n = kwSpanLinear s x n :=
  (kwSpanD_eq s x 5 n).trans (kwSpan_lin s n x)

theorem kwForceD_eq (n d rs : ℕ) (ws : List W) : kwForceD n d rs ws = kwForce n d rs ws := by
  unfold kwForceD kwForce kwRowBits kwColBits qForceMasks
  simp only [stP_eq, stT_eq, qCovS_eq, qForceFoldS_eq, kwSpanD_lin, kwSpan_lin, nbeq0]
  generalize qForceFold (qUnsignedCovers ws).2 ws = a
  obtain ⟨x, y⟩ := a
  by_cases hx : x = 0
  · subst hx; simp [kwSpanLinear_zero]
  · by_cases hy : y = 0
    · subst hy
      have ex : (x == 0) = false := by simpa using hx
      simp [ex, kwSpanLinear_zero]
    · have ex : (x == 0) = false := by simpa using hx
      have ey : (y == 0) = false := by simpa using hy
      simp only [ex, ey]
      rfl

theorem kwGuardD_eq (cell target k : ℕ) (ws : List W) : kwGuardD cell target k ws = kwGuard cell target k ws := by
  unfold kwGuardD kwGuard
  simp only [stT_eq, kwForceD_eq]
  cases h : Nat.beq k (Nat.succ (lenW ws)) <;> simp_all

theorem fdN_bit {a s r : ℕ} (h : (fdN a s).testBit r = true) : a.testBit r = true ∨ a.testBit (r + s) = true := by
  have h' : (a ||| (a >>> s)).testBit r = true := h
  rw [Nat.testBit_lor, Nat.testBit_shiftRight, Bool.or_eq_true, Nat.add_comm s r] at h'
  exact h'

theorem fdN_ex {x a c d : ℕ} (ha : ∀ r, a.testBit r = true → ∃ t, x.testBit (r + t * d) = true) :
    ∀ r, (fdN a (Nat.mul c d)).testBit r = true → ∃ t, x.testBit (r + t * d) = true := by
  intro r h
  rcases fdN_bit h with h | h
  · exact ha r h
  · obtain ⟨t, ht⟩ := ha _ h
    refine ⟨c + t, ?_⟩
    have e : r + (c + t) * d = r + Nat.mul c d + t * d := by
      show r + (c + t) * d = r + c * d + t * d
      rw [Nat.add_mul]; omega
    rw [e]; exact ht

theorem colT_bit {d x r : ℕ} (h : (colT d x).testBit r = true) : ∃ t, x.testBit (r + t * d) = true :=
  fdN_ex (fdN_ex (fdN_ex (fdN_ex (fdN_ex (fun r h => ⟨0, by simpa using h⟩))))) r h

theorem rowT_bit {n d L x i : ℕ} (hd : 0 < d) (hL : ∀ i < n, L.testBit (i * d + (d - 1)) = false) (hi : i < n)
    (h : (rowT L x).testBit (i * d + (d - 1)) = true) : ∃ j < d, x.testBit (i * d + j) = true := by
  by_contra hc
  have hz : ∀ j < d, x.testBit (i * d + j) = false := by
    intro j hj
    cases hx : x.testBit (i * d + j)
    · rfl
    · exact absurd ⟨j, hj, hx⟩ hc
  have h' : (((x &&& L) + L) ||| x).testBit (i * d + (d - 1)) = true := h
  rw [Nat.testBit_lor, hz (d - 1) (by omega), Bool.or_false] at h'
  generalize hm : i * d = m at *
  have hA : ∀ r, m ≤ r → ((x &&& L) % 2 ^ (m + d)).testBit r = false := by
    intro r hr
    rw [Nat.testBit_mod_two_pow, Nat.testBit_land]
    by_cases hr2 : r < m + d
    · have := hz (r - m) (by omega)
      rw [show m + (r - m) = r by omega] at this
      simp [this]
    · simp [hr2]
  have hB : L % 2 ^ (m + d) < 2 ^ (m + (d - 1)) := by
    apply Nat.lt_pow_two_of_testBit
    intro r hr
    rw [Nat.testBit_mod_two_pow]
    by_cases hr2 : r < m + d
    · rw [show r = m + (d - 1) by omega, ← hm, hL i hi]; simp
    · simp [hr2]
  have key : (x &&& L) % 2 ^ (m + d) + L % 2 ^ (m + d) < 2 ^ (m + (d - 1)) := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · have hm0 : m = 0 := by rw [← hm, h0]; simp
      have : (x &&& L) % 2 ^ (m + d) < 2 ^ 0 := Nat.lt_pow_two_of_testBit _ (fun r hr => hA r (by omega))
      have e : (2:ℕ) ^ 0 = 1 := rfl
      omega
    · have hprev : L.testBit (m - 1) = false := by
        have := hL (i - 1) (by omega)
        have e : (i - 1) * d + (d - 1) = m - 1 := by
          rw [Nat.sub_mul, hm]; have : d ≤ m := by rw [← hm]; exact Nat.le_mul_of_pos_left d h0
          omega
        rwa [e] at this
      have hmd : d ≤ m := by rw [← hm]; exact Nat.le_mul_of_pos_left d h0
      have hA' : (x &&& L) % 2 ^ (m + d) < 2 ^ (m - 1) := by
        apply Nat.lt_pow_two_of_testBit
        intro r hr
        by_cases e : r = m - 1
        · rw [e, Nat.testBit_mod_two_pow, Nat.testBit_land, hprev]; simp
        · exact hA r (by omega)
      have hlo : (L % 2 ^ (m + d)) % 2 ^ m < 2 ^ (m - 1) := by
        apply Nat.lt_pow_two_of_testBit
        intro r hr
        rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
        by_cases e : r = m - 1
        · rw [e, hprev]; simp
        · have : ¬ r < m := by omega
          simp [this]
      have hhi : (L % 2 ^ (m + d)) / 2 ^ m < 2 ^ (d - 1) := by
        apply Nat.div_lt_of_lt_mul
        rw [← Nat.pow_add]; exact hB
      have hdm := Nat.div_add_mod (L % 2 ^ (m + d)) (2 ^ m)
      have e2 : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
        have : m = (m - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.pow_succ]
        omega
      have hmul : 2 ^ m * ((L % 2 ^ (m + d)) / 2 ^ m + 1) ≤ 2 ^ m * 2 ^ (d - 1) := Nat.mul_le_mul_left _ hhi
      rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_add] at hmul
      omega
  have hlt : ((x &&& L) + L) % 2 ^ (m + d) < 2 ^ (m + (d - 1)) := by
    rw [Nat.add_mod]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) key
  have hf := Nat.testBit_lt_two_pow hlt
  rw [Nat.testBit_mod_two_pow] at hf
  have : m + (d - 1) < m + d := by omega
  simp [this, h'] at hf
theorem kwTop_bit {n d r : ℕ} : (kwTop n d).testBit r = true ↔ ∃ i < n, 0 < d ∧ r = i * d + (d - 1) := by
  have e : kwTop n d = (kwRowStarts d n * 2 ^ d) >>> 1 := rfl
  rw [e, Nat.testBit_shiftRight, Nat.testBit_mul_two_pow, Bool.and_eq_true, decide_eq_true_eq, kwRowStarts_bit]
  constructor
  · rintro ⟨h1, i, hi, h2⟩
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; simp at h2
    · exact ⟨i, hi, h0, by omega⟩
  · rintro ⟨i, hi, h0, h⟩
    exact ⟨by omega, i, hi, by omega⟩

theorem kwFull_bit {n d r : ℕ} : (kwFull n d).testBit r = true ↔ r < n * d := by
  have e : kwFull n d = 2 ^ (n * d) - 1 := rfl
  rw [e, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

theorem kwForceM_of {n d : ℕ} {ws : List W} (h : kwForce n d (kwRowStarts d n) ws = true) :
    kwForceM d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwFull n d) ws = true := by
  unfold kwForceM
  simp only [stP_eq, stT_eq, qCovS_eq, qForceFoldS_eq]
  unfold kwForce qForceMasks at h
  dsimp only at h
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  obtain ⟨hr, hc⟩ := h
  generalize (qForceFold (qUnsignedCovers ws).2 ws).1 = a1 at *
  generalize (qForceFold (qUnsignedCovers ws).2 ws).2 = a2 at *
  have hfull : ∀ a q : ℕ, (Nat.land a (kwFull n d)).testBit q = true → a.testBit q = true ∧ q < n * d := by
    intro a q hq
    have hq' : (a &&& kwFull n d).testBit q = true := hq
    rw [Nat.testBit_land, Bool.and_eq_true, kwFull_bit] at hq'
    exact hq'
  have hrow : Nat.land (kwTop n d) (Nat.land (rowT (Nat.xor (kwFull n d) (kwTop n d)) (Nat.land a1 (kwFull n d)))
      (rowT (Nat.xor (kwFull n d) (kwTop n d)) (Nat.land a2 (kwFull n d)))) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.zero_testBit]
    by_contra hne
    rw [Bool.not_eq_false] at hne
    have hne' : (kwTop n d &&& (rowT (Nat.xor (kwFull n d) (kwTop n d)) (Nat.land a1 (kwFull n d)) &&&
      rowT (Nat.xor (kwFull n d) (kwTop n d)) (Nat.land a2 (kwFull n d)))).testBit r = true := hne
    rw [Nat.testBit_land, Nat.testBit_land, Bool.and_eq_true, Bool.and_eq_true, kwTop_bit] at hne'
    obtain ⟨⟨i, hi, hd, rfl⟩, h1, h2⟩ := hne'
    have hL : ∀ i < n, (Nat.xor (kwFull n d) (kwTop n d)).testBit (i * d + (d - 1)) = false := by
      intro i hi
      have e : (Nat.xor (kwFull n d) (kwTop n d)) = kwFull n d ^^^ kwTop n d := rfl
      have hlt : i * d + (d - 1) < n * d := by
        have : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right d hi
        rw [Nat.add_mul] at this; omega
      rw [e, Nat.testBit_xor, kwFull_bit.mpr hlt, kwTop_bit.mpr ⟨i, hi, hd, rfl⟩]; rfl
    obtain ⟨j1, hj1, hx⟩ := rowT_bit hd hL hi h1
    obtain ⟨j2, hj2, hy⟩ := rowT_bit hd hL hi h2
    have b : (kwRowBits (kwRowStarts d n) d a1 &&& kwRowBits (kwRowStarts d n) d a2).testBit (i * d) = true := by
      simp only [kwRowBits, Nat.testBit_land, Bool.and_eq_true, kwRowStarts_bit, kwSpan_testBit, Nat.mul_one]
      exact ⟨⟨⟨i, hi, rfl⟩, j1, hj1, (hfull _ _ hx).1⟩, ⟨i, hi, rfl⟩, j2, hj2, (hfull _ _ hy).1⟩
    rw [hr] at b; simp at b
  have hcol : Nat.land (Nat.sub (Nat.pow 2 d) 1) (Nat.land (colT d (Nat.land a1 (kwFull n d))) (colT d (Nat.land a2 (kwFull n d)))) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.zero_testBit]
    by_contra hne
    rw [Bool.not_eq_false] at hne
    have hne' : ((2 ^ d - 1) &&& (colT d (Nat.land a1 (kwFull n d)) &&& colT d (Nat.land a2 (kwFull n d)))).testBit r = true := hne
    rw [Nat.testBit_land, Nat.testBit_land, Bool.and_eq_true, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hne'
    obtain ⟨hrd, h1, h2⟩ := hne'
    obtain ⟨t1, hx⟩ := colT_bit h1
    obtain ⟨t2, hy⟩ := colT_bit h2
    have tn : ∀ t, r + t * d < n * d → t < n := by
      intro t ht
      exact Nat.lt_of_mul_lt_mul_right (a := d) (by omega)
    have b : (kwColBits n d a1 &&& kwColBits n d a2).testBit r = true := by
      simp only [kwColBits, Nat.testBit_land, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, kwSpan_testBit]
      exact ⟨⟨hrd, t1, tn _ (hfull _ _ hx).2, (hfull _ _ hx).1⟩, hrd, t2, tn _ (hfull _ _ hy).2, (hfull _ _ hy).1⟩
    rw [hc] at b; simp at b
  rw [hrow, hcol]
  cases Nat.beq (Nat.land a1 (kwFull n d)) 0 <;> cases Nat.beq (Nat.land a2 (kwFull n d)) 0 <;> rfl

theorem kwGuardM_of {cell target k : ℕ} {ws : List W} (h : kwGuard cell target k ws = true) :
    kwGuardM cell target k ws = true := by
  unfold kwGuardM
  simp only [stT_eq]
  unfold kwGuard at h
  dsimp only at h
  have e : lenW ws + 1 = Nat.succ (lenW ws) := rfl
  rw [e] at h
  cases hb : Nat.beq k (Nat.succ (lenW ws))
  · rfl
  · rw [hb, if_pos rfl] at h
    exact kwForceM_of h

theorem shW_eq (D : ℕ) (ws : List W) : shW D ws = ws.map fun w =>
    (⟨w.tt, w.lo >>> D, w.hi >>> D, w.s0 >>> D, w.s1 >>> D, w.a, w.b, w.c⟩ : W) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have e : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
      Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
    rw [e, ih]; rfl

theorem preD_eq (M t : ℕ) (cells : List ℕ) :
    preD (kwPos M t cells).length (kwNeg M t cells).length = (mkPre (mkPairs0 M t cells)).length := by
  have e : mkPairs0 M t cells = kwPairs (kwPos M t cells) (kwNeg M t cells) := rfl
  rw [mkPre_length, e, kwPairs_length]
  unfold preD
  cases h : Nat.ble (Nat.mul (kwPos M t cells).length (kwNeg M t cells).length) 64
  · have : ¬ (kwPos M t cells).length * (kwNeg M t cells).length ≤ 64 := fun hh => by
      rw [← Nat.ble_eq] at hh
      exact Bool.false_ne_true (h.symm.trans hh)
    rw [if_neg this]
  · have hh : (kwPos M t cells).length * (kwNeg M t cells).length ≤ 64 := Nat.ble_eq.mp h
    rw [if_pos hh]

theorem loOf_shift (A P : List (ℕ × ℕ)) (w : ℕ) : loOf (A ++ P) w >>> A.length = loOf P w := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_shiftRight, testBit_loOf, testBit_loOf]
  by_cases hr : r < P.length
  · have h2 : A.length + r < (A ++ P).length := by rw [List.length_append]; omega
    rw [dif_pos hr, dif_pos h2, List.getElem_append_right (by omega)]
    simp
  · have h2 : ¬ A.length + r < (A ++ P).length := by rw [List.length_append]; omega
    rw [dif_neg hr, dif_neg h2]

theorem hiOf_shift (A P : List (ℕ × ℕ)) (w : ℕ) : hiOf (A ++ P) w >>> A.length = hiOf P w := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_shiftRight, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < P.length
  · have h2 : A.length + r < (A ++ P).length := by rw [List.length_append]; omega
    rw [dif_pos hr, dif_pos h2, List.getElem_append_right (by omega)]
    simp
  · have h2 : ¬ A.length + r < (A ++ P).length := by rw [List.length_append]; omega
    rw [dif_neg hr, dif_neg h2]

theorem WWF_shift {M : ℕ} {A P lanes : List (ℕ × ℕ)} {w : W} (h : WWF M (A ++ P) lanes w) :
    WWF M P lanes ⟨w.tt, w.lo >>> A.length, w.hi >>> A.length, w.s0 >>> A.length, w.s1 >>> A.length, w.a, w.b, w.c⟩ where
  sub := h.sub
  hlo := by show w.lo >>> A.length = _; rw [h.hlo, loOf_shift]
  hhi := by show w.hi >>> A.length = _; rw [h.hhi, hiOf_shift]
  hs1 := by show w.s1 >>> A.length = (w.lo >>> A.length) ^^^ (w.hi >>> A.length); rw [h.hs1, Nat.shiftRight_xor_distrib]
  hs0 := by show w.s0 >>> A.length = (w.lo >>> A.length) &&& (w.s1 >>> A.length); rw [h.hs0, Nat.shiftRight_and_distrib]
  ha := h.ha
  hb := h.hb
  hc := h.hc

theorem qForce_shift {M t : ℕ} {cells : List ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
    (q : Q2Fact (mkPairs M t cells) (ws.map W.tt).toFinset)
    (hf : ∀ v ∈ ws, WWF M (mkPairs M t cells) lanes v) :
    kwForce (kwPos M t cells).length (kwNeg M t cells).length
      (kwRowStarts (kwNeg M t cells).length (kwPos M t cells).length)
      (shW (preD (kwPos M t cells).length (kwNeg M t cells).length) ws) = true := by
  rw [preD_eq, shW_eq]
  have e : (ws.map fun w => (⟨w.tt, w.lo >>> (mkPre (mkPairs0 M t cells)).length, w.hi >>> (mkPre (mkPairs0 M t cells)).length,
      w.s0 >>> (mkPre (mkPairs0 M t cells)).length, w.s1 >>> (mkPre (mkPairs0 M t cells)).length, w.a, w.b, w.c⟩ : W)).map W.tt
      = ws.map W.tt := by
    rw [List.map_map]; rfl
  refine qForce_mkPairs (lanes := lanes) ?_ ?_
  · rw [e]
    exact ⟨q.word, q.color, q.mono, fun i j h => q.covers i j (List.mem_append_right _ h)⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact WWF_shift (hf u hu)

theorem bleS (D p : ℕ) : Nat.ble (Nat.pow 2 D) p = !Nat.beq (Nat.shiftRight p D) 0 := by
  have e : Nat.shiftRight p D = p / 2 ^ D := Nat.shiftRight_eq_div_pow p D
  rw [e]
  cases h : Nat.ble (Nat.pow 2 D) p
  · have h1 : ¬ 2 ^ D ≤ p := fun hh => by
      have := Nat.ble_eq.mpr hh
      exact Bool.false_ne_true (h.symm.trans this)
    rw [Nat.div_eq_of_lt (by omega)]; rfl
  · have h1 : 2 ^ D ≤ p := Nat.ble_eq.mp h
    have h2 : 0 < p / 2 ^ D := Nat.div_pos h1 (Nat.two_pow_pos D)
    cases h3 : Nat.beq (p / 2 ^ D) 0
    · rfl
    · have := Nat.beq_eq.mp h3; omega

theorem qCovS_sh (D : ℕ) (ws : List W) :
    qCovS (shW D ws) = (Nat.shiftRight (qCovS ws).1 D, Nat.shiftRight (qCovS ws).2 D) := by
  induction ws with
  | nil => exact Prod.ext (Nat.zero_shiftRight D).symm (Nat.zero_shiftRight D).symm
  | cons w ws ih =>
    have e1 : ∀ (v : W) (vs : List W), qCovS (v :: vs) =
        (v.s1 ||| (qCovS vs).1, (v.s1 &&& (qCovS vs).1) ||| (qCovS vs).2) := by
      intro v vs
      have h : qCovS (v :: vs) = stP (qCovS vs) (fun c1 c2 => stT c1 fun u => stT c2 fun dd =>
        (Nat.lor v.s1 u, Nat.lor (Nat.land v.s1 u) dd)) := rfl
      rw [h]; simp only [stP_eq, stT_eq]; rfl
    have e2 : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
      Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
    rw [e2, e1, e1, ih]
    refine Prod.ext ?_ ?_
    · exact (Nat.shiftRight_or_distrib).symm
    · change ((w.s1 >>> D) &&& ((qCovS ws).1 >>> D)) ||| ((qCovS ws).2 >>> D) = ((w.s1 &&& (qCovS ws).1) ||| (qCovS ws).2) >>> D
      rw [Nat.shiftRight_or_distrib, Nat.shiftRight_and_distrib]

theorem qFoldR_sh (D dup : ℕ) (ws : List W) :
    qForceFoldS (Nat.shiftRight dup D) (shW D ws) =
      (Nat.shiftRight (qFoldR (Nat.pow 2 D) dup ws).1 D, Nat.shiftRight (qFoldR (Nat.pow 2 D) dup ws).2 D) := by
  induction ws with
  | nil => exact Prod.ext (Nat.zero_shiftRight D).symm (Nat.zero_shiftRight D).symm
  | cons w ws ih =>
    have e2 : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
      Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
    have f1 : ∀ (dp : ℕ) (v : W) (vs : List W), qForceFoldS dp (v :: vs) =
        stP (qForceFoldS dp vs) (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
        stT (Nat.xor v.s1 (Nat.land v.s1 dp)) fun u =>
        stT (Nat.land u v.s0) fun p =>
        stT (Nat.xor u p) fun q =>
          Bool.rec (motive := fun _ => ℕ × ℕ)
            (Bool.rec (motive := fun _ => ℕ × ℕ) (Nat.lor p t1, Nat.lor q t2) (t1, t2) (Nat.beq q 0))
            (t1, t2) (Nat.beq p 0)) := fun _ _ _ => rfl
    have f2 : ∀ (v : W) (vs : List W), qFoldR (Nat.pow 2 D) dup (v :: vs) =
        stP (qFoldR (Nat.pow 2 D) dup vs) (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
        stT (Nat.xor v.s1 (Nat.land v.s1 dup)) fun u =>
        stT (Nat.land u v.s0) fun p =>
        stT (Nat.xor u p) fun q =>
          Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2)
            (Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2) (Nat.lor p t1, Nat.lor q t2) (Nat.ble (Nat.pow 2 D) q))
            (Nat.ble (Nat.pow 2 D) p)) := fun _ _ => rfl
    rw [e2, f1, f2, ih]
    simp only [stP_eq, stT_eq, bleS]
    have eu : Nat.xor (Nat.shiftRight w.s1 D) (Nat.land (Nat.shiftRight w.s1 D) (Nat.shiftRight dup D)) =
        Nat.shiftRight (Nat.xor w.s1 (Nat.land w.s1 dup)) D := by
      change (w.s1 >>> D) ^^^ ((w.s1 >>> D) &&& (dup >>> D)) = (w.s1 ^^^ (w.s1 &&& dup)) >>> D
      rw [Nat.shiftRight_xor_distrib, Nat.shiftRight_and_distrib]
    rw [eu]
    generalize Nat.xor w.s1 (Nat.land w.s1 dup) = u
    have ep : Nat.land (Nat.shiftRight u D) (Nat.shiftRight w.s0 D) = Nat.shiftRight (Nat.land u w.s0) D := by
      change (u >>> D) &&& (w.s0 >>> D) = (u &&& w.s0) >>> D
      rw [Nat.shiftRight_and_distrib]
    rw [ep]
    generalize Nat.land u w.s0 = p
    have eq : Nat.xor (Nat.shiftRight u D) (Nat.shiftRight p D) = Nat.shiftRight (Nat.xor u p) D := by
      change (u >>> D) ^^^ (p >>> D) = (u ^^^ p) >>> D
      rw [Nat.shiftRight_xor_distrib]
    rw [eq]
    generalize Nat.xor u p = q
    have eo : ∀ a b : ℕ, Nat.lor (Nat.shiftRight a D) (Nat.shiftRight b D) = Nat.shiftRight (Nat.lor a b) D := by
      intro a b
      change (a >>> D) ||| (b >>> D) = (a ||| b) >>> D
      rw [Nat.shiftRight_or_distrib]
    rw [eo, eo]
    cases Nat.beq (Nat.shiftRight p D) 0 <;> cases Nat.beq (Nat.shiftRight q D) 0 <;> rfl

theorem kwForceR_eq (d L H cm full D : ℕ) (ws : List W) :
    kwForceR d L H cm full D ws = kwForceM d L H cm full (shW D ws) := by
  unfold kwForceR kwForceM
  simp only [stP_eq, stT_eq]
  rw [qCovS_sh]
  simp only [qFoldR_sh]

theorem kwGuardP_of {cell target k : ℕ} {ws : List W}
    (h : Nat.beq k (Nat.succ (lenW ws)) = true →
      kwForce (kwPos cell target (List.range 36)).length (kwNeg cell target (List.range 36)).length
        (kwRowStarts (kwNeg cell target (List.range 36)).length (kwPos cell target (List.range 36)).length)
        (shW (preD (kwPos cell target (List.range 36)).length (kwNeg cell target (List.range 36)).length) ws) = true) :
    kwGuardP cell target k ws = true := by
  unfold kwGuardP
  simp only [stT_eq]
  cases hb : Nat.beq k (Nat.succ (lenW ws))
  · rfl
  · rw [kwForceR_eq]; exact kwForceM_of (h hb)

def pickM (I : List W) : ℕ → List W :=
  List.rec (motive := fun _ => ℕ → List W) (fun _ => [])
    (fun w _ ih m => Bool.rec (motive := fun _ => List W) (ih (Nat.div m 2)) (w :: ih (Nat.div m 2)) (Nat.beq (Nat.mod m 2) 1)) I
def rootM (b : ℕ) (I : List W) (m : ℕ) : St := ⟨0, Nat.sub b (sumC (pickM I m)), pickM I m⟩
theorem all_of_eq {L R : List St} {f : St → Bool} (e : L = R) (h : R.all f = true) : L.all f = true := by
  subst e; exact h

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hpLayout : pairs = mkPairs M target (List.range 36))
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
        change (kwGuardH (2 ^ pairs.length - 1) M target (k + 3) ws && stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws) = true
        rw [Bool.and_eq_true]
        constructor
        · have hcard : (ws.map W.tt).toFinset.card = ws.length := by
            rw [List.toFinset_card_of_nodup hnd, List.length_map]
          show kwGuardP M target (k + 3) ws = true
          apply kwGuardP_of
          intro hq
          rw [lenW_eq, Nat.beq_eq] at hq
          obtain ⟨q⟩ := q2_of_trace hp (livePor_to_trace hpor) (by omega)
          exact qForce_shift (hpLayout ▸ q) (hpLayout ▸ hwf)
        · have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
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
def TARGET_FULL : ℕ := 440455019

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
  Nat.ble K 14 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (17 + K)) &&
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
lemma hGOAL_eq : enc (allCells.map (fun p => (440455019 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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
  Nat.ble K 14 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (17 + K)) &&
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
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 17 + K := by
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
          simp only [pairs, mkPairs, List.mem_append]
          right
          simp only [mkPairs0, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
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
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs rfl hL_props K 0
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

def swF (i j w : ℕ) : ℕ :=
  cond (Nat.beq (Nat.land 1 (Nat.shiftRight w i)) (Nat.land 1 (Nat.shiftRight w j))) w
    (Nat.xor w (Nat.lor (Nat.pow 2 i) (Nat.pow 2 j)))

def pgF (xs : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) w (fun p _ ih => swF p.1 p.2 ih) xs

theorem swF_eq (i j w : ℕ) : swF i j w = swapGateWord i j w := by
  have key : ∀ a : ℕ, Nat.land 1 (Nat.shiftRight w a) = (w.testBit a).toNat := by
    intro a
    change 1 &&& (w >>> a) = _
    rw [Nat.one_and_eq_mod_two, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
  unfold swF swapGateWord
  rw [key i, key j]
  cases w.testBit i <;> cases w.testBit j <;> rfl

theorem pgF_eq (xs : List (ℕ × ℕ)) (w : ℕ) : pgF xs w = permGateWord xs w := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨i, j⟩ := p
    change swF i j (pgF xs w) = swapGateWord i j (permGateWord xs w)
    rw [swF_eq, ih]

def tbIn (M' p : ℕ) (B : List ℕ) : Bool :=
  !Nat.beq p 0 && !Nat.beq p M' && B.any (fun b => Nat.beq (Nat.land b M') p)

def tbW (xs : List (ℕ × ℕ)) (M M' : ℕ) (B : List ℕ) (w : ℕ) : Bool :=
  Nat.beq w 0 || Nat.beq w M || tbIn M' (pgF xs w) B

def tbC (xs : List (ℕ × ℕ)) (M M' : ℕ) (A B : List ℕ) : Bool :=
  Nat.beq (pgF xs M) M' && Nat.beq (pgF xs (Nat.land TARGET_FULL M)) (Nat.land TARGET_FULL M') &&
    A.all (fun a => tbW xs M M' B (Nat.land a M))

theorem transportB (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hc : tbC xs M M' A A' = true) (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  intro hb
  simp only [tbC, Bool.and_eq_true, Nat.beq_eq, pgF_eq, List.all_eq_true] at hc
  obtain ⟨⟨hM, hT⟩, hA⟩ := hc
  have hb' := permGateWord_build xs M (TARGET_FULL &&& M) k (avMA M A) hb
  have hT' : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M' := hT
  rw [hM, hT'] at hb'
  refine h (build_subset hb' ?_)
  intro y hy
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hw ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hw
  have hw := hA a ha
  have e0 : Nat.beq (Nat.land a M) 0 = false := by
    rw [← Bool.not_eq_true, Nat.beq_eq]; exact h0
  have e1 : Nat.beq (Nat.land a M) M = false := by
    rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1
  rw [tbW, e0, e1, Bool.false_or, Bool.false_or, pgF_eq] at hw
  simp only [tbIn, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, Nat.beq_eq] at hw
  obtain ⟨⟨p0, p1⟩, b, hbB, hbe⟩ := hw
  refine ⟨⟨b, hbB, hbe⟩, ?_, ?_⟩
  · intro h'
    have : Nat.beq (permGateWord xs (Nat.land a M)) 0 = true := Nat.beq_eq.mpr h'
    rw [p0] at this; exact Bool.noConfusion this
  · intro h'
    have : Nat.beq (permGateWord xs (Nat.land a M)) M' = true := Nat.beq_eq.mpr h'
    rw [p1] at this; exact Bool.noConfusion this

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
  Nat.ble K 14 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (17 + K))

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

lemma tbNat (w i : ℕ) : (w.testBit i).toNat = Nat.land (Nat.shiftRight w i) 1 := by
  show (w.testBit i).toNat = (w >>> i) &&& 1
  rw [Nat.and_one_is_mod, Nat.testBit, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (w >>> i) with h | h <;> simp [h]

def loOfS (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun pq _ ih => Nat.add (Nat.land (Nat.shiftRight w pq.1) 1) (Nat.mul 2 ih)) pairs

def hiOfS (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun pq _ ih => Nat.add (Nat.land (Nat.shiftRight w pq.2) 1) (Nat.mul 2 ih)) pairs

theorem loOfS_eq (pairs : List (ℕ × ℕ)) (w : ℕ) : loOfS pairs w = loOf pairs w := by
  unfold loOf
  induction pairs with
  | nil => rfl
  | cons pq t ih =>
    have e : loOfS (pq :: t) w = Nat.add (Nat.land (Nat.shiftRight w pq.1) 1) (Nat.mul 2 (loOfS t w)) := rfl
    rw [e, ih, ← tbNat]; rfl

theorem hiOfS_eq (pairs : List (ℕ × ℕ)) (w : ℕ) : hiOfS pairs w = hiOf pairs w := by
  unfold hiOf
  induction pairs with
  | nil => rfl
  | cons pq t ih =>
    have e : hiOfS (pq :: t) w = Nat.add (Nat.land (Nat.shiftRight w pq.2) 1) (Nat.mul 2 (hiOfS t w)) := rfl
    rw [e, ih, ← tbNat]; rfl

def mkWS (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOfS pairs w
  let hi := hiOfS pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩

theorem mkWS_eq (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) : mkWS pairs lanes = mkW pairs lanes := by
  funext w; unfold mkWS mkW; simp only [loOfS_eq, hiOfS_eq]

def mkInpwF (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkWS pairs lanes)

theorem mkInpwF_eq (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    mkInpwF M target lanes A = mkInpwA M target lanes A := by
  unfold mkInpwF mkInpwA; simp only [mkWS_eq]

theorem prove_rootFreeF {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwF M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFreeS hchk hL (by rw [← mkInpwF_eq]; exact hRoots)

theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl

theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)

abbrev X (m a k : ℕ) := SubRefuteFrom m (inpA a) k
abbrev E (m a k : ℕ) (q : List ℕ) := RootFree m (inpA a) k q
abbrev D (a : ℕ) (ls : List (ℕ × ℕ)) := ∀ p ∈ ls, X p.1 a (p.2 - 1)
def rq (m60 : ℕ) (rem : List W) : List W → ℕ → List (List W) → List (List W) :=
  List.rec (motive := fun _ => List W → ℕ → List (List W) → List (List W))
    (fun acc X out => Bool.rec (motive := fun _ => List (List W)) out (acc :: out) (Nat.beq (Nat.land X m60) m60))
    (fun w _ ih acc X out => stT (Nat.lor X (Nat.lor w.s0 w.s1)) fun Y => ih acc X (ih (w :: acc) Y out)) rem

theorem rq_nil (m60 : ℕ) (acc : List W) (X : ℕ) (out : List (List W)) : rq m60 [] acc X out =
    Bool.rec (motive := fun _ => List (List W)) out (acc :: out) (Nat.beq (Nat.land X m60) m60) := rfl

theorem rq_cons (m60 : ℕ) (w : W) (rem acc : List W) (X : ℕ) (out : List (List W)) : rq m60 (w :: rem) acc X out =
    rq m60 rem acc X (rq m60 rem (w :: acc) (Nat.lor X (Nat.lor w.s0 w.s1)) out) := by
  have h : rq m60 (w :: rem) acc X out = stT (Nat.lor X (Nat.lor w.s0 w.s1))
    (fun Y => rq m60 rem acc X (rq m60 rem (w :: acc) Y out)) := rfl
  rw [h, stT_eq]

theorem rq_out (m60 : ℕ) (l : List W) : ∀ (rem acc : List W) (X : ℕ) (out : List (List W)),
    l ∈ out → l ∈ rq m60 rem acc X out
  | [], acc, X, out, h => by
    rw [rq_nil]
    cases Nat.beq (Nat.land X m60) m60
    · exact h
    · exact List.mem_cons_of_mem _ h
  | w :: rem, acc, X, out, h => by
    rw [rq_cons]
    exact rq_out m60 l rem _ _ _ (rq_out m60 l rem _ _ _ h)

theorem rq_mem (m60 : ℕ) {t rem : List W} (h : t.Sublist rem) : ∀ (acc : List W) (X : ℕ) (out : List (List W)),
    (∀ b, m60.testBit b = true → X.testBit b = true ∨ ∃ w ∈ t, (w.s0 ||| w.s1).testBit b = true) →
    t.reverse ++ acc ∈ rq m60 rem acc X out := by
  induction h with
  | slnil =>
    intro acc X out cov
    have e : Nat.land X m60 = m60 := by
      apply Nat.eq_of_testBit_eq; intro b
      have e1 : (Nat.land X m60).testBit b = (X.testBit b && m60.testBit b) := Nat.testBit_land X m60 b
      rw [e1]
      cases hb : m60.testBit b
      · exact Bool.and_false _
      · rcases cov b hb with h | ⟨w, hw, _⟩
        · rw [h]; rfl
        · exact absurd hw List.not_mem_nil
    rw [rq_nil, Nat.beq_eq.mpr e]
    exact List.mem_cons_self
  | cons a _ ih =>
    intro acc X out cov
    rw [rq_cons]
    exact ih acc X _ cov
  | cons_cons a _ ih =>
    intro acc X out cov
    rw [rq_cons, List.reverse_cons, List.append_assoc]
    refine rq_out m60 _ _ _ _ _ (ih (a :: acc) _ out ?_)
    intro b hb
    have e1 : (Nat.lor X (Nat.lor a.s0 a.s1)).testBit b = (X.testBit b || (a.s0 ||| a.s1).testBit b) :=
      Nat.testBit_lor X (a.s0 ||| a.s1) b
    rw [e1]
    rcases cov b hb with h | ⟨w, hw, h⟩
    · left; rw [h]; rfl
    · rcases List.mem_cons.mp hw with rfl | hw
      · left; rw [h, Bool.or_true]
      · exact Or.inr ⟨w, hw, h⟩

theorem ncuts_bit (d : Bool) (b : ℕ) : ∀ l : List W, (ncuts d l).testBit b = true →
    ∃ w ∈ l, (w.s0 ||| w.s1).testBit b = true
  | [], h => by
    have e : ncuts d [] = 0 := rfl
    rw [e, Nat.zero_testBit] at h
    exact Bool.noConfusion h
  | w :: l, h => by
    have e : ncuts d (w :: l) = wsep d w ||| ncuts d l := rfl
    rw [e, Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with h | h
    · refine ⟨w, List.mem_cons_self, ?_⟩
      rw [Nat.testBit_lor]
      cases d
      · have h' : w.s0.testBit b = true := h
        rw [h']; rfl
      · have h' : w.s1.testBit b = true := h
        rw [h', Bool.or_true]
    · obtain ⟨v, hv, h2⟩ := ncuts_bit d b l h
      exact ⟨v, List.mem_cons_of_mem _ hv, h2⟩

def rootsQ (m60 : ℕ) (I : List W) (p : List W → Bool) : List (List W) := (rq m60 I.reverse [] 0 []).filter p

theorem rootsQ_all {M m60 guard binit K : ℕ} {req : List ℕ} {I : List W} {g : List W → St} {f : St → Bool}
    (h : ((rootsQ m60 I (fun l => reqIn M req l && okRoot m60 guard binit K l)).map g).all f = true) :
    ((I.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map g).all f = true := by
  rw [List.all_eq_true] at h ⊢
  intro s hs
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hl1, hl2⟩ := List.mem_filter.mp hl
  refine h _ (List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨?_, hl2⟩, rfl⟩)
  have hsub : l.reverse.Sublist I.reverse := (List.mem_sublists.mp hl1).reverse
  have hok : okRoot m60 guard binit K l = true := by
    rw [Bool.and_eq_true] at hl2; exact hl2.2
  have hc : ∃ d, ncuts d l = m60 := by
    unfold okRoot at hok
    simp only [Bool.and_eq_true] at hok
    exact ⟨_, Nat.beq_eq.mp hok.1.2⟩
  obtain ⟨d, hd⟩ := hc
  have := rq_mem m60 hsub [] 0 [] (by
    intro b hb
    rw [← hd] at hb
    obtain ⟨w, hw, h2⟩ := ncuts_bit d b l hb
    exact Or.inr ⟨w, List.mem_reverse.mpr hw, h2⟩)
  rwa [List.reverse_reverse, List.append_nil] at this

def evalCase (M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : Bool :=
  let target := TARGET_FULL &&& M
  let ngoal := M ^^^ target
  let m60 := 2 ^ (mkPairs M target (List.range NM)).length - 1
  let guard := packedGuard lanes.length
  let binit := packedBInit K lanes
  let inpw := mkInpwF M target lanes A
  checkNodeS M target ngoal m60 guard binit K lanes &&
    (((rootsQ m60 inpw (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws))
theorem solveCase {M K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ}
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1)) (h : evalCase M K lanes A req = true)
    : RootFree M A K req := by
  simp only [evalCase, Bool.and_eq_true] at h
  exact prove_rootFreeF h.1 hL (rootsQ_all h.2)
theorem ee {a : ℕ} : D a [] := ball_nil
theorem cc {m a k ls} (h : X m a k) (t : D a ls) : D a ((m,k+1)::ls) := bc h t
theorem sm {m a a' k ls} (h : X m a' k) (hx : (inpA a).all (fun x => (inpA a').contains x) = true) (t : D a ls) :
    D a ((m,k+1)::ls) := cc (subRefuteFrom_mono hx h) t
theorem xx {m a k ls} (h : D a ls) (v : evalCase m k ls (inpA a) [] = true) : X m a k :=
  subRefuteFrom_of_rootFree (solveCase h v)
theorem zz {m a k q ls} (h : D a ls) (v : evalCase m k ls (inpA a) q = true) : E m a k q := solveCase h v
theorem sp (w : ℕ) {m a a' k : ℕ} {q : List ℕ} (hA : (inpA a).all (fun x => x == w || (inpA a').contains x) = true)
    (h1 : X m a' k) (h2 : E m a k (w :: q)) : E m a k q :=
  rootFree_split w hA (rootFree_of_subRefuteFrom _ h1) h2
theorem fin {m a k} (h : E m a k []) : X m a k := subRefuteFrom_of_rootFree h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f0 : X 954204216 4095 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f1 : X 805306416 4095 2 := xx ee (by decide +kernel)
def t0 : X 158118 4095 5 := transportB [(23,27),(22,28),(21,29),(17,29),(14,28),(13,27),(11,23),(8,22),(7,21),(3,5),(2,4),(1,3)] (by decide +kernel) f0
def t1 : X 637536678 4095 5 := transportB [(26,28),(25,27),(23,26),(22,25),(21,29),(11,23),(8,22),(7,21),(5,8),(4,7),(3,11),(2,4),(1,3)] (by decide +kernel) f0
def t2 : X 100687872 4095 2 := transportB [(26,29),(25,28),(5,14),(4,13)] (by decide +kernel) f1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f2 : X 637692326 4095 7 := xx (sm t0 (by decide +kernel) (sm t1 (by decide +kernel) (sm t2 (by decide +kernel) ee))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f3 : X 839068850 4095 6 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f4 : X 14909496 4095 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f5 : X 838864050 4095 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f6 : X 954433536 4095 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f7 : X 285212689 4031 3 := xx ee (by decide +kernel)
def t3 : X 4718610 4087 3 := transportB [(22,28),(19,24),(1,22),(0,22)] (by decide +kernel) f7
def t4 : X 5324800 4087 3 := transportB [(22,28),(20,24),(14,22),(4,16),(0,22)] (by decide +kernel) f7
def t5 : X 6291480 4087 3 := transportB [(22,28),(21,24),(3,22),(0,22)] (by decide +kernel) f7
def t6 : X 6389760 4087 3 := transportB [(22,28),(21,24),(15,22),(4,16),(0,22)] (by decide +kernel) f7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f8 : X 7987230 4087 8 := xx (sm t3 (by decide +kernel) (sm t4 (by decide +kernel) (sm t5 (by decide +kernel) (sm t6 (by decide +kernel) ee)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f9 : X 906194358 4089 9 := xx ee (by decide +kernel)
def t7 : X 906190902 4091 8 := transportB [(28,29),(22,28),(21,29),(20,26),(19,25),(17,25),(16,26),(15,25),(14,28),(13,29),(3,5),(2,4),(1,5)] (by decide +kernel) f8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f10 : X 906194358 4091 9 := fin (sp 4032 (by decide +kernel) f9 (zz (sm t7 (by decide +kernel) ee) (by decide +kernel)))
def t8 : X 369190294 4095 7 := transportB [(28,29),(17,28),(16,17),(14,25),(13,26),(11,28),(10,11),(8,25),(7,26),(5,10),(4,5),(2,7),(1,8)] (by decide +kernel) f2
def t9 : X 91542 4095 5 := transportB [(17,22),(16,22),(15,23),(14,23),(13,22),(10,21),(8,17),(7,15),(5,10),(4,7),(3,8),(2,5),(1,3)] (by decide +kernel) f4
def t10 : X 369188886 4095 5 := transportB [(23,28),(22,26),(21,25),(17,26),(16,28),(15,25),(14,17),(13,15),(5,28),(4,26),(3,25),(2,5),(1,3)] (by decide +kernel) f4
def t11 : X 637689894 4095 5 := transportB [(23,29),(22,26),(21,25),(17,29),(16,26),(15,25),(14,16),(13,15),(2,4),(1,3)] (by decide +kernel) f4
def t12 : X 637692288 4095 5 := transportB [(25,26),(23,29),(22,25),(21,26),(15,16),(14,16),(13,15),(7,8),(5,11),(4,7),(3,8)] (by decide +kernel) f4
def t13 : X 208050 4095 4 := transportB [(22,27),(17,29),(16,23),(13,29),(11,28),(10,27),(7,23),(5,22),(4,21),(1,15)] (by decide +kernel) f6
abbrev n11_f (k : ℕ) (s : St) : Bool := !noptF 906194358 302009634 604184724 0xffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev n11_L : List St := ((rootsQ 0xffffffffffffffff (mkInpwF 906194358 302009634 [(369190294,8),(637692326,8),(839068850,7),(91542,6),(369188886,6),(637689894,6),(637692288,6),(838864050,6),(208050,5),(805306416,3)] (inpA 4095)) (fun l => reqIn 906194358 [258048] l && okRoot 0xffffffffffffffff 585610922974906400 694836617508956257 9 l)).map (fun l => (⟨0, Nat.sub 694836617508956257 (sumC l), l⟩ : St)))
abbrev n11_I : List W := mkInpwF 906194358 302009634 [(369190294,8),(637692326,8),(839068850,7),(91542,6),(369188886,6),(637689894,6),(637692288,6),(838864050,6),(208050,5),(805306416,3)] (inpA 4095)
abbrev n11_R : List St := [119,125,126,127,183,189,190,191,215,221,222,223,231,237,238,239,247,253,254,255].map (rootM 694836617508956257 n11_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n11_e : n11_L = n11_R := by decide +kernel
abbrev n11_Y1 : List St := (n11_R.take 1).flatMap (kidsL 906194358 0xffffffffffffffff 585610922974906400 8)
def n11_h2 : (n11_Y1).all (n11_f 8) = true := by decide +kernel
def n11_h1 : (n11_R.take 1).all (n11_f 9) = true := expand_refute 906194358 302009634 604184724 0xffffffffffffffff 585610922974906400 6 (n11_R.take 1) (by decide +kernel) n11_h2
abbrev n11_Y3 : List St := ((n11_R.drop 1).take 1).flatMap (kidsL 906194358 0xffffffffffffffff 585610922974906400 8)
def n11_h4 : (n11_Y3).all (n11_f 8) = true := by decide +kernel
def n11_h3 : ((n11_R.drop 1).take 1).all (n11_f 9) = true := expand_refute 906194358 302009634 604184724 0xffffffffffffffff 585610922974906400 6 ((n11_R.drop 1).take 1) (by decide +kernel) n11_h4
abbrev n11_Y5 : List St := ((n11_R.drop 2).take 1).flatMap (kidsL 906194358 0xffffffffffffffff 585610922974906400 8)
def n11_h6 : (n11_Y5).all (n11_f 8) = true := by decide +kernel
def n11_h5 : ((n11_R.drop 2).take 1).all (n11_f 9) = true := expand_refute 906194358 302009634 604184724 0xffffffffffffffff 585610922974906400 6 ((n11_R.drop 2).take 1) (by decide +kernel) n11_h6
abbrev n11_Y7 : List St := ((n11_R.drop 3).take 1).flatMap (kidsL 906194358 0xffffffffffffffff 585610922974906400 8)
def n11_h8 : (n11_Y7).all (n11_f 8) = true := by decide +kernel
def n11_h7 : ((n11_R.drop 3).take 1).all (n11_f 9) = true := expand_refute 906194358 302009634 604184724 0xffffffffffffffff 585610922974906400 6 ((n11_R.drop 3).take 1) (by decide +kernel) n11_h8
abbrev n11_Y9 : List St := ((n11_R.drop 4).take 1).flatMap (kidsL 906194358 0xffffffffffffffff 585610922974906400 8)
def n11_h10 : (n11_Y9).all (n11_f 8) = true := by decide +kernel
def n11_h9 : ((n11_R.drop 4).take 1).all (n11_f 9) = true := expand_refute 906194358 302009634 604184724 0xffffffffffffffff 585610922974906400 6 ((n11_R.drop 4).take 1) (by decide +kernel) n11_h10
abbrev n11_Y11 : List St := ((n11_R.drop 5).take 1).flatMap (kidsL 906194358 0xffffffffffffffff 585610922974906400 8)
def n11_h12 : (n11_Y11).all (n11_f 8) = true := by decide +kernel
def n11_h11 : ((n11_R.drop 5).take 1).all (n11_f 9) = true := expand_refute 906194358 302009634 604184724 0xffffffffffffffff 585610922974906400 6 ((n11_R.drop 5).take 1) (by decide +kernel) n11_h12
abbrev n11_Y13 : List St := ((n11_R.drop 6).take 1).flatMap (kidsL 906194358 0xffffffffffffffff 585610922974906400 8)
def n11_h14 : (n11_Y13).all (n11_f 8) = true := by decide +kernel
def n11_h13 : ((n11_R.drop 6).take 1).all (n11_f 9) = true := expand_refute 906194358 302009634 604184724 0xffffffffffffffff 585610922974906400 6 ((n11_R.drop 6).take 1) (by decide +kernel) n11_h14
abbrev n11_Y15 : List St := ((n11_R.drop 7).take 1).flatMap (kidsL 906194358 0xffffffffffffffff 585610922974906400 8)
def n11_h16 : (n11_Y15).all (n11_f 8) = true := by decide +kernel
def n11_h15 : ((n11_R.drop 7).take 1).all (n11_f 9) = true := expand_refute 906194358 302009634 604184724 0xffffffffffffffff 585610922974906400 6 ((n11_R.drop 7).take 1) (by decide +kernel) n11_h16
abbrev n11_Y17 : List St := ((n11_R.drop 8).take 1).flatMap (kidsL 906194358 0xffffffffffffffff 585610922974906400 8)
def n11_h18 : (n11_Y17).all (n11_f 8) = true := by decide +kernel
def n11_h17 : ((n11_R.drop 8).take 1).all (n11_f 9) = true := expand_refute 906194358 302009634 604184724 0xffffffffffffffff 585610922974906400 6 ((n11_R.drop 8).take 1) (by decide +kernel) n11_h18
abbrev n11_Y19 : List St := ((n11_R.drop 9).take 1).flatMap (kidsL 906194358 0xffffffffffffffff 585610922974906400 8)
def n11_h20 : (n11_Y19).all (n11_f 8) = true := by decide +kernel
def n11_h19 : ((n11_R.drop 9).take 1).all (n11_f 9) = true := expand_refute 906194358 302009634 604184724 0xffffffffffffffff 585610922974906400 6 ((n11_R.drop 9).take 1) (by decide +kernel) n11_h20
abbrev n11_Y21 : List St := ((n11_R.drop 10).take 1).flatMap (kidsL 906194358 0xffffffffffffffff 585610922974906400 8)
def n11_h22 : (n11_Y21).all (n11_f 8) = true := by decide +kernel
def n11_h21 : ((n11_R.drop 10).take 1).all (n11_f 9) = true := expand_refute 906194358 302009634 604184724 0xffffffffffffffff 585610922974906400 6 ((n11_R.drop 10).take 1) (by decide +kernel) n11_h22
abbrev n11_Y23 : List St := ((n11_R.drop 11).take 1).flatMap (kidsL 906194358 0xffffffffffffffff 585610922974906400 8)
def n11_h24 : (n11_Y23).all (n11_f 8) = true := by decide +kernel
def n11_h23 : ((n11_R.drop 11).take 1).all (n11_f 9) = true := expand_refute 906194358 302009634 604184724 0xffffffffffffffff 585610922974906400 6 ((n11_R.drop 11).take 1) (by decide +kernel) n11_h24
abbrev n11_Y25 : List St := ((n11_R.drop 12).take 1).flatMap (kidsL 906194358 0xffffffffffffffff 585610922974906400 8)
def n11_h26 : (n11_Y25).all (n11_f 8) = true := by decide +kernel
def n11_h25 : ((n11_R.drop 12).take 1).all (n11_f 9) = true := expand_refute 906194358 302009634 604184724 0xffffffffffffffff 585610922974906400 6 ((n11_R.drop 12).take 1) (by decide +kernel) n11_h26
abbrev n11_Y27 : List St := ((n11_R.drop 13).take 1).flatMap (kidsL 906194358 0xffffffffffffffff 585610922974906400 8)
def n11_h28 : (n11_Y27).all (n11_f 8) = true := by decide +kernel
def n11_h27 : ((n11_R.drop 13).take 1).all (n11_f 9) = true := expand_refute 906194358 302009634 604184724 0xffffffffffffffff 585610922974906400 6 ((n11_R.drop 13).take 1) (by decide +kernel) n11_h28
abbrev n11_Y29 : List St := ((n11_R.drop 14).take 1).flatMap (kidsL 906194358 0xffffffffffffffff 585610922974906400 8)
def n11_h30 : (n11_Y29).all (n11_f 8) = true := by decide +kernel
def n11_h29 : ((n11_R.drop 14).take 1).all (n11_f 9) = true := expand_refute 906194358 302009634 604184724 0xffffffffffffffff 585610922974906400 6 ((n11_R.drop 14).take 1) (by decide +kernel) n11_h30
abbrev n11_Y31 : List St := ((n11_R.drop 15).take 1).flatMap (kidsL 906194358 0xffffffffffffffff 585610922974906400 8)
def n11_h32 : (n11_Y31).all (n11_f 8) = true := by decide +kernel
def n11_h31 : ((n11_R.drop 15).take 1).all (n11_f 9) = true := expand_refute 906194358 302009634 604184724 0xffffffffffffffff 585610922974906400 6 ((n11_R.drop 15).take 1) (by decide +kernel) n11_h32
abbrev n11_Y33 : List St := ((n11_R.drop 16).take 1).flatMap (kidsL 906194358 0xffffffffffffffff 585610922974906400 8)
def n11_h34 : (n11_Y33).all (n11_f 8) = true := by decide +kernel
def n11_h33 : ((n11_R.drop 16).take 1).all (n11_f 9) = true := expand_refute 906194358 302009634 604184724 0xffffffffffffffff 585610922974906400 6 ((n11_R.drop 16).take 1) (by decide +kernel) n11_h34
abbrev n11_Y35 : List St := ((n11_R.drop 17).take 1).flatMap (kidsL 906194358 0xffffffffffffffff 585610922974906400 8)
def n11_h36 : (n11_Y35).all (n11_f 8) = true := by decide +kernel
def n11_h35 : ((n11_R.drop 17).take 1).all (n11_f 9) = true := expand_refute 906194358 302009634 604184724 0xffffffffffffffff 585610922974906400 6 ((n11_R.drop 17).take 1) (by decide +kernel) n11_h36
abbrev n11_Y37 : List St := ((n11_R.drop 18).take 1).flatMap (kidsL 906194358 0xffffffffffffffff 585610922974906400 8)
def n11_h38 : (n11_Y37).all (n11_f 8) = true := by decide +kernel
def n11_h37 : ((n11_R.drop 18).take 1).all (n11_f 9) = true := expand_refute 906194358 302009634 604184724 0xffffffffffffffff 585610922974906400 6 ((n11_R.drop 18).take 1) (by decide +kernel) n11_h38
abbrev n11_Y39 : List St := (n11_R.drop 19).flatMap (kidsL 906194358 0xffffffffffffffff 585610922974906400 8)
def n11_h40 : (n11_Y39.take 9).all (n11_f 8) = true := by decide +kernel
def n11_h41 : ((n11_Y39.drop 9).take 4).all (n11_f 8) = true := by decide +kernel
def n11_h42 : ((n11_Y39.drop 13).take 4).all (n11_f 8) = true := by decide +kernel
def n11_h43 : ((n11_Y39.drop 17).take 4).all (n11_f 8) = true := by decide +kernel
def n11_h44 : ((n11_Y39.drop 21).take 2).all (n11_f 8) = true := by decide +kernel
def n11_h45 : ((n11_Y39.drop 23).take 1).all (n11_f 8) = true := by decide +kernel
def n11_h46 : ((n11_Y39.drop 24).take 2).all (n11_f 8) = true := by decide +kernel
def n11_h47 : ((n11_Y39.drop 26).take 12).all (n11_f 8) = true := by decide +kernel
def n11_h48 : ((n11_Y39.drop 38).take 2).all (n11_f 8) = true := by decide +kernel
def n11_h49 : ((n11_Y39.drop 40).take 6).all (n11_f 8) = true := by decide +kernel
def n11_h50 : ((n11_Y39.drop 46).take 10).all (n11_f 8) = true := by decide +kernel
def n11_h51 : (n11_Y39.drop 56).all (n11_f 8) = true := by decide +kernel
def n11_h39 : (n11_R.drop 19).all (n11_f 9) = true := expand_refute 906194358 302009634 604184724 0xffffffffffffffff 585610922974906400 6 (n11_R.drop 19) (by decide +kernel) (all_first n11_Y39 (n11_f 8) 9 n11_h40 (all_next n11_Y39 (n11_f 8) 9 4 n11_h41 (all_next n11_Y39 (n11_f 8) 13 4 n11_h42 (all_next n11_Y39 (n11_f 8) 17 4 n11_h43 (all_next n11_Y39 (n11_f 8) 21 2 n11_h44 (all_next n11_Y39 (n11_f 8) 23 1 n11_h45 (all_next n11_Y39 (n11_f 8) 24 2 n11_h46 (all_next n11_Y39 (n11_f 8) 26 12 n11_h47 (all_next n11_Y39 (n11_f 8) 38 2 n11_h48 (all_next n11_Y39 (n11_f 8) 40 6 n11_h49 (all_next n11_Y39 (n11_f 8) 46 10 n11_h50 n11_h51)))))))))))
def n11_h0 : (n11_L).all (n11_f 9) = true := all_of_eq n11_e (all_first n11_R (n11_f 9) 1 n11_h1 (all_next n11_R (n11_f 9) 1 1 n11_h3 (all_next n11_R (n11_f 9) 2 1 n11_h5 (all_next n11_R (n11_f 9) 3 1 n11_h7 (all_next n11_R (n11_f 9) 4 1 n11_h9 (all_next n11_R (n11_f 9) 5 1 n11_h11 (all_next n11_R (n11_f 9) 6 1 n11_h13 (all_next n11_R (n11_f 9) 7 1 n11_h15 (all_next n11_R (n11_f 9) 8 1 n11_h17 (all_next n11_R (n11_f 9) 9 1 n11_h19 (all_next n11_R (n11_f 9) 10 1 n11_h21 (all_next n11_R (n11_f 9) 11 1 n11_h23 (all_next n11_R (n11_f 9) 12 1 n11_h25 (all_next n11_R (n11_f 9) 13 1 n11_h27 (all_next n11_R (n11_f 9) 14 1 n11_h29 (all_next n11_R (n11_f 9) 15 1 n11_h31 (all_next n11_R (n11_f 9) 16 1 n11_h33 (all_next n11_R (n11_f 9) 17 1 n11_h35 (all_next n11_R (n11_f 9) 18 1 n11_h37 n11_h39)))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n11_c : checkNodeS 906194358 302009634 604184724 0xffffffffffffffff 585610922974906400 694836617508956257 9 [(369190294,8),(637692326,8),(839068850,7),(91542,6),(369188886,6),(637689894,6),(637692288,6),(838864050,6),(208050,5),(805306416,3)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n11_u : E 906194358 4095 9 [258048] := prove_rootFreeF n11_c (sm t8 (by decide +kernel) (sm f2 (by decide +kernel) (sm f3 (by decide +kernel) (sm t9 (by decide +kernel) (sm t10 (by decide +kernel) (sm t11 (by decide +kernel) (sm t12 (by decide +kernel) (sm f5 (by decide +kernel) (sm t13 (by decide +kernel) (sm f1 (by decide +kernel) ee)))))))))) (rootsQ_all n11_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f11 : X 906194358 4095 9 := fin (sp 258048 (by decide +kernel) f10 n11_u)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f12 : X 352407573 4027 7 := xx ee (by decide +kernel)
def t14 : X 5857302 3959 7 := transportB [(22,28),(20,26),(19,24),(16,20),(14,22),(13,19),(12,19),(2,4),(0,1)] (by decide +kernel) f12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f13 : X 1056694334 3959 10 := xx (sm t14 (by decide +kernel) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14 : X 1056694334 4071 10 := xx ee (by decide +kernel)
def t15 : X 15974460 4087 8 := transportB [(19,23),(13,17),(1,5)] (by decide +kernel) f8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f15 : X 1056694334 4087 10 := fin (sp 2181570690 (by decide +kernel) f13 (sp 1056964608 (by decide +kernel) f14 (zz (sm t15 (by decide +kernel) ee) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f16 : X 1056698302 4085 11 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f17 : X 1056698302 4087 11 := fin (sp 4032 (by decide +kernel) f16 (zz (sm f15 (by decide +kernel) ee) (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f18 : X 374956054 4079 7 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f19 : X 17 4031 0 := xx ee (by decide +kernel)
def t16 : X 201326592 3583 0 := transportB [(26,27),(4,26),(0,27)] (by decide +kernel) f19
def t17 : X 671088640 3583 0 := transportB [(4,29),(0,27)] (by decide +kernel) f19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f20 : X 1006878780 3583 7 := xx (sm t16 (by decide +kernel) (sm t17 (by decide +kernel) ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f21 : X 20485 4027 3 := xx ee (by decide +kernel)
def t18 : X 6389760 3575 3 := transportB [(14,22),(12,21),(2,16),(0,15)] (by decide +kernel) f21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f22 : X 7987230 3575 8 := xx (sm t18 (by decide +kernel) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f23 : X 6125015 3901 9 := xx ee (by decide +kernel)
def t19 : X 5858710 3965 8 := transportB [(19,20),(16,20),(15,21),(14,22),(13,16),(10,21),(8,15),(7,8),(4,20),(3,8),(2,20),(1,14)] (by decide +kernel) f22
def t20 : X 14380470 1917 9 := transportB [(18,23),(12,17),(6,11),(0,5)] (by decide +kernel) f23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f24 : X 14380470 3965 9 := fin (sp 34905131040 (by decide +kernel) t20 (zz (sm t19 (by decide +kernel) ee) (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f25 : X 50331843 4030 4 := xx ee (by decide +kernel)
def t21 : X 20805 4029 4 := transportB [(14,25),(12,24),(7,8),(2,8),(1,8),(0,6)] (by decide +kernel) f25
def t22 : X 285213777 4029 4 := transportB [(25,28),(7,10),(4,10),(1,10),(0,6)] (by decide +kernel) f25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f26 : X 352408917 4029 8 := xx (sm t21 (by decide +kernel) (sm t22 (by decide +kernel) ee)) (by decide +kernel)
def t23 : X 5592405 4029 8 := transportB [(22,28),(20,26),(18,24)] (by decide +kernel) f26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f27 : X 6125015 4029 9 := fin (sp 2181570690 (by decide +kernel) f23 (zz (sm t23 (by decide +kernel) ee) (by decide +kernel)))
def t24 : X 5858710 4093 7 := transportB [(25,26),(19,20),(10,28),(8,26),(7,25),(4,16),(2,13),(1,14)] (by decide +kernel) f18
def t25 : X 13847860 4093 7 := transportB [(27,29),(26,29),(23,29),(22,28),(20,27),(17,23),(16,17),(15,26),(14,22),(11,26),(10,15),(8,10),(5,22),(4,16),(3,10),(2,4)] (by decide +kernel) f20
def t26 : X 390 4093 3 := transportB [(8,28),(7,24),(2,4),(1,8),(0,8)] (by decide +kernel) f7
def t27 : X 1170 4093 3 := transportB [(10,28),(7,24),(1,10),(0,10)] (by decide +kernel) f7
def t28 : X 66560 4093 0 := transportB [(4,16),(0,10)] (by decide +kernel) f19
def t29 : X 1048832 4093 0 := transportB [(4,20),(0,8)] (by decide +kernel) f19
def t30 : X 8390656 4093 0 := transportB [(4,23),(0,11)] (by decide +kernel) f19
def t31 : X 14380470 2045 9 := transportB [(18,23),(12,17),(6,11),(0,5)] (by decide +kernel) f27
abbrev n28_f (k : ℕ) (s : St) : Bool := !noptF 14380470 4214050 10166420 0x7fffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev n28_L : List St := ((rootsQ 0x7fffffffffffffff (mkInpwF 14380470 4214050 [(5858710,8),(13847860,8),(390,4),(1170,4),(66560,1),(1048832,1),(8390656,1)] (inpA 4093)) (fun l => reqIn 14380470 [2181570690,34905131040] l && okRoot 0x7fffffffffffffff 2233928386592 2792409684065 9 l)).map (fun l => (⟨0, Nat.sub 2792409684065 (sumC l), l⟩ : St)))
abbrev n28_I : List W := mkInpwF 14380470 4214050 [(5858710,8),(13847860,8),(390,4),(1170,4),(66560,1),(1048832,1),(8390656,1)] (inpA 4093)
abbrev n28_R : List St := [95,111,127].map (rootM 2792409684065 n28_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n28_e : n28_L = n28_R := by decide +kernel
abbrev n28_Y1 : List St := (n28_R.take 1).flatMap (kidsL 14380470 0x7fffffffffffffff 2233928386592 8)
def n28_h2 : (n28_Y1).all (n28_f 8) = true := by decide +kernel
def n28_h1 : (n28_R.take 1).all (n28_f 9) = true := expand_refute 14380470 4214050 10166420 0x7fffffffffffffff 2233928386592 6 (n28_R.take 1) (by decide +kernel) n28_h2
abbrev n28_Y3 : List St := ((n28_R.drop 1).take 1).flatMap (kidsL 14380470 0x7fffffffffffffff 2233928386592 8)
def n28_h4 : (n28_Y3).all (n28_f 8) = true := by decide +kernel
def n28_h3 : ((n28_R.drop 1).take 1).all (n28_f 9) = true := expand_refute 14380470 4214050 10166420 0x7fffffffffffffff 2233928386592 6 ((n28_R.drop 1).take 1) (by decide +kernel) n28_h4
abbrev n28_Y5 : List St := (n28_R.drop 2).flatMap (kidsL 14380470 0x7fffffffffffffff 2233928386592 8)
def n28_h6 : (n28_Y5.take 18).all (n28_f 8) = true := by decide +kernel
def n28_h7 : (n28_Y5.drop 18).all (n28_f 8) = true := by decide +kernel
def n28_h5 : (n28_R.drop 2).all (n28_f 9) = true := expand_refute 14380470 4214050 10166420 0x7fffffffffffffff 2233928386592 6 (n28_R.drop 2) (by decide +kernel) (all_first n28_Y5 (n28_f 8) 18 n28_h6 n28_h7)
def n28_h0 : (n28_L).all (n28_f 9) = true := all_of_eq n28_e (all_first n28_R (n28_f 9) 1 n28_h1 (all_next n28_R (n28_f 9) 1 1 n28_h3 n28_h5))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n28_c : checkNodeS 14380470 4214050 10166420 0x7fffffffffffffff 2233928386592 2792409684065 9 [(5858710,8),(13847860,8),(390,4),(1170,4),(66560,1),(1048832,1),(8390656,1)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n28_u : E 14380470 4093 9 [2181570690,34905131040] := prove_rootFreeF n28_c (sm t24 (by decide +kernel) (sm t25 (by decide +kernel) (sm t26 (by decide +kernel) (sm t27 (by decide +kernel) (sm t28 (by decide +kernel) (sm t29 (by decide +kernel) (sm t30 (by decide +kernel) ee))))))) (rootsQ_all n28_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f28 : X 14380470 4093 9 := fin (sp 34905131040 (by decide +kernel) t31 (sp 2181570690 (by decide +kernel) f24 n28_u))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f29 : X 117440967 4030 6 := xx ee (by decide +kernel)
def t32 : X 6817434 3581 6 := transportB [(25,26),(24,25),(22,26),(21,25),(19,24),(8,10),(6,9),(4,7),(3,9),(2,7),(1,10),(0,9)] (by decide +kernel) f29
def t33 : X 910 3581 4 := transportB [(24,25),(9,25),(8,24),(7,9),(6,8),(3,6),(2,9),(1,3),(0,9)] (by decide +kernel) f25
def t34 : X 6293016 3581 4 := transportB [(22,25),(21,24),(7,10),(6,9),(4,10),(3,9),(1,10),(0,9)] (by decide +kernel) f25
def t35 : X 234881920 3581 4 := transportB [(26,27),(24,26),(9,27),(8,9),(7,26),(6,8),(1,27),(0,9)] (by decide +kernel) f25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f30 : X 511182750 3581 9 := xx (sm t32 (by decide +kernel) (sm t33 (by decide +kernel) (sm t34 (by decide +kernel) (sm t35 (by decide +kernel) ee)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f31 : X 1056698302 3581 11 := xx (sm f30 (by decide +kernel) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f32 : X 1056698302 3455 11 := xx ee (by decide +kernel)
def t36 : X 1022607420 3583 9 := transportB [(26,28),(23,26),(22,28),(21,22),(20,29),(19,20),(17,29),(16,17),(15,21),(14,28),(13,23),(11,27),(10,15),(8,22),(7,21),(5,28),(4,16),(3,22),(2,4),(1,22)] (by decide +kernel) f28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f33 : X 1056698302 3583 11 := fin (sp 4032 (by decide +kernel) f31 (sp 2181570690 (by decide +kernel) f32 (zz (sm t36 (by decide +kernel) ee) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f34 : X 1056698302 4095 11 := fin (sp 16515072 (by decide +kernel) f17 (sp 8726282760 (by decide +kernel) f33 (zz (sm f11 (by decide +kernel) ee) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f35 : X 6656025 4031 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f36 : X 285213777 4031 4 := xx ee (by decide +kernel)
def t37 : X 4457553 4031 4 := transportB [(22,28),(18,24)] (by decide +kernel) f36
def t38 : X 192 4031 0 := transportB [(4,7),(0,6)] (by decide +kernel) f19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f37 : X 7190235 4031 8 := xx (sm f35 (by decide +kernel) (sm t37 (by decide +kernel) (sm f19 (by decide +kernel) (sm t38 (by decide +kernel) ee)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f38 : X 460064475 4031 8 := xx (sm f7 (by decide +kernel) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f39 : X 285282321 4031 3 := xx ee (by decide +kernel)
def t39 : X 4526097 4031 3 := transportB [(22,28),(18,24)] (by decide +kernel) f39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f40 : X 460173339 4031 8 := xx (sm f7 (by decide +kernel) (sm t39 (by decide +kernel) (sm f19 (by decide +kernel) ee))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f41 : X 419430400 4031 0 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f42 : X 460173312 4031 6 := xx (sm f41 (by decide +kernel) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f43 : X 426086400 4031 4 := xx ee (by decide +kernel)
def t40 : X 50331840 4031 3 := transportB [(25,28),(4,7),(0,6)] (by decide +kernel) f7
abbrev n44_f (k : ℕ) (s : St) : Bool := !noptF 460175040 440436288 19738752 0xffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev n44_L : List St := ((rootsQ 0xffffffffffffffff (mkInpwF 460175040 440436288 [(460173312,7),(50331840,4),(426086400,5),(192,1),(419430400,1)] (inpA 4031)) (fun l => reqIn 460175040 [] l && okRoot 0xffffffffffffffff 545392672 664680737 8 l)).map (fun l => (⟨0, Nat.sub 664680737 (sumC l), l⟩ : St)))
abbrev n44_I : List W := mkInpwF 460175040 440436288 [(460173312,7),(50331840,4),(426086400,5),(192,1),(419430400,1)] (inpA 4031)
abbrev n44_R : List St := [119,123,125,126,127].map (rootM 664680737 n44_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n44_e : n44_L = n44_R := by decide +kernel
abbrev n44_Y1 : List St := (n44_R.take 1).flatMap (kidsL 460175040 0xffffffffffffffff 545392672 7)
def n44_h2 : (n44_Y1).all (n44_f 7) = true := by decide +kernel
def n44_h1 : (n44_R.take 1).all (n44_f 8) = true := expand_refute 460175040 440436288 19738752 0xffffffffffffffff 545392672 5 (n44_R.take 1) (by decide +kernel) n44_h2
abbrev n44_Y3 : List St := ((n44_R.drop 1).take 1).flatMap (kidsL 460175040 0xffffffffffffffff 545392672 7)
def n44_h4 : (n44_Y3).all (n44_f 7) = true := by decide +kernel
def n44_h3 : ((n44_R.drop 1).take 1).all (n44_f 8) = true := expand_refute 460175040 440436288 19738752 0xffffffffffffffff 545392672 5 ((n44_R.drop 1).take 1) (by decide +kernel) n44_h4
abbrev n44_Y5 : List St := ((n44_R.drop 2).take 1).flatMap (kidsL 460175040 0xffffffffffffffff 545392672 7)
def n44_h6 : (n44_Y5).all (n44_f 7) = true := by decide +kernel
def n44_h5 : ((n44_R.drop 2).take 1).all (n44_f 8) = true := expand_refute 460175040 440436288 19738752 0xffffffffffffffff 545392672 5 ((n44_R.drop 2).take 1) (by decide +kernel) n44_h6
abbrev n44_Y7 : List St := ((n44_R.drop 3).take 1).flatMap (kidsL 460175040 0xffffffffffffffff 545392672 7)
def n44_h8 : (n44_Y7).all (n44_f 7) = true := by decide +kernel
def n44_h7 : ((n44_R.drop 3).take 1).all (n44_f 8) = true := expand_refute 460175040 440436288 19738752 0xffffffffffffffff 545392672 5 ((n44_R.drop 3).take 1) (by decide +kernel) n44_h8
abbrev n44_Y9 : List St := (n44_R.drop 4).flatMap (kidsL 460175040 0xffffffffffffffff 545392672 7)
def n44_h10 : (n44_Y9).all (n44_f 7) = true := by decide +kernel
def n44_h9 : (n44_R.drop 4).all (n44_f 8) = true := expand_refute 460175040 440436288 19738752 0xffffffffffffffff 545392672 5 (n44_R.drop 4) (by decide +kernel) n44_h10
def n44_h0 : (n44_L).all (n44_f 8) = true := all_of_eq n44_e (all_first n44_R (n44_f 8) 1 n44_h1 (all_next n44_R (n44_f 8) 1 1 n44_h3 (all_next n44_R (n44_f 8) 2 1 n44_h5 (all_next n44_R (n44_f 8) 3 1 n44_h7 n44_h9))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n44_c : checkNodeS 460175040 440436288 19738752 0xffffffffffffffff 545392672 664680737 8 [(460173312,7),(50331840,4),(426086400,5),(192,1),(419430400,1)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n44_u : E 460175040 4031 8 [] := prove_rootFreeF n44_c (sm f42 (by decide +kernel) (sm t40 (by decide +kernel) (sm f43 (by decide +kernel) (sm t38 (by decide +kernel) (sm f41 (by decide +kernel) ee))))) (rootsQ_all n44_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f44 : X 460175040 4031 8 := fin n44_u
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f45 : X 318768339 4030 7 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f46 : X 460175067 4030 10 := xx (sm f45 (by decide +kernel) ee) (by decide +kernel)
def t41 : X 318768339 4029 7 := transportB [(25,28),(4,7),(1,10),(0,6)] (by decide +kernel) f45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f47 : X 460175067 4029 10 := xx (sm t41 (by decide +kernel) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f48 : X 20719862995 3999 7 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f49 : X 20406076627 3999 6 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f50 : X 27269529625 3999 6 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f51 : X 20724843712 3999 6 := xx ee (by decide +kernel)
def t42 : X 20724842515 3999 6 := transportB [(31,33),(25,27),(19,21),(1,3)] (by decide +kernel) f50
def t43 : X 50331843 4031 4 := transportB [(25,28),(7,10),(4,7),(1,4),(0,6)] (by decide +kernel) f36
def t44 : X 4456465 4031 3 := transportB [(22,28),(18,24)] (by decide +kernel) f7
abbrev n52_f (k : ℕ) (s : St) : Bool := !noptF 20724843731 306185283 20418658448 0xffffffffffffff 9150170671482912 k s.ls s.pz s.ws
abbrev n52_L : List St := ((rootsQ 0xffffffffffffff (mkInpwF 20724843731 306185283 [(20719862995,8),(20406076627,7),(20724842515,7),(20724843712,7),(4457553,5),(50331843,5),(4456465,4),(50331840,4),(285212689,4)] (inpA 3999)) (fun l => reqIn 20724843731 [] l && okRoot 0xffffffffffffff 9150170671482912 10579883747584161 9 l)).map (fun l => (⟨0, Nat.sub 10579883747584161 (sumC l), l⟩ : St)))
abbrev n52_I : List W := mkInpwF 20724843731 306185283 [(20719862995,8),(20406076627,7),(20724842515,7),(20724843712,7),(4457553,5),(50331843,5),(4456465,4),(50331840,4),(285212689,4)] (inpA 3999)
abbrev n52_R : List St := [63].map (rootM 10579883747584161 n52_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n52_e : n52_L = n52_R := by decide +kernel
abbrev n52_Y1 : List St := (n52_R).flatMap (kidsL 20724843731 0xffffffffffffff 9150170671482912 8)
def n52_h2 : (n52_Y1.take 15).all (n52_f 8) = true := by decide +kernel
def n52_h3 : ((n52_Y1.drop 15).take 5).all (n52_f 8) = true := by decide +kernel
def n52_h4 : ((n52_Y1.drop 20).take 1).all (n52_f 8) = true := by decide +kernel
def n52_h5 : ((n52_Y1.drop 21).take 10).all (n52_f 8) = true := by decide +kernel
def n52_h6 : (n52_Y1.drop 31).all (n52_f 8) = true := by decide +kernel
def n52_h1 : (n52_R).all (n52_f 9) = true := expand_refute 20724843731 306185283 20418658448 0xffffffffffffff 9150170671482912 6 (n52_R) (by decide +kernel) (all_first n52_Y1 (n52_f 8) 15 n52_h2 (all_next n52_Y1 (n52_f 8) 15 5 n52_h3 (all_next n52_Y1 (n52_f 8) 20 1 n52_h4 (all_next n52_Y1 (n52_f 8) 21 10 n52_h5 n52_h6))))
def n52_h0 : (n52_L).all (n52_f 9) = true := all_of_eq n52_e n52_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n52_c : checkNodeS 20724843731 306185283 20418658448 0xffffffffffffff 9150170671482912 10579883747584161 9 [(20719862995,8),(20406076627,7),(20724842515,7),(20724843712,7),(4457553,5),(50331843,5),(4456465,4),(50331840,4),(285212689,4)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n52_u : E 20724843731 3999 9 [] := prove_rootFreeF n52_c (sm f48 (by decide +kernel) (sm f49 (by decide +kernel) (sm t42 (by decide +kernel) (sm f51 (by decide +kernel) (sm t37 (by decide +kernel) (sm t43 (by decide +kernel) (sm t44 (by decide +kernel) (sm t40 (by decide +kernel) (sm f7 (by decide +kernel) ee))))))))) (rootsQ_all n52_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f52 : X 20724843731 3999 9 := fin n52_u
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f53 : X 460175067 3515 10 := xx ee (by decide +kernel)
def t45 : X 323826899 4027 9 := transportB [(16,34),(13,31),(12,30)] (by decide +kernel) f52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f54 : X 460175067 4027 10 := fin (sp 8726282760 (by decide +kernel) f53 (zz (sm t45 (by decide +kernel) ee) (by decide +kernel)))
abbrev n55_f (k : ℕ) (s : St) : Bool := !noptF 460175067 440436299 19738768 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev n55_L : List St := ((rootsQ 0x7ffffffffffffffffffffffffffffffffffffffff (mkInpwF 460175067 440436299 [(7190235,9),(460064475,9),(460173339,9),(460175040,9),(4456465,4),(50331840,4),(285212689,4),(426086400,5),(17,1),(192,1)] (inpA 4031)) (fun l => reqIn 460175067 [63,4032,258048] l && okRoot 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 750296193443436641 10 l)).map (fun l => (⟨0, Nat.sub 750296193443436641 (sumC l), l⟩ : St)))
abbrev n55_I : List W := [⟨27, 0x7ffffff4848484848484849, 0x402010080402010080402018040201008040201, 0x7fbfdfe4808484840484848, 0x4020100804020100ffbfdfec8086858404c4a48, 18018797629997056, 281474976710656, 18300272606707712⟩, ⟨1728, 0x3ffffff80000001212121212121212, 0x804020100804020100804020080402010080402, 0x3fbfdfe80000001212121202121210, 0x804020100bfbfdfe808040212925232021a1610, 285941759479808, 18014398509481984, 18300340268961792⟩, ⟨110592, 0x7fc00000000000008080808080808080, 0x70381c0e070381c0e070381c070381c0e070381c, 0x78c00000000000008080000000808080, 0x70381c0e78c381c0e070381c8783014060f0b89c, 18295943296188480, 0, 18295943296188480⟩, ⟨7077888, 0xff80000000000000000404040404000000, 0x381c0e070381c0e070381c0e0381c0e070381c0e0, 0x8f80000000000000000400000004000000, 0x381c0e08fb81c0e070381c0e03c180a030781c0e0, 18295943279411200, 0, 18295943279411200⟩, ⟨452984832, 0x7ffffff0000000000000000002121212121252524, 0x40201008040201008040201004020100804020100, 0x3fdfeff0000000000000000002101212121252424, 0x3fdfeff8040201008040201006101312925272424, 18295873502969857, 0, 18295873502969857⟩, ⟨34087042, 0x1ff00000000000003fe0060200000080c0c0c, 0x128944a25128944a25128944a128944a25128944a, 0x1b5000000000000036a006020000008040804, 0x12895b525128944a2512b6a4a72a944a259249846, 285941759475712, 0, 285941759475712⟩, ⟨136348168, 0x3fe00007fc01ff007fc000090d0f0e0e0e0e2e2, 0x20100804020100804020100802010080402010080, 0x2fe00005fc017f005fc000090c0f0e0e0e0e262, 0x202fe80405fd017f405fd0080b0c0f8e4e2e1e262, 18295943296188416, 0, 18295943296188416⟩, ⟨272696336, 0x7fc0000ff803fe000000000000505051515111110, 0x4422110884422110884422118442211088442211, 0x7b80000f7003dc000000000000105040515111100, 0x7b82211f7047dc11088442211814724059d553301, 18014399583223808, 0, 18014399583223808⟩]
abbrev n55_R : List St := [239,247,255].map (rootM 750296193443436641 n55_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n55_e : n55_L = n55_R := by decide +kernel
abbrev n55_Y1 : List St := (n55_R.take 1).flatMap (kidsL 460175067 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 9)
def n55_h2 : (n55_Y1.take 4).all (n55_f 9) = true := by decide +kernel
def n55_h3 : (n55_Y1.drop 4).all (n55_f 9) = true := by decide +kernel
def n55_h1 : (n55_R.take 1).all (n55_f 10) = true := expand_refute 460175067 440436299 19738768 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 7 (n55_R.take 1) (by decide +kernel) (all_first n55_Y1 (n55_f 9) 4 n55_h2 n55_h3)
abbrev n55_Y4 : List St := ((n55_R.drop 1).take 1).flatMap (kidsL 460175067 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 9)
def n55_h5 : (n55_Y4).all (n55_f 9) = true := by decide +kernel
def n55_h4 : ((n55_R.drop 1).take 1).all (n55_f 10) = true := expand_refute 460175067 440436299 19738768 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 7 ((n55_R.drop 1).take 1) (by decide +kernel) n55_h5
abbrev n55_Y6 : List St := (n55_R.drop 2).flatMap (kidsL 460175067 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 9)
def n55_h7 : (n55_Y6.take 13).all (n55_f 9) = true := by decide +kernel
def n55_h8 : ((n55_Y6.drop 13).take 9).all (n55_f 9) = true := by decide +kernel
def n55_h9 : (n55_Y6.drop 22).all (n55_f 9) = true := by decide +kernel
def n55_h6 : (n55_R.drop 2).all (n55_f 10) = true := expand_refute 460175067 440436299 19738768 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 7 (n55_R.drop 2) (by decide +kernel) (all_first n55_Y6 (n55_f 9) 13 n55_h7 (all_next n55_Y6 (n55_f 9) 13 9 n55_h8 n55_h9))
def n55_h0 : (n55_L).all (n55_f 10) = true := all_of_eq n55_e (all_first n55_R (n55_f 10) 1 n55_h1 (all_next n55_R (n55_f 10) 1 1 n55_h4 n55_h6))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n55_c : checkNodeS 460175067 440436299 19738768 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 750296193443436641 10 [(7190235,9),(460064475,9),(460173339,9),(460175040,9),(4456465,4),(50331840,4),(285212689,4),(426086400,5),(17,1),(192,1)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n55_u : E 460175067 4031 10 [63,4032,258048] := prove_rootFreeF n55_c (sm f37 (by decide +kernel) (sm f38 (by decide +kernel) (sm f40 (by decide +kernel) (sm f44 (by decide +kernel) (sm t44 (by decide +kernel) (sm t40 (by decide +kernel) (sm f7 (by decide +kernel) (sm f43 (by decide +kernel) (sm f19 (by decide +kernel) (sm t38 (by decide +kernel) ee)))))))))) (rootsQ_all n55_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f55 : X 460175067 4031 10 := fin (sp 258048 (by decide +kernel) f54 (sp 4032 (by decide +kernel) f47 (sp 63 (by decide +kernel) f46 n55_u)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f56 : X 391999511 4031 8 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f57 : X 494260253 4031 8 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f58 : X 494260224 4031 6 := xx (sm f41 (by decide +kernel) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f59 : X 528347167 4027 10 := xx (sm f12 (by decide +kernel) ee) (by decide +kernel)
def t46 : X 5591061 4023 7 := transportB [(22,28),(20,26),(18,24),(16,20),(14,22),(12,18),(2,4)] (by decide +kernel) f12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f60 : X 494260253 4023 9 := xx (sm t46 (by decide +kernel) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f61 : X 528347167 3895 10 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f62 : X 528347167 4023 10 := fin (sp 2181570690 (by decide +kernel) f61 (zz (sm f60 (by decide +kernel) ee) (by decide +kernel)))
def t47 : X 352407573 4015 7 := transportB [(16,26),(14,28),(12,24),(2,4)] (by decide +kernel) f12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f63 : X 528347167 4015 10 := xx (sm t47 (by decide +kernel) ee) (by decide +kernel)
def t48 : X 117469191 4031 5 := transportB [(22,26),(21,25),(18,24),(16,26),(15,25),(14,16),(13,15),(12,24),(2,4),(1,3)] (by decide +kernel) f35
def t49 : X 20485 4031 3 := transportB [(14,28),(12,24),(2,4)] (by decide +kernel) f7
def t50 : X 5 4031 0 := transportB [(2,4)] (by decide +kernel) f19
abbrev n64_f (k : ℕ) (s : St) : Bool := !noptF 528347167 440451083 87896084 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev n64_L : List St := ((rootsQ 0x7ffffffffffffffffffffffffffffffffffffffff (mkInpwF 528347167 440451083 [(391999511,9),(460173339,9),(494260253,9),(494260224,7),(6656025,6),(117469191,6),(20485,4),(4456465,4),(285212689,4),(5,1)] (inpA 4031)) (fun l => reqIn 528347167 [258048,16515072,1056964608] l && okRoot 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 749456164379301985 10 l)).map (fun l => (⟨0, Nat.sub 749456164379301985 (sumC l), l⟩ : St)))
abbrev n64_I : List W := [⟨31, 0x1ffffffff4a4a4a4848484849, 0x300600c0180300600c018030480901202404809, 0x1ff3fe7fc4a4a4a4848080040, 0x300600c01803007ff3fe7fc4ecada5a4a080040, 262144, 18014398509481984, 18014398509744128⟩, ⟨126976, 0x7ffffe000000009010101212121212, 0x1c0380700e01c0380700e01c2124248490921242, 0x7e3fc6000000009010101202000010, 0x1c0380700e7e3fc60700e01cb134349682800050, 18300271532703744, 0, 18300271532703744⟩, ⟨8126464, 0x3ff800000000000000080808080808080, 0x1e03c0780f01e03c0780f01e04a4949292524a494, 0x30f800000000000000080808080800000, 0x1e03c07830f9e03c0780f01e04ac9c9a9a5a42414, 18295943279411200, 0, 18295943279411200⟩, ⟨520093696, 0x7fffffffc00000000000000002525252525252524, 0x600c0180300600c01803006009012024048090120, 0x1ff3fe7fc00000000000000002525252525242404, 0x1ff3fe7ff00600c0180300600b53727656d2c2404, 18018865292247040, 0, 18018865292247040⟩, ⟨34086914, 0x1ffc00000000003ff8004444444444040c0c, 0x48090120240480901202404840280500a0140280, 0x1edc00000000003db8000444404444000c0c, 0x48091edc24048090123db848046c4144e4100e8c, 18300340269223936, 0, 18300340269223936⟩, ⟨68173828, 0xffe000000001010000202020202, 0x48190320640c8190320640c8180d01a0340680d01, 0x6fc000000001000000002020202, 0x48190320640c816fd20640c8190c01a01426a0f03, 285873039999040, 0, 285873039999040⟩, ⟨136347656, 0xffe000007ff001ffc00000a222323030707070, 0x10020040080100200400801000200400801002004, 0xdfe000006ff001bfc00000a022323030705070, 0x100dfe400806ff201bfc80100a022723831705074, 18300341325922305, 0, 18300341325922305⟩, ⟨272695312, 0x7ff000003ff800000000000000181818181818180, 0x1202404809012024048090120500a0140280500a, 0x7ed000003f6800000000000000081018181018180, 0x7ed02404bf681202404809012048121958301d18a, 18014468302700544, 0, 18014468302700544⟩]
abbrev n64_R : List St := [254,255].map (rootM 749456164379301985 n64_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n64_e : n64_L = n64_R := by decide +kernel
abbrev n64_Y1 : List St := (n64_R.take 1).flatMap (kidsL 528347167 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 9)
def n64_h2 : (n64_Y1).all (n64_f 9) = true := by decide +kernel
def n64_h1 : (n64_R.take 1).all (n64_f 10) = true := expand_refute 528347167 440451083 87896084 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 7 (n64_R.take 1) (by decide +kernel) n64_h2
abbrev n64_Y3 : List St := (n64_R.drop 1).flatMap (kidsL 528347167 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 9)
def n64_h4 : (n64_Y3.take 24).all (n64_f 9) = true := by decide +kernel
def n64_h5 : (n64_Y3.drop 24).all (n64_f 9) = true := by decide +kernel
def n64_h3 : (n64_R.drop 1).all (n64_f 10) = true := expand_refute 528347167 440451083 87896084 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 7 (n64_R.drop 1) (by decide +kernel) (all_first n64_Y3 (n64_f 9) 24 n64_h4 n64_h5)
def n64_h0 : (n64_L).all (n64_f 10) = true := all_of_eq n64_e (all_first n64_R (n64_f 10) 1 n64_h1 n64_h3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n64_c : checkNodeS 528347167 440451083 87896084 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 749456164379301985 10 [(391999511,9),(460173339,9),(494260253,9),(494260224,7),(6656025,6),(117469191,6),(20485,4),(4456465,4),(285212689,4),(5,1)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n64_u : E 528347167 4031 10 [258048,16515072,1056964608] := prove_rootFreeF n64_c (sm f56 (by decide +kernel) (sm f40 (by decide +kernel) (sm f57 (by decide +kernel) (sm f58 (by decide +kernel) (sm f35 (by decide +kernel) (sm t48 (by decide +kernel) (sm t49 (by decide +kernel) (sm t44 (by decide +kernel) (sm f7 (by decide +kernel) (sm t50 (by decide +kernel) ee)))))))))) (rootsQ_all n64_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f64 : X 528347167 4031 10 := fin (sp 1056964608 (by decide +kernel) f63 (sp 16515072 (by decide +kernel) f62 (sp 258048 (by decide +kernel) f59 n64_u)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f65 : X 352408917 4025 8 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f66 : X 352408917 4027 8 := fin (sp 4032 (by decide +kernel) f65 (zz (sm f12 (by decide +kernel) ee) (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f67 : X 6125015 3899 9 := xx ee (by decide +kernel)
def t51 : X 5592405 4027 8 := transportB [(22,28),(20,26),(18,24)] (by decide +kernel) f66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f68 : X 6125015 4027 9 := fin (sp 2181570690 (by decide +kernel) f67 (zz (sm t51 (by decide +kernel) ee) (by decide +kernel)))
def t52 : X 20805 4031 4 := transportB [(14,28),(12,24),(8,10),(2,4)] (by decide +kernel) f36
def t53 : X 6125015 4023 9 := transportB [(16,20),(14,22),(13,19),(12,18),(8,10),(2,4)] (by decide +kernel) f68
abbrev n69_f (k : ℕ) (s : St) : Bool := !noptF 6125015 4212035 1912980 0x7fffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev n69_L : List St := ((rootsQ 0x7fffffffffffffff (mkInpwF 6125015 4212035 [(20805,5),(4457553,5),(20485,4),(4456465,4),(17,1),(192,1)] (inpA 4031)) (fun l => reqIn 6125015 [4032,258048,16515072] l && okRoot 0x7fffffffffffffff 34905131040 43630614820 9 l)).map (fun l => (⟨0, Nat.sub 43630614820 (sumC l), l⟩ : St)))
abbrev n69_I : List W := mkInpwF 6125015 4212035 [(20805,5),(4457553,5),(20485,4),(4456465,4),(17,1),(192,1)] (inpA 4031)
abbrev n69_R : List St := [126,127].map (rootM 43630614820 n69_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n69_e : n69_L = n69_R := by decide +kernel
abbrev n69_Y1 : List St := (n69_R.take 1).flatMap (kidsL 6125015 0x7fffffffffffffff 34905131040 8)
def n69_h2 : (n69_Y1).all (n69_f 8) = true := by decide +kernel
def n69_h1 : (n69_R.take 1).all (n69_f 9) = true := expand_refute 6125015 4212035 1912980 0x7fffffffffffffff 34905131040 6 (n69_R.take 1) (by decide +kernel) n69_h2
abbrev n69_Y3 : List St := (n69_R.drop 1).flatMap (kidsL 6125015 0x7fffffffffffffff 34905131040 8)
def n69_h4 : (n69_Y3.take 21).all (n69_f 8) = true := by decide +kernel
def n69_h5 : (n69_Y3.drop 21).all (n69_f 8) = true := by decide +kernel
def n69_h3 : (n69_R.drop 1).all (n69_f 9) = true := expand_refute 6125015 4212035 1912980 0x7fffffffffffffff 34905131040 6 (n69_R.drop 1) (by decide +kernel) (all_first n69_Y3 (n69_f 8) 21 n69_h4 n69_h5)
def n69_h0 : (n69_L).all (n69_f 9) = true := all_of_eq n69_e (all_first n69_R (n69_f 9) 1 n69_h1 n69_h3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n69_c : checkNodeS 6125015 4212035 1912980 0x7fffffffffffffff 34905131040 43630614820 9 [(20805,5),(4457553,5),(20485,4),(4456465,4),(17,1),(192,1)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n69_u : E 6125015 4031 9 [4032,258048,16515072] := prove_rootFreeF n69_c (sm t52 (by decide +kernel) (sm t37 (by decide +kernel) (sm t49 (by decide +kernel) (sm t44 (by decide +kernel) (sm f19 (by decide +kernel) (sm t38 (by decide +kernel) ee)))))) (rootsQ_all n69_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f69 : X 6125015 4031 9 := fin (sp 16515072 (by decide +kernel) t53 (sp 258048 (by decide +kernel) f68 (sp 4032 (by decide +kernel) f27 n69_u)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f70 : X 117469639 4031 7 := xx ee (by decide +kernel)
def t54 : X 117469632 4031 5 := transportB [(25,26),(22,25),(21,26),(18,24),(15,16),(14,16),(13,15),(7,8),(4,7),(3,8),(0,6)] (by decide +kernel) f35
abbrev n71_f (k : ℕ) (s : St) : Bool := !noptF 385971671 302007619 83964052 0xffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev n71_L : List St := ((rootsQ 0xffffffffffffffff (mkInpwF 385971671 302007619 [(117469639,8),(117469632,6),(20805,5),(285213777,5),(20485,4),(50331840,4),(285212689,4)] (inpA 4031)) (fun l => reqIn 385971671 [] l && okRoot 0xffffffffffffffff 2233928386592 2582979430625 9 l)).map (fun l => (⟨0, Nat.sub 2582979430625 (sumC l), l⟩ : St)))
abbrev n71_I : List W := mkInpwF 385971671 302007619 [(117469639,8),(117469632,6),(20805,5),(285213777,5),(20485,4),(50331840,4),(285212689,4)] (inpA 4031)
abbrev n71_R : List St := [119,123,125,126,127].map (rootM 2582979430625 n71_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n71_e : n71_L = n71_R := by decide +kernel
abbrev n71_Y1 : List St := (n71_R.take 1).flatMap (kidsL 385971671 0xffffffffffffffff 2233928386592 8)
def n71_h2 : (n71_Y1).all (n71_f 8) = true := by decide +kernel
def n71_h1 : (n71_R.take 1).all (n71_f 9) = true := expand_refute 385971671 302007619 83964052 0xffffffffffffffff 2233928386592 6 (n71_R.take 1) (by decide +kernel) n71_h2
abbrev n71_Y3 : List St := ((n71_R.drop 1).take 1).flatMap (kidsL 385971671 0xffffffffffffffff 2233928386592 8)
def n71_h4 : (n71_Y3).all (n71_f 8) = true := by decide +kernel
def n71_h3 : ((n71_R.drop 1).take 1).all (n71_f 9) = true := expand_refute 385971671 302007619 83964052 0xffffffffffffffff 2233928386592 6 ((n71_R.drop 1).take 1) (by decide +kernel) n71_h4
abbrev n71_Y5 : List St := ((n71_R.drop 2).take 1).flatMap (kidsL 385971671 0xffffffffffffffff 2233928386592 8)
def n71_h6 : (n71_Y5).all (n71_f 8) = true := by decide +kernel
def n71_h5 : ((n71_R.drop 2).take 1).all (n71_f 9) = true := expand_refute 385971671 302007619 83964052 0xffffffffffffffff 2233928386592 6 ((n71_R.drop 2).take 1) (by decide +kernel) n71_h6
abbrev n71_Y7 : List St := ((n71_R.drop 3).take 1).flatMap (kidsL 385971671 0xffffffffffffffff 2233928386592 8)
def n71_h8 : (n71_Y7).all (n71_f 8) = true := by decide +kernel
def n71_h7 : ((n71_R.drop 3).take 1).all (n71_f 9) = true := expand_refute 385971671 302007619 83964052 0xffffffffffffffff 2233928386592 6 ((n71_R.drop 3).take 1) (by decide +kernel) n71_h8
abbrev n71_Y9 : List St := (n71_R.drop 4).flatMap (kidsL 385971671 0xffffffffffffffff 2233928386592 8)
def n71_h10 : (n71_Y9).all (n71_f 8) = true := by decide +kernel
def n71_h9 : (n71_R.drop 4).all (n71_f 9) = true := expand_refute 385971671 302007619 83964052 0xffffffffffffffff 2233928386592 6 (n71_R.drop 4) (by decide +kernel) n71_h10
def n71_h0 : (n71_L).all (n71_f 9) = true := all_of_eq n71_e (all_first n71_R (n71_f 9) 1 n71_h1 (all_next n71_R (n71_f 9) 1 1 n71_h3 (all_next n71_R (n71_f 9) 2 1 n71_h5 (all_next n71_R (n71_f 9) 3 1 n71_h7 n71_h9))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n71_c : checkNodeS 385971671 302007619 83964052 0xffffffffffffffff 2233928386592 2582979430625 9 [(117469639,8),(117469632,6),(20805,5),(285213777,5),(20485,4),(50331840,4),(285212689,4)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n71_u : E 385971671 4031 9 [] := prove_rootFreeF n71_c (sm f70 (by decide +kernel) (sm t54 (by decide +kernel) (sm t52 (by decide +kernel) (sm f36 (by decide +kernel) (sm t49 (by decide +kernel) (sm t40 (by decide +kernel) (sm f7 (by decide +kernel) ee))))))) (rootsQ_all n71_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f71 : X 385971671 4031 9 := fin n71_u
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f72 : X 419430425 4031 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f73 : X 20485 4030 3 := xx ee (by decide +kernel)
def t55 : X 455 4030 4 := transportB [(8,25),(2,24),(1,6)] (by decide +kernel) f25
def t56 : X 4456465 4030 3 := transportB [(14,22),(12,18),(2,4)] (by decide +kernel) f73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f74 : X 6030807 4030 8 := xx (sm t55 (by decide +kernel) (sm t56 (by decide +kernel) ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f75 : X 117469639 4030 8 := xx (sm f25 (by decide +kernel) (sm f73 (by decide +kernel) ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f76 : X 318846163 4025 8 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f77 : X 318846163 4029 8 := fin (sp 258048 (by decide +kernel) f76 (zz (sm t41 (by decide +kernel) ee) (by decide +kernel)))
def t57 : X 285212689 4030 3 := transportB [(14,28),(12,24),(2,4)] (by decide +kernel) f73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f78 : X 426086425 4030 8 := xx (sm t57 (by decide +kernel) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f79 : X 29127 4030 6 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f80 : X 425984025 4030 6 := xx ee (by decide +kernel)
def t58 : X 318846163 4030 8 := transportB [(25,28),(13,16),(4,7),(1,10),(0,6)] (by decide +kernel) f77
def t59 : X 4981971 4030 6 := transportB [(14,22),(13,19),(12,18),(8,10),(2,4)] (by decide +kernel) f79
def t60 : X 323747859 4030 6 := transportB [(25,27),(19,21),(1,3)] (by decide +kernel) f80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f81 : X 528349151 4030 12 := xx (sm f74 (by decide +kernel) (sm f75 (by decide +kernel) (sm t58 (by decide +kernel) (sm f78 (by decide +kernel) (sm t59 (by decide +kernel) (sm f29 (by decide +kernel) (sm t60 (by decide +kernel) ee))))))) (by decide +kernel)
def t61 : X 117469639 4029 8 := transportB [(14,25),(13,26),(12,24),(2,7),(1,8),(0,6)] (by decide +kernel) f75
def t62 : X 29127 4029 6 := transportB [(25,26),(14,26),(13,25),(12,24),(2,7),(1,8),(0,6)] (by decide +kernel) f29
def t63 : X 1235 4029 4 := transportB [(10,25),(7,24),(6,10),(4,24),(1,6),(0,6)] (by decide +kernel) f25
def t64 : X 50331840 4029 3 := transportB [(14,25),(12,24),(2,7),(0,6)] (by decide +kernel) f73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f82 : X 385971671 4029 10 := xx (sm t61 (by decide +kernel) (sm f26 (by decide +kernel) (sm t41 (by decide +kernel) (sm t62 (by decide +kernel) (sm t63 (by decide +kernel) (sm t22 (by decide +kernel) (sm t64 (by decide +kernel) ee))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f83 : X 1056698302 2037 12 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f84 : X 1056698302 1533 12 := xx ee (by decide +kernel)
def t65 : X 528349151 4021 12 := transportB [(24,29),(18,23),(12,17),(6,11),(0,5)] (by decide +kernel) f83
def t66 : X 528349151 3517 12 := transportB [(24,29),(18,23),(12,17),(6,11),(0,5)] (by decide +kernel) f84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f85 : X 528349151 4029 12 := fin (sp 16515072 (by decide +kernel) t65 (sp 8726282760 (by decide +kernel) t66 (zz (sm f82 (by decide +kernel) ee) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f86 : X 494260224 4027 7 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f87 : X 117469632 4027 5 := xx ee (by decide +kernel)
def t67 : X 5591061 4027 7 := transportB [(22,28),(20,26),(18,24)] (by decide +kernel) f12
def t68 : X 6656025 4027 5 := transportB [(25,26),(22,26),(21,25),(18,24),(15,16),(14,15),(13,16),(7,8),(4,8),(3,7),(0,6)] (by decide +kernel) f87
abbrev n88_f (k : ℕ) (s : St) : Bool := !noptF 494260253 406896649 87363604 0x7fffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev n88_L : List St := ((rootsQ 0x7fffffffffffffff (mkInpwF 494260253 406896649 [(5591061,8),(352407573,8),(494260224,8),(6656025,6),(20485,4)] (inpA 4027)) (fun l => reqIn 494260253 [] l && okRoot 0x7fffffffffffffff 545392672 647112866 10 l)).map (fun l => (⟨0, Nat.sub 647112866 (sumC l), l⟩ : St)))
abbrev n88_I : List W := mkInpwF 494260253 406896649 [(5591061,8),(352407573,8),(494260224,8),(6656025,6),(20485,4)] (inpA 4027)
abbrev n88_R : List St := [63].map (rootM 647112866 n88_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n88_e : n88_L = n88_R := by decide +kernel
abbrev n88_Y1 : List St := (n88_R).flatMap (kidsL 494260253 0x7fffffffffffffff 545392672 9)
def n88_h2 : (n88_Y1.take 5).all (n88_f 9) = true := by decide +kernel
def n88_h3 : (n88_Y1.drop 5).all (n88_f 9) = true := by decide +kernel
def n88_h1 : (n88_R).all (n88_f 10) = true := expand_refute 494260253 406896649 87363604 0x7fffffffffffffff 545392672 7 (n88_R) (by decide +kernel) (all_first n88_Y1 (n88_f 9) 5 n88_h2 n88_h3)
def n88_h0 : (n88_L).all (n88_f 10) = true := all_of_eq n88_e n88_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n88_c : checkNodeS 494260253 406896649 87363604 0x7fffffffffffffff 545392672 647112866 10 [(5591061,8),(352407573,8),(494260224,8),(6656025,6),(20485,4)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n88_u : E 494260253 4027 10 [] := prove_rootFreeF n88_c (sm t67 (by decide +kernel) (sm f12 (by decide +kernel) (sm f86 (by decide +kernel) (sm t68 (by decide +kernel) (sm f21 (by decide +kernel) ee))))) (rootsQ_all n88_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f88 : X 494260253 4027 10 := fin n88_u
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f89 : X 528349151 4025 12 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f90 : X 528349151 3899 12 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f91 : X 528349151 4027 12 := fin (sp 4032 (by decide +kernel) f89 (sp 2181570690 (by decide +kernel) f90 (zz (sm f88 (by decide +kernel) ee) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f92 : X 117469191 4027 6 := xx ee (by decide +kernel)
def t69 : X 6656025 4023 6 := transportB [(22,26),(21,25),(18,24),(16,22),(15,21),(14,22),(13,21),(12,18),(2,4),(1,3)] (by decide +kernel) f92
def t70 : X 221564941 4023 6 := transportB [(31,34),(30,31),(28,34),(27,34),(26,31),(25,27),(24,26),(22,27),(21,30),(20,28),(19,26),(18,24),(15,25),(14,22),(12,19),(3,10),(2,7),(0,6)] (by decide +kernel) f51
def t71 : X 494260224 4023 6 := transportB [(33,34),(30,33),(28,30),(26,34),(24,26),(22,28),(21,26),(20,33),(18,20),(16,30),(15,16),(14,28),(12,22),(4,16),(3,28),(0,22)] (by decide +kernel) f50
def t72 : X 4456465 4023 3 := transportB [(14,22),(12,18),(2,4)] (by decide +kernel) f21
abbrev n93_f (k : ℕ) (s : St) : Bool := !noptF 494260253 406896649 87363604 0x7fffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev n93_L : List St := ((rootsQ 0x7fffffffffffffff (mkInpwF 494260253 406896649 [(5591061,8),(6656025,7),(221564941,7),(494260224,7),(4456465,4)] (inpA 4023)) (fun l => reqIn 494260253 [] l && okRoot 0x7fffffffffffffff 545392672 646854882 10 l)).map (fun l => (⟨0, Nat.sub 646854882 (sumC l), l⟩ : St)))
abbrev n93_I : List W := mkInpwF 494260253 406896649 [(5591061,8),(6656025,7),(221564941,7),(494260224,7),(4456465,4)] (inpA 4023)
abbrev n93_R : List St := [63].map (rootM 646854882 n93_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n93_e : n93_L = n93_R := by decide +kernel
abbrev n93_Y1 : List St := (n93_R).flatMap (kidsL 494260253 0x7fffffffffffffff 545392672 9)
def n93_h2 : (n93_Y1.take 2).all (n93_f 9) = true := by decide +kernel
def n93_h3 : ((n93_Y1.drop 2).take 1).all (n93_f 9) = true := by decide +kernel
def n93_h4 : ((n93_Y1.drop 3).take 2).all (n93_f 9) = true := by decide +kernel
def n93_h5 : ((n93_Y1.drop 5).take 1).all (n93_f 9) = true := by decide +kernel
def n93_h6 : ((n93_Y1.drop 6).take 1).all (n93_f 9) = true := by decide +kernel
def n93_h7 : ((n93_Y1.drop 7).take 1).all (n93_f 9) = true := by decide +kernel
def n93_h8 : ((n93_Y1.drop 8).take 4).all (n93_f 9) = true := by decide +kernel
def n93_h9 : ((n93_Y1.drop 12).take 5).all (n93_f 9) = true := by decide +kernel
def n93_h10 : ((n93_Y1.drop 17).take 4).all (n93_f 9) = true := by decide +kernel
def n93_h11 : (n93_Y1.drop 21).all (n93_f 9) = true := by decide +kernel
def n93_h1 : (n93_R).all (n93_f 10) = true := expand_refute 494260253 406896649 87363604 0x7fffffffffffffff 545392672 7 (n93_R) (by decide +kernel) (all_first n93_Y1 (n93_f 9) 2 n93_h2 (all_next n93_Y1 (n93_f 9) 2 1 n93_h3 (all_next n93_Y1 (n93_f 9) 3 2 n93_h4 (all_next n93_Y1 (n93_f 9) 5 1 n93_h5 (all_next n93_Y1 (n93_f 9) 6 1 n93_h6 (all_next n93_Y1 (n93_f 9) 7 1 n93_h7 (all_next n93_Y1 (n93_f 9) 8 4 n93_h8 (all_next n93_Y1 (n93_f 9) 12 5 n93_h9 (all_next n93_Y1 (n93_f 9) 17 4 n93_h10 n93_h11)))))))))
def n93_h0 : (n93_L).all (n93_f 10) = true := all_of_eq n93_e n93_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n93_c : checkNodeS 494260253 406896649 87363604 0x7fffffffffffffff 545392672 646854882 10 [(5591061,8),(6656025,7),(221564941,7),(494260224,7),(4456465,4)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n93_u : E 494260253 4023 10 [] := prove_rootFreeF n93_c (sm t46 (by decide +kernel) (sm t69 (by decide +kernel) (sm t70 (by decide +kernel) (sm t71 (by decide +kernel) (sm t72 (by decide +kernel) ee))))) (rootsQ_all n93_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f93 : X 494260253 4023 10 := fin n93_u
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f94 : X 1056698302 1911 12 := xx ee (by decide +kernel)
def t73 : X 1022607420 2039 10 := transportB [(24,29),(18,23),(12,17),(0,5)] (by decide +kernel) f93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f95 : X 1056698302 2039 12 := fin (sp 4032 (by decide +kernel) f83 (sp 2181570690 (by decide +kernel) f94 (zz (sm t73 (by decide +kernel) ee) (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f96 : X 460173312 4015 6 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f97 : X 323825664 4015 4 := xx ee (by decide +kernel)
def t74 : X 285212689 4015 3 := transportB [(14,28),(12,24),(2,4)] (by decide +kernel) f21
def t75 : X 187478016 4015 4 := transportB [(27,28),(21,22),(16,21),(15,16),(13,19),(12,18)] (by decide +kernel) f97
abbrev n98_f (k : ℕ) (s : St) : Bool := !noptF 460173339 440434699 19738640 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev n98_L : List St := ((rootsQ 0xffffffffffffffff (mkInpwF 460173339 440434699 [(460173312,7),(285212689,4),(187478016,5),(323825664,5)] (inpA 4015)) (fun l => reqIn 460173339 [] l && okRoot 0xffffffffffffffff 8521760 9587042 9 l)).map (fun l => (⟨0, Nat.sub 9587042 (sumC l), l⟩ : St)))
abbrev n98_I : List W := mkInpwF 460173339 440434699 [(460173312,7),(285212689,4),(187478016,5),(323825664,5)] (inpA 4015)
abbrev n98_R : List St := [63].map (rootM 9587042 n98_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n98_e : n98_L = n98_R := by decide +kernel
abbrev n98_Y1 : List St := (n98_R).flatMap (kidsL 460173339 0xffffffffffffffff 8521760 8)
def n98_h2 : (n98_Y1.take 6).all (n98_f 8) = true := by decide +kernel
def n98_h3 : ((n98_Y1.drop 6).take 1).all (n98_f 8) = true := by decide +kernel
def n98_h4 : ((n98_Y1.drop 7).take 3).all (n98_f 8) = true := by decide +kernel
def n98_h5 : ((n98_Y1.drop 10).take 3).all (n98_f 8) = true := by decide +kernel
def n98_h6 : ((n98_Y1.drop 13).take 21).all (n98_f 8) = true := by decide +kernel
def n98_h7 : (n98_Y1.drop 34).all (n98_f 8) = true := by decide +kernel
def n98_h1 : (n98_R).all (n98_f 9) = true := expand_refute 460173339 440434699 19738640 0xffffffffffffffff 8521760 6 (n98_R) (by decide +kernel) (all_first n98_Y1 (n98_f 8) 6 n98_h2 (all_next n98_Y1 (n98_f 8) 6 1 n98_h3 (all_next n98_Y1 (n98_f 8) 7 3 n98_h4 (all_next n98_Y1 (n98_f 8) 10 3 n98_h5 (all_next n98_Y1 (n98_f 8) 13 21 n98_h6 n98_h7)))))
def n98_h0 : (n98_L).all (n98_f 9) = true := all_of_eq n98_e n98_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n98_c : checkNodeS 460173339 440434699 19738640 0xffffffffffffffff 8521760 9587042 9 [(460173312,7),(285212689,4),(187478016,5),(323825664,5)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n98_u : E 460173339 4015 9 [] := prove_rootFreeF n98_c (sm f96 (by decide +kernel) (sm t74 (by decide +kernel) (sm t75 (by decide +kernel) (sm f97 (by decide +kernel) ee)))) (rootsQ_all n98_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f98 : X 460173339 4015 9 := fin n98_u
def t76 : X 117469191 4015 5 := transportB [(14,25),(13,26),(12,24),(7,8),(2,8),(1,7),(0,6)] (by decide +kernel) f87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f99 : X 255651855 4015 8 := xx (sm t76 (by decide +kernel) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f100 : X 18538823697 3999 3 := xx ee (by decide +kernel)
def t77 : X 117469184 4015 3 := transportB [(30,34),(26,34),(25,30),(24,26),(14,28),(12,25),(4,13),(0,25)] (by decide +kernel) f100
def t78 : X 352407552 4015 3 := transportB [(30,34),(28,30),(26,34),(24,26),(16,30),(14,16),(12,28),(4,16),(0,28)] (by decide +kernel) f100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f101 : X 528347136 4015 8 := xx (sm f96 (by decide +kernel) (sm t77 (by decide +kernel) (sm t78 (by decide +kernel) ee))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f102 : X 255651840 4027 6 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f103 : X 391999488 4015 6 := xx ee (by decide +kernel)
def t79 : X 486658077 4015 8 := transportB [(24,26),(16,24),(15,27),(14,28),(12,24),(10,15),(8,27),(6,27),(4,16),(3,6),(2,4),(0,28)] (by decide +kernel) f66
def t80 : X 255651840 4015 6 := transportB [(19,20),(15,27),(14,25),(13,26),(12,24)] (by decide +kernel) f102
def t81 : X 494260224 4015 6 := transportB [(30,31),(28,34),(27,31),(26,30),(24,27),(21,27),(20,21),(19,20),(18,26),(16,27),(15,16),(14,22),(12,28),(10,15),(7,21),(6,27),(4,16),(1,22),(0,28)] (by decide +kernel) f49
abbrev n104_f (k : ℕ) (s : St) : Bool := !noptF 528347167 440451083 87896084 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev n104_L : List St := ((rootsQ 0x7ffffffffffffffffffffffffffffffffffffffff (mkInpwF 528347167 440451083 [(460173339,10),(486658077,9),(352407573,8),(255651855,9),(528347136,9),(255651840,7),(391999488,7),(494260224,7),(117469191,6),(285212689,4)] (inpA 4015)) (fun l => reqIn 528347167 [] l && okRoot 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 713136958817843361 11 l)).map (fun l => (⟨0, Nat.sub 713136958817843361 (sumC l), l⟩ : St)))
abbrev n104_I : List W := [⟨31, 0x1ffffffff4a4a4a4848484849, 0x300600c0180300600c018030480901202404809, 0x1ff3fe7fc4a4a4a4848080040, 0x300600c01803007ff3fe7fc4ecada5a4a080040, 4467856506880, 0, 4467856506880⟩, ⟨126976, 0x7ffffe000000009010101212121212, 0x1c0380700e01c0380700e01c2124248490921242, 0x7e3fc6000000009010101202000010, 0x1c0380700e7e3fc60700e01cb134349682800050, 18014398509481984, 0, 18014398509481984⟩, ⟨8126464, 0x3ff800000000000000080808080808080, 0x1e03c0780f01e03c0780f01e04a4949292524a494, 0x30f800000000000000080808080800000, 0x1e03c07830f9e03c0780f01e04ac9c9a9a5a42414, 18295873486196800, 0, 18295873486196800⟩, ⟨34086914, 0x1ffc00000000003ff8004444444444040c0c, 0x48090120240480901202404840280500a0140280, 0x1edc00000000003db8000444404444000c0c, 0x48091edc24048090123db848046c4144e4100e8c, 18018796555997248, 0, 18018796555997248⟩, ⟨68173828, 0xffe000000001010000202020202, 0x48190320640c8190320640c8180d01a0340680d01, 0x6fc000000001000000002020202, 0x48190320640c816fd20640c8190c01a01426a0f03, 18014398509481985, 0, 18014398509481985⟩, ⟨136347656, 0xffe000007ff001ffc00000a222323030707070, 0x10020040080100200400801000200400801002004, 0xdfe000006ff001bfc00000a022323030705070, 0x100dfe400806ff201bfc80100a022723831705074, 18295942205673472, 0, 18295942205673472⟩, ⟨272695312, 0x7ff000003ff800000000000000181818181818180, 0x1202404809012024048090120500a0140280500a, 0x7ed000003f6800000000000000081018181018180, 0x7ed02404bf681202404809012048121958301d18a, 281476050714624, 0, 281476050714624⟩]
abbrev n104_R : List St := [127].map (rootM 713136958817843361 n104_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n104_e : n104_L = n104_R := by decide +kernel
abbrev n104_Y1 : List St := (n104_R).flatMap (kidsL 528347167 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n104_h2 : (n104_Y1.take 1).all (n104_f 10) = true := by decide +kernel
def n104_h3 : ((n104_Y1.drop 1).take 1).all (n104_f 10) = true := by decide +kernel
abbrev n104_Y4 : List St := ((n104_Y1.drop 2).take 1).flatMap (kidsL 528347167 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 9)
def n104_h5 : (n104_Y4.take 11).all (n104_f 9) = true := by decide +kernel
def n104_h6 : (n104_Y4.drop 11).all (n104_f 9) = true := by decide +kernel
def n104_h4 : ((n104_Y1.drop 2).take 1).all (n104_f 10) = true := expand_refute 528347167 440451083 87896084 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 7 ((n104_Y1.drop 2).take 1) (by decide +kernel) (all_first n104_Y4 (n104_f 9) 11 n104_h5 n104_h6)
def n104_h7 : ((n104_Y1.drop 3).take 1).all (n104_f 10) = true := by decide +kernel
abbrev n104_Y8 : List St := ((n104_Y1.drop 4).take 1).flatMap (kidsL 528347167 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 9)
def n104_h9 : (n104_Y8.take 5).all (n104_f 9) = true := by decide +kernel
def n104_h10 : ((n104_Y8.drop 5).take 2).all (n104_f 9) = true := by decide +kernel
def n104_h11 : ((n104_Y8.drop 7).take 1).all (n104_f 9) = true := by decide +kernel
def n104_h12 : (n104_Y8.drop 8).all (n104_f 9) = true := by decide +kernel
def n104_h8 : ((n104_Y1.drop 4).take 1).all (n104_f 10) = true := expand_refute 528347167 440451083 87896084 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 7 ((n104_Y1.drop 4).take 1) (by decide +kernel) (all_first n104_Y8 (n104_f 9) 5 n104_h9 (all_next n104_Y8 (n104_f 9) 5 2 n104_h10 (all_next n104_Y8 (n104_f 9) 7 1 n104_h11 n104_h12)))
def n104_h13 : ((n104_Y1.drop 5).take 1).all (n104_f 10) = true := by decide +kernel
def n104_h14 : ((n104_Y1.drop 6).take 1).all (n104_f 10) = true := by decide +kernel
def n104_h15 : ((n104_Y1.drop 7).take 2).all (n104_f 10) = true := by decide +kernel
def n104_h16 : ((n104_Y1.drop 9).take 1).all (n104_f 10) = true := by decide +kernel
def n104_h17 : ((n104_Y1.drop 10).take 1).all (n104_f 10) = true := by decide +kernel
def n104_h18 : ((n104_Y1.drop 11).take 2).all (n104_f 10) = true := by decide +kernel
abbrev n104_Y19 : List St := ((n104_Y1.drop 13).take 1).flatMap (kidsL 528347167 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 9)
def n104_h20 : (n104_Y19.take 3).all (n104_f 9) = true := by decide +kernel
def n104_h21 : ((n104_Y19.drop 3).take 5).all (n104_f 9) = true := by decide +kernel
def n104_h22 : ((n104_Y19.drop 8).take 4).all (n104_f 9) = true := by decide +kernel
def n104_h23 : (n104_Y19.drop 12).all (n104_f 9) = true := by decide +kernel
def n104_h19 : ((n104_Y1.drop 13).take 1).all (n104_f 10) = true := expand_refute 528347167 440451083 87896084 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 7 ((n104_Y1.drop 13).take 1) (by decide +kernel) (all_first n104_Y19 (n104_f 9) 3 n104_h20 (all_next n104_Y19 (n104_f 9) 3 5 n104_h21 (all_next n104_Y19 (n104_f 9) 8 4 n104_h22 n104_h23)))
def n104_h24 : (n104_Y1.drop 14).all (n104_f 10) = true := by decide +kernel
def n104_h1 : (n104_R).all (n104_f 11) = true := expand_refute 528347167 440451083 87896084 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 (n104_R) (by decide +kernel) (all_first n104_Y1 (n104_f 10) 1 n104_h2 (all_next n104_Y1 (n104_f 10) 1 1 n104_h3 (all_next n104_Y1 (n104_f 10) 2 1 n104_h4 (all_next n104_Y1 (n104_f 10) 3 1 n104_h7 (all_next n104_Y1 (n104_f 10) 4 1 n104_h8 (all_next n104_Y1 (n104_f 10) 5 1 n104_h13 (all_next n104_Y1 (n104_f 10) 6 1 n104_h14 (all_next n104_Y1 (n104_f 10) 7 2 n104_h15 (all_next n104_Y1 (n104_f 10) 9 1 n104_h16 (all_next n104_Y1 (n104_f 10) 10 1 n104_h17 (all_next n104_Y1 (n104_f 10) 11 2 n104_h18 (all_next n104_Y1 (n104_f 10) 13 1 n104_h19 n104_h24))))))))))))
def n104_h0 : (n104_L).all (n104_f 11) = true := all_of_eq n104_e n104_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n104_c : checkNodeS 528347167 440451083 87896084 0x7ffffffffffffffffffffffffffffffffffffffff 585610922974906400 713136958817843361 11 [(460173339,10),(486658077,9),(352407573,8),(255651855,9),(528347136,9),(255651840,7),(391999488,7),(494260224,7),(117469191,6),(285212689,4)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n104_u : E 528347167 4015 11 [] := prove_rootFreeF n104_c (sm f98 (by decide +kernel) (sm t79 (by decide +kernel) (sm t47 (by decide +kernel) (sm f99 (by decide +kernel) (sm f101 (by decide +kernel) (sm t80 (by decide +kernel) (sm f103 (by decide +kernel) (sm t81 (by decide +kernel) (sm t76 (by decide +kernel) (sm t74 (by decide +kernel) ee)))))))))) (rootsQ_all n104_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f104 : X 528347167 4015 11 := fin n104_u
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f105 : X 528349151 4013 12 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f106 : X 528349151 4015 12 := fin (sp 4032 (by decide +kernel) f105 (zz (sm f104 (by decide +kernel) ee) (by decide +kernel)))
def t82 : X 184550080 4031 4 := transportB [(25,28),(7,9),(4,7),(3,9),(0,6)] (by decide +kernel) f72
def t83 : X 318768320 4031 4 := transportB [(27,28),(25,27),(7,10),(4,7),(3,10),(0,6)] (by decide +kernel) f72
def t84 : X 528349151 4023 12 := transportB [(24,29),(18,23),(12,17),(6,11),(0,5)] (by decide +kernel) f95
abbrev n107_f (k : ℕ) (s : St) : Bool := !noptF 528349151 440452939 87896212 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 k s.ls s.pz s.ws
abbrev n107_L : List St := ((rootsQ 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff (mkInpwF 528349151 440452939 [(460175067,11),(528347167,11),(6125015,10),(385971671,10),(7190235,9),(391999511,9),(460064475,9),(460175040,9),(494260253,9),(117469639,8),(460173312,7),(494260224,7),(6656025,6),(117469632,6),(50331843,5),(184550080,5),(285213777,5),(318768320,5),(419430425,5),(20485,4),(4456465,4)] (inpA 4031)) (fun l => reqIn 528349151 [63,4032,258048,16515072,1056964608] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 0x28a279e79e79a69659238e38e38a2861 12 l)).map (fun l => (⟨0, Nat.sub 0x28a279e79e79a69659238e38e38a2861 (sumC l), l⟩ : St)))
abbrev n107_I : List W := [⟨31, 0xfffffffff0088884444422221, 0x30030030030030030030030030030030030033003003003003003, 0xffcffcffc0088884444420220, 0x3003003003003003003003003003ffcffcffc308b887447421222, 0x40040040041000040000000000, 0, 0x40040040041000040000000000⟩, ⟨1984, 0xffffffffffff00000000033111188888c4446, 0x40040040040040040040040040040040040044004004004004004, 0xffbffbffbffb00000000033111188888c0442, 0x4004004004004004ffbffbffbffb004004004731511c88c8c0442, 0x1041000000001041001000040000040, 0, 0x1041000000001041001000040000040⟩, ⟨126976, 0xffffff0000000000000000000000022201110008880, 0x380380380380380380380380380380380380388038038038038038, 0xfc7fc70000000000000000000000002201100000880, 0x38038038038fc7fc7038038038038038038038801a2391280308b8, 0x1001041041000000000001000000000, 0, 0x1001041041000000000001000000000⟩, ⟨8126464, 0xfff0000000000000000000000000004400020001100008, 0x3c03c03c03c03c03c03c03c03c03c03c03c03c003c03c03c03c03c0, 0xc3f0000000000000000000000000004400020001000008, 0x3c03c03c0c3f3c03c03c03c03c03c03c03c03c047c03e03c12c03c8, 0x41041041040000040000000040000, 0, 0x41041041040000040000000040000⟩, ⟨520093696, 0xfffffffff0000000000000000000000000000008844442222211110, 0xc00c00c00c00c00c00c00c00c00c00c00c00c000c00c00c00c00c00, 0x3ff3ff3ff0000000000000000000000000000008044042222211110, 0x3ff3ff3ffc00c00c00c00c00c00c00c00c00c008444842e22e11d10, 0x1040000000001000000000001001000, 0, 0x1040000000001000000000001001000⟩, ⟨34087042, 0xfff000000000000000000000000fff0000048802240012200, 0x940940940940940940940940940940940940944094094094094094, 0xf6b000000000000000000000000f6b0000048802240002200, 0x94094f6b094094094094094094094094f6b09440dc8962d4086294, 0x1041001000001040001000000000000, 0, 0x1041001000001040001000000000000⟩, ⟨68174084, 0xfff000000fff000000000000003000118000cc00, 0x9019019019019019019019019019019019019011901901901901901, 0x6fe0000006fe000000000000003000008000c400, 0x9019019019019016fe9019016fe901901901901193190088190d501, 0x1001041041001001000041001000001, 0, 0x1001041041001001000041001000001⟩, ⟨136348168, 0xfff000000fff000000fff000000fff000000000778003cc011e0, 0x2002002002002002002002002002002002002000200200200200200, 0xdff000000dff000000dff000000dff000000000758003cc011e0, 0x200dff200200dff200200dff200200dff200200020758023ce013e0, 0x1040041001040000040000040041000, 0, 0x1040041001040000040000040041000⟩, ⟨272696336, 0xfff000000fff000000fff000000000000000000ee0007000338001c, 0x220220220220220220220220220220220220222022022022022022, 0xfdd000000fdd000000fdd000000000000000000ce0005000138001c, 0xfdd022022fdd022022fdd022022022022022022ce220520213a203e, 0x40000041040000040000000000000, 0, 0x40000041040000040000000000000⟩]
abbrev n107_R : List St := [511].map (rootM 0x28a279e79e79a69659238e38e38a2861 n107_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n107_e : n107_L = n107_R := by decide +kernel
abbrev n107_Y1 : List St := (n107_R).flatMap (kidsL 528349151 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 11)
def n107_h2 : (n107_Y1.take 1).all (n107_f 11) = true := by decide +kernel
def n107_h3 : ((n107_Y1.drop 1).take 1).all (n107_f 11) = true := by decide +kernel
def n107_h4 : ((n107_Y1.drop 2).take 1).all (n107_f 11) = true := by decide +kernel
def n107_h5 : ((n107_Y1.drop 3).take 1).all (n107_f 11) = true := by decide +kernel
def n107_h6 : ((n107_Y1.drop 4).take 2).all (n107_f 11) = true := by decide +kernel
abbrev n107_Y7 : List St := ((n107_Y1.drop 6).take 1).flatMap (kidsL 528349151 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 10)
def n107_h8 : (n107_Y7.take 7).all (n107_f 10) = true := by decide +kernel
def n107_h9 : ((n107_Y7.drop 7).take 1).all (n107_f 10) = true := by decide +kernel
def n107_h10 : ((n107_Y7.drop 8).take 7).all (n107_f 10) = true := by decide +kernel
def n107_h11 : ((n107_Y7.drop 15).take 1).all (n107_f 10) = true := by decide +kernel
def n107_h12 : (n107_Y7.drop 16).all (n107_f 10) = true := by decide +kernel
def n107_h7 : ((n107_Y1.drop 6).take 1).all (n107_f 11) = true := expand_refute 528349151 440452939 87896212 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 8 ((n107_Y1.drop 6).take 1) (by decide +kernel) (all_first n107_Y7 (n107_f 10) 7 n107_h8 (all_next n107_Y7 (n107_f 10) 7 1 n107_h9 (all_next n107_Y7 (n107_f 10) 8 7 n107_h10 (all_next n107_Y7 (n107_f 10) 15 1 n107_h11 n107_h12))))
abbrev n107_Y13 : List St := ((n107_Y1.drop 7).take 1).flatMap (kidsL 528349151 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 10)
def n107_h14 : (n107_Y13.take 10).all (n107_f 10) = true := by decide +kernel
def n107_h15 : ((n107_Y13.drop 10).take 8).all (n107_f 10) = true := by decide +kernel
def n107_h16 : (n107_Y13.drop 18).all (n107_f 10) = true := by decide +kernel
def n107_h13 : ((n107_Y1.drop 7).take 1).all (n107_f 11) = true := expand_refute 528349151 440452939 87896212 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 8 ((n107_Y1.drop 7).take 1) (by decide +kernel) (all_first n107_Y13 (n107_f 10) 10 n107_h14 (all_next n107_Y13 (n107_f 10) 10 8 n107_h15 n107_h16))
abbrev n107_Y17 : List St := ((n107_Y1.drop 8).take 1).flatMap (kidsL 528349151 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 10)
def n107_h18 : (n107_Y17.take 9).all (n107_f 10) = true := by decide +kernel
def n107_h19 : ((n107_Y17.drop 9).take 8).all (n107_f 10) = true := by decide +kernel
def n107_h20 : (n107_Y17.drop 17).all (n107_f 10) = true := by decide +kernel
def n107_h17 : ((n107_Y1.drop 8).take 1).all (n107_f 11) = true := expand_refute 528349151 440452939 87896212 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 8 ((n107_Y1.drop 8).take 1) (by decide +kernel) (all_first n107_Y17 (n107_f 10) 9 n107_h18 (all_next n107_Y17 (n107_f 10) 9 8 n107_h19 n107_h20))
def n107_h21 : ((n107_Y1.drop 9).take 1).all (n107_f 11) = true := by decide +kernel
def n107_h22 : ((n107_Y1.drop 10).take 1).all (n107_f 11) = true := by decide +kernel
def n107_h23 : ((n107_Y1.drop 11).take 1).all (n107_f 11) = true := by decide +kernel
def n107_h24 : ((n107_Y1.drop 12).take 2).all (n107_f 11) = true := by decide +kernel
abbrev n107_Y25 : List St := ((n107_Y1.drop 14).take 1).flatMap (kidsL 528349151 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 10)
def n107_h26 : (n107_Y25.take 15).all (n107_f 10) = true := by decide +kernel
def n107_h27 : (n107_Y25.drop 15).all (n107_f 10) = true := by decide +kernel
def n107_h25 : ((n107_Y1.drop 14).take 1).all (n107_f 11) = true := expand_refute 528349151 440452939 87896212 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 8 ((n107_Y1.drop 14).take 1) (by decide +kernel) (all_first n107_Y25 (n107_f 10) 15 n107_h26 n107_h27)
abbrev n107_Y28 : List St := ((n107_Y1.drop 15).take 1).flatMap (kidsL 528349151 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 10)
def n107_h29 : (n107_Y28.take 8).all (n107_f 10) = true := by decide +kernel
def n107_h30 : ((n107_Y28.drop 8).take 10).all (n107_f 10) = true := by decide +kernel
def n107_h31 : (n107_Y28.drop 18).all (n107_f 10) = true := by decide +kernel
def n107_h28 : ((n107_Y1.drop 15).take 1).all (n107_f 11) = true := expand_refute 528349151 440452939 87896212 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 8 ((n107_Y1.drop 15).take 1) (by decide +kernel) (all_first n107_Y28 (n107_f 10) 8 n107_h29 (all_next n107_Y28 (n107_f 10) 8 10 n107_h30 n107_h31))
abbrev n107_Y32 : List St := ((n107_Y1.drop 16).take 1).flatMap (kidsL 528349151 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 10)
def n107_h33 : (n107_Y32.take 7).all (n107_f 10) = true := by decide +kernel
def n107_h34 : ((n107_Y32.drop 7).take 12).all (n107_f 10) = true := by decide +kernel
def n107_h35 : (n107_Y32.drop 19).all (n107_f 10) = true := by decide +kernel
def n107_h32 : ((n107_Y1.drop 16).take 1).all (n107_f 11) = true := expand_refute 528349151 440452939 87896212 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 8 ((n107_Y1.drop 16).take 1) (by decide +kernel) (all_first n107_Y32 (n107_f 10) 7 n107_h33 (all_next n107_Y32 (n107_f 10) 7 12 n107_h34 n107_h35))
abbrev n107_Y36 : List St := ((n107_Y1.drop 17).take 1).flatMap (kidsL 528349151 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 10)
def n107_h37 : (n107_Y36.take 9).all (n107_f 10) = true := by decide +kernel
def n107_h38 : ((n107_Y36.drop 9).take 10).all (n107_f 10) = true := by decide +kernel
def n107_h39 : (n107_Y36.drop 19).all (n107_f 10) = true := by decide +kernel
def n107_h36 : ((n107_Y1.drop 17).take 1).all (n107_f 11) = true := expand_refute 528349151 440452939 87896212 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 8 ((n107_Y1.drop 17).take 1) (by decide +kernel) (all_first n107_Y36 (n107_f 10) 9 n107_h37 (all_next n107_Y36 (n107_f 10) 9 10 n107_h38 n107_h39))
def n107_h40 : ((n107_Y1.drop 18).take 1).all (n107_f 11) = true := by decide +kernel
def n107_h41 : ((n107_Y1.drop 19).take 1).all (n107_f 11) = true := by decide +kernel
def n107_h42 : ((n107_Y1.drop 20).take 2).all (n107_f 11) = true := by decide +kernel
abbrev n107_Y43 : List St := ((n107_Y1.drop 22).take 1).flatMap (kidsL 528349151 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 10)
def n107_h44 : (n107_Y43.take 9).all (n107_f 10) = true := by decide +kernel
def n107_h45 : ((n107_Y43.drop 9).take 4).all (n107_f 10) = true := by decide +kernel
def n107_h46 : ((n107_Y43.drop 13).take 5).all (n107_f 10) = true := by decide +kernel
def n107_h47 : (n107_Y43.drop 18).all (n107_f 10) = true := by decide +kernel
def n107_h43 : ((n107_Y1.drop 22).take 1).all (n107_f 11) = true := expand_refute 528349151 440452939 87896212 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 8 ((n107_Y1.drop 22).take 1) (by decide +kernel) (all_first n107_Y43 (n107_f 10) 9 n107_h44 (all_next n107_Y43 (n107_f 10) 9 4 n107_h45 (all_next n107_Y43 (n107_f 10) 13 5 n107_h46 n107_h47)))
abbrev n107_Y48 : List St := ((n107_Y1.drop 23).take 1).flatMap (kidsL 528349151 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 10)
def n107_h49 : (n107_Y48.take 17).all (n107_f 10) = true := by decide +kernel
def n107_h50 : (n107_Y48.drop 17).all (n107_f 10) = true := by decide +kernel
def n107_h48 : ((n107_Y1.drop 23).take 1).all (n107_f 11) = true := expand_refute 528349151 440452939 87896212 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 8 ((n107_Y1.drop 23).take 1) (by decide +kernel) (all_first n107_Y48 (n107_f 10) 17 n107_h49 n107_h50)
abbrev n107_Y51 : List St := ((n107_Y1.drop 24).take 1).flatMap (kidsL 528349151 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 10)
def n107_h52 : (n107_Y51.take 11).all (n107_f 10) = true := by decide +kernel
def n107_h53 : ((n107_Y51.drop 11).take 7).all (n107_f 10) = true := by decide +kernel
def n107_h54 : (n107_Y51.drop 18).all (n107_f 10) = true := by decide +kernel
def n107_h51 : ((n107_Y1.drop 24).take 1).all (n107_f 11) = true := expand_refute 528349151 440452939 87896212 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 8 ((n107_Y1.drop 24).take 1) (by decide +kernel) (all_first n107_Y51 (n107_f 10) 11 n107_h52 (all_next n107_Y51 (n107_f 10) 11 7 n107_h53 n107_h54))
def n107_h55 : ((n107_Y1.drop 25).take 1).all (n107_f 11) = true := by decide +kernel
def n107_h56 : ((n107_Y1.drop 26).take 2).all (n107_f 11) = true := by decide +kernel
def n107_h57 : ((n107_Y1.drop 28).take 2).all (n107_f 11) = true := by decide +kernel
abbrev n107_Y58 : List St := ((n107_Y1.drop 30).take 1).flatMap (kidsL 528349151 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 10)
def n107_h59 : (n107_Y58.take 8).all (n107_f 10) = true := by decide +kernel
def n107_h60 : ((n107_Y58.drop 8).take 8).all (n107_f 10) = true := by decide +kernel
def n107_h61 : ((n107_Y58.drop 16).take 1).all (n107_f 10) = true := by decide +kernel
def n107_h62 : ((n107_Y58.drop 17).take 1).all (n107_f 10) = true := by decide +kernel
def n107_h63 : (n107_Y58.drop 18).all (n107_f 10) = true := by decide +kernel
def n107_h58 : ((n107_Y1.drop 30).take 1).all (n107_f 11) = true := expand_refute 528349151 440452939 87896212 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 8 ((n107_Y1.drop 30).take 1) (by decide +kernel) (all_first n107_Y58 (n107_f 10) 8 n107_h59 (all_next n107_Y58 (n107_f 10) 8 8 n107_h60 (all_next n107_Y58 (n107_f 10) 16 1 n107_h61 (all_next n107_Y58 (n107_f 10) 17 1 n107_h62 n107_h63))))
abbrev n107_Y64 : List St := ((n107_Y1.drop 31).take 1).flatMap (kidsL 528349151 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 10)
def n107_h65 : (n107_Y64.take 10).all (n107_f 10) = true := by decide +kernel
def n107_h66 : ((n107_Y64.drop 10).take 6).all (n107_f 10) = true := by decide +kernel
def n107_h67 : ((n107_Y64.drop 16).take 5).all (n107_f 10) = true := by decide +kernel
def n107_h68 : (n107_Y64.drop 21).all (n107_f 10) = true := by decide +kernel
def n107_h64 : ((n107_Y1.drop 31).take 1).all (n107_f 11) = true := expand_refute 528349151 440452939 87896212 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 8 ((n107_Y1.drop 31).take 1) (by decide +kernel) (all_first n107_Y64 (n107_f 10) 10 n107_h65 (all_next n107_Y64 (n107_f 10) 10 6 n107_h66 (all_next n107_Y64 (n107_f 10) 16 5 n107_h67 n107_h68)))
abbrev n107_Y69 : List St := ((n107_Y1.drop 32).take 1).flatMap (kidsL 528349151 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 10)
def n107_h70 : (n107_Y69.take 6).all (n107_f 10) = true := by decide +kernel
def n107_h71 : ((n107_Y69.drop 6).take 3).all (n107_f 10) = true := by decide +kernel
def n107_h72 : ((n107_Y69.drop 9).take 4).all (n107_f 10) = true := by decide +kernel
def n107_h73 : ((n107_Y69.drop 13).take 1).all (n107_f 10) = true := by decide +kernel
def n107_h74 : ((n107_Y69.drop 14).take 4).all (n107_f 10) = true := by decide +kernel
def n107_h75 : ((n107_Y69.drop 18).take 8).all (n107_f 10) = true := by decide +kernel
def n107_h76 : ((n107_Y69.drop 26).take 7).all (n107_f 10) = true := by decide +kernel
def n107_h77 : (n107_Y69.drop 33).all (n107_f 10) = true := by decide +kernel
def n107_h69 : ((n107_Y1.drop 32).take 1).all (n107_f 11) = true := expand_refute 528349151 440452939 87896212 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 8 ((n107_Y1.drop 32).take 1) (by decide +kernel) (all_first n107_Y69 (n107_f 10) 6 n107_h70 (all_next n107_Y69 (n107_f 10) 6 3 n107_h71 (all_next n107_Y69 (n107_f 10) 9 4 n107_h72 (all_next n107_Y69 (n107_f 10) 13 1 n107_h73 (all_next n107_Y69 (n107_f 10) 14 4 n107_h74 (all_next n107_Y69 (n107_f 10) 18 8 n107_h75 (all_next n107_Y69 (n107_f 10) 26 7 n107_h76 n107_h77)))))))
def n107_h78 : ((n107_Y1.drop 33).take 1).all (n107_f 11) = true := by decide +kernel
def n107_h79 : ((n107_Y1.drop 34).take 3).all (n107_f 11) = true := by decide +kernel
def n107_h80 : ((n107_Y1.drop 37).take 2).all (n107_f 11) = true := by decide +kernel
abbrev n107_Y81 : List St := ((n107_Y1.drop 39).take 1).flatMap (kidsL 528349151 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 10)
def n107_h82 : (n107_Y81.take 16).all (n107_f 10) = true := by decide +kernel
def n107_h83 : (n107_Y81.drop 16).all (n107_f 10) = true := by decide +kernel
def n107_h81 : ((n107_Y1.drop 39).take 1).all (n107_f 11) = true := expand_refute 528349151 440452939 87896212 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 8 ((n107_Y1.drop 39).take 1) (by decide +kernel) (all_first n107_Y81 (n107_f 10) 16 n107_h82 n107_h83)
def n107_h84 : ((n107_Y1.drop 40).take 4).all (n107_f 11) = true := by decide +kernel
def n107_h85 : (n107_Y1.drop 44).all (n107_f 11) = true := by decide +kernel
def n107_h1 : (n107_R).all (n107_f 12) = true := expand_refute 528349151 440452939 87896212 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 9 (n107_R) (by decide +kernel) (all_first n107_Y1 (n107_f 11) 1 n107_h2 (all_next n107_Y1 (n107_f 11) 1 1 n107_h3 (all_next n107_Y1 (n107_f 11) 2 1 n107_h4 (all_next n107_Y1 (n107_f 11) 3 1 n107_h5 (all_next n107_Y1 (n107_f 11) 4 2 n107_h6 (all_next n107_Y1 (n107_f 11) 6 1 n107_h7 (all_next n107_Y1 (n107_f 11) 7 1 n107_h13 (all_next n107_Y1 (n107_f 11) 8 1 n107_h17 (all_next n107_Y1 (n107_f 11) 9 1 n107_h21 (all_next n107_Y1 (n107_f 11) 10 1 n107_h22 (all_next n107_Y1 (n107_f 11) 11 1 n107_h23 (all_next n107_Y1 (n107_f 11) 12 2 n107_h24 (all_next n107_Y1 (n107_f 11) 14 1 n107_h25 (all_next n107_Y1 (n107_f 11) 15 1 n107_h28 (all_next n107_Y1 (n107_f 11) 16 1 n107_h32 (all_next n107_Y1 (n107_f 11) 17 1 n107_h36 (all_next n107_Y1 (n107_f 11) 18 1 n107_h40 (all_next n107_Y1 (n107_f 11) 19 1 n107_h41 (all_next n107_Y1 (n107_f 11) 20 2 n107_h42 (all_next n107_Y1 (n107_f 11) 22 1 n107_h43 (all_next n107_Y1 (n107_f 11) 23 1 n107_h48 (all_next n107_Y1 (n107_f 11) 24 1 n107_h51 (all_next n107_Y1 (n107_f 11) 25 1 n107_h55 (all_next n107_Y1 (n107_f 11) 26 2 n107_h56 (all_next n107_Y1 (n107_f 11) 28 2 n107_h57 (all_next n107_Y1 (n107_f 11) 30 1 n107_h58 (all_next n107_Y1 (n107_f 11) 31 1 n107_h64 (all_next n107_Y1 (n107_f 11) 32 1 n107_h69 (all_next n107_Y1 (n107_f 11) 33 1 n107_h78 (all_next n107_Y1 (n107_f 11) 34 3 n107_h79 (all_next n107_Y1 (n107_f 11) 37 2 n107_h80 (all_next n107_Y1 (n107_f 11) 39 1 n107_h81 (all_next n107_Y1 (n107_f 11) 40 4 n107_h84 n107_h85)))))))))))))))))))))))))))))))))
def n107_h0 : (n107_L).all (n107_f 12) = true := all_of_eq n107_e n107_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n107_c : checkNodeS 528349151 440452939 87896212 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 0x28a279e79e79a69659238e38e38a2861 12 [(460175067,11),(528347167,11),(6125015,10),(385971671,10),(7190235,9),(391999511,9),(460064475,9),(460175040,9),(494260253,9),(117469639,8),(460173312,7),(494260224,7),(6656025,6),(117469632,6),(50331843,5),(184550080,5),(285213777,5),(318768320,5),(419430425,5),(20485,4),(4456465,4)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n107_u : E 528349151 4031 12 [63,4032,258048,16515072,1056964608] := prove_rootFreeF n107_c (sm f55 (by decide +kernel) (sm f64 (by decide +kernel) (sm f69 (by decide +kernel) (sm f71 (by decide +kernel) (sm f37 (by decide +kernel) (sm f56 (by decide +kernel) (sm f38 (by decide +kernel) (sm f44 (by decide +kernel) (sm f57 (by decide +kernel) (sm f70 (by decide +kernel) (sm f42 (by decide +kernel) (sm f58 (by decide +kernel) (sm f35 (by decide +kernel) (sm t54 (by decide +kernel) (sm t43 (by decide +kernel) (sm t82 (by decide +kernel) (sm f36 (by decide +kernel) (sm t83 (by decide +kernel) (sm f72 (by decide +kernel) (sm t49 (by decide +kernel) (sm t44 (by decide +kernel) ee))))))))))))))))))))) (rootsQ_all n107_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f107 : X 528349151 4031 12 := fin (sp 1056964608 (by decide +kernel) f106 (sp 16515072 (by decide +kernel) t84 (sp 258048 (by decide +kernel) f91 (sp 4032 (by decide +kernel) f85 (sp 63 (by decide +kernel) f81 n107_u)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f108 : X 1073741823 4031 12 := xx (sm f107 (by decide +kernel) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f109 : X 1073741823 4095 12 := fin (sp 1090785345 (by decide +kernel) f108 (zz (sm f34 (by decide +kernel) ee) (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f110 : X 50164064302 3935 7 := xx ee (by decide +kernel)
def t85 : X 45801974400 4063 6 := transportB [(29,35),(28,29),(27,29),(25,31),(24,33),(22,25),(21,35),(18,31),(17,19),(16,29),(15,18),(13,17),(12,35),(11,18),(9,16),(7,12)] (by decide +kernel) f42
def t86 : X 50164067200 3807 7 := transportB [(31,32),(17,29),(15,27),(14,25),(13,26),(7,8),(5,11),(3,9),(2,7),(1,8)] (by decide +kernel) f110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f111 : X 50164067200 4063 7 := fin (sp 4363141380 (by decide +kernel) t86 (zz (sm t85 (by decide +kernel) ee) (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f112 : X 50163878830 3423 8 := xx ee (by decide +kernel)
def t87 : X 41439725990 3935 7 := transportB [(32,35),(31,35),(29,32),(28,29),(27,31),(26,29),(24,35),(22,32),(21,25),(20,26),(18,32),(15,31),(14,25),(12,31),(11,20),(8,18),(7,16),(5,15),(2,14),(1,12)] (by decide +kernel) f86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f113 : X 50163878830 3935 8 := fin (sp 8726282760 (by decide +kernel) f112 (zz (sm t87 (by decide +kernel) ee) (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f114 : X 67612438400 1759 9 := xx ee (by decide +kernel)
def t88 : X 32715696000 3807 8 := transportB [(34,35),(31,32),(28,29),(25,27),(16,28),(15,25),(14,27),(13,26),(11,28),(10,25),(9,27),(8,25),(7,26),(5,10),(3,9),(2,7),(1,8)] (by decide +kernel) f113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f115 : X 67612438400 3807 9 := fin (sp 34905131040 (by decide +kernel) f114 (zz (sm t88 (by decide +kernel) ee) (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f116 : X 66588503998 3799 10 := xx ee (by decide +kernel)
def t89 : X 66572251070 3807 9 := transportB [(34,35),(28,29),(16,17),(10,11),(5,29),(4,28),(3,27),(2,26),(1,25)] (by decide +kernel) f115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f117 : X 66588503998 3807 10 := fin (sp 16515072 (by decide +kernel) f116 (zz (sm t89 (by decide +kernel) ee) (by decide +kernel)))
def t90 : X 53700201650 3039 7 := transportB [(31,35),(28,31),(27,34),(26,35),(24,35),(23,24),(22,34),(21,22),(20,21),(19,21),(18,31),(16,22),(15,18),(14,22),(12,34),(11,20),(10,18),(7,16),(5,15),(4,14),(1,12)] (by decide +kernel) f86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f118 : X 66588503998 3039 10 := xx (sm t90 (by decide +kernel) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f119 : X 22900985877 3999 6 := xx ee (by decide +kernel)
def t91 : X 7516221895 3999 6 := transportB [(32,34),(14,22),(13,19),(12,18),(8,10),(2,4)] (by decide +kernel) f49
def t92 : X 22554169365 3999 6 := transportB [(22,28),(20,26),(18,24)] (by decide +kernel) f119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f120 : X 24702186967 3999 9 := xx (sm t91 (by decide +kernel) (sm f49 (by decide +kernel) (sm t92 (by decide +kernel) ee))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f121 : X 33294251999 3487 10 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f122 : X 33294251999 3999 10 := fin (sp 8726282760 (by decide +kernel) f121 (zz (sm f120 (by decide +kernel) ee) (by decide +kernel)))
def t93 : X 32212379550 4063 7 := transportB [(34,35),(26,29),(25,27),(17,29),(16,29),(11,27),(10,27),(4,26),(3,25),(2,17),(1,11)] (by decide +kernel) f111
def t94 : X 27917395610 4063 6 := transportB [(33,34),(28,33),(27,34),(25,31),(24,33),(22,24),(19,21),(18,34),(16,21),(15,31),(12,31),(10,24),(9,22),(7,21),(4,19),(3,18),(1,12)] (by decide +kernel) f42
def t95 : X 27924104858 4063 6 := transportB [(31,33),(28,34),(27,31),(26,33),(24,33),(22,34),(21,24),(20,24),(19,24),(18,31),(16,20),(15,20),(14,22),(12,34),(10,20),(9,18),(7,16),(4,15),(3,14),(1,12)] (by decide +kernel) f58
def t96 : X 40802347430 4063 6 := transportB [(32,35),(31,35),(28,32),(27,31),(26,35),(24,35),(22,32),(21,31),(20,22),(18,31),(17,24),(16,20),(15,20),(13,22),(12,32),(11,21),(8,20),(7,18),(5,16),(2,15),(1,12)] (by decide +kernel) f58
def t97 : X 7454748 4095 5 := transportB [(20,23),(14,17),(5,14),(4,16),(3,15),(2,5)] (by decide +kernel) f4
def t98 : X 15032386446 4063 4 := transportB [(31,33),(28,31),(27,32),(24,33),(22,31),(21,31),(18,32),(16,18),(15,31),(12,31),(9,22),(8,21),(7,18),(3,16),(2,15),(1,12)] (by decide +kernel) f43
def t99 : X 15032442894 4063 4 := transportB [(31,33),(28,31),(27,32),(24,33),(18,32),(16,21),(15,31),(14,22),(13,21),(12,31),(3,18),(2,16),(1,12)] (by decide +kernel) f43
def t100 : X 47244820524 4063 4 := transportB [(33,35),(32,33),(28,32),(27,35),(24,33),(22,35),(21,35),(18,32),(17,22),(16,17),(15,18),(14,21),(12,35),(5,18),(3,16),(2,12)] (by decide +kernel) f43
def t101 : X 5858688 4095 4 := transportB [(28,29),(27,28),(23,28),(21,29),(20,29),(19,28),(17,23),(15,27),(14,27),(13,23),(10,21),(8,17),(7,15)] (by decide +kernel) f6
def t102 : X 6923904 4095 4 := transportB [(28,29),(27,29),(23,29),(19,29),(17,28),(13,28),(10,27),(9,23),(7,17)] (by decide +kernel) f6
def t103 : X 66588503998 2015 10 := transportB [(30,35),(18,23),(12,17),(6,11),(0,5)] (by decide +kernel) f122
abbrev n123_f (k : ℕ) (s : St) : Bool := !noptF 66588503998 4247338 66584256660 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev n123_L : List St := ((rootsQ 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffff (mkInpwF 66588503998 4247338 [(32212379550,8),(27917395610,7),(27924104858,7),(40802347430,7),(7454748,6),(15032386446,5),(15032442894,5),(47244820524,5),(5858688,5),(6923904,5)] (inpA 4063)) (fun l => reqIn 66588503998 [4363141380,17452565520,34905131040] l && okRoot 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 677112629672425698 10 l)).map (fun l => (⟨0, Nat.sub 677112629672425698 (sumC l), l⟩ : St)))
abbrev n123_I : List W := [⟨62, 0x1fffffffffff6222222222222223, 0x180030006000c00180030006000c0018003140028005000a001, 0x1fff3ffe7ffc6222022222220222, 0x180030006000c00180030007fff3ffe7ffc76220a2272228222, 18295873486192640, 0, 18295873486192640⟩, ⟨3968, 0x1ffffffffffffffe000000000008ccccccccccc4444, 0x200040008001000200040008001000200040100020004000800, 0x1ffefffdfffbfff6000000000008cccccccc8cc4444, 0x200040009ffefffdfffbfff6001000200048dccceccc8cc4c44, 4466782765056, 0, 4466782765056⟩, ⟨253952, 0x7ffffffe000000000000000000000000001111111100008888, 0x1c0038007000e001c0038007000e001c0038005400a8015002a0, 0x7fc7ff8e000000000000000000000000001101111100008808, 0x1c7fc7ff8e00e001c0038007000e001c0038114511b901508a28, 1073745920, 0, 1073745920⟩, ⟨16252928, 0x3fff80000000000000000000000000000000000000000011111110, 0x1e003c007800f001e003c007800f001e003c0aa015402a805500a, 0x3e1f80000000000000000000000000000000000000000011100110, 0x3e1f83c007800f001e003c007800f001e003c0aa015402b914411a, 4467839991873, 0, 4467839991873⟩, ⟨2148016258, 0x7fff2222000000000001, 0x226044c08981130226044c08981130226044c81c1038207040e08, 0x7bb32222000000000001, 0x226044c08981130226044c089811302267bb3a3e3038207040e09, 4398063288320, 0, 4398063288320⟩, ⟨4296032516, 0xfffe00000000000fffe000000000000444444400008888, 0x440888111022204440888111022204440888130206040c0818103, 0xeefc00000000000eefc000000000000444040400000888, 0x4408881eefc22044408881eefc2204440888134642404c081098b, 18014398509486144, 0, 18014398509486144⟩, ⟨8592065032, 0x7fff000000000007fff00000003fff80001111333366664444, 0x88011002200440088011002200440088011000808101020204040, 0x6eff000000000006eff0000000377f80001111232346460404, 0x8806eff220044008806eff2200440377f91001919232346460404, 281474976972800, 0, 281474976972800⟩, ⟨17184130064, 0x3fff800000000003fff80000000000000000008888800011111110, 0x100920124024804900920124024804900920120412082410482090, 0x2ff6800000000002ff680000000000000000008888800001111100, 0x2ff6a0124024804aff6a0124024804900920128c9a882401593180, 4467839991808, 0, 4467839991808⟩, ⟨34368260128, 0x1fffc00000000001fffc00000004000088888882222, 0x211042208441088211042208441088211042204204840908121024, 0xf77c00000000000f77c00000000000088080882202, 0x211042208440f77e11042208440f77e110422002048c81809a3206, 18295943296192577, 0, 18295943296192577⟩]
abbrev n123_R : List St := [447,495,511].map (rootM 677112629672425698 n123_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n123_e : n123_L = n123_R := by decide +kernel
abbrev n123_Y1 : List St := (n123_R.take 1).flatMap (kidsL 66588503998 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 9)
def n123_h2 : (n123_Y1).all (n123_f 9) = true := by decide +kernel
def n123_h1 : (n123_R.take 1).all (n123_f 10) = true := expand_refute 66588503998 4247338 66584256660 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 7 (n123_R.take 1) (by decide +kernel) n123_h2
abbrev n123_Y3 : List St := ((n123_R.drop 1).take 1).flatMap (kidsL 66588503998 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 9)
def n123_h4 : (n123_Y3).all (n123_f 9) = true := by decide +kernel
def n123_h3 : ((n123_R.drop 1).take 1).all (n123_f 10) = true := expand_refute 66588503998 4247338 66584256660 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 7 ((n123_R.drop 1).take 1) (by decide +kernel) n123_h4
abbrev n123_Y5 : List St := (n123_R.drop 2).flatMap (kidsL 66588503998 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 9)
def n123_h6 : (n123_Y5.take 4).all (n123_f 9) = true := by decide +kernel
def n123_h7 : ((n123_Y5.drop 4).take 6).all (n123_f 9) = true := by decide +kernel
def n123_h8 : ((n123_Y5.drop 10).take 4).all (n123_f 9) = true := by decide +kernel
def n123_h9 : ((n123_Y5.drop 14).take 9).all (n123_f 9) = true := by decide +kernel
def n123_h10 : (n123_Y5.drop 23).all (n123_f 9) = true := by decide +kernel
def n123_h5 : (n123_R.drop 2).all (n123_f 10) = true := expand_refute 66588503998 4247338 66584256660 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 7 (n123_R.drop 2) (by decide +kernel) (all_first n123_Y5 (n123_f 9) 4 n123_h6 (all_next n123_Y5 (n123_f 9) 4 6 n123_h7 (all_next n123_Y5 (n123_f 9) 10 4 n123_h8 (all_next n123_Y5 (n123_f 9) 14 9 n123_h9 n123_h10))))
def n123_h0 : (n123_L).all (n123_f 10) = true := all_of_eq n123_e (all_first n123_R (n123_f 10) 1 n123_h1 (all_next n123_R (n123_f 10) 1 1 n123_h3 n123_h5))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n123_c : checkNodeS 66588503998 4247338 66584256660 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 677112629672425698 10 [(32212379550,8),(27917395610,7),(27924104858,7),(40802347430,7),(7454748,6),(15032386446,5),(15032442894,5),(47244820524,5),(5858688,5),(6923904,5)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n123_u : E 66588503998 4063 10 [4363141380,17452565520,34905131040] := prove_rootFreeF n123_c (sm t93 (by decide +kernel) (sm t94 (by decide +kernel) (sm t95 (by decide +kernel) (sm t96 (by decide +kernel) (sm t97 (by decide +kernel) (sm t98 (by decide +kernel) (sm t99 (by decide +kernel) (sm t100 (by decide +kernel) (sm t101 (by decide +kernel) (sm t102 (by decide +kernel) ee)))))))))) (rootsQ_all n123_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f123 : X 66588503998 4063 10 := fin (sp 34905131040 (by decide +kernel) t103 (sp 17452565520 (by decide +kernel) f118 (sp 4363141380 (by decide +kernel) f117 n123_u)))
def t104 : X 41439725990 4063 6 := transportB [(32,35),(31,35),(29,32),(28,29),(27,31),(26,29),(24,35),(22,32),(21,25),(20,26),(18,32),(15,31),(14,25),(12,31),(11,20),(8,18),(7,16),(5,15),(2,14),(1,12)] (by decide +kernel) f58
def t105 : X 47983018028 4063 6 := transportB [(32,33),(29,32),(28,35),(27,29),(26,35),(25,27),(24,33),(22,32),(21,35),(19,26),(18,32),(17,19),(16,17),(15,16),(14,18),(13,29),(12,35),(5,16),(3,13),(2,12)] (by decide +kernel) f42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f124 : X 50164067246 4063 9 := xx (sm t96 (by decide +kernel) (sm t104 (by decide +kernel) (sm t85 (by decide +kernel) (sm t105 (by decide +kernel) (sm t98 (by decide +kernel) ee))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f125 : X 54525955250 4063 6 := xx ee (by decide +kernel)
def t106 : X 23991510400 4063 6 := transportB [(32,34),(31,32),(27,31),(25,32),(24,34),(22,25),(21,32),(18,31),(16,26),(13,20),(12,32),(10,18),(8,15),(7,12)] (by decide +kernel) f58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f126 : X 58888252854 4063 9 := xx (sm f11 (by decide +kernel) (sm t106 (by decide +kernel) (sm t96 (by decide +kernel) (sm f125 (by decide +kernel) (sm t9 (by decide +kernel) (sm t11 (by decide +kernel) (sm t12 (by decide +kernel) ee))))))) (by decide +kernel)
def t107 : X 61083746360 4063 6 := transportB [(33,34),(29,35),(28,34),(26,29),(24,33),(23,28),(22,28),(21,29),(20,23),(18,35),(16,22),(15,28),(14,22),(12,34),(5,15),(4,14),(3,12)] (by decide +kernel) f58
def t108 : X 45801802368 4063 4 := transportB [(29,35),(28,29),(27,29),(25,31),(24,33),(22,25),(21,35),(18,31),(16,29),(15,16),(12,35),(11,16),(9,15),(7,12)] (by decide +kernel) f43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f127 : X 63265312442 4063 9 := xx (sm t95 (by decide +kernel) (sm f125 (by decide +kernel) (sm t107 (by decide +kernel) (sm t108 (by decide +kernel) ee)))) (by decide +kernel)
def t109 : X 30534647836 4063 6 := transportB [(32,34),(28,34),(27,34),(25,32),(24,33),(22,28),(21,26),(19,34),(18,34),(16,26),(15,19),(14,19),(13,32),(12,32),(4,18),(3,13),(2,12)] (by decide +kernel) f42
def t110 : X 30541987840 4063 6 := transportB [(33,34),(32,34),(24,33),(21,26),(18,32),(15,28),(14,22),(12,34)] (by decide +kernel) f58
def t111 : X 61069295672 4063 6 := transportB [(34,35),(33,35),(28,35),(27,35),(25,34),(24,33),(22,28),(21,29),(19,29),(18,34),(17,19),(16,29),(15,18),(13,17),(12,35),(5,18),(4,13),(3,12)] (by decide +kernel) f42
def t112 : X 8724152328 4063 0 := transportB [(28,33),(27,33),(24,33),(3,24)] (by decide +kernel) f41
def t113 : X 17452498944 4063 0 := transportB [(27,34),(24,34),(22,24)] (by decide +kernel) f41
abbrev n128_f (k : ℕ) (s : St) : Bool := !noptF 65447116860 406896680 65040220180 0x7ffffffffffffffffffffffffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev n128_L : List St := ((rootsQ 0x7ffffffffffffffffffffffffffffffffffffff (mkInpwF 65447116860 406896680 [(30534647836,7),(30541987840,7),(47983018028,7),(61069295672,7),(61083746360,7),(7454748,6),(14909496,6),(47244820524,5),(8724152328,1),(17452498944,1)] (inpA 4063)) (fun l => reqIn 65447116860 [] l && okRoot 0x7ffffffffffffffffffffffffffffffffffffff 585610922974906400 731995712464234658 9 l)).map (fun l => (⟨0, Nat.sub 731995712464234658 (sumC l), l⟩ : St)))
abbrev n128_I : List W := [⟨60, 0x3ffffff4210852942108529, 0xc006003001800c0060030410208104082041, 0x3ff9ffc4200852842108528, 0xc006003001800fff9ffc4600a5a84618a568, 18014398509482048, 0, 18014398509482048⟩, ⟨245760, 0xffffffc00000010a5284210a52842, 0x3001800c006003001800c0208104082041020, 0xff9ffcc00000010a5280210a12842, 0x3001800cff9ffcc01800c12ad380292a13862, 18295873502969856, 0, 18295873502969856⟩, ⟨15728640, 0x1fff00000000000008400421084004210, 0x1c00e007003801c00e0070c106083041820c10, 0x1f8f00000000000000400420084004200, 0x1c00e1f8f03801c00e007045064a20c5824e00, 285873023488001, 0, 285873023488001⟩, ⟨1006632960, 0x7fffffe0000000000000000294a1084294a1084, 0x6003001800c006003001802081040820410208, 0x79ffcfe0000000000000000094a1084090a1084, 0x79ffcfe1800c0060030018009cb148c090b128c, 4467839729664, 0, 4467839729664⟩, ⟨4363141124, 0x7ffc0000001084200210842002, 0xa445222911488a4452229180d406a03501a80d, 0x75b80000001000200200840002, 0xa44522291148f5b8522291905026a22585880f, 18295942222708736, 0, 18295942222708736⟩, ⟨8726282248, 0x3ffe000fff8000001fff21298c6521398ce5, 0x108084042021010808404201100880440220110, 0x37be000def8000001bdf2029046121198ce5, 0x10837be420def9080841bdf30290461611b8df5, 18014398509481984, 281474976710656, 18295873486192640⟩, ⟨17452564496, 0x7ffc001fff00000000000008c4252908c425210, 0x201900c806403201900c806042821410a085042, 0x5fe40017f900000000000008842529084420210, 0x5fe500d7f9403201900c806886a73d1864a0252, 285873023225856, 18014398509481984, 18300271532707840⟩, ⟨34905128992, 0x3ffe0004210010842000108, 0x45222911488a445222911486a03501a80d406a0, 0x1d6e0000010010042000108, 0x45222911488a44521d6f14828135112c2d407a8, 18295874559934529, 0, 18295874559934529⟩]
abbrev n128_R : List St := [127,191,223,239,255].map (rootM 731995712464234658 n128_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n128_e : n128_L = n128_R := by decide +kernel
abbrev n128_Y1 : List St := (n128_R.take 1).flatMap (kidsL 65447116860 0x7ffffffffffffffffffffffffffffffffffffff 585610922974906400 8)
def n128_h2 : (n128_Y1).all (n128_f 8) = true := by decide +kernel
def n128_h1 : (n128_R.take 1).all (n128_f 9) = true := expand_refute 65447116860 406896680 65040220180 0x7ffffffffffffffffffffffffffffffffffffff 585610922974906400 6 (n128_R.take 1) (by decide +kernel) n128_h2
abbrev n128_Y3 : List St := ((n128_R.drop 1).take 1).flatMap (kidsL 65447116860 0x7ffffffffffffffffffffffffffffffffffffff 585610922974906400 8)
def n128_h4 : (n128_Y3).all (n128_f 8) = true := by decide +kernel
def n128_h3 : ((n128_R.drop 1).take 1).all (n128_f 9) = true := expand_refute 65447116860 406896680 65040220180 0x7ffffffffffffffffffffffffffffffffffffff 585610922974906400 6 ((n128_R.drop 1).take 1) (by decide +kernel) n128_h4
abbrev n128_Y5 : List St := ((n128_R.drop 2).take 1).flatMap (kidsL 65447116860 0x7ffffffffffffffffffffffffffffffffffffff 585610922974906400 8)
def n128_h6 : (n128_Y5).all (n128_f 8) = true := by decide +kernel
def n128_h5 : ((n128_R.drop 2).take 1).all (n128_f 9) = true := expand_refute 65447116860 406896680 65040220180 0x7ffffffffffffffffffffffffffffffffffffff 585610922974906400 6 ((n128_R.drop 2).take 1) (by decide +kernel) n128_h6
abbrev n128_Y7 : List St := ((n128_R.drop 3).take 1).flatMap (kidsL 65447116860 0x7ffffffffffffffffffffffffffffffffffffff 585610922974906400 8)
def n128_h8 : (n128_Y7).all (n128_f 8) = true := by decide +kernel
def n128_h7 : ((n128_R.drop 3).take 1).all (n128_f 9) = true := expand_refute 65447116860 406896680 65040220180 0x7ffffffffffffffffffffffffffffffffffffff 585610922974906400 6 ((n128_R.drop 3).take 1) (by decide +kernel) n128_h8
abbrev n128_Y9 : List St := (n128_R.drop 4).flatMap (kidsL 65447116860 0x7ffffffffffffffffffffffffffffffffffffff 585610922974906400 8)
def n128_h10 : (n128_Y9.take 4).all (n128_f 8) = true := by decide +kernel
def n128_h11 : ((n128_Y9.drop 4).take 3).all (n128_f 8) = true := by decide +kernel
def n128_h12 : ((n128_Y9.drop 7).take 5).all (n128_f 8) = true := by decide +kernel
def n128_h13 : (n128_Y9.drop 12).all (n128_f 8) = true := by decide +kernel
def n128_h9 : (n128_R.drop 4).all (n128_f 9) = true := expand_refute 65447116860 406896680 65040220180 0x7ffffffffffffffffffffffffffffffffffffff 585610922974906400 6 (n128_R.drop 4) (by decide +kernel) (all_first n128_Y9 (n128_f 8) 4 n128_h10 (all_next n128_Y9 (n128_f 8) 4 3 n128_h11 (all_next n128_Y9 (n128_f 8) 7 5 n128_h12 n128_h13)))
def n128_h0 : (n128_L).all (n128_f 9) = true := all_of_eq n128_e (all_first n128_R (n128_f 9) 1 n128_h1 (all_next n128_R (n128_f 9) 1 1 n128_h3 (all_next n128_R (n128_f 9) 2 1 n128_h5 (all_next n128_R (n128_f 9) 3 1 n128_h7 n128_h9))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n128_c : checkNodeS 65447116860 406896680 65040220180 0x7ffffffffffffffffffffffffffffffffffffff 585610922974906400 731995712464234658 9 [(30534647836,7),(30541987840,7),(47983018028,7),(61069295672,7),(61083746360,7),(7454748,6),(14909496,6),(47244820524,5),(8724152328,1),(17452498944,1)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n128_u : E 65447116860 4063 9 [] := prove_rootFreeF n128_c (sm t109 (by decide +kernel) (sm t110 (by decide +kernel) (sm t105 (by decide +kernel) (sm t111 (by decide +kernel) (sm t107 (by decide +kernel) (sm t97 (by decide +kernel) (sm f4 (by decide +kernel) (sm t100 (by decide +kernel) (sm t112 (by decide +kernel) (sm t113 (by decide +kernel) ee)))))))))) (rootsQ_all n128_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f128 : X 65447116860 4063 9 := fin n128_u
def t114 : X 32715696030 4063 9 := transportB [(34,35),(31,32),(28,29),(17,28),(16,17),(15,27),(14,25),(13,26),(11,28),(10,11),(9,27),(8,25),(7,26),(5,10),(4,5),(3,9),(2,7),(1,8)] (by decide +kernel) f124
def t115 : X 32715694110 4063 7 := transportB [(34,35),(31,32),(28,29),(25,26),(17,28),(16,17),(15,27),(14,26),(13,25),(11,28),(9,27),(8,25),(7,26),(4,11),(3,9),(2,8),(1,7)] (by decide +kernel) f111
def t116 : X 23997187456 4063 6 := transportB [(32,34),(31,32),(27,31),(26,31),(24,34),(22,25),(21,32),(20,26),(18,31),(16,26),(15,20),(13,20),(12,32),(10,15),(8,13),(7,12)] (by decide +kernel) f42
def t117 : X 53700201650 4063 6 := transportB [(31,35),(28,31),(27,34),(26,35),(24,35),(23,24),(22,34),(21,22),(20,21),(19,21),(18,31),(16,22),(15,18),(14,22),(12,34),(11,20),(10,18),(7,16),(5,15),(4,14),(1,12)] (by decide +kernel) f58
def t118 : X 54539059250 4063 6 := transportB [(28,34),(27,35),(26,28),(25,35),(24,31),(23,35),(22,28),(21,29),(20,23),(19,22),(18,35),(16,22),(15,28),(14,22),(12,34),(5,15),(4,14),(1,12)] (by decide +kernel) f58
def t119 : X 54539062400 4063 6 := transportB [(31,35),(29,31),(27,29),(24,34),(23,29),(22,25),(21,35),(18,31),(16,29),(13,23),(12,35),(11,15),(10,13),(7,12)] (by decide +kernel) f42
abbrev n129_f (k : ℕ) (s : St) : Bool := !noptF 67628691390 440454954 67188236436 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820 k s.ls s.pz s.ws
abbrev n129_L : List St := ((rootsQ 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (mkInpwF 67628691390 440454954 [(66588503998,11),(32715696030,10),(50164067246,10),(58888252854,10),(63265312442,10),(65447116860,10),(32212379550,8),(32715694110,8),(50164067200,8),(23991510400,7),(23997187456,7),(27917395610,7),(27924104858,7),(30534647836,7),(30541987840,7),(40802347430,7),(41439725990,7),(45801974400,7),(47983018028,7),(53700201650,7),(54539059250,7),(54539062400,7),(61069295672,7),(61083746360,7)] (inpA 4063)) (fun l => reqIn 67628691390 [] l && okRoot 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820 0x9659659659659659659659649248a28a28a1 12 l)).map (fun l => (⟨0, Nat.sub 0x9659659659659659659659649248a28a28a1 (sumC l), l⟩ : St)))
abbrev n129_I : List W := [⟨62, 0x7ffffffffffff30c30c30c30c30c3, 0x300018000c0006000300018000c0006000300018000c000600030208010400820041, 0x7fff3fff9fffc30c30c30c30c3082, 0x300018000c0006000300018000c000600030001ffff3fff9fffc32cb0d34c38e3082, 0x40000040001000001041000000000000, 0, 0x40000040001000001041000000000000⟩, ⟨3968, 0x7ffffffffffffffff8000000000000410430c30c30c30c, 0x40002000100008000400020001000080004000200010000800048000400020001000, 0x7ffeffff7fffbfffd8000000000000410430c30c30c30c, 0x40002000100008000400027ffeffff7fffbfffd8001000080004c10470c32c30d30c, 0x41001001000001040000000040040000000, 0, 0x41001001000001040000000040040000000⟩, ⟨253952, 0x1ffffffff8000000000000000000000000000008208000010410410, 0x38001c000e000700038001c000e000700038001c000e0007000380410820841042082, 0x1ffc7ffe38000000000000000000000000000008208000010410410, 0x38001c000e00071ffc7ffe3800e000700038001c000e0007000388618820851452492, 0x40041040001000001001000000001000000, 0, 0x40041040001000001001000000001000000⟩, ⟨16252928, 0x3fffe000000000000000000000000000000000000000410410400000000, 0x3c001e000f00078003c001e000f00078003c001e000f00078003c0086104308218410c, 0x3f87e000000000000000000000000000000000000000410410400000000, 0x3c001e000f03f87e03c001e000f00078003c001e000f00078003c00c7145348218410c, 0x1000001041040040040041041000041040, 0, 0x1000001041040040040041041000041040⟩, ⟨1040187392, 0x1ffffffffffffc0000000000000000000000000000000000000000000820820820820820, 0xc0006000300018000c0006000300018000c0006000300018000c001002080104008200, 0x1f3fff9fffcffc0000000000000000000000000000000000000000000820820820820820, 0x1f3fff9fffcffc18000c0006000300018000c0006000300018000c0018228a0924828a20, 0x40000040001040000001000000001, 0, 0x40000040001040000001000000001⟩, ⟨2181570690, 0x7fffc00000000000000000000000000000000000001ffff1041041041041861, 0x104c0826041302098104c0826041302098104c0826041302098104c80b04058202c1016, 0x7becc00000000000000000000000000000000000001efb31041040041000861, 0x104c08267becc2098104c0826041302098104c0826041302099efb390f1444861280877, 0x41000001000001040000000000040000000, 0, 0x41000001000001040000000000040000000⟩, ⟨4363141380, 0xffff8000000000000ffff80000000000008208000000000000, 0x248112408920449022481124089204490224811240892044902248138081c040e020701, 0xedbf0000000000000edbf00000000000008200000000000000, 0x248112408920449022481edbf0920449022481edbf0920449022481ba001c040e020701, 0x41041040040000001040000000001000000, 0, 0x41041040040000001040000000001000000⟩, ⟨8726282760, 0xffff800000001ffff0000000000001ffff000000003fffe00004924924934d34514, 0x41002080104008200410020801040082004100208010400820041000005000280014000, 0xdf7f800000001beff0000000000001beff0000000037dfe00004920924934d20514, 0x4100df7f904008201beff2080104008201beff2080104037dfe41004921924bb4d20514, 0x41040001040000001040000000040000, 0, 0x41040001040000001040000000040000⟩, ⟨17452565520, 0x1ffff000000003fffe0000000000003fffe0000000000000000000000410410400000000, 0x80124009200490024801240092004900248012400920049002480120700038001c000e0, 0x17fed000000002ffda0000000000002ffda0000000000000000000000010400400000000, 0x17fed40092004affda801240092004affda8012400920049002480120310428401c000e0, 0x1041040000000001000000001000, 0, 0x1041040000000001000000001000⟩, ⟨34905131040, 0x7fffc0000000000007fffc00000000208228a28a28a28a, 0x10a2085104288214410a2085104288214410a2085104288214410a204042a0215010a808, 0x3d77c0000000000003d77c00000000208008828a280282, 0x10a2085104288214410a2085103d77e14410a2085103d77e14410a2060c08883da380a82, 0x1041041040041000000040, 0, 0x1041041040041000000040⟩]
abbrev n129_R : List St := [511,767,895,959,991,1023].map (rootM 0x9659659659659659659659649248a28a28a1 n129_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n129_e : n129_L = n129_R := by decide +kernel
abbrev n129_Y1 : List St := (n129_R.take 1).flatMap (kidsL 67628691390 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820 11)
def n129_h2 : (n129_Y1.take 4).all (n129_f 11) = true := by decide +kernel
def n129_h3 : ((n129_Y1.drop 4).take 7).all (n129_f 11) = true := by decide +kernel
def n129_h4 : (n129_Y1.drop 11).all (n129_f 11) = true := by decide +kernel
def n129_h1 : (n129_R.take 1).all (n129_f 12) = true := expand_refute 67628691390 440454954 67188236436 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820 9 (n129_R.take 1) (by decide +kernel) (all_first n129_Y1 (n129_f 11) 4 n129_h2 (all_next n129_Y1 (n129_f 11) 4 7 n129_h3 n129_h4))
abbrev n129_Y5 : List St := ((n129_R.drop 1).take 1).flatMap (kidsL 67628691390 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820 11)
def n129_h6 : (n129_Y5).all (n129_f 11) = true := by decide +kernel
def n129_h5 : ((n129_R.drop 1).take 1).all (n129_f 12) = true := expand_refute 67628691390 440454954 67188236436 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820 9 ((n129_R.drop 1).take 1) (by decide +kernel) n129_h6
abbrev n129_Y7 : List St := ((n129_R.drop 2).take 1).flatMap (kidsL 67628691390 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820 11)
def n129_h8 : (n129_Y7).all (n129_f 11) = true := by decide +kernel
def n129_h7 : ((n129_R.drop 2).take 1).all (n129_f 12) = true := expand_refute 67628691390 440454954 67188236436 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820 9 ((n129_R.drop 2).take 1) (by decide +kernel) n129_h8
abbrev n129_Y9 : List St := ((n129_R.drop 3).take 1).flatMap (kidsL 67628691390 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820 11)
def n129_h10 : (n129_Y9.take 8).all (n129_f 11) = true := by decide +kernel
def n129_h11 : (n129_Y9.drop 8).all (n129_f 11) = true := by decide +kernel
def n129_h9 : ((n129_R.drop 3).take 1).all (n129_f 12) = true := expand_refute 67628691390 440454954 67188236436 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820 9 ((n129_R.drop 3).take 1) (by decide +kernel) (all_first n129_Y9 (n129_f 11) 8 n129_h10 n129_h11)
abbrev n129_Y12 : List St := ((n129_R.drop 4).take 1).flatMap (kidsL 67628691390 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820 11)
def n129_h13 : (n129_Y12.take 9).all (n129_f 11) = true := by decide +kernel
def n129_h14 : (n129_Y12.drop 9).all (n129_f 11) = true := by decide +kernel
def n129_h12 : ((n129_R.drop 4).take 1).all (n129_f 12) = true := expand_refute 67628691390 440454954 67188236436 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820 9 ((n129_R.drop 4).take 1) (by decide +kernel) (all_first n129_Y12 (n129_f 11) 9 n129_h13 n129_h14)
abbrev n129_Y15 : List St := (n129_R.drop 5).flatMap (kidsL 67628691390 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820 11)
def n129_h16 : (n129_Y15.take 6).all (n129_f 11) = true := by decide +kernel
def n129_h17 : ((n129_Y15.drop 6).take 6).all (n129_f 11) = true := by decide +kernel
def n129_h18 : ((n129_Y15.drop 12).take 3).all (n129_f 11) = true := by decide +kernel
def n129_h19 : ((n129_Y15.drop 15).take 4).all (n129_f 11) = true := by decide +kernel
def n129_h20 : (n129_Y15.drop 19).all (n129_f 11) = true := by decide +kernel
def n129_h15 : (n129_R.drop 5).all (n129_f 12) = true := expand_refute 67628691390 440454954 67188236436 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820 9 (n129_R.drop 5) (by decide +kernel) (all_first n129_Y15 (n129_f 11) 6 n129_h16 (all_next n129_Y15 (n129_f 11) 6 6 n129_h17 (all_next n129_Y15 (n129_f 11) 12 3 n129_h18 (all_next n129_Y15 (n129_f 11) 15 4 n129_h19 n129_h20))))
def n129_h0 : (n129_L).all (n129_f 12) = true := all_of_eq n129_e (all_first n129_R (n129_f 12) 1 n129_h1 (all_next n129_R (n129_f 12) 1 1 n129_h5 (all_next n129_R (n129_f 12) 2 1 n129_h7 (all_next n129_R (n129_f 12) 3 1 n129_h9 (all_next n129_R (n129_f 12) 4 1 n129_h12 n129_h15)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n129_c : checkNodeS 67628691390 440454954 67188236436 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820 0x9659659659659659659659649248a28a28a1 12 [(66588503998,11),(32715696030,10),(50164067246,10),(58888252854,10),(63265312442,10),(65447116860,10),(32212379550,8),(32715694110,8),(50164067200,8),(23991510400,7),(23997187456,7),(27917395610,7),(27924104858,7),(30534647836,7),(30541987840,7),(40802347430,7),(41439725990,7),(45801974400,7),(47983018028,7),(53700201650,7),(54539059250,7),(54539062400,7),(61069295672,7),(61083746360,7)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n129_u : E 67628691390 4063 12 [] := prove_rootFreeF n129_c (sm f123 (by decide +kernel) (sm t114 (by decide +kernel) (sm f124 (by decide +kernel) (sm f126 (by decide +kernel) (sm f127 (by decide +kernel) (sm f128 (by decide +kernel) (sm t93 (by decide +kernel) (sm t115 (by decide +kernel) (sm f111 (by decide +kernel) (sm t106 (by decide +kernel) (sm t116 (by decide +kernel) (sm t94 (by decide +kernel) (sm t95 (by decide +kernel) (sm t109 (by decide +kernel) (sm t110 (by decide +kernel) (sm t96 (by decide +kernel) (sm t104 (by decide +kernel) (sm t85 (by decide +kernel) (sm t105 (by decide +kernel) (sm t117 (by decide +kernel) (sm t118 (by decide +kernel) (sm t119 (by decide +kernel) (sm t111 (by decide +kernel) (sm t107 (by decide +kernel) ee)))))))))))))))))))))))) (rootsQ_all n129_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f129 : X 67628691390 4063 12 := fin n129_u
def t120 : X 3271557312 3999 3 := transportB [(31,34),(25,28),(4,7),(0,6)] (by decide +kernel) f100
def t121 : X 5368729605 3999 3 := transportB [(32,34),(14,28),(12,24),(2,4)] (by decide +kernel) f100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f130 : X 7633662407 3999 8 := xx (sm t120 (by decide +kernel) (sm t121 (by decide +kernel) ee)) (by decide +kernel)
def t122 : X 7633633735 3999 6 := transportB [(32,34),(31,32),(25,26),(22,25),(19,26),(18,24),(8,10),(4,7),(2,4),(1,8),(0,6)] (by decide +kernel) f49
def t123 : X 11995755200 3999 6 := transportB [(33,34),(27,28),(15,22),(13,19),(12,18),(9,10)] (by decide +kernel) f51
def t124 : X 14176800781 3999 6 := transportB [(33,34),(31,32),(27,28),(25,26),(22,27),(19,26),(18,24),(15,22),(14,19),(12,18),(3,10),(2,7),(0,6)] (by decide +kernel) f51
abbrev n131_f (k : ℕ) (s : St) : Bool := !noptF 16357848015 167822155 16190025860 0xfffffffffffffffffffffffffffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev n131_L : List St := ((rootsQ 0xfffffffffffffffffffffffffffffffffffffffff (mkInpwF 16357848015 167822155 [(7633662407,9),(7516221895,7),(7633633735,7),(11995755200,7),(14176800781,7),(20485,4),(50331840,4)] (inpA 3999)) (fun l => reqIn 16357848015 [] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffff 2233928386592 2652738828513 10 l)).map (fun l => (⟨0, Nat.sub 2652738828513 (sumC l), l⟩ : St)))
abbrev n131_I : List W := [⟨15, 0x3fffffff12125242424a4849, 0x401004010040100401004011004010040100401, 0x3feffbfe02125242024a4848, 0x4010040100401007feffbfe02165342025a4c48, 68719738880, 0, 68719738880⟩, ⟨960, 0xfffffffc0000000a484849490909292, 0x802008020080200802008028020080200802008, 0xff7fdff400000002484849490109292, 0x80200802ff7fdff4020080224a48c969010b29a, 1090519040, 0, 1090519040⟩, ⟨61440, 0xfffff0000000000000000121202024240404, 0x300c0300c0300c0300c0300c0902409024090240, 0xfcff30000000000000000021202000240404, 0x300cfcff30300c0300c0300c082360b0002d0644, 68719480832, 0, 68719480832⟩, ⟨251658240, 0xfffff000000000000000000004848090909012120, 0xc0300c0300c0300c0300c0304090240902409024, 0xf3fcf000000000000000000000848090009012100, 0xf3fcf0c0300c0300c0300c03008d82d000b41b104, 1073741888, 0, 1073741888⟩, ⟨2181046402, 0x3ff000000000000000ffc00080a030141406028, 0x2288a2288a2288a2288a2288aa82a0a82a0a82a0a, 0x375000000000000000dd4000000010141404020, 0x22b752288a2288a2288add48aa0200983e1e84a22, 1090519040, 0, 1090519040⟩, ⟨4362092804, 0x3ff003ff0000000000042020a084141010, 0x485214852148521485214852110c4310c4310c431, 0x2de002de0000000000042000a084041000, 0x48521486de486de485214852114e411acc704d421, 68719738880, 0, 68719738880⟩, ⟨8724185608, 0xffc00ffc00ffc00003ff0000071551c0e2aa385c4, 0x80200802008020080200802000200802008020080, 0x7fc007fc007fc00001ff0000071551c0e22a18544, 0x7fe007fe007fe00801ff8020073559c2e22a18544, 69793222721, 0, 69793222721⟩]
abbrev n131_R : List St := [127].map (rootM 2652738828513 n131_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n131_e : n131_L = n131_R := by decide +kernel
abbrev n131_Y1 : List St := (n131_R).flatMap (kidsL 16357848015 0xfffffffffffffffffffffffffffffffffffffffff 2233928386592 9)
def n131_h2 : (n131_Y1.take 7).all (n131_f 9) = true := by decide +kernel
def n131_h3 : ((n131_Y1.drop 7).take 3).all (n131_f 9) = true := by decide +kernel
def n131_h4 : ((n131_Y1.drop 10).take 4).all (n131_f 9) = true := by decide +kernel
def n131_h5 : ((n131_Y1.drop 14).take 5).all (n131_f 9) = true := by decide +kernel
def n131_h6 : ((n131_Y1.drop 19).take 1).all (n131_f 9) = true := by decide +kernel
def n131_h7 : ((n131_Y1.drop 20).take 6).all (n131_f 9) = true := by decide +kernel
abbrev n131_Y8 : List St := ((n131_Y1.drop 26).take 1).flatMap (kidsL 16357848015 0xfffffffffffffffffffffffffffffffffffffffff 2233928386592 8)
def n131_h9 : (n131_Y8.take 11).all (n131_f 8) = true := by decide +kernel
def n131_h10 : (n131_Y8.drop 11).all (n131_f 8) = true := by decide +kernel
def n131_h8 : ((n131_Y1.drop 26).take 1).all (n131_f 9) = true := expand_refute 16357848015 167822155 16190025860 0xfffffffffffffffffffffffffffffffffffffffff 2233928386592 6 ((n131_Y1.drop 26).take 1) (by decide +kernel) (all_first n131_Y8 (n131_f 8) 11 n131_h9 n131_h10)
def n131_h11 : ((n131_Y1.drop 27).take 1).all (n131_f 9) = true := by decide +kernel
def n131_h12 : ((n131_Y1.drop 28).take 1).all (n131_f 9) = true := by decide +kernel
def n131_h13 : ((n131_Y1.drop 29).take 4).all (n131_f 9) = true := by decide +kernel
def n131_h14 : ((n131_Y1.drop 33).take 7).all (n131_f 9) = true := by decide +kernel
def n131_h15 : (n131_Y1.drop 40).all (n131_f 9) = true := by decide +kernel
def n131_h1 : (n131_R).all (n131_f 10) = true := expand_refute 16357848015 167822155 16190025860 0xfffffffffffffffffffffffffffffffffffffffff 2233928386592 7 (n131_R) (by decide +kernel) (all_first n131_Y1 (n131_f 9) 7 n131_h2 (all_next n131_Y1 (n131_f 9) 7 3 n131_h3 (all_next n131_Y1 (n131_f 9) 10 4 n131_h4 (all_next n131_Y1 (n131_f 9) 14 5 n131_h5 (all_next n131_Y1 (n131_f 9) 19 1 n131_h6 (all_next n131_Y1 (n131_f 9) 20 6 n131_h7 (all_next n131_Y1 (n131_f 9) 26 1 n131_h8 (all_next n131_Y1 (n131_f 9) 27 1 n131_h11 (all_next n131_Y1 (n131_f 9) 28 1 n131_h12 (all_next n131_Y1 (n131_f 9) 29 4 n131_h13 (all_next n131_Y1 (n131_f 9) 33 7 n131_h14 n131_h15)))))))))))
def n131_h0 : (n131_L).all (n131_f 10) = true := all_of_eq n131_e n131_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n131_c : checkNodeS 16357848015 167822155 16190025860 0xfffffffffffffffffffffffffffffffffffffffff 2233928386592 2652738828513 10 [(7633662407,9),(7516221895,7),(7633633735,7),(11995755200,7),(14176800781,7),(20485,4),(50331840,4)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n131_u : E 16357848015 3999 10 [] := prove_rootFreeF n131_c (sm f130 (by decide +kernel) (sm t91 (by decide +kernel) (sm t122 (by decide +kernel) (sm t123 (by decide +kernel) (sm t124 (by decide +kernel) (sm t49 (by decide +kernel) (sm t40 (by decide +kernel) ee))))))) (rootsQ_all n131_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f131 : X 16357848015 3999 10 := fin n131_u
abbrev n132_f (k : ℕ) (s : St) : Bool := !noptF 25082033623 302007619 24780026004 0xffffffffffffffffffffffffffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev n132_L : List St := ((rootsQ 0xffffffffffffffffffffffffffffffffffffffff (mkInpwF 25082033623 302007619 [(7633662407,9),(20719862995,8),(7516221895,7),(7633633735,7),(22900985877,7),(20485,4),(50331840,4),(285212689,4)] (inpA 3999)) (fun l => reqIn 25082033623 [] l && okRoot 0xffffffffffffffffffffffffffffffffffffffff 142971416741920 169778506250401 10 l)).map (fun l => (⟨0, Nat.sub 169778506250401 (sumC l), l⟩ : St)))
abbrev n132_I : List W := [⟨23, 0xffffff1090848424212909, 0x30030030030030030030033003003003003003, 0xffcffc0090848424210908, 0x3003003003003003ffcffc209384b42721190a, 68719476736, 0, 68719476736⟩, ⟨1472, 0xfffffffff000000a5252929494a4252, 0x40040040040040040040044004004004004004, 0xffbffbffb000000a5212929494a0252, 0x4004004ffbffbffb004004e52129694d4a0256, 4399137030144, 0, 4399137030144⟩, ⟨94208, 0xfff0000000000000000808404202101080, 0x380380380380380380380388038038038038038, 0xfc70000000000000000800404202101080, 0x38038fc7038038038038038883043c23a1390b8, 4466766250048, 0, 4466766250048⟩, ⟨385875968, 0xffffff0000000000000000004242121090848424, 0xc00c00c00c00c00c00c00c000c00c00c00c00c0, 0xf3ff3f0000000000000000004202121010808424, 0xf3ff3f0c00c00c00c00c00c042821e10508884e4, 1073745920, 0, 1073745920⟩, ⟨2181046402, 0xfff000000000000fff00010c0060030818c0c, 0x2142142142142142142142144214214214214214, 0xdeb000000000000deb00010c0060020808c08, 0x214deb214214214214deb21452d4274224a0ce18, 4399137030144, 0, 4399137030144⟩, ⟨4362092804, 0xfff000fff0000000000828414a0a505282, 0x4814814814814814814814811481481481481481, 0xb7e000b7e0000000000828014a0a104202, 0x481481b7e481b7e4814814811ca9095e8b184603, 4466765987904, 0, 4466765987904⟩, ⟨17448371216, 0xfff000000fff00000000000063031810c0060030, 0x8228228228228228228228222822822822822822, 0x7dd0000007dd00000000000043011810c0040010, 0x7dd8228227dd8228228228224b219a38e2842812, 69793484801, 0, 69793484801⟩]
abbrev n132_R : List St := [127].map (rootM 169778506250401 n132_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n132_e : n132_L = n132_R := by decide +kernel
abbrev n132_Y1 : List St := (n132_R).flatMap (kidsL 25082033623 0xffffffffffffffffffffffffffffffffffffffff 142971416741920 9)
def n132_h2 : (n132_Y1.take 9).all (n132_f 9) = true := by decide +kernel
def n132_h3 : ((n132_Y1.drop 9).take 8).all (n132_f 9) = true := by decide +kernel
def n132_h4 : ((n132_Y1.drop 17).take 4).all (n132_f 9) = true := by decide +kernel
def n132_h5 : (n132_Y1.drop 21).all (n132_f 9) = true := by decide +kernel
def n132_h1 : (n132_R).all (n132_f 10) = true := expand_refute 25082033623 302007619 24780026004 0xffffffffffffffffffffffffffffffffffffffff 142971416741920 7 (n132_R) (by decide +kernel) (all_first n132_Y1 (n132_f 9) 9 n132_h2 (all_next n132_Y1 (n132_f 9) 9 8 n132_h3 (all_next n132_Y1 (n132_f 9) 17 4 n132_h4 n132_h5)))
def n132_h0 : (n132_L).all (n132_f 10) = true := all_of_eq n132_e n132_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n132_c : checkNodeS 25082033623 302007619 24780026004 0xffffffffffffffffffffffffffffffffffffffff 142971416741920 169778506250401 10 [(7633662407,9),(20719862995,8),(7516221895,7),(7633633735,7),(22900985877,7),(20485,4),(50331840,4),(285212689,4)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n132_u : E 25082033623 3999 10 [] := prove_rootFreeF n132_c (sm f130 (by decide +kernel) (sm f48 (by decide +kernel) (sm t91 (by decide +kernel) (sm t122 (by decide +kernel) (sm f119 (by decide +kernel) (sm t49 (by decide +kernel) (sm t40 (by decide +kernel) (sm f7 (by decide +kernel) ee)))))))) (rootsQ_all n132_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f132 : X 25082033623 3999 10 := fin n132_u
def t125 : X 27263078425 3999 6 := transportB [(33,34),(31,34),(27,28),(25,28),(19,22),(16,22),(15,19),(12,18),(7,10),(4,10),(3,7),(0,6)] (by decide +kernel) f51
abbrev n133_f (k : ℕ) (s : St) : Bool := !noptF 29444126427 436241995 29007884432 0xfffffffffffffffffffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev n133_L : List St := ((rootsQ 0xfffffffffffffffffffffffffffffffffffffffff (mkInpwF 29444126427 436241995 [(20719862995,8),(11995755200,7),(27263078425,7),(27917395610,7),(50331840,4),(285212689,4)] (inpA 3999)) (fun l => reqIn 29444126427 [] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffff 34905131040 41449044194 10 l)).map (fun l => (⟨0, Nat.sub 41449044194 (sumC l), l⟩ : St)))
abbrev n133_I : List W := [⟨27, 0x3fffffff12125242424a4849, 0x401004010040100401004011004010040100401, 0x3feffbfe02125242024a4848, 0x4010040100401007feffbfe02165342025a4c48, 16777280, 0, 16777280⟩, ⟨1728, 0xfffffffc0000000a484849490909292, 0x802008020080200802008028020080200802008, 0xff7fdff400000002484849490109292, 0x80200802ff7fdff4020080224a48c969010b29a, 1073745920, 0, 1073745920⟩, ⟨110592, 0x3ff0000000000000000020202004040000, 0x701c0701c0701c0701c0701c4912449124491244, 0x3e30000000000000000020202000040000, 0x701c073e30701c0701c0701c493264b1204d1244, 1090519041, 0, 1090519041⟩, ⟨452984832, 0xfffffffc000000000000000004949090929212524, 0x8020080200802008020080200080200802008020, 0xf7fdff7c000000000000000004949090129212504, 0xf7fdff7c2008020080200802049c929012b21a504, 262144, 0, 262144⟩, ⟨2181046402, 0xffc000000000000ffc00010302006060440c, 0x2288a2288a2288a2288a2288aa82a0a82a0a82a0a, 0xdd4000000000000dd4000101000040404404, 0x2288add48a2288a2288add48aa9290882c0c86e06, 1073745920, 0, 1073745920⟩, ⟨8724185608, 0x3ff003ff003ff003ff000001c3831a387163070, 0x40100401004010040100401000040100401004010, 0x2ff002ff002ff002ff000001c3821a386163060, 0x402ff402ff402ff402ff401001c7821a786167060, 1090519041, 0, 1090519041⟩, ⟨17448371216, 0xffc0000000ffc00000000000060440c0c08818180, 0x84611846118461184611846115214852148521485, 0x7b800000007b80000000000002040080c00818100, 0x7ba11846117ba1184611846113250892d40d39505, 16777280, 0, 16777280⟩]
abbrev n133_R : List St := [127].map (rootM 41449044194 n133_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n133_e : n133_L = n133_R := by decide +kernel
abbrev n133_Y1 : List St := (n133_R).flatMap (kidsL 29444126427 0xfffffffffffffffffffffffffffffffffffffffff 34905131040 9)
def n133_h2 : (n133_Y1.take 6).all (n133_f 9) = true := by decide +kernel
def n133_h3 : ((n133_Y1.drop 6).take 8).all (n133_f 9) = true := by decide +kernel
def n133_h4 : ((n133_Y1.drop 14).take 5).all (n133_f 9) = true := by decide +kernel
def n133_h5 : ((n133_Y1.drop 19).take 2).all (n133_f 9) = true := by decide +kernel
def n133_h6 : ((n133_Y1.drop 21).take 5).all (n133_f 9) = true := by decide +kernel
def n133_h7 : (n133_Y1.drop 26).all (n133_f 9) = true := by decide +kernel
def n133_h1 : (n133_R).all (n133_f 10) = true := expand_refute 29444126427 436241995 29007884432 0xfffffffffffffffffffffffffffffffffffffffff 34905131040 7 (n133_R) (by decide +kernel) (all_first n133_Y1 (n133_f 9) 6 n133_h2 (all_next n133_Y1 (n133_f 9) 6 8 n133_h3 (all_next n133_Y1 (n133_f 9) 14 5 n133_h4 (all_next n133_Y1 (n133_f 9) 19 2 n133_h5 (all_next n133_Y1 (n133_f 9) 21 5 n133_h6 n133_h7)))))
def n133_h0 : (n133_L).all (n133_f 10) = true := all_of_eq n133_e n133_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n133_c : checkNodeS 29444126427 436241995 29007884432 0xfffffffffffffffffffffffffffffffffffffffff 34905131040 41449044194 10 [(20719862995,8),(11995755200,7),(27263078425,7),(27917395610,7),(50331840,4),(285212689,4)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n133_u : E 29444126427 3999 10 [] := prove_rootFreeF n133_c (sm f48 (by decide +kernel) (sm t123 (by decide +kernel) (sm t125 (by decide +kernel) (sm t94 (by decide +kernel) (sm t40 (by decide +kernel) (sm f7 (by decide +kernel) ee)))))) (rootsQ_all n133_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f133 : X 29444126427 3999 10 := fin n133_u
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f134 : X 31625170973 3999 8 := xx (sm t125 (by decide +kernel) (sm t121 (by decide +kernel) ee)) (by decide +kernel)
abbrev n135_f (k : ℕ) (s : St) : Bool := !noptF 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev n135_L : List St := ((rootsQ 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (mkInpwF 68702961663 436260715 [(16357848015,11),(25082033623,11),(29444126427,11),(31625170973,9),(20719862995,8),(7516221895,7),(7633633735,7),(11995755200,7),(14176800781,7),(22900985877,7)] (inpA 3999)) (fun l => reqIn 68702961663 [] l && okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 677112629672417377 12 l)).map (fun l => (⟨0, Nat.sub 677112629672417377 (sumC l), l⟩ : St)))
abbrev n135_I : List W := [⟨63, 0xffffffffffffffff6186186082082083, 0x300030003000300030003000300030003000300030003000300032001200120012001, 0xfffcfffcfffcfffc4186186082080082, 0x3000300030003000300030003000300030003fffcfffcfffcfffc41873861a2090082, 4398046511104, 0, 4398046511104⟩, ⟨4032, 0xffffffffffffffffffff0000000000000000861861871c70c30c, 0x400040004000400040004000400040004000400040004000400040400040004000400, 0xfffbfffbfffbfffbfffb0000000000000000821861871870c30c, 0x40004000400040004fffbfffbfffbfffbfffb0004000400040004821865871870c70c, 18295873486454784, 0, 18295873486454784⟩, ⟨258048, 0xffffffff0000000000000000000000000000000000000820820800010410, 0x7800780078007800780078007800780078007800780078007800784092409240924092, 0xff87ff870000000000000000000000000000000000000820820800010400, 0x7800780078ff87ff8700780078007800780078007800780078007848b2c29a40934482, 68736253952, 0, 68736253952⟩, ⟨1056964608, 0xffffffffffff000000000000000000000000000000000000000000001041041061861860, 0x38003800380038003800380038003800380038003800380038003800920092009200920, 0xfc7ffc7ffc7f000000000000000000000000000000000000000000001041041060861040, 0xfc7ffc7ffc7f0380038003800380038003800380038003800380038019610d3068a61140, 1073741824, 0, 1073741824⟩, ⟨2181046402, 0xffff000000000000000000000000000000000000ffff000020820820a28a0820, 0x81408140814081408140814081408140814081408140814081408148410841084108410, 0xf7eb000000000000000000000000000000000000f7eb000020820820228a0820, 0x8140814f7eb081408140814081408140814081408140814f7eb0814a4928c30269a8c30, 18295873486454784, 0, 18295873486454784⟩, ⟨4362092804, 0xffff000000000000ffff000000000000000000008208000000010410, 0x110111011101110111011101110111011101110111011101110111011101110111011101, 0xeefe000000000000eefe000000000000000000008208000000000410, 0x1101110111011101eefe110111011101eefe110111011101110111019309110111001511, 4398063292416, 0, 4398063292416⟩, ⟨8724185608, 0xffff0000ffff000000000000ffff000000000000ffff000000001860a28a0820a28a, 0x200020002000200020002000200020002000200020002000200020000200020002000200, 0xdfff0000dfff000000000000dfff000000000000dfff000000001860a08a0820a08a, 0x2000dfff2000dfff200020002000dfff200020002000dfff200020001a60a08a0a20a08a, 18014468319477824, 0, 18014468319477824⟩, ⟨17448371216, 0xffff00000000000000000000ffff00000000000000000000000000000001041041041040, 0x402240224022402240224022402240224022402240224022402240222042204220422042, 0xbfdd00000000000000000000bfdd00000000000000000000000000000001041041041000, 0xbfdd40224022402240224022bfdd40224022402240224022402240222043245261463002, 285942816440321, 0, 285942816440321⟩, ⟨34896742432, 0xffff0000000000000000ffff0000000000004514514410400000, 0x824082408240824082408240824082408240824082408240824082404028402840284028, 0x7dbf00000000000000007dbf0000000000000514114410400000, 0x824082408240824082407dbf82408240824082407dbf824082408240053c116c50684028, 18300341342965825, 0, 18300341342965825⟩]
abbrev n135_R : List St := [255].map (rootM 677112629672417377 n135_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n135_e : n135_L = n135_R := by decide +kernel
abbrev n135_Y1 : List St := (n135_R).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 11)
abbrev n135_Y2 : List St := (n135_Y1.take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h3 : (n135_Y2.take 6).all (n135_f 10) = true := by decide +kernel
def n135_h4 : ((n135_Y2.drop 6).take 4).all (n135_f 10) = true := by decide +kernel
def n135_h5 : ((n135_Y2.drop 10).take 3).all (n135_f 10) = true := by decide +kernel
def n135_h6 : ((n135_Y2.drop 13).take 1).all (n135_f 10) = true := by decide +kernel
def n135_h7 : ((n135_Y2.drop 14).take 3).all (n135_f 10) = true := by decide +kernel
def n135_h8 : ((n135_Y2.drop 17).take 2).all (n135_f 10) = true := by decide +kernel
def n135_h9 : ((n135_Y2.drop 19).take 5).all (n135_f 10) = true := by decide +kernel
def n135_h10 : ((n135_Y2.drop 24).take 2).all (n135_f 10) = true := by decide +kernel
def n135_h11 : ((n135_Y2.drop 26).take 5).all (n135_f 10) = true := by decide +kernel
def n135_h12 : (n135_Y2.drop 31).all (n135_f 10) = true := by decide +kernel
def n135_h2 : (n135_Y1.take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 (n135_Y1.take 1) (by decide +kernel) (all_first n135_Y2 (n135_f 10) 6 n135_h3 (all_next n135_Y2 (n135_f 10) 6 4 n135_h4 (all_next n135_Y2 (n135_f 10) 10 3 n135_h5 (all_next n135_Y2 (n135_f 10) 13 1 n135_h6 (all_next n135_Y2 (n135_f 10) 14 3 n135_h7 (all_next n135_Y2 (n135_f 10) 17 2 n135_h8 (all_next n135_Y2 (n135_f 10) 19 5 n135_h9 (all_next n135_Y2 (n135_f 10) 24 2 n135_h10 (all_next n135_Y2 (n135_f 10) 26 5 n135_h11 n135_h12)))))))))
abbrev n135_Y13 : List St := ((n135_Y1.drop 1).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h14 : (n135_Y13.take 9).all (n135_f 10) = true := by decide +kernel
def n135_h15 : ((n135_Y13.drop 9).take 10).all (n135_f 10) = true := by decide +kernel
def n135_h16 : (n135_Y13.drop 19).all (n135_f 10) = true := by decide +kernel
def n135_h13 : ((n135_Y1.drop 1).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 1).take 1) (by decide +kernel) (all_first n135_Y13 (n135_f 10) 9 n135_h14 (all_next n135_Y13 (n135_f 10) 9 10 n135_h15 n135_h16))
abbrev n135_Y17 : List St := ((n135_Y1.drop 2).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h18 : (n135_Y17.take 4).all (n135_f 10) = true := by decide +kernel
def n135_h19 : ((n135_Y17.drop 4).take 4).all (n135_f 10) = true := by decide +kernel
def n135_h20 : ((n135_Y17.drop 8).take 2).all (n135_f 10) = true := by decide +kernel
def n135_h21 : ((n135_Y17.drop 10).take 3).all (n135_f 10) = true := by decide +kernel
def n135_h22 : ((n135_Y17.drop 13).take 1).all (n135_f 10) = true := by decide +kernel
def n135_h23 : ((n135_Y17.drop 14).take 1).all (n135_f 10) = true := by decide +kernel
def n135_h24 : ((n135_Y17.drop 15).take 3).all (n135_f 10) = true := by decide +kernel
def n135_h25 : ((n135_Y17.drop 18).take 2).all (n135_f 10) = true := by decide +kernel
def n135_h26 : ((n135_Y17.drop 20).take 7).all (n135_f 10) = true := by decide +kernel
def n135_h27 : ((n135_Y17.drop 27).take 2).all (n135_f 10) = true := by decide +kernel
def n135_h28 : (n135_Y17.drop 29).all (n135_f 10) = true := by decide +kernel
def n135_h17 : ((n135_Y1.drop 2).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 2).take 1) (by decide +kernel) (all_first n135_Y17 (n135_f 10) 4 n135_h18 (all_next n135_Y17 (n135_f 10) 4 4 n135_h19 (all_next n135_Y17 (n135_f 10) 8 2 n135_h20 (all_next n135_Y17 (n135_f 10) 10 3 n135_h21 (all_next n135_Y17 (n135_f 10) 13 1 n135_h22 (all_next n135_Y17 (n135_f 10) 14 1 n135_h23 (all_next n135_Y17 (n135_f 10) 15 3 n135_h24 (all_next n135_Y17 (n135_f 10) 18 2 n135_h25 (all_next n135_Y17 (n135_f 10) 20 7 n135_h26 (all_next n135_Y17 (n135_f 10) 27 2 n135_h27 n135_h28))))))))))
abbrev n135_Y29 : List St := ((n135_Y1.drop 3).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h30 : (n135_Y29.take 7).all (n135_f 10) = true := by decide +kernel
def n135_h31 : ((n135_Y29.drop 7).take 6).all (n135_f 10) = true := by decide +kernel
def n135_h32 : ((n135_Y29.drop 13).take 6).all (n135_f 10) = true := by decide +kernel
def n135_h33 : (n135_Y29.drop 19).all (n135_f 10) = true := by decide +kernel
def n135_h29 : ((n135_Y1.drop 3).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 3).take 1) (by decide +kernel) (all_first n135_Y29 (n135_f 10) 7 n135_h30 (all_next n135_Y29 (n135_f 10) 7 6 n135_h31 (all_next n135_Y29 (n135_f 10) 13 6 n135_h32 n135_h33)))
abbrev n135_Y34 : List St := ((n135_Y1.drop 4).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h35 : (n135_Y34.take 11).all (n135_f 10) = true := by decide +kernel
def n135_h36 : ((n135_Y34.drop 11).take 15).all (n135_f 10) = true := by decide +kernel
def n135_h37 : (n135_Y34.drop 26).all (n135_f 10) = true := by decide +kernel
def n135_h34 : ((n135_Y1.drop 4).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 4).take 1) (by decide +kernel) (all_first n135_Y34 (n135_f 10) 11 n135_h35 (all_next n135_Y34 (n135_f 10) 11 15 n135_h36 n135_h37))
abbrev n135_Y38 : List St := ((n135_Y1.drop 5).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h39 : (n135_Y38.take 6).all (n135_f 10) = true := by decide +kernel
def n135_h40 : ((n135_Y38.drop 6).take 8).all (n135_f 10) = true := by decide +kernel
def n135_h41 : ((n135_Y38.drop 14).take 6).all (n135_f 10) = true := by decide +kernel
def n135_h42 : ((n135_Y38.drop 20).take 7).all (n135_f 10) = true := by decide +kernel
def n135_h43 : (n135_Y38.drop 27).all (n135_f 10) = true := by decide +kernel
def n135_h38 : ((n135_Y1.drop 5).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 5).take 1) (by decide +kernel) (all_first n135_Y38 (n135_f 10) 6 n135_h39 (all_next n135_Y38 (n135_f 10) 6 8 n135_h40 (all_next n135_Y38 (n135_f 10) 14 6 n135_h41 (all_next n135_Y38 (n135_f 10) 20 7 n135_h42 n135_h43))))
abbrev n135_Y44 : List St := ((n135_Y1.drop 6).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h45 : (n135_Y44.take 7).all (n135_f 10) = true := by decide +kernel
def n135_h46 : ((n135_Y44.drop 7).take 1).all (n135_f 10) = true := by decide +kernel
def n135_h47 : ((n135_Y44.drop 8).take 3).all (n135_f 10) = true := by decide +kernel
def n135_h48 : ((n135_Y44.drop 11).take 6).all (n135_f 10) = true := by decide +kernel
def n135_h49 : (n135_Y44.drop 17).all (n135_f 10) = true := by decide +kernel
def n135_h44 : ((n135_Y1.drop 6).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 6).take 1) (by decide +kernel) (all_first n135_Y44 (n135_f 10) 7 n135_h45 (all_next n135_Y44 (n135_f 10) 7 1 n135_h46 (all_next n135_Y44 (n135_f 10) 8 3 n135_h47 (all_next n135_Y44 (n135_f 10) 11 6 n135_h48 n135_h49))))
abbrev n135_Y50 : List St := ((n135_Y1.drop 7).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h51 : (n135_Y50.take 8).all (n135_f 10) = true := by decide +kernel
def n135_h52 : ((n135_Y50.drop 8).take 3).all (n135_f 10) = true := by decide +kernel
def n135_h53 : ((n135_Y50.drop 11).take 6).all (n135_f 10) = true := by decide +kernel
def n135_h54 : ((n135_Y50.drop 17).take 4).all (n135_f 10) = true := by decide +kernel
def n135_h55 : (n135_Y50.drop 21).all (n135_f 10) = true := by decide +kernel
def n135_h50 : ((n135_Y1.drop 7).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 7).take 1) (by decide +kernel) (all_first n135_Y50 (n135_f 10) 8 n135_h51 (all_next n135_Y50 (n135_f 10) 8 3 n135_h52 (all_next n135_Y50 (n135_f 10) 11 6 n135_h53 (all_next n135_Y50 (n135_f 10) 17 4 n135_h54 n135_h55))))
abbrev n135_Y56 : List St := ((n135_Y1.drop 8).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h57 : (n135_Y56.take 7).all (n135_f 10) = true := by decide +kernel
def n135_h58 : ((n135_Y56.drop 7).take 7).all (n135_f 10) = true := by decide +kernel
def n135_h59 : ((n135_Y56.drop 14).take 8).all (n135_f 10) = true := by decide +kernel
def n135_h60 : ((n135_Y56.drop 22).take 6).all (n135_f 10) = true := by decide +kernel
def n135_h61 : (n135_Y56.drop 28).all (n135_f 10) = true := by decide +kernel
def n135_h56 : ((n135_Y1.drop 8).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 8).take 1) (by decide +kernel) (all_first n135_Y56 (n135_f 10) 7 n135_h57 (all_next n135_Y56 (n135_f 10) 7 7 n135_h58 (all_next n135_Y56 (n135_f 10) 14 8 n135_h59 (all_next n135_Y56 (n135_f 10) 22 6 n135_h60 n135_h61))))
abbrev n135_Y62 : List St := ((n135_Y1.drop 9).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h63 : (n135_Y62.take 2).all (n135_f 10) = true := by decide +kernel
def n135_h64 : ((n135_Y62.drop 2).take 3).all (n135_f 10) = true := by decide +kernel
def n135_h65 : ((n135_Y62.drop 5).take 6).all (n135_f 10) = true := by decide +kernel
def n135_h66 : ((n135_Y62.drop 11).take 3).all (n135_f 10) = true := by decide +kernel
def n135_h67 : ((n135_Y62.drop 14).take 3).all (n135_f 10) = true := by decide +kernel
def n135_h68 : (n135_Y62.drop 17).all (n135_f 10) = true := by decide +kernel
def n135_h62 : ((n135_Y1.drop 9).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 9).take 1) (by decide +kernel) (all_first n135_Y62 (n135_f 10) 2 n135_h63 (all_next n135_Y62 (n135_f 10) 2 3 n135_h64 (all_next n135_Y62 (n135_f 10) 5 6 n135_h65 (all_next n135_Y62 (n135_f 10) 11 3 n135_h66 (all_next n135_Y62 (n135_f 10) 14 3 n135_h67 n135_h68)))))
abbrev n135_Y69 : List St := ((n135_Y1.drop 10).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h70 : (n135_Y69.take 5).all (n135_f 10) = true := by decide +kernel
def n135_h71 : ((n135_Y69.drop 5).take 7).all (n135_f 10) = true := by decide +kernel
def n135_h72 : ((n135_Y69.drop 12).take 6).all (n135_f 10) = true := by decide +kernel
def n135_h73 : (n135_Y69.drop 18).all (n135_f 10) = true := by decide +kernel
def n135_h69 : ((n135_Y1.drop 10).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 10).take 1) (by decide +kernel) (all_first n135_Y69 (n135_f 10) 5 n135_h70 (all_next n135_Y69 (n135_f 10) 5 7 n135_h71 (all_next n135_Y69 (n135_f 10) 12 6 n135_h72 n135_h73)))
def n135_h74 : ((n135_Y1.drop 11).take 1).all (n135_f 11) = true := by decide +kernel
abbrev n135_Y75 : List St := ((n135_Y1.drop 12).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h76 : (n135_Y75.take 6).all (n135_f 10) = true := by decide +kernel
def n135_h77 : ((n135_Y75.drop 6).take 3).all (n135_f 10) = true := by decide +kernel
def n135_h78 : ((n135_Y75.drop 9).take 1).all (n135_f 10) = true := by decide +kernel
def n135_h79 : ((n135_Y75.drop 10).take 1).all (n135_f 10) = true := by decide +kernel
def n135_h80 : ((n135_Y75.drop 11).take 3).all (n135_f 10) = true := by decide +kernel
def n135_h81 : ((n135_Y75.drop 14).take 3).all (n135_f 10) = true := by decide +kernel
def n135_h82 : ((n135_Y75.drop 17).take 1).all (n135_f 10) = true := by decide +kernel
def n135_h83 : (n135_Y75.drop 18).all (n135_f 10) = true := by decide +kernel
def n135_h75 : ((n135_Y1.drop 12).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 12).take 1) (by decide +kernel) (all_first n135_Y75 (n135_f 10) 6 n135_h76 (all_next n135_Y75 (n135_f 10) 6 3 n135_h77 (all_next n135_Y75 (n135_f 10) 9 1 n135_h78 (all_next n135_Y75 (n135_f 10) 10 1 n135_h79 (all_next n135_Y75 (n135_f 10) 11 3 n135_h80 (all_next n135_Y75 (n135_f 10) 14 3 n135_h81 (all_next n135_Y75 (n135_f 10) 17 1 n135_h82 n135_h83)))))))
abbrev n135_Y84 : List St := ((n135_Y1.drop 13).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h85 : (n135_Y84.take 9).all (n135_f 10) = true := by decide +kernel
def n135_h86 : ((n135_Y84.drop 9).take 2).all (n135_f 10) = true := by decide +kernel
def n135_h87 : ((n135_Y84.drop 11).take 1).all (n135_f 10) = true := by decide +kernel
def n135_h88 : ((n135_Y84.drop 12).take 5).all (n135_f 10) = true := by decide +kernel
def n135_h89 : ((n135_Y84.drop 17).take 5).all (n135_f 10) = true := by decide +kernel
def n135_h90 : (n135_Y84.drop 22).all (n135_f 10) = true := by decide +kernel
def n135_h84 : ((n135_Y1.drop 13).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 13).take 1) (by decide +kernel) (all_first n135_Y84 (n135_f 10) 9 n135_h85 (all_next n135_Y84 (n135_f 10) 9 2 n135_h86 (all_next n135_Y84 (n135_f 10) 11 1 n135_h87 (all_next n135_Y84 (n135_f 10) 12 5 n135_h88 (all_next n135_Y84 (n135_f 10) 17 5 n135_h89 n135_h90)))))
abbrev n135_Y91 : List St := ((n135_Y1.drop 14).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h92 : (n135_Y91.take 9).all (n135_f 10) = true := by decide +kernel
def n135_h93 : ((n135_Y91.drop 9).take 6).all (n135_f 10) = true := by decide +kernel
def n135_h94 : ((n135_Y91.drop 15).take 7).all (n135_f 10) = true := by decide +kernel
def n135_h95 : (n135_Y91.drop 22).all (n135_f 10) = true := by decide +kernel
def n135_h91 : ((n135_Y1.drop 14).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 14).take 1) (by decide +kernel) (all_first n135_Y91 (n135_f 10) 9 n135_h92 (all_next n135_Y91 (n135_f 10) 9 6 n135_h93 (all_next n135_Y91 (n135_f 10) 15 7 n135_h94 n135_h95)))
abbrev n135_Y96 : List St := ((n135_Y1.drop 15).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h97 : (n135_Y96.take 8).all (n135_f 10) = true := by decide +kernel
def n135_h98 : ((n135_Y96.drop 8).take 4).all (n135_f 10) = true := by decide +kernel
def n135_h99 : (n135_Y96.drop 12).all (n135_f 10) = true := by decide +kernel
def n135_h96 : ((n135_Y1.drop 15).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 15).take 1) (by decide +kernel) (all_first n135_Y96 (n135_f 10) 8 n135_h97 (all_next n135_Y96 (n135_f 10) 8 4 n135_h98 n135_h99))
abbrev n135_Y100 : List St := ((n135_Y1.drop 16).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h101 : (n135_Y100.take 15).all (n135_f 10) = true := by decide +kernel
def n135_h102 : (n135_Y100.drop 15).all (n135_f 10) = true := by decide +kernel
def n135_h100 : ((n135_Y1.drop 16).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 16).take 1) (by decide +kernel) (all_first n135_Y100 (n135_f 10) 15 n135_h101 n135_h102)
abbrev n135_Y103 : List St := ((n135_Y1.drop 17).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h104 : (n135_Y103.take 7).all (n135_f 10) = true := by decide +kernel
def n135_h105 : ((n135_Y103.drop 7).take 7).all (n135_f 10) = true := by decide +kernel
def n135_h106 : ((n135_Y103.drop 14).take 4).all (n135_f 10) = true := by decide +kernel
def n135_h107 : (n135_Y103.drop 18).all (n135_f 10) = true := by decide +kernel
def n135_h103 : ((n135_Y1.drop 17).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 17).take 1) (by decide +kernel) (all_first n135_Y103 (n135_f 10) 7 n135_h104 (all_next n135_Y103 (n135_f 10) 7 7 n135_h105 (all_next n135_Y103 (n135_f 10) 14 4 n135_h106 n135_h107)))
abbrev n135_Y108 : List St := ((n135_Y1.drop 18).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h109 : (n135_Y108.take 3).all (n135_f 10) = true := by decide +kernel
def n135_h110 : ((n135_Y108.drop 3).take 2).all (n135_f 10) = true := by decide +kernel
def n135_h111 : ((n135_Y108.drop 5).take 4).all (n135_f 10) = true := by decide +kernel
def n135_h112 : (n135_Y108.drop 9).all (n135_f 10) = true := by decide +kernel
def n135_h108 : ((n135_Y1.drop 18).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 18).take 1) (by decide +kernel) (all_first n135_Y108 (n135_f 10) 3 n135_h109 (all_next n135_Y108 (n135_f 10) 3 2 n135_h110 (all_next n135_Y108 (n135_f 10) 5 4 n135_h111 n135_h112)))
abbrev n135_Y113 : List St := ((n135_Y1.drop 19).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h114 : (n135_Y113.take 5).all (n135_f 10) = true := by decide +kernel
def n135_h115 : ((n135_Y113.drop 5).take 4).all (n135_f 10) = true := by decide +kernel
def n135_h116 : ((n135_Y113.drop 9).take 5).all (n135_f 10) = true := by decide +kernel
def n135_h117 : (n135_Y113.drop 14).all (n135_f 10) = true := by decide +kernel
def n135_h113 : ((n135_Y1.drop 19).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 19).take 1) (by decide +kernel) (all_first n135_Y113 (n135_f 10) 5 n135_h114 (all_next n135_Y113 (n135_f 10) 5 4 n135_h115 (all_next n135_Y113 (n135_f 10) 9 5 n135_h116 n135_h117)))
def n135_h118 : ((n135_Y1.drop 20).take 1).all (n135_f 11) = true := by decide +kernel
def n135_h119 : ((n135_Y1.drop 21).take 2).all (n135_f 11) = true := by decide +kernel
def n135_h120 : ((n135_Y1.drop 23).take 1).all (n135_f 11) = true := by decide +kernel
abbrev n135_Y121 : List St := ((n135_Y1.drop 24).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h122 : (n135_Y121.take 8).all (n135_f 10) = true := by decide +kernel
def n135_h123 : ((n135_Y121.drop 8).take 14).all (n135_f 10) = true := by decide +kernel
def n135_h124 : (n135_Y121.drop 22).all (n135_f 10) = true := by decide +kernel
def n135_h121 : ((n135_Y1.drop 24).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 24).take 1) (by decide +kernel) (all_first n135_Y121 (n135_f 10) 8 n135_h122 (all_next n135_Y121 (n135_f 10) 8 14 n135_h123 n135_h124))
abbrev n135_Y125 : List St := ((n135_Y1.drop 25).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h126 : (n135_Y125.take 2).all (n135_f 10) = true := by decide +kernel
def n135_h127 : ((n135_Y125.drop 2).take 1).all (n135_f 10) = true := by decide +kernel
def n135_h128 : ((n135_Y125.drop 3).take 1).all (n135_f 10) = true := by decide +kernel
def n135_h129 : ((n135_Y125.drop 4).take 2).all (n135_f 10) = true := by decide +kernel
def n135_h130 : ((n135_Y125.drop 6).take 2).all (n135_f 10) = true := by decide +kernel
def n135_h131 : ((n135_Y125.drop 8).take 1).all (n135_f 10) = true := by decide +kernel
def n135_h132 : ((n135_Y125.drop 9).take 2).all (n135_f 10) = true := by decide +kernel
def n135_h133 : ((n135_Y125.drop 11).take 1).all (n135_f 10) = true := by decide +kernel
abbrev n135_Y134 : List St := ((n135_Y125.drop 12).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 9)
def n135_h135 : (n135_Y134.take 6).all (n135_f 9) = true := by decide +kernel
def n135_h136 : ((n135_Y134.drop 6).take 7).all (n135_f 9) = true := by decide +kernel
def n135_h137 : (n135_Y134.drop 13).all (n135_f 9) = true := by decide +kernel
def n135_h134 : ((n135_Y125.drop 12).take 1).all (n135_f 10) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 7 ((n135_Y125.drop 12).take 1) (by decide +kernel) (all_first n135_Y134 (n135_f 9) 6 n135_h135 (all_next n135_Y134 (n135_f 9) 6 7 n135_h136 n135_h137))
def n135_h138 : ((n135_Y125.drop 13).take 2).all (n135_f 10) = true := by decide +kernel
def n135_h139 : (n135_Y125.drop 15).all (n135_f 10) = true := by decide +kernel
def n135_h125 : ((n135_Y1.drop 25).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 25).take 1) (by decide +kernel) (all_first n135_Y125 (n135_f 10) 2 n135_h126 (all_next n135_Y125 (n135_f 10) 2 1 n135_h127 (all_next n135_Y125 (n135_f 10) 3 1 n135_h128 (all_next n135_Y125 (n135_f 10) 4 2 n135_h129 (all_next n135_Y125 (n135_f 10) 6 2 n135_h130 (all_next n135_Y125 (n135_f 10) 8 1 n135_h131 (all_next n135_Y125 (n135_f 10) 9 2 n135_h132 (all_next n135_Y125 (n135_f 10) 11 1 n135_h133 (all_next n135_Y125 (n135_f 10) 12 1 n135_h134 (all_next n135_Y125 (n135_f 10) 13 2 n135_h138 n135_h139))))))))))
abbrev n135_Y140 : List St := ((n135_Y1.drop 26).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h141 : (n135_Y140.take 5).all (n135_f 10) = true := by decide +kernel
def n135_h142 : ((n135_Y140.drop 5).take 6).all (n135_f 10) = true := by decide +kernel
def n135_h143 : ((n135_Y140.drop 11).take 2).all (n135_f 10) = true := by decide +kernel
def n135_h144 : ((n135_Y140.drop 13).take 1).all (n135_f 10) = true := by decide +kernel
def n135_h145 : (n135_Y140.drop 14).all (n135_f 10) = true := by decide +kernel
def n135_h140 : ((n135_Y1.drop 26).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 26).take 1) (by decide +kernel) (all_first n135_Y140 (n135_f 10) 5 n135_h141 (all_next n135_Y140 (n135_f 10) 5 6 n135_h142 (all_next n135_Y140 (n135_f 10) 11 2 n135_h143 (all_next n135_Y140 (n135_f 10) 13 1 n135_h144 n135_h145))))
abbrev n135_Y146 : List St := ((n135_Y1.drop 27).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h147 : (n135_Y146.take 6).all (n135_f 10) = true := by decide +kernel
def n135_h148 : ((n135_Y146.drop 6).take 6).all (n135_f 10) = true := by decide +kernel
def n135_h149 : (n135_Y146.drop 12).all (n135_f 10) = true := by decide +kernel
def n135_h146 : ((n135_Y1.drop 27).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 27).take 1) (by decide +kernel) (all_first n135_Y146 (n135_f 10) 6 n135_h147 (all_next n135_Y146 (n135_f 10) 6 6 n135_h148 n135_h149))
def n135_h150 : ((n135_Y1.drop 28).take 1).all (n135_f 11) = true := by decide +kernel
abbrev n135_Y151 : List St := ((n135_Y1.drop 29).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h152 : (n135_Y151.take 3).all (n135_f 10) = true := by decide +kernel
def n135_h153 : ((n135_Y151.drop 3).take 2).all (n135_f 10) = true := by decide +kernel
def n135_h154 : ((n135_Y151.drop 5).take 2).all (n135_f 10) = true := by decide +kernel
def n135_h155 : ((n135_Y151.drop 7).take 4).all (n135_f 10) = true := by decide +kernel
def n135_h156 : (n135_Y151.drop 11).all (n135_f 10) = true := by decide +kernel
def n135_h151 : ((n135_Y1.drop 29).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 29).take 1) (by decide +kernel) (all_first n135_Y151 (n135_f 10) 3 n135_h152 (all_next n135_Y151 (n135_f 10) 3 2 n135_h153 (all_next n135_Y151 (n135_f 10) 5 2 n135_h154 (all_next n135_Y151 (n135_f 10) 7 4 n135_h155 n135_h156))))
def n135_h157 : ((n135_Y1.drop 30).take 1).all (n135_f 11) = true := by decide +kernel
def n135_h158 : ((n135_Y1.drop 31).take 1).all (n135_f 11) = true := by decide +kernel
abbrev n135_Y159 : List St := ((n135_Y1.drop 32).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h160 : (n135_Y159.take 1).all (n135_f 10) = true := by decide +kernel
def n135_h161 : ((n135_Y159.drop 1).take 1).all (n135_f 10) = true := by decide +kernel
def n135_h162 : ((n135_Y159.drop 2).take 2).all (n135_f 10) = true := by decide +kernel
def n135_h163 : ((n135_Y159.drop 4).take 1).all (n135_f 10) = true := by decide +kernel
def n135_h164 : ((n135_Y159.drop 5).take 1).all (n135_f 10) = true := by decide +kernel
def n135_h165 : ((n135_Y159.drop 6).take 2).all (n135_f 10) = true := by decide +kernel
def n135_h166 : ((n135_Y159.drop 8).take 1).all (n135_f 10) = true := by decide +kernel
def n135_h167 : ((n135_Y159.drop 9).take 1).all (n135_f 10) = true := by decide +kernel
abbrev n135_Y168 : List St := ((n135_Y159.drop 10).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 9)
def n135_h169 : (n135_Y168.take 5).all (n135_f 9) = true := by decide +kernel
def n135_h170 : ((n135_Y168.drop 5).take 6).all (n135_f 9) = true := by decide +kernel
def n135_h171 : (n135_Y168.drop 11).all (n135_f 9) = true := by decide +kernel
def n135_h168 : ((n135_Y159.drop 10).take 1).all (n135_f 10) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 7 ((n135_Y159.drop 10).take 1) (by decide +kernel) (all_first n135_Y168 (n135_f 9) 5 n135_h169 (all_next n135_Y168 (n135_f 9) 5 6 n135_h170 n135_h171))
def n135_h172 : ((n135_Y159.drop 11).take 2).all (n135_f 10) = true := by decide +kernel
def n135_h173 : ((n135_Y159.drop 13).take 2).all (n135_f 10) = true := by decide +kernel
def n135_h174 : (n135_Y159.drop 15).all (n135_f 10) = true := by decide +kernel
def n135_h159 : ((n135_Y1.drop 32).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 32).take 1) (by decide +kernel) (all_first n135_Y159 (n135_f 10) 1 n135_h160 (all_next n135_Y159 (n135_f 10) 1 1 n135_h161 (all_next n135_Y159 (n135_f 10) 2 2 n135_h162 (all_next n135_Y159 (n135_f 10) 4 1 n135_h163 (all_next n135_Y159 (n135_f 10) 5 1 n135_h164 (all_next n135_Y159 (n135_f 10) 6 2 n135_h165 (all_next n135_Y159 (n135_f 10) 8 1 n135_h166 (all_next n135_Y159 (n135_f 10) 9 1 n135_h167 (all_next n135_Y159 (n135_f 10) 10 1 n135_h168 (all_next n135_Y159 (n135_f 10) 11 2 n135_h172 (all_next n135_Y159 (n135_f 10) 13 2 n135_h173 n135_h174)))))))))))
abbrev n135_Y175 : List St := ((n135_Y1.drop 33).take 1).flatMap (kidsL 68702961663 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 10)
def n135_h176 : (n135_Y175.take 9).all (n135_f 10) = true := by decide +kernel
def n135_h177 : ((n135_Y175.drop 9).take 2).all (n135_f 10) = true := by decide +kernel
def n135_h178 : ((n135_Y175.drop 11).take 1).all (n135_f 10) = true := by decide +kernel
def n135_h179 : (n135_Y175.drop 12).all (n135_f 10) = true := by decide +kernel
def n135_h175 : ((n135_Y1.drop 33).take 1).all (n135_f 11) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 8 ((n135_Y1.drop 33).take 1) (by decide +kernel) (all_first n135_Y175 (n135_f 10) 9 n135_h176 (all_next n135_Y175 (n135_f 10) 9 2 n135_h177 (all_next n135_Y175 (n135_f 10) 11 1 n135_h178 n135_h179)))
def n135_h180 : ((n135_Y1.drop 34).take 1).all (n135_f 11) = true := by decide +kernel
def n135_h181 : ((n135_Y1.drop 35).take 1).all (n135_f 11) = true := by decide +kernel
def n135_h182 : ((n135_Y1.drop 36).take 5).all (n135_f 11) = true := by decide +kernel
def n135_h183 : (n135_Y1.drop 41).all (n135_f 11) = true := by decide +kernel
def n135_h1 : (n135_R).all (n135_f 12) = true := expand_refute 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 9 (n135_R) (by decide +kernel) (all_first n135_Y1 (n135_f 11) 1 n135_h2 (all_next n135_Y1 (n135_f 11) 1 1 n135_h13 (all_next n135_Y1 (n135_f 11) 2 1 n135_h17 (all_next n135_Y1 (n135_f 11) 3 1 n135_h29 (all_next n135_Y1 (n135_f 11) 4 1 n135_h34 (all_next n135_Y1 (n135_f 11) 5 1 n135_h38 (all_next n135_Y1 (n135_f 11) 6 1 n135_h44 (all_next n135_Y1 (n135_f 11) 7 1 n135_h50 (all_next n135_Y1 (n135_f 11) 8 1 n135_h56 (all_next n135_Y1 (n135_f 11) 9 1 n135_h62 (all_next n135_Y1 (n135_f 11) 10 1 n135_h69 (all_next n135_Y1 (n135_f 11) 11 1 n135_h74 (all_next n135_Y1 (n135_f 11) 12 1 n135_h75 (all_next n135_Y1 (n135_f 11) 13 1 n135_h84 (all_next n135_Y1 (n135_f 11) 14 1 n135_h91 (all_next n135_Y1 (n135_f 11) 15 1 n135_h96 (all_next n135_Y1 (n135_f 11) 16 1 n135_h100 (all_next n135_Y1 (n135_f 11) 17 1 n135_h103 (all_next n135_Y1 (n135_f 11) 18 1 n135_h108 (all_next n135_Y1 (n135_f 11) 19 1 n135_h113 (all_next n135_Y1 (n135_f 11) 20 1 n135_h118 (all_next n135_Y1 (n135_f 11) 21 2 n135_h119 (all_next n135_Y1 (n135_f 11) 23 1 n135_h120 (all_next n135_Y1 (n135_f 11) 24 1 n135_h121 (all_next n135_Y1 (n135_f 11) 25 1 n135_h125 (all_next n135_Y1 (n135_f 11) 26 1 n135_h140 (all_next n135_Y1 (n135_f 11) 27 1 n135_h146 (all_next n135_Y1 (n135_f 11) 28 1 n135_h150 (all_next n135_Y1 (n135_f 11) 29 1 n135_h151 (all_next n135_Y1 (n135_f 11) 30 1 n135_h157 (all_next n135_Y1 (n135_f 11) 31 1 n135_h158 (all_next n135_Y1 (n135_f 11) 32 1 n135_h159 (all_next n135_Y1 (n135_f 11) 33 1 n135_h175 (all_next n135_Y1 (n135_f 11) 34 1 n135_h180 (all_next n135_Y1 (n135_f 11) 35 1 n135_h181 (all_next n135_Y1 (n135_f 11) 36 5 n135_h182 n135_h183))))))))))))))))))))))))))))))))))))
def n135_h0 : (n135_L).all (n135_f 12) = true := all_of_eq n135_e n135_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n135_c : checkNodeS 68702961663 436260715 68266700948 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 677112629672417377 12 [(16357848015,11),(25082033623,11),(29444126427,11),(31625170973,9),(20719862995,8),(7516221895,7),(7633633735,7),(11995755200,7),(14176800781,7),(22900985877,7)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n135_u : E 68702961663 3999 12 [] := prove_rootFreeF n135_c (sm f131 (by decide +kernel) (sm f132 (by decide +kernel) (sm f133 (by decide +kernel) (sm f134 (by decide +kernel) (sm f48 (by decide +kernel) (sm t91 (by decide +kernel) (sm t122 (by decide +kernel) (sm t123 (by decide +kernel) (sm t124 (by decide +kernel) (sm f119 (by decide +kernel) ee)))))))))) (rootsQ_all n135_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f135 : X 68702961663 3999 12 := fin n135_u
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f136 : X 68719476735 3991 13 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f137 : X 68719476735 3999 13 := fin (sp 16515072 (by decide +kernel) f136 (zz (sm f135 (by decide +kernel) ee) (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f138 : X 68719476735 4063 13 := fin (sp 1090785345 (by decide +kernel) f137 (zz (sm f129 (by decide +kernel) ee) (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f139 : X 68719476735 4095 13 := fin (sp 67645734912 (by decide +kernel) f138 (zz (sm f109 (by decide +kernel) ee) (by decide +kernel)))

lemma main_refute : SubRefute CELL_FULL 13 := subRefute_of_all (subRefuteFrom_mono (by decide +kernel) f139)

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (440455019 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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

section Wit
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 10]⟩,
      ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.or, [6, 11]⟩,
      ⟨GateOp.or, [1, 9]⟩,
      ⟨GateOp.or, [4, 14]⟩,
      ⟨GateOp.or, [12, 16]⟩,
      ⟨GateOp.or, [3, 16]⟩,
      ⟨GateOp.or, [8, 9]⟩,
      ⟨GateOp.or, [7, 15]⟩,
      ⟨GateOp.and, [17, 20]⟩,
      ⟨GateOp.and, [13, 19]⟩,
      ⟨GateOp.and, [12, 18]⟩,
      ⟨GateOp.or, [22, 23]⟩,
      ⟨GateOp.or, [21, 24]⟩], 25⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide

end Wit

theorem engine_credit_davidmacro_V_meta_125261_k14_Apache2 : True := trivial

end PEqualNP.Outside.V_meta_125246__k14_aux

theorem PEqualNP.Outside.V_meta_125246__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 440455019 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 440455019 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_125246__k14_aux.wit, PEqualNP.Outside.V_meta_125246__k14_aux.legal, PEqualNP.Outside.V_meta_125246__k14_aux.earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_125246__k14_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
