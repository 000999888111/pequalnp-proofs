import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_125029__k14_aux
theorem engine_credit_Doraneko80_V_meta_124854__k14_Apache2 : True := trivial

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Bool → Finset α → Prop
  | 0, _, av => goal ∈ av
  | k + 1, cn, av => build k cn av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k cn (insert z av)) ∨
      (cn = true ∧ ∃ a ∈ av, ∃ z ∈ uop a, build k false (insert z av))

def reachAv : ℕ → Bool → Bool → Finset α → Finset α → Prop
  | 0, cn0, cn, av0, av => (cn = true → cn0 = true) ∧ av ⊆ av0
  | u + 1, cn0, cn, av0, av => reachAv u cn0 cn av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u cn0 cn (insert z av0) av) ∨
      (cn0 = true ∧ ∃ a ∈ av0, ∃ z ∈ uop a, reachAv u false cn (insert z av0) av)

def stepOk (cn cn' : Bool) (A : Finset α) (z : α) : Prop :=
  (cn' = cn ∧ ∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨
  (cn = true ∧ cn' = false ∧ ∃ a, A = {a} ∧ z ∈ uop a)

def liveStep (cn : Bool) (s : Finset α) (z : α) (cn' : Bool) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop cn cn' A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : Bool → List α → Finset α → Prop
  | _, [], s => s = {goal}
  | cn, z :: zs, s => ∃ cn' s', liveStep bop uop cn s z cn' s' ∧ liveTrace cn' zs s'

variable {bop uop goal}

lemma stepOk_cn_le {cn cn' : Bool} {A : Finset α} {z : α} (h : stepOk bop uop cn cn' A z) :
    cn' = true → cn = true := by
  rcases h with ⟨rfl, _⟩ | ⟨h1, h2, _⟩
  · exact id
  · intro h'; rw [h2] at h'; exact Bool.noConfusion h'

theorem build_mono {k n : ℕ} {cn : Bool} {av : Finset α} (h : build bop uop goal k cn av) (hle : k ≤ n) :
    build bop uop goal n cn av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_cn_mono {k : ℕ} {cn1 cn2 : Bool} {av : Finset α}
    (h : build bop uop goal k cn1 av) (hc : cn1 = true → cn2 = true) :
    build bop uop goal k cn2 av := by
  induction k generalizing av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hcn1, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨hc hcn1, a, ha, z, hz, tail⟩)

theorem build_subset {k : ℕ} {cn : Bool} {av1 av2 : Finset α} (h : build bop uop goal k cn av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k cn av2 := by
  induction k generalizing cn av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hcn, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨hcn, a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem liveTrace_cn_mono {cn1 cn2 : Bool} {zs : List α} {s : Finset α}
    (h : liveTrace bop uop goal cn1 zs s) (hc : cn1 = true → cn2 = true) :
    liveTrace bop uop goal cn2 zs s := by
  induction zs generalizing cn1 cn2 s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨cn', s', ⟨A, rest, hok, hout, hs, hs'⟩, htl⟩
    rcases hok with ⟨rfl, a, b, hab, rfl, hz⟩ | ⟨h1, rfl, a, rfl, hz⟩
    · exact ⟨cn2, s', ⟨{a, b}, rest, Or.inl ⟨rfl, a, b, hab, rfl, hz⟩, hout, hs, hs'⟩, ih htl hc⟩
    · exact ⟨false, s', ⟨{a}, rest, Or.inr ⟨hc h1, rfl, a, rfl, hz⟩, hout, hs, hs'⟩, htl⟩

theorem reachAv_subset_right {u : ℕ} {cn0 cn : Bool} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u cn0 cn av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u cn0 cn av0 av2 := by
  induction u generalizing cn0 av0 with
  | zero => exact ⟨h.1, hsub.trans h.2⟩
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hcn0, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨hcn0, a, ha, z, hz, ih tail⟩)

theorem reachAv_cn_right {u : ℕ} {cn0 cn1 cn2 : Bool} {av0 av : Finset α}
    (h : reachAv bop uop u cn0 cn1 av0 av) (hc : cn2 = true → cn1 = true) :
    reachAv bop uop u cn0 cn2 av0 av := by
  induction u generalizing cn0 av0 with
  | zero => exact ⟨fun h2 => h.1 (hc h2), h.2⟩
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hcn0, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨hcn0, a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u m : ℕ} {cn0 cn : Bool} {av0 av : Finset α}
    (hr : reachAv bop uop u cn0 cn av0 av) (hb : build bop uop goal m cn av) :
    build bop uop goal (u + m) cn0 av0 := by
  induction u generalizing cn0 av0 with
  | zero => simpa using build_subset (build_cn_mono hb hr.1) hr.2
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨hcn0, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨hcn0, a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {u : ℕ} {cn0 cn : Bool} {av0 av : Finset α} (h : reachAv bop uop u cn0 cn av0 av) :
    reachAv bop uop (u + 1) cn0 cn av0 av := Or.inl h

theorem reachAv_snoc_bop {u : ℕ} {cn0 cn : Bool} {av0 av : Finset α} (h : reachAv bop uop u cn0 cn av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) cn0 cn av0 (insert z av) := by
  induction u generalizing cn0 av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h.2 ha, b, h.2 hb, hab, z, hz, ⟨h.1, Finset.insert_subset_insert z h.2⟩⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨hcn0, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨hcn0, x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u : ℕ} {cn0 : Bool} {av0 av : Finset α} (h : reachAv bop uop u cn0 true av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) cn0 false av0 (insert z av) := by
  induction u generalizing cn0 av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨h.1 rfl, a, h.2 ha, z, hz, ⟨fun hf => Bool.noConfusion hf, Finset.insert_subset_insert z h.2⟩⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨hcn0, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨hcn0, x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u : ℕ} {cn0 cn cn' : Bool} {av0 s s' : Finset α} {z : α}
    (hr : reachAv bop uop u cn0 cn av0 s) (hs : liveStep bop uop cn s z cn' s') :
    reachAv bop uop (u + 1) cn0 cn' av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨rfl, a, b, hab, rfl, hz⟩ | ⟨rfl, rfl, a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem compress_trace {k : ℕ} {cn : Bool} {av : Finset α} (h : build bop uop goal k cn av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal cn zs s := by
  induction k generalizing cn av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hcn, a, ha, z, hz, tail⟩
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
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, cn, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨rfl, a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, liveTrace_cn_mono htr (fun hf => Bool.noConfusion hf)⟩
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
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, false, insert z rest,
          ⟨{a}, rest, Or.inr ⟨hcn, rfl, a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {cn : Bool} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal cn zs s) :
    build bop uop goal zs.length cn s := by
  induction zs generalizing cn s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨cn', s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨rfl, a, b, hab, rfl, hz⟩ | ⟨rfl, rfl, a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨rfl, a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)

theorem liveTrace_card {cn : Bool} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal cn zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing cn s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨cn', s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨_, a, b, _, rfl, _⟩ | ⟨_, _, a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {cn : Bool} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal cn zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing cn s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨cn', s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ := ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨_, a, b, _, rfl, hz⟩ | ⟨_, _, a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_mon_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal false zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨cn', s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    rcases hok with ⟨rfl, a, b, _, rfl, hz⟩ | ⟨hf, _⟩
    · obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · exact Bool.noConfusion hf

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {cn : Bool} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal cn zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing cn s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨cn', s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨_, a, b, _, rfl, hz⟩ | ⟨_, _, a, rfl, _⟩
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

theorem liveTrace_has_uop_card (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {cn : Bool} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal cn zs s)
    (hno : ∀ w ∈ s, ¬ D w) : s.card ≤ zs.length := by
  have hc := liveTrace_card h
  by_contra hgt
  have heq : s.card = zs.length + 1 := by omega
  obtain ⟨w, hw, hD⟩ := liveTrace_tight D hd hbop h heq
  exact hno w hw hD

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPor (ls : ℕ) (cn : Bool) (s : Finset ℕ) (z : ℕ) (cn' : Bool) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop cn cn' A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor : Bool → ℕ → List ℕ → Finset ℕ → Prop
  | _, _, [], s => s = {goal}
  | cn, ls, z :: zs, s => ∃ cn' s', liveStepPor bop uop ls cn s z cn' s' ∧ livePor cn' z zs s'

variable {bop uop goal}

theorem livePor_to_trace {cn : Bool} {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal cn ls zs s) :
    liveTrace bop uop goal cn zs s := by
  induction zs generalizing cn ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨cn', s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨cn', s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩

theorem livePor_tight_false {cn : Bool} {ls : ℕ} {zs : List ℕ} {s : Finset ℕ}
    (h : livePor bop uop goal cn ls zs s) (hc : s.card = zs.length + 1) :
    livePor bop uop goal false ls zs s := by
  induction zs generalizing cn ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨cn', s', ⟨A, rest, hok, hpor, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card (livePor_to_trace htl)
    rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨_, a, b, hab, rfl, hz⟩ | ⟨_, _, a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      exact ⟨false, insert z rest, ⟨{a, b}, rest, Or.inl ⟨rfl, a, b, hab, rfl, hz⟩, hpor, hout, rfl, rfl⟩, ih htl hcard'⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

lemma swap_or_shorten {cn0 cn1 cn2 : Bool} {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStep bop uop cn0 s0 z1 cn1 s1) (h2 : liveStep bop uop cn1 s1 z2 cn2 s2)
    (hnot : ¬ liveStepPor bop uop z1 cn1 s1 z2 cn2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop cn0 s' z1 cn1 s2) ∨
    (z2 < z1 ∧ ∃ cnm sm, liveStep bop uop cn0 s0 z2 cnm sm ∧ liveStep bop uop cnm sm z1 cn2 s2) := by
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
    have hswap_ok : ∃ cnm, stepOk bop uop cn0 cnm A2 z2 ∧ stepOk bop uop cnm cn2 A1 z1 := by
      rcases hok1 with ⟨rfl, a1, b1, h1ne, h1A, h1z⟩ | ⟨rfl, rfl, a1, h1A, h1z⟩
      · rcases hok2 with ⟨rfl, a2, b2, h2ne, h2A, h2z⟩ | ⟨rfl, rfl, a2, h2A, h2z⟩
        · exact ⟨cn2, Or.inl ⟨rfl, a2, b2, h2ne, h2A, h2z⟩, Or.inl ⟨rfl, a1, b1, h1ne, h1A, h1z⟩⟩
        · exact ⟨false, Or.inr ⟨rfl, rfl, a2, h2A, h2z⟩, Or.inl ⟨rfl, a1, b1, h1ne, h1A, h1z⟩⟩
      · rcases hok2 with ⟨rfl, a2, b2, h2ne, h2A, h2z⟩ | ⟨hf, _⟩
        · exact ⟨true, Or.inl ⟨rfl, a2, b2, h2ne, h2A, h2z⟩, Or.inr ⟨rfl, rfl, a1, h1A, h1z⟩⟩
        · exact Bool.noConfusion hf
    obtain ⟨cnm, hok2', hok1'⟩ := hswap_ok
    refine ⟨hlt, cnm, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2', hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1', ?_, ?_, ?_⟩⟩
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

def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Bool → Finset ℕ → Bool → Finset ℕ → Prop
  | [], cn0, s0, cn, s => cn = cn0 ∧ s = s0
  | z :: zs, cn0, s0, cn, s => ∃ cnm sm, liveStep bop uop cn0 s0 z cnm sm ∧ traceReach bop uop zs cnm sm cn s

lemma traceReach_append {p q : List ℕ} {cn0 cn1 cn2 : Bool} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p cn0 s0 cn1 s1) (h2 : traceReach bop uop q cn1 s1 cn2 s2) :
    traceReach bop uop (p ++ q) cn0 s0 cn2 s2 := by
  induction p generalizing cn0 s0 with
  | nil => obtain ⟨rfl, rfl⟩ := h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨cnm, sm, hs, htr⟩
    exact ⟨cnm, sm, hs, ih htr⟩

lemma traceReach_snoc {p : List ℕ} {cn0 cn1 cn2 : Bool} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : traceReach bop uop p cn0 s0 cn1 s1) (h2 : liveStep bop uop cn1 s1 z cn2 s2) :
    traceReach bop uop (p ++ [z]) cn0 s0 cn2 s2 :=
  traceReach_append h1 ⟨cn2, s2, h2, rfl, rfl⟩

lemma traceReach_to_liveTrace {p q : List ℕ} {cn0 cn1 : Bool} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p cn0 s0 cn1 s1) (h2 : liveTrace bop uop goal cn1 q s1) :
    liveTrace bop uop goal cn0 (p ++ q) s0 := by
  induction p generalizing cn0 s0 with
  | nil => obtain ⟨rfl, rfl⟩ := h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨cnm, sm, hs, htr⟩
    exact ⟨cnm, sm, hs, ih htr⟩

lemma traceReach_reachAv {p : List ℕ} {cn0 cn : Bool} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p cn0 s0 cn s) :
    reachAv bop uop p.length cn0 cn av0 s := by
  have h0 : reachAv bop uop 0 cn0 cn0 av0 s0 := ⟨id, hsub⟩
  have go : ∀ (p : List ℕ) (u : ℕ) (cn1 cn2 : Bool) (s1 s2 : Finset ℕ),
      reachAv bop uop u cn0 cn1 av0 s1 → traceReach bop uop p cn1 s1 cn2 s2 →
      reachAv bop uop (u + p.length) cn0 cn2 av0 s2 := by
    intro p; induction p with
    | nil => intro u cn1 cn2 s1 s2 hr ⟨he1, he2⟩; subst he1; subst he2; simpa using hr
    | cons z p ih =>
      intro u cn1 cn2 s1 s2 hr ⟨cnm, sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) cnm cn2 sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 cn0 cn s0 s h0 h

lemma suffix_por_of_min {t : ℕ} {cn0 : Bool} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal cn0 zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal cn0 ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (cn : Bool) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx cn0 s0 cn s →
      liveTrace bop uop goal cn sfx s →
      livePor bop uop goal cn (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx cn s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx cn s heq_full hlen hreach htr
    rcases htr with ⟨cn_next, s_next, hst2, htr_tl⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) cn s z2 cn_next s_next := by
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
        have hsplit : ∃ cn_prev s_prev,
            traceReach bop uop prev_rev.reverse cn0 s0 cn_prev s_prev ∧ liveStep bop uop cn_prev s_prev z1 cn s := by
          rw [hp] at hreach
          have go : ∀ L cn_cur s_cur, traceReach bop uop (L ++ [z1]) cn_cur s_cur cn s →
              ∃ cn_prev s_prev, traceReach bop uop L cn_cur s_cur cn_prev s_prev ∧ liveStep bop uop cn_prev s_prev z1 cn s := by
            intro L; induction L with
            | nil =>
              intro cn_cur s_cur hr
              simp only [List.nil_append] at hr
              unfold traceReach at hr
              rcases hr with ⟨cnm, sm, hs1, hsm⟩
              unfold traceReach at hsm
              obtain ⟨rfl, rfl⟩ := hsm
              exact ⟨cn_cur, s_cur, ⟨rfl, rfl⟩, hs1⟩
            | cons u us ihp =>
              intro cn_cur s_cur hr
              change ∃ cnm sm, liveStep bop uop cn_cur s_cur u cnm sm ∧ traceReach bop uop (us ++ [z1]) cnm sm cn s at hr
              rcases hr with ⟨cnm, sm, hsu, htr_u⟩
              obtain ⟨cn_prev, s_prev, htr_p, hst1⟩ := ihp cnm sm htr_u
              exact ⟨cn_prev, s_prev, ⟨cnm, sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse cn0 s0 hreach
        obtain ⟨cn_prev, s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, cnm, sm, hst_a, hst_b⟩
        · have hr_av : reachAv bop uop prev_rev.reverse.length cn0 cn_prev av0 s' :=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have hcn_le : cn_next = true → cn = true := by
            rcases hst2 with ⟨_, _, hok2, _, _, _⟩; exact stepOk_cn_le hok2
          have htr_short : liveTrace bop uop goal cn_prev (z1 :: sfx) s' :=
            ⟨cn, s_next, hst_short, liveTrace_cn_mono htr_tl hcn_le⟩
          have hb_tl : build bop uop goal (1 + sfx.length) cn_prev s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) cn0 av0 :=
            reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : liveTrace bop uop goal cn0 ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨cnm, sm, hst_a, ⟨cn_next, s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) cn0 s0 cn_next s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) cn_next s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨cn_next, s_next, hpor2, htl_por⟩

theorem exists_min_por {k : ℕ} {cn0 : Bool} {av0 : Finset ℕ} (h : build bop uop goal k cn0 av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal cn0 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal cn0 zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal cn0 zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal cn0 zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal cn0 xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] cn0 s rfl hzs_len ⟨rfl, rfl⟩ htr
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
    ∀ (zs : List ℕ) (cn : Bool) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target cn zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (target &&& M') m cn av := by
  intro zs; induction zs with
  | nil =>
    intro cn s av htr hinv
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
    intro cn s av htr hinv
    rcases htr with ⟨cn', s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨rfl, a, b, hab, rfl, hz⟩ | ⟨rfl, rfl, a, rfl, hz⟩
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
        obtain ⟨m', hm', hb'⟩ := ih cn' (insert z rest) av htl hinv'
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
          obtain ⟨m', hm', hbm'⟩ := ih cn' (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih cn' (insert z rest) (insert (z &&& M') av) htl hinv'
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
        obtain ⟨m', hm', hb'⟩ := ih false (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, build_cn_mono hb' (fun hf => Bool.noConfusion hf)⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih false (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, build_cn_mono hb' (fun hf => Bool.noConfusion hf)⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih false (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨rfl, a', ha', z &&& M', hz', hb'⟩)⟩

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
  cn : Bool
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

def reach1W (target ngoal : ℕ) (cn : Bool) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) cn))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (cell target ngoal : ℕ) (cn : Bool) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) cn))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
             (Bool.rec (motive := fun _ => Bool) false
               (orB (Nat.beq ab ngoal)
               (orB (Nat.beq aob ngoal)
                 (st (Nat.xor cell a.tt) fun na =>
                  st (Nat.xor cell b.tt) fun nb =>
                    orB (Nat.beq (Nat.land na b.tt) target)
                    (orB (Nat.beq (Nat.lor na b.tt) target)
                    (orB (Nat.beq (Nat.land a.tt nb) target)
                         (Nat.beq (Nat.lor a.tt nb) target))))))
               cn)))))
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

def bOneG (m60 guard : ℕ) (d : Bool) (maxNext maxNextB sz : ℕ) (next : ℕ → ℕ → List W → Bool)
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
          (Nat.ble (Nat.sub sz 1) maxNextB))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNextB))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNextB))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNextB)))))

def bOneL (cell m60 guard : ℕ) (d : Bool) (maxNext maxNextB sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (bOneG m60 guard d maxNext maxNextB sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext maxNextB sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (bOneL cell m60 guard d maxNext maxNextB sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (porOk ls a.tt b.tt tt)

def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext maxNextB sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext maxNextB sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext maxNextB sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut

def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext maxNextB sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext maxNextB sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOneG (m60 guard : ℕ) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (ncuts false post)) zs0) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ a.s0) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))

def uOneL (cell m60 guard : ℕ) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (uOneG m60 guard maxNext sz next a preCut pre post tt pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def uOne (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (uOneL cell m60 guard maxNext sz pz next ws a preCut pre post tt)
      (porOk1 ls a.tt tt)

def uAux (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut a.s0)) true
        (uOne cell m60 guard maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut

def stepF (cell target m60 guard : ℕ) (nk : ℕ) (next : Bool → ℕ → ℕ → List W → Bool)
    (cn : Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false
            (bOuter cell m60 guard false maxNext maxNext sz ls pz (next false) ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Bool.rec (motive := fun _ => Bool)
            (orB
              (bOuter cell m60 guard true maxNext
                (Bool.rec (motive := fun _ => ℕ) nk maxNext (Nat.beq (ncuts false ws) m60))
                sz ls pz (next true) ws ws [] 0)
              (uAux cell m60 guard maxNext sz ls pz (next false) ws ws [] 0))
            (Bool.rec (motive := fun _ => Bool) false
              (bOuter cell m60 guard false maxNext maxNext sz ls pz (next false) ws ws [] 0)
              (Nat.beq (ncuts false ws) m60))
            (Nat.beq sz (Nat.succ maxNext)))
          cn)

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → Bool → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => Bool → ℕ → ℕ → List W → Bool)
    (fun _ _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => Bool → ℕ → ℕ → List W → Bool)
        (fun cn _ _ ws => reach1W target ngoal cn ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => Bool → ℕ → ℕ → List W → Bool)
            (fun cn _ _ ws => reach2W cell target ngoal cn ws)
            (fun k2 _ => stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)

def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)

def keepChk (m60 : ℕ) (cn_next chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨cn_next, ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨cn_next, ls, pz, c⟩] else [])
  else [⟨cn_next, ls, pz, c⟩]

theorem callChk_eq (m60 : ℕ) (cn_next chkT chkS : Bool) (next : Bool → ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS (next cn_next) ls pz c =
      (keepChk m60 cn_next chkT chkS ls pz c).any (fun s => next s.cn s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp

def kidsBOne (cell m60 guard : ℕ) (d cn_next : Bool) (maxNext maxNextB sz ls pz : ℕ) (ws : List W)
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
  (if Nat.ble (Nat.sub sz 1) maxNextB && Nat.beq baseZ m60 then keepChk m60 cn_next false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNextB && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 cn_next (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNextB && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 cn_next (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNextB && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 cn_next (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])

def kidsBInner (cell m60 guard : ℕ) (d cn_next : Bool) (maxNext maxNextB sz ls pz : ℕ) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d cn_next maxNext maxNextB sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d cn_next maxNext maxNextB sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d cn_next maxNext maxNextB sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)

def kidsBOuter (cell m60 guard : ℕ) (d cn_next : Bool) (maxNext maxNextB sz ls pz : ℕ) (ws : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d cn_next maxNext maxNextB sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d cn_next maxNext maxNextB sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts false post)) zs0
  (if Nat.ble sz maxNext && Nat.beq baseZ m60 then [⟨false, tt, pz0, nw :: r⟩] else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ a.s0) m60
   then [⟨false, tt, pza, nw :: a :: r⟩] else [])

def kidsU (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut a.s0)

def kidsL (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if !st0.cn || Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then
      kidsBOuter cell m60 guard false false maxNext maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
    else []
  else
    let maxNextB := if Nat.beq (ncuts false st0.ws) m60 then maxNext else nk
    kidsBOuter cell m60 guard true true maxNext maxNextB sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell m60 guard maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem bOne_eq (cell m60 guard : ℕ) (d cn_next : Bool) (maxNext maxNextB sz ls pz : ℕ)
    (next : Bool → ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext maxNextB sz ls pz (next cn_next) ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d cn_next maxNext maxNextB sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.cn s.ls s.pz s.ws) := by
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

theorem bInner_eq (cell m60 guard : ℕ) (d cn_next : Bool) (maxNext maxNextB sz ls pz : ℕ)
    (next : Bool → ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext maxNextB sz ls pz (next cn_next) ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d cn_next maxNext maxNextB sz ls pz ws a sa pre rem mid pmCut).any
          (fun s => next s.cn s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext maxNextB sz ls pz (next cn_next) ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext maxNextB sz ls pz (next cn_next) ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext maxNextB sz ls pz (next cn_next) ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d cn_next maxNext maxNextB sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.cn s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d cn_next maxNext maxNextB sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.cn s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (cell m60 guard : ℕ) (d cn_next : Bool) (maxNext maxNextB sz ls pz : ℕ)
    (next : Bool → ℕ → ℕ → List W → Bool) (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext maxNextB sz ls pz (next cn_next) ws rem pre preCut =
        (kidsBOuter cell m60 guard d cn_next maxNext maxNextB sz ls pz ws rem pre preCut).any
          (fun s => next s.cn s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext maxNextB sz ls pz (next cn_next) ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext maxNextB sz ls pz (next cn_next) ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d cn_next maxNext maxNextB sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.cn s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next : Bool → ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard maxNext sz ls pz (next false) ws a preCut pre post =
      (kidsUOne cell m60 guard maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.cn s.ls s.pz s.ws) := by
  unfold uOne uOneL uOneG kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq]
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
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any,
          List.any_cons, List.any_nil, Bool.or_false, hd, Bool.and_assoc]

theorem uAux_eq (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next : Bool → ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard maxNext sz ls pz (next false) ws rem pre preCut =
        (kidsU cell m60 guard maxNext sz ls pz ws rem pre preCut).any (fun s => next s.cn s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard maxNext sz ls pz (next false) ws post (a :: pre) (Nat.lor preCut a.s0)) true
      (uOne cell m60 guard maxNext sz ls pz (next false) ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.cn s.ls s.pz s.ws) <;> simp

theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (next : Bool → ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk next st0.cn st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL cell m60 guard nk st0).any (fun s => next s.cn s.ls s.pz s.ws)) := by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases st0.cn
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or]
    cases Nat.beq (ncuts false st0.ws) m60 <;> simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_or]
    cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
    · simp only [Bool.false_eq_true, ↓reduceIte, List.any_append]
    · simp only [↓reduceIte]
      cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.cn s.ls s.pz s.ws) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) s.cn s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.cn s.ls s.pz s.ws = true
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) c.cn c.ls c.pz c.ws)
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
    {cn : Bool} {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target cn zs (ws.map W.tt).toFinset) :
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

lemma ncuts0_of_live_false {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target false zs (ws.map W.tt).toFinset) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_mon_separates (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h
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

lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {cn : Bool} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target cn zs (ws.map W.tt).toFinset)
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
    ∀ (zs : List ℕ) (cn : Bool) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target cn zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro cn s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro cn s htr hc
    rcases htr with ⟨cn', s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨rfl, a, b, hab, rfl, hz⟩ | ⟨rfl, rfl, a, rfl, hz⟩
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
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih cn' (insert z rest) htl ht_eq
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
    {k : ℕ} {cn : Bool} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target cn zs (ws.map W.tt).toFinset)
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
        liveTrace_slack1_split hp zs cn (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma reach1W_complete {M target : ℕ} {cn : Bool} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target cn zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W target (M ^^^ target) cn ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨cn', s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {target} at htl
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨rfl, a, b, hab, rfl, hz⟩ | ⟨rfl, rfl, a, rfl, hz⟩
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

lemma reach2W_complete {M target : ℕ} {cn : Bool} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target cn zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W M target (M ^^^ target) cn ws = true := by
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
      rcases h with ⟨cn1, s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨cn2, s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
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
        rcases hok1 with ⟨_, a, _, _, rfl, _⟩ | ⟨_, _, a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        rcases hok1 with ⟨rfl, a, b, hab, rfl, hz1⟩ | ⟨rfl, rfl, a, rfl, hz1⟩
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
          rcases hok2 with ⟨rfl, u, v, huv, rfl, hz2⟩ | ⟨hf, _⟩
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
          · exact Bool.noConfusion hf
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨rfl, a, b, hab, rfl, hz1⟩ | ⟨rfl, rfl, a, rfl, hz1⟩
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
          rcases hok2 with ⟨rfl, u, v, huv, rfl, hz2⟩ | ⟨rfl, rfl, u, rfl, hz2⟩
          · simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
            have hz1_uv : z1 = u ∨ z1 = v := by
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
          · simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
          have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨rfl, u, v, huv, rfl, hz2⟩ | ⟨hf, _⟩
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
          · exact Bool.noConfusion hf
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨_, a, b, hab, rfl, hz1⟩ | ⟨_, _, a, rfl, _⟩
        · rcases hok2 with ⟨_, u, v, huv, rfl, hz2⟩ | ⟨_, _, u, rfl, _⟩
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
            rcases hok2 with ⟨_, u, v, huv, rfl, _⟩ | ⟨_, _, u, rfl, _⟩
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

def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (cn0 : Bool) (k : ℕ) (cn : Bool) (pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u cn0 cn (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_cn_right {avM_fn : ℕ → Finset ℕ} {lanes : List (ℕ × ℕ)} {cn0 cn1 cn2 : Bool} {k pz : ℕ} {ws : List W}
    (h : LaneInv avM_fn lanes cn0 k cn1 pz ws) (hc : cn2 = true → cn1 = true) :
    LaneInv avM_fn lanes cn0 k cn2 pz ws :=
  ⟨h.1, fun l hl => let ⟨h62, u, av, hr, hav, heq⟩ := h.2 l hl; ⟨h62, u, av, reachAv_cn_right hr hc, hav, heq⟩⟩

lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {cn0 : Bool}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) cn0 (avM_fn p.1))
    {k pz : ℕ} {cn : Bool} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes cn0 k cn pz ws)
    (htr : liveTrace (bopM M) (uopM M) target cn zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs cn (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAv_build hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega

lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d cn_next : Bool} {maxNext maxNextB sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d cn_next maxNext maxNextB sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d cn_next maxNext maxNextB sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d cn_next maxNext maxNextB sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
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

lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d cn_next : Bool} {maxNext maxNextB sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d cn_next maxNext maxNextB sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d cn_next maxNext maxNextB sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d cn_next maxNext maxNextB sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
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

lemma mem_kidsU_app {cell m60 guard : ℕ} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut (ncuts false l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut y.s0) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, wsep, lor_eq, Nat.or_assoc] using hc

lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq

lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {cn0 cn : Bool} {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes cn0 (k + 1) cn pz ws)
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
    LaneInv avM_fn lanes cn0 k cn pz' cws ∧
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
        reachAv (bopM M_l) (uopM M_l) u' cn0 cn (avM_fn M_l) av' ∧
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
    {cn0 : Bool}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes cn0 (k + 1) true pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes cn0 k false pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' cn0 false (avM_fn M_l) av' ∧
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
      · refine ⟨u + 1, av, reachAv_snoc_noop (reachAv_cn_right hr_av (fun hf => Bool.noConfusion hf)), ?_, by omega⟩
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
      refine ⟨u, av, reachAv_cn_right hr_av (fun hf => Bool.noConfusion hf), ?_, by omega⟩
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

lemma exists_unsep_pair_of_ncuts0_ne {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hne : ncuts false ws ≠ 2 ^ pairs.length - 1) :
    ∃ r, ∃ hr : r < pairs.length,
      ∀ w ∈ ws, ¬ (w.tt.testBit pairs[r].1 = true ∧ w.tt.testBit pairs[r].2 = false) := by
  by_contra hall
  apply hne
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hex : ∃ w ∈ ws, w.tt.testBit pairs[r].1 = true ∧ w.tt.testBit pairs[r].2 = false := by
      by_contra hno
      apply hall
      exact ⟨r, hr, fun w hw hd => hno ⟨w, hw, hd⟩⟩
    obtain ⟨w, hw, h1, h2⟩ := hex
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, h1, h2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {cn0 : Bool}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) cn0 (avM_fn p.1))
    {k ls pz : ℕ} {cn : Bool} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes cn0 (k + 3) cn pz ws)
    (hpor : livePor (bopM M) (uopM M) target cn ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨cn, ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes cn0 (k + 2) c.cn c.pz c.ws ∧
        livePor (bopM M) (uopM M) target c.cn c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨cn', s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := livePor_to_trace htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (cn_n chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cn_n, cls, cpz, cws⟩ ∈ keepChk m60 cn_n chkT chkS cls cpz cws := by
      intro cn_n chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hok with ⟨rfl, a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨rfl, rfl, a_tt, rfl, hz⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d cn_n : Bool} {maxNextB : ℕ} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (cn_n = true → cn' = true) →
          livePor (bopM M) (uopM M) target cn_n z zs' (insert z rest) →
          (insert z rest).card ≤ maxNextB →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d cn_n (k + 3) maxNextB ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes cn0 (k + 2) c.cn c.pz c.ws ∧
              livePor (bopM M) (uopM M) target c.cn c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d cn_n maxNextB a b l0 l1 post hws hset hz' hpor_ab hcn_n htl_por_n hcard_max hcut_c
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
        have hinv_n : LaneInv avM_fn lanes cn0 (k + 3) cn_n pz ws := laneInv_cn_right hinv hcn_n
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv_n hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ maxNextB := by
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
            have hlen_c : (nw :: r).length ≤ maxNextB := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c]; exact hcard_max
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
            have hlen_c : (nw :: b :: r).length ≤ maxNextB := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c]; exact hcard_max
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
            have hlen_c : (nw :: a :: r).length ≤ maxNextB := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c]; exact hcard_max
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
            have hlen_c : (nw :: a :: b :: r).length ≤ maxNextB := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c]; exact hcard_max
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInv avM_fn lanes cn0 (k + 2) cn_n cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ livePor_to_trace htl_por_n) hle'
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
        have hbin : ⟨cn_n, z, cpz, cws⟩ ∈ kidsBOne M m60 gd d cn_n (k + 3) maxNextB ws.length ls pz ws a b (wsep d a) (wsep d b)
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
            have hle_b : Nat.ble (Nat.sub ws.length 1) maxNextB = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ maxNextB; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk cn_n false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length maxNextB = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk cn_n (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length maxNextB = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk cn_n (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) maxNextB = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk cn_n (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨cn_n, z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d cn_n (k + 3) maxNextB ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨cn_n, z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d cn_n (k + 3) maxNextB ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨cn_n, z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨cn_n, z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por_n⟩
      have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr hlt))
      have hcard_k3 : (insert z rest).card ≤ k + 3 := by rw [Finset.card_insert_of_notMem hzr]; omega
      unfold kidsL; dsimp only; simp only [lenW_eq]
      by_cases hmon : (!cn' || Nat.beq ws.length (k + 4)) = true
      · simp only [hmon, ↓reduceIte]
        by_cases hcut0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
        · simp only [hcut0, ↓reduceIte]
          have htl_por_f : livePor (bopM M) (uopM M) target false z zs' (insert z rest) := by
            rcases Bool.or_eq_true_iff.mp hmon with hcnf | htight
            · have hcf : cn' = false := by simpa using hcnf
              subst hcf; exact htl_por
            · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
              have hwr : ws.length ≤ rest.card + 2 := by
                rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
                have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
                have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
              have hcard_tl : (insert z rest).card = zs'.length + 1 := by
                rw [Finset.card_insert_of_notMem hzr]; omega
              exact livePor_tight_false htl_por hcard_tl
          have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
              (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
            intro cws _ hwfc hfc
            exact ncuts0_of_live_false hp hwfc (hfc ▸ livePor_to_trace htl_por_f)
          obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · exact go hws hs hz hpor_pair (fun hf => Bool.noConfusion hf) htl_por_f hcard_k3 hcut_child
          · exact go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
              (fun hf => Bool.noConfusion hf) htl_por_f hcard_k3 hcut_child
        · exfalso
          rcases Bool.or_eq_true_iff.mp hmon with hcnf | htight
          · have hcf : cn' = false := by simpa using hcnf
            subst hcf
            exact hcut0 (Nat.beq_eq.mpr (ncuts0_of_live_false hp hwf htr))
          · exact hcut0 (Nat.beq_eq.mpr (ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)))
      · rw [if_neg hmon]
        have hcnt : cn' = true := by
          cases hc' : cn'
          · simp [hc'] at hmon
          · rfl
        subst hcnt
        have hcard_maxB : (insert z rest).card ≤
            (if Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true then Nat.succ (k + 2) else k + 2) := by
          by_cases hm0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
          · simp only [hm0, ↓reduceIte]; exact hcard_k3
          · rw [if_neg hm0]
            have hne0 : ncuts false ws ≠ 2 ^ pairs.length - 1 := fun he => hm0 (Nat.beq_eq.mpr he)
            obtain ⟨r, hr, hno⟩ := exists_unsep_pair_of_ncuts0_ne hwf hne0
            have hpr := hp _ (List.getElem_mem hr)
            have hno_s : ∀ t ∈ (ws.map W.tt).toFinset, ¬ (t.testBit pairs[r].1 = true ∧ t.testBit pairs[r].2 = false) := by
              intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hno w hw
            have hno_tl : ∀ t ∈ insert z rest, ¬ (t.testBit pairs[r].1 = true ∧ t.testBit pairs[r].2 = false) := by
              intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
              · intro hdz
                rcases bopM_mon M pairs[r].1 pairs[r].2 wa.tt wb.tt _ hz hdz with ha' | hb'
                · exact hno wa hwa_in ha'
                · exact hno wb hwb_in hb'
              · exact hno_s t (hs ▸ Finset.mem_union_right _ ht')
            have hc_le := liveTrace_has_uop_card (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
              ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl_tr hno_tl
            omega
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair id htl_por hcard_maxB
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            id htl_por hcard_maxB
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
      have hcut : ncuts false cws = m60 := ncuts0_of_live_false hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts false l0)) (ncuts false post) = ncuts false r := by
        simp [r, ncuts_append]
      have hun : ⟨false, z, cpz, cws⟩ ∈ kidsUOne M m60 gd (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts false l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts false l0)) (ncuts false post)) (Nat.land a.hi a.s1) =
            wsep false nw ||| ncuts false r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep false nw ||| ncuts false r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte, List.mem_singleton]
          rfl
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          have hcut_b : Nat.beq (Nat.lor (wsep false nw ||| ncuts false r) a.s0) m60 = true := by
            rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
            apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor, wsep]
            cases nw.s0.testBit i <;> cases (ncuts false r).testBit i <;> cases a.s0.testBit i <;> rfl
          simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte, List.mem_singleton]
          rfl
      have hmem_un : ⟨false, z, cpz, cws⟩ ∈ kidsU M m60 gd (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨false, z, cpz, cws⟩ ∈ kidsU M m60 gd (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨false, z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; dsimp only; simp only [lenW_eq]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [Bool.not_true, hne_cap, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨false, z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {cn0 : Bool}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) cn0 (avM_fn p.1)) :
    ∀ (k : ℕ) (cn : Bool) (ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes cn0 k cn pz ws →
      livePor (bopM M) (uopM M) target cn ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k cn ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro cn ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro cn ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro cn ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro cn ls pz zs ws hnd hwf hinv hpor hle
        change stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) cn ls pz ws = true
        have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨cn, ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.cn c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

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

local instance : DecidableEq GateOp := lineDegreeGateOpDecEq

def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 19280968448

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k true (avM M)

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
        (g.op = GateOp.not ∧ ∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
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
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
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
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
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
    ∀ (cn : Bool) (L : ℕ) (W : List (List Bool)) (av : Finset ℕ),
      (gs.filter fun g => decide (g.op = GateOp.not)).length ≤ (if cn then 1 else 0) →
      (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length cn av := by
  induction gs with
  | nil =>
    intro cn L W av _ _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro cn L W av hnot hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    have hnot_tl : (gs.filter fun g => decide (g.op = GateOp.not)).length ≤ (if cn then 1 else 0) := by
      have hsub : (gs.filter fun g => decide (g.op = GateOp.not)).length ≤
          ((g :: gs).filter fun g => decide (g.op = GateOp.not)).length := by
        cases hd : decide (g.op = GateOp.not) <;> simp [List.filter_cons, hd]
      exact le_trans hsub hnot
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨hgnot, a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) cn (L + 1) _ av hnot_tl hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) cn (L + 1) _ (insert z av) hnot_tl hl' hN' hinv' o ho⟩)
    · have hdec : decide (g.op = GateOp.not) = true := decide_eq_true hgnot
      have hflt : ((g :: gs).filter fun g => decide (g.op = GateOp.not)).length =
          (gs.filter fun g => decide (g.op = GateOp.not)).length + 1 := by
        simp [List.filter_cons, hdec]
      rw [hflt] at hnot
      have hcn : cn = true := by
        cases cn
        · simp at hnot
        · rfl
      have hnot0 : (gs.filter fun g => decide (g.op = GateOp.not)).length ≤ (if false then 1 else 0) := by
        rw [hcn] at hnot; simp at hnot ⊢; omega
      have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨hcn, a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) false (L + 1) _ (insert z av) hnot0 hl' hN' hinv' o ho⟩)

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (19280968448 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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


theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (cn : Bool) (s : Finset Nat) :
    build (bopM m) (uopM m) g k cn s →
    build (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k cn (s.image (permGateWord xs)) := by
  let f := permGateWord xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : Nat} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing cn s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨hcn,a,ha,z,hz,next⟩)
    · exact Or.inl (ih cn s skip)
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih cn _ next
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨hcn, f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih false _ next

def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefuteFrom (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k true (avMA M A)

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
    ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) true 0 zs S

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
      (fun l => (⟨true, 0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.cn s.ls s.pz s.ws) = true) :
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
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) true (avMA p.1 A) := by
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
  have hpor' : livePor (bopM M) (uopM M) target true 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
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
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes true K true (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, ⟨id, Finset.Subset.refl _⟩, ?_, by omega⟩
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
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K true 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨true, 0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K true 0 (binit - sumC l) l = true at h2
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
      (fun l => (⟨true, 0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.cn s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K := by
  refine subRefuteFrom_of_rootFree (prove_rootFree (req := []) hchk hL ?_)
  rw [filter_reqIn_nil]; exact hRoots

theorem transportA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : permGateWord xs M = M')
    (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMA M A).image (permGateWord xs) = avMA M' A')
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  intro hb
  have hb' := permGateWord_build xs M (TARGET_FULL &&& M) k true (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'

theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨true, 0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.cn s.ls s.pz s.ws) = true) :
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
      (fun l => (⟨true, 0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.cn s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) (checkNodeA_mk hchk) hL hRoots

theorem prove_submatAS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨true, 0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.cn s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  prove_submatA (checkNodeA_mk hchk) hL hRoots

theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨true, 0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.cn s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots

theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl

theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)

theorem subRefuteFrom_weaken {M k1 k2 : ℕ} {A A' : List ℕ}
    (h' : SubRefuteFrom M A' k2)
    (hA : A.all (fun a => A'.contains a) = true) (hk : Nat.ble k1 k2 = true) :
    SubRefuteFrom M A k1 :=
  fun hb => subRefuteFrom_mono hA h' (build_mono hb (Nat.ble_eq.mp hk))

def avList (M : ℕ) (A : List ℕ) : List ℕ :=
  (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)

def checkTransportASub (xs : List (ℕ × ℕ)) (M M' : ℕ) (A A' : List ℕ) : Bool :=
  Nat.beq (permGateWord xs M) M' &&
  Nat.beq (permGateWord xs (Nat.land TARGET_FULL M)) (Nat.land TARGET_FULL M') &&
  ((avList M A).map (permGateWord xs)).all (fun x => (avList M' A').contains x)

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

theorem transportASub (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hchk : checkTransportASub xs M M' A A' = true)
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  unfold checkTransportASub at hchk
  simp only [Bool.and_eq_true, Nat.beq_eq, land_eq, List.all_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨hM, hT⟩, h12⟩ := hchk
  intro hb
  have hb' := permGateWord_build xs M (TARGET_FULL &&& M) k true (avMA M A) hb
  rw [hM, hT] at hb'
  apply h
  refine build_subset hb' (fun y hy => ?_)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact mem_avList_iff_mem_avMA.mp (h12 _ (List.mem_map.mpr ⟨x, mem_avList_iff_mem_avMA.mpr hx, rfl⟩))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s0 : SubRefuteFrom 22554084693 (inpA 3838) 7 := prove_submatAS (target := 18254921984) (ngoal := 4299162709) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1 : SubRefuteFrom 39738149221 (inpA 3838) 7 := prove_submatAS (target := 1075054848) (ngoal := 38663094373) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2 : SubRefuteFrom 55848209716 (inpA 3838) 6 := prove_submatAS (target := 17180920064) (ngoal := 38667289652) (m60 := 4294967295) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3 : SubRefuteFrom 56922213749 (inpA 3838) 9 := prove_submatAS (target := 18254924032) (ngoal := 38667289717) (m60 := 0xfffffffffffffff) (guard := 133152) (binit := 141409) (lanes := [(22554084693,8),(39738149221,8),(55848209716,7)]) (by decide +kernel) (bc s0 (bc s1 (bc s2 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s4 : SubRefuteFrom 57811406197 (inpA 3838) 10 := prove_submatAS (target := 19144116480) (ngoal := 38667289717) (m60 := 0xfffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(56922213749,10)]) (by decide +kernel) (bc s3 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s5 : SubRefuteFrom 57811623285 (inpA 3838) 11 := prove_submatAS (target := 19144120576) (ngoal := 38667502709) (m60 := 0x7fffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(57811406197,11)]) (by decide +kernel) (bc s4 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s6 : SubRefuteFrom 59992968695 (inpA 3838) 11 := prove_submatAS (target := 19144640768) (ngoal := 40848327927) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(57811406197,11)]) (by decide +kernel) (bc s4 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s7 : SubRefuteFrom 374867350 (inpA 3838) 7 := prove_submatAS (target := 337117440) (ngoal := 37749910) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s8 : SubRefuteFrom 647495718 (inpA 3838) 5 := prove_submatAS (target := 605552640) (ngoal := 41943078) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s9 : SubRefuteFrom 9963942 (inpA 3838) 5 := transportASub [(28,27),(27,24),(24,22),(24,21),(24,18),(18,25),(22,17),(21,16),(16,26),(17,29),(18,15),(17,14),(16,13),(15,12),(14,11),(13,10),(12,9),(11,19),(10,8),(9,7),(8,20),(7,23),(1,5)] (M' := 647495718) (A' := inpA 3838) (by decide +kernel) s8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s10 : SubRefuteFrom 13634868 (inpA 3838) 4 := prove_submatAS (target := 1050880) (ngoal := 12583988) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s11 : SubRefuteFrom 374865942 (inpA 3838) 5 := transportASub [(28,29),(22,23),(4,5)] (M' := 647495718) (A' := inpA 3838) (by decide +kernel) s8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s12 : SubRefuteFrom 920128950 (inpA 3838) 9 := prove_submatAS (target := 873990400) (ngoal := 46138550) (m60 := 0x7fffffffffffffff) (guard := 545392672) (binit := 596785377) (lanes := [(374867350,8),(647495718,6),(9963942,6),(13634868,5),(374865942,6)]) (by decide +kernel) (bc s7 (bc s8 (bc s9 (bc s10 (bc s11 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s13 : SubRefuteFrom 920350134 (inpA 3838) 10 := prove_submatAS (target := 873998592) (ngoal := 46351542) (m60 := 0xffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(920128950,10)]) (by decide +kernel) (bc s12 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s14 : SubRefuteFrom 937393655 (inpA 3838) 11 := prove_submatAS (target := 891042048) (ngoal := 46351607) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(920350134,11)]) (by decide +kernel) (bc s13 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s15 : SubRefuteFrom 59070447095 (inpA 3838) 11 := prove_submatAS (target := 18255460608) (ngoal := 40814986487) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(56922213749,10)]) (by decide +kernel) (bc s3 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s16 : SubRefuteFrom 58902408630 (inpA 3838) 11 := prove_submatAS (target := 18053867776) (ngoal := 40848540854) (m60 := 0x7fffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(920350134,11)]) (by decide +kernel) (bc s13 ball_nil) (by decide +kernel)
lemma s17 : SubRefuteFrom 23997186070 (inpA 3838) 7 := transportASub [(34,30),(30,35),(30,31),(18,28),(20,23),(18,27),(23,26),(20,25),(20,8),(6,11),(18,24),(11,22),(8,21),(6,19),(11,17),(8,16),(6,15),(11,14),(8,13),(6,12),(8,10),(6,9),(6,7),(4,0),(0,5),(0,1)] (M' := 39738149221) (A' := inpA 3838) (by decide +kernel) s1
lemma s18 : SubRefuteFrom 374956054 (inpA 3838) 7 := transportASub [(34,33),(33,31),(31,29),(31,28),(29,27),(29,26),(28,11),(27,25),(26,8),(25,6),(22,23),(18,19),(6,35),(6,16),(11,32),(8,30),(6,15),(11,14),(8,13),(6,12),(8,10),(6,9),(6,7),(4,5),(0,1)] (M' := 39738149221) (A' := inpA 3838) (by decide +kernel) s1
abbrev L19 : List (ℕ × ℕ) := [(23997186070,8),(374956054,8)]
abbrev I19 : List W := mkInpwA 23997276182 17516994560 L19 (inpA 3838)
abbrev f19 (k : ℕ) (s : St) : Bool := !noptF 23997276182 17516994560 6480281622 0x3fffffffffffff 2080 k s.cn s.ls s.pz s.ws
abbrev r19 : List St := (I19.sublists.filter (okRoot 0x3fffffffffffff 2080 2145 9)).map (fun l => ⟨true, 0, Nat.sub 2145 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c19 : checkNodeS 23997276182 17516994560 6480281622 0x3fffffffffffff 2080 2145 9 L19 = true := by decide +kernel
def o19k : List St := (r19).flatMap (kidsL 23997276182 0x3fffffffffffff 2080 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o19s_0 : ((o19k).take 21).all (f19 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o19s_d1 : ((o19k).drop 21).all (f19 8) = true := by decide +kernel
lemma o19s : (o19k).all (f19 8) = true := all_first (o19k) (f19 8) 21 o19s_0 o19s_d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o19 : (r19).all (f19 9) = true := expand_refute 23997276182 17516994560 6480281622 0x3fffffffffffff 2080 6 (r19) (by decide +kernel) o19s
lemma s19 : SubRefuteFrom 23997276182 (inpA 3838) 9 := prove_submatAS c19 (bc s17 (bc s18 ball_nil)) o19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s20 : SubRefuteFrom 58902405174 (inpA 3838) 10 := prove_submatAS (target := 18053865472) (ngoal := 40848539702) (m60 := 0x7ffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(23997276182,10)]) (by decide +kernel) (bc s19 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s21 : SubRefuteFrom 59993190455 (inpA 3838) 11 := prove_submatAS (target := 19144650752) (ngoal := 40848539703) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(58902405174,11)]) (by decide +kernel) (bc s20 ball_nil) (by decide +kernel)
lemma s22 : SubRefuteFrom 647651366 (inpA 3838) 7 := transportASub [(34,33),(33,31),(31,28),(28,27),(29,11),(28,26),(27,25),(26,8),(25,6),(18,19),(6,35),(6,17),(6,16),(11,32),(8,30),(6,15),(11,14),(8,13),(6,12),(8,10),(6,9),(6,7),(0,1)] (M' := 39738149221) (A' := inpA 3838) (by decide +kernel) s1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s23 : SubRefuteFrom 42540625959 (inpA 3838) 9 := prove_submatAS (target := 1696346112) (ngoal := 40844279847) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(647651366,8)]) (by decide +kernel) (bc s22 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s24 : SubRefuteFrom 42540468711 (inpA 3838) 9 := prove_submatAS (target := 1696336128) (ngoal := 40844132583) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(39738149221,8)]) (by decide +kernel) (bc s1 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s25 : SubRefuteFrom 41886317031 (inpA 3838) 9 := prove_submatAS (target := 1075591424) (ngoal := 40810725607) (m60 := 0xffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s26 : SubRefuteFrom 40359057765 (inpA 3838) 9 := prove_submatAS (target := 1695815936) (ngoal := 38663241829) (m60 := 0x1ffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(39738149221,8)]) (by decide +kernel) (bc s1 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s27 : SubRefuteFrom 7633662407 (inpA 3838) 8 := prove_submatAS (target := 1157640448) (ngoal := 6476021959) (m60 := 0x3fffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s28 : SubRefuteFrom 647653798 (inpA 3838) 8 := prove_submatAS (target := 605563136) (ngoal := 42090662) (m60 := 0xffffffffffffff) (guard := 32) (binit := 32) (lanes := [(647651366,8)]) (by decide +kernel) (bc s22 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s29 : SubRefuteFrom 42540628455 (inpA 3838) 11 := prove_submatAS (target := 1696348416) (ngoal := 40844280039) (m60 := 0x7fffffffffffffffffffffffffffffffffff) (guard := 34905131040) (binit := 37086435425) (lanes := [(42540625959,10),(42540468711,10),(41886317031,10),(40359057765,10),(7633662407,9),(647653798,9)]) (by decide +kernel) (bc s23 (bc s24 (bc s25 (bc s26 (bc s27 (bc s28 ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s30 : SubRefuteFrom 385971671 (inpA 3838) 8 := prove_submatAS (target := 352334080) (ngoal := 33637591) (m60 := 0xfffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s31 : SubRefuteFrom 23991510422 (inpA 3838) 8 := prove_submatAS (target := 17515421952) (ngoal := 6476088470) (m60 := 1125899906842623) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s32 : SubRefuteFrom 7516221888 (inpA 3839) 6 := prove_submatAS (target := 1073754368) (ngoal := 6442467520) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s33 : SubRefuteFrom 22548665664 (inpA 3839) 6 := transportASub [(13,34),(13,33),(13,31),(13,16),(14,32),(13,15),(12,30),(7,10),(7,9)] (M' := 7516221888) (A' := inpA 3839) (by decide +kernel) s32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s34 : SubRefuteFrom 23622411648 (inpA 3839) 5 := prove_submatAS (target := 17179877632) (ngoal := 6442534016) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s35 : SubRefuteFrom 24696157632 (inpA 3839) 8 := prove_submatAS (target := 18253623552) (ngoal := 6442534080) (m60 := 34359738367) (guard := 133152) (binit := 141409) (lanes := [(7516221888,7),(22548665664,7),(23622411648,6)]) (by decide +kernel) (bc s32 (bc s33 (bc s34 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s36 : SubRefuteFrom 25082033623 (inpA 3838) 10 := prove_submatAS (target := 18605945088) (ngoal := 6476088535) (m60 := 0xffffffffffffffffffffffff) (guard := 545392672) (binit := 595990625) (lanes := [(7633662407,9),(385971671,9),(23991510422,9),(24696157632,9),(22548665664,7)]) (by decide +kernel) (bc s27 (bc s30 (bc s31 (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s35) (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s33) ball_nil))))) (by decide +kernel)
lemma s37 : SubRefuteFrom 9701733 (inpA 3838) 5 := transportASub [(28,27),(27,24),(22,21),(24,18),(22,25),(22,17),(21,16),(16,26),(17,15),(18,29),(17,14),(16,13),(15,12),(14,11),(13,10),(12,9),(11,19),(10,8),(9,7),(8,20),(7,6),(6,23),(1,0),(0,5)] (M' := 647495718) (A' := inpA 3838) (by decide +kernel) s8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s38 : SubRefuteFrom 59993193975 (inpA 3838) 13 := prove_submatAS (target := 19144653056) (ngoal := 40848540919) (m60 := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 9150170671482912) (binit := 11129361411741793) (lanes := [(57811623285,12),(59992968695,12),(937393655,12),(59070447095,12),(58902408630,12),(59993190455,12),(42540628455,12),(25082033623,11),(9701733,6)]) (by decide +kernel) (bc s5 (bc s6 (bc s14 (bc s15 (bc s16 (bc s21 (bc s29 (bc s36 (bc s37 ball_nil))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s39 : SubRefuteFrom 28360310784 (inpA 4095) 5 := prove_submatAS (target := 17585143808) (ngoal := 10775166976) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s40 : SubRefuteFrom 443129856 (inpA 4095) 5 := transportASub [(32,29),(30,24),(29,23),(23,34),(23,28),(26,20),(24,22),(24,18),(23,17),(22,33),(17,27),(20,16),(17,21),(18,15),(17,14),(16,31),(15,25),(14,13),(13,19)] (M' := 28360310784) (A' := inpA 4095) (by decide +kernel) s39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s41 : SubRefuteFrom 28353601536 (inpA 4095) 5 := prove_submatAS (target := 17582530560) (ngoal := 10771070976) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s42 : SubRefuteFrom 27924209664 (inpA 4095) 5 := transportASub [(26,23),(24,21),(23,20),(22,25),(21,27),(20,19),(19,28),(16,31),(15,33),(13,34)] (M' := 28353601536) (A' := inpA 4095) (by decide +kernel) s41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s43 : SubRefuteFrom 28360417280 (inpA 4095) 7 := prove_submatAS (target := 17585152000) (ngoal := 10775265280) (m60 := 68719476735) (guard := 8521760) (binit := 8788065) (lanes := [(28360310784,6),(443129856,6),(28353601536,6),(27924209664,6)]) (by decide +kernel) (bc s39 (bc s40 (bc s41 (bc s42 ball_nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s44 : SubRefuteFrom 29444124672 (inpA 4095) 6 := prove_submatAS (target := 18673053696) (ngoal := 10771070976) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s45 : SubRefuteFrom 28998217728 (inpA 4095) 6 := transportASub [(26,23),(26,22),(22,21),(23,19),(22,25),(21,27),(20,18),(19,28),(18,24),(16,31),(15,33),(13,34),(12,30)] (M' := 29444124672) (A' := inpA 4095) (by decide +kernel) s44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s46 : SubRefuteFrom 29451091968 (inpA 4095) 6 := prove_submatAS (target := 18675924992) (ngoal := 10775166976) (m60 := 4294967295) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s47 : SubRefuteFrom 460173312 (inpA 4095) 6 := transportASub [(32,29),(32,26),(26,23),(29,17),(26,16),(23,15),(22,25),(21,27),(20,14),(19,28),(18,24),(17,13),(16,31),(15,33),(14,12),(13,34),(12,30)] (M' := 29451091968) (A' := inpA 4095) (by decide +kernel) s46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s48 : SubRefuteFrom 29451202560 (inpA 4095) 8 := prove_submatAS (target := 18675937280) (ngoal := 10775265280) (m60 := 0xfffffffffffffff) (guard := 545392672) (binit := 562436192) (lanes := [(28360417280,8),(29444124672,7),(28998217728,7),(29451091968,7),(460173312,7)]) (by decide +kernel) (bc s43 (bc s44 (bc s45 (bc s46 (bc s47 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s49 : SubRefuteFrom 63265308672 (inpA 4095) 6 := prove_submatAS (target := 18122014720) (ngoal := 45143293952) (m60 := 68719476735) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s50 : SubRefuteFrom 54539264000 (inpA 4095) 6 := prove_submatAS (target := 17985708032) (ngoal := 36553555968) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s51 : SubRefuteFrom 45812981760 (inpA 4095) 6 := prove_submatAS (target := 673718272) (ngoal := 45139263488) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s52 : SubRefuteFrom 54526156800 (inpA 4095) 5 := transportASub [(33,35),(27,29),(15,17)] (M' := 28353601536) (A' := inpA 4095) (by decide +kernel) s41
lemma s53 : SubRefuteFrom 715825152 (inpA 4095) 5 := transportASub [(32,29),(30,26),(30,24),(29,34),(26,23),(26,28),(26,20),(24,22),(24,18),(23,33),(22,17),(20,27),(20,16),(16,21),(18,15),(17,31),(16,14),(15,25),(14,13),(13,19)] (M' := 28360310784) (A' := inpA 4095) (by decide +kernel) s39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s54 : SubRefuteFrom 63265546240 (inpA 4095) 8 := prove_submatAS (target := 18122022912) (ngoal := 45143523328) (m60 := 0x7fffffffffffffff) (guard := 34905131040) (binit := 37086435424) (lanes := [(28360417280,8),(63265308672,7),(54539264000,7),(45812981760,7),(54526156800,6),(715825152,6)]) (by decide +kernel) (bc s43 (bc s49 (bc s50 (bc s51 (bc s52 (bc s53 ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s55 : SubRefuteFrom 64356331520 (inpA 4095) 9 := prove_submatAS (target := 19212808192) (ngoal := 45143523328) (m60 := 0x7ffffffffffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(29451202560,9),(63265546240,9)]) (by decide +kernel) (bc s48 (bc s54 ball_nil)) (by decide +kernel)
lemma s56 : SubRefuteFrom 732868608 (inpA 4095) 6 := transportASub [(32,26),(29,23),(29,19),(19,17),(26,16),(23,22),(23,25),(22,15),(21,27),(20,14),(19,28),(18,24),(17,31),(16,13),(15,33),(14,12),(13,34),(12,30)] (M' := 29451091968) (A' := inpA 4095) (by decide +kernel) s46
lemma s57 : SubRefuteFrom 732695232 (inpA 4095) 6 := transportASub [(32,29),(32,26),(29,23),(29,20),(29,28),(28,17),(26,16),(24,27),(23,22),(22,15),(20,14),(18,21),(17,13),(16,12),(15,11),(14,10),(13,9),(12,8),(11,34),(10,7),(9,30),(8,6),(7,31),(6,33)] (M' := 29451091968) (A' := inpA 4095) (by decide +kernel) s46
lemma s58 : SubRefuteFrom 698784320 (inpA 4095) 6 := transportASub [(32,26),(29,23),(29,20),(29,30),(20,17),(26,16),(24,18),(23,33),(18,27),(20,13),(18,21),(17,31),(16,11),(15,25),(14,10),(13,9),(12,19),(11,34),(10,8),(9,28),(8,7),(7,6),(6,22)] (M' := 29451091968) (A' := inpA 4095) (by decide +kernel) s46
lemma s59 : SubRefuteFrom 187478720 (inpA 4095) 6 := transportASub [(32,26),(23,20),(29,17),(20,16),(26,15),(17,33),(21,27),(23,14),(15,13),(21,18),(20,12),(14,30),(18,24),(17,11),(16,10),(15,22),(14,9),(13,34),(12,28),(11,8),(10,7),(9,19),(8,6),(7,31),(6,25)] (M' := 29451091968) (A' := inpA 4095) (by decide +kernel) s46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s60 : SubRefuteFrom 721599168 (inpA 4095) 6 := prove_submatAS (target := 687880704) (ngoal := 33718464) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s61 : SubRefuteFrom 11451072 (inpA 4095) 6 := transportASub [(28,26),(26,22),(23,21),(21,20),(23,25),(22,19),(21,24),(20,18),(19,29),(18,27),(11,13),(9,12),(7,17),(6,15)] (M' := 721599168) (A' := inpA 4095) (by decide +kernel) s60
lemma s62 : SubRefuteFrom 596523200 (inpA 4095) 6 := transportASub [(12,26),(26,23),(23,17),(17,29),(17,15),(11,19),(15,18),(11,16),(11,9),(12,27),(11,13),(9,14),(9,10),(6,25)] (M' := 721599168) (A' := inpA 4095) (by decide +kernel) s60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s63 : SubRefuteFrom 732871360 (inpA 4095) 8 := prove_submatAS (target := 690764288) (ngoal := 42107072) (m60 := 0xfffffffffffffff) (guard := 142971416741920) (binit := 151837320026209) (lanes := [(732868608,7),(732695232,7),(698784320,7),(187478720,7),(721599168,7),(11451072,7),(596523200,7),(715825152,6)]) (by decide +kernel) (bc s56 (bc s57 (bc s58 (bc s59 (bc s60 (bc s61 (bc s62 (bc s53 ball_nil)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s64 : SubRefuteFrom 869219520 (inpA 4095) 7 := prove_submatAS (target := 822884352) (ngoal := 46335168) (m60 := 0xffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s65 : SubRefuteFrom 1005326016 (inpA 4095) 7 := prove_submatAS (target := 959187456) (ngoal := 46138560) (m60 := 0x3fffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s66 : SubRefuteFrom 15445632 (inpA 4095) 6 := transportASub [(34,32),(32,30),(32,28),(30,26),(30,24),(28,22),(28,20),(24,18),(26,16),(24,14),(24,12),(22,33),(20,11),(14,27),(18,10),(16,35),(15,23),(14,9),(11,29),(12,8),(11,13),(10,31),(9,19),(8,7),(7,25)] (M' := 45812981760) (A' := inpA 4095) (by decide +kernel) s51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s67 : SubRefuteFrom 15711936 (inpA 4095) 7 := prove_submatAS (target := 2898432) (ngoal := 12813504) (m60 := 0xffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(11451072,7),(15445632,7)]) (by decide +kernel) (bc s61 (bc s66 ball_nil)) (by decide +kernel)
lemma s68 : SubRefuteFrom 15179328 (inpA 4095) 6 := transportASub [(34,32),(32,28),(28,26),(30,24),(24,22),(28,20),(26,16),(20,14),(24,12),(22,33),(20,11),(14,10),(18,27),(16,35),(15,23),(14,9),(11,8),(12,29),(11,13),(10,31),(9,19),(8,7),(7,6),(6,25)] (M' := 45812981760) (A' := inpA 4095) (by decide +kernel) s51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s69 : SubRefuteFrom 971480640 (inpA 4095) 7 := prove_submatAS (target := 958667264) (ngoal := 12813376) (m60 := 0x7fffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(698784320,7),(15179328,7)]) (by decide +kernel) (bc s58 (bc s68 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s70 : SubRefuteFrom 1005567680 (inpA 4095) 9 := prove_submatAS (target := 959199744) (ngoal := 46367936) (m60 := 0x7ffffffffffffffffffffffff) (guard := 34905131040) (binit := 37069658208) (lanes := [(732871360,9),(869219520,8),(1005326016,8),(15711936,8),(971480640,8),(460173312,7)]) (by decide +kernel) (bc s63 (bc s64 (bc s65 (bc s67 (bc s69 (bc s47 ball_nil)))))) (by decide +kernel)
lemma s71 : SubRefuteFrom 62174764608 (inpA 4095) 9 := transportASub [(28,30),(26,20),(20,14),(22,33),(20,11),(14,10),(18,27),(16,35),(15,23),(14,9),(11,8),(12,29),(11,13),(10,31),(9,19),(8,7),(7,6),(6,25)] (M' := 64356331520) (A' := inpA 4095) (by decide +kernel) s55
lemma s72 : SubRefuteFrom 46903769792 (inpA 4095) 9 := transportASub [(16,35),(16,34),(22,10),(10,28),(28,33),(16,32),(22,31),(10,30),(18,27),(16,26),(15,23),(10,20),(12,29),(11,13),(10,14),(9,19),(6,25)] (M' := 1005567680) (A' := inpA 4095) (by decide +kernel) s70
lemma s73 : SubRefuteFrom 587348160 (inpA 4095) 5 := transportASub [(32,30),(32,29),(30,26),(30,24),(29,21),(26,23),(24,20),(26,18),(21,33),(24,27),(23,17),(17,16),(21,15),(20,14),(16,13),(18,12),(17,22),(16,11),(15,10),(14,9),(13,34),(12,28),(11,19),(10,8),(9,7),(8,6),(7,31),(6,25)] (M' := 28360310784) (A' := inpA 4095) (by decide +kernel) s39
lemma s74 : SubRefuteFrom 453097152 (inpA 4095) 6 := transportASub [(32,30),(32,24),(30,18),(24,17),(24,29),(24,28),(26,16),(24,27),(16,15),(15,14),(20,13),(20,12),(13,11),(18,10),(17,9),(16,23),(15,22),(14,8),(13,19),(12,21),(11,7),(10,35),(9,34),(8,6),(7,31),(6,33)] (M' := 63265308672) (A' := inpA 4095) (by decide +kernel) s49
lemma s75 : SubRefuteFrom 38177343680 (inpA 4095) 6 := transportASub [(23,32),(32,26),(26,35),(30,29),(29,21),(26,24),(24,20),(26,18),(21,33),(24,27),(23,22),(22,17),(21,16),(20,15),(17,34),(18,28),(17,14),(16,13),(15,12),(14,11),(13,10),(12,9),(11,19),(10,8),(9,7),(8,6),(7,31),(6,25)] (M' := 63265308672) (A' := inpA 4095) (by decide +kernel) s49
lemma s76 : SubRefuteFrom 26850100800 (inpA 4095) 5 := transportASub [(30,28),(28,26),(26,23),(23,20),(24,18),(23,17),(22,33),(20,16),(18,27),(17,14),(16,13),(15,12),(14,11),(13,10),(12,9),(11,8),(10,31),(9,19),(8,7),(7,6),(6,25)] (M' := 28360310784) (A' := inpA 4095) (by decide +kernel) s39
lemma s77 : SubRefuteFrom 61218229824 (inpA 4095) 7 := transportASub [(31,35),(31,32),(13,19),(13,30),(13,29),(26,24),(25,23),(24,20),(23,33),(19,15),(20,27),(20,18),(19,17),(18,21),(17,14),(14,12),(15,11),(14,10),(13,9),(12,8),(11,34),(10,16),(9,28),(8,7),(7,6),(6,22)] (M' := 28360417280) (A' := inpA 4095) (by decide +kernel) s43
lemma s78 : SubRefuteFrom 52626197568 (inpA 4093) 6 := transportASub [(6,35),(30,34),(6,33),(30,12),(12,7),(6,31),(12,23),(6,22),(12,21),(12,13),(6,20),(13,19),(12,18),(6,17),(13,16),(12,15),(7,8),(8,32),(7,11),(8,10),(7,9),(6,14)] (M' := 7516221888) (A' := inpA 3839) (by decide +kernel) s32
lemma s79 : SubRefuteFrom 37590141120 (inpA 4093) 6 := transportASub [(7,35),(7,34),(7,33),(6,23),(6,22),(6,21),(13,30),(6,20),(13,19),(12,18),(6,17),(13,16),(12,15),(8,11),(8,10),(8,9),(7,32),(6,14)] (M' := 7516221888) (A' := inpA 3839) (by decide +kernel) s32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s80 : SubRefuteFrom 51539610624 (inpA 4093) 3 := prove_submatAS (target := 17179871232) (ngoal := 34359739392) (m60 := 15) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s81 : SubRefuteFrom 8915072 (inpA 4093) 3 := transportASub [(33,31),(32,30),(31,29),(30,28),(29,27),(28,26),(27,25),(26,24),(25,23),(24,22),(23,35),(22,21),(21,20),(20,19),(19,34),(9,8),(8,7),(7,10)] (M' := 51539610624) (A' := inpA 4093) (by decide +kernel) s80
lemma s82 : SubRefuteFrom 35433482304 (inpA 4093) 3 := transportASub [(33,32),(32,31),(31,30),(30,34),(9,8),(8,7),(7,6),(6,10)] (M' := 51539610624) (A' := inpA 4093) (by decide +kernel) s80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s83 : SubRefuteFrom 54774205632 (inpA 4093) 8 := prove_submatAS (target := 18254399488) (ngoal := 36519806144) (m60 := 34359738367) (guard := 545392672) (binit := 613566561) (lanes := [(52626197568,7),(37590141120,7),(51539610624,4),(8915072,4),(35433482304,4)]) (by decide +kernel) (bc s78 (bc s79 (bc s80 (bc s81 (bc s82 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s84 : SubRefuteFrom 55629843648 (inpA 4093) 9 := prove_submatAS (target := 19076483072) (ngoal := 36553360576) (m60 := 0xffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(54774205632,9)]) (by decide +kernel) (bc s83 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s85 : SubRefuteFrom 55630052544 (inpA 4093) 10 := prove_submatAS (target := 19076495360) (ngoal := 36553557184) (m60 := 0xfffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(55629843648,10)]) (by decide +kernel) (bc s84 ball_nil) (by decide +kernel)
lemma s86 : SubRefuteFrom 29444126400 (inpA 4093) 9 := transportASub [(33,35),(27,29),(21,17),(20,16),(17,15),(17,13),(16,22),(15,23),(14,12),(13,19),(12,18),(9,11)] (M' := 55629843648) (A' := inpA 4093) (by decide +kernel) s84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s87 : SubRefuteFrom 29451204288 (inpA 4093) 10 := prove_submatAS (target := 18675937792) (ngoal := 10775266496) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(29444126400,10)]) (by decide +kernel) (bc s86 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s88 : SubRefuteFrom 64356335296 (inpA 4093) 11 := prove_submatAS (target := 19212810752) (ngoal := 45143524544) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(55630052544,11),(29451204288,11)]) (by decide +kernel) (bc s85 (bc s87 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s89 : SubRefuteFrom 63351013056 (inpA 4095) 7 := prove_submatAS (target := 18253625856) (ngoal := 45097387200) (m60 := 0x3fffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s90 : SubRefuteFrom 54774205632 (inpA 4095) 6 := prove_submatAS (target := 18254399488) (ngoal := 36519806144) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s91 : SubRefuteFrom 63366479552 (inpA 4095) 9 := prove_submatAS (target := 18256509440) (ngoal := 45109970112) (m60 := 0x7ffffffffffffffffffffffff) (guard := 34905131040) (binit := 37086701665) (lanes := [(61218229824,8),(63351013056,8),(11451072,7),(15445632,7),(28998217728,7),(54774205632,7)]) (by decide +kernel) (bc s77 (bc s89 (bc s61 (bc s66 (bc s45 (bc s90 ball_nil)))))) (by decide +kernel)
lemma s92 : SubRefuteFrom 54526160000 (inpA 4091) 8 := transportASub [(16,35),(16,33),(29,12),(12,30),(12,28),(12,27),(12,26),(6,25),(12,24),(6,23),(12,22),(6,21),(12,20),(12,14),(16,32),(6,19),(14,18),(12,17),(8,13),(10,31),(6,15),(8,11),(6,9)] (M' := 24696157632) (A' := inpA 3839) (by decide +kernel) s35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s93 : SubRefuteFrom 38168312000 (inpA 4091) 7 := prove_submatAS (target := 1627404288) (ngoal := 36540907712) (m60 := 68719476735) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s94 : SubRefuteFrom 855850176 (inpA 4091) 7 := prove_submatAS (target := 822097920) (ngoal := 33752256) (m60 := 68719476735) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s95 : SubRefuteFrom 55616679936 (inpA 4091) 7 := prove_submatAS (target := 19075706880) (ngoal := 36540973056) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s96 : SubRefuteFrom 54761045184 (inpA 4091) 6 := transportASub [(23,21),(22,20),(21,17),(20,16),(19,15),(18,14),(17,35),(16,31),(15,13),(14,12),(13,34),(12,30),(7,10)] (M' := 54774205632) (A' := inpA 4095) (by decide +kernel) s90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s97 : SubRefuteFrom 55616683200 (inpA 4091) 9 := prove_submatAS (target := 19075708928) (ngoal := 36540974272) (m60 := 0xffffffffffffffff) (guard := 545392672) (binit := 579213408) (lanes := [(54526160000,9),(38168312000,8),(855850176,8),(55616679936,8),(54761045184,7)]) (by decide +kernel) (bc s92 (bc s93 (bc s94 (bc s95 (bc s96 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s98 : SubRefuteFrom 64356335296 (inpA 4091) 11 := prove_submatAS (target := 19212810752) (ngoal := 45143524544) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 2233928386592) (binit := 2373531867233) (lanes := [(1005567680,10),(46903769792,10),(62174764608,10),(63366479552,10),(55616683200,10),(29451202560,9),(63265546240,9)]) (by decide +kernel) (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s70) (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s72) (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s71) (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s91) (bc s97 (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s48) (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s54) ball_nil))))))) (by decide +kernel)
lemma s99 : SubRefuteFrom 63265549952 (inpA 4087) 9 := transportASub [(29,12),(12,30),(12,28),(18,6),(6,27),(22,33),(12,26),(18,25),(16,35),(15,23),(6,24),(12,20),(11,13),(10,31),(9,19),(6,14),(6,8)] (M' := 63366479552) (A' := inpA 4095) (by decide +kernel) s91
lemma s100 : SubRefuteFrom 55629843648 (inpA 4087) 9 := transportASub [(17,23),(16,22),(17,21),(16,20),(13,19),(12,18),(13,15),(12,14)] (M' := 55616683200) (A' := inpA 4091) (by decide +kernel) s97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s101 : SubRefuteFrom 64356335296 (inpA 4087) 11 := prove_submatAS (target := 19212810752) (ngoal := 45143524544) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 2233928386592) (binit := 2372458125409) (lanes := [(1005567680,10),(46903769792,10),(62174764608,10),(63366479552,10),(63265549952,10),(55629843648,10),(29451202560,9)]) (by decide +kernel) (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s70) (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s72) (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s71) (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s91) (bc s99 (bc s100 (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s48) ball_nil))))))) (by decide +kernel)
lemma s102 : SubRefuteFrom 443131520 (inpA 4079) 7 := transportASub [(34,33),(33,32),(32,28),(28,27),(27,26),(28,13),(27,12),(26,22),(22,17),(23,20),(22,25),(21,24),(20,19),(19,29),(17,16),(16,7),(12,6),(12,15),(13,11),(12,14),(11,10),(10,31),(6,30),(6,9),(7,35),(6,8)] (M' := 38168312000) (A' := inpA 4091) (by decide +kernel) s93
lemma s103 : SubRefuteFrom 715827840 (inpA 4079) 6 := transportASub [(11,29),(23,6),(6,24),(6,21),(6,20),(17,7),(12,19),(7,25),(6,18),(12,16),(11,9),(6,14),(9,27),(6,10),(7,15),(6,8)] (M' := 721599168) (A' := inpA 4095) (by decide +kernel) s60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s104 : SubRefuteFrom 988524160 (inpA 4079) 8 := prove_submatAS (target := 942156288) (ngoal := 46367872) (m60 := 0xffffffffffffffff) (guard := 2080) (binit := 2144) (lanes := [(443131520,8),(715827840,7)]) (by decide +kernel) (bc s102 (bc s103 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s105 : SubRefuteFrom 54539062400 (inpA 4079) 7 := prove_submatAS (target := 17985701888) (ngoal := 36553360512) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s106 : SubRefuteFrom 61083746304 (inpA 4079) 5 := prove_submatAS (target := 18121490432) (ngoal := 42962255872) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s107 : SubRefuteFrom 61069069824 (inpA 4095) 4 := prove_submatAS (target := 18119395840) (ngoal := 42949673984) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s108 : SubRefuteFrom 61083749888 (inpA 4079) 7 := prove_submatAS (target := 18121492992) (ngoal := 42962256896) (m60 := 34359738367) (guard := 2080) (binit := 2209) (lanes := [(61083746304,6),(61069069824,5)]) (by decide +kernel) (bc s106 (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s107) ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s109 : SubRefuteFrom 63265312384 (inpA 4079) 8 := prove_submatAS (target := 18122017280) (ngoal := 45143295104) (m60 := 0xffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(54539062400,8),(61083749888,8)]) (by decide +kernel) (bc s105 (bc s108 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s110 : SubRefuteFrom 61083979264 (inpA 4079) 8 := prove_submatAS (target := 18121492992) (ngoal := 42962486272) (m60 := 0xffffffffffffff) (guard := 32) (binit := 32) (lanes := [(61083749888,8)]) (by decide +kernel) (bc s108 ball_nil) (by decide +kernel)
lemma s111 : SubRefuteFrom 45812984448 (inpA 4079) 7 := transportASub [(16,35),(16,34),(16,10),(22,33),(22,13),(10,32),(16,31),(13,30),(22,29),(10,28),(19,9),(9,27),(16,26),(15,23),(7,25),(13,11),(11,24),(11,12),(10,20),(9,18),(7,14),(7,6),(6,8)] (M' := 15711936) (A' := inpA 4095) (by decide +kernel) s67
lemma s112 : SubRefuteFrom 54526160000 (inpA 4079) 7 := transportASub [(21,20),(21,18),(20,17),(18,16),(18,15),(17,23),(16,22),(15,14),(14,13),(13,19)] (M' := 54539062400) (A' := inpA 4079) (by decide +kernel) s105
lemma s113 : SubRefuteFrom 28353603200 (inpA 4079) 7 := transportASub [(33,10),(27,29),(27,28),(21,20),(21,18),(20,17),(17,16),(18,15),(17,14),(16,23),(15,22),(14,13),(13,19),(11,9),(10,35),(9,34),(7,31)] (M' := 54539062400) (A' := inpA 4079) (by decide +kernel) s105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s114 : SubRefuteFrom 63265549952 (inpA 4079) 10 := prove_submatAS (target := 18122025472) (ngoal := 45143524480) (m60 := 0x7ffffffffffffffffffffffff) (guard := 2233928386592) (binit := 2373548644449) (lanes := [(63265546240,9),(988524160,9),(63265312384,9),(61083979264,9),(45812984448,8),(54526160000,8),(28353603200,8)]) (by decide +kernel) (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s54) (bc s104 (bc s109 (bc s110 (bc s111 (bc s112 (bc s113 ball_nil))))))) (by decide +kernel)
lemma s115 : SubRefuteFrom 55629843648 (inpA 4079) 7 := transportASub [(32,30),(30,9),(28,29),(26,24),(24,27),(22,23),(20,18),(18,21),(11,34),(10,35),(9,8),(8,6),(7,31),(6,33)] (M' := 63265312384) (A' := inpA 4079) (by decide +kernel) (fun hb => s109 (build_mono hb (by omega)))
lemma s116 : SubRefuteFrom 55629840384 (inpA 4095) 6 := transportASub [(33,35),(27,29),(15,23),(16,22),(15,13),(13,21),(16,20),(15,19),(12,18),(13,17),(12,14)] (M' := 29444124672) (A' := inpA 4095) (by decide +kernel) s44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s117 : SubRefuteFrom 55630049280 (inpA 4095) 7 := prove_submatAS (target := 19076493312) (ngoal := 36553555968) (m60 := 0x7fffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(54539264000,7),(55629840384,7)]) (by decide +kernel) (bc s50 (bc s116 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s118 : SubRefuteFrom 53448481856 (inpA 4079) 7 := prove_submatAS (target := 19075962880) (ngoal := 34372518976) (m60 := 0xffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s119 : SubRefuteFrom 323826880 (inpA 4079) 6 := prove_submatAS (target := 286011392) (ngoal := 37815488) (m60 := 68719476735) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s120 : SubRefuteFrom 55630052544 (inpA 4079) 9 := prove_submatAS (target := 19076495360) (ngoal := 36553557184) (m60 := 0xfffffffffffffffffffffffff) (guard := 545392672) (binit := 579213409) (lanes := [(55629843648,8),(54526160000,8),(55630049280,8),(53448481856,8),(323826880,7)]) (by decide +kernel) (bc s115 (bc s112 (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s117) (bc s118 (bc s119 ball_nil))))) (by decide +kernel)
lemma s121 : SubRefuteFrom 62159822400 (inpA 4079) 7 := transportASub [(22,16),(22,33),(22,32),(22,18),(28,30),(22,12),(22,27),(22,26),(22,20),(21,15),(20,14),(18,10),(15,23),(16,35),(15,17),(14,9),(9,8),(12,29),(11,19),(10,31),(9,13),(8,7),(7,6),(6,25)] (M' := 55630049280) (A' := inpA 4095) (by decide +kernel) s117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s122 : SubRefuteFrom 64340868800 (inpA 4079) 9 := prove_submatAS (target := 19209927168) (ngoal := 45130941632) (m60 := 0xfffffffffffffffffffffffff) (guard := 545392672) (binit := 579475553) (lanes := [(62159822400,8),(28353603200,8),(54526160000,8),(721599168,7),(29444124672,7)]) (by decide +kernel) (bc s121 (bc s113 (bc s112 (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s60) (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s44) ball_nil))))) (by decide +kernel)
lemma s123 : SubRefuteFrom 62174531136 (inpA 4079) 8 := transportASub [(31,35),(31,32),(25,19),(25,30),(13,12),(25,29),(25,26),(24,18),(19,33),(12,15),(18,27),(19,23),(19,20),(18,21),(15,11),(14,10),(13,9),(12,8),(11,34),(10,16),(9,28),(8,7),(7,6),(6,22)] (M' := 29451202560) (A' := inpA 4095) (by decide +kernel) s48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s124 : SubRefuteFrom 64356335296 (inpA 4079) 11 := prove_submatAS (target := 19212810752) (ngoal := 45143524544) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 34905131040) (binit := 37086697568) (lanes := [(63265549952,11),(55630052544,10),(64340868800,10),(732871360,9),(29451202560,9),(62174531136,9)]) (by decide +kernel) (bc s114 (bc s120 (bc s122 (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s63) (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s48) (bc s123 ball_nil)))))) (by decide +kernel)
lemma s125 : SubRefuteFrom 63265312384 (inpA 4063) 9 := transportASub [(6,33),(6,32),(28,29),(24,27),(24,26),(22,23),(18,21),(18,20),(11,34),(10,35),(6,30),(6,9),(7,31),(6,8)] (M' := 55629843648) (A' := inpA 4093) (by decide +kernel) s84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s126 : SubRefuteFrom 63265549952 (inpA 4063) 10 := prove_submatAS (target := 18122025472) (ngoal := 45143524480) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(63265312384,10)]) (by decide +kernel) (bc s125 ball_nil) (by decide +kernel)
lemma s127 : SubRefuteFrom 28998219456 (inpA 4063) 9 := transportASub [(33,17),(27,26),(27,23),(26,22),(22,21),(23,19),(22,25),(21,29),(20,18),(19,28),(18,24),(17,15),(16,31),(15,35),(13,34),(12,30),(9,11),(7,10)] (M' := 55616683200) (A' := inpA 4091) (by decide +kernel) s97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s128 : SubRefuteFrom 29451204288 (inpA 4063) 10 := prove_submatAS (target := 18675937792) (ngoal := 10775266496) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(28998219456,10)]) (by decide +kernel) (bc s127 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s129 : SubRefuteFrom 64356335296 (inpA 4063) 11 := prove_submatAS (target := 19212810752) (ngoal := 45143524544) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(63265549952,11),(29451204288,11)]) (by decide +kernel) (bc s126 (bc s128 ball_nil)) (by decide +kernel)
lemma s130 : SubRefuteFrom 64356335296 (inpA 4031) 11 := transportASub [(28,30),(22,33),(18,27),(16,35),(15,23),(12,29),(11,13),(10,31),(9,19),(6,25)] (M' := 64356335296) (A' := inpA 4079) (by decide +kernel) s124
lemma s131 : SubRefuteFrom 64356335296 (inpA 3967) 11 := transportASub [(28,30),(22,33),(18,27),(16,35),(15,23),(12,29),(11,13),(10,31),(9,19),(6,25)] (M' := 64356335296) (A' := inpA 4093) (by decide +kernel) s88
lemma s132 : SubRefuteFrom 64356335296 (inpA 3583) 11 := transportASub [(28,30),(22,33),(18,27),(16,35),(15,23),(12,29),(11,13),(10,31),(9,19),(6,25)] (M' := 64356335296) (A' := inpA 4087) (by decide +kernel) s101
lemma s133 : SubRefuteFrom 64356335296 (inpA 3071) 11 := transportASub [(28,30),(22,33),(18,27),(16,35),(15,23),(12,29),(11,13),(10,31),(9,19),(6,25)] (M' := 64356335296) (A' := inpA 4063) (by decide +kernel) s129
lemma s134 : SubRefuteFrom 64356335296 (inpA 2047) 11 := transportASub [(28,30),(22,33),(18,27),(16,35),(15,23),(12,29),(11,13),(10,31),(9,19),(6,25)] (M' := 64356335296) (A' := inpA 4091) (by decide +kernel) s98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q135_10 : RootFree 64356335296 (inpA 4095) 11 [34905131040, 17452565520, 8726282760, 2181570690, 1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] := prove_rootFreeS (target := 19212810752) (ngoal := 45143524544) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 585610922974906400) (binit := 641079365870164065) (lanes := [(64356331520,10),(1005567680,10),(62174764608,10),(46903769792,10),(28360417280,8),(587348160,6),(453097152,7),(38177343680,7),(26850100800,6),(61218229824,8)]) (by decide +kernel) (bc s55 (bc s70 (bc s71 (bc s72 (bc s43 (bc s73 (bc s74 (bc s75 (bc s76 (bc s77 ball_nil)))))))))) (by decide +kernel)
lemma q135_9 : RootFree 64356335296 (inpA 4095) 11 [17452565520, 8726282760, 2181570690, 1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] := rootFree_split 34905131040 (A' := inpA 2047) (by decide +kernel) (rootFree_of_subRefuteFrom [17452565520, 8726282760, 2181570690, 1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] s134) q135_10
lemma q135_8 : RootFree 64356335296 (inpA 4095) 11 [8726282760, 2181570690, 1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] := rootFree_split 17452565520 (A' := inpA 3071) (by decide +kernel) (rootFree_of_subRefuteFrom [8726282760, 2181570690, 1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] s133) q135_9
lemma q135_7 : RootFree 64356335296 (inpA 4095) 11 [2181570690, 1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] := rootFree_split 8726282760 (A' := inpA 3583) (by decide +kernel) (rootFree_of_subRefuteFrom [2181570690, 1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] s132) q135_8
lemma q135_6 : RootFree 64356335296 (inpA 4095) 11 [1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] := rootFree_split 2181570690 (A' := inpA 3967) (by decide +kernel) (rootFree_of_subRefuteFrom [1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] s131) q135_7
lemma q135_5 : RootFree 64356335296 (inpA 4095) 11 [67645734912, 1056964608, 16515072, 258048, 4032] := rootFree_split 1090785345 (A' := inpA 4031) (by decide +kernel) (rootFree_of_subRefuteFrom [67645734912, 1056964608, 16515072, 258048, 4032] s130) q135_6
lemma q135_4 : RootFree 64356335296 (inpA 4095) 11 [1056964608, 16515072, 258048, 4032] := rootFree_split 67645734912 (A' := inpA 4063) (by decide +kernel) (rootFree_of_subRefuteFrom [1056964608, 16515072, 258048, 4032] s129) q135_5
lemma q135_3 : RootFree 64356335296 (inpA 4095) 11 [16515072, 258048, 4032] := rootFree_split 1056964608 (A' := inpA 4079) (by decide +kernel) (rootFree_of_subRefuteFrom [16515072, 258048, 4032] s124) q135_4
lemma q135_2 : RootFree 64356335296 (inpA 4095) 11 [258048, 4032] := rootFree_split 16515072 (A' := inpA 4087) (by decide +kernel) (rootFree_of_subRefuteFrom [258048, 4032] s101) q135_3
lemma q135_1 : RootFree 64356335296 (inpA 4095) 11 [4032] := rootFree_split 258048 (A' := inpA 4091) (by decide +kernel) (rootFree_of_subRefuteFrom [4032] s98) q135_2
lemma q135_0 : RootFree 64356335296 (inpA 4095) 11 [] := rootFree_split 4032 (A' := inpA 4093) (by decide +kernel) (rootFree_of_subRefuteFrom [] s88) q135_1
lemma s135 : SubRefuteFrom 64356335296 (inpA 4095) 11 := subRefuteFrom_of_rootFree q135_0
lemma s136 : SubRefuteFrom 59993193920 (inpA 3839) 11 := transportASub [(32,22),(28,30),(26,18),(22,33),(20,21),(18,27),(16,35),(15,14),(14,23),(12,29),(11,13),(10,31),(9,8),(8,19),(6,25)] (M' := 64356335296) (A' := inpA 4087) (by decide +kernel) s101
lemma s137 : SubRefuteFrom 24702092736 (inpA 3839) 7 := transportASub [(34,11),(11,35),(17,29),(29,32),(11,23),(11,22),(23,21),(22,6),(21,20),(20,12),(17,30),(11,24),(17,19),(11,18),(11,16),(11,15),(11,14),(12,10),(11,9),(10,7),(9,8),(8,13),(7,31),(6,25)] (M' := 38168312000) (A' := inpA 4091) (by decide +kernel) s93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s138 : SubRefuteFrom 22906406208 (inpA 3839) 7 := prove_submatAS (target := 18607243520) (ngoal := 4299162688) (m60 := 4294967295) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s139 : SubRefuteFrom 374867328 (inpA 3839) 5 := transportASub [(32,31),(31,30),(32,26),(31,25),(30,24),(24,20),(26,34),(20,19),(26,28),(25,22),(24,18),(18,17),(22,33),(19,16),(20,27),(19,21),(18,15),(17,14),(16,13),(15,12),(14,11),(13,10),(12,9),(11,8),(10,35),(9,7),(8,29),(7,23)] (M' := 61083746304) (A' := inpA 4079) (by decide +kernel) s106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s140 : SubRefuteFrom 391906752 (inpA 3839) 7 := prove_submatAS (target := 354156800) (ngoal := 37749952) (m60 := 34359738367) (guard := 32) (binit := 33) (lanes := [(374867328,6)]) (by decide +kernel) (bc s139 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s141 : SubRefuteFrom 5452595520 (inpA 3839) 4 := prove_submatAS (target := 1157628160) (ngoal := 4294967360) (m60 := 255) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s142 : SubRefuteFrom 21810382080 (inpA 3839) 4 := transportASub [(30,34),(30,33),(30,31),(24,28),(24,27),(24,25),(6,10),(6,9),(6,7)] (M' := 5452595520) (A' := inpA 3839) (by decide +kernel) s141
lemma s143 : SubRefuteFrom 23997186048 (inpA 3839) 5 := transportASub [(32,33),(26,27),(20,21)] (M' := 28360310784) (A' := inpA 4095) (by decide +kernel) s39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s144 : SubRefuteFrom 25087968704 (inpA 3839) 9 := prove_submatAS (target := 18607767808) (ngoal := 6480200896) (m60 := 0x7fffffffffffffff) (guard := 34905131040) (binit := 38194518113) (lanes := [(24702092736,8),(22906406208,8),(391906752,8),(5452595520,5),(21810382080,5),(23997186048,6)]) (by decide +kernel) (bc s137 (bc s138 (bc s140 (bc s141 (bc s142 (bc s143 ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s145 : SubRefuteFrom 59992968640 (inpA 3839) 10 := prove_submatAS (target := 19144640768) (ngoal := 40848327872) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(25087968704,10)]) (by decide +kernel) (bc s144 ball_nil) (by decide +kernel)
lemma s146 : SubRefuteFrom 392000960 (inpA 3839) 9 := transportASub [(33,29),(27,23),(23,21),(29,17),(27,16),(23,15),(22,25),(21,14),(20,26),(19,28),(18,24),(17,13),(16,31),(15,12),(14,32),(13,34),(12,30),(7,10)] (M' := 25087968704) (A' := inpA 3839) (by decide +kernel) s144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s147 : SubRefuteFrom 937393600 (inpA 3839) 10 := prove_submatAS (target := 891042048) (ngoal := 46351552) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(392000960,10)]) (by decide +kernel) (bc s146 ball_nil) (by decide +kernel)
lemma s148 : SubRefuteFrom 119304640 (inpA 3839) 7 := transportASub [(33,31),(31,27),(27,25),(29,23),(27,21),(27,19),(25,22),(23,17),(22,16),(21,15),(20,26),(19,28),(18,24),(17,14),(16,13),(15,12),(14,32),(13,34),(12,30),(9,7),(7,10)] (M' := 22906406208) (A' := inpA 3839) (by decide +kernel) s138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s149 : SubRefuteFrom 117469632 (inpA 3839) 6 := prove_submatAS (target := 83898624) (ngoal := 33571008) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s150 : SubRefuteFrom 83906880 (inpA 3839) 4 := transportASub [(31,29),(29,28),(29,27),(28,25),(27,23),(25,22),(23,21),(22,20),(21,19),(20,18),(19,17),(18,16),(17,15),(16,14),(15,13),(14,32),(13,12),(12,30)] (M' := 5452595520) (A' := inpA 3839) (by decide +kernel) s141
lemma s151 : SubRefuteFrom 100687872 (inpA 3839) 3 := transportASub [(33,31),(32,30),(31,29),(30,28),(29,27),(28,26),(27,25),(26,11),(25,35),(11,34),(10,14),(11,13),(10,12)] (M' := 51539610624) (A' := inpA 4093) (by decide +kernel) s80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s152 : SubRefuteFrom 630610240 (inpA 3837) 7 := prove_submatAS (target := 622074112) (ngoal := 8536128) (m60 := 4294967295) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s153 : SubRefuteFrom 664537536 (inpA 3837) 7 := prove_submatAS (target := 622594304) (ngoal := 41943232) (m60 := 4294967295) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s154 : SubRefuteFrom 10119552 (inpA 3837) 6 := transportASub [(22,21),(23,6),(22,20),(21,19),(20,24),(19,12),(12,7),(12,17),(12,16),(7,25),(12,15),(6,8),(6,11),(6,10),(8,26),(7,14),(6,9)] (M' := 117469632) (A' := inpA 3839) (by decide +kernel) s149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s155 : SubRefuteFrom 664697280 (inpA 3837) 9 := prove_submatAS (target := 622606592) (ngoal := 42090688) (m60 := 0xfffffffffffffff) (guard := 8521760) (binit := 9054305) (lanes := [(630610240,8),(664537536,8),(117469632,7),(10119552,7)]) (by decide +kernel) (bc s152 (bc s153 (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s149) (bc s154 ball_nil)))) (by decide +kernel)
lemma s156 : SubRefuteFrom 20800 (inpA 3835) 3 := transportASub [(33,32),(33,31),(32,30),(31,29),(30,28),(29,27),(28,26),(27,25),(26,24),(25,23),(24,22),(23,21),(22,20),(21,19),(20,18),(19,17),(18,16),(17,15),(16,14),(15,13),(14,10),(13,12),(12,34),(10,9),(10,8),(9,7),(8,11),(7,6),(6,35)] (M' := 51539610624) (A' := inpA 4093) (by decide +kernel) s80
lemma s157 : SubRefuteFrom 24960 (inpA 3835) 3 := transportASub [(33,32),(33,31),(32,30),(31,29),(30,28),(29,27),(28,26),(27,25),(26,24),(25,23),(24,22),(23,21),(22,20),(21,19),(20,18),(19,17),(18,16),(17,15),(16,14),(15,13),(14,10),(13,34),(10,9),(10,8),(9,7),(8,11),(7,35)] (M' := 51539610624) (A' := inpA 4093) (by decide +kernel) s80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s158 : SubRefuteFrom 664697280 (inpA 3835) 9 := prove_submatAS (target := 622606592) (ngoal := 42090688) (m60 := 0xfffffffffffffff) (guard := 8521760) (binit := 9853282) (lanes := [(117469632,7),(20800,4),(100687872,4),(24960,4)]) (by decide +kernel) (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s149) (bc s156 (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s151) (bc s157 ball_nil)))) (by decide +kernel)
lemma s159 : SubRefuteFrom 664537536 (inpA 3831) 7 := transportASub [(33,31),(31,27),(29,25),(29,30),(25,23),(27,21),(25,6),(24,18),(23,32),(6,19),(21,17),(18,26),(19,8),(18,20),(17,16),(16,15),(15,14),(14,13),(13,12),(12,11),(11,34),(9,7),(8,28),(7,10),(6,22)] (M' := 22906406208) (A' := inpA 3839) (by decide +kernel) s138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s160 : SubRefuteFrom 664694784 (inpA 3831) 7 := prove_submatAS (target := 622604288) (ngoal := 42090496) (m60 := 4294967295) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s161 : SubRefuteFrom 10385856 (inpA 3831) 7 := prove_submatAS (target := 1849600) (ngoal := 8536256) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s162 : SubRefuteFrom 647653760 (inpA 3831) 7 := transportASub [(13,29),(13,28),(13,19),(19,27),(13,26),(7,25),(19,8),(8,24),(13,22),(7,21),(14,23),(13,11),(11,16),(11,12),(7,15),(7,10),(8,18),(7,6),(6,9)] (M' := 10385856) (A' := inpA 3831) (by decide +kernel) s161
lemma s163 : SubRefuteFrom 630610240 (inpA 3831) 7 := transportASub [(22,21),(21,16),(18,26),(16,11),(15,10),(14,23),(11,9),(12,29),(11,13),(10,8),(9,7),(8,19),(7,6),(6,25)] (M' := 664694784) (A' := inpA 3831) (by decide +kernel) s160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s164 : SubRefuteFrom 664697280 (inpA 3831) 9 := prove_submatAS (target := 622606592) (ngoal := 42090688) (m60 := 0xfffffffffffffff) (guard := 34905131040) (binit := 35995916385) (lanes := [(119304640,8),(664537536,8),(664694784,8),(10385856,8),(647653760,8),(630610240,8)]) (by decide +kernel) (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s148) (bc s159 (bc s160 (bc s161 (bc s162 (bc s163 ball_nil)))))) (by decide +kernel)
lemma s165 : SubRefuteFrom 664537536 (inpA 3823) 6 := transportASub [(32,26),(26,23),(26,20),(29,28),(28,17),(26,16),(26,24),(24,27),(23,22),(22,15),(20,14),(20,18),(18,21),(17,13),(16,12),(15,11),(14,10),(13,9),(12,8),(11,34),(10,7),(9,6),(8,30),(7,31),(6,33)] (M' := 29451091968) (A' := inpA 4095) (by decide +kernel) s46
lemma s166 : SubRefuteFrom 630610240 (inpA 3823) 6 := transportASub [(32,29),(32,26),(26,23),(29,20),(29,30),(26,17),(20,16),(26,24),(24,15),(24,18),(23,33),(18,14),(18,13),(20,27),(18,21),(17,31),(16,11),(15,10),(14,25),(13,9),(12,19),(11,34),(10,8),(9,7),(8,28),(7,6),(6,22)] (M' := 29451091968) (A' := inpA 4095) (by decide +kernel) s46
lemma s167 : SubRefuteFrom 647651328 (inpA 3823) 6 := transportASub [(8,29),(8,28),(8,27),(6,23),(6,22),(8,24),(6,12),(12,21),(8,7),(7,20),(6,19),(14,25),(12,18),(8,17),(7,16),(6,15),(8,11),(7,10),(6,9)] (M' := 117469632) (A' := inpA 3839) (by decide +kernel) s149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s168 : SubRefuteFrom 664697280 (inpA 3823) 9 := prove_submatAS (target := 622606592) (ngoal := 42090688) (m60 := 0xfffffffffffffff) (guard := 8521760) (binit := 9054370) (lanes := [(664537536,7),(630610240,7),(117469632,7),(647651328,7)]) (by decide +kernel) (bc s165 (bc s166 (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s149) (bc s167 ball_nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s169 : SubRefuteFrom 664697280 (inpA 3775) 9 := prove_submatAS (target := 622606592) (ngoal := 42090688) (m60 := 0xfffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s170 : SubRefuteFrom 664697280 (inpA 3711) 9 := prove_submatAS (target := 622606592) (ngoal := 42090688) (m60 := 0xfffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s171 : SubRefuteFrom 664697280 (inpA 1791) 9 := prove_submatAS (target := 622606592) (ngoal := 42090688) (m60 := 0xfffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q172_7 : RootFree 664697280 (inpA 3839) 9 [34905131040, 2181570690, 1090785345, 1056964608, 16515072, 258048, 4032] := prove_rootFreeS (target := 622606592) (ngoal := 42090688) (m60 := 0xfffffffffffffff) (guard := 8521760) (binit := 9848993) (lanes := [(119304640,8),(117469632,7),(83906880,5),(100687872,4)]) (by decide +kernel) (bc s148 (bc s149 (bc s150 (bc s151 ball_nil)))) (by decide +kernel)
lemma q172_6 : RootFree 664697280 (inpA 3839) 9 [2181570690, 1090785345, 1056964608, 16515072, 258048, 4032] := rootFree_split 34905131040 (A' := inpA 1791) (by decide +kernel) (rootFree_of_subRefuteFrom [2181570690, 1090785345, 1056964608, 16515072, 258048, 4032] s171) q172_7
lemma q172_5 : RootFree 664697280 (inpA 3839) 9 [1090785345, 1056964608, 16515072, 258048, 4032] := rootFree_split 2181570690 (A' := inpA 3711) (by decide +kernel) (rootFree_of_subRefuteFrom [1090785345, 1056964608, 16515072, 258048, 4032] s170) q172_6
lemma q172_4 : RootFree 664697280 (inpA 3839) 9 [1056964608, 16515072, 258048, 4032] := rootFree_split 1090785345 (A' := inpA 3775) (by decide +kernel) (rootFree_of_subRefuteFrom [1056964608, 16515072, 258048, 4032] s169) q172_5
lemma q172_3 : RootFree 664697280 (inpA 3839) 9 [16515072, 258048, 4032] := rootFree_split 1056964608 (A' := inpA 3823) (by decide +kernel) (rootFree_of_subRefuteFrom [16515072, 258048, 4032] s168) q172_4
lemma q172_2 : RootFree 664697280 (inpA 3839) 9 [258048, 4032] := rootFree_split 16515072 (A' := inpA 3831) (by decide +kernel) (rootFree_of_subRefuteFrom [258048, 4032] s164) q172_3
lemma q172_1 : RootFree 664697280 (inpA 3839) 9 [4032] := rootFree_split 258048 (A' := inpA 3835) (by decide +kernel) (rootFree_of_subRefuteFrom [4032] s158) q172_2
lemma q172_0 : RootFree 664697280 (inpA 3839) 9 [] := rootFree_split 4032 (A' := inpA 3837) (by decide +kernel) (rootFree_of_subRefuteFrom [] s155) q172_1
lemma s172 : SubRefuteFrom 664697280 (inpA 3839) 9 := subRefuteFrom_of_rootFree q172_0
lemma s173 : SubRefuteFrom 7518056896 (inpA 3839) 7 := transportASub [(33,27),(32,17),(27,35),(27,29),(29,26),(27,23),(27,22),(26,21),(22,20),(23,19),(23,18),(22,15),(21,14),(20,12),(19,30),(18,24),(17,11),(14,10),(15,9),(14,16),(11,34),(12,28),(11,8),(10,7),(9,6),(8,13),(7,31),(6,25)] (M' := 55616679936) (A' := inpA 4091) (by decide +kernel) s95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s174 : SubRefuteFrom 41886316992 (inpA 3839) 8 := prove_submatAS (target := 1075591424) (ngoal := 40810725568) (m60 := 0xffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(7518056896,8)]) (by decide +kernel) (bc s173 ball_nil) (by decide +kernel)
lemma s175 : SubRefuteFrom 7633662400 (inpA 3839) 7 := transportASub [(10,28),(16,32),(28,31),(10,30),(16,12),(10,27),(16,26),(10,23),(16,22),(10,21),(16,20),(10,19),(16,18),(10,17),(10,11),(12,29),(11,14),(10,9),(9,8),(8,13),(6,25)] (M' := 855850176) (A' := inpA 4091) (by decide +kernel) s94
lemma s176 : SubRefuteFrom 41449840640 (inpA 3839) 6 := transportASub [(32,33),(26,27),(20,21),(14,15)] (M' := 45812981760) (A' := inpA 4095) (by decide +kernel) s51
lemma s177 : SubRefuteFrom 5368709440 (inpA 3839) 3 := transportASub [(33,32),(33,31),(32,10),(31,30),(30,34),(10,9),(10,8),(9,7),(8,11),(7,6),(6,35)] (M' := 51539610624) (A' := inpA 4093) (by decide +kernel) s80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s178 : SubRefuteFrom 42540628416 (inpA 3839) 10 := prove_submatAS (target := 1696348416) (ngoal := 40844280000) (m60 := 0x7ffffffffffffffffffffffff) (guard := 545392672) (binit := 646850656) (lanes := [(664697280,10),(41886316992,9),(7633662400,8),(41449840640,7),(5368709440,4)]) (by decide +kernel) (bc s172 (bc s174 (bc s175 (bc s176 (bc s177 ball_nil))))) (by decide +kernel)
lemma s179 : SubRefuteFrom 23997276160 (inpA 3839) 7 := transportASub [(32,33),(26,27),(20,21),(14,15)] (M' := 28360417280) (A' := inpA 4095) (by decide +kernel) s43
lemma s180 : SubRefuteFrom 21474837760 (inpA 3839) 3 := transportASub [(33,32),(32,10),(10,35),(9,8),(8,11)] (M' := 51539610624) (A' := inpA 4093) (by decide +kernel) s80
lemma s181 : SubRefuteFrom 57996217728 (inpA 3839) 7 := transportASub [(31,7),(25,32),(25,30),(25,27),(27,26),(26,24),(25,21),(24,20),(7,35),(7,23),(21,18),(20,29),(19,11),(18,17),(17,16),(16,15),(15,14),(14,13),(13,12),(12,9),(11,34),(7,22),(9,8),(8,28),(7,10)] (M' := 54539062400) (A' := inpA 4079) (by decide +kernel) s105
lemma s182 : SubRefuteFrom 20800 (inpA 3839) 3 := transportASub [(33,32),(33,31),(32,30),(31,29),(30,28),(29,27),(28,26),(27,25),(26,24),(25,23),(24,22),(23,21),(22,20),(21,19),(20,18),(19,17),(18,16),(17,15),(16,14),(15,13),(14,10),(13,12),(12,34),(10,9),(10,8),(9,7),(8,11),(7,6),(6,35)] (M' := 51539610624) (A' := inpA 4093) (by decide +kernel) s80
lemma s183 : SubRefuteFrom 920128896 (inpA 3839) 7 := transportASub [(31,30),(32,26),(31,25),(30,24),(26,9),(26,21),(26,20),(26,27),(25,33),(24,19),(21,18),(20,28),(19,34),(18,17),(17,16),(16,15),(15,14),(14,13),(13,12),(12,8),(10,23),(9,7),(8,29),(7,35)] (M' := 61083749888) (A' := inpA 4079) (by decide +kernel) s108
lemma s184 : SubRefuteFrom 22554084672 (inpA 3839) 6 := transportASub [(13,34),(13,33),(14,32),(13,31),(12,30),(14,29),(13,28),(12,27),(13,25),(13,22),(14,26),(13,21),(12,24),(14,20),(13,19),(12,18),(14,17),(13,16),(12,15),(7,10),(7,9)] (M' := 117469632) (A' := inpA 3839) (by decide +kernel) s149
lemma s185 : SubRefuteFrom 21480079360 (inpA 3839) 3 := transportASub [(33,32),(32,10),(10,35),(10,22),(10,11),(11,21),(10,20),(11,19),(10,18),(11,17),(10,16),(11,15),(10,14),(11,13),(10,12)] (M' := 51539610624) (A' := inpA 4093) (by decide +kernel) s80
lemma s186 : SubRefuteFrom 24960 (inpA 3839) 3 := transportASub [(33,32),(33,31),(32,30),(31,29),(30,28),(29,27),(28,26),(27,25),(26,24),(25,23),(24,22),(23,21),(22,20),(21,19),(20,18),(19,17),(18,16),(17,15),(16,14),(15,13),(14,10),(13,34),(10,9),(10,8),(9,7),(8,11),(7,35)] (M' := 51539610624) (A' := inpA 4093) (by decide +kernel) s80
lemma s187 : SubRefuteFrom 391999488 (inpA 3839) 6 := transportASub [(32,29),(32,26),(23,20),(29,17),(20,16),(26,21),(23,15),(22,25),(21,14),(20,27),(19,28),(18,24),(17,13),(16,31),(15,12),(14,33),(13,34),(12,30)] (M' := 29451091968) (A' := inpA 4095) (by decide +kernel) s46
lemma s188 : SubRefuteFrom 1597824 (inpA 3839) 4 := transportASub [(31,29),(29,27),(28,25),(27,23),(23,22),(25,21),(23,20),(23,19),(22,18),(21,17),(20,26),(19,24),(18,16),(17,15),(16,14),(15,13),(14,32),(13,30),(6,7)] (M' := 5452595520) (A' := inpA 3839) (by decide +kernel) s141
lemma s189 : SubRefuteFrom 24702186944 (inpA 3839) 9 := transportASub [(33,32),(32,17),(17,35),(29,27),(27,23),(26,22),(22,21),(21,20),(23,19),(22,6),(21,18),(20,12),(19,30),(18,24),(17,15),(15,10),(15,14),(14,16),(11,34),(12,28),(11,9),(10,7),(9,8),(8,13),(7,31),(6,25)] (M' := 55616683200) (A' := inpA 4091) (by decide +kernel) s97
lemma s190 : SubRefuteFrom 25082033600 (inpA 3837) 9 := transportASub [(33,32),(32,35),(27,26),(26,29),(21,17),(20,16),(17,15),(15,14),(17,13),(16,22),(15,12),(14,23),(13,19),(12,18),(9,8),(8,11)] (M' := 55629843648) (A' := inpA 4093) (by decide +kernel) s84
lemma s191 : SubRefuteFrom 22900987200 (inpA 3837) 7 := transportASub [(33,32),(32,16),(28,30),(27,23),(26,12),(23,21),(22,20),(21,19),(20,18),(19,15),(18,14),(14,11),(16,35),(15,10),(14,17),(11,9),(12,29),(11,8),(10,31),(9,7),(8,13),(7,6),(6,25)] (M' := 55616679936) (A' := inpA 4091) (by decide +kernel) s95
lemma s192 : SubRefuteFrom 22554170688 (inpA 3837) 7 := transportASub [(11,34),(11,17),(17,33),(11,29),(29,32),(17,31),(11,30),(11,27),(11,26),(11,23),(23,22),(22,6),(17,12),(17,20),(11,24),(17,19),(11,10),(10,18),(11,16),(10,15),(12,28),(11,14),(10,7),(7,13),(7,8),(6,25)] (M' := 855850176) (A' := inpA 4091) (by decide +kernel) s94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s193 : SubRefuteFrom 357913920 (inpA 3839) 6 := prove_submatAS (target := 353636608) (ngoal := 4277312) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s194 : SubRefuteFrom 21810464000 (inpA 3837) 5 := prove_submatAS (target := 17515413760) (ngoal := 4295050240) (m60 := 65535) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s195 : SubRefuteFrom 22906492224 (inpA 3837) 9 := prove_submatAS (target := 18607247616) (ngoal := 4299244608) (m60 := 0x3fffffffffffff) (guard := 545392672) (binit := 596252769) (lanes := [(22906406208,8),(22900987200,8),(22554170688,8),(357913920,7),(21810464000,6)]) (by decide +kernel) (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s138) (bc s191 (bc s192 (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s193) (bc s194 ball_nil))))) (by decide +kernel)
lemma s196 : SubRefuteFrom 7635497408 (inpA 3837) 9 := transportASub [(33,31),(31,16),(27,25),(25,22),(22,21),(21,19),(20,26),(19,28),(18,24),(16,15),(15,13),(14,32),(13,34),(12,30),(9,7),(7,10)] (M' := 22906492224) (A' := inpA 3837) (by decide +kernel) s195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s197 : SubRefuteFrom 25088062912 (inpA 3837) 11 := prove_submatAS (target := 18607780096) (ngoal := 6480282816) (m60 := 0x7ffffffffffffffffffffffff) (guard := 142971416741920) (binit := 174239869442145) (lanes := [(392000960,10),(24702186944,10),(25087968704,10),(25082033600,10),(22906492224,10),(7635497408,10),(20800,4),(5368709440,4)]) (by decide +kernel) (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s146) (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s189) (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s144) (bc s190 (bc s195 (bc s196 (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s182) (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s177) ball_nil)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s198 : SubRefuteFrom 59993193920 (inpA 3837) 12 := prove_submatAS (target := 19144653056) (ngoal := 40848540864) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(25088062912,12)]) (by decide +kernel) (bc s197 ball_nil) (by decide +kernel)
lemma s199 : SubRefuteFrom 23991510400 (inpA 3835) 8 := transportASub [(29,28),(28,30),(12,6),(6,26),(12,25),(6,24),(12,23),(6,22),(12,21),(6,20),(12,19),(16,32),(6,18),(12,17),(6,15),(10,31),(6,11),(8,13),(6,9)] (M' := 24696157632) (A' := inpA 3839) (by decide +kernel) s35
lemma s200 : SubRefuteFrom 23628177408 (inpA 3835) 5 := transportASub [(32,15),(26,24),(26,23),(24,21),(23,20),(22,25),(21,19),(20,27),(19,28),(16,31),(15,14),(14,33),(13,34)] (M' := 28353601536) (A' := inpA 4095) (by decide +kernel) s41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s201 : SubRefuteFrom 23628178816 (inpA 3835) 8 := prove_submatAS (target := 17181450496) (ngoal := 6446728320) (m60 := 34359738367) (guard := 2080) (binit := 2338) (lanes := [(23628177408,6),(24960,4)]) (by decide +kernel) (bc s200 (bc s157 ball_nil)) (by decide +kernel)
lemma s202 : SubRefuteFrom 369190272 (inpA 3835) 6 := transportASub [(28,27),(29,26),(28,30),(27,25),(26,12),(25,6),(12,32),(12,16),(12,15),(6,31),(6,10),(8,13),(6,9)] (M' := 7516221888) (A' := inpA 3839) (by decide +kernel) s32
lemma s203 : SubRefuteFrom 374956032 (inpA 3835) 5 := transportASub [(32,30),(32,29),(30,24),(29,23),(26,21),(24,18),(23,17),(22,25),(21,16),(20,27),(19,28),(18,15),(17,14),(16,31),(15,13),(14,33),(13,34)] (M' := 28360310784) (A' := inpA 4095) (by decide +kernel) s39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s204 : SubRefuteFrom 5858688 (inpA 3839) 5 := prove_submatAS (target := 1581312) (ngoal := 4277376) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s205 : SubRefuteFrom 374957440 (inpA 3835) 8 := prove_submatAS (target := 337125632) (ngoal := 37831808) (m60 := 68719476735) (guard := 133152) (binit := 141473) (lanes := [(369190272,7),(374956032,6),(5858688,6)]) (by decide +kernel) (bc s202 (bc s203 (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s204) ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s206 : SubRefuteFrom 23997277568 (inpA 3835) 10 := prove_submatAS (target := 17516994816) (ngoal := 6480282752) (m60 := 0xffffffffffffff) (guard := 34905131040) (binit := 39301290081) (lanes := [(23991510400,9),(23628178816,9),(374957440,9),(23997276160,8),(100687872,4),(23628177408,6)]) (by decide +kernel) (bc s199 (bc s201 (bc s205 (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s179) (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s151) (bc s200 ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s207 : SubRefuteFrom 58902408576 (inpA 3835) 11 := prove_submatAS (target := 18053867776) (ngoal := 40848540800) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(23997277568,11)]) (by decide +kernel) (bc s206 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s208 : SubRefuteFrom 59993193920 (inpA 3835) 12 := prove_submatAS (target := 19144653056) (ngoal := 40848540864) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(58902408576,12)]) (by decide +kernel) (bc s207 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s209 : SubRefuteFrom 374956032 (inpA 3831) 6 := prove_submatAS (target := 337125376) (ngoal := 37830656) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s210 : SubRefuteFrom 25088061440 (inpA 3831) 9 := prove_submatAS (target := 18607779840) (ngoal := 6480281600) (m60 := 0xfffffffffffffff) (guard := 2080) (binit := 2213) (lanes := [(21480079360,4),(374956032,7)]) (by decide +kernel) (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s185) (bc s209 ball_nil)) (by decide +kernel)
lemma s211 : SubRefuteFrom 23997187456 (inpA 3831) 7 := transportASub [(34,11),(6,32),(28,29),(24,26),(17,22),(17,12),(12,13),(13,21),(17,20),(12,19),(13,18),(12,16),(13,15),(12,14),(11,10),(10,35),(6,30),(7,31),(6,8)] (M' := 38168312000) (A' := inpA 4091) (by decide +kernel) s93
lemma s212 : SubRefuteFrom 23628178816 (inpA 3831) 7 := transportASub [(33,32),(32,23),(19,22),(22,27),(19,26),(27,24),(26,21),(22,20),(24,18),(23,17),(22,25),(21,16),(20,29),(19,28),(18,15),(17,14),(16,31),(15,13),(14,35),(13,34),(9,8),(8,11),(7,10)] (M' := 54539062400) (A' := inpA 4079) (by decide +kernel) s105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s213 : SubRefuteFrom 23997277568 (inpA 3831) 9 := prove_submatAS (target := 17516994816) (ngoal := 6480282752) (m60 := 0xffffffffffffff) (guard := 133152) (binit := 141409) (lanes := [(23997187456,8),(23628178816,8),(374956032,7)]) (by decide +kernel) (bc s211 (bc s212 (bc s209 ball_nil))) (by decide +kernel)
lemma s214 : SubRefuteFrom 5592384 (inpA 3831) 5 := transportASub [(18,19),(12,13),(6,7)] (M' := 5858688) (A' := inpA 3839) (by decide +kernel) s204
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s215 : SubRefuteFrom 21480161280 (inpA 3831) 4 := prove_submatAS (target := 17180917760) (ngoal := 4299243520) (m60 := 255) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s216 : SubRefuteFrom 22554170688 (inpA 3831) 8 := prove_submatAS (target := 18254926080) (ngoal := 4299244608) (m60 := 68719476735) (guard := 133152) (binit := 145569) (lanes := [(22554084672,7),(5592384,6),(21480161280,5)]) (by decide +kernel) (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s184) (bc s214 (bc s215 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s217 : SubRefuteFrom 22906492224 (inpA 3831) 9 := prove_submatAS (target := 18607247616) (ngoal := 4299244608) (m60 := 0x3fffffffffffff) (guard := 32) (binit := 32) (lanes := [(22554170688,9)]) (by decide +kernel) (bc s216 ball_nil) (by decide +kernel)
lemma s218 : SubRefuteFrom 7635468736 (inpA 3831) 7 := transportASub [(22,10),(22,28),(10,32),(28,31),(22,30),(10,29),(22,27),(10,23),(18,26),(10,21),(10,17),(10,16),(10,15),(10,14),(10,13),(10,12),(10,11),(8,19),(6,25)] (M' := 391906752) (A' := inpA 3839) (by decide +kernel) s140
lemma s219 : SubRefuteFrom 102260736 (inpA 3831) 4 := transportASub [(31,29),(29,27),(28,25),(27,23),(23,8),(25,6),(23,22),(23,21),(22,20),(21,19),(20,26),(19,24),(8,32),(6,30),(8,14),(6,13),(8,12),(6,11),(8,10),(6,9),(6,7)] (M' := 5452595520) (A' := inpA 3839) (by decide +kernel) s141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s220 : SubRefuteFrom 7635497408 (inpA 3831) 9 := prove_submatAS (target := 1159475456) (ngoal := 6476021952) (m60 := 0x3fffffffffffff) (guard := 8521760) (binit := 9574497) (lanes := [(119304640,8),(7518056896,8),(7635468736,8),(102260736,5)]) (by decide +kernel) (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s148) (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s173) (bc s218 (bc s219 ball_nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s221 : SubRefuteFrom 25088062912 (inpA 3831) 11 := prove_submatAS (target := 18607780096) (ngoal := 6480282816) (m60 := 0x7ffffffffffffffffffffffff) (guard := 2233928386592) (binit := 2303738648673) (lanes := [(392000960,10),(24702186944,10),(25087968704,10),(25088061440,10),(23997277568,10),(22906492224,10),(7635497408,10)]) (by decide +kernel) (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s146) (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s189) (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s144) (bc s210 (bc s213 (bc s217 (bc s220 ball_nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s222 : SubRefuteFrom 59993193920 (inpA 3831) 12 := prove_submatAS (target := 19144653056) (ngoal := 40848540864) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(25088062912,12)]) (by decide +kernel) (bc s221 ball_nil) (by decide +kernel)
lemma s223 : SubRefuteFrom 25088062912 (inpA 3823) 11 := transportASub [(22,25),(20,26),(19,28),(18,24),(16,31),(14,32),(13,34),(12,30),(7,10)] (M' := 25088062912) (A' := inpA 3831) (by decide +kernel) s221
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s224 : SubRefuteFrom 59993193920 (inpA 3823) 12 := prove_submatAS (target := 19144653056) (ngoal := 40848540864) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(25088062912,12)]) (by decide +kernel) (bc s223 ball_nil) (by decide +kernel)
lemma s225 : SubRefuteFrom 23997277568 (inpA 3807) 10 := transportASub [(22,25),(20,26),(19,28),(16,31),(14,32),(13,34),(7,10)] (M' := 23997277568) (A' := inpA 3835) (by decide +kernel) s206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s226 : SubRefuteFrom 58902408576 (inpA 3807) 11 := prove_submatAS (target := 18053867776) (ngoal := 40848540800) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(23997277568,11)]) (by decide +kernel) (bc s225 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s227 : SubRefuteFrom 59993193920 (inpA 3807) 12 := prove_submatAS (target := 19144653056) (ngoal := 40848540864) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(58902408576,12)]) (by decide +kernel) (bc s226 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s228 : SubRefuteFrom 59993193920 (inpA 3775) 12 := prove_submatAS (target := 19144653056) (ngoal := 40848540864) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s229 : SubRefuteFrom 59993193920 (inpA 3711) 12 := prove_submatAS (target := 19144653056) (ngoal := 40848540864) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s230 : SubRefuteFrom 59993193920 (inpA 2815) 12 := prove_submatAS (target := 19144653056) (ngoal := 40848540864) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s231 : SubRefuteFrom 59993193920 (inpA 1791) 12 := prove_submatAS (target := 19144653056) (ngoal := 40848540864) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
abbrev L232 : List (ℕ × ℕ) := [(59992968640,11),(937393600,11),(42540628416,11),(24696157632,9),(23997276160,8),(21474837760,4),(57996217728,8),(22548665664,7),(20800,4),(920128896,8),(22554084672,7),(21480079360,4),(5368709440,4),(24960,4),(100687872,4),(7518056896,8),(391999488,7),(1597824,5),(24702186944,10)]
abbrev I232 : List W := mkInpwA 59993193920 19144653056 L232 (inpA 3839)
abbrev f232 (k : ℕ) (s : St) : Bool := !noptF 59993193920 19144653056 40848540864 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820 k s.cn s.ls s.pz s.ws
abbrev r232 : List St := (I232.sublists.filter (fun l => reqIn 59993193920 [34905131040, 17452565520, 2181570690, 1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] l && okRoot 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820 0x229e5928a28a25928964a248e1861 12 l)).map (fun l => ⟨true, 0, Nat.sub 0x229e5928a28a25928964a248e1861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c232 : checkNodeS 59993193920 19144653056 40848540864 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820 0x229e5928a28a25928964a248e1861 12 L232 = true := by decide +kernel
def o232k : List St := (r232).flatMap (kidsL 59993193920 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o232s_0 : ((o232k).take 4).all (f232 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o232s_1 : (((o232k).drop 4).take 5).all (f232 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o232s_2 : (((o232k).drop 9).take 3).all (f232 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o232s_3 : (((o232k).drop 12).take 3).all (f232 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o232s_4 : (((o232k).drop 15).take 2).all (f232 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o232s_5 : (((o232k).drop 17).take 1).all (f232 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o232s_6 : (((o232k).drop 18).take 8).all (f232 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o232s_7 : (((o232k).drop 26).take 5).all (f232 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o232s_d8 : ((o232k).drop 31).all (f232 11) = true := by decide +kernel
lemma o232s_d7 : ((o232k).drop 26).all (f232 11) = true := all_next (o232k) (f232 11) 26 5 o232s_7 o232s_d8
lemma o232s_d6 : ((o232k).drop 18).all (f232 11) = true := all_next (o232k) (f232 11) 18 8 o232s_6 o232s_d7
lemma o232s_d5 : ((o232k).drop 17).all (f232 11) = true := all_next (o232k) (f232 11) 17 1 o232s_5 o232s_d6
lemma o232s_d4 : ((o232k).drop 15).all (f232 11) = true := all_next (o232k) (f232 11) 15 2 o232s_4 o232s_d5
lemma o232s_d3 : ((o232k).drop 12).all (f232 11) = true := all_next (o232k) (f232 11) 12 3 o232s_3 o232s_d4
lemma o232s_d2 : ((o232k).drop 9).all (f232 11) = true := all_next (o232k) (f232 11) 9 3 o232s_2 o232s_d3
lemma o232s_d1 : ((o232k).drop 4).all (f232 11) = true := all_next (o232k) (f232 11) 4 5 o232s_1 o232s_d2
lemma o232s : (o232k).all (f232 11) = true := all_first (o232k) (f232 11) 4 o232s_0 o232s_d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o232 : (r232).all (f232 12) = true := expand_refute 59993193920 19144653056 40848540864 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820 9 (r232) (by decide +kernel) o232s
lemma q232_9 : RootFree 59993193920 (inpA 3839) 12 [34905131040, 17452565520, 2181570690, 1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] := prove_rootFreeS c232 (bc s145 (bc s147 (bc s178 (bc s35 (bc s179 (bc s180 (bc s181 (bc s33 (bc s182 (bc s183 (bc s184 (bc s185 (bc s177 (bc s186 (bc s151 (bc s173 (bc s187 (bc s188 (bc s189 ball_nil))))))))))))))))))) o232
lemma q232_8 : RootFree 59993193920 (inpA 3839) 12 [17452565520, 2181570690, 1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] := rootFree_split 34905131040 (A' := inpA 1791) (by decide +kernel) (rootFree_of_subRefuteFrom [17452565520, 2181570690, 1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] s231) q232_9
lemma q232_7 : RootFree 59993193920 (inpA 3839) 12 [2181570690, 1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] := rootFree_split 17452565520 (A' := inpA 2815) (by decide +kernel) (rootFree_of_subRefuteFrom [2181570690, 1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] s230) q232_8
lemma q232_6 : RootFree 59993193920 (inpA 3839) 12 [1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] := rootFree_split 2181570690 (A' := inpA 3711) (by decide +kernel) (rootFree_of_subRefuteFrom [1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] s229) q232_7
lemma q232_5 : RootFree 59993193920 (inpA 3839) 12 [67645734912, 1056964608, 16515072, 258048, 4032] := rootFree_split 1090785345 (A' := inpA 3775) (by decide +kernel) (rootFree_of_subRefuteFrom [67645734912, 1056964608, 16515072, 258048, 4032] s228) q232_6
lemma q232_4 : RootFree 59993193920 (inpA 3839) 12 [1056964608, 16515072, 258048, 4032] := rootFree_split 67645734912 (A' := inpA 3807) (by decide +kernel) (rootFree_of_subRefuteFrom [1056964608, 16515072, 258048, 4032] s227) q232_5
lemma q232_3 : RootFree 59993193920 (inpA 3839) 12 [16515072, 258048, 4032] := rootFree_split 1056964608 (A' := inpA 3823) (by decide +kernel) (rootFree_of_subRefuteFrom [16515072, 258048, 4032] s224) q232_4
lemma q232_2 : RootFree 59993193920 (inpA 3839) 12 [258048, 4032] := rootFree_split 16515072 (A' := inpA 3831) (by decide +kernel) (rootFree_of_subRefuteFrom [258048, 4032] s222) q232_3
lemma q232_1 : RootFree 59993193920 (inpA 3839) 12 [4032] := rootFree_split 258048 (A' := inpA 3835) (by decide +kernel) (rootFree_of_subRefuteFrom [4032] s208) q232_2
lemma q232_0 : RootFree 59993193920 (inpA 3839) 12 [] := rootFree_split 4032 (A' := inpA 3837) (by decide +kernel) (rootFree_of_subRefuteFrom [] s198) q232_1
lemma s232 : SubRefuteFrom 59993193920 (inpA 3839) 12 := subRefuteFrom_of_rootFree q232_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s233 : SubRefuteFrom 68719476672 (inpA 3327) 12 := prove_submatAS (target := 19280968448) (ngoal := 49438508224) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 31) (lanes := [(59993193920,13)]) (by decide +kernel) (bc (subRefuteFrom_mono (A' := inpA 3839) (by decide +kernel) s232) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q234_r : RootFree 68719476672 (inpA 3839) 12 [8726282760] := prove_rootFreeS (target := 19280968448) (ngoal := 49438508224) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(59993193920,12)]) (by decide +kernel) (bc s136 ball_nil) (by decide +kernel)
lemma q234 : RootFree 68719476672 (inpA 3839) 12 [] := rootFree_split 8726282760 (A' := inpA 3327) (by decide +kernel) (rootFree_of_subRefuteFrom [] s233) q234_r
lemma s234 : SubRefuteFrom 68719476672 (inpA 3839) 12 := subRefuteFrom_of_rootFree q234
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q235_r : RootFree 68719476672 (inpA 4095) 12 [4363141380] := prove_rootFreeS (target := 19280968448) (ngoal := 49438508224) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(64356335296,12)]) (by decide +kernel) (bc s135 ball_nil) (by decide +kernel)
lemma q235 : RootFree 68719476672 (inpA 4095) 12 [] := rootFree_split 4363141380 (A' := inpA 3839) (by decide +kernel) (rootFree_of_subRefuteFrom [] s234) q235_r
lemma s235 : SubRefuteFrom 68719476672 (inpA 4095) 12 := subRefuteFrom_of_rootFree q235
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s236 : SubRefuteFrom 68719476735 (inpA 3838) 13 := prove_submatAS (target := 19280968448) (ngoal := 49438508287) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 31) (lanes := [(59993193975,14)]) (by decide +kernel) (bc s38 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s237 : SubRefuteFrom 38177341475 (inpA 4094) 6 := prove_submatAS (target := 1628176384) (ngoal := 36549165091) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s238 : SubRefuteFrom 732692523 (inpA 4094) 5 := prove_submatAS (target := 690749440) (ngoal := 41943083) (m60 := 68719476735) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s239 : SubRefuteFrom 46903590955 (inpA 4094) 7 := prove_submatAS (target := 1764491264) (ngoal := 45139099691) (m60 := 0x7fffffffffffffff) (guard := 2080) (binit := 2144) (lanes := [(38177341475,7),(732692523,6)]) (by decide +kernel) (bc s237 (bc s238 ball_nil)) (by decide +kernel)
lemma s240 : SubRefuteFrom 715825194 (inpA 4094) 6 := transportASub [(34,32),(32,28),(30,24),(28,22),(26,20),(24,18),(22,16),(20,14),(18,12),(16,11),(14,10),(12,9),(11,8),(10,7),(9,6),(8,5),(7,4),(6,3),(5,35),(4,2),(3,33),(2,1),(1,31)] (M' := 45812981760) (A' := inpA 4095) (by decide +kernel) s51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s241 : SubRefuteFrom 46182346795 (inpA 4094) 6 := prove_submatAS (target := 1076637696) (ngoal := 45105709099) (m60 := 0xfffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s242 : SubRefuteFrom 38168309795 (inpA 4094) 6 := transportASub [(22,21),(21,20),(20,17),(16,15),(17,23),(16,14),(15,13),(14,12),(13,19),(12,18)] (M' := 38177341475) (A' := inpA 4094) (by decide +kernel) s237
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s243 : SubRefuteFrom 10915881 (inpA 4095) 3 := prove_submatAS (target := 2363392) (ngoal := 8552489) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s244 : SubRefuteFrom 11995754507 (inpA 4094) 6 := transportASub [(34,33),(33,35),(28,27),(27,29),(22,21),(21,20),(20,17),(17,15),(17,14),(16,13),(15,23),(14,12),(13,19),(12,18),(4,3),(3,5)] (M' := 38177341475) (A' := inpA 4094) (by decide +kernel) s237
lemma s245 : SubRefuteFrom 715825194 (inpA 4095) 6 := transportASub [(34,32),(32,28),(30,24),(28,22),(26,20),(24,18),(22,16),(20,14),(18,12),(16,11),(14,10),(12,9),(11,8),(10,7),(9,6),(8,5),(7,4),(6,3),(5,35),(4,2),(3,33),(2,1),(1,31)] (M' := 45812981760) (A' := inpA 4095) (by decide +kernel) s51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s246 : SubRefuteFrom 732868651 (inpA 4095) 7 := prove_submatAS (target := 690761728) (ngoal := 42106923) (m60 := 0xffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(732868608,7),(715825194,7)]) (by decide +kernel) (bc s56 (bc s245 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s247 : SubRefuteFrom 46903767083 (inpA 4094) 9 := prove_submatAS (target := 1764503552) (ngoal := 45139263531) (m60 := 0x7ffffffffffffffffffffffff) (guard := 142971416741920) (binit := 147509134108833) (lanes := [(46903590955,8),(715825194,7),(46182346795,7),(38168309795,7),(10915881,4),(11995754507,7),(38177341475,7),(732868651,8)]) (by decide +kernel) (bc s239 (bc s240 (bc s241 (bc s242 (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s243) (bc s244 (bc s237 (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s246) ball_nil)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s248 : SubRefuteFrom 20724842515 (inpA 4095) 5 := prove_submatAS (target := 18539610112) (ngoal := 2185232403) (m60 := 68719476735) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s249 : SubRefuteFrom 55629840435 (inpA 4095) 7 := prove_submatAS (target := 19076481024) (ngoal := 36553359411) (m60 := 0x7fffffffffffffff) (guard := 2080) (binit := 2144) (lanes := [(55629840384,7),(20724842515,6)]) (by decide +kernel) (bc s116 (bc s248 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s250 : SubRefuteFrom 55630049331 (inpA 4095) 8 := prove_submatAS (target := 19076493312) (ngoal := 36553556019) (m60 := 0x7ffffffffffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(55630049280,8),(55629840435,8)]) (by decide +kernel) (bc s117 (bc s249 ball_nil)) (by decide +kernel)
lemma s251 : SubRefuteFrom 26850201625 (inpA 4094) 6 := transportASub [(34,29),(25,33),(25,32),(29,24),(29,28),(28,27),(27,26),(26,22),(25,21),(24,20),(22,17),(22,23),(21,19),(20,16),(19,15),(17,14),(16,35),(15,31),(14,13),(13,12),(12,30),(4,5),(1,3),(1,2)] (M' := 38177341475) (A' := inpA 4094) (by decide +kernel) s237
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s252 : SubRefuteFrom 27269632025 (inpA 4094) 7 := prove_submatAS (target := 18675404800) (ngoal := 8594227225) (m60 := 0xffffffffffffff) (guard := 32) (binit := 32) (lanes := [(26850201625,7)]) (by decide +kernel) (bc s251 ball_nil) (by decide +kernel)
lemma s253 : SubRefuteFrom 28998217755 (inpA 4094) 7 := transportASub [(33,23),(19,22),(19,18),(19,26),(27,21),(26,20),(22,17),(18,16),(23,15),(22,25),(21,29),(20,14),(19,28),(18,24),(17,13),(16,31),(15,35),(14,12),(13,34),(12,30),(3,5),(1,4)] (M' := 55629840435) (A' := inpA 4095) (by decide +kernel) s249
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s254 : SubRefuteFrom 64356331579 (inpA 4094) 10 := prove_submatAS (target := 19212808192) (ngoal := 45143523387) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 8521760) (binit := 9054304) (lanes := [(46903767083,10),(55630049331,9),(27269632025,8),(28998217755,8)]) (by decide +kernel) (bc s247 (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s250) (bc s252 (bc s253 ball_nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s255 : SubRefuteFrom 64356093632 (inpA 4095) 9 := prove_submatAS (target := 19212798464) (ngoal := 45143295168) (m60 := 0x7ffffffffffffffffffffffff) (guard := 545392672) (binit := 579479713) (lanes := [(61218229824,8),(732695232,7),(29451091968,7),(55629840384,7),(63265308672,7)]) (by decide +kernel) (bc s77 (bc s57 (bc s46 (bc s116 (bc s49 ball_nil))))) (by decide +kernel)
lemma s256 : SubRefuteFrom 988286650 (inpA 4095) 7 := transportASub [(33,27),(32,26),(27,21),(26,20),(28,29),(27,24),(26,17),(24,16),(22,23),(21,18),(20,15),(18,14),(17,13),(16,12),(15,11),(14,10),(13,9),(12,8),(11,34),(10,35),(9,30),(8,7),(7,31),(4,5),(0,3),(0,2)] (M' := 55629840435) (A' := inpA 4095) (by decide +kernel) s249
lemma s257 : SubRefuteFrom 732695275 (inpA 4095) 7 := transportASub [(23,25),(21,24),(19,29),(18,27),(16,14),(14,10),(11,9),(9,8),(11,13),(10,7),(9,12),(8,6),(7,17),(6,15),(1,5),(0,3)] (M' := 732868651) (A' := inpA 4095) (by decide +kernel) s246
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s258 : SubRefuteFrom 1005326075 (inpA 4095) 8 := prove_submatAS (target := 959187456) (ngoal := 46138619) (m60 := 0x7ffffffffffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(988286650,8),(732695275,8)]) (by decide +kernel) (bc s256 (bc s257 ball_nil)) (by decide +kernel)
lemma s259 : SubRefuteFrom 596379875 (inpA 4095) 6 := transportASub [(34,32),(32,30),(32,28),(28,26),(30,24),(28,22),(26,20),(26,18),(24,21),(23,25),(22,16),(21,14),(20,12),(19,29),(18,27),(16,10),(12,9),(14,8),(11,7),(12,6),(11,13),(10,5),(9,4),(8,3),(7,17),(6,15),(5,31),(4,2),(3,1),(2,0),(1,35),(0,33)] (M' := 45812981760) (A' := inpA 4095) (by decide +kernel) s51
lemma s260 : SubRefuteFrom 28360310810 (inpA 4095) 6 := transportASub [(34,13),(13,17),(28,19),(23,22),(22,25),(21,27),(19,29),(17,16),(16,14),(15,12),(14,11),(13,10),(12,9),(11,8),(10,7),(9,6),(8,5),(7,4),(6,3),(5,2),(4,31),(3,33),(2,1),(1,35)] (M' := 45812981760) (A' := inpA 4095) (by decide +kernel) s51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s261 : SubRefuteFrom 10750569 (inpA 4095) 4 := prove_submatAS (target := 2361856) (ngoal := 8388713) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s262 : SubRefuteFrom 64356093691 (inpA 4095) 10 := prove_submatAS (target := 19212798464) (ngoal := 45143295227) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 2233928386592) (binit := 2580797859936) (lanes := [(64356093632,10),(1005326075,9),(55629840435,8),(61218229824,8),(596379875,7),(28360310810,7),(10750569,5)]) (by decide +kernel) (bc s255 (bc s258 (bc s249 (bc s77 (bc s259 (bc s260 (bc s261 ball_nil))))))) (by decide +kernel)
lemma s263 : SubRefuteFrom 596523235 (inpA 4095) 7 := transportASub [(9,29),(9,28),(9,27),(15,21),(9,26),(21,25),(15,24),(13,19),(7,6),(15,20),(15,14),(14,8),(13,12),(12,18),(9,4),(8,3),(7,17),(6,23),(5,10),(4,2),(3,1),(2,0),(1,16),(0,22)] (M' := 15711936) (A' := inpA 4095) (by decide +kernel) s67
lemma s264 : SubRefuteFrom 10918505 (inpA 4095) 6 := transportASub [(34,32),(32,28),(30,24),(28,20),(26,16),(24,14),(24,12),(22,11),(20,10),(18,9),(18,19),(16,8),(14,7),(12,6),(12,13),(11,29),(10,5),(9,27),(8,4),(7,3),(6,25),(5,35),(4,2),(3,33),(2,1),(1,0),(0,31)] (M' := 45812981760) (A' := inpA 4095) (by decide +kernel) s51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s265 : SubRefuteFrom 698784361 (inpA 4095) 7 := prove_submatAS (target := 690231808) (ngoal := 8552553) (m60 := 0xffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(698784320,7),(10918505,7)]) (by decide +kernel) (bc s58 (bc s264 ball_nil)) (by decide +kernel)
lemma s266 : SubRefuteFrom 187478731 (inpA 4095) 7 := transportASub [(28,26),(26,25),(25,23),(23,22),(22,20),(21,24),(20,19),(19,29),(18,27),(16,14),(14,13),(13,11),(11,10),(10,8),(9,12),(8,7),(7,17),(6,15),(4,2),(2,1),(1,5),(0,3)] (M' := 698784361) (A' := inpA 4095) (by decide +kernel) s265
lemma s267 : SubRefuteFrom 587348195 (inpA 4095) 6 := transportASub [(34,32),(32,28),(30,26),(30,24),(24,19),(28,22),(24,20),(26,18),(22,23),(24,21),(23,16),(22,14),(21,12),(20,11),(19,10),(18,9),(14,25),(16,8),(14,7),(14,6),(11,29),(12,27),(11,13),(10,5),(9,4),(8,3),(7,17),(6,15),(5,31),(4,2),(3,1),(2,0),(1,35),(0,33)] (M' := 45812981760) (A' := inpA 4095) (by decide +kernel) s51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s268 : SubRefuteFrom 721599211 (inpA 4095) 7 := prove_submatAS (target := 687880704) (ngoal := 33718507) (m60 := 0x7fffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(721599168,7),(587348195,7)]) (by decide +kernel) (bc s60 (bc s267 ball_nil)) (by decide +kernel)
lemma s269 : SubRefuteFrom 11451115 (inpA 4095) 7 := transportASub [(28,26),(26,22),(23,21),(21,20),(23,25),(22,19),(21,24),(20,18),(19,29),(18,27),(11,13),(9,12),(7,17),(6,15),(1,5),(0,3)] (M' := 721599211) (A' := inpA 4095) (by decide +kernel) s268
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s270 : SubRefuteFrom 732871403 (inpA 4095) 9 := prove_submatAS (target := 690764288) (ngoal := 42107115) (m60 := 0xfffffffffffffffffffffffff) (guard := 142971416741920) (binit := 151837320026208) (lanes := [(732871360,9),(732695275,8),(596523235,8),(698784361,8),(187478731,8),(721599211,8),(11451115,8),(715825194,7)]) (by decide +kernel) (bc s63 (bc s257 (bc s263 (bc s265 (bc s266 (bc s268 (bc s269 (bc s245 ball_nil)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s271 : SubRefuteFrom 46903769835 (inpA 4095) 10 := prove_submatAS (target := 1764506112) (ngoal := 45139263723) (m60 := 0x7fffffffffffffffffffffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(46903769792,10),(732871403,10)]) (by decide +kernel) (bc s72 (bc s270 ball_nil)) (by decide +kernel)
lemma s272 : SubRefuteFrom 29451204288 (inpA 4095) 9 := transportASub [(32,11),(11,23),(32,26),(23,35),(11,29),(29,20),(11,9),(26,17),(20,33),(21,27),(23,16),(20,6),(21,18),(20,15),(9,30),(18,24),(17,14),(16,10),(15,22),(14,13),(13,34),(11,28),(11,12),(10,7),(9,19),(7,31),(6,25)] (M' := 64356093632) (A' := inpA 4095) (by decide +kernel) s255
lemma s273 : SubRefuteFrom 29451091995 (inpA 4095) 7 := transportASub [(13,34),(15,17),(17,33),(17,19),(13,32),(15,23),(23,31),(15,25),(21,27),(12,30),(19,29),(18,24),(17,28),(13,26),(15,22),(12,20),(13,16),(12,14),(4,1),(1,5)] (M' := 732868651) (A' := inpA 4095) (by decide +kernel) s246
lemma s274 : SubRefuteFrom 29444124699 (inpA 4095) 7 := transportASub [(33,35),(27,29),(21,17),(20,16),(17,15),(17,13),(16,22),(15,23),(14,12),(13,19),(12,18),(3,5)] (M' := 55629840435) (A' := inpA 4095) (by decide +kernel) s249
lemma s275 : SubRefuteFrom 28998217755 (inpA 4095) 7 := transportASub [(33,23),(19,22),(19,18),(19,26),(27,21),(26,20),(22,17),(18,16),(23,15),(22,25),(21,29),(20,14),(19,28),(18,24),(17,13),(16,31),(15,35),(14,12),(13,34),(12,30),(3,5),(1,4)] (M' := 55629840435) (A' := inpA 4095) (by decide +kernel) s249
lemma s276 : SubRefuteFrom 460173339 (inpA 4095) 7 := transportASub [(28,29),(22,23),(16,17),(4,5)] (M' := 732868651) (A' := inpA 4095) (by decide +kernel) s246
lemma s277 : SubRefuteFrom 323747859 (inpA 4095) 4 := transportASub [(11,28),(11,27),(6,9),(11,26),(11,23),(9,25),(6,24),(9,18),(18,21),(11,22),(6,20),(9,19),(11,17),(6,16),(9,15),(11,14),(6,13),(9,12),(6,10),(6,8),(6,7),(4,5),(2,1),(1,0),(0,3)] (M' := 10750569) (A' := inpA 4095) (by decide +kernel) s261
lemma s278 : SubRefuteFrom 26850099225 (inpA 4095) 4 := transportASub [(11,34),(6,33),(11,32),(6,31),(9,30),(11,29),(6,28),(9,27),(11,26),(11,23),(6,25),(9,24),(18,21),(11,22),(6,20),(9,19),(11,17),(6,16),(9,15),(11,14),(6,13),(9,12),(6,10),(6,8),(6,7),(4,5),(0,3)] (M' := 10750569) (A' := inpA 4095) (by decide +kernel) s261
lemma s279 : SubRefuteFrom 184594443 (inpA 4095) 4 := transportASub [(11,27),(11,26),(6,25),(9,24),(6,22),(6,20),(6,19),(11,23),(11,15),(6,18),(9,21),(11,14),(6,13),(9,12),(6,10),(6,8),(6,7),(4,2),(2,5),(2,1),(1,0),(0,3)] (M' := 10750569) (A' := inpA 4095) (by decide +kernel) s261
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s280 : SubRefuteFrom 29451202587 (inpA 4095) 9 := prove_submatAS (target := 18675937280) (ngoal := 10775265307) (m60 := 0xfffffffffffffffffffffffff) (guard := 9150170671482912) (binit := 10293938733062240) (lanes := [(29451202560,9),(29451091995,8),(29444124699,8),(28998217755,8),(460173339,8),(28360417280,8),(323747859,5),(26850099225,5),(184594443,5)]) (by decide +kernel) (bc s48 (bc s273 (bc s274 (bc s275 (bc s276 (bc s43 (bc s277 (bc s278 (bc s279 ball_nil))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s281 : SubRefuteFrom 29451204315 (inpA 4095) 10 := prove_submatAS (target := 18675937792) (ngoal := 10775266523) (m60 := 0x7fffffffffffffffffffffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(29451204288,10),(29451202587,10)]) (by decide +kernel) (bc s272 (bc s280 ball_nil)) (by decide +kernel)
lemma s282 : SubRefuteFrom 11184810 (inpA 4094) 6 := transportASub [(34,32),(32,28),(30,24),(28,20),(26,16),(24,12),(22,11),(20,10),(18,9),(16,8),(14,7),(12,6),(11,29),(10,5),(9,27),(8,4),(7,25),(6,3),(5,35),(4,2),(3,33),(2,1),(1,31)] (M' := 45812981760) (A' := inpA 4095) (by decide +kernel) s51
lemma s283 : SubRefuteFrom 20406075411 (inpA 4094) 4 := transportASub [(11,34),(11,33),(6,9),(11,32),(9,31),(6,30),(11,29),(9,28),(6,27),(11,26),(11,23),(9,25),(6,24),(9,18),(18,21),(11,22),(6,20),(9,19),(11,17),(6,16),(9,15),(11,14),(6,13),(9,12),(6,10),(6,8),(6,7),(4,5),(2,1),(1,0),(0,3)] (M' := 10750569) (A' := inpA 4095) (by decide +kernel) s261
lemma s284 : SubRefuteFrom 184595147 (inpA 4094) 6 := transportASub [(34,32),(32,30),(32,28),(30,24),(26,22),(28,20),(24,19),(26,18),(22,23),(24,21),(23,16),(22,14),(21,12),(20,11),(19,10),(18,9),(16,8),(16,7),(14,25),(14,6),(9,29),(12,27),(11,5),(10,4),(9,13),(8,3),(7,17),(6,15),(5,2),(4,1),(3,31),(2,0),(1,35),(0,33)] (M' := 45812981760) (A' := inpA 4095) (by decide +kernel) s51
lemma s285 : SubRefuteFrom 28353495066 (inpA 4094) 3 := transportASub [(21,15),(15,34),(21,3),(3,33),(15,32),(3,18),(21,12),(12,31),(15,0),(18,30),(0,29),(3,28),(21,27),(12,26),(15,25),(18,24),(3,22),(12,20),(15,19),(12,16),(12,14),(12,13),(0,4),(4,23),(3,17),(0,5),(0,1)] (M' := 10915881) (A' := inpA 4095) (by decide +kernel) s243
lemma s286 : SubRefuteFrom 60144225792 (inpA 4095) 5 := transportASub [(15,13),(15,16),(13,35),(13,32),(15,26),(16,24),(26,23),(13,22),(24,21),(23,33),(22,31),(21,34),(16,14),(15,12),(14,11),(13,10),(12,9),(11,27),(10,25),(9,28)] (M' := 28353601536) (A' := inpA 4095) (by decide +kernel) s41
lemma s287 : SubRefuteFrom 52613553216 (inpA 4095) 5 := transportASub [(16,35),(30,28),(28,26),(26,23),(23,22),(24,21),(23,20),(22,19),(21,18),(20,17),(19,14),(18,12),(17,15),(16,33),(15,11),(14,10),(11,9),(12,27),(11,13),(10,31),(9,8),(8,7),(7,6),(6,25)] (M' := 28353601536) (A' := inpA 4095) (by decide +kernel) s41
lemma s288 : SubRefuteFrom 26850100825 (inpA 4094) 6 := transportASub [(34,29),(29,25),(30,27),(29,28),(28,26),(27,24),(26,22),(25,20),(24,18),(22,16),(22,23),(18,19),(20,14),(19,12),(18,21),(16,11),(16,10),(12,9),(14,8),(9,7),(12,6),(11,5),(10,17),(9,13),(8,4),(7,3),(6,15),(5,2),(4,35),(3,31),(2,1),(1,0),(0,33)] (M' := 45812981760) (A' := inpA 4095) (by decide +kernel) s51
lemma s289 : SubRefuteFrom 44034165353 (inpA 4094) 6 := transportASub [(15,30),(30,13),(17,28),(28,26),(15,24),(26,22),(24,20),(24,18),(22,16),(20,14),(18,12),(18,19),(17,11),(16,10),(15,9),(14,8),(13,7),(12,6),(11,29),(10,5),(9,27),(8,4),(7,3),(6,25),(5,35),(4,2),(3,33),(2,1),(1,0),(0,31)] (M' := 45812981760) (A' := inpA 4095) (by decide +kernel) s51
lemma s290 : SubRefuteFrom 443129882 (inpA 4094) 6 := transportASub [(34,32),(32,28),(28,26),(30,24),(28,22),(28,29),(26,20),(24,18),(22,16),(22,23),(20,14),(18,12),(16,11),(16,17),(14,10),(12,9),(11,8),(10,7),(9,6),(8,5),(7,4),(6,3),(5,2),(4,35),(3,33),(2,1),(1,31)] (M' := 45812981760) (A' := inpA 4095) (by decide +kernel) s51
lemma s291 : SubRefuteFrom 318844947 (inpA 4094) 4 := transportASub [(11,28),(11,27),(11,26),(6,25),(9,24),(6,22),(6,20),(6,19),(11,23),(11,16),(11,15),(6,18),(9,21),(11,14),(6,13),(9,12),(6,10),(6,8),(6,7),(4,5),(2,1),(1,0),(0,3)] (M' := 10750569) (A' := inpA 4095) (by decide +kernel) s261
lemma s292 : SubRefuteFrom 20401172499 (inpA 4094) 4 := transportASub [(11,34),(11,33),(11,32),(6,31),(9,30),(11,29),(6,28),(9,27),(11,26),(6,25),(9,24),(6,22),(6,20),(6,19),(11,23),(11,16),(11,15),(6,18),(9,21),(11,14),(6,13),(9,12),(6,10),(6,8),(6,7),(4,5),(2,1),(1,0),(0,3)] (M' := 10750569) (A' := inpA 4095) (by decide +kernel) s261
lemma s293 : SubRefuteFrom 54525952050 (inpA 4094) 3 := transportASub [(15,35),(21,34),(15,33),(3,12),(15,18),(21,32),(12,31),(15,0),(18,30),(3,29),(0,28),(21,27),(12,26),(15,25),(18,24),(0,22),(12,20),(15,19),(12,16),(12,14),(12,13),(0,17),(3,23),(3,4),(0,5),(0,1)] (M' := 10915881) (A' := inpA 4095) (by decide +kernel) s243
lemma s294 : SubRefuteFrom 851971200 (inpA 4095) 5 := transportASub [(32,29),(30,24),(29,28),(28,34),(26,22),(23,16),(24,21),(23,25),(22,31),(21,20),(20,19),(19,13),(16,14),(14,11),(13,10),(12,9),(11,27),(10,33),(9,8),(8,7),(7,15)] (M' := 28353601536) (A' := inpA 4095) (by decide +kernel) s41
lemma s295 : SubRefuteFrom 184550091 (inpA 4094) 3 := transportASub [(18,27),(18,23),(23,26),(18,25),(21,24),(18,22),(18,20),(18,19),(16,14),(14,13),(14,11),(13,10),(11,8),(10,7),(9,12),(8,6),(7,17),(6,15),(4,2),(2,1),(1,5),(0,3)] (M' := 10915881) (A' := inpA 4095) (by decide +kernel) s243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s296 : SubRefuteFrom 64356335355 (inpA 4092) 12 := prove_submatAS (target := 19212810752) (ngoal := 45143524603) (m60 := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s297 : SubRefuteFrom 64356335355 (inpA 4090) 12 := prove_submatAS (target := 19212810752) (ngoal := 45143524603) (m60 := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s298 : SubRefuteFrom 64356335355 (inpA 4086) 12 := prove_submatAS (target := 19212810752) (ngoal := 45143524603) (m60 := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s299 : SubRefuteFrom 64356335355 (inpA 4078) 12 := prove_submatAS (target := 19212810752) (ngoal := 45143524603) (m60 := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s300 : SubRefuteFrom 64356335355 (inpA 4062) 12 := prove_submatAS (target := 19212810752) (ngoal := 45143524603) (m60 := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s301 : SubRefuteFrom 62174531193 (inpA 4030) 10 := transportASub [(6,33),(28,29),(24,27),(24,26),(22,23),(18,21),(18,20),(11,34),(10,35),(8,30),(8,9),(6,32),(4,5),(0,3),(0,2)] (M' := 57811406197) (A' := inpA 3838) (by decide +kernel) s4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s302 : SubRefuteFrom 62174764665 (inpA 4030) 11 := prove_submatAS (target := 19212278272) (ngoal := 42962486393) (m60 := 0x7fffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(62174531193,11)]) (by decide +kernel) (bc s301 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s303 : SubRefuteFrom 64356335355 (inpA 4030) 12 := prove_submatAS (target := 19212810752) (ngoal := 45143524603) (m60 := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(62174764665,12)]) (by decide +kernel) (bc s302 ball_nil) (by decide +kernel)
lemma s304 : SubRefuteFrom 27924211354 (inpA 3966) 8 := transportASub [(16,33),(27,24),(24,21),(23,20),(22,25),(21,28),(20,19),(19,26),(16,7),(14,10),(14,15),(13,8),(10,31),(8,34),(8,9),(7,32),(1,4),(1,3),(1,2)] (M' := 23991510422) (A' := inpA 3838) (by decide +kernel) s31
lemma s305 : SubRefuteFrom 11184810 (inpA 3966) 7 := transportASub [(33,31),(31,29),(31,28),(29,26),(28,25),(27,24),(26,23),(25,21),(24,19),(23,22),(22,17),(21,18),(19,16),(19,20),(18,15),(17,10),(16,14),(15,6),(14,13),(13,8),(10,34),(10,11),(8,30),(8,9),(6,32),(6,7),(4,5),(0,3),(0,2),(0,1)] (M' := 22554084693) (A' := inpA 3838) (by decide +kernel) s0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s306 : SubRefuteFrom 53700201650 (inpA 3966) 6 := prove_submatAS (target := 17180395520) (ngoal := 36519806130) (m60 := 134217727) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s307 : SubRefuteFrom 53687299250 (inpA 3966) 6 := transportASub [(21,20),(21,18),(20,17),(18,16),(18,15),(17,23),(16,22),(15,14),(14,13),(13,19)] (M' := 53700201650) (A' := inpA 3966) (by decide +kernel) s306
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s308 : SubRefuteFrom 62292471482 (inpA 3966) 10 := prove_submatAS (target := 17182501376) (ngoal := 45109970106) (m60 := 0xfffffffffffffffffffff) (guard := 8521760) (binit := 9320609) (lanes := [(27924211354,9),(11184810,8),(53700201650,7),(53687299250,7)]) (by decide +kernel) (bc s304 (bc s305 (bc s306 (bc s307 ball_nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s309 : SubRefuteFrom 63366479611 (inpA 3966) 11 := prove_submatAS (target := 18256509440) (ngoal := 45109970171) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(62292471482,11)]) (by decide +kernel) (bc s308 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s310 : SubRefuteFrom 64356335355 (inpA 3966) 12 := prove_submatAS (target := 19212810752) (ngoal := 45143524603) (m60 := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(63366479611,12)]) (by decide +kernel) (bc s309 ball_nil) (by decide +kernel)
lemma s311 : SubRefuteFrom 64356335355 (inpA 3582) 12 := transportASub [(32,33),(26,27),(20,21),(14,15),(8,9),(2,3)] (M' := 59993193975) (A' := inpA 3838) (by decide +kernel) (fun hb => s38 (build_mono hb (by omega)))
lemma s312 : SubRefuteFrom 62292233856 (inpA 3071) 8 := transportASub [(8,6),(7,35),(7,10),(8,33),(7,31),(10,32),(8,30),(7,23),(6,34),(10,22),(8,21),(7,20),(6,19),(10,18),(8,17),(6,15),(8,13),(10,14),(6,12),(8,11),(7,16),(6,9)] (M' := 24696157632) (A' := inpA 3839) (by decide +kernel) s35
lemma s313 : SubRefuteFrom 27924211328 (inpA 3071) 8 := transportASub [(33,35),(29,28),(28,27),(27,26),(26,25),(25,24),(24,21),(23,20),(11,6),(21,30),(20,17),(11,18),(18,16),(17,15),(16,7),(15,31),(11,19),(11,13),(11,12),(6,34),(6,9),(7,22),(6,8)] (M' := 54774205632) (A' := inpA 4093) (by decide +kernel) s83
lemma s314 : SubRefuteFrom 60144225792 (inpA 3071) 6 := transportASub [(7,8),(8,35),(7,34),(6,33),(7,31),(8,32),(6,30),(7,23),(8,22),(6,21),(7,20),(8,19),(6,18),(7,17),(8,16),(6,15),(8,13),(7,14),(6,12),(8,11),(7,10),(6,9)] (M' := 7516221888) (A' := inpA 3839) (by decide +kernel) s32
lemma s315 : SubRefuteFrom 53687299250 (inpA 3070) 6 := transportASub [(23,19),(19,22),(23,21),(22,20),(21,18),(20,17),(19,16),(18,15),(17,35),(16,31),(15,14),(14,13),(13,34),(7,10),(1,4)] (M' := 53700201650) (A' := inpA 3966) (by decide +kernel) s306
abbrev L316 : List (ℕ × ℕ) := [(62292233856,9),(27924211328,9),(60144225792,7),(53687299250,7)]
abbrev I316 : List W := mkInpwA 62292471482 17182501376 L316 (inpA 3070)
abbrev f316 (k : ℕ) (s : St) : Bool := !noptF 62292471482 17182501376 45109970106 0xfffffffffffffffffffff 8521760 k s.cn s.ls s.pz s.ws
abbrev r316 : List St := (I316.sublists.filter (okRoot 0xfffffffffffffffffffff 8521760 9320545 10)).map (fun l => ⟨true, 0, Nat.sub 9320545 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c316 : checkNodeS 62292471482 17182501376 45109970106 0xfffffffffffffffffffff 8521760 9320545 10 L316 = true := by decide +kernel
def o316k : List St := (r316).flatMap (kidsL 62292471482 0xfffffffffffffffffffff 8521760 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o316s_0 : ((o316k).take 27).all (f316 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o316s_d1 : ((o316k).drop 27).all (f316 9) = true := by decide +kernel
lemma o316s : (o316k).all (f316 9) = true := all_first (o316k) (f316 9) 27 o316s_0 o316s_d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o316 : (r316).all (f316 10) = true := expand_refute 62292471482 17182501376 45109970106 0xfffffffffffffffffffff 8521760 7 (r316) (by decide +kernel) o316s
lemma s316 : SubRefuteFrom 62292471482 (inpA 3070) 10 := prove_submatAS c316 (bc (subRefuteFrom_mono (A' := inpA 3071) (by decide +kernel) s312) (bc (subRefuteFrom_mono (A' := inpA 3071) (by decide +kernel) s313) (bc (subRefuteFrom_mono (A' := inpA 3071) (by decide +kernel) s314) (bc s315 ball_nil)))) o316
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s317 : SubRefuteFrom 63366479611 (inpA 3070) 11 := prove_submatAS (target := 18256509440) (ngoal := 45109970171) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(62292471482,11)]) (by decide +kernel) (bc s316 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s318 : SubRefuteFrom 64356335355 (inpA 3070) 12 := prove_submatAS (target := 19212810752) (ngoal := 45143524603) (m60 := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(63366479611,12)]) (by decide +kernel) (bc s317 ball_nil) (by decide +kernel)
lemma s319 : SubRefuteFrom 55616683251 (inpA 2046) 10 := transportASub [(32,35),(32,33),(26,29),(26,27),(14,17),(14,15),(8,11),(8,9),(2,5),(2,3)] (M' := 25082033623) (A' := inpA 3838) (by decide +kernel) s36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s320 : SubRefuteFrom 64356335355 (inpA 2046) 12 := prove_submatAS (target := 19212810752) (ngoal := 45143524603) (m60 := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(55616683251,11)]) (by decide +kernel) (bc s319 ball_nil) (by decide +kernel)
abbrev L321 : List (ℕ × ℕ) := [(64356331579,11),(64356093691,11),(46903769835,11),(29451204315,11),(10918505,7),(587348195,7),(11184810,7),(20406075411,5),(28360310810,7),(184595147,7),(28353495066,4),(38177341475,7),(26850201625,7),(60144225792,6),(52613553216,6),(26850100825,7),(54526156800,6),(715825194,7),(44034165353,7),(443129882,7),(318844947,5),(20401172499,5),(54525952050,4),(38168309795,7),(851971200,6),(184550091,4),(27924209664,6),(732871403,10)]
abbrev I321 : List W := mkInpwA 64356335355 19212810752 L321 (inpA 4094)
abbrev f321 (k : ℕ) (s : St) : Bool := !noptF 64356335355 19212810752 45143524603 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820 k s.cn s.ls s.pz s.ws
abbrev r321 : List St := (I321.sublists.filter (fun l => reqIn 64356335355 [34905131040, 17452565520, 8726282760, 2181570690, 1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] l && okRoot 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820 0x8a6a269689e79659669669a59689659e5965861861 12 l)).map (fun l => ⟨true, 0, Nat.sub 0x8a6a269689e79659669669a59689659e5965861861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c321 : checkNodeS 64356335355 19212810752 45143524603 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820 0x8a6a269689e79659669669a59689659e5965861861 12 L321 = true := by decide +kernel
def o321k : List St := (r321).flatMap (kidsL 64356335355 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o321s_0 : ((o321k).take 2).all (f321 11) = true := by decide +kernel
def o321s_1k : List St := (((o321k).drop 2).take 1).flatMap (kidsL 64356335355 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o321s_1s_0 : ((o321s_1k).take 6).all (f321 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o321s_1s_1 : (((o321s_1k).drop 6).take 21).all (f321 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o321s_1s_d2 : ((o321s_1k).drop 27).all (f321 10) = true := by decide +kernel
lemma o321s_1s_d1 : ((o321s_1k).drop 6).all (f321 10) = true := all_next (o321s_1k) (f321 10) 6 21 o321s_1s_1 o321s_1s_d2
lemma o321s_1s : (o321s_1k).all (f321 10) = true := all_first (o321s_1k) (f321 10) 6 o321s_1s_0 o321s_1s_d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o321s_1 : (((o321k).drop 2).take 1).all (f321 11) = true := expand_refute 64356335355 19212810752 45143524603 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820 8 (((o321k).drop 2).take 1) (by decide +kernel) o321s_1s
def o321s_2k : List St := (((o321k).drop 3).take 1).flatMap (kidsL 64356335355 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o321s_2s_0 : ((o321s_2k).take 16).all (f321 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o321s_2s_d1 : ((o321s_2k).drop 16).all (f321 10) = true := by decide +kernel
lemma o321s_2s : (o321s_2k).all (f321 10) = true := all_first (o321s_2k) (f321 10) 16 o321s_2s_0 o321s_2s_d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o321s_2 : (((o321k).drop 3).take 1).all (f321 11) = true := expand_refute 64356335355 19212810752 45143524603 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820 8 (((o321k).drop 3).take 1) (by decide +kernel) o321s_2s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o321s_3 : (((o321k).drop 4).take 1).all (f321 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o321s_4 : (((o321k).drop 5).take 2).all (f321 11) = true := by decide +kernel
def o321s_5k : List St := (((o321k).drop 7).take 1).flatMap (kidsL 64356335355 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o321s_5s_0 : ((o321s_5k).take 21).all (f321 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o321s_5s_1 : (((o321s_5k).drop 21).take 8).all (f321 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o321s_5s_d2 : ((o321s_5k).drop 29).all (f321 10) = true := by decide +kernel
lemma o321s_5s_d1 : ((o321s_5k).drop 21).all (f321 10) = true := all_next (o321s_5k) (f321 10) 21 8 o321s_5s_1 o321s_5s_d2
lemma o321s_5s : (o321s_5k).all (f321 10) = true := all_first (o321s_5k) (f321 10) 21 o321s_5s_0 o321s_5s_d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o321s_5 : (((o321k).drop 7).take 1).all (f321 11) = true := expand_refute 64356335355 19212810752 45143524603 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820 8 (((o321k).drop 7).take 1) (by decide +kernel) o321s_5s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o321s_6 : (((o321k).drop 8).take 10).all (f321 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o321s_7 : (((o321k).drop 18).take 9).all (f321 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o321s_8 : (((o321k).drop 27).take 1).all (f321 11) = true := by decide +kernel
def o321s_9k : List St := (((o321k).drop 28).take 1).flatMap (kidsL 64356335355 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o321s_9s_0 : ((o321s_9k).take 7).all (f321 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o321s_9s_d1 : ((o321s_9k).drop 7).all (f321 10) = true := by decide +kernel
lemma o321s_9s : (o321s_9k).all (f321 10) = true := all_first (o321s_9k) (f321 10) 7 o321s_9s_0 o321s_9s_d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o321s_9 : (((o321k).drop 28).take 1).all (f321 11) = true := expand_refute 64356335355 19212810752 45143524603 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820 8 (((o321k).drop 28).take 1) (by decide +kernel) o321s_9s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o321s_10 : (((o321k).drop 29).take 11).all (f321 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o321s_11 : (((o321k).drop 40).take 2).all (f321 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o321s_d12 : ((o321k).drop 42).all (f321 11) = true := by decide +kernel
lemma o321s_d11 : ((o321k).drop 40).all (f321 11) = true := all_next (o321k) (f321 11) 40 2 o321s_11 o321s_d12
lemma o321s_d10 : ((o321k).drop 29).all (f321 11) = true := all_next (o321k) (f321 11) 29 11 o321s_10 o321s_d11
lemma o321s_d9 : ((o321k).drop 28).all (f321 11) = true := all_next (o321k) (f321 11) 28 1 o321s_9 o321s_d10
lemma o321s_d8 : ((o321k).drop 27).all (f321 11) = true := all_next (o321k) (f321 11) 27 1 o321s_8 o321s_d9
lemma o321s_d7 : ((o321k).drop 18).all (f321 11) = true := all_next (o321k) (f321 11) 18 9 o321s_7 o321s_d8
lemma o321s_d6 : ((o321k).drop 8).all (f321 11) = true := all_next (o321k) (f321 11) 8 10 o321s_6 o321s_d7
lemma o321s_d5 : ((o321k).drop 7).all (f321 11) = true := all_next (o321k) (f321 11) 7 1 o321s_5 o321s_d6
lemma o321s_d4 : ((o321k).drop 5).all (f321 11) = true := all_next (o321k) (f321 11) 5 2 o321s_4 o321s_d5
lemma o321s_d3 : ((o321k).drop 4).all (f321 11) = true := all_next (o321k) (f321 11) 4 1 o321s_3 o321s_d4
lemma o321s_d2 : ((o321k).drop 3).all (f321 11) = true := all_next (o321k) (f321 11) 3 1 o321s_2 o321s_d3
lemma o321s_d1 : ((o321k).drop 2).all (f321 11) = true := all_next (o321k) (f321 11) 2 1 o321s_1 o321s_d2
lemma o321s : (o321k).all (f321 11) = true := all_first (o321k) (f321 11) 2 o321s_0 o321s_d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o321 : (r321).all (f321 12) = true := expand_refute 64356335355 19212810752 45143524603 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820 9 (r321) (by decide +kernel) o321s
lemma q321_10 : RootFree 64356335355 (inpA 4094) 12 [34905131040, 17452565520, 8726282760, 2181570690, 1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] := prove_rootFreeS c321 (bc s254 (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s262) (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s271) (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s281) (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s264) (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s267) (bc s282 (bc s283 (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s260) (bc s284 (bc s285 (bc s237 (bc s251 (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s286) (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s287) (bc s288 (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s52) (bc s240 (bc s289 (bc s290 (bc s291 (bc s292 (bc s293 (bc s242 (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s294) (bc s295 (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s42) (bc (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s270) ball_nil)))))))))))))))))))))))))))) o321
lemma q321_9 : RootFree 64356335355 (inpA 4094) 12 [17452565520, 8726282760, 2181570690, 1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] := rootFree_split 34905131040 (A' := inpA 2046) (by decide +kernel) (rootFree_of_subRefuteFrom [17452565520, 8726282760, 2181570690, 1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] s320) q321_10
lemma q321_8 : RootFree 64356335355 (inpA 4094) 12 [8726282760, 2181570690, 1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] := rootFree_split 17452565520 (A' := inpA 3070) (by decide +kernel) (rootFree_of_subRefuteFrom [8726282760, 2181570690, 1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] s318) q321_9
lemma q321_7 : RootFree 64356335355 (inpA 4094) 12 [2181570690, 1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] := rootFree_split 8726282760 (A' := inpA 3582) (by decide +kernel) (rootFree_of_subRefuteFrom [2181570690, 1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] s311) q321_8
lemma q321_6 : RootFree 64356335355 (inpA 4094) 12 [1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] := rootFree_split 2181570690 (A' := inpA 3966) (by decide +kernel) (rootFree_of_subRefuteFrom [1090785345, 67645734912, 1056964608, 16515072, 258048, 4032] s310) q321_7
lemma q321_5 : RootFree 64356335355 (inpA 4094) 12 [67645734912, 1056964608, 16515072, 258048, 4032] := rootFree_split 1090785345 (A' := inpA 4030) (by decide +kernel) (rootFree_of_subRefuteFrom [67645734912, 1056964608, 16515072, 258048, 4032] s303) q321_6
lemma q321_4 : RootFree 64356335355 (inpA 4094) 12 [1056964608, 16515072, 258048, 4032] := rootFree_split 67645734912 (A' := inpA 4062) (by decide +kernel) (rootFree_of_subRefuteFrom [1056964608, 16515072, 258048, 4032] s300) q321_5
lemma q321_3 : RootFree 64356335355 (inpA 4094) 12 [16515072, 258048, 4032] := rootFree_split 1056964608 (A' := inpA 4078) (by decide +kernel) (rootFree_of_subRefuteFrom [16515072, 258048, 4032] s299) q321_4
lemma q321_2 : RootFree 64356335355 (inpA 4094) 12 [258048, 4032] := rootFree_split 16515072 (A' := inpA 4086) (by decide +kernel) (rootFree_of_subRefuteFrom [258048, 4032] s298) q321_3
lemma q321_1 : RootFree 64356335355 (inpA 4094) 12 [4032] := rootFree_split 258048 (A' := inpA 4090) (by decide +kernel) (rootFree_of_subRefuteFrom [4032] s297) q321_2
lemma q321_0 : RootFree 64356335355 (inpA 4094) 12 [] := rootFree_split 4032 (A' := inpA 4092) (by decide +kernel) (rootFree_of_subRefuteFrom [] s296) q321_1
lemma s321 : SubRefuteFrom 64356335355 (inpA 4094) 12 := subRefuteFrom_of_rootFree q321_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q322_r : RootFree 68719476735 (inpA 4094) 13 [4363141380] := prove_rootFreeS (target := 19280968448) (ngoal := 49438508287) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(64356335355,13)]) (by decide +kernel) (bc s321 ball_nil) (by decide +kernel)
lemma q322 : RootFree 68719476735 (inpA 4094) 13 [] := rootFree_split 4363141380 (A' := inpA 3838) (by decide +kernel) (rootFree_of_subRefuteFrom [] s236) q322_r
lemma s322 : SubRefuteFrom 68719476735 (inpA 4094) 13 := subRefuteFrom_of_rootFree q322
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q323_r : RootFree 68719476735 (inpA 4095) 13 [63] := prove_rootFreeS (target := 19280968448) (ngoal := 49438508287) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(68719476672,13)]) (by decide +kernel) (bc s235 ball_nil) (by decide +kernel)
lemma q323 : RootFree 68719476735 (inpA 4095) 13 [] := rootFree_split 63 (A' := inpA 4094) (by decide +kernel) (rootFree_of_subRefuteFrom [] s322) q323_r
lemma s323 : SubRefuteFrom 68719476735 (inpA 4095) 13 := subRefuteFrom_of_rootFree q323
lemma main_refute : SubRefute CELL_FULL 13 := subRefute_of_all (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) s323)

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g)
    (hnot : PEqualNP.NotBracket.notCount C ≤ 1) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (19280968448 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 true 12 X_FULL (avM CELL_FULL) hnot hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

end CircP

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hnot : PEqualNP.NotBracket.notCount C ≤ 1)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (19280968448 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125029__k14_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) hnot (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [11, 3]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [21, 14]⟩, ⟨.and, [18, 19]⟩, ⟨.and, [22, 20]⟩, ⟨.or, [23, 24]⟩], 25⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125029__k14_aux

open PEqualNP.Outside.V_meta_125029__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125029__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19280968448 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19280968448 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_, ?_⟩, fun C hb hrb hnot hr => lower C hb hrb hnot hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
