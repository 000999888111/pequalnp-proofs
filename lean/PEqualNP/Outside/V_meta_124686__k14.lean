import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124686__k14_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → ℕ → Finset α → Prop
  | 0, _, av => goal ∈ av
  | k + 1, u, av => build k u av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k u (insert z av)) ∨
      (∃ u', u = u' + 1 ∧ ∃ a ∈ av, ∃ z ∈ uop a, build k u' (insert z av))

def reachAv : ℕ → ℕ → Finset α → Finset α → Prop
  | 0, _, av0, av => av ⊆ av0
  | k + 1, u, av0, av => reachAv k u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv k u (insert z av0) av) ∨
      (∃ u', u = u' + 1 ∧ ∃ a ∈ av0, ∃ z ∈ uop a, reachAv k u' (insert z av0) av)

def stepOk (du : ℕ) (A : Finset α) (z : α) : Prop :=
  (du = 0 ∧ ∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨
  (du = 1 ∧ ∃ a, A = {a} ∧ z ∈ uop a)

def liveStep (du : ℕ) (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop du A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : ℕ → List α → Finset α → Prop
  | _, [], s => s = {goal}
  | u, z :: zs, s => ∃ du s', du ≤ u ∧ liveStep bop uop du s z s' ∧ liveTrace (u - du) zs s'

variable {bop uop goal}

theorem build_mono_u {k u v : ℕ} {av : Finset α} (h : build bop uop goal k u av) (hu : u ≤ v) :
    build bop uop goal k v av := by
  induction k generalizing u v av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨u', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hu)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail hu⟩)
    · exact Or.inr (Or.inr ⟨v - 1, by omega, a, ha, z, hz, ih tail (by omega)⟩)

theorem build_mono {k n u v : ℕ} {av : Finset α} (h : build bop uop goal k u av) (hle : k ≤ n) (hu : u ≤ v) :
    build bop uop goal n v av := by
  have h1 := build_mono_u h hu
  induction hle with
  | refl => exact h1
  | step _ ih => exact Or.inl ih

theorem reachAv_mono_u {k u v : ℕ} {av0 av : Finset α} (h : reachAv bop uop k u av0 av) (hu : u ≤ v) :
    reachAv bop uop k v av0 av := by
  induction k generalizing u v av0 with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨u', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hu)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail hu⟩)
    · exact Or.inr (Or.inr ⟨v - 1, by omega, a, ha, z, hz, ih tail (by omega)⟩)

theorem liveTrace_mono {u v : ℕ} {zs : List α} {s : Finset α}
    (h : liveTrace bop uop goal u zs s) (hu : u ≤ v) : liveTrace bop uop goal v zs s := by
  induction zs generalizing u v s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨du, s', hdu, hst, htl⟩
    exact ⟨du, s', le_trans hdu hu, hst, ih htl (by omega)⟩

theorem build_subset {k u : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k u av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k u av2 := by
  induction k generalizing u av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨u', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨u', rfl, a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {k u : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop k u av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop k u av0 av2 := by
  induction k generalizing u av0 with
  | zero => exact hsub.trans h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨u', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨u', rfl, a, ha, z, hz, ih tail⟩)

theorem reachAv_build {k1 k2 u1 u2 : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop k1 u1 av0 av) (hb : build bop uop goal k2 u2 av) :
    build bop uop goal (k1 + k2) (u1 + u2) av0 := by
  induction k1 generalizing u1 av0 with
  | zero => simpa using build_mono_u (build_subset hb hr) (Nat.le_add_left u2 u1)
  | succ k1 ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨u1', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨u1' + u2, by omega, a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {k u : ℕ} {av0 av : Finset α} (h : reachAv bop uop k u av0 av) :
    reachAv bop uop (k + 1) u av0 av := Or.inl h

theorem reachAv_snoc_bop {k u : ℕ} {av0 av : Finset α} (h : reachAv bop uop k u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (k + 1) u av0 (insert z av) := by
  induction k generalizing u av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ k ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨u', rfl, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨u', rfl, x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {k u : ℕ} {av0 av : Finset α} (h : reachAv bop uop k u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (k + 1) (u + 1) av0 (insert z av) := by
  induction k generalizing u av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨u, rfl, a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ k ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨u', rfl, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨u' + 1, by omega, x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {k u du : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAv bop uop k u av0 s) (hs : liveStep bop uop du s z s') :
    reachAv bop uop (k + 1) (u + du) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨rfl, a, b, hab, rfl, hz⟩ | ⟨rfl, a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem compress_trace {k u : ℕ} {av : Finset α} (h : build bop uop goal k u av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal u zs s := by
  induction k generalizing u av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨u', rfl, a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro w hw
          rcases Finset.mem_insert.mp (ht hw) with rfl | ok
          · exact False.elim (hn hw)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro w hw; have hw' := Finset.mem_erase.mp hw
          exact (Finset.mem_insert.mp (ht hw'.2)).resolve_left hw'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, 0, insert z rest, Nat.zero_le _,
          ⟨{a, b}, rest, Or.inl ⟨rfl, a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, liveTrace_mono htr (Nat.le_succ u')⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro w hw
          rcases Finset.mem_insert.mp (ht hw) with rfl | ok
          · exact False.elim (hn hw)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro w hw; have hw' := Finset.mem_erase.mp hw
          exact (Finset.mem_insert.mp (ht hw'.2)).resolve_left hw'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, 1, insert z rest, Nat.succ_le_succ (Nat.zero_le _),
          ⟨{a}, rest, Or.inr ⟨rfl, a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {u : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal u zs s) :
    build bop uop goal zs.length u s := by
  induction zs generalizing u s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨du, s', hdu, ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨rfl, a, b, hab, rfl, hz⟩ | ⟨rfl, a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨u - 1, by omega, a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)

theorem liveTrace_card {u : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal u zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing u s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨du, s', _, ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨_, a, b, _, rfl, _⟩ | ⟨_, a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {u : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal u zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing u s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨du, s', _, ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ := ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨_, a, b, _, rfl, hz⟩ | ⟨_, a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {u : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal u zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing u s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨du, s', _, ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨_, a, b, _, rfl, hz⟩ | ⟨_, a, rfl, _⟩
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

theorem liveTrace_zero_sep (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal 0 zs s) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨du, s', hdu, ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    rcases hok with ⟨rfl, a, b, _, rfl, hz⟩ | ⟨rfl, _, _, _⟩
    · obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · omega

theorem liveTrace_tight_zero {u : ℕ} {zs : List α} {s : Finset α}
    (h : liveTrace bop uop goal u zs s) (hc : s.card = zs.length + 1) :
    liveTrace bop uop goal 0 zs s := by
  induction zs generalizing u s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨du, s', _, ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨rfl, a, b, hab, rfl, hz⟩ | ⟨_, a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      exact ⟨0, insert z rest, Nat.le_refl 0, ⟨{a, b}, rest, Or.inl ⟨rfl, a, b, hab, rfl, hz⟩, hout, rfl, rfl⟩, ih htl hcard'⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPor (du : ℕ) (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop du A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor : ℕ → ℕ → List ℕ → Finset ℕ → Prop
  | _, _, [], s => s = {goal}
  | u, ls, z :: zs, s => ∃ du s', du ≤ u ∧ liveStepPor bop uop du ls s z s' ∧ livePor (u - du) z zs s'

variable {bop uop goal}

theorem livePor_to_trace {u ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal u ls zs s) :
    liveTrace bop uop goal u zs s := by
  induction zs generalizing u ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨du, s', hdu, ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨du, s', hdu, ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩

theorem livePor_tight_zero {u ls : ℕ} {zs : List ℕ} {s : Finset ℕ}
    (h : livePor bop uop goal u ls zs s) (hc : s.card = zs.length + 1) :
    livePor bop uop goal 0 ls zs s := by
  induction zs generalizing u ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨du, s', _, ⟨A, rest, hok, hpor_c, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card (livePor_to_trace htl); rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨rfl, a, b, hab, rfl, hz⟩ | ⟨_, a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      exact ⟨0, insert z rest, Nat.le_refl 0, ⟨{a, b}, rest, Or.inl ⟨rfl, a, b, hab, rfl, hz⟩, hpor_c, hout, rfl, rfl⟩, ih htl hcard'⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

lemma swap_or_shorten {du1 du2 : ℕ} {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStep bop uop du1 s0 z1 s1) (h2 : liveStep bop uop du2 s1 z2 s2)
    (hnot : ¬ liveStepPor bop uop du2 z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop du1 s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop du2 s0 z2 sm ∧ liveStep bop uop du1 sm z1 s2) := by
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

def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : ℕ → List ℕ → Finset ℕ → Finset ℕ → Prop
  | u, [], s0, s => u = 0 ∧ s = s0
  | u, z :: zs, s0, s => ∃ du sm, du ≤ u ∧ liveStep bop uop du s0 z sm ∧ traceReach bop uop (u - du) zs sm s

lemma traceReach_append {u1 u2 : ℕ} {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop u1 p s0 s1) (h2 : traceReach bop uop u2 q s1 s2) :
    traceReach bop uop (u1 + u2) (p ++ q) s0 s2 := by
  induction p generalizing u1 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; simpa using h2
  | cons z p ih =>
    rcases h1 with ⟨du, sm, hdu, hs, htr⟩
    refine ⟨du, sm, by omega, hs, ?_⟩
    have heq : u1 + u2 - du = (u1 - du) + u2 := by omega
    rw [heq]; exact ih htr

lemma traceReach_snoc {u du : ℕ} {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : traceReach bop uop u p s0 s1) (h2 : liveStep bop uop du s1 z s2) :
    traceReach bop uop (u + du) (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨du, s2, Nat.le_refl _, h2, ⟨Nat.sub_self _, rfl⟩⟩

lemma traceReach_to_liveTrace {u1 u2 : ℕ} {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop u1 p s0 s1) (h2 : liveTrace bop uop goal u2 q s1) :
    liveTrace bop uop goal (u1 + u2) (p ++ q) s0 := by
  induction p generalizing u1 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; simpa using h2
  | cons z p ih =>
    rcases h1 with ⟨du, sm, hdu, hs, htr⟩
    refine ⟨du, sm, by omega, hs, ?_⟩
    have heq : u1 + u2 - du = (u1 - du) + u2 := by omega
    rw [heq]; exact ih htr

lemma traceReach_reachAv {u : ℕ} {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop u p s0 s) :
    reachAv bop uop p.length u av0 s := by
  have h0 : reachAv bop uop 0 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (k0 u0 u1 : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop k0 u0 av0 s1 → traceReach bop uop u1 p s1 s2 →
      reachAv bop uop (k0 + p.length) (u0 + u1) av0 s2 := by
    intro p; induction p with
    | nil => intro k0 u0 u1 s1 s2 hr htr; rcases htr with ⟨rfl, rfl⟩; simpa using hr
    | cons z p ih =>
      intro k0 u0 u1 s1 s2 hr ⟨du, sm, hdu, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (k0 + 1) (u0 + du) (u1 - du) sm s2 hr' htr
      have hk : k0 + 1 + p.length = k0 + (z :: p).length := by simp; omega
      have hu : u0 + du + (u1 - du) = u0 + u1 := by omega
      rwa [hk, hu] at res
  simpa using go p 0 0 u s0 s h0 h

lemma suffix_por_of_min {t U : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal U zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal U ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (up us : ℕ) (s : Finset ℕ),
      up + us ≤ U →
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop up pfx s0 s →
      liveTrace bop uop goal us sfx s →
      livePor bop uop goal us (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx up us s _ _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx up us s hsum heq_full hlen hreach htr
    rcases htr with ⟨du2, s_next, hdu2, hst2, htr_tl⟩
    have hpor2 : liveStepPor bop uop du2 (pfx.getLastD 0) s z2 s_next := by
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
        have hsplit : ∃ u_prev du1 s_prev, u_prev + du1 = up ∧
            traceReach bop uop u_prev prev_rev.reverse s0 s_prev ∧ liveStep bop uop du1 s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L u_tot s_cur, traceReach bop uop u_tot (L ++ [z1]) s_cur s →
              ∃ u_prev du1 s_prev, u_prev + du1 = u_tot ∧
                traceReach bop uop u_prev L s_cur s_prev ∧ liveStep bop uop du1 s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro u_tot s_cur hr
              simp only [List.nil_append] at hr
              unfold traceReach at hr
              rcases hr with ⟨du1, sm, hdu1, hs1, hsm⟩
              unfold traceReach at hsm; rcases hsm with ⟨hsub0, rfl⟩
              exact ⟨0, du1, s_cur, by omega, ⟨rfl, rfl⟩, hs1⟩
            | cons x xs ihp =>
              intro u_tot s_cur hr
              change ∃ du sm, du ≤ u_tot ∧ liveStep bop uop du s_cur x sm ∧
                traceReach bop uop (u_tot - du) (xs ++ [z1]) sm s at hr
              rcases hr with ⟨du, sm, hdu, hsu, htr_u⟩
              obtain ⟨u_prev, du1, s_prev, hsum_p, htr_p, hst1⟩ := ihp (u_tot - du) sm htr_u
              refine ⟨du + u_prev, du1, s_prev, by omega, ⟨du, sm, by omega, hsu, ?_⟩, hst1⟩
              simpa [Nat.add_sub_cancel_left] using htr_p
          exact go prev_rev.reverse up s0 hreach
        obtain ⟨u_prev, du1, s_prev, hup_eq, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : reachAv bop uop prev_rev.reverse.length u_prev av0 s' :=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : liveTrace bop uop goal (du1 + (us - du2)) (z1 :: sfx) s' :=
            ⟨du1, s_next, Nat.le_add_right _ _, hst_short, by simpa [Nat.add_sub_cancel_left] using htr_tl⟩
          have hb_tl : build bop uop goal (1 + sfx.length) (du1 + (us - du2)) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) U av0 :=
            build_mono (reachAv_build hr_av hb_tl) (Nat.le_refl _) (by omega)
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_tail : liveTrace bop uop goal (du2 + du1 + (us - du2)) (z2 :: z1 :: sfx) s_prev :=
            ⟨du2, sm, by omega, hst_a,
             ⟨du1, s_next, by omega, hst_b, by
                have heq : du2 + du1 + (us - du2) - du2 - du1 = us - du2 := by omega
                rw [heq]; exact htr_tl⟩⟩
          have htr_ys : liveTrace bop uop goal U ys s0 :=
            liveTrace_mono (traceReach_to_liveTrace hr_prev htr_tail) (by omega)
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (up + du2) (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) (up + du2) (us - du2) s_next (by omega) heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨du2, s_next, hdu2, hpor2, htl_por⟩

theorem exists_min_por {k U : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k U av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal U 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal U zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal U zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal U zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal U xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] 0 U s (by omega) rfl hzs_len ⟨rfl, rfl⟩ htr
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
    ∀ (zs : List ℕ) (u : ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target u zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (target &&& M') m u av := by
  intro zs; induction zs with
  | nil =>
    intro u s av htr hinv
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
    intro u s av htr hinv
    rcases htr with ⟨du, s', hdu, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨rfl, a, b, hab, rfl, hz⟩ | ⟨rfl, a, rfl, hz⟩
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
        obtain ⟨m', hm', hb'⟩ := ih u (insert z rest) av htl hinv'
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
          obtain ⟨m', hm', hbm'⟩ := ih u (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih u (insert z rest) (insert (z &&& M') av) htl hinv'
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
        obtain ⟨m', hm', hb'⟩ := ih (u - 1) (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, build_mono_u hb' (by omega)⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (u - 1) (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, build_mono_u hb' (by omega)⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (u - 1) (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨u - 1, by omega, a', ha', z &&& M', hz', hb'⟩)⟩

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
  rn : Bool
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

def disjPairBuild (m60 : ℕ) (ws : List W) : ℕ × (ℕ → ℕ → Bool) :=
  List.rec (motive := fun _ => ℕ × (ℕ → ℕ → Bool))
    (0, fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w _ ih =>
      Prod.rec (motive := fun _ => ℕ × (ℕ → ℕ → Bool))
        (fun suf go =>
          (Nat.lor w.s1 suf,
           fun r0 sA =>
             Bool.rec (motive := fun _ => Bool)
               (st (Nat.lor r0 w.s0) (fun r1 =>
                st (Nat.lor sA (Nat.land w.hi w.s1)) (fun s1 =>
                  Bool.rec (motive := fun _ => Bool)
                    (Bool.rec (motive := fun _ => Bool)
                      (orB
                        (Bool.rec (motive := fun _ => Bool) false (go r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                        (Bool.rec (motive := fun _ => Bool) false (go r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                      (Bool.rec (motive := fun _ => Bool) false (go r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                      (Nat.beq s1 sA))
                    (Bool.rec (motive := fun _ => Bool) false (go r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
                    (Nat.beq r1 r0))))
               true (Nat.beq (Nat.lor r0 sA) m60)))
        ih)
    ws

theorem disjPairBuild_fst (m60 : ℕ) (ws : List W) : (disjPairBuild m60 ws).1 = ncuts true ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    change Nat.lor w.s1 (disjPairBuild m60 rest).1 = _
    rw [ih]; rfl

def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  (disjPairBuild m60 ws).2 0 0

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

def reach1W (target ngoal : ℕ) (rn : Bool) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (Nat.beq a.tt target)
        (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal)) rn)
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (cell target ngoal : ℕ) (rn : Bool) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (Nat.beq a.tt target)
        (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal)) rn)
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
               rn)))))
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

def uOneG (m60 guard : ℕ) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut0 : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut0 (ncuts false post)) zs0) fun baseZ0 =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
            (Nat.beq baseZ0 m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ0 a.s0) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))

def uOneL (cell m60 guard : ℕ) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut0 : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (uOneG m60 guard maxNext sz next a preCut0 pre post tt pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def uOne (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut0 : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (uOneL cell m60 guard maxNext sz pz next ws a preCut0 pre post tt)
      (porOk1 ls a.tt tt)

def uAux (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut0 : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut0 =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut0 a.s0)) true
        (uOne cell m60 guard maxNext sz ls pz next ws a preCut0 pre post))
    rem pre preCut0

def stepF (cell target m60 guard : ℕ) (nk : ℕ) (next : Bool → ℕ → ℕ → List W → Bool)
    (rn : Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (bOuter cell m60 guard false maxNext sz ls pz (next false) ws ws [] 0)
          (Bool.rec (motive := fun _ => Bool)
            (orB (bOuter cell m60 guard true maxNext sz ls pz (next true) ws ws [] 0)
                 (uAux cell m60 guard maxNext sz ls pz (next false) ws ws [] 0))
            (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz (next false) ws ws [] 0)
              (Nat.beq (ncuts false ws) m60))
            (Nat.beq sz (Nat.succ maxNext)))
          rn)

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → Bool → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => Bool → ℕ → ℕ → List W → Bool)
    (fun _ _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => Bool → ℕ → ℕ → List W → Bool)
        (fun rn _ _ ws => reach1W target ngoal rn ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => Bool → ℕ → ℕ → List W → Bool)
            (fun rn _ _ ws => reach2W cell target ngoal rn ws)
            (fun k2 _ => stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)

def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)

def keepChk (m60 : ℕ) (crn chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨crn, ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨crn, ls, pz, c⟩] else [])
  else [⟨crn, ls, pz, c⟩]

theorem callChk_eq (m60 : ℕ) (crn chkT chkS : Bool) (next : Bool → ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS (next crn) ls pz c = (keepChk m60 crn chkT chkS ls pz c).any (fun s => next s.rn s.ls s.pz s.ws) := by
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
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 d false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 d (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 d (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 d (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])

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

def kidsUOne (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut0 : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ0 := Nat.lor (Nat.lor preCut0 (ncuts false post)) zs0
  (if Nat.ble sz maxNext && Nat.beq baseZ0 m60
   then [⟨false, tt, pz0, nw :: r⟩] else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ0 a.s0) m60
   then [⟨false, tt, pza, nw :: a :: r⟩] else [])

def kidsU (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut0 =>
    kidsUOne cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse ++ post) post ++
    kidsU cell m60 guard maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut0 a.s0)

def kidsL (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if st0.rn then
    if Nat.beq sz (Nat.succ maxNext) then
      if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
    else
      kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
      kidsU cell m60 guard maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
  else
    kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : Bool → ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz (next d) ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.rn s.ls s.pz s.ws) := by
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

theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : Bool → ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz (next d) ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.rn s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz (next d) ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz (next d) ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz (next d) ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.rn s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.rn s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : Bool → ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz (next d) ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.rn s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz (next d) ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz (next d) ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.rn s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next : Bool → ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut0 : ℕ) (pre post : List W) :
    uOne cell m60 guard maxNext sz ls pz (next false) ws a preCut0 pre post =
      (kidsUOne cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse ++ post) post).any
        (fun s => next s.rn s.ls s.pz s.ws) := by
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
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc, List.any_cons, List.any_nil, Bool.or_false]

theorem uAux_eq (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next : Bool → ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut0,
      uAux cell m60 guard maxNext sz ls pz (next false) ws rem pre preCut0 =
        (kidsU cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s => next s.rn s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut0
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard maxNext sz ls pz (next false) ws post (a :: pre) (Nat.lor preCut0 a.s0)) true
      (uOne cell m60 guard maxNext sz ls pz (next false) ws a preCut0 pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse ++ post) post).any (fun s => next s.rn s.ls s.pz s.ws) <;> simp

theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (next : Bool → ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk next st0.rn st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL cell m60 guard nk st0).any (fun s => next s.rn s.ls s.pz s.ws)) := by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases st0.rn
  · simp
  · simp only [↓reduceIte]
    cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
    · simp [List.any_append]
    · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.rn s.ls s.pz s.ws) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) s.rn s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.rn s.ls s.pz s.ws = true
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) c.rn c.ls c.pz c.ws)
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
    {u : ℕ} {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target u zs (ws.map W.tt).toFinset) :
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
    {k u : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target u zs (ws.map W.tt).toFinset)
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


lemma ncuts0_of_live_zero {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target 0 zs (ws.map W.tt).toFinset) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_zero_sep (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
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

theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (u : ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target u zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro u s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro u s htr hc
    rcases htr with ⟨du, s', _, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨rfl, a, b, hab, rfl, hz⟩ | ⟨rfl, a, rfl, hz⟩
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
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih u (insert z rest) htl ht_eq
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
      (disjPairBuild (2 ^ pairs.length - 1) ws).2 r0 sA = true := by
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
    have hsuf_eq : (disjPairBuild (2 ^ pairs.length - 1) rest).1 = ncuts true rest := disjPairBuild_fst _ rest
    have hstep : (disjPairBuild (2 ^ pairs.length - 1) (w :: rest)).2 r0 sA =
      Bool.rec (motive := fun _ => Bool)
        (st (Nat.lor r0 w.s0) (fun r1 =>
         st (Nat.lor sA (Nat.land w.hi w.s1)) (fun s1 =>
           Bool.rec (motive := fun _ => Bool)
             (Bool.rec (motive := fun _ => Bool)
               (orB
                 (Bool.rec (motive := fun _ => Bool) false ((disjPairBuild (2 ^ pairs.length - 1) rest).2 r1 sA)
                   (Nat.beq (Nat.lor (Nat.lor r1 sA) (disjPairBuild (2 ^ pairs.length - 1) rest).1) (2 ^ pairs.length - 1)))
                 (Bool.rec (motive := fun _ => Bool) false ((disjPairBuild (2 ^ pairs.length - 1) rest).2 r0 s1)
                   (Nat.beq (Nat.lor (Nat.lor r0 s1) (disjPairBuild (2 ^ pairs.length - 1) rest).1) (2 ^ pairs.length - 1))))
               (Bool.rec (motive := fun _ => Bool) false ((disjPairBuild (2 ^ pairs.length - 1) rest).2 r1 sA)
                 (Nat.beq (Nat.lor (Nat.lor r1 sA) (disjPairBuild (2 ^ pairs.length - 1) rest).1) (2 ^ pairs.length - 1)))
               (Nat.beq s1 sA))
             (Bool.rec (motive := fun _ => Bool) false ((disjPairBuild (2 ^ pairs.length - 1) rest).2 r0 s1)
               (Nat.beq (Nat.lor (Nat.lor r0 s1) (disjPairBuild (2 ^ pairs.length - 1) rest).1) (2 ^ pairs.length - 1)))
             (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1)) := rfl
    rw [hstep, hsuf_eq]
    simp only [st_eq, brec]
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
    {k u : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target u zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  by_cases htight : zs.length + 1 = k
  · have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
    refine disjPairGo_of_split ws hnd hwf (ws.map W.tt).toFinset ∅ 0 0 (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) ?_ (fun _ _ => ⟨by simp, by simp⟩)
    intro r hr
    have hbit := congrArg (fun n => n.testBit r) hcut0
    rw [testBit_ncuts, Nat.testBit_two_pow_sub_one] at hbit
    simp only [hr, decide_true, List.any_eq_true] at hbit
    obtain ⟨w, hw, hwr⟩ := hbit
    change w.s0.testBit r = true at hwr
    rw [WWF_testBit_s0 (hwf w hw)] at hwr
    simp only [hr, ↓reduceDIte, Bool.and_eq_true, Bool.not_eq_true'] at hwr
    exact Or.inr (Or.inr (Or.inl ⟨w.tt, List.mem_toFinset.mpr (List.mem_map_of_mem hw), hwr.1, hwr.2⟩))
  · have hzeq : zs.length = k := by omega
    obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
      liveTrace_slack1_split hp zs u (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma reach1W_complete {M target : ℕ} {rn : Bool} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target (if rn then 1 else 0) zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W target (M ^^^ target) rn ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    cases rn <;> simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨du, s', hdu, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {target} at htl
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨rfl, a, b, hab, rfl, hz⟩ | ⟨rfl, a, rfl, hz⟩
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
    · cases rn
      · simp at hdu
      · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
        obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
        simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
        have hae : a = M ^^^ z := by
          have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
        simp [reach1W, orB_eq, hx, hae]

lemma reach2W_complete {M target : ℕ} {rn : Bool} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target (if rn then 1 else 0) zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W M target (M ^^^ target) rn ws = true := by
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
      rcases h with ⟨du1, s1, hdu1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨du2, s2, hdu2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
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
        rcases hok1 with ⟨_, a, _, _, rfl, _⟩ | ⟨_, a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        rcases hok1 with ⟨rfl, a, b, hab, rfl, hz1⟩ | ⟨rfl, a, rfl, hz1⟩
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
          rcases hok2 with ⟨rfl, u, v, huv, rfl, hz2⟩ | ⟨rfl, u, rfl, hz2⟩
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
            cases rn <;> simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨rfl, a, b, hab, rfl, hz1⟩ | ⟨rfl, a, rfl, hz1⟩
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
          rcases hok2 with ⟨rfl, u, v, huv, rfl, hz2⟩ | ⟨rfl, u, rfl, hz2⟩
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
            cases rn
            · simp at hdu2
            · simp only [brec, ↓reduceIte, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
              rcases hz1_op with he | he
              · right; right; right; right; left; exact he.symm.trans hz2_eq
              · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · cases rn
          · simp at hdu1
          · simp only [brec, ↓reduceIte, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
            have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
            rcases hok2 with ⟨rfl, u, v, huv, rfl, hz2⟩ | ⟨rfl, u, rfl, hz2⟩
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
        rcases hok1 with ⟨rfl, a, b, hab, rfl, hz1⟩ | ⟨rfl, a, rfl, _⟩
        · rcases hok2 with ⟨rfl, u, v, huv, rfl, hz2⟩ | ⟨rfl, u, rfl, _⟩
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
            rcases hok2 with ⟨_, u, v, huv, rfl, _⟩ | ⟨_, u, rfl, _⟩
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

def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k un pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u (1 - un) (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_mono_un {avM_fn : ℕ → Finset ℕ} {lanes : List (ℕ × ℕ)} {k u1 u2 pz : ℕ} {ws : List W}
    (h : LaneInv avM_fn lanes k u1 pz ws) (hle : u2 ≤ u1) : LaneInv avM_fn lanes k u2 pz ws := by
  refine ⟨h.1, fun l hl => ?_⟩
  obtain ⟨h62, u, av, hr, hav, heq⟩ := h.2 l hl
  exact ⟨h62, u, av, reachAv_mono_u hr (by omega), hav, heq⟩

lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avM_fn p.1))
    {k un pz : ℕ} (hun : un ≤ 1) {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes k un pz ws)
    (htr : liveTrace (bopM M) (uopM M) target un zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs un (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAv_build hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega) (by omega))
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
    {k un pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) un pz ws)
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
    LaneInv avM_fn lanes k un pz' cws ∧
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
        reachAv (bopM M_l) (uopM M_l) u' (1 - un) (avM_fn M_l) av' ∧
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
    (hinv : LaneInv avM_fn lanes (k + 1) 1 pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes k 0 pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' 1 (avM_fn M_l) av' ∧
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
      · refine ⟨u + 1, av, reachAv_mono_u (reachAv_snoc_noop hr_av) (by decide), ?_, by omega⟩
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
      refine ⟨u, av, reachAv_mono_u hr_av (by decide), ?_, by omega⟩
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
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avM_fn p.1))
    {k : ℕ} {rn : Bool} {ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes (k + 3) (if rn then 1 else 0) pz ws)
    (hpor : livePor (bopM M) (uopM M) target (if rn then 1 else 0) ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨rn, ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes (k + 2) (if c.rn then 1 else 0) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target (if c.rn then 1 else 0) c.ls zs' (c.ws.map W.tt).toFinset := by
  have hun_le : (if rn then 1 else 0) ≤ 1 := by cases rn <;> decide
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨du, s', hdu, ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := livePor_to_trace htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hun_le hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (crn chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨crn, cls, cpz, cws⟩ ∈ keepChk m60 crn chkT chkS cls cpz cws := by
      intro crn chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hok with ⟨rfl, a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨rfl, a_tt, rfl, hz⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          (if d then 1 else 0) ≤ (if rn then 1 else 0) →
          livePor (bopM M) (uopM M) target (if d then 1 else 0) z zs' (insert z rest) →
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes (k + 2) (if c.rn then 1 else 0) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target (if c.rn then 1 else 0) c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hd_le htl_pord hws hset hz' hpor_ab hcut_c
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
        have hinv_d : LaneInv avM_fn lanes (k + 3) (if d then 1 else 0) pz ws := laneInv_mono_un hinv hd_le
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv_d hge32 keepA keepB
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
        have hstep_inv' : LaneInv avM_fn lanes (k + 2) (if d then 1 else 0) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok (by cases d <;> decide) hnc hwfc hstep_inv' (hfc ▸ livePor_to_trace htl_pord) hle'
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
        have hbin : ⟨d, z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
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
            exact hmem_chk d false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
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
            exact hmem_chk d (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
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
            exact hmem_chk d (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk d (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨d, z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨d, z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨d, z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨d, z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_pord⟩
      have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr hlt))
      unfold kidsL; simp only [lenW_eq]
      cases rn
      · simp only [Bool.false_eq_true, ↓reduceIte] at htl_por htl_tr ⊢
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · exact go (Nat.le_refl 0) htl_por hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts0_of_live_zero hp hwfc (hfc ▸ htl_tr))
        · exact go (Nat.le_refl 0) htl_por hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) (fun _ _ hwfc hfc => ncuts0_of_live_zero hp hwfc (hfc ▸ htl_tr))
      · simp only [↓reduceIte] at htl_por htl_tr ⊢
        split_ifs with htight hcut0
        · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hzt : (insert z rest).card = zs'.length + 1 := by
            rw [Finset.card_insert_of_notMem hzr]; omega
          have htl_por0 : livePor (bopM M) (uopM M) target 0 z zs' (insert z rest) :=
            livePor_tight_zero htl_por hzt
          have htl_tr0 := livePor_to_trace htl_por0
          obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · exact go (Nat.zero_le 1) htl_por0 hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts0_of_live_zero hp hwfc (hfc ▸ htl_tr0))
          · exact go (Nat.zero_le 1) htl_por0 hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) (fun _ _ hwfc hfc => ncuts0_of_live_zero hp hwfc (hfc ▸ htl_tr0))
        · exfalso
          have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
          simp [h0] at hcut0
        · obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, rest_ex⟩ := go (d := true) (Nat.le_refl 1) (by simpa using htl_por) hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
            exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
          · obtain ⟨c, hc, rest_ex⟩ := go (d := true) (Nat.le_refl 1) (by simpa using htl_por) hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
              (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
            exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · cases rn
      · simp at hdu
      · simp only [↓reduceIte, Nat.sub_self] at htl_por htl_tr hinv
        have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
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
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok (Nat.zero_le 1) hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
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
        have hcut : ncuts false cws = m60 := ncuts0_of_live_zero hp hwfc (hfc ▸ htl_tr)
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
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts false l0)) (ncuts false post)) (Nat.land a.hi a.s1) = wsep false nw ||| ncuts false r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
          rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
          cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
          · left
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
            have hcut_b : Nat.beq (wsep false nw ||| ncuts false r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte, List.mem_singleton]; rfl
          · right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep false nw ||| ncuts false r) a.s0) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor, wsep]
              cases nw.s0.testBit i <;> cases (ncuts false r).testBit i <;> cases a.s0.testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte, List.mem_singleton]; rfl
        have hmem_un : ⟨false, z, cpz, cws⟩ ∈ kidsU M m60 gd (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨false, z, cpz, cws⟩ ∈ kidsU M m60 gd (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
            apply mem_kidsU_app l0 [] 0 post ⟨false, z, cpz, cws⟩
            simpa [r] using hun
          rwa [← hws] at htmp
        unfold kidsL; simp only [lenW_eq, ↓reduceIte]
        have hne_cap : Nat.beq ws.length (k + 4) = false := by
          cases hb : Nat.beq ws.length (k + 4)
          · rfl
          · have := Nat.beq_eq.mp hb; omega
        simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨false, z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avM_fn p.1)) :
    ∀ (k : ℕ) (rn : Bool) (ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes k (if rn then 1 else 0) pz ws →
      livePor (bopM M) (uopM M) target (if rn then 1 else 0) ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k rn ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro rn ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro rn ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro rn ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro rn ls pz zs ws hnd hwf hinv hpor hle
        change stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) rn ls pz ws = true
        have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨rn, ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.rn c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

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
def TARGET_FULL : ℕ := 1775833196

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k 1 (avM M)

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

def isNotGate (g : Gate) : Bool :=
  match g.op with
  | GateOp.not => true
  | _ => false

theorem notCount_eq_filter (C : Circuit) :
    PEqualNP.NotBracket.notCount C = (C.gates.filter isNotGate).length := by
  unfold PEqualNP.NotBracket.notCount
  congr 1
  apply List.filter_congr
  intro ⟨op, _⟩ _
  cases op <;> simp [isNotGate]

theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length
        (gs.filter isNotGate).length av := by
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
    have hle_f : (gs.filter isNotGate).length ≤ ((g :: gs).filter isNotGate).length := by
      simp only [List.filter_cons]; split_ifs <;> simp
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨hnot, a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (build_mono_u (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho) hle_f)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        build_mono_u (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho) hle_f⟩)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      have hfl : ((g :: gs).filter isNotGate).length = (gs.filter isNotGate).length + 1 := by
        simp [isNotGate, hnot]
      exact Or.inr (Or.inr ⟨_, hfl, a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (1775833196 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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

theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k u : Nat) (s : Finset Nat) :
    build (bopM m) (uopM m) g k u s →
    build (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k u (s.image (permGateWord xs)) := by
  let f := permGateWord xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : Nat} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing u s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨u',rfl,a,ha,z,hz,next⟩)
    · exact Or.inl (ih u s skip)
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih u _ next
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨u', rfl, f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih u' _ next

def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefuteFrom (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k 1 (avMA M A)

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
    ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) 1 0 zs S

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
      (fun l => (⟨true, 0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.rn s.ls s.pz s.ws) = true) :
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
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avMA p.1 A) := by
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
  have hpor' : livePor (bopM M) (uopM M) target 1 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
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
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K 1 (binit - sumC l) l := by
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
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props (Nat.le_refl 1) hl_nd hwf_l hinv_l htr' hzs_le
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
      (fun s => !noptF M target ngoal m60 guard K s.rn s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K := by
  refine subRefuteFrom_of_rootFree (prove_rootFree (req := []) hchk hL ?_)
  rw [filter_reqIn_nil]; exact hRoots

theorem transportA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : permGateWord xs M = M')
    (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMA M A).image (permGateWord xs) = avMA M' A')
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  intro hb
  have hb' := permGateWord_build xs M (TARGET_FULL &&& M) k 1 (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'

theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨true, 0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.rn s.ls s.pz s.ws) = true) :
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
      (fun l => (⟨true, 0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.rn s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) (checkNodeA_mk hchk) hL hRoots

theorem prove_submatAS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨true, 0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.rn s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  prove_submatA (checkNodeA_mk hchk) hL hRoots

theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨true, 0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.rn s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots

theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl

theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle (Nat.le_refl 1)) hS)

end CircP

abbrev Deny (M a k : ℕ) : Prop := SubRefuteFrom M (inpA a) k

def inputTable (M a : ℕ) : List ℕ :=
  ((inpA a).map (· &&& M)).filter (fun x => decide (x ≠ 0 ∧ x ≠ M))

theorem inputTable_mem {M a x} (h : x ∈ avMA M (inpA a)) : x ∈ inputTable M a := by
  simpa [avMA, inputTable] using h

def validProj (M a N b : ℕ) : Bool :=
  decide (N &&& M = N) &&
  decide ((TARGET_FULL &&& M) &&& N = TARGET_FULL &&& N) &&
  decide (TARGET_FULL &&& N ≠ 0 ∧ TARGET_FULL &&& N ≠ N) &&
  (inputTable M a).all (fun x =>
    let z := x &&& N
    decide (z = 0 ∨ z = N ∨ z ∈ avMA N (inpA b)))

theorem projTrace {M a N b u zs S} (ok : validProj M a N b = true)
    (hs : S ⊆ avMA M (inpA a))
    (ht : liveTrace (bopM M) (uopM M) (TARGET_FULL &&& M) u zs S) :
    ∃ m, m + (S.filter (fun w => isFlatOn N w = true)).card ≤ zs.length ∧
        build (bopM N) (uopM N) (TARGET_FULL &&& N) m u (avMA N (inpA b)) := by
  simp only [validProj, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hsub, he⟩, hzero, hone⟩, hw⟩ := ok
  obtain ⟨m, hle, hb⟩ := liveTrace_proj_submat hsub (he ▸ hzero) (he ▸ hone)
    zs u S (avMA N (inpA b)) ht (fun x hx => by
      unfold inAvailM
      exact of_decide_eq_true (List.all_eq_true.mp hw x (inputTable_mem (hs hx))))
  exact ⟨m, hle, he ▸ hb⟩

theorem liftD {M a N b k} (h : Deny N b k) (ok : validProj M a N b = true) : Deny M a k := by
  intro hb
  obtain ⟨zs, hle, S, hs, ht⟩ := exists_min_por hb
  obtain ⟨m, hm, hb'⟩ := projTrace ok hs (livePor_to_trace ht)
  exact h (build_mono hb' (by omega) (Nat.le_refl 1))

def validDel (M a c w : ℕ) : Bool :=
  (inputTable M a).all (fun x => decide (x = w ∨ x ∈ avMA M (inpA c)))

theorem cutD {M a N b c w k}
    (hdel : Deny M c (k+1)) (hfix : Deny N b k)
    (ok : validProj M a N b = true ∧ validDel M a c w = true ∧ isFlatOn N w = true) :
    Deny M a (k+1) := by
  intro hb
  obtain ⟨zs, hle, S, hs, ht⟩ := exists_min_por hb
  by_cases hw : w ∈ S
  · obtain ⟨m, hm, hb'⟩ := projTrace ok.1 hs (livePor_to_trace ht)
    have hp : 0 < (S.filter (fun x => isFlatOn N x = true)).card :=
      Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, ok.2.2⟩⟩
    exact hfix (build_mono hb' (by omega) (Nat.le_refl 1))
  · apply hdel
    apply build_subset (build_mono (liveTrace_to_build (livePor_to_trace ht)) hle (Nat.le_refl 1))
    intro x hx
    have hr : x = w ∨ x ∈ avMA M (inpA c) := of_decide_eq_true (List.all_eq_true.mp ok.2.1 x (inputTable_mem (hs hx)))
    exact hr.resolve_left (fun he => hw (he ▸ hx))

theorem cutD2 {M a N b c1 c2 w1 w2 k}
    (hdel1 : Deny M c1 (k + 2)) (hdel2 : Deny M c2 (k + 2)) (hfix : Deny N b k)
    (ok : w1 ≠ w2 ∧ validProj M a N b = true ∧ validDel M a c1 w1 = true ∧ validDel M a c2 w2 = true ∧
      isFlatOn N w1 = true ∧ isFlatOn N w2 = true) :
    Deny M a (k + 2) := by
  intro hb
  obtain ⟨zs, hle, S, hs, ht⟩ := exists_min_por hb
  by_cases hw1 : w1 ∈ S
  · by_cases hw2 : w2 ∈ S
    · obtain ⟨m, hm, hb'⟩ := projTrace ok.2.1 hs (livePor_to_trace ht)
      have h2 : ({w1, w2} : Finset ℕ) ⊆ S.filter (fun x => isFlatOn N x = true) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hw1, ok.2.2.2.2.1⟩
        · exact Finset.mem_filter.mpr ⟨hw2, ok.2.2.2.2.2⟩
      have hcard := Finset.card_le_card h2
      rw [Finset.card_pair ok.1] at hcard
      exact hfix (build_mono hb' (by omega) (Nat.le_refl 1))
    · apply hdel2
      apply build_subset (build_mono (liveTrace_to_build (livePor_to_trace ht)) hle (Nat.le_refl 1))
      intro x hx
      have hr : x = w2 ∨ x ∈ avMA M (inpA c2) := of_decide_eq_true (List.all_eq_true.mp ok.2.2.2.1 x (inputTable_mem (hs hx)))
      exact hr.resolve_left (fun he => hw2 (he ▸ hx))
  · apply hdel1
    apply build_subset (build_mono (liveTrace_to_build (livePor_to_trace ht)) hle (Nat.le_refl 1))
    intro x hx
    have hr : x = w1 ∨ x ∈ avMA M (inpA c1) := of_decide_eq_true (List.all_eq_true.mp ok.2.2.1 x (inputTable_mem (hs hx)))
    exact hr.resolve_left (fun he => hw1 (he ▸ hx))

theorem agree_build {M y k u A i j} (hm : M.testBit i = M.testBit j)
    (h : build (bopM M) (uopM M) y k u A) (ha : ∀ x ∈ A, x.testBit i = x.testBit j) :
    y.testBit i = y.testBit j := by
  induction k generalizing u A with
  | zero => exact ha y h
  | succ k ih =>
    rcases h with h | ⟨a, ha', b, hb, _, z, hz, h⟩ | ⟨_, _, a, ha', z, hz, h⟩
    · exact ih h ha
    · apply ih h
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · have hz' := (Finset.mem_filter.mp hz).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
        rcases hz' with rfl | rfl
        · simp only [Nat.testBit_and, ha a ha', ha b hb]
        · simp only [Nat.testBit_or, ha a ha', ha b hb]
      · exact ha _ hx
    · apply ih h
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · have hz' := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
        rw [hz', Nat.testBit_xor, Nat.testBit_xor, hm, ha a ha']
      · exact ha _ hx

def clashCheck (M a i j : ℕ) : Bool :=
  decide (M.testBit i = M.testBit j ∧ (TARGET_FULL &&& M).testBit i ≠ (TARGET_FULL &&& M).testBit j) &&
  (inputTable M a).all (fun x => x.testBit i == x.testBit j)

theorem clashD {M a i j k} (ok : clashCheck M a i j = true) : Deny M a k := by
  simp only [clashCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
  intro hb
  exact ok.1.2 (agree_build ok.1.1 hb (fun x hx =>
    beq_iff_eq.mp (List.all_eq_true.mp ok.2 x (inputTable_mem hx))))

def smallCheck (M a k : ℕ) : Bool :=
  let t := TARGET_FULL &&& M
  let no := M ^^^ t
  let pairs := (2 ^ (mkPairs M t (List.range NM)).length) - 1
  checkNodeS M t no pairs 0 0 k [] &&
  (((mkInpwA M t [] (inpA a)).sublists.filter (okRoot pairs 0 0 k)).map
    (fun l => (⟨true, 0, 0 - sumC l, l⟩ : St))).all (fun s => !noptF M t no pairs 0 k s.rn s.ls s.pz s.ws)

theorem smallD {M a k} (ok : smallCheck M a k = true) : Deny M a k := by
  unfold smallCheck at ok
  exact prove_submatAS (Bool.and_eq_true_iff.mp ok).1 ball_nil (Bool.and_eq_true_iff.mp ok).2


def rowSwap (i : ℕ) : ℕ :=
  if 6 ≤ i ∧ i < 12 then i + 24 else if 30 ≤ i ∧ i < 36 then i - 24 else i

theorem rowSwap_twice (i : ℕ) : rowSwap (rowSwap i) = i := by
  unfold rowSwap
  split_ifs <;> omega

def permWire (x : ℕ) : ℕ :=
  enc ((List.range 36).map (fun i => x.testBit (rowSwap i))) ||| ((x >>> 36) <<< 36)

theorem bit_permWire (x i : ℕ) : (permWire x).testBit i = x.testBit (rowSwap i) := by
  simp only [permWire, Nat.testBit_or, testBit_enc, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : i < 36
  · have hi : ¬ 36 ≤ i := by omega
    simp [List.getD_eq_getElem?_getD, h, hi]
  · have hi : 36 ≤ i := by omega
    have he : 36 + (i - 36) = i := by omega
    have hs : rowSwap i = i := by unfold rowSwap; split_ifs <;> omega
    simp [List.getD_eq_getElem?_getD, h, hi, he, hs]

theorem permWire_inj : Function.Injective permWire := by
  intro a b hab
  apply Nat.eq_of_testBit_eq
  intro i
  simpa only [bit_permWire, rowSwap_twice] using congrArg (fun x : ℕ => x.testBit (rowSwap i)) hab

theorem permWire_zero : permWire 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  simp [bit_permWire]

theorem permWire_and (a b : ℕ) : permWire (a &&& b) = permWire a &&& permWire b := by
  apply Nat.eq_of_testBit_eq
  simp only [bit_permWire, Nat.testBit_and, implies_true]

theorem permWire_or (a b : ℕ) : permWire (a ||| b) = permWire a ||| permWire b := by
  apply Nat.eq_of_testBit_eq
  simp only [bit_permWire, Nat.testBit_or, implies_true]

theorem permWire_xor (a b : ℕ) : permWire (a ^^^ b) = permWire a ^^^ permWire b := by
  apply Nat.eq_of_testBit_eq
  simp only [bit_permWire, Nat.testBit_xor, implies_true]

theorem perm_build {M G k u A B} (h : build (bopM M) (uopM M) G k u A)
    (hc : ∀ x ∈ A, permWire x ∈ B) :
    build (bopM (permWire M)) (uopM (permWire M)) (permWire G) k u B := by
  induction k generalizing u A B with
  | zero => exact hc G h
  | succ k ih =>
    rcases h with h | ⟨a, ha, b, hb, hn, z, hz, h⟩ | ⟨u', rfl, a, ha, z, hz, h⟩
    · exact Or.inl (ih h hc)
    · apply Or.inr; apply Or.inl
      refine ⟨_, hc _ ha, _, hc _ hb, fun e => hn (permWire_inj e), permWire z, ?_, ih (B := insert (permWire z) B) h ?_⟩
      · obtain ⟨hz, h0, hM⟩ := Finset.mem_filter.mp hz
        refine Finset.mem_filter.mpr ⟨?_, fun eq => h0 (permWire_inj (eq.trans permWire_zero.symm)), fun eq => hM (permWire_inj eq)⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl
        · exact Or.inl (permWire_and _ _)
        · exact Or.inr (permWire_or _ _)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hc _ hx)
    · apply Or.inr; apply Or.inr
      refine ⟨u', rfl, _, hc _ ha, permWire z, ?_, ih (B := insert (permWire z) B) h ?_⟩
      · obtain ⟨hz, h0, hM⟩ := Finset.mem_filter.mp hz
        refine Finset.mem_filter.mpr ⟨?_, fun eq => h0 (permWire_inj (eq.trans permWire_zero.symm)), fun eq => hM (permWire_inj eq)⟩
        simp only [Finset.mem_singleton] at hz ⊢
        rw [hz, permWire_xor]
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hc _ hx)

theorem symm_duplicate_rows {k} (h : SubRefuteFrom 1073741823 INP_ALL k) :
    SubRefuteFrom 68719472703 INP_ALL k := by
  intro hb
  have he : permWire 68719472703 = 1073741823 := by decide +kernel
  have hg : permWire (TARGET_FULL &&& 68719472703) = TARGET_FULL &&& 1073741823 := by decide +kernel
  have hc : ∀ w ∈ avMA 68719472703 INP_ALL, permWire w ∈ avMA 1073741823 INP_ALL := by decide +kernel
  have t := perm_build hb hc
  rw [he, hg] at t
  exact h t


def colSwap14 (i : ℕ) : ℕ :=
  if i < 36 ∧ i % 6 = 1 then i + 3 else if i < 36 ∧ i % 6 = 4 then i - 3 else i

theorem colSwap14_twice (i : ℕ) : colSwap14 (colSwap14 i) = i := by
  unfold colSwap14
  split_ifs <;> omega

def permWireC14 (x : ℕ) : ℕ :=
  enc ((List.range 36).map (fun i => x.testBit (colSwap14 i))) ||| ((x >>> 36) <<< 36)

theorem bit_permWireC14 (x i : ℕ) : (permWireC14 x).testBit i = x.testBit (colSwap14 i) := by
  simp only [permWireC14, Nat.testBit_or, testBit_enc, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : i < 36
  · have hi : ¬ 36 ≤ i := by omega
    simp [List.getD_eq_getElem?_getD, h, hi]
  · have hi : 36 ≤ i := by omega
    have he : 36 + (i - 36) = i := by omega
    have hs : colSwap14 i = i := by unfold colSwap14; split_ifs <;> omega
    simp [List.getD_eq_getElem?_getD, h, hi, he, hs]

theorem permWireC14_inj : Function.Injective permWireC14 := by
  intro a b hab
  apply Nat.eq_of_testBit_eq
  intro i
  simpa only [bit_permWireC14, colSwap14_twice] using congrArg (fun x : ℕ => x.testBit (colSwap14 i)) hab

theorem permWireC14_zero : permWireC14 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  simp [bit_permWireC14]

theorem permWireC14_and (a b : ℕ) : permWireC14 (a &&& b) = permWireC14 a &&& permWireC14 b := by
  apply Nat.eq_of_testBit_eq
  simp only [bit_permWireC14, Nat.testBit_and, implies_true]

theorem permWireC14_or (a b : ℕ) : permWireC14 (a ||| b) = permWireC14 a ||| permWireC14 b := by
  apply Nat.eq_of_testBit_eq
  simp only [bit_permWireC14, Nat.testBit_or, implies_true]

theorem permWireC14_xor (a b : ℕ) : permWireC14 (a ^^^ b) = permWireC14 a ^^^ permWireC14 b := by
  apply Nat.eq_of_testBit_eq
  simp only [bit_permWireC14, Nat.testBit_xor, implies_true]

theorem permC14_build {M G k u A B} (h : build (bopM M) (uopM M) G k u A)
    (hc : ∀ x ∈ A, permWireC14 x ∈ B) :
    build (bopM (permWireC14 M)) (uopM (permWireC14 M)) (permWireC14 G) k u B := by
  induction k generalizing u A B with
  | zero => exact hc G h
  | succ k ih =>
    rcases h with h | ⟨a, ha, b, hb, hn, z, hz, h⟩ | ⟨u', rfl, a, ha, z, hz, h⟩
    · exact Or.inl (ih h hc)
    · apply Or.inr; apply Or.inl
      refine ⟨_, hc _ ha, _, hc _ hb, fun e => hn (permWireC14_inj e), permWireC14 z, ?_, ih (B := insert (permWireC14 z) B) h ?_⟩
      · obtain ⟨hz, h0, hM⟩ := Finset.mem_filter.mp hz
        refine Finset.mem_filter.mpr ⟨?_, fun eq => h0 (permWireC14_inj (eq.trans permWireC14_zero.symm)), fun eq => hM (permWireC14_inj eq)⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl
        · exact Or.inl (permWireC14_and _ _)
        · exact Or.inr (permWireC14_or _ _)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hc _ hx)
    · apply Or.inr; apply Or.inr
      refine ⟨u', rfl, _, hc _ ha, permWireC14 z, ?_, ih (B := insert (permWireC14 z) B) h ?_⟩
      · obtain ⟨hz, h0, hM⟩ := Finset.mem_filter.mp hz
        refine Finset.mem_filter.mpr ⟨?_, fun eq => h0 (permWireC14_inj (eq.trans permWireC14_zero.symm)), fun eq => hM (permWireC14_inj eq)⟩
        simp only [Finset.mem_singleton] at hz ⊢
        rw [hz, permWireC14_xor]
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hc _ hx)

theorem symm_col14 {k} (h : Deny 255591375 857 k) : Deny 494143325 857 k := by
  intro hb
  have he : permWireC14 494143325 = 255591375 := by decide +kernel
  have hg : permWireC14 (TARGET_FULL &&& 494143325) = TARGET_FULL &&& 255591375 := by decide +kernel
  have hc : ∀ w ∈ avMA 494143325 (inpA 857), permWireC14 w ∈ avMA 255591375 (inpA 857) := by decide +kernel
  have t := permC14_build hb hc
  rw [he, hg] at t
  exact h t

theorem all_of_eq {β : Type} {L1 L2 : List β} {f : β → Bool} (heq : L1 = L2) (h : L2.all f = true) : L1.all f = true :=
  heq ▸ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1073741823m4057m12 : Deny 1073741823 4057 12 :=
  clashD (i := 10) (j := 16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1073483775m1881m11 : Deny 1073483775 1881 11 :=
  clashD (i := 1) (j := 5) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d786624m72m3 : Deny 786624 72 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2621450m521m3 : Deny 2621450 521 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d585m577m3 : Deny 585 577 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2884299m585m7 : Deny 2884299 585 7 :=
  prove_submatAS (M:=2884299) (target:=524360) (ngoal:=2359939) (m60:=0x3ffff) (guard:=133152) (binit:=145635) (K:=7) (lanes:=[(786624,4),(2621450,4),(585,4)]) (A:=inpA 585) (by decide +kernel) (bc (liftD (M:=786624) (a:=585) d786624m72m3 (by decide +kernel)) (bc (liftD (M:=2621450) (a:=585) d2621450m521m3 (by decide +kernel)) (bc (liftD (M:=585) (a:=585) d585m577m3 (by decide +kernel)) ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d187433664m600m6 : Deny 187433664 600 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1835463m329m6 : Deny 1835463 329 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d238551950m793m6 : Deny 238551950 793 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d251659215m849m6 : Deny 251659215 849 6 :=
  smallD (by decide +kernel)
def z255591375m857m10L : List (ℕ × ℕ) := [(2884299,8),(187433664,7),(1835463,7),(238551950,7),(251659215,7)]
def z255591375m857m10W0 : W := ⟨15,262143,54148955206583811,260604,54148955206842876,64,0,64⟩
def z255591375m857m10W1 : W := ⟨3932160,35184237871104,1732766566610681952,28574283202560,1732788530939215968,16777216,0,16777216⟩
def z255591375m857m10W2 : W := ⟨251658240,9223336852482686976,6931066266442727808,2292297025959493632,2292323465879028096,4097,0,4097⟩
def z255591375m857m10W3 : W := ⟨17039425,17979214271348736,595638507272421921,16818129983766528,611295552968606241,262144,0,262144⟩
def z255591375m857m10W4 : W := ⟨68157700,35115652612607,4765108058179375368,16973710754039,4765106889948270839,65,0,65⟩
def z255591375m857m10W5 : W := ⟨136315400,9205357638345555456,1443972138842234960,7764205757586955776,7767026015670591056,4096,0,4096⟩
def z255591375m857m10I_lit : List W := [z255591375m857m10W0,z255591375m857m10W1,z255591375m857m10W2,z255591375m857m10W3,z255591375m857m10W4,z255591375m857m10W5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z255591375m857m10I_eq : mkInpwA 255591375 152567884 z255591375m857m10L (inpA 857) = z255591375m857m10I_lit := by decide +kernel
def z255591375m857m10R_lit : List St := [⟨true, 0, 579475552, z255591375m857m10I_lit⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z255591375m857m10R_eq : (((mkInpwA 255591375 152567884 z255591375m857m10L (inpA 857)).sublists.filter (okRoot 0x7fffffffffffffff 545392672 596523234 10)).map (fun l => (⟨true, 0, Nat.sub 596523234 (sumC l), l⟩ : St))) = z255591375m857m10R_lit := by rw [z255591375m857m10I_eq]; decide +kernel
abbrev z255591375m857m10F (k : ℕ) (s : St) : Bool := !noptF 255591375 152567884 103023491 0x7fffffffffffffff 545392672 k s.rn s.ls s.pz s.ws
abbrev z255591375m857m10N : List St := z255591375m857m10R_lit.flatMap (kidsL 255591375 0x7fffffffffffffff 545392672 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z255591375m857m10P0 : (z255591375m857m10N.take 1).all (z255591375m857m10F 9) = true := by decide +kernel
abbrev z255591375m857m10N_1 : List St := ((z255591375m857m10N.drop 1).take 1).flatMap (kidsL 255591375 0x7fffffffffffffff 545392672 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z255591375m857m10P_1_0 : (z255591375m857m10N_1.take 11).all (z255591375m857m10F 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z255591375m857m10P_1_1 : (z255591375m857m10N_1.drop 11).all (z255591375m857m10F 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z255591375m857m10All_1 : z255591375m857m10N_1.all (z255591375m857m10F 8) = true := all_first z255591375m857m10N_1 (z255591375m857m10F 8) 11 z255591375m857m10P_1_0 z255591375m857m10P_1_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z255591375m857m10P1 : ((z255591375m857m10N.drop 1).take 1).all (z255591375m857m10F 9) = true := expand_refute 255591375 152567884 103023491 0x7fffffffffffffff 545392672 6 ((z255591375m857m10N.drop 1).take 1) (by decide +kernel) z255591375m857m10All_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z255591375m857m10P2 : ((z255591375m857m10N.drop 2).take 1).all (z255591375m857m10F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z255591375m857m10P3 : ((z255591375m857m10N.drop 3).take 3).all (z255591375m857m10F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z255591375m857m10P4 : ((z255591375m857m10N.drop 6).take 2).all (z255591375m857m10F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z255591375m857m10P5 : ((z255591375m857m10N.drop 8).take 1).all (z255591375m857m10F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z255591375m857m10P6 : ((z255591375m857m10N.drop 9).take 1).all (z255591375m857m10F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z255591375m857m10P7 : ((z255591375m857m10N.drop 10).take 2).all (z255591375m857m10F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z255591375m857m10P8 : ((z255591375m857m10N.drop 12).take 4).all (z255591375m857m10F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z255591375m857m10P9 : ((z255591375m857m10N.drop 16).take 2).all (z255591375m857m10F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z255591375m857m10P10 : (z255591375m857m10N.drop 18).all (z255591375m857m10F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z255591375m857m10All : z255591375m857m10N.all (z255591375m857m10F 9) = true := all_first z255591375m857m10N (z255591375m857m10F 9) 1 z255591375m857m10P0 (all_next z255591375m857m10N (z255591375m857m10F 9) 1 1 z255591375m857m10P1 (all_next z255591375m857m10N (z255591375m857m10F 9) 2 1 z255591375m857m10P2 (all_next z255591375m857m10N (z255591375m857m10F 9) 3 3 z255591375m857m10P3 (all_next z255591375m857m10N (z255591375m857m10F 9) 6 2 z255591375m857m10P4 (all_next z255591375m857m10N (z255591375m857m10F 9) 8 1 z255591375m857m10P5 (all_next z255591375m857m10N (z255591375m857m10F 9) 9 1 z255591375m857m10P6 (all_next z255591375m857m10N (z255591375m857m10F 9) 10 2 z255591375m857m10P7 (all_next z255591375m857m10N (z255591375m857m10F 9) 12 4 z255591375m857m10P8 (all_next z255591375m857m10N (z255591375m857m10F 9) 16 2 z255591375m857m10P9 z255591375m857m10P10)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z255591375m857m10Done_lit : z255591375m857m10R_lit.all (z255591375m857m10F 10) = true := expand_refute 255591375 152567884 103023491 0x7fffffffffffffff 545392672 7 z255591375m857m10R_lit (by decide +kernel) z255591375m857m10All
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z255591375m857m10Done : (((mkInpwA 255591375 152567884 z255591375m857m10L (inpA 857)).sublists.filter (okRoot 0x7fffffffffffffff 545392672 596523234 10)).map (fun l => (⟨true, 0, Nat.sub 596523234 (sumC l), l⟩ : St))).all (z255591375m857m10F 10) = true := all_of_eq z255591375m857m10R_eq z255591375m857m10Done_lit
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d255591375m857m10 : Deny 255591375 857 10 := prove_submatAS (M:=255591375) (target:=152567884) (ngoal:=103023491) (m60:=0x7fffffffffffffff) (guard:=545392672) (binit:=596523234) (K:=10) (lanes:=z255591375m857m10L) (A:=inpA 857) (by decide +kernel) (bc (liftD (M:=2884299) (a:=857) d2884299m585m7 (by decide +kernel)) (bc (liftD (M:=187433664) (a:=857) d187433664m600m6 (by decide +kernel)) (bc (liftD (M:=1835463) (a:=857) d1835463m329m6 (by decide +kernel)) (bc (liftD (M:=238551950) (a:=857) d238551950m793m6 (by decide +kernel)) (bc (liftD (M:=251659215) (a:=857) d251659215m849m6 (by decide +kernel)) ball_nil))))) z255591375m857m10Done
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d528222175m857m10 : Deny 528222175 857 10 :=
  liftD d255591375m857m10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d255591375m841m9 : Deny 255591375 841 9 :=
  clashD (i := 9) (j := 27) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3933135m585m8 : Deny 3933135 585 8 :=
  clashD (i := 1) (j := 2) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3933135m841m8 : Deny 3933135 841 8 :=
  cutD (w := 1048836) d3933135m585m8 d2884299m585m7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d255591375m857m9 : Deny 255591375 857 9 :=
  cutD (w := 251658240) d255591375m841m9 d3933135m841m8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d528222175m1881m10 : Deny 528222175 1881 10 :=
  cutD (w := 272630800) d528222175m857m10 d255591375m857m9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1073483775m3929m11 : Deny 1073483775 3929 11 :=
  cutD (w := 545261600) d1073483775m1881m11 d528222175m1881m10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039404925m2649m10 : Deny 1039404925 2649 10 :=
  clashD (i := 2) (j := 4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d766774080m2648m7 : Deny 766774080 2648 7 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3408717m585m6 : Deny 3408717 585 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d620759397m2129m5 : Deny 620759397 2129 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d218104653m593m5 : Deny 218104653 593 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d766774125m2649m9 : Deny 766774125 2649 9 :=
  prove_submatAS (M:=766774125) (target:=697303148) (ngoal:=69470977) (m60:=0x7fffffffffffffff) (guard:=8521760) (binit:=9320609) (K:=9) (lanes:=[(766774080,8),(3408717,7),(620759397,6),(218104653,6)]) (A:=inpA 2649) (by decide +kernel) (bc (liftD (M:=766774080) (a:=2649) d766774080m2648m7 (by decide +kernel)) (bc (liftD (M:=3408717) (a:=2649) d3408717m585m6 (by decide +kernel)) (bc (liftD (M:=620759397) (a:=2649) d620759397m2129m5 (by decide +kernel)) (bc (liftD (M:=218104653) (a:=2649) d218104653m593m5 (by decide +kernel)) ball_nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039404925m3673m10 : Deny 1039404925 3673 10 :=
  cutD (w := 272630800) d1039404925m2649m10 d766774125m2649m9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d971247225m3657m9 : Deny 971247225 3657 9 :=
  clashD (i := 9) (j := 27) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12848241m3145m6 : Deny 12848241 3145 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10750569m2633m6 : Deny 10750569 2633 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4457536m1096m3 : Deny 4457536 1096 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8652864m2120m3 : Deny 8652864 2120 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2145m2113m3 : Deny 2145 2113 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14945913m3657m8 : Deny 14945913 3657 8 :=
  prove_submatAS (M:=14945913) (target:=12583016) (ngoal:=2362897) (m60:=0x7ffffffff) (guard:=34905131040) (binit:=39268272225) (K:=8) (lanes:=[(12848241,7),(10750569,7),(4457536,4),(585,4),(8652864,4),(2145,4)]) (A:=inpA 3657) (by decide +kernel) (bc (liftD (M:=12848241) (a:=3657) d12848241m3145m6 (by decide +kernel)) (bc (liftD (M:=10750569) (a:=3657) d10750569m2633m6 (by decide +kernel)) (bc (liftD (M:=4457536) (a:=3657) d4457536m1096m3 (by decide +kernel)) (bc (liftD (M:=585) (a:=3657) d585m577m3 (by decide +kernel)) (bc (liftD (M:=8652864) (a:=3657) d8652864m2120m3 (by decide +kernel)) (bc (liftD (M:=2145) (a:=3657) d2145m2113m3 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d971247225m3673m9 : Deny 971247225 3673 9 :=
  cutD (w := 956301312) d971247225m3657m9 d14945913m3657m8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039404925m3929m10 : Deny 1039404925 3929 10 :=
  cutD (w := 68157700) d1039404925m3673m10 d971247225m3673m9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1073483775m4057m11 : Deny 1073483775 4057 11 :=
  cutD (w := 34078850) d1073483775m3929m11 d1039404925m3929m10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1073741823m4061m12 : Deny 1073741823 4061 12 :=
  cutD (w := 258048) d1073741823m4057m12 d1073483775m4057m11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1073737791m3677m11 : Deny 1073737791 3677 11 :=
  clashD (i := 1) (j := 2) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1005563963m2653m10 : Deny 1005563963 2653 10 :=
  clashD (i := 13) (j := 16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d732868651m605m9 : Deny 732868651 605 9 :=
  clashD (i := 1) (j := 5) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d187478016m604m6 : Deny 187478016 604 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d187432971m601m6 : Deny 187432971 601 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d798720m76m3 : Deny 798720 76 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d170393600m536m3 : Deny 170393600 536 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d51118080m88m3 : Deny 51118080 88 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d187478027m605m8 : Deny 187478027 605 8 :=
  prove_submatAS (M:=187478027) (target:=151523336) (ngoal:=35954691) (m60:=0x7ffffffff) (guard:=34905131040) (binit:=39268272225) (K:=8) (lanes:=[(187478016,7),(187432971,7),(798720,4),(2621450,4),(170393600,4),(51118080,4)]) (A:=inpA 605) (by decide +kernel) (bc (liftD (M:=187478016) (a:=605) d187478016m604m6 (by decide +kernel)) (bc (liftD (M:=187432971) (a:=605) d187432971m601m6 (by decide +kernel)) (bc (liftD (M:=798720) (a:=605) d798720m76m3 (by decide +kernel)) (bc (liftD (M:=2621450) (a:=605) d2621450m521m3 (by decide +kernel)) (bc (liftD (M:=170393600) (a:=605) d170393600m536m3 (by decide +kernel)) (bc (liftD (M:=51118080) (a:=605) d51118080m88m3 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d732868651m2653m9 : Deny 732868651 2653 9 :=
  cutD (w := 545390624) d732868651m605m9 d187478027m605m8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1005563963m3677m10 : Deny 1005563963 3677 10 :=
  cutD (w := 272695312) d1005563963m2653m10 d732868651m2653m9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1073737791m3933m11 : Deny 1073737791 3933 11 :=
  cutD (w := 68173828) d1073737791m3677m11 d1005563963m3677m10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039650877m1629m10 : Deny 1039650877 1629 10 :=
  clashD (i := 26) (j := 29) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d971477049m1117m9 : Deny 971477049 1117 9 :=
  clashD (i := 21) (j := 23) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d822284337m1109m6 : Deny 822284337 1109 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13045809m1101m6 : Deny 13045809 1101 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d818085888m1052m4 : Deny 818085888 1052 4 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d562434048m92m4 : Deny 562434048 92 4 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d553783329m85m4 : Deny 553783329 85 4 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12779568m1037m4 : Deny 12779568 1037 4 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d834928689m1113m4 : Deny 834928689 1113 4 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d835129393m1117m8 : Deny 835129393 1117 8 :=
  prove_submatAS (M:=835129393) (target:=566300704) (ngoal:=268828689) (m60:=0x7ffffffff) (guard:=2233928386592) (binit:=2443359172705) (K:=8) (lanes:=[(822284337,7),(13045809,7),(818085888,5),(562434048,5),(553783329,5),(12779568,5),(834928689,5)]) (A:=inpA 1117) (by decide +kernel) (bc (liftD (M:=822284337) (a:=1117) d822284337m1109m6 (by decide +kernel)) (bc (liftD (M:=13045809) (a:=1117) d13045809m1101m6 (by decide +kernel)) (bc (liftD (M:=818085888) (a:=1117) d818085888m1052m4 (by decide +kernel)) (bc (liftD (M:=562434048) (a:=1117) d562434048m92m4 (by decide +kernel)) (bc (liftD (M:=553783329) (a:=1117) d553783329m85m4 (by decide +kernel)) (bc (liftD (M:=12779568) (a:=1117) d12779568m1037m4 (by decide +kernel)) (bc (liftD (M:=834928689) (a:=1117) d834928689m1113m4 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d971477049m1629m9 : Deny 971477049 1629 9 :=
  cutD (w := 136347656) d971477049m1117m9 d835129393m1117m8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039650877m1885m10 : Deny 1039650877 1885 10 :=
  cutD (w := 68173828) d1039650877m1629m10 d971477049m1629m9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d477216768m1820m5 : Deny 477216768 1820 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d477102108m1817m5 : Deny 477102108 1817 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d469876764m1813m5 : Deny 469876764 1813 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7454748m1805m5 : Deny 7454748 1805 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d477216796m1821m7 : Deny 477216796 1821 7 :=
  prove_submatAS (M:=477216796) (target:=139526156) (ngoal:=337690640) (m60:=0xfffffffff) (guard:=8521760) (binit:=8788065) (K:=7) (lanes:=[(477216768,6),(477102108,6),(469876764,6),(7454748,6)]) (A:=inpA 1821) (by decide +kernel) (bc (liftD (M:=477216768) (a:=1821) d477216768m1820m5 (by decide +kernel)) (bc (liftD (M:=477102108) (a:=1821) d477102108m1817m5 (by decide +kernel)) (bc (liftD (M:=469876764) (a:=1821) d469876764m1813m5 (by decide +kernel)) (bc (liftD (M:=7454748) (a:=1821) d7454748m1805m5 (by decide +kernel)) ball_nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d426086400m1628m5 : Deny 426086400 1628 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d425984025m1625m5 : Deny 425984025 1625 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d419532825m1621m5 : Deny 419532825 1621 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6656025m1613m5 : Deny 6656025 1613 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d289738752m1116m3 : Deny 289738752 1116 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d426086425m1629m7 : Deny 426086425 1629 7 :=
  prove_submatAS (M:=426086425) (target:=155258888) (ngoal:=270827537) (m60:=0xfffffffff) (guard:=545392672) (binit:=595990625) (K:=7) (lanes:=[(426086400,6),(425984025,6),(419532825,6),(6656025,6),(289738752,4)]) (A:=inpA 1629) (by decide +kernel) (bc (liftD (M:=426086400) (a:=1629) d426086400m1628m5 (by decide +kernel)) (bc (liftD (M:=425984025) (a:=1629) d425984025m1625m5 (by decide +kernel)) (bc (liftD (M:=419532825) (a:=1629) d419532825m1621m5 (by decide +kernel)) (bc (liftD (M:=6656025) (a:=1629) d6656025m1613m5 (by decide +kernel)) (bc (liftD (M:=289738752) (a:=1629) d289738752m1116m3 (by decide +kernel)) ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d357912576m1372m5 : Deny 357912576 1372 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d357826581m1369m5 : Deny 357826581 1369 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d352407573m1365m5 : Deny 352407573 1365 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5591061m1357m5 : Deny 5591061 1357 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5324820m1293m3 : Deny 5324820 1293 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d357912597m1373m7 : Deny 357912597 1373 7 :=
  prove_submatAS (M:=357912597) (target:=22089732) (ngoal:=335822865) (m60:=0xfffffffff) (guard:=34905131040) (binit:=38176954465) (K:=7) (lanes:=[(357912576,6),(357826581,6),(352407573,6),(5591061,6),(289738752,4),(5324820,4)]) (A:=inpA 1373) (by decide +kernel) (bc (liftD (M:=357912576) (a:=1373) d357912576m1372m5 (by decide +kernel)) (bc (liftD (M:=357826581) (a:=1373) d357826581m1369m5 (by decide +kernel)) (bc (liftD (M:=352407573) (a:=1373) d352407573m1365m5 (by decide +kernel)) (bc (liftD (M:=5591061) (a:=1373) d5591061m1357m5 (by decide +kernel)) (bc (liftD (M:=289738752) (a:=1373) d289738752m1116m3 (by decide +kernel)) (bc (liftD (M:=5324820) (a:=1373) d5324820m1293m3 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d221564928m860m5 : Deny 221564928 860 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d221511693m857m5 : Deny 221511693 857 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d218157069m853m5 : Deny 218157069 853 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3461133m845m5 : Deny 3461133 845 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d204472332m793m3 : Deny 204472332 793 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d221564941m861m7 : Deny 221564941 861 7 :=
  prove_submatAS (M:=221564941) (target:=152047628) (ngoal:=69517313) (m60:=0xfffffffff) (guard:=545392672) (binit:=595990625) (K:=7) (lanes:=[(221564928,6),(221511693,6),(218157069,6),(3461133,6),(204472332,4)]) (A:=inpA 861) (by decide +kernel) (bc (liftD (M:=221564928) (a:=861) d221564928m860m5 (by decide +kernel)) (bc (liftD (M:=221511693) (a:=861) d221511693m857m5 (by decide +kernel)) (bc (liftD (M:=218157069) (a:=861) d218157069m853m5 (by decide +kernel)) (bc (liftD (M:=3461133) (a:=861) d3461133m845m5 (by decide +kernel)) (bc (liftD (M:=204472332) (a:=861) d204472332m793m3 (by decide +kernel)) ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d419532800m1620m3 : Deny 419532800 1620 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d494260224m1884m7 : Deny 494260224 1884 7 :=
  prove_submatAS (M:=494260224) (target:=156307456) (ngoal:=337952768) (m60:=0xfffffffff) (guard:=545392672) (binit:=595990625) (K:=7) (lanes:=[(477216768,6),(426086400,6),(357912576,6),(221564928,6),(419532800,4)]) (A:=inpA 1884) (by decide +kernel) (bc (liftD (M:=477216768) (a:=1884) d477216768m1820m5 (by decide +kernel)) (bc (liftD (M:=426086400) (a:=1884) d426086400m1628m5 (by decide +kernel)) (bc (liftD (M:=357912576) (a:=1884) d357912576m1372m5 (by decide +kernel)) (bc (liftD (M:=221564928) (a:=1884) d221564928m860m5 (by decide +kernel)) (bc (liftD (M:=419532800) (a:=1884) d419532800m1620m3 (by decide +kernel)) ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d494141440m1880m4 : Deny 494141440 1880 4 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d218103821m849m3 : Deny 218103821 849 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d494141469m1881m7 : Deny 494141469 1881 7 :=
  prove_submatAS (M:=494141469) (target:=156237836) (ngoal:=337903633) (m60:=0xfffffffff) (guard:=34905131040) (binit:=38160177249) (K:=7) (lanes:=[(477102108,6),(425984025,6),(357826581,6),(221511693,6),(494141440,5),(218103821,4)]) (A:=inpA 1881) (by decide +kernel) (bc (liftD (M:=477102108) (a:=1881) d477102108m1817m5 (by decide +kernel)) (bc (liftD (M:=425984025) (a:=1881) d425984025m1625m5 (by decide +kernel)) (bc (liftD (M:=357826581) (a:=1881) d357826581m1369m5 (by decide +kernel)) (bc (liftD (M:=221511693) (a:=1881) d221511693m857m5 (by decide +kernel)) (bc (liftD (M:=494141440) (a:=1881) d494141440m1880m4 (by decide +kernel)) (bc (liftD (M:=218103821) (a:=1881) d218103821m849m3 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d486658077m1877m7 : Deny 486658077 1877 7 :=
  prove_submatAS (M:=486658077) (target:=151064588) (ngoal:=335593489) (m60:=0xfffffffff) (guard:=34905131040) (binit:=38176954465) (K:=7) (lanes:=[(469876764,6),(419532825,6),(352407573,6),(218157069,6),(419532800,4),(218103821,4)]) (A:=inpA 1877) (by decide +kernel) (bc (liftD (M:=469876764) (a:=1877) d469876764m1813m5 (by decide +kernel)) (bc (liftD (M:=419532825) (a:=1877) d419532825m1621m5 (by decide +kernel)) (bc (liftD (M:=352407573) (a:=1877) d352407573m1365m5 (by decide +kernel)) (bc (liftD (M:=218157069) (a:=1877) d218157069m853m5 (by decide +kernel)) (bc (liftD (M:=419532800) (a:=1877) d419532800m1620m3 (by decide +kernel)) (bc (liftD (M:=218103821) (a:=1877) d218103821m849m3 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5591040m1356m3 : Deny 5591040 1356 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7340060m1801m3 : Deny 7340060 1801 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7720989m1869m7 : Deny 7720989 1869 7 :=
  prove_submatAS (M:=7720989) (target:=5312524) (ngoal:=2408465) (m60:=0xfffffffff) (guard:=34905131040) (binit:=38176954465) (K:=7) (lanes:=[(7454748,6),(6656025,6),(5591061,6),(3461133,6),(5591040,4),(7340060,4)]) (A:=inpA 1869) (by decide +kernel) (bc (liftD (M:=7454748) (a:=1869) d7454748m1805m5 (by decide +kernel)) (bc (liftD (M:=6656025) (a:=1869) d6656025m1613m5 (by decide +kernel)) (bc (liftD (M:=5591061) (a:=1869) d5591061m1357m5 (by decide +kernel)) (bc (liftD (M:=3461133) (a:=1869) d3461133m845m5 (by decide +kernel)) (bc (liftD (M:=5591040) (a:=1869) d5591040m1356m3 (by decide +kernel)) (bc (liftD (M:=7340060) (a:=1869) d7340060m1801m3 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d494260253m1885m9 : Deny 494260253 1885 9 :=
  prove_submatAS (M:=494260253) (target:=156307468) (ngoal:=337952785) (m60:=0xffffffffffffffff) (guard:=9150170671482912) (binit:=9999063458388065) (K:=9) (lanes:=[(477216796,8),(426086425,8),(357912597,8),(221564941,8),(494260224,8),(494141469,8),(486658077,8),(7720989,8),(3461133,6)]) (A:=inpA 1885) (by decide +kernel) (bc (liftD (M:=477216796) (a:=1885) d477216796m1821m7 (by decide +kernel)) (bc (liftD (M:=426086425) (a:=1885) d426086425m1629m7 (by decide +kernel)) (bc (liftD (M:=357912597) (a:=1885) d357912597m1373m7 (by decide +kernel)) (bc (liftD (M:=221564941) (a:=1885) d221564941m861m7 (by decide +kernel)) (bc (liftD (M:=494260224) (a:=1885) d494260224m1884m7 (by decide +kernel)) (bc (liftD (M:=494141469) (a:=1885) d494141469m1881m7 (by decide +kernel)) (bc (liftD (M:=486658077) (a:=1885) d486658077m1877m7 (by decide +kernel)) (bc (liftD (M:=7720989) (a:=1885) d7720989m1869m7 (by decide +kernel)) (bc (liftD (M:=3461133) (a:=1885) d3461133m845m5 (by decide +kernel)) ball_nil))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039650877m3933m10 : Deny 1039650877 3933 10 :=
  cutD (w := 545390624) d1039650877m1885m10 d494260253m1885m9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1073737791m4061m11 : Deny 1073737791 4061 11 :=
  cutD (w := 34086914) d1073737791m3933m11 d1039650877m3933m10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1073741823m4063m12 : Deny 1073741823 4063 12 :=
  cutD (w := 4032) d1073741823m4061m12 d1073737791m4061m11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d528349151m1881m12 : Deny 528349151 1881 12 :=
  clashD (i := 10) (j := 16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d528349151m861m12 : Deny 528349151 861 12 :=
  clashD (i := 13) (j := 16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d528349151m1885m12 : Deny 528349151 1885 12 :=
  cutD2 (w1 := 126976) (w2 := 272696336) d528349151m1881m12 d528349151m861m12 d255591375m857m10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039654781m3932m12 : Deny 1039654781 3932 12 :=
  clashD (i := 0) (j := 6) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039654781m3929m12 : Deny 1039654781 3929 12 :=
  clashD (i := 10) (j := 16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039654781m3925m12 : Deny 1039654781 3925 12 :=
  clashD (i := 6) (j := 18) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039654781m3917m12 : Deny 1039654781 3917 12 :=
  clashD (i := 9) (j := 27) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039654781m3868m12 : Deny 1039654781 3868 12 :=
  clashD (i := 0) (j := 6) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d971480640m3608m9 : Deny 971480640 3608 9 :=
  clashD (i := 10) (j := 16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d834931776m3096m6 : Deny 834931776 3096 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10750528m2568m4 : Deny 10750528 2568 4 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6555200m1544m4 : Deny 6555200 1544 4 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d822086720m3088m3 : Deny 822086720 3088 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d419432000m1552m3 : Deny 419432000 1552 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d971247168m3608m8 : Deny 971247168 3608 8 :=
  prove_submatAS (M:=971247168) (target:=700448832) (ngoal:=270798336) (m60:=0xfffffffff) (guard:=545392672) (binit:=613562593) (K:=8) (lanes:=[(834931776,7),(10750528,5),(6555200,5),(822086720,4),(419432000,4)]) (A:=inpA 3608) (by decide +kernel) (bc (liftD (M:=834931776) (a:=3608) d834931776m3096m6 (by decide +kernel)) (bc (liftD (M:=10750528) (a:=3608) d10750528m2568m4 (by decide +kernel)) (bc (liftD (M:=6555200) (a:=3608) d6555200m1544m4 (by decide +kernel)) (bc (liftD (M:=822086720) (a:=3608) d822086720m3088m3 (by decide +kernel)) (bc (liftD (M:=419432000) (a:=3608) d419432000m1552m3 (by decide +kernel)) ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d971480640m3612m9 : Deny 971480640 3612 9 :=
  cutD (w := 233472) d971480640m3608m9 d971247168m3608m8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d903306560m3100m9 : Deny 903306560 3100 9 :=
  clashD (i := 6) (j := 8) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13048896m3084m6 : Deny 13048896 3084 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8652864m2056m3 : Deny 8652864 2056 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4457536m1032m3 : Deny 4457536 1032 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d203840m3076m3 : Deny 203840 3076 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d835132480m3100m8 : Deny 835132480 3100 8 :=
  prove_submatAS (M:=835132480) (target:=566300736) (ngoal:=268831744) (m60:=0x7ffffffff) (guard:=545392672) (binit:=613566561) (K:=8) (lanes:=[(834931776,7),(13048896,7),(8652864,4),(4457536,4),(203840,4)]) (A:=inpA 3100) (by decide +kernel) (bc (liftD (M:=834931776) (a:=3100) d834931776m3096m6 (by decide +kernel)) (bc (liftD (M:=13048896) (a:=3100) d13048896m3084m6 (by decide +kernel)) (bc (liftD (M:=8652864) (a:=3100) d8652864m2056m3 (by decide +kernel)) (bc (liftD (M:=4457536) (a:=3100) d4457536m1032m3 (by decide +kernel)) (bc (liftD (M:=203840) (a:=3100) d203840m3076m3 (by decide +kernel)) ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d903306560m3356m9 : Deny 903306560 3356 9 :=
  cutD (w := 68174080) d903306560m3100m9 d835132480m3100m8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d630458688m2328m6 : Deny 630458688 2328 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3408704m776m4 : Deny 3408704 776 4 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d620759360m2320m3 : Deny 620759360 2320 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d218104640m784m3 : Deny 218104640 784 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d766774080m2840m8 : Deny 766774080 2840 8 :=
  prove_submatAS (M:=766774080) (target:=697303104) (ngoal:=69470976) (m60:=0xfffffffff) (guard:=545392672) (binit:=613562593) (K:=8) (lanes:=[(630458688,7),(10750528,5),(3408704,5),(620759360,4),(218104640,4)]) (A:=inpA 2840) (by decide +kernel) (bc (liftD (M:=630458688) (a:=2840) d630458688m2328m6 (by decide +kernel)) (bc (liftD (M:=10750528) (a:=2840) d10750528m2568m4 (by decide +kernel)) (bc (liftD (M:=3408704) (a:=2840) d3408704m776m4 (by decide +kernel)) (bc (liftD (M:=620759360) (a:=2840) d620759360m2320m3 (by decide +kernel)) (bc (liftD (M:=218104640) (a:=2840) d218104640m784m3 (by decide +kernel)) ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5592384m1292m6 : Deny 5592384 1292 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039654720m3868m11 : Deny 1039654720 3868 11 :=
  prove_submatAS (M:=1039654720) (target:=701567040) (ngoal:=338087680) (m60:=0x7ffffffffffffffffffffffff) (guard:=8521760) (binit:=9578593) (K:=11) (lanes:=[(971480640,10),(903306560,10),(766774080,9),(5592384,7)]) (A:=inpA 3868) (by decide +kernel) (bc (liftD (M:=971480640) (a:=3868) d971480640m3612m9 (by decide +kernel)) (bc (liftD (M:=903306560) (a:=3868) d903306560m3356m9 (by decide +kernel)) (bc (liftD (M:=766774080) (a:=3868) d766774080m2840m8 (by decide +kernel)) (bc (liftD (M:=5592384) (a:=3868) d5592384m1292m6 (by decide +kernel)) ball_nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039654781m3869m12 : Deny 1039654781 3869 12 :=
  cutD (w := 61) d1039654781m3868m12 d1039654720m3868m11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039654781m3673m12 : Deny 1039654781 3673 12 :=
  clashD (i := 10) (j := 16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d494143325m1609m9 : Deny 494143325 1609 9 :=
  clashD (i := 9) (j := 27) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5506389m1097m6 : Deny 5506389 1097 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1311040m72m3 : Deny 1311040 72 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d325m65m3 : Deny 325 65 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7341852m1545m4 : Deny 7341852 1545 4 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7604061m1609m8 : Deny 7604061 1609 8 :=
  prove_submatAS (M:=7604061) (target:=5242956) (ngoal:=2361105) (m60:=0x7ffffffff) (guard:=545392672) (binit:=596789345) (K:=8) (lanes:=[(5506389,7),(3408717,7),(1311040,4),(325,4),(7341852,5)]) (A:=inpA 1609) (by decide +kernel) (bc (liftD (M:=5506389) (a:=1609) d5506389m1097m6 (by decide +kernel)) (bc (liftD (M:=3408717) (a:=1609) d3408717m585m6 (by decide +kernel)) (bc (liftD (M:=1311040) (a:=1609) d1311040m72m3 (by decide +kernel)) (bc (liftD (M:=325) (a:=1609) d325m65m3 (by decide +kernel)) (bc (liftD (M:=7341852) (a:=1609) d7341852m1545m4 (by decide +kernel)) ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d494143325m1625m9 : Deny 494143325 1625 9 :=
  cutD (w := 486539264) d494143325m1609m9 d7604061m1609m8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d903089525m3161m8 : Deny 903089525 3161 8 :=
  prove_submatAS (M:=903089525) (target:=567279716) (ngoal:=335809809) (m60:=0xffffffffffffffff) (guard:=32) (binit:=33) (K:=8) (lanes:=[(5506389,7)]) (A:=inpA 3161) (by decide +kernel) (bc (liftD (M:=5506389) (a:=3161) d5506389m1097m6 (by decide +kernel)) ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d221512525m601m7 : Deny 221512525 601 7 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d221512512m600m6 : Deny 221512512 600 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039401021m2649m8 : Deny 1039401021 2649 8 :=
  clashD (i := 2) (j := 4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d766771245m601m7 : Deny 766771245 601 7 :=
  clashD (i := 26) (j := 29) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d221511693m601m6 : Deny 221511693 601 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d766771245m2649m7 : Deny 766771245 2649 7 :=
  cutD (w := 545259552) d766771245m601m7 d221511693m601m6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039401021m3673m8 : Deny 1039401021 3673 8 :=
  cutD (w := 272629776) d1039401021m2649m8 d766771245m2649m7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d834931825m3145m7 : Deny 834931825 3145 7 :=
  clashD (i := 11) (j := 29) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d834931825m3161m7 : Deny 834931825 3161 7 :=
  cutD (w := 822083584) d834931825m3145m7 d12848241m3145m6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d698616425m2633m7 : Deny 698616425 2633 7 :=
  clashD (i := 9) (j := 27) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d698616425m2649m7 : Deny 698616425 2649 7 :=
  cutD (w := 687865856) d698616425m2633m7 d10750569m2633m6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d494141469m601m7 : Deny 494141469 601 7 :=
  clashD (i := 2) (j := 4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d494141469m1625m7 : Deny 494141469 1625 7 :=
  cutD (w := 272629776) d494141469m601m7 d221511693m601m6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1023414141m3153m7 : Deny 1023414141 3153 7 :=
  clashD (i := 26) (j := 27) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d889195893m3153m6 : Deny 889195893 3153 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1023414141m3665m7 : Deny 1023414141 3665 7 :=
  cutD (w := 134218248) d1023414141m3153m7 d889195893m3153m6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1022365500m3673m8 : Deny 1022365500 3673 8 :=
  smallD (by decide +kernel)
def z1039404925m3673m11L : List (ℕ × ℕ) := [(766774125,10),(494143325,10),(7604061,9),(971247225,10),(14945913,9),(903089525,9),(221512525,8),(766774080,8),(221512512,7),(5506389,7),(3408717,7),(1039401021,9),(834931825,8),(698616425,8),(766771245,8),(494141469,8),(1023414141,8),(1022365500,9)]
def z1039404925m3673m11W0 : W := ⟨61,1073741823,3717450440551992379755727875,1070593020,3717450440551992380823172092,285873023221760,0,285873023221760⟩
def z1039404925m3673m11W1 : W := ⟨15990784,1180591619617899675648,237916828195327512304366584000,959014306845038739456,237916828932764506376544387264,79228162514264337593543950336,0,79228162514264337593543950336⟩
def z1039404925m3673m11W2 : W := ⟨1023410176,1267650599047637780779291901952,951667312781310049217466336000,315983287152636983478709125120,315983288038946235395592684288,1170935903133110272,0,1170935903133110272⟩
def z1039404925m3673m11W3 : W := ⟨17039425,1207745227995010201288704,80544759545293168228040770625,1131006772648308673347584,80545813813610469835186177089,5070602400912917605986812821504,0,5070602400912917605986812821504⟩
def z1039404925m3673m11W4 : W := ⟨136315400,1236731113465765645725465600,168524419971690321215592997000,1072317201998176077965286400,169432323262220907725798104200,4722384497269228437504,0,4722384497269228437504⟩
def z1039404925m3673m11W5 : W := ⟨272630800,1151795604700004352,656749577830851987090178591250,555068654073413632,656749577830810328793625414162,19645045721945170438520833,0,19645045721945170438520833⟩
def z1039404925m3673m11W6 : W := ⟨545261600,1266412661368382720435681230848,39652804699221252050727764000,1226798580074357063491456598016,1226837303479552658597959729184,1237940040456597721711644736,0,1237940040456597721711644736⟩
def z1039404925m3673m11I_lit : List W := [z1039404925m3673m11W0,z1039404925m3673m11W1,z1039404925m3673m11W2,z1039404925m3673m11W3,z1039404925m3673m11W4,z1039404925m3673m11W5,z1039404925m3673m11W6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11I_eq : mkInpwA 1039404925 701497452 z1039404925m3673m11L (inpA 3673) = z1039404925m3673m11I_lit := by decide +kernel
def z1039404925m3673m11R_lit : List St := [⟨true, 0, 170066394811570176420219692910624, z1039404925m3673m11I_lit⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11R_eq : (((mkInpwA 1039404925 701497452 z1039404925m3673m11L (inpA 3673)).sublists.filter (okRoot 0xfffffffffffffffffffffffff 164834820905867543762872899340320 175217482964807092625737584617569 11)).map (fun l => (⟨true, 0, Nat.sub 175217482964807092625737584617569 (sumC l), l⟩ : St))) = z1039404925m3673m11R_lit := by rw [z1039404925m3673m11I_eq]; decide +kernel
abbrev z1039404925m3673m11F (k : ℕ) (s : St) : Bool := !noptF 1039404925 701497452 337907473 0xfffffffffffffffffffffffff 164834820905867543762872899340320 k s.rn s.ls s.pz s.ws
abbrev z1039404925m3673m11N : List St := z1039404925m3673m11R_lit.flatMap (kidsL 1039404925 0xfffffffffffffffffffffffff 164834820905867543762872899340320 10)
abbrev z1039404925m3673m11N_0 : List St := (z1039404925m3673m11N.take 1).flatMap (kidsL 1039404925 0xfffffffffffffffffffffffff 164834820905867543762872899340320 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_0_0 : (z1039404925m3673m11N_0.take 13).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_0_1 : (z1039404925m3673m11N_0.drop 13).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11All_0 : z1039404925m3673m11N_0.all (z1039404925m3673m11F 9) = true := all_first z1039404925m3673m11N_0 (z1039404925m3673m11F 9) 13 z1039404925m3673m11P_0_0 z1039404925m3673m11P_0_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P0 : (z1039404925m3673m11N.take 1).all (z1039404925m3673m11F 10) = true := expand_refute 1039404925 701497452 337907473 0xfffffffffffffffffffffffff 164834820905867543762872899340320 7 (z1039404925m3673m11N.take 1) (by decide +kernel) z1039404925m3673m11All_0
abbrev z1039404925m3673m11N_1 : List St := ((z1039404925m3673m11N.drop 1).take 1).flatMap (kidsL 1039404925 0xfffffffffffffffffffffffff 164834820905867543762872899340320 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_1_0 : (z1039404925m3673m11N_1.take 10).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_1_1 : ((z1039404925m3673m11N_1.drop 10).take 6).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_1_2 : (z1039404925m3673m11N_1.drop 16).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11All_1 : z1039404925m3673m11N_1.all (z1039404925m3673m11F 9) = true := all_first z1039404925m3673m11N_1 (z1039404925m3673m11F 9) 10 z1039404925m3673m11P_1_0 (all_next z1039404925m3673m11N_1 (z1039404925m3673m11F 9) 10 6 z1039404925m3673m11P_1_1 z1039404925m3673m11P_1_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P1 : ((z1039404925m3673m11N.drop 1).take 1).all (z1039404925m3673m11F 10) = true := expand_refute 1039404925 701497452 337907473 0xfffffffffffffffffffffffff 164834820905867543762872899340320 7 ((z1039404925m3673m11N.drop 1).take 1) (by decide +kernel) z1039404925m3673m11All_1
abbrev z1039404925m3673m11N_2 : List St := ((z1039404925m3673m11N.drop 2).take 1).flatMap (kidsL 1039404925 0xfffffffffffffffffffffffff 164834820905867543762872899340320 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_2_0 : (z1039404925m3673m11N_2.take 8).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_2_1 : ((z1039404925m3673m11N_2.drop 8).take 5).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_2_2 : ((z1039404925m3673m11N_2.drop 13).take 8).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_2_3 : (z1039404925m3673m11N_2.drop 21).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11All_2 : z1039404925m3673m11N_2.all (z1039404925m3673m11F 9) = true := all_first z1039404925m3673m11N_2 (z1039404925m3673m11F 9) 8 z1039404925m3673m11P_2_0 (all_next z1039404925m3673m11N_2 (z1039404925m3673m11F 9) 8 5 z1039404925m3673m11P_2_1 (all_next z1039404925m3673m11N_2 (z1039404925m3673m11F 9) 13 8 z1039404925m3673m11P_2_2 z1039404925m3673m11P_2_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P2 : ((z1039404925m3673m11N.drop 2).take 1).all (z1039404925m3673m11F 10) = true := expand_refute 1039404925 701497452 337907473 0xfffffffffffffffffffffffff 164834820905867543762872899340320 7 ((z1039404925m3673m11N.drop 2).take 1) (by decide +kernel) z1039404925m3673m11All_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P3 : ((z1039404925m3673m11N.drop 3).take 1).all (z1039404925m3673m11F 10) = true := by decide +kernel
abbrev z1039404925m3673m11N_4 : List St := ((z1039404925m3673m11N.drop 4).take 1).flatMap (kidsL 1039404925 0xfffffffffffffffffffffffff 164834820905867543762872899340320 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_4_0 : (z1039404925m3673m11N_4.take 9).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_4_1 : ((z1039404925m3673m11N_4.drop 9).take 6).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_4_2 : (z1039404925m3673m11N_4.drop 15).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11All_4 : z1039404925m3673m11N_4.all (z1039404925m3673m11F 9) = true := all_first z1039404925m3673m11N_4 (z1039404925m3673m11F 9) 9 z1039404925m3673m11P_4_0 (all_next z1039404925m3673m11N_4 (z1039404925m3673m11F 9) 9 6 z1039404925m3673m11P_4_1 z1039404925m3673m11P_4_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P4 : ((z1039404925m3673m11N.drop 4).take 1).all (z1039404925m3673m11F 10) = true := expand_refute 1039404925 701497452 337907473 0xfffffffffffffffffffffffff 164834820905867543762872899340320 7 ((z1039404925m3673m11N.drop 4).take 1) (by decide +kernel) z1039404925m3673m11All_4
abbrev z1039404925m3673m11N_5 : List St := ((z1039404925m3673m11N.drop 5).take 1).flatMap (kidsL 1039404925 0xfffffffffffffffffffffffff 164834820905867543762872899340320 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_5_0 : (z1039404925m3673m11N_5.take 5).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_5_1 : ((z1039404925m3673m11N_5.drop 5).take 6).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_5_2 : (z1039404925m3673m11N_5.drop 11).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11All_5 : z1039404925m3673m11N_5.all (z1039404925m3673m11F 9) = true := all_first z1039404925m3673m11N_5 (z1039404925m3673m11F 9) 5 z1039404925m3673m11P_5_0 (all_next z1039404925m3673m11N_5 (z1039404925m3673m11F 9) 5 6 z1039404925m3673m11P_5_1 z1039404925m3673m11P_5_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P5 : ((z1039404925m3673m11N.drop 5).take 1).all (z1039404925m3673m11F 10) = true := expand_refute 1039404925 701497452 337907473 0xfffffffffffffffffffffffff 164834820905867543762872899340320 7 ((z1039404925m3673m11N.drop 5).take 1) (by decide +kernel) z1039404925m3673m11All_5
abbrev z1039404925m3673m11N_6 : List St := ((z1039404925m3673m11N.drop 6).take 1).flatMap (kidsL 1039404925 0xfffffffffffffffffffffffff 164834820905867543762872899340320 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_6_0 : (z1039404925m3673m11N_6.take 15).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_6_1 : (z1039404925m3673m11N_6.drop 15).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11All_6 : z1039404925m3673m11N_6.all (z1039404925m3673m11F 9) = true := all_first z1039404925m3673m11N_6 (z1039404925m3673m11F 9) 15 z1039404925m3673m11P_6_0 z1039404925m3673m11P_6_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P6 : ((z1039404925m3673m11N.drop 6).take 1).all (z1039404925m3673m11F 10) = true := expand_refute 1039404925 701497452 337907473 0xfffffffffffffffffffffffff 164834820905867543762872899340320 7 ((z1039404925m3673m11N.drop 6).take 1) (by decide +kernel) z1039404925m3673m11All_6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P7 : ((z1039404925m3673m11N.drop 7).take 1).all (z1039404925m3673m11F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P8 : ((z1039404925m3673m11N.drop 8).take 1).all (z1039404925m3673m11F 10) = true := by decide +kernel
abbrev z1039404925m3673m11N_9 : List St := ((z1039404925m3673m11N.drop 9).take 1).flatMap (kidsL 1039404925 0xfffffffffffffffffffffffff 164834820905867543762872899340320 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_9_0 : (z1039404925m3673m11N_9.take 15).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_9_1 : ((z1039404925m3673m11N_9.drop 15).take 7).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_9_2 : (z1039404925m3673m11N_9.drop 22).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11All_9 : z1039404925m3673m11N_9.all (z1039404925m3673m11F 9) = true := all_first z1039404925m3673m11N_9 (z1039404925m3673m11F 9) 15 z1039404925m3673m11P_9_0 (all_next z1039404925m3673m11N_9 (z1039404925m3673m11F 9) 15 7 z1039404925m3673m11P_9_1 z1039404925m3673m11P_9_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P9 : ((z1039404925m3673m11N.drop 9).take 1).all (z1039404925m3673m11F 10) = true := expand_refute 1039404925 701497452 337907473 0xfffffffffffffffffffffffff 164834820905867543762872899340320 7 ((z1039404925m3673m11N.drop 9).take 1) (by decide +kernel) z1039404925m3673m11All_9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P10 : ((z1039404925m3673m11N.drop 10).take 1).all (z1039404925m3673m11F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P11 : ((z1039404925m3673m11N.drop 11).take 1).all (z1039404925m3673m11F 10) = true := by decide +kernel
abbrev z1039404925m3673m11N_12 : List St := ((z1039404925m3673m11N.drop 12).take 1).flatMap (kidsL 1039404925 0xfffffffffffffffffffffffff 164834820905867543762872899340320 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_12_0 : (z1039404925m3673m11N_12.take 13).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_12_1 : (z1039404925m3673m11N_12.drop 13).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11All_12 : z1039404925m3673m11N_12.all (z1039404925m3673m11F 9) = true := all_first z1039404925m3673m11N_12 (z1039404925m3673m11F 9) 13 z1039404925m3673m11P_12_0 z1039404925m3673m11P_12_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P12 : ((z1039404925m3673m11N.drop 12).take 1).all (z1039404925m3673m11F 10) = true := expand_refute 1039404925 701497452 337907473 0xfffffffffffffffffffffffff 164834820905867543762872899340320 7 ((z1039404925m3673m11N.drop 12).take 1) (by decide +kernel) z1039404925m3673m11All_12
abbrev z1039404925m3673m11N_13 : List St := ((z1039404925m3673m11N.drop 13).take 1).flatMap (kidsL 1039404925 0xfffffffffffffffffffffffff 164834820905867543762872899340320 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_13_0 : (z1039404925m3673m11N_13.take 9).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_13_1 : (z1039404925m3673m11N_13.drop 9).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11All_13 : z1039404925m3673m11N_13.all (z1039404925m3673m11F 9) = true := all_first z1039404925m3673m11N_13 (z1039404925m3673m11F 9) 9 z1039404925m3673m11P_13_0 z1039404925m3673m11P_13_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P13 : ((z1039404925m3673m11N.drop 13).take 1).all (z1039404925m3673m11F 10) = true := expand_refute 1039404925 701497452 337907473 0xfffffffffffffffffffffffff 164834820905867543762872899340320 7 ((z1039404925m3673m11N.drop 13).take 1) (by decide +kernel) z1039404925m3673m11All_13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P14 : ((z1039404925m3673m11N.drop 14).take 2).all (z1039404925m3673m11F 10) = true := by decide +kernel
abbrev z1039404925m3673m11N_16 : List St := ((z1039404925m3673m11N.drop 16).take 1).flatMap (kidsL 1039404925 0xfffffffffffffffffffffffff 164834820905867543762872899340320 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_16_0 : (z1039404925m3673m11N_16.take 6).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_16_1 : ((z1039404925m3673m11N_16.drop 6).take 6).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_16_2 : (z1039404925m3673m11N_16.drop 12).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11All_16 : z1039404925m3673m11N_16.all (z1039404925m3673m11F 9) = true := all_first z1039404925m3673m11N_16 (z1039404925m3673m11F 9) 6 z1039404925m3673m11P_16_0 (all_next z1039404925m3673m11N_16 (z1039404925m3673m11F 9) 6 6 z1039404925m3673m11P_16_1 z1039404925m3673m11P_16_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P15 : ((z1039404925m3673m11N.drop 16).take 1).all (z1039404925m3673m11F 10) = true := expand_refute 1039404925 701497452 337907473 0xfffffffffffffffffffffffff 164834820905867543762872899340320 7 ((z1039404925m3673m11N.drop 16).take 1) (by decide +kernel) z1039404925m3673m11All_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P16 : ((z1039404925m3673m11N.drop 17).take 1).all (z1039404925m3673m11F 10) = true := by decide +kernel
abbrev z1039404925m3673m11N_18 : List St := ((z1039404925m3673m11N.drop 18).take 1).flatMap (kidsL 1039404925 0xfffffffffffffffffffffffff 164834820905867543762872899340320 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_18_0 : (z1039404925m3673m11N_18.take 15).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P_18_1 : (z1039404925m3673m11N_18.drop 15).all (z1039404925m3673m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11All_18 : z1039404925m3673m11N_18.all (z1039404925m3673m11F 9) = true := all_first z1039404925m3673m11N_18 (z1039404925m3673m11F 9) 15 z1039404925m3673m11P_18_0 z1039404925m3673m11P_18_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P17 : ((z1039404925m3673m11N.drop 18).take 1).all (z1039404925m3673m11F 10) = true := expand_refute 1039404925 701497452 337907473 0xfffffffffffffffffffffffff 164834820905867543762872899340320 7 ((z1039404925m3673m11N.drop 18).take 1) (by decide +kernel) z1039404925m3673m11All_18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P18 : ((z1039404925m3673m11N.drop 19).take 1).all (z1039404925m3673m11F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P19 : ((z1039404925m3673m11N.drop 20).take 1).all (z1039404925m3673m11F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11P20 : (z1039404925m3673m11N.drop 21).all (z1039404925m3673m11F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11All : z1039404925m3673m11N.all (z1039404925m3673m11F 10) = true := all_first z1039404925m3673m11N (z1039404925m3673m11F 10) 1 z1039404925m3673m11P0 (all_next z1039404925m3673m11N (z1039404925m3673m11F 10) 1 1 z1039404925m3673m11P1 (all_next z1039404925m3673m11N (z1039404925m3673m11F 10) 2 1 z1039404925m3673m11P2 (all_next z1039404925m3673m11N (z1039404925m3673m11F 10) 3 1 z1039404925m3673m11P3 (all_next z1039404925m3673m11N (z1039404925m3673m11F 10) 4 1 z1039404925m3673m11P4 (all_next z1039404925m3673m11N (z1039404925m3673m11F 10) 5 1 z1039404925m3673m11P5 (all_next z1039404925m3673m11N (z1039404925m3673m11F 10) 6 1 z1039404925m3673m11P6 (all_next z1039404925m3673m11N (z1039404925m3673m11F 10) 7 1 z1039404925m3673m11P7 (all_next z1039404925m3673m11N (z1039404925m3673m11F 10) 8 1 z1039404925m3673m11P8 (all_next z1039404925m3673m11N (z1039404925m3673m11F 10) 9 1 z1039404925m3673m11P9 (all_next z1039404925m3673m11N (z1039404925m3673m11F 10) 10 1 z1039404925m3673m11P10 (all_next z1039404925m3673m11N (z1039404925m3673m11F 10) 11 1 z1039404925m3673m11P11 (all_next z1039404925m3673m11N (z1039404925m3673m11F 10) 12 1 z1039404925m3673m11P12 (all_next z1039404925m3673m11N (z1039404925m3673m11F 10) 13 1 z1039404925m3673m11P13 (all_next z1039404925m3673m11N (z1039404925m3673m11F 10) 14 2 z1039404925m3673m11P14 (all_next z1039404925m3673m11N (z1039404925m3673m11F 10) 16 1 z1039404925m3673m11P15 (all_next z1039404925m3673m11N (z1039404925m3673m11F 10) 17 1 z1039404925m3673m11P16 (all_next z1039404925m3673m11N (z1039404925m3673m11F 10) 18 1 z1039404925m3673m11P17 (all_next z1039404925m3673m11N (z1039404925m3673m11F 10) 19 1 z1039404925m3673m11P18 (all_next z1039404925m3673m11N (z1039404925m3673m11F 10) 20 1 z1039404925m3673m11P19 z1039404925m3673m11P20)))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11Done_lit : z1039404925m3673m11R_lit.all (z1039404925m3673m11F 11) = true := expand_refute 1039404925 701497452 337907473 0xfffffffffffffffffffffffff 164834820905867543762872899340320 8 z1039404925m3673m11R_lit (by decide +kernel) z1039404925m3673m11All
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039404925m3673m11Done : (((mkInpwA 1039404925 701497452 z1039404925m3673m11L (inpA 3673)).sublists.filter (okRoot 0xfffffffffffffffffffffffff 164834820905867543762872899340320 175217482964807092625737584617569 11)).map (fun l => (⟨true, 0, Nat.sub 175217482964807092625737584617569 (sumC l), l⟩ : St))).all (z1039404925m3673m11F 11) = true := all_of_eq z1039404925m3673m11R_eq z1039404925m3673m11Done_lit
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d1039404925m3673m11 : Deny 1039404925 3673 11 := prove_submatAS (M:=1039404925) (target:=701497452) (ngoal:=337907473) (m60:=0xfffffffffffffffffffffffff) (guard:=164834820905867543762872899340320) (binit:=175217482964807092625737584617569) (K:=11) (lanes:=z1039404925m3673m11L) (A:=inpA 3673) (by decide +kernel) (bc (liftD (M:=766774125) (a:=3673) d766774125m2649m9 (by decide +kernel)) (bc (liftD (M:=494143325) (a:=3673) d494143325m1625m9 (by decide +kernel)) (bc (liftD (M:=7604061) (a:=3673) d7604061m1609m8 (by decide +kernel)) (bc d971247225m3673m9 (bc (liftD (M:=14945913) (a:=3673) d14945913m3657m8 (by decide +kernel)) (bc (liftD (M:=903089525) (a:=3673) d903089525m3161m8 (by decide +kernel)) (bc (liftD (M:=221512525) (a:=3673) d221512525m601m7 (by decide +kernel)) (bc (liftD (M:=766774080) (a:=3673) d766774080m2648m7 (by decide +kernel)) (bc (liftD (M:=221512512) (a:=3673) d221512512m600m6 (by decide +kernel)) (bc (liftD (M:=5506389) (a:=3673) d5506389m1097m6 (by decide +kernel)) (bc (liftD (M:=3408717) (a:=3673) d3408717m585m6 (by decide +kernel)) (bc d1039401021m3673m8 (bc (liftD (M:=834931825) (a:=3673) d834931825m3161m7 (by decide +kernel)) (bc (liftD (M:=698616425) (a:=3673) d698616425m2649m7 (by decide +kernel)) (bc (liftD (M:=766771245) (a:=3673) d766771245m2649m7 (by decide +kernel)) (bc (liftD (M:=494141469) (a:=3673) d494141469m1625m7 (by decide +kernel)) (bc (liftD (M:=1023414141) (a:=3673) d1023414141m3665m7 (by decide +kernel)) (bc d1022365500m3673m8 ball_nil)))))))))))))))))) z1039404925m3673m11Done
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039654781m3677m12 : Deny 1039654781 3677 12 :=
  cutD (w := 249856) d1039654781m3673m12 d1039404925m3673m11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039654781m3417m12 : Deny 1039654781 3417 12 :=
  clashD (i := 10) (j := 16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039404925m1369m11 : Deny 1039404925 1369 11 :=
  clashD (i := 21) (j := 23) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d425985625m1097m8 : Deny 425985625 1097 8 :=
  clashD (i := 9) (j := 27) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d585m65m3 : Deny 585 65 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6291480m1033m3 : Deny 6291480 1033 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6555225m1097m7 : Deny 6555225 1097 7 :=
  prove_submatAS (M:=6555225) (target:=4194376) (ngoal:=2360849) (m60:=0x3ffff) (guard:=133152) (binit:=145635) (K:=7) (lanes:=[(585,4),(4457536,4),(6291480,4)]) (A:=inpA 1097) (by decide +kernel) (bc (liftD (M:=585) (a:=1097) d585m65m3 (by decide +kernel)) (bc (liftD (M:=4457536) (a:=1097) d4457536m1096m3 (by decide +kernel)) (bc (liftD (M:=6291480) (a:=1097) d6291480m1033m3 (by decide +kernel)) ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d425985625m1113m8 : Deny 425985625 1113 8 :=
  cutD (w := 419430400) d425985625m1097m8 d6555225m1097m7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3408717m329m6 : Deny 3408717 329 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d221512512m344m5 : Deny 221512512 344 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d221512525m345m8 : Deny 221512525 345 8 :=
  prove_submatAS (M:=221512525) (target:=152043596) (ngoal:=69468929) (m60:=0xfffffffff) (guard:=133152) (binit:=149665) (K:=8) (lanes:=[(3408717,7),(221512512,6),(585,4)]) (A:=inpA 345) (by decide +kernel) (bc (liftD (M:=3408717) (a:=345) d3408717m329m6 (by decide +kernel)) (bc (liftD (M:=221512512) (a:=345) d221512512m344m5 (by decide +kernel)) (bc (liftD (M:=585) (a:=345) d585m65m3 (by decide +kernel)) ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7604061m1097m8 : Deny 7604061 1097 8 :=
  clashD (i := 20) (j := 21) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7604061m1353m8 : Deny 7604061 1353 8 :=
  cutD (w := 1048836) d7604061m1097m8 d6555225m1097m7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d477103900m1305m7 : Deny 477103900 1305 7 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d486541149m1361m6 : Deny 486541149 1361 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d425985600m1112m5 : Deny 425985600 1112 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d494143325m1369m10 : Deny 494143325 1369 10 :=
  prove_submatAS (M:=494143325) (target:=156237900) (ngoal:=337905425) (m60:=0x7fffffffffffffff) (guard:=34905131040) (binit:=39250958433) (K:=10) (lanes:=[(425985625,9),(221512525,9),(7604061,9),(477103900,8),(486541149,7),(425985600,6)]) (A:=inpA 1369) (by decide +kernel) (bc (liftD (M:=425985625) (a:=1369) d425985625m1113m8 (by decide +kernel)) (bc (liftD (M:=221512525) (a:=1369) d221512525m345m8 (by decide +kernel)) (bc (liftD (M:=7604061) (a:=1369) d7604061m1353m8 (by decide +kernel)) (bc (liftD (M:=477103900) (a:=1369) d477103900m1305m7 (by decide +kernel)) (bc (liftD (M:=486541149) (a:=1369) d486541149m1361m6 (by decide +kernel)) (bc (liftD (M:=425985600) (a:=1369) d425985600m1112m5 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039404925m3417m11 : Deny 1039404925 3417 11 :=
  cutD (w := 545261600) d1039404925m1369m11 d494143325m1369m10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039654781m3421m12 : Deny 1039654781 3421 12 :=
  cutD (w := 249856) d1039654781m3417m12 d1039404925m3417m11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039654781m2905m12 : Deny 1039654781 2905 12 :=
  clashD (i := 10) (j := 16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039404925m857m11 : Deny 1039404925 857 11 :=
  clashD (i := 4) (j := 5) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d486541149m849m6 : Deny 486541149 849 6 :=
  smallD (by decide +kernel)
theorem d494143325m857m10 : Deny 494143325 857 10 := symm_col14 d255591375m857m10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039404925m2905m11 : Deny 1039404925 2905 11 :=
  cutD (w := 545261600) d1039404925m857m11 d494143325m857m10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039654781m2909m12 : Deny 1039654781 2909 12 :=
  cutD (w := 249856) d1039654781m2905m12 d1039404925m2905m11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039654781m1629m12 : Deny 1039654781 1629 12 :=
  clashD (i := 26) (j := 29) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d835132529m1113m9 : Deny 835132529 1113 9 :=
  clashD (i := 10) (j := 16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12848241m1097m6 : Deny 12848241 1097 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d553650273m81m4 : Deny 553650273 81 4 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8652864m72m3 : Deny 8652864 72 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d834931825m1113m8 : Deny 834931825 1113 8 :=
  prove_submatAS (M:=834931825) (target:=566231136) (ngoal:=268700689) (m60:=0xfffffffff) (guard:=133152) (binit:=149729) (K:=8) (lanes:=[(12848241,7),(553650273,5),(8652864,4)]) (A:=inpA 1113) (by decide +kernel) (bc (liftD (M:=12848241) (a:=1113) d12848241m1097m6 (by decide +kernel)) (bc (liftD (M:=553650273) (a:=1113) d553650273m81m4 (by decide +kernel)) (bc (liftD (M:=8652864) (a:=1113) d8652864m72m3 (by decide +kernel)) ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d835132529m1117m9 : Deny 835132529 1117 9 :=
  cutD (w := 200704) d835132529m1113m9 d834931825m1113m8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d971247225m1609m9 : Deny 971247225 1609 9 :=
  clashD (i := 9) (j := 27) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10750569m585m6 : Deny 10750569 585 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2145m65m3 : Deny 2145 65 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14683704m1545m4 : Deny 14683704 1545 4 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14945913m1609m8 : Deny 14945913 1609 8 :=
  prove_submatAS (M:=14945913) (target:=12583016) (ngoal:=2362897) (m60:=0x7ffffffff) (guard:=545392672) (binit:=596789345) (K:=8) (lanes:=[(12848241,7),(10750569,7),(8652864,4),(2145,4),(14683704,5)]) (A:=inpA 1609) (by decide +kernel) (bc (liftD (M:=12848241) (a:=1609) d12848241m1097m6 (by decide +kernel)) (bc (liftD (M:=10750569) (a:=1609) d10750569m585m6 (by decide +kernel)) (bc (liftD (M:=8652864) (a:=1609) d8652864m72m3 (by decide +kernel)) (bc (liftD (M:=2145) (a:=1609) d2145m65m3 (by decide +kernel)) (bc (liftD (M:=14683704) (a:=1609) d14683704m1545m4 (by decide +kernel)) ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d971247225m1625m9 : Deny 971247225 1625 9 :=
  cutD (w := 956301312) d971247225m1609m9 d14945913m1609m8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15179385m1609m9 : Deny 15179385 1609 9 :=
  clashD (i := 10) (j := 16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15179385m1613m9 : Deny 15179385 1613 9 :=
  cutD (w := 233472) d15179385m1609m9 d14945913m1609m8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d971480640m1116m8 : Deny 971480640 1116 8 :=
  clashD (i := 21) (j := 23) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d835132480m1116m7 : Deny 835132480 1116 7 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d971480640m1628m8 : Deny 971480640 1628 8 :=
  cutD (w := 136348160) d971480640m1116m8 d835132480m1116m7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d698616425m601m7 : Deny 698616425 601 7 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d822287473m1109m7 : Deny 822287473 1109 7 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13048945m1101m7 : Deny 13048945 1101 7 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d203889m1093m6 : Deny 203889 1093 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15175737m1101m7 : Deny 15175737 1101 7 :=
  clashD (i := 21) (j := 23) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15175737m1613m7 : Deny 15175737 1613 7 :=
  cutD (w := 2129928) d15175737m1101m7 d13045809m1101m6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d954437176m1629m8 : Deny 954437176 1629 8 :=
  smallD (by decide +kernel)
def z971480697m1629m11L : List (ℕ × ℕ) := [(835132529,10),(971247225,10),(15179385,10),(834931825,9),(14945913,9),(971477049,10),(835129393,9),(971480640,9),(835132480,8),(698616425,8),(822287473,8),(13048945,8),(12848241,7),(10750569,7),(203889,7),(15175737,8),(954437176,9),(822284337,7)]
def z971480697m1629m11W0 : W := ⟨57,1048575,3717450440551992379755727875,1045500,3717450440551992379756770300,285873023221760,0,285873023221760⟩
def z971480697m1629m11W1 : W := ⟨233472,1125898833100800,118958414097663756152183292000,1020242637619200,118958414097664670738625429600,306953839400925465411648,0,306953839400925465411648⟩
def z971480697m1629m11W2 : W := ⟨14942208,1180590494817504460800,475833656390655024608733168000,737436291484247654400,475833656684937112759724016000,5070621743727184361558214967296,0,5070621743727184361558214967296⟩
def z971480697m1629m11W3 : W := ⟨956301312,1267650599047637780779291901952,634444875187540032811644224000,633205724450970582578903384064,633205725041843417190159090176,1257589880007577163488301056,0,1257589880007577163488301056⟩
def z971480697m1629m11W4 : W := ⟨17043521,1207745227995011273981952,159850368943735672329496298625,1055448908922326567878656,159851272096325521971358073985,79228162514264337593543950336,0,79228162514264337593543950336⟩
def z971480697m1629m11W5 : W := ⟨136348168,1236731113465765645724419071,361831842880393924962890846500,883724774138293926710215387,362362561315204747170586858203,5070621748523338102266394836993,0,5070621748523338102266394836993⟩
def z971480697m1629m11W6 : W := ⟨272696336,1152920405095219200,646836376656046674077496650250,564626708653670400,646836376656023007089708771850,302231472918055803158528,0,302231472918055803158528⟩
def z971480697m1629m11I_lit : List W := [z971480697m1629m11W0,z971480697m1629m11W1,z971480697m1629m11W2,z971480697m1629m11W3,z971480697m1629m11W4,z971480697m1629m11W5,z971480697m1629m11W6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11I_eq : mkInpwA 971480697 700518504 z971480697m1629m11L (inpA 1629) = z971480697m1629m11I_lit := by decide +kernel
def z971480697m1629m11R_lit : List St := [⟨true, 0, 175057749400128107491724372346912, z971480697m1629m11I_lit⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11R_eq : (((mkInpwA 971480697 700518504 z971480697m1629m11L (inpA 1629)).sublists.filter (okRoot 0xfffffffffffffffffffffffff 164834820905867543762872899340320 185279479253958214475160306194529 11)).map (fun l => (⟨true, 0, Nat.sub 185279479253958214475160306194529 (sumC l), l⟩ : St))) = z971480697m1629m11R_lit := by rw [z971480697m1629m11I_eq]; decide +kernel
abbrev z971480697m1629m11F (k : ℕ) (s : St) : Bool := !noptF 971480697 700518504 270962193 0xfffffffffffffffffffffffff 164834820905867543762872899340320 k s.rn s.ls s.pz s.ws
abbrev z971480697m1629m11N : List St := z971480697m1629m11R_lit.flatMap (kidsL 971480697 0xfffffffffffffffffffffffff 164834820905867543762872899340320 10)
abbrev z971480697m1629m11N_0 : List St := (z971480697m1629m11N.take 1).flatMap (kidsL 971480697 0xfffffffffffffffffffffffff 164834820905867543762872899340320 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_0_0 : (z971480697m1629m11N_0.take 9).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_0_1 : ((z971480697m1629m11N_0.drop 9).take 4).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_0_2 : (z971480697m1629m11N_0.drop 13).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11All_0 : z971480697m1629m11N_0.all (z971480697m1629m11F 9) = true := all_first z971480697m1629m11N_0 (z971480697m1629m11F 9) 9 z971480697m1629m11P_0_0 (all_next z971480697m1629m11N_0 (z971480697m1629m11F 9) 9 4 z971480697m1629m11P_0_1 z971480697m1629m11P_0_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P0 : (z971480697m1629m11N.take 1).all (z971480697m1629m11F 10) = true := expand_refute 971480697 700518504 270962193 0xfffffffffffffffffffffffff 164834820905867543762872899340320 7 (z971480697m1629m11N.take 1) (by decide +kernel) z971480697m1629m11All_0
abbrev z971480697m1629m11N_1 : List St := ((z971480697m1629m11N.drop 1).take 1).flatMap (kidsL 971480697 0xfffffffffffffffffffffffff 164834820905867543762872899340320 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_1_0 : (z971480697m1629m11N_1.take 8).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_1_1 : (z971480697m1629m11N_1.drop 8).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11All_1 : z971480697m1629m11N_1.all (z971480697m1629m11F 9) = true := all_first z971480697m1629m11N_1 (z971480697m1629m11F 9) 8 z971480697m1629m11P_1_0 z971480697m1629m11P_1_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P1 : ((z971480697m1629m11N.drop 1).take 1).all (z971480697m1629m11F 10) = true := expand_refute 971480697 700518504 270962193 0xfffffffffffffffffffffffff 164834820905867543762872899340320 7 ((z971480697m1629m11N.drop 1).take 1) (by decide +kernel) z971480697m1629m11All_1
abbrev z971480697m1629m11N_2 : List St := ((z971480697m1629m11N.drop 2).take 1).flatMap (kidsL 971480697 0xfffffffffffffffffffffffff 164834820905867543762872899340320 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_2_0 : (z971480697m1629m11N_2.take 8).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_2_1 : ((z971480697m1629m11N_2.drop 8).take 9).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_2_2 : (z971480697m1629m11N_2.drop 17).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11All_2 : z971480697m1629m11N_2.all (z971480697m1629m11F 9) = true := all_first z971480697m1629m11N_2 (z971480697m1629m11F 9) 8 z971480697m1629m11P_2_0 (all_next z971480697m1629m11N_2 (z971480697m1629m11F 9) 8 9 z971480697m1629m11P_2_1 z971480697m1629m11P_2_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P2 : ((z971480697m1629m11N.drop 2).take 1).all (z971480697m1629m11F 10) = true := expand_refute 971480697 700518504 270962193 0xfffffffffffffffffffffffff 164834820905867543762872899340320 7 ((z971480697m1629m11N.drop 2).take 1) (by decide +kernel) z971480697m1629m11All_2
abbrev z971480697m1629m11N_3 : List St := ((z971480697m1629m11N.drop 3).take 1).flatMap (kidsL 971480697 0xfffffffffffffffffffffffff 164834820905867543762872899340320 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_3_0 : (z971480697m1629m11N_3.take 10).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_3_1 : ((z971480697m1629m11N_3.drop 10).take 6).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_3_2 : (z971480697m1629m11N_3.drop 16).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11All_3 : z971480697m1629m11N_3.all (z971480697m1629m11F 9) = true := all_first z971480697m1629m11N_3 (z971480697m1629m11F 9) 10 z971480697m1629m11P_3_0 (all_next z971480697m1629m11N_3 (z971480697m1629m11F 9) 10 6 z971480697m1629m11P_3_1 z971480697m1629m11P_3_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P3 : ((z971480697m1629m11N.drop 3).take 1).all (z971480697m1629m11F 10) = true := expand_refute 971480697 700518504 270962193 0xfffffffffffffffffffffffff 164834820905867543762872899340320 7 ((z971480697m1629m11N.drop 3).take 1) (by decide +kernel) z971480697m1629m11All_3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P4 : ((z971480697m1629m11N.drop 4).take 1).all (z971480697m1629m11F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P5 : ((z971480697m1629m11N.drop 5).take 1).all (z971480697m1629m11F 10) = true := by decide +kernel
abbrev z971480697m1629m11N_6 : List St := ((z971480697m1629m11N.drop 6).take 1).flatMap (kidsL 971480697 0xfffffffffffffffffffffffff 164834820905867543762872899340320 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_6_0 : (z971480697m1629m11N_6.take 11).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_6_1 : (z971480697m1629m11N_6.drop 11).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11All_6 : z971480697m1629m11N_6.all (z971480697m1629m11F 9) = true := all_first z971480697m1629m11N_6 (z971480697m1629m11F 9) 11 z971480697m1629m11P_6_0 z971480697m1629m11P_6_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P6 : ((z971480697m1629m11N.drop 6).take 1).all (z971480697m1629m11F 10) = true := expand_refute 971480697 700518504 270962193 0xfffffffffffffffffffffffff 164834820905867543762872899340320 7 ((z971480697m1629m11N.drop 6).take 1) (by decide +kernel) z971480697m1629m11All_6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P7 : ((z971480697m1629m11N.drop 7).take 1).all (z971480697m1629m11F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P8 : ((z971480697m1629m11N.drop 8).take 1).all (z971480697m1629m11F 10) = true := by decide +kernel
abbrev z971480697m1629m11N_9 : List St := ((z971480697m1629m11N.drop 9).take 1).flatMap (kidsL 971480697 0xfffffffffffffffffffffffff 164834820905867543762872899340320 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_9_0 : (z971480697m1629m11N_9.take 9).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_9_1 : ((z971480697m1629m11N_9.drop 9).take 4).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_9_2 : ((z971480697m1629m11N_9.drop 13).take 6).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_9_3 : (z971480697m1629m11N_9.drop 19).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11All_9 : z971480697m1629m11N_9.all (z971480697m1629m11F 9) = true := all_first z971480697m1629m11N_9 (z971480697m1629m11F 9) 9 z971480697m1629m11P_9_0 (all_next z971480697m1629m11N_9 (z971480697m1629m11F 9) 9 4 z971480697m1629m11P_9_1 (all_next z971480697m1629m11N_9 (z971480697m1629m11F 9) 13 6 z971480697m1629m11P_9_2 z971480697m1629m11P_9_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P9 : ((z971480697m1629m11N.drop 9).take 1).all (z971480697m1629m11F 10) = true := expand_refute 971480697 700518504 270962193 0xfffffffffffffffffffffffff 164834820905867543762872899340320 7 ((z971480697m1629m11N.drop 9).take 1) (by decide +kernel) z971480697m1629m11All_9
abbrev z971480697m1629m11N_10 : List St := ((z971480697m1629m11N.drop 10).take 1).flatMap (kidsL 971480697 0xfffffffffffffffffffffffff 164834820905867543762872899340320 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_10_0 : (z971480697m1629m11N_10.take 8).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_10_1 : ((z971480697m1629m11N_10.drop 8).take 6).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_10_2 : (z971480697m1629m11N_10.drop 14).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11All_10 : z971480697m1629m11N_10.all (z971480697m1629m11F 9) = true := all_first z971480697m1629m11N_10 (z971480697m1629m11F 9) 8 z971480697m1629m11P_10_0 (all_next z971480697m1629m11N_10 (z971480697m1629m11F 9) 8 6 z971480697m1629m11P_10_1 z971480697m1629m11P_10_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P10 : ((z971480697m1629m11N.drop 10).take 1).all (z971480697m1629m11F 10) = true := expand_refute 971480697 700518504 270962193 0xfffffffffffffffffffffffff 164834820905867543762872899340320 7 ((z971480697m1629m11N.drop 10).take 1) (by decide +kernel) z971480697m1629m11All_10
abbrev z971480697m1629m11N_11 : List St := ((z971480697m1629m11N.drop 11).take 1).flatMap (kidsL 971480697 0xfffffffffffffffffffffffff 164834820905867543762872899340320 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_11_0 : (z971480697m1629m11N_11.take 3).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_11_1 : ((z971480697m1629m11N_11.drop 3).take 7).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_11_2 : (z971480697m1629m11N_11.drop 10).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11All_11 : z971480697m1629m11N_11.all (z971480697m1629m11F 9) = true := all_first z971480697m1629m11N_11 (z971480697m1629m11F 9) 3 z971480697m1629m11P_11_0 (all_next z971480697m1629m11N_11 (z971480697m1629m11F 9) 3 7 z971480697m1629m11P_11_1 z971480697m1629m11P_11_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P11 : ((z971480697m1629m11N.drop 11).take 1).all (z971480697m1629m11F 10) = true := expand_refute 971480697 700518504 270962193 0xfffffffffffffffffffffffff 164834820905867543762872899340320 7 ((z971480697m1629m11N.drop 11).take 1) (by decide +kernel) z971480697m1629m11All_11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P12 : ((z971480697m1629m11N.drop 12).take 1).all (z971480697m1629m11F 10) = true := by decide +kernel
abbrev z971480697m1629m11N_13 : List St := ((z971480697m1629m11N.drop 13).take 1).flatMap (kidsL 971480697 0xfffffffffffffffffffffffff 164834820905867543762872899340320 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_13_0 : (z971480697m1629m11N_13.take 17).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_13_1 : (z971480697m1629m11N_13.drop 17).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11All_13 : z971480697m1629m11N_13.all (z971480697m1629m11F 9) = true := all_first z971480697m1629m11N_13 (z971480697m1629m11F 9) 17 z971480697m1629m11P_13_0 z971480697m1629m11P_13_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P13 : ((z971480697m1629m11N.drop 13).take 1).all (z971480697m1629m11F 10) = true := expand_refute 971480697 700518504 270962193 0xfffffffffffffffffffffffff 164834820905867543762872899340320 7 ((z971480697m1629m11N.drop 13).take 1) (by decide +kernel) z971480697m1629m11All_13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P14 : ((z971480697m1629m11N.drop 14).take 2).all (z971480697m1629m11F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P15 : ((z971480697m1629m11N.drop 16).take 3).all (z971480697m1629m11F 10) = true := by decide +kernel
abbrev z971480697m1629m11N_19 : List St := ((z971480697m1629m11N.drop 19).take 1).flatMap (kidsL 971480697 0xfffffffffffffffffffffffff 164834820905867543762872899340320 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_19_0 : (z971480697m1629m11N_19.take 12).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P_19_1 : (z971480697m1629m11N_19.drop 12).all (z971480697m1629m11F 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11All_19 : z971480697m1629m11N_19.all (z971480697m1629m11F 9) = true := all_first z971480697m1629m11N_19 (z971480697m1629m11F 9) 12 z971480697m1629m11P_19_0 z971480697m1629m11P_19_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P16 : ((z971480697m1629m11N.drop 19).take 1).all (z971480697m1629m11F 10) = true := expand_refute 971480697 700518504 270962193 0xfffffffffffffffffffffffff 164834820905867543762872899340320 7 ((z971480697m1629m11N.drop 19).take 1) (by decide +kernel) z971480697m1629m11All_19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11P17 : (z971480697m1629m11N.drop 20).all (z971480697m1629m11F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11All : z971480697m1629m11N.all (z971480697m1629m11F 10) = true := all_first z971480697m1629m11N (z971480697m1629m11F 10) 1 z971480697m1629m11P0 (all_next z971480697m1629m11N (z971480697m1629m11F 10) 1 1 z971480697m1629m11P1 (all_next z971480697m1629m11N (z971480697m1629m11F 10) 2 1 z971480697m1629m11P2 (all_next z971480697m1629m11N (z971480697m1629m11F 10) 3 1 z971480697m1629m11P3 (all_next z971480697m1629m11N (z971480697m1629m11F 10) 4 1 z971480697m1629m11P4 (all_next z971480697m1629m11N (z971480697m1629m11F 10) 5 1 z971480697m1629m11P5 (all_next z971480697m1629m11N (z971480697m1629m11F 10) 6 1 z971480697m1629m11P6 (all_next z971480697m1629m11N (z971480697m1629m11F 10) 7 1 z971480697m1629m11P7 (all_next z971480697m1629m11N (z971480697m1629m11F 10) 8 1 z971480697m1629m11P8 (all_next z971480697m1629m11N (z971480697m1629m11F 10) 9 1 z971480697m1629m11P9 (all_next z971480697m1629m11N (z971480697m1629m11F 10) 10 1 z971480697m1629m11P10 (all_next z971480697m1629m11N (z971480697m1629m11F 10) 11 1 z971480697m1629m11P11 (all_next z971480697m1629m11N (z971480697m1629m11F 10) 12 1 z971480697m1629m11P12 (all_next z971480697m1629m11N (z971480697m1629m11F 10) 13 1 z971480697m1629m11P13 (all_next z971480697m1629m11N (z971480697m1629m11F 10) 14 2 z971480697m1629m11P14 (all_next z971480697m1629m11N (z971480697m1629m11F 10) 16 3 z971480697m1629m11P15 (all_next z971480697m1629m11N (z971480697m1629m11F 10) 19 1 z971480697m1629m11P16 z971480697m1629m11P17))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11Done_lit : z971480697m1629m11R_lit.all (z971480697m1629m11F 11) = true := expand_refute 971480697 700518504 270962193 0xfffffffffffffffffffffffff 164834820905867543762872899340320 8 z971480697m1629m11R_lit (by decide +kernel) z971480697m1629m11All
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z971480697m1629m11Done : (((mkInpwA 971480697 700518504 z971480697m1629m11L (inpA 1629)).sublists.filter (okRoot 0xfffffffffffffffffffffffff 164834820905867543762872899340320 185279479253958214475160306194529 11)).map (fun l => (⟨true, 0, Nat.sub 185279479253958214475160306194529 (sumC l), l⟩ : St))).all (z971480697m1629m11F 11) = true := all_of_eq z971480697m1629m11R_eq z971480697m1629m11Done_lit
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d971480697m1629m11 : Deny 971480697 1629 11 := prove_submatAS (M:=971480697) (target:=700518504) (ngoal:=270962193) (m60:=0xfffffffffffffffffffffffff) (guard:=164834820905867543762872899340320) (binit:=185279479253958214475160306194529) (K:=11) (lanes:=z971480697m1629m11L) (A:=inpA 1629) (by decide +kernel) (bc (liftD (M:=835132529) (a:=1629) d835132529m1117m9 (by decide +kernel)) (bc (liftD (M:=971247225) (a:=1629) d971247225m1625m9 (by decide +kernel)) (bc (liftD (M:=15179385) (a:=1629) d15179385m1613m9 (by decide +kernel)) (bc (liftD (M:=834931825) (a:=1629) d834931825m1113m8 (by decide +kernel)) (bc (liftD (M:=14945913) (a:=1629) d14945913m1609m8 (by decide +kernel)) (bc d971477049m1629m9 (bc (liftD (M:=835129393) (a:=1629) d835129393m1117m8 (by decide +kernel)) (bc (liftD (M:=971480640) (a:=1629) d971480640m1628m8 (by decide +kernel)) (bc (liftD (M:=835132480) (a:=1629) d835132480m1116m7 (by decide +kernel)) (bc (liftD (M:=698616425) (a:=1629) d698616425m601m7 (by decide +kernel)) (bc (liftD (M:=822287473) (a:=1629) d822287473m1109m7 (by decide +kernel)) (bc (liftD (M:=13048945) (a:=1629) d13048945m1101m7 (by decide +kernel)) (bc (liftD (M:=12848241) (a:=1629) d12848241m1097m6 (by decide +kernel)) (bc (liftD (M:=10750569) (a:=1629) d10750569m585m6 (by decide +kernel)) (bc (liftD (M:=203889) (a:=1629) d203889m1093m6 (by decide +kernel)) (bc (liftD (M:=15175737) (a:=1629) d15175737m1613m7 (by decide +kernel)) (bc d954437176m1629m8 (bc (liftD (M:=822284337) (a:=1629) d822284337m1109m6 (by decide +kernel)) ball_nil)))))))))))))))))) z971480697m1629m11Done
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1039654781m1885m12 : Deny 1039654781 1885 12 :=
  cutD (w := 68174084) d1039654781m1629m12 d971480697m1629m11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5506389m1353m6 : Deny 5506389 1353 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3408717m841m6 : Deny 3408717 841 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1311040m328m3 : Deny 1311040 328 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d325m321m3 : Deny 325 321 3 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7604061m1865m8 : Deny 7604061 1865 8 :=
  prove_submatAS (M:=7604061) (target:=5242956) (ngoal:=2361105) (m60:=0x7ffffffff) (guard:=34905131040) (binit:=39268272225) (K:=8) (lanes:=[(5506389,7),(3408717,7),(4457536,4),(585,4),(1311040,4),(325,4)]) (A:=inpA 1865) (by decide +kernel) (bc (liftD (M:=5506389) (a:=1865) d5506389m1353m6 (by decide +kernel)) (bc (liftD (M:=3408717) (a:=1865) d3408717m841m6 (by decide +kernel)) (bc (liftD (M:=4457536) (a:=1865) d4457536m1096m3 (by decide +kernel)) (bc (liftD (M:=585) (a:=1865) d585m577m3 (by decide +kernel)) (bc (liftD (M:=1311040) (a:=1865) d1311040m328m3 (by decide +kernel)) (bc (liftD (M:=325) (a:=1865) d325m321m3 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d954437120m3612m6 : Deny 954437120 3612 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d477103900m1817m6 : Deny 477103900 1817 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14913080m3597m6 : Deny 14913080 3597 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7456540m1805m6 : Deny 7456540 1805 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d872628276m3349m5 : Deny 872628276 3349 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d749734656m2840m4 : Deny 749734656 2840 4 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1022611260m3869m9 : Deny 1022611260 3869 9 :=
  prove_submatAS (M:=1022611260) (target:=684785708) (ngoal:=337825552) (m60:=0x7ffffffffffffffffffffffff) (guard:=34905131040) (binit:=39250962594) (K:=9) (lanes:=[(954437120,7),(477103900,7),(14913080,7),(7456540,7),(872628276,6),(749734656,5)]) (A:=inpA 3869) (by decide +kernel) (bc (liftD (M:=954437120) (a:=3869) d954437120m3612m6 (by decide +kernel)) (bc (liftD (M:=477103900) (a:=3869) d477103900m1817m6 (by decide +kernel)) (bc (liftD (M:=14913080) (a:=3869) d14913080m3597m6 (by decide +kernel)) (bc (liftD (M:=7456540) (a:=3869) d7456540m1805m6 (by decide +kernel)) (bc (liftD (M:=872628276) (a:=3869) d872628276m3349m5 (by decide +kernel)) (bc (liftD (M:=749734656) (a:=3869) d749734656m2840m4 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d889195893m2385m6 : Deny 889195893 2385 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d620759397m2385m5 : Deny 620759397 2385 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d889195893m3409m6 : Deny 889195893 3409 6 :=
  cutD (w := 268436496) d889195893m2385m6 d620759397m2385m5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d220533m3141m6 : Deny 220533 3141 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d203889m3141m5 : Deny 203889 3141 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d220533m3397m6 : Deny 220533 3397 6 :=
  cutD (w := 16644) d220533m3141m6 d203889m3141m5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d822287473m3141m6 : Deny 822287473 3141 6 :=
  clashD (i := 11) (j := 29) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d822287473m3157m6 : Deny 822287473 3157 6 :=
  cutD (w := 822083584) d822287473m3141m6 d203889m3141m5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d87381m1349m5 : Deny 87381 1349 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d889412981m3413m8 : Deny 889412981 3413 8 :=
  prove_submatAS (M:=889412981) (target:=553717860) (ngoal:=335695121) (m60:=0x7fffffffffffffff) (guard:=34905131040) (binit:=39234181217) (K:=8) (lanes:=[(889195893,7),(220533,7),(822287473,7),(620759397,6),(87381,6),(325,4)]) (A:=inpA 3413) (by decide +kernel) (bc (liftD (M:=889195893) (a:=3413) d889195893m3409m6 (by decide +kernel)) (bc (liftD (M:=220533) (a:=3413) d220533m3397m6 (by decide +kernel)) (bc (liftD (M:=822287473) (a:=3413) d822287473m3157m6 (by decide +kernel)) (bc (liftD (M:=620759397) (a:=3413) d620759397m2385m5 (by decide +kernel)) (bc (liftD (M:=87381) (a:=3413) d87381m1349m5 (by decide +kernel)) (bc (liftD (M:=325) (a:=3413) d325m321m3 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15179328m3148m6 : Deny 15179328 3148 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d834931776m3160m5 : Deny 834931776 3160 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4527168m1100m4 : Deny 4527168 1100 4 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d835132480m3164m7 : Deny 835132480 3164 7 :=
  prove_submatAS (M:=835132480) (target:=566300736) (ngoal:=268831744) (m60:=0x7ffffffff) (guard:=133152) (binit:=145569) (K:=7) (lanes:=[(834931776,6),(4527168,5),(8652864,4)]) (A:=inpA 3164) (by decide +kernel) (bc (liftD (M:=834931776) (a:=3164) d834931776m3160m5 (by decide +kernel)) (bc (liftD (M:=4527168) (a:=3164) d4527168m1100m4 (by decide +kernel)) (bc (liftD (M:=8652864) (a:=3164) d8652864m2120m3 (by decide +kernel)) ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d218104653m849m5 : Deny 218104653 849 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d486541149m1873m6 : Deny 486541149 1873 6 :=
  cutD (w := 268436496) d486541149m849m6 d218104653m849m5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d120669m1605m6 : Deny 120669 1605 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d104025m1605m5 : Deny 104025 1605 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d120669m1861m6 : Deny 120669 1861 6 :=
  cutD (w := 16644) d120669m1605m6 d104025m1605m5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d419534425m1605m6 : Deny 419534425 1605 6 :=
  clashD (i := 9) (j := 27) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d419534425m1621m6 : Deny 419534425 1621 6 :=
  cutD (w := 419430400) d419534425m1605m6 d104025m1605m5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d486659933m1877m8 : Deny 486659933 1877 8 :=
  prove_submatAS (M:=486659933) (target:=151064652) (ngoal:=335595281) (m60:=0x7fffffffffffffff) (guard:=34905131040) (binit:=39234181217) (K:=8) (lanes:=[(486541149,7),(120669,7),(419534425,7),(218104653,6),(87381,6),(325,4)]) (A:=inpA 1877) (by decide +kernel) (bc (liftD (M:=486541149) (a:=1877) d486541149m1873m6 (by decide +kernel)) (bc (liftD (M:=120669) (a:=1877) d120669m1861m6 (by decide +kernel)) (bc (liftD (M:=419534425) (a:=1877) d419534425m1621m6 (by decide +kernel)) (bc (liftD (M:=218104653) (a:=1877) d218104653m849m5 (by decide +kernel)) (bc (liftD (M:=87381) (a:=1877) d87381m1349m5 (by decide +kernel)) (bc (liftD (M:=325) (a:=1877) d325m321m3 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d766774080m2392m6 : Deny 766774080 2392 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d630458688m2392m5 : Deny 630458688 2392 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d766774080m2904m6 : Deny 766774080 2904 6 :=
  cutD (w := 136315392) d766774080m2392m6 d630458688m2392m5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d494143296m1624m6 : Deny 494143296 1624 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d425985600m1624m5 : Deny 425985600 1624 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d494143296m1880m6 : Deny 494143296 1880 6 :=
  cutD (w := 68157696) d494143296m1624m6 d425985600m1624m5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7722816m1356m6 : Deny 7722816 1356 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5592384m1356m5 : Deny 5592384 1356 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7722816m1868m6 : Deny 7722816 1868 6 :=
  cutD (w := 2130432) d7722816m1356m6 d5592384m1356m5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d426088000m1624m6 : Deny 426088000 1624 6 :=
  clashD (i := 10) (j := 16) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d426088000m1628m6 : Deny 426088000 1628 6 :=
  cutD (w := 102400) d426088000m1624m6 d425985600m1624m5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d221512512m856m5 : Deny 221512512 856 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d494262080m1884m8 : Deny 494262080 1884 8 :=
  prove_submatAS (M:=494262080) (target:=156307520) (ngoal:=337954560) (m60:=0x7fffffffffffffff) (guard:=2233928386592) (binit:=2375696390241) (K:=8) (lanes:=[(494143296,7),(7722816,7),(426088000,7),(221512512,6),(5592384,6),(1311040,4),(477216768,6)]) (A:=inpA 1884) (by decide +kernel) (bc (liftD (M:=494143296) (a:=1884) d494143296m1880m6 (by decide +kernel)) (bc (liftD (M:=7722816) (a:=1884) d7722816m1868m6 (by decide +kernel)) (bc (liftD (M:=426088000) (a:=1884) d426088000m1628m6 (by decide +kernel)) (bc (liftD (M:=221512512) (a:=1884) d221512512m856m5 (by decide +kernel)) (bc (liftD (M:=5592384) (a:=1884) d5592384m1356m5 (by decide +kernel)) (bc (liftD (M:=1311040) (a:=1884) d1311040m328m3 (by decide +kernel)) (bc (liftD (M:=477216768) (a:=1884) d477216768m1820m5 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d630458725m2392m6 : Deny 630458725 2392 6 :=
  clashD (i := 0) (j := 6) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d630458725m2393m6 : Deny 630458725 2393 6 :=
  cutD (w := 37) d630458725m2392m6 d630458688m2392m5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d237177m3141m6 : Deny 237177 3141 6 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d237177m3653m6 : Deny 237177 3653 6 :=
  cutD (w := 33288) d237177m3141m6 d203889m3141m5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13048896m3148m5 : Deny 13048896 3148 5 :=
  smallD (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15179328m3660m6 : Deny 15179328 3660 6 :=
  cutD (w := 2130432) d15179328m3148m6 d13048896m3148m5 (by decide +kernel)
def z1039654781m3933m12L : List (ℕ × ℕ) := [(7604061,9),(14945913,9),(1022611260,10),(889412981,9),(486659933,9),(835132480,8),(3408717,7),(766774080,7),(954437120,7),(494262080,9),(5506389,7),(630458725,7),(237177,7),(477103900,7),(15179328,7),(889195893,7),(494143296,7),(834931825,8),(14913080,7),(10750569,7),(486541149,7)]
def z1039654781m3933m12W0 : W := ⟨61,549755813887,33455201684720339050566586025430724720484355,549554462716,33455201684720339050566586025431274073595900,79247505327396471932945694720,0,79247505327396471932945694720⟩
def z1039654781m3933m12W1 : W := ⟨249856,302231450400057666306048,4995976784918237298217943513130988224925663680,285701150097380846075904,4995976784918237298218212683980782928951509440,1350002334287860956280058824357838913,0,1350002334287860956280058824357838913⟩
def z1039654781m3933m12W2 : W := ⟨15990784,166153499472812252658072225241366528,17129063262576813593890092045020531056887989760,134995914905575087466667154069258240,17129063262680651924228429967295793139785139712,1329227997022860634555670204841721856,0,1329227997022860634555670204841721856⟩
def z1039654781m3933m12W3 : W := ⟨1023410176,91343852333015278888257187560654712845960740864,68516253050307254375560368180082124227551959040,22827599282832654850965994742602880868719525888,22827599282957285189235170104633173119030269952,21093706007145273874143651104292929,0,21093706007145273874143651104292929⟩
def z1039654781m3933m12W4 : W := ⟨17043521,1360963314184280739406278941442201092096,5720839488087177977646886210348653927202824705,1275726568954573009054011685068150407168,5720840678577001702512164912093082621302546945,324518553960658181968288290967552,0,324518553960658181968288290967552⟩
def z1039654781m3933m12W5 : W := ⟨68174084,2475577847115856892504580095,23597068921622745810332965343270471169514965060,1836056088539718059085010875,23597068921622745811529499673234050395180406715,21098776609546185639109540641243200,0,21098776609546185639109540641243200⟩
def z1039654781m3933m12W6 : W := ⟨136348168,11149011469797627816914005637894453747245056,12936011318091864432885746596499880225253950600,9570101287284473346443947459411049236586496,12944002509196635751761720485780807869979878536,5071840341027142884062231003136,0,5071840341027142884062231003136⟩
def z1039654781m3933m12W7 : W := ⟨272696336,20279934025767661078907327610880,45878233243646491618010311636207333833357545490,10094163230747741938555142799360,45878233243646491526402747364030132036315533330,20769187434139384301102746921074688,0,20769187434139384301102746921074688⟩
def z1039654781m3933m12W8 : W := ⟨545392672,91332701960748300293223045018073917032715255808,3211699361733152548854392258441349573166498080,88121394652154049226876049905730456148156350464,88121786705292950709383447051828344836763943200,1329228075013380619793984282970554369,0,1329228075013380619793984282970554369⟩
def z1039654781m3933m12I_lit : List W := [z1039654781m3933m12W0,z1039654781m3933m12W1,z1039654781m3933m12W2,z1039654781m3933m12W3,z1039654781m3933m12W4,z1039654781m3933m12W5,z1039654781m3933m12W6,z1039654781m3933m12W7,z1039654781m3933m12W8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12I_eq : mkInpwA 1039654781 701567084 z1039654781m3933m12L (inpA 3933) = z1039654781m3933m12I_lit := by decide +kernel
def z1039654781m3933m12R_lit : List St := [⟨true, 0, 45890338739232935004582798962404497440, z1039654781m3933m12I_lit⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12R_eq : (((mkInpwA 1039654781 701567084 z1039654781m3933m12L (inpA 3933)).sublists.filter (fun l => reqIn 1039654781 [34905131040,17452565520,8726282760,4363141380,1090785345,1056964608,16515072,258048,63] l && okRoot 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 49962088485249675071748192496708888803 12 l)).map (fun l => (⟨true, 0, Nat.sub 49962088485249675071748192496708888803 (sumC l), l⟩ : St))) = z1039654781m3933m12R_lit := by rw [z1039654781m3933m12I_eq]; decide +kernel
abbrev z1039654781m3933m12F (k : ℕ) (s : St) : Bool := !noptF 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 k s.rn s.ls s.pz s.ws
abbrev z1039654781m3933m12N : List St := z1039654781m3933m12R_lit.flatMap (kidsL 1039654781 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 11)
abbrev z1039654781m3933m12N_0 : List St := (z1039654781m3933m12N.take 1).flatMap (kidsL 1039654781 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_0_0 : (z1039654781m3933m12N_0.take 10).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_0_1 : ((z1039654781m3933m12N_0.drop 10).take 4).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_0_2 : ((z1039654781m3933m12N_0.drop 14).take 4).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_0_3 : (z1039654781m3933m12N_0.drop 18).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12All_0 : z1039654781m3933m12N_0.all (z1039654781m3933m12F 10) = true := all_first z1039654781m3933m12N_0 (z1039654781m3933m12F 10) 10 z1039654781m3933m12P_0_0 (all_next z1039654781m3933m12N_0 (z1039654781m3933m12F 10) 10 4 z1039654781m3933m12P_0_1 (all_next z1039654781m3933m12N_0 (z1039654781m3933m12F 10) 14 4 z1039654781m3933m12P_0_2 z1039654781m3933m12P_0_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P0 : (z1039654781m3933m12N.take 1).all (z1039654781m3933m12F 11) = true := expand_refute 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 8 (z1039654781m3933m12N.take 1) (by decide +kernel) z1039654781m3933m12All_0
abbrev z1039654781m3933m12N_1 : List St := ((z1039654781m3933m12N.drop 1).take 1).flatMap (kidsL 1039654781 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_1_0 : (z1039654781m3933m12N_1.take 10).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_1_1 : ((z1039654781m3933m12N_1.drop 10).take 3).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_1_2 : ((z1039654781m3933m12N_1.drop 13).take 2).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_1_3 : ((z1039654781m3933m12N_1.drop 15).take 3).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_1_4 : ((z1039654781m3933m12N_1.drop 18).take 9).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_1_5 : (z1039654781m3933m12N_1.drop 27).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12All_1 : z1039654781m3933m12N_1.all (z1039654781m3933m12F 10) = true := all_first z1039654781m3933m12N_1 (z1039654781m3933m12F 10) 10 z1039654781m3933m12P_1_0 (all_next z1039654781m3933m12N_1 (z1039654781m3933m12F 10) 10 3 z1039654781m3933m12P_1_1 (all_next z1039654781m3933m12N_1 (z1039654781m3933m12F 10) 13 2 z1039654781m3933m12P_1_2 (all_next z1039654781m3933m12N_1 (z1039654781m3933m12F 10) 15 3 z1039654781m3933m12P_1_3 (all_next z1039654781m3933m12N_1 (z1039654781m3933m12F 10) 18 9 z1039654781m3933m12P_1_4 z1039654781m3933m12P_1_5))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P1 : ((z1039654781m3933m12N.drop 1).take 1).all (z1039654781m3933m12F 11) = true := expand_refute 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 8 ((z1039654781m3933m12N.drop 1).take 1) (by decide +kernel) z1039654781m3933m12All_1
abbrev z1039654781m3933m12N_2 : List St := ((z1039654781m3933m12N.drop 2).take 1).flatMap (kidsL 1039654781 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_2_0 : (z1039654781m3933m12N_2.take 11).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_2_1 : ((z1039654781m3933m12N_2.drop 11).take 2).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_2_2 : ((z1039654781m3933m12N_2.drop 13).take 2).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_2_3 : ((z1039654781m3933m12N_2.drop 15).take 2).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_2_4 : ((z1039654781m3933m12N_2.drop 17).take 3).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_2_5 : ((z1039654781m3933m12N_2.drop 20).take 8).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_2_6 : (z1039654781m3933m12N_2.drop 28).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12All_2 : z1039654781m3933m12N_2.all (z1039654781m3933m12F 10) = true := all_first z1039654781m3933m12N_2 (z1039654781m3933m12F 10) 11 z1039654781m3933m12P_2_0 (all_next z1039654781m3933m12N_2 (z1039654781m3933m12F 10) 11 2 z1039654781m3933m12P_2_1 (all_next z1039654781m3933m12N_2 (z1039654781m3933m12F 10) 13 2 z1039654781m3933m12P_2_2 (all_next z1039654781m3933m12N_2 (z1039654781m3933m12F 10) 15 2 z1039654781m3933m12P_2_3 (all_next z1039654781m3933m12N_2 (z1039654781m3933m12F 10) 17 3 z1039654781m3933m12P_2_4 (all_next z1039654781m3933m12N_2 (z1039654781m3933m12F 10) 20 8 z1039654781m3933m12P_2_5 z1039654781m3933m12P_2_6)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P2 : ((z1039654781m3933m12N.drop 2).take 1).all (z1039654781m3933m12F 11) = true := expand_refute 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 8 ((z1039654781m3933m12N.drop 2).take 1) (by decide +kernel) z1039654781m3933m12All_2
abbrev z1039654781m3933m12N_3 : List St := ((z1039654781m3933m12N.drop 3).take 1).flatMap (kidsL 1039654781 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_3_0 : (z1039654781m3933m12N_3.take 7).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_3_1 : ((z1039654781m3933m12N_3.drop 7).take 8).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_3_2 : ((z1039654781m3933m12N_3.drop 15).take 7).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_3_3 : ((z1039654781m3933m12N_3.drop 22).take 5).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_3_4 : ((z1039654781m3933m12N_3.drop 27).take 3).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_3_5 : ((z1039654781m3933m12N_3.drop 30).take 5).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_3_6 : ((z1039654781m3933m12N_3.drop 35).take 2).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_3_7 : ((z1039654781m3933m12N_3.drop 37).take 7).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_3_8 : (z1039654781m3933m12N_3.drop 44).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12All_3 : z1039654781m3933m12N_3.all (z1039654781m3933m12F 10) = true := all_first z1039654781m3933m12N_3 (z1039654781m3933m12F 10) 7 z1039654781m3933m12P_3_0 (all_next z1039654781m3933m12N_3 (z1039654781m3933m12F 10) 7 8 z1039654781m3933m12P_3_1 (all_next z1039654781m3933m12N_3 (z1039654781m3933m12F 10) 15 7 z1039654781m3933m12P_3_2 (all_next z1039654781m3933m12N_3 (z1039654781m3933m12F 10) 22 5 z1039654781m3933m12P_3_3 (all_next z1039654781m3933m12N_3 (z1039654781m3933m12F 10) 27 3 z1039654781m3933m12P_3_4 (all_next z1039654781m3933m12N_3 (z1039654781m3933m12F 10) 30 5 z1039654781m3933m12P_3_5 (all_next z1039654781m3933m12N_3 (z1039654781m3933m12F 10) 35 2 z1039654781m3933m12P_3_6 (all_next z1039654781m3933m12N_3 (z1039654781m3933m12F 10) 37 7 z1039654781m3933m12P_3_7 z1039654781m3933m12P_3_8)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P3 : ((z1039654781m3933m12N.drop 3).take 1).all (z1039654781m3933m12F 11) = true := expand_refute 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 8 ((z1039654781m3933m12N.drop 3).take 1) (by decide +kernel) z1039654781m3933m12All_3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P4 : ((z1039654781m3933m12N.drop 4).take 1).all (z1039654781m3933m12F 11) = true := by decide +kernel
abbrev z1039654781m3933m12N_5 : List St := ((z1039654781m3933m12N.drop 5).take 1).flatMap (kidsL 1039654781 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_5_0 : (z1039654781m3933m12N_5.take 11).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_5_1 : (z1039654781m3933m12N_5.drop 11).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12All_5 : z1039654781m3933m12N_5.all (z1039654781m3933m12F 10) = true := all_first z1039654781m3933m12N_5 (z1039654781m3933m12F 10) 11 z1039654781m3933m12P_5_0 z1039654781m3933m12P_5_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P5 : ((z1039654781m3933m12N.drop 5).take 1).all (z1039654781m3933m12F 11) = true := expand_refute 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 8 ((z1039654781m3933m12N.drop 5).take 1) (by decide +kernel) z1039654781m3933m12All_5
abbrev z1039654781m3933m12N_6 : List St := ((z1039654781m3933m12N.drop 6).take 1).flatMap (kidsL 1039654781 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_6_0 : (z1039654781m3933m12N_6.take 18).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_6_1 : (z1039654781m3933m12N_6.drop 18).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12All_6 : z1039654781m3933m12N_6.all (z1039654781m3933m12F 10) = true := all_first z1039654781m3933m12N_6 (z1039654781m3933m12F 10) 18 z1039654781m3933m12P_6_0 z1039654781m3933m12P_6_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P6 : ((z1039654781m3933m12N.drop 6).take 1).all (z1039654781m3933m12F 11) = true := expand_refute 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 8 ((z1039654781m3933m12N.drop 6).take 1) (by decide +kernel) z1039654781m3933m12All_6
abbrev z1039654781m3933m12N_7 : List St := ((z1039654781m3933m12N.drop 7).take 1).flatMap (kidsL 1039654781 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_7_0 : (z1039654781m3933m12N_7.take 8).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_7_1 : ((z1039654781m3933m12N_7.drop 8).take 12).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_7_2 : (z1039654781m3933m12N_7.drop 20).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12All_7 : z1039654781m3933m12N_7.all (z1039654781m3933m12F 10) = true := all_first z1039654781m3933m12N_7 (z1039654781m3933m12F 10) 8 z1039654781m3933m12P_7_0 (all_next z1039654781m3933m12N_7 (z1039654781m3933m12F 10) 8 12 z1039654781m3933m12P_7_1 z1039654781m3933m12P_7_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P7 : ((z1039654781m3933m12N.drop 7).take 1).all (z1039654781m3933m12F 11) = true := expand_refute 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 8 ((z1039654781m3933m12N.drop 7).take 1) (by decide +kernel) z1039654781m3933m12All_7
abbrev z1039654781m3933m12N_8 : List St := ((z1039654781m3933m12N.drop 8).take 1).flatMap (kidsL 1039654781 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_8_0 : (z1039654781m3933m12N_8.take 9).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_8_1 : (z1039654781m3933m12N_8.drop 9).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12All_8 : z1039654781m3933m12N_8.all (z1039654781m3933m12F 10) = true := all_first z1039654781m3933m12N_8 (z1039654781m3933m12F 10) 9 z1039654781m3933m12P_8_0 z1039654781m3933m12P_8_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P8 : ((z1039654781m3933m12N.drop 8).take 1).all (z1039654781m3933m12F 11) = true := expand_refute 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 8 ((z1039654781m3933m12N.drop 8).take 1) (by decide +kernel) z1039654781m3933m12All_8
abbrev z1039654781m3933m12N_9 : List St := ((z1039654781m3933m12N.drop 9).take 1).flatMap (kidsL 1039654781 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_9_0 : (z1039654781m3933m12N_9.take 4).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_9_1 : ((z1039654781m3933m12N_9.drop 4).take 4).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_9_2 : ((z1039654781m3933m12N_9.drop 8).take 6).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_9_3 : (z1039654781m3933m12N_9.drop 14).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12All_9 : z1039654781m3933m12N_9.all (z1039654781m3933m12F 10) = true := all_first z1039654781m3933m12N_9 (z1039654781m3933m12F 10) 4 z1039654781m3933m12P_9_0 (all_next z1039654781m3933m12N_9 (z1039654781m3933m12F 10) 4 4 z1039654781m3933m12P_9_1 (all_next z1039654781m3933m12N_9 (z1039654781m3933m12F 10) 8 6 z1039654781m3933m12P_9_2 z1039654781m3933m12P_9_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P9 : ((z1039654781m3933m12N.drop 9).take 1).all (z1039654781m3933m12F 11) = true := expand_refute 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 8 ((z1039654781m3933m12N.drop 9).take 1) (by decide +kernel) z1039654781m3933m12All_9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P10 : ((z1039654781m3933m12N.drop 10).take 1).all (z1039654781m3933m12F 11) = true := by decide +kernel
abbrev z1039654781m3933m12N_11 : List St := ((z1039654781m3933m12N.drop 11).take 1).flatMap (kidsL 1039654781 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_11_0 : (z1039654781m3933m12N_11.take 15).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_11_1 : (z1039654781m3933m12N_11.drop 15).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12All_11 : z1039654781m3933m12N_11.all (z1039654781m3933m12F 10) = true := all_first z1039654781m3933m12N_11 (z1039654781m3933m12F 10) 15 z1039654781m3933m12P_11_0 z1039654781m3933m12P_11_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P11 : ((z1039654781m3933m12N.drop 11).take 1).all (z1039654781m3933m12F 11) = true := expand_refute 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 8 ((z1039654781m3933m12N.drop 11).take 1) (by decide +kernel) z1039654781m3933m12All_11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P12 : ((z1039654781m3933m12N.drop 12).take 2).all (z1039654781m3933m12F 11) = true := by decide +kernel
abbrev z1039654781m3933m12N_14 : List St := ((z1039654781m3933m12N.drop 14).take 1).flatMap (kidsL 1039654781 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_14_0 : (z1039654781m3933m12N_14.take 8).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_14_1 : ((z1039654781m3933m12N_14.drop 8).take 7).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_14_2 : ((z1039654781m3933m12N_14.drop 15).take 5).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_14_3 : ((z1039654781m3933m12N_14.drop 20).take 11).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_14_4 : (z1039654781m3933m12N_14.drop 31).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12All_14 : z1039654781m3933m12N_14.all (z1039654781m3933m12F 10) = true := all_first z1039654781m3933m12N_14 (z1039654781m3933m12F 10) 8 z1039654781m3933m12P_14_0 (all_next z1039654781m3933m12N_14 (z1039654781m3933m12F 10) 8 7 z1039654781m3933m12P_14_1 (all_next z1039654781m3933m12N_14 (z1039654781m3933m12F 10) 15 5 z1039654781m3933m12P_14_2 (all_next z1039654781m3933m12N_14 (z1039654781m3933m12F 10) 20 11 z1039654781m3933m12P_14_3 z1039654781m3933m12P_14_4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P13 : ((z1039654781m3933m12N.drop 14).take 1).all (z1039654781m3933m12F 11) = true := expand_refute 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 8 ((z1039654781m3933m12N.drop 14).take 1) (by decide +kernel) z1039654781m3933m12All_14
abbrev z1039654781m3933m12N_15 : List St := ((z1039654781m3933m12N.drop 15).take 1).flatMap (kidsL 1039654781 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_15_0 : (z1039654781m3933m12N_15.take 8).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_15_1 : ((z1039654781m3933m12N_15.drop 8).take 7).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_15_2 : ((z1039654781m3933m12N_15.drop 15).take 6).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_15_3 : (z1039654781m3933m12N_15.drop 21).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12All_15 : z1039654781m3933m12N_15.all (z1039654781m3933m12F 10) = true := all_first z1039654781m3933m12N_15 (z1039654781m3933m12F 10) 8 z1039654781m3933m12P_15_0 (all_next z1039654781m3933m12N_15 (z1039654781m3933m12F 10) 8 7 z1039654781m3933m12P_15_1 (all_next z1039654781m3933m12N_15 (z1039654781m3933m12F 10) 15 6 z1039654781m3933m12P_15_2 z1039654781m3933m12P_15_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P14 : ((z1039654781m3933m12N.drop 15).take 1).all (z1039654781m3933m12F 11) = true := expand_refute 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 8 ((z1039654781m3933m12N.drop 15).take 1) (by decide +kernel) z1039654781m3933m12All_15
abbrev z1039654781m3933m12N_16 : List St := ((z1039654781m3933m12N.drop 16).take 1).flatMap (kidsL 1039654781 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_16_0 : (z1039654781m3933m12N_16.take 6).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_16_1 : ((z1039654781m3933m12N_16.drop 6).take 8).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_16_2 : ((z1039654781m3933m12N_16.drop 14).take 6).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_16_3 : ((z1039654781m3933m12N_16.drop 20).take 7).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_16_4 : (z1039654781m3933m12N_16.drop 27).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12All_16 : z1039654781m3933m12N_16.all (z1039654781m3933m12F 10) = true := all_first z1039654781m3933m12N_16 (z1039654781m3933m12F 10) 6 z1039654781m3933m12P_16_0 (all_next z1039654781m3933m12N_16 (z1039654781m3933m12F 10) 6 8 z1039654781m3933m12P_16_1 (all_next z1039654781m3933m12N_16 (z1039654781m3933m12F 10) 14 6 z1039654781m3933m12P_16_2 (all_next z1039654781m3933m12N_16 (z1039654781m3933m12F 10) 20 7 z1039654781m3933m12P_16_3 z1039654781m3933m12P_16_4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P15 : ((z1039654781m3933m12N.drop 16).take 1).all (z1039654781m3933m12F 11) = true := expand_refute 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 8 ((z1039654781m3933m12N.drop 16).take 1) (by decide +kernel) z1039654781m3933m12All_16
abbrev z1039654781m3933m12N_17 : List St := ((z1039654781m3933m12N.drop 17).take 1).flatMap (kidsL 1039654781 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_17_0 : (z1039654781m3933m12N_17.take 5).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_17_1 : ((z1039654781m3933m12N_17.drop 5).take 7).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_17_2 : ((z1039654781m3933m12N_17.drop 12).take 11).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_17_3 : (z1039654781m3933m12N_17.drop 23).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12All_17 : z1039654781m3933m12N_17.all (z1039654781m3933m12F 10) = true := all_first z1039654781m3933m12N_17 (z1039654781m3933m12F 10) 5 z1039654781m3933m12P_17_0 (all_next z1039654781m3933m12N_17 (z1039654781m3933m12F 10) 5 7 z1039654781m3933m12P_17_1 (all_next z1039654781m3933m12N_17 (z1039654781m3933m12F 10) 12 11 z1039654781m3933m12P_17_2 z1039654781m3933m12P_17_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P16 : ((z1039654781m3933m12N.drop 17).take 1).all (z1039654781m3933m12F 11) = true := expand_refute 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 8 ((z1039654781m3933m12N.drop 17).take 1) (by decide +kernel) z1039654781m3933m12All_17
abbrev z1039654781m3933m12N_18 : List St := ((z1039654781m3933m12N.drop 18).take 1).flatMap (kidsL 1039654781 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_18_0 : (z1039654781m3933m12N_18.take 5).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_18_1 : ((z1039654781m3933m12N_18.drop 5).take 2).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_18_2 : ((z1039654781m3933m12N_18.drop 7).take 4).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_18_3 : ((z1039654781m3933m12N_18.drop 11).take 2).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_18_4 : ((z1039654781m3933m12N_18.drop 13).take 5).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_18_5 : ((z1039654781m3933m12N_18.drop 18).take 8).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_18_6 : (z1039654781m3933m12N_18.drop 26).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12All_18 : z1039654781m3933m12N_18.all (z1039654781m3933m12F 10) = true := all_first z1039654781m3933m12N_18 (z1039654781m3933m12F 10) 5 z1039654781m3933m12P_18_0 (all_next z1039654781m3933m12N_18 (z1039654781m3933m12F 10) 5 2 z1039654781m3933m12P_18_1 (all_next z1039654781m3933m12N_18 (z1039654781m3933m12F 10) 7 4 z1039654781m3933m12P_18_2 (all_next z1039654781m3933m12N_18 (z1039654781m3933m12F 10) 11 2 z1039654781m3933m12P_18_3 (all_next z1039654781m3933m12N_18 (z1039654781m3933m12F 10) 13 5 z1039654781m3933m12P_18_4 (all_next z1039654781m3933m12N_18 (z1039654781m3933m12F 10) 18 8 z1039654781m3933m12P_18_5 z1039654781m3933m12P_18_6)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P17 : ((z1039654781m3933m12N.drop 18).take 1).all (z1039654781m3933m12F 11) = true := expand_refute 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 8 ((z1039654781m3933m12N.drop 18).take 1) (by decide +kernel) z1039654781m3933m12All_18
abbrev z1039654781m3933m12N_19 : List St := ((z1039654781m3933m12N.drop 19).take 1).flatMap (kidsL 1039654781 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_19_0 : (z1039654781m3933m12N_19.take 6).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_19_1 : (z1039654781m3933m12N_19.drop 6).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12All_19 : z1039654781m3933m12N_19.all (z1039654781m3933m12F 10) = true := all_first z1039654781m3933m12N_19 (z1039654781m3933m12F 10) 6 z1039654781m3933m12P_19_0 z1039654781m3933m12P_19_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P18 : ((z1039654781m3933m12N.drop 19).take 1).all (z1039654781m3933m12F 11) = true := expand_refute 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 8 ((z1039654781m3933m12N.drop 19).take 1) (by decide +kernel) z1039654781m3933m12All_19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P19 : ((z1039654781m3933m12N.drop 20).take 1).all (z1039654781m3933m12F 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P20 : ((z1039654781m3933m12N.drop 21).take 1).all (z1039654781m3933m12F 11) = true := by decide +kernel
abbrev z1039654781m3933m12N_22 : List St := ((z1039654781m3933m12N.drop 22).take 1).flatMap (kidsL 1039654781 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_22_0 : (z1039654781m3933m12N_22.take 13).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_22_1 : (z1039654781m3933m12N_22.drop 13).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12All_22 : z1039654781m3933m12N_22.all (z1039654781m3933m12F 10) = true := all_first z1039654781m3933m12N_22 (z1039654781m3933m12F 10) 13 z1039654781m3933m12P_22_0 z1039654781m3933m12P_22_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P21 : ((z1039654781m3933m12N.drop 22).take 1).all (z1039654781m3933m12F 11) = true := expand_refute 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 8 ((z1039654781m3933m12N.drop 22).take 1) (by decide +kernel) z1039654781m3933m12All_22
abbrev z1039654781m3933m12N_23 : List St := ((z1039654781m3933m12N.drop 23).take 1).flatMap (kidsL 1039654781 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_23_0 : (z1039654781m3933m12N_23.take 20).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_23_1 : (z1039654781m3933m12N_23.drop 20).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12All_23 : z1039654781m3933m12N_23.all (z1039654781m3933m12F 10) = true := all_first z1039654781m3933m12N_23 (z1039654781m3933m12F 10) 20 z1039654781m3933m12P_23_0 z1039654781m3933m12P_23_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P22 : ((z1039654781m3933m12N.drop 23).take 1).all (z1039654781m3933m12F 11) = true := expand_refute 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 8 ((z1039654781m3933m12N.drop 23).take 1) (by decide +kernel) z1039654781m3933m12All_23
abbrev z1039654781m3933m12N_24 : List St := ((z1039654781m3933m12N.drop 24).take 1).flatMap (kidsL 1039654781 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_24_0 : (z1039654781m3933m12N_24.take 11).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_24_1 : ((z1039654781m3933m12N_24.drop 11).take 9).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_24_2 : ((z1039654781m3933m12N_24.drop 20).take 6).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_24_3 : (z1039654781m3933m12N_24.drop 26).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12All_24 : z1039654781m3933m12N_24.all (z1039654781m3933m12F 10) = true := all_first z1039654781m3933m12N_24 (z1039654781m3933m12F 10) 11 z1039654781m3933m12P_24_0 (all_next z1039654781m3933m12N_24 (z1039654781m3933m12F 10) 11 9 z1039654781m3933m12P_24_1 (all_next z1039654781m3933m12N_24 (z1039654781m3933m12F 10) 20 6 z1039654781m3933m12P_24_2 z1039654781m3933m12P_24_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P23 : ((z1039654781m3933m12N.drop 24).take 1).all (z1039654781m3933m12F 11) = true := expand_refute 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 8 ((z1039654781m3933m12N.drop 24).take 1) (by decide +kernel) z1039654781m3933m12All_24
abbrev z1039654781m3933m12N_25 : List St := ((z1039654781m3933m12N.drop 25).take 1).flatMap (kidsL 1039654781 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_25_0 : (z1039654781m3933m12N_25.take 1).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_25_1 : ((z1039654781m3933m12N_25.drop 1).take 1).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_25_2 : ((z1039654781m3933m12N_25.drop 2).take 5).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_25_3 : ((z1039654781m3933m12N_25.drop 7).take 9).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_25_4 : (z1039654781m3933m12N_25.drop 16).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12All_25 : z1039654781m3933m12N_25.all (z1039654781m3933m12F 10) = true := all_first z1039654781m3933m12N_25 (z1039654781m3933m12F 10) 1 z1039654781m3933m12P_25_0 (all_next z1039654781m3933m12N_25 (z1039654781m3933m12F 10) 1 1 z1039654781m3933m12P_25_1 (all_next z1039654781m3933m12N_25 (z1039654781m3933m12F 10) 2 5 z1039654781m3933m12P_25_2 (all_next z1039654781m3933m12N_25 (z1039654781m3933m12F 10) 7 9 z1039654781m3933m12P_25_3 z1039654781m3933m12P_25_4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P24 : ((z1039654781m3933m12N.drop 25).take 1).all (z1039654781m3933m12F 11) = true := expand_refute 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 8 ((z1039654781m3933m12N.drop 25).take 1) (by decide +kernel) z1039654781m3933m12All_25
abbrev z1039654781m3933m12N_26 : List St := ((z1039654781m3933m12N.drop 26).take 1).flatMap (kidsL 1039654781 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_26_0 : (z1039654781m3933m12N_26.take 12).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_26_1 : (z1039654781m3933m12N_26.drop 12).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12All_26 : z1039654781m3933m12N_26.all (z1039654781m3933m12F 10) = true := all_first z1039654781m3933m12N_26 (z1039654781m3933m12F 10) 12 z1039654781m3933m12P_26_0 z1039654781m3933m12P_26_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P25 : ((z1039654781m3933m12N.drop 26).take 1).all (z1039654781m3933m12F 11) = true := expand_refute 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 8 ((z1039654781m3933m12N.drop 26).take 1) (by decide +kernel) z1039654781m3933m12All_26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P26 : ((z1039654781m3933m12N.drop 27).take 1).all (z1039654781m3933m12F 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P27 : ((z1039654781m3933m12N.drop 28).take 1).all (z1039654781m3933m12F 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P28 : ((z1039654781m3933m12N.drop 29).take 2).all (z1039654781m3933m12F 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P29 : ((z1039654781m3933m12N.drop 31).take 2).all (z1039654781m3933m12F 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P30 : ((z1039654781m3933m12N.drop 33).take 3).all (z1039654781m3933m12F 11) = true := by decide +kernel
abbrev z1039654781m3933m12N_36 : List St := ((z1039654781m3933m12N.drop 36).take 1).flatMap (kidsL 1039654781 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_36_0 : (z1039654781m3933m12N_36.take 11).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_36_1 : ((z1039654781m3933m12N_36.drop 11).take 7).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_36_2 : ((z1039654781m3933m12N_36.drop 18).take 8).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_36_3 : (z1039654781m3933m12N_36.drop 26).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12All_36 : z1039654781m3933m12N_36.all (z1039654781m3933m12F 10) = true := all_first z1039654781m3933m12N_36 (z1039654781m3933m12F 10) 11 z1039654781m3933m12P_36_0 (all_next z1039654781m3933m12N_36 (z1039654781m3933m12F 10) 11 7 z1039654781m3933m12P_36_1 (all_next z1039654781m3933m12N_36 (z1039654781m3933m12F 10) 18 8 z1039654781m3933m12P_36_2 z1039654781m3933m12P_36_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P31 : ((z1039654781m3933m12N.drop 36).take 1).all (z1039654781m3933m12F 11) = true := expand_refute 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 8 ((z1039654781m3933m12N.drop 36).take 1) (by decide +kernel) z1039654781m3933m12All_36
abbrev z1039654781m3933m12N_37 : List St := ((z1039654781m3933m12N.drop 37).take 1).flatMap (kidsL 1039654781 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_37_0 : (z1039654781m3933m12N_37.take 8).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_37_1 : ((z1039654781m3933m12N_37.drop 8).take 12).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P_37_2 : (z1039654781m3933m12N_37.drop 20).all (z1039654781m3933m12F 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12All_37 : z1039654781m3933m12N_37.all (z1039654781m3933m12F 10) = true := all_first z1039654781m3933m12N_37 (z1039654781m3933m12F 10) 8 z1039654781m3933m12P_37_0 (all_next z1039654781m3933m12N_37 (z1039654781m3933m12F 10) 8 12 z1039654781m3933m12P_37_1 z1039654781m3933m12P_37_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P32 : ((z1039654781m3933m12N.drop 37).take 1).all (z1039654781m3933m12F 11) = true := expand_refute 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 8 ((z1039654781m3933m12N.drop 37).take 1) (by decide +kernel) z1039654781m3933m12All_37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P33 : ((z1039654781m3933m12N.drop 38).take 1).all (z1039654781m3933m12F 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P34 : ((z1039654781m3933m12N.drop 39).take 1).all (z1039654781m3933m12F 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P35 : ((z1039654781m3933m12N.drop 40).take 1).all (z1039654781m3933m12F 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P36 : ((z1039654781m3933m12N.drop 41).take 2).all (z1039654781m3933m12F 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P37 : ((z1039654781m3933m12N.drop 43).take 1).all (z1039654781m3933m12F 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P38 : ((z1039654781m3933m12N.drop 44).take 1).all (z1039654781m3933m12F 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P39 : ((z1039654781m3933m12N.drop 45).take 2).all (z1039654781m3933m12F 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12P40 : (z1039654781m3933m12N.drop 47).all (z1039654781m3933m12F 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12All : z1039654781m3933m12N.all (z1039654781m3933m12F 11) = true := all_first z1039654781m3933m12N (z1039654781m3933m12F 11) 1 z1039654781m3933m12P0 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 1 1 z1039654781m3933m12P1 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 2 1 z1039654781m3933m12P2 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 3 1 z1039654781m3933m12P3 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 4 1 z1039654781m3933m12P4 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 5 1 z1039654781m3933m12P5 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 6 1 z1039654781m3933m12P6 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 7 1 z1039654781m3933m12P7 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 8 1 z1039654781m3933m12P8 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 9 1 z1039654781m3933m12P9 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 10 1 z1039654781m3933m12P10 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 11 1 z1039654781m3933m12P11 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 12 2 z1039654781m3933m12P12 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 14 1 z1039654781m3933m12P13 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 15 1 z1039654781m3933m12P14 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 16 1 z1039654781m3933m12P15 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 17 1 z1039654781m3933m12P16 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 18 1 z1039654781m3933m12P17 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 19 1 z1039654781m3933m12P18 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 20 1 z1039654781m3933m12P19 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 21 1 z1039654781m3933m12P20 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 22 1 z1039654781m3933m12P21 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 23 1 z1039654781m3933m12P22 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 24 1 z1039654781m3933m12P23 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 25 1 z1039654781m3933m12P24 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 26 1 z1039654781m3933m12P25 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 27 1 z1039654781m3933m12P26 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 28 1 z1039654781m3933m12P27 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 29 2 z1039654781m3933m12P28 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 31 2 z1039654781m3933m12P29 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 33 3 z1039654781m3933m12P30 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 36 1 z1039654781m3933m12P31 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 37 1 z1039654781m3933m12P32 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 38 1 z1039654781m3933m12P33 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 39 1 z1039654781m3933m12P34 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 40 1 z1039654781m3933m12P35 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 41 2 z1039654781m3933m12P36 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 43 1 z1039654781m3933m12P37 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 44 1 z1039654781m3933m12P38 (all_next z1039654781m3933m12N (z1039654781m3933m12F 11) 45 2 z1039654781m3933m12P39 z1039654781m3933m12P40)))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12Done_lit : z1039654781m3933m12R_lit.all (z1039654781m3933m12F 12) = true := expand_refute 1039654781 701567084 338087697 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 9 z1039654781m3933m12R_lit (by decide +kernel) z1039654781m3933m12All
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1039654781m3933m12Done : (((mkInpwA 1039654781 701567084 z1039654781m3933m12L (inpA 3933)).sublists.filter (fun l => reqIn 1039654781 [34905131040,17452565520,8726282760,4363141380,1090785345,1056964608,16515072,258048,63] l && okRoot 0xfffffffffffffffffffffffffffffffffffffff 43210459291547741392174553324668979232 49962088485249675071748192496708888803 12 l)).map (fun l => (⟨true, 0, Nat.sub 49962088485249675071748192496708888803 (sumC l), l⟩ : St))).all (z1039654781m3933m12F 12) = true := all_of_eq z1039654781m3933m12R_eq z1039654781m3933m12Done_lit
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zBranch9 : RootFree 1039654781 (inpA 3933) 12 [34905131040,17452565520,8726282760,4363141380,1090785345,1056964608,16515072,258048,63] := prove_rootFreeS (M:=1039654781) (target:=701567084) (ngoal:=338087697) (m60:=0xfffffffffffffffffffffffffffffffffffffff) (guard:=43210459291547741392174553324668979232) (binit:=49962088485249675071748192496708888803) (K:=12) (lanes:=z1039654781m3933m12L) (A:=inpA 3933) (by decide +kernel) (bc (liftD (M:=7604061) (a:=3933) d7604061m1865m8 (by decide +kernel)) (bc (liftD (M:=14945913) (a:=3933) d14945913m3657m8 (by decide +kernel)) (bc (liftD (M:=1022611260) (a:=3933) d1022611260m3869m9 (by decide +kernel)) (bc (liftD (M:=889412981) (a:=3933) d889412981m3413m8 (by decide +kernel)) (bc (liftD (M:=486659933) (a:=3933) d486659933m1877m8 (by decide +kernel)) (bc (liftD (M:=835132480) (a:=3933) d835132480m3164m7 (by decide +kernel)) (bc (liftD (M:=3408717) (a:=3933) d3408717m841m6 (by decide +kernel)) (bc (liftD (M:=766774080) (a:=3933) d766774080m2904m6 (by decide +kernel)) (bc (liftD (M:=954437120) (a:=3933) d954437120m3612m6 (by decide +kernel)) (bc (liftD (M:=494262080) (a:=3933) d494262080m1884m8 (by decide +kernel)) (bc (liftD (M:=5506389) (a:=3933) d5506389m1353m6 (by decide +kernel)) (bc (liftD (M:=630458725) (a:=3933) d630458725m2393m6 (by decide +kernel)) (bc (liftD (M:=237177) (a:=3933) d237177m3653m6 (by decide +kernel)) (bc (liftD (M:=477103900) (a:=3933) d477103900m1817m6 (by decide +kernel)) (bc (liftD (M:=15179328) (a:=3933) d15179328m3660m6 (by decide +kernel)) (bc (liftD (M:=889195893) (a:=3933) d889195893m3409m6 (by decide +kernel)) (bc (liftD (M:=494143296) (a:=3933) d494143296m1880m6 (by decide +kernel)) (bc (liftD (M:=834931825) (a:=3933) d834931825m3161m7 (by decide +kernel)) (bc (liftD (M:=14913080) (a:=3933) d14913080m3597m6 (by decide +kernel)) (bc (liftD (M:=10750569) (a:=3933) d10750569m2633m6 (by decide +kernel)) (bc (liftD (M:=486541149) (a:=3933) d486541149m1873m6 (by decide +kernel)) ball_nil))))))))))))))))))))) z1039654781m3933m12Done
lemma zBranch8 : RootFree 1039654781 (inpA 3933) 12 [17452565520,8726282760,4363141380,1090785345,1056964608,16515072,258048,63] :=
  rootFree_split 34905131040 (A' := inpA 1885) (by decide +kernel) (rootFree_of_subRefuteFrom [17452565520,8726282760,4363141380,1090785345,1056964608,16515072,258048,63] d1039654781m1885m12) zBranch9
lemma zBranch7 : RootFree 1039654781 (inpA 3933) 12 [8726282760,4363141380,1090785345,1056964608,16515072,258048,63] :=
  rootFree_split 17452565520 (A' := inpA 2909) (by decide +kernel) (rootFree_of_subRefuteFrom [8726282760,4363141380,1090785345,1056964608,16515072,258048,63] d1039654781m2909m12) zBranch8
lemma zBranch6 : RootFree 1039654781 (inpA 3933) 12 [4363141380,1090785345,1056964608,16515072,258048,63] :=
  rootFree_split 8726282760 (A' := inpA 3421) (by decide +kernel) (rootFree_of_subRefuteFrom [4363141380,1090785345,1056964608,16515072,258048,63] d1039654781m3421m12) zBranch7
lemma zBranch5 : RootFree 1039654781 (inpA 3933) 12 [1090785345,1056964608,16515072,258048,63] :=
  rootFree_split 4363141380 (A' := inpA 3677) (by decide +kernel) (rootFree_of_subRefuteFrom [1090785345,1056964608,16515072,258048,63] d1039654781m3677m12) zBranch6
lemma zBranch4 : RootFree 1039654781 (inpA 3933) 12 [1056964608,16515072,258048,63] :=
  rootFree_split 1090785345 (A' := inpA 3869) (by decide +kernel) (rootFree_of_subRefuteFrom [1056964608,16515072,258048,63] d1039654781m3869m12) zBranch5
lemma zBranch3 : RootFree 1039654781 (inpA 3933) 12 [16515072,258048,63] :=
  rootFree_split 1056964608 (A' := inpA 3917) (by decide +kernel) (rootFree_of_subRefuteFrom [16515072,258048,63] d1039654781m3917m12) zBranch4
lemma zBranch2 : RootFree 1039654781 (inpA 3933) 12 [258048,63] :=
  rootFree_split 16515072 (A' := inpA 3925) (by decide +kernel) (rootFree_of_subRefuteFrom [258048,63] d1039654781m3925m12) zBranch3
lemma zBranch1 : RootFree 1039654781 (inpA 3933) 12 [63] :=
  rootFree_split 258048 (A' := inpA 3929) (by decide +kernel) (rootFree_of_subRefuteFrom [63] d1039654781m3929m12) zBranch2
lemma zBranch0 : RootFree 1039654781 (inpA 3933) 12 [] :=
  rootFree_split 63 (A' := inpA 3932) (by decide +kernel) (rootFree_of_subRefuteFrom [] d1039654781m3932m12) zBranch1
lemma d1039654781m3933m12 : Deny 1039654781 3933 12 := subRefuteFrom_of_rootFree zBranch0

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem rootFromThree
    (h1 : Deny 1073741823 4063 12)
    (h2 : Deny 1039654781 3933 12)
    (h3 : Deny 528349151 1885 12) : SubRefute 68719476735 13 := by
  have all1 : Deny 1073741823 4095 12 := liftD h1 (by decide +kernel)
  have all2 : Deny 68719472703 4095 12 := symm_duplicate_rows all1
  have leaf : Deny 68719476735 1885 13 := clashD (i := 1) (j := 5) (by decide +kernel)
  have c5 : Deny 68719476735 3933 13 :=
    cutD (w := 34905131040) leaf h3 (by decide +kernel)
  have c1 : Deny 68719476735 4061 13 :=
    cutD (w := 2181570690) c5 h2 (by decide +kernel)
  have r5 : Deny 68719476735 4093 13 :=
    cutD (w := 67645734912) c1 all1 (by decide +kernel)
  have r1 : Deny 68719476735 4095 13 :=
    cutD (w := 4032) r5 all2 (by decide +kernel)
  exact r1

theorem circuitImpossible (main_refute : SubRefute 68719476735 13) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hNot : PEqualNP.NotBracket.notCount C ≤ 1)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (1775833196 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs (notCount_eq_filter C ▸ hNot)
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨GateOp.and, [3, 6]⟩,
    ⟨GateOp.or, [0, 9]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.and, [10, 2]⟩,
    ⟨GateOp.or, [6, 3]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.and, [15, 19]⟩,
    ⟨GateOp.or, [21, 20]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.or, [18, 22]⟩,
    ⟨GateOp.or, [24, 23]⟩], 25⟩

theorem witnessProperties : PEqualNP.MetaComplexity.FanInTwo wit ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit ∧
    PEqualNP.NotBracket.notCount wit ≤ 1 ∧ wit.size = 14 ∧
    PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1775833196 (6 * i.val + j.val)) wit := by
  exact ⟨by simp [PEqualNP.MetaComplexity.FanInTwo, wit], by decide, by decide, by decide, by decide +kernel⟩

theorem globalLower : SubRefute 68719476735 13 := rootFromThree d1073741823m4063m12 d1039654781m3933m12 d528349151m1885m12
end PEqualNP.Outside.V_meta_124686__k14_aux

theorem PEqualNP.Outside.V_meta_124686__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1775833196 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1775833196 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  obtain ⟨hb, he, hn, hs, hr⟩ := PEqualNP.Outside.V_meta_124686__k14_aux.witnessProperties
  refine ⟨⟨PEqualNP.Outside.V_meta_124686__k14_aux.wit, hb, he, hn, hs.le, hr⟩, ?_⟩
  intro C hF _ hNot hRep
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124686__k14_aux.circuitImpossible PEqualNP.Outside.V_meta_124686__k14_aux.globalLower C (fun g hg => ⟨(hF g hg).1, (hF g hg).2⟩) (by omega) hNot hRep
