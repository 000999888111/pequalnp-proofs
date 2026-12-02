import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Sublists
import Mathlib.Tactic
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124683__k14.Foudress


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → ℕ → Finset α → Prop
  | 0, _, av => goal ∈ av
  | k + 1, nu, av => build k nu av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k nu (insert z av)) ∨
      (∃ nu', nu = nu' + 1 ∧ ∃ a ∈ av, ∃ z ∈ uop a, build k nu' (insert z av))

def reachAv : ℕ → ℕ → Finset α → Finset α → Prop
  | 0, 0, av0, av => av ⊆ av0
  | 0, _ + 1, _, _ => False
  | u + 1, nu, av0, av => reachAv u nu av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u nu (insert z av0) av) ∨
      (∃ nu', nu = nu' + 1 ∧ ∃ a ∈ av0, ∃ z ∈ uop a, reachAv u nu' (insert z av0) av)

def stepOk (isU : Bool) (A : Finset α) (z : α) : Prop :=
  if isU then (∃ a, A = {a} ∧ z ∈ uop a) else (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b)

def liveStep (s : Finset α) (isU : Bool) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop isU A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : ℕ → List α → Finset α → Prop
  | _, [], s => s = {goal}
  | nu, z :: zs, s => ∃ s' isU, liveStep bop uop s isU z s' ∧
      if isU then (∃ nu', nu = nu' + 1 ∧ liveTrace nu' zs s') else liveTrace nu zs s'

variable {bop uop goal}

theorem build_mono {k n nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) (hle : k ≤ n) :
    build bop uop goal n nu av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_mono_u {k nu mu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) (hle : nu ≤ mu) :
    build bop uop goal k mu av := by
  induction k generalizing nu mu av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hle)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail hle⟩)
    · obtain ⟨mu', rfl⟩ : ∃ mu', mu = mu' + 1 := ⟨mu - 1, by omega⟩
      exact Or.inr (Or.inr ⟨mu', rfl, a, ha, z, hz, ih tail (by omega)⟩)

theorem build_cap_k {k nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) :
    build bop uop goal k k av := by
  induction k generalizing nu av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨_, _, a, ha, z, hz, tail⟩
    · exact Or.inl (build_mono_u (ih skip) (Nat.le_succ k))
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, build_mono_u (ih tail) (Nat.le_succ k)⟩)
    · exact Or.inr (Or.inr ⟨k, rfl, a, ha, z, hz, ih tail⟩)

theorem build_subset {k nu : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k nu av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k nu av2 := by
  induction k generalizing nu av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', hnu, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u nu : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u nu av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u nu av0 av2 := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact hsub.trans h
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', hnu, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u nu_u m nu_m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u nu_u av0 av) (hb : build bop uop goal m nu_m av) :
    build bop uop goal (u + m) (nu_u + nu_m) av0 := by
  induction u generalizing nu_u av0 with
  | zero =>
    cases nu_u with
    | zero => simpa using build_subset hb hr
    | succ _ => exact False.elim hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · rw [Nat.succ_add]
      exact Or.inr (Or.inr ⟨nu' + nu_m, rfl, a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av) :
    reachAv bop uop (u + 1) nu av0 av := Or.inl h

theorem reachAv_snoc_bop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) nu av0 (insert z av) := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨nu', hnu, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) (nu + 1) av0 (insert z av) := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact Or.inr (Or.inr ⟨0, rfl, a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨nu', rfl, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu' + 1, rfl, x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u nu : ℕ} {av0 s s' : Finset α} {isU : Bool} {z : α}
    (hr : reachAv bop uop u nu av0 s) (hs : liveStep bop uop s isU z s') :
    reachAv bop uop (u + 1) (nu + if isU then 1 else 0) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  cases isU
  · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
    rcases hok with ⟨a, b, hab, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · simp only [stepOk, ↓reduceIte] at hok
    rcases hok with ⟨a, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem liveTrace_mono_u {nu mu : ℕ} {zs : List α} {s : Finset α}
    (h : liveTrace bop uop goal nu zs s) (hle : nu ≤ mu) :
    liveTrace bop uop goal mu zs s := by
  induction zs generalizing nu mu s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', isU, hst, htl⟩
    cases isU
    · exact ⟨s', false, hst, ih htl hle⟩
    · rcases htl with ⟨nu', rfl, htl'⟩
      obtain ⟨mu', rfl⟩ : ∃ mu', mu = mu' + 1 := ⟨mu - 1, by omega⟩
      exact ⟨s', true, hst, ⟨mu', rfl, ih htl' (by omega)⟩⟩

theorem compress_trace {k nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal nu zs s := by
  induction k generalizing nu av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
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
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest, false,
          ⟨{a, b}, rest, ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, liveTrace_mono_u htr (Nat.le_succ nu')⟩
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
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest, true,
          ⟨{a}, rest, ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, nu', rfl, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) :
    build bop uop goal zs.length nu s := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset (ih htl) hsub⟩)
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, htl'⟩
      exact Or.inr (Or.inr ⟨nu', rfl, a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset (ih htl') hsub⟩)

theorem liveTrace_card {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht : (insert z rest).card ≤ zs.length + 1 := by
      cases isU
      · exact ih htl
      · rcases htl with ⟨nu', _, htl'⟩; exact ih htl'
    rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, _, rfl, _⟩
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, _⟩
      simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ : ∃ w ∈ insert z rest, D w := by
      cases isU
      · exact ih htl
      · rcases htl with ⟨_, _, htl'⟩; exact ih htl'
    rcases Finset.mem_insert.mp hw with rfl | hw
    · cases isU
      · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
        rcases hok with ⟨a, b, _, rfl, hz⟩
        rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · simp only [stepOk, ↓reduceIte] at hok
        rcases hok with ⟨a, rfl, hz⟩
        exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_zero_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal 0 zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hok with ⟨a, b, _, rfl, hz⟩
        rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · rcases htl with ⟨_, h0, _⟩; simp at h0

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, _, rfl, hz⟩
      have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, _⟩
      rcases htl with ⟨_, _, htl'⟩
      have ht := liveTrace_card htl'; rw [Finset.card_insert_of_notMem hzr] at ht
      simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPor (ls : ℕ) (s : Finset ℕ) (isU : Bool) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop isU A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor : ℕ → ℕ → List ℕ → Finset ℕ → Prop
  | _, _, [], s => s = {goal}
  | nu, ls, z :: zs, s => ∃ s' isU, liveStepPor bop uop ls s isU z s' ∧
      if isU then (∃ nu', nu = nu' + 1 ∧ livePor nu' z zs s') else livePor nu z zs s'

variable {bop uop goal}

theorem livePor_to_trace {nu ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal nu ls zs s) :
    liveTrace bop uop goal nu zs s := by
  induction zs generalizing nu ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    cases isU
    · exact ⟨s', false, ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
    · rcases htl with ⟨nu', rfl, htl'⟩
      exact ⟨s', true, ⟨A, rest, hok, hz, hs, hs'⟩, nu', rfl, ih htl'⟩

lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {u1 u2 : Bool} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 u1 z1 s1) (h2 : liveStep bop uop s1 u2 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 u2 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' u1 z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 u2 z2 sm ∧ liveStep bop uop sm u1 z1 s2) := by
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

def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → ℕ → Finset ℕ → ℕ → Finset ℕ → Prop
  | [], nu0, s0, nu1, s => nu1 = nu0 ∧ s = s0
  | z :: zs, nu0, s0, nu2, s2 => ∃ sm isU nu1, liveStep bop uop s0 isU z sm ∧
      (if isU then nu0 = nu1 + 1 else nu1 = nu0) ∧ traceReach bop uop zs nu1 sm nu2 s2

lemma traceReach_append {p q : List ℕ} {nu0 nu1 nu2 : ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : traceReach bop uop q nu1 s1 nu2 s2) :
    traceReach bop uop (p ++ q) nu0 s0 nu2 s2 := by
  induction p generalizing nu0 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, isU, nu', hs, hnu, htr⟩
    exact ⟨sm, isU, nu', hs, hnu, ih htr⟩

lemma traceReach_snoc {p : List ℕ} {nu0 nu1 nu2 : ℕ} {s0 s1 s2 : Finset ℕ} {isU : Bool} {z : ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : liveStep bop uop s1 isU z s2)
    (hnu : if isU then nu1 = nu2 + 1 else nu2 = nu1) :
    traceReach bop uop (p ++ [z]) nu0 s0 nu2 s2 :=
  traceReach_append h1 ⟨s2, isU, nu2, h2, hnu, rfl, rfl⟩

lemma traceReach_to_liveTrace {p q : List ℕ} {nu0 nu1 : ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : liveTrace bop uop goal nu1 q s1) :
    liveTrace bop uop goal nu0 (p ++ q) s0 := by
  induction p generalizing nu0 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, isU, nu', hs, hnu, htr⟩
    cases isU
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnu; subst hnu
      exact ⟨sm, false, hs, ih htr⟩
    · simp only [↓reduceIte] at hnu
      exact ⟨sm, true, hs, nu', hnu, ih htr⟩

lemma traceReach_reachAv {p : List ℕ} {nu0 nu1 : ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p nu0 s0 nu1 s) :
    ∃ nu_u : ℕ, nu_u + nu1 = nu0 ∧ reachAv bop uop p.length nu_u av0 s := by
  have h0 : reachAv bop uop 0 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u nu_u nua : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u nu_u av0 s1 → traceReach bop uop p nua s1 nu1 s2 →
      ∃ nu_v : ℕ, nu_v + nu1 = nu_u + nua ∧ reachAv bop uop (u + p.length) nu_v av0 s2 := by
    intro p; induction p with
    | nil =>
      intro u nu_u nua s1 s2 hr ⟨rfl, rfl⟩
      exact ⟨nu_u, rfl, by simpa using hr⟩
    | cons z p ih =>
      intro u nu_u nua s1 s2 hr ⟨sm, isU, nub, hst, hnu, htr⟩
      have hr' := liveStep_reachAv hr hst
      obtain ⟨nu_v, heq, hres⟩ := ih (u + 1) (nu_u + if isU then 1 else 0) nub sm s2 hr' htr
      refine ⟨nu_v, ?_, by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres⟩
      cases isU <;> simp at hnu heq ⊢ <;> omega
  obtain ⟨nu_u, heq, hres⟩ := go p 0 0 nu0 s0 s h0 h
  exact ⟨nu_u, by omega, by simpa using hres⟩

lemma suffix_por_of_min {t nu0 : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal nu0 zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal nu0 ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (nu : ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx nu0 s0 nu s →
      liveTrace bop uop goal nu sfx s →
      livePor bop uop goal nu (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx nu s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx nu s heq_full hlen hreach htr
    rcases htr with ⟨s_next, u2, hst2, htl⟩
    obtain ⟨nu_tl, hnu2, htr_tl⟩ : ∃ nu_tl : ℕ, (if u2 then nu = nu_tl + 1 else nu_tl = nu) ∧ liveTrace bop uop goal nu_tl sfx s_next := by
      cases u2
      · exact ⟨nu, rfl, htl⟩
      · rcases htl with ⟨nu', rfl, htl'⟩; exact ⟨nu', rfl, htl'⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s u2 z2 s_next := by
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
        have hsplit : ∃ nu_p s_prev u1, traceReach bop uop prev_rev.reverse nu0 s0 nu_p s_prev ∧
            liveStep bop uop s_prev u1 z1 s ∧ (if u1 then nu_p = nu + 1 else nu = nu_p) := by
          rw [hp] at hreach
          have go : ∀ L (nu_cur : ℕ) (s_cur : Finset ℕ),
              traceReach bop uop (L ++ [z1]) nu_cur s_cur nu s →
              ∃ nu_p s_prev u1, traceReach bop uop L nu_cur s_cur nu_p s_prev ∧
                liveStep bop uop s_prev u1 z1 s ∧ (if u1 then nu_p = nu + 1 else nu = nu_p) := by
            intro L; induction L with
            | nil =>
              intro nu_cur s_cur hr
              simp only [List.nil_append] at hr
              rcases hr with ⟨sm, u1, nu1, hs1, hnu1, hsm⟩
              rcases hsm with ⟨rfl, rfl⟩
              exact ⟨nu_cur, s_cur, u1, ⟨rfl, rfl⟩, hs1, by cases u1 <;> simp at hnu1 ⊢ <;> omega⟩
            | cons u us ihp =>
              intro nu_cur s_cur hr
              rcases hr with ⟨sm, uu, nuu, hsu, hnuu, htr_u⟩
              obtain ⟨nu_p, s_prev, u1, htr_p, hst1, hnu1⟩ := ihp nuu sm htr_u
              exact ⟨nu_p, s_prev, u1, ⟨sm, uu, nuu, hsu, hnuu, htr_p⟩, hst1, hnu1⟩
          exact go prev_rev.reverse nu0 s0 hreach
        obtain ⟨nu_p, s_prev, u1, hr_prev, hst1, hnu1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · obtain ⟨nu_u, hnu_u, hr_av0⟩ := traceReach_reachAv hs0 hr_prev
          have hr_av := reachAv_subset_right hr_av0 hs'sub
          have htr_short : liveTrace bop uop goal nu_p (z1 :: sfx) s' := by
            cases u1
            · rw [← hnu1]; refine ⟨s_next, false, hst_short, liveTrace_mono_u htr_tl (by cases u2 <;> simp at hnu2 <;> omega)⟩
            · refine ⟨s_next, true, hst_short, nu, hnu1, liveTrace_mono_u htr_tl (by cases u2 <;> simp at hnu2 <;> omega)⟩
          have hb_tl : build bop uop goal (1 + sfx.length) nu_p s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) nu0 av0 := by
            simpa [hnu_u] using reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have hnu_swap : ∃ nu_m, (if u2 then nu_p = nu_m + 1 else nu_m = nu_p) ∧ (if u1 then nu_m = nu_tl + 1 else nu_tl = nu_m) := by
            cases u1 <;> cases u2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnu1 hnu2 ⊢
            · exact ⟨nu_p, rfl, by omega⟩
            · exact ⟨nu_tl, by omega, rfl⟩
            · exact ⟨nu_p, rfl, by omega⟩
            · exact ⟨nu_tl + 1, by omega, rfl⟩
          obtain ⟨nu_m, hnu_a, hnu_b⟩ := hnu_swap
          have htr_sub : liveTrace bop uop goal nu_p (z2 :: z1 :: sfx) s_prev := by
            cases u2 <;> cases u1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnu_a hnu_b ⊢
            · exact ⟨sm, false, hst_a, s_next, false, hst_b, hnu_a ▸ hnu_b ▸ htr_tl⟩
            · exact ⟨sm, false, hst_a, s_next, true, hst_b, nu_tl, hnu_a ▸ hnu_b, htr_tl⟩
            · exact ⟨sm, true, hst_a, nu_m, hnu_a, s_next, false, hst_b, hnu_b ▸ htr_tl⟩
            · exact ⟨sm, true, hst_a, nu_m, hnu_a, s_next, true, hst_b, nu_tl, hnu_b, htr_tl⟩
          have htr_ys : liveTrace bop uop goal nu0 ys s0 :=
            traceReach_to_liveTrace hr_prev htr_sub
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) nu0 s0 nu_tl s_next :=
      traceReach_snoc hreach hst2 (by cases u2 <;> simp at hnu2 ⊢ <;> omega)
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) nu_tl s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    cases u2
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnu2; subst hnu2
      exact ⟨s_next, false, hpor2, htl_por⟩
    · simp only [↓reduceIte] at hnu2
      exact ⟨s_next, true, hpor2, nu_tl, hnu2, htl_por⟩

theorem exists_min_por {k nu : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k nu av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal nu 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal nu zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal nu zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal nu zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal nu xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] nu s rfl hzs_len ⟨rfl, rfl⟩ htr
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
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31) :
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
    ∀ {nu : ℕ} (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target nu zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m nu_m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧ nu_m ≤ nu ∧
        build (bopM M') (uopM M') (target &&& M') m nu_m av := by
  intro nu zs; induction zs generalizing nu with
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
    refine ⟨0, 0, by simp [hfc], Nat.zero_le _, ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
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
        obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', num', ?_, hnum', hb'⟩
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
          obtain ⟨m', num', hm', hnum', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', num', by simp only [List.length_cons]; omega, hnum', hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', num', hm', hnum', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, num', by simp only [List.length_cons]; omega, hnum',
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, htl'⟩
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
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
        obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl' hinv'
        exact ⟨m', num', by simp only [List.length_cons]; omega, Nat.le_trans hnum' (Nat.le_succ _), hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl' hinv'
          exact ⟨m', num', by simp only [List.length_cons]; omega, Nat.le_trans hnum' (Nat.le_succ _), hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl' hinv'
          exact ⟨m' + 1, num' + 1, by simp only [List.length_cons]; omega, Nat.succ_le_succ hnum',
            Or.inr (Or.inr ⟨num', rfl, a', ha', z &&& M', hz', hb'⟩)⟩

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

def reach1W (allowU : Bool) (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) allowU))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (allowU : Bool) (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) allowU))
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
               allowU)))))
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

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmPostCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) false
              (st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
               st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
               st (Nat.lor x y) fun zc =>
               st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
                 Bool.rec (motive := fun _ => Bool) false
                   (Bool.rec (motive := fun _ => Bool)
                     (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
                      st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
                      st (Nat.xor zlo zhi) fun zs1 =>
                      st (Nat.land zlo zs1) fun zs0 =>
                      st (Nat.lor pmPostCut (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
                         let withRest := fun f => revK mid post fun m => revK pre m f
                         let z : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
                         orB
                           (Bool.rec (motive := fun _ => Bool) false
                             (Bool.rec (motive := fun _ => Bool) false
                               (withRest fun r => callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (z :: r))
                               (Nat.beq baseZ m60))
                             (Nat.ble (Nat.sub sz 1) maxNext))
                         (orB
                           (Bool.rec (motive := fun _ => Bool) false
                             (st (Nat.sub pz0 a.c) fun pza =>
                               Bool.rec (motive := fun _ => Bool) false
                                 (Bool.rec (motive := fun _ => Bool) false
                                   (withRest fun r => callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (z :: a :: r))
                                   (Nat.beq (Nat.lor baseZ sa) m60))
                                 (Nat.beq (Nat.land pza guard) guard))
                             (Nat.ble sz maxNext))
                         (orB
                           (Bool.rec (motive := fun _ => Bool) false
                             (st (Nat.sub pz0 b.c) fun pzb =>
                               Bool.rec (motive := fun _ => Bool) false
                                 (Bool.rec (motive := fun _ => Bool) false
                                   (withRest fun r => callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (z :: b :: r))
                                   (Nat.beq (Nat.lor baseZ sb) m60))
                                 (Nat.beq (Nat.land pzb guard) guard))
                             (Nat.ble sz maxNext))
                           (Bool.rec (motive := fun _ => Bool) false
                             (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
                               Bool.rec (motive := fun _ => Bool) false
                                 (withRest fun r => callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (z :: a :: b :: r))
                                 (Nat.beq (Nat.land pzab guard) guard))
                             (Nat.ble (Nat.succ sz) maxNext)))))
                     false (memW tt ws))
                   (Nat.beq (Nat.land pz0 guard) guard))
              (porOk ls a.tt b.tt tt))
            false (Nat.beq tt b.tt))
          false (Nat.beq tt a.tt))
        false (Nat.beq tt cell))
      false (Nat.beq tt 0)

def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
      st (Nat.lor pmCut (ncuts d post)) fun pmPostCut =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmPostCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmPostCut pre mid post false))
    rem mid pmCut

def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (prePostCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz a.c) fun pz0 =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (let zs0 := Nat.land a.hi a.s1
             let z : W := ⟨tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, zs0, a.s1, a.b, a.a, a.c⟩
             orB
                  (Bool.rec (motive := fun _ => Bool) false
                    (Bool.rec (motive := fun _ => Bool) false
                      (revK pre post fun r => callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (z :: r))
                      (Nat.beq (Nat.lor prePostCut (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) m60))
                    (Nat.ble sz maxNext))
                  (Bool.rec (motive := fun _ => Bool) false
                    (st (Nat.sub pz0 a.c) fun pza =>
                      Bool.rec (motive := fun _ => Bool) false
                        (revK pre post fun r => callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (z :: a :: r))
                        (Nat.beq (Nat.land pza guard) guard))
                    (Nat.ble (Nat.succ sz) maxNext)))
            (isFreshW cell tt ws))
          (Nat.beq (Nat.land pz0 guard) guard))
      (porOk1 ls a.tt tt)

def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a (Nat.lor preCut (ncuts d post)) pre post))
    rem pre preCut

def stepF (cell target m60 guard : ℕ) (nk : ℕ) (nextB nextU : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz nextB ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz nextU ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz nextB ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def stepF0 (cell target m60 guard : ℕ) (nk : ℕ) (nextB : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz nextB ws ws [] 0)
          (Nat.beq (ncuts false ws) m60))

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
    (fun _ _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
        (fun nu _ _ ws => reach1W (!Nat.beq nu 0) target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
            (fun nu _ _ ws => reach2W (!Nat.beq nu 0) cell target ngoal ws)
            (fun k2 _ nu ls pz ws =>
              Bool.rec (motive := fun _ => Bool)
                (st (Nat.sub nu 1) fun nu1 =>
                  stepF cell target m60 guard (Nat.succ (Nat.succ k2)) (ih nu) (ih nu1) ls pz ws)
                (stepF0 cell target m60 guard (Nat.succ (Nat.succ k2)) (ih 0) ls pz ws)
                (Nat.beq nu 0))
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
  if Nat.beq tt 0 || Nat.beq tt cell || Nat.beq tt a.tt || Nat.beq tt b.tt then [] else
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if memW tt ws then [] else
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

def kidsLB (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

def kidsLU (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then []
  else kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

def kidsL0 (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq (ncuts false st0.ws) m60 then
    kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
  else []

lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb (Nat.lor pmCut (ncuts d post)) pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases Nat.beq (Nat.land a.tt b.tt) 0 <;> simp only [Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true, List.any_nil]
    cases Nat.beq (Nat.land a.tt b.tt) cell <;> simp only [Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true, List.any_nil]
    cases Nat.beq (Nat.land a.tt b.tt) a.tt <;> simp only [Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true, List.any_nil]
    cases Nat.beq (Nat.land a.tt b.tt) b.tt <;> simp only [↓reduceIte, Bool.false_eq_true, List.any_nil]
    cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases memW (Nat.land a.tt b.tt) ws
        · simp only [↓reduceIte, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
        · simp
  · cases Nat.beq (Nat.lor a.tt b.tt) 0 <;> simp only [Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true, List.any_nil]
    cases Nat.beq (Nat.lor a.tt b.tt) cell <;> simp only [Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true, List.any_nil]
    cases Nat.beq (Nat.lor a.tt b.tt) a.tt <;> simp only [Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true, List.any_nil]
    cases Nat.beq (Nat.lor a.tt b.tt) b.tt <;> simp only [↓reduceIte, Bool.false_eq_true, List.any_nil]
    cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases memW (Nat.lor a.tt b.tt) ws
        · simp only [↓reduceIte, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
        · simp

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
      st (Nat.lor pmCut (ncuts d post)) (fun pmPostCut =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmPostCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmPostCut pre mid post false))) = _
    rw [st_eq, st_eq, brec, brec, ih, bOne_eq, bOne_eq]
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
    uOne cell m60 guard d maxNext sz ls pz next ws a (Nat.lor preCut (ncuts d post)) pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne kidsUOne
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
      (uOne cell m60 guard d maxNext sz ls pz next ws a (Nat.lor preCut (ncuts d post)) pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (nextB nextU : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk nextB nextU st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsLB cell m60 guard nk st0).any (fun s => nextB s.ls s.pz s.ws) ||
        (kidsLU cell m60 guard nk st0).any (fun s => nextU s.ls s.pz s.ws)) := by
  unfold stepF kidsLB kidsLU
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq, Bool.or_assoc]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem stepF0_eq (cell target m60 guard : ℕ) (nk : ℕ) (nextB : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF0 cell target m60 guard nk nextB st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL0 cell m60 guard nk st0).any (fun s => nextB s.ls s.pz s.ws)) := by
  unfold stepF0 kidsL0
  simp only [st_eq, orB_eq, brec, bOuter_eq]
  congr 1
  cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (cell target ngoal m60 guard k nu : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (hB : ((L.flatMap (if Nat.beq nu 0 then kidsL0 cell m60 guard (k + 2) else kidsLB cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) nu s.ls s.pz s.ws)) = true)
    (hU : (if Nat.beq nu 0 then true else (L.flatMap (kidsLU cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) s.ls s.pz s.ws)) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) nu s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  cases hnu : Nat.beq nu 0
  · change Bool.not (Bool.rec (motive := fun _ => Bool)
      (st (Nat.sub nu 1) fun nu1 =>
        stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) nu) (noptF cell target ngoal m60 guard (k + 2) nu1) s.ls s.pz s.ws)
      (stepF0 cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) 0) s.ls s.pz s.ws)
      (Nat.beq nu 0)) = true
    rw [hnu]; simp only [Bool.not_eq_true', st_eq]
    rw [stepF_eq, hng, Bool.false_or]
    cases hb : (kidsLB cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) nu c.ls c.pz c.ws)
    · cases hu : (kidsLU cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) c.ls c.pz c.ws)
      · rfl
      · exfalso
        obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp hu
        simp only [hnu, Bool.false_eq_true, ↓reduceIte] at hU
        have hm : c ∈ L.flatMap (kidsLU cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
        have hce := List.all_eq_true.mp hU c hm
        change (!noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) c.ls c.pz c.ws) = true at hce
        rw [show Nat.sub nu 1 = nu - 1 from rfl] at hnc hce
        simp [hnc] at hce
    · exfalso
      obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp hb
      simp only [hnu, Bool.false_eq_true, ↓reduceIte] at hB
      have hm : c ∈ L.flatMap (kidsLB cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
      have := List.all_eq_true.mp hB c hm
      simp [hnc] at this
  · change Bool.not (Bool.rec (motive := fun _ => Bool)
      (st (Nat.sub nu 1) fun nu1 =>
        stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) nu) (noptF cell target ngoal m60 guard (k + 2) nu1) s.ls s.pz s.ws)
      (stepF0 cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) 0) s.ls s.pz s.ws)
      (Nat.beq nu 0)) = true
    rw [hnu]; simp only [Bool.not_eq_true']
    rw [stepF0_eq, hng, Bool.false_or]
    cases h : (kidsL0 cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) 0 c.ls c.pz c.ws)
    · rfl
    · exfalso
      obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
      simp only [hnu, ↓reduceIte] at hB
      have hm : c ∈ L.flatMap (kidsL0 cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
      have := List.all_eq_true.mp hB c hm
      have hnu0 : nu = 0 := Nat.beq_eq.mp hnu
      simp [hnu0, hnc] at this

def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws

def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)

def selectWires : List W → ℕ → List W
  | [], _ => []
  | w :: ws, bits =>
    let tail := selectWires ws (bits >>> 1)
    if bits.testBit 0 then w :: tail else tail

def rootsFromMasks (inpw : List W) (binit : ℕ) (masks : List ℕ) : List St :=
  masks.map fun bits =>
    let ws := selectWires inpw bits
    ⟨0, Nat.sub binit (sumC ws), ws⟩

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
    {nu : ℕ} {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) :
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
    {nu k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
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
    obtain ⟨t, ht, hd⟩ := liveTrace_zero_separates (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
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
    ∀ {nu : ℕ} (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target nu zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro nu zs; induction zs generalizing nu with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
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
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', _, htl'⟩
      have htcard := liveTrace_card htl'; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a rest := by rw [hs]; ext x; simp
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
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl' ht_eq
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
    {nu k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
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

lemma reach1W_complete {M target : ℕ} {nu : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W (!Nat.beq nu 0) target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have htl' : insert z rest = {target} := by
      cases isU
      · exact htl
      · rcases htl with ⟨_, _, htl'⟩; exact htl'
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl'
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl')
    subst hzg
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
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
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, _⟩
      have hnu_pos : Nat.beq (nu' + 1) 0 = false := rfl
      have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hnu_pos, hx, hae]

lemma reach2W_complete {M target : ℕ} {nu : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W (!Nat.beq nu 0) M target (M ^^^ target) ws = true := by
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
      rcases h with ⟨s1, u1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, htl1⟩
      obtain ⟨nu1, hnu1, s2, u2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl2⟩ :
          ∃ nu1, (if u1 then nu = nu1 + 1 else nu1 = nu) ∧
            ∃ s2 u2, liveStep (bopM M) (uopM M) (insert z1 rest1) u2 z2 s2 ∧
              (if u2 then ∃ nu2, nu1 = nu2 + 1 ∧ s2 = {target} else s2 = {target}) := by
        cases u1
        · rcases htl1 with ⟨s2, u2, hs2, htl2⟩
          cases u2
          · exact ⟨nu, rfl, s2, false, hs2, htl2⟩
          · rcases htl2 with ⟨nu2, rfl, htl2'⟩; exact ⟨nu2 + 1, rfl, s2, true, hs2, nu2, rfl, htl2'⟩
        · rcases htl1 with ⟨nu1, rfl, s2, u2, hs2, htl2⟩
          exact ⟨nu1, rfl, s2, u2, hs2, htl2⟩
      have htl : insert z2 rest2 = {target} := by
        cases u2
        · exact htl2
        · rcases htl2 with ⟨_, _, htl'⟩; exact htl'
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
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, _, _, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, hz1⟩
          have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            exfalso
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
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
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
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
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
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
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
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            rcases htl2 with ⟨nu2, hnu2, _⟩
            obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu2, hnu1.symm.trans hnu2⟩
            have hnu_pos : Nat.beq (nup + 1) 0 = false := rfl
            rw [hnu_pos]
            simp only [Bool.not_false, Bool.or_eq_true, Nat.beq_eq]
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, hz1⟩
          have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu1, hnu1⟩
            have hnu_pos : Nat.beq (nup + 1) 0 = false := rfl
            rw [hnu_pos]
            simp only [Bool.not_false, Bool.or_eq_true, Nat.beq_eq]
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
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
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
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hrcard : rest1.card = 1 := by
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
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, _⟩
            exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, _⟩
          exfalso
          have hrcard : rest1.card ≤ 1 := by
            cases u2
            · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
              rcases hok2 with ⟨u, v, huv, rfl, _⟩
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · simp only [stepOk, ↓reduceIte] at hok2
              rcases hok2 with ⟨u, rfl, _⟩
              have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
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

def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (nuL nu k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u nu_u : ℕ, ∃ av : Finset ℕ,
      nu_u + nu ≤ nuL ∧
      reachAv (bopM M_l) (uopM M_l) u nu_u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL : ℕ}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1))
    {nu k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes nuL nu k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, num, hm_le, hnum_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := build_mono_u (reachAv_build hr_av hb_m) (by omega : nu_u + num ≤ nuL)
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
    {nuL nu k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes nuL nu (k + 1) pz ws)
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
    LaneInv avM_fn lanes nuL nu k pz' cws ∧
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
      ∃ u' nu_u' : ℕ, ∃ av' : Finset ℕ,
        nu_u' + nu ≤ nuL ∧
        reachAv (bopM M_l) (uopM M_l) u' nu_u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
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
      · refine ⟨u + 1, nu_u, av, hnu_le, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, nu_u, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, hnu_le, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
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
      refine ⟨u, nu_u, av, hnu_le, hr_av, ?_, ?_⟩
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
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {nuL nu k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes nuL (nu + 1) (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes nuL nu k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' nu_u' : ℕ, ∃ av' : Finset ℕ,
        nu_u' + nu ≤ nuL ∧
        reachAv (bopM M_l) (uopM M_l) u' nu_u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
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
      · refine ⟨u + 1, nu_u, av, by omega, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, nu_u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, by omega, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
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
      refine ⟨u, nu_u, av, by omega, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', nu_u', av', hnu', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nuL : ℕ}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1))
    {nu k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes nuL nu (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target nu ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ isU : Bool, ∃ nu' : ℕ, ∃ c ∈
      (if Nat.beq nu 0 then kidsL0 M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩
       else if isU then kidsLU M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩
       else kidsLB M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩),
      (if isU then nu = nu' + 1 else nu' = nu) ∧
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes nuL nu' (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target nu' c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', isU, ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    obtain ⟨nu', hnu_eq, htl_por'⟩ : ∃ nu', (if isU then nu = nu' + 1 else nu' = nu) ∧
        livePor (bopM M) (uopM M) target nu' z zs' (insert z rest) := by
      cases isU
      · exact ⟨nu, rfl, htl_por⟩
      · rcases htl_por with ⟨nu', rfl, htl'⟩; exact ⟨nu', rfl, htl'⟩
    have htl_tr := livePor_to_trace htl_por'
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
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hnu_eq
      subst nu'
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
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
              LaneInv avM_fn lanes nuL nu (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target nu c.ls zs' (c.ws.map W.tt).toFinset := by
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
        have hstep_inv' : LaneInv avM_fn lanes nuL nu (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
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
          have hne_pre : (Nat.beq (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) 0 ||
              Nat.beq (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) M ||
              Nat.beq (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) a.tt ||
              Nat.beq (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) b.tt) = false := by
            have hza : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
            have hzb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
            have hzf : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by cases isOr <;> simp [hz_eq]
            rw [hzf]
            have h0 : Nat.beq z 0 = false := by cases h : Nat.beq z 0; rfl; exact absurd (Nat.beq_eq.mp h) hz_props.2.1
            have h1 : Nat.beq z M = false := by cases h : Nat.beq z M; rfl; exact absurd (Nat.beq_eq.mp h) hz_props.2.2
            have h2 : Nat.beq z a.tt = false := by cases h : Nat.beq z a.tt; rfl; exact absurd (Nat.beq_eq.mp h) hza
            have h3 : Nat.beq z b.tt = false := by cases h : Nat.beq z b.tt; rfl; exact absurd (Nat.beq_eq.mp h) hzb
            simp [h0, h1, h2, h3]
          have hmem_f : memW (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = false := by
            have hzf : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by cases isOr <;> simp [hz_eq]
            rw [hzf, memW_eq]
            cases hm : (ws.map W.tt).contains z
            · rfl
            · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp hm)) hout
          simp only [hne_pre, hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmem_f]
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
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por'⟩
      have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr hlt))
      cases hnu0 : Nat.beq nu 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold kidsLB; simp only [lenW_eq]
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
          obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair hcut_child
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
          · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
        · exfalso
          have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
          simp [h0] at hcut0
        · obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
          · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
              (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
      · have hnu0' : nu = 0 := Nat.beq_eq.mp hnu0
        unfold kidsL0; simp only [lenW_eq]
        have hcut_w : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true :=
          Nat.beq_eq.mpr (ncuts0_of_live_zero hp hwf (hnu0' ▸ htr))
        simp only [hcut_w, ↓reduceIte]
        have hcut_c : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := fun _ _ hwfc hfc =>
          ncuts0_of_live_zero hp hwfc (hnu0' ▸ (hfc ▸ htl_tr))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair hcut_c
          exact ⟨false, nu, c, hc, rfl, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_c
          exact ⟨false, nu, c, hc, rfl, rest_ex⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a_tt, rfl, hz⟩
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
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm (by simp only [↓reduceIte] at hnu_eq; subst hnu_eq; exact hinv) hge32 keepA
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
      have hnu_pos : Nat.beq nu 0 = false := by
        obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu', by simp at hnu_eq; exact hnu_eq⟩
        rfl
      have hmem_lu : ⟨z, cpz, cws⟩ ∈ kidsLU M m60 gd (k + 2) ⟨ls, pz, ws⟩ := by
        unfold kidsLU; simp only [lenW_eq]
        have hne_cap : Nat.beq ws.length (k + 4) = false := by
          cases hb : Nat.beq ws.length (k + 4)
          · rfl
          · have := Nat.beq_eq.mp hb; omega
        simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]; exact hmem_un
      simp only [hnu_pos, Bool.false_eq_true, ↓reduceIte]
      exact ⟨true, nu', ⟨z, cpz, cws⟩, hmem_lu, by simp at hnu_eq; exact hnu_eq, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por'⟩

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL : ℕ}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1)) :
    ∀ (k nu ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes nuL nu k pz ws →
      livePor (bopM M) (uopM M) target nu ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k nu ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro nu ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro nu ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro nu ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro nu ls pz zs ws hnd hwf hinv hpor hle
        change Bool.rec (motive := fun _ => Bool)
          (st (Nat.sub nu 1) fun nu1 =>
            stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
              (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) nu)
              (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) nu1) ls pz ws)
          (stepF0 M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) 0) ls pz ws)
          (Nat.beq nu 0) = true
        cases hnu0 : Nat.beq nu 0
        · dsimp only
          rw [st_eq]
          have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) nu)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) (Nat.sub nu 1)) ⟨ls, pz, ws⟩
          rw [hst]; simp only [Bool.or_eq_true]
          by_cases hg : ws.map W.tt = [target]
          · left; left; simp [isGoalW_eq, hg]
          · obtain ⟨isU, nu', c, hc, hnu_eq, zs', hle', hnc, hwfc, hinvc, hporc⟩ :=
              step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
            simp only [hnu0, Bool.false_eq_true, ↓reduceIte] at hc
            cases isU
            · simp only [Bool.false_eq_true, ↓reduceIte] at hc hnu_eq
              subst nu'
              left; right; rw [List.any_eq_true]
              exact ⟨c, hc, ih nu c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
            · simp only [↓reduceIte] at hc hnu_eq
              have hnu'_sub : Nat.sub nu 1 = nu' := by rw [hnu_eq]; rfl
              right; rw [List.any_eq_true]
              exact ⟨c, hc, hnu'_sub ▸ ih nu' c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
        · have hnu0' : nu = 0 := Nat.beq_eq.mp hnu0
          dsimp only
          have hst := stepF0_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) 0) ⟨ls, pz, ws⟩
          rw [hst]; simp only [Bool.or_eq_true]
          by_cases hg : ws.map W.tt = [target]
          · left; simp [isGoalW_eq, hg]
          · obtain ⟨isU, nu', c, hc, hnu_eq, zs', hle', hnc, hwfc, hinvc, hporc⟩ :=
              step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
            simp only [hnu0, ↓reduceIte] at hc
            have hnotU : isU = false := by
              cases isU
              · rfl
              · simp at hnu_eq; omega
            subst hnotU
            have hnu'0 : nu' = 0 := by simp at hnu_eq; omega
            subst hnu'0
            right; rw [List.any_eq_true]
            exact ⟨c, hc, ih 0 c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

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
def TARGET_FULL : ℕ := 1567445865

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k nu : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k nu (avM M)

lemma subRefute_cap_k {M k nu : ℕ} (h : SubRefute M k k) : SubRefute M k nu :=
  fun hb => h (build_cap_k hb)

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
  Nat.ble K 30 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 31) &&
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

def prependChoices {α : Type} (a : α) : List (List α) → List (List α)
  | [] => []
  | l :: ls => l :: (a :: l) :: prependChoices a ls

lemma prependChoices_eq {α : Type} (a : α) (ls : List (List α)) :
    prependChoices a ls = ls.flatMap (fun l => [l, a :: l]) := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp only [prependChoices, List.flatMap_cons, List.cons_append, List.nil_append, ih]

def enumerateSublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: ls => prependChoices a (enumerateSublists ls)

lemma enumerateSublists_eq {α : Type} (ls : List α) : enumerateSublists ls = ls.sublists := by
  induction ls with
  | nil => rfl
  | cons a ls ih => rw [enumerateSublists, prependChoices_eq, ih, List.sublists_cons, List.bind_eq_flatMap]

def localInputs (raw : List ℕ) (m : ℕ) : Finset ℕ :=
  (raw.map (· &&& m)).toFinset.filter (fun v => v ≠ 0 ∧ v ≠ m)

def localRefute (raw : List ℕ) (m k nu : ℕ) : Prop :=
  ¬ build (bopM m) (uopM m) (TARGET_FULL &&& m) k nu (localInputs raw m)

def checkInputs (raw : List ℕ) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 30 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 31) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  raw.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (raw.map (fun x => Nat.land x M)).contains w.tt)

def cutAssumptions (raw : List ℕ) (area value nu : ℕ) (cuts : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ cuts, p.1 &&& area = p.1 ∧ value &&& p.1 ≠ 0 ∧ value &&& p.1 ≠ p.1 ∧
    1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (value &&& p.1) (p.2 - 1) nu (localInputs raw p.1)

def feasibleBranch (raw : List ℕ) (area value : ℕ) (cuts : List (ℕ × ℕ)) (nuLimit k nu : ℕ)
    (state : St) : Prop :=
  cutAssumptions raw area value nuLimit cuts ∧
    ∃ zs : List ℕ, zs.length ≤ k ∧ (state.ws.map W.tt).Nodup ∧
      (∀ w ∈ state.ws, WWF area (mkPairs area value (List.range NM)) cuts w) ∧
      LaneInv (localInputs raw) cuts nuLimit nu k state.pz state.ws ∧
      livePor (bopM area) (uopM area) value nu state.ls zs (state.ws.map W.tt).toFinset

theorem dismissSearch {raw : List ℕ} {area value : ℕ} {cuts : List (ℕ × ℕ)} {nuLimit k nu : ℕ}
    {state : St} {pairsMask guard : ℕ} (positive : value ≠ 0) (negative : value ≠ area)
    (hm : 2 ^ (mkPairs area value (List.range NM)).length - 1 = pairsMask)
    (hg : packedGuard cuts.length = guard)
    (reject : !noptF area value (area ^^^ value) pairsMask guard k nu state.ls state.pz state.ws = true) :
    ¬ feasibleBranch raw area value cuts nuLimit k nu state := by
  rintro ⟨bounds, zs, length, unique, wellFormed, invariant, trace⟩
  have found := noptF_complete positive negative (valid_mkPairs area value (List.range NM))
    bounds k nu state.ls state.pz zs state.ws unique wellFormed invariant trace length
  rw [hm, hg] at found
  rw [found] at reject
  exact Bool.noConfusion reject

theorem checkPreparedRoots {raw : List ℕ} {M target ngoal m60 guard binit K nu : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkInputs raw M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, localRefute raw p.1 (p.2 - 1) nu)
    (excluded : ∀ l ∈ (enumerateSublists inpw).filter (okRoot m60 guard binit K),
      ¬ feasibleBranch raw M target lanes nu K nu ⟨0, binit - sumC l, l⟩) :
    localRefute raw M K nu := by
  unfold checkInputs at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK30⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nu (localInputs raw p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31 := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_por hb
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ enumerateSublists inpw := by
    rw [enumerateSublists_eq]
    exact List.mem_sublists.mpr List.filter_sublist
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
      simp only [localInputs, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target nu 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (localInputs raw) lanes nu nu K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, (localInputs raw) (lanes.getD idx (0, 0)).1, by omega, Finset.Subset.refl _, ?_, by omega⟩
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
    rw [hguard]; exact laneInv_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le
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
  have hl_root : l ∈ (enumerateSublists inpw).filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact excluded l hl_root ⟨hL_props, zs, hzs_le, hl_nd, hwf_l, hinv_l, hpor'⟩

theorem checkLocalSearch {raw : List ℕ} {M target ngoal m60 guard binit K nu : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkInputs raw M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, localRefute raw p.1 (p.2 - 1) nu)
    (hRoots : (((enumerateSublists inpw).filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K nu s.ls s.pz s.ws) = true) :
    localRefute raw M K nu := by
  have settings := hchk
  unfold checkInputs at settings
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq] at settings
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, pos⟩, neg⟩, opposite⟩, comparisons⟩, guardEq⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := settings
  apply checkPreparedRoots hchk hL
  intro l hl
  apply dismissSearch (fun e => by simp [e] at pos) (fun e => by simp [e] at neg) comparisons.symm guardEq.symm
  have result := List.all_eq_true.mp hRoots ⟨0, binit - sumC l, l⟩ (List.mem_map.mpr ⟨l, hl, rfl⟩)
  simpa [opposite] using result

theorem restrictSupport {raw : List ℕ} {M area k budget nu target : ℕ} (wires : List W)
    (inside : area &&& M = area)
    (localTarget : target &&& area = TARGET_FULL &&& area)
    (positive : target &&& area ≠ 0) (negative : target &&& area ≠ area)
    (loss : k ≤ budget + ((wires.map W.tt).toFinset.filter (fun w => isFlatOn area w = true)).card)
    (covered : (wires.map W.tt).all (fun w =>
      let v := w &&& area
      (v == 0 || v == area) || decide (v ∈ localInputs raw area)) = true)
    (floor : localRefute raw area budget nu) (zs : List ℕ) (steps : zs.length ≤ k)
    (trace : liveTrace (bopM M) (uopM M) target nu zs (wires.map W.tt).toFinset) : False := by
  have available : ∀ w ∈ (wires.map W.tt).toFinset, inAvailM area (localInputs raw area) (w &&& area) := by
    intro w hw
    have test := List.all_eq_true.mp covered w (List.mem_toFinset.mp hw)
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at test
    exact test.elim (fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr h))
  obtain ⟨n, negations, hn, hu, builds⟩ :=
    liveTrace_proj_submat inside positive negative zs _ _ trace available
  rw [localTarget] at builds
  exact floor (build_mono_u (build_mono builds (by omega)) hu)

lemma strengthenAvailability {raw : List ℕ} {m k nu : ℕ} (included : localInputs raw m ⊆ avM m)
    (base : SubRefute m k nu) : localRefute raw m k nu :=
  fun bad => base (build_subset bad included)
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

def isNotOp : GateOp → Bool
  | GateOp.not => true
  | _ => false

def uCount (gs : List Gate) : ℕ :=
  (gs.filter fun (g : Gate) => isNotOp g.op).length

theorem uCount_le_length (gs : List Gate) : uCount gs ≤ gs.length :=
  List.length_filter_le _ gs

theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length (uCount gs) av := by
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
    have huc_le : uCount gs ≤ uCount (g :: gs) := by
      unfold uCount; simp only [List.filter_cons]; split_ifs <;> simp
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨hnot, a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact build_mono_u (Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)) huc_le
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact build_mono_u (Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)) huc_le
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      have huc_eq : uCount (g :: gs) = uCount gs + 1 := by
        unfold uCount; rw [List.filter_cons]; simp [hnot, isNotOp]
      exact Or.inr (Or.inr ⟨uCount gs, huc_eq, a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
namespace DiagonalRestriction

def incidenceMatrix (K : Type*) [Zero K] [One K] {α β : Type*}
    (A : α → β → Bool) : Matrix α β K :=
  fun x y => if A x y then 1 else 0

theorem rank_lower_bound (K : Type*) [Field K] {α β : Type*} [Fintype β]
    {q : ℕ} (A : α → β → Bool) (row : Fin q → α) (col : Fin q → β)
    (diag : ∀ i j, A (row i) (col j) = decide (i = j)) :
    q ≤ (incidenceMatrix K A).rank := by
  classical
  have minor : (incidenceMatrix K A).submatrix row col = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.submatrix, incidenceMatrix, Matrix.one_apply, diag, h]
  have h := (incidenceMatrix K A).rank_submatrix_le row col
  simpa only [minor, Matrix.rank_one, Fintype.card_fin] using h

theorem distance_mul_log_rank_lower_bound (K X : Type*) [Field K] [PseudoMetricSpace X]
    {α β : Type*} [Fintype β] {q : ℕ} (hq : 0 < q)
    (A : α → β → Bool) (row : Fin q → α) (col : Fin q → β)
    (diag : ∀ i j, A (row i) (col j) = decide (i = j)) (x y : X) :
    dist x y * Real.logb 2 (q : ℝ) ≤
      dist x y * Real.logb 2 ((incidenceMatrix K A).rank : ℝ) := by
  apply mul_le_mul_of_nonneg_left _ dist_nonneg
  apply Real.logb_le_logb_of_le (by norm_num)
  · exact_mod_cast hq
  · exact_mod_cast rank_lower_bound K A row col diag

theorem rectangle_cover_lower_bound {α β : Type*} {q k : ℕ}
    (A : α → β → Bool) (row : Fin q → α) (col : Fin q → β)
    (diag : ∀ i j, A (row i) (col j) = decide (i = j))
    (left : Fin k → Set α) (right : Fin k → Set β)
    (cover : ∀ x y, A x y = true ↔ ∃ t, x ∈ left t ∧ y ∈ right t) : q ≤ k := by
  classical
  have hit (i : Fin q) : ∃ t, row i ∈ left t ∧ col i ∈ right t :=
    (cover _ _).mp (by simp [diag])
  choose label member using hit
  have injective : Function.Injective label := by
    intro i j same
    have crossed : A (row i) (col j) = true :=
      (cover _ _).mpr ⟨label i, (member i).1, same ▸ (member j).2⟩
    simpa only [diag, decide_eq_true_eq] using crossed
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective label injective

theorem cut_alphabet_lower_bound (K : Type*) [Field K] {α β σ : Type*}
    [Fintype β] [Fintype σ] {q : ℕ} (A : α → β → Bool)
    (row : Fin q → α) (col : Fin q → β)
    (diag : ∀ i j, A (row i) (col j) = decide (i = j))
    (L : Matrix α σ K) (R : Matrix σ β K) (factors : incidenceMatrix K A = L * R) :
    q ≤ Fintype.card σ := by
  calc
    q ≤ (incidenceMatrix K A).rank := rank_lower_bound K A row col diag
    _ = (L * R).rank := congrArg Matrix.rank factors
    _ ≤ L.rank := Matrix.rank_mul_le_left L R
    _ ≤ Fintype.card σ := Matrix.rank_le_card_width L

theorem binary_cut_capacity (K : Type*) [Field K] {α β : Type*}
    [Fintype β] {q h : ℕ} (A : α → β → Bool) (row : Fin q → α) (col : Fin q → β)
    (diag : ∀ i j, A (row i) (col j) = decide (i = j))
    (L : Matrix α (Fin (2 ^ h)) K) (R : Matrix (Fin (2 ^ h)) β K)
    (factors : incidenceMatrix K A = L * R) : q ≤ 2 ^ h := by
  simpa only [Fintype.card_fin] using
    cut_alphabet_lower_bound K A row col diag L R factors

def table (x y : Fin 6) : Bool := TARGET_FULL.testBit (6 * x.val + y.val)

def row : Fin 3 → Fin 6 := ![0, 1, 3]

def col : Fin 3 → Fin 6 := ![5, 2, 1]

lemma diagonal : ∀ i j, table (row i) (col j) = decide (i = j) := by decide +kernel

lemma table_log_rank (K X : Type*) [Field K] [PseudoMetricSpace X] (x y : X) :
    dist x y * Real.logb 2 3 ≤ dist x y * Real.logb 2 ((incidenceMatrix K table).rank : ℝ) :=
  distance_mul_log_rank_lower_bound K X (by decide) table row col diagonal x y

lemma table_cover {k : ℕ} (left right : Fin k → Set (Fin 6))
    (cover : ∀ x y, table x y = true ↔ ∃ t, x ∈ left t ∧ y ∈ right t) : 3 ≤ k :=
  rectangle_cover_lower_bound table row col diagonal left right cover

lemma binary_cut_needs_two_bits (K : Type*) [Field K] {h : ℕ}
    (L : Matrix (Fin 6) (Fin (2 ^ h)) K) (R : Matrix (Fin (2 ^ h)) (Fin 6) K)
    (factors : incidenceMatrix K table = L * R) : 2 ≤ h := by
  have bound := binary_cut_capacity K table row col diagonal L R factors
  by_contra small
  have cases : h = 0 ∨ h = 1 := by omega
  rcases cases with rfl | rfl <;> norm_num at bound

def tensorPowerTable {α β : Type*} (A : α → β → Bool) (t : ℕ)
    (x : Fin t → α) (y : Fin t → β) : Bool :=
  decide (∀ s, A (x s) (y s) = true)

theorem tensorPower_diagonal {α β : Type*} {q : ℕ} (A : α → β → Bool)
    (row : Fin q → α) (col : Fin q → β)
    (diag : ∀ i j, A (row i) (col j) = decide (i = j)) (t : ℕ) :
    ∃ (rows : Fin (q ^ t) → (Fin t → α)) (cols : Fin (q ^ t) → (Fin t → β)),
      ∀ i j, tensorPowerTable A t (rows i) (cols j) = decide (i = j) := by
  classical
  let labels : (Fin t → Fin q) ≃ Fin (q ^ t) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun i s => row (labels.symm i s), fun i s => col (labels.symm i s), ?_⟩
  intro i j
  by_cases eq : i = j
  · subst j
    simp [tensorPowerTable, diag]
  · have differ : ¬ ∀ s, labels.symm i s = labels.symm j s :=
      fun pointwise => eq (labels.symm.injective (funext pointwise))
    simp [tensorPowerTable, diag, differ, eq]

theorem tensorPower_rank_lower_bound (K : Type*) [Field K] {α β : Type*} [Fintype β]
    {q : ℕ} (A : α → β → Bool) (row : Fin q → α) (col : Fin q → β)
    (diag : ∀ i j, A (row i) (col j) = decide (i = j)) (t : ℕ) :
    q ^ t ≤ (incidenceMatrix K (tensorPowerTable A t)).rank := by
  obtain ⟨rows, cols, diagonal⟩ := tensorPower_diagonal A row col diag t
  exact rank_lower_bound K (tensorPowerTable A t) rows cols diagonal

theorem tensorPower_distance_mul_log_rank_lower_bound (K X : Type*) [Field K] [PseudoMetricSpace X]
    {α β : Type*} [Fintype β] {q : ℕ} (hq : 0 < q)
    (A : α → β → Bool) (row : Fin q → α) (col : Fin q → β)
    (diag : ∀ i j, A (row i) (col j) = decide (i = j)) (t : ℕ) (x y : X) :
    dist x y * ((t : ℝ) * Real.logb 2 (q : ℝ)) ≤
      dist x y * Real.logb 2 ((incidenceMatrix K (tensorPowerTable A t)).rank : ℝ) := by
  obtain ⟨rows, cols, diagonal⟩ := tensorPower_diagonal A row col diag t
  have bound := distance_mul_log_rank_lower_bound K X (pow_pos hq t)
    (tensorPowerTable A t) rows cols diagonal x y
  simpa only [Nat.cast_pow, Real.logb_pow] using bound

theorem tensorPower_cover_lower_bound {α β : Type*} {q k : ℕ}
    (A : α → β → Bool) (row : Fin q → α) (col : Fin q → β)
    (diag : ∀ i j, A (row i) (col j) = decide (i = j)) (t : ℕ)
    (left : Fin k → Set (Fin t → α)) (right : Fin k → Set (Fin t → β))
    (cover : ∀ x y, tensorPowerTable A t x y = true ↔ ∃ a, x ∈ left a ∧ y ∈ right a) :
    q ^ t ≤ k := by
  obtain ⟨rows, cols, diagonal⟩ := tensorPower_diagonal A row col diag t
  exact rectangle_cover_lower_bound (tensorPowerTable A t) rows cols diagonal left right cover

theorem twoCopy_rectangle_cover {k : ℕ} (left right : Fin k → Set (Fin 2 → Fin 6))
    (cover : ∀ x y, tensorPowerTable table 2 x y = true ↔ ∃ a, x ∈ left a ∧ y ∈ right a) :
    9 ≤ k := by
  exact tensorPower_cover_lower_bound table row col diagonal 2 left right cover

theorem twoCopy_cut_needs_four_bits (K : Type*) [Field K] {h : ℕ}
    (L : Matrix (Fin 2 → Fin 6) (Fin (2 ^ h)) K) (R : Matrix (Fin (2 ^ h)) (Fin 2 → Fin 6) K)
    (factors : incidenceMatrix K (tensorPowerTable table 2) = L * R) : 4 ≤ h := by
  obtain ⟨rows, cols, diag⟩ := tensorPower_diagonal table row col diagonal 2
  have bound : 9 ≤ 2 ^ h :=
    binary_cut_capacity K (tensorPowerTable table 2) rows cols diag L R factors
  by_contra small
  have atMost : h ≤ 3 := by omega
  have power : (2 : ℕ) ^ h ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) atMost
  norm_num at power
  omega

end DiagonalRestriction

lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by
  constructor
  · intro zero
    have mat : DiagonalRestriction.incidenceMatrix ℚ DiagonalRestriction.table = 0 := by
      ext x y
      simp [DiagonalRestriction.incidenceMatrix, DiagonalRestriction.table, zero]
    have lower := DiagonalRestriction.table_log_rank ℚ ℝ 0 1
    rw [mat, Matrix.rank_zero] at lower
    have positive : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
    apply (not_le_of_gt positive)
    simpa [Real.dist_eq] using lower
  constructor
  · intro full
    have h (x y : Fin 6) : DiagonalRestriction.table x y = true := by
      have bound : 6 * x.val + y.val < NM := by unfold NM; omega
      simpa only [DiagonalRestriction.table, full, testBit_CELL, decide_eq_true_eq] using bound
    have lower := DiagonalRestriction.table_cover (k := 1) (fun _ => Set.univ) (fun _ => Set.univ) (by
      intro x y
      simp [h])
    omega
  · decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (1567445865 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel


def PieceProofs {α : Type} (states : List α) (test : α → Bool) : List ℕ → ℕ → Prop
  | [], start => (states.drop start).all test = true
  | n :: more, start => ((states.drop start).take n).all test = true ∧
      PieceProofs states test more (start + n)

theorem all_of_pieces {α : Type} (states : List α) (test : α → Bool) (lengths : List ℕ)
    (pieces : PieceProofs states test lengths 0) : states.all test = true := by
  have fromIndex (ls : List ℕ) (start : ℕ) (h : PieceProofs states test ls start) :
      (states.drop start).all test = true := by
    induction ls generalizing start with
    | nil => exact h
    | cons n more ih => exact all_next states test start n h.1 (ih (start + n) h.2)
  exact fromIndex lengths 0 pieces


def packedInput (tt lo hi a b : ℕ) : W :=
  ⟨tt, lo, hi, lo &&& (lo ^^^ hi), lo ^^^ hi, a, b, a ||| b⟩


end CircP
end PEqualNP.Outside.V_meta_124683__k14.Foudress

namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
def inputWords (raw : List ℕ) (area value : ℕ) (cuts : List (ℕ × ℕ)) : List W :=
  let comparisons := mkPairs area value (List.range NM)
  let restricted := (raw.map (· &&& area)).filter (fun w => !Nat.beq w 0 && !Nat.beq w area)
  (dedupNat restricted []).map (mkW comparisons cuts)

def initialStates (words : List W) (comparisons guard allowance k : ℕ) : List St :=
  ((enumerateSublists words).filter (okRoot comparisons guard allowance k)).map
    (fun root => ⟨0, allowance - sumC root, root⟩)

def acceptedCut (raw : List ℕ) (area k nu : ℕ) : Bool :=
  let value := TARGET_FULL &&& area
  let comparisons := 2 ^ (mkPairs area value (List.range NM)).length - 1
  let words := inputWords raw area value []
  checkInputs raw area value (area ^^^ value) comparisons 0 0 k [] words &&
    (initialStates words comparisons 0 0 k).all
      (fun s => !noptF area value (area ^^^ value) comparisons 0 k nu s.ls s.pz s.ws)

theorem verifiedCut {raw : List ℕ} {area k nu : ℕ} (certificate : acceptedCut raw area k nu = true) :
    localRefute raw area k nu := by
  unfold acceptedCut at certificate
  simp only [Bool.and_eq_true] at certificate
  obtain ⟨configuration, branches⟩ := certificate
  exact checkLocalSearch configuration ball_nil branches

def coversSupport (raw : List ℕ) (m value k area budget : ℕ) (wires : List W) : Bool :=
  let bits := wires.map W.tt
  (area &&& m == area) && (value &&& area == TARGET_FULL &&& area) &&
    !(value &&& area == 0) && !(value &&& area == area) &&
    Nat.ble k (budget + (bits.toFinset.filter (fun w => isFlatOn area w = true)).card) &&
    bits.all (fun w =>
      let v := w &&& area
      (v == 0 || v == area) || decide (v ∈ localInputs raw area))

theorem coveredSupport {raw : List ℕ} {m value k area budget nu : ℕ} {wires : List W}
    (h : coversSupport raw m value k area budget wires = true)
    (no : localRefute raw area budget nu) (zs : List ℕ) (length : zs.length ≤ k)
    (tr : liveTrace (bopM m) (uopM m) value nu zs (wires.map W.tt).toFinset) : False := by
  unfold coversSupport at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨sub, target⟩, zero⟩, all⟩, count⟩, available⟩ := h
  exact restrictSupport wires sub target (fun e => by simp [e] at zero)
    (fun e => by simp [e] at all) count available no zs length tr

end PEqualNP.Outside.V_meta_124683__k14.Foudress

namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
theorem dismissRestriction {raw basis : List ℕ} {area value region budget : ℕ}
    {cuts : List (ℕ × ℕ)} {nuLimit k nu : ℕ} {state : St}
    (covered : coversSupport basis area value k region budget state.ws = true)
    (certificate : localRefute basis region budget nu) :
    ¬ feasibleBranch raw area value cuts nuLimit k nu state := by
  rintro ⟨_, zs, length, _, _, _, trace⟩
  exact coveredSupport covered certificate zs length (livePor_to_trace trace)


end PEqualNP.Outside.V_meta_124683__k14.Foudress

namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
theorem checkStartingSet {raw : List ℕ} {M target ngoal m60 guard binit K nu : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkInputs raw M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, localRefute raw p.1 (p.2 - 1) nu)
    (excluded : okRoot m60 guard binit K inpw = true →
      ¬ feasibleBranch raw M target lanes nu K nu ⟨0, binit - sumC inpw, inpw⟩)
    (zs : List ℕ) (hzs_le : zs.length ≤ K)
    (hpor' : livePor (bopM M) (uopM M) target nu 0 zs (inpw.map W.tt).toFinset) : False := by
  unfold checkInputs at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK30⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nu (localInputs raw p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31 := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  let l := inpw
  have hl_nd : (l.map W.tt).Nodup := hnd_inpw
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw => checkW_WWF (hwf_inpw w hw)
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (localInputs raw) lanes nu nu K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, (localInputs raw) (lanes.getD idx (0, 0)).1, by omega, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := hw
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
    rw [hguard]; exact laneInv_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le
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
  exact excluded hok ⟨hL_props, zs, hzs_le, hl_nd, hwf_l, hinv_l, hpor'⟩


theorem transferStartingSet {raw : List ℕ} {m value : ℕ} {cuts : List (ℕ × ℕ)} {nuLimit k nu : ℕ}
    {state : St} {wires : List W}
    (initial : state.ls = 0) (same : (state.ws.map W.tt).toFinset = (wires.map W.tt).toFinset)
    (impossible : ∀ zs : List ℕ, zs.length ≤ k →
      livePor (bopM m) (uopM m) value nu 0 zs (wires.map W.tt).toFinset → False) :
    ¬ feasibleBranch raw m value cuts nuLimit k nu state := by
  rintro ⟨_, zs, length, _, _, _, trace⟩
  rw [initial, same] at trace
  exact impossible zs length trace

end PEqualNP.Outside.V_meta_124683__k14.Foudress

namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
end PEqualNP.Outside.V_meta_124683__k14.Foudress

namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem refute_budget {k : ℕ} (blocked : localRefute INP_ALL CELL_FULL k 1) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ k) (oneNot : uCount C.gates ≤ 1)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (1567445865 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
  have hb := build_mono_u (build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs) oneNot
  rw [← hTARGET_proper.2.2] at hb
  exact blocked hb

theorem lower_of_refute {k : ℕ} (blocked : localRefute INP_ALL CELL_FULL k 1) (C : Circuit)
    (hf : FanInTwo C) (hnot : PEqualNP.NotBracket.notCount C ≤ 1)
    (hr : PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1567445865 (6 * i.val + j.val)) C) :
    k + 1 ≤ C.size := by
  have oneNot : uCount C.gates ≤ 1 := by
    refine le_trans (le_of_eq ?_) hnot
    unfold uCount PEqualNP.NotBracket.notCount
    congr 1
    apply List.filter_congr
    intro g _
    cases g.op <;> simp [isNotOp]
  by_contra small
  exact refute_budget blocked C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) oneNot hr

def fullComparisons : ℕ := 2 ^ (mkPairs CELL_FULL TARGET_FULL (List.range NM)).length - 1

def fullWords : List W := inputWords INP_ALL CELL_FULL TARGET_FULL []

def fullRoots (k : ℕ) : List St := initialStates fullWords fullComparisons 0 0 k

theorem exclude_full_roots {k : ℕ} (settings : checkInputs INP_ALL CELL_FULL TARGET_FULL
    (CELL_FULL ^^^ TARGET_FULL) fullComparisons 0 0 k [] fullWords = true)
    (excluded : ∀ state ∈ fullRoots k, ¬ feasibleBranch INP_ALL CELL_FULL TARGET_FULL [] 1 k 1 state) :
    localRefute INP_ALL CELL_FULL k 1 := by
  apply checkPreparedRoots settings ball_nil
  intro l hl
  exact excluded _ (List.mem_map.mpr ⟨l, hl, rfl⟩)

end PEqualNP.Outside.V_meta_124683__k14.Foudress

namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
def baseWords : List W := [
  packedInput 0x3f 0x3fffffffffffff 0x1c00070001c00070001c00070001c00070001c00070001c00070001c00070001c00070001c0007 0 0,
  packedInput 0xfc0 0xfffffffffffffc0000000000000 0xe00038000e00038000e00038000e00038000e00038000e00038000e00038000e00038000e00038 0 0,
  packedInput 0x3f000 0x3fffffffffffff000000000000000000000000000 0x70001c00070001c00070001c00070001c00070001c00070001c00070001c00070001c00070001c0 0 0,
  packedInput 0xfc0000 0x3fffffffffffffffffc0000000000000000000000000000000000000000 0x18000600018000600018000600018000600018000600018000600018000600018000600018000600 0 0,
  packedInput 0x3f000000 0x3fffffffffffffffffc0000000000000000000000000000000000000000000000000000000000 0x60001800060001800060001800060001800060001800060001800060001800060001800060001800 0 0,
  packedInput 0xfc0000000 0xffffc0000000000000000000000000000000000000000000000000000000000000000000000000000 0xf8003e000f8003e000f8003e000f8003e000f8003e000f8003e000f8003e000f8003e000f8003e000 0 0,
  packedInput 0x41041041 0xffffc0000000000000ffffc0000000000000ffffc000000003ffff000000000ffffc000000003ffff 0x0 0 0,
  packedInput 0x82082082 0x3ffff000000000000000000000000000000000000000000000 0xa12428490a12428490a12428490a12428490a12428490a12428490a12428490a12428490a1242849 0 0,
  packedInput 0x104104104 0x3ffff000000000000000000000000000ffffc000000003ffff000000000000000000 0x108084202108084202108084202108084202108084202108084202108084202108084202108084202 0 0,
  packedInput 0x208208208 0xffffc0000000000000ffffc0000000000000000000000ffffc0000000000000ffffc0000 0x202008080202008080202008080202008080202008080202008080202008080202008080202008080 0 0,
  packedInput 0x410410410 0x3ffff00000000000003ffff00000000000003ffff000000000000000000000000000000000000 0x400510014400510014400510014400510014400510014400510014400510014400510014400510014 0 0,
  packedInput 0x820820820 0x3ffff000000000 0x854821520854821520854821520854821520854821520854821520854821520854821520854821520 0 0]
abbrev compareBits : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
lemma baseWords_correct : fullWords = baseWords := by decide +kernel
lemma compareBits_correct : fullComparisons = compareBits := by decide +kernel

def initialWireSet (mask : ℕ) : St := ⟨0, 0, selectWires baseWords mask⟩

def RootImpossible (k mask : ℕ) : Prop :=
  ¬ feasibleBranch INP_ALL CELL_FULL TARGET_FULL [] 1 k 1 (initialWireSet mask)

theorem root_from_cut {k mask area budget : ℕ} {raw : List ℕ}
    (cover : coversSupport raw CELL_FULL TARGET_FULL k area budget (initialWireSet mask).ws = true)
    (lower : localRefute raw area budget 1) : RootImpossible k mask :=
  dismissRestriction cover lower

end PEqualNP.Outside.V_meta_124683__k14.Foudress

namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
theorem splitSearch {m value opposite pairs guard depth : ℕ} {roots : List St}
    (binary unary : List ℕ)
    (miss : roots.all (fun s => !isGoalW value s.ws) = true)
    (b : PieceProofs (roots.flatMap (kidsLB m pairs guard (depth + 2)))
      (fun s => !noptF m value opposite pairs guard (depth + 2) 1 s.ls s.pz s.ws) binary 0)
    (u : PieceProofs (roots.flatMap (kidsLU m pairs guard (depth + 2)))
      (fun s => !noptF m value opposite pairs guard (depth + 2) 0 s.ls s.pz s.ws) unary 0) :
    roots.all (fun s => !noptF m value opposite pairs guard (depth + 3) 1 s.ls s.pz s.ws) = true :=
  expand_refute m value opposite pairs guard depth 1 roots miss
    (all_of_pieces _ _ binary b) (all_of_pieces _ _ unary u)

theorem splitPositive {m value opposite pairs guard depth : ℕ} {roots : List St}
    (lengths : List ℕ) (miss : roots.all (fun s => !isGoalW value s.ws) = true)
    (b : PieceProofs (roots.flatMap (kidsL0 m pairs guard (depth + 2)))
      (fun s => !noptF m value opposite pairs guard (depth + 2) 0 s.ls s.pz s.ws) lengths 0) :
    roots.all (fun s => !noptF m value opposite pairs guard (depth + 3) 0 s.ls s.pz s.ws) = true :=
  expand_refute m value opposite pairs guard depth 0 roots miss (all_of_pieces _ _ lengths b) rfl

end PEqualNP.Outside.V_meta_124683__k14.Foudress

namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
def raw647495718_7_393 : List ℕ := [38, 9961472, 34078722, 68157444]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut647495718_7_393 : localRefute raw647495718_7_393 647495718 7 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot2031 : RootImpossible 13 2031 := root_from_cut (by decide +kernel) cut647495718_7_393
def raw9963942_7_387 : List ℕ := [38, 2432, 524418, 1048836]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut9963942_7_387 : localRefute raw9963942_7_387 9963942 7 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot2039 : RootImpossible 13 2039 := root_from_cut (by decide +kernel) cut9963942_7_387
def raw10117158_7_393 : List ℕ := [38, 9961472, 532482, 1064964]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut10117158_7_393 : localRefute raw10117158_7_393 10117158 7 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot2043 : RootImpossible 13 2043 := root_from_cut (by decide +kernel) cut10117158_7_393
def raw9963942_7_393 : List ℕ := [38, 9961472, 524418, 1048836]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut9963942_7_393 : localRefute raw9963942_7_393 9963942 7 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot2045 : RootImpossible 13 2045 := root_from_cut (by decide +kernel) cut9963942_7_393
def raw216372_7_1286 : List ℕ := [3328, 212992, 16644, 66576]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut216372_7_1286 : localRefute raw216372_7_1286 216372 7 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot2046 : RootImpossible 13 2046 := root_from_cut (by decide +kernel) cut216372_7_1286
def raw7456512_7_774 : List ℕ := [1792, 114688, 1065216, 2130432]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut7456512_7_774 : localRefute raw7456512_7_774 7456512 7 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3063 : RootImpossible 13 3063 := root_from_cut (by decide +kernel) cut7456512_7_774
def raw7456512_7_778 : List ℕ := [1792, 7340032, 1065216, 2130432]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut7456512_7_778 : localRefute raw7456512_7_778 7456512 7 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3067 : RootImpossible 13 3067 := root_from_cut (by decide +kernel) cut7456512_7_778
def raw13634868_7_2313 : List ℕ := [52, 13631488, 1048836, 8390688]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut13634868_7_2313 : localRefute raw13634868_7_2313 13634868 7 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3069 : RootImpossible 13 3069 := root_from_cut (by decide +kernel) cut13634868_7_2313
def raw13634868_7_2314 : List ℕ := [3328, 13631488, 1048836, 8390688]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut13634868_7_2314 : localRefute raw13634868_7_2314 13634868 7 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3070 : RootImpossible 13 3070 := root_from_cut (by decide +kernel) cut13634868_7_2314
def raw783810606_8_2441 : List ℕ := [46, 12058624, 34078722, 68157444, 545259552]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut783810606_8_2441 : localRefute raw783810606_8_2441 783810606 8 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3567 : RootImpossible 13 3567 := root_from_cut (by decide +kernel) cut783810606_8_2441
def raw7456512_7_1286 : List ℕ := [1792, 114688, 1065216, 4260864]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut7456512_7_1286 : localRefute raw7456512_7_1286 7456512 7 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3575 : RootImpossible 13 3575 := root_from_cut (by decide +kernel) cut7456512_7_1286
def raw116508_7_1283 : List ℕ := [28, 1792, 16644, 66576]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut116508_7_1283 : localRefute raw116508_7_1283 116508 7 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3579 : RootImpossible 13 3579 := root_from_cut (by decide +kernel) cut116508_7_1283
def raw7456512_7_1292 : List ℕ := [114688, 7340032, 1065216, 4260864]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut7456512_7_1292 : localRefute raw7456512_7_1292 7456512 7 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3581 : RootImpossible 13 3581 := root_from_cut (by decide +kernel) cut7456512_7_1292
def raw12061614_8_2442 : List ℕ := [2944, 12058624, 524418, 1048836, 8390688]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut12061614_8_2442 : localRefute raw12061614_8_2442 12061614 8 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3582 : RootImpossible 13 3582 := root_from_cut (by decide +kernel) cut12061614_8_2442
def raw3728256_7_646 : List ℕ := [896, 57344, 532608, 2130432]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut3728256_7_646 : localRefute raw3728256_7_646 3728256 7 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3831 : RootImpossible 13 3831 := root_from_cut (by decide +kernel) cut3728256_7_646
def raw7456512_7_1546 : List ℕ := [1792, 7340032, 2130432, 4260864]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut7456512_7_1546 : localRefute raw7456512_7_1546 7456512 7 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3835 : RootImpossible 13 3835 := root_from_cut (by decide +kernel) cut7456512_7_1546
def raw7456512_7_1548 : List ℕ := [114688, 7340032, 2130432, 4260864]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut7456512_7_1548 : localRefute raw7456512_7_1548 7456512 7 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3837 : RootImpossible 13 3837 := root_from_cut (by decide +kernel) cut7456512_7_1548
def raw183084_7_2566 : List ℕ := [2816, 180224, 33288, 133152]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut183084_7_2566 : localRefute raw183084_7_2566 183084 7 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3838 : RootImpossible 13 3838 := root_from_cut (by decide +kernel) cut183084_7_2566
def raw647495718_7_2313 : List ℕ := [38, 9961472, 68157444, 545259552]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut647495718_7_2313 : localRefute raw647495718_7_2313 647495718 7 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3951 : RootImpossible 13 3951 := root_from_cut (by decide +kernel) cut647495718_7_2313
def raw10117158_7_2313 : List ℕ := [38, 9961472, 1064964, 8519712]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut10117158_7_2313 : localRefute raw10117158_7_2313 10117158 7 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3963 : RootImpossible 13 3963 := root_from_cut (by decide +kernel) cut10117158_7_2313
def raw9963942_7_2313 : List ℕ := [38, 9961472, 1048836, 8390688]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut9963942_7_2313 : localRefute raw9963942_7_2313 9963942 7 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3965 : RootImpossible 13 3965 := root_from_cut (by decide +kernel) cut9963942_7_2313
def raw9963942_7_2314 : List ℕ := [2432, 9961472, 1048836, 8390688]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut9963942_7_2314 : localRefute raw9963942_7_2314 9963942 7 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3966 : RootImpossible 13 3966 := root_from_cut (by decide +kernel) cut9963942_7_2314
def raw664535079_8_2441 : List ℕ := [39, 10223616, 34078722, 68157444, 545259552]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut664535079_8_2441 : localRefute raw664535079_8_2441 664535079 8 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot4015 : RootImpossible 13 4015 := root_from_cut (by decide +kernel) cut664535079_8_2441
def raw10226151_8_2435 : List ℕ := [39, 2496, 524418, 1048836, 8390688]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut10226151_8_2435 : localRefute raw10226151_8_2435 10226151 8 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot4023 : RootImpossible 13 4023 := root_from_cut (by decide +kernel) cut10226151_8_2435
def raw10383399_8_2441 : List ℕ := [39, 10223616, 532482, 1064964, 8519712]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut10383399_8_2441 : localRefute raw10383399_8_2441 10383399 8 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot4027 : RootImpossible 13 4027 := root_from_cut (by decide +kernel) cut10383399_8_2441
def raw10226151_8_2441 : List ℕ := [39, 10223616, 524418, 1048836, 8390688]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut10226151_8_2441 : localRefute raw10226151_8_2441 10226151 8 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot4029 : RootImpossible 13 4029 := root_from_cut (by decide +kernel) cut10226151_8_2441
def raw10226151_8_2442 : List ℕ := [2496, 10223616, 524418, 1048836, 8390688]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut10226151_8_2442 : localRefute raw10226151_8_2442 10226151 8 1 := verifiedCut (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot4030 : RootImpossible 13 4030 := root_from_cut (by decide +kernel) cut10226151_8_2442
end PEqualNP.Outside.V_meta_124683__k14.Foudress

namespace PEqualNP.Outside.V_meta_124683__k14.Foudress

def lowerBounds (raw : List ℕ) (nu : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: ps => localRefute raw p.1 (p.2 - 1) nu ∧ lowerBounds raw nu ps

theorem lowerBounds_valid {raw : List ℕ} {nu : ℕ} {cuts : List (ℕ × ℕ)} (checked : lowerBounds raw nu cuts) :
    ∀ c ∈ cuts, localRefute raw c.1 (c.2 - 1) nu := by
  induction cuts with
  | nil => exact ball_nil
  | cons p ps ih => exact ball_cons (a := p) (P := fun c : ℕ × ℕ => localRefute raw c.1 (c.2 - 1) nu) checked.1 (ih checked.2)

end PEqualNP.Outside.V_meta_124683__k14.Foudress

namespace PEqualNP.Outside.V_meta_124683__k14.Foudress

theorem checkedFront {raw : List ℕ} {nu : ℕ} (n : ℕ) {cuts : List (ℕ × ℕ)}
    (checked : (cuts.take n).all (fun c => acceptedCut raw c.1 (c.2 - 1) nu) = true)
    (rest : lowerBounds raw nu (cuts.drop n)) : lowerBounds raw nu cuts := by
  induction n generalizing cuts with
  | zero => simpa only [List.drop_zero] using rest
  | succ n ih =>
    cases cuts with
    | nil => trivial
    | cons c cs =>
      simp only [List.take_succ_cons, List.all_cons, Bool.and_eq_true] at checked
      exact ⟨verifiedCut checked.1, ih checked.2 rest⟩

lemma finishedPieces {α : Type} {states : List α} {test : α → Bool} {start : ℕ} (tail : (states.drop start).all test = true) : PieceProofs states test [] start := tail
end PEqualNP.Outside.V_meta_124683__k14.Foudress
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress.Area2015
def available : List ℕ := [62, 16252928, 1040187392, 2181562370, 4363124740, 8726249480, 17452498960]
def cuts : List (ℕ × ℕ) := [(58902183990, 9), (63265308730, 9), (65446871100, 9), (50175934510, 9), (54539059250, 7), (56720621620, 7), (41449685030, 7), (45812809770, 7), (47994372140, 7), (851968050, 7), (886046772, 7), (920125494, 8), (1022361660, 8), (988282938, 8), (1056440382, 9), (66588246078, 7), (67612180542, 7), (49404182574, 6), (50163875886, 6), (57996214326, 6), (58888028214, 6), (61083746360, 6)]
def words : List W := [
  packedInput 0x3e 0xffffff 0x7007007007007007007007 0x0 0x0,
  packedInput 0xf80000 0xfffffffff000000 0x18018018018018018018018 0x1001001000000000000000000000000 0x0,
  packedInput 0x3e000000 0xfffffffff000000000000000 0x60060060060060060060060 0x40040040000000000000000000000 0x0,
  packedInput 0x82080002 0xfff000000 0xa10a10a10a10a10a10a10a1 0x40000000000001001001000040001000 0x0,
  packedInput 0x104100004 0xfff000000000000000 0x10a10a10a10a10a10a10a10a 0x40000000000040000040040001000040 0x0,
  packedInput 0x208200008 0xfff000000fff000000fff 0x200200200200200200200200 0x1040000000000041040001041000001 0x0,
  packedInput 0x410400010 0xfff000000fff000000000000 0x404404404404404404404404 0x1040000000000001041000040000 0x0]
def roots : List St := rootsFromMasks words 0x9249249238e18a28a38e38e38e3861861 [127]
abbrev reject (k nu : ℕ) (s : St) : Bool := !noptF 67628433470 476577832 67151855638 0xffffffffffffffffffffffff 0x820820820820820820820820820820820 k nu s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : initialStates words 0xffffffffffffffffffffffff 0x820820820820820820820820820820820 0x9249249238e18a28a38e38e38e3861861 10 = roots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds20 : lowerBounds available 1 (cuts.drop 20) := checkedFront 2 (by decide +kernel) True.intro
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds15 : lowerBounds available 1 (cuts.drop 15) := checkedFront 5 (by decide +kernel) bounds20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds10 : lowerBounds available 1 (cuts.drop 10) := checkedFront 5 (by decide +kernel) bounds15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds5 : lowerBounds available 1 (cuts.drop 5) := checkedFront 5 (by decide +kernel) bounds10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower : lowerBounds available 1 cuts := checkedFront 5 (by decide +kernel) bounds5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0 : ((roots.drop 0).take 1).all (reject 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejected : roots.all (reject 10 1) = true := all_of_pieces _ _ [1] ⟨partR0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma restricted : localRefute available 67628433470 10 1 := by
  apply checkLocalSearch (target := 476577832) (ngoal := 67151855638) (m60 := 0xffffffffffffffffffffffff) (guard := 0x820820820820820820820820820820820)
    (binit := 0x9249249238e18a28a38e38e38e3861861) (lanes := cuts) (inpw := words)
  · decide +kernel
  · exact lowerBounds_valid lower
  · change (initialStates words 0xffffffffffffffffffffffff 0x820820820820820820820820820820820 0x9249249238e18a28a38e38e38e3861861 10).all (reject 10 1) = true
    rw [enumerated]
    exact rejected
end PEqualNP.Outside.V_meta_124683__k14.Foudress.Area2015
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot2015 : RootImpossible 13 2015 := root_from_cut (by decide +kernel) Area2015.restricted
end PEqualNP.Outside.V_meta_124683__k14.Foudress
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress.Area2047
def available : List ℕ := [54, 221184, 14155776, 532482, 1064964, 4259856]
def cuts : List (ℕ × ℕ) := [(13312050, 7), (13844532, 7), (147492, 4), (196656, 4), (8912930, 4), (12582960, 4), (155686, 5), (204850, 5), (9961510, 5), (13631540, 5), (213044, 5), (13107250, 5), (10117158, 6), (221238, 6), (14155830, 6), (9052194, 4), (9584676, 4), (54, 3), (38, 2), (50, 2), (52, 2), (34, 1)]
def words : List W := [
  packedInput 0x36 0x7f 0x70e1c387 0x0 0x41041040000000000000000000000000,
  packedInput 0x36000 0x1fff80 0x183060c18 0x41041040001000040041000041000000 0x0,
  packedInput 0xd80000 0x7ffe00000 0x60c183060 0x41041040000040001000041000041000 0x0,
  packedInput 0x82002 0xfe00000 0x91224489 0x1000001000000001040000040041040 0x0,
  packedInput 0x104004 0x3f80 0x224489122 0x40040000040000040000040041040001 0x0,
  packedInput 0x410010 0x7f01fc000 0x40810204 0x40001001040001000001001001001000 0x0]
def roots : List St := rootsFromMasks words 0x9e69a69649228a28e38e38e3924924861 [59, 61, 62, 63]
abbrev reject (k nu : ℕ) (s : St) : Bool := !noptF 14377014 4800544 9576470 0x7ffffffff 0x820820820820820820820820820820820 k nu s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : initialStates words 0x7ffffffff 0x820820820820820820820820820820820 0x9e69a69649228a28e38e38e3924924861 8 = roots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds20 : lowerBounds available 1 (cuts.drop 20) := checkedFront 2 (by decide +kernel) True.intro
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds15 : lowerBounds available 1 (cuts.drop 15) := checkedFront 5 (by decide +kernel) bounds20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds10 : lowerBounds available 1 (cuts.drop 10) := checkedFront 5 (by decide +kernel) bounds15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds5 : lowerBounds available 1 (cuts.drop 5) := checkedFront 5 (by decide +kernel) bounds10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower : lowerBounds available 1 cuts := checkedFront 5 (by decide +kernel) bounds5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0 : ((roots.drop 0).take 4).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejected : roots.all (reject 8 1) = true := all_of_pieces _ _ [4] ⟨partR0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma restricted : localRefute available 14377014 8 1 := by
  apply checkLocalSearch (target := 4800544) (ngoal := 9576470) (m60 := 0x7ffffffff) (guard := 0x820820820820820820820820820820820)
    (binit := 0x9e69a69649228a28e38e38e3924924861) (lanes := cuts) (inpw := words)
  · decide +kernel
  · exact lowerBounds_valid lower
  · change (initialStates words 0x7ffffffff 0x820820820820820820820820820820820 0x9e69a69649228a28e38e38e3924924861 8).all (reject 8 1) = true
    rw [enumerated]
    exact rejected
end PEqualNP.Outside.V_meta_124683__k14.Foudress.Area2047
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot2047 : RootImpossible 13 2047 := root_from_cut (by decide +kernel) Area2047.restricted
end PEqualNP.Outside.V_meta_124683__k14.Foudress
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress.Area3039
def available : List ℕ := [1792, 114688, 7340032, 4296032512, 8592065024]
def cuts : List (ℕ × ℕ) := [(30072225792, 6), (30064887552, 5), (30072112896, 5), (21480162560, 5), (25776195072, 5), (21480080640, 4), (25769903616, 4), (99840, 4), (5244160, 4), (116480, 5), (7341824, 5), (7456512, 6), (5326080, 5), (6391296, 5)]
def words : List W := [
  packedInput 0x700 0xfff 0x41041041 0x1 0x0,
  packedInput 0x1c000 0xfff000 0x82082082 0x1001000040001000 0x0,
  packedInput 0x700000 0xfff000000 0x104104104 0x40041000000040 0x0,
  packedInput 0x100104100 0x3f03f 0x30c30c30c 0x40000000041001000000 0x0,
  packedInput 0x200208200 0x3f000fc0 0x492492492 0x1000001000040040000 0x0]
def roots : List St := rootsFromMasks words 0x8e38a38e49249238e38e2 [31]
abbrev reject (k nu : ℕ) (s : St) : Bool := !noptF 30072227584 6374144 30065853440 0xfffffffff 0x820820820820820820820 k nu s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : initialStates words 0xfffffffff 0x820820820820820820820 0x8e38a38e49249238e38e2 8 = roots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds10 : lowerBounds available 1 (cuts.drop 10) := checkedFront 4 (by decide +kernel) True.intro
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds5 : lowerBounds available 1 (cuts.drop 5) := checkedFront 5 (by decide +kernel) bounds10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower : lowerBounds available 1 cuts := checkedFront 5 (by decide +kernel) bounds5
abbrev statesR0 := ((roots.drop 0).take 1)
abbrev statesR0B := statesR0.flatMap (kidsLB 30072227584 0xfffffffff 0x820820820820820820820 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B0 : ((statesR0B.drop 0).take 26).all (reject 7 1) = true := by decide +kernel
abbrev statesR0U := statesR0.flatMap (kidsLU 30072227584 0xfffffffff 0x820820820820820820820 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0U0 : ((statesR0U.drop 0).take 9).all (reject 7 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0 : statesR0.all (reject 8 1) = true := by
  apply splitSearch (depth := 5) [26] [9]
  · decide +kernel
  · exact ⟨partR0B0, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejected : roots.all (reject 8 1) = true := all_of_pieces _ _ [1] ⟨partR0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma restricted : localRefute available 30072227584 8 1 := by
  apply checkLocalSearch (target := 6374144) (ngoal := 30065853440) (m60 := 0xfffffffff) (guard := 0x820820820820820820820)
    (binit := 0x8e38a38e49249238e38e2) (lanes := cuts) (inpw := words)
  · decide +kernel
  · exact lowerBounds_valid lower
  · change (initialStates words 0xfffffffff 0x820820820820820820820 0x8e38a38e49249238e38e2 8).all (reject 8 1) = true
    rw [enumerated]
    exact rejected
end PEqualNP.Outside.V_meta_124683__k14.Foudress.Area3039
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3039 : RootImpossible 13 3039 := root_from_cut (by decide +kernel) Area3039.restricted
end PEqualNP.Outside.V_meta_124683__k14.Foudress
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress.Area3055
def available : List ℕ := [56, 3584, 229376, 134251016, 537004064]
def cuts : List (ℕ × ℕ) := [(939753528, 7), (939524152, 5), (805306416, 4), (939527736, 6), (805309488, 5), (402751512, 5), (402753024, 5), (402753048, 6), (939757056, 6), (233016, 7), (805503024, 4), (805506096, 5), (98328, 4), (99840, 4), (196656, 4), (232960, 5), (229432, 5)]
def words : List W := [
  packedInput 0x38 0xfff 0x41041041 0x40040000001001000000000 0x0,
  packedInput 0xe00 0x3f000 0x186186186 0x1001001001000000040001041 0x0,
  packedInput 0x38000 0xfc0000 0x618618618 0x1041040 0x0,
  packedInput 0x8008208 0x3f03f03f 0x208208208 0x1000041000000001001000 0x0,
  packedInput 0x20020820 0xfc0 0xd34d34d34 0x41000000041040000000 0x0]
def roots : List St := rootsFromMasks words 0x238e49248e48628a38e38a48e1 [31]
abbrev reject (k nu : ℕ) (s : St) : Bool := !noptF 939757112 402719272 537037840 0xfffffffff 0x20820820820820820820820820 k nu s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : initialStates words 0xfffffffff 0x20820820820820820820820820 0x238e49248e48628a38e38a48e1 8 = roots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds15 : lowerBounds available 1 (cuts.drop 15) := checkedFront 2 (by decide +kernel) True.intro
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds10 : lowerBounds available 1 (cuts.drop 10) := checkedFront 5 (by decide +kernel) bounds15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds5 : lowerBounds available 1 (cuts.drop 5) := checkedFront 5 (by decide +kernel) bounds10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower : lowerBounds available 1 cuts := checkedFront 5 (by decide +kernel) bounds5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0 : ((roots.drop 0).take 1).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejected : roots.all (reject 8 1) = true := all_of_pieces _ _ [1] ⟨partR0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma restricted : localRefute available 939757112 8 1 := by
  apply checkLocalSearch (target := 402719272) (ngoal := 537037840) (m60 := 0xfffffffff) (guard := 0x20820820820820820820820820)
    (binit := 0x238e49248e48628a38e38a48e1) (lanes := cuts) (inpw := words)
  · decide +kernel
  · exact lowerBounds_valid lower
  · change (initialStates words 0xfffffffff 0x20820820820820820820820820 0x238e49248e48628a38e38a48e1 8).all (reject 8 1) = true
    rw [enumerated]
    exact rejected
end PEqualNP.Outside.V_meta_124683__k14.Foudress.Area3055
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3055 : RootImpossible 13 3055 := root_from_cut (by decide +kernel) Area3055.restricted
end PEqualNP.Outside.V_meta_124683__k14.Foudress
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress.Area3551
def available : List ℕ := [1792, 114688, 7340032, 4296032512, 17184130048]
def cuts : List (ℕ × ℕ) := [(30072112896, 6), (30064887552, 5), (30072225792, 5), (12888097536, 5), (25776195072, 5), (12888096768, 4), (25769903616, 4), (99840, 4), (3194880, 4), (116480, 5), (7454720, 5), (7456512, 6), (3195648, 5), (6391296, 5)]
def words : List W := [
  packedInput 0x700 0xfff 0x41041041 0x1001000040001000 0x0,
  packedInput 0x1c000 0xfff000 0x82082082 0x1 0x0,
  packedInput 0x700000 0xfff000000 0x104104104 0x40041000000040 0x0,
  packedInput 0x100104100 0x3f03f 0x30c30c30c 0x40000000041001000000 0x0,
  packedInput 0x400410400 0xfc0fc0000 0x861861861 0x1000001000040040000 0x0]
def roots : List St := rootsFromMasks words 0x8e38a38e49249238e38e2 [31]
abbrev reject (k nu : ℕ) (s : St) : Bool := !noptF 30072227584 6374144 30065853440 0xfffffffff 0x820820820820820820820 k nu s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : initialStates words 0xfffffffff 0x820820820820820820820 0x8e38a38e49249238e38e2 8 = roots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds10 : lowerBounds available 1 (cuts.drop 10) := checkedFront 4 (by decide +kernel) True.intro
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds5 : lowerBounds available 1 (cuts.drop 5) := checkedFront 5 (by decide +kernel) bounds10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower : lowerBounds available 1 cuts := checkedFront 5 (by decide +kernel) bounds5
abbrev statesR0 := ((roots.drop 0).take 1)
abbrev statesR0B := statesR0.flatMap (kidsLB 30072227584 0xfffffffff 0x820820820820820820820 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B0 : ((statesR0B.drop 0).take 26).all (reject 7 1) = true := by decide +kernel
abbrev statesR0U := statesR0.flatMap (kidsLU 30072227584 0xfffffffff 0x820820820820820820820 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0U0 : ((statesR0U.drop 0).take 9).all (reject 7 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0 : statesR0.all (reject 8 1) = true := by
  apply splitSearch (depth := 5) [26] [9]
  · decide +kernel
  · exact ⟨partR0B0, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejected : roots.all (reject 8 1) = true := all_of_pieces _ _ [1] ⟨partR0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma restricted : localRefute available 30072227584 8 1 := by
  apply checkLocalSearch (target := 6374144) (ngoal := 30065853440) (m60 := 0xfffffffff) (guard := 0x820820820820820820820)
    (binit := 0x8e38a38e49249238e38e2) (lanes := cuts) (inpw := words)
  · decide +kernel
  · exact lowerBounds_valid lower
  · change (initialStates words 0xfffffffff 0x820820820820820820820 0x8e38a38e49249238e38e2 8).all (reject 8 1) = true
    rw [enumerated]
    exact rejected
end PEqualNP.Outside.V_meta_124683__k14.Foudress.Area3551
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3551 : RootImpossible 13 3551 := root_from_cut (by decide +kernel) Area3551.restricted
end PEqualNP.Outside.V_meta_124683__k14.Foudress
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress.Area3583
def available : List ℕ := [28, 1792, 114688, 7340032, 1065220, 4260880]
def cuts : List (ℕ × ℕ) := [(116508, 7), (7454748, 7), (49164, 4), (98328, 4), (99840, 4), (3194880, 4), (116480, 5), (7454720, 5), (114716, 5), (7456512, 6), (49932, 5), (3195648, 5), (6389784, 5), (6391296, 5), (7341852, 6), (7341824, 4), (28, 2), (12, 1), (24, 1), (1536, 1), (3145728, 1), (3195660, 5)]
def words : List W := [
  packedInput 0x1c 0x1f 0xc6318c63 0x1040000040040040040041041000000 0x1041000000000000000000000000,
  packedInput 0x700 0x7fe0 0x108421084 0x1001041000001000001040040041040 0x40000000000000000000000000000,
  packedInput 0x1c000 0x1ff8000 0x210842108 0x1041041041000000000000000000000 0x0,
  packedInput 0x700000 0x7fe000000 0x421084210 0x41041000000001001001001041001 0x1000000000000000000000000000000,
  packedInput 0x104104 0xf83e0 0x46318c631 0x41000000041000000000001040000 0x0,
  packedInput 0x410410 0x7c1f00000 0x18c6318c6 0x41000040000000041000000040001000 0x0]
def roots : List St := rootsFromMasks words 0x8e79e79e69228e38e38a38e3924924861 [55, 59, 61, 62, 63]
abbrev reject (k nu : ℕ) (s : St) : Bool := !noptF 7456540 6374152 1082388 0x7ffffffff 0x820820820820820820820820820820820 k nu s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : initialStates words 0x7ffffffff 0x820820820820820820820820820820820 0x8e79e79e69228e38e38a38e3924924861 8 = roots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds20 : lowerBounds available 1 (cuts.drop 20) := checkedFront 2 (by decide +kernel) True.intro
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds15 : lowerBounds available 1 (cuts.drop 15) := checkedFront 5 (by decide +kernel) bounds20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds10 : lowerBounds available 1 (cuts.drop 10) := checkedFront 5 (by decide +kernel) bounds15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds5 : lowerBounds available 1 (cuts.drop 5) := checkedFront 5 (by decide +kernel) bounds10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower : lowerBounds available 1 cuts := checkedFront 5 (by decide +kernel) bounds5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0 : ((roots.drop 0).take 5).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejected : roots.all (reject 8 1) = true := all_of_pieces _ _ [5] ⟨partR0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma restricted : localRefute available 7456540 8 1 := by
  apply checkLocalSearch (target := 6374152) (ngoal := 1082388) (m60 := 0x7ffffffff) (guard := 0x820820820820820820820820820820820)
    (binit := 0x8e79e79e69228e38e38a38e3924924861) (lanes := cuts) (inpw := words)
  · decide +kernel
  · exact lowerBounds_valid lower
  · change (initialStates words 0x7ffffffff 0x820820820820820820820820820820820 0x8e79e79e69228e38e38a38e3924924861 8).all (reject 8 1) = true
    rw [enumerated]
    exact rejected
end PEqualNP.Outside.V_meta_124683__k14.Foudress.Area3583
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3583 : RootImpossible 13 3583 := root_from_cut (by decide +kernel) Area3583.restricted
end PEqualNP.Outside.V_meta_124683__k14.Foudress
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress.Area3807
def available : List ℕ := [1920, 122880, 7864320, 2148016256, 8592065024, 17184130048]
def cuts : List (ℕ × ℕ) := [(30072227584, 8), (15036113792, 8), (23628178816, 8), (30064887552, 6), (32212379520, 7), (3728256, 7), (5858688, 7), (7989120, 8), (32220120960, 6), (32220241920, 6), (15036056448, 5), (15036112896, 5), (23628088704, 5), (23628177408, 5), (30072112896, 5), (30072225792, 5), (6444048768, 5), (12888097536, 5), (21480162560, 5), (6444024192, 4), (6444048384, 4), (12888096768, 4)]
def words : List W := [
  packedInput 0x780 0x3ffff 0xc06030180c0603 0x41000000040040040040000000000000 0x0,
  packedInput 0x1e000 0xffffc0000 0x30180c06030180c 0x40000001001001001000000000000 0x0,
  packedInput 0x780000 0x7ffffff000000000 0x402010080402010 0x1040000 0x0,
  packedInput 0x80082080 0x1ff000000000 0x944a25128944a25 0x40001040041000000000000000040001 0x0,
  packedInput 0x200208200 0x3fe0000003fe00 0x2211088442211088 0x1041001000041000000001000001000 0x0,
  packedInput 0x400410400 0x7fc0000ff8000000 0x40a05028140a0502 0x41040041000000041000000040000040 0x0]
def roots : List St := rootsFromMasks words 0x9659649249249249248e38628a28e1861 [63]
abbrev reject (k nu : ℕ) (s : St) : Bool := !noptF 32220243840 6898432 32213345408 0x7fffffffffffffff 0x820820820820820820820820820820820 k nu s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : initialStates words 0x7fffffffffffffff 0x820820820820820820820820820820820 0x9659649249249249248e38628a28e1861 9 = roots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds20 : lowerBounds available 1 (cuts.drop 20) := checkedFront 2 (by decide +kernel) True.intro
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds15 : lowerBounds available 1 (cuts.drop 15) := checkedFront 5 (by decide +kernel) bounds20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds10 : lowerBounds available 1 (cuts.drop 10) := checkedFront 5 (by decide +kernel) bounds15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds5 : lowerBounds available 1 (cuts.drop 5) := checkedFront 5 (by decide +kernel) bounds10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower : lowerBounds available 1 cuts := checkedFront 5 (by decide +kernel) bounds5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0 : ((roots.drop 0).take 1).all (reject 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejected : roots.all (reject 9 1) = true := all_of_pieces _ _ [1] ⟨partR0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma restricted : localRefute available 32220243840 9 1 := by
  apply checkLocalSearch (target := 6898432) (ngoal := 32213345408) (m60 := 0x7fffffffffffffff) (guard := 0x820820820820820820820820820820820)
    (binit := 0x9659649249249249248e38628a28e1861) (lanes := cuts) (inpw := words)
  · decide +kernel
  · exact lowerBounds_valid lower
  · change (initialStates words 0x7fffffffffffffff 0x820820820820820820820820820820820 0x9659649249249249248e38628a28e1861 9).all (reject 9 1) = true
    rw [enumerated]
    exact rejected
end PEqualNP.Outside.V_meta_124683__k14.Foudress.Area3807
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3807 : RootImpossible 13 3807 := root_from_cut (by decide +kernel) Area3807.restricted
end PEqualNP.Outside.V_meta_124683__k14.Foudress
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress.Area3823
def available : List ℕ := [14, 57344, 3670016, 34086914, 136347656]
def cuts : List (ℕ × ℕ) := [(238608384, 7), (238551040, 5), (102236160, 4), (238551054, 6), (102236166, 5), (201375756, 5), (204521472, 5), (204521484, 6), (234938382, 6), (3727374, 7), (102260736, 4), (102260742, 5), (49164, 4), (1597440, 4), (3194880, 4), (57358, 5), (3727360, 5)]
def words : List W := [
  packedInput 0xe 0x3f 0xc30c30c3 0x1001040001000001000001041 0x0,
  packedInput 0xe000 0xfc0 0x30c30c30c 0x1041040 0x0,
  packedInput 0x380000 0xfff000 0x410410410 0x40001000001000040000000 0x0,
  packedInput 0x2082002 0x3f000 0x965965965 0x1001000000041040000000 0x0,
  packedInput 0x8208008 0xfc0fc003f 0x208208208 0x40041000000001001000 0x0]
def roots : List St := rootsFromMasks words 0x238e49248e48628a38e38a48e1 [31]
abbrev reject (k nu : ℕ) (s : St) : Bool := !noptF 238608398 203964424 34643974 0xfffffffff 0x20820820820820820820820820 k nu s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : initialStates words 0xfffffffff 0x20820820820820820820820820 0x238e49248e48628a38e38a48e1 8 = roots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds15 : lowerBounds available 1 (cuts.drop 15) := checkedFront 2 (by decide +kernel) True.intro
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds10 : lowerBounds available 1 (cuts.drop 10) := checkedFront 5 (by decide +kernel) bounds15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds5 : lowerBounds available 1 (cuts.drop 5) := checkedFront 5 (by decide +kernel) bounds10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower : lowerBounds available 1 cuts := checkedFront 5 (by decide +kernel) bounds5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0 : ((roots.drop 0).take 1).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejected : roots.all (reject 8 1) = true := all_of_pieces _ _ [1] ⟨partR0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma restricted : localRefute available 238608398 8 1 := by
  apply checkLocalSearch (target := 203964424) (ngoal := 34643974) (m60 := 0xfffffffff) (guard := 0x20820820820820820820820820)
    (binit := 0x238e49248e48628a38e38a48e1) (lanes := cuts) (inpw := words)
  · decide +kernel
  · exact lowerBounds_valid lower
  · change (initialStates words 0xfffffffff 0x20820820820820820820820820 0x238e49248e48628a38e38a48e1 8).all (reject 8 1) = true
    rw [enumerated]
    exact rejected
end PEqualNP.Outside.V_meta_124683__k14.Foudress.Area3823
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3823 : RootImpossible 13 3823 := root_from_cut (by decide +kernel) Area3823.restricted
end PEqualNP.Outside.V_meta_124683__k14.Foudress
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress.Area3839
def available : List ℕ := [46, 188416, 12058624, 532482, 2129928, 8519712]
def cuts : List (ℕ × ℕ) := [(3727374, 7), (11714604, 7), (49164, 4), (147492, 4), (1597440, 4), (3194880, 4), (57358, 5), (155686, 5), (10117120, 5), (11714560, 5), (180268, 5), (3727360, 5), (10117158, 6), (188462, 6), (12247040, 6), (1597446, 4), (9584676, 4), (188416, 3), (57344, 2), (155648, 2), (180224, 2), (24576, 1)]
def words : List W := [
  packedInput 0x2e 0x3fff 0x3060c183 0x41041040001000040041000041000000 0x0,
  packedInput 0x2e000 0x1fc000 0x1c3870e1c 0x0 0x41041040000000000000000000000000,
  packedInput 0xb80000 0x7ffe00000 0x60c183060 0x41041040000040001000041000041000 0x0,
  packedInput 0x82002 0xfe00000 0x50a14285 0x1000001000000001040000040041040 0x0,
  packedInput 0x208008 0x7f000007f 0x81020408 0x40040001040001000001040001040000 0x0,
  packedInput 0x820020 0x3f80 0x50a142850 0x40001000040000040000001041001001 0x0]
def roots : List St := rootsFromMasks words 0x9e69a69649228a28e38e38e3924924861 [59, 61, 62, 63]
abbrev reject (k nu : ℕ) (s : St) : Bool := !noptF 12247086 2637864 9609222 0x7ffffffff 0x820820820820820820820820820820820 k nu s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : initialStates words 0x7ffffffff 0x820820820820820820820820820820820 0x9e69a69649228a28e38e38e3924924861 8 = roots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds20 : lowerBounds available 1 (cuts.drop 20) := checkedFront 2 (by decide +kernel) True.intro
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds15 : lowerBounds available 1 (cuts.drop 15) := checkedFront 5 (by decide +kernel) bounds20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds10 : lowerBounds available 1 (cuts.drop 10) := checkedFront 5 (by decide +kernel) bounds15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds5 : lowerBounds available 1 (cuts.drop 5) := checkedFront 5 (by decide +kernel) bounds10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower : lowerBounds available 1 cuts := checkedFront 5 (by decide +kernel) bounds5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0 : ((roots.drop 0).take 4).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejected : roots.all (reject 8 1) = true := all_of_pieces _ _ [4] ⟨partR0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma restricted : localRefute available 12247086 8 1 := by
  apply checkLocalSearch (target := 2637864) (ngoal := 9609222) (m60 := 0x7ffffffff) (guard := 0x820820820820820820820820820820820)
    (binit := 0x9e69a69649228a28e38e38e3924924861) (lanes := cuts) (inpw := words)
  · decide +kernel
  · exact lowerBounds_valid lower
  · change (initialStates words 0x7ffffffff 0x820820820820820820820820820820820 0x9e69a69649228a28e38e38e3924924861 8).all (reject 8 1) = true
    rw [enumerated]
    exact rejected
end PEqualNP.Outside.V_meta_124683__k14.Foudress.Area3839
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3839 : RootImpossible 13 3839 := root_from_cut (by decide +kernel) Area3839.restricted
end PEqualNP.Outside.V_meta_124683__k14.Foudress
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress.Area3959
def available : List ℕ := [1920, 122880, 1065216, 2130432, 4260864]
def cuts : List (ℕ × ℕ) := [(3728256, 7), (5858688, 7), (3670912, 5), (5857280, 5), (1573248, 4), (1597440, 4), (1597824, 5), (6923904, 6), (7866240, 5), (7987200, 5), (2663040, 4), (3727360, 4), (4793472, 4), (5768576, 4), (3194880, 4), (5244160, 4), (3195648, 5), (5326080, 5), (7456512, 6), (7341824, 5), (7454720, 5)]
def words : List W := [
  packedInput 0x780 0x3ff 0xc6318c63 0x1000000001000040040000040040000 0x0,
  packedInput 0x1e000 0xffc00 0x318c6318c 0x40000040040000001000001001000 0x0,
  packedInput 0x104100 0x7c1f 0x421084210 0x1001000040000000000 0x0,
  packedInput 0x208200 0x3e0003e0 0x210842108 0x40040041000000001041040040 0x0,
  packedInput 0x410400 0x7c00f8000 0x84210842 0x1001000041000001041001001 0x0]
def roots : List St := rootsFromMasks words 0x238e28e39249249248e38a39248e3861 [31]
abbrev reject (k nu : ℕ) (s : St) : Bool := !noptF 7989120 6898432 1090688 0x7ffffffff 0x20820820820820820820820820820820 k nu s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : initialStates words 0x7ffffffff 0x20820820820820820820820820820820 0x238e28e39249249248e38a39248e3861 8 = roots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds20 : lowerBounds available 1 (cuts.drop 20) := checkedFront 1 (by decide +kernel) True.intro
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds15 : lowerBounds available 1 (cuts.drop 15) := checkedFront 5 (by decide +kernel) bounds20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds10 : lowerBounds available 1 (cuts.drop 10) := checkedFront 5 (by decide +kernel) bounds15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds5 : lowerBounds available 1 (cuts.drop 5) := checkedFront 5 (by decide +kernel) bounds10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower : lowerBounds available 1 cuts := checkedFront 5 (by decide +kernel) bounds5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0 : ((roots.drop 0).take 1).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejected : roots.all (reject 8 1) = true := all_of_pieces _ _ [1] ⟨partR0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma restricted : localRefute available 7989120 8 1 := by
  apply checkLocalSearch (target := 6898432) (ngoal := 1090688) (m60 := 0x7ffffffff) (guard := 0x20820820820820820820820820820820)
    (binit := 0x238e28e39249249248e38a39248e3861) (lanes := cuts) (inpw := words)
  · decide +kernel
  · exact lowerBounds_valid lower
  · change (initialStates words 0x7ffffffff 0x20820820820820820820820820820820 0x238e28e39249249248e38a39248e3861 8).all (reject 8 1) = true
    rw [enumerated]
    exact rejected
end PEqualNP.Outside.V_meta_124683__k14.Foudress.Area3959
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3959 : RootImpossible 13 3959 := root_from_cut (by decide +kernel) Area3959.restricted
end PEqualNP.Outside.V_meta_124683__k14.Foudress
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress.Area3999
def available : List ℕ := [1856, 118784, 7602176, 4296032512, 8592065024, 17184130048]
def cuts : List (ℕ × ℕ) := [(31138633536, 8), (31146116928, 8), (31146233856, 8), (13962104832, 6), (22554084672, 6), (26843649600, 6), (13962105664, 7), (22554170688, 7), (26850203200, 7), (13958697792, 5), (13962052416, 5), (22548665664, 5), (22554169344, 5), (26850100800, 5), (26850201600, 5), (13958696960, 4), (13962051584, 4), (22548579648, 4), (22554083328, 4), (26843547200, 4), (26843648000, 4), (31138514752, 5)]
def words : List W := [
  packedInput 0x740 0x3ffff 0x41041041041041 0x1001001041001000000000000041000 0x0,
  packedInput 0x1d000 0xffffc0000 0x82082082082082 0x40041041000040001000000001000040 0x0,
  packedInput 0x740000 0x3ffff000000000 0x104104104104104 0x41040040040000040040000040000001 0x0,
  packedInput 0x100104100 0x3f000fc0 0x30c30c30c30c30c 0x1040000001040000001000040000000 0x0,
  packedInput 0x200208200 0xfc000003f000 0x492492492492492 0x1040000001040000040001000000 0x0,
  packedInput 0x400410400 0x3f000fc0000000 0x861861861861861 0x1040000001040001000040000 0x0]
def roots : List St := rootsFromMasks words 0x9259659659649249249228a28e38e1861 [63]
abbrev reject (k nu : ℕ) (s : St) : Bool := !noptF 31146235712 1080382272 30065853440 0xfffffffffffffff 0x820820820820820820820820820820820 k nu s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : initialStates words 0xfffffffffffffff 0x820820820820820820820820820820820 0x9259659659649249249228a28e38e1861 9 = roots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds20 : lowerBounds available 1 (cuts.drop 20) := checkedFront 2 (by decide +kernel) True.intro
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds15 : lowerBounds available 1 (cuts.drop 15) := checkedFront 5 (by decide +kernel) bounds20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds10 : lowerBounds available 1 (cuts.drop 10) := checkedFront 5 (by decide +kernel) bounds15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds5 : lowerBounds available 1 (cuts.drop 5) := checkedFront 5 (by decide +kernel) bounds10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower : lowerBounds available 1 cuts := checkedFront 5 (by decide +kernel) bounds5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0 : ((roots.drop 0).take 1).all (reject 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejected : roots.all (reject 9 1) = true := all_of_pieces _ _ [1] ⟨partR0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma restricted : localRefute available 31146235712 9 1 := by
  apply checkLocalSearch (target := 1080382272) (ngoal := 30065853440) (m60 := 0xfffffffffffffff) (guard := 0x820820820820820820820820820820820)
    (binit := 0x9259659659649249249228a28e38e1861) (lanes := cuts) (inpw := words)
  · decide +kernel
  · exact lowerBounds_valid lower
  · change (initialStates words 0xfffffffffffffff 0x820820820820820820820820820820820 0x9259659659649249249228a28e38e1861 9).all (reject 9 1) = true
    rw [enumerated]
    exact rejected
end PEqualNP.Outside.V_meta_124683__k14.Foudress.Area3999
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3999 : RootImpossible 13 3999 := root_from_cut (by decide +kernel) Area3999.restricted
end PEqualNP.Outside.V_meta_124683__k14.Foudress
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress.Area4087
def available : List ℕ := [1920, 122880, 532608, 1065216, 2130432, 4260864]
def cuts : List (ℕ × ℕ) := [(3728256, 7), (5858688, 7), (1573248, 4), (1597440, 4), (3194880, 4), (5244160, 4), (3195648, 5), (5326080, 5), (1597824, 5), (7456512, 6), (3670912, 5), (5857280, 5), (7341824, 5), (7454720, 5), (6923904, 6), (6391296, 4), (532608, 2), (524416, 1), (532480, 1), (2129920, 1), (4195328, 1), (7866240, 5)]
def words : List W := [
  packedInput 0x780 0x3ff 0xc6318c63 0x41000000040040000000001040000 0x0,
  packedInput 0x1e000 0xffc00 0x318c6318c 0x41000040000001001000000040001000 0x0,
  packedInput 0x82080 0x1f00000 0x14a5294a5 0x1040000040041000040041041000000 0x1041000000000000000000000000,
  packedInput 0x104100 0x7c1f 0x421084210 0x1041041041000000000000000000000 0x0,
  packedInput 0x208200 0x3e0003e0 0x210842108 0x1001041000000040001040040041040 0x40000000000000000000000000000,
  packedInput 0x410400 0x7c00f8000 0x84210842 0x41041000000001001001001041001 0x1000000000000000000000000000000]
def roots : List St := rootsFromMasks words 0x8e79e79e69228e38e38a38e3924924861 [31, 47, 55, 59, 63]
abbrev reject (k nu : ℕ) (s : St) : Bool := !noptF 7989120 6898432 1090688 0x7ffffffff 0x820820820820820820820820820820820 k nu s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : initialStates words 0x7ffffffff 0x820820820820820820820820820820820 0x8e79e79e69228e38e38a38e3924924861 8 = roots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds20 : lowerBounds available 1 (cuts.drop 20) := checkedFront 2 (by decide +kernel) True.intro
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds15 : lowerBounds available 1 (cuts.drop 15) := checkedFront 5 (by decide +kernel) bounds20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds10 : lowerBounds available 1 (cuts.drop 10) := checkedFront 5 (by decide +kernel) bounds15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds5 : lowerBounds available 1 (cuts.drop 5) := checkedFront 5 (by decide +kernel) bounds10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower : lowerBounds available 1 cuts := checkedFront 5 (by decide +kernel) bounds5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0 : ((roots.drop 0).take 5).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejected : roots.all (reject 8 1) = true := all_of_pieces _ _ [5] ⟨partR0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma restricted : localRefute available 7989120 8 1 := by
  apply checkLocalSearch (target := 6898432) (ngoal := 1090688) (m60 := 0x7ffffffff) (guard := 0x820820820820820820820820820820820)
    (binit := 0x8e79e79e69228e38e38a38e3924924861) (lanes := cuts) (inpw := words)
  · decide +kernel
  · exact lowerBounds_valid lower
  · change (initialStates words 0x7ffffffff 0x820820820820820820820820820820820 0x8e79e79e69228e38e38a38e3924924861 8).all (reject 8 1) = true
    rw [enumerated]
    exact rejected
end PEqualNP.Outside.V_meta_124683__k14.Foudress.Area4087
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot4087 : RootImpossible 13 4087 := root_from_cut (by decide +kernel) Area4087.restricted
end PEqualNP.Outside.V_meta_124683__k14.Foudress
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress.Area4091
def available : List ℕ := [28, 1792, 7340032, 1065220, 2130440, 4260880]
def cuts : List (ℕ × ℕ) := [(116508, 7), (7454748, 7), (49164, 4), (98328, 4), (99840, 4), (3194880, 4), (49932, 5), (3195648, 5), (6389784, 5), (6391296, 5), (99864, 5), (3194892, 5), (7456512, 6), (3195660, 6), (6391320, 6), (116480, 5), (7454720, 5), (5326100, 5), (5326080, 4), (66576, 2), (1064964, 2), (16388, 1)]
def words : List W := [
  packedInput 0x1c 0x1f 0xc6318c63 0x1001040001000040040041000000 0x0,
  packedInput 0x700 0x7fe0 0x108421084 0x41000001000000040001000040041040 0x0,
  packedInput 0x700000 0x7fe000000 0x421084210 0x40040000040000001000001001041001 0x0,
  packedInput 0x104104 0xf83e0 0x46318c631 0x40000001000001041000001040000 0x41000000000000000000000000000000,
  packedInput 0x208208 0x3e007c1f 0x210842108 0x41041040000000000000000000000000 0x0,
  packedInput 0x410410 0x7c1f00000 0x18c6318c6 0x41000000000040040000041040001000 0x40000000000000000000000000000]
def roots : List St := rootsFromMasks words 0x9e69a48e38e28a28e38e38e3924924861 [31, 47, 55, 63]
abbrev reject (k nu : ℕ) (s : St) : Bool := !noptF 7456540 6374152 1082388 0x7ffffffff 0x820820820820820820820820820820820 k nu s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : initialStates words 0x7ffffffff 0x820820820820820820820820820820820 0x9e69a48e38e28a28e38e38e3924924861 8 = roots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds20 : lowerBounds available 1 (cuts.drop 20) := checkedFront 2 (by decide +kernel) True.intro
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds15 : lowerBounds available 1 (cuts.drop 15) := checkedFront 5 (by decide +kernel) bounds20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds10 : lowerBounds available 1 (cuts.drop 10) := checkedFront 5 (by decide +kernel) bounds15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds5 : lowerBounds available 1 (cuts.drop 5) := checkedFront 5 (by decide +kernel) bounds10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower : lowerBounds available 1 cuts := checkedFront 5 (by decide +kernel) bounds5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0 : ((roots.drop 0).take 4).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejected : roots.all (reject 8 1) = true := all_of_pieces _ _ [4] ⟨partR0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma restricted : localRefute available 7456540 8 1 := by
  apply checkLocalSearch (target := 6374152) (ngoal := 1082388) (m60 := 0x7ffffffff) (guard := 0x820820820820820820820820820820820)
    (binit := 0x9e69a48e38e28a28e38e38e3924924861) (lanes := cuts) (inpw := words)
  · decide +kernel
  · exact lowerBounds_valid lower
  · change (initialStates words 0x7ffffffff 0x820820820820820820820820820820820 0x9e69a48e38e28a28e38e38e3924924861 8).all (reject 8 1) = true
    rw [enumerated]
    exact rejected
end PEqualNP.Outside.V_meta_124683__k14.Foudress.Area4091
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot4091 : RootImpossible 13 4091 := root_from_cut (by decide +kernel) Area4091.restricted
end PEqualNP.Outside.V_meta_124683__k14.Foudress
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress.Area4094
def available : List ℕ := [3328, 212992, 13631488, 1065220, 4260880, 8521760]
def cuts : List (ℕ × ℕ) := [(216372, 7), (13844532, 7), (2340, 4), (147492, 4), (196656, 4), (12582960, 4), (199728, 5), (9439524, 5), (9584676, 5), (12586032, 5), (149796, 5), (12779568, 5), (13634868, 6), (9586980, 6), (12782640, 6), (3380, 4), (13631540, 4), (8521760, 3), (133152, 2), (8390688, 2), (8519712, 2), (2080, 1)]
def words : List W := [
  packedInput 0xd00 0x3f80 0xc183060c 0x1000001000000040001000041040040 0x0,
  packedInput 0x34000 0xfffc000 0x102040810 0x40040001040001000040040040001000 0x0,
  packedInput 0xd00000 0x7f0000000 0x60c183060 0x40001000040000001000001001041001 0x0,
  packedInput 0x104104 0x1fff80 0x2142850a1 0x41041040001000040040001041000000 0x0,
  packedInput 0x410410 0x7ffe00000 0x60c18306 0x41041040000040001001040000041000 0x0,
  packedInput 0x820820 0x7f 0x58b162c58 0x0 0x41041040000000000000000000000000]
def roots : List St := rootsFromMasks words 0x9e69a69649228a28e38e38e3924924861 [31, 47, 55, 63]
abbrev reject (k nu : ℕ) (s : St) : Bool := !noptF 13847860 4276512 9571348 0x7ffffffff 0x820820820820820820820820820820820 k nu s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : initialStates words 0x7ffffffff 0x820820820820820820820820820820820 0x9e69a69649228a28e38e38e3924924861 8 = roots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds20 : lowerBounds available 1 (cuts.drop 20) := checkedFront 2 (by decide +kernel) True.intro
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds15 : lowerBounds available 1 (cuts.drop 15) := checkedFront 5 (by decide +kernel) bounds20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds10 : lowerBounds available 1 (cuts.drop 10) := checkedFront 5 (by decide +kernel) bounds15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds5 : lowerBounds available 1 (cuts.drop 5) := checkedFront 5 (by decide +kernel) bounds10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower : lowerBounds available 1 cuts := checkedFront 5 (by decide +kernel) bounds5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0 : ((roots.drop 0).take 4).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejected : roots.all (reject 8 1) = true := all_of_pieces _ _ [4] ⟨partR0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma restricted : localRefute available 13847860 8 1 := by
  apply checkLocalSearch (target := 4276512) (ngoal := 9571348) (m60 := 0x7ffffffff) (guard := 0x820820820820820820820820820820820)
    (binit := 0x9e69a69649228a28e38e38e3924924861) (lanes := cuts) (inpw := words)
  · decide +kernel
  · exact lowerBounds_valid lower
  · change (initialStates words 0x7ffffffff 0x820820820820820820820820820820820 0x9e69a69649228a28e38e38e3924924861 8).all (reject 8 1) = true
    rw [enumerated]
    exact rejected
end PEqualNP.Outside.V_meta_124683__k14.Foudress.Area4094
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot4094 : RootImpossible 13 4094 := root_from_cut (by decide +kernel) Area4094.restricted
end PEqualNP.Outside.V_meta_124683__k14.Foudress

namespace PEqualNP.Outside.V_meta_124683__k14.Foudress.Area3071
def available : List ℕ := [62, 3968, 253952, 16252928, 532610, 1065220, 2130440, 8521760]
def cuts : List (ℕ × ℕ) := [(233016, 7), (14909496, 7), (15441978, 8), (15974460, 8), (249660, 8), (14377014, 8), (14913080, 8), (241338, 8), (16506942, 9), (98328, 4), (99840, 4), (196656, 4), (5244160, 4), (12582960, 4), (106522, 5), (108160, 5), (116480, 5), (204850, 5), (232960, 5), (7341824, 5), (13631540, 5), (13634816, 5)]
def words : List W := [
  packedInput 0x3e 0x3fffff 0x700e01c0380700e01c03807 0x40041001040001001000000000000000 0x0,
  packedInput 0xf80 0xfffffc00000 0x380700e01c0380700e01c038 0x1000040001040040041000040041040 0x0,
  packedInput 0x3e000 0x3fffff00000000000 0x1c0380700e01c0380700e01c0 0x41040000000041000000000000000000 0x0,
  packedInput 0xf80000 0x7fffffffc0000000000000000 0x600c0180300600c0180300600 0x1041041000041040040001000001 0x0,
  packedInput 0x82082 0x1ffc0000000000000000 0x490921242484909212424849 0x41041001000041041040001001040041 0x0,
  packedInput 0x104104 0x7ff001ffc00000 0x2024048090120240480901202 0x1040041040041040041000001041 0x0,
  packedInput 0x208208 0xffe00000000ffe000007ff 0x801002004008010020040080 0x41000040000041040000000040000000 0x0,
  packedInput 0x820820 0x3ff800 0x520a4148290520a4148290520 0x40001041001001040000000000000 0x0]
def roots : List St := rootsFromMasks words 0x9659659659659a69a69a18a28a28a28e3 [247, 251, 253, 254, 255]
abbrev reject (k nu : ℕ) (s : St) : Bool := !noptF 16510910 6898472 9612438 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820 k nu s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : initialStates words 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820 0x9659659659659a69a69a18a28a28a28e3 10 = roots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds20 : lowerBounds available 1 (cuts.drop 20) := checkedFront 2 (by decide +kernel) True.intro
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds15 : lowerBounds available 1 (cuts.drop 15) := checkedFront 5 (by decide +kernel) bounds20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds10 : lowerBounds available 1 (cuts.drop 10) := checkedFront 5 (by decide +kernel) bounds15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds5 : lowerBounds available 1 (cuts.drop 5) := checkedFront 5 (by decide +kernel) bounds10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower : lowerBounds available 1 cuts := checkedFront 5 (by decide +kernel) bounds5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0 : ((roots.drop 0).take 2).all (reject 10 1) = true := by decide +kernel
abbrev statesR1 := ((roots.drop 2).take 1)
abbrev statesR1B := statesR1.flatMap (kidsLB 16510910 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR1B0 : ((statesR1B.drop 0).take 14).all (reject 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR1B1 : ((statesR1B.drop 14).take 6).all (reject 9 1) = true := by decide +kernel
abbrev statesR1U := statesR1.flatMap (kidsLU 16510910 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR1U0 : ((statesR1U.drop 0).take 4).all (reject 9 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR1 : statesR1.all (reject 10 1) = true := by
  apply splitSearch (depth := 7) [14, 6] [4]
  · decide +kernel
  · exact ⟨partR1B0, partR1B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR1U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR2 : ((roots.drop 3).take 1).all (reject 10 1) = true := by decide +kernel
abbrev statesR3 := ((roots.drop 4).take 1)
abbrev statesR3B := statesR3.flatMap (kidsLB 16510910 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR3B0 : ((statesR3B.drop 0).take 21).all (reject 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR3B1 : ((statesR3B.drop 21).take 2).all (reject 9 1) = true := by decide +kernel
abbrev statesR3U := statesR3.flatMap (kidsLU 16510910 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR3U0 : ((statesR3U.drop 0).take 3).all (reject 9 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR3 : statesR3.all (reject 10 1) = true := by
  apply splitSearch (depth := 7) [21, 2] [3]
  · decide +kernel
  · exact ⟨partR3B0, partR3B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR3U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejected : roots.all (reject 10 1) = true := all_of_pieces _ _ [2, 1, 1, 1] ⟨partR0, partR1, partR2, partR3, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma restricted : localRefute available 16510910 10 1 := by
  apply checkLocalSearch (target := 6898472) (ngoal := 9612438) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x820820820820820820820820820820820)
    (binit := 0x9659659659659a69a69a18a28a28a28e3) (lanes := cuts) (inpw := words)
  · decide +kernel
  · exact lowerBounds_valid lower
  · change (initialStates words 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820 0x9659659659659a69a69a18a28a28a28e3 10).all (reject 10 1) = true
    rw [enumerated]
    exact rejected
end PEqualNP.Outside.V_meta_124683__k14.Foudress.Area3071
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3071 : RootImpossible 13 3071 := root_from_cut (by decide +kernel) Area3071.restricted
end PEqualNP.Outside.V_meta_124683__k14.Foudress
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress.Area3935
def available : List ℕ := [62, 3968, 16252928, 1040187392, 4363124996, 8726249992, 17452499984, 34904999968]
def cuts : List (ℕ × ℕ) := [(49404185518, 9), (50175934510, 9), (67628433470, 9), (58902187446, 9), (50175937454, 9), (67628437376, 9), (32723437470, 9), (63265312442, 9), (58902183990, 8), (58902187392, 8), (32723437440, 8), (63265308730, 8), (32723435550, 8), (41449687462, 8), (15270937486, 8), (45812812458, 8), (40812153254, 7), (41449685030, 7), (23997187456, 7), (45108169386, 7), (45812809770, 7), (15036056462, 7), (15270936590, 7), (66588250046, 9), (1056444350, 9), (50175937408, 7), (57996217782, 7), (63265312384, 7), (62292233914, 7), (32220120990, 7), (920128950, 8), (511182750, 8), (783813550, 8), (32715573150, 7), (67628433408, 7), (1056440382, 8), (23997187478, 7), (1056444288, 8), (15270937472, 6), (32723435520, 6), (41449687424, 6), (49404182574, 6), (49404185472, 6), (50175934464, 6), (54539059250, 6)]
def words : List W := [
  packedInput 0x3e 0x3fffffff 0x38007000e001c0038007000e001c0038007 0x41001041040001000000000040040000000001000000000001040000040000000 0x0,
  packedInput 0xf80 0xfffffffc0000000 0x1c0038007000e001c0038007000e001c0038 0x1040040040000041000000000000000001001000040000001040001000000001040 0x0,
  packedInput 0xf80000 0x1fffffffffff000000000000000 0x6000c00180030006000c00180030006000c0 0x40000000000000000000000000000000000000000000000000 0x0,
  packedInput 0x3e000000 0x3ffffffffffe00000000000000000000000000 0x180030006000c00180030006000c001800300 0x1040000000000000000041001000040040040001000000000000000000000001 0x0,
  packedInput 0x104100104 0xfffe000000000000001fffc0000000 0x4210842108421084210842108421084210842 0x1000000000000000000000001040000000001040000040000040000040000000000 0x0,
  packedInput 0x208200208 0x7fff00000003fff8000fffe00000007fff 0x8001000200040008001000200040008001000 0x1000001000001000000001000001000000000001041000040000041000000040000 0x0,
  packedInput 0x410400410 0x3fff80000001fffc0000000000000000000000 0x100a20144028805100a20144028805100a2014 0x41041001000000001000000000040001041040041041040000000000001000041 0x0,
  packedInput 0x820800820 0x3fff8000 0x215042a085410a8215042a085410a8215042a0 0x41001000040040040000000001040001000001001001000001000000000 0x0]
def roots : List St := rootsFromMasks words 0x259659659658e48e49238e39249249228a49249249248e38e38e38e38a28a28a28a2 [255]
abbrev reject (k nu : ℕ) (s : St) : Bool := !noptF 67628437438 476578600 67151858838 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 k nu s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : initialStates words 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 0x259659659658e48e49238e39249249228a49249249248e38e38e38e38a28a28a28a2 11 = roots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds40 : lowerBounds available 1 (cuts.drop 40) := checkedFront 5 (by decide +kernel) True.intro
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds35 : lowerBounds available 1 (cuts.drop 35) := checkedFront 5 (by decide +kernel) bounds40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds30 : lowerBounds available 1 (cuts.drop 30) := checkedFront 5 (by decide +kernel) bounds35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds25 : lowerBounds available 1 (cuts.drop 25) := checkedFront 5 (by decide +kernel) bounds30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds20 : lowerBounds available 1 (cuts.drop 20) := checkedFront 5 (by decide +kernel) bounds25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds15 : lowerBounds available 1 (cuts.drop 15) := checkedFront 5 (by decide +kernel) bounds20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds10 : lowerBounds available 1 (cuts.drop 10) := checkedFront 5 (by decide +kernel) bounds15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds5 : lowerBounds available 1 (cuts.drop 5) := checkedFront 5 (by decide +kernel) bounds10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower : lowerBounds available 1 cuts := checkedFront 5 (by decide +kernel) bounds5
abbrev statesR0 := ((roots.drop 0).take 1)
abbrev statesR0B := statesR0.flatMap (kidsLB 67628437438 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B0 : ((statesR0B.drop 0).take 2).all (reject 10 1) = true := by decide +kernel
abbrev statesR0B1 := ((statesR0B.drop 2).take 1)
abbrev statesR0B1B := statesR0B1.flatMap (kidsLB 67628437438 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B1B0 : ((statesR0B1B.drop 0).take 29).all (reject 9 1) = true := by decide +kernel
abbrev statesR0B1U := statesR0B1.flatMap (kidsLU 67628437438 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B1U0 : ((statesR0B1U.drop 0).take 5).all (reject 9 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B1 : statesR0B1.all (reject 10 1) = true := by
  apply splitSearch (depth := 7) [29] [5]
  · decide +kernel
  · exact ⟨partR0B1B0, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0B1U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B2 : ((statesR0B.drop 3).take 2).all (reject 10 1) = true := by decide +kernel
abbrev statesR0B3 := ((statesR0B.drop 5).take 1)
abbrev statesR0B3B := statesR0B3.flatMap (kidsLB 67628437438 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B3B0 : ((statesR0B3B.drop 0).take 8).all (reject 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B3B1 : ((statesR0B3B.drop 8).take 11).all (reject 9 1) = true := by decide +kernel
abbrev statesR0B3U := statesR0B3.flatMap (kidsLU 67628437438 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B3U0 : ((statesR0B3U.drop 0).take 6).all (reject 9 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B3 : statesR0B3.all (reject 10 1) = true := by
  apply splitSearch (depth := 7) [8, 11] [6]
  · decide +kernel
  · exact ⟨partR0B3B0, partR0B3B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0B3U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B4 : ((statesR0B.drop 6).take 1).all (reject 10 1) = true := by decide +kernel
abbrev statesR0B5 := ((statesR0B.drop 7).take 1)
abbrev statesR0B5B := statesR0B5.flatMap (kidsLB 67628437438 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B5B0 : ((statesR0B5B.drop 0).take 11).all (reject 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B5B1 : ((statesR0B5B.drop 11).take 12).all (reject 9 1) = true := by decide +kernel
abbrev statesR0B5U := statesR0B5.flatMap (kidsLU 67628437438 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B5U0 : ((statesR0B5U.drop 0).take 4).all (reject 9 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B5 : statesR0B5.all (reject 10 1) = true := by
  apply splitSearch (depth := 7) [11, 12] [4]
  · decide +kernel
  · exact ⟨partR0B5B0, partR0B5B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0B5U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B6 : ((statesR0B.drop 8).take 1).all (reject 10 1) = true := by decide +kernel
abbrev statesR0B7 := ((statesR0B.drop 9).take 1)
abbrev statesR0B7B := statesR0B7.flatMap (kidsLB 67628437438 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B7B0 : ((statesR0B7B.drop 0).take 16).all (reject 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B7B1 : ((statesR0B7B.drop 16).take 3).all (reject 9 1) = true := by decide +kernel
abbrev statesR0B7U := statesR0B7.flatMap (kidsLU 67628437438 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B7U0 : ((statesR0B7U.drop 0).take 7).all (reject 9 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B7 : statesR0B7.all (reject 10 1) = true := by
  apply splitSearch (depth := 7) [16, 3] [7]
  · decide +kernel
  · exact ⟨partR0B7B0, partR0B7B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0B7U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B8 : ((statesR0B.drop 10).take 1).all (reject 10 1) = true := by decide +kernel
abbrev statesR0B9 := ((statesR0B.drop 11).take 1)
abbrev statesR0B9B := statesR0B9.flatMap (kidsLB 67628437438 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B9B0 : ((statesR0B9B.drop 0).take 30).all (reject 9 1) = true := by decide +kernel
abbrev statesR0B9U := statesR0B9.flatMap (kidsLU 67628437438 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B9U0 : ((statesR0B9U.drop 0).take 6).all (reject 9 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B9 : statesR0B9.all (reject 10 1) = true := by
  apply splitSearch (depth := 7) [30] [6]
  · decide +kernel
  · exact ⟨partR0B9B0, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0B9U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B10 : ((statesR0B.drop 12).take 3).all (reject 10 1) = true := by decide +kernel
abbrev statesR0B11 := ((statesR0B.drop 15).take 1)
abbrev statesR0B11B := statesR0B11.flatMap (kidsLB 67628437438 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B11B0 : ((statesR0B11B.drop 0).take 27).all (reject 9 1) = true := by decide +kernel
abbrev statesR0B11U := statesR0B11.flatMap (kidsLU 67628437438 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B11U0 : ((statesR0B11U.drop 0).take 6).all (reject 9 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B11 : statesR0B11.all (reject 10 1) = true := by
  apply splitSearch (depth := 7) [27] [6]
  · decide +kernel
  · exact ⟨partR0B11B0, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0B11U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B12 : ((statesR0B.drop 16).take 2).all (reject 10 1) = true := by decide +kernel
abbrev statesR0B13 := ((statesR0B.drop 18).take 1)
abbrev statesR0B13B := statesR0B13.flatMap (kidsLB 67628437438 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B13B0 : ((statesR0B13B.drop 0).take 18).all (reject 9 1) = true := by decide +kernel
abbrev statesR0B13U := statesR0B13.flatMap (kidsLU 67628437438 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B13U0 : ((statesR0B13U.drop 0).take 5).all (reject 9 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B13 : statesR0B13.all (reject 10 1) = true := by
  apply splitSearch (depth := 7) [18] [5]
  · decide +kernel
  · exact ⟨partR0B13B0, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0B13U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B14 : ((statesR0B.drop 19).take 4).all (reject 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B15 : ((statesR0B.drop 23).take 2).all (reject 10 1) = true := by decide +kernel
abbrev statesR0B16 := ((statesR0B.drop 25).take 1)
abbrev statesR0B16B := statesR0B16.flatMap (kidsLB 67628437438 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B16B0 : ((statesR0B16B.drop 0).take 16).all (reject 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B16B1 : ((statesR0B16B.drop 16).take 3).all (reject 9 1) = true := by decide +kernel
abbrev statesR0B16U := statesR0B16.flatMap (kidsLU 67628437438 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B16U0 : ((statesR0B16U.drop 0).take 4).all (reject 9 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B16 : statesR0B16.all (reject 10 1) = true := by
  apply splitSearch (depth := 7) [16, 3] [4]
  · decide +kernel
  · exact ⟨partR0B16B0, partR0B16B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0B16U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B17 : ((statesR0B.drop 26).take 5).all (reject 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B18 : ((statesR0B.drop 31).take 5).all (reject 10 1) = true := by decide +kernel
abbrev statesR0U := statesR0.flatMap (kidsLU 67628437438 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0U0 : ((statesR0U.drop 0).take 6).all (reject 10 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0 : statesR0.all (reject 11 1) = true := by
  apply splitSearch (depth := 8) [2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 3, 1, 2, 1, 4, 2, 1, 5, 5] [6]
  · decide +kernel
  · exact ⟨partR0B0, partR0B1, partR0B2, partR0B3, partR0B4, partR0B5, partR0B6, partR0B7, partR0B8, partR0B9, partR0B10, partR0B11, partR0B12, partR0B13, partR0B14, partR0B15, partR0B16, partR0B17, partR0B18, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejected : roots.all (reject 11 1) = true := all_of_pieces _ _ [1] ⟨partR0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma restricted : localRefute available 67628437438 11 1 := by
  apply checkLocalSearch (target := 476578600) (ngoal := 67151858838) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 0x20820820820820820820820820820820820820820820820820820820820820820820)
    (binit := 0x259659659658e48e49238e39249249228a49249249248e38e38e38e38a28a28a28a2) (lanes := cuts) (inpw := words)
  · decide +kernel
  · exact lowerBounds_valid lower
  · change (initialStates words 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 0x259659659658e48e49238e39249249228a49249249248e38e38e38e38a28a28a28a2 11).all (reject 11 1) = true
    rw [enumerated]
    exact rejected
end PEqualNP.Outside.V_meta_124683__k14.Foudress.Area3935
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3935 : RootImpossible 13 3935 := root_from_cut (by decide +kernel) Area3935.restricted
end PEqualNP.Outside.V_meta_124683__k14.Foudress
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress.Area3967
def available : List ℕ := [62, 3968, 253952, 16252928, 1065220, 2130440, 4260880, 8521760]
def cuts : List (ℕ × ℕ) := [(7989120, 8), (1573248, 4), (1597440, 4), (8912930, 4), (3670912, 5), (5857280, 5), (9961510, 5), (9963904, 5), (10117120, 5), (11010090, 5), (12058670, 6), (12061568, 6), (14376960, 6), (3727374, 6), (13312050, 6), (7987230, 7), (15441978, 7), (9963942, 6), (10117158, 6), (3728270, 7), (12247086, 7), (14377014, 7), (12250030, 9), (7989150, 9), (16510848, 9), (14380470, 9)]
def words : List W := [
  packedInput 0x3e 0x3fffff 0x700e01c0380700e01c03807 0x1000000000000000001040001040041001041 0x0,
  packedInput 0xf80 0xfffffc00000 0x380700e01c0380700e01c038 0x41001001041041001041001040041000 0x0,
  packedInput 0x3e000 0x3fffff00000000000 0x1c0380700e01c0380700e01c0 0x40000000041040041001040040 0x0,
  packedInput 0xf80000 0x7fffffffc0000000000000000 0x600c0180300600c0180300600 0x0 0x0,
  packedInput 0x104104 0x7ff001ffc00000 0x2024048090120240480901202 0x1001000000040000000040000 0x0,
  packedInput 0x208208 0xffe00000000ffe000007ff 0x801002004008010020040080 0x40000040001040001001000001041040041040 0x0,
  packedInput 0x410410 0x7ff000003ff80000000000000 0x140280500a0140280500a014 0x1001041040000040041041041001041040 0x0,
  packedInput 0x820820 0x3ff800 0x520a4148290520a4148290520 0x40000040000040040000000000041001041 0x0]
def roots : List St := rootsFromMasks words 0x8618618e38e49238e49249249659659659a69a2 [247, 251, 253, 254, 255]
abbrev reject (k nu : ℕ) (s : St) : Bool := !noptF 16510910 6898472 9612438 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820 k nu s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : initialStates words 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820 0x8618618e38e49238e49249249659659659a69a2 10 = roots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds25 : lowerBounds available 1 (cuts.drop 25) := checkedFront 1 (by decide +kernel) True.intro
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds20 : lowerBounds available 1 (cuts.drop 20) := checkedFront 5 (by decide +kernel) bounds25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds15 : lowerBounds available 1 (cuts.drop 15) := checkedFront 5 (by decide +kernel) bounds20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds10 : lowerBounds available 1 (cuts.drop 10) := checkedFront 5 (by decide +kernel) bounds15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds5 : lowerBounds available 1 (cuts.drop 5) := checkedFront 5 (by decide +kernel) bounds10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower : lowerBounds available 1 cuts := checkedFront 5 (by decide +kernel) bounds5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0 : ((roots.drop 0).take 1).all (reject 10 1) = true := by decide +kernel
abbrev statesR1 := ((roots.drop 1).take 1)
abbrev statesR1B := statesR1.flatMap (kidsLB 16510910 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR1B0 : ((statesR1B.drop 0).take 16).all (reject 9 1) = true := by decide +kernel
abbrev statesR1U := statesR1.flatMap (kidsLU 16510910 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR1U0 : ((statesR1U.drop 0).take 4).all (reject 9 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR1 : statesR1.all (reject 10 1) = true := by
  apply splitSearch (depth := 7) [16] [4]
  · decide +kernel
  · exact ⟨partR1B0, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR1U0, finishedPieces (by decide +kernel)⟩
abbrev statesR2 := ((roots.drop 2).take 1)
abbrev statesR2B := statesR2.flatMap (kidsLB 16510910 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR2B0 : ((statesR2B.drop 0).take 7).all (reject 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR2B1 : ((statesR2B.drop 7).take 9).all (reject 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR2B2 : ((statesR2B.drop 16).take 3).all (reject 9 1) = true := by decide +kernel
abbrev statesR2U := statesR2.flatMap (kidsLU 16510910 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR2U0 : ((statesR2U.drop 0).take 5).all (reject 9 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR2 : statesR2.all (reject 10 1) = true := by
  apply splitSearch (depth := 7) [7, 9, 3] [5]
  · decide +kernel
  · exact ⟨partR2B0, partR2B1, partR2B2, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR2U0, finishedPieces (by decide +kernel)⟩
abbrev statesR3 := ((roots.drop 3).take 1)
abbrev statesR3B := statesR3.flatMap (kidsLB 16510910 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR3B0 : ((statesR3B.drop 0).take 19).all (reject 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR3B1 : ((statesR3B.drop 19).take 2).all (reject 9 1) = true := by decide +kernel
abbrev statesR3U := statesR3.flatMap (kidsLU 16510910 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR3U0 : ((statesR3U.drop 0).take 5).all (reject 9 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR3 : statesR3.all (reject 10 1) = true := by
  apply splitSearch (depth := 7) [19, 2] [5]
  · decide +kernel
  · exact ⟨partR3B0, partR3B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR3U0, finishedPieces (by decide +kernel)⟩
abbrev statesR4 := ((roots.drop 4).take 1)
abbrev statesR4B := statesR4.flatMap (kidsLB 16510910 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR4B0 : ((statesR4B.drop 0).take 11).all (reject 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR4B1 : ((statesR4B.drop 11).take 20).all (reject 9 1) = true := by decide +kernel
abbrev statesR4U := statesR4.flatMap (kidsLU 16510910 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR4U0 : ((statesR4U.drop 0).take 4).all (reject 9 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR4 : statesR4.all (reject 10 1) = true := by
  apply splitSearch (depth := 7) [11, 20] [4]
  · decide +kernel
  · exact ⟨partR4B0, partR4B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR4U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejected : roots.all (reject 10 1) = true := all_of_pieces _ _ [1, 1, 1, 1, 1] ⟨partR0, partR1, partR2, partR3, partR4, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma restricted : localRefute available 16510910 10 1 := by
  apply checkLocalSearch (target := 6898472) (ngoal := 9612438) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x820820820820820820820820820820820820820)
    (binit := 0x8618618e38e49238e49249249659659659a69a2) (lanes := cuts) (inpw := words)
  · decide +kernel
  · exact lowerBounds_valid lower
  · change (initialStates words 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820 0x8618618e38e49238e49249249659659659a69a2 10).all (reject 10 1) = true
    rw [enumerated]
    exact rejected
end PEqualNP.Outside.V_meta_124683__k14.Foudress.Area3967
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot3967 : RootImpossible 13 3967 := root_from_cut (by decide +kernel) Area3967.restricted
end PEqualNP.Outside.V_meta_124683__k14.Foudress
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress.Area4031
def available : List ℕ := [55, 3520, 225280, 14417920, 532610, 1065220, 4260880, 8521760]
def cuts : List (ℕ × ℕ) := [(10226151, 8), (10383399, 8), (13897077, 8), (14643255, 9), (220533, 8), (13578291, 8), (14110773, 8), (228855, 8), (203889, 6), (1835463, 6), (1863687, 6), (5506389, 6), (9177315, 6), (9318435, 6), (9701733, 6), (9850917, 6), (12848241, 6), (14114165, 8), (212211, 7), (6123543, 7), (14421495, 9), (6124992, 7)]
def words : List W := [
  packedInput 0x37 0xfffff 0x1c0701c0701c0701c0701c07 0x40000000000000000000000000000000 0x0,
  packedInput 0xdc0 0xfffff00000 0xe0380e0380e0380e0380e038 0x40000040040001000001040040040 0x0,
  packedInput 0x37000 0x3fffffff0000000000 0x300c0300c0300c0300c0300c0 0x1000001001001040040000000001001 0x0,
  packedInput 0xdc0000 0xfffffffc00000000000000000 0xc0300c0300c0300c0300c0300 0x1000000000000001040001000000 0x0,
  packedInput 0x82082 0x3ff00000000000000000000 0x1244912449124491244912449 0x41041000040001001001001000 0x0,
  packedInput 0x104104 0xffc00ffc0000000 0x4090240902409024090240902 0x1001000041000001000040000000 0x0,
  packedInput 0x410410 0xffc00003ff000000000000000 0x501405014050140501405014 0x41041001040000000000041 0x0,
  packedInput 0x820820 0xffc00 0xa82a0a82a0a82a0a82a0a82a0 0x40040000000000041040000000000000 0x0]
def roots : List St := rootsFromMasks words 0x8e18e38a49249249249248a28a28628a2 [247, 251, 253, 254, 255]
abbrev reject (k nu : ℕ) (s : St) : Bool := !noptF 14646775 5067105 9579670 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820 k nu s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : initialStates words 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820 0x8e18e38a49249249249248a28a28628a2 10 = roots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds20 : lowerBounds available 1 (cuts.drop 20) := checkedFront 2 (by decide +kernel) True.intro
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds15 : lowerBounds available 1 (cuts.drop 15) := checkedFront 5 (by decide +kernel) bounds20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds10 : lowerBounds available 1 (cuts.drop 10) := checkedFront 5 (by decide +kernel) bounds15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds5 : lowerBounds available 1 (cuts.drop 5) := checkedFront 5 (by decide +kernel) bounds10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower : lowerBounds available 1 cuts := checkedFront 5 (by decide +kernel) bounds5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0 : ((roots.drop 0).take 2).all (reject 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR1 : ((roots.drop 2).take 2).all (reject 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR2 : ((roots.drop 4).take 1).all (reject 10 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejected : roots.all (reject 10 1) = true := all_of_pieces _ _ [2, 2, 1] ⟨partR0, partR1, partR2, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma restricted : localRefute available 14646775 10 1 := by
  apply checkLocalSearch (target := 5067105) (ngoal := 9579670) (m60 := 0xfffffffffffffffffffffffff) (guard := 0x820820820820820820820820820820820)
    (binit := 0x8e18e38a49249249249248a28a28628a2) (lanes := cuts) (inpw := words)
  · decide +kernel
  · exact lowerBounds_valid lower
  · change (initialStates words 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820 0x8e18e38a49249249249248a28a28628a2 10).all (reject 10 1) = true
    rw [enumerated]
    exact rejected
end PEqualNP.Outside.V_meta_124683__k14.Foudress.Area4031
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot4031 : RootImpossible 13 4031 := root_from_cut (by decide +kernel) Area4031.restricted
end PEqualNP.Outside.V_meta_124683__k14.Foudress
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress.Area4079
def available : List ℕ := [46, 188416, 12058624, 34086914, 68173828, 136347656, 545390624]
def cuts : List (ℕ × ℕ) := [(102236160, 4), (603979812, 4), (102236166, 5), (613416996, 5), (238608384, 6), (738377772, 6), (238608398, 7), (749912108, 7), (647495718, 6), (238551040, 5), (738197548, 5), (238551054, 6), (749731884, 6), (783810606, 7), (771940398, 7), (783998976, 7), (204521484, 5), (771751982, 5), (783810560, 5), (201375756, 4), (204521472, 4), (637534246, 4)]
def words : List W := [
  packedInput 0x2e 0x3ffff 0xc06030180c0603 0x1001000040000000040000001000001 0x0,
  packedInput 0x2e000 0x7fc0000 0x70381c0e070381c 0x40001040000041041041000000041041 0x0,
  packedInput 0xb80000 0x1ffff8000000 0x180c06030180c060 0x40040040001000001000000040000040 0x0,
  packedInput 0x2082002 0xff8000000 0x2150a8542a150a85 0x1040001000001001000040040040040 0x0,
  packedInput 0x4104004 0x3fe00007fc0000 0x884422110884422 0x0 0x0,
  packedInput 0x8208008 0x7fc01ff0000001ff 0x201008040201008 0x40000000000000000001000000041041 0x0,
  packedInput 0x20820020 0x3fe00 0x542a150a8542a150 0x1040001000000040040001001001001 0x0]
def roots : List St := rootsFromMasks words 0x9659649248a28a38e49238a28e3924965 [63, 95, 111, 119, 127]
abbrev reject (k nu : ℕ) (s : St) : Bool := !noptF 783999022 203964456 580034566 0x7fffffffffffffff 0x820820820820820820820820820820820 k nu s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : initialStates words 0x7fffffffffffffff 0x820820820820820820820820820820820 0x9659649248a28a38e49238a28e3924965 9 = roots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds20 : lowerBounds available 1 (cuts.drop 20) := checkedFront 2 (by decide +kernel) True.intro
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds15 : lowerBounds available 1 (cuts.drop 15) := checkedFront 5 (by decide +kernel) bounds20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds10 : lowerBounds available 1 (cuts.drop 10) := checkedFront 5 (by decide +kernel) bounds15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds5 : lowerBounds available 1 (cuts.drop 5) := checkedFront 5 (by decide +kernel) bounds10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower : lowerBounds available 1 cuts := checkedFront 5 (by decide +kernel) bounds5
abbrev statesR0 := ((roots.drop 0).take 1)
abbrev statesR0B := statesR0.flatMap (kidsLB 783999022 0x7fffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B0 : ((statesR0B.drop 0).take 15).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B1 : ((statesR0B.drop 15).take 18).all (reject 8 1) = true := by decide +kernel
abbrev statesR0U := statesR0.flatMap (kidsLU 783999022 0x7fffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0U0 : ((statesR0U.drop 0).take 7).all (reject 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0 : statesR0.all (reject 9 1) = true := by
  apply splitSearch (depth := 6) [15, 18] [7]
  · decide +kernel
  · exact ⟨partR0B0, partR0B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0U0, finishedPieces (by decide +kernel)⟩
abbrev statesR1 := ((roots.drop 1).take 1)
abbrev statesR1B := statesR1.flatMap (kidsLB 783999022 0x7fffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR1B0 : ((statesR1B.drop 0).take 13).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR1B1 : ((statesR1B.drop 13).take 19).all (reject 8 1) = true := by decide +kernel
abbrev statesR1U := statesR1.flatMap (kidsLU 783999022 0x7fffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR1U0 : ((statesR1U.drop 0).take 7).all (reject 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR1 : statesR1.all (reject 9 1) = true := by
  apply splitSearch (depth := 6) [13, 19] [7]
  · decide +kernel
  · exact ⟨partR1B0, partR1B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR1U0, finishedPieces (by decide +kernel)⟩
abbrev statesR2 := ((roots.drop 2).take 1)
abbrev statesR2B := statesR2.flatMap (kidsLB 783999022 0x7fffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR2B0 : ((statesR2B.drop 0).take 18).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR2B1 : ((statesR2B.drop 18).take 9).all (reject 8 1) = true := by decide +kernel
abbrev statesR2U := statesR2.flatMap (kidsLU 783999022 0x7fffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR2U0 : ((statesR2U.drop 0).take 6).all (reject 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR2 : statesR2.all (reject 9 1) = true := by
  apply splitSearch (depth := 6) [18, 9] [6]
  · decide +kernel
  · exact ⟨partR2B0, partR2B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR2U0, finishedPieces (by decide +kernel)⟩
abbrev statesR3 := ((roots.drop 3).take 1)
abbrev statesR3B := statesR3.flatMap (kidsLB 783999022 0x7fffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR3B0 : ((statesR3B.drop 0).take 17).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR3B1 : ((statesR3B.drop 17).take 16).all (reject 8 1) = true := by decide +kernel
abbrev statesR3U := statesR3.flatMap (kidsLU 783999022 0x7fffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR3U0 : ((statesR3U.drop 0).take 7).all (reject 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR3 : statesR3.all (reject 9 1) = true := by
  apply splitSearch (depth := 6) [17, 16] [7]
  · decide +kernel
  · exact ⟨partR3B0, partR3B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR3U0, finishedPieces (by decide +kernel)⟩
abbrev statesR4 := ((roots.drop 4).take 1)
abbrev statesR4B := statesR4.flatMap (kidsLB 783999022 0x7fffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR4B0 : ((statesR4B.drop 0).take 15).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR4B1 : ((statesR4B.drop 15).take 20).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR4B2 : ((statesR4B.drop 35).take 12).all (reject 8 1) = true := by decide +kernel
abbrev statesR4U := statesR4.flatMap (kidsLU 783999022 0x7fffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR4U0 : ((statesR4U.drop 0).take 7).all (reject 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR4 : statesR4.all (reject 9 1) = true := by
  apply splitSearch (depth := 6) [15, 20, 12] [7]
  · decide +kernel
  · exact ⟨partR4B0, partR4B1, partR4B2, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR4U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejected : roots.all (reject 9 1) = true := all_of_pieces _ _ [1, 1, 1, 1, 1] ⟨partR0, partR1, partR2, partR3, partR4, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma restricted : localRefute available 783999022 9 1 := by
  apply checkLocalSearch (target := 203964456) (ngoal := 580034566) (m60 := 0x7fffffffffffffff) (guard := 0x820820820820820820820820820820820)
    (binit := 0x9659649248a28a38e49238a28e3924965) (lanes := cuts) (inpw := words)
  · decide +kernel
  · exact lowerBounds_valid lower
  · change (initialStates words 0x7fffffffffffffff 0x820820820820820820820820820820820 0x9659649248a28a38e49238a28e3924965 9).all (reject 9 1) = true
    rw [enumerated]
    exact rejected
end PEqualNP.Outside.V_meta_124683__k14.Foudress.Area4079
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot4079 : RootImpossible 13 4079 := root_from_cut (by decide +kernel) Area4079.restricted
end PEqualNP.Outside.V_meta_124683__k14.Foudress
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress.Area4093
def available : List ℕ := [60, 245760, 15728640, 1006632960, 68174084, 136348168, 272696336, 545392672]
def cuts : List (ℕ × ℕ) := [(249660, 8), (15978300, 8), (1006882620, 8), (1022611200, 8), (1022365500, 8), (477218588, 8), (954437176, 8), (886263092, 8), (11717420, 7), (14913080, 7), (939757112, 7), (7456540, 7), (13847860, 7), (886050100, 7), (15732540, 7), (15978240, 7), (469878556, 7), (477218560, 7), (872631604, 7), (1006636860, 7), (477103900, 7), (340870420, 7), (116508, 6), (183084, 6), (216372, 6), (233016, 6), (872418612, 6), (7456512, 6), (13634868, 6), (7341852, 6), (11537196, 6), (469878528, 6), (477103872, 6), (5326100, 6), (340788500, 6), (340870400, 6), (409044480, 6), (5244180, 5), (5326080, 5), (6391296, 5), (9439524, 5), (340788480, 5), (402753024, 5), (2860, 5), (116480, 5)]
def words : List W := [
  packedInput 0x3c 0x3ffff 0xc06030180c06030180c0603 0x1001040041001040001040000040000000000000040040000000000000000040000 0x0,
  packedInput 0x3c000 0x3ffff000000000 0xc06030180c06030180c06030 0x40041000040001001001041001000000001040000001040000000000001000000 0x0,
  packedInput 0xf00000 0xffffc0000000000000 0x30180c06030180c06030180c0 0x1041000000000000000040000001041041000041001000000001000000000001001 0x0,
  packedInput 0x3c000000 0x7ffffff000000000000000000 0x4020100804020100804020100 0x1040001041040000040001041040041041000000000041001040041000000000041 0x0,
  packedInput 0x4104104 0x1ff0000001ff007fc0000 0x1048241209048241209048241 0x1000040001000000000000000040000000000000000000001040001000000000 0x0,
  packedInput 0x8208208 0x3fe00007fc0000ff80001ff 0x402010080402010080402010 0x41001040041040000001001001000040001000000041000000040000000000 0x0,
  packedInput 0x10410410 0x7fc0000ff803fe00000000000 0x180c06030180c06030180c06 0x40001000000000000001000000000040000000000000000000001000000000000 0x0,
  packedInput 0x20820820 0x3fe00 0x6a351a8d46a351a8d46a351a8 0x1001040041041041041040040040000001041000041000000040000000040000000 0x0]
def roots : List St := rootsFromMasks words 0x259659659659649249249249249249249248e38e38e38e38e38e38e38a28a28a28a2 [127, 191, 223, 239, 255]
abbrev reject (k nu : ℕ) (s : St) : Bool := !noptF 1022611260 476136232 546475028 0x7ffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 k nu s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : initialStates words 0x7ffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 0x259659659659649249249249249249249248e38e38e38e38e38e38e38a28a28a28a2 10 = roots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds40 : lowerBounds available 1 (cuts.drop 40) := checkedFront 5 (by decide +kernel) True.intro
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds35 : lowerBounds available 1 (cuts.drop 35) := checkedFront 5 (by decide +kernel) bounds40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds30 : lowerBounds available 1 (cuts.drop 30) := checkedFront 5 (by decide +kernel) bounds35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds25 : lowerBounds available 1 (cuts.drop 25) := checkedFront 5 (by decide +kernel) bounds30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds20 : lowerBounds available 1 (cuts.drop 20) := checkedFront 5 (by decide +kernel) bounds25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds15 : lowerBounds available 1 (cuts.drop 15) := checkedFront 5 (by decide +kernel) bounds20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds10 : lowerBounds available 1 (cuts.drop 10) := checkedFront 5 (by decide +kernel) bounds15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds5 : lowerBounds available 1 (cuts.drop 5) := checkedFront 5 (by decide +kernel) bounds10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower : lowerBounds available 1 cuts := checkedFront 5 (by decide +kernel) bounds5
abbrev statesR0 := ((roots.drop 0).take 1)
abbrev statesR0B := statesR0.flatMap (kidsLB 1022611260 0x7ffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B0 : ((statesR0B.drop 0).take 14).all (reject 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B1 : ((statesR0B.drop 14).take 14).all (reject 9 1) = true := by decide +kernel
abbrev statesR0U := statesR0.flatMap (kidsLU 1022611260 0x7ffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0U0 : ((statesR0U.drop 0).take 5).all (reject 9 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0 : statesR0.all (reject 10 1) = true := by
  apply splitSearch (depth := 7) [14, 14] [5]
  · decide +kernel
  · exact ⟨partR0B0, partR0B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0U0, finishedPieces (by decide +kernel)⟩
abbrev statesR1 := ((roots.drop 1).take 1)
abbrev statesR1B := statesR1.flatMap (kidsLB 1022611260 0x7ffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR1B0 : ((statesR1B.drop 0).take 14).all (reject 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR1B1 : ((statesR1B.drop 14).take 14).all (reject 9 1) = true := by decide +kernel
abbrev statesR1U := statesR1.flatMap (kidsLU 1022611260 0x7ffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR1U0 : ((statesR1U.drop 0).take 5).all (reject 9 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR1 : statesR1.all (reject 10 1) = true := by
  apply splitSearch (depth := 7) [14, 14] [5]
  · decide +kernel
  · exact ⟨partR1B0, partR1B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR1U0, finishedPieces (by decide +kernel)⟩
abbrev statesR2 := ((roots.drop 2).take 1)
abbrev statesR2B := statesR2.flatMap (kidsLB 1022611260 0x7ffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR2B0 : ((statesR2B.drop 0).take 26).all (reject 9 1) = true := by decide +kernel
abbrev statesR2U := statesR2.flatMap (kidsLU 1022611260 0x7ffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR2U0 : ((statesR2U.drop 0).take 5).all (reject 9 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR2 : statesR2.all (reject 10 1) = true := by
  apply splitSearch (depth := 7) [26] [5]
  · decide +kernel
  · exact ⟨partR2B0, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR2U0, finishedPieces (by decide +kernel)⟩
abbrev statesR3 := ((roots.drop 3).take 1)
abbrev statesR3B := statesR3.flatMap (kidsLB 1022611260 0x7ffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR3B0 : ((statesR3B.drop 0).take 26).all (reject 9 1) = true := by decide +kernel
abbrev statesR3U := statesR3.flatMap (kidsLU 1022611260 0x7ffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR3U0 : ((statesR3U.drop 0).take 5).all (reject 9 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR3 : statesR3.all (reject 10 1) = true := by
  apply splitSearch (depth := 7) [26] [5]
  · decide +kernel
  · exact ⟨partR3B0, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR3U0, finishedPieces (by decide +kernel)⟩
abbrev statesR4 := ((roots.drop 4).take 1)
abbrev statesR4B := statesR4.flatMap (kidsLB 1022611260 0x7ffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR4B0 : ((statesR4B.drop 0).take 14).all (reject 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR4B1 : ((statesR4B.drop 14).take 10).all (reject 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR4B2 : ((statesR4B.drop 24).take 20).all (reject 9 1) = true := by decide +kernel
abbrev statesR4U := statesR4.flatMap (kidsLU 1022611260 0x7ffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR4U0 : ((statesR4U.drop 0).take 6).all (reject 9 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR4 : statesR4.all (reject 10 1) = true := by
  apply splitSearch (depth := 7) [14, 10, 20] [6]
  · decide +kernel
  · exact ⟨partR4B0, partR4B1, partR4B2, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR4U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejected : roots.all (reject 10 1) = true := all_of_pieces _ _ [1, 1, 1, 1, 1] ⟨partR0, partR1, partR2, partR3, partR4, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma restricted : localRefute available 1022611260 10 1 := by
  apply checkLocalSearch (target := 476136232) (ngoal := 546475028) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x20820820820820820820820820820820820820820820820820820820820820820820)
    (binit := 0x259659659659649249249249249249249248e38e38e38e38e38e38e38a28a28a28a2) (lanes := cuts) (inpw := words)
  · decide +kernel
  · exact lowerBounds_valid lower
  · change (initialStates words 0x7ffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820820820820820 0x259659659659649249249249249249249248e38e38e38e38e38e38e38a28a28a28a2 10).all (reject 10 1) = true
    rw [enumerated]
    exact rejected
end PEqualNP.Outside.V_meta_124683__k14.Foudress.Area4093
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot4093 : RootImpossible 13 4093 := root_from_cut (by decide +kernel) Area4093.restricted
end PEqualNP.Outside.V_meta_124683__k14.Foudress
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress.Area4095
def available : List ℕ := [60, 3840, 245760, 15728640, 1065220, 2130440, 4260880, 8521760]
def cuts : List (ℕ × ℕ) := [(116508, 6), (183084, 6), (7454748, 6), (14909496, 6), (7456512, 6), (216372, 6), (233016, 6), (11714604, 6), (13844532, 6), (249660, 8), (11717420, 7), (14913080, 7), (15974460, 8), (7456540, 7), (13847860, 7), (15978240, 7), (15732540, 6), (13634868, 5), (2860, 4), (49932, 4), (116480, 4), (3195648, 4)]
def words : List W := [
  packedInput 0x3c 0xffff 0x303030303030303 0x41000000040000000000000001000000 0x0,
  packedInput 0xf00 0xffff0000 0xc0c0c0c0c0c0c0c 0x1000001040000041000 0x0,
  packedInput 0x3c000 0xffff00000000 0x3030303030303030 0x1041000000000000000000000000 0x0,
  packedInput 0xf00000 0xffff000000000000 0xc0c0c0c0c0c0c0c0 0x1041000000000000040001040000041 0x0,
  packedInput 0x104104 0xff00ff0000 0x4141414141414141 0x40000001000040000 0x0,
  packedInput 0x208208 0xff0000ff0000ff 0x1010101010101010 0x40001000000001000040000000 0x0,
  packedInput 0x410410 0xff00ff0000000000 0x606060606060606 0x40041000000000001000040000000040 0x0,
  packedInput 0x820820 0xff00 0xa8a8a8a8a8a8a8a8 0x41040000000040000000000001001001 0x0]
def roots : List St := rootsFromMasks words 0x9659659238a28a18a28638e38e38e38e3 [119, 123, 125, 126, 127, 183, 187, 189, 190, 191, 215, 219, 221, 222, 223, 231, 235, 237, 238, 239, 247, 251, 253, 254, 255]
abbrev reject (k nu : ℕ) (s : St) : Bool := !noptF 15978300 6374184 9604116 0xffffffffffffffff 0x820820820820820820820820820820820 k nu s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerated : initialStates words 0xffffffffffffffff 0x820820820820820820820820820820820 0x9659659238a28a18a28638e38e38e38e3 9 = roots := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds20 : lowerBounds available 1 (cuts.drop 20) := checkedFront 2 (by decide +kernel) True.intro
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds15 : lowerBounds available 1 (cuts.drop 15) := checkedFront 5 (by decide +kernel) bounds20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds10 : lowerBounds available 1 (cuts.drop 10) := checkedFront 5 (by decide +kernel) bounds15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds5 : lowerBounds available 1 (cuts.drop 5) := checkedFront 5 (by decide +kernel) bounds10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower : lowerBounds available 1 cuts := checkedFront 5 (by decide +kernel) bounds5
abbrev statesR0 := ((roots.drop 0).take 1)
abbrev statesR0B := statesR0.flatMap (kidsLB 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B0 : ((statesR0B.drop 0).take 18).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B1 : ((statesR0B.drop 18).take 9).all (reject 8 1) = true := by decide +kernel
abbrev statesR0U := statesR0.flatMap (kidsLU 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0U0 : ((statesR0U.drop 0).take 6).all (reject 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0 : statesR0.all (reject 9 1) = true := by
  apply splitSearch (depth := 6) [18, 9] [6]
  · decide +kernel
  · exact ⟨partR0B0, partR0B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR1 : ((roots.drop 1).take 1).all (reject 9 1) = true := by decide +kernel
abbrev statesR2 := ((roots.drop 2).take 1)
abbrev statesR2B := statesR2.flatMap (kidsLB 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR2B0 : ((statesR2B.drop 0).take 22).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR2B1 : ((statesR2B.drop 22).take 5).all (reject 8 1) = true := by decide +kernel
abbrev statesR2U := statesR2.flatMap (kidsLU 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR2U0 : ((statesR2U.drop 0).take 6).all (reject 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR2 : statesR2.all (reject 9 1) = true := by
  apply splitSearch (depth := 6) [22, 5] [6]
  · decide +kernel
  · exact ⟨partR2B0, partR2B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR2U0, finishedPieces (by decide +kernel)⟩
abbrev statesR3 := ((roots.drop 3).take 1)
abbrev statesR3B := statesR3.flatMap (kidsLB 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR3B0 : ((statesR3B.drop 0).take 20).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR3B1 : ((statesR3B.drop 20).take 1).all (reject 8 1) = true := by decide +kernel
abbrev statesR3U := statesR3.flatMap (kidsLU 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR3U0 : ((statesR3U.drop 0).take 5).all (reject 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR3 : statesR3.all (reject 9 1) = true := by
  apply splitSearch (depth := 6) [20, 1] [5]
  · decide +kernel
  · exact ⟨partR3B0, partR3B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR3U0, finishedPieces (by decide +kernel)⟩
abbrev statesR4 := ((roots.drop 4).take 1)
abbrev statesR4B := statesR4.flatMap (kidsLB 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR4B0 : ((statesR4B.drop 0).take 31).all (reject 8 1) = true := by decide +kernel
abbrev statesR4U := statesR4.flatMap (kidsLU 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR4U0 : ((statesR4U.drop 0).take 5).all (reject 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR4 : statesR4.all (reject 9 1) = true := by
  apply splitSearch (depth := 6) [31] [5]
  · decide +kernel
  · exact ⟨partR4B0, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR4U0, finishedPieces (by decide +kernel)⟩
abbrev statesR5 := ((roots.drop 5).take 1)
abbrev statesR5B := statesR5.flatMap (kidsLB 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR5B0 : ((statesR5B.drop 0).take 8).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR5B1 : ((statesR5B.drop 8).take 11).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR5B2 : ((statesR5B.drop 19).take 9).all (reject 8 1) = true := by decide +kernel
abbrev statesR5U := statesR5.flatMap (kidsLU 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR5U0 : ((statesR5U.drop 0).take 6).all (reject 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR5 : statesR5.all (reject 9 1) = true := by
  apply splitSearch (depth := 6) [8, 11, 9] [6]
  · decide +kernel
  · exact ⟨partR5B0, partR5B1, partR5B2, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR5U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR6 : ((roots.drop 6).take 1).all (reject 9 1) = true := by decide +kernel
abbrev statesR7 := ((roots.drop 7).take 1)
abbrev statesR7B := statesR7.flatMap (kidsLB 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR7B0 : ((statesR7B.drop 0).take 14).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR7B1 : ((statesR7B.drop 14).take 14).all (reject 8 1) = true := by decide +kernel
abbrev statesR7U := statesR7.flatMap (kidsLU 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR7U0 : ((statesR7U.drop 0).take 6).all (reject 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR7 : statesR7.all (reject 9 1) = true := by
  apply splitSearch (depth := 6) [14, 14] [6]
  · decide +kernel
  · exact ⟨partR7B0, partR7B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR7U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR8 : ((roots.drop 8).take 1).all (reject 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR9 : ((roots.drop 9).take 1).all (reject 9 1) = true := by decide +kernel
abbrev statesR10 := ((roots.drop 10).take 1)
abbrev statesR10B := statesR10.flatMap (kidsLB 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR10B0 : ((statesR10B.drop 0).take 23).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR10B1 : ((statesR10B.drop 23).take 3).all (reject 8 1) = true := by decide +kernel
abbrev statesR10U := statesR10.flatMap (kidsLU 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR10U0 : ((statesR10U.drop 0).take 6).all (reject 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR10 : statesR10.all (reject 9 1) = true := by
  apply splitSearch (depth := 6) [23, 3] [6]
  · decide +kernel
  · exact ⟨partR10B0, partR10B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR10U0, finishedPieces (by decide +kernel)⟩
abbrev statesR11 := ((roots.drop 11).take 1)
abbrev statesR11B := statesR11.flatMap (kidsLB 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR11B0 : ((statesR11B.drop 0).take 20).all (reject 8 1) = true := by decide +kernel
abbrev statesR11U := statesR11.flatMap (kidsLU 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR11U0 : ((statesR11U.drop 0).take 4).all (reject 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR11 : statesR11.all (reject 9 1) = true := by
  apply splitSearch (depth := 6) [20] [4]
  · decide +kernel
  · exact ⟨partR11B0, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR11U0, finishedPieces (by decide +kernel)⟩
abbrev statesR12 := ((roots.drop 12).take 1)
abbrev statesR12B := statesR12.flatMap (kidsLB 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR12B0 : ((statesR12B.drop 0).take 24).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR12B1 : ((statesR12B.drop 24).take 2).all (reject 8 1) = true := by decide +kernel
abbrev statesR12U := statesR12.flatMap (kidsLU 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR12U0 : ((statesR12U.drop 0).take 6).all (reject 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR12 : statesR12.all (reject 9 1) = true := by
  apply splitSearch (depth := 6) [24, 2] [6]
  · decide +kernel
  · exact ⟨partR12B0, partR12B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR12U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR13 : ((roots.drop 13).take 1).all (reject 9 1) = true := by decide +kernel
abbrev statesR14 := ((roots.drop 14).take 1)
abbrev statesR14B := statesR14.flatMap (kidsLB 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR14B0 : ((statesR14B.drop 0).take 31).all (reject 8 1) = true := by decide +kernel
abbrev statesR14U := statesR14.flatMap (kidsLU 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR14U0 : ((statesR14U.drop 0).take 5).all (reject 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR14 : statesR14.all (reject 9 1) = true := by
  apply splitSearch (depth := 6) [31] [5]
  · decide +kernel
  · exact ⟨partR14B0, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR14U0, finishedPieces (by decide +kernel)⟩
abbrev statesR15 := ((roots.drop 15).take 1)
abbrev statesR15B := statesR15.flatMap (kidsLB 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR15B0 : ((statesR15B.drop 0).take 11).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR15B1 : ((statesR15B.drop 11).take 17).all (reject 8 1) = true := by decide +kernel
abbrev statesR15U := statesR15.flatMap (kidsLU 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR15U0 : ((statesR15U.drop 0).take 6).all (reject 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR15 : statesR15.all (reject 9 1) = true := by
  apply splitSearch (depth := 6) [11, 17] [6]
  · decide +kernel
  · exact ⟨partR15B0, partR15B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR15U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR16 : ((roots.drop 16).take 1).all (reject 9 1) = true := by decide +kernel
abbrev statesR17 := ((roots.drop 17).take 1)
abbrev statesR17B := statesR17.flatMap (kidsLB 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR17B0 : ((statesR17B.drop 0).take 8).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR17B1 : ((statesR17B.drop 8).take 20).all (reject 8 1) = true := by decide +kernel
abbrev statesR17U := statesR17.flatMap (kidsLU 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR17U0 : ((statesR17U.drop 0).take 6).all (reject 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR17 : statesR17.all (reject 9 1) = true := by
  apply splitSearch (depth := 6) [8, 20] [6]
  · decide +kernel
  · exact ⟨partR17B0, partR17B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR17U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR18 : ((roots.drop 18).take 1).all (reject 9 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR19 : ((roots.drop 19).take 1).all (reject 9 1) = true := by decide +kernel
abbrev statesR20 := ((roots.drop 20).take 1)
abbrev statesR20B := statesR20.flatMap (kidsLB 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR20B0 : ((statesR20B.drop 0).take 20).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR20B1 : ((statesR20B.drop 20).take 20).all (reject 8 1) = true := by decide +kernel
abbrev statesR20U := statesR20.flatMap (kidsLU 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR20U0 : ((statesR20U.drop 0).take 6).all (reject 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR20 : statesR20.all (reject 9 1) = true := by
  apply splitSearch (depth := 6) [20, 20] [6]
  · decide +kernel
  · exact ⟨partR20B0, partR20B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR20U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR21 : ((roots.drop 21).take 1).all (reject 9 1) = true := by decide +kernel
abbrev statesR22 := ((roots.drop 22).take 1)
abbrev statesR22B := statesR22.flatMap (kidsLB 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR22B0 : ((statesR22B.drop 0).take 21).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR22B1 : ((statesR22B.drop 21).take 19).all (reject 8 1) = true := by decide +kernel
abbrev statesR22U := statesR22.flatMap (kidsLU 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR22U0 : ((statesR22U.drop 0).take 6).all (reject 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR22 : statesR22.all (reject 9 1) = true := by
  apply splitSearch (depth := 6) [21, 19] [6]
  · decide +kernel
  · exact ⟨partR22B0, partR22B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR22U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR23 : ((roots.drop 23).take 1).all (reject 9 1) = true := by decide +kernel
abbrev statesR24 := ((roots.drop 24).take 1)
abbrev statesR24B := statesR24.flatMap (kidsLB 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR24B0 : ((statesR24B.drop 0).take 4).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR24B1 : ((statesR24B.drop 4).take 10).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR24B2 : ((statesR24B.drop 14).take 15).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR24B3 : ((statesR24B.drop 29).take 8).all (reject 8 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR24B4 : ((statesR24B.drop 37).take 28).all (reject 8 1) = true := by decide +kernel
abbrev statesR24U := statesR24.flatMap (kidsLU 15978300 0xffffffffffffffff 0x820820820820820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR24U0 : ((statesR24U.drop 0).take 7).all (reject 8 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR24 : statesR24.all (reject 9 1) = true := by
  apply splitSearch (depth := 6) [4, 10, 15, 8, 28] [7]
  · decide +kernel
  · exact ⟨partR24B0, partR24B1, partR24B2, partR24B3, partR24B4, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR24U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejected : roots.all (reject 9 1) = true := all_of_pieces _ _ [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ⟨partR0, partR1, partR2, partR3, partR4, partR5, partR6, partR7, partR8, partR9, partR10, partR11, partR12, partR13, partR14, partR15, partR16, partR17, partR18, partR19, partR20, partR21, partR22, partR23, partR24, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma restricted : localRefute available 15978300 9 1 := by
  apply checkLocalSearch (target := 6374184) (ngoal := 9604116) (m60 := 0xffffffffffffffff) (guard := 0x820820820820820820820820820820820)
    (binit := 0x9659659238a28a18a28638e38e38e38e3) (lanes := cuts) (inpw := words)
  · decide +kernel
  · exact lowerBounds_valid lower
  · change (initialStates words 0xffffffffffffffff 0x820820820820820820820820820820820 0x9659659238a28a18a28638e38e38e38e3 9).all (reject 9 1) = true
    rw [enumerated]
    exact rejected
end PEqualNP.Outside.V_meta_124683__k14.Foudress.Area4095
namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot4095 : RootImpossible 13 4095 := root_from_cut (by decide +kernel) Area4095.restricted
end PEqualNP.Outside.V_meta_124683__k14.Foudress

namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
theorem prove_submat {M target ngoal m60 guard binit K nu : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1) nu)
    (hRoots : (((enumerateSublists inpw).filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K nu s.ls s.pz s.ws) = true) :
    SubRefute M K nu :=
  checkLocalSearch (raw := INP_ALL) hchk hL hRoots

def swapCells (p q w : ℕ) : ℕ :=
  if w.testBit p = w.testBit q then w else (w ^^^ (2 ^ p)) ^^^ (2 ^ q)

lemma testBit_swapCells (p q w i : ℕ) :
    (swapCells p q w).testBit i = w.testBit (Equiv.swap p q i) := by
  by_cases hp : i = p <;> by_cases hq : i = q
  · subst p; subst q; simp [swapCells]
  · subst i
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit p = w.testBit q
    · simp [swapCells, h]
    · cases a : w.testBit p <;> cases b : w.testBit q <;>
        simp_all [swapCells, Nat.testBit_xor, Ne.symm hq]
  · subst i
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit p = w.testBit q
    · simp [swapCells, h]
    · cases a : w.testBit p <;> cases b : w.testBit q <;>
        simp_all [swapCells, Nat.testBit_xor, Ne.symm hp]
  · rw [Equiv.swap_apply_of_ne_of_ne hp hq]
    by_cases h : w.testBit p = w.testBit q <;>
      simp [swapCells, h, Nat.testBit_xor, Ne.symm hp, Ne.symm hq]

lemma swapCells_involutive (p q : ℕ) : Function.Involutive (swapCells p q) := by
  intro w
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_swapCells, Equiv.swap_apply_self]

def reindexCells : List (ℕ × ℕ) → ℕ → ℕ
  | [], w => w
  | (p,q) :: rest, w => reindexCells rest (swapCells p q w)

lemma reindexCells_injective (π : List (ℕ × ℕ)) : Function.Injective (reindexCells π) := by
  induction π with
  | nil => exact fun _ _ h => h
  | cons pq rest ih =>
    exact ih.comp (swapCells_involutive pq.1 pq.2).injective

lemma reindexCells_zero (π : List (ℕ × ℕ)) : reindexCells π 0 = 0 := by
  induction π with
  | nil => rfl
  | cons pq rest ih => simpa [reindexCells, swapCells] using ih

lemma reindexCells_and (π : List (ℕ × ℕ)) (x y : ℕ) :
    reindexCells π (x &&& y) = reindexCells π x &&& reindexCells π y := by
  induction π generalizing x y with
  | nil => rfl
  | cons pq rest ih =>
    have h : swapCells pq.1 pq.2 (x &&& y) = swapCells pq.1 pq.2 x &&& swapCells pq.1 pq.2 y := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp [testBit_swapCells]
    simp only [reindexCells, h, ih]

lemma reindexCells_or (π : List (ℕ × ℕ)) (x y : ℕ) :
    reindexCells π (x ||| y) = reindexCells π x ||| reindexCells π y := by
  induction π generalizing x y with
  | nil => rfl
  | cons pq rest ih =>
    have h : swapCells pq.1 pq.2 (x ||| y) = swapCells pq.1 pq.2 x ||| swapCells pq.1 pq.2 y := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp [testBit_swapCells]
    simp only [reindexCells, h, ih]

lemma reindexCells_xor (π : List (ℕ × ℕ)) (x y : ℕ) :
    reindexCells π (x ^^^ y) = reindexCells π x ^^^ reindexCells π y := by
  induction π generalizing x y with
  | nil => rfl
  | cons pq rest ih =>
    have h : swapCells pq.1 pq.2 (x ^^^ y) = swapCells pq.1 pq.2 x ^^^ swapCells pq.1 pq.2 y := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp [testBit_swapCells]
    simp only [reindexCells, h, ih]

lemma build_reindex {M goal k nu : ℕ} {av : Finset ℕ}
    (h : build (bopM M) (uopM M) goal k nu av) (π : List (ℕ × ℕ)) :
    build (bopM (reindexCells π M)) (uopM (reindexCells π M)) (reindexCells π goal)
      k nu (av.image (reindexCells π)) := by
  have inj := reindexCells_injective π
  induction k generalizing av nu with
  | zero => exact Finset.mem_image_of_mem _ h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, ab, z, hz, tail⟩ | ⟨n, hn, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · have htail := ih tail
      rw [Finset.image_insert] at htail
      refine Or.inr (Or.inl ⟨_, Finset.mem_image_of_mem _ ha, _, Finset.mem_image_of_mem _ hb,
        fun he => ab (inj he), _, ?_, htail⟩)
      simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      refine ⟨hz.1.elim (fun e => Or.inl (e ▸ reindexCells_and π a b))
        (fun e => Or.inr (e ▸ reindexCells_or π a b)), ?_, fun e => hz.2.2 (inj e)⟩
      exact fun e => hz.2.1 (inj (e.trans (reindexCells_zero π).symm))
    · have htail := ih tail
      rw [Finset.image_insert] at htail
      refine Or.inr (Or.inr ⟨n, hn, _, Finset.mem_image_of_mem _ ha, _, ?_, htail⟩)
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz ⊢
      refine ⟨hz.1 ▸ reindexCells_xor π M a, ?_, fun e => hz.2.2 (inj e)⟩
      exact fun e => hz.2.1 (inj (e.trans (reindexCells_zero π).symm))

lemma transfer_subRefute {A B k nu : ℕ} (π : List (ℕ × ℕ))
    (hm : reindexCells π A = B)
    (ht : reindexCells π (TARGET_FULL &&& A) = TARGET_FULL &&& B)
    (hi : (avM A).image (reindexCells π) ⊆ avM B)
    (h : SubRefute B k nu) : SubRefute A k nu := by
  intro bad
  have moved := build_reindex bad π
  rw [hm, ht] at moved
  exact h (build_subset moved hi)


def lanes_0 : List (ℕ × ℕ) := []

def inpw_0 : List W := mkInpw 116508 82696 lanes_0

abbrev fn_0 (k nu : ℕ) (s : St) : Bool := !noptF 116508 82696 33812 1048575 0 k nu s.ls s.pz s.ws

abbrev rs_0 : List St := ((enumerateSublists inpw_0).filter (okRoot 1048575 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

abbrev listedRoots_0 : List St := rootsFromMasks inpw_0 0 [27, 29, 30, 43, 45, 46, 51, 53, 54, 63]

def lanes_2 : List (ℕ × ℕ) := []

def inpw_2 : List W := mkInpw 216372 82208 lanes_2

abbrev fn_2 (k nu : ℕ) (s : St) : Bool := !noptF 216372 82208 134164 1048575 0 k nu s.ls s.pz s.ws

abbrev rs_2 : List St := ((enumerateSublists inpw_2).filter (okRoot 1048575 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

abbrev listedRoots_2 : List St := rootsFromMasks inpw_2 0 [27, 29, 30, 43, 45, 46, 51, 53, 54, 63]

def lanes_5 : List (ℕ × ℕ) := []

def inpw_5 : List W := mkInpw 7456512 6374144 lanes_5

abbrev fn_5 (k nu : ℕ) (s : St) : Bool := !noptF 7456512 6374144 1082368 262143 0 k nu s.ls s.pz s.ws

abbrev rs_5 : List St := ((enumerateSublists inpw_5).filter (okRoot 262143 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

abbrev listedRoots_5 : List St := rootsFromMasks inpw_5 0 [27, 29, 30, 43, 45, 46, 51, 53, 54, 63]

def lanes_10 : List (ℕ × ℕ) := []

def inpw_10 : List W := mkInpw 647495718 67633184 lanes_10

abbrev fn_10 (k nu : ℕ) (s : St) : Bool := !noptF 647495718 67633184 579862534 262143 0 k nu s.ls s.pz s.ws

abbrev rs_10 : List St := ((enumerateSublists inpw_10).filter (okRoot 262143 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

abbrev listedRoots_10 : List St := rootsFromMasks inpw_10 0 []

def lanes_15 : List (ℕ × ℕ) := []

def inpw_15 : List W := mkInpw 47244643116 808 lanes_15

abbrev fn_15 (k nu : ℕ) (s : St) : Bool := !noptF 47244643116 808 47244642308 1048575 0 k nu s.ls s.pz s.ws

abbrev rs_15 : List St := ((enumerateSublists inpw_15).filter (okRoot 1048575 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

abbrev listedRoots_15 : List St := rootsFromMasks inpw_15 0 [43, 59]

def lanes_16 : List (ℕ × ℕ) := [(0x2cb2c, 6)]

def inpw_16 : List W := mkInpw 249660 82728 lanes_16

abbrev fn_16 (k nu : ℕ) (s : St) : Bool := !noptF 249660 82728 166932 68719476735 32 k nu s.ls s.pz s.ws

abbrev rs_16 : List St := ((enumerateSublists inpw_16).filter (okRoot 68719476735 32 33 7)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)

abbrev listedRoots_16 : List St := rootsFromMasks inpw_16 33 [59, 61, 62, 63, 91, 93, 94, 95, 107, 109, 110, 111, 115, 117, 118, 119, 123, 125, 126, 127]

def lanes_17 : List (ℕ × ℕ) := [(0x38e380, 6)]

def inpw_17 : List W := mkInpw 3728270 2638600 lanes_17

abbrev fn_17 (k nu : ℕ) (s : St) : Bool := !noptF 3728270 2638600 1089670 68719476735 32 k nu s.ls s.pz s.ws

abbrev rs_17 : List St := ((enumerateSublists inpw_17).filter (okRoot 68719476735 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

abbrev listedRoots_17 : List St := rootsFromMasks inpw_17 32 [62, 94, 110]

def lanes_18 : List (ℕ × ℕ) := [(0x1c71c, 6)]

def inpw_18 : List W := mkInpw 7456540 6374152 lanes_18

abbrev fn_18 (k nu : ℕ) (s : St) : Bool := !noptF 7456540 6374152 1082388 34359738367 32 k nu s.ls s.pz s.ws

abbrev rs_18 : List St := ((enumerateSublists inpw_18).filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

abbrev listedRoots_18 : List St := rootsFromMasks inpw_18 32 [55, 87, 103]

def lanes_22 : List (ℕ × ℕ) := [(0xd34034, 6)]

def inpw_22 : List W := mkInpw 14110773 4542497 lanes_22

abbrev fn_22 (k nu : ℕ) (s : St) : Bool := !noptF 14110773 4542497 9568276 34359738367 32 k nu s.ls s.pz s.ws

abbrev rs_22 : List St := ((enumerateSublists inpw_22).filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

abbrev listedRoots_22 : List St := rootsFromMasks inpw_22 32 [115, 117, 118, 119]

def lanes_27 : List (ℕ × ℕ) := [(0x1c71c, 6)]

def inpw_27 : List W := mkInpw 469878556 469844744 lanes_27

abbrev fn_27 (k nu : ℕ) (s : St) : Bool := !noptF 469878556 469844744 33812 4294967295 32 k nu s.ls s.pz s.ws

abbrev rs_27 : List St := ((enumerateSublists inpw_27).filter (okRoot 4294967295 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

abbrev listedRoots_27 : List St := rootsFromMasks inpw_27 32 [55, 87, 103, 119]

def lanes_31 : List (ℕ × ℕ) := [(0x26980026, 5)]

def inpw_31 : List W := mkInpw 783810606 203948072 lanes_31

abbrev fn_31 (k nu : ℕ) (s : St) : Bool := !noptF 783810606 203948072 579862534 68719476735 32 k nu s.ls s.pz s.ws

abbrev rs_31 : List St := ((enumerateSublists inpw_31).filter (okRoot 68719476735 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

abbrev listedRoots_31 : List St := rootsFromMasks inpw_31 32 []

def lanes_35 : List (ℕ × ℕ) := [(0x2c02c02c, 6)]

def inpw_35 : List W := mkInpw 1006878780 469844008 lanes_35

abbrev fn_35 (k nu : ℕ) (s : St) : Bool := !noptF 1006878780 469844008 537034772 34359738367 32 k nu s.ls s.pz s.ws

abbrev rs_35 : List St := ((enumerateSublists inpw_35).filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

abbrev listedRoots_35 : List St := rootsFromMasks inpw_35 32 [83, 85, 86, 87, 91, 93, 94]

def lanes_37 : List (ℕ × ℕ) := [(0xb00000b2c, 5)]

def inpw_37 : List W := mkInpw 47256177452 2097960 lanes_37

abbrev fn_37 (k nu : ℕ) (s : St) : Bool := !noptF 47256177452 2097960 47254079492 34359738367 32 k nu s.ls s.pz s.ws

abbrev rs_37 : List St := ((enumerateSublists inpw_37).filter (okRoot 34359738367 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

abbrev listedRoots_37 : List St := rootsFromMasks inpw_37 32 [91]

def lanes_45 : List (ℕ × ℕ) := [(0x1c01c71c, 7)]

def inpw_45 : List W := mkInpw 30534649628 469844744 lanes_45

abbrev fn_45 (k nu : ℕ) (s : St) : Bool := !noptF 30534649628 469844744 30064804884 0xffffffffffffff 32 k nu s.ls s.pz s.ws

abbrev rs_45 : List St := ((enumerateSublists inpw_45).filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

abbrev listedRoots_45 : List St := rootsFromMasks inpw_45 32 [111, 175, 207, 239]

def lanes_47 : List (ℕ × ℕ) := [(0x2cb2c02c, 7)]

def inpw_47 : List W := mkInpw 47994552364 203440168 lanes_47

abbrev fn_47 (k nu : ℕ) (s : St) : Bool := !noptF 47994552364 203440168 47791112196 0x3fffffffffffff 32 k nu s.ls s.pz s.ws

abbrev rs_47 : List St := ((enumerateSublists inpw_47).filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

abbrev listedRoots_47 : List St := rootsFromMasks inpw_47 32 [111, 175, 207, 239]

def lanes_53 : List (ℕ × ℕ) := [(0x1c01c71c, 7)]

def inpw_53 : List W := mkInpw 503441310 469844744 lanes_53

abbrev fn_53 (k nu : ℕ) (s : St) : Bool := !noptF 503441310 469844744 33596566 0xffffffffffffffff 32 k nu s.ls s.pz s.ws

abbrev rs_53 : List St := ((enumerateSublists inpw_53).filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

abbrev listedRoots_53 : List St := rootsFromMasks inpw_53 32 [231, 235, 237, 238, 239]

def lanes_54 : List (ℕ × ℕ) := [(0x79e780, 7), (0x1e780780, 7), (0xe38e000, 6), (0x16580580, 6), (0x71c700, 6), (0x38e380, 6)]

def inpw_54 : List W := mkInpw 511305600 476660480 lanes_54

abbrev fn_54 (k nu : ℕ) (s : St) : Bool := !noptF 511305600 476660480 34645120 0xfffffffffffffff 34905131040 k nu s.ls s.pz s.ws

abbrev rs_54 : List St := ((enumerateSublists inpw_54).filter (okRoot 0xfffffffffffffff 34905131040 37086701665 8)).map (fun l => ⟨0, Nat.sub 37086701665 (sumC l), l⟩)

abbrev listedRoots_54 : List St := rootsFromMasks inpw_54 37086701665 [119, 123, 125, 126, 127, 183, 187, 189, 190, 191, 215, 219, 221, 222, 223, 231, 235, 237, 238, 239, 247, 251, 253, 254, 255]

def lanes_55 : List (ℕ × ℕ) := [(0x2cb2c02c, 7), (0xe38e00e, 7), (0xe38e000, 6), (0x2c02c02c, 6), (0x2eb8002e, 6), (0x26980026, 5)]

def inpw_55 : List W :=
  [packedInput 46 262143 0xc06030180c0603 4096 0,
   packedInput 188416 133955584 0x70381c0e070381c 1090519040 0,
   packedInput 12058624 0x1ffff8000000 0x180c06030180c060 262144 0,
   packedInput 771751936 0x7fffe00000000000 0x6030180c06030180 0 0,
   packedInput 34086914 68585259008 0x2150a8542a150a85 262145 0,
   packedInput 68173828 0x3fe00007fc0000 0x884422110884422 0 0,
   packedInput 136347656 0x7fc01ff0000001ff 0x201008040201008 1073741824 0,
   packedInput 545390624 261632 0x542a150a8542a150 4160 0]

abbrev fn_55 (k nu : ℕ) (s : St) : Bool := !noptF 783999022 203964456 580034566 0x7fffffffffffffff 34905131040 k nu s.ls s.pz s.ws

abbrev rs_55 : List St := ((enumerateSublists inpw_55).filter (okRoot 0x7fffffffffffffff 34905131040 38160443489 8)).map (fun l => ⟨0, Nat.sub 38160443489 (sumC l), l⟩)

abbrev listedRoots_55 : List St := rootsFromMasks inpw_55 38160443489 [119, 123, 125, 126, 127, 183, 187, 189, 190, 191, 215, 219, 221, 222, 223, 231, 235, 237, 238, 239, 247, 251, 253, 254, 255]

def lanes_57 : List (ℕ × ℕ) := [(0x3cf3c, 8)]

def inpw_57 : List W := mkInpw 1006882620 469844776 lanes_57

abbrev fn_57 (k nu : ℕ) (s : St) : Bool := !noptF 1006882620 469844776 537037844 0x7fffffffffffffff 32 k nu s.ls s.pz s.ws

abbrev rs_57 : List St := ((enumerateSublists inpw_57).filter (okRoot 0x7fffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

abbrev listedRoots_57 : List St := rootsFromMasks inpw_57 32 [119, 183, 215, 231, 247]

def lanes_60 : List (ℕ × ℕ) := [(0x79e780, 7)]

def inpw_60 : List W := mkInpw 32220243840 6898432 lanes_60

abbrev fn_60 (k nu : ℕ) (s : St) : Bool := !noptF 32220243840 6898432 32213345408 0x7fffffffffffffff 32 k nu s.ls s.pz s.ws

abbrev rs_60 : List St := ((enumerateSublists inpw_60).filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

abbrev listedRoots_60 : List St := rootsFromMasks inpw_60 32 [119, 183, 215, 231, 247]

def lanes_63 : List (ℕ × ℕ) := [(0xb00b00b2c, 6)]

def inpw_63 : List W := mkInpw 64440241980 6292264 lanes_63

abbrev fn_63 (k nu : ℕ) (s : St) : Bool := !noptF 64440241980 6292264 64433949716 0xfffffffffffffff 32 k nu s.ls s.pz s.ws

abbrev rs_63 : List St := ((enumerateSublists inpw_63).filter (okRoot 0xfffffffffffffff 32 33 7)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)

abbrev listedRoots_63 : List St := rootsFromMasks inpw_63 33 [119, 123, 125, 126, 183, 187, 189, 190, 215, 219, 221, 222, 223, 231, 235, 237, 238, 247, 255]

def lanes_64 : List (ℕ × ℕ) := [(0x3c000f3c, 7)]

def inpw_64 : List W := mkInpw 65431146300 469762856 lanes_64

abbrev fn_64 (k nu : ℕ) (s : St) : Bool := !noptF 65431146300 469762856 64961383444 0x7fffffffffffffff 32 k nu s.ls s.pz s.ws

abbrev rs_64 : List St := ((enumerateSublists inpw_64).filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

abbrev listedRoots_64 : List St := rootsFromMasks inpw_64 32 [119, 183, 215, 231, 247]

def lanes_76 : List (ℕ × ℕ) := [(0x1e79e780, 9), (0x79e780780, 8), (0x78079e780, 8), (0x1e780780, 7), (0x79e780, 7), (0xe38e000, 6), (0x38e380, 6), (0x16580580, 6), (0x71c700, 6)]

def inpw_76 : List W :=
  [packedInput 1920 1048575 0xc0300c0300c0300c0300c03 1073741824 0,
   packedInput 122880 1099510579200 0x300c0300c0300c0300c0300c 4398046773312 0,
   packedInput 7864320 0x3fffffff0000000000 0x401004010040100401004010 0 0,
   packedInput 503316480 0xfffffffc00000000000000000 0x802008020080200802008020 0x1001001001000 0,
   packedInput 32212254720 0 0xf03c0f03c0f03c0f03c0f03c0 0x1041041040001 0,
   packedInput 2181570688 0x3ff0000000000 0x1946519465194651946519465 0x1000000000000 0,
   packedInput 4363141376 0xffc0000000003ff003ff 0x2409024090240902409024090 0 0,
   packedInput 8726282752 0x3ff00000ffc0000000ffc00 0x4210842108421084210842108 4398046511104 0,
   packedInput 17452565504 0xffc00003ff00000ffc0000000 0x80a0280a0280a0280a0280a02 69793218560 0]

abbrev fn_76 (k nu : ℕ) (s : St) : Bool := !noptF 32723560320 476660480 32246899840 0xfffffffffffffffffffffffff 0x20820820820820 k nu s.ls s.pz s.ws

abbrev rs_76 : List St := ((enumerateSublists inpw_76).filter (okRoot 0xfffffffffffffffffffffffff 0x20820820820820 0x238e38e28a1860 9)).map (fun l => ⟨0, Nat.sub 0x238e38e28a1860 (sumC l), l⟩)

abbrev listedRoots_76 : List St := rootsFromMasks inpw_76 0x238e38e28a1860 [239, 367, 431, 463, 495]

def lanes_77 : List (ℕ × ℕ) := [(0x2ebae02e, 9), (0xb2cb2c02c, 8), (0x38e38e00e, 8), (0xbaeb8002e, 8), (0xe38e00e, 7), (0xe38e000, 6), (0x2cb2c02c, 7), (0x2c02c02c, 6), (0x2eb8002e, 6), (0x26980026, 5)]

def inpw_77 : List W :=
  [packedInput 46 67108863 0xc006003001800c006003 1073741824 0,
   packedInput 188416 549688705024 0x7003801c00e007003801c 0x41000000040000 0,
   packedInput 12058624 0x1ffffff8000000000 0x1800c006003001800c0060 4398046511104 0,
   packedInput 771751936 0x7fffffe0000000000000000 0x6003001800c00600300180 0 0,
   packedInput 49392123904 0 0x7803c01e00f007803c01e00 0x41041041000001 0,
   packedInput 2181570562 0xfff8000000000 0xa1450a2851428a1450a285 4466765987904 0,
   packedInput 4363141124 0x3ffe0000007ffc000000 0x10888444222111088844422 0 0,
   packedInput 8726282248 0x7ffc001fff0000000001fff 0x20210108084042021010808 0x40000000000000 0,
   packedInput 34905128992 67100672 0x45422a11508a845422a1150 1090523136 0]

abbrev fn_77 (k nu : ℕ) (s : St) : Bool := !noptF 50176122926 203964456 49972158470 0x7ffffffffffffffffffffff 0x820820820820820 k nu s.ls s.pz s.ws

abbrev rs_77 : List St := ((enumerateSublists inpw_77).filter (okRoot 0x7ffffffffffffffffffffff 0x820820820820820 0x9238e28e2861860 9)).map (fun l => ⟨0, Nat.sub 0x9238e28e2861860 (sumC l), l⟩)

abbrev listedRoots_77 : List St := rootsFromMasks inpw_77 0x9238e28e2861860 [239, 367, 431, 463, 495]

namespace Branch77_4

def w0 : W := packedInput 12058670 0x1ffffff8003ffffff 0x18c0c6063031818c0c6063 0 0
def w1 : W := packedInput 46 67108863 0xc006003001800c006003 1073741824 0
def w2 : W := packedInput 12058624 0x1ffffff8000000000 0x1800c006003001800c0060 4398046511104 0
def w3 : W := packedInput 188416 549688705024 0x7003801c00e007003801c 0x41000000040000 0
def w4 : W := packedInput 771751936 0x7fffffe0000000000000000 0x6003001800c00600300180 0 0
def w5 : W := packedInput 2181570562 0xfff8000000000 0xa1450a2851428a1450a285 4466765987904 0
def w6 : W := packedInput 4363141124 0x3ffe0000007ffc000000 0x10888444222111088844422 0 0
def w7 : W := packedInput 8726282248 0x7ffc001fff0000000001fff 0x20210108084042021010808 0x40000000000000 0
def w8 : W := packedInput 34905128992 67100672 0x45422a11508a845422a1150 1090523136 0
def w9 : W := packedInput 771751982 0x7fffffe0000000003ffffff 0x60c3061830c1860c306183 0 0
def w10 : W := packedInput 2181570606 0xfff8003ffffff 0xa1c50e2871438a1c50e287 0 0
def w11 : W := packedInput 4363141166 0x3ffe0000007fffffffff 0x108c846423211908c846423 0 0
def w12 : W := packedInput 8726282286 0x7ffc001fff0000003ffffff 0x202d01680b405a02d01680b 0 0
def w13 : W := packedInput 34905129006 67108863 0x454e2a71538a9c54e2a7153 1073741824 0
def w14 : W := packedInput 771940352 0x7fffffe0000007ffc000000 0x67033819c0ce067033819c 0 0
def w15 : W := packedInput 2181750786 0xffffffc000000 0xa7453a29d14e8a7453a29d 0 0
def w16 : W := packedInput 8726437896 0x7ffc001fff0007ffc001fff 0x207103881c40e207103881c 0x40000000000000 0
def w17 : W := packedInput 34905186336 549755805696 0x45722b915c8ae45722b915c 0 0
def w18 : W := packedInput 783810560 0x7ffffffffffff8000000000 0x7803c01e00f007803c01e0 0 0
def w19 : W := packedInput 2193104898 0x1ffffff8000000000 0xb945ca2e51728b945ca2e5 4398046511104 0
def w20 : W := packedInput 4374151172 0x3ffffffffffffc000000 0x11888c446223111888c4462 0 0
def w21 : W := packedInput 8736243720 0x7ffc001ffffff8000001fff 0x21a10d086843421a10d0868 0 0
def w22 : W := packedInput 34908799008 0x1ffffff8003ffe000 0x45c22e11708b845c22e1170 0 0
def w23 : W := packedInput 2919768066 0x7fffffe000fff8000000000 0xe1470a3851c28e1470a385 0 0
def w24 : W := packedInput 67108864 0x3ffe0000000000000000 0 0 0
def w25 : W := packedInput 5067784196 0x7fffffe0000007ffc000000 0x1688b445a22d11688b445a2 0 0
def w26 : W := packedInput 134217728 0x7ffc0000000000000000000 0 0x40000000000000 0
def w27 : W := packedInput 9363816456 0x7fffffffff0000000001fff 0x26213109884c42621310988 0 0
def w28 : W := packedInput 35140010016 0x7fffffe0000000003ffe000 0x47423a11d08e847423a11d0 0 0
def w29 : W := packedInput 10907852810 0x7ffc001ffffff8000001fff 0x2a3551aa8d546aa3551aa8d 0 0
def w30 : W := packedInput 13089423372 0x7fffffffff0007ffc001fff 0x30a9854c2a61530a9854c2a 0 0
def w31 : W := packedInput 43631411240 0x7ffc001fff0000003ffffff 0x65632b1958cac65632b1958 0 0
def w32 : W := packedInput 50176122880 0x7fffffffffffffffc000000 0x7ff3ff9ffcffe7ff3ff9ffc 0 1073741824
def w33 : W := packedInput 50164064302 0x7fffffe0000007fffffffff 0x7e7ff3ff9ffcffe7ff3ff9f 0 4398046511104
def w34 : W := packedInput 49404370990 0x1ffffffffffffffff 0x79ffcffe7ff3ff9ffcffe7f 0 0
def w35 : W := packedInput 45812981802 0x7ffc001ffffff8003ffffff 0x6f777bbbdddeeef777bbbdd 0 0
def w36 : W := packedInput 41449840678 0x3ffe000fffffffffe000 0x5fdefef7f7bfbdfdefef7f7 0 0x40000000000000

def statesB : List St :=
  [⟨12058670,0x8a2821821820820,[w0,w1,w2,w3,w4,w5,w6,w7,w8]⟩,
   ⟨771751982,0x8a2861821820820,[w9,w1,w4,w3,w2,w5,w6,w7,w8]⟩,
   ⟨2181570606,0x8a2861861820820,[w10,w3,w2,w4,w6,w7,w8]⟩,
   ⟨2181570606,0x8a2861821820820,[w10,w1,w3,w2,w4,w6,w7,w8]⟩,
   ⟨4363141166,0x8a2861861820820,[w11,w3,w2,w4,w5,w7,w8]⟩,
   ⟨4363141166,0x8a2861821820820,[w11,w1,w3,w2,w4,w5,w7,w8]⟩,
   ⟨4363141166,0x8a2861861820820,[w11,w6,w3,w2,w4,w5,w7,w8]⟩,
   ⟨4363141166,0x8a2861821820820,[w11,w1,w6,w3,w2,w4,w5,w7,w8]⟩,
   ⟨8726282286,0x8a2861821820820,[w12,w1,w3,w2,w4,w5,w6,w8]⟩,
   ⟨8726282286,0x862861821820820,[w12,w1,w7,w3,w2,w4,w5,w6,w8]⟩,
   ⟨34905129006,0x8a2861821820820,[w13,w1,w3,w2,w4,w5,w6,w7]⟩,
   ⟨771940352,0x8a2861861820820,[w14,w4,w1,w2,w5,w6,w7,w8]⟩,
   ⟨2181750786,0x8a2861861820820,[w15,w1,w2,w4,w6,w7,w8]⟩,
   ⟨8726437896,0x8a2861861820820,[w16,w1,w2,w4,w5,w6,w8]⟩,
   ⟨8726437896,0x862861861820820,[w16,w7,w1,w2,w4,w5,w6,w8]⟩,
   ⟨34905186336,0x8a2861861820820,[w17,w1,w2,w4,w5,w6,w7]⟩,
   ⟨783810560,0x8a2821861820820,[w18,w2,w4,w1,w3,w5,w6,w7,w8]⟩,
   ⟨2193104898,0x8a2821861820820,[w19,w2,w1,w3,w4,w6,w7,w8]⟩,
   ⟨4374151172,0x8a2861861820820,[w20,w1,w3,w4,w5,w7,w8]⟩,
   ⟨4374151172,0x8a2821861820820,[w20,w2,w1,w3,w4,w5,w7,w8]⟩,
   ⟨4374151172,0x8a2861861820820,[w20,w6,w1,w3,w4,w5,w7,w8]⟩,
   ⟨4374151172,0x8a2821861820820,[w20,w2,w6,w1,w3,w4,w5,w7,w8]⟩,
   ⟨8736243720,0x8a2821861820820,[w21,w2,w1,w3,w4,w5,w6,w8]⟩,
   ⟨8736243720,0x862821861820820,[w21,w2,w7,w1,w3,w4,w5,w6,w8]⟩,
   ⟨34908799008,0x8a2861861820820,[w22,w1,w3,w4,w5,w6,w7]⟩,
   ⟨34908799008,0x8a2821861820820,[w22,w2,w1,w3,w4,w5,w6,w7]⟩,
   ⟨2919768066,0x8a2861861820820,[w23,w1,w3,w2,w6,w7,w8]⟩,
   ⟨2919768066,0x8a2861861820820,[w23,w4,w1,w3,w2,w6,w7,w8]⟩,
   ⟨67108864,0x8a2861861820820,[w24,w4,w6,w1,w3,w2,w5,w7,w8]⟩,
   ⟨5067784196,0x8a2861861820820,[w25,w4,w1,w3,w2,w5,w7,w8]⟩,
   ⟨5067784196,0x8a2861861820820,[w25,w4,w6,w1,w3,w2,w5,w7,w8]⟩,
   ⟨134217728,0x822861861820820,[w26,w4,w7,w1,w3,w2,w5,w6,w8]⟩,
   ⟨9363816456,0x8a2861861820820,[w27,w4,w1,w3,w2,w5,w6,w8]⟩,
   ⟨9363816456,0x862861861820820,[w27,w4,w7,w1,w3,w2,w5,w6,w8]⟩,
   ⟨35140010016,0x8a2861861820820,[w28,w1,w3,w2,w5,w6,w7]⟩,
   ⟨35140010016,0x8a2861861820820,[w28,w4,w1,w3,w2,w5,w6,w7]⟩,
   ⟨10907852810,0x862861861820820,[w29,w7,w1,w3,w2,w4,w6,w8]⟩,
   ⟨13089423372,0x862861861820820,[w30,w6,w7,w1,w3,w2,w4,w5,w8]⟩,
   ⟨43631411240,0x862861861820820,[w31,w7,w1,w3,w2,w4,w5,w6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumB : ((listedRoots_77.drop 4).take 1).flatMap (kidsLB 50176122926 0x7ffffffffffffffffffffff 0x820820820820820 8) = statesB := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma validB : (((listedRoots_77.drop 4).take 1).flatMap (kidsLB 50176122926 0x7ffffffffffffffffffffff 0x820820820820820 8)).all (fn_77 8 1) = true := by
  rw [enumB]
  exact all_of_pieces statesB (fn_77 8 1) [3, 1, 1, 6, 1, 1, 2, 4, 7, 1, 1, 3, 3, 5] (by
      simp only [PieceProofs]
      repeat' apply And.intro
      all_goals decide +kernel)

def statesU : List St :=
  [⟨50176122880,0x8a2861821820820,[w32,w3,w2,w4,w5,w6,w7,w8]⟩,
   ⟨50164064302,0x8a2821861820820,[w33,w1,w3,w4,w5,w6,w7,w8]⟩,
   ⟨49404370990,0x8a2861861820820,[w34,w1,w3,w2,w5,w6,w7,w8]⟩,
   ⟨49404370990,0x8a2861861820820,[w34,w4,w1,w3,w2,w5,w6,w7,w8]⟩,
   ⟨45812981802,0x8a2861861820820,[w35,w1,w3,w2,w4,w5,w7,w8]⟩,
   ⟨45812981802,0x8a2861861820820,[w35,w6,w1,w3,w2,w4,w5,w7,w8]⟩,
   ⟨41449840678,0x862861861820820,[w36,w1,w3,w2,w4,w5,w6,w8]⟩,
   ⟨41449840678,0x822861861820820,[w36,w7,w1,w3,w2,w4,w5,w6,w8]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumU : ((listedRoots_77.drop 4).take 1).flatMap (kidsLU 50176122926 0x7ffffffffffffffffffffff 0x820820820820820 8) = statesU := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma validU : (((listedRoots_77.drop 4).take 1).flatMap (kidsLU 50176122926 0x7ffffffffffffffffffffff 0x820820820820820 8)).all (fn_77 8 0) = true := by
  rw [enumU]
  exact all_of_pieces statesU (fn_77 8 0) [8] ⟨by decide +kernel, finishedPieces (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma doneRoot : ((listedRoots_77.drop 4).take 1).all (fn_77 9 1) = true :=
  expand_refute 50176122926 203964456 49972158470 0x7ffffffffffffffffffffff 0x820820820820820 6 1 ((listedRoots_77.drop 4).take 1) (by decide +kernel) validB validU

end Branch77_4


def lanes_80 : List (ℕ × ℕ) := [(0x3cf3c03c, 9), (0x71c71c01c, 8), (0xb2cb2c02c, 8), (0xf3c03c, 8), (0xf3cf0003c, 8), (0x3cf0003c, 7), (0x3c03c03c, 7), (0x34d00034, 6), (0xd34034, 6), (0x2cb2c02c, 7), (0x2c02c02c, 6), (0x1c71c01c, 7), (0x71c01c, 6), (0xe38038, 6)]

def inpw_80 : List W :=
  [packedInput 60 4194303 0x300600c0180300600c01803 0 0,
   packedInput 245760 0xfffffc00000 0xc0180300600c0180300600c 4399137030144 0,
   packedInput 15728640 0x3fffff00000000000 0x300600c0180300600c018030 0x1000001000000000 0,
   packedInput 1006632960 0x7fffffffc0000000000000000 0x400801002004008010020040 0x41000001000000040000 0,
   packedInput 64424509440 0 0x780f01e03c0780f01e03c0780 0x41041041041040040001 0,
   packedInput 4363141124 0x1ffc00000001ffc00000 0x911222444889112224448891 0x40000000000000000000 0,
   packedInput 8726282248 0xffe000007ff000000007ff 0x1042084108210420841082104 0x1040000000000 0,
   packedInput 17452564496 0x7ff000003ff800ffe00000000 0x2024048090120240480901202 0x1040000000001000 0,
   packedInput 34905128992 4192256 0x4688d11a2344688d11a234468 0x1040000000000000040 0]

abbrev fn_80 (k nu : ℕ) (s : St) : Bool := !noptF 65447116860 476135464 64970981396 0x7ffffffffffffffffffffffff 0x820820820820820820820 k nu s.ls s.pz s.ws

abbrev rs_80 : List St := ((enumerateSublists inpw_80).filter (okRoot 0x7ffffffffffffffffffffffff 0x820820820820820820820 0x8e38a38a38e28a1861860 9)).map (fun l => ⟨0, Nat.sub 0x8e38a38a38e28a1861860 (sumC l), l⟩)

abbrev listedRoots_80 : List St := rootsFromMasks inpw_80 0x8e38a38a38e28a1861860 [239, 367, 431, 463, 495]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_0 : rs_0 = listedRoots_0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_0 : checkNode 116508 82696 33812 1048575 0 0 5 lanes_0 inpw_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_0 : listedRoots_0.all (fn_0 5 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_2 : rs_2 = listedRoots_2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_2 : checkNode 216372 82208 134164 1048575 0 0 5 lanes_2 inpw_2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_2 : listedRoots_2.all (fn_2 5 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_5 : rs_5 = listedRoots_5 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_5 : checkNode 7456512 6374144 1082368 262143 0 0 5 lanes_5 inpw_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_5 : listedRoots_5.all (fn_5 5 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_10 : rs_10 = listedRoots_10 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_10 : checkNode 647495718 67633184 579862534 262143 0 0 4 lanes_10 inpw_10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_10 : listedRoots_10.all (fn_10 4 1) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_15 : rs_15 = listedRoots_15 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_15 : checkNode 47244643116 808 47244642308 1048575 0 0 4 lanes_15 inpw_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_15 : listedRoots_15.all (fn_15 4 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_16 : rs_16 = listedRoots_16 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_16 : checkNode 249660 82728 166932 68719476735 32 33 7 lanes_16 inpw_16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_16 : listedRoots_16.all (fn_16 7 1) = true :=
  all_of_pieces listedRoots_16 (fn_16 7 1) [19, 1] ⟨by decide +kernel, by decide +kernel, finishedPieces (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_17 : rs_17 = listedRoots_17 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_17 : checkNode 3728270 2638600 1089670 68719476735 32 32 6 lanes_17 inpw_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_17 : listedRoots_17.all (fn_17 6 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_18 : rs_18 = listedRoots_18 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_18 : checkNode 7456540 6374152 1082388 34359738367 32 32 6 lanes_18 inpw_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_18 : listedRoots_18.all (fn_18 6 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_22 : rs_22 = listedRoots_22 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_22 : checkNode 14110773 4542497 9568276 34359738367 32 32 6 lanes_22 inpw_22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_22 : listedRoots_22.all (fn_22 6 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_27 : rs_27 = listedRoots_27 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_27 : checkNode 469878556 469844744 33812 4294967295 32 32 6 lanes_27 inpw_27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_27 : listedRoots_27.all (fn_27 6 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_31 : rs_31 = listedRoots_31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_31 : checkNode 783810606 203948072 579862534 68719476735 32 32 5 lanes_31 inpw_31 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_31 : listedRoots_31.all (fn_31 5 1) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_35 : rs_35 = listedRoots_35 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_35 : checkNode 1006878780 469844008 537034772 34359738367 32 32 6 lanes_35 inpw_35 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_35 : listedRoots_35.all (fn_35 6 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_37 : rs_37 = listedRoots_37 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_37 : checkNode 47256177452 2097960 47254079492 34359738367 32 32 5 lanes_37 inpw_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_37 : listedRoots_37.all (fn_37 5 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_45 : rs_45 = listedRoots_45 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_45 : checkNode 30534649628 469844744 30064804884 0xffffffffffffff 32 32 7 lanes_45 inpw_45 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_45 : listedRoots_45.all (fn_45 7 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_47 : rs_47 = listedRoots_47 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_47 : checkNode 47994552364 203440168 47791112196 0x3fffffffffffff 32 32 7 lanes_47 inpw_47 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_47 : listedRoots_47.all (fn_47 7 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_53 : rs_53 = listedRoots_53 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_53 : checkNode 503441310 469844744 33596566 0xffffffffffffffff 32 32 7 lanes_53 inpw_53 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_53 : listedRoots_53.all (fn_53 7 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_54 : rs_54 = listedRoots_54 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_54 : checkNode 511305600 476660480 34645120 0xfffffffffffffff 34905131040 37086701665 8 lanes_54 inpw_54 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_54 : listedRoots_54.all (fn_54 8 1) = true :=
  all_of_pieces listedRoots_54 (fn_54 8 1) [9, 16] ⟨by decide +kernel, by decide +kernel, finishedPieces (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_55 : rs_55 = listedRoots_55 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_55 : checkNode 783999022 203964456 580034566 0x7fffffffffffffff 34905131040 38160443489 8 lanes_55 inpw_55 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_55 : listedRoots_55.all (fn_55 8 1) = true :=
  all_of_pieces listedRoots_55 (fn_55 8 1) [11, 13, 1] ⟨by decide +kernel, by decide +kernel, by decide +kernel, finishedPieces (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_57 : rs_57 = listedRoots_57 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_57 : checkNode 1006882620 469844776 537037844 0x7fffffffffffffff 32 32 8 lanes_57 inpw_57 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_57 : listedRoots_57.all (fn_57 8 1) = true :=
  all_of_pieces listedRoots_57 (fn_57 8 1) [3, 2] ⟨by decide +kernel, by decide +kernel, finishedPieces (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_60 : rs_60 = listedRoots_60 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_60 : checkNode 32220243840 6898432 32213345408 0x7fffffffffffffff 32 32 7 lanes_60 inpw_60 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_60 : listedRoots_60.all (fn_60 7 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_63 : rs_63 = listedRoots_63 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_63 : checkNode 64440241980 6292264 64433949716 0xfffffffffffffff 32 33 7 lanes_63 inpw_63 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_63 : listedRoots_63.all (fn_63 7 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_64 : rs_64 = listedRoots_64 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_64 : checkNode 65431146300 469762856 64961383444 0x7fffffffffffffff 32 32 7 lanes_64 inpw_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_64 : listedRoots_64.all (fn_64 7 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_76 : rs_76 = listedRoots_76 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_76 : checkNode 32723560320 476660480 32246899840 0xfffffffffffffffffffffffff 0x20820820820820 0x238e38e28a1860 9 lanes_76 inpw_76 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_76 : listedRoots_76.all (fn_76 9 1) = true :=
  all_of_pieces listedRoots_76 (fn_76 9 1) [3, 1, 1] ⟨by decide +kernel, by decide +kernel, by decide +kernel, finishedPieces (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_77 : rs_77 = listedRoots_77 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_77 : checkNode 50176122926 203964456 49972158470 0x7ffffffffffffffffffffff 0x820820820820820 0x9238e28e2861860 9 lanes_77 inpw_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_77 : listedRoots_77.all (fn_77 9 1) = true :=
  all_of_pieces listedRoots_77 (fn_77 9 1) [3, 1, 1] ⟨by decide +kernel, by decide +kernel, Branch77_4.doneRoot, finishedPieces (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_80 : rs_80 = listedRoots_80 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_80 : checkNode 65447116860 476135464 64970981396 0x7ffffffffffffffffffffffff 0x820820820820820820820 0x8e38a38a38e28a1861860 9 lanes_80 inpw_80 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_80 : listedRoots_80.all (fn_80 9 1) = true :=
  all_of_pieces listedRoots_80 (fn_80 9 1) [4, 1] ⟨by decide +kernel, by decide +kernel, finishedPieces (by decide +kernel)⟩

lemma sub_15 : SubRefute 47244643116 4 1 :=
  prove_submat chk_15 (ball_nil) ((congrArg (fun states : List St => states.all (fn_15 4 1)) roots_15).trans ok_15)

lemma sub_0 : SubRefute 116508 5 1 :=
  prove_submat chk_0 (ball_nil) ((congrArg (fun states : List St => states.all (fn_0 5 1)) roots_0).trans ok_0)

lemma sub_27 : SubRefute 469878556 6 1 :=
  prove_submat chk_27 (ball_cons sub_0 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_27 6 1)) roots_27).trans ok_27)

lemma sub_45 : SubRefute 30534649628 7 1 :=
  prove_submat chk_45 (ball_cons sub_27 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_45 7 1)) roots_45).trans ok_45)

lemma relabel_183084_5 : SubRefute 183084 5 1 :=
  transfer_subRefute [(2,15),(3,14),(4,5),(4,16),(4,17),(8,9),(10,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_0

lemma sub_2 : SubRefute 216372 5 1 :=
  prove_submat chk_2 (ball_nil) ((congrArg (fun states : List St => states.all (fn_2 5 1)) roots_2).trans ok_2)

lemma relabel_13844532_5 : SubRefute 13844532 5 1 :=
  transfer_subRefute [(2,4),(8,9),(8,12),(8,18),(8,21),(8,23),(8,11),(8,15),(8,20),(8,10),(8,13),(8,19),(8,22),(14,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_2

lemma sub_22 : SubRefute 14110773 6 1 :=
  prove_submat chk_22 (ball_cons relabel_13844532_5 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_22 6 1)) roots_22).trans ok_22)

lemma sub_16 : SubRefute 249660 7 1 :=
  prove_submat chk_16 (ball_cons relabel_183084_5 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_16 7 1)) roots_16).trans ok_16)

lemma sub_10 : SubRefute 647495718 4 1 :=
  prove_submat chk_10 (ball_nil) ((congrArg (fun states : List St => states.all (fn_10 4 1)) roots_10).trans ok_10)

lemma sub_31 : SubRefute 783810606 5 1 :=
  prove_submat chk_31 (ball_cons sub_10 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_31 5 1)) roots_31).trans ok_31)

lemma relabel_7454748_5 : SubRefute 7454748 5 1 :=
  transfer_subRefute [(2,4),(8,11),(8,17),(8,20),(8,10),(8,13),(8,19),(8,22),(9,12),(9,18),(9,21),(14,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_0

lemma relabel_3728256_5 : SubRefute 3728256 5 1 :=
  transfer_subRefute [(2,5),(2,11),(2,17),(2,20),(2,15),(3,6),(3,12),(3,18),(3,21),(3,14),(4,7),(4,10),(4,13),(8,9),(16,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_0

lemma sub_17 : SubRefute 3728270 6 1 :=
  prove_submat chk_17 (ball_cons relabel_3728256_5 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_17 6 1)) roots_17).trans ok_17)

lemma relabel_14909496_5 : SubRefute 14909496 5 1 :=
  transfer_subRefute [(2,5),(2,16),(2,3),(2,14),(2,20),(2,23),(2,10),(2,13),(2,19),(2,22),(2,9),(2,12),(2,18),(2,21),(2,8),(2,11),(2,17),(2,4),(2,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_0

lemma relabel_15974460_7 : SubRefute 15974460 7 1 :=
  transfer_subRefute [(2,4),(8,12),(8,20),(8,10),(8,18),(8,22),(9,13),(9,21),(11,19),(11,23),(14,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_16

lemma sub_5 : SubRefute 7456512 5 1 :=
  prove_submat chk_5 (ball_nil) ((congrArg (fun states : List St => states.all (fn_5 5 1)) roots_5).trans ok_5)

lemma sub_18 : SubRefute 7456540 6 1 :=
  prove_submat chk_18 (ball_cons sub_0 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_18 6 1)) roots_18).trans ok_18)

lemma relabel_7989120_6 : SubRefute 7989120 6 1 :=
  transfer_subRefute [(2,5),(2,11),(2,13),(2,4),(2,7),(3,6),(3,12),(3,17),(3,18),(3,19),(8,14),(8,16),(8,22),(8,21),(8,9),(10,20),(10,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_18

lemma sub_37 : SubRefute 47256177452 5 1 :=
  prove_submat chk_37 (ball_cons sub_15 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_37 5 1)) roots_37).trans ok_37)

lemma relabel_749912108_6 : SubRefute 749912108 6 1 :=
  transfer_subRefute [(1,4),(1,5),(1,19),(1,25),(1,28),(1,29),(1,7),(1,10),(1,16),(1,23),(2,20),(3,21),(8,11),(8,17),(8,13),(8,22),(8,26),(9,12),(9,18),(9,24),(9,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_17

lemma relabel_238608398_6 : SubRefute 238608398 6 1 :=
  transfer_subRefute [(7,10),(7,16),(7,22),(7,25),(8,11),(8,17),(8,23),(8,26),(9,12),(9,18),(9,24),(9,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_17

lemma relabel_238608384_5 : SubRefute 238608384 5 1 :=
  transfer_subRefute [(2,5),(2,11),(2,20),(2,15),(3,6),(3,12),(3,21),(3,14),(4,7),(4,13),(8,17),(8,23),(8,26),(8,9),(8,18),(8,24),(8,27),(10,19),(10,16),(10,22),(10,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_0

lemma relabel_738377772_5 : SubRefute 738377772 5 1 :=
  transfer_subRefute [(2,15),(3,14),(4,5),(4,16),(4,20),(4,23),(4,26),(4,9),(4,12),(4,18),(4,21),(4,24),(4,27),(4,8),(4,11),(4,17),(10,13),(10,19),(10,22),(10,25),(10,28),(10,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_0

lemma sub_55 : SubRefute 783999022 8 1 :=
  prove_submat chk_55 (ball_cons relabel_749912108_6 (ball_cons relabel_238608398_6 (ball_cons relabel_238608384_5 (ball_cons relabel_738377772_5 (ball_cons sub_31 (ball_cons sub_10 (ball_nil))))))) ((congrArg (fun states : List St => states.all (fn_55 8 1)) roots_55).trans ok_55)

lemma relabel_374867328_5 : SubRefute 374867328 5 1 :=
  transfer_subRefute [(2,5),(2,11),(2,17),(2,23),(2,26),(2,9),(2,13),(2,19),(2,16),(2,22),(2,14),(2,20),(2,15),(2,21),(2,25),(2,10),(3,6),(3,12),(3,18),(3,24),(3,27),(3,28),(3,8),(4,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_0

lemma relabel_886046772_5 : SubRefute 886046772 5 1 :=
  transfer_subRefute [(2,4),(8,9),(8,12),(8,18),(8,24),(8,27),(8,29),(8,17),(8,23),(8,11),(8,15),(8,21),(8,26),(8,16),(8,22),(10,13),(10,19),(10,25),(10,28),(10,14),(10,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_2

lemma relabel_1006636860_6 : SubRefute 1006636860 6 1 :=
  transfer_subRefute [(0,1),(0,3),(2,4),(8,22),(8,26),(8,16),(8,13),(8,9),(8,18),(8,19),(8,21),(8,25),(8,29),(8,17),(8,15),(8,11),(8,23),(8,27),(8,12),(10,20),(10,24),(10,28),(10,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_22

lemma sub_35 : SubRefute 1006878780 6 1 :=
  prove_submat chk_35 (ball_cons relabel_738377772_5 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_35 6 1)) roots_35).trans ok_35)

lemma sub_53 : SubRefute 503441310 7 1 :=
  prove_submat chk_53 (ball_cons sub_27 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_53 7 1)) roots_53).trans ok_53)

lemma sub_57 : SubRefute 1006882620 8 1 :=
  prove_submat chk_57 (ball_cons sub_16 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_57 8 1)) roots_57).trans ok_57)

lemma relabel_1022361660_6 : SubRefute 1022361660 6 1 :=
  transfer_subRefute [(0,1),(0,3),(12,13),(12,15),(12,21),(12,18),(12,26),(12,14),(12,19),(12,27),(16,24),(16,28),(17,25),(17,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_22

lemma relabel_511182720_6 : SubRefute 511182720 6 1 :=
  transfer_subRefute [(2,5),(2,11),(2,13),(2,18),(2,23),(2,24),(2,25),(3,6),(3,12),(3,17),(3,22),(3,9),(3,28),(3,8),(3,16),(3,21),(3,27),(3,26),(3,14),(3,19),(4,7),(15,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_27

lemma relabel_477216796_6 : SubRefute 477216796 6 1 :=
  transfer_subRefute [(2,4),(8,11),(8,17),(8,20),(8,10),(8,13),(8,19),(8,22),(9,12),(9,18),(9,21),(14,16),(26,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_27

lemma relabel_1022607420_8 : SubRefute 1022607420 8 1 :=
  transfer_subRefute [(2,4),(8,12),(8,20),(8,10),(8,18),(8,22),(9,13),(9,21),(11,19),(11,23),(14,16),(26,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_57

lemma sub_54 : SubRefute 511305600 8 1 :=
  prove_submat chk_54 (ball_cons relabel_7989120_6 (ball_cons relabel_511182720_6 (ball_cons relabel_238608384_5 (ball_cons relabel_374867328_5 (ball_cons sub_5 (ball_cons relabel_3728256_5 (ball_nil))))))) ((congrArg (fun states : List St => states.all (fn_54 8 1)) roots_54).trans ok_54)

lemma sub_63 : SubRefute 64440241980 7 1 :=
  prove_submat chk_63 (ball_cons sub_37 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_63 7 1)) roots_63).trans ok_63)

lemma relabel_49404185518_7 : SubRefute 49404185518 7 1 :=
  transfer_subRefute [(1,2),(1,4),(7,20),(7,10),(8,22),(8,19),(9,21),(11,23),(31,32),(31,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_63

lemma sub_60 : SubRefute 32220243840 7 1 :=
  prove_submat chk_60 (ball_cons relabel_7989120_6 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_60 7 1)) roots_60).trans ok_60)

lemma sub_47 : SubRefute 47994552364 7 1 :=
  prove_submat chk_47 (ball_cons relabel_749912108_6 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_47 7 1)) roots_47).trans ok_47)

lemma relabel_15270993934_7 : SubRefute 15270993934 7 1 :=
  transfer_subRefute [(1,23),(1,22),(1,19),(1,5),(1,4),(2,20),(3,21),(13,17),(13,16),(25,29),(25,28),(31,35),(31,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_47

lemma relabel_50175934510_7 : SubRefute 50175934510 7 1 :=
  transfer_subRefute [(1,2),(1,4),(8,12),(8,16),(8,24),(8,28),(8,29),(8,23),(8,11),(8,15),(8,19),(9,13),(9,17),(9,25),(9,20),(9,10),(9,14),(9,18),(9,26),(9,22),(9,27),(9,21),(31,32),(31,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_63

lemma sub_77 : SubRefute 50176122926 9 1 :=
  prove_submat chk_77 (ball_cons sub_55 (ball_cons sub_47 (ball_cons relabel_15270993934_7 (ball_cons relabel_50175934510_7 (ball_cons relabel_238608398_6 (ball_cons relabel_238608384_5 (ball_cons relabel_749912108_6 (ball_cons relabel_738377772_5 (ball_cons sub_31 (ball_cons sub_10 (ball_nil))))))))))) ((congrArg (fun states : List St => states.all (fn_77 9 1)) roots_77).trans ok_77)

lemma relabel_49404373934_9 : SubRefute 49404373934 9 1 :=
  transfer_subRefute [(7,25),(7,16),(7,9),(7,27),(7,22),(7,11),(7,29),(7,28),(7,24),(7,12),(7,8),(7,26),(7,18),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_77

lemma sub_64 : SubRefute 65431146300 7 1 :=
  prove_submat chk_64 (ball_cons relabel_1006636860_6 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_64 7 1)) roots_64).trans ok_64)

lemma relabel_30541987868_7 : SubRefute 30541987868 7 1 :=
  transfer_subRefute [(2,4),(8,11),(8,17),(8,20),(8,10),(8,13),(8,19),(8,22),(9,12),(9,18),(9,21),(14,16),(26,28),(32,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_45

lemma relabel_65446871100_7 : SubRefute 65446871100 7 1 :=
  transfer_subRefute [(2,4),(8,12),(8,16),(8,20),(8,10),(8,14),(8,18),(8,22),(9,13),(9,17),(9,21),(11,15),(11,19),(11,23),(26,28),(32,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_64

lemma sub_80 : SubRefute 65447116860 9 1 :=
  prove_submat chk_80 (ball_cons relabel_1022607420_8 (ball_cons relabel_30541987868_7 (ball_cons sub_47 (ball_cons relabel_15974460_7 (ball_cons relabel_65446871100_7 (ball_cons relabel_1022361660_6 (ball_cons sub_35 (ball_cons relabel_886046772_5 (ball_cons relabel_13844532_5 (ball_cons relabel_749912108_6 (ball_cons relabel_738377772_5 (ball_cons relabel_477216796_6 (ball_cons relabel_7454748_5 (ball_cons relabel_14909496_5 (ball_nil))))))))))))))) ((congrArg (fun states : List St => states.all (fn_80 9 1)) roots_80).trans ok_80)

lemma relabel_65431392060_9 : SubRefute 65431392060 9 1 :=
  transfer_subRefute [(2,4),(8,22),(8,18),(8,10),(8,20),(8,12),(9,21),(9,13),(11,23),(11,19),(14,16),(26,28),(32,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_80

lemma relabel_63265308730_7 : SubRefute 63265308730 7 1 :=
  transfer_subRefute [(1,4),(1,2),(8,12),(8,16),(8,20),(8,23),(8,29),(8,11),(8,15),(8,19),(8,28),(9,13),(9,17),(9,21),(9,27),(10,14),(10,18),(10,22),(10,26),(10,25),(31,34),(31,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_64

lemma relabel_32723437440_7 : SubRefute 32723437440 7 1 :=
  transfer_subRefute [(1,5),(1,17),(1,29),(1,33),(1,25),(1,2),(1,6),(1,18),(1,30),(1,34),(1,7),(1,4),(1,12),(1,20),(1,15),(1,23),(1,31),(3,11),(3,19),(8,16),(8,24),(8,32),(8,13),(8,21),(8,27),(8,26),(8,14),(8,22),(8,9),(8,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_53

lemma relabel_32723558400_7 : SubRefute 32723558400 7 1 :=
  transfer_subRefute [(1,5),(1,17),(1,29),(1,33),(1,7),(1,19),(1,3),(1,11),(1,23),(1,31),(2,6),(2,18),(2,30),(2,34),(2,25),(4,12),(4,24),(4,32),(4,13),(8,20),(8,15),(8,10),(8,22),(8,27),(9,21),(14,16),(14,28),(14,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_53

lemma sub_76 : SubRefute 32723560320 9 1 :=
  prove_submat chk_76 (ball_cons sub_54 (ball_cons relabel_32723437440_7 (ball_cons sub_60 (ball_cons relabel_511182720_6 (ball_cons relabel_7989120_6 (ball_cons relabel_238608384_5 (ball_cons relabel_3728256_5 (ball_cons relabel_374867328_5 (ball_cons sub_5 (ball_nil)))))))))) ((congrArg (fun states : List St => states.all (fn_76 9 1)) roots_76).trans ok_76)
end PEqualNP.Outside.V_meta_124683__k14.Foudress

namespace PEqualNP.Outside.V_meta_124683__k14.Foudress.Area4063
def available : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def cuts : List (ℕ × ℕ) := [(61069295672, 7), (23997187456, 7), (30072227584, 7), (60144451640, 7), (23628178816, 7), (45812809770, 7), (45108169386, 7), (61069069880, 7), (60144225848, 7), (47983018028, 7), (47244823340, 7), (15270993920, 7), (15036113792, 7), (30072225820, 7), (30064887580, 7), (32723558400, 8), (32723437440, 8), (30072227612, 8), (15270936590, 7), (15036056462, 7), (30541989632, 8), (47994372140, 7), (47256177452, 7), (30072112924, 7), (32220243840, 8), (31146235712, 8), (64440241980, 8), (50175934510, 8), (49404185518, 8), (63265308730, 8), (49404373934, 10), (65431392060, 10), (50176122926, 10), (65447116860, 10), (32723560320, 10)]
def words : List W := [
  packedInput 0x3f 0x3fffffffffffff 0x1c00070001c00070001c00070001c00070001c00070001c00070001c00070001c00070001c0007 0x1000000000000041000001000001040001040000000001001040 0x0,
  packedInput 0xfc0 0xfffffffffffffc0000000000000 0xe00038000e00038000e00038000e00038000e00038000e00038000e00038000e00038000e00038 0x41000040040000000040001000040040040040000040040001 0x0,
  packedInput 0x3f000 0x3fffffffffffff000000000000000000000000000 0x70001c00070001c00070001c00070001c00070001c00070001c00070001c00070001c00070001c0 0x41041000041040041001000000000001041040000040 0x0,
  packedInput 0xfc0000 0x3fffffffffffffffffc0000000000000000000000000000000000000000 0x18000600018000600018000600018000600018000600018000600018000600018000600018000600 0x40000000000000000000000001000001040040000000001 0x0,
  packedInput 0x3f000000 0x3fffffffffffffffffc0000000000000000000000000000000000000000000000000000000000 0x60001800060001800060001800060001800060001800060001800060001800060001800060001800 0x1001001041041000040040001041001001001001041000 0x0,
  packedInput 0x41041041 0xffffc0000000000000ffffc0000000000000ffffc000000003ffff000000000ffffc000000003ffff 0x0 0x1041041041041001041041041041041041041041041041041041 0x0,
  packedInput 0x82082082 0x3ffff000000000000000000000000000000000000000000000 0xa12428490a12428490a12428490a12428490a12428490a12428490a12428490a12428490a1242849 0x40040000001040041041000040001040001041040000041001 0x0,
  packedInput 0x104104104 0x3ffff000000000000000000000000000ffffc000000003ffff000000000000000000 0x108084202108084202108084202108084202108084202108084202108084202108084202108084202 0x40000000000000000000000000000001041040040001 0x0,
  packedInput 0x208208208 0xffffc0000000000000ffffc0000000000000000000000ffffc0000000000000ffffc0000 0x202008080202008080202008080202008080202008080202008080202008080202008080202008080 0x1000040 0x0,
  packedInput 0x410410410 0x3ffff00000000000003ffff00000000000003ffff000000000000000000000000000000000000 0x400510014400510014400510014400510014400510014400510014400510014400510014400510014 0x1001001040000001040041000000001041040001040000000 0x0,
  packedInput 0x820820820 0x3ffff000000000 0x854821520854821520854821520854821520854821520854821520854821520854821520854821520 0x1000000000000041040001041041041041040000000001001040 0x0]
def roots : List St := [⟨0, 0x238e38e39659659659a69a59a69659669a69a69a69a69a69a69a6 - sumC words, words⟩]
abbrev reject (k nu : ℕ) (s : St) : Bool := !noptF 68719476735 1567445865 67152030870 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 k nu s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds30 : lowerBounds available 1 (cuts.drop 30) := ⟨strengthenAvailability (by decide +kernel) relabel_49404373934_9, strengthenAvailability (by decide +kernel) relabel_65431392060_9, strengthenAvailability (by decide +kernel) sub_77, strengthenAvailability (by decide +kernel) sub_80, strengthenAvailability (by decide +kernel) sub_76, True.intro⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds25 : lowerBounds available 1 (cuts.drop 25) := ⟨verifiedCut (by decide +kernel), strengthenAvailability (by decide +kernel) sub_63, strengthenAvailability (by decide +kernel) relabel_50175934510_7, strengthenAvailability (by decide +kernel) relabel_49404185518_7, strengthenAvailability (by decide +kernel) relabel_63265308730_7, bounds30⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds20 : lowerBounds available 1 (cuts.drop 20) := ⟨verifiedCut (by decide +kernel), verifiedCut (by decide +kernel), verifiedCut (by decide +kernel), verifiedCut (by decide +kernel), strengthenAvailability (by decide +kernel) sub_60, bounds25⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds15 : lowerBounds available 1 (cuts.drop 15) := ⟨strengthenAvailability (by decide +kernel) relabel_32723558400_7, strengthenAvailability (by decide +kernel) relabel_32723437440_7, verifiedCut (by decide +kernel), verifiedCut (by decide +kernel), verifiedCut (by decide +kernel), bounds20⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds10 : lowerBounds available 1 (cuts.drop 10) := ⟨verifiedCut (by decide +kernel), verifiedCut (by decide +kernel), verifiedCut (by decide +kernel), verifiedCut (by decide +kernel), verifiedCut (by decide +kernel), bounds15⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounds5 : lowerBounds available 1 (cuts.drop 5) := ⟨verifiedCut (by decide +kernel), verifiedCut (by decide +kernel), verifiedCut (by decide +kernel), verifiedCut (by decide +kernel), verifiedCut (by decide +kernel), bounds10⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower : lowerBounds available 1 cuts := ⟨verifiedCut (by decide +kernel), verifiedCut (by decide +kernel), verifiedCut (by decide +kernel), verifiedCut (by decide +kernel), verifiedCut (by decide +kernel), bounds5⟩
abbrev statesR0 := ((roots.drop 0).take 1)
abbrev statesR0B := statesR0.flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B0 : ((statesR0B.drop 0).take 2).all (reject 12 1) = true := by decide +kernel
abbrev statesR0B1 := ((statesR0B.drop 2).take 1)
abbrev statesR0B1B := statesR0B1.flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B1B0 : ((statesR0B1B.drop 0).take 27).all (reject 11 1) = true := by decide +kernel
abbrev statesR0B1U := statesR0B1.flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B1U0 : ((statesR0B1U.drop 0).take 4).all (reject 11 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B1 : statesR0B1.all (reject 12 1) = true := by
  apply splitSearch (depth := 9) [27] [4]
  · decide +kernel
  · exact ⟨partR0B1B0, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0B1U0, finishedPieces (by decide +kernel)⟩
abbrev statesR0B2 := ((statesR0B.drop 3).take 1)
abbrev statesR0B2B := statesR0B2.flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B2B0 : ((statesR0B2B.drop 0).take 15).all (reject 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B2B1 : ((statesR0B2B.drop 15).take 4).all (reject 11 1) = true := by decide +kernel
abbrev statesR0B2U := statesR0B2.flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B2U0 : ((statesR0B2U.drop 0).take 4).all (reject 11 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B2 : statesR0B2.all (reject 12 1) = true := by
  apply splitSearch (depth := 9) [15, 4] [4]
  · decide +kernel
  · exact ⟨partR0B2B0, partR0B2B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0B2U0, finishedPieces (by decide +kernel)⟩
abbrev statesR0B3 := ((statesR0B.drop 4).take 1)
abbrev statesR0B3B := statesR0B3.flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B3B0 : ((statesR0B3B.drop 0).take 19).all (reject 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B3B1 : ((statesR0B3B.drop 19).take 4).all (reject 11 1) = true := by decide +kernel
abbrev statesR0B3U := statesR0B3.flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B3U0 : ((statesR0B3U.drop 0).take 3).all (reject 11 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B3 : statesR0B3.all (reject 12 1) = true := by
  apply splitSearch (depth := 9) [19, 4] [3]
  · decide +kernel
  · exact ⟨partR0B3B0, partR0B3B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0B3U0, finishedPieces (by decide +kernel)⟩
abbrev statesR0B4 := ((statesR0B.drop 5).take 1)
abbrev statesR0B4B := statesR0B4.flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B4B0 : ((statesR0B4B.drop 0).take 11).all (reject 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B4B1 : ((statesR0B4B.drop 11).take 3).all (reject 11 1) = true := by decide +kernel
abbrev statesR0B4U := statesR0B4.flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B4U0 : ((statesR0B4U.drop 0).take 4).all (reject 11 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B4 : statesR0B4.all (reject 12 1) = true := by
  apply splitSearch (depth := 9) [11, 3] [4]
  · decide +kernel
  · exact ⟨partR0B4B0, partR0B4B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0B4U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B5 : ((statesR0B.drop 6).take 2).all (reject 12 1) = true := by decide +kernel
abbrev statesR0B6 := ((statesR0B.drop 8).take 1)
abbrev statesR0B6B := statesR0B6.flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B6B0 : ((statesR0B6B.drop 0).take 12).all (reject 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B6B1 : ((statesR0B6B.drop 12).take 9).all (reject 11 1) = true := by decide +kernel
abbrev statesR0B6U := statesR0B6.flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B6U0 : ((statesR0B6U.drop 0).take 3).all (reject 11 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B6 : statesR0B6.all (reject 12 1) = true := by
  apply splitSearch (depth := 9) [12, 9] [3]
  · decide +kernel
  · exact ⟨partR0B6B0, partR0B6B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0B6U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B7 : ((statesR0B.drop 9).take 3).all (reject 12 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B8 : ((statesR0B.drop 12).take 1).all (reject 12 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B9 : ((statesR0B.drop 13).take 2).all (reject 12 1) = true := by decide +kernel
abbrev statesR0B10 := ((statesR0B.drop 15).take 1)
abbrev statesR0B10B := statesR0B10.flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B10B0 : ((statesR0B10B.drop 0).take 21).all (reject 11 1) = true := by decide +kernel
abbrev statesR0B10U := statesR0B10.flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B10U0 : ((statesR0B10U.drop 0).take 3).all (reject 11 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B10 : statesR0B10.all (reject 12 1) = true := by
  apply splitSearch (depth := 9) [21] [3]
  · decide +kernel
  · exact ⟨partR0B10B0, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0B10U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B11 : ((statesR0B.drop 16).take 4).all (reject 12 1) = true := by decide +kernel
abbrev statesR0B12 := ((statesR0B.drop 20).take 1)
abbrev statesR0B12B := statesR0B12.flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B12B0 : ((statesR0B12B.drop 0).take 11).all (reject 11 1) = true := by decide +kernel
abbrev statesR0B12U := statesR0B12.flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B12U0 : ((statesR0B12U.drop 0).take 1).all (reject 11 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B12 : statesR0B12.all (reject 12 1) = true := by
  apply splitSearch (depth := 9) [11] [1]
  · decide +kernel
  · exact ⟨partR0B12B0, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0B12U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B13 : ((statesR0B.drop 21).take 3).all (reject 12 1) = true := by decide +kernel
abbrev statesR0B14 := ((statesR0B.drop 24).take 1)
abbrev statesR0B14B := statesR0B14.flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B14B0 : ((statesR0B14B.drop 0).take 25).all (reject 11 1) = true := by decide +kernel
abbrev statesR0B14U := statesR0B14.flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B14U0 : ((statesR0B14U.drop 0).take 3).all (reject 11 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B14 : statesR0B14.all (reject 12 1) = true := by
  apply splitSearch (depth := 9) [25] [3]
  · decide +kernel
  · exact ⟨partR0B14B0, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0B14U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B15 : ((statesR0B.drop 25).take 3).all (reject 12 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B16 : ((statesR0B.drop 28).take 1).all (reject 12 1) = true := by decide +kernel
abbrev statesR0B17 := ((statesR0B.drop 29).take 1)
abbrev statesR0B17B := statesR0B17.flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B17B0 : ((statesR0B17B.drop 0).take 20).all (reject 11 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B17B1 : ((statesR0B17B.drop 20).take 5).all (reject 11 1) = true := by decide +kernel
abbrev statesR0B17U := statesR0B17.flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B17U0 : ((statesR0B17U.drop 0).take 4).all (reject 11 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B17 : statesR0B17.all (reject 12 1) = true := by
  apply splitSearch (depth := 9) [20, 5] [4]
  · decide +kernel
  · exact ⟨partR0B17B0, partR0B17B1, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0B17U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B18 : ((statesR0B.drop 30).take 3).all (reject 12 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B19 : ((statesR0B.drop 33).take 1).all (reject 12 1) = true := by decide +kernel
abbrev statesR0B20 := ((statesR0B.drop 34).take 1)
abbrev statesR0B20B := statesR0B20.flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B20B0 : ((statesR0B20B.drop 0).take 15).all (reject 11 1) = true := by decide +kernel
abbrev statesR0B20U := statesR0B20.flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B20U0 : ((statesR0B20U.drop 0).take 3).all (reject 11 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B20 : statesR0B20.all (reject 12 1) = true := by
  apply splitSearch (depth := 9) [15] [3]
  · decide +kernel
  · exact ⟨partR0B20B0, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0B20U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0B21 : ((statesR0B.drop 35).take 7).all (reject 12 1) = true := by decide +kernel
abbrev statesR0U := statesR0.flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0U0 : ((statesR0U.drop 0).take 3).all (reject 12 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma partR0 : statesR0.all (reject 13 1) = true := by
  apply splitSearch (depth := 10) [2, 1, 1, 1, 1, 2, 1, 3, 1, 2, 1, 4, 1, 3, 1, 3, 1, 1, 3, 1, 1, 7] [3]
  · decide +kernel
  · exact ⟨partR0B0, partR0B1, partR0B2, partR0B3, partR0B4, partR0B5, partR0B6, partR0B7, partR0B8, partR0B9, partR0B10, partR0B11, partR0B12, partR0B13, partR0B14, partR0B15, partR0B16, partR0B17, partR0B18, partR0B19, partR0B20, partR0B21, finishedPieces (by decide +kernel)⟩
  · exact ⟨partR0U0, finishedPieces (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejected : roots.all (reject 13 1) = true := all_of_pieces _ _ [1] ⟨partR0, finishedPieces (by decide +kernel)⟩
end PEqualNP.Outside.V_meta_124683__k14.Foudress.Area4063

namespace PEqualNP.Outside.V_meta_124683__k14.Foudress

theorem checkedStartingRoot {k mask m v opposite pm gd bu : ℕ} {raw : List ℕ} {ws : List W} {lanes : List (ℕ × ℕ)}
    (same : ((initialWireSet mask).ws.map W.tt).toFinset = (ws.map W.tt).toFinset)
    (settings : checkInputs raw CELL_FULL TARGET_FULL (CELL_FULL ^^^ TARGET_FULL) pm gd bu k lanes ws = true)
    (bounds : ∀ q ∈ lanes, localRefute raw q.1 (q.2 - 1) 1)
    (comparisons : fullComparisons = pm) (guard : packedGuard lanes.length = gd)
    (areaEq : m = CELL_FULL) (valueEq : v = TARGET_FULL) (oppEq : opposite = CELL_FULL ^^^ TARGET_FULL)
    (excluded : ([⟨0, bu - sumC ws, ws⟩] : List St).all
      (fun s => !(noptF m v opposite pm gd k 1 s.ls s.pz s.ws)) = true) :
    RootImpossible k mask := by
  subst m
  subst v
  subst opposite
  apply transferStartingSet (wires := ws) rfl same
  apply checkStartingSet settings bounds
  intro _
  apply dismissSearch hTARGET_proper.1 hTARGET_proper.2.1 comparisons guard
  have missing := List.all_eq_true.mp excluded _ List.mem_cons_self
  simpa only [Bool.decide_eq_true] using missing

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma closedRoot4063 : RootImpossible 13 4063 := by
  apply checkedStartingRoot (raw := Area4063.available) (ws := Area4063.words) (lanes := Area4063.cuts)
    (m := 68719476735) (v := 1567445865) (opposite := 67152030870) (pm := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (gd := 0x20820820820820820820820820820820820820820820820820820) (bu := 0x238e38e39659659659a69a59a69659669a69a69a69a69a69a69a6)
  · decide +kernel
  · decide +kernel
  · exact lowerBounds_valid Area4063.lower
  · exact compareBits_correct
  · decide +kernel
  · rfl
  · rfl
  · decide +kernel
  · exact Area4063.rejected
end PEqualNP.Outside.V_meta_124683__k14.Foudress

namespace PEqualNP.Outside.V_meta_124683__k14.Foudress
def originalMasks : List ℕ := [2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerateStarts : fullRoots 13 = originalMasks.map initialWireSet := by
  unfold fullRoots initialStates
  rw [baseWords_correct, compareBits_correct]
  decide +kernel

def discharged : List ℕ → Prop
  | [] => True
  | r :: rs => RootImpossible 13 r ∧ discharged rs

theorem discharged_members {rs : List ℕ} (checked : discharged rs) : ∀ r ∈ rs, RootImpossible 13 r := by
  induction rs with
  | nil => exact ball_nil
  | cons r rs ih => exact ball_cons (a := r) (P := RootImpossible 13) checked.1 (ih checked.2)

lemma allStarts : discharged originalMasks := ⟨
    closedRoot2015, closedRoot2031, closedRoot2039, closedRoot2043, closedRoot2045,
    closedRoot2046, closedRoot2047, closedRoot3039, closedRoot3055, closedRoot3063,
    closedRoot3067, closedRoot3069, closedRoot3070, closedRoot3071, closedRoot3551,
    closedRoot3567, closedRoot3575, closedRoot3579, closedRoot3581, closedRoot3582,
    closedRoot3583, closedRoot3807, closedRoot3823, closedRoot3831, closedRoot3835,
    closedRoot3837, closedRoot3838, closedRoot3839, closedRoot3935, closedRoot3951,
    closedRoot3959, closedRoot3963, closedRoot3965, closedRoot3966, closedRoot3967,
    closedRoot3999, closedRoot4015, closedRoot4023, closedRoot4027, closedRoot4029,
    closedRoot4030, closedRoot4031, closedRoot4063, closedRoot4079, closedRoot4087,
    closedRoot4091, closedRoot4093, closedRoot4094, closedRoot4095, True.intro⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noThirteen : localRefute INP_ALL CELL_FULL 13 1 := by
  apply exclude_full_roots (by decide +kernel)
  rw [enumerateStarts]
  intro state member
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp member
  exact discharged_members allStarts r hr
end PEqualNP.Outside.V_meta_124683__k14.Foudress

namespace PEqualNP.Outside.V_meta_124683__k14.Wit
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.or, [2, 7]⟩,
      ⟨GateOp.or, [12, 8]⟩,
      ⟨GateOp.or, [0, 9]⟩,
      ⟨GateOp.or, [14, 3]⟩,
      ⟨GateOp.and, [15, 13]⟩,
      ⟨GateOp.or, [14, 8]⟩,
      ⟨GateOp.or, [17, 1]⟩,
      ⟨GateOp.or, [16, 10]⟩,
      ⟨GateOp.and, [19, 18]⟩,
      ⟨GateOp.or, [20, 5]⟩,
      ⟨GateOp.not, [21]⟩,
      ⟨GateOp.or, [19, 17]⟩,
      ⟨GateOp.and, [23, 22]⟩,
      ⟨GateOp.or, [24, 6]⟩], 25⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide

end PEqualNP.Outside.V_meta_124683__k14.Wit

open PEqualNP.Outside.V_meta_124683__k14.Wit in
theorem PEqualNP.Outside.V_meta_124683__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1567445865 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1567445865 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨⟨wit, legal, earlier, by decide +kernel, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hnot hr
  exact PEqualNP.Outside.V_meta_124683__k14.Foudress.lower_of_refute PEqualNP.Outside.V_meta_124683__k14.Foudress.noThirteen C hf hnot hr
