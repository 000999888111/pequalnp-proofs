import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124871__k14_aux

/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas), #142044 (Junko Tambo), and #142075 (Uwe Schwarz), Apache-2.0.
-/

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

lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq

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

section LiveNB

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def buildNB : Bool → ℕ → Finset α → Prop
  | _, 0, av => goal ∈ av
  | nb, k + 1, av => buildNB nb k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, buildNB nb k (insert z av)) ∨
      (nb = true ∧ ∃ a ∈ av, ∃ z ∈ uop a, buildNB false k (insert z av))

def reachAvNB : Bool → ℕ → Finset α → Finset α → Prop
  | _, 0, av0, av => av ⊆ av0
  | used, u + 1, av0, av => reachAvNB used u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAvNB used u (insert z av0) av) ∨
      (used = true ∧ ∃ a ∈ av0, ∃ z ∈ uop a, reachAvNB false u (insert z av0) av)

def stepOkNB : Bool → Finset α → α → Prop
  | false, A, z => ∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b
  | true, A, z => ∃ a, A = {a} ∧ z ∈ uop a

def liveStepNB (u : Bool) (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOkNB bop uop u A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTraceNB : Bool → List α → Finset α → Prop
  | _, [], s => s = {goal}
  | nb, z :: zs, s =>
      (∃ s', liveStepNB bop uop false s z s' ∧ liveTraceNB nb zs s') ∨
      (nb = true ∧ ∃ s', liveStepNB bop uop true s z s' ∧ liveTraceNB false zs s')

variable {bop uop goal}

theorem buildNB_mono {nb : Bool} {k n : ℕ} {av : Finset α} (h : buildNB bop uop goal nb k av) (hle : k ≤ n) :
    buildNB bop uop goal nb n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem buildNB_nb_mono {k : ℕ} {av : Finset α} (h : buildNB bop uop goal false k av) :
    buildNB bop uop goal true k av := by
  induction k generalizing av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hfl, _⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Bool.noConfusion hfl

theorem buildNB_subset {nb : Bool} {k : ℕ} {av1 av2 : Finset α} (h : buildNB bop uop goal nb k av1) (hsub : av1 ⊆ av2) :
    buildNB bop uop goal nb k av2 := by
  induction k generalizing nb av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hnb, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨hnb, a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAvNB_subset_right {used : Bool} {u : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAvNB bop uop used u av0 av1) (hsub : av2 ⊆ av1) : reachAvNB bop uop used u av0 av2 := by
  induction u generalizing used av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hu, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨hu, a, ha, z, hz, ih tail⟩)

theorem reachAvNB_used_mono {u : ℕ} {av0 av : Finset α} (h : reachAvNB bop uop false u av0 av) :
    reachAvNB bop uop true u av0 av := by
  induction u generalizing av0 with
  | zero => exact h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hfl, _⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Bool.noConfusion hfl

theorem reachAvNB_buildNB {nb : Bool} {u m : ℕ} {av0 av : Finset α}
    (hr : reachAvNB bop uop (!nb) u av0 av) (hb : buildNB bop uop goal nb m av) :
    buildNB bop uop goal true (u + m) av0 := by
  have go : ∀ (used nb' : Bool) (u : ℕ) (av0 : Finset α),
      (used = true → nb' = false) →
      reachAvNB bop uop used u av0 av → buildNB bop uop goal nb' m av →
      buildNB bop uop goal (used || nb') (u + m) av0 := by
    intro used nb' u; induction u generalizing used with
    | zero =>
      intro av0 _ hr hb
      have hsub := buildNB_subset hb hr
      rw [Nat.zero_add]
      cases used <;> cases nb' <;> simp only [Bool.false_or, Bool.true_or] at *
      · exact hsub
      · exact hsub
      · exact buildNB_nb_mono hsub
      · exact hsub
    | succ u ih =>
      intro av0 hdisj hr hb
      rw [Nat.succ_add]
      rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨hu, a, ha, z, hz, tail⟩
      · exact Or.inl (ih used av0 hdisj skip hb)
      · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih used (insert z av0) hdisj tail hb⟩)
      · subst hu
        have hnb0 : nb' = false := hdisj rfl
        subst hnb0
        have htl := ih false (insert z av0) (fun h => Bool.noConfusion h) tail hb
        exact Or.inr (Or.inr ⟨rfl, a, ha, z, hz, htl⟩)
  have hres := go (!nb) nb u av0 (by cases nb <;> simp) hr hb
  cases nb <;> simpa using hres

theorem reachAvNB_snoc_noop {used : Bool} {u : ℕ} {av0 av : Finset α} (h : reachAvNB bop uop used u av0 av) :
    reachAvNB bop uop used (u + 1) av0 av := Or.inl h

theorem reachAvNB_snoc_bop {used : Bool} {u : ℕ} {av0 av : Finset α} (h : reachAvNB bop uop used u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAvNB bop uop used (u + 1) av0 (insert z av) := by
  induction u generalizing used av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨hu, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨hu, x, hx, w, hw, ih tail⟩)

theorem reachAvNB_snoc_uop {u : ℕ} {av0 av : Finset α} (h : reachAvNB bop uop false u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAvNB bop uop true (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨rfl, a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨hfl, _⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Bool.noConfusion hfl

theorem liveStepNB_reachAvNB_bop {used : Bool} {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAvNB bop uop used u av0 s) (hs : liveStepNB bop uop false s z s') :
    reachAvNB bop uop used (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, ⟨a, b, hab, rfl, hz⟩, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
  have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
  exact reachAvNB_subset_right (reachAvNB_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)

theorem liveStepNB_reachAvNB_uop {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAvNB bop uop false u av0 s) (hs : liveStepNB bop uop true s z s') :
    reachAvNB bop uop true (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, ⟨a, rfl, hz⟩, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
  exact reachAvNB_subset_right (reachAvNB_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem liveTraceNB_nb_mono {zs : List α} {s : Finset α} (h : liveTraceNB bop uop goal false zs s) :
    liveTraceNB bop uop goal true zs s := by
  induction zs generalizing s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', hs, htl⟩ | ⟨hfl, _⟩
    · exact Or.inl ⟨s', hs, ih htl⟩
    · exact Bool.noConfusion hfl

theorem liveTraceNB_to_liveTrace {nb : Bool} {zs : List α} {s : Finset α}
    (h : liveTraceNB bop uop goal nb zs s) : liveTrace bop uop goal zs s := by
  induction zs generalizing nb s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩ | ⟨_, s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    · exact ⟨insert z rest, ⟨A, rest, Or.inl hok, hout, hs, rfl⟩, ih htl⟩
    · exact ⟨insert z rest, ⟨A, rest, Or.inr hok, hout, hs, rfl⟩, ih htl⟩

theorem liveTraceNB_false_to_mono {zs : List α} {s : Finset α}
    (h : liveTraceNB bop uop goal false zs s) : liveTrace bop (fun _ => ∅) goal zs s := by
  induction zs generalizing s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩ | ⟨hfl, _⟩
    · exact ⟨insert z rest, ⟨A, rest, Or.inl hok, hout, hs, rfl⟩, ih htl⟩
    · exact Bool.noConfusion hfl

theorem compress_traceNB {nb : Bool} {k : ℕ} {av : Finset α} (h : buildNB bop uop goal nb k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTraceNB bop uop goal nb zs s := by
  induction k generalizing nb av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hnb, a, ha, z, hz, tail⟩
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
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, Or.inl ⟨insert z rest,
          ⟨{a, b}, rest, ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · subst hnb
      obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, liveTraceNB_nb_mono htr⟩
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
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, Or.inr ⟨rfl, insert z rest,
          ⟨{a}, rest, ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTraceNB_to_buildNB {nb : Bool} {zs : List α} {s : Finset α} (h : liveTraceNB bop uop goal nb zs s) :
    buildNB bop uop goal nb zs.length s := by
  induction zs generalizing nb s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, ⟨a, b, hab, rfl, hz⟩, _, hseq, rfl⟩, htl⟩ |
                  ⟨hnb, s', ⟨A, rest, ⟨a, rfl, hz⟩, _, hseq, rfl⟩, htl⟩
    · have hb := ih htl
      have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
      exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, buildNB_subset hb hsub⟩)
    · subst hnb
      have hb := ih htl
      have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
      exact Or.inr (Or.inr ⟨rfl, a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, buildNB_subset hb hsub⟩)

end LiveNB

section PorNB

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPorNB (u : Bool) (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOkNB bop uop u A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePorNB : Bool → ℕ → List ℕ → Finset ℕ → Prop
  | _, _, [], s => s = {goal}
  | nb, ls, z :: zs, s =>
      (∃ s', liveStepPorNB bop uop false ls s z s' ∧ livePorNB nb z zs s') ∨
      (nb = true ∧ ∃ s', liveStepPorNB bop uop true ls s z s' ∧ livePorNB false z zs s')

def traceReachNB : Bool → List ℕ → Finset ℕ → Finset ℕ → Prop
  | used, [], s0, s => used = false ∧ s = s0
  | used, z :: zs, s0, s =>
      (∃ sm, liveStepNB bop uop false s0 z sm ∧ traceReachNB used zs sm s) ∨
      (used = true ∧ ∃ sm, liveStepNB bop uop true s0 z sm ∧ traceReachNB false zs sm s)

variable {bop uop goal}

theorem livePorNB_to_traceNB {nb : Bool} {ls : ℕ} {zs : List ℕ} {s : Finset ℕ}
    (h : livePorNB bop uop goal nb ls zs s) : liveTraceNB bop uop goal nb zs s := by
  induction zs generalizing nb ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩ | ⟨hnb, s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    · exact Or.inl ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
    · exact Or.inr ⟨hnb, s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩

lemma swap_or_shortenNB {u1 u2 : Bool} {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStepNB bop uop u1 s0 z1 s1) (h2 : liveStepNB bop uop u2 s1 z2 s2)
    (hnot : ¬ liveStepPorNB bop uop u2 z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStepNB bop uop u1 s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStepNB bop uop u2 s0 z2 sm ∧ liveStepNB bop uop u1 sm z1 s2) := by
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

lemma traceReachNB_snoc {u1 u2 : Bool} {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (hdisj : u1 = true → u2 = false)
    (h1 : traceReachNB bop uop u1 p s0 s1) (h2 : liveStepNB bop uop u2 s1 z s2) :
    traceReachNB bop uop (u1 || u2) (p ++ [z]) s0 s2 := by
  induction p generalizing u1 s0 with
  | nil =>
    rcases h1 with ⟨rfl, rfl⟩
    cases u2
    · exact Or.inl ⟨s2, h2, rfl, rfl⟩
    · exact Or.inr ⟨rfl, s2, h2, rfl, rfl⟩
  | cons w p ih =>
    rcases h1 with ⟨sm, hs, htr⟩ | ⟨hu1, sm, hs, htr⟩
    · exact Or.inl ⟨sm, hs, ih hdisj htr⟩
    · subst hu1
      have hu2 : u2 = false := hdisj rfl
      subst hu2
      exact Or.inr ⟨rfl, sm, hs, ih (fun h => Bool.noConfusion h) htr⟩

lemma traceReachNB_to_liveTraceNB {used nb : Bool} {p q : List ℕ} {s0 s1 : Finset ℕ}
    (hdisj : used = true → nb = false)
    (h1 : traceReachNB bop uop used p s0 s1) (h2 : liveTraceNB bop uop goal nb q s1) :
    liveTraceNB bop uop goal true (p ++ q) s0 := by
  induction p generalizing used s0 with
  | nil =>
    rcases h1 with ⟨rfl, rfl⟩
    cases nb
    · exact liveTraceNB_nb_mono h2
    · exact h2
  | cons w p ih =>
    rcases h1 with ⟨sm, hs, htr⟩ | ⟨hu, sm, hs, htr⟩
    · exact Or.inl ⟨sm, hs, ih hdisj htr⟩
    · subst hu
      have hnb0 : nb = false := hdisj rfl
      subst hnb0
      have htl : liveTraceNB bop uop goal false (p ++ q) sm := by
        clear hdisj hs ih
        induction p generalizing sm with
        | nil => rcases htr with ⟨_, rfl⟩; exact h2
        | cons y ps ihp =>
          rcases htr with ⟨sm', hs', htr'⟩ | ⟨hfl, _⟩
          · exact Or.inl ⟨sm', hs', ihp sm' htr'⟩
          · exact Bool.noConfusion hfl
      exact Or.inr ⟨rfl, sm, hs, htl⟩

lemma traceReachNB_reachAvNB {used : Bool} {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReachNB bop uop used p s0 s) :
    reachAvNB bop uop used p.length av0 s := by
  have go : ∀ (p : List ℕ) (u : ℕ) (u_pre u_rem : Bool) (s1 s2 : Finset ℕ),
      (u_pre = true → u_rem = false) →
      reachAvNB bop uop u_pre u av0 s1 → traceReachNB bop uop u_rem p s1 s2 →
      reachAvNB bop uop (u_pre || u_rem) (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil =>
      intro u u_pre u_rem s1 s2 _ hr htr
      rcases htr with ⟨rfl, rfl⟩
      simpa using hr
    | cons z p ih =>
      intro u u_pre u_rem s1 s2 hdisj hr htr
      rcases htr with ⟨sm, hst, htl⟩ | ⟨hu, sm, hst, htl⟩
      · have hr' := liveStepNB_reachAvNB_bop hr hst
        have res := ih (u + 1) u_pre u_rem sm s2 hdisj hr' htl
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
      · subst hu
        have hup : u_pre = false := by cases u_pre; rfl; exact False.elim (Bool.noConfusion (hdisj rfl))
        subst hup
        have hr' := liveStepNB_reachAvNB_uop hr hst
        have res := ih (u + 1) true false sm s2 (fun _ => rfl) hr' htl
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  have hres := go p 0 false used s0 s (fun h => Bool.noConfusion h) hsub h
  simpa using hres

lemma traceReachNB_split_last {used : Bool} {L : List ℕ} {z1 : ℕ} {s0 s : Finset ℕ}
    (h : traceReachNB bop uop used (L ++ [z1]) s0 s) :
    ∃ u_pre u1 s_prev, (u_pre = true → u1 = false) ∧ (u_pre || u1) = used ∧
      traceReachNB bop uop u_pre L s0 s_prev ∧ liveStepNB bop uop u1 s_prev z1 s := by
  induction L generalizing used s0 with
  | nil =>
    simp only [List.nil_append] at h
    rcases h with ⟨sm, hs1, hsm⟩ | ⟨hu, sm, hs1, hsm⟩
    · rcases hsm with ⟨rfl, rfl⟩
      exact ⟨false, false, s0, fun h => Bool.noConfusion h, rfl, ⟨rfl, rfl⟩, hs1⟩
    · subst hu; rcases hsm with ⟨_, rfl⟩
      exact ⟨false, true, s0, fun h => Bool.noConfusion h, rfl, ⟨rfl, rfl⟩, hs1⟩
  | cons w L ih =>
    rcases h with ⟨sm, hsw, htl⟩ | ⟨hu, sm, hsw, htl⟩
    · obtain ⟨u_pre, u1, s_prev, hdisj, hor, htr_p, hst1⟩ := ih htl
      exact ⟨u_pre, u1, s_prev, hdisj, hor, Or.inl ⟨sm, hsw, htr_p⟩, hst1⟩
    · subst hu
      obtain ⟨u_pre, u1, s_prev, _, hor, htr_p, hst1⟩ := ih htl
      have hu0 : u_pre = false ∧ u1 = false := by cases u_pre <;> cases u1 <;> simp at hor ⊢
      obtain ⟨rfl, rfl⟩ := hu0
      exact ⟨true, false, s_prev, fun _ => rfl, rfl, Or.inr ⟨rfl, sm, hsw, htr_p⟩, hst1⟩

lemma suffix_por_of_minNB {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTraceNB bop uop goal true zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTraceNB bop uop goal true ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx pfx : List ℕ) (used : Bool) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReachNB bop uop used pfx s0 s →
      liveTraceNB bop uop goal (!used) sfx s →
      livePorNB bop uop goal (!used) (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx used s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx used s heq_full hlen hreach htr
    have step_case : ∀ (u2 : Bool) (s_next : Finset ℕ),
        (used = true → u2 = false) →
        liveStepNB bop uop u2 s z2 s_next →
        liveTraceNB bop uop goal (!(used || u2)) sfx s_next →
        liveStepPorNB bop uop u2 (pfx.getLastD 0) s z2 s_next ∧
        livePorNB bop uop goal (!(used || u2)) z2 sfx s_next := by
      intro u2 s_next hdisj2 hst2 htr_tl
      have hpor2 : liveStepPorNB bop uop u2 (pfx.getLastD 0) s z2 s_next := by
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
          rw [hp] at hreach
          obtain ⟨u_pre, u1, s_prev, hdisj1, hor1, hr_prev, hst1⟩ := traceReachNB_split_last hreach
          rcases swap_or_shortenNB hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
          · have hr_av : reachAvNB bop uop u_pre prev_rev.reverse.length av0 s' :=
              reachAvNB_subset_right (traceReachNB_reachAvNB hs0 hr_prev) hs'sub
            have htr_short : liveTraceNB bop uop goal (!u_pre) (z1 :: sfx) s' := by
              subst hor1
              cases u1
              · refine Or.inl ⟨s_next, hst_short, ?_⟩
                cases u_pre <;> cases u2 <;> simp at hdisj2 htr_tl ⊢
                · exact htr_tl
                · exact liveTraceNB_nb_mono htr_tl
                · exact htr_tl
              · have hup0 : u_pre = false := by cases u_pre; rfl; exact False.elim (Bool.noConfusion (hdisj1 rfl))
                subst hup0
                simp at hdisj2 htr_tl
                subst hdisj2
                exact Or.inr ⟨rfl, s_next, hst_short, by simpa using htr_tl⟩
            have hb_tl : buildNB bop uop goal (!u_pre) (1 + sfx.length) s' := by
              simpa [Nat.add_comm] using liveTraceNB_to_buildNB htr_short
            have hinv_u : reachAvNB bop uop (!(!u_pre)) prev_rev.reverse.length av0 s' := by simpa using hr_av
            have hb_all : buildNB bop uop goal true (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
              reachAvNB_buildNB hinv_u hb_tl
            obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_traceNB hb_all
            have hlt_t : zs'.length < t := by
              rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
            exact hmin_len zs' hlt_t s_w hs_w htr_w
          · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
            have htr_pair : liveTraceNB bop uop goal (!u_pre) (z2 :: z1 :: sfx) s_prev := by
              subst hor1
              cases u_pre <;> cases u1 <;> cases u2 <;> simp at hdisj1 hdisj2 htr_tl ⊢
              · exact Or.inl ⟨sm, hst_a, Or.inl ⟨s_next, hst_b, htr_tl⟩⟩
              · exact Or.inr ⟨rfl, sm, hst_a, Or.inl ⟨s_next, hst_b, htr_tl⟩⟩
              · exact Or.inl ⟨sm, hst_a, Or.inr ⟨rfl, s_next, hst_b, htr_tl⟩⟩
              · exact Or.inl ⟨sm, hst_a, Or.inl ⟨s_next, hst_b, htr_tl⟩⟩
            have htr_ys : liveTraceNB bop uop goal true ys s0 :=
              traceReachNB_to_liveTraceNB (by cases u_pre <;> simp) hr_prev htr_pair
            have hlen_ys : ys.length = t := by
              rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
            have hlex : listLex ys full_zs := by
              have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
              rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
            exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
      have hreach' : traceReachNB bop uop (used || u2) (pfx ++ [z2]) s0 s_next :=
        traceReachNB_snoc hdisj2 hreach hst2
      have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
      have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
      have htl_por := ih (pfx ++ [z2]) (used || u2) s_next heq' hlen hreach' htr_tl
      rw [hlast'] at htl_por
      exact ⟨hpor2, htl_por⟩
    rcases htr with ⟨s_next, hst2, htr_tl⟩ | ⟨hnb, s_next, hst2, htr_tl⟩
    · have ⟨hpor2, htl_por⟩ := step_case false s_next (fun _ => rfl) hst2 (by simpa using htr_tl)
      exact Or.inl ⟨s_next, hpor2, by simpa using htl_por⟩
    · have hu0 : used = false := by cases used; rfl; simp at hnb
      subst hu0
      have ⟨hpor2, htl_por⟩ := step_case true s_next (fun h => Bool.noConfusion h) hst2 (by simpa using htr_tl)
      exact Or.inr ⟨rfl, s_next, hpor2, by simpa using htl_por⟩

theorem exists_min_porNB {k : ℕ} {av0 : Finset ℕ} (h : buildNB bop uop goal true k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePorNB bop uop goal true 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_traceNB h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTraceNB bop uop goal true zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTraceNB bop uop goal true zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTraceNB bop uop goal true zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTraceNB bop uop goal true xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_minNB hs hmin_len hlex_min zs [] false s rfl hzs_len ⟨rfl, rfl⟩ htr
  simpa using hpor

end PorNB

section NB1Kernel

theorem liveTraceNB_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (nb : Bool) (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTraceNB (bopM M) (uopM M) target nb zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        buildNB (bopM M') (uopM M') (target &&& M') nb m av := by
  intro nb zs; induction zs generalizing nb with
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
    rcases htr with ⟨s', ⟨A, rest, ⟨a, b, hab, rfl, hz⟩, hout, hs, rfl⟩, htl⟩ |
                    ⟨hnb, s', ⟨A, rest, ⟨a, rfl, hz⟩, hout, hs, rfl⟩, htl⟩
    · have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
        hinv w (hs ▸ Finset.mem_union_right _ hw)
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
        obtain ⟨m', hm', hb'⟩ := ih nb (insert z rest) av htl hinv'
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
          obtain ⟨m', hm', hbm'⟩ := ih nb (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih nb (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · subst hnb
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
        hinv w (hs ▸ Finset.mem_union_right _ hw)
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
        obtain ⟨m', hm', hb'⟩ := ih false (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, buildNB_nb_mono hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih false (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, buildNB_nb_mono hb'⟩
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

lemma ncuts0_of_mono {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTraceNB (bopM M) (uopM M) target false zs (ws.map W.tt).toFinset) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hm := liveTraceNB_false_to_mono h
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) (fun _ _ hz => False.elim (Finset.notMem_empty _ hz)) hm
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

def reach1W0 (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (Nat.beq a.tt target)
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W0 (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (Nat.beq a.tt target)
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq a.tt target)
        (orB (Nat.beq b.tt target)
        (orB (Nat.beq (Nat.land a.tt b.tt) target)
             (Nat.beq (Nat.lor a.tt b.tt) target))))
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

lemma reach1W0_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTraceNB (bopM M) (uopM M) target false zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W0 target ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W0, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, ⟨a, b, hab, rfl, hz⟩, hout, hs, rfl⟩, htl⟩ | ⟨hfl, _⟩
    · change insert z rest = {target} at htl
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hr0 : rest = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr0
      have hzg : z = target := Finset.singleton_injective (by simpa using htl)
      subst hzg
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
        · rcases hz.1 with he | he <;> simp [reach1W0, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W0, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W0, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · exact Bool.noConfusion hfl

lemma reach2W0_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTraceNB (bopM M) (uopM M) target false zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W0 target ws = true := by
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W0_complete hnd h h1
    cases ws with
    | nil => simp [reach1W0] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach1W0, reach2W0] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W0, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W0, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h' | h'
          · exact Or.inr (Or.inr (Or.inl h'))
          · exact Or.inr (Or.inr (Or.inr h'))
        | cons _ _ => simp [reach1W0] at hr1
  · have hlen2 : zs.length = 2 := by omega
    match zs, hlen2, h with
    | [z1, z2], _, h =>
      rcases h with ⟨s1, ⟨A1, r1, ⟨a, b, hab, rfl, hz1⟩, hout1, hs0, rfl⟩, htl1⟩ | ⟨hfl, _⟩
      · rcases htl1 with ⟨s2, ⟨A2, r2, ⟨u, v, huv, rfl, hz2⟩, hout2, hs1, rfl⟩, htl2⟩ | ⟨hfl, _⟩
        · change insert z2 r2 = {target} at htl2
          have hz2_nr2 : z2 ∉ r2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
          have hr2_0 : r2 = ∅ := by
            have hc := congrArg Finset.card htl2
            rw [Finset.card_insert_of_notMem hz2_nr2, Finset.card_singleton] at hc
            exact Finset.card_eq_zero.mp (by omega)
          subst hr2_0
          have hz2_eq : z2 = target := Finset.singleton_injective (by simpa using htl2)
          subst hz2_eq
          have hs1' : insert z1 r1 = {u, v} := by simpa using hs1
          have hz1_nr1 : z1 ∉ r1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
          have hr1_card : r1.card = 1 := by
            have hc := congrArg Finset.card hs1'
            rw [Finset.card_insert_of_notMem hz1_nr1, Finset.card_pair huv] at hc; omega
          obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hr1_card
          have hz1_nc : z1 ≠ c := fun he => hz1_nr1 (he ▸ Finset.mem_singleton_self _)
          have huv_eq : ({u, v} : Finset ℕ) = {z1, c} := by simpa using hs1'.symm
          have hz2_zc : z2 ∈ bopM M z1 c := by
            have hu : u ∈ ({z1, c} : Finset ℕ) := huv_eq ▸ by simp
            have hv : v ∈ ({z1, c} : Finset ℕ) := huv_eq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact absurd rfl huv
            · exact hz2
            · exact bopM_comm M u v ▸ hz2
            · exact absurd rfl huv
          have hcard_s : (ws.map W.tt).toFinset.card = ws.length := by
            rw [List.toFinset_card_of_nodup hnd, List.length_map]
          by_cases hc_ab : c = a ∨ c = b
          ·                                                                                                                            
            have hs0' : (ws.map W.tt).toFinset = {a, b} := by
              rw [hs0]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; rcases hc_ab with rfl | rfl <;> tauto
            have hlen : ws.length = 2 := by rw [← hcard_s, hs0', Finset.card_pair hab]
            have hz2_simpl : z2 = a ∨ z2 = b ∨ z2 = (a &&& b) ∨ z2 = (a ||| b) := by
              simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2_zc
              rcases hz1.1 with hz1e | hz1e <;> rcases hc_ab with hce | hce <;> rcases hz2_zc.1 with he | he
              · right; right; left; rw [he, hz1e, hce]; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]; cases a.testBit i <;> cases b.testBit i <;> rfl
              · left; rw [he, hz1e, hce]; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_or]; cases a.testBit i <;> cases b.testBit i <;> rfl
              · right; right; left; rw [he, hz1e, hce]; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]; cases a.testBit i <;> cases b.testBit i <;> rfl
              · right; left; rw [he, hz1e, hce]; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_or]; cases a.testBit i <;> cases b.testBit i <;> rfl
              · left; rw [he, hz1e, hce]; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_or]; cases a.testBit i <;> cases b.testBit i <;> rfl
              · right; right; right; rw [he, hz1e, hce]; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_or]; cases a.testBit i <;> cases b.testBit i <;> rfl
              · right; left; rw [he, hz1e, hce]; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_or]; cases a.testBit i <;> cases b.testBit i <;> rfl
              · right; right; right; rw [he, hz1e, hce]; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_or]; cases a.testBit i <;> cases b.testBit i <;> rfl
            match ws, hlen, hs0' with
            | [x, y], _, hs0' =>
              have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs0'
              have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
                have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
                have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
                have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
                rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
                  first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
              simp only [reach2W0, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
              rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rcases hz2_simpl with he | he | he | he <;> simp [he]
              · rcases hz2_simpl with he | he | he | he
                · exact Or.inr (Or.inl he.symm)
                · exact Or.inl he.symm
                · exact Or.inr (Or.inr (Or.inl (by rw [Nat.and_comm, ← he])))
                · exact Or.inr (Or.inr (Or.inr (by rw [Nat.or_comm, ← he])))
          ·                                                                                  
            have hca : c ≠ a := fun h => hc_ab (Or.inl h)
            have hcb : c ≠ b := fun h => hc_ab (Or.inr h)
            have hlen3 : ws.length = 3 := by
              rw [← hcard_s, hs0]
              have h1 : (({a, b} : Finset ℕ) ∪ {c}) = insert c {a, b} := by ext x; simp; tauto
              rw [h1, Finset.card_insert_of_notMem (by simp [hca, hcb]), Finset.card_pair hab]
            have h3 := reach2W_complete hnd hsub ht0 ht1 (liveTraceNB_to_liveTrace h) (by omega)
            match ws, hlen3, h3 with
            | [x, y, w], _, h3 => exact h3
        · exact Bool.noConfusion hfl
      · exact Bool.noConfusion hfl

def uOneG0 (m60 guard : ℕ) (maxNext sz : ℕ) (next0 : ℕ → ℕ → List W → Bool)
    (a : W) (preCut0 : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut0 (ncuts false post)) zs0) fun baseZ0 =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (next0 tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
            (Nat.beq baseZ0 m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (next0 tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ0 a.s0) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))

def uOneL0 (cell m60 guard : ℕ) (maxNext sz pz : ℕ) (next0 : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut0 : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (uOneG0 m60 guard maxNext sz next0 a preCut0 pre post tt pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def uOne0 (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next0 : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut0 : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (uOneL0 cell m60 guard maxNext sz pz next0 ws a preCut0 pre post tt)
      (porOk1 ls a.tt tt)

def uAux0 (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next0 : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut0 : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut0 =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut0 a.s0)) true
        (uOne0 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post))
    rem pre preCut0

def kidsUOne0 (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut0 : ℕ) (r post : List W) : List St :=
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
  (if Nat.ble sz maxNext && Nat.beq baseZ0 m60 then [⟨tt, pz0, nw :: r⟩] else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ0 a.s0) m60
   then [⟨tt, pza, nw :: a :: r⟩] else [])

def kidsU0 (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut0 =>
    kidsUOne0 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse ++ post) post ++
    kidsU0 cell m60 guard maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut0 a.s0)

theorem uOne0_eq (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next0 : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut0 : ℕ) (pre post : List W) :
    uOne0 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post =
      (kidsUOne0 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse ++ post) post).any
        (fun s => next0 s.ls s.pz s.ws) := by
  unfold uOne0 uOneL0 uOneG0 kidsUOne0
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
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, List.any_cons, List.any_nil, Bool.or_false, hd, Bool.and_assoc]

theorem uAux0_eq (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next0 : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut0,
      uAux0 cell m60 guard maxNext sz ls pz next0 ws rem pre preCut0 =
        (kidsU0 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s => next0 s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut0
    change Bool.rec (motive := fun _ => Bool)
      (uAux0 cell m60 guard maxNext sz ls pz next0 ws post (a :: pre) (Nat.lor preCut0 a.s0)) true
      (uOne0 cell m60 guard maxNext sz ls pz next0 ws a preCut0 pre post) = _
    rw [brec, ih, uOne0_eq]
    simp only [kidsU0, List.any_append]
    cases (kidsUOne0 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse ++ post) post).any (fun s => next0 s.ls s.pz s.ws) <;> simp

lemma mem_kidsU0_app {cell m60 guard : ℕ} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut0 : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne0 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut0 (ncuts false l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU0 cell m60 guard maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut0 := by
  intro l0; induction l0 with
  | nil => intro acc accCut0 post c hc; simp only [List.nil_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢; exact List.mem_append_left _ hc
  | cons x l0 ih =>
    intro acc accCut0 post c hc
    simp only [List.cons_append, kidsU0, List.mem_append]; right
    apply ih (x :: acc) (Nat.lor accCut0 x.s0) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, wsep, lor_eq, Nat.or_assoc] using hc

structure StB where
  nb : Bool
  ls : ℕ
  pz : ℕ
  ws : List W
  deriving DecidableEq

def stepMono (cell target m60 guard : ℕ) (nk : ℕ) (next0 : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    orB (isGoalW target ws) (bOuter cell m60 guard false (Nat.succ nk) sz ls pz next0 ws ws [] 0)

def stepNB1 (cell target m60 guard : ℕ) (nk : ℕ)
    (next1 next0 : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz next1 ws ws [] 0)
               (uAux0 cell m60 guard maxNext sz ls pz next0 ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz next1 ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def noptPair (cell target ngoal m60 guard : ℕ) :
    ℕ → (ℕ → ℕ → List W → Bool) × (ℕ → ℕ → List W → Bool) :=
  Nat.rec (motive := fun _ => (ℕ → ℕ → List W → Bool) × (ℕ → ℕ → List W → Bool))
    (fun _ _ ws => isGoalW target ws, fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => (ℕ → ℕ → List W → Bool) × (ℕ → ℕ → List W → Bool))
        (fun _ _ ws => reach1W target ngoal ws, fun _ _ ws => reach1W0 target ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => (ℕ → ℕ → List W → Bool) × (ℕ → ℕ → List W → Bool))
            (fun _ _ ws => reach2W cell target ngoal ws, fun _ _ ws => reach2W0 target ws)
            (fun k2 _ =>
              Prod.rec (motive := fun _ => (ℕ → ℕ → List W → Bool) × (ℕ → ℕ → List W → Bool))
                (fun ih1 ih0 =>
                  (stepNB1 cell target m60 guard (Nat.succ (Nat.succ k2)) ih1 ih0,
                   stepMono cell target m60 guard (Nat.succ (Nat.succ k2)) ih0))
                ih)
            k1)
        k)

def noptNB (cell target ngoal m60 guard : ℕ) (nb : Bool) (k ls pz : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (noptPair cell target ngoal m60 guard k).2
    (noptPair cell target ngoal m60 guard k).1
    nb ls pz ws

def kidsLB (cell m60 guard : ℕ) (nk : ℕ) (st0 : StB) : List StB :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if st0.nb then
    if Nat.beq sz (Nat.succ maxNext) then
      if Nat.beq (ncuts false st0.ws) m60 then
        (kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c => ⟨true, c.ls, c.pz, c.ws⟩)
      else []
    else
      (kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c => ⟨true, c.ls, c.pz, c.ws⟩) ++
      (kidsU0 cell m60 guard maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c => ⟨false, c.ls, c.pz, c.ws⟩)
  else
    (kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c => ⟨false, c.ls, c.pz, c.ws⟩)

theorem stepNB_eq (cell target ngoal m60 guard : ℕ) (k : ℕ) (st0 : StB) :
    noptNB cell target ngoal m60 guard st0.nb (k + 3) st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsLB cell m60 guard (k + 2) st0).any
        (fun s => noptNB cell target ngoal m60 guard s.nb (k + 2) s.ls s.pz s.ws)) := by
  cases hnb : st0.nb
  · unfold noptNB kidsLB
    simp only [hnb, Bool.false_eq_true, ↓reduceIte]
    change stepMono cell target m60 guard (k + 2) (noptPair cell target ngoal m60 guard (k + 2)).2 st0.ls st0.pz st0.ws = _
    unfold stepMono
    simp only [st_eq, orB_eq, bOuter_eq, List.any_map, Function.comp_def]
  · unfold noptNB kidsLB
    simp only [hnb, ↓reduceIte]
    change stepNB1 cell target m60 guard (k + 2)
      (noptPair cell target ngoal m60 guard (k + 2)).1
      (noptPair cell target ngoal m60 guard (k + 2)).2 st0.ls st0.pz st0.ws = _
    unfold stepNB1
    simp only [st_eq, orB_eq, brec, bOuter_eq, uAux0_eq]
    congr 1
    cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ (k + 2)))
    · simp [List.any_append, List.any_map, Function.comp_def]
    · cases Nat.beq (ncuts false st0.ws) m60 <;> simp [List.any_map, Function.comp_def]

theorem expand_refuteNB (cell target ngoal m60 guard k : ℕ) (L : List StB)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsLB cell m60 guard (k + 2))).all
      (fun s => !noptNB cell target ngoal m60 guard s.nb (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun s => !noptNB cell target ngoal m60 guard s.nb (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  rw [stepNB_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsLB cell m60 guard (k + 2) s).any (fun c => noptNB cell target ngoal m60 guard c.nb (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsLB cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

theorem noptNB_step1 (cell target ngoal m60 guard k : ℕ) (st0 : StB)
    (h1 : !isGoalW target st0.ws = true)
    (h2 : (kidsLB cell m60 guard (k + 2) st0).all
      (fun s => !noptNB cell target ngoal m60 guard s.nb (k + 2) s.ls s.pz s.ws) = true) :
    !noptNB cell target ngoal m60 guard st0.nb (k + 3) st0.ls st0.pz st0.ws = true := by
  have h := expand_refuteNB cell target ngoal m60 guard k [st0] (by simpa using h1) (by simpa using h2)
  simpa using h

def LaneInvNB (nb : Bool) (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      reachAvNB (bopM M_l) (uopM M_l) (!nb) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInvNB_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildNB (bopM p.1) (uopM p.1) (target &&& p.1) true (p.2 - 1) (avM_fn p.1))
    {nb : Bool} {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInvNB nb avM_fn lanes k pz ws)
    (htr : liveTraceNB (bopM M) (uopM M) target nb zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTraceNB_proj_submat hsub_l ht0_l ht1_l nb zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAvNB_buildNB hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (buildNB_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega

lemma laneInvNB_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nb : Bool} {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInvNB nb avM_fn lanes (k + 1) pz ws)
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
    LaneInvNB nb avM_fn lanes k pz' cws ∧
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
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAvNB (bopM M_l) (uopM M_l) (!nb) u' (avM_fn M_l) av' ∧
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
      · refine ⟨u + 1, av, reachAvNB_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAvNB_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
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

lemma laneInvNB_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInvNB true avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInvNB false avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAvNB (bopM M_l) (uopM M_l) true u' (avM_fn M_l) av' ∧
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
      · refine ⟨u + 1, av, reachAvNB_used_mono (reachAvNB_snoc_noop hr_av), ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAvNB_snoc_uop hr_av ha' hz', ?_, by omega⟩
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
      refine ⟨u, av, reachAvNB_used_mono hr_av, ?_, by omega⟩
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

lemma step_kidsLB {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildNB (bopM p.1) (uopM p.1) (target &&& p.1) true (p.2 - 1) (avM_fn p.1))
    {nb : Bool} {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInvNB nb avM_fn lanes (k + 3) pz ws)
    (hpor : livePorNB (bopM M) (uopM M) target nb ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsLB M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨nb, ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInvNB c.nb avM_fn lanes (k + 2) c.pz c.ws ∧
        livePorNB (bopM M) (uopM M) target c.nb c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePorNB_to_traceNB hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInvNB_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    rcases hpor with ⟨s', ⟨A, rest, ⟨a_tt, b_tt, hab_tt, rfl, hz⟩, hpor_c, hout, hs, rfl⟩, htl_por⟩ |
                     ⟨hnb, s', ⟨A, rest, ⟨a_tt, rfl, hz⟩, hpor_c, hout, hs, rfl⟩, htl_por⟩
    · have htl_tr := livePorNB_to_traceNB htl_por
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
      have htr_card := liveTrace_card (liveTraceNB_to_liveTrace htl_tr)
      rw [Finset.card_insert_of_notMem hzr] at htr_card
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
          · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ liveTraceNB_to_liveTrace htl_tr) hle' (hS rfl)
            simp [hd, m60]
        · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ liveTraceNB_to_liveTrace htl_tr) hle' (hT rfl)
          simp [h0, m60]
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
              LaneInvNB nb avM_fn lanes (k + 2) c.pz c.ws ∧
              livePorNB (bopM M) (uopM M) target nb c.ls zs' (c.ws.map W.tt).toFinset := by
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
        have hli := laneInvNB_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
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
                by_cases h1 : v = b.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h1⟩)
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
        have hstep_inv' : LaneInvNB nb avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInvNB_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
          have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
          have h31_all : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
            intro j hj
            have hrel : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
            have h32 := hge32 j hj
            have hzc1 : laneVal nw.c j ≤ 1 := ((WWF_c_bitLane hwf_nw).2 j hj).1
            omega
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcpz_eq <;> rw [hcpz_eq] at h32c
          · exact h32c
          · have hsb := laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
              have := h31_all j hj; have := (hbc_bl.2 j hj).1; omega)
            rw [hsb.2 l hl] at h32c; omega
          · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
              have := h31_all j hj; have := (hac_bl.2 j hj).1; omega)
            rw [hsa.2 l hl] at h32c; omega
          · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
              have := h31_all j hj; have := (hac_bl.2 j hj).1; omega)
            have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
              rw [hsa.2 j hj]; have := h31_all j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
            rw [hsab.2 l hl, hsa.2 l hl] at h32c; omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hmem_one : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ []) l1.reverse post) post isOr := by
          have hr_of : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r, List.append_assoc]
          rw [hr_of]
          unfold kidsBOne
          have htt_eq : (if isOr = true then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            rw [hz_eq]; cases isOr <;> rfl
          have hpor' : porOk ls a.tt b.tt z = true := hpor_b
          have hpz0_eq' : Nat.sub (Nat.add pz (Nat.land a.c b.c))
              (Nat.lor (if isOr = true then Nat.land a.a b.a else Nat.lor a.a b.a)
                (if isOr = true then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            simp only [pz0, nw, zc, za, zb]; cases isOr <;> rfl
          have hpz0_gd' : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          simp only [htt_eq, hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0_eq', hpz0_gd', hfr]
          have hnw_eq : (⟨z, if isOr = true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr = true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr = true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
                (Nat.xor (if isOr = true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
                  (if isOr = true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr = true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
                (if isOr = true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr = true then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr = true then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr = true then Nat.land a.a b.a else Nat.lor a.a b.a)
                (if isOr = true then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> rfl
          have hbz_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d = true then
                Nat.xor (if isOr = true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
                  (if isOr = true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else
                Nat.land (if isOr = true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
                  (Nat.xor (if isOr = true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
                    (if isOr = true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> cases isOr <;> rfl
          simp only [List.mem_append, hnw_eq, hbz_eq]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq <;> subst hcws_eq hcpz_eq
          · left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc
              (fun h => Bool.noConfusion h)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq]; rw [ncuts_cons, ncuts_cons] at hcut
              rw [lor_eq, Nat.or_assoc, Nat.or_comm (ncuts d r) (wsep d b)]; exact hcut
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq]; rw [ncuts_cons, ncuts_cons] at hcut
              rw [lor_eq, Nat.or_assoc, Nat.or_comm (ncuts d r) (wsep d a)]; exact hcut
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            cases isOr
            · exact Or.inl hmem_one
            · exact Or.inr hmem_one
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr hlt))
      unfold kidsLB; simp only [lenW_eq]
      cases hnb : nb
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hcut_m : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 :=
          fun _ _ hwfc hfc => ncuts0_of_mono hp hwfc (hfc ▸ (hnb ▸ htl_tr))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, zs'', hle'', hnc, hwfc, hinvc, hporc⟩ := go hws hs hz hpor_pair hcut_m
          exact ⟨⟨false, c.ls, c.pz, c.ws⟩, List.mem_map.mpr ⟨c, hc, rfl⟩, zs'', hle'', hnc, hwfc, hnb ▸ hinvc, hnb ▸ hporc⟩
        · obtain ⟨c, hc, zs'', hle'', hnc, hwfc, hinvc, hporc⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_m
          exact ⟨⟨false, c.ls, c.pz, c.ws⟩, List.mem_map.mpr ⟨c, hc, rfl⟩, zs'', hle'', hnc, hwfc, hnb ▸ hinvc, hnb ▸ hporc⟩
      · simp only [↓reduceIte]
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
            exact ncuts0_of_live hp hnc hwfc (hfc ▸ liveTraceNB_to_liveTrace htl_tr) hle' hclen
          obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, zs'', hle'', hnc, hwfc, hinvc, hporc⟩ := go hws hs hz hpor_pair hcut_child
            exact ⟨⟨true, c.ls, c.pz, c.ws⟩, List.mem_map.mpr ⟨c, hc, rfl⟩, zs'', hle'', hnc, hwfc, hnb ▸ hinvc, hnb ▸ hporc⟩
          · obtain ⟨c, hc, zs'', hle'', hnc, hwfc, hinvc, hporc⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
            exact ⟨⟨true, c.ls, c.pz, c.ws⟩, List.mem_map.mpr ⟨c, hc, rfl⟩, zs'', hle'', hnc, hwfc, hnb ▸ hinvc, hnb ▸ hporc⟩
        · exfalso
          have h0 := ncuts0_of_live hp hnd hwf (liveTraceNB_to_liveTrace htr) hle (Nat.beq_eq.mp htight)
          simp [h0] at hcut0
        · obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, zs'', hle'', hnc, hwfc, hinvc, hporc⟩ := go hws hs hz hpor_pair
              (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ liveTraceNB_to_liveTrace htl_tr))
            exact ⟨⟨true, c.ls, c.pz, c.ws⟩, List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩), zs'', hle'', hnc, hwfc, hnb ▸ hinvc, hnb ▸ hporc⟩
          · obtain ⟨c, hc, zs'', hle'', hnc, hwfc, hinvc, hporc⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
              (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ liveTraceNB_to_liveTrace htl_tr))
            exact ⟨⟨true, c.ls, c.pz, c.ws⟩, List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩), zs'', hle'', hnc, hwfc, hnb ▸ hinvc, hnb ▸ hporc⟩
    · subst hnb
      have htl_tr := livePorNB_to_traceNB htl_por
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
      have htr_card := liveTrace_card (liveTraceNB_to_liveTrace htl_tr)
      rw [Finset.card_insert_of_notMem hzr] at htr_card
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
      have hli := laneInvNB_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
      have hcpz_gd : cpz &&& gd = gd := laneInvNB_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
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
      have hcut0 : ncuts false cws = m60 := ncuts0_of_mono hp hwfc (hfc ▸ htl_tr)
      have hbase_cut0 : Nat.lor (Nat.lor 0 (ncuts false l0)) (ncuts false post) = ncuts false r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne0 M m60 gd (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts false l0)) r post := by
        unfold kidsUOne0
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts false l0)) (ncuts false post)) (Nat.land a.hi a.s1) = wsep false nw ||| ncuts false r := by
          rw [hbase_cut0, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep false nw ||| ncuts false r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut0
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte, List.mem_singleton]; rfl
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          have hcut_b : Nat.beq (Nat.lor (wsep false nw ||| ncuts false r) a.s0) m60 = true := by
            rw [Nat.beq_eq]; rw [ncuts_cons, ncuts_cons] at hcut0; simp only [wsep] at hcut0
            change (nw.s0 ||| ncuts false r) ||| a.s0 = m60
            rw [Nat.or_assoc, Nat.or_comm (ncuts false r) a.s0]; exact hcut0
          simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte, List.mem_singleton]; rfl
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU0 M m60 gd (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU0 M m60 gd (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU0_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsLB; simp only [lenW_eq, ↓reduceIte]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨false, z, cpz, cws⟩, List.mem_append_right _ (List.mem_map.mpr ⟨⟨z, cpz, cws⟩, hmem_un, rfl⟩),
        zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩

theorem noptNB_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildNB (bopM p.1) (uopM p.1) (target &&& p.1) true (p.2 - 1) (avM_fn p.1)) :
    ∀ (k : ℕ) (nb : Bool) (ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInvNB nb avM_fn lanes k pz ws →
      livePorNB (bopM M) (uopM M) target nb ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptNB M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) nb k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro nb ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    cases nb <;> simp [noptNB, noptPair, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro nb ls pz zs ws hnd _ _ hpor hle
      cases nb
      · exact reach1W0_complete hnd (livePorNB_to_traceNB hpor) hle
      · exact reach1W_complete hnd (liveTraceNB_to_liveTrace (livePorNB_to_traceNB hpor)) hle
    | succ k =>
      cases k with
      | zero =>
        intro nb ls pz zs ws hnd hwf _ hpor hle
        cases nb
        · exact reach2W0_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePorNB_to_traceNB hpor) hle
        · exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (liveTraceNB_to_liveTrace (livePorNB_to_traceNB hpor)) hle
      | succ k =>
        intro nb ls pz zs ws hnd hwf hinv hpor hle
        have hst := stepNB_eq M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ⟨nb, ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsLB hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.nb c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

end NB1Kernel
section CircP

def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 8647333406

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

def gstep (w : List Bool) (g : Gate) : List Bool :=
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
    (gstep w g).getD i false = w.getD i false := by
  simp only [gstep, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (gstep w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [gstep, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => gstep w g)).getD r [] = if r < W.length then gstep (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => gstep w g)) i = beh W i := by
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
    beh (W.map (fun w => gstep w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => gstep w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl gstep w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => gstep w g)) = _; rw [ih, List.map_map]; rfl

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (8647333406 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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

def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def maskList : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: maskList xs (am / 2) else maskList xs (am / 2)

def inpA (am : ℕ) : List ℕ := maskList INP_ALL am

theorem avMA_mono {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA M A ⊆ avMA M A' := by
  intro x hx
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
  exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩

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

theorem filter_reqIn_nil (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => reqIn M [] l && p l) = L.filter p := by
  have h : (fun l => reqIn M [] l && p l) = p := by
    funext l; simp [reqIn]
  rw [h]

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

theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl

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

section CircPNB

def isNotGate (g : Gate) : Bool :=
  match g.op with
  | .not => true
  | _ => false

theorem notCount_eq_isNotGate (C : Circuit) :
    PEqualNP.NotBracket.notCount C = (C.gates.filter isNotGate).length := by
  unfold PEqualNP.NotBracket.notCount
  congr 1
  apply List.filter_congr
  intro g _
  rcases g with ⟨op, ins⟩
  cases op <;> rfl

theorem gate_stepM_nb {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (g.op = GateOp.not ∧ ∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => gstep w g)) L = z := by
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

theorem to_buildNB (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (nb : Bool) (L : ℕ) (W : List (List Bool)) (av : Finset ℕ),
      (gs.filter isNotGate).length ≤ (if nb then 1 else 0) →
      (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      buildNB (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL nb gs.length av := by
  induction gs with
  | nil =>
    intro nb L W av _ _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro nb L W av hnot hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM_nb hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => gstep w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [gstep, hl w0 hw0]
    have hN' : (W.map (fun w => gstep w g)).length = NM := by simp [hN]
    have hnot_tail : (gs.filter isNotGate).length ≤ (if nb then 1 else 0) := by
      have hfc : ((g :: gs).filter isNotGate).length =
          (if isNotGate g then 1 else 0) + (gs.filter isNotGate).length := by
        cases h : isNotGate g <;> simp [h, Nat.add_comm]
      omega
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨hgnot, a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => gstep w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) nb (L + 1) _ av hnot_tail hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => gstep w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) nb (L + 1) _ (insert z av) hnot_tail hl' hN' hinv' o ho⟩)
    · have hfc : ((g :: gs).filter isNotGate).length = 1 + (gs.filter isNotGate).length := by
        have hng : isNotGate g = true := by simp [isNotGate, hgnot]
        simp [hng, Nat.add_comm]
      have hnb_true : nb = true := by
        cases nb
        · simp only [Bool.false_eq_true, ↓reduceIte] at hnot; omega
        · rfl
      subst hnb_true
      have hnot0 : (gs.filter isNotGate).length ≤ 0 := by
        simp only [↓reduceIte] at hnot; omega
      have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => gstep w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨rfl, a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) false (L + 1) _ (insert z av) hnot0 hl' hN' hinv' o ho⟩)

theorem permGateWord_buildNB (xs : List (Nat × Nat)) (m g : Nat) (nb : Bool) (k : Nat) (s : Finset Nat) :
    buildNB (bopM m) (uopM m) g nb k s →
    buildNB (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) nb k (s.image (permGateWord xs)) := by
  let f := permGateWord xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : Nat} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)), fun eq => hn.2 (fi eq)⟩
  induction k generalizing nb s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a, ha, b, hb, ne, z, hz, next⟩ | ⟨hnb, a, ha, z, hz, next⟩)
    · exact Or.inl (ih nb s skip)
    · obtain ⟨member, pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_, proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih nb _ next
    · obtain ⟨member, pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨hnb, f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_, proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih false _ next

def SubRefuteNB (M : ℕ) (k : ℕ) : Prop :=
  ¬ buildNB (bopM M) (uopM M) (TARGET_FULL &&& M) true k (avM M)

def SubRefuteFromNB (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ buildNB (bopM M) (uopM M) (TARGET_FULL &&& M) true k (avMA M A)

theorem subRefuteNB_of_all {M k : ℕ} (h : SubRefuteFromNB M INP_ALL k) : SubRefuteNB M k := h

theorem subRefuteFromNB_mono' {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
    (h' : SubRefuteFromNB M A' k) : SubRefuteFromNB M A k :=
  fun hb => h' (buildNB_subset hb (avMA_mono h))

theorem subRefuteFromNB_mono {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (h' : SubRefuteFromNB M A' k) : SubRefuteFromNB M A k :=
  subRefuteFromNB_mono' (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'

theorem subRefuteFromNB_of_full (am : ℕ) {M k : ℕ} (h : SubRefuteNB M k) : SubRefuteFromNB M (inpA am) k :=
  subRefuteFromNB_mono' (maskList_sub INP_ALL am) h

def RootFreeNB (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePorNB (bopM M) (uopM M) (TARGET_FULL &&& M) true 0 zs S

theorem subRefuteFromNB_of_rootFreeNB {M K : ℕ} {A : List ℕ} (h : RootFreeNB M A K []) :
    SubRefuteFromNB M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_porNB hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor

theorem rootFreeNB_split (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
    (hA : A.all (fun a => a == w || A'.contains a) = true)
    (h1 : RootFreeNB M A' K req) (h2 : RootFreeNB M A K (w :: req)) : RootFreeNB M A K req := by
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

theorem prove_rootFreeNB {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFromNB p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨true, 0, Nat.sub binit (sumC l), l⟩ : StB))).all
      (fun s => !noptNB M target ngoal m60 guard s.nb K s.ls s.pz s.ws) = true) :
    RootFreeNB M A K req := by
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
      1 ≤ p.2 ∧ ¬ buildNB (bopM p.1) (uopM p.1) (target &&& p.1) true (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 13 + K := by
    intro p hp; have hc := hL_chk p hp; exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup :=
    hnd_inpw.sublist (List.Sublist.map W.tt List.filter_sublist)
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
  have hpor' : livePorNB (bopM M) (uopM M) target true 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePorNB_to_traceNB hpor'
  have htr_u := liveTraceNB_to_liveTrace htr'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr_u
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInvNB true (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact laneInvNB_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr_u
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
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr_u
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr_u hzs_le h
      · rfl
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptNB_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K true 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨true, 0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptNB M target ngoal m60 guard true K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

theorem prove_submatASNB {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFromNB p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨true, 0, Nat.sub binit (sumC l), l⟩ : StB))).all
      (fun s => !noptNB M target ngoal m60 guard s.nb K s.ls s.pz s.ws) = true) :
    SubRefuteFromNB M A K := by
  refine subRefuteFromNB_of_rootFreeNB (prove_rootFreeNB (req := []) (checkNodeA_mk hchk) hL ?_)
  rw [filter_reqIn_nil]; exact hRoots

theorem prove_rootFreeSNB {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFromNB p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨true, 0, Nat.sub binit (sumC l), l⟩ : StB))).all
      (fun s => !noptNB M target ngoal m60 guard s.nb K s.ls s.pz s.ws) = true) :
    RootFreeNB M A K req :=
  prove_rootFreeNB (checkNodeA_mk hchk) hL hRoots

def pickBits : List W → ℕ → List W
  | [], _ => []
  | w :: ws, m => if m % 2 == 1 then w :: pickBits ws (m / 2) else pickBits ws (m / 2)

theorem all_of_eq {α : Type} {l1 l2 : List α} {p : α → Bool}
    (heq : l1 = l2) (h : l2.all p = true) : l1.all p = true := heq ▸ h

def sublistsReq (M : ℕ) (req : List ℕ) : List W → List (List W)
  | [] => [[]]
  | w :: ws =>
    let rest := sublistsReq M req ws
    if req.any (fun r => Nat.land r M == w.tt) then
      rest.map (w :: ·)
    else
      rest ++ rest.map (w :: ·)

theorem mem_sublistsReq_aux {M : ℕ} {req : List ℕ} {I l : List W}
    (hsub : List.Sublist l I) (hnd : (I.map W.tt).Nodup)
    (hreq : ∀ r ∈ req, Nat.land r M ∈ I.map W.tt → Nat.land r M ∈ l.map W.tt) :
    l ∈ sublistsReq M req I := by
  induction hsub with
  | slnil => simp [sublistsReq]
  | @cons l ws w hsub' ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hfalse : req.any (fun r => Nat.land r M == w.tt) = false := by
      rw [List.any_eq_false]
      intro r hr hbeq
      have heq : Nat.land r M = w.tt := beq_iff_eq.mp hbeq
      have hmem : w.tt ∈ l.map W.tt := heq ▸ hreq r hr (by rw [heq]; exact List.mem_cons_self)
      exact hnd.1 ((hsub'.map W.tt).subset hmem)
    simp only [sublistsReq, hfalse, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_append_left _ (ih hnd.2 (fun r hr hws => hreq r hr (List.mem_cons_of_mem _ hws)))
  | @cons_cons l ws w hsub' ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hih : l ∈ sublistsReq M req ws := ih hnd.2 (fun r hr hws => by
      have hne : Nat.land r M ≠ w.tt := fun h => hnd.1 (h ▸ hws)
      have hmem := hreq r hr (List.mem_cons_of_mem _ hws)
      simp only [List.map_cons, List.mem_cons] at hmem
      exact hmem.resolve_left hne)
    simp only [sublistsReq]
    split
    · exact List.mem_map_of_mem hih
    · exact List.mem_append_right _ (List.mem_map_of_mem hih)

theorem prove_rootFreeSRNB {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFromNB p.1 A (p.2 - 1))
    (hRoots : (((sublistsReq M req (mkInpwA M target lanes A)).filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨true, 0, Nat.sub binit (sumC l), l⟩ : StB))).all
      (fun s => !noptNB M target ngoal m60 guard s.nb K s.ls s.pz s.ws) = true) :
    RootFreeNB M A K req := by
  have hchkA := checkNodeA_mk (A := A) hchk
  apply prove_rootFreeNB hchkA hL
  rw [List.all_eq_true]
  intro s hs
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
  rw [List.mem_filter, List.mem_sublists, Bool.and_eq_true] at hl
  obtain ⟨hsub, hreq, hok⟩ := hl
  have hnd : ((mkInpwA M target lanes A).map W.tt).Nodup := by
    unfold checkNodeA at hchkA
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchkA
    exact hchkA.1.1.1.2
  have hreq' : ∀ r ∈ req, Nat.land r M ∈ (mkInpwA M target lanes A).map W.tt → Nat.land r M ∈ l.map W.tt := by
    simp only [reqIn, List.all_eq_true, List.contains_iff_mem] at hreq
    exact fun r hr _ => hreq r hr
  have hmem : l ∈ sublistsReq M req (mkInpwA M target lanes A) := mem_sublistsReq_aux hsub hnd hreq'
  rw [List.all_eq_true] at hRoots
  exact hRoots _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hmem, (Bool.and_eq_true _ _).mpr ⟨hreq, hok⟩⟩))

theorem prove_submatSRNB {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFromNB p.1 A (p.2 - 1))
    (hRoots : (((sublistsReq M [] (mkInpwA M target lanes A)).filter
      (okRoot m60 guard binit K)).map
      (fun l => (⟨true, 0, Nat.sub binit (sumC l), l⟩ : StB))).all
      (fun s => !noptNB M target ngoal m60 guard s.nb K s.ls s.pz s.ws) = true) :
    SubRefuteFromNB M A K := by
  refine subRefuteFromNB_of_rootFreeNB (prove_rootFreeSRNB (req := []) hchk hL ?_)
  simpa [reqIn] using hRoots

theorem prove_rootFreeExactNB {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFromNB p.1 A (p.2 - 1))
    (hOne : (let inpw := mkInpwA M target lanes A
             if okRoot m60 guard binit K inpw then
               !noptNB M target ngoal m60 guard true K 0 (Nat.sub binit (sumC inpw)) inpw
             else true) = true) :
    RootFreeNB M A K A := by
  have hchkA := checkNodeA_mk (A := A) hchk
  apply prove_rootFreeNB hchkA hL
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

theorem prove_rootFreeExactStep1NB {M target ngoal m60 guard binit k : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit (k + 3) lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFromNB p.1 A (p.2 - 1))
    (h1 : !isGoalW target (mkInpwA M target lanes A) = true)
    (h2 : (kidsLB M m60 guard (k + 2) ⟨true, 0, Nat.sub binit (sumC (mkInpwA M target lanes A)), mkInpwA M target lanes A⟩).all
      (fun s => !noptNB M target ngoal m60 guard s.nb (k + 2) s.ls s.pz s.ws) = true) :
    RootFreeNB M A (k + 3) A := by
  apply prove_rootFreeExactNB hchk hL
  dsimp only
  split_ifs
  · exact noptNB_step1 M target ngoal m60 guard k _ h1 h2
  · rfl

theorem transportANB (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : permGateWord xs M = M')
    (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMA M A).image (permGateWord xs) = avMA M' A')
    (h : SubRefuteFromNB M' A' k) : SubRefuteFromNB M A k := by
  intro hb
  have hb' := permGateWord_buildNB xs M (TARGET_FULL &&& M) true k (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'

theorem transportAFastNB (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hchk : checkTransportA xs M M' A A' = true)
    (h : SubRefuteFromNB M' A' k) : SubRefuteFromNB M A k := by
  unfold checkTransportA at hchk
  simp only [Bool.and_eq_true, Nat.beq_eq, land_eq, List.all_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨hM, hT⟩, h12, h21⟩ := hchk
  apply transportANB xs hM hT ?_ h
  ext y
  simp only [Finset.mem_image, ← mem_avList_iff_mem_avMA]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact h12 _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (h21 y hy)
    exact ⟨x, hx, rfl⟩

theorem coverByRootsNB {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFromNB p.1 A (p.2 - 1))
    (hRoots : ∀ l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K → ¬ livePorNB (bopM M) (uopM M) target true 0 zs (l.map W.tt).toFinset) :
    RootFreeNB M A K req := by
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
      1 ≤ p.2 ∧ ¬ buildNB (bopM p.1) (uopM p.1) (target &&& p.1) true (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 13 + K := by
    intro p hp; have hc := hL_chk p hp; exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := hnd_inpw.sublist (List.Sublist.map W.tt List.filter_sublist)
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw => checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : livePorNB (bopM M) (uopM M) target true 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePorNB_to_traceNB hpor'
  have htr_u := liveTraceNB_to_liveTrace htr'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr_u
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInvNB true (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact laneInvNB_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr_u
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
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr_u
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr_u hzs_le h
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

end CircPNB

abbrev m0 {a b c d e f g h : Bool} (p : (((a && b) && (c && d)) && ((e && f) && (g && h))) = true) := boolAndL (boolAnd40 p)
abbrev m1 {a b c d e f g h : Bool} (p : (((a && b) && (c && d)) && ((e && f) && (g && h))) = true) := boolAndR (boolAnd40 p)
abbrev m2 {a b c d e f g h : Bool} (p : (((a && b) && (c && d)) && ((e && f) && (g && h))) = true) := boolAndL (boolAnd41 p)
abbrev m3 {a b c d e f g h : Bool} (p : (((a && b) && (c && d)) && ((e && f) && (g && h))) = true) := boolAndR (boolAnd41 p)
abbrev m4 {a b c d e f g h : Bool} (p : (((a && b) && (c && d)) && ((e && f) && (g && h))) = true) := boolAndL (boolAnd42 p)
abbrev m5 {a b c d e f g h : Bool} (p : (((a && b) && (c && d)) && ((e && f) && (g && h))) = true) := boolAndR (boolAnd42 p)
abbrev m6 {a b c d e f g h : Bool} (p : (((a && b) && (c && d)) && ((e && f) && (g && h))) = true) := boolAndL (boolAnd43 p)
abbrev m7 {a b c d e f g h : Bool} (p : (((a && b) && (c && d)) && ((e && f) && (g && h))) = true) := boolAndR (boolAnd43 p)
abbrev sF (am : ℕ) {M k : ℕ} (h : SubRefuteFromNB M INP_ALL k) := subRefuteFromNB_of_full am (subRefuteNB_of_all h)
abbrev cN := checkNodeS
abbrev cT := checkTransportA
abbrev iA := inpA
abbrev M60_96 : ℕ := 2 ^ 96 - 1
abbrev M60_99 : ℕ := 2 ^ 99 - 1
abbrev M60_156 : ℕ := 2 ^ 156 - 1
abbrev M60_323 : ℕ := 2 ^ 323 - 1
abbrev okM (gd bi : ℕ) (w : List W) : Bool := if okRoot M60_323 gd bi 13 w then !noptNB 68719476735 8647333406 60072143329 M60_323 gd true 13 0 (Nat.sub bi (sumC w)) w else true
abbrev L0 : List (ℕ × ℕ) := []
abbrev I0 : List W := mkInpwA 10907811840 8626110464 L0 INP_ALL
abbrev f0 (k : ℕ) (s : StB) : Bool := !noptNB 10907811840 8626110464 2281701376 0xff 0 s.nb k s.ls s.pz s.ws
abbrev r0 : List StB := ((sublistsReq 10907811840 [] I0).filter (okRoot 0xff 0 0 3)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev L6 : List (ℕ × ℕ) := []
abbrev I6 : List W := mkInpwA 11995709440 8640266240 L6 INP_ALL
abbrev f6 (k : ℕ) (s : StB) : Bool := !noptNB 11995709440 8640266240 3355443200 0x1ff 0 s.nb k s.ls s.pz s.ws
abbrev r6 : List StB := ((sublistsReq 11995709440 [] I6).filter (okRoot 0x1ff 0 0 3)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev L8 : List (ℕ × ℕ) := [(13312000,4)]
abbrev I8 : List W := mkInpwA 53700403200 4915200 L8 INP_ALL
abbrev f8 (k : ℕ) (s : StB) : Bool := !noptNB 53700403200 4915200 53695488000 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev r8 : List StB := ((sublistsReq 53700403200 [] I8).filter (okRoot 0xfffff 32 32 4)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L10 : List (ℕ × ℕ) := []
abbrev I10 : List W := mkInpwA 61083746304 8596226048 L10 INP_ALL
abbrev f10 (k : ℕ) (s : StB) : Bool := !noptNB 61083746304 8596226048 52487520256 0x3ffff 0 s.nb k s.ls s.pz s.ws
abbrev r10 : List StB := ((sublistsReq 61083746304 [] I10).filter (okRoot 0x3ffff 0 0 3)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev L12 : List (ℕ × ℕ) := [(187432960,4)]
abbrev I12 : List W := mkInpwA 11998593024 8642887680 L12 INP_ALL
abbrev f12 (k : ℕ) (s : StB) : Bool := !noptNB 11998593024 8642887680 3355705344 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev r12 : List StB := ((sublistsReq 11998593024 [] I12).filter (okRoot 0xfffff 32 33 5)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L19 : List (ℕ × ℕ) := [(5058560,4)]
abbrev I19 : List W := mkInpwA 323825664 55119872 L19 INP_ALL
abbrev f19 (k : ℕ) (s : StB) : Bool := !noptNB 323825664 55119872 268705792 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev r19 : List StB := ((sublistsReq 323825664 [] I19).filter (okRoot 0x3ffff 32 33 5)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L21 : List (ℕ × ℕ) := [(704815104,4)]
abbrev I21 : List W := mkInpwA 45801971712 8623652864 L21 INP_ALL
abbrev f21 (k : ℕ) (s : StB) : Bool := !noptNB 45801971712 8623652864 37178318848 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev r21 : List StB := ((sublistsReq 45801971712 [] I21).filter (okRoot 0xfffff 32 33 5)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L30 : List (ℕ × ℕ) := [(852172800,6)]
abbrev I30 : List W := mkInpwA 54539264000 38469632 L30 INP_ALL
abbrev f30 (k : ℕ) (s : StB) : Bool := !noptNB 54539264000 38469632 54500794368 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r30 : List StB := ((sublistsReq 54539264000 [] I30).filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L34 : List (ℕ × ℕ) := [(323825664,6)]
abbrev I34 : List W := mkInpwA 20724920320 55119872 L34 INP_ALL
abbrev f34 (k : ℕ) (s : StB) : Bool := !noptNB 20724920320 55119872 20669800448 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r34 : List StB := ((sublistsReq 20724920320 [] I34).filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L36 : List (ℕ × ℕ) := [(28353601536,6)]
abbrev I36 : List W := mkInpwA 28360417280 8630403072 L36 INP_ALL
abbrev f36 (k : ℕ) (s : StB) : Bool := !noptNB 28360417280 8630403072 19730014208 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r36 : List StB := ((sublistsReq 28360417280 [] I36).filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L39 : List (ℕ × ℕ) := [(11995754496,6)]
abbrev I39 : List W := mkInpwA 46892494848 8640434176 L39 INP_ALL
abbrev f39 (k : ℕ) (s : StB) : Bool := !noptNB 46892494848 8640434176 38252060672 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r39 : List StB := ((sublistsReq 46892494848 [] I39).filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L44 : List (ℕ × ℕ) := [(187433664,6)]
abbrev I44 : List W := mkInpwA 460064448 57148928 L44 INP_ALL
abbrev f44 (k : ℕ) (s : StB) : Bool := !noptNB 460064448 57148928 402915520 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r44 : List StB := ((sublistsReq 460064448 [] I44).filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L45 : List (ℕ × ℕ) := [(27262977600,6)]
abbrev I45 : List W := mkInpwA 29444015808 8640267776 L45 INP_ALL
abbrev f45 (k : ℕ) (s : StB) : Bool := !noptNB 29444015808 8640267776 20803748032 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r45 : List StB := ((sublistsReq 29444015808 [] I45).filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L46 : List (ℕ × ℕ) := [(29444124672,7),(29451091968,7),(20724920320,7),(27269632000,7),(28360417280,7),(187478016,6)]
abbrev I46 : List W := mkInpwA 29451202560 8647184384 L46 INP_ALL
abbrev f46 (k : ℕ) (s : StB) : Bool := !noptNB 29451202560 8647184384 20804018176 0x7fffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev r46 : List StB := ((sublistsReq 29451202560 [] I46).filter (okRoot 0x7fffffffffffffff 34905131040 37069658209 8)).map (fun l => ⟨true, 0, Nat.sub 37069658209 (sumC l), l⟩)
abbrev L50 : List (ℕ × ℕ) := [(460064448,7),(29444015808,7),(29451091968,7),(20724843712,7),(28360312448,7),(187433664,6),(27262977600,6),(11998593024,6)]
abbrev I50 : List W := mkInpwA 29451093696 8647083520 L50 INP_ALL
abbrev f50 (k : ℕ) (s : StB) : Bool := !noptNB 29451093696 8647083520 20804010176 0xffffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev r50 : List StB := ((sublistsReq 29451093696 [] I50).filter (okRoot 0xffffffffffffffff 142971416741920 151907113244769 8)).map (fun l => ⟨true, 0, Nat.sub 151907113244769 (sumC l), l⟩)
abbrev L53 : List (ℕ × ℕ) := []
abbrev I53 : List W := mkInpwA 85196805 16777220 L53 (iA 4094)
abbrev f53 (k : ℕ) (s : StB) : Bool := !noptNB 85196805 16777220 68419585 0xff 0 s.nb k s.ls s.pz s.ws
abbrev r53 : List StB := ((sublistsReq 85196805 [] I53).filter (okRoot 0xff 0 0 4)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev L55 : List (ℕ × ℕ) := []
abbrev I55 : List W := mkInpwA 184549387 50331658 L55 (iA 4094)
abbrev f55 (k : ℕ) (s : StB) : Bool := !noptNB 184549387 50331658 134217729 0xff 0 s.nb k s.ls s.pz s.ws
abbrev r55 : List StB := ((sublistsReq 184549387 [] I55).filter (okRoot 0xff 0 0 4)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev L58 : List (ℕ × ℕ) := []
abbrev I58 : List W := mkInpwA 151031817 16814088 L58 (iA 4094)
abbrev f58 (k : ℕ) (s : StB) : Bool := !noptNB 151031817 16814088 134217729 0xff 0 s.nb k s.ls s.pz s.ws
abbrev r58 : List StB := ((sublistsReq 151031817 [] I58).filter (okRoot 0xff 0 0 4)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev L59 : List (ℕ × ℕ) := [(167772810,4)]
abbrev I59 : List W := mkInpwA 234881934 33554958 L59 (iA 4094)
abbrev f59 (k : ℕ) (s : StB) : Bool := !noptNB 234881934 33554958 201326976 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev r59 : List StB := ((sublistsReq 234881934 [] I59).filter (okRoot 0xfffff 32 33 5)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L60 : List (ℕ × ℕ) := [(234881934,6)]
abbrev I60 : List W := mkInpwA 234939278 33604110 L60 (iA 4094)
abbrev f60 (k : ℕ) (s : StB) : Bool := !noptNB 234939278 33604110 201335168 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r60 : List StB := ((sublistsReq 234939278 [] I60).filter (okRoot 0x7ffffffff 32 33 7)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L61 : List (ℕ × ℕ) := [(117440967,5)]
abbrev I61 : List W := mkInpwA 119275975 50855942 L61 (iA 4093)
abbrev f61 (k : ℕ) (s : StB) : Bool := !noptNB 119275975 50855942 68420033 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r61 : List StB := ((sublistsReq 119275975 [] I61).filter (okRoot 0x7ffffffff 32 33 6)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L62 : List (ℕ × ℕ) := [(184595136,6)]
abbrev I62 : List W := mkInpwA 187478720 52990464 L62 (iA 4093)
abbrev f62 (k : ℕ) (s : StB) : Bool := !noptNB 187478720 52990464 134488256 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r62 : List StB := ((sublistsReq 187478720 [] I62).filter (okRoot 0x7ffffffff 32 33 7)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L64 : List (ℕ × ℕ) := [(251659215,7)]
abbrev I64 : List W := mkInpwA 255591375 52953614 L64 (iA 4093)
abbrev f64 (k : ℕ) (s : StB) : Bool := !noptNB 255591375 52953614 202637761 0xffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r64 : List StB := ((sublistsReq 255591375 [] I64).filter (okRoot 0xffffffffffffffff 32 33 8)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L69 : List (ℕ × ℕ) := [(3727360,5)]
abbrev I69 : List W := mkInpwA 238608384 36225024 L69 (iA 4091)
abbrev f69 (k : ℕ) (s : StB) : Bool := !noptNB 238608384 36225024 202383360 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev r69 : List StB := ((sublistsReq 238608384 [] I69).filter (okRoot 0xfffff 32 33 6)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L72 : List (ℕ × ℕ) := [(1863687,7),(119304192,7)]
abbrev I72 : List W := mkInpwA 119304199 50876422 L72 (iA 4091)
abbrev f72 (k : ℕ) (s : StB) : Bool := !noptNB 119304199 50876422 68427777 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev r72 : List StB := ((sublistsReq 119304199 [] I72).filter (okRoot 0x7ffffffff 2080 2145 8)).map (fun l => ⟨true, 0, Nat.sub 2145 (sumC l), l⟩)
abbrev L73 : List (ℕ × ℕ) := [(119304192,7),(238608384,7),(2928640,5),(117469184,5)]
abbrev I73 : List W := mkInpwA 255651840 53006336 L73 (iA 4091)
abbrev f73 (k : ℕ) (s : StB) : Bool := !noptNB 255651840 53006336 202645504 0x7ffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev r73 : List StB := ((sublistsReq 255651840 [] I73).filter (okRoot 0x7ffffffff 8521760 9320545 8)).map (fun l => ⟨true, 0, Nat.sub 9320545 (sumC l), l⟩)
abbrev L79 : List (ℕ × ℕ) := [(100688256,5)]
abbrev I79 : List W := mkInpwA 234939264 33604096 L79 (iA 4079)
abbrev f79 (k : ℕ) (s : StB) : Bool := !noptNB 234939264 33604096 201335168 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev r79 : List StB := ((sublistsReq 234939264 [] I79).filter (okRoot 0xfffff 32 33 6)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L81 : List (ℕ × ℕ) := [(184595136,7)]
abbrev I81 : List W := mkInpwA 251720640 50385408 L81 (iA 4079)
abbrev f81 (k : ℕ) (s : StB) : Bool := !noptNB 251720640 50385408 201335232 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r81 : List StB := ((sublistsReq 251720640 [] I81).filter (okRoot 0xfffffffff 32 32 7)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L82 : List (ℕ × ℕ) := [(221511693,7)]
abbrev I82 : List W := mkInpwA 255590415 52953102 L82 (iA 4079)
abbrev f82 (k : ℕ) (s : StB) : Bool := !noptNB 255590415 52953102 202637313 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r82 : List StB := ((sublistsReq 255590415 [] I82).filter (okRoot 0x7ffffffff 32 32 7)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L83 : List (ℕ × ℕ) := [(187433664,7)]
abbrev I83 : List W := mkInpwA 255591360 52953600 L83 (iA 4079)
abbrev f83 (k : ℕ) (s : StB) : Bool := !noptNB 255591360 52953600 202637760 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r83 : List StB := ((sublistsReq 255591360 [] I83).filter (okRoot 0x7ffffffff 32 32 7)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L88 : List (ℕ × ℕ) := [(218157901,8),(218104653,7),(50343939,5),(151032384,5)]
abbrev I88 : List W := mkInpwA 251720655 50385422 L88 (iA 4031)
abbrev f88 (k : ℕ) (s : StB) : Bool := !noptNB 251720655 50385422 201335233 0x7fffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev r88 : List StB := ((sublistsReq 251720655 [] I88).filter (okRoot 0x7fffffffffffffff 8521760 9586849 9)).map (fun l => ⟨true, 0, Nat.sub 9586849 (sumC l), l⟩)
abbrev q88 : List StB := [126,125,123,119,127].map (fun m => let l := pickBits I88 m; ⟨true, 0, Nat.sub 9586849 (sumC l), l⟩)
abbrev L94 : List (ℕ × ℕ) := [(119304199,9),(1864135,8),(119304640,8)]
abbrev I94 : List W := mkInpwA 119304647 50876422 L94 (iA 3967)
abbrev f94 (k : ℕ) (s : StB) : Bool := !noptNB 119304647 50876422 68428225 0xffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev r94 : List StB := ((sublistsReq 119304647 [] I94).filter (okRoot 0xffffffffffffff 133152 137312 9)).map (fun l => ⟨true, 0, Nat.sub 137312 (sumC l), l⟩)
abbrev q94 : List StB := [125].map (fun m => let l := pickBits I94 m; ⟨true, 0, Nat.sub 137312 (sumC l), l⟩)
abbrev K94 : List StB := q94.flatMap (kidsLB 119304647 0xffffffffffffff 133152 8)
abbrev L102 : List (ℕ × ℕ) := [(184595147,9)]
abbrev I102 : List W := mkInpwA 251720655 50385422 L102 (iA 3583)
abbrev f102 (k : ℕ) (s : StB) : Bool := !noptNB 251720655 50385422 201335233 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r102 : List StB := ((sublistsReq 251720655 [] I102).filter (okRoot 0x7fffffffffffffff 32 32 9)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev LS103_0 : List (ℕ × ℕ) := [(184595147,9)]
abbrev IS103_0 : List W := mkInpwA 251720655 50385422 LS103_0 (iA 3581)
abbrev fS103_0 (k : ℕ) (s : StB) : Bool := !noptNB 251720655 50385422 201335233 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev rS103_0 : List StB := ((sublistsReq 251720655 [] IS103_0).filter (fun l => reqIn 251720655 [] l && okRoot 0x7fffffffffffffff 32 32 9 l)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev LS103_1 : List (ℕ × ℕ) := []
abbrev IS103_1 : List W := mkInpwA 251720655 50385422 LS103_1 (iA 4092)
abbrev fS103_1 (k : ℕ) (s : StB) : Bool := !noptNB 251720655 50385422 201335233 0x7fffffffffffffff 0 s.nb k s.ls s.pz s.ws
abbrev rS103_1 : List StB := ((sublistsReq 251720655 [8726282760] IS103_1).filter (fun l => reqIn 251720655 [8726282760] l && okRoot 0x7fffffffffffffff 0 0 9 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS103_2 : List (ℕ × ℕ) := [(184595147,8),(218104653,6),(234939264,6),(117469639,7),(251720640,7),(184550091,6)]
abbrev IS103_2 : List W := mkInpwA 251720655 50385422 LS103_2 (iA 4093)
abbrev fS103_2 (k : ℕ) (s : StB) : Bool := !noptNB 251720655 50385422 201335233 0x7fffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev rS103_2 : List StB := ((sublistsReq 251720655 [63,8726282760] IS103_2).filter (fun l => reqIn 251720655 [63,8726282760] l && okRoot 0x7fffffffffffffff 34905131040 38160447713 9 l)).map (fun l => ⟨true, 0, Nat.sub 38160447713 (sumC l), l⟩)
abbrev qS103_2 : List StB := [119,111,95,127].map (fun m => let l := pickBits IS103_2 m; ⟨true, 0, Nat.sub 38160447713 (sumC l), l⟩)
abbrev KS103_2 : List StB := qS103_2.flatMap (kidsLB 251720655 0x7fffffffffffffff 34905131040 8)
abbrev L116 : List (ℕ × ℕ) := [(184595136,7)]
abbrev I116 : List W := mkInpwA 453097152 50435584 L116 (iA 4079)
abbrev f116 (k : ℕ) (s : StB) : Bool := !noptNB 453097152 50435584 402661568 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r116 : List StB := ((sublistsReq 453097152 [] I116).filter (okRoot 0x7ffffffff 32 32 7)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L117 : List (ℕ × ℕ) := [(27262977600,7)]
abbrev I117 : List W := mkInpwA 29444015808 8640267776 L117 (iA 4079)
abbrev f117 (k : ℕ) (s : StB) : Bool := !noptNB 29444015808 8640267776 20803748032 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r117 : List StB := ((sublistsReq 29444015808 [] I117).filter (okRoot 0x7ffffffff 32 32 7)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L118 : List (ℕ × ℕ) := [(453097152,8),(29444015808,8),(29444124672,8),(184595136,7),(27262977600,7)]
abbrev I118 : List W := mkInpwA 29444126400 8640370176 L118 (iA 4079)
abbrev f118 (k : ℕ) (s : StB) : Bool := !noptNB 29444126400 8640370176 20803756224 0xffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev r118 : List StB := ((sublistsReq 29444126400 [] I118).filter (okRoot 0xffffffffffffffff 545392672 579475553 9)).map (fun l => ⟨true, 0, Nat.sub 579475553 (sumC l), l⟩)
abbrev L119 : List (ℕ × ℕ) := [(28353496704,7),(369190272,7),(15267323904,7)]
abbrev I119 : List W := mkInpwA 32715696000 8623605248 L119 (iA 4079)
abbrev f119 (k : ℕ) (s : StB) : Bool := !noptNB 32715696000 8623605248 24092090752 0x7fffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev r119 : List StB := ((sublistsReq 32715696000 [] I119).filter (okRoot 0x7fffffffffffffff 133152 141474 9)).map (fun l => ⟨true, 0, Nat.sub 141474 (sumC l), l⟩)
abbrev L121 : List (ℕ × ℕ) := [(29444126400,10),(32715696000,10)]
abbrev I121 : List W := mkInpwA 33806219200 8640386560 L121 (iA 4079)
abbrev f121 (k : ℕ) (s : StB) : Bool := !noptNB 33806219200 8640386560 25165832640 M60_99 2080 s.nb k s.ls s.pz s.ws
abbrev r121 : List StB := ((sublistsReq 33806219200 [] I121).filter (okRoot M60_99 2080 2080 10)).map (fun l => ⟨true, 0, Nat.sub 2080 (sumC l), l⟩)
abbrev L126 : List (ℕ × ℕ) := [(31625054045,10),(218157901,8),(27263078425,8),(352408917,8)]
abbrev I126 : List W := mkInpwA 31625172829 8606832156 L126 (iA 4031)
abbrev f126 (k : ℕ) (s : StB) : Bool := !noptNB 31625172829 8606832156 23018340673 M60_99 8521760 s.nb k s.ls s.pz s.ws
abbrev r126 : List StB := ((sublistsReq 31625172829 [] I126).filter (okRoot M60_99 8521760 9054368 10)).map (fun l => ⟨true, 0, Nat.sub 9054368 (sumC l), l⟩)
abbrev L130 : List (ℕ × ℕ) := [(28679,5)]
abbrev I130 : List W := mkInpwA 117469191 50352134 L130 (iA 3838)
abbrev f130 (k : ℕ) (s : StB) : Bool := !noptNB 117469191 50352134 67117057 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev r130 : List StB := ((sublistsReq 117469191 [] I130).filter (okRoot 0x3ffff 32 34 7)).map (fun l => ⟨true, 0, Nat.sub 34 (sumC l), l⟩)
abbrev L132 : List (ℕ × ℕ) := [(28679,4)]
abbrev I132 : List W := mkInpwA 29127 20486 L132 (iA 3837)
abbrev f132 (k : ℕ) (s : StB) : Bool := !noptNB 29127 20486 8641 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev r132 : List StB := ((sublistsReq 29127 [] I132).filter (okRoot 0xfffff 32 33 5)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L133 : List (ℕ × ℕ) := [(29127,6)]
abbrev I133 : List W := mkInpwA 117469639 50352134 L133 (iA 3837)
abbrev f133 (k : ℕ) (s : StB) : Bool := !noptNB 117469639 50352134 67117505 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r133 : List StB := ((sublistsReq 117469639 [] I133).filter (okRoot 0xfffffffff 32 34 8)).map (fun l => ⟨true, 0, Nat.sub 34 (sumC l), l⟩)
abbrev L136 : List (ℕ × ℕ) := [(184594443,8),(184550091,7),(45067,5),(167772810,5)]
abbrev I136 : List W := mkInpwA 184595147 50369034 L136 (iA 3582)
abbrev f136 (k : ℕ) (s : StB) : Bool := !noptNB 184595147 50369034 134226113 0x7ffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev r136 : List StB := ((sublistsReq 184595147 [] I136).filter (okRoot 0x7ffffffff 8521760 9586849 9)).map (fun l => ⟨true, 0, Nat.sub 9586849 (sumC l), l⟩)
abbrev q136 : List StB := [31].map (fun m => let l := pickBits I136 m; ⟨true, 0, Nat.sub 9586849 (sumC l), l⟩)
abbrev K136 : List StB := q136.flatMap (kidsLB 184595147 0x7ffffffff 8521760 8)
abbrev LS138_0 : List (ℕ × ℕ) := [(184595147,10)]
abbrev IS138_0 : List W := mkInpwA 520222687 50451998 LS138_0 (iA 3582)
abbrev fS138_0 (k : ℕ) (s : StB) : Bool := !noptNB 520222687 50451998 469770689 M60_96 32 s.nb k s.ls s.pz s.ws
abbrev rS138_0 : List StB := ((sublistsReq 520222687 [] IS138_0).filter (fun l => reqIn 520222687 [] l && okRoot M60_96 32 32 10 l)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev LS138_1 : List (ℕ × ℕ) := [(251720655,10)]
abbrev IS138_1 : List W := mkInpwA 520222687 50451998 LS138_1 (iA 4030)
abbrev fS138_1 (k : ℕ) (s : StB) : Bool := !noptNB 520222687 50451998 469770689 M60_96 32 s.nb k s.ls s.pz s.ws
abbrev rS138_1 : List StB := ((sublistsReq 520222687 [8726282760] IS138_1).filter (fun l => reqIn 520222687 [8726282760] l && okRoot M60_96 32 32 10 l)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev LS138_2 : List (ℕ × ℕ) := [(251720655,10)]
abbrev IS138_2 : List W := mkInpwA 520222687 50451998 LS138_2 (iA 3966)
abbrev fS138_2 (k : ℕ) (s : StB) : Bool := !noptNB 520222687 50451998 469770689 M60_96 32 s.nb k s.ls s.pz s.ws
abbrev rS138_2 : List StB := ((sublistsReq 520222687 [1090785345,8726282760] IS138_2).filter (fun l => reqIn 520222687 [1090785345,8726282760] l && okRoot M60_96 32 32 10 l)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev LS138_3 : List (ℕ × ℕ) := [(117469191,8)]
abbrev IS138_3 : List W := mkInpwA 520222687 50451998 LS138_3 (iA 3838)
abbrev fS138_3 (k : ℕ) (s : StB) : Bool := !noptNB 520222687 50451998 469770689 M60_96 32 s.nb k s.ls s.pz s.ws
abbrev rS138_3 : List StB := ((sublistsReq 520222687 [2181570690,1090785345,8726282760] IS138_3).filter (fun l => reqIn 520222687 [2181570690,1090785345,8726282760] l && okRoot M60_96 32 34 10 l)).map (fun l => ⟨true, 0, Nat.sub 34 (sumC l), l⟩)
abbrev LS138_4 : List (ℕ × ℕ) := [(318846163,10)]
abbrev IS138_4 : List W := mkInpwA 520222687 50451998 LS138_4 (iA 3070)
abbrev fS138_4 (k : ℕ) (s : StB) : Bool := !noptNB 520222687 50451998 469770689 M60_96 32 s.nb k s.ls s.pz s.ws
abbrev rS138_4 : List StB := ((sublistsReq 520222687 [4363141380,2181570690,1090785345,8726282760] IS138_4).filter (fun l => reqIn 520222687 [4363141380,2181570690,1090785345,8726282760] l && okRoot M60_96 32 32 10 l)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev LS138_5 : List (ℕ × ℕ) := []
abbrev IS138_5 : List W := mkInpwA 520222687 50451998 LS138_5 (iA 4092)
abbrev fS138_5 (k : ℕ) (s : StB) : Bool := !noptNB 520222687 50451998 469770689 M60_96 0 s.nb k s.ls s.pz s.ws
abbrev rS138_5 : List StB := ((sublistsReq 520222687 [17452565520,4363141380,2181570690,1090785345,8726282760] IS138_5).filter (fun l => reqIn 520222687 [17452565520,4363141380,2181570690,1090785345,8726282760] l && okRoot M60_96 0 0 10 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS138_6 : List (ℕ × ℕ) := [(234939278,8),(369190294,8),(45067,5),(83886405,5),(28679,5)]
abbrev IS138_6 : List W := mkInpwA 520222687 50451998 LS138_6 (iA 4094)
abbrev fS138_6 (k : ℕ) (s : StB) : Bool := !noptNB 520222687 50451998 469770689 M60_96 545392672 s.nb k s.ls s.pz s.ws
abbrev rS138_6 : List StB := ((sublistsReq 520222687 [4032,17452565520,4363141380,2181570690,1090785345,8726282760] IS138_6).filter (fun l => reqIn 520222687 [4032,17452565520,4363141380,2181570690,1090785345,8726282760] l && okRoot M60_96 545392672 630610082 10 l)).map (fun l => ⟨true, 0, Nat.sub 630610082 (sumC l), l⟩)
abbrev qS138_6 : List StB := [255].map (fun m => let l := pickBits IS138_6 m; ⟨true, 0, Nat.sub 630610082 (sumC l), l⟩)
abbrev KS138_6 : List StB := qS138_6.flatMap (kidsLB 520222687 M60_96 545392672 9)
abbrev LS139_0 : List (ℕ × ℕ) := [(251720655,10),(385971671,10)]
abbrev IS139_0 : List W := mkInpwA 33806219231 8640386590 LS139_0 (iA 4093)
abbrev fS139_0 (k : ℕ) (s : StB) : Bool := !noptNB 33806219231 8640386590 25165832641 M60_156 2080 s.nb k s.ls s.pz s.ws
abbrev rS139_0 : List StB := ((sublistsReq 33806219231 [] IS139_0).filter (fun l => reqIn 33806219231 [] l && okRoot M60_156 2080 2145 11 l)).map (fun l => ⟨true, 0, Nat.sub 2145 (sumC l), l⟩)
abbrev LS139_1 : List (ℕ × ℕ) := [(33806219200,11)]
abbrev IS139_1 : List W := mkInpwA 33806219231 8640386590 LS139_1 (iA 4079)
abbrev fS139_1 (k : ℕ) (s : StB) : Bool := !noptNB 33806219231 8640386590 25165832641 M60_156 32 s.nb k s.ls s.pz s.ws
abbrev rS139_1 : List StB := ((sublistsReq 33806219231 [4032] IS139_1).filter (fun l => reqIn 33806219231 [4032] l && okRoot M60_156 32 32 11 l)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev LS139_2 : List (ℕ × ℕ) := [(16357847055,10),(29444124699,10)]
abbrev IS139_2 : List W := mkInpwA 33806219231 8640386590 LS139_2 (iA 4063)
abbrev fS139_2 (k : ℕ) (s : StB) : Bool := !noptNB 33806219231 8640386590 25165832641 M60_156 2080 s.nb k s.ls s.pz s.ws
abbrev rS139_2 : List StB := ((sublistsReq 33806219231 [1056964608,4032] IS139_2).filter (fun l => reqIn 33806219231 [1056964608,4032] l && okRoot M60_156 2080 2145 11 l)).map (fun l => ⟨true, 0, Nat.sub 2145 (sumC l), l⟩)
abbrev LS139_3 : List (ℕ × ℕ) := [(251720655,10)]
abbrev IS139_3 : List W := mkInpwA 33806219231 8640386590 LS139_3 (iA 4031)
abbrev fS139_3 (k : ℕ) (s : StB) : Bool := !noptNB 33806219231 8640386590 25165832641 M60_156 32 s.nb k s.ls s.pz s.ws
abbrev rS139_3 : List StB := ((sublistsReq 33806219231 [67645734912,1056964608,4032] IS139_3).filter (fun l => reqIn 33806219231 [67645734912,1056964608,4032] l && okRoot M60_156 32 33 11 l)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev LS139_4 : List (ℕ × ℕ) := [(251720655,10)]
abbrev IS139_4 : List W := mkInpwA 33806219231 8640386590 LS139_4 (iA 3967)
abbrev fS139_4 (k : ℕ) (s : StB) : Bool := !noptNB 33806219231 8640386590 25165832641 M60_156 32 s.nb k s.ls s.pz s.ws
abbrev rS139_4 : List StB := ((sublistsReq 33806219231 [1090785345,67645734912,1056964608,4032] IS139_4).filter (fun l => reqIn 33806219231 [1090785345,67645734912,1056964608,4032] l && okRoot M60_156 32 33 11 l)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev LS139_5 : List (ℕ × ℕ) := [(184595147,9)]
abbrev IS139_5 : List W := mkInpwA 33806219231 8640386590 LS139_5 (iA 3583)
abbrev fS139_5 (k : ℕ) (s : StB) : Bool := !noptNB 33806219231 8640386590 25165832641 M60_156 32 s.nb k s.ls s.pz s.ws
abbrev rS139_5 : List StB := ((sublistsReq 33806219231 [2181570690,1090785345,67645734912,1056964608,4032] IS139_5).filter (fun l => reqIn 33806219231 [2181570690,1090785345,67645734912,1056964608,4032] l && okRoot M60_156 32 34 11 l)).map (fun l => ⟨true, 0, Nat.sub 34 (sumC l), l⟩)
abbrev LS139_6 : List (ℕ × ℕ) := [(20719940819,10)]
abbrev IS139_6 : List W := mkInpwA 33806219231 8640386590 LS139_6 (iA 3071)
abbrev fS139_6 (k : ℕ) (s : StB) : Bool := !noptNB 33806219231 8640386590 25165832641 M60_156 32 s.nb k s.ls s.pz s.ws
abbrev rS139_6 : List StB := ((sublistsReq 33806219231 [8726282760,2181570690,1090785345,67645734912,1056964608,4032] IS139_6).filter (fun l => reqIn 33806219231 [8726282760,2181570690,1090785345,67645734912,1056964608,4032] l && okRoot M60_156 32 33 11 l)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev LS139_7 : List (ℕ × ℕ) := [(117469191,8)]
abbrev IS139_7 : List W := mkInpwA 33806219231 8640386590 LS139_7 (iA 3838)
abbrev fS139_7 (k : ℕ) (s : StB) : Bool := !noptNB 33806219231 8640386590 25165832641 M60_156 32 s.nb k s.ls s.pz s.ws
abbrev rS139_7 : List StB := ((sublistsReq 33806219231 [17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,4032] IS139_7).filter (fun l => reqIn 33806219231 [17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,4032] l && okRoot M60_156 32 35 11 l)).map (fun l => ⟨true, 0, Nat.sub 35 (sumC l), l⟩)
abbrev LS139_8 : List (ℕ × ℕ) := [(117469191,8)]
abbrev IS139_8 : List W := mkInpwA 33806219231 8640386590 LS139_8 (iA 3835)
abbrev fS139_8 (k : ℕ) (s : StB) : Bool := !noptNB 33806219231 8640386590 25165832641 M60_156 32 s.nb k s.ls s.pz s.ws
abbrev rS139_8 : List StB := ((sublistsReq 33806219231 [63,17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,4032] IS139_8).filter (fun l => reqIn 33806219231 [63,17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,4032] l && okRoot M60_156 32 35 11 l)).map (fun l => ⟨true, 0, Nat.sub 35 (sumC l), l⟩)
abbrev LS139_9 : List (ℕ × ℕ) := [(251720655,9),(385971671,9),(16357847055,9),(14176747533,6),(369190272,6),(117440519,5),(117469184,5),(83906565,5)]
abbrev IS139_9 : List W := mkInpwA 33806219231 8640386590 LS139_9 (iA 3839)
abbrev fS139_9 (k : ℕ) (s : StB) : Bool := !noptNB 33806219231 8640386590 25165832641 M60_156 142971416741920 s.nb k s.ls s.pz s.ws
abbrev rS139_9 : List StB := ((sublistsReq 33806219231 [258048,63,17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,4032] IS139_9).filter (fun l => reqIn 33806219231 [258048,63,17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,4032] l && okRoot M60_156 142971416741920 169778540325026 11 l)).map (fun l => ⟨true, 0, Nat.sub 169778540325026 (sumC l), l⟩)
abbrev qS139_9 : List StB := [511].map (fun m => let l := pickBits IS139_9 m; ⟨true, 0, Nat.sub 169778540325026 (sumC l), l⟩)
abbrev KS139_9 : List StB := qS139_9.flatMap (kidsLB 33806219231 M60_156 142971416741920 10)
abbrev LS139_12 : List (ℕ × ℕ) := [(520222687,11)]
abbrev IS139_12 : List W := mkInpwA 33806219231 8640386590 LS139_12 (iA 4094)
abbrev fS139_12 (k : ℕ) (s : StB) : Bool := !noptNB 33806219231 8640386590 25165832641 M60_156 32 s.nb k s.ls s.pz s.ws
abbrev rS139_12 : List StB := ((sublistsReq 33806219231 [4363141380,17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,4032] IS139_12).filter (fun l => reqIn 33806219231 [4363141380,17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,4032] l && okRoot M60_156 32 32 11 l)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev LS139_13 : List (ℕ × ℕ) := [(218157901,8),(27263078425,8),(352408917,8),(27263080000,8)]
abbrev IS139_13 : List W := mkInpwA 33806219231 8640386590 LS139_13 (iA 4091)
abbrev fS139_13 (k : ℕ) (s : StB) : Bool := !noptNB 33806219231 8640386590 25165832641 M60_156 8521760 s.nb k s.ls s.pz s.ws
abbrev rS139_13 : List StB := ((sublistsReq 33806219231 [63,4363141380,17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,4032] IS139_13).filter (fun l => reqIn 33806219231 [63,4363141380,17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,4032] l && okRoot M60_156 8521760 9320675 11 l)).map (fun l => ⟨true, 0, Nat.sub 9320675 (sumC l), l⟩)
abbrev qS139_13 : List StB := [511].map (fun m => let l := pickBits IS139_13 m; ⟨true, 0, Nat.sub 9320675 (sumC l), l⟩)
abbrev KS139_13 : List StB := qS139_13.flatMap (kidsLB 33806219231 M60_156 8521760 10)
abbrev LS139_14 : List (ℕ × ℕ) := [(251720655,9),(29444015835,9),(385971671,9),(16357847055,9),(29444126400,9),(27262977600,6),(369190272,6)]
abbrev IS139_14 : List W := mkInpwA 33806219231 8640386590 LS139_14 INP_ALL
abbrev fS139_14 (k : ℕ) (s : StB) : Bool := !noptNB 33806219231 8640386590 25165832641 M60_156 2233928386592 s.nb k s.ls s.pz s.ws
abbrev rS139_14 : List StB := ((sublistsReq 33806219231 [258048,63,4363141380,17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,4032] IS139_14).filter (fun l => reqIn 33806219231 [258048,63,4363141380,17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,4032] l && okRoot M60_156 2233928386592 2582928566434 11 l)).map (fun l => ⟨true, 0, Nat.sub 2582928566434 (sumC l), l⟩)
abbrev qS139_14 : List StB := [1023].map (fun m => let l := pickBits IS139_14 m; ⟨true, 0, Nat.sub 2582928566434 (sumC l), l⟩)
abbrev KS139_14 : List StB := qS139_14.flatMap (kidsLB 33806219231 M60_156 2233928386592 10)
abbrev L153 : List (ℕ × ℕ) := [(61069069824,4)]
abbrev I153 : List W := mkInpwA 61083749888 8596227584 L153 (iA 2047)
abbrev f153 (k : ℕ) (s : StB) : Bool := !noptNB 61083749888 8596227584 52487522304 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r153 : List StB := ((sublistsReq 61083749888 [] I153).filter (okRoot 0x7ffffffff 32 32 4)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L155 : List (ℕ × ℕ) := [(61083746360,5)]
abbrev I155 : List W := mkInpwA 65446871100 8596226076 L155 (iA 2047)
abbrev f155 (k : ℕ) (s : StB) : Bool := !noptNB 65446871100 8596226076 56850645024 0xfffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r155 : List StB := ((sublistsReq 65446871100 [] I155).filter (okRoot 0xfffffffffffffff 32 33 6)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L157 : List (ℕ × ℕ) := [(204850,5)]
abbrev I157 : List W := mkInpwA 839065650 33751058 L157 (iA 2043)
abbrev f157 (k : ℕ) (s : StB) : Bool := !noptNB 839065650 33751058 805314592 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev r157 : List StB := ((sublistsReq 839065650 [] I157).filter (okRoot 0xfffff 32 33 6)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L159 : List (ℕ × ℕ) := [(587345955,7)]
abbrev I159 : List W := mkInpwA 855846963 50532370 L159 (iA 2043)
abbrev f159 (k : ℕ) (s : StB) : Bool := !noptNB 855846963 50532370 805314593 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r159 : List StB := ((sublistsReq 855846963 [] I159).filter (okRoot 0x7ffffffff 32 33 8)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L161 : List (ℕ × ℕ) := []
abbrev I161 : List W := mkInpwA 36516274176 655360 L161 (iA 2039)
abbrev f161 (k : ℕ) (s : StB) : Bool := !noptNB 36516274176 655360 36515618816 0xff 0 s.nb k s.ls s.pz s.ws
abbrev r161 : List StB := ((sublistsReq 36516274176 [] I161).filter (okRoot 0xff 0 0 4)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev L162 : List (ℕ × ℕ) := [(45812809728,6)]
abbrev I162 : List W := mkInpwA 63265308672 8630304768 L162 (iA 2039)
abbrev f162 (k : ℕ) (s : StB) : Bool := !noptNB 63265308672 8630304768 54635003904 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r162 : List StB := ((sublistsReq 63265308672 [] I162).filter (okRoot 0x7ffffffff 32 33 7)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L163 : List (ℕ × ℕ) := [(63265308672,8),(11182080,5),(13312000,5)]
abbrev I163 : List W := mkInpwA 63265546240 8630534144 L163 (iA 2039)
abbrev f163 (k : ℕ) (s : StB) : Bool := !noptNB 63265546240 8630534144 54635012096 0xffffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev r163 : List StB := ((sublistsReq 63265546240 [] I163).filter (okRoot 0xffffffffffffffff 133152 149793 9)).map (fun l => ⟨true, 0, Nat.sub 149793 (sumC l), l⟩)
abbrev q163 : List StB := [63].map (fun m => let l := pickBits I163 m; ⟨true, 0, Nat.sub 149793 (sumC l), l⟩)
abbrev K163 : List StB := q163.flatMap (kidsLB 63265546240 0xffffffffffffffff 133152 8)
abbrev L165 : List (ℕ × ℕ) := [(37077786624,5)]
abbrev I165 : List W := mkInpwA 45801971712 8623652864 L165 (iA 2031)
abbrev f165 (k : ℕ) (s : StB) : Bool := !noptNB 45801971712 8623652864 37178318848 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev r165 : List StB := ((sublistsReq 45801971712 [] I165).filter (okRoot 0xfffff 32 33 6)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L166 : List (ℕ × ℕ) := [(45801971712,7),(732868608,8)]
abbrev I166 : List W := mkInpwA 46903767040 8643055616 L166 (iA 2031)
abbrev f166 (k : ℕ) (s : StB) : Bool := !noptNB 46903767040 8643055616 38260711424 0xffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev r166 : List StB := ((sublistsReq 46903767040 [] I166).filter (okRoot 0xffffffffffffffff 2080 2146 9)).map (fun l => ⟨true, 0, Nat.sub 2146 (sumC l), l⟩)
abbrev L168 : List (ℕ × ℕ) := [(839065650,7)]
abbrev I168 : List W := mkInpwA 839068850 33752082 L168 (iA 2043)
abbrev f168 (k : ℕ) (s : StB) : Bool := !noptNB 839068850 33752082 805316768 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r168 : List StB := ((sublistsReq 839068850 [] I168).filter (okRoot 0xfffffffff 32 33 8)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L170 : List (ℕ × ℕ) := [(839068800,7),(637689894,6)]
abbrev I170 : List W := mkInpwA 906194358 33768470 L170 (iA 2031)
abbrev f170 (k : ℕ) (s : StB) : Bool := !noptNB 906194358 33768470 872425888 0xffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev r170 : List StB := ((sublistsReq 906194358 [] I170).filter (okRoot 0xffffffffffffffff 2080 2274 9)).map (fun l => ⟨true, 0, Nat.sub 2274 (sumC l), l⟩)
abbrev q170 : List StB := [63].map (fun m => let l := pickBits I170 m; ⟨true, 0, Nat.sub 2274 (sumC l), l⟩)
abbrev K170 : List StB := q170.flatMap (kidsLB 906194358 0xffffffffffffffff 2080 8)
abbrev LS175_0 : List (ℕ × ℕ) := [(50163875886,8)]
abbrev IS175_0 : List W := mkInpwA 67628433470 8630304798 LS175_0 (iA 2046)
abbrev fS175_0 (k : ℕ) (s : StB) : Bool := !noptNB 67628433470 8630304798 58998128672 M60_99 32 s.nb k s.ls s.pz s.ws
abbrev rS175_0 : List StB := ((sublistsReq 67628433470 [] IS175_0).filter (fun l => reqIn 67628433470 [] l && okRoot M60_99 32 33 9 l)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev LS175_1 : List (ℕ × ℕ) := [(63265308672,8)]
abbrev IS175_1 : List W := mkInpwA 67628433470 8630304798 LS175_1 (iA 2039)
abbrev fS175_1 (k : ℕ) (s : StB) : Bool := !noptNB 67628433470 8630304798 58998128672 M60_99 32 s.nb k s.ls s.pz s.ws
abbrev rS175_1 : List StB := ((sublistsReq 67628433470 [63] IS175_1).filter (fun l => reqIn 67628433470 [63] l && okRoot M60_99 32 33 9 l)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev LS175_2 : List (ℕ × ℕ) := []
abbrev IS175_2 : List W := mkInpwA 67628433470 8630304798 LS175_2 (iA 1791)
abbrev fS175_2 (k : ℕ) (s : StB) : Bool := !noptNB 67628433470 8630304798 58998128672 M60_99 0 s.nb k s.ls s.pz s.ws
abbrev rS175_2 : List StB := ((sublistsReq 67628433470 [16515072,63] IS175_2).filter (fun l => reqIn 67628433470 [16515072,63] l && okRoot M60_99 0 0 9 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS175_3 : List (ℕ × ℕ) := []
abbrev IS175_3 : List W := mkInpwA 67628433470 8630304798 LS175_3 (iA 1023)
abbrev fS175_3 (k : ℕ) (s : StB) : Bool := !noptNB 67628433470 8630304798 58998128672 M60_99 0 s.nb k s.ls s.pz s.ws
abbrev rS175_3 : List StB := ((sublistsReq 67628433470 [4363141380,16515072,63] IS175_3).filter (fun l => reqIn 67628433470 [4363141380,16515072,63] l && okRoot M60_99 0 0 9 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS175_4 : List (ℕ × ℕ) := []
abbrev IS175_4 : List W := mkInpwA 67628433470 8630304798 LS175_4 (iA 1919)
abbrev fS175_4 (k : ℕ) (s : StB) : Bool := !noptNB 67628433470 8630304798 58998128672 M60_99 0 s.nb k s.ls s.pz s.ws
abbrev rS175_4 : List StB := ((sublistsReq 67628433470 [17452565520,4363141380,16515072,63] IS175_4).filter (fun l => reqIn 67628433470 [17452565520,4363141380,16515072,63] l && okRoot M60_99 0 0 9 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS175_5 : List (ℕ × ℕ) := [(50163875886,7),(63265308672,7),(63250104378,7),(58902183990,7),(65446871100,7)]
abbrev IS175_5 : List W := mkInpwA 67628433470 8630304798 LS175_5 (iA 2047)
abbrev fS175_5 (k : ℕ) (s : StB) : Bool := !noptNB 67628433470 8630304798 58998128672 M60_99 545392672 s.nb k s.ls s.pz s.ws
abbrev rS175_5 : List StB := ((sublistsReq 67628433470 [2181570690,17452565520,4363141380,16515072,63] IS175_5).filter (fun l => reqIn 67628433470 [2181570690,17452565520,4363141380,16515072,63] l && okRoot M60_99 545392672 579479714 9 l)).map (fun l => ⟨true, 0, Nat.sub 579479714 (sumC l), l⟩)
abbrev qS175_5 : List StB := [251,247,255].map (fun m => let l := pickBits IS175_5 m; ⟨true, 0, Nat.sub 579479714 (sumC l), l⟩)
abbrev KS175_5 : List StB := qS175_5.flatMap (kidsLB 67628433470 M60_99 545392672 8)
abbrev L177 : List (ℕ × ℕ) := [(40812306470,7),(54526156850,7)]
abbrev I177 : List W := mkInpwA 58902405174 38486038 L177 (iA 2015)
abbrev f177 (k : ℕ) (s : StB) : Bool := !noptNB 58902405174 38486038 58863919136 M60_99 2080 s.nb k s.ls s.pz s.ws
abbrev r177 : List StB := ((sublistsReq 58902405174 [] I177).filter (okRoot M60_99 2080 2210 9)).map (fun l => ⟨true, 0, Nat.sub 2210 (sumC l), l⟩)
abbrev q177 : List StB := [127].map (fun m => let l := pickBits I177 m; ⟨true, 0, Nat.sub 2210 (sumC l), l⟩)
abbrev K177 : List StB := q177.flatMap (kidsLB 58902405174 M60_99 2080 8)
abbrev LS178_0 : List (ℕ × ℕ) := [(50164064302,10)]
abbrev IS178_0 : List W := mkInpwA 67628687422 8630550558 LS178_0 (iA 2046)
abbrev fS178_0 (k : ℕ) (s : StB) : Bool := !noptNB 67628687422 8630550558 58998136864 M60_156 32 s.nb k s.ls s.pz s.ws
abbrev rS178_0 : List StB := ((sublistsReq 67628687422 [] IS178_0).filter (fun l => reqIn 67628687422 [] l && okRoot M60_156 32 33 11 l)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev LS178_1 : List (ℕ × ℕ) := [(45801971754,9)]
abbrev IS178_1 : List W := mkInpwA 67628687422 8630550558 LS178_1 (iA 2043)
abbrev fS178_1 (k : ℕ) (s : StB) : Bool := !noptNB 67628687422 8630550558 58998136864 M60_156 32 s.nb k s.ls s.pz s.ws
abbrev rS178_1 : List StB := ((sublistsReq 67628687422 [63] IS178_1).filter (fun l => reqIn 67628687422 [63] l && okRoot M60_156 32 34 11 l)).map (fun l => ⟨true, 0, Nat.sub 34 (sumC l), l⟩)
abbrev LS178_2 : List (ℕ × ℕ) := [(63265546240,10)]
abbrev IS178_2 : List W := mkInpwA 67628687422 8630550558 LS178_2 (iA 2039)
abbrev fS178_2 (k : ℕ) (s : StB) : Bool := !noptNB 67628687422 8630550558 58998136864 M60_156 32 s.nb k s.ls s.pz s.ws
abbrev rS178_2 : List StB := ((sublistsReq 67628687422 [258048,63] IS178_2).filter (fun l => reqIn 67628687422 [258048,63] l && okRoot M60_156 32 33 11 l)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev LS178_3 : List (ℕ × ℕ) := [(50164064302,10)]
abbrev IS178_3 : List W := mkInpwA 67628687422 8630550558 LS178_3 (iA 2031)
abbrev fS178_3 (k : ℕ) (s : StB) : Bool := !noptNB 67628687422 8630550558 58998136864 M60_156 32 s.nb k s.ls s.pz s.ws
abbrev rS178_3 : List StB := ((sublistsReq 67628687422 [16515072,258048,63] IS178_3).filter (fun l => reqIn 67628687422 [16515072,258048,63] l && okRoot M60_156 32 33 11 l)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev LS178_4 : List (ℕ × ℕ) := []
abbrev IS178_4 : List W := mkInpwA 67628687422 8630550558 LS178_4 (iA 1791)
abbrev fS178_4 (k : ℕ) (s : StB) : Bool := !noptNB 67628687422 8630550558 58998136864 M60_156 0 s.nb k s.ls s.pz s.ws
abbrev rS178_4 : List StB := ((sublistsReq 67628687422 [1056964608,16515072,258048,63] IS178_4).filter (fun l => reqIn 67628687422 [1056964608,16515072,258048,63] l && okRoot M60_156 0 0 11 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS178_5 : List (ℕ × ℕ) := []
abbrev IS178_5 : List W := mkInpwA 67628687422 8630550558 LS178_5 (iA 1023)
abbrev fS178_5 (k : ℕ) (s : StB) : Bool := !noptNB 67628687422 8630550558 58998136864 M60_156 0 s.nb k s.ls s.pz s.ws
abbrev rS178_5 : List StB := ((sublistsReq 67628687422 [4363141380,1056964608,16515072,258048,63] IS178_5).filter (fun l => reqIn 67628687422 [4363141380,1056964608,16515072,258048,63] l && okRoot M60_156 0 0 11 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS178_6 : List (ℕ × ℕ) := []
abbrev IS178_6 : List W := mkInpwA 67628687422 8630550558 LS178_6 (iA 1535)
abbrev fS178_6 (k : ℕ) (s : StB) : Bool := !noptNB 67628687422 8630550558 58998136864 M60_156 0 s.nb k s.ls s.pz s.ws
abbrev rS178_6 : List StB := ((sublistsReq 67628687422 [17452565520,4363141380,1056964608,16515072,258048,63] IS178_6).filter (fun l => reqIn 67628687422 [17452565520,4363141380,1056964608,16515072,258048,63] l && okRoot M60_156 0 0 11 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS178_7 : List (ℕ × ℕ) := []
abbrev IS178_7 : List W := mkInpwA 67628687422 8630550558 LS178_7 (iA 1919)
abbrev fS178_7 (k : ℕ) (s : StB) : Bool := !noptNB 67628687422 8630550558 58998136864 M60_156 0 s.nb k s.ls s.pz s.ws
abbrev rS178_7 : List StB := ((sublistsReq 67628687422 [8726282760,17452565520,4363141380,1056964608,16515072,258048,63] IS178_7).filter (fun l => reqIn 67628687422 [8726282760,17452565520,4363141380,1056964608,16515072,258048,63] l && okRoot M60_156 0 0 11 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS178_8 : List (ℕ × ℕ) := [(50164064302,9),(63265546240,9),(67628433470,10),(58902405174,10),(40812306470,7)]
abbrev IS178_8 : List W := mkInpwA 67628687422 8630550558 LS178_8 (iA 2015)
abbrev fS178_8 (k : ℕ) (s : StB) : Bool := !noptNB 67628687422 8630550558 58998136864 M60_156 545392672 s.nb k s.ls s.pz s.ws
abbrev rS178_8 : List StB := ((sublistsReq 67628687422 [2181570690,8726282760,17452565520,4363141380,1056964608,16515072,258048,63] IS178_8).filter (fun l => reqIn 67628687422 [2181570690,8726282760,17452565520,4363141380,1056964608,16515072,258048,63] l && okRoot M60_156 545392672 612767906 11 l)).map (fun l => ⟨true, 0, Nat.sub 612767906 (sumC l), l⟩)
abbrev qS178_8 : List StB := [255].map (fun m => let l := pickBits IS178_8 m; ⟨true, 0, Nat.sub 612767906 (sumC l), l⟩)
abbrev KS178_8 : List StB := qS178_8.flatMap (kidsLB 67628687422 M60_156 545392672 10)
abbrev LS178_9 : List (ℕ × ℕ) := [(50164064302,9),(63265546240,9),(63250341946,9),(67628433470,10)]
abbrev IS178_9 : List W := mkInpwA 67628687422 8630550558 LS178_9 (iA 2047)
abbrev fS178_9 (k : ℕ) (s : StB) : Bool := !noptNB 67628687422 8630550558 58998136864 M60_156 8521760 s.nb k s.ls s.pz s.ws
abbrev rS178_9 : List StB := ((sublistsReq 67628687422 [67645734912,2181570690,8726282760,17452565520,4363141380,1056964608,16515072,258048,63] IS178_9).filter (fun l => reqIn 67628687422 [67645734912,2181570690,8726282760,17452565520,4363141380,1056964608,16515072,258048,63] l && okRoot M60_156 8521760 8792226 11 l)).map (fun l => ⟨true, 0, Nat.sub 8792226 (sumC l), l⟩)
abbrev qS178_9 : List StB := [511].map (fun m => let l := pickBits IS178_9 m; ⟨true, 0, Nat.sub 8792226 (sumC l), l⟩)
abbrev KS178_9 : List StB := qS178_9.flatMap (kidsLB 67628687422 M60_156 8521760 10)
abbrev q2KS178_9_1 : List StB := ((KS178_9.drop 6).take 1)
abbrev K2KS178_9_1 : List StB := q2KS178_9_1.flatMap (kidsLB 67628687422 M60_156 8521760 9)
abbrev L181 : List (ℕ × ℕ) := [(28360417280,8),(2928640,5),(323747840,5),(5058560,5),(27269529600,6),(187432960,5)]
abbrev I181 : List W := mkInpwA 29451202560 8647184384 L181 (iA 4087)
abbrev f181 (k : ℕ) (s : StB) : Bool := !noptNB 29451202560 8647184384 20804018176 0x7fffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev r181 : List StB := ((sublistsReq 29451202560 [] I181).filter (okRoot 0x7fffffffffffffff 34905131040 39251495201 9)).map (fun l => ⟨true, 0, Nat.sub 39251495201 (sumC l), l⟩)
abbrev q181 : List StB := [119,111,95,63,127].map (fun m => let l := pickBits I181 m; ⟨true, 0, Nat.sub 39251495201 (sumC l), l⟩)
abbrev L182 : List (ℕ × ℕ) := [(704817792,6)]
abbrev I182 : List W := mkInpwA 63250345600 8623719936 L182 (iA 2045)
abbrev f182 (k : ℕ) (s : StB) : Bool := !noptNB 63250345600 8623719936 54626625664 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r182 : List StB := ((sublistsReq 63250345600 [] I182).filter (okRoot 0x7fffffffffffffff 32 34 8)).map (fun l => ⟨true, 0, Nat.sub 34 (sumC l), l⟩)
abbrev L183 : List (ℕ × ℕ) := [(771754926,7)]
abbrev I183 : List W := mkInpwA 67612184510 8623490590 L183 (iA 2045)
abbrev f183 (k : ℕ) (s : StB) : Bool := !noptNB 67612184510 8623490590 58988693920 M60_96 32 s.nb k s.ls s.pz s.ws
abbrev r183 : List StB := ((sublistsReq 67612184510 [] I183).filter (okRoot M60_96 32 34 9)).map (fun l => ⟨true, 0, Nat.sub 34 (sumC l), l⟩)
abbrev LS184_0 : List (ℕ × ℕ) := []
abbrev IS184_0 : List W := mkInpwA 67612438462 8623736350 LS184_0 (iA 2041)
abbrev fS184_0 (k : ℕ) (s : StB) : Bool := !noptNB 67612438462 8623736350 58988702112 M60_156 0 s.nb k s.ls s.pz s.ws
abbrev rS184_0 : List StB := ((sublistsReq 67612438462 [] IS184_0).filter (fun l => reqIn 67612438462 [] l && okRoot M60_156 0 0 11 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS184_1 : List (ℕ × ℕ) := []
abbrev IS184_1 : List W := mkInpwA 67612438462 8623736350 LS184_1 (iA 2013)
abbrev fS184_1 (k : ℕ) (s : StB) : Bool := !noptNB 67612438462 8623736350 58988702112 M60_156 0 s.nb k s.ls s.pz s.ws
abbrev rS184_1 : List StB := ((sublistsReq 67612438462 [258048] IS184_1).filter (fun l => reqIn 67612438462 [258048] l && okRoot M60_156 0 0 11 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS184_2 : List (ℕ × ℕ) := []
abbrev IS184_2 : List W := mkInpwA 67612438462 8623736350 LS184_2 (iA 1533)
abbrev fS184_2 (k : ℕ) (s : StB) : Bool := !noptNB 67612438462 8623736350 58988702112 M60_156 0 s.nb k s.ls s.pz s.ws
abbrev rS184_2 : List StB := ((sublistsReq 67612438462 [67645734912,258048] IS184_2).filter (fun l => reqIn 67612438462 [67645734912,258048] l && okRoot M60_156 0 0 11 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS184_3 : List (ℕ × ℕ) := []
abbrev IS184_3 : List W := mkInpwA 67612438462 8623736350 LS184_3 (iA 1789)
abbrev fS184_3 (k : ℕ) (s : StB) : Bool := !noptNB 67612438462 8623736350 58988702112 M60_156 0 s.nb k s.ls s.pz s.ws
abbrev rS184_3 : List StB := ((sublistsReq 67612438462 [8726282760,67645734912,258048] IS184_3).filter (fun l => reqIn 67612438462 [8726282760,67645734912,258048] l && okRoot M60_156 0 0 11 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS184_4 : List (ℕ × ℕ) := []
abbrev IS184_4 : List W := mkInpwA 67612438462 8623736350 LS184_4 (iA 2044)
abbrev fS184_4 (k : ℕ) (s : StB) : Bool := !noptNB 67612438462 8623736350 58988702112 M60_156 0 s.nb k s.ls s.pz s.ws
abbrev rS184_4 : List StB := ((sublistsReq 67612438462 [4363141380,8726282760,67645734912,258048] IS184_4).filter (fun l => reqIn 67612438462 [4363141380,8726282760,67645734912,258048] l && okRoot M60_156 0 0 11 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS184_5 : List (ℕ × ℕ) := [(771943342,9),(63250345600,9),(906194358,9),(67612184510,10),(704817792,6),(771754926,7)]
abbrev IS184_5 : List W := mkInpwA 67612438462 8623736350 LS184_5 (iA 2045)
abbrev fS184_5 (k : ℕ) (s : StB) : Bool := !noptNB 67612438462 8623736350 58988702112 M60_156 34905131040 s.nb k s.ls s.pz s.ws
abbrev rS184_5 : List StB := ((sublistsReq 67612438462 [63,4363141380,8726282760,67645734912,258048] IS184_5).filter (fun l => reqIn 67612438462 [63,4363141380,8726282760,67645734912,258048] l && okRoot M60_156 34905131040 39284254882 11 l)).map (fun l => ⟨true, 0, Nat.sub 39284254882 (sumC l), l⟩)
abbrev qS184_5 : List StB := [255].map (fun m => let l := pickBits IS184_5 m; ⟨true, 0, Nat.sub 39284254882 (sumC l), l⟩)
abbrev KS184_5 : List StB := qS184_5.flatMap (kidsLB 67612438462 M60_156 34905131040 10)
abbrev q2KS184_5_0 : List StB := (KS184_5.take 1)
abbrev K2KS184_5_0 : List StB := q2KS184_5_0.flatMap (kidsLB 67612438462 M60_156 34905131040 9)
abbrev q2KS184_5_10 : List StB := ((KS184_5.drop 12).take 1)
abbrev K2KS184_5_10 : List StB := q2KS184_5_10.flatMap (kidsLB 67612438462 M60_156 34905131040 9)
abbrev LM4030 : List (ℕ × ℕ) := [(31625054045,10)]
abbrev IM4030 : List W := mkInpwA 68719476735 8647333406 LM4030 (inpA 4030)
abbrev LM3966 : List (ℕ × ℕ) := [(32715696030,11)]
abbrev IM3966 : List W := mkInpwA 68719476735 8647333406 LM3966 (inpA 3966)
abbrev LM3838 : List (ℕ × ℕ) := [(117469191,8)]
abbrev IM3838 : List W := mkInpwA 68719476735 8647333406 LM3838 (inpA 3838)
abbrev LM3582 : List (ℕ × ℕ) := [(184594443,8)]
abbrev IM3582 : List W := mkInpwA 68719476735 8647333406 LM3582 (inpA 3582)
abbrev LM3070 : List (ℕ × ℕ) := [(385971671,10)]
abbrev IM3070 : List W := mkInpwA 68719476735 8647333406 LM3070 (inpA 3070)
abbrev LM2046 : List (ℕ × ℕ) := [(771943342,10)]
abbrev IM2046 : List W := mkInpwA 68719476735 8647333406 LM2046 (inpA 2046)
abbrev LM4094 : List (ℕ × ℕ) := [(520222687,11)]
abbrev IM4094 : List W := mkInpwA 68719476735 8647333406 LM4094 (inpA 4094)
abbrev IM4029 : List W := mkInpwA 68719476735 8647333406 LM4030 (inpA 4029)
abbrev IM3965 : List W := mkInpwA 68719476735 8647333406 LM3966 (inpA 3965)
abbrev LM3837 : List (ℕ × ℕ) := [(117469639,9)]
abbrev IM3837 : List W := mkInpwA 68719476735 8647333406 LM3837 (inpA 3837)
abbrev LM3581 : List (ℕ × ℕ) := [(184595147,9)]
abbrev IM3581 : List W := mkInpwA 68719476735 8647333406 LM3581 (inpA 3581)
abbrev LM3069 : List (ℕ × ℕ) := [(20719940819,10)]
abbrev IM3069 : List W := mkInpwA 68719476735 8647333406 LM3069 (inpA 3069)
abbrev LM2045 : List (ℕ × ℕ) := [(67612438462,12)]
abbrev IM2045 : List W := mkInpwA 68719476735 8647333406 LM2045 (inpA 2045)
abbrev LM4093 : List (ℕ × ℕ) := [(251720655,10)]
abbrev IM4093 : List W := mkInpwA 68719476735 8647333406 LM4093 (inpA 4093)
abbrev LM4027 : List (ℕ × ℕ) := [(31625172829,11)]
abbrev IM4027 : List W := mkInpwA 68719476735 8647333406 LM4027 (inpA 4027)
abbrev IM3963 : List W := mkInpwA 68719476735 8647333406 LM3966 (inpA 3963)
abbrev IM3835 : List W := mkInpwA 68719476735 8647333406 LM3838 (inpA 3835)
abbrev LM3579 : List (ℕ × ℕ) := [(255651840,9)]
abbrev IM3579 : List W := mkInpwA 68719476735 8647333406 LM3579 (inpA 3579)
abbrev IM3067 : List W := mkInpwA 68719476735 8647333406 LM3070 (inpA 3067)
abbrev LM2043 : List (ℕ × ℕ) := [(855846963,9)]
abbrev IM2043 : List W := mkInpwA 68719476735 8647333406 LM2043 (inpA 2043)
abbrev LM4091 : List (ℕ × ℕ) := [(119304199,9)]
abbrev IM4091 : List W := mkInpwA 68719476735 8647333406 LM4091 (inpA 4091)
abbrev LM4023 : List (ℕ × ℕ) := [(29451202560,10)]
abbrev IM4023 : List W := mkInpwA 68719476735 8647333406 LM4023 (inpA 4023)
abbrev IM3959 : List W := mkInpwA 68719476735 8647333406 LM3579 (inpA 3959)
abbrev LM3831 : List (ℕ × ℕ) := [(32723558400,10)]
abbrev IM3831 : List W := mkInpwA 68719476735 8647333406 LM3831 (inpA 3831)
abbrev LM3575 : List (ℕ × ℕ) := [(187478720,9)]
abbrev IM3575 : List W := mkInpwA 68719476735 8647333406 LM3575 (inpA 3575)
abbrev IM3063 : List W := mkInpwA 68719476735 8647333406 LM4023 (inpA 3063)
abbrev LM2039 : List (ℕ × ℕ) := [(63265546240,10)]
abbrev IM2039 : List W := mkInpwA 68719476735 8647333406 LM2039 (inpA 2039)
abbrev IM4087 : List W := mkInpwA 68719476735 8647333406 LM4023 (inpA 4087)
abbrev IM4015 : List W := mkInpwA 68719476735 8647333406 LM4030 (inpA 4015)
abbrev LM3951 : List (ℕ × ℕ) := [(32715696000,10)]
abbrev IM3951 : List W := mkInpwA 68719476735 8647333406 LM3951 (inpA 3951)
abbrev IM3823 : List W := mkInpwA 68719476735 8647333406 LM3951 (inpA 3823)
abbrev IM3567 : List W := mkInpwA 68719476735 8647333406 LM3951 (inpA 3567)
abbrev IM3055 : List W := mkInpwA 68719476735 8647333406 LM3951 (inpA 3055)
abbrev LM2031 : List (ℕ × ℕ) := [(46903767040,10)]
abbrev IM2031 : List W := mkInpwA 68719476735 8647333406 LM2031 (inpA 2031)
abbrev IM4079 : List W := mkInpwA 68719476735 8647333406 LM3951 (inpA 4079)
abbrev IM3999 : List W := mkInpwA 68719476735 8647333406 LM4030 (inpA 3999)
abbrev IM3935 : List W := mkInpwA 68719476735 8647333406 LM3966 (inpA 3935)
abbrev LM3807 : List (ℕ × ℕ) := [(7633661959,9)]
abbrev IM3807 : List W := mkInpwA 68719476735 8647333406 LM3807 (inpA 3807)
abbrev LM3551 : List (ℕ × ℕ) := [(11995754507,9)]
abbrev IM3551 : List W := mkInpwA 68719476735 8647333406 LM3551 (inpA 3551)
abbrev IM3039 : List W := mkInpwA 68719476735 8647333406 LM3069 (inpA 3039)
abbrev LM2015 : List (ℕ × ℕ) := [(67628687422,12)]
abbrev IM2015 : List W := mkInpwA 68719476735 8647333406 LM2015 (inpA 2015)
abbrev LM4063 : List (ℕ × ℕ) := [(16357847055,10)]
abbrev IM4063 : List W := mkInpwA 68719476735 8647333406 LM4063 (inpA 4063)
abbrev IM4031 : List W := mkInpwA 68719476735 8647333406 LM4030 (inpA 4031)
abbrev IM3967 : List W := mkInpwA 68719476735 8647333406 LM3966 (inpA 3967)
abbrev LM3839 : List (ℕ × ℕ) := [(33806219231,12)]
abbrev IM3839 : List W := mkInpwA 68719476735 8647333406 LM3839 (inpA 3839)
abbrev IM3583 : List W := mkInpwA 68719476735 8647333406 LM3581 (inpA 3583)
abbrev IM3071 : List W := mkInpwA 68719476735 8647333406 LM3070 (inpA 3071)
abbrev IM2047 : List W := mkInpwA 68719476735 8647333406 LM2015 (inpA 2047)
abbrev IM4095 : List W := mkInpwA 68719476735 8647333406 LM3839 (inpA 4095)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch0 : (((cN 10907811840 8626110464 2281701376 0xff 0 0 3 L0 && r0.all (f0 3)) && (cT [(31,33),(27,31),(25,33),(21,33),(19,25),(14,33),(13,31),(12,27),(2,25),(1,21),(0,19)] 28679 10907811840 INP_ALL INP_ALL && cT [(31,33),(27,31),(25,33),(22,33),(21,22),(19,27),(18,31),(16,27),(13,25),(12,21)] 5058560 10907811840 INP_ALL INP_ALL)) && ((cT [(27,33),(25,27),(23,33),(22,31),(21,22),(19,25),(17,27),(16,25),(13,21)] 13312000 10907811840 INP_ALL INP_ALL && cT [(9,33),(7,31),(3,21),(1,19)] 167772810 10907811840 INP_ALL INP_ALL) && (cT [(24,33),(21,25),(18,31)] 187432960 10907811840 INP_ALL INP_ALL && cN 11995709440 8640266240 3355443200 0x1ff 0 0 3 L6))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch1 : (((r6.all (f6 3) && cT [(31,33),(29,33),(27,30),(25,31),(24,30),(17,31),(15,30),(13,24)] 704815104 11995709440 INP_ALL INP_ALL) && (cN 53700403200 4915200 53695488000 0xfffff 32 32 4 L8 && r8.all (f8 4))) && ((cT [(26,35),(25,34),(24,31),(23,26),(22,25),(19,24),(8,23),(7,22),(6,19),(2,17),(1,16),(0,13)] 117440967 53700403200 INP_ALL INP_ALL && cN 61083746304 8596226048 52487520256 0x3ffff 0 0 3 L10) && (r10.all (f10 3) && cT [(11,23),(10,22),(9,21)] 61069069824 61083746304 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch2 : (((cN 11998593024 8642887680 3355705344 0xfffff 32 33 5 L12 && r12.all (f12 5)) && (cT [(9,33),(7,31),(6,30),(3,21),(1,19),(0,18)] 184550091 11998593024 INP_ALL INP_ALL && cT [(24,25),(21,33),(19,30),(18,31),(15,33),(13,31),(12,30),(9,21),(7,19),(6,18)] 184595136 11998593024 INP_ALL INP_ALL)) && ((cT [(9,33),(7,31),(6,30)] 187433664 11998593024 INP_ALL INP_ALL && cT [(30,33),(29,33),(27,30),(26,31),(25,27),(24,30),(18,21),(17,30),(14,27),(13,24),(5,21),(2,19),(1,18)] 637689894 11998593024 INP_ALL INP_ALL) && (cT [(30,33),(29,33),(28,31),(27,30),(25,27),(23,30),(22,27),(21,22),(19,22),(18,23),(17,24),(16,21),(13,18)] 852172800 11998593024 INP_ALL INP_ALL && cT [(30,31),(24,25),(18,19),(15,21),(13,19),(12,18)] 11995754496 11998593024 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch3 : (((cN 323825664 55119872 268705792 0x3ffff 32 33 5 L19 && r19.all (f19 5)) && (cT [(27,28),(21,22),(15,16)] 187478016 323825664 INP_ALL INP_ALL && cN 45801971712 8623652864 37178318848 0xfffff 32 33 5 L21)) && ((r21.all (f21 5) && cT [(31,33),(29,35),(26,35),(25,33),(24,33),(15,17),(9,31),(8,29),(6,25),(3,17),(2,15),(0,13)] 218104653 45801971712 INP_ALL INP_ALL) && (cT [(31,33),(29,35),(26,35),(17,33),(14,33),(9,31),(8,29),(7,17)] 234939264 45801971712 INP_ALL INP_ALL && cT [(33,35),(29,33),(28,35),(27,28),(26,33),(17,29),(16,31),(15,16),(14,29),(10,27),(8,17),(7,15)] 369190272 45801971712 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch4 : (((cT [(11,35),(9,33),(7,31)] 704817792 45801971712 INP_ALL INP_ALL && cT [(32,35),(30,31),(26,29),(24,25),(15,17),(3,17),(2,15),(0,13)] 14176747533 45801971712 INP_ALL INP_ALL) && (cT [(34,35),(30,31),(28,29),(24,25),(10,17),(9,15),(6,13)] 27262977600 45801971712 INP_ALL INP_ALL && cT [(34,35),(30,31),(28,29),(24,25),(17,22),(15,21),(13,18)] 27269529600 45801971712 INP_ALL INP_ALL)) && ((cT [(34,35),(28,29),(16,17)] 28353601536 45801971712 INP_ALL INP_ALL && cN 54539264000 38469632 54500794368 0x7ffffffff 32 32 6 L30) && (cT [(31,34),(30,35),(28,29),(25,29),(24,29),(19,22),(18,23),(17,24),(16,25),(13,28),(10,17),(7,16),(6,13)] 20724843712 54539264000 INP_ALL INP_ALL && cT [(32,34),(28,29),(25,28),(23,25),(20,29),(19,28),(16,28),(14,28),(5,25),(2,22),(1,16)] 40812306470 54539264000 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch5 : (((cT [(5,23),(4,22),(1,19)] 54526156850 54539264000 INP_ALL INP_ALL && cN 20724920320 55119872 20669800448 0xfffffffff 32 32 6 L34) && (r34.all (f34 6) && cT [(31,34),(30,31),(28,34),(26,34),(22,31),(19,31),(18,31),(16,31),(14,31),(8,30),(7,28),(6,22),(2,19),(1,18),(0,16)] 117469639 20724920320 INP_ALL INP_ALL)) && ((cN 28360417280 8630403072 19730014208 0x7ffffffff 32 32 6 L36 && r36.all (f36 6)) && (cT [(30,31),(24,25),(18,19),(16,22),(15,21),(13,18),(12,13)] 27269632000 28360417280 INP_ALL INP_ALL && cT [(10,16),(9,15),(7,13)] 28360312448 28360417280 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch6 : (((cN 46892494848 8640434176 38252060672 0xfffffffff 32 32 6 L39 && r39.all (f39 6)) && (cT [(31,35),(29,35),(26,35),(24,25),(15,17),(12,13),(9,33),(8,31),(7,30),(6,29),(3,17),(2,15),(1,13),(0,12)] 251659215 46892494848 INP_ALL INP_ALL && cT [(33,35),(31,35),(30,33),(29,35),(26,35),(17,33),(14,33),(9,31),(8,30),(7,29),(6,17)] 251720640 46892494848 INP_ALL INP_ALL)) && ((cT [(34,35),(28,29),(16,17)] 29444124672 46892494848 INP_ALL INP_ALL && cT [(34,35),(30,31),(28,29),(24,25),(18,19),(17,22),(15,21),(13,18),(12,19)] 29451091968 46892494848 INP_ALL INP_ALL) && (cN 460064448 57148928 402915520 0x7ffffffff 32 32 6 L44 && r44.all (f44 6)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch7 : (((cN 29444015808 8640267776 20803748032 0x7ffffffff 32 32 6 L45 && r45.all (f45 6)) && (cN 29451202560 8647184384 20804018176 0x7fffffffffffffff 34905131040 37069658209 8 L46 && cT [(33,34),(31,34),(30,33),(28,34),(26,34),(22,33),(19,33),(18,33),(16,33),(14,33),(9,31),(8,30),(7,28),(6,22),(3,21),(2,19),(1,18),(0,16)] 251720655 29451202560 INP_ALL INP_ALL)) && ((cT [(33,34),(31,34),(30,33),(28,34),(27,28),(26,34),(22,33),(19,33),(18,33),(16,33),(15,16),(14,33),(10,31),(8,30),(7,27),(6,22),(4,21),(2,19),(1,18),(0,15)] 385971671 29451202560 INP_ALL INP_ALL && cT [(32,34),(26,28),(19,22),(18,22),(16,22),(14,22),(3,21),(2,19),(1,18),(0,16)] 16357847055 29451202560 INP_ALL INP_ALL) && (cN 29451093696 8647083520 20804010176 0xffffffffffffffff 142971416741920 151907113244769 8 L50 && cT [(4,22),(3,21),(1,19),(0,18)] 29444015835 29451093696 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch8 : (((cT [(30,31),(24,25),(18,19),(16,22),(15,21),(13,19),(12,18),(6,7)] 29444126400 29451093696 INP_ALL INP_ALL && cN 85196805 16777220 68419585 0xff 0 0 4 L53) && (r53.all (f53 4) && cT [(8,20),(6,18)] 83886405 85196805 (iA 4094) (iA 4094))) && ((cN 184549387 50331658 134217729 0xff 0 0 4 L55 && r55.all (f55 4)) && (cT [(25,27),(14,27),(13,25),(12,24),(2,3),(1,2)] 28679 184549387 (iA 4094) (iA 4094) && cT [(25,27),(15,27),(13,25),(12,24),(1,3)] 45067 184549387 (iA 4094) (iA 4094)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch9 : (((cN 151031817 16814088 134217729 0xff 0 0 4 L58 && r58.all (f58 4)) && (cN 234881934 33554958 201326976 0xfffff 32 33 5 L59 && r59.all (f59 5))) && ((cN 234939278 33604110 201335168 0x7ffffffff 32 33 7 L60 && cN 119275975 50855942 68420033 0x7ffffffff 32 33 6 L61) && (cN 187478720 52990464 134488256 0x7ffffffff 32 33 7 L62 && r62.all (f62 7)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch10 : (((cT [(3,21),(1,19),(0,18)] 184595147 187478720 (iA 4093) (iA 4093) && cN 255591375 52953614 202637761 0xffffffffffffffff 32 33 8 L64) && (cT [(24,25),(12,13),(6,7),(3,15),(2,14),(1,12),(0,1)] 218157901 234939278 (iA 4091) (iA 4094) && cT [(25,27),(24,25),(21,27),(19,25),(18,24),(13,15),(12,13),(3,12),(1,15),(0,13)] 2928640 184549387 (iA 4091) (iA 4094))) && ((cT [(25,27),(21,27),(20,25),(19,24),(14,15),(3,14),(1,15),(0,13)] 3727360 184549387 (iA 4091) (iA 4094) && cT [(26,27),(24,25),(12,13),(3,14),(1,12),(0,13)] 117469184 184549387 (iA 4091) (iA 4094)) && (cN 238608384 36225024 202383360 0xfffff 32 33 6 L69 && r69.all (f69 6)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch11 : (((cT [(26,27),(21,25),(20,26),(19,21),(18,27),(15,26),(14,26),(12,26),(2,25),(1,21),(0,15)] 1863687 238608384 (iA 4091) (iA 4091) && cT [(24,27),(21,24),(20,26),(19,25),(18,21),(12,15)] 119304192 238608384 (iA 4091) (iA 4091)) && (cN 119304199 50876422 68427777 0x7ffffffff 2080 2145 8 L72 && cN 255651840 53006336 202645504 0x7ffffffff 8521760 9320545 8 L73)) && ((cT [(21,27),(19,25),(18,24),(15,19),(13,21),(12,18),(3,19),(1,21),(0,18)] 2928640 184549387 (iA 4087) (iA 4094) && cT [(3,21),(1,19),(0,18)] 187432960 184549387 (iA 4087) (iA 4094)) && (cT [(25,27),(24,26),(20,27),(19,24),(15,24),(14,25),(13,27),(12,21),(9,20),(7,19),(6,14)] 184595136 238608384 (iA 4079) (iA 4091) && cT [(26,27),(24,26),(19,21),(18,20),(15,25),(14,24),(13,27),(9,15),(7,14),(6,13)] 187433664 238608384 (iA 4079) (iA 4091)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch12 : (((cT [(25,26),(24,26),(20,26),(18,25),(14,20),(13,18),(8,25),(7,26),(2,25),(0,26)] 100688256 85196805 (iA 4079) (iA 4094) && cN 234939264 33604096 201335168 0xfffff 32 33 6 L79) && (r79.all (f79 6) && cT [(24,25),(15,21),(14,20),(13,18),(9,21),(8,20),(7,18),(3,9),(2,8),(0,7)] 221511693 234939264 (iA 4079) (iA 4079))) && ((cN 251720640 50385408 201335232 0xfffffffff 32 32 7 L81 && r81.all (f81 7)) && (cN 255590415 52953102 202637313 0x7ffffffff 32 32 7 L82 && r82.all (f82 7)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch13 : (((cN 255591360 52953600 202637760 0x7ffffffff 32 32 7 L83 && r83.all (f83 7)) && (cT [(25,26),(20,26),(19,21),(18,26),(15,25),(14,21),(12,20),(9,19),(8,18),(6,15),(2,9),(1,15),(0,27)] 218157901 255590415 (iA 4031) (iA 4079) && cT [(26,27),(24,25),(15,27),(14,27),(13,27),(9,13),(7,26),(6,15),(3,14),(2,13),(0,7)] 218104653 234939264 (iA 4031) (iA 4079))) && ((cT [(13,27),(3,12),(1,24)] 50343939 184549387 (iA 4031) (iA 4094) && cT [(15,25),(12,24),(9,12),(3,24),(1,12),(0,6)] 151032384 184549387 (iA 4031) (iA 4094)) && (cN 251720655 50385422 201335233 0x7fffffffffffffff 8521760 9586849 9 L88 && cT [(24,25),(6,7),(3,15),(2,14),(1,12),(0,13)] 251720655 251720655 (iA 3967) (iA 4031)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch14 : (((cT [(26,27),(25,27),(21,27),(19,24),(18,20),(14,27),(13,26),(12,25),(9,12),(8,18),(7,9),(6,18),(2,24),(1,21),(0,9)] 1864135 255591360 (iA 3967) (iA 4079) && cT [(26,27),(25,26),(24,25),(21,25),(20,26),(19,25),(18,20),(15,18),(14,25),(12,19),(2,24),(1,12),(0,18)] 255651840 119304199 (iA 3967) (iA 4091)) && (cT [(26,27),(25,27),(24,27),(21,24),(20,25),(19,21),(18,25),(15,25),(14,19),(12,21),(2,27),(1,21),(0,15)] 119304199 255651840 (iA 3967) (iA 4091) && cT [(21,27),(19,24),(14,27),(13,21),(12,14),(9,14),(7,26),(6,20)] 119304640 255591360 (iA 3967) (iA 4079))) && ((cN 119304647 50876422 68428225 0xffffffffffffff 133152 137312 9 L94 && cT [(26,27),(15,25),(12,25),(3,12),(2,12),(1,3),(0,26)] 117440519 151031817 (iA 3839) (iA 4094)) && (cT [(26,27),(24,25),(15,24),(13,26),(12,24),(3,14),(0,26)] 117469184 151031817 (iA 3839) (iA 4094) && cT [(26,27),(14,25),(12,14),(3,14),(2,14),(1,14),(0,26)] 83906565 184549387 (iA 3839) (iA 4094)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch15 : (((cT [(24,26),(21,24),(19,24),(18,26),(14,26),(13,27),(12,19),(9,26),(7,21),(6,20),(3,19),(1,18),(0,14)] 184595147 255651840 (iA 3583) (iA 4091) && cT [(20,26),(19,24),(14,26),(13,27),(12,21),(9,26),(7,20),(6,14)] 187478720 255651840 (iA 3583) (iA 4091)) && (cT [(25,26),(24,26),(19,25),(14,21),(13,27),(9,21),(7,20),(6,19),(3,15),(1,14),(0,13)] 184550091 238608384 (iA 3583) (iA 4091) && cT [(24,25),(9,24),(7,27),(3,9),(1,3),(0,27)] 167772810 184549387 (iA 3583) (iA 4094))) && ((cN 251720655 50385422 201335233 0x7fffffffffffffff 32 32 9 L102 && r102.all (f102 9)) && (cN 251720655 50385422 201335233 0x7fffffffffffffff 32 32 9 LS103_0 && rS103_0.all (fS103_0 9)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch16 : (((((iA 3581)).all (fun a => ((iA 3583)).contains a) && cN 251720655 50385422 201335233 0x7fffffffffffffff 0 0 9 LS103_1) && (rS103_1.all (fS103_1 9) && cN 251720655 50385422 201335233 0x7fffffffffffffff 34905131040 38160447713 9 LS103_2)) && ((((iA 4093)).all (fun a => a == 63 || ((iA 4092)).contains a) && ((iA 4093)).all (fun a => a == 8726282760 || ((iA 3581)).contains a)) && (cT [(9,33),(8,32),(7,31)] 15267323904 234939264 (iA 4079) (iA 4079) && cT [(9,33),(8,32),(7,31),(6,30)] 16357847055 251720655 (iA 4063) (iA 4093)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch17 : (((cT [(31,33),(26,31),(24,33),(21,24),(20,30),(19,24),(18,33),(14,33),(13,27),(12,19),(3,19),(1,18),(0,14)] 11995754507 255651840 (iA 3583) (iA 4091) && cT [(27,28),(15,16),(9,10),(3,4)] 369190294 234939278 (iA 4094) (iA 4094)) && (cT [(27,28),(15,16),(9,10),(3,4)] 385971671 251720655 (iA 4093) (iA 4093) && cT [(27,28),(24,25),(15,16),(12,13),(9,10),(6,7),(4,16),(3,16),(2,14),(1,12),(0,1)] 352408917 234939278 (iA 4091) (iA 4094))) && ((cT [(30,34),(28,30),(26,28),(25,33),(24,33),(16,34),(14,16),(13,30),(12,30),(9,33),(8,34),(7,30),(4,16),(3,15),(2,16),(1,12),(0,1)] 27263078425 234939278 (iA 4091) (iA 4094) && cT [(33,34),(28,33),(26,28),(25,34),(24,34),(16,30),(15,33),(14,16),(13,15),(12,15),(10,16),(9,33),(8,34),(7,30),(6,12),(3,15),(2,16),(1,12)] 27263080000 234939278 (iA 4091) (iA 4094)) && (cT [(33,34),(31,33),(30,34),(28,31),(26,28),(16,30),(14,16),(9,33),(8,34),(7,31),(6,30)] 29444124672 251720640 (iA 4079) (iA 4079) && cT [(27,28),(15,16),(9,10)] 369190272 234939264 (iA 4079) (iA 4079)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch18 : (((cT [(30,33),(28,34),(26,28),(25,30),(24,30),(15,33),(14,34),(13,30),(10,34),(9,33),(8,34),(7,30),(6,7)] 27262977600 234939264 (iA 4079) (iA 4079) && cT [(31,34),(28,31),(26,28),(15,33),(14,34),(13,31),(10,34),(9,33),(8,34),(7,31)] 28353496704 234939264 (iA 4079) (iA 4079)) && (cN 453097152 50435584 402661568 0x7ffffffff 32 32 7 L116 && r116.all (f116 7))) && ((cN 29444015808 8640267776 20803748032 0x7ffffffff 32 32 7 L117 && cN 29444126400 8640370176 20803756224 0xffffffffffffffff 545392672 579475553 9 L118) && (r118.all (f118 9) && cN 32715696000 8623605248 24092090752 0x7fffffffffffffff 133152 141474 9 L119))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch19 : (((cT [(30,31),(24,25),(15,16),(14,16),(13,16),(7,16),(6,16),(4,15),(3,14),(2,13),(0,7)] 31625054045 32715696000 (iA 4079) (iA 4079) && cN 33806219200 8640386560 25165832640 M60_99 2080 2080 10 L121) && (r121.all (f121 10) && cT [(33,34),(31,33),(30,34),(28,31),(26,28),(16,30),(14,16),(9,33),(8,34),(7,31),(6,30),(2,4)] 29444124699 251720655 (iA 4063) (iA 4093))) && ((cT [(30,31),(28,33),(27,28),(26,30),(24,25),(16,33),(15,33),(14,33),(13,27),(9,15),(8,34),(7,28),(6,16),(4,15),(3,14),(2,13),(0,7)] 31625054045 32715696000 (iA 4031) (iA 4079) && cT [(27,28),(25,26),(20,26),(19,21),(18,26),(16,25),(14,21),(12,20),(10,19),(8,18),(6,16),(4,16),(3,4),(2,10),(1,16),(0,28)] 352408917 255590415 (iA 4031) (iA 4079)) && (cT [(30,34),(28,34),(26,30),(25,33),(21,28),(20,34),(18,28),(16,19),(15,18),(12,33),(4,15),(2,33),(1,15),(0,27)] 27263078425 255590415 (iA 4031) (iA 4079) && cN 31625172829 8606832156 23018340673 M60_99 8521760 9054368 10 L126))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch20 : (((r126.all (f126 10) && cT [(30,31),(24,25),(12,13),(6,7),(4,16),(3,15),(2,14),(1,13),(0,13)] 32715696030 31625172829 (iA 3967) (iA 4031)) && (cT [(27,28),(15,16),(9,10),(3,4)] 385971671 251720655 (iA 3071) (iA 3583) && cT [(31,34),(30,31),(28,30),(26,28),(20,34),(19,31),(18,30),(16,25),(14,25),(13,28),(12,24),(10,31),(8,31),(7,34),(6,30),(2,4),(1,4)] 20719940819 119304647 (iA 3071) (iA 3967))) && ((cN 117469191 50352134 67117057 0x3ffff 32 34 7 L130 && r130.all (f130 7)) && (((iA 3838)).all (fun a => ((iA 4094)).contains a) && cT [(24,25),(2,14),(1,12),(0,13)] 117469191 117469191 (iA 3835) (iA 3838)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch21 : (((cN 29127 20486 8641 0xfffff 32 33 5 L132 && r132.all (f132 5)) && (cN 117469639 50352134 67117505 0xfffffffff 32 34 8 L133 && cT [(8,32),(7,31),(6,30)] 7633661959 117469639 (iA 3807) (iA 3837))) && ((cT [(26,27),(14,15),(2,3)] 184594443 117469191 (iA 3582) (iA 3838) && cN 184595147 50369034 134226113 0x7ffffffff 8521760 9586849 9 L136) && (((iA 3582)).all (fun a => ((iA 3583)).contains a) && ((iA 3582)).all (fun a => ((iA 4094)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch22 : (((cT [(27,28),(15,16),(9,10),(3,4)] 318846163 184595147 (iA 3070) (iA 3582) && cN 520222687 50451998 469770689 M60_96 32 32 10 LS138_0) && (rS138_0.all (fS138_0 10) && cN 520222687 50451998 469770689 M60_96 32 32 10 LS138_1)) && ((rS138_1.all (fS138_1 10) && ((iA 4030)).all (fun a => ((iA 4031)).contains a)) && (cN 520222687 50451998 469770689 M60_96 32 32 10 LS138_2 && rS138_2.all (fS138_2 10)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch23 : (((((iA 3966)).all (fun a => ((iA 3967)).contains a) && cN 520222687 50451998 469770689 M60_96 32 34 10 LS138_3) && (rS138_3.all (fS138_3 10) && cN 520222687 50451998 469770689 M60_96 32 32 10 LS138_4)) && ((rS138_4.all (fS138_4 10) && cN 520222687 50451998 469770689 M60_96 0 0 10 LS138_5) && (rS138_5.all (fS138_5 10) && cN 520222687 50451998 469770689 M60_96 545392672 630610082 10 LS138_6))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch24 : (((((iA 4094)).all (fun a => a == 4032 || ((iA 4092)).contains a) && ((iA 4094)).all (fun a => a == 17452565520 || ((iA 3070)).contains a)) && (((iA 4094)).all (fun a => a == 4363141380 || ((iA 3838)).contains a) && ((iA 4094)).all (fun a => a == 2181570690 || ((iA 3966)).contains a))) && ((((iA 4094)).all (fun a => a == 1090785345 || ((iA 4030)).contains a) && ((iA 4094)).all (fun a => a == 8726282760 || ((iA 3582)).contains a)) && (cN 33806219231 8640386590 25165832641 M60_156 2080 2145 11 LS139_0 && rS139_0.all (fS139_0 11)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch25 : (((cN 33806219231 8640386590 25165832641 M60_156 32 32 11 LS139_1 && rS139_1.all (fS139_1 11)) && (cN 33806219231 8640386590 25165832641 M60_156 2080 2145 11 LS139_2 && rS139_2.all (fS139_2 11))) && ((cN 33806219231 8640386590 25165832641 M60_156 32 33 11 LS139_3 && rS139_3.all (fS139_3 11)) && (cN 33806219231 8640386590 25165832641 M60_156 32 33 11 LS139_4 && rS139_4.all (fS139_4 11)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch26 : (((cN 33806219231 8640386590 25165832641 M60_156 32 34 11 LS139_5 && rS139_5.all (fS139_5 11)) && (cN 33806219231 8640386590 25165832641 M60_156 32 33 11 LS139_6 && rS139_6.all (fS139_6 11))) && ((cN 33806219231 8640386590 25165832641 M60_156 32 35 11 LS139_7 && rS139_7.all (fS139_7 11)) && (cN 33806219231 8640386590 25165832641 M60_156 32 35 11 LS139_8 && rS139_8.all (fS139_8 11)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch27 : (((cN 33806219231 8640386590 25165832641 M60_156 142971416741920 169778540325026 11 LS139_9 && ((iA 3839)).all (fun a => a == 258048 || ((iA 3835)).contains a)) && (((iA 3839)).all (fun a => a == 63 || ((iA 3838)).contains a) && cN 33806219231 8640386590 25165832641 M60_156 32 32 11 LS139_12)) && ((rS139_12.all (fS139_12 11) && cN 33806219231 8640386590 25165832641 M60_156 8521760 9320675 11 LS139_13) && (cN 33806219231 8640386590 25165832641 M60_156 2233928386592 2582928566434 11 LS139_14 && (INP_ALL).all (fun a => a == 258048 || ((iA 4091)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch28 : ((((INP_ALL).all (fun a => a == 63 || ((iA 4094)).contains a) && (INP_ALL).all (fun a => a == 4363141380 || ((iA 3839)).contains a)) && ((INP_ALL).all (fun a => a == 17452565520 || ((iA 3071)).contains a) && (INP_ALL).all (fun a => a == 8726282760 || ((iA 3583)).contains a))) && (((INP_ALL).all (fun a => a == 2181570690 || ((iA 3967)).contains a) && (INP_ALL).all (fun a => a == 1090785345 || ((iA 4031)).contains a)) && ((INP_ALL).all (fun a => a == 67645734912 || ((iA 4063)).contains a) && (INP_ALL).all (fun a => a == 1056964608 || ((iA 4079)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch29 : ((((INP_ALL).all (fun a => a == 4032 || ((iA 4093)).contains a) && cT [(26,27),(25,29),(24,25),(20,29),(19,21),(18,26),(17,21),(15,20),(14,19),(13,18),(11,29),(9,17),(8,11),(7,27),(6,29),(5,27),(3,15),(2,9),(1,3),(0,27)] 771943342 255591375 (iA 2047) (iA 4093)) && (cT [(27,29),(26,29),(25,28),(24,25),(21,29),(20,21),(19,29),(18,26),(17,21),(16,20),(14,19),(13,18),(11,17),(10,29),(9,17),(8,11),(7,16),(6,29),(5,16),(4,28),(3,16),(2,10),(1,4),(0,28)] 906194358 255591375 (iA 2047) (iA 4093) && cT [(31,33),(29,31),(27,29),(26,31),(25,35),(24,25),(21,27),(20,32),(19,33),(18,26),(15,35),(14,27),(13,29),(9,17),(8,35),(7,27),(6,29),(5,27),(3,15),(2,33),(1,3),(0,27)] 50164064302 255591375 (iA 2047) (iA 4093))) && ((cT [(34,35),(33,35),(31,34),(27,29),(26,31),(25,33),(24,25),(21,35),(20,34),(19,27),(18,28),(16,35),(15,33),(13,29),(9,17),(8,35),(7,33),(6,29),(5,33),(4,27),(3,15),(2,33),(1,3),(0,27)] 63250341946 255591375 (iA 2047) (iA 4093) && cT [(33,34),(31,35),(29,33),(28,35),(26,31),(25,29),(24,25),(22,29),(21,33),(20,34),(19,22),(18,28),(17,21),(16,33),(15,21),(13,27),(9,17),(8,35),(7,23),(6,29),(3,15),(2,33),(1,21),(0,27)] 63265546240 255591375 (iA 2047) (iA 4093)) && (cT [(26,27),(24,29),(20,26),(19,25),(18,29),(11,19),(9,18),(8,29),(7,11),(6,11),(5,6),(3,7),(2,25),(0,7)] 771754926 119275975 (iA 2047) (iA 4093) && cT [(23,29),(19,24),(17,23),(13,27),(12,21),(9,17),(7,29),(6,23)] 732868608 187478720 (iA 2047) (iA 4093)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch30 : (((cT [(32,33),(29,35),(27,29),(26,31),(25,27),(24,25),(20,32),(19,33),(18,26),(8,35),(7,29),(6,29),(5,6),(3,27),(2,33),(1,3),(0,27)] 50163875886 119275975 (iA 2047) (iA 4093) && cT [(34,35),(33,34),(31,33),(29,35),(28,35),(27,29),(26,31),(25,27),(24,25),(20,34),(19,33),(18,28),(8,35),(7,29),(6,29),(5,6),(4,33),(3,27),(2,33),(1,3),(0,27)] 63250104378 119275975 (iA 2047) (iA 4093)) && (cT [(34,35),(33,34),(31,33),(29,35),(28,33),(27,29),(26,31),(25,27),(24,25),(23,33),(22,27),(21,27),(20,34),(19,22),(18,28),(8,35),(7,23),(6,29),(2,33),(1,21),(0,27)] 63265308672 119275975 (iA 2047) (iA 4093) && cT [(24,27),(17,27),(16,24),(15,16),(13,15),(12,17),(5,12),(4,17),(3,17),(1,5),(0,5)] 204850 151031817 (iA 2047) (iA 4094))) && ((cT [(23,27),(21,24),(19,21),(13,23),(12,21),(3,17),(0,23)] 11182080 151031817 (iA 2047) (iA 4094) && cT [(23,27),(22,24),(19,22),(17,22),(16,17),(15,16),(13,23),(12,22),(3,17),(0,23)] 13312000 151031817 (iA 2047) (iA 4094)) && (cN 61083749888 8596227584 52487522304 0x7ffffffff 32 32 4 L153 && r153.all (f153 4)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch31 : (((cT [(5,11),(4,10),(3,9)] 61083746360 61083749888 (iA 2047) (iA 2047) && cN 65446871100 8596226076 56850645024 0xfffffffffffffff 32 33 6 L155) && (r155.all (f155 6) && cT [(31,33),(29,35),(28,34),(27,31),(26,32),(25,27),(19,21),(1,3)] 58902183990 65446871100 (iA 2047) (iA 2047))) && ((cN 839065650 33751058 805314592 0xfffff 32 33 6 L157 && r157.all (f157 6)) && (((iA 2043)).all (fun a => ((iA 2047)).contains a) && cT [(24,28),(12,16),(5,29),(4,24),(1,25),(0,4)] 587345955 839065650 (iA 2043) (iA 2043)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch32 : (((cN 855846963 50532370 805314593 0x7ffffffff 32 33 8 L159 && cT [(31,33),(29,33),(27,35),(25,29),(23,33),(21,33),(19,27),(14,19),(13,31),(12,25),(8,23),(7,35),(6,29),(2,21),(1,33),(0,27)] 45812809728 29127 (iA 2039) (iA 3837)) && (cN 36516274176 655360 36515618816 0xff 0 0 4 L161 && r161.all (f161 4))) && ((cN 63265308672 8630304768 54635003904 0x7ffffffff 32 33 7 L162 && r162.all (f162 7)) && (cN 63265546240 8630534144 54635012096 0xffffffffffffffff 133152 149793 9 L163 && ((iA 2039)).all (fun a => ((iA 2047)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch33 : (((cT [(23,29),(19,25)] 37077786624 36516274176 (iA 2031) (iA 2039) && cN 45801971712 8623652864 37178318848 0xfffff 32 33 6 L165) && (r165.all (f165 6) && cN 46903767040 8643055616 38260711424 0xffffffffffffffff 2080 2146 9 L166)) && ((((iA 2031)).all (fun a => ((iA 2047)).contains a) && cT [(34,35),(33,34),(31,34),(28,35),(26,35),(23,34),(22,34),(19,34),(16,34),(14,34),(11,33),(9,31),(8,28),(7,23),(5,22),(3,21),(2,19),(1,16)] 771943342 63265546240 (iA 2046) (iA 2039)) && (cN 839068850 33752082 805316768 0xfffffffff 32 33 8 L168 && cT [(33,35),(31,33),(28,35),(27,28),(16,33),(15,16),(11,31),(10,27),(7,15)] 839068800 45801971712 (iA 2031) (iA 2031)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch34 : (((cN 906194358 33768470 872425888 0xffffffffffffffff 2080 2274 9 L170 && cT [(32,34),(26,28),(22,23),(19,23),(16,23),(14,23),(5,22),(3,21),(2,19),(1,16)] 50164064302 63265546240 (iA 2046) (iA 2039)) && (cT [(33,35),(31,35),(28,33),(27,33),(16,31),(15,31),(11,35),(10,33),(7,31),(3,4)] 45801971754 839068850 (iA 2043) (iA 2043) && cT [(32,35),(31,33),(28,32),(27,32),(16,31),(15,31),(11,35),(10,33),(8,32),(7,31),(3,4)] 50164064302 906194358 (iA 2031) (iA 2031))) && ((cT [(32,34),(26,28),(21,22),(5,23),(3,22),(2,21),(1,19)] 50163875886 63265308672 (iA 2046) (iA 2039) && cN 67628433470 8630304798 58998128672 M60_99 32 33 9 LS175_0) && (rS175_0.all (fS175_0 9) && cN 67628433470 8630304798 58998128672 M60_99 32 33 9 LS175_1))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch35 : (((rS175_1.all (fS175_1 9) && cN 67628433470 8630304798 58998128672 M60_99 0 0 9 LS175_2) && (rS175_2.all (fS175_2 9) && cN 67628433470 8630304798 58998128672 M60_99 0 0 9 LS175_3)) && ((rS175_3.all (fS175_3 9) && cN 67628433470 8630304798 58998128672 M60_99 0 0 9 LS175_4) && (rS175_4.all (fS175_4 9) && cN 67628433470 8630304798 58998128672 M60_99 545392672 579479714 9 LS175_5))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch36 : (((((iA 2047)).all (fun a => a == 2181570690 || ((iA 1919)).contains a) && ((iA 2047)).all (fun a => a == 17452565520 || ((iA 1023)).contains a)) && (((iA 2047)).all (fun a => a == 4363141380 || ((iA 1791)).contains a) && ((iA 2047)).all (fun a => a == 16515072 || ((iA 2039)).contains a))) && ((((iA 2047)).all (fun a => a == 63 || ((iA 2046)).contains a) && cT [(31,33),(28,34),(26,28),(22,31),(19,22),(16,19),(14,16),(9,33),(8,34),(7,31),(3,21),(2,22),(1,19)] 28360417280 234939278 (iA 4087) (iA 4094)) && (cN 58902405174 38486038 58863919136 M60_99 2080 2210 9 L177 && cN 67628687422 8630550558 58998136864 M60_156 32 33 11 LS178_0))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch37 : (((rS178_0.all (fS178_0 11) && cN 67628687422 8630550558 58998136864 M60_156 32 34 11 LS178_1) && (rS178_1.all (fS178_1 11) && cN 67628687422 8630550558 58998136864 M60_156 32 33 11 LS178_2)) && ((rS178_2.all (fS178_2 11) && cN 67628687422 8630550558 58998136864 M60_156 32 33 11 LS178_3) && (rS178_3.all (fS178_3 11) && cN 67628687422 8630550558 58998136864 M60_156 0 0 11 LS178_4))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch38 : (((rS178_4.all (fS178_4 11) && cN 67628687422 8630550558 58998136864 M60_156 0 0 11 LS178_5) && (rS178_5.all (fS178_5 11) && cN 67628687422 8630550558 58998136864 M60_156 0 0 11 LS178_6)) && ((rS178_6.all (fS178_6 11) && cN 67628687422 8630550558 58998136864 M60_156 0 0 11 LS178_7) && (rS178_7.all (fS178_7 11) && cN 67628687422 8630550558 58998136864 M60_156 545392672 612767906 11 LS178_8))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch39 : (((((iA 2015)).all (fun a => ((iA 2047)).contains a) && cN 67628687422 8630550558 58998136864 M60_156 8521760 8792226 11 LS178_9) && (q2KS178_9_1.all (fun s => !isGoalW 8630550558 s.ws) && ((iA 2047)).all (fun a => a == 67645734912 || ((iA 2015)).contains a))) && ((((iA 2047)).all (fun a => a == 8726282760 || ((iA 1535)).contains a) && ((iA 2047)).all (fun a => a == 1056964608 || ((iA 2031)).contains a)) && (((iA 2047)).all (fun a => a == 258048 || ((iA 2043)).contains a) && cT [(22,27),(19,25),(18,24),(16,19),(13,22),(12,18),(3,19),(1,22),(0,18)] 5058560 184549387 (iA 4087) (iA 4094)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch40 : (((cT [(27,28),(3,22),(1,19),(0,18)] 323747840 184549387 (iA 4087) (iA 4094) && cN 29451202560 8647184384 20804018176 0x7fffffffffffffff 34905131040 39251495201 9 L181) && (cN 63250345600 8623719936 54626625664 0x7fffffffffffffff 32 34 8 L182 && cN 67612184510 8623490590 58988693920 M60_96 32 34 9 L183)) && ((((iA 2045)).all (fun a => ((iA 2047)).contains a) && cN 67612438462 8623736350 58988702112 M60_156 0 0 11 LS184_0) && (rS184_0.all (fS184_0 11) && cN 67612438462 8623736350 58988702112 M60_156 0 0 11 LS184_1))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch41 : (((rS184_1.all (fS184_1 11) && cN 67612438462 8623736350 58988702112 M60_156 0 0 11 LS184_2) && (rS184_2.all (fS184_2 11) && cN 67612438462 8623736350 58988702112 M60_156 0 0 11 LS184_3)) && ((rS184_3.all (fS184_3 11) && cN 67612438462 8623736350 58988702112 M60_156 0 0 11 LS184_4) && (rS184_4.all (fS184_4 11) && cN 67612438462 8623736350 58988702112 M60_156 34905131040 39284254882 11 LS184_5))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch42 : (((q2KS184_5_0.all (fun s => !isGoalW 8623736350 s.ws) && q2KS184_5_10.all (fun s => !isGoalW 8623736350 s.ws)) && (((iA 2045)).all (fun a => a == 63 || ((iA 2044)).contains a) && ((iA 2045)).all (fun a => a == 4363141380 || ((iA 1789)).contains a))) && ((((iA 2045)).all (fun a => a == 8726282760 || ((iA 1533)).contains a) && ((iA 2045)).all (fun a => a == 67645734912 || ((iA 2013)).contains a)) && (((iA 2045)).all (fun a => a == 258048 || ((iA 2041)).contains a) && cT [(32,35),(26,29),(20,23),(14,17)] 32723558400 63265546240 (iA 3831) (iA 2039)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch43 : (((cN 68719476735 8647333406 60072143329 M60_323 32 35 13 LM4030 && okM 32 35 IM4030) && (cN 68719476735 8647333406 60072143329 M60_323 32 34 13 LM3966 && okM 32 34 IM3966)) && ((cN 68719476735 8647333406 60072143329 M60_323 32 37 13 LM3838 && okM 32 37 IM3838) && (cN 68719476735 8647333406 60072143329 M60_323 32 37 13 LM3582 && okM 32 37 IM3582))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch44 : (((cN 68719476735 8647333406 60072143329 M60_323 32 35 13 LM3070 && okM 32 35 IM3070) && (((iA 3070)).all (fun a => ((iA 3071)).contains a) && cN 68719476735 8647333406 60072143329 M60_323 32 35 13 LM2046)) && ((okM 32 35 IM2046 && cN 68719476735 8647333406 60072143329 M60_323 32 34 13 LM4094) && (okM 32 34 IM4094 && okM 32 35 IM4029))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch45 : (((((iA 4029)).all (fun a => ((iA 4031)).contains a) && okM 32 34 IM3965) && (((iA 3965)).all (fun a => ((iA 3967)).contains a) && cN 68719476735 8647333406 60072143329 M60_323 32 36 13 LM3837)) && ((okM 32 36 IM3837 && cN 68719476735 8647333406 60072143329 M60_323 32 36 13 LM3581) && (okM 32 36 IM3581 && cN 68719476735 8647333406 60072143329 M60_323 32 35 13 LM3069))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch46 : (((okM 32 35 IM3069 && ((iA 3069)).all (fun a => ((iA 3071)).contains a)) && (cN 68719476735 8647333406 60072143329 M60_323 32 33 13 LM2045 && okM 32 33 IM2045)) && ((cN 68719476735 8647333406 60072143329 M60_323 32 35 13 LM4093 && okM 32 35 IM4093) && (cN 68719476735 8647333406 60072143329 M60_323 32 34 13 LM4027 && okM 32 34 IM4027))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch47 : (((((iA 4027)).all (fun a => ((iA 4031)).contains a) && okM 32 34 IM3963) && (((iA 3963)).all (fun a => ((iA 3967)).contains a) && okM 32 37 IM3835)) && ((cN 68719476735 8647333406 60072143329 M60_323 32 36 13 LM3579 && okM 32 36 IM3579) && (((iA 3579)).all (fun a => ((iA 4091)).contains a) && okM 32 35 IM3067))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch48 : (((((iA 3067)).all (fun a => ((iA 3071)).contains a) && cN 68719476735 8647333406 60072143329 M60_323 32 36 13 LM2043) && (okM 32 36 IM2043 && cN 68719476735 8647333406 60072143329 M60_323 32 36 13 LM4091)) && ((okM 32 36 IM4091 && cN 68719476735 8647333406 60072143329 M60_323 32 35 13 LM4023) && (okM 32 35 IM4023 && ((iA 4023)).all (fun a => ((iA 4087)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch49 : (((okM 32 36 IM3959 && ((iA 3959)).all (fun a => ((iA 3967)).contains a)) && (cN 68719476735 8647333406 60072143329 M60_323 32 35 13 LM3831 && okM 32 35 IM3831)) && ((cN 68719476735 8647333406 60072143329 M60_323 32 36 13 LM3575 && okM 32 36 IM3575) && (((iA 3575)).all (fun a => ((iA 3583)).contains a) && okM 32 35 IM3063))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch50 : (((((iA 3063)).all (fun a => ((iA 4087)).contains a) && cN 68719476735 8647333406 60072143329 M60_323 32 35 13 LM2039) && (okM 32 35 IM2039 && okM 32 35 IM4087)) && ((okM 32 35 IM4015 && ((iA 4015)).all (fun a => ((iA 4079)).contains a)) && (cN 68719476735 8647333406 60072143329 M60_323 32 35 13 LM3951 && okM 32 35 IM3951))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch51 : (((((iA 3951)).all (fun a => ((iA 4079)).contains a) && okM 32 35 IM3823) && (((iA 3823)).all (fun a => ((iA 4079)).contains a) && okM 32 35 IM3567)) && ((((iA 3567)).all (fun a => ((iA 4079)).contains a) && okM 32 35 IM3055) && (((iA 3055)).all (fun a => ((iA 4079)).contains a) && cN 68719476735 8647333406 60072143329 M60_323 32 35 13 LM2031))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch52 : (((okM 32 35 IM2031 && okM 32 35 IM4079) && (okM 32 35 IM3999 && ((iA 3999)).all (fun a => ((iA 4031)).contains a))) && ((okM 32 34 IM3935 && ((iA 3935)).all (fun a => ((iA 3967)).contains a)) && (cN 68719476735 8647333406 60072143329 M60_323 32 36 13 LM3807 && okM 32 36 IM3807))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch53 : (((cN 68719476735 8647333406 60072143329 M60_323 32 36 13 LM3551 && okM 32 36 IM3551) && (((iA 3551)).all (fun a => ((iA 3583)).contains a) && okM 32 35 IM3039)) && ((((iA 3039)).all (fun a => ((iA 3071)).contains a) && cN 68719476735 8647333406 60072143329 M60_323 32 33 13 LM2015) && (okM 32 33 IM2015 && cN 68719476735 8647333406 60072143329 M60_323 32 35 13 LM4063))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch54 : (((okM 32 35 IM4063 && okM 32 35 IM4031) && (okM 32 34 IM3967 && cN 68719476735 8647333406 60072143329 M60_323 32 33 13 LM3839)) && ((okM 32 33 IM3839 && okM 32 36 IM3583) && (okM 32 35 IM3071 && okM 32 33 IM2047))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch55 : (((okM 32 33 IM4095 && true) && (true && true)) && ((true && true) && (true && true))) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o30 : r30.all (f30 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o46 : r46.all (f46 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o50 : r50.all (f50 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o60 : r60.all (f60 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o61 : r61.all (f61 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o64 : r64.all (f64 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o72 : r72.all (f72 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o73 : r73.all (f73 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eq88 : r88 = q88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j88_0 : (q88.take 1).all (f88 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j88_1 : ((q88.drop 1).take 1).all (f88 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j88_2 : ((q88.drop 2).take 2).all (f88 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j88_3 : (q88.drop 4).all (f88 9) = true := by decide +kernel
lemma oq88 : q88.all (f88 9) = true := all_first q88 (f88 9) 1 j88_0 (all_next q88 (f88 9) 1 1 j88_1 (all_next q88 (f88 9) 2 2 j88_2 j88_3))
lemma o88 : r88.all (f88 9) = true := all_of_eq eq88 oq88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eq94 : r94 = q94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g94 : q94.all (fun s => !isGoalW 50876422 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK94_0 : (K94.take 21).all (f94 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK94_1 : (K94.drop 21).all (f94 8) = true := by decide +kernel
lemma oK94 : K94.all (f94 8) = true := all_first K94 (f94 8) 21 jK94_0 jK94_1
lemma oq94 : q94.all (f94 9) = true := expand_refuteNB 119304647 50876422 68428225 0xffffffffffffff 133152 6 q94 g94 oK94
lemma o94 : r94.all (f94 9) = true := all_of_eq eq94 oq94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqS103_2 : rS103_2 = qS103_2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gS103_2 : qS103_2.all (fun s => !isGoalW 50385422 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS103_2_0 : (KS103_2.take 34).all (fS103_2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS103_2_1 : ((KS103_2.drop 34).take 26).all (fS103_2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS103_2_2 : ((KS103_2.drop 60).take 21).all (fS103_2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS103_2_3 : ((KS103_2.drop 81).take 14).all (fS103_2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS103_2_4 : ((KS103_2.drop 95).take 14).all (fS103_2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS103_2_5 : ((KS103_2.drop 109).take 23).all (fS103_2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS103_2_6 : (KS103_2.drop 132).all (fS103_2 8) = true := by decide +kernel
lemma oKS103_2 : KS103_2.all (fS103_2 8) = true := all_first KS103_2 (fS103_2 8) 34 jKS103_2_0 (all_next KS103_2 (fS103_2 8) 34 26 jKS103_2_1 (all_next KS103_2 (fS103_2 8) 60 21 jKS103_2_2 (all_next KS103_2 (fS103_2 8) 81 14 jKS103_2_3 (all_next KS103_2 (fS103_2 8) 95 14 jKS103_2_4 (all_next KS103_2 (fS103_2 8) 109 23 jKS103_2_5 jKS103_2_6)))))
lemma oqS103_2 : qS103_2.all (fS103_2 9) = true := expand_refuteNB 251720655 50385422 201335233 0x7fffffffffffffff 34905131040 6 qS103_2 gS103_2 oKS103_2
lemma oS103_2 : rS103_2.all (fS103_2 9) = true := all_of_eq eqS103_2 oqS103_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o117 : r117.all (f117 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o119 : r119.all (f119 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o133 : r133.all (f133 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eq136 : r136 = q136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g136 : q136.all (fun s => !isGoalW 50369034 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK136_0 : (K136.take 2).all (f136 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK136_1 : ((K136.drop 2).take 7).all (f136 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK136_2 : (K136.drop 9).all (f136 8) = true := by decide +kernel
lemma oK136 : K136.all (f136 8) = true := all_first K136 (f136 8) 2 jK136_0 (all_next K136 (f136 8) 2 7 jK136_1 jK136_2)
lemma oq136 : q136.all (f136 9) = true := expand_refuteNB 184595147 50369034 134226113 0x7ffffffff 8521760 6 q136 g136 oK136
lemma o136 : r136.all (f136 9) = true := all_of_eq eq136 oq136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqS138_6 : rS138_6 = qS138_6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gS138_6 : qS138_6.all (fun s => !isGoalW 50451998 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS138_6_0 : (KS138_6.take 8).all (fS138_6 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS138_6_1 : ((KS138_6.drop 8).take 12).all (fS138_6 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS138_6_2 : ((KS138_6.drop 20).take 12).all (fS138_6 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS138_6_3 : (KS138_6.drop 32).all (fS138_6 9) = true := by decide +kernel
lemma oKS138_6 : KS138_6.all (fS138_6 9) = true := all_first KS138_6 (fS138_6 9) 8 jKS138_6_0 (all_next KS138_6 (fS138_6 9) 8 12 jKS138_6_1 (all_next KS138_6 (fS138_6 9) 20 12 jKS138_6_2 jKS138_6_3))
lemma oqS138_6 : qS138_6.all (fS138_6 10) = true := expand_refuteNB 520222687 50451998 469770689 M60_96 545392672 7 qS138_6 gS138_6 oKS138_6
lemma oS138_6 : rS138_6.all (fS138_6 10) = true := all_of_eq eqS138_6 oqS138_6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqS139_9 : rS139_9 = qS139_9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gS139_9 : qS139_9.all (fun s => !isGoalW 8640386590 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS139_9_0 : (KS139_9.take 7).all (fS139_9 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS139_9_1 : ((KS139_9.drop 7).take 8).all (fS139_9 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS139_9_2 : ((KS139_9.drop 15).take 3).all (fS139_9 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS139_9_3 : ((KS139_9.drop 18).take 4).all (fS139_9 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS139_9_4 : ((KS139_9.drop 22).take 6).all (fS139_9 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS139_9_5 : ((KS139_9.drop 28).take 16).all (fS139_9 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS139_9_6 : (KS139_9.drop 44).all (fS139_9 10) = true := by decide +kernel
lemma oKS139_9 : KS139_9.all (fS139_9 10) = true := all_first KS139_9 (fS139_9 10) 7 jKS139_9_0 (all_next KS139_9 (fS139_9 10) 7 8 jKS139_9_1 (all_next KS139_9 (fS139_9 10) 15 3 jKS139_9_2 (all_next KS139_9 (fS139_9 10) 18 4 jKS139_9_3 (all_next KS139_9 (fS139_9 10) 22 6 jKS139_9_4 (all_next KS139_9 (fS139_9 10) 28 16 jKS139_9_5 jKS139_9_6)))))
lemma oqS139_9 : qS139_9.all (fS139_9 11) = true := expand_refuteNB 33806219231 8640386590 25165832641 M60_156 142971416741920 8 qS139_9 gS139_9 oKS139_9
lemma oS139_9 : rS139_9.all (fS139_9 11) = true := all_of_eq eqS139_9 oqS139_9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqS139_13 : rS139_13 = qS139_13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gS139_13 : qS139_13.all (fun s => !isGoalW 8640386590 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS139_13_0 : (KS139_13.take 20).all (fS139_13 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS139_13_1 : (KS139_13.drop 20).all (fS139_13 10) = true := by decide +kernel
lemma oKS139_13 : KS139_13.all (fS139_13 10) = true := all_first KS139_13 (fS139_13 10) 20 jKS139_13_0 jKS139_13_1
lemma oqS139_13 : qS139_13.all (fS139_13 11) = true := expand_refuteNB 33806219231 8640386590 25165832641 M60_156 8521760 8 qS139_13 gS139_13 oKS139_13
lemma oS139_13 : rS139_13.all (fS139_13 11) = true := all_of_eq eqS139_13 oqS139_13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqS139_14 : rS139_14 = qS139_14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gS139_14 : qS139_14.all (fun s => !isGoalW 8640386590 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS139_14_0 : (KS139_14.take 1).all (fS139_14 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS139_14_1 : ((KS139_14.drop 1).take 6).all (fS139_14 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS139_14_2 : ((KS139_14.drop 7).take 1).all (fS139_14 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS139_14_3 : ((KS139_14.drop 8).take 2).all (fS139_14 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS139_14_4 : ((KS139_14.drop 10).take 7).all (fS139_14 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS139_14_5 : ((KS139_14.drop 17).take 17).all (fS139_14 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS139_14_6 : (KS139_14.drop 34).all (fS139_14 10) = true := by decide +kernel
lemma oKS139_14 : KS139_14.all (fS139_14 10) = true := all_first KS139_14 (fS139_14 10) 1 jKS139_14_0 (all_next KS139_14 (fS139_14 10) 1 6 jKS139_14_1 (all_next KS139_14 (fS139_14 10) 7 1 jKS139_14_2 (all_next KS139_14 (fS139_14 10) 8 2 jKS139_14_3 (all_next KS139_14 (fS139_14 10) 10 7 jKS139_14_4 (all_next KS139_14 (fS139_14 10) 17 17 jKS139_14_5 jKS139_14_6)))))
lemma oqS139_14 : qS139_14.all (fS139_14 11) = true := expand_refuteNB 33806219231 8640386590 25165832641 M60_156 2233928386592 8 qS139_14 gS139_14 oKS139_14
lemma oS139_14 : rS139_14.all (fS139_14 11) = true := all_of_eq eqS139_14 oqS139_14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o159 : r159.all (f159 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eq163 : r163 = q163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g163 : q163.all (fun s => !isGoalW 8630534144 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK163_0 : (K163.take 9).all (f163 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK163_1 : (K163.drop 9).all (f163 8) = true := by decide +kernel
lemma oK163 : K163.all (f163 8) = true := all_first K163 (f163 8) 9 jK163_0 jK163_1
lemma oq163 : q163.all (f163 9) = true := expand_refuteNB 63265546240 8630534144 54635012096 0xffffffffffffffff 133152 6 q163 g163 oK163
lemma o163 : r163.all (f163 9) = true := all_of_eq eq163 oq163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o166 : r166.all (f166 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o168 : r168.all (f168 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eq170 : r170 = q170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g170 : q170.all (fun s => !isGoalW 33768470 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK170_0 : (K170.take 16).all (f170 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK170_1 : (K170.drop 16).all (f170 8) = true := by decide +kernel
lemma oK170 : K170.all (f170 8) = true := all_first K170 (f170 8) 16 jK170_0 jK170_1
lemma oq170 : q170.all (f170 9) = true := expand_refuteNB 906194358 33768470 872425888 0xffffffffffffffff 2080 6 q170 g170 oK170
lemma o170 : r170.all (f170 9) = true := all_of_eq eq170 oq170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqS175_5 : rS175_5 = qS175_5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gS175_5 : qS175_5.all (fun s => !isGoalW 8630304798 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS175_5_0 : (KS175_5.take 15).all (fS175_5 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS175_5_1 : ((KS175_5.drop 15).take 3).all (fS175_5 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS175_5_2 : ((KS175_5.drop 18).take 1).all (fS175_5 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS175_5_3 : ((KS175_5.drop 19).take 6).all (fS175_5 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS175_5_4 : ((KS175_5.drop 25).take 13).all (fS175_5 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS175_5_5 : ((KS175_5.drop 38).take 14).all (fS175_5 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS175_5_6 : ((KS175_5.drop 52).take 2).all (fS175_5 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS175_5_7 : ((KS175_5.drop 54).take 4).all (fS175_5 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS175_5_8 : ((KS175_5.drop 58).take 10).all (fS175_5 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS175_5_9 : ((KS175_5.drop 68).take 5).all (fS175_5 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS175_5_10 : (KS175_5.drop 73).all (fS175_5 8) = true := by decide +kernel
lemma oKS175_5 : KS175_5.all (fS175_5 8) = true := all_first KS175_5 (fS175_5 8) 15 jKS175_5_0 (all_next KS175_5 (fS175_5 8) 15 3 jKS175_5_1 (all_next KS175_5 (fS175_5 8) 18 1 jKS175_5_2 (all_next KS175_5 (fS175_5 8) 19 6 jKS175_5_3 (all_next KS175_5 (fS175_5 8) 25 13 jKS175_5_4 (all_next KS175_5 (fS175_5 8) 38 14 jKS175_5_5 (all_next KS175_5 (fS175_5 8) 52 2 jKS175_5_6 (all_next KS175_5 (fS175_5 8) 54 4 jKS175_5_7 (all_next KS175_5 (fS175_5 8) 58 10 jKS175_5_8 (all_next KS175_5 (fS175_5 8) 68 5 jKS175_5_9 jKS175_5_10)))))))))
lemma oqS175_5 : qS175_5.all (fS175_5 9) = true := expand_refuteNB 67628433470 8630304798 58998128672 M60_99 545392672 6 qS175_5 gS175_5 oKS175_5
lemma oS175_5 : rS175_5.all (fS175_5 9) = true := all_of_eq eqS175_5 oqS175_5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eq177 : r177 = q177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g177 : q177.all (fun s => !isGoalW 38486038 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK177_0 : (K177.take 17).all (f177 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK177_1 : (K177.drop 17).all (f177 8) = true := by decide +kernel
lemma oK177 : K177.all (f177 8) = true := all_first K177 (f177 8) 17 jK177_0 jK177_1
lemma oq177 : q177.all (f177 9) = true := expand_refuteNB 58902405174 38486038 58863919136 M60_99 2080 6 q177 g177 oK177
lemma o177 : r177.all (f177 9) = true := all_of_eq eq177 oq177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqS178_8 : rS178_8 = qS178_8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gS178_8 : qS178_8.all (fun s => !isGoalW 8630550558 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS178_8_0 : (KS178_8.take 2).all (fS178_8 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS178_8_1 : ((KS178_8.drop 2).take 1).all (fS178_8 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS178_8_2 : ((KS178_8.drop 3).take 2).all (fS178_8 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS178_8_3 : ((KS178_8.drop 5).take 1).all (fS178_8 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS178_8_4 : ((KS178_8.drop 6).take 1).all (fS178_8 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS178_8_5 : (KS178_8.drop 7).all (fS178_8 10) = true := by decide +kernel
lemma oKS178_8 : KS178_8.all (fS178_8 10) = true := all_first KS178_8 (fS178_8 10) 2 jKS178_8_0 (all_next KS178_8 (fS178_8 10) 2 1 jKS178_8_1 (all_next KS178_8 (fS178_8 10) 3 2 jKS178_8_2 (all_next KS178_8 (fS178_8 10) 5 1 jKS178_8_3 (all_next KS178_8 (fS178_8 10) 6 1 jKS178_8_4 jKS178_8_5))))
lemma oqS178_8 : qS178_8.all (fS178_8 11) = true := expand_refuteNB 67628687422 8630550558 58998136864 M60_156 545392672 8 qS178_8 gS178_8 oKS178_8
lemma oS178_8 : rS178_8.all (fS178_8 11) = true := all_of_eq eqS178_8 oqS178_8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqS178_9 : rS178_9 = qS178_9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gS178_9 : qS178_9.all (fun s => !isGoalW 8630550558 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS178_9_0 : (KS178_9.take 6).all (fS178_9 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS178_9_1_0 : (K2KS178_9_1.take 22).all (fS178_9 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS178_9_1_1 : (K2KS178_9_1.drop 22).all (fS178_9 9) = true := by decide +kernel
lemma oK2KS178_9_1 : K2KS178_9_1.all (fS178_9 9) = true := all_first K2KS178_9_1 (fS178_9 9) 22 jK2KS178_9_1_0 jK2KS178_9_1_1
lemma jKS178_9_1 : ((KS178_9.drop 6).take 1).all (fS178_9 10) = true := expand_refuteNB 67628687422 8630550558 58998136864 M60_156 8521760 7 q2KS178_9_1 (m2 mBatch39) oK2KS178_9_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS178_9_2 : ((KS178_9.drop 7).take 7).all (fS178_9 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS178_9_3 : ((KS178_9.drop 14).take 5).all (fS178_9 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS178_9_4 : ((KS178_9.drop 19).take 5).all (fS178_9 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS178_9_5 : ((KS178_9.drop 24).take 6).all (fS178_9 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS178_9_6 : ((KS178_9.drop 30).take 6).all (fS178_9 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS178_9_7 : (KS178_9.drop 36).all (fS178_9 10) = true := by decide +kernel
lemma oKS178_9 : KS178_9.all (fS178_9 10) = true := all_first KS178_9 (fS178_9 10) 6 jKS178_9_0 (all_next KS178_9 (fS178_9 10) 6 1 jKS178_9_1 (all_next KS178_9 (fS178_9 10) 7 7 jKS178_9_2 (all_next KS178_9 (fS178_9 10) 14 5 jKS178_9_3 (all_next KS178_9 (fS178_9 10) 19 5 jKS178_9_4 (all_next KS178_9 (fS178_9 10) 24 6 jKS178_9_5 (all_next KS178_9 (fS178_9 10) 30 6 jKS178_9_6 jKS178_9_7))))))
lemma oqS178_9 : qS178_9.all (fS178_9 11) = true := expand_refuteNB 67628687422 8630550558 58998136864 M60_156 8521760 8 qS178_9 gS178_9 oKS178_9
lemma oS178_9 : rS178_9.all (fS178_9 11) = true := all_of_eq eqS178_9 oqS178_9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eq181 : r181 = q181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j181_0 : (q181.take 1).all (f181 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j181_1 : ((q181.drop 1).take 2).all (f181 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j181_2 : ((q181.drop 3).take 1).all (f181 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j181_3 : (q181.drop 4).all (f181 9) = true := by decide +kernel
lemma oq181 : q181.all (f181 9) = true := all_first q181 (f181 9) 1 j181_0 (all_next q181 (f181 9) 1 2 j181_1 (all_next q181 (f181 9) 3 1 j181_2 j181_3))
lemma o181 : r181.all (f181 9) = true := all_of_eq eq181 oq181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o182 : r182.all (f182 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o183 : r183.all (f183 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqS184_5 : rS184_5 = qS184_5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gS184_5 : qS184_5.all (fun s => !isGoalW 8623736350 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS184_5_0_0 : (K2KS184_5_0.take 15).all (fS184_5 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS184_5_0_1 : ((K2KS184_5_0.drop 15).take 4).all (fS184_5 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS184_5_0_2 : (K2KS184_5_0.drop 19).all (fS184_5 9) = true := by decide +kernel
lemma oK2KS184_5_0 : K2KS184_5_0.all (fS184_5 9) = true := all_first K2KS184_5_0 (fS184_5 9) 15 jK2KS184_5_0_0 (all_next K2KS184_5_0 (fS184_5 9) 15 4 jK2KS184_5_0_1 jK2KS184_5_0_2)
lemma jKS184_5_0 : (KS184_5.take 1).all (fS184_5 10) = true := expand_refuteNB 67612438462 8623736350 58988702112 M60_156 34905131040 7 q2KS184_5_0 (m0 mBatch42) oK2KS184_5_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS184_5_1 : ((KS184_5.drop 1).take 1).all (fS184_5 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS184_5_2 : ((KS184_5.drop 2).take 1).all (fS184_5 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS184_5_3 : ((KS184_5.drop 3).take 1).all (fS184_5 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS184_5_4 : ((KS184_5.drop 4).take 2).all (fS184_5 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS184_5_5 : ((KS184_5.drop 6).take 1).all (fS184_5 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS184_5_6 : ((KS184_5.drop 7).take 2).all (fS184_5 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS184_5_7 : ((KS184_5.drop 9).take 1).all (fS184_5 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS184_5_8 : ((KS184_5.drop 10).take 1).all (fS184_5 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS184_5_9 : ((KS184_5.drop 11).take 1).all (fS184_5 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS184_5_10_0 : (K2KS184_5_10.take 2).all (fS184_5 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS184_5_10_1 : (K2KS184_5_10.drop 2).all (fS184_5 9) = true := by decide +kernel
lemma oK2KS184_5_10 : K2KS184_5_10.all (fS184_5 9) = true := all_first K2KS184_5_10 (fS184_5 9) 2 jK2KS184_5_10_0 jK2KS184_5_10_1
lemma jKS184_5_10 : ((KS184_5.drop 12).take 1).all (fS184_5 10) = true := expand_refuteNB 67612438462 8623736350 58988702112 M60_156 34905131040 7 q2KS184_5_10 (m1 mBatch42) oK2KS184_5_10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS184_5_11 : ((KS184_5.drop 13).take 2).all (fS184_5 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS184_5_12 : (KS184_5.drop 15).all (fS184_5 10) = true := by decide +kernel
lemma oKS184_5 : KS184_5.all (fS184_5 10) = true := all_first KS184_5 (fS184_5 10) 1 jKS184_5_0 (all_next KS184_5 (fS184_5 10) 1 1 jKS184_5_1 (all_next KS184_5 (fS184_5 10) 2 1 jKS184_5_2 (all_next KS184_5 (fS184_5 10) 3 1 jKS184_5_3 (all_next KS184_5 (fS184_5 10) 4 2 jKS184_5_4 (all_next KS184_5 (fS184_5 10) 6 1 jKS184_5_5 (all_next KS184_5 (fS184_5 10) 7 2 jKS184_5_6 (all_next KS184_5 (fS184_5 10) 9 1 jKS184_5_7 (all_next KS184_5 (fS184_5 10) 10 1 jKS184_5_8 (all_next KS184_5 (fS184_5 10) 11 1 jKS184_5_9 (all_next KS184_5 (fS184_5 10) 12 1 jKS184_5_10 (all_next KS184_5 (fS184_5 10) 13 2 jKS184_5_11 jKS184_5_12)))))))))))
lemma oqS184_5 : qS184_5.all (fS184_5 11) = true := expand_refuteNB 67612438462 8623736350 58988702112 M60_156 34905131040 8 qS184_5 gS184_5 oKS184_5
lemma oS184_5 : rS184_5.all (fS184_5 11) = true := all_of_eq eqS184_5 oqS184_5

lemma s0 : SubRefuteFromNB 10907811840 INP_ALL 3 := prove_submatSRNB (m0 mBatch0) ball_nil (m1 mBatch0)
lemma s1 : SubRefuteFromNB 28679 INP_ALL 3 := transportAFastNB [(31,33),(27,31),(25,33),(21,33),(19,25),(14,33),(13,31),(12,27),(2,25),(1,21),(0,19)] (m2 mBatch0) s0
lemma s2 : SubRefuteFromNB 5058560 INP_ALL 3 := transportAFastNB [(31,33),(27,31),(25,33),(22,33),(21,22),(19,27),(18,31),(16,27),(13,25),(12,21)] (m3 mBatch0) s0
lemma s3 : SubRefuteFromNB 13312000 INP_ALL 3 := transportAFastNB [(27,33),(25,27),(23,33),(22,31),(21,22),(19,25),(17,27),(16,25),(13,21)] (m4 mBatch0) s0
lemma s4 : SubRefuteFromNB 167772810 INP_ALL 3 := transportAFastNB [(9,33),(7,31),(3,21),(1,19)] (m5 mBatch0) s0
lemma s5 : SubRefuteFromNB 187432960 INP_ALL 3 := transportAFastNB [(24,33),(21,25),(18,31)] (m6 mBatch0) s0
lemma s6 : SubRefuteFromNB 11995709440 INP_ALL 3 := prove_submatSRNB (m7 mBatch0) ball_nil (m0 mBatch1)
lemma s7 : SubRefuteFromNB 704815104 INP_ALL 3 := transportAFastNB [(31,33),(29,33),(27,30),(25,31),(24,30),(17,31),(15,30),(13,24)] (m1 mBatch1) s6
lemma s8 : SubRefuteFromNB 53700403200 INP_ALL 4 := prove_submatSRNB (m2 mBatch1) (bc s3 ball_nil) (m3 mBatch1)
lemma s9 : SubRefuteFromNB 117440967 INP_ALL 4 := transportAFastNB [(26,35),(25,34),(24,31),(23,26),(22,25),(19,24),(8,23),(7,22),(6,19),(2,17),(1,16),(0,13)] (m4 mBatch1) s8
lemma s10 : SubRefuteFromNB 61083746304 INP_ALL 3 := prove_submatSRNB (m5 mBatch1) ball_nil (m6 mBatch1)
lemma s11 : SubRefuteFromNB 61069069824 INP_ALL 3 := transportAFastNB [(11,23),(10,22),(9,21)] (m7 mBatch1) s10
lemma s12 : SubRefuteFromNB 11998593024 INP_ALL 5 := prove_submatSRNB (m0 mBatch2) (bc s5 ball_nil) (m1 mBatch2)
lemma s13 : SubRefuteFromNB 184550091 INP_ALL 5 := transportAFastNB [(9,33),(7,31),(6,30),(3,21),(1,19),(0,18)] (m2 mBatch2) s12
lemma s14 : SubRefuteFromNB 184595136 INP_ALL 5 := transportAFastNB [(24,25),(21,33),(19,30),(18,31),(15,33),(13,31),(12,30),(9,21),(7,19),(6,18)] (m3 mBatch2) s12
lemma s15 : SubRefuteFromNB 187433664 INP_ALL 5 := transportAFastNB [(9,33),(7,31),(6,30)] (m4 mBatch2) s12
lemma s16 : SubRefuteFromNB 637689894 INP_ALL 5 := transportAFastNB [(30,33),(29,33),(27,30),(26,31),(25,27),(24,30),(18,21),(17,30),(14,27),(13,24),(5,21),(2,19),(1,18)] (m5 mBatch2) s12
lemma s17 : SubRefuteFromNB 852172800 INP_ALL 5 := transportAFastNB [(30,33),(29,33),(28,31),(27,30),(25,27),(23,30),(22,27),(21,22),(19,22),(18,23),(17,24),(16,21),(13,18)] (m6 mBatch2) s12
lemma s18 : SubRefuteFromNB 11995754496 INP_ALL 5 := transportAFastNB [(30,31),(24,25),(18,19),(15,21),(13,19),(12,18)] (m7 mBatch2) s12
lemma s19 : SubRefuteFromNB 323825664 INP_ALL 5 := prove_submatSRNB (m0 mBatch3) (bc s2 ball_nil) (m1 mBatch3)
lemma s20 : SubRefuteFromNB 187478016 INP_ALL 5 := transportAFastNB [(27,28),(21,22),(15,16)] (m2 mBatch3) s19
lemma s21 : SubRefuteFromNB 45801971712 INP_ALL 5 := prove_submatSRNB (m3 mBatch3) (bc s7 ball_nil) (m4 mBatch3)
lemma s22 : SubRefuteFromNB 218104653 INP_ALL 5 := transportAFastNB [(31,33),(29,35),(26,35),(25,33),(24,33),(15,17),(9,31),(8,29),(6,25),(3,17),(2,15),(0,13)] (m5 mBatch3) s21
lemma s23 : SubRefuteFromNB 234939264 INP_ALL 5 := transportAFastNB [(31,33),(29,35),(26,35),(17,33),(14,33),(9,31),(8,29),(7,17)] (m6 mBatch3) s21
lemma s24 : SubRefuteFromNB 369190272 INP_ALL 5 := transportAFastNB [(33,35),(29,33),(28,35),(27,28),(26,33),(17,29),(16,31),(15,16),(14,29),(10,27),(8,17),(7,15)] (m7 mBatch3) s21
lemma s25 : SubRefuteFromNB 704817792 INP_ALL 5 := transportAFastNB [(11,35),(9,33),(7,31)] (m0 mBatch4) s21
lemma s26 : SubRefuteFromNB 14176747533 INP_ALL 5 := transportAFastNB [(32,35),(30,31),(26,29),(24,25),(15,17),(3,17),(2,15),(0,13)] (m1 mBatch4) s21
lemma s27 : SubRefuteFromNB 27262977600 INP_ALL 5 := transportAFastNB [(34,35),(30,31),(28,29),(24,25),(10,17),(9,15),(6,13)] (m2 mBatch4) s21
lemma s28 : SubRefuteFromNB 27269529600 INP_ALL 5 := transportAFastNB [(34,35),(30,31),(28,29),(24,25),(17,22),(15,21),(13,18)] (m3 mBatch4) s21
lemma s29 : SubRefuteFromNB 28353601536 INP_ALL 5 := transportAFastNB [(34,35),(28,29),(16,17)] (m4 mBatch4) s21
lemma s30 : SubRefuteFromNB 54539264000 INP_ALL 6 := prove_submatSRNB (m5 mBatch4) (bc s17 ball_nil) o30
lemma s31 : SubRefuteFromNB 20724843712 INP_ALL 6 := transportAFastNB [(31,34),(30,35),(28,29),(25,29),(24,29),(19,22),(18,23),(17,24),(16,25),(13,28),(10,17),(7,16),(6,13)] (m6 mBatch4) s30
lemma s32 : SubRefuteFromNB 40812306470 INP_ALL 6 := transportAFastNB [(32,34),(28,29),(25,28),(23,25),(20,29),(19,28),(16,28),(14,28),(5,25),(2,22),(1,16)] (m7 mBatch4) s30
lemma s33 : SubRefuteFromNB 54526156850 INP_ALL 6 := transportAFastNB [(5,23),(4,22),(1,19)] (m0 mBatch5) s30
lemma s34 : SubRefuteFromNB 20724920320 INP_ALL 6 := prove_submatSRNB (m1 mBatch5) (bc s19 ball_nil) (m2 mBatch5)
lemma s35 : SubRefuteFromNB 117469639 INP_ALL 6 := transportAFastNB [(31,34),(30,31),(28,34),(26,34),(22,31),(19,31),(18,31),(16,31),(14,31),(8,30),(7,28),(6,22),(2,19),(1,18),(0,16)] (m3 mBatch5) s34
lemma s36 : SubRefuteFromNB 28360417280 INP_ALL 6 := prove_submatSRNB (m4 mBatch5) (bc s29 ball_nil) (m5 mBatch5)
lemma s37 : SubRefuteFromNB 27269632000 INP_ALL 6 := transportAFastNB [(30,31),(24,25),(18,19),(16,22),(15,21),(13,18),(12,13)] (m6 mBatch5) s36
lemma s38 : SubRefuteFromNB 28360312448 INP_ALL 6 := transportAFastNB [(10,16),(9,15),(7,13)] (m7 mBatch5) s36
lemma s39 : SubRefuteFromNB 46892494848 INP_ALL 6 := prove_submatSRNB (m0 mBatch6) (bc s18 ball_nil) (m1 mBatch6)
lemma s40 : SubRefuteFromNB 251659215 INP_ALL 6 := transportAFastNB [(31,35),(29,35),(26,35),(24,25),(15,17),(12,13),(9,33),(8,31),(7,30),(6,29),(3,17),(2,15),(1,13),(0,12)] (m2 mBatch6) s39
lemma s41 : SubRefuteFromNB 251720640 INP_ALL 6 := transportAFastNB [(33,35),(31,35),(30,33),(29,35),(26,35),(17,33),(14,33),(9,31),(8,30),(7,29),(6,17)] (m3 mBatch6) s39
lemma s42 : SubRefuteFromNB 29444124672 INP_ALL 6 := transportAFastNB [(34,35),(28,29),(16,17)] (m4 mBatch6) s39
lemma s43 : SubRefuteFromNB 29451091968 INP_ALL 6 := transportAFastNB [(34,35),(30,31),(28,29),(24,25),(18,19),(17,22),(15,21),(13,18),(12,19)] (m5 mBatch6) s39
lemma s44 : SubRefuteFromNB 460064448 INP_ALL 6 := prove_submatSRNB (m6 mBatch6) (bc s15 ball_nil) (m7 mBatch6)
lemma s45 : SubRefuteFromNB 29444015808 INP_ALL 6 := prove_submatSRNB (m0 mBatch7) (bc s27 ball_nil) (m1 mBatch7)
lemma s46 : SubRefuteFromNB 29451202560 INP_ALL 8 := prove_submatSRNB (m2 mBatch7) (bc s42 (bc s43 (bc s34 (bc s37 (bc s36 (bc s20 ball_nil)))))) o46
lemma s47 : SubRefuteFromNB 251720655 INP_ALL 8 := transportAFastNB [(33,34),(31,34),(30,33),(28,34),(26,34),(22,33),(19,33),(18,33),(16,33),(14,33),(9,31),(8,30),(7,28),(6,22),(3,21),(2,19),(1,18),(0,16)] (m3 mBatch7) s46
lemma s48 : SubRefuteFromNB 385971671 INP_ALL 8 := transportAFastNB [(33,34),(31,34),(30,33),(28,34),(27,28),(26,34),(22,33),(19,33),(18,33),(16,33),(15,16),(14,33),(10,31),(8,30),(7,27),(6,22),(4,21),(2,19),(1,18),(0,15)] (m4 mBatch7) s46
lemma s49 : SubRefuteFromNB 16357847055 INP_ALL 8 := transportAFastNB [(32,34),(26,28),(19,22),(18,22),(16,22),(14,22),(3,21),(2,19),(1,18),(0,16)] (m5 mBatch7) s46
lemma s50 : SubRefuteFromNB 29451093696 INP_ALL 8 := prove_submatSRNB (m6 mBatch7) (bc s44 (bc s45 (bc s43 (bc s31 (bc s38 (bc s15 (bc s27 (bc s12 ball_nil)))))))) o50
lemma s51 : SubRefuteFromNB 29444015835 INP_ALL 8 := transportAFastNB [(4,22),(3,21),(1,19),(0,18)] (m7 mBatch7) s50
lemma s52 : SubRefuteFromNB 29444126400 INP_ALL 8 := transportAFastNB [(30,31),(24,25),(18,19),(16,22),(15,21),(13,19),(12,18),(6,7)] (m0 mBatch8) s50
lemma s53 : SubRefuteFromNB 85196805 (iA 4094) 4 := prove_submatSRNB (m1 mBatch8) ball_nil (m2 mBatch8)
lemma s54 : SubRefuteFromNB 83886405 (iA 4094) 4 := transportAFastNB [(8,20),(6,18)] (m3 mBatch8) s53
lemma s55 : SubRefuteFromNB 184549387 (iA 4094) 4 := prove_submatSRNB (m4 mBatch8) ball_nil (m5 mBatch8)
lemma s56 : SubRefuteFromNB 28679 (iA 4094) 4 := transportAFastNB [(25,27),(14,27),(13,25),(12,24),(2,3),(1,2)] (m6 mBatch8) s55
lemma s57 : SubRefuteFromNB 45067 (iA 4094) 4 := transportAFastNB [(25,27),(15,27),(13,25),(12,24),(1,3)] (m7 mBatch8) s55
lemma s58 : SubRefuteFromNB 151031817 (iA 4094) 4 := prove_submatSRNB (m0 mBatch9) ball_nil (m1 mBatch9)
lemma s59 : SubRefuteFromNB 234881934 (iA 4094) 5 := prove_submatSRNB (m2 mBatch9) (bc (sF 4094 s4) ball_nil) (m3 mBatch9)
lemma s60 : SubRefuteFromNB 234939278 (iA 4094) 7 := prove_submatSRNB (m4 mBatch9) (bc s59 ball_nil) o60
lemma s61 : SubRefuteFromNB 119275975 (iA 4093) 6 := prove_submatSRNB (m5 mBatch9) (bc (sF 4093 s9) ball_nil) o61
lemma s62 : SubRefuteFromNB 187478720 (iA 4093) 7 := prove_submatSRNB (m6 mBatch9) (bc (sF 4093 s14) ball_nil) (m7 mBatch9)
lemma s63 : SubRefuteFromNB 184595147 (iA 4093) 7 := transportAFastNB [(3,21),(1,19),(0,18)] (m0 mBatch10) s62
lemma s64 : SubRefuteFromNB 255591375 (iA 4093) 8 := prove_submatSRNB (m1 mBatch10) (bc (sF 4093 s40) ball_nil) o64
lemma s65 : SubRefuteFromNB 218157901 (iA 4091) 7 := transportAFastNB [(24,25),(12,13),(6,7),(3,15),(2,14),(1,12),(0,1)] (m2 mBatch10) s60
lemma s66 : SubRefuteFromNB 2928640 (iA 4091) 4 := transportAFastNB [(25,27),(24,25),(21,27),(19,25),(18,24),(13,15),(12,13),(3,12),(1,15),(0,13)] (m3 mBatch10) s55
lemma s67 : SubRefuteFromNB 3727360 (iA 4091) 4 := transportAFastNB [(25,27),(21,27),(20,25),(19,24),(14,15),(3,14),(1,15),(0,13)] (m4 mBatch10) s55
lemma s68 : SubRefuteFromNB 117469184 (iA 4091) 4 := transportAFastNB [(26,27),(24,25),(12,13),(3,14),(1,12),(0,13)] (m5 mBatch10) s55
lemma s69 : SubRefuteFromNB 238608384 (iA 4091) 6 := prove_submatSRNB (m6 mBatch10) (bc s67 ball_nil) (m7 mBatch10)
lemma s70 : SubRefuteFromNB 1863687 (iA 4091) 6 := transportAFastNB [(26,27),(21,25),(20,26),(19,21),(18,27),(15,26),(14,26),(12,26),(2,25),(1,21),(0,15)] (m0 mBatch11) s69
lemma s71 : SubRefuteFromNB 119304192 (iA 4091) 6 := transportAFastNB [(24,27),(21,24),(20,26),(19,25),(18,21),(12,15)] (m1 mBatch11) s69
lemma s72 : SubRefuteFromNB 119304199 (iA 4091) 8 := prove_submatSRNB (m2 mBatch11) (bc s70 (bc s71 ball_nil)) o72
lemma s73 : SubRefuteFromNB 255651840 (iA 4091) 8 := prove_submatSRNB (m3 mBatch11) (bc s71 (bc s69 (bc s66 (bc s68 ball_nil)))) o73
lemma s74 : SubRefuteFromNB 2928640 (iA 4087) 4 := transportAFastNB [(21,27),(19,25),(18,24),(15,19),(13,21),(12,18),(3,19),(1,21),(0,18)] (m4 mBatch11) s55
lemma s75 : SubRefuteFromNB 187432960 (iA 4087) 4 := transportAFastNB [(3,21),(1,19),(0,18)] (m5 mBatch11) s55
lemma s76 : SubRefuteFromNB 184595136 (iA 4079) 6 := transportAFastNB [(25,27),(24,26),(20,27),(19,24),(15,24),(14,25),(13,27),(12,21),(9,20),(7,19),(6,14)] (m6 mBatch11) s69
lemma s77 : SubRefuteFromNB 187433664 (iA 4079) 6 := transportAFastNB [(26,27),(24,26),(19,21),(18,20),(15,25),(14,24),(13,27),(9,15),(7,14),(6,13)] (m7 mBatch11) s69
lemma s78 : SubRefuteFromNB 100688256 (iA 4079) 4 := transportAFastNB [(25,26),(24,26),(20,26),(18,25),(14,20),(13,18),(8,25),(7,26),(2,25),(0,26)] (m0 mBatch12) s53
lemma s79 : SubRefuteFromNB 234939264 (iA 4079) 6 := prove_submatSRNB (m1 mBatch12) (bc s78 ball_nil) (m2 mBatch12)
lemma s80 : SubRefuteFromNB 221511693 (iA 4079) 6 := transportAFastNB [(24,25),(15,21),(14,20),(13,18),(9,21),(8,20),(7,18),(3,9),(2,8),(0,7)] (m3 mBatch12) s79
lemma s81 : SubRefuteFromNB 251720640 (iA 4079) 7 := prove_submatSRNB (m4 mBatch12) (bc s76 ball_nil) (m5 mBatch12)
lemma s82 : SubRefuteFromNB 255590415 (iA 4079) 7 := prove_submatSRNB (m6 mBatch12) (bc s80 ball_nil) (m7 mBatch12)
lemma s83 : SubRefuteFromNB 255591360 (iA 4079) 7 := prove_submatSRNB (m0 mBatch13) (bc s77 ball_nil) (m1 mBatch13)
lemma s84 : SubRefuteFromNB 218157901 (iA 4031) 7 := transportAFastNB [(25,26),(20,26),(19,21),(18,26),(15,25),(14,21),(12,20),(9,19),(8,18),(6,15),(2,9),(1,15),(0,27)] (m2 mBatch13) s82
lemma s85 : SubRefuteFromNB 218104653 (iA 4031) 6 := transportAFastNB [(26,27),(24,25),(15,27),(14,27),(13,27),(9,13),(7,26),(6,15),(3,14),(2,13),(0,7)] (m3 mBatch13) s79
lemma s86 : SubRefuteFromNB 50343939 (iA 4031) 4 := transportAFastNB [(13,27),(3,12),(1,24)] (m4 mBatch13) s55
lemma s87 : SubRefuteFromNB 151032384 (iA 4031) 4 := transportAFastNB [(15,25),(12,24),(9,12),(3,24),(1,12),(0,6)] (m5 mBatch13) s55
lemma s88 : SubRefuteFromNB 251720655 (iA 4031) 9 := prove_submatSRNB (m6 mBatch13) (bc s84 (bc s85 (bc s86 (bc s87 ball_nil)))) o88
lemma s89 : SubRefuteFromNB 251720655 (iA 3967) 9 := transportAFastNB [(24,25),(6,7),(3,15),(2,14),(1,12),(0,13)] (m7 mBatch13) s88
lemma s90 : SubRefuteFromNB 1864135 (iA 3967) 7 := transportAFastNB [(26,27),(25,27),(21,27),(19,24),(18,20),(14,27),(13,26),(12,25),(9,12),(8,18),(7,9),(6,18),(2,24),(1,21),(0,9)] (m0 mBatch14) s83
lemma s91 : SubRefuteFromNB 255651840 (iA 3967) 8 := transportAFastNB [(26,27),(25,26),(24,25),(21,25),(20,26),(19,25),(18,20),(15,18),(14,25),(12,19),(2,24),(1,12),(0,18)] (m1 mBatch14) s72
lemma s92 : SubRefuteFromNB 119304199 (iA 3967) 8 := transportAFastNB [(26,27),(25,27),(24,27),(21,24),(20,25),(19,21),(18,25),(15,25),(14,19),(12,21),(2,27),(1,21),(0,15)] (m2 mBatch14) s73
lemma s93 : SubRefuteFromNB 119304640 (iA 3967) 7 := transportAFastNB [(21,27),(19,24),(14,27),(13,21),(12,14),(9,14),(7,26),(6,20)] (m3 mBatch14) s83
lemma s94 : SubRefuteFromNB 119304647 (iA 3967) 9 := prove_submatSRNB (m4 mBatch14) (bc s92 (bc s90 (bc s93 ball_nil))) o94
lemma s95 : SubRefuteFromNB 117440519 (iA 3839) 4 := transportAFastNB [(26,27),(15,25),(12,25),(3,12),(2,12),(1,3),(0,26)] (m5 mBatch14) s58
lemma s96 : SubRefuteFromNB 117469184 (iA 3839) 4 := transportAFastNB [(26,27),(24,25),(15,24),(13,26),(12,24),(3,14),(0,26)] (m6 mBatch14) s58
lemma s97 : SubRefuteFromNB 83906565 (iA 3839) 4 := transportAFastNB [(26,27),(14,25),(12,14),(3,14),(2,14),(1,14),(0,26)] (m7 mBatch14) s55
lemma s98 : SubRefuteFromNB 184595147 (iA 3583) 8 := transportAFastNB [(24,26),(21,24),(19,24),(18,26),(14,26),(13,27),(12,19),(9,26),(7,21),(6,20),(3,19),(1,18),(0,14)] (m0 mBatch15) s73
lemma s99 : SubRefuteFromNB 187478720 (iA 3583) 8 := transportAFastNB [(20,26),(19,24),(14,26),(13,27),(12,21),(9,26),(7,20),(6,14)] (m1 mBatch15) s73
lemma s100 : SubRefuteFromNB 184550091 (iA 3583) 6 := transportAFastNB [(25,26),(24,26),(19,25),(14,21),(13,27),(9,21),(7,20),(6,19),(3,15),(1,14),(0,13)] (m2 mBatch15) s69
lemma s101 : SubRefuteFromNB 167772810 (iA 3583) 4 := transportAFastNB [(24,25),(9,24),(7,27),(3,9),(1,3),(0,27)] (m3 mBatch15) s55
lemma s102 : SubRefuteFromNB 251720655 (iA 3583) 9 := prove_submatSRNB (m4 mBatch15) (bc s98 ball_nil) (m5 mBatch15)
lemma tS103_0 : RootFreeNB 251720655 (iA 3581) 9 [] := prove_rootFreeSRNB (m6 mBatch15) (bc (subRefuteFromNB_mono (m0 mBatch16) s98) ball_nil) (m7 mBatch15)
lemma tS103_1 : RootFreeNB 251720655 (iA 4092) 9 [8726282760] := prove_rootFreeSRNB (m1 mBatch16) ball_nil (m2 mBatch16)
lemma tS103_2 : RootFreeNB 251720655 (iA 4093) 9 [63,8726282760] := prove_rootFreeSRNB (m3 mBatch16) (bc s63 (bc (sF 4093 s22) (bc (sF 4093 s23) (bc (sF 4093 s35) (bc (sF 4093 s41) (bc (sF 4093 s13) ball_nil)))))) oS103_2
lemma tS103_3 : RootFreeNB 251720655 (iA 4093) 9 [8726282760] := rootFreeNB_split 63 (m4 mBatch16) tS103_1 tS103_2
lemma tS103_4 : RootFreeNB 251720655 (iA 4093) 9 [] := rootFreeNB_split 8726282760 (m5 mBatch16) tS103_0 tS103_3
lemma s103 : SubRefuteFromNB 251720655 (iA 4093) 9 := subRefuteFromNB_of_rootFreeNB tS103_4
lemma s104 : SubRefuteFromNB 15267323904 (iA 4079) 6 := transportAFastNB [(9,33),(8,32),(7,31)] (m6 mBatch16) s79
lemma s105 : SubRefuteFromNB 16357847055 (iA 4063) 9 := transportAFastNB [(9,33),(8,32),(7,31),(6,30)] (m7 mBatch16) s103
lemma s106 : SubRefuteFromNB 11995754507 (iA 3583) 8 := transportAFastNB [(31,33),(26,31),(24,33),(21,24),(20,30),(19,24),(18,33),(14,33),(13,27),(12,19),(3,19),(1,18),(0,14)] (m0 mBatch17) s73
lemma s107 : SubRefuteFromNB 369190294 (iA 4094) 7 := transportAFastNB [(27,28),(15,16),(9,10),(3,4)] (m1 mBatch17) s60
lemma s108 : SubRefuteFromNB 385971671 (iA 4093) 9 := transportAFastNB [(27,28),(15,16),(9,10),(3,4)] (m2 mBatch17) s103
lemma s109 : SubRefuteFromNB 352408917 (iA 4091) 7 := transportAFastNB [(27,28),(24,25),(15,16),(12,13),(9,10),(6,7),(4,16),(3,16),(2,14),(1,12),(0,1)] (m3 mBatch17) s60
lemma s110 : SubRefuteFromNB 27263078425 (iA 4091) 7 := transportAFastNB [(30,34),(28,30),(26,28),(25,33),(24,33),(16,34),(14,16),(13,30),(12,30),(9,33),(8,34),(7,30),(4,16),(3,15),(2,16),(1,12),(0,1)] (m4 mBatch17) s60
lemma s111 : SubRefuteFromNB 27263080000 (iA 4091) 7 := transportAFastNB [(33,34),(28,33),(26,28),(25,34),(24,34),(16,30),(15,33),(14,16),(13,15),(12,15),(10,16),(9,33),(8,34),(7,30),(6,12),(3,15),(2,16),(1,12)] (m5 mBatch17) s60
lemma s112 : SubRefuteFromNB 29444124672 (iA 4079) 7 := transportAFastNB [(33,34),(31,33),(30,34),(28,31),(26,28),(16,30),(14,16),(9,33),(8,34),(7,31),(6,30)] (m6 mBatch17) s81
lemma s113 : SubRefuteFromNB 369190272 (iA 4079) 6 := transportAFastNB [(27,28),(15,16),(9,10)] (m7 mBatch17) s79
lemma s114 : SubRefuteFromNB 27262977600 (iA 4079) 6 := transportAFastNB [(30,33),(28,34),(26,28),(25,30),(24,30),(15,33),(14,34),(13,30),(10,34),(9,33),(8,34),(7,30),(6,7)] (m0 mBatch18) s79
lemma s115 : SubRefuteFromNB 28353496704 (iA 4079) 6 := transportAFastNB [(31,34),(28,31),(26,28),(15,33),(14,34),(13,31),(10,34),(9,33),(8,34),(7,31)] (m1 mBatch18) s79
lemma s116 : SubRefuteFromNB 453097152 (iA 4079) 7 := prove_submatSRNB (m2 mBatch18) (bc s76 ball_nil) (m3 mBatch18)
lemma s117 : SubRefuteFromNB 29444015808 (iA 4079) 7 := prove_submatSRNB (m4 mBatch18) (bc s114 ball_nil) o117
lemma s118 : SubRefuteFromNB 29444126400 (iA 4079) 9 := prove_submatSRNB (m5 mBatch18) (bc s116 (bc s117 (bc s112 (bc s76 (bc s114 ball_nil))))) (m6 mBatch18)
lemma s119 : SubRefuteFromNB 32715696000 (iA 4079) 9 := prove_submatSRNB (m7 mBatch18) (bc s115 (bc s113 (bc s104 ball_nil))) o119
lemma s120 : SubRefuteFromNB 31625054045 (iA 4079) 9 := transportAFastNB [(30,31),(24,25),(15,16),(14,16),(13,16),(7,16),(6,16),(4,15),(3,14),(2,13),(0,7)] (m0 mBatch19) s119
lemma s121 : SubRefuteFromNB 33806219200 (iA 4079) 10 := prove_submatSRNB (m1 mBatch19) (bc s118 (bc s119 ball_nil)) (m2 mBatch19)
lemma s122 : SubRefuteFromNB 29444124699 (iA 4063) 9 := transportAFastNB [(33,34),(31,33),(30,34),(28,31),(26,28),(16,30),(14,16),(9,33),(8,34),(7,31),(6,30),(2,4)] (m3 mBatch19) s103
lemma s123 : SubRefuteFromNB 31625054045 (iA 4031) 9 := transportAFastNB [(30,31),(28,33),(27,28),(26,30),(24,25),(16,33),(15,33),(14,33),(13,27),(9,15),(8,34),(7,28),(6,16),(4,15),(3,14),(2,13),(0,7)] (m4 mBatch19) s119
lemma s124 : SubRefuteFromNB 352408917 (iA 4031) 7 := transportAFastNB [(27,28),(25,26),(20,26),(19,21),(18,26),(16,25),(14,21),(12,20),(10,19),(8,18),(6,16),(4,16),(3,4),(2,10),(1,16),(0,28)] (m5 mBatch19) s82
lemma s125 : SubRefuteFromNB 27263078425 (iA 4031) 7 := transportAFastNB [(30,34),(28,34),(26,30),(25,33),(21,28),(20,34),(18,28),(16,19),(15,18),(12,33),(4,15),(2,33),(1,15),(0,27)] (m6 mBatch19) s82
lemma s126 : SubRefuteFromNB 31625172829 (iA 4031) 10 := prove_submatSRNB (m7 mBatch19) (bc s123 (bc s84 (bc s125 (bc s124 ball_nil)))) (m0 mBatch20)
lemma s127 : SubRefuteFromNB 32715696030 (iA 3967) 10 := transportAFastNB [(30,31),(24,25),(12,13),(6,7),(4,16),(3,15),(2,14),(1,13),(0,13)] (m1 mBatch20) s126
lemma s128 : SubRefuteFromNB 385971671 (iA 3071) 9 := transportAFastNB [(27,28),(15,16),(9,10),(3,4)] (m2 mBatch20) s102
lemma s129 : SubRefuteFromNB 20719940819 (iA 3071) 9 := transportAFastNB [(31,34),(30,31),(28,30),(26,28),(20,34),(19,31),(18,30),(16,25),(14,25),(13,28),(12,24),(10,31),(8,31),(7,34),(6,30),(2,4),(1,4)] (m3 mBatch20) s94
lemma s130 : SubRefuteFromNB 117469191 (iA 3838) 7 := prove_submatSRNB (m4 mBatch20) (bc (subRefuteFromNB_mono (m6 mBatch20) s56) ball_nil) (m5 mBatch20)
lemma s131 : SubRefuteFromNB 117469191 (iA 3835) 7 := transportAFastNB [(24,25),(2,14),(1,12),(0,13)] (m7 mBatch20) s130
lemma s132 : SubRefuteFromNB 29127 (iA 3837) 5 := prove_submatSRNB (m0 mBatch21) (bc (sF 3837 s1) ball_nil) (m1 mBatch21)
lemma s133 : SubRefuteFromNB 117469639 (iA 3837) 8 := prove_submatSRNB (m2 mBatch21) (bc s132 ball_nil) o133
lemma s134 : SubRefuteFromNB 7633661959 (iA 3807) 8 := transportAFastNB [(8,32),(7,31),(6,30)] (m3 mBatch21) s133
lemma s135 : SubRefuteFromNB 184594443 (iA 3582) 7 := transportAFastNB [(26,27),(14,15),(2,3)] (m4 mBatch21) s130
lemma s136 : SubRefuteFromNB 184595147 (iA 3582) 9 := prove_submatSRNB (m5 mBatch21) (bc s135 (bc (subRefuteFromNB_mono (m6 mBatch21) s100) (bc (subRefuteFromNB_mono (m7 mBatch21) s57) (bc (subRefuteFromNB_mono (m6 mBatch21) s101) ball_nil)))) o136
lemma s137 : SubRefuteFromNB 318846163 (iA 3070) 9 := transportAFastNB [(27,28),(15,16),(9,10),(3,4)] (m0 mBatch22) s136
lemma tS138_0 : RootFreeNB 520222687 (iA 3582) 10 [] := prove_rootFreeSRNB (m1 mBatch22) (bc s136 ball_nil) (m2 mBatch22)
lemma tS138_1 : RootFreeNB 520222687 (iA 4030) 10 [8726282760] := prove_rootFreeSRNB (m3 mBatch22) (bc (subRefuteFromNB_mono (m5 mBatch22) s88) ball_nil) (m4 mBatch22)
lemma tS138_2 : RootFreeNB 520222687 (iA 3966) 10 [1090785345,8726282760] := prove_rootFreeSRNB (m6 mBatch22) (bc (subRefuteFromNB_mono (m0 mBatch23) s89) ball_nil) (m7 mBatch22)
lemma tS138_3 : RootFreeNB 520222687 (iA 3838) 10 [2181570690,1090785345,8726282760] := prove_rootFreeSRNB (m1 mBatch23) (bc s130 ball_nil) (m2 mBatch23)
lemma tS138_4 : RootFreeNB 520222687 (iA 3070) 10 [4363141380,2181570690,1090785345,8726282760] := prove_rootFreeSRNB (m3 mBatch23) (bc s137 ball_nil) (m4 mBatch23)
lemma tS138_5 : RootFreeNB 520222687 (iA 4092) 10 [17452565520,4363141380,2181570690,1090785345,8726282760] := prove_rootFreeSRNB (m5 mBatch23) ball_nil (m6 mBatch23)
lemma tS138_6 : RootFreeNB 520222687 (iA 4094) 10 [4032,17452565520,4363141380,2181570690,1090785345,8726282760] := prove_rootFreeSRNB (m7 mBatch23) (bc s60 (bc s107 (bc s57 (bc s54 (bc s56 ball_nil))))) oS138_6
lemma tS138_7 : RootFreeNB 520222687 (iA 4094) 10 [17452565520,4363141380,2181570690,1090785345,8726282760] := rootFreeNB_split 4032 (m0 mBatch24) tS138_5 tS138_6
lemma tS138_8 : RootFreeNB 520222687 (iA 4094) 10 [4363141380,2181570690,1090785345,8726282760] := rootFreeNB_split 17452565520 (m1 mBatch24) tS138_4 tS138_7
lemma tS138_9 : RootFreeNB 520222687 (iA 4094) 10 [2181570690,1090785345,8726282760] := rootFreeNB_split 4363141380 (m2 mBatch24) tS138_3 tS138_8
lemma tS138_10 : RootFreeNB 520222687 (iA 4094) 10 [1090785345,8726282760] := rootFreeNB_split 2181570690 (m3 mBatch24) tS138_2 tS138_9
lemma tS138_11 : RootFreeNB 520222687 (iA 4094) 10 [8726282760] := rootFreeNB_split 1090785345 (m4 mBatch24) tS138_1 tS138_10
lemma tS138_12 : RootFreeNB 520222687 (iA 4094) 10 [] := rootFreeNB_split 8726282760 (m5 mBatch24) tS138_0 tS138_11
lemma s138 : SubRefuteFromNB 520222687 (iA 4094) 10 := subRefuteFromNB_of_rootFreeNB tS138_12
lemma tS139_0 : RootFreeNB 33806219231 (iA 4093) 11 [] := prove_rootFreeSRNB (m6 mBatch24) (bc s103 (bc s108 ball_nil)) (m7 mBatch24)
lemma tS139_1 : RootFreeNB 33806219231 (iA 4079) 11 [4032] := prove_rootFreeSRNB (m0 mBatch25) (bc s121 ball_nil) (m1 mBatch25)
lemma tS139_2 : RootFreeNB 33806219231 (iA 4063) 11 [1056964608,4032] := prove_rootFreeSRNB (m2 mBatch25) (bc s105 (bc s122 ball_nil)) (m3 mBatch25)
lemma tS139_3 : RootFreeNB 33806219231 (iA 4031) 11 [67645734912,1056964608,4032] := prove_rootFreeSRNB (m4 mBatch25) (bc s88 ball_nil) (m5 mBatch25)
lemma tS139_4 : RootFreeNB 33806219231 (iA 3967) 11 [1090785345,67645734912,1056964608,4032] := prove_rootFreeSRNB (m6 mBatch25) (bc s89 ball_nil) (m7 mBatch25)
lemma tS139_5 : RootFreeNB 33806219231 (iA 3583) 11 [2181570690,1090785345,67645734912,1056964608,4032] := prove_rootFreeSRNB (m0 mBatch26) (bc s98 ball_nil) (m1 mBatch26)
lemma tS139_6 : RootFreeNB 33806219231 (iA 3071) 11 [8726282760,2181570690,1090785345,67645734912,1056964608,4032] := prove_rootFreeSRNB (m2 mBatch26) (bc s129 ball_nil) (m3 mBatch26)
lemma tS139_7 : RootFreeNB 33806219231 (iA 3838) 11 [17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,4032] := prove_rootFreeSRNB (m4 mBatch26) (bc s130 ball_nil) (m5 mBatch26)
lemma tS139_8 : RootFreeNB 33806219231 (iA 3835) 11 [63,17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,4032] := prove_rootFreeSRNB (m6 mBatch26) (bc s131 ball_nil) (m7 mBatch26)
lemma tS139_9 : RootFreeNB 33806219231 (iA 3839) 11 [258048,63,17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,4032] := prove_rootFreeSRNB (m0 mBatch27) (bc (sF 3839 s47) (bc (sF 3839 s48) (bc (sF 3839 s49) (bc (sF 3839 s26) (bc (sF 3839 s24) (bc s95 (bc s96 (bc s97 ball_nil)))))))) oS139_9
lemma tS139_10 : RootFreeNB 33806219231 (iA 3839) 11 [63,17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,4032] := rootFreeNB_split 258048 (m1 mBatch27) tS139_8 tS139_9
lemma tS139_11 : RootFreeNB 33806219231 (iA 3839) 11 [17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,4032] := rootFreeNB_split 63 (m2 mBatch27) tS139_7 tS139_10
lemma tS139_12 : RootFreeNB 33806219231 (iA 4094) 11 [4363141380,17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,4032] := prove_rootFreeSRNB (m3 mBatch27) (bc s138 ball_nil) (m4 mBatch27)
lemma tS139_13 : RootFreeNB 33806219231 (iA 4091) 11 [63,4363141380,17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,4032] := prove_rootFreeSRNB (m5 mBatch27) (bc s65 (bc s110 (bc s109 (bc s111 ball_nil)))) oS139_13
lemma tS139_14 : RootFreeNB 33806219231 INP_ALL 11 [258048,63,4363141380,17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,4032] := prove_rootFreeSRNB (m6 mBatch27) (bc s47 (bc s51 (bc s48 (bc s49 (bc s52 (bc s27 (bc s24 ball_nil))))))) oS139_14
lemma tS139_15 : RootFreeNB 33806219231 INP_ALL 11 [63,4363141380,17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,4032] := rootFreeNB_split 258048 (m7 mBatch27) tS139_13 tS139_14
lemma tS139_16 : RootFreeNB 33806219231 INP_ALL 11 [4363141380,17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,4032] := rootFreeNB_split 63 (m0 mBatch28) tS139_12 tS139_15
lemma tS139_17 : RootFreeNB 33806219231 INP_ALL 11 [17452565520,8726282760,2181570690,1090785345,67645734912,1056964608,4032] := rootFreeNB_split 4363141380 (m1 mBatch28) tS139_11 tS139_16
lemma tS139_18 : RootFreeNB 33806219231 INP_ALL 11 [8726282760,2181570690,1090785345,67645734912,1056964608,4032] := rootFreeNB_split 17452565520 (m2 mBatch28) tS139_6 tS139_17
lemma tS139_19 : RootFreeNB 33806219231 INP_ALL 11 [2181570690,1090785345,67645734912,1056964608,4032] := rootFreeNB_split 8726282760 (m3 mBatch28) tS139_5 tS139_18
lemma tS139_20 : RootFreeNB 33806219231 INP_ALL 11 [1090785345,67645734912,1056964608,4032] := rootFreeNB_split 2181570690 (m4 mBatch28) tS139_4 tS139_19
lemma tS139_21 : RootFreeNB 33806219231 INP_ALL 11 [67645734912,1056964608,4032] := rootFreeNB_split 1090785345 (m5 mBatch28) tS139_3 tS139_20
lemma tS139_22 : RootFreeNB 33806219231 INP_ALL 11 [1056964608,4032] := rootFreeNB_split 67645734912 (m6 mBatch28) tS139_2 tS139_21
lemma tS139_23 : RootFreeNB 33806219231 INP_ALL 11 [4032] := rootFreeNB_split 1056964608 (m7 mBatch28) tS139_1 tS139_22
lemma tS139_24 : RootFreeNB 33806219231 INP_ALL 11 [] := rootFreeNB_split 4032 (m0 mBatch29) tS139_0 tS139_23
lemma s139 : SubRefuteFromNB 33806219231 INP_ALL 11 := subRefuteFromNB_of_rootFreeNB tS139_24
lemma s140 : SubRefuteFromNB 771943342 (iA 2047) 8 := transportAFastNB [(26,27),(25,29),(24,25),(20,29),(19,21),(18,26),(17,21),(15,20),(14,19),(13,18),(11,29),(9,17),(8,11),(7,27),(6,29),(5,27),(3,15),(2,9),(1,3),(0,27)] (m1 mBatch29) s64
lemma s141 : SubRefuteFromNB 906194358 (iA 2047) 8 := transportAFastNB [(27,29),(26,29),(25,28),(24,25),(21,29),(20,21),(19,29),(18,26),(17,21),(16,20),(14,19),(13,18),(11,17),(10,29),(9,17),(8,11),(7,16),(6,29),(5,16),(4,28),(3,16),(2,10),(1,4),(0,28)] (m2 mBatch29) s64
lemma s142 : SubRefuteFromNB 50164064302 (iA 2047) 8 := transportAFastNB [(31,33),(29,31),(27,29),(26,31),(25,35),(24,25),(21,27),(20,32),(19,33),(18,26),(15,35),(14,27),(13,29),(9,17),(8,35),(7,27),(6,29),(5,27),(3,15),(2,33),(1,3),(0,27)] (m3 mBatch29) s64
lemma s143 : SubRefuteFromNB 63250341946 (iA 2047) 8 := transportAFastNB [(34,35),(33,35),(31,34),(27,29),(26,31),(25,33),(24,25),(21,35),(20,34),(19,27),(18,28),(16,35),(15,33),(13,29),(9,17),(8,35),(7,33),(6,29),(5,33),(4,27),(3,15),(2,33),(1,3),(0,27)] (m4 mBatch29) s64
lemma s144 : SubRefuteFromNB 63265546240 (iA 2047) 8 := transportAFastNB [(33,34),(31,35),(29,33),(28,35),(26,31),(25,29),(24,25),(22,29),(21,33),(20,34),(19,22),(18,28),(17,21),(16,33),(15,21),(13,27),(9,17),(8,35),(7,23),(6,29),(3,15),(2,33),(1,21),(0,27)] (m5 mBatch29) s64
lemma s145 : SubRefuteFromNB 771754926 (iA 2047) 6 := transportAFastNB [(26,27),(24,29),(20,26),(19,25),(18,29),(11,19),(9,18),(8,29),(7,11),(6,11),(5,6),(3,7),(2,25),(0,7)] (m6 mBatch29) s61
lemma s146 : SubRefuteFromNB 732868608 (iA 2047) 7 := transportAFastNB [(23,29),(19,24),(17,23),(13,27),(12,21),(9,17),(7,29),(6,23)] (m7 mBatch29) s62
lemma s147 : SubRefuteFromNB 50163875886 (iA 2047) 6 := transportAFastNB [(32,33),(29,35),(27,29),(26,31),(25,27),(24,25),(20,32),(19,33),(18,26),(8,35),(7,29),(6,29),(5,6),(3,27),(2,33),(1,3),(0,27)] (m0 mBatch30) s61
lemma s148 : SubRefuteFromNB 63250104378 (iA 2047) 6 := transportAFastNB [(34,35),(33,34),(31,33),(29,35),(28,35),(27,29),(26,31),(25,27),(24,25),(20,34),(19,33),(18,28),(8,35),(7,29),(6,29),(5,6),(4,33),(3,27),(2,33),(1,3),(0,27)] (m1 mBatch30) s61
lemma s149 : SubRefuteFromNB 63265308672 (iA 2047) 6 := transportAFastNB [(34,35),(33,34),(31,33),(29,35),(28,33),(27,29),(26,31),(25,27),(24,25),(23,33),(22,27),(21,27),(20,34),(19,22),(18,28),(8,35),(7,23),(6,29),(2,33),(1,21),(0,27)] (m2 mBatch30) s61
lemma s150 : SubRefuteFromNB 204850 (iA 2047) 4 := transportAFastNB [(24,27),(17,27),(16,24),(15,16),(13,15),(12,17),(5,12),(4,17),(3,17),(1,5),(0,5)] (m3 mBatch30) s58
lemma s151 : SubRefuteFromNB 11182080 (iA 2047) 4 := transportAFastNB [(23,27),(21,24),(19,21),(13,23),(12,21),(3,17),(0,23)] (m4 mBatch30) s58
lemma s152 : SubRefuteFromNB 13312000 (iA 2047) 4 := transportAFastNB [(23,27),(22,24),(19,22),(17,22),(16,17),(15,16),(13,23),(12,22),(3,17),(0,23)] (m5 mBatch30) s58
lemma s153 : SubRefuteFromNB 61083749888 (iA 2047) 4 := prove_submatSRNB (m6 mBatch30) (bc (sF 2047 s11) ball_nil) (m7 mBatch30)
lemma s154 : SubRefuteFromNB 61083746360 (iA 2047) 4 := transportAFastNB [(5,11),(4,10),(3,9)] (m0 mBatch31) s153
lemma s155 : SubRefuteFromNB 65446871100 (iA 2047) 6 := prove_submatSRNB (m1 mBatch31) (bc s154 ball_nil) (m2 mBatch31)
lemma s156 : SubRefuteFromNB 58902183990 (iA 2047) 6 := transportAFastNB [(31,33),(29,35),(28,34),(27,31),(26,32),(25,27),(19,21),(1,3)] (m3 mBatch31) s155
lemma s157 : SubRefuteFromNB 839065650 (iA 2043) 6 := prove_submatSRNB (m4 mBatch31) (bc (subRefuteFromNB_mono (m6 mBatch31) s150) ball_nil) (m5 mBatch31)
lemma s158 : SubRefuteFromNB 587345955 (iA 2043) 6 := transportAFastNB [(24,28),(12,16),(5,29),(4,24),(1,25),(0,4)] (m7 mBatch31) s157
lemma s159 : SubRefuteFromNB 855846963 (iA 2043) 8 := prove_submatSRNB (m0 mBatch32) (bc s158 ball_nil) o159
lemma s160 : SubRefuteFromNB 45812809728 (iA 2039) 5 := transportAFastNB [(31,33),(29,33),(27,35),(25,29),(23,33),(21,33),(19,27),(14,19),(13,31),(12,25),(8,23),(7,35),(6,29),(2,21),(1,33),(0,27)] (m1 mBatch32) s132
lemma s161 : SubRefuteFromNB 36516274176 (iA 2039) 4 := prove_submatSRNB (m2 mBatch32) ball_nil (m3 mBatch32)
lemma s162 : SubRefuteFromNB 63265308672 (iA 2039) 7 := prove_submatSRNB (m4 mBatch32) (bc s160 ball_nil) (m5 mBatch32)
lemma s163 : SubRefuteFromNB 63265546240 (iA 2039) 9 := prove_submatSRNB (m6 mBatch32) (bc s162 (bc (subRefuteFromNB_mono (m7 mBatch32) s151) (bc (subRefuteFromNB_mono (m7 mBatch32) s152) ball_nil))) o163
lemma s164 : SubRefuteFromNB 37077786624 (iA 2031) 4 := transportAFastNB [(23,29),(19,25)] (m0 mBatch33) s161
lemma s165 : SubRefuteFromNB 45801971712 (iA 2031) 6 := prove_submatSRNB (m1 mBatch33) (bc s164 ball_nil) (m2 mBatch33)
lemma s166 : SubRefuteFromNB 46903767040 (iA 2031) 9 := prove_submatSRNB (m3 mBatch33) (bc s165 (bc (subRefuteFromNB_mono (m4 mBatch33) s146) ball_nil)) o166
lemma s167 : SubRefuteFromNB 771943342 (iA 2046) 9 := transportAFastNB [(34,35),(33,34),(31,34),(28,35),(26,35),(23,34),(22,34),(19,34),(16,34),(14,34),(11,33),(9,31),(8,28),(7,23),(5,22),(3,21),(2,19),(1,16)] (m5 mBatch33) s163
lemma s168 : SubRefuteFromNB 839068850 (iA 2043) 8 := prove_submatSRNB (m6 mBatch33) (bc s157 ball_nil) o168
lemma s169 : SubRefuteFromNB 839068800 (iA 2031) 6 := transportAFastNB [(33,35),(31,33),(28,35),(27,28),(16,33),(15,16),(11,31),(10,27),(7,15)] (m7 mBatch33) s165
lemma s170 : SubRefuteFromNB 906194358 (iA 2031) 9 := prove_submatSRNB (m0 mBatch34) (bc s169 (bc (sF 2031 s16) ball_nil)) o170
lemma s171 : SubRefuteFromNB 50164064302 (iA 2046) 9 := transportAFastNB [(32,34),(26,28),(22,23),(19,23),(16,23),(14,23),(5,22),(3,21),(2,19),(1,16)] (m1 mBatch34) s163
lemma s172 : SubRefuteFromNB 45801971754 (iA 2043) 8 := transportAFastNB [(33,35),(31,35),(28,33),(27,33),(16,31),(15,31),(11,35),(10,33),(7,31),(3,4)] (m2 mBatch34) s168
lemma s173 : SubRefuteFromNB 50164064302 (iA 2031) 9 := transportAFastNB [(32,35),(31,33),(28,32),(27,32),(16,31),(15,31),(11,35),(10,33),(8,32),(7,31),(3,4)] (m3 mBatch34) s170
lemma s174 : SubRefuteFromNB 50163875886 (iA 2046) 7 := transportAFastNB [(32,34),(26,28),(21,22),(5,23),(3,22),(2,21),(1,19)] (m4 mBatch34) s162
lemma tS175_0 : RootFreeNB 67628433470 (iA 2046) 9 [] := prove_rootFreeSRNB (m5 mBatch34) (bc s174 ball_nil) (m6 mBatch34)
lemma tS175_1 : RootFreeNB 67628433470 (iA 2039) 9 [63] := prove_rootFreeSRNB (m7 mBatch34) (bc s162 ball_nil) (m0 mBatch35)
lemma tS175_2 : RootFreeNB 67628433470 (iA 1791) 9 [16515072,63] := prove_rootFreeSRNB (m1 mBatch35) ball_nil (m2 mBatch35)
lemma tS175_3 : RootFreeNB 67628433470 (iA 1023) 9 [4363141380,16515072,63] := prove_rootFreeSRNB (m3 mBatch35) ball_nil (m4 mBatch35)
lemma tS175_4 : RootFreeNB 67628433470 (iA 1919) 9 [17452565520,4363141380,16515072,63] := prove_rootFreeSRNB (m5 mBatch35) ball_nil (m6 mBatch35)
lemma tS175_5 : RootFreeNB 67628433470 (iA 2047) 9 [2181570690,17452565520,4363141380,16515072,63] := prove_rootFreeSRNB (m7 mBatch35) (bc s147 (bc s149 (bc s148 (bc s156 (bc s155 ball_nil))))) oS175_5
lemma tS175_6 : RootFreeNB 67628433470 (iA 2047) 9 [17452565520,4363141380,16515072,63] := rootFreeNB_split 2181570690 (m0 mBatch36) tS175_4 tS175_5
lemma tS175_7 : RootFreeNB 67628433470 (iA 2047) 9 [4363141380,16515072,63] := rootFreeNB_split 17452565520 (m1 mBatch36) tS175_3 tS175_6
lemma tS175_8 : RootFreeNB 67628433470 (iA 2047) 9 [16515072,63] := rootFreeNB_split 4363141380 (m2 mBatch36) tS175_2 tS175_7
lemma tS175_9 : RootFreeNB 67628433470 (iA 2047) 9 [63] := rootFreeNB_split 16515072 (m3 mBatch36) tS175_1 tS175_8
lemma tS175_10 : RootFreeNB 67628433470 (iA 2047) 9 [] := rootFreeNB_split 63 (m4 mBatch36) tS175_0 tS175_9
lemma s175 : SubRefuteFromNB 67628433470 (iA 2047) 9 := subRefuteFromNB_of_rootFreeNB tS175_10
lemma s176 : SubRefuteFromNB 28360417280 (iA 4087) 7 := transportAFastNB [(31,33),(28,34),(26,28),(22,31),(19,22),(16,19),(14,16),(9,33),(8,34),(7,31),(3,21),(2,22),(1,19)] (m5 mBatch36) s60
lemma s177 : SubRefuteFromNB 58902405174 (iA 2015) 9 := prove_submatSRNB (m6 mBatch36) (bc (sF 2015 s32) (bc (sF 2015 s33) ball_nil)) o177
lemma tS178_0 : RootFreeNB 67628687422 (iA 2046) 11 [] := prove_rootFreeSRNB (m7 mBatch36) (bc s171 ball_nil) (m0 mBatch37)
lemma tS178_1 : RootFreeNB 67628687422 (iA 2043) 11 [63] := prove_rootFreeSRNB (m1 mBatch37) (bc s172 ball_nil) (m2 mBatch37)
lemma tS178_2 : RootFreeNB 67628687422 (iA 2039) 11 [258048,63] := prove_rootFreeSRNB (m3 mBatch37) (bc s163 ball_nil) (m4 mBatch37)
lemma tS178_3 : RootFreeNB 67628687422 (iA 2031) 11 [16515072,258048,63] := prove_rootFreeSRNB (m5 mBatch37) (bc s173 ball_nil) (m6 mBatch37)
lemma tS178_4 : RootFreeNB 67628687422 (iA 1791) 11 [1056964608,16515072,258048,63] := prove_rootFreeSRNB (m7 mBatch37) ball_nil (m0 mBatch38)
lemma tS178_5 : RootFreeNB 67628687422 (iA 1023) 11 [4363141380,1056964608,16515072,258048,63] := prove_rootFreeSRNB (m1 mBatch38) ball_nil (m2 mBatch38)
lemma tS178_6 : RootFreeNB 67628687422 (iA 1535) 11 [17452565520,4363141380,1056964608,16515072,258048,63] := prove_rootFreeSRNB (m3 mBatch38) ball_nil (m4 mBatch38)
lemma tS178_7 : RootFreeNB 67628687422 (iA 1919) 11 [8726282760,17452565520,4363141380,1056964608,16515072,258048,63] := prove_rootFreeSRNB (m5 mBatch38) ball_nil (m6 mBatch38)
lemma tS178_8 : RootFreeNB 67628687422 (iA 2015) 11 [2181570690,8726282760,17452565520,4363141380,1056964608,16515072,258048,63] := prove_rootFreeSRNB (m7 mBatch38) (bc (subRefuteFromNB_mono (m0 mBatch39) s142) (bc (subRefuteFromNB_mono (m0 mBatch39) s144) (bc (subRefuteFromNB_mono (m0 mBatch39) s175) (bc s177 (bc (sF 2015 s32) ball_nil))))) oS178_8
lemma tS178_9 : RootFreeNB 67628687422 (iA 2047) 11 [67645734912,2181570690,8726282760,17452565520,4363141380,1056964608,16515072,258048,63] := prove_rootFreeSRNB (m1 mBatch39) (bc s142 (bc s144 (bc s143 (bc s175 ball_nil)))) oS178_9
lemma tS178_10 : RootFreeNB 67628687422 (iA 2047) 11 [2181570690,8726282760,17452565520,4363141380,1056964608,16515072,258048,63] := rootFreeNB_split 67645734912 (m3 mBatch39) tS178_8 tS178_9
lemma tS178_11 : RootFreeNB 67628687422 (iA 2047) 11 [8726282760,17452565520,4363141380,1056964608,16515072,258048,63] := rootFreeNB_split 2181570690 (m0 mBatch36) tS178_7 tS178_10
lemma tS178_12 : RootFreeNB 67628687422 (iA 2047) 11 [17452565520,4363141380,1056964608,16515072,258048,63] := rootFreeNB_split 8726282760 (m4 mBatch39) tS178_6 tS178_11
lemma tS178_13 : RootFreeNB 67628687422 (iA 2047) 11 [4363141380,1056964608,16515072,258048,63] := rootFreeNB_split 17452565520 (m1 mBatch36) tS178_5 tS178_12
lemma tS178_14 : RootFreeNB 67628687422 (iA 2047) 11 [1056964608,16515072,258048,63] := rootFreeNB_split 4363141380 (m2 mBatch36) tS178_4 tS178_13
lemma tS178_15 : RootFreeNB 67628687422 (iA 2047) 11 [16515072,258048,63] := rootFreeNB_split 1056964608 (m5 mBatch39) tS178_3 tS178_14
lemma tS178_16 : RootFreeNB 67628687422 (iA 2047) 11 [258048,63] := rootFreeNB_split 16515072 (m3 mBatch36) tS178_2 tS178_15
lemma tS178_17 : RootFreeNB 67628687422 (iA 2047) 11 [63] := rootFreeNB_split 258048 (m6 mBatch39) tS178_1 tS178_16
lemma tS178_18 : RootFreeNB 67628687422 (iA 2047) 11 [] := rootFreeNB_split 63 (m4 mBatch36) tS178_0 tS178_17
lemma s178 : SubRefuteFromNB 67628687422 (iA 2047) 11 := subRefuteFromNB_of_rootFreeNB tS178_18
lemma s179 : SubRefuteFromNB 5058560 (iA 4087) 4 := transportAFastNB [(22,27),(19,25),(18,24),(16,19),(13,22),(12,18),(3,19),(1,22),(0,18)] (m7 mBatch39) s55
lemma s180 : SubRefuteFromNB 323747840 (iA 4087) 4 := transportAFastNB [(27,28),(3,22),(1,19),(0,18)] (m0 mBatch40) s55
lemma s181 : SubRefuteFromNB 29451202560 (iA 4087) 9 := prove_submatSRNB (m1 mBatch40) (bc s176 (bc s74 (bc s180 (bc s179 (bc (sF 4087 s28) (bc s75 ball_nil)))))) o181
lemma s182 : SubRefuteFromNB 63250345600 (iA 2045) 8 := prove_submatSRNB (m2 mBatch40) (bc (sF 2045 s25) ball_nil) o182
lemma s183 : SubRefuteFromNB 67612184510 (iA 2045) 9 := prove_submatSRNB (m3 mBatch40) (bc (subRefuteFromNB_mono (m4 mBatch40) s145) ball_nil) o183
lemma tS184_0 : RootFreeNB 67612438462 (iA 2041) 11 [] := prove_rootFreeSRNB (m5 mBatch40) ball_nil (m6 mBatch40)
lemma tS184_1 : RootFreeNB 67612438462 (iA 2013) 11 [258048] := prove_rootFreeSRNB (m7 mBatch40) ball_nil (m0 mBatch41)
lemma tS184_2 : RootFreeNB 67612438462 (iA 1533) 11 [67645734912,258048] := prove_rootFreeSRNB (m1 mBatch41) ball_nil (m2 mBatch41)
lemma tS184_3 : RootFreeNB 67612438462 (iA 1789) 11 [8726282760,67645734912,258048] := prove_rootFreeSRNB (m3 mBatch41) ball_nil (m4 mBatch41)
lemma tS184_4 : RootFreeNB 67612438462 (iA 2044) 11 [4363141380,8726282760,67645734912,258048] := prove_rootFreeSRNB (m5 mBatch41) ball_nil (m6 mBatch41)
lemma tS184_5 : RootFreeNB 67612438462 (iA 2045) 11 [63,4363141380,8726282760,67645734912,258048] := prove_rootFreeSRNB (m7 mBatch41) (bc (subRefuteFromNB_mono (m4 mBatch40) s140) (bc s182 (bc (subRefuteFromNB_mono (m4 mBatch40) s141) (bc s183 (bc (sF 2045 s25) (bc (subRefuteFromNB_mono (m4 mBatch40) s145) ball_nil)))))) oS184_5
lemma tS184_6 : RootFreeNB 67612438462 (iA 2045) 11 [4363141380,8726282760,67645734912,258048] := rootFreeNB_split 63 (m2 mBatch42) tS184_4 tS184_5
lemma tS184_7 : RootFreeNB 67612438462 (iA 2045) 11 [8726282760,67645734912,258048] := rootFreeNB_split 4363141380 (m3 mBatch42) tS184_3 tS184_6
lemma tS184_8 : RootFreeNB 67612438462 (iA 2045) 11 [67645734912,258048] := rootFreeNB_split 8726282760 (m4 mBatch42) tS184_2 tS184_7
lemma tS184_9 : RootFreeNB 67612438462 (iA 2045) 11 [258048] := rootFreeNB_split 67645734912 (m5 mBatch42) tS184_1 tS184_8
lemma tS184_10 : RootFreeNB 67612438462 (iA 2045) 11 [] := rootFreeNB_split 258048 (m6 mBatch42) tS184_0 tS184_9
lemma s184 : SubRefuteFromNB 67612438462 (iA 2045) 11 := subRefuteFromNB_of_rootFreeNB tS184_10
lemma s185 : SubRefuteFromNB 32723558400 (iA 3831) 9 := transportAFastNB [(32,35),(26,29),(20,23),(14,17)] (m7 mBatch42) s163
lemma tM4030 : RootFreeNB 68719476735 (iA 4030) 13 (iA 4030) := prove_rootFreeExactNB (m0 mBatch43) (bc (subRefuteFromNB_mono (m5 mBatch22) s123) ball_nil) (m1 mBatch43)
lemma tM3966 : RootFreeNB 68719476735 (iA 3966) 13 (iA 3966) := prove_rootFreeExactNB (m2 mBatch43) (bc (subRefuteFromNB_mono (m0 mBatch23) s127) ball_nil) (m3 mBatch43)
lemma tM3838 : RootFreeNB 68719476735 (iA 3838) 13 (iA 3838) := prove_rootFreeExactNB (m4 mBatch43) (bc s130 ball_nil) (m5 mBatch43)
lemma tM3582 : RootFreeNB 68719476735 (iA 3582) 13 (iA 3582) := prove_rootFreeExactNB (m6 mBatch43) (bc s135 ball_nil) (m7 mBatch43)
lemma tM3070 : RootFreeNB 68719476735 (iA 3070) 13 (iA 3070) := prove_rootFreeExactNB (m0 mBatch44) (bc (subRefuteFromNB_mono (m2 mBatch44) s128) ball_nil) (m1 mBatch44)
lemma tM2046 : RootFreeNB 68719476735 (iA 2046) 13 (iA 2046) := prove_rootFreeExactNB (m3 mBatch44) (bc s167 ball_nil) (m4 mBatch44)
lemma tM4094 : RootFreeNB 68719476735 (iA 4094) 13 (iA 4094) := prove_rootFreeExactNB (m5 mBatch44) (bc s138 ball_nil) (m6 mBatch44)
lemma tM4029 : RootFreeNB 68719476735 (iA 4029) 13 (iA 4029) := prove_rootFreeExactNB (m0 mBatch43) (bc (subRefuteFromNB_mono (m0 mBatch45) s123) ball_nil) (m7 mBatch44)
lemma tM3965 : RootFreeNB 68719476735 (iA 3965) 13 (iA 3965) := prove_rootFreeExactNB (m2 mBatch43) (bc (subRefuteFromNB_mono (m2 mBatch45) s127) ball_nil) (m1 mBatch45)
lemma tM3837 : RootFreeNB 68719476735 (iA 3837) 13 (iA 3837) := prove_rootFreeExactNB (m3 mBatch45) (bc s133 ball_nil) (m4 mBatch45)
lemma tM3581 : RootFreeNB 68719476735 (iA 3581) 13 (iA 3581) := prove_rootFreeExactNB (m5 mBatch45) (bc (subRefuteFromNB_mono (m0 mBatch16) s98) ball_nil) (m6 mBatch45)
lemma tM3069 : RootFreeNB 68719476735 (iA 3069) 13 (iA 3069) := prove_rootFreeExactNB (m7 mBatch45) (bc (subRefuteFromNB_mono (m1 mBatch46) s129) ball_nil) (m0 mBatch46)
lemma tM2045 : RootFreeNB 68719476735 (iA 2045) 13 (iA 2045) := prove_rootFreeExactNB (m2 mBatch46) (bc s184 ball_nil) (m3 mBatch46)
lemma tM4093 : RootFreeNB 68719476735 (iA 4093) 13 (iA 4093) := prove_rootFreeExactNB (m4 mBatch46) (bc s103 ball_nil) (m5 mBatch46)
lemma tM4027 : RootFreeNB 68719476735 (iA 4027) 13 (iA 4027) := prove_rootFreeExactNB (m6 mBatch46) (bc (subRefuteFromNB_mono (m0 mBatch47) s126) ball_nil) (m7 mBatch46)
lemma tM3963 : RootFreeNB 68719476735 (iA 3963) 13 (iA 3963) := prove_rootFreeExactNB (m2 mBatch43) (bc (subRefuteFromNB_mono (m2 mBatch47) s127) ball_nil) (m1 mBatch47)
lemma tM3835 : RootFreeNB 68719476735 (iA 3835) 13 (iA 3835) := prove_rootFreeExactNB (m4 mBatch43) (bc s131 ball_nil) (m3 mBatch47)
lemma tM3579 : RootFreeNB 68719476735 (iA 3579) 13 (iA 3579) := prove_rootFreeExactNB (m4 mBatch47) (bc (subRefuteFromNB_mono (m6 mBatch47) s73) ball_nil) (m5 mBatch47)
lemma tM3067 : RootFreeNB 68719476735 (iA 3067) 13 (iA 3067) := prove_rootFreeExactNB (m0 mBatch44) (bc (subRefuteFromNB_mono (m0 mBatch48) s128) ball_nil) (m7 mBatch47)
lemma tM2043 : RootFreeNB 68719476735 (iA 2043) 13 (iA 2043) := prove_rootFreeExactNB (m1 mBatch48) (bc s159 ball_nil) (m2 mBatch48)
lemma tM4091 : RootFreeNB 68719476735 (iA 4091) 13 (iA 4091) := prove_rootFreeExactNB (m3 mBatch48) (bc s72 ball_nil) (m4 mBatch48)
lemma tM4023 : RootFreeNB 68719476735 (iA 4023) 13 (iA 4023) := prove_rootFreeExactNB (m5 mBatch48) (bc (subRefuteFromNB_mono (m7 mBatch48) s181) ball_nil) (m6 mBatch48)
lemma tM3959 : RootFreeNB 68719476735 (iA 3959) 13 (iA 3959) := prove_rootFreeExactNB (m4 mBatch47) (bc (subRefuteFromNB_mono (m1 mBatch49) s91) ball_nil) (m0 mBatch49)
lemma tM3831 : RootFreeNB 68719476735 (iA 3831) 13 (iA 3831) := prove_rootFreeExactNB (m2 mBatch49) (bc s185 ball_nil) (m3 mBatch49)
lemma tM3575 : RootFreeNB 68719476735 (iA 3575) 13 (iA 3575) := prove_rootFreeExactNB (m4 mBatch49) (bc (subRefuteFromNB_mono (m6 mBatch49) s99) ball_nil) (m5 mBatch49)
lemma tM3063 : RootFreeNB 68719476735 (iA 3063) 13 (iA 3063) := prove_rootFreeExactNB (m5 mBatch48) (bc (subRefuteFromNB_mono (m0 mBatch50) s181) ball_nil) (m7 mBatch49)
lemma tM2039 : RootFreeNB 68719476735 (iA 2039) 13 (iA 2039) := prove_rootFreeExactNB (m1 mBatch50) (bc s163 ball_nil) (m2 mBatch50)
lemma tM4087 : RootFreeNB 68719476735 (iA 4087) 13 (iA 4087) := prove_rootFreeExactNB (m5 mBatch48) (bc s181 ball_nil) (m3 mBatch50)
lemma tM4015 : RootFreeNB 68719476735 (iA 4015) 13 (iA 4015) := prove_rootFreeExactNB (m0 mBatch43) (bc (subRefuteFromNB_mono (m5 mBatch50) s120) ball_nil) (m4 mBatch50)
lemma tM3951 : RootFreeNB 68719476735 (iA 3951) 13 (iA 3951) := prove_rootFreeExactNB (m6 mBatch50) (bc (subRefuteFromNB_mono (m0 mBatch51) s119) ball_nil) (m7 mBatch50)
lemma tM3823 : RootFreeNB 68719476735 (iA 3823) 13 (iA 3823) := prove_rootFreeExactNB (m6 mBatch50) (bc (subRefuteFromNB_mono (m2 mBatch51) s119) ball_nil) (m1 mBatch51)
lemma tM3567 : RootFreeNB 68719476735 (iA 3567) 13 (iA 3567) := prove_rootFreeExactNB (m6 mBatch50) (bc (subRefuteFromNB_mono (m4 mBatch51) s119) ball_nil) (m3 mBatch51)
lemma tM3055 : RootFreeNB 68719476735 (iA 3055) 13 (iA 3055) := prove_rootFreeExactNB (m6 mBatch50) (bc (subRefuteFromNB_mono (m6 mBatch51) s119) ball_nil) (m5 mBatch51)
lemma tM2031 : RootFreeNB 68719476735 (iA 2031) 13 (iA 2031) := prove_rootFreeExactNB (m7 mBatch51) (bc s166 ball_nil) (m0 mBatch52)
lemma tM4079 : RootFreeNB 68719476735 (iA 4079) 13 (iA 4079) := prove_rootFreeExactNB (m6 mBatch50) (bc s119 ball_nil) (m1 mBatch52)
lemma tM3999 : RootFreeNB 68719476735 (iA 3999) 13 (iA 3999) := prove_rootFreeExactNB (m0 mBatch43) (bc (subRefuteFromNB_mono (m3 mBatch52) s123) ball_nil) (m2 mBatch52)
lemma tM3935 : RootFreeNB 68719476735 (iA 3935) 13 (iA 3935) := prove_rootFreeExactNB (m2 mBatch43) (bc (subRefuteFromNB_mono (m5 mBatch52) s127) ball_nil) (m4 mBatch52)
lemma tM3807 : RootFreeNB 68719476735 (iA 3807) 13 (iA 3807) := prove_rootFreeExactNB (m6 mBatch52) (bc s134 ball_nil) (m7 mBatch52)
lemma tM3551 : RootFreeNB 68719476735 (iA 3551) 13 (iA 3551) := prove_rootFreeExactNB (m0 mBatch53) (bc (subRefuteFromNB_mono (m2 mBatch53) s106) ball_nil) (m1 mBatch53)
lemma tM3039 : RootFreeNB 68719476735 (iA 3039) 13 (iA 3039) := prove_rootFreeExactNB (m7 mBatch45) (bc (subRefuteFromNB_mono (m4 mBatch53) s129) ball_nil) (m3 mBatch53)
lemma tM2015 : RootFreeNB 68719476735 (iA 2015) 13 (iA 2015) := prove_rootFreeExactNB (m5 mBatch53) (bc (subRefuteFromNB_mono (m0 mBatch39) s178) ball_nil) (m6 mBatch53)
lemma tM4063 : RootFreeNB 68719476735 (iA 4063) 13 (iA 4063) := prove_rootFreeExactNB (m7 mBatch53) (bc s105 ball_nil) (m0 mBatch54)
lemma tM4031 : RootFreeNB 68719476735 (iA 4031) 13 (iA 4031) := prove_rootFreeExactNB (m0 mBatch43) (bc s123 ball_nil) (m1 mBatch54)
lemma tM3967 : RootFreeNB 68719476735 (iA 3967) 13 (iA 3967) := prove_rootFreeExactNB (m2 mBatch43) (bc s127 ball_nil) (m2 mBatch54)
lemma tM3839 : RootFreeNB 68719476735 (iA 3839) 13 (iA 3839) := prove_rootFreeExactNB (m3 mBatch54) (bc (sF 3839 s139) ball_nil) (m4 mBatch54)
lemma tM3583 : RootFreeNB 68719476735 (iA 3583) 13 (iA 3583) := prove_rootFreeExactNB (m5 mBatch45) (bc s98 ball_nil) (m5 mBatch54)
lemma tM3071 : RootFreeNB 68719476735 (iA 3071) 13 (iA 3071) := prove_rootFreeExactNB (m0 mBatch44) (bc s128 ball_nil) (m6 mBatch54)
lemma tM2047 : RootFreeNB 68719476735 (iA 2047) 13 (iA 2047) := prove_rootFreeExactNB (m5 mBatch53) (bc s178 ball_nil) (m7 mBatch54)
lemma tM4095 : RootFreeNB 68719476735 (iA 4095) 13 (iA 4095) := prove_rootFreeExactNB (m3 mBatch54) (bc s139 ball_nil) (m0 mBatch55)
abbrev allMasks : List ℕ := [4030,3966,3838,3582,3070,2046,4094,4029,3965,3837,3581,3069,2045,4093,4027,3963,3835,3579,3067,2043,4091,4023,3959,3831,3575,3063,2039,4087,4015,3951,3823,3567,3055,2031,4079,3999,3935,3807,3551,3039,2015,4063,4031,3967,3839,3583,3071,2047,4095]
abbrev allRootW : List W := mkInpwA 68719476735 8647333406 [] INP_ALL
abbrev validRoots : List (List W) := allRootW.sublists.filter (fun l => reqIn 68719476735 [] l && okRoot M60_323 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootsCovered : validRoots.all (fun l => allMasks.any (fun m => l.map W.tt == inpA m)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullInputProper : INP_ALL.all (fun x => (Nat.land x 68719476735 == x) && (x != 0) && (x != 68719476735)) = true := by decide +kernel
abbrev PM (m : ℕ) : Prop := RootFreeNB 68719476735 (inpA m) 13 (inpA m)
theorem fullRootImpossible {m : ℕ} (h : RootFreeNB 68719476735 (inpA m) 13 (inpA m)) (zs : List ℕ)
    (hk : zs.length ≤ 13) :
    ¬livePorNB (bopM 68719476735) (uopM 68719476735) 8647333406 true 0 zs (inpA m).toFinset := by
  have valid {x : ℕ} (hx : x ∈ inpA m) : x &&& 68719476735 = x ∧ x ≠ 0 ∧ x ≠ 68719476735 := by
    have hp := List.all_eq_true.mp fullInputProper x (maskList_sub INP_ALL m x hx)
    simpa [Bool.and_eq_true,land_eq,and_assoc] using hp
  apply h zs (inpA m).toFinset hk
  · intro x hx
    have hm := List.mem_toFinset.mp hx
    have hp := valid hm
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hm, hp.1⟩), hp.2⟩
  · intro x hx
    rw [(valid hx).1]
    exact List.mem_toFinset.mpr hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fullRefute
    (every : ∀ m ∈ allMasks, RootFreeNB 68719476735 (inpA m) 13 (inpA m)) : SubRefuteNB 68719476735 13 := by
  apply subRefuteNB_of_all
  apply subRefuteFromNB_of_rootFreeNB
  have chk : checkNodeS 68719476735 8647333406 60072143329 M60_323 0 0 13 [] = true := by decide +kernel
  apply coverByRootsNB (checkNodeA_mk (A := INP_ALL) chk) ball_nil
  intro l hl zs hz hp
  have h := List.all_eq_true.mp rootsCovered l hl
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp h
  have e := beq_iff_eq.mp he
  rw [e] at hp
  exact fullRootImpossible (every m hm) zs hz hp
lemma main_refute : SubRefuteNB 68719476735 13 := fullRefute (bc (P := PM) tM4030 (bc (P := PM) tM3966 (bc (P := PM) tM3838 (bc (P := PM) tM3582 (bc (P := PM) tM3070 (bc (P := PM) tM2046 (bc (P := PM) tM4094 (bc (P := PM) tM4029 (bc (P := PM) tM3965 (bc (P := PM) tM3837 (bc (P := PM) tM3581 (bc (P := PM) tM3069 (bc (P := PM) tM2045 (bc (P := PM) tM4093 (bc (P := PM) tM4027 (bc (P := PM) tM3963 (bc (P := PM) tM3835 (bc (P := PM) tM3579 (bc (P := PM) tM3067 (bc (P := PM) tM2043 (bc (P := PM) tM4091 (bc (P := PM) tM4023 (bc (P := PM) tM3959 (bc (P := PM) tM3831 (bc (P := PM) tM3575 (bc (P := PM) tM3063 (bc (P := PM) tM2039 (bc (P := PM) tM4087 (bc (P := PM) tM4015 (bc (P := PM) tM3951 (bc (P := PM) tM3823 (bc (P := PM) tM3567 (bc (P := PM) tM3055 (bc (P := PM) tM2031 (bc (P := PM) tM4079 (bc (P := PM) tM3999 (bc (P := PM) tM3935 (bc (P := PM) tM3807 (bc (P := PM) tM3551 (bc (P := PM) tM3039 (bc (P := PM) tM2015 (bc (P := PM) tM4063 (bc (P := PM) tM4031 (bc (P := PM) tM3967 (bc (P := PM) tM3839 (bc (P := PM) tM3583 (bc (P := PM) tM3071 (bc (P := PM) tM2047 (bc (P := PM) tM4095 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g)
    (hnc : PEqualNP.NotBracket.notCount C ≤ 1) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (8647333406 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
  have hnc' : (C.gates.filter isNotGate).length ≤ (if true then 1 else 0) := by
    rw [← notCount_eq_isNotGate C]
    exact hnc
  have hb := buildNB_mono (to_buildNB C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 true 12 X_FULL (avM CELL_FULL) hnc' hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

end CircP

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hnc : PEqualNP.NotBracket.notCount C ≤ 1)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (8647333406 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_124871__k14_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) hnc (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 7]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [13, 17]⟩, ⟨.not, [14]⟩, ⟨.or, [6, 19]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [18, 20]⟩, ⟨.and, [0, 16]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [23, 24]⟩], 25⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124871__k14_aux

open PEqualNP.Outside.V_meta_124871__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124871__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8647333406 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8647333406 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_, ?_⟩, fun C hb hrb hnc hr => lower C hb hrb hnc hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
