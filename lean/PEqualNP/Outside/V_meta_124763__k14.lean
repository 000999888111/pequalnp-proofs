import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124763__k14_aux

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
def TARGET_FULL : ℕ := 4969973070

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
lemma hGOAL_eq : enc (allCells.map (fun p => (4969973070 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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
abbrev M60_100 : ℕ := 2 ^ 100 - 1
abbrev M60_156 : ℕ := 2 ^ 156 - 1
abbrev M60_320 : ℕ := 2 ^ 320 - 1
abbrev okM (gd bi : ℕ) (w : List W) : Bool := if okRoot M60_320 gd bi 13 w then !noptNB 68719476735 4969973070 63749503665 M60_320 gd true 13 0 (Nat.sub bi (sumC w)) w else true
abbrev L0 : List (ℕ × ℕ) := []
abbrev I0 : List W := mkInpwA 39258832896 4831985664 L0 INP_ALL
abbrev f0 (k : ℕ) (s : StB) : Bool := !noptNB 39258832896 4831985664 34426847232 0xff 0 s.nb k s.ls s.pz s.ws
abbrev r0 : List StB := ((sublistsReq 39258832896 [] I0).filter (okRoot 0xff 0 0 3)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev L5 : List (ℕ × ℕ) := []
abbrev I5 : List W := mkInpwA 47982837760 4966055936 L5 INP_ALL
abbrev f5 (k : ℕ) (s : StB) : Bool := !noptNB 47982837760 4966055936 43016781824 0x1ff 0 s.nb k s.ls s.pz s.ws
abbrev r5 : List StB := ((sublistsReq 47982837760 [] I5).filter (okRoot 0x1ff 0 0 3)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev L7 : List (ℕ × ℕ) := [(872418560,4)]
abbrev I7 : List W := mkInpwA 56706993408 4831839488 L7 INP_ALL
abbrev f7 (k : ℕ) (s : StB) : Bool := !noptNB 56706993408 4831839488 51875153920 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev r7 : List StB := ((sublistsReq 56706993408 [] I7).filter (okRoot 0xfffff 32 33 5)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L16 : List (ℕ × ℕ) := [(749731840,4)]
abbrev I16 : List W := mkInpwA 47994372096 4969201664 L16 INP_ALL
abbrev f16 (k : ℕ) (s : StB) : Bool := !noptNB 47994372096 4969201664 43025170432 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev r16 : List StB := ((sublistsReq 47994372096 [] I16).filter (okRoot 0xfffff 32 33 5)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L20 : List (ℕ × ℕ) := [(203840,4)]
abbrev I20 : List W := mkInpwA 52613553216 197696 L20 INP_ALL
abbrev f20 (k : ℕ) (s : StB) : Bool := !noptNB 52613553216 197696 52613355520 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev r20 : List StB := ((sublistsReq 52613553216 [] I20).filter (okRoot 0xfffff 32 32 4)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L22 : List (ℕ × ℕ) := [(477103872,6)]
abbrev I22 : List W := mkInpwA 1022365440 674235648 L22 INP_ALL
abbrev f22 (k : ℕ) (s : StB) : Bool := !noptNB 1022365440 674235648 348129792 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r22 : List StB := ((sublistsReq 1022365440 [] I22).filter (okRoot 0xfffffffff 32 33 7)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L24 : List (ℕ × ℕ) := [(30534534912,6)]
abbrev I24 : List W := mkInpwA 65431146240 4966057216 L24 INP_ALL
abbrev f24 (k : ℕ) (s : StB) : Bool := !noptNB 65431146240 4966057216 60465089024 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r24 : List StB := ((sublistsReq 65431146240 [] I24).filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L25 : List (ℕ × ℕ) := [(47994372096,6)]
abbrev I25 : List W := mkInpwA 65446871040 4969201664 L25 INP_ALL
abbrev f25 (k : ℕ) (s : StB) : Bool := !noptNB 65446871040 4969201664 60477669376 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r25 : List StB := ((sublistsReq 65446871040 [] I25).filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L27 : List (ℕ × ℕ) := [(1022365440,8),(65431146240,7)]
abbrev I27 : List W := mkInpwA 65446874880 4969202944 L27 INP_ALL
abbrev f27 (k : ℕ) (s : StB) : Bool := !noptNB 65446874880 4969202944 60477671936 0x7fffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev r27 : List StB := ((sublistsReq 65446874880 [] I27).filter (okRoot 0x7fffffffffffffff 2080 2144 8)).map (fun l => ⟨true, 0, Nat.sub 2144 (sumC l), l⟩)
abbrev L30 : List (ℕ × ℕ) := []
abbrev I30 : List W := mkInpwA 6922240 2719744 L30 (iA 4091)
abbrev f30 (k : ℕ) (s : StB) : Bool := !noptNB 6922240 2719744 4202496 0xff 0 s.nb k s.ls s.pz s.ws
abbrev r30 : List StB := ((sublistsReq 6922240 [] I30).filter (okRoot 0xff 0 0 4)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev L31 : List (ℕ × ℕ) := []
abbrev I31 : List W := mkInpwA 19332145152 589824 L31 (iA 4091)
abbrev f31 (k : ℕ) (s : StB) : Bool := !noptNB 19332145152 589824 19331555328 0xff 0 s.nb k s.ls s.pz s.ws
abbrev r31 : List StB := ((sublistsReq 19332145152 [] I31).filter (okRoot 0xff 0 0 4)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev L32 : List (ℕ × ℕ) := [(13086277632,4)]
abbrev I32 : List W := mkInpwA 30534647808 4429299712 L32 (iA 4091)
abbrev f32 (k : ℕ) (s : StB) : Bool := !noptNB 30534647808 4429299712 26105348096 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev r32 : List StB := ((sublistsReq 30534647808 [] I32).filter (okRoot 0xfffff 32 33 5)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L33 : List (ℕ × ℕ) := [(30534647808,6)]
abbrev I33 : List W := mkInpwA 30541987840 4432445440 L33 (iA 4091)
abbrev f33 (k : ℕ) (s : StB) : Bool := !noptNB 30541987840 4432445440 26109542400 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r33 : List StB := ((sublistsReq 30541987840 [] I33).filter (okRoot 0x7ffffffff 32 33 7)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L34 : List (ℕ × ℕ) := []
abbrev I34 : List W := mkInpwA 6922240 2719744 L34 (iA 3967)
abbrev f34 (k : ℕ) (s : StB) : Bool := !noptNB 6922240 2719744 4202496 0xff 0 s.nb k s.ls s.pz s.ws
abbrev r34 : List StB := ((sublistsReq 6922240 [] I34).filter (okRoot 0xff 0 0 4)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev L35 : List (ℕ × ℕ) := [(15267323904,5)]
abbrev I35 : List W := mkInpwA 32715694080 4429299712 L35 (iA 3967)
abbrev f35 (k : ℕ) (s : StB) : Bool := !noptNB 32715694080 4429299712 28286394368 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r35 : List StB := ((sublistsReq 32715694080 [] I35).filter (okRoot 0x7ffffffff 32 33 6)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L38 : List (ℕ × ℕ) := []
abbrev I38 : List W := mkInpwA 553785408 537002048 L38 (iA 4093)
abbrev f38 (k : ℕ) (s : StB) : Bool := !noptNB 553785408 537002048 16783360 0x1ff 0 s.nb k s.ls s.pz s.ws
abbrev r38 : List StB := ((sublistsReq 553785408 [] I38).filter (okRoot 0x1ff 0 0 4)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev L40 : List (ℕ × ℕ) := [(203840,5)]
abbrev I40 : List W := mkInpwA 822287424 537068608 L40 (iA 4093)
abbrev f40 (k : ℕ) (s : StB) : Bool := !noptNB 822287424 537068608 285218816 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev r40 : List StB := ((sublistsReq 822287424 [] I40).filter (okRoot 0xfffff 32 33 6)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L46 : List (ℕ × ℕ) := [(402654744,5)]
abbrev I46 : List W := mkInpwA 939527736 671089672 L46 (iA 4093)
abbrev f46 (k : ℕ) (s : StB) : Bool := !noptNB 939527736 671089672 268438064 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev r46 : List StB := ((sublistsReq 939527736 [] I46).filter (okRoot 0xfffff 32 33 6)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L49 : List (ℕ × ℕ) := [(104025,7)]
abbrev I49 : List W := mkInpwA 120669 116044 L49 (iA 4093)
abbrev f49 (k : ℕ) (s : StB) : Bool := !noptNB 120669 116044 4625 0xffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r49 : List StB := ((sublistsReq 120669 [] I49).filter (okRoot 0xffffffff 32 32 7)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L50 : List (ℕ × ℕ) := [(170601,7)]
abbrev I50 : List W := mkInpwA 187245 180556 L50 (iA 4093)
abbrev f50 (k : ℕ) (s : StB) : Bool := !noptNB 187245 180556 6689 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r50 : List StB := ((sublistsReq 187245 [] I50).filter (okRoot 0x7ffffffff 32 32 7)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L51 : List (ℕ × ℕ) := [(104025,7)]
abbrev I51 : List W := mkInpwA 237177 230472 L51 (iA 4093)
abbrev f51 (k : ℕ) (s : StB) : Bool := !noptNB 237177 230472 6705 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r51 : List StB := ((sublistsReq 237177 [] I51).filter (okRoot 0xfffffffff 32 32 7)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L52 : List (ℕ × ℕ) := [(419534400,7)]
abbrev I52 : List W := mkInpwA 956538432 671319104 L52 (iA 4093)
abbrev f52 (k : ℕ) (s : StB) : Bool := !noptNB 956538432 671319104 285219328 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r52 : List StB := ((sublistsReq 956538432 [] I52).filter (okRoot 0x7ffffffff 32 32 7)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L53 : List (ℕ × ℕ) := [(687868521,7)]
abbrev I53 : List W := mkInpwA 956305017 671089736 L53 (iA 4093)
abbrev f53 (k : ℕ) (s : StB) : Bool := !noptNB 956305017 671089736 285215281 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r53 : List StB := ((sublistsReq 956305017 [] I53).filter (okRoot 0x7ffffffff 32 32 7)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L54 : List (ℕ × ℕ) := [(120669,8),(218104653,7),(419534400,7),(469763868,7)]
abbrev I54 : List W := mkInpwA 486659933 134333772 L54 (iA 4093)
abbrev f54 (k : ℕ) (s : StB) : Bool := !noptNB 486659933 134333772 352326161 0x7fffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev r54 : List StB := ((sublistsReq 486659933 [] I54).filter (okRoot 0x7fffffffffffffff 8521760 9054369 9)).map (fun l => ⟨true, 0, Nat.sub 9054369 (sumC l), l⟩)
abbrev L55 : List (ℕ × ℕ) := [(237177,8),(956305017,8),(956538432,8),(104025,7),(687868521,7)]
abbrev I55 : List W := mkInpwA 956538489 671319112 L55 (iA 4093)
abbrev f55 (k : ℕ) (s : StB) : Bool := !noptNB 956538489 671319112 285219377 0xffffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev r55 : List StB := ((sublistsReq 956538489 [] I55).filter (okRoot 0xffffffffffffffff 545392672 579475553 9)).map (fun l => ⟨true, 0, Nat.sub 579475553 (sumC l), l⟩)
abbrev L58 : List (ℕ × ℕ) := [(153920,5)]
abbrev I58 : List W := mkInpwA 889412928 537085248 L58 (iA 4091)
abbrev f58 (k : ℕ) (s : StB) : Bool := !noptNB 889412928 537085248 352327680 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r58 : List StB := ((sublistsReq 889412928 [] I58).filter (okRoot 0x7ffffffff 32 33 6)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L59 : List (ℕ × ℕ) := [(233016,6)]
abbrev I59 : List W := mkInpwA 939757112 671319048 L59 (iA 4091)
abbrev f59 (k : ℕ) (s : StB) : Bool := !noptNB 939757112 671319048 268438064 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r59 : List StB := ((sublistsReq 939757112 [] I59).filter (okRoot 0x7ffffffff 32 33 7)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L67 : List (ℕ × ℕ) := [(738380588,8),(738200364,7),(187245,8),(604127268,5),(201376512,5),(218157901,7)]
abbrev I67 : List W := mkInpwA 755161965 671269196 L67 (iA 3839)
abbrev f67 (k : ℕ) (s : StB) : Bool := !noptNB 755161965 671269196 83892769 0x7fffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev r67 : List StB := ((sublistsReq 755161965 [] I67).filter (okRoot 0x7fffffffffffffff 34905131040 37120776353 9)).map (fun l => ⟨true, 0, Nat.sub 37120776353 (sumC l), l⟩)
abbrev q67 : List StB := [126,125,123,119,127].map (fun m => let l := pickBits I67 m; ⟨true, 0, Nat.sub 37120776353 (sumC l), l⟩)
abbrev L73 : List (ℕ × ℕ) := [(822287424,7)]
abbrev I73 : List W := mkInpwA 822287473 537068608 L73 (iA 2047)
abbrev f73 (k : ℕ) (s : StB) : Bool := !noptNB 822287473 537068608 285218865 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r73 : List StB := ((sublistsReq 822287473 [] I73).filter (okRoot 0x7ffffffff 32 32 7)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L74 : List (ℕ × ℕ) := [(620910949,8),(822287473,8),(872631604,8),(620759397,7)]
abbrev I74 : List W := mkInpwA 889412981 537085252 L74 (iA 2047)
abbrev f74 (k : ℕ) (s : StB) : Bool := !noptNB 889412981 537085252 352327729 0xffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev r74 : List StB := ((sublistsReq 889412981 [] I74).filter (okRoot 0xffffffffffffffff 8521760 9050209 9)).map (fun l => ⟨true, 0, Nat.sub 9050209 (sumC l), l⟩)
abbrev L82 : List (ℕ × ℕ) := [(108186,7),(234939278,8),(1430,5),(1820,5),(90134,5)]
abbrev I82 : List W := mkInpwA 503441310 134333710 L82 (iA 4094)
abbrev f82 (k : ℕ) (s : StB) : Bool := !noptNB 503441310 134333710 369107600 0x7fffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev r82 : List StB := ((sublistsReq 503441310 [] I82).filter (okRoot 0x7fffffffffffffff 545392672 613566562 9)).map (fun l => ⟨true, 0, Nat.sub 613566562 (sumC l), l⟩)
abbrev q82 : List StB := [119,111,95,63,127].map (fun m => let l := pickBits I82 m; ⟨true, 0, Nat.sub 613566562 (sumC l), l⟩)
abbrev L90 : List (ℕ × ℕ) := [(301991058,5)]
abbrev I90 : List W := mkInpwA 838864050 536871938 L90 (iA 4094)
abbrev f90 (k : ℕ) (s : StB) : Bool := !noptNB 838864050 536871938 301992112 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev r90 : List StB := ((sublistsReq 838864050 [] I90).filter (okRoot 0x3ffff 32 32 5)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L92 : List (ℕ × ℕ) := [(79059,7),(208050,7),(145635,6)]
abbrev I92 : List W := mkInpwA 212211 197698 L92 (iA 4094)
abbrev f92 (k : ℕ) (s : StB) : Bool := !noptNB 212211 197698 14513 0x7ffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev r92 : List StB := ((sublistsReq 212211 [] I92).filter (okRoot 0x7ffffffff 133152 141409 8)).map (fun l => ⟨true, 0, Nat.sub 141409 (sumC l), l⟩)
abbrev q92 : List StB := [59,55,47,31,63].map (fun m => let l := pickBits I92 m; ⟨true, 0, Nat.sub 141409 (sumC l), l⟩)
abbrev L93 : List (ℕ × ℕ) := [(208050,7),(839065650,7)]
abbrev I93 : List W := mkInpwA 839068850 537068546 L93 (iA 4094)
abbrev f93 (k : ℕ) (s : StB) : Bool := !noptNB 839068850 537068546 302000304 0x7ffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev r93 : List StB := ((sublistsReq 839068850 [] I93).filter (okRoot 0x7ffffffff 2080 2145 8)).map (fun l => ⟨true, 0, Nat.sub 2145 (sumC l), l⟩)
abbrev L94 : List (ℕ × ℕ) := [(212211,9),(95703,8),(224694,8)]
abbrev I94 : List W := mkInpwA 228855 214342 L94 (iA 4094)
abbrev f94 (k : ℕ) (s : StB) : Bool := !noptNB 228855 214342 14513 0xffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev r94 : List StB := ((sublistsReq 228855 [] I94).filter (okRoot 0xffffffffffffff 133152 137312 9)).map (fun l => ⟨true, 0, Nat.sub 137312 (sumC l), l⟩)
abbrev L97 : List (ℕ × ℕ) := [(654473664,8),(620910912,7),(455,5),(145635,6),(637536678,6)]
abbrev I97 : List W := mkInpwA 654473703 537018694 L97 (iA 4093)
abbrev f97 (k : ℕ) (s : StB) : Bool := !noptNB 654473703 537018694 117455009 0x7fffffffffffffff 545392672 s.nb k s.ls s.pz s.ws
abbrev r97 : List StB := ((sublistsReq 654473703 [] I97).filter (okRoot 0x7fffffffffffffff 545392672 596527265 9)).map (fun l => ⟨true, 0, Nat.sub 596527265 (sumC l), l⟩)
abbrev q97 : List StB := [119,111,95,63,127].map (fun m => let l := pickBits I97 m; ⟨true, 0, Nat.sub 596527265 (sumC l), l⟩)
abbrev L98 : List (ℕ × ℕ) := [(208050,6)]
abbrev I98 : List W := mkInpwA 839068850 537068546 L98 (iA 4091)
abbrev f98 (k : ℕ) (s : StB) : Bool := !noptNB 839068850 537068546 302000304 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r98 : List StB := ((sublistsReq 839068850 [] I98).filter (okRoot 0x7ffffffff 32 33 7)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L101 : List (ℕ × ℕ) := [(905973174,9)]
abbrev I101 : List W := mkInpwA 906194358 537085190 L101 (iA 4079)
abbrev f101 (k : ℕ) (s : StB) : Bool := !noptNB 906194358 537085190 369109168 0xffffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r101 : List StB := ((sublistsReq 906194358 [] I101).filter (okRoot 0xffffffffffffffff 32 32 9)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L103 : List (ℕ × ℕ) := [(839068850,9),(108186,7)]
abbrev I103 : List W := mkInpwA 973319866 671319050 L103 (iA 4094)
abbrev f103 (k : ℕ) (s : StB) : Bool := !noptNB 973319866 671319050 302000816 0xffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev r103 : List StB := ((sublistsReq 973319866 [] I103).filter (okRoot 0xffffffffffffffff 2080 2208 9)).map (fun l => ⟨true, 0, Nat.sub 2208 (sumC l), l⟩)
abbrev L106 : List (ℕ × ℕ) := [(973082298,9),(469763868,7),(1430,5)]
abbrev I106 : List W := mkInpwA 1040191422 671089934 L106 (iA 4093)
abbrev f106 (k : ℕ) (s : StB) : Bool := !noptNB 1040191422 671089934 369101488 0xffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev r106 : List StB := ((sublistsReq 1040191422 [] I106).filter (okRoot 0xffffffffffffff 133152 149664 9)).map (fun l => ⟨true, 0, Nat.sub 149664 (sumC l), l⟩)
abbrev LS113_0 : List (ℕ × ℕ) := [(503441310,10),(839068850,9)]
abbrev IS113_0 : List W := mkInpwA 1040445374 671335694 LS113_0 (iA 4094)
abbrev fS113_0 (k : ℕ) (s : StB) : Bool := !noptNB 1040445374 671335694 369109680 M60_99 2080 s.nb k s.ls s.pz s.ws
abbrev rS113_0 : List StB := ((sublistsReq 1040445374 [] IS113_0).filter (fun l => reqIn 1040445374 [] l && okRoot M60_99 2080 2144 10 l)).map (fun l => ⟨true, 0, Nat.sub 2144 (sumC l), l⟩)
abbrev LS113_1 : List (ℕ × ℕ) := [(1040191422,10)]
abbrev IS113_1 : List W := mkInpwA 1040445374 671335694 LS113_1 (iA 4093)
abbrev fS113_1 (k : ℕ) (s : StB) : Bool := !noptNB 1040445374 671335694 369109680 M60_99 32 s.nb k s.ls s.pz s.ws
abbrev rS113_1 : List StB := ((sublistsReq 1040445374 [63] IS113_1).filter (fun l => reqIn 1040445374 [63] l && okRoot M60_99 32 32 10 l)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev LS113_2 : List (ℕ × ℕ) := [(1040191422,10)]
abbrev IS113_2 : List W := mkInpwA 1040445374 671335694 LS113_2 (iA 4079)
abbrev fS113_2 (k : ℕ) (s : StB) : Bool := !noptNB 1040445374 671335694 369109680 M60_99 32 s.nb k s.ls s.pz s.ws
abbrev rS113_2 : List StB := ((sublistsReq 1040445374 [4032,63] IS113_2).filter (fun l => reqIn 1040445374 [4032,63] l && okRoot M60_99 32 32 10 l)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev LS113_3 : List (ℕ × ℕ) := [(906194358,10)]
abbrev IS113_3 : List W := mkInpwA 1040445374 671335694 LS113_3 (iA 3967)
abbrev fS113_3 (k : ℕ) (s : StB) : Bool := !noptNB 1040445374 671335694 369109680 M60_99 32 s.nb k s.ls s.pz s.ws
abbrev rS113_3 : List StB := ((sublistsReq 1040445374 [1056964608,4032,63] IS113_3).filter (fun l => reqIn 1040445374 [1056964608,4032,63] l && okRoot M60_99 32 32 10 l)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev LS113_4 : List (ℕ × ℕ) := [(771943342,10)]
abbrev IS113_4 : List W := mkInpwA 1040445374 671335694 LS113_4 (iA 3839)
abbrev fS113_4 (k : ℕ) (s : StB) : Bool := !noptNB 1040445374 671335694 369109680 M60_99 32 s.nb k s.ls s.pz s.ws
abbrev rS113_4 : List StB := ((sublistsReq 1040445374 [2181570690,1056964608,4032,63] IS113_4).filter (fun l => reqIn 1040445374 [2181570690,1056964608,4032,63] l && okRoot M60_99 32 32 10 l)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev LS113_5 : List (ℕ × ℕ) := [(503441310,10)]
abbrev IS113_5 : List W := mkInpwA 1040445374 671335694 LS113_5 (iA 3583)
abbrev fS113_5 (k : ℕ) (s : StB) : Bool := !noptNB 1040445374 671335694 369109680 M60_99 32 s.nb k s.ls s.pz s.ws
abbrev rS113_5 : List StB := ((sublistsReq 1040445374 [4363141380,2181570690,1056964608,4032,63] IS113_5).filter (fun l => reqIn 1040445374 [4363141380,2181570690,1056964608,4032,63] l && okRoot M60_99 32 32 10 l)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev LS113_6 : List (ℕ × ℕ) := [(973319866,10)]
abbrev IS113_6 : List W := mkInpwA 1040445374 671335694 LS113_6 (iA 3071)
abbrev fS113_6 (k : ℕ) (s : StB) : Bool := !noptNB 1040445374 671335694 369109680 M60_99 32 s.nb k s.ls s.pz s.ws
abbrev rS113_6 : List StB := ((sublistsReq 1040445374 [8726282760,4363141380,2181570690,1056964608,4032,63] IS113_6).filter (fun l => reqIn 1040445374 [8726282760,4363141380,2181570690,1056964608,4032,63] l && okRoot M60_99 32 32 10 l)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev LS113_7 : List (ℕ × ℕ) := [(906194358,10)]
abbrev IS113_7 : List W := mkInpwA 1040445374 671335694 LS113_7 (iA 2047)
abbrev fS113_7 (k : ℕ) (s : StB) : Bool := !noptNB 1040445374 671335694 369109680 M60_99 32 s.nb k s.ls s.pz s.ws
abbrev rS113_7 : List StB := ((sublistsReq 1040445374 [17452565520,8726282760,4363141380,2181570690,1056964608,4032,63] IS113_7).filter (fun l => reqIn 1040445374 [17452565520,8726282760,4363141380,2181570690,1056964608,4032,63] l && okRoot M60_99 32 32 10 l)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev LS113_8 : List (ℕ × ℕ) := [(839068850,8),(872631604,8),(172074,5),(106522,5)]
abbrev IS113_8 : List W := mkInpwA 1040445374 671335694 LS113_8 (iA 4091)
abbrev fS113_8 (k : ℕ) (s : StB) : Bool := !noptNB 1040445374 671335694 369109680 M60_99 8521760 s.nb k s.ls s.pz s.ws
abbrev rS113_8 : List StB := ((sublistsReq 1040445374 [34905131040,17452565520,8726282760,4363141380,2181570690,1056964608,4032,63] IS113_8).filter (fun l => reqIn 1040445374 [34905131040,17452565520,8726282760,4363141380,2181570690,1056964608,4032,63] l && okRoot M60_99 8521760 9853090 10 l)).map (fun l => ⟨true, 0, Nat.sub 9853090 (sumC l), l⟩)
abbrev qS113_8 : List StB := [255].map (fun m => let l := pickBits IS113_8 m; ⟨true, 0, Nat.sub 9853090 (sumC l), l⟩)
abbrev KS113_8 : List StB := qS113_8.flatMap (kidsLB 1040445374 M60_99 8521760 9)
abbrev LS113_9 : List (ℕ × ℕ) := [(1006636860,8),(108186,6),(637689894,6),(208050,6),(839065650,6),(872418612,6),(939527736,6)]
abbrev IS113_9 : List W := mkInpwA 1040445374 671335694 LS113_9 INP_ALL
abbrev fS113_9 (k : ℕ) (s : StB) : Bool := !noptNB 1040445374 671335694 369109680 M60_99 2233928386592 s.nb k s.ls s.pz s.ws
abbrev rS113_9 : List StB := ((sublistsReq 1040445374 [258048,34905131040,17452565520,8726282760,4363141380,2181570690,1056964608,4032,63] IS113_9).filter (fun l => reqIn 1040445374 [258048,34905131040,17452565520,8726282760,4363141380,2181570690,1056964608,4032,63] l && okRoot M60_99 2233928386592 2513169434914 10 l)).map (fun l => ⟨true, 0, Nat.sub 2513169434914 (sumC l), l⟩)
abbrev qS113_9 : List StB := [511].map (fun m => let l := pickBits IS113_9 m; ⟨true, 0, Nat.sub 2513169434914 (sumC l), l⟩)
abbrev KS113_9 : List StB := qS113_9.flatMap (kidsLB 1040445374 M60_99 2233928386592 9)
abbrev L118 : List (ℕ × ℕ) := [(28360417280,7),(13086277632,5)]
abbrev I118 : List W := mkInpwA 32723558400 4432969728 L118 (iA 4063)
abbrev f118 (k : ℕ) (s : StB) : Bool := !noptNB 32723558400 4432969728 28290588672 0xffffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev r118 : List StB := ((sublistsReq 32723558400 [] I118).filter (okRoot 0xffffffffffffffff 2080 2273 8)).map (fun l => ⟨true, 0, Nat.sub 2273 (sumC l), l⟩)
abbrev q118 : List StB := [119,111,95,63,127].map (fun m => let l := pickBits I118 m; ⟨true, 0, Nat.sub 2273 (sumC l), l⟩)
abbrev L122 : List (ℕ × ℕ) := [(41439723558,6)]
abbrev I122 : List W := mkInpwA 58888249398 4832051206 L122 (iA 3935)
abbrev f122 (k : ℕ) (s : StB) : Bool := !noptNB 58888249398 4832051206 54056198192 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r122 : List StB := ((sublistsReq 58888249398 [] I122).filter (okRoot 0x7fffffffffffffff 32 34 8)).map (fun l => ⟨true, 0, Nat.sub 34 (sumC l), l⟩)
abbrev L123 : List (ℕ × ℕ) := [(839065650,7)]
abbrev I123 : List W := mkInpwA 63250341946 671318026 L123 (iA 3935)
abbrev f123 (k : ℕ) (s : StB) : Bool := !noptNB 63250341946 671318026 62579023920 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r123 : List StB := ((sublistsReq 63250341946 [] I123).filter (okRoot 0x7fffffffffffffff 32 33 8)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L124 : List (ℕ × ℕ) := [(32715694110,9),(58888249398,9),(63250341946,9),(41439723558,6)]
abbrev I124 : List W := mkInpwA 67612434494 4966301710 L124 (iA 3935)
abbrev f124 (k : ℕ) (s : StB) : Bool := !noptNB 67612434494 4966301710 62646132784 M60_100 8521760 s.nb k s.ls s.pz s.ws
abbrev r124 : List StB := ((sublistsReq 67612434494 [] I124).filter (okRoot M60_100 8521760 9574497 10)).map (fun l => ⟨true, 0, Nat.sub 9574497 (sumC l), l⟩)
abbrev q124 : List StB := [127].map (fun m => let l := pickBits I124 m; ⟨true, 0, Nat.sub 9574497 (sumC l), l⟩)
abbrev K124 : List StB := q124.flatMap (kidsLB 67612434494 M60_100 8521760 9)
abbrev L125 : List (ℕ × ℕ) := []
abbrev I125 : List W := mkInpwA 55834578176 4294968576 L125 (iA 3807)
abbrev f125 (k : ℕ) (s : StB) : Bool := !noptNB 55834578176 4294968576 51539609600 0x1ff 0 s.nb k s.ls s.pz s.ws
abbrev r125 : List StB := ((sublistsReq 55834578176 [] I125).filter (okRoot 0x1ff 0 0 3)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev L127 : List (ℕ × ℕ) := []
abbrev I127 : List W := mkInpwA 56706990080 4831838208 L127 (iA 3807)
abbrev f127 (k : ℕ) (s : StB) : Bool := !noptNB 56706990080 4831838208 51875151872 0xff 0 s.nb k s.ls s.pz s.ws
abbrev r127 : List StB := ((sublistsReq 56706990080 [] I127).filter (okRoot 0xff 0 0 4)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev L128 : List (ℕ × ℕ) := []
abbrev I128 : List W := mkInpwA 47982837760 4966055936 L128 (iA 3807)
abbrev f128 (k : ℕ) (s : StB) : Bool := !noptNB 47982837760 4966055936 43016781824 0x1ff 0 s.nb k s.ls s.pz s.ws
abbrev r128 : List StB := ((sublistsReq 47982837760 [] I128).filter (okRoot 0x1ff 0 0 4)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev L129 : List (ℕ × ℕ) := [(40802189350,4)]
abbrev I129 : List W := mkInpwA 40802344998 4295114758 L129 (iA 3807)
abbrev f129 (k : ℕ) (s : StB) : Bool := !noptNB 40802344998 4295114758 36507230240 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev r129 : List StB := ((sublistsReq 40802344998 [] I129).filter (okRoot 0xfffff 32 33 5)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L130 : List (ℕ × ℕ) := [(47982837760,5)]
abbrev I130 : List W := mkInpwA 47982837804 4966055948 L130 (iA 3807)
abbrev f130 (k : ℕ) (s : StB) : Bool := !noptNB 47982837804 4966055948 43016781856 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev r130 : List StB := ((sublistsReq 47982837804 [] I130).filter (okRoot 0xfffff 32 33 6)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L131 : List (ℕ × ℕ) := [(40802344998,6)]
abbrev I131 : List W := mkInpwA 49392312366 4295147534 L131 (iA 3807)
abbrev f131 (k : ℕ) (s : StB) : Bool := !noptNB 49392312366 4295147534 45097164832 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r131 : List StB := ((sublistsReq 49392312366 [] I131).filter (okRoot 0x7ffffffff 32 33 7)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L132 : List (ℕ × ℕ) := [(47982837804,7)]
abbrev I132 : List W := mkInpwA 50163875886 4966055950 L132 (iA 3807)
abbrev f132 (k : ℕ) (s : StB) : Bool := !noptNB 50163875886 4966055950 45197819936 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r132 : List StB := ((sublistsReq 50163875886 [] I132).filter (okRoot 0xfffffffff 32 33 8)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L133 : List (ℕ × ℕ) := []
abbrev I133 : List W := mkInpwA 30534533120 4429185024 L133 (iA 3551)
abbrev f133 (k : ℕ) (s : StB) : Bool := !noptNB 30534533120 4429185024 26105348096 0xff 0 s.nb k s.ls s.pz s.ws
abbrev r133 : List StB := ((sublistsReq 30534533120 [] I133).filter (okRoot 0xff 0 0 4)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev L134 : List (ℕ × ℕ) := [(704643114,4)]
abbrev I134 : List W := mkInpwA 45801799722 671088650 L134 (iA 3551)
abbrev f134 (k : ℕ) (s : StB) : Bool := !noptNB 45801799722 671088650 45130711072 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev r134 : List StB := ((sublistsReq 45801799722 [] I134).filter (okRoot 0xfffff 32 33 5)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L136 : List (ℕ × ℕ) := [(30534533120,5)]
abbrev I136 : List W := mkInpwA 30534534912 4429186304 L136 (iA 3551)
abbrev f136 (k : ℕ) (s : StB) : Bool := !noptNB 30534534912 4429186304 26105348608 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev r136 : List StB := ((sublistsReq 30534534912 [] I136).filter (okRoot 0xfffff 32 33 6)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L137 : List (ℕ × ℕ) := [(27917393946,6)]
abbrev I137 : List W := mkInpwA 27917395610 99338 L137 (iA 3551)
abbrev f137 (k : ℕ) (s : StB) : Bool := !noptNB 27917395610 99338 27917296272 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r137 : List StB := ((sublistsReq 27917395610 [] I137).filter (okRoot 0x7ffffffff 32 33 7)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L138 : List (ℕ × ℕ) := [(27917393946,6)]
abbrev I138 : List W := mkInpwA 28353601562 134316042 L138 (iA 3551)
abbrev f138 (k : ℕ) (s : StB) : Bool := !noptNB 28353601562 134316042 28219285520 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r138 : List StB := ((sublistsReq 28353601562 [] I138).filter (okRoot 0x7ffffffff 32 33 7)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L139 : List (ℕ × ℕ) := [(28353601562,8),(30534533120,5),(13086228492,5),(27917393946,6)]
abbrev I139 : List W := mkInpwA 32715694110 4429299726 L139 (iA 3551)
abbrev f139 (k : ℕ) (s : StB) : Bool := !noptNB 32715694110 4429299726 28286394384 0xffffffffffffffff 8521760 s.nb k s.ls s.pz s.ws
abbrev r139 : List StB := ((sublistsReq 32715694110 [] I139).filter (okRoot 0xffffffffffffffff 8521760 9324833 9)).map (fun l => ⟨true, 0, Nat.sub 9324833 (sumC l), l⟩)
abbrev q139 : List StB := [63].map (fun m => let l := pickBits I139 m; ⟨true, 0, Nat.sub 9324833 (sumC l), l⟩)
abbrev K139 : List StB := q139.flatMap (kidsLB 32715694110 0xffffffffffffffff 8521760 8)
abbrev L141 : List (ℕ × ℕ) := [(108186,7)]
abbrev I141 : List W := mkInpwA 27917395610 99338 L141 (iA 3039)
abbrev f141 (k : ℕ) (s : StB) : Bool := !noptNB 27917395610 99338 27917296272 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r141 : List StB := ((sublistsReq 27917395610 [] I141).filter (okRoot 0x7ffffffff 32 32 7)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev L142 : List (ℕ × ℕ) := [(56706993408,6)]
abbrev I142 : List W := mkInpwA 58888252800 4832052480 L142 (iA 3039)
abbrev f142 (k : ℕ) (s : StB) : Bool := !noptNB 58888252800 4832052480 54056200320 0x7fffffffffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r142 : List StB := ((sublistsReq 58888252800 [] I142).filter (okRoot 0x7fffffffffffffff 32 34 8)).map (fun l => ⟨true, 0, Nat.sub 34 (sumC l), l⟩)
abbrev L144 : List (ℕ × ℕ) := [(27917395610,8),(32715573150,9),(32715694110,9),(32715696000,9),(30534534912,6)]
abbrev I144 : List W := mkInpwA 32715696030 4429301006 L144 (iA 3039)
abbrev f144 (k : ℕ) (s : StB) : Bool := !noptNB 32715696030 4429301006 28286395024 M60_100 545392672 s.nb k s.ls s.pz s.ws
abbrev r144 : List StB := ((sublistsReq 32715696030 [] I144).filter (okRoot M60_100 545392672 612767842 10)).map (fun l => ⟨true, 0, Nat.sub 612767842 (sumC l), l⟩)
abbrev q144 : List StB := [127].map (fun m => let l := pickBits I144 m; ⟨true, 0, Nat.sub 612767842 (sumC l), l⟩)
abbrev K144 : List StB := q144.flatMap (kidsLB 32715696030 M60_100 545392672 9)
abbrev L147 : List (ℕ × ℕ) := [(41439723558,7),(56706993408,7)]
abbrev I147 : List W := mkInpwA 58888031670 4831839494 L147 (iA 2015)
abbrev f147 (k : ℕ) (s : StB) : Bool := !noptNB 58888031670 4831839494 54056192176 0xfffffffffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev r147 : List StB := ((sublistsReq 58888031670 [] I147).filter (okRoot 0xfffffffffffffff 2080 2210 9)).map (fun l => ⟨true, 0, Nat.sub 2210 (sumC l), l⟩)
abbrev LS148_0 : List (ℕ × ℕ) := [(67612434494,11)]
abbrev IS148_0 : List W := mkInpwA 67612438462 4966302990 LS148_0 (iA 3935)
abbrev fS148_0 (k : ℕ) (s : StB) : Bool := !noptNB 67612438462 4966302990 62646135472 M60_156 32 s.nb k s.ls s.pz s.ws
abbrev rS148_0 : List StB := ((sublistsReq 67612438462 [] IS148_0).filter (fun l => reqIn 67612438462 [] l && okRoot M60_156 32 32 11 l)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev LS148_1 : List (ℕ × ℕ) := [(50163875886,9)]
abbrev IS148_1 : List W := mkInpwA 67612438462 4966302990 LS148_1 (iA 3807)
abbrev fS148_1 (k : ℕ) (s : StB) : Bool := !noptNB 67612438462 4966302990 62646135472 M60_156 32 s.nb k s.ls s.pz s.ws
abbrev rS148_1 : List StB := ((sublistsReq 67612438462 [2181570690] IS148_1).filter (fun l => reqIn 67612438462 [2181570690] l && okRoot M60_156 32 34 11 l)).map (fun l => ⟨true, 0, Nat.sub 34 (sumC l), l⟩)
abbrev LS148_2 : List (ℕ × ℕ) := [(32715694110,10)]
abbrev IS148_2 : List W := mkInpwA 67612438462 4966302990 LS148_2 (iA 3551)
abbrev fS148_2 (k : ℕ) (s : StB) : Bool := !noptNB 67612438462 4966302990 62646135472 M60_156 32 s.nb k s.ls s.pz s.ws
abbrev rS148_2 : List StB := ((sublistsReq 67612438462 [4363141380,2181570690] IS148_2).filter (fun l => reqIn 67612438462 [4363141380,2181570690] l && okRoot M60_156 32 33 11 l)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev LS148_3 : List (ℕ × ℕ) := [(32715696030,11)]
abbrev IS148_3 : List W := mkInpwA 67612438462 4966302990 LS148_3 (iA 3039)
abbrev fS148_3 (k : ℕ) (s : StB) : Bool := !noptNB 67612438462 4966302990 62646135472 M60_156 32 s.nb k s.ls s.pz s.ws
abbrev rS148_3 : List StB := ((sublistsReq 67612438462 [8726282760,4363141380,2181570690] IS148_3).filter (fun l => reqIn 67612438462 [8726282760,4363141380,2181570690] l && okRoot M60_156 32 32 11 l)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev LS148_4 : List (ℕ × ℕ) := [(58888031670,10)]
abbrev IS148_4 : List W := mkInpwA 67612438462 4966302990 LS148_4 (iA 2015)
abbrev fS148_4 (k : ℕ) (s : StB) : Bool := !noptNB 67612438462 4966302990 62646135472 M60_156 32 s.nb k s.ls s.pz s.ws
abbrev rS148_4 : List StB := ((sublistsReq 67612438462 [17452565520,8726282760,4363141380,2181570690] IS148_4).filter (fun l => reqIn 67612438462 [17452565520,8726282760,4363141380,2181570690] l && okRoot M60_156 32 33 11 l)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev LS148_5 : List (ℕ × ℕ) := []
abbrev IS148_5 : List W := mkInpwA 67612438462 4966302990 LS148_5 (iA 4061)
abbrev fS148_5 (k : ℕ) (s : StB) : Bool := !noptNB 67612438462 4966302990 62646135472 M60_156 0 s.nb k s.ls s.pz s.ws
abbrev rS148_5 : List StB := ((sublistsReq 67612438462 [34905131040,17452565520,8726282760,4363141380,2181570690] IS148_5).filter (fun l => reqIn 67612438462 [34905131040,17452565520,8726282760,4363141380,2181570690] l && okRoot M60_156 0 0 11 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS148_6 : List (ℕ × ℕ) := []
abbrev IS148_6 : List W := mkInpwA 67612438462 4966302990 LS148_6 (iA 4059)
abbrev fS148_6 (k : ℕ) (s : StB) : Bool := !noptNB 67612438462 4966302990 62646135472 M60_156 0 s.nb k s.ls s.pz s.ws
abbrev rS148_6 : List StB := ((sublistsReq 67612438462 [4032,34905131040,17452565520,8726282760,4363141380,2181570690] IS148_6).filter (fun l => reqIn 67612438462 [4032,34905131040,17452565520,8726282760,4363141380,2181570690] l && okRoot M60_156 0 0 11 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS148_7 : List (ℕ × ℕ) := []
abbrev IS148_7 : List W := mkInpwA 67612438462 4966302990 LS148_7 (iA 4062)
abbrev fS148_7 (k : ℕ) (s : StB) : Bool := !noptNB 67612438462 4966302990 62646135472 M60_156 0 s.nb k s.ls s.pz s.ws
abbrev rS148_7 : List StB := ((sublistsReq 67612438462 [258048,4032,34905131040,17452565520,8726282760,4363141380,2181570690] IS148_7).filter (fun l => reqIn 67612438462 [258048,4032,34905131040,17452565520,8726282760,4363141380,2181570690] l && okRoot M60_156 0 0 11 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS148_8 : List (ℕ × ℕ) := []
abbrev IS148_8 : List W := mkInpwA 67612438462 4966302990 LS148_8 (iA 4047)
abbrev fS148_8 (k : ℕ) (s : StB) : Bool := !noptNB 67612438462 4966302990 62646135472 M60_156 0 s.nb k s.ls s.pz s.ws
abbrev rS148_8 : List StB := ((sublistsReq 67612438462 [63,258048,4032,34905131040,17452565520,8726282760,4363141380,2181570690] IS148_8).filter (fun l => reqIn 67612438462 [63,258048,4032,34905131040,17452565520,8726282760,4363141380,2181570690] l && okRoot M60_156 0 0 11 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS148_9 : List (ℕ × ℕ) := [(65431146300,9),(32715694110,9),(27917395610,7),(13086277632,5)]
abbrev IS148_9 : List W := mkInpwA 67612438462 4966302990 LS148_9 (iA 4063)
abbrev fS148_9 (k : ℕ) (s : StB) : Bool := !noptNB 67612438462 4966302990 62646135472 M60_156 8521760 s.nb k s.ls s.pz s.ws
abbrev rS148_9 : List StB := ((sublistsReq 67612438462 [1056964608,63,258048,4032,34905131040,17452565520,8726282760,4363141380,2181570690] IS148_9).filter (fun l => reqIn 67612438462 [1056964608,63,258048,4032,34905131040,17452565520,8726282760,4363141380,2181570690] l && okRoot M60_156 8521760 10111138 11 l)).map (fun l => ⟨true, 0, Nat.sub 10111138 (sumC l), l⟩)
abbrev qS148_9 : List StB := [511].map (fun m => let l := pickBits IS148_9 m; ⟨true, 0, Nat.sub 10111138 (sumC l), l⟩)
abbrev KS148_9 : List StB := qS148_9.flatMap (kidsLB 67612438462 M60_156 8521760 10)
abbrev q2KS148_9_6 : List StB := ((KS148_9.drop 27).take 1)
abbrev K2KS148_9_6 : List StB := q2KS148_9_6.flatMap (kidsLB 67612438462 M60_156 8521760 9)
abbrev L153 : List (ℕ × ℕ) := [(732695232,9),(16361718720,9),(49085156160,9),(40349206848,6)]
abbrev I153 : List W := mkInpwA 51266718656 4969726272 L153 (iA 3999)
abbrev f153 (k : ℕ) (s : StB) : Bool := !noptNB 51266718656 4969726272 46296992384 M60_96 8521760 s.nb k s.ls s.pz s.ws
abbrev r153 : List StB := ((sublistsReq 51266718656 [] I153).filter (okRoot M60_96 8521760 9574497 10)).map (fun l => ⟨true, 0, Nat.sub 9574497 (sumC l), l⟩)
abbrev q153 : List StB := [127].map (fun m => let l := pickBits I153 m; ⟨true, 0, Nat.sub 9574497 (sumC l), l⟩)
abbrev K153 : List StB := q153.flatMap (kidsLB 51266718656 M60_96 8521760 9)
abbrev L167 : List (ℕ × ℕ) := [(13312000,5)]
abbrev I167 : List W := mkInpwA 852172800 537591808 L167 (iA 3958)
abbrev f167 (k : ℕ) (s : StB) : Bool := !noptNB 852172800 537591808 314580992 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev r167 : List StB := ((sublistsReq 852172800 [] I167).filter (okRoot 0xfffff 32 34 7)).map (fun l => ⟨true, 0, Nat.sub 34 (sumC l), l⟩)
abbrev L171 : List (ℕ × ℕ) := [(13110400,5)]
abbrev I171 : List W := mkInpwA 851971200 537396224 L171 (iA 3062)
abbrev f171 (k : ℕ) (s : StB) : Bool := !noptNB 851971200 537396224 314574976 0x3ffff 32 s.nb k s.ls s.pz s.ws
abbrev r171 : List StB := ((sublistsReq 851971200 [] I171).filter (okRoot 0x3ffff 32 34 7)).map (fun l => ⟨true, 0, Nat.sub 34 (sumC l), l⟩)
abbrev L174 : List (ℕ × ℕ) := []
abbrev I174 : List W := mkInpwA 2884288 2621504 L174 (iA 4022)
abbrev f174 (k : ℕ) (s : StB) : Bool := !noptNB 2884288 2621504 262784 0x1ff 0 s.nb k s.ls s.pz s.ws
abbrev r174 : List StB := ((sublistsReq 2884288 [] I174).filter (okRoot 0x1ff 0 0 4)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev L175 : List (ℕ × ℕ) := [(2884288,5)]
abbrev I175 : List W := mkInpwA 2929344 2654272 L175 (iA 4022)
abbrev f175 (k : ℕ) (s : StB) : Bool := !noptNB 2929344 2654272 275072 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev r175 : List StB := ((sublistsReq 2929344 [] I175).filter (okRoot 0xfffff 32 33 6)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L182 : List (ℕ × ℕ) := [(10750528,5)]
abbrev I182 : List W := mkInpwA 11451072 2785344 L182 (iA 3574)
abbrev f182 (k : ℕ) (s : StB) : Bool := !noptNB 11451072 2785344 8665728 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r182 : List StB := ((sublistsReq 11451072 [] I182).filter (okRoot 0x7ffffffff 32 34 7)).map (fun l => ⟨true, 0, Nat.sub 34 (sumC l), l⟩)
abbrev L183 : List (ℕ × ℕ) := [(6923904,7),(14683648,5)]
abbrev I183 : List W := mkInpwA 15445632 2851840 L183 (iA 3574)
abbrev f183 (k : ℕ) (s : StB) : Bool := !noptNB 15445632 2851840 12593792 0xfffffffff 2080 s.nb k s.ls s.pz s.ws
abbrev r183 : List StB := ((sublistsReq 15445632 [] I183).filter (okRoot 0xfffffffff 2080 2273 8)).map (fun l => ⟨true, 0, Nat.sub 2273 (sumC l), l⟩)
abbrev L187 : List (ℕ × ℕ) := [(6817408,5)]
abbrev I187 : List W := mkInpwA 6923904 2720768 L187 (iA 3062)
abbrev f187 (k : ℕ) (s : StB) : Bool := !noptNB 6923904 2720768 4203136 0xfffff 32 s.nb k s.ls s.pz s.ws
abbrev r187 : List StB := ((sublistsReq 6923904 [] I187).filter (okRoot 0xfffff 32 34 7)).map (fun l => ⟨true, 0, Nat.sub 34 (sumC l), l⟩)
abbrev LS189_0 : List (ℕ × ℕ) := []
abbrev IS189_0 : List W := mkInpwA 15711936 2851904 LS189_0 (iA 3510)
abbrev fS189_0 (k : ℕ) (s : StB) : Bool := !noptNB 15711936 2851904 12860032 0xffffffffffffff 0 s.nb k s.ls s.pz s.ws
abbrev rS189_0 : List StB := ((sublistsReq 15711936 [] IS189_0).filter (fun l => reqIn 15711936 [] l && okRoot 0xffffffffffffff 0 0 10 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS189_1 : List (ℕ × ℕ) := []
abbrev IS189_1 : List W := mkInpwA 15711936 2851904 LS189_1 (iA 3446)
abbrev fS189_1 (k : ℕ) (s : StB) : Bool := !noptNB 15711936 2851904 12860032 0xffffffffffffff 0 s.nb k s.ls s.pz s.ws
abbrev rS189_1 : List StB := ((sublistsReq 15711936 [1090785345] IS189_1).filter (fun l => reqIn 15711936 [1090785345] l && okRoot 0xffffffffffffff 0 0 10 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS189_2 : List (ℕ × ℕ) := [(15179328,9),(15445632,9),(6657600,7),(6923904,7),(11451072,8),(10750528,5),(11182080,5),(6555200,5)]
abbrev IS189_2 : List W := mkInpwA 15711936 2851904 LS189_2 (iA 3574)
abbrev fS189_2 (k : ℕ) (s : StB) : Bool := !noptNB 15711936 2851904 12860032 0xffffffffffffff 142971416741920 s.nb k s.ls s.pz s.ws
abbrev rS189_2 : List StB := ((sublistsReq 15711936 [2181570690,1090785345] IS189_2).filter (fun l => reqIn 15711936 [2181570690,1090785345] l && okRoot 0xffffffffffffff 142971416741920 165310649743457 10 l)).map (fun l => ⟨true, 0, Nat.sub 165310649743457 (sumC l), l⟩)
abbrev qS189_2 : List StB := [63].map (fun m => let l := pickBits IS189_2 m; ⟨true, 0, Nat.sub 165310649743457 (sumC l), l⟩)
abbrev KS189_2 : List StB := qS189_2.flatMap (kidsLB 15711936 0xffffffffffffff 142971416741920 9)
abbrev L194 : List (ℕ × ℕ) := [(5768576,5)]
abbrev I194 : List W := mkInpwA 14380416 1787136 L194 (iA 3830)
abbrev f194 (k : ℕ) (s : StB) : Bool := !noptNB 14380416 1787136 12593280 0x7ffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r194 : List StB := ((sublistsReq 14380416 [] I194).filter (okRoot 0x7ffffffff 32 35 8)).map (fun l => ⟨true, 0, Nat.sub 35 (sumC l), l⟩)
abbrev L196 : List (ℕ × ℕ) := [(1835456,5)]
abbrev I196 : List W := mkInpwA 10385856 1720640 L196 (iA 3830)
abbrev f196 (k : ℕ) (s : StB) : Bool := !noptNB 10385856 1720640 8665216 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r196 : List StB := ((sublistsReq 10385856 [] I196).filter (okRoot 0xfffffffff 32 35 8)).map (fun l => ⟨true, 0, Nat.sub 35 (sumC l), l⟩)
abbrev LS197_0 : List (ℕ × ℕ) := []
abbrev IS197_0 : List W := mkInpwA 14646720 1787200 LS197_0 (iA 3766)
abbrev fS197_0 (k : ℕ) (s : StB) : Bool := !noptNB 14646720 1787200 12859520 0xffffffffffffff 0 s.nb k s.ls s.pz s.ws
abbrev rS197_0 : List StB := ((sublistsReq 14646720 [] IS197_0).filter (fun l => reqIn 14646720 [] l && okRoot 0xffffffffffffff 0 0 10 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS197_1 : List (ℕ × ℕ) := []
abbrev IS197_1 : List W := mkInpwA 14646720 1787200 LS197_1 (iA 2806)
abbrev fS197_1 (k : ℕ) (s : StB) : Bool := !noptNB 14646720 1787200 12859520 0xffffffffffffff 0 s.nb k s.ls s.pz s.ws
abbrev rS197_1 : List StB := ((sublistsReq 14646720 [1090785345] IS197_1).filter (fun l => reqIn 14646720 [1090785345] l && okRoot 0xffffffffffffff 0 0 10 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS197_2 : List (ℕ × ℕ) := [(6124992,9),(10385856,9),(14380416,9),(14114112,8),(1835456,5),(10117120,5)]
abbrev IS197_2 : List W := mkInpwA 14646720 1787200 LS197_2 (iA 3830)
abbrev fS197_2 (k : ℕ) (s : StB) : Bool := !noptNB 14646720 1787200 12859520 0xffffffffffffff 34905131040 s.nb k s.ls s.pz s.ws
abbrev rS197_2 : List StB := ((sublistsReq 14646720 [17452565520,1090785345] IS197_2).filter (fun l => reqIn 14646720 [17452565520,1090785345] l && okRoot 0xffffffffffffff 34905131040 40358254689 10 l)).map (fun l => ⟨true, 0, Nat.sub 40358254689 (sumC l), l⟩)
abbrev qS197_2 : List StB := [63].map (fun m => let l := pickBits IS197_2 m; ⟨true, 0, Nat.sub 40358254689 (sumC l), l⟩)
abbrev KS197_2 : List StB := qS197_2.flatMap (kidsLB 14646720 0xffffffffffffff 34905131040 9)
abbrev L199 : List (ℕ × ℕ) := [(187433664,7)]
abbrev I199 : List W := mkInpwA 255591360 137888064 L199 (iA 4022)
abbrev f199 (k : ℕ) (s : StB) : Bool := !noptNB 255591360 137888064 117703296 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r199 : List StB := ((sublistsReq 255591360 [] I199).filter (okRoot 0xfffffffff 32 33 8)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L202 : List (ℕ × ℕ) := [(698616384,7)]
abbrev I202 : List W := mkInpwA 766774080 674234688 L202 (iA 4022)
abbrev f202 (k : ℕ) (s : StB) : Bool := !noptNB 766774080 674234688 92539392 0xfffffffff 32 s.nb k s.ls s.pz s.ws
abbrev r202 : List StB := ((sublistsReq 766774080 [] I202).filter (okRoot 0xfffffffff 32 33 8)).map (fun l => ⟨true, 0, Nat.sub 33 (sumC l), l⟩)
abbrev L203 : List (ℕ × ℕ) := [(596379840,8),(255591360,9),(766774080,9)]
abbrev I203 : List W := mkInpwA 800852928 674758976 L203 (iA 4022)
abbrev f203 (k : ℕ) (s : StB) : Bool := !noptNB 800852928 674758976 126093952 0xffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev r203 : List StB := ((sublistsReq 800852928 [] I203).filter (okRoot 0xffffffffffffff 133152 137314 10)).map (fun l => ⟨true, 0, Nat.sub 137314 (sumC l), l⟩)
abbrev L206 : List (ℕ × ℕ) := [(9320640,8),(596379840,8),(664694784,8)]
abbrev I206 : List W := mkInpwA 664697280 538591552 L206 (iA 4022)
abbrev f206 (k : ℕ) (s : StB) : Bool := !noptNB 664697280 538591552 126105728 0x7fffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev r206 : List StB := ((sublistsReq 664697280 [] I206).filter (okRoot 0x7fffffffffffffff 133152 141474 10)).map (fun l => ⟨true, 0, Nat.sub 141474 (sumC l), l⟩)
abbrev q206 : List StB := [63].map (fun m => let l := pickBits I206 m; ⟨true, 0, Nat.sub 141474 (sumC l), l⟩)
abbrev K206 : List StB := q206.flatMap (kidsLB 664697280 0x7fffffffffffffff 133152 9)
abbrev L208 : List (ℕ × ℕ) := [(9320640,8),(647651328,8),(596379840,8)]
abbrev I208 : List W := mkInpwA 664697280 538591552 L208 (iA 2038)
abbrev f208 (k : ℕ) (s : StB) : Bool := !noptNB 664697280 538591552 126105728 0x7fffffffffffffff 133152 s.nb k s.ls s.pz s.ws
abbrev r208 : List StB := ((sublistsReq 664697280 [] I208).filter (okRoot 0x7fffffffffffffff 133152 141474 10)).map (fun l => ⟨true, 0, Nat.sub 141474 (sumC l), l⟩)
abbrev L211 : List (ℕ × ℕ) := [(5059776,8),(852172800,8),(13315200,8),(647653760,9)]
abbrev I211 : List W := mkInpwA 937393600 538658112 L211 (iA 3958)
abbrev f211 (k : ℕ) (s : StB) : Bool := !noptNB 937393600 538658112 398735488 M60_99 8521760 s.nb k s.ls s.pz s.ws
abbrev r211 : List StB := ((sublistsReq 937393600 [] I211).filter (okRoot M60_99 8521760 9058531 11)).map (fun l => ⟨true, 0, Nat.sub 9058531 (sumC l), l⟩)
abbrev q211 : List StB := [127].map (fun m => let l := pickBits I211 m; ⟨true, 0, Nat.sub 9058531 (sumC l), l⟩)
abbrev K211 : List StB := q211.flatMap (kidsLB 937393600 M60_99 8521760 10)
abbrev LS213_0 : List (ℕ × ℕ) := [(654473703,11)]
abbrev IS213_0 : List W := mkInpwA 922975735 537085254 LS213_0 (iA 4022)
abbrev fS213_0 (k : ℕ) (s : StB) : Bool := !noptNB 922975735 537085254 385890481 M60_99 32 s.nb k s.ls s.pz s.ws
abbrev rS213_0 : List StB := ((sublistsReq 922975735 [] IS213_0).filter (fun l => reqIn 922975735 [] l && okRoot M60_99 32 32 11 l)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev LS213_1 : List (ℕ × ℕ) := [(228855,11)]
abbrev IS213_1 : List W := mkInpwA 922975735 537085254 LS213_1 (iA 3830)
abbrev fS213_1 (k : ℕ) (s : StB) : Bool := !noptNB 922975735 537085254 385890481 M60_99 32 s.nb k s.ls s.pz s.ws
abbrev rS213_1 : List StB := ((sublistsReq 922975735 [1090785345] IS213_1).filter (fun l => reqIn 922975735 [1090785345] l && okRoot M60_99 32 32 11 l)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev LS213_2 : List (ℕ × ℕ) := [(654473703,11)]
abbrev IS213_2 : List W := mkInpwA 922975735 537085254 LS213_2 (iA 2038)
abbrev fS213_2 (k : ℕ) (s : StB) : Bool := !noptNB 922975735 537085254 385890481 M60_99 32 s.nb k s.ls s.pz s.ws
abbrev rS213_2 : List StB := ((sublistsReq 922975735 [4363141380,1090785345] IS213_2).filter (fun l => reqIn 922975735 [4363141380,1090785345] l && okRoot M60_99 32 32 11 l)).map (fun l => ⟨true, 0, Nat.sub 32 (sumC l), l⟩)
abbrev LS213_3 : List (ℕ × ℕ) := []
abbrev IS213_3 : List W := mkInpwA 922975735 537085254 LS213_3 (iA 4070)
abbrev fS213_3 (k : ℕ) (s : StB) : Bool := !noptNB 922975735 537085254 385890481 M60_99 0 s.nb k s.ls s.pz s.ws
abbrev rS213_3 : List StB := ((sublistsReq 922975735 [34905131040,4363141380,1090785345] IS213_3).filter (fun l => reqIn 922975735 [34905131040,4363141380,1090785345] l && okRoot M60_99 0 0 11 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS213_4 : List (ℕ × ℕ) := []
abbrev IS213_4 : List W := mkInpwA 922975735 537085254 LS213_4 (iA 4084)
abbrev fS213_4 (k : ℕ) (s : StB) : Bool := !noptNB 922975735 537085254 385890481 M60_99 0 s.nb k s.ls s.pz s.ws
abbrev rS213_4 : List StB := ((sublistsReq 922975735 [1056964608,34905131040,4363141380,1090785345] IS213_4).filter (fun l => reqIn 922975735 [1056964608,34905131040,4363141380,1090785345] l && okRoot M60_99 0 0 11 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS213_5 : List (ℕ × ℕ) := []
abbrev IS213_5 : List W := mkInpwA 922975735 537085254 LS213_5 (iA 4082)
abbrev fS213_5 (k : ℕ) (s : StB) : Bool := !noptNB 922975735 537085254 385890481 M60_99 0 s.nb k s.ls s.pz s.ws
abbrev rS213_5 : List StB := ((sublistsReq 922975735 [4032,1056964608,34905131040,4363141380,1090785345] IS213_5).filter (fun l => reqIn 922975735 [4032,1056964608,34905131040,4363141380,1090785345] l && okRoot M60_99 0 0 11 l)).map (fun l => ⟨true, 0, Nat.sub 0 (sumC l), l⟩)
abbrev LS213_6 : List (ℕ × ℕ) := [(838864050,8),(212211,9),(79059,7),(839065650,7),(822287473,8),(208050,7)]
abbrev IS213_6 : List W := mkInpwA 922975735 537085254 LS213_6 (iA 3062)
abbrev fS213_6 (k : ℕ) (s : StB) : Bool := !noptNB 922975735 537085254 385890481 M60_99 34905131040 s.nb k s.ls s.pz s.ws
abbrev rS213_6 : List StB := ((sublistsReq 922975735 [258048,4032,1056964608,34905131040,4363141380,1090785345] IS213_6).filter (fun l => reqIn 922975735 [258048,4032,1056964608,34905131040,4363141380,1090785345] l && okRoot M60_99 34905131040 39251495075 11 l)).map (fun l => ⟨true, 0, Nat.sub 39251495075 (sumC l), l⟩)
abbrev qS213_6 : List StB := [127].map (fun m => let l := pickBits IS213_6 m; ⟨true, 0, Nat.sub 39251495075 (sumC l), l⟩)
abbrev KS213_6 : List StB := qS213_6.flatMap (kidsLB 922975735 M60_99 34905131040 10)
abbrev LS213_7 : List (ℕ × ℕ) := [(212211,9),(839068850,9),(654473703,10),(637689894,7),(79059,7),(839065650,7),(208050,7)]
abbrev IS213_7 : List W := mkInpwA 922975735 537085254 LS213_7 (iA 4086)
abbrev fS213_7 (k : ℕ) (s : StB) : Bool := !noptNB 922975735 537085254 385890481 M60_99 2233928386592 s.nb k s.ls s.pz s.ws
abbrev rS213_7 : List StB := ((sublistsReq 922975735 [17452565520,258048,4032,1056964608,34905131040,4363141380,1090785345] IS213_7).filter (fun l => reqIn 922975735 [17452565520,258048,4032,1056964608,34905131040,4363141380,1090785345] l && okRoot M60_99 2233928386592 2513169422498 11 l)).map (fun l => ⟨true, 0, Nat.sub 2513169422498 (sumC l), l⟩)
abbrev qS213_7 : List StB := [239,255].map (fun m => let l := pickBits IS213_7 m; ⟨true, 0, Nat.sub 2513169422498 (sumC l), l⟩)
abbrev KS213_7 : List StB := qS213_7.flatMap (kidsLB 922975735 M60_99 2233928386592 10)
abbrev q2KS213_7_2 : List StB := ((KS213_7.drop 4).take 1)
abbrev K2KS213_7_2 : List StB := q2KS213_7_2.flatMap (kidsLB 922975735 M60_99 2233928386592 9)
abbrev q2KS213_7_5 : List StB := ((KS213_7.drop 10).take 1)
abbrev K2KS213_7_5 : List StB := q2KS213_7_5.flatMap (kidsLB 922975735 M60_99 2233928386592 9)
abbrev q2KS213_7_10 : List StB := ((KS213_7.drop 18).take 1)
abbrev K2KS213_7_10 : List StB := q2KS213_7_10.flatMap (kidsLB 922975735 M60_99 2233928386592 9)
abbrev q2KS213_7_19 : List StB := ((KS213_7.drop 32).take 1)
abbrev K2KS213_7_19 : List StB := q2KS213_7_19.flatMap (kidsLB 922975735 M60_99 2233928386592 9)
abbrev q2KS213_7_21 : List StB := ((KS213_7.drop 34).take 1)
abbrev K2KS213_7_21 : List StB := q2KS213_7_21.flatMap (kidsLB 922975735 M60_99 2233928386592 9)
abbrev q2KS213_7_24 : List StB := ((KS213_7.drop 38).take 1)
abbrev K2KS213_7_24 : List StB := q2KS213_7_24.flatMap (kidsLB 922975735 M60_99 2233928386592 9)
abbrev q2KS213_7_25 : List StB := ((KS213_7.drop 39).take 1)
abbrev K2KS213_7_25 : List StB := q2KS213_7_25.flatMap (kidsLB 922975735 M60_99 2233928386592 9)
abbrev LM4022 : List (ℕ × ℕ) := [(800852928,11)]
abbrev IM4022 : List W := mkInpwA 68719476735 4969973070 LM4022 (inpA 4022)
abbrev LM3958 : List (ℕ × ℕ) := [(937393600,12)]
abbrev IM3958 : List W := mkInpwA 68719476735 4969973070 LM3958 (inpA 3958)
abbrev LM3830 : List (ℕ × ℕ) := [(14646720,11)]
abbrev IM3830 : List W := mkInpwA 68719476735 4969973070 LM3830 (inpA 3830)
abbrev LM3574 : List (ℕ × ℕ) := [(15711936,11)]
abbrev IM3574 : List W := mkInpwA 68719476735 4969973070 LM3574 (inpA 3574)
abbrev LM3062 : List (ℕ × ℕ) := [(1056444288,11)]
abbrev IM3062 : List W := mkInpwA 68719476735 4969973070 LM3062 (inpA 3062)
abbrev LM2038 : List (ℕ × ℕ) := [(664697280,11)]
abbrev IM2038 : List W := mkInpwA 68719476735 4969973070 LM2038 (inpA 2038)
abbrev LM4086 : List (ℕ × ℕ) := [(922975735,12)]
abbrev IM4086 : List W := mkInpwA 68719476735 4969973070 LM4086 (inpA 4086)
abbrev LM4030 : List (ℕ × ℕ) := [(178923,9)]
abbrev IM4030 : List W := mkInpwA 68719476735 4969973070 LM4030 (inpA 4030)
abbrev LM3966 : List (ℕ × ℕ) := [(839068850,9)]
abbrev IM3966 : List W := mkInpwA 68719476735 4969973070 LM3966 (inpA 3966)
abbrev LM3838 : List (ℕ × ℕ) := [(906194358,10)]
abbrev IM3838 : List W := mkInpwA 68719476735 4969973070 LM3838 (inpA 3838)
abbrev LM3582 : List (ℕ × ℕ) := [(486659933,10)]
abbrev IM3582 : List W := mkInpwA 68719476735 4969973070 LM3582 (inpA 3582)
abbrev IM3070 : List W := mkInpwA 68719476735 4969973070 LM3966 (inpA 3070)
abbrev IM2046 : List W := mkInpwA 68719476735 4969973070 LM3966 (inpA 2046)
abbrev IM4094 : List W := mkInpwA 68719476735 4969973070 LM3966 (inpA 4094)
abbrev IM4029 : List W := mkInpwA 68719476735 4969973070 LM3582 (inpA 4029)
abbrev LM3965 : List (ℕ × ℕ) := [(251720655,10)]
abbrev IM3965 : List W := mkInpwA 68719476735 4969973070 LM3965 (inpA 3965)
abbrev IM3837 : List W := mkInpwA 68719476735 4969973070 LM3582 (inpA 3837)
abbrev IM3581 : List W := mkInpwA 68719476735 4969973070 LM3582 (inpA 3581)
abbrev IM3069 : List W := mkInpwA 68719476735 4969973070 LM3582 (inpA 3069)
abbrev LM2045 : List (ℕ × ℕ) := [(956538489,10)]
abbrev IM2045 : List W := mkInpwA 68719476735 4969973070 LM2045 (inpA 2045)
abbrev IM4093 : List W := mkInpwA 68719476735 4969973070 LM3582 (inpA 4093)
abbrev IM4027 : List W := mkInpwA 68719476735 4969973070 LM4030 (inpA 4027)
abbrev IM3963 : List W := mkInpwA 68719476735 4969973070 LM3838 (inpA 3963)
abbrev LM3835 : List (ℕ × ℕ) := [(755161965,10)]
abbrev IM3835 : List W := mkInpwA 68719476735 4969973070 LM3835 (inpA 3835)
abbrev IM3579 : List W := mkInpwA 68719476735 4969973070 LM3582 (inpA 3579)
abbrev LM3067 : List (ℕ × ℕ) := [(973319866,10)]
abbrev IM3067 : List W := mkInpwA 68719476735 4969973070 LM3067 (inpA 3067)
abbrev LM2043 : List (ℕ × ℕ) := [(889412981,10)]
abbrev IM2043 : List W := mkInpwA 68719476735 4969973070 LM2043 (inpA 2043)
abbrev LM4091 : List (ℕ × ℕ) := [(1040445374,11)]
abbrev IM4091 : List W := mkInpwA 68719476735 4969973070 LM4091 (inpA 4091)
abbrev LM4023 : List (ℕ × ℕ) := [(14646720,10)]
abbrev IM4023 : List W := mkInpwA 68719476735 4969973070 LM4023 (inpA 4023)
abbrev IM3959 : List W := mkInpwA 68719476735 4969973070 LM4023 (inpA 3959)
abbrev IM3831 : List W := mkInpwA 68719476735 4969973070 LM4023 (inpA 3831)
abbrev LM3575 : List (ℕ × ℕ) := [(15179328,9)]
abbrev IM3575 : List W := mkInpwA 68719476735 4969973070 LM3575 (inpA 3575)
abbrev IM3063 : List W := mkInpwA 68719476735 4969973070 LM4023 (inpA 3063)
abbrev IM2039 : List W := mkInpwA 68719476735 4969973070 LM4023 (inpA 2039)
abbrev IM4087 : List W := mkInpwA 68719476735 4969973070 LM4023 (inpA 4087)
abbrev LM4015 : List (ℕ × ℕ) := [(654313959,9)]
abbrev IM4015 : List W := mkInpwA 68719476735 4969973070 LM4015 (inpA 4015)
abbrev IM3951 : List W := mkInpwA 68719476735 4969973070 LM4015 (inpA 3951)
abbrev IM3823 : List W := mkInpwA 68719476735 4969973070 LM4015 (inpA 3823)
abbrev IM3567 : List W := mkInpwA 68719476735 4969973070 LM3582 (inpA 3567)
abbrev LM3055 : List (ℕ × ℕ) := [(905973174,9)]
abbrev IM3055 : List W := mkInpwA 68719476735 4969973070 LM3055 (inpA 3055)
abbrev IM2031 : List W := mkInpwA 68719476735 4969973070 LM2043 (inpA 2031)
abbrev IM4079 : List W := mkInpwA 68719476735 4969973070 LM4015 (inpA 4079)
abbrev LM3999 : List (ℕ × ℕ) := [(51266718656,11)]
abbrev IM3999 : List W := mkInpwA 68719476735 4969973070 LM3999 (inpA 3999)
abbrev LM3935 : List (ℕ × ℕ) := [(67612434494,11)]
abbrev IM3935 : List W := mkInpwA 68719476735 4969973070 LM3935 (inpA 3935)
abbrev LM3807 : List (ℕ × ℕ) := [(50163875886,9)]
abbrev IM3807 : List W := mkInpwA 68719476735 4969973070 LM3807 (inpA 3807)
abbrev LM3551 : List (ℕ × ℕ) := [(32715694110,10)]
abbrev IM3551 : List W := mkInpwA 68719476735 4969973070 LM3551 (inpA 3551)
abbrev LM3039 : List (ℕ × ℕ) := [(32715696030,11)]
abbrev IM3039 : List W := mkInpwA 68719476735 4969973070 LM3039 (inpA 3039)
abbrev LM2015 : List (ℕ × ℕ) := [(58888031670,10)]
abbrev IM2015 : List W := mkInpwA 68719476735 4969973070 LM2015 (inpA 2015)
abbrev LM4063 : List (ℕ × ℕ) := [(67612438462,12)]
abbrev IM4063 : List W := mkInpwA 68719476735 4969973070 LM4063 (inpA 4063)
abbrev IM4031 : List W := mkInpwA 68719476735 4969973070 LM4030 (inpA 4031)
abbrev IM3967 : List W := mkInpwA 68719476735 4969973070 LM3838 (inpA 3967)
abbrev IM3839 : List W := mkInpwA 68719476735 4969973070 LM3835 (inpA 3839)
abbrev IM3583 : List W := mkInpwA 68719476735 4969973070 LM3582 (inpA 3583)
abbrev IM3071 : List W := mkInpwA 68719476735 4969973070 LM3067 (inpA 3071)
abbrev IM2047 : List W := mkInpwA 68719476735 4969973070 LM2043 (inpA 2047)
abbrev IM4095 : List W := mkInpwA 68719476735 4969973070 LM4091 (inpA 4095)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch0 : (((cN 39258832896 4831985664 34426847232 0xff 0 0 3 L0 && r0.all (f0 3)) && (cT [(32,35),(29,35),(26,29),(17,35),(16,35),(14,26),(12,32),(11,29),(10,26),(6,14)] 203840 39258832896 INP_ALL INP_ALL && cT [(32,35),(27,35),(25,32),(17,27),(14,17),(5,26),(3,17),(1,14)] 704643114 39258832896 INP_ALL INP_ALL)) && ((cT [(32,35),(27,35),(26,32),(23,32),(21,27),(20,21),(17,27),(14,21)] 749731840 39258832896 INP_ALL INP_ALL && cT [(33,35),(27,29),(15,17)] 13086277632 39258832896 INP_ALL INP_ALL) && (cN 47982837760 4966055936 43016781824 0x1ff 0 0 3 L5 && r5.all (f5 3)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch1 : (((cT [(29,32),(28,35),(26,33),(11,33),(10,32),(8,27)] 872418560 47982837760 INP_ALL INP_ALL && cN 56706993408 4831839488 51875153920 0xfffff 32 33 5 L7) && (r7.all (f7 5) && cT [(34,35),(32,35),(29,34),(17,35),(16,34),(13,32),(11,13),(10,17),(8,16),(7,29),(5,28),(4,26),(1,8)] 208050 56706993408 INP_ALL INP_ALL)) && ((cT [(32,35),(28,35),(25,35),(11,32),(8,28),(7,34),(5,32),(2,28),(1,10)] 637536678 56706993408 INP_ALL INP_ALL && cT [(32,34),(29,34),(28,32),(25,35),(17,34),(16,32),(13,26),(11,13),(10,16),(8,17),(5,11),(4,10),(1,8)] 839065650 56706993408 INP_ALL INP_ALL) && (cT [(5,35),(4,34),(2,32)] 872418612 56706993408 INP_ALL INP_ALL && cT [(34,35),(32,35),(27,35),(26,34),(11,28),(10,29),(9,34),(8,27),(5,32),(4,26),(3,8)] 939527736 56706993408 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch2 : (((cT [(33,35),(27,29),(9,11)] 30534534912 56706993408 INP_ALL INP_ALL && cT [(30,34),(24,28),(6,10)] 40349206848 56706993408 INP_ALL INP_ALL) && (cT [(31,34),(25,28),(8,10),(5,11),(2,10),(1,8)] 41439723558 56706993408 INP_ALL INP_ALL && cN 47994372096 4969201664 43025170432 0xfffff 32 33 5 L16)) && ((r16.all (f16 5) && cT [(32,35),(29,35),(27,33),(26,32),(23,32),(21,33),(20,35),(16,35),(15,33),(13,32),(10,29),(9,27),(7,26),(4,23),(3,21),(1,20)] 108186 47994372096 INP_ALL INP_ALL) && (cT [(32,33),(29,32),(28,35),(27,33),(26,29),(23,33),(22,33),(20,21),(10,32),(9,29),(8,23)] 477103872 47994372096 INP_ALL INP_ALL && cT [(32,33),(29,33),(27,32),(26,27),(25,35),(23,27),(21,32),(20,33),(17,33),(14,32),(13,27),(5,23),(2,21),(1,20)] 637689894 47994372096 INP_ALL INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch3 : (((cN 52613553216 197696 52613355520 0xfffff 32 32 4 L20 && r20.all (f20 4)) && (cT [(33,35),(32,34),(31,33),(30,33),(27,32),(26,33),(25,26),(17,32),(16,33),(15,33),(14,15),(13,27),(12,26),(11,33),(10,15),(6,27)] 15267323904 52613553216 INP_ALL INP_ALL && cN 1022365440 674235648 348129792 0xfffffffff 32 33 7 L22)) && ((cT [(5,23),(4,22),(3,21),(2,20)] 1006636860 1022365440 INP_ALL INP_ALL && cN 65431146240 4966057216 60465089024 0x7ffffffff 32 32 6 L24) && (r24.all (f24 6) && cN 65446871040 4969201664 60477669376 0x7ffffffff 32 32 6 L25))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch4 : (((cT [(34,35),(33,34),(31,35),(29,32),(28,34),(27,32),(26,33),(23,26),(22,33),(21,29),(20,21),(16,32),(15,29),(13,28),(10,27),(9,26),(7,23),(4,22),(3,21),(1,20)] 27917395610 65446871040 INP_ALL INP_ALL && cN 65446874880 4969202944 60477671936 0x7fffffffffffffff 2080 2144 8 L27) && (cT [(30,34),(24,28),(18,22),(6,10)] 49085156160 65446874880 INP_ALL INP_ALL && cT [(5,23),(4,22),(3,21),(2,20)] 65431146300 65446874880 INP_ALL INP_ALL)) && ((cN 6922240 2719744 4202496 0xff 0 0 4 L30 && r30.all (f30 4)) && (cN 19332145152 589824 19331555328 0xff 0 0 4 L31 && r31.all (f31 4)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch5 : (((cN 30534647808 4429299712 26105348096 0xfffff 32 33 5 L32 && r32.all (f32 5)) && (cN 30541987840 4432445440 26109542400 0x7ffffffff 32 33 7 L33 && cN 6922240 2719744 4202496 0xff 0 0 4 L34)) && ((r34.all (f34 4) && cN 32715694080 4429299712 28286394368 0x7ffffffff 32 33 6 L35) && (cT [(21,22),(19,22),(15,16),(13,16),(10,22),(9,21),(8,19),(4,16),(3,15),(2,13)] 1820 6922240 (iA 4094) (iA 4091) && cT [(21,22),(19,22),(17,22),(16,19),(13,19),(12,21),(11,19),(10,15),(6,13)] 203840 6922240 (iA 4093) (iA 4091)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch6 : (((cN 553785408 537002048 16783360 0x1ff 0 0 4 L38 && r38.all (f38 4)) && (cT [(28,29),(27,28),(24,28),(11,12),(10,17),(9,12),(6,10),(4,11),(3,6)] 402654744 553785408 (iA 4093) (iA 4093) && cN 822287424 537068608 285218816 0xfffff 32 33 6 L40)) && ((r40.all (f40 6) && cT [(24,28),(17,29),(15,29),(11,28),(9,28),(4,24),(3,17),(0,11)] 104025 822287424 (iA 4093) (iA 4093)) && (cT [(27,29),(26,28),(16,17),(12,16),(11,17),(10,16),(9,17),(8,16),(3,12),(2,11),(0,10)] 218104653 822287424 (iA 4093) (iA 4093) && cT [(27,29),(15,17),(9,11)] 419534400 822287424 (iA 4093) (iA 4093)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch7 : (((cT [(27,29),(26,28),(24,28),(11,17),(10,16),(9,17),(8,16),(6,10),(4,12),(3,11),(2,6)] 469763868 822287424 (iA 4093) (iA 4093) && cT [(26,28),(14,16),(8,10)] 620910912 822287424 (iA 4093) (iA 4093)) && (cN 939527736 671089672 268438064 0xfffff 32 33 6 L46 && r46.all (f46 6))) && ((cT [(27,28),(17,29),(15,28),(12,27),(6,10),(0,4)] 170601 939527736 (iA 4093) (iA 4093) && cT [(24,28),(6,10),(0,4)] 687868521 939527736 (iA 4093) (iA 4093)) && (cN 120669 116044 4625 0xffffffff 32 32 7 L49 && r49.all (f49 7)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch8 : (((cN 187245 180556 6689 0x7ffffffff 32 32 7 L50 && r50.all (f50 7)) && (cN 237177 230472 6705 0xfffffffff 32 32 7 L51 && r51.all (f51 7))) && ((cN 956538432 671319104 285219328 0x7ffffffff 32 32 7 L52 && r52.all (f52 7)) && (cN 956305017 671089736 285215281 0x7ffffffff 32 32 7 L53 && cN 486659933 134333772 352326161 0x7fffffffffffffff 8521760 9054369 9 L54))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch9 : (((r54.all (f54 9) && cN 956538489 671319112 285219377 0xffffffffffffffff 545392672 579475553 9 L55) && (r55.all (f55 9) && cT [(32,34),(28,33),(27,32),(26,28),(17,34),(16,17),(15,16),(14,15),(11,33),(10,32),(9,28),(5,27),(4,26),(3,14)] 233016 30534647808 (iA 4091) (iA 4091))) && ((cT [(17,22),(16,17),(15,21),(14,21),(13,19),(12,19),(11,16),(8,15),(6,13)] 153920 6922240 (iA 4091) (iA 4091) && cN 889412928 537085248 352327680 0x7ffffffff 32 33 6 L58) && (r58.all (f58 6) && cN 939757112 671319048 268438064 0x7ffffffff 32 33 7 L59))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch10 : (((cT [(26,27),(16,17),(14,15),(11,28),(10,29),(9,26),(8,9),(4,5),(2,3)] 872631604 939757112 (iA 4091) (iA 4091) && cT [(27,29),(17,27),(16,27),(15,29),(14,29),(12,28),(10,16),(9,12),(8,27),(6,16),(4,11),(3,17),(2,10),(0,4)] 187245 939757112 (iA 3839) (iA 4091)) && (cT [(27,29),(26,28),(16,17),(15,28),(14,17),(12,26),(11,17),(10,15),(9,17),(8,16),(6,27),(3,16),(2,11),(0,10)] 218157901 889412928 (iA 3839) (iA 4091) && cT [(26,27),(17,27),(16,29),(15,27),(14,15),(12,26),(10,17),(9,26),(8,14),(6,8),(5,11),(4,5),(3,29),(2,17),(0,11)] 738380588 120669 (iA 3839) (iA 4093))) && ((cT [(27,28),(24,26),(17,27),(12,17),(11,26),(10,16),(9,17),(8,16),(6,8),(5,12),(3,10),(2,6)] 738200364 822287424 (iA 3839) (iA 4093) && cT [(26,29),(22,26),(21,29),(19,29),(17,19),(16,26),(15,16),(14,16),(13,26),(5,15),(2,13)] 604127268 6922240 (iA 3839) (iA 4091)) && (cT [(26,27),(22,26),(21,27),(19,27),(16,26),(15,19),(14,19),(13,26),(9,16),(8,13)] 201376512 6922240 (iA 3839) (iA 4091) && cN 755161965 671269196 83892769 0x7fffffffffffffff 34905131040 37120776353 9 L67))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch11 : (((cT [(12,26),(8,15),(6,27),(3,10),(2,16),(0,28)] 486659933 486659933 (iA 3583) (iA 4093) && cT [(24,29),(17,29),(16,24),(15,26),(14,24),(12,26),(11,24),(10,17),(9,11),(8,12),(6,29),(5,24),(4,12),(3,6),(2,3),(0,24)] 620910949 237177 (iA 2047) (iA 4093)) && (cT [(26,28),(17,29),(16,29),(15,17),(12,26),(11,28),(9,11),(8,17),(6,29),(5,28),(4,28),(3,10),(2,16),(0,28)] 872631604 187245 (iA 2047) (iA 4093) && cT [(27,29),(26,28),(24,27),(10,29),(9,11),(8,10),(6,9),(5,6),(4,24),(3,6),(2,4),(0,3)] 620759397 939527736 (iA 2047) (iA 4093))) && ((cT [(12,28),(10,17),(6,29)] 822287424 822287424 (iA 2047) (iA 4093) && cN 822287473 537068608 285218865 0x7ffffffff 32 32 7 L73) && (r73.all (f73 7) && cN 889412981 537085252 352327729 0xffffffffffffffff 8521760 9050209 9 L74))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch12 : (((cT [(16,17),(13,15),(11,13),(10,11),(9,12),(8,14),(7,9),(6,16),(5,12),(4,5),(3,16),(2,14),(1,3),(0,13)] 95703 187245 (iA 4094) (iA 4093) && cT [(33,34),(32,34),(28,34),(25,34),(22,33),(15,21),(14,20),(13,33),(9,32),(8,28),(7,22),(3,21),(2,20),(1,16)] 234939278 30541987840 (iA 4094) (iA 4091)) && (cT [(28,29),(16,29),(13,28),(12,27),(11,16),(10,12),(9,13),(7,11),(6,9),(5,12),(4,13),(3,16),(1,5),(0,3)] 79059 939527736 (iA 4094) (iA 4093) && cT [(28,29),(24,29),(17,29),(16,29),(15,29),(13,28),(12,13),(11,12),(10,11),(9,24),(7,17),(4,12),(3,11),(1,6)] 108186 822287424 (iA 4094) (iA 4093))) && ((cT [(19,22),(13,16),(10,22),(8,21),(7,19),(4,16),(2,15),(1,13)] 1430 6922240 (iA 4094) (iA 4091) && cT [(21,22),(16,19),(15,19),(14,22),(13,21),(4,21),(2,19),(1,15)] 90134 6922240 (iA 4094) (iA 4091)) && (cT [(31,34),(28,34),(25,31),(19,22),(13,16),(10,22),(7,19),(4,16),(1,13)] 301991058 19332145152 (iA 4094) (iA 4091) && cN 503441310 134333710 369107600 0x7fffffffffffffff 545392672 613566562 9 L82))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch13 : (((cT [(27,29),(26,28),(25,28),(15,17),(14,16),(13,16),(12,26),(10,15),(9,11),(8,10),(7,10),(6,27),(5,7),(4,13),(3,5),(2,4),(1,4),(0,25)] 251720655 889412981 (iA 4093) (iA 2047) && cT [(21,22),(19,22),(16,19),(15,22),(13,21),(8,22),(7,21),(6,19),(2,16),(1,15),(0,13)] 455 6922240 (iA 4093) (iA 4091)) && (cT [(16,22),(15,21),(13,19),(10,22),(8,21),(7,19),(4,16),(2,15),(1,13)] 1430 6922240 (iA 4093) (iA 4091) && cT [(4,22),(3,21),(1,19)] 106522 6922240 (iA 4091) (iA 4091))) && ((cT [(15,16),(12,13),(9,10),(6,7),(5,11),(4,10),(3,10),(2,8),(1,7),(0,7)] 224694 187245 (iA 4094) (iA 4093) && cT [(27,28),(17,29),(16,28),(13,27),(7,9),(5,11),(4,7),(3,10),(1,3)] 208050 939527736 (iA 4094) (iA 4093)) && (cT [(25,27),(17,25),(16,29),(13,28),(11,25),(10,29),(9,28),(5,28),(4,25),(3,29),(1,3)] 839065650 939527736 (iA 4094) (iA 4093) && cN 838864050 536871938 301992112 0x3ffff 32 32 5 L90))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch14 : (((r90.all (f90 5) && cT [(25,28),(17,29),(13,28),(12,25),(6,10),(0,4)] 145635 838864050 (iA 4094) (iA 4094)) && (cN 212211 197698 14513 0x7ffffffff 133152 141409 8 L92 && cN 839068850 537068546 302000304 0x7ffffffff 2080 2145 8 L93)) && ((cN 228855 214342 14513 0xffffffffffffff 133152 137312 9 L94 && cT [(26,28),(17,25),(16,17),(14,17),(13,25),(12,26),(10,17),(8,13),(7,25),(6,29),(5,7),(4,13),(0,25)] 654473664 822287473 (iA 4093) (iA 2047)) && (cT [(17,29),(13,28),(12,25),(6,10),(5,11),(4,7),(1,6),(0,4)] 145635 838864050 (iA 4093) (iA 4094) && cN 654473703 537018694 117455009 0x7fffffffffffffff 545392672 596527265 9 L97))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch15 : (((cN 839068850 537068546 302000304 0x7ffffffff 32 33 7 L98 && r98.all (f98 7)) && (cT [(17,29),(16,26),(13,25),(12,24),(11,25),(10,26),(8,10),(7,24),(6,29),(5,24),(4,26),(2,4),(1,29),(0,25)] 654313959 212211 (iA 4079) (iA 4094) && cT [(28,29),(25,28),(17,25),(16,29),(13,26),(12,28),(11,26),(10,25),(8,29),(7,28),(6,29),(5,28),(4,26),(2,25),(1,29),(0,25)] 905973174 212211 (iA 4079) (iA 4094))) && ((cN 906194358 537085190 369109168 0xffffffffffffffff 32 32 9 L101 && r101.all (f101 9)) && (cT [(13,26),(8,16),(7,28),(4,11),(2,17),(1,29)] 906194358 906194358 (iA 3967) (iA 4079) && cN 973319866 671319050 302000816 0xffffffffffffffff 2080 2208 9 L103))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch16 : (((cT [(26,27),(16,17),(14,15),(11,28),(10,29),(9,26),(8,9),(7,25),(4,5),(2,3)] 906194358 973319866 (iA 4094) (iA 4094) && cT [(27,28),(17,29),(16,27),(13,28),(12,25),(9,10),(7,9),(6,10),(5,11),(4,9),(3,7),(1,10),(0,7)] 973082298 212211 (iA 4093) (iA 4094)) && (cN 1040191422 671089934 369101488 0xffffffffffffff 133152 149664 9 L106 && cT [(21,22),(19,22),(17,22),(16,17),(5,21),(3,19),(1,16)] 172074 6922240 (iA 4091) (iA 4091))) && ((cT [(11,28),(10,29),(9,26),(8,27),(7,25),(4,5),(2,3)] 1040191422 1040191422 (iA 4079) (iA 4093) && cT [(28,29),(25,29),(17,27),(16,27),(14,15),(13,26),(11,29),(10,29),(9,26),(8,17),(7,11),(5,26),(4,26),(3,14),(2,14),(1,8)] 771943342 503441310 (iA 3839) (iA 4094)) && (cT [(13,26),(8,16),(7,28),(4,9),(2,15),(1,27)] 503441310 503441310 (iA 3583) (iA 4094) && cT [(17,27),(11,25),(9,13),(5,28),(3,16),(1,10)] 973319866 973319866 (iA 3071) (iA 4094)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch17 : (((cT [(26,27),(25,28),(17,26),(16,17),(14,15),(13,26),(11,25),(10,29),(9,13),(8,9),(7,25),(5,11),(4,5),(3,17),(2,3),(1,29)] 906194358 973319866 (iA 2047) (iA 4094) && cN 1040445374 671335694 369109680 M60_99 2080 2144 10 LS113_0) && (rS113_0.all (fS113_0 10) && cN 1040445374 671335694 369109680 M60_99 32 32 10 LS113_1)) && ((rS113_1.all (fS113_1 10) && cN 1040445374 671335694 369109680 M60_99 32 32 10 LS113_2) && (rS113_2.all (fS113_2 10) && cN 1040445374 671335694 369109680 M60_99 32 32 10 LS113_3))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch18 : (((rS113_3.all (fS113_3 10) && cN 1040445374 671335694 369109680 M60_99 32 32 10 LS113_4) && (rS113_4.all (fS113_4 10) && cN 1040445374 671335694 369109680 M60_99 32 32 10 LS113_5)) && ((rS113_5.all (fS113_5 10) && cN 1040445374 671335694 369109680 M60_99 32 32 10 LS113_6) && (rS113_6.all (fS113_6 10) && cN 1040445374 671335694 369109680 M60_99 32 32 10 LS113_7))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch19 : (((rS113_7.all (fS113_7 10) && cN 1040445374 671335694 369109680 M60_99 8521760 9853090 10 LS113_8) && (cN 1040445374 671335694 369109680 M60_99 2233928386592 2513169434914 10 LS113_9 && (INP_ALL).all (fun a => a == 258048 || ((iA 4091)).contains a))) && (((INP_ALL).all (fun a => a == 34905131040 || ((iA 2047)).contains a) && (INP_ALL).all (fun a => a == 17452565520 || ((iA 3071)).contains a)) && ((INP_ALL).all (fun a => a == 8726282760 || ((iA 3583)).contains a) && (INP_ALL).all (fun a => a == 4363141380 || ((iA 3839)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch20 : ((((INP_ALL).all (fun a => a == 2181570690 || ((iA 3967)).contains a) && (INP_ALL).all (fun a => a == 1056964608 || ((iA 4079)).contains a)) && ((INP_ALL).all (fun a => a == 4032 || ((iA 4093)).contains a) && (INP_ALL).all (fun a => a == 63 || ((iA 4094)).contains a))) && ((cT [(17,29),(15,29),(13,25),(12,28),(11,13),(10,16),(9,25),(6,16),(5,12),(3,10),(1,6),(0,4)] 178923 839068850 (iA 4031) (iA 4094) && cT [(32,33),(31,34),(28,31),(27,33),(26,33),(25,31),(22,32),(21,26),(19,21),(16,27),(15,21),(14,15),(13,33)] 28360417280 32715694080 (iA 4063) (iA 3967)) && (cT [(32,33),(27,32),(26,27),(22,26),(21,33),(19,32),(16,27),(13,33),(3,15),(2,13)] 13086228492 6922240 (iA 4063) (iA 3967) && cT [(32,33),(27,32),(26,27),(22,26),(21,33),(19,32),(16,27),(14,33),(13,33)] 13086277632 6922240 (iA 4063) (iA 3967)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch21 : (((cN 32723558400 4432969728 28290588672 0xffffffffffffffff 2080 2273 8 L118 && cT [(4,22),(3,21),(2,20),(1,19)] 32715694110 32723558400 (iA 4063) (iA 4063)) && (cT [(25,27),(17,25),(11,25),(10,16),(9,13),(5,28),(3,16),(1,3)] 839065650 939527736 (iA 3935) (iA 4093) && cT [(17,24),(16,29),(15,29),(13,28),(12,24),(11,12),(10,16),(9,24),(7,17),(6,10),(4,12),(3,11),(1,6)] 108186 822287424 (iA 3039) (iA 4093))) && ((cN 58888249398 4832051206 54056198192 0x7fffffffffffffff 32 34 8 L122 && r122.all (f122 8)) && (cN 63250341946 671318026 62579023920 0x7fffffffffffffff 32 33 8 L123 && r123.all (f123 8)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch22 : (((cN 67612434494 4966301710 62646132784 M60_100 8521760 9574497 10 L124 && ((iA 3935)).all (fun a => ((iA 4063)).contains a)) && (cN 55834578176 4294968576 51539609600 0x1ff 0 0 3 L125 && r125.all (f125 3))) && ((cT [(31,34),(8,10),(5,11),(2,10),(1,8)] 40802189350 55834578176 (iA 3807) (iA 3807) && cN 56706990080 4831838208 51875151872 0xff 0 0 4 L127) && (r127.all (f127 4) && cN 47982837760 4966055936 43016781824 0x1ff 0 0 4 L128))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch23 : (((r128.all (f128 4) && cN 40802344998 4295114758 36507230240 0xfffff 32 33 5 L129) && (r129.all (f129 5) && cN 47982837804 4966055948 43016781856 0xfffff 32 33 6 L130)) && ((r130.all (f130 6) && cN 49392312366 4295147534 45097164832 0x7ffffffff 32 33 7 L131) && (r131.all (f131 7) && cN 50163875886 4966055950 45197819936 0xfffffffff 32 33 8 L132))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch24 : (((cN 30534533120 4429185024 26105348096 0xff 0 0 4 L133 && r133.all (f133 4)) && (cN 45801799722 671088650 45130711072 0xfffff 32 33 5 L134 && r134.all (f134 5))) && ((cT [(34,35),(16,29),(15,27),(13,25),(4,5)] 27917393946 45801799722 (iA 3551) (iA 3551) && cN 30534534912 4429186304 26105348608 0xfffff 32 33 6 L136) && (r136.all (f136 6) && cN 27917395610 99338 27917296272 0x7ffffffff 32 33 7 L137))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch25 : (((r137.all (f137 7) && cN 28353601562 134316042 28219285520 0x7ffffffff 32 33 7 L138) && (r138.all (f138 7) && cN 32715694110 4429299726 28286394384 0xffffffffffffffff 8521760 9324833 9 L139)) && ((((iA 3551)).all (fun a => ((iA 4063)).contains a) && cT [(33,35),(31,34),(27,29),(25,28),(16,17),(10,17),(9,16),(8,14),(7,13),(5,9),(4,7),(3,5),(2,8),(1,10)] 32715573150 58888249398 (iA 3039) (iA 3935)) && (cN 27917395610 99338 27917296272 0x7ffffffff 32 32 7 L141 && r141.all (f141 7)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch26 : (((cN 58888252800 4832052480 54056200320 0x7fffffffffffffff 32 34 8 L142 && cT [(33,35),(27,29),(15,17),(9,11)] 32715696000 58888252800 (iA 3039) (iA 3039)) && (cN 32715696030 4429301006 28286395024 M60_100 545392672 612767842 10 L144 && ((iA 3039)).all (fun a => ((iA 4063)).contains a))) && ((cT [(34,35),(33,35),(31,33),(28,29),(27,29),(25,27),(9,10),(8,9),(5,10),(2,9),(1,8)] 41439723558 30534534912 (iA 2015) (iA 3551) && cT [(33,35),(27,29),(9,11)] 56706993408 30534534912 (iA 2015) (iA 3551)) && (cN 58888031670 4831839494 54056192176 0xfffffffffffffff 2080 2210 9 L147 && cN 67612438462 4966302990 62646135472 M60_156 32 32 11 LS148_0))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch27 : (((rS148_0.all (fS148_0 11) && cN 67612438462 4966302990 62646135472 M60_156 32 34 11 LS148_1) && (rS148_1.all (fS148_1 11) && cN 67612438462 4966302990 62646135472 M60_156 32 33 11 LS148_2)) && ((rS148_2.all (fS148_2 11) && cN 67612438462 4966302990 62646135472 M60_156 32 32 11 LS148_3) && (rS148_3.all (fS148_3 11) && cN 67612438462 4966302990 62646135472 M60_156 32 33 11 LS148_4))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch28 : (((rS148_4.all (fS148_4 11) && cN 67612438462 4966302990 62646135472 M60_156 0 0 11 LS148_5) && (rS148_5.all (fS148_5 11) && cN 67612438462 4966302990 62646135472 M60_156 0 0 11 LS148_6)) && ((rS148_6.all (fS148_6 11) && cN 67612438462 4966302990 62646135472 M60_156 0 0 11 LS148_7) && (rS148_7.all (fS148_7 11) && cN 67612438462 4966302990 62646135472 M60_156 0 0 11 LS148_8))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch29 : (((rS148_8.all (fS148_8 11) && cN 67612438462 4966302990 62646135472 M60_156 8521760 10111138 11 LS148_9) && (q2KS148_9_6.all (fun s => !isGoalW 4966302990 s.ws) && ((iA 4063)).all (fun a => a == 1056964608 || ((iA 4047)).contains a))) && ((((iA 4063)).all (fun a => a == 63 || ((iA 4062)).contains a) && ((iA 4063)).all (fun a => a == 258048 || ((iA 4059)).contains a)) && (((iA 4063)).all (fun a => a == 4032 || ((iA 4061)).contains a) && ((iA 4063)).all (fun a => a == 34905131040 || ((iA 2015)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch30 : (((((iA 4063)).all (fun a => a == 17452565520 || ((iA 3039)).contains a) && ((iA 4063)).all (fun a => a == 8726282760 || ((iA 3551)).contains a)) && (((iA 4063)).all (fun a => a == 4363141380 || ((iA 3807)).contains a) && ((iA 4063)).all (fun a => a == 2181570690 || ((iA 3935)).contains a))) && ((cT [(5,23),(4,22),(2,20),(1,19),(0,18)] 14646720 228855 (iA 4087) (iA 4094) && cT [(31,35),(23,35),(22,33),(21,32),(18,31),(17,29),(16,27),(15,26),(12,25),(11,12),(10,16),(9,15),(6,17),(5,12),(3,16),(2,15),(1,17)] 15179328 50163875886 (iA 3575) (iA 3807)) && (cT [(33,35),(31,34),(30,34),(27,29),(25,28),(24,28),(19,20),(17,21),(16,19),(14,20),(13,18),(7,8),(5,9),(4,7),(2,8),(1,6)] 16361718720 58888249398 (iA 3999) (iA 3935) && cT [(27,28),(24,27),(23,24),(21,24),(18,24),(17,27),(16,21),(13,18),(11,25),(10,19),(9,18),(5,24),(4,18),(1,6)] 732695232 839068850 (iA 3999) (iA 4094)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch31 : (((cN 51266718656 4969726272 46296992384 M60_96 8521760 9574497 10 L153 && cT [(24,25),(12,13),(5,11),(2,8),(1,6),(0,7)] 654473703 654473703 (iA 4086) (iA 4093)) && (cT [] 212211 212211 (iA 4086) (iA 4094) && cT [] 839068850 839068850 (iA 4086) (iA 4094))) && ((cT [(28,29),(16,29),(13,28),(12,27),(11,16),(10,12),(9,13),(7,11),(6,9),(5,12),(4,13),(3,16),(1,5),(0,3)] 79059 939527736 (iA 4086) (iA 4093) && cT [(27,28),(17,29),(16,28),(13,27),(7,9),(5,11),(4,7),(3,10),(1,3)] 208050 939527736 (iA 4086) (iA 4093)) && (cT [(28,29),(22,29),(21,28),(19,24),(16,17),(15,17),(12,13),(11,22),(10,21),(9,11),(7,19),(6,19)] 6923904 822287424 (iA 4086) (iA 4093) && cT [(26,28),(24,25),(14,16),(12,13),(5,11),(2,10),(1,6)] 637689894 822287424 (iA 4086) (iA 4093)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch32 : (((cT [(25,27),(17,25),(16,29),(13,28),(11,25),(10,29),(9,28),(5,28),(4,25),(3,29),(1,3)] 839065650 939527736 (iA 4086) (iA 4093) && cT [(20,22),(19,21),(18,21),(16,19),(15,20),(13,18),(8,16),(7,15),(6,13)] 1835456 6922240 (iA 4086) (iA 4091)) && (cT [(20,21),(16,19),(15,20),(13,22),(10,16),(8,15),(7,13)] 5768576 6922240 (iA 4086) (iA 4091) && cT [(22,23),(20,21),(17,19),(16,19),(15,20),(14,15),(13,23)] 10117120 6922240 (iA 4086) (iA 4091))) && ((cT [(22,23),(17,19),(16,19),(15,21),(13,23)] 11182080 6922240 (iA 4086) (iA 4091) && cT [(23,35),(22,33),(19,32),(17,29),(16,27),(13,26)] 13312000 47982837760 (iA 3958) (iA 3807)) && (cN 852172800 537591808 314580992 0xfffff 32 34 7 L167 && r167.all (f167 7)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch33 : (((cT [(28,29),(22,23),(16,17),(11,29),(10,28),(7,25)] 13315200 852172800 (iA 3958) (iA 3958) && cT [(33,34),(29,34),(28,33),(27,32),(25,33),(17,32),(16,27),(13,26),(10,29),(9,10),(8,17),(5,10),(4,9),(1,8)] 839065650 30534534912 (iA 3062) (iA 3551)) && (cT [(23,34),(22,33),(19,32),(11,28),(10,27),(7,26)] 13110400 30534533120 (iA 3062) (iA 3551) && cN 851971200 537396224 314574976 0x3ffff 32 34 7 L171)) && ((r171.all (f171 7) && cT [(5,23),(4,22),(1,19)] 838864050 851971200 (iA 3062) (iA 3062)) && (cT [(28,29),(22,29),(18,29),(17,28),(13,25),(12,22),(6,10)] 9320640 851971200 (iA 4022) (iA 3062) && cN 2884288 2621504 262784 0x1ff 0 0 4 L174))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch34 : (((r174.all (f174 4) && cN 2929344 2654272 275072 0xfffff 32 33 6 L175) && (r175.all (f175 6) && cT [(25,29),(23,29),(22,29),(18,29),(17,25),(16,17),(13,23),(12,28),(10,25),(7,23),(6,17)] 5059776 852172800 (iA 3958) (iA 3958))) && ((cT [(31,35),(23,35),(22,33),(21,32),(18,31),(17,29),(16,27),(15,26),(12,25),(11,12),(10,16),(9,15),(6,17),(5,12),(3,16),(2,15),(1,17)] 15179328 50163875886 (iA 3574) (iA 3807) && cT [(33,35),(32,33),(27,29),(26,29),(22,35),(21,33),(18,32),(16,29),(15,27),(12,26),(10,12),(9,16),(6,15),(5,12),(3,16),(2,15)] 6657600 47982837804 (iA 3574) (iA 3807)) && (cT [(32,33),(26,27),(22,35),(21,33),(18,32),(10,29),(9,27),(6,26)] 6555200 47982837760 (iA 3574) (iA 3807) && cT [(34,35),(32,34),(28,29),(26,28),(23,35),(21,34),(18,32),(11,29),(9,28),(6,26)] 10750528 56706990080 (iA 3574) (iA 3807)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch35 : (((cT [(34,35),(28,29),(23,35),(22,34),(21,32),(11,29),(10,28),(9,26)] 14683648 56706990080 (iA 3574) (iA 3807) && cN 11451072 2785344 8665728 0x7ffffffff 32 34 7 L182) && (r182.all (f182 7) && cN 15445632 2851840 12593792 0xfffffffff 2080 2273 8 L183)) && ((((iA 3574)).all (fun a => ((iA 4086)).contains a) && cT [(19,21),(16,21),(12,13),(10,19),(9,13),(7,13),(6,15),(4,18),(1,15),(0,9)] 79059 2929344 (iA 3062) (iA 4022)) && (cT [(19,21),(17,21),(16,19),(15,17),(13,18),(11,18),(10,15),(9,13),(5,12),(4,9),(1,6)] 208050 2929344 (iA 3062) (iA 4022) && cT [(18,22),(6,10)] 6817408 2884288 (iA 3062) (iA 4022)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch36 : (((cN 6923904 2720768 4203136 0xfffff 32 34 7 L187 && r187.all (f187 7)) && (cT [(28,29),(23,29),(22,23),(18,29),(17,28),(13,25),(12,22),(11,12),(10,17),(7,13),(6,10)] 9320640 851971200 (iA 2038) (iA 3062) && cN 15711936 2851904 12860032 0xffffffffffffff 0 0 10 LS189_0)) && ((rS189_0.all (fS189_0 10) && cN 15711936 2851904 12860032 0xffffffffffffff 0 0 10 LS189_1) && (rS189_1.all (fS189_1 10) && cN 15711936 2851904 12860032 0xffffffffffffff 142971416741920 165310649743457 10 LS189_2))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch37 : (((((iA 3574)).all (fun a => a == 2181570690 || ((iA 3446)).contains a) && ((iA 3574)).all (fun a => a == 1090785345 || ((iA 3510)).contains a)) && (cT [(24,28),(18,22),(6,10)] 596379840 851971200 (iA 4022) (iA 3062) && cT [(29,34),(28,33),(24,31),(16,17),(15,16),(12,13),(11,28),(10,29),(9,28),(7,24),(6,7),(5,10),(4,11),(3,10),(1,6),(0,1)] 822287473 27917395610 (iA 3062) (iA 3551))) && ((cT [(24,28),(22,23),(18,22),(11,24),(10,29),(7,25),(6,10)] 596379840 851971200 (iA 2038) (iA 3062) && cT [(23,35),(22,33),(20,32),(18,31),(15,16),(12,13),(5,11),(3,10),(2,8),(1,6)] 14114112 49392312366 (iA 3830) (iA 3807)) && (cN 14380416 1787136 12593280 0x7ffffffff 32 35 8 L194 && ((iA 3830)).all (fun a => ((iA 4086)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch38 : (((cT [(18,23),(12,17),(11,12),(10,16),(8,14),(7,13),(6,11)] 6124992 14380416 (iA 3830) (iA 3830) && cN 10385856 1720640 8665216 0xfffffffff 32 35 8 L196) && (cN 14646720 1787200 12859520 0xffffffffffffff 0 0 10 LS197_0 && rS197_0.all (fS197_0 10))) && ((cN 14646720 1787200 12859520 0xffffffffffffff 0 0 10 LS197_1 && rS197_1.all (fS197_1 10)) && (cN 14646720 1787200 12859520 0xffffffffffffff 34905131040 40358254689 10 LS197_2 && ((iA 3830)).all (fun a => a == 17452565520 || ((iA 2806)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch39 : (((((iA 3830)).all (fun a => a == 1090785345 || ((iA 3766)).contains a) && cT [(15,27),(13,25),(12,24)] 187433664 2929344 (iA 4022) (iA 4022)) && (cN 255591360 137888064 117703296 0xfffffffff 32 33 8 L199 && cT [(33,34),(31,33),(29,34),(26,33),(25,31),(24,26),(20,26),(19,26),(18,25),(17,23),(16,20),(15,17),(14,17),(13,26),(12,29),(10,19),(9,13),(7,25),(4,23),(3,17),(1,29)] 664694784 27917395610 (iA 4022) (iA 3039))) && ((cT [(32,34),(29,34),(28,29),(26,33),(24,33),(23,32),(21,28),(18,26),(11,29),(10,29),(9,24),(8,27),(6,8)] 698616384 30534534912 (iA 4022) (iA 3551) && cN 766774080 674234688 92539392 0xfffffffff 32 33 8 L202) && (cN 800852928 674758976 126093952 0xffffffffffffff 133152 137314 10 L203 && cT [(33,35),(31,33),(27,31),(26,35),(25,27),(23,35),(20,33),(19,32),(17,31),(14,27),(13,26),(11,14),(8,20),(7,8),(5,26),(3,14),(2,20),(1,8)] 647653760 50163875886 (iA 3958) (iA 3807)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch40 : (((cT [(24,28),(18,22),(6,10)] 1056444288 800852928 (iA 3062) (iA 4022) && cN 664697280 538591552 126105728 0x7fffffffffffffff 133152 141474 10 L206) && (cT [(26,29),(25,26),(23,25),(22,23),(21,29),(20,29),(17,26),(16,17),(15,25),(14,25),(10,29),(9,26),(7,25)] 647651328 6923904 (iA 2038) (iA 3062) && cN 664697280 538591552 126105728 0x7fffffffffffffff 133152 141474 10 L208)) && ((r208.all (f208 10) && cT [(5,23),(2,20),(1,19),(0,18)] 654473703 664697280 (iA 4022) (iA 4022)) && (cT [(5,23),(2,20),(1,19),(0,18)] 654473703 664697280 (iA 2038) (iA 2038) && cN 937393600 538658112 398735488 M60_99 8521760 9058531 11 L211))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch41 : (((cT [(5,23),(4,22),(2,20),(1,19),(0,18)] 228855 14646720 (iA 3830) (iA 3830) && cN 922975735 537085254 385890481 M60_99 32 32 11 LS213_0) && (rS213_0.all (fS213_0 11) && cN 922975735 537085254 385890481 M60_99 32 32 11 LS213_1)) && ((rS213_1.all (fS213_1 11) && cN 922975735 537085254 385890481 M60_99 32 32 11 LS213_2) && (rS213_2.all (fS213_2 11) && cN 922975735 537085254 385890481 M60_99 0 0 11 LS213_3))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch42 : (((rS213_3.all (fS213_3 11) && cN 922975735 537085254 385890481 M60_99 0 0 11 LS213_4) && (rS213_4.all (fS213_4 11) && cN 922975735 537085254 385890481 M60_99 0 0 11 LS213_5)) && ((rS213_5.all (fS213_5 11) && cN 922975735 537085254 385890481 M60_99 34905131040 39251495075 11 LS213_6) && (((iA 3062)).all (fun a => ((iA 4094)).contains a) && cN 922975735 537085254 385890481 M60_99 2233928386592 2513169422498 11 LS213_7))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch43 : (((q2KS213_7_2.all (fun s => !isGoalW 537085254 s.ws) && q2KS213_7_5.all (fun s => !isGoalW 537085254 s.ws)) && (q2KS213_7_10.all (fun s => !isGoalW 537085254 s.ws) && q2KS213_7_19.all (fun s => !isGoalW 537085254 s.ws))) && ((q2KS213_7_21.all (fun s => !isGoalW 537085254 s.ws) && q2KS213_7_24.all (fun s => !isGoalW 537085254 s.ws)) && (q2KS213_7_25.all (fun s => !isGoalW 537085254 s.ws) && ((iA 4086)).all (fun a => a == 17452565520 || ((iA 3062)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch44 : (((((iA 4086)).all (fun a => a == 258048 || ((iA 4082)).contains a) && ((iA 4086)).all (fun a => a == 4032 || ((iA 4084)).contains a)) && (((iA 4086)).all (fun a => a == 1056964608 || ((iA 4070)).contains a) && ((iA 4086)).all (fun a => a == 34905131040 || ((iA 2038)).contains a))) && ((((iA 4086)).all (fun a => a == 4363141380 || ((iA 3830)).contains a) && ((iA 4086)).all (fun a => a == 1090785345 || ((iA 4022)).contains a)) && (cN 68719476735 4969973070 63749503665 M60_320 32 34 13 LM4022 && okM 32 34 IM4022))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch45 : (((cN 68719476735 4969973070 63749503665 M60_320 32 33 13 LM3958 && okM 32 33 IM3958) && (cN 68719476735 4969973070 63749503665 M60_320 32 34 13 LM3830 && okM 32 34 IM3830)) && ((cN 68719476735 4969973070 63749503665 M60_320 32 34 13 LM3574 && okM 32 34 IM3574) && (cN 68719476735 4969973070 63749503665 M60_320 32 34 13 LM3062 && okM 32 34 IM3062))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch46 : (((cN 68719476735 4969973070 63749503665 M60_320 32 34 13 LM2038 && okM 32 34 IM2038) && (cN 68719476735 4969973070 63749503665 M60_320 32 33 13 LM4086 && okM 32 33 IM4086)) && ((cN 68719476735 4969973070 63749503665 M60_320 32 36 13 LM4030 && okM 32 36 IM4030) && (((iA 4030)).all (fun a => ((iA 4031)).contains a) && cN 68719476735 4969973070 63749503665 M60_320 32 36 13 LM3966))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch47 : (((okM 32 36 IM3966 && ((iA 3966)).all (fun a => ((iA 4094)).contains a)) && (cN 68719476735 4969973070 63749503665 M60_320 32 35 13 LM3838 && okM 32 35 IM3838)) && ((((iA 3838)).all (fun a => ((iA 4094)).contains a) && cN 68719476735 4969973070 63749503665 M60_320 32 35 13 LM3582) && (okM 32 35 IM3582 && ((iA 3582)).all (fun a => ((iA 3583)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch48 : (((okM 32 36 IM3070 && ((iA 3070)).all (fun a => ((iA 4094)).contains a)) && (okM 32 36 IM2046 && ((iA 2046)).all (fun a => ((iA 4094)).contains a))) && ((okM 32 36 IM4094 && okM 32 35 IM4029) && (((iA 4029)).all (fun a => ((iA 4093)).contains a) && cN 68719476735 4969973070 63749503665 M60_320 32 35 13 LM3965))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch49 : (((okM 32 35 IM3965 && ((iA 3965)).all (fun a => ((iA 4093)).contains a)) && (okM 32 35 IM3837 && ((iA 3837)).all (fun a => ((iA 4093)).contains a))) && ((okM 32 35 IM3581 && ((iA 3581)).all (fun a => ((iA 4093)).contains a)) && (okM 32 35 IM3069 && ((iA 3069)).all (fun a => ((iA 4093)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch50 : (((cN 68719476735 4969973070 63749503665 M60_320 32 35 13 LM2045 && okM 32 35 IM2045) && (((iA 2045)).all (fun a => ((iA 4093)).contains a) && okM 32 35 IM4093)) && ((okM 32 36 IM4027 && ((iA 4027)).all (fun a => ((iA 4031)).contains a)) && (okM 32 35 IM3963 && ((iA 3963)).all (fun a => ((iA 3967)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch51 : (((cN 68719476735 4969973070 63749503665 M60_320 32 35 13 LM3835 && okM 32 35 IM3835) && (((iA 3835)).all (fun a => ((iA 3839)).contains a) && okM 32 35 IM3579)) && ((((iA 3579)).all (fun a => ((iA 3583)).contains a) && cN 68719476735 4969973070 63749503665 M60_320 32 35 13 LM3067) && (okM 32 35 IM3067 && ((iA 3067)).all (fun a => ((iA 3071)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch52 : (((cN 68719476735 4969973070 63749503665 M60_320 32 35 13 LM2043 && okM 32 35 IM2043) && (((iA 2043)).all (fun a => ((iA 2047)).contains a) && cN 68719476735 4969973070 63749503665 M60_320 32 34 13 LM4091)) && ((okM 32 34 IM4091 && cN 68719476735 4969973070 63749503665 M60_320 32 35 13 LM4023) && (okM 32 35 IM4023 && ((iA 4023)).all (fun a => ((iA 4087)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch53 : (((okM 32 35 IM3959 && ((iA 3959)).all (fun a => ((iA 4087)).contains a)) && (okM 32 35 IM3831 && ((iA 3831)).all (fun a => ((iA 4087)).contains a))) && ((cN 68719476735 4969973070 63749503665 M60_320 32 36 13 LM3575 && okM 32 36 IM3575) && (okM 32 35 IM3063 && ((iA 3063)).all (fun a => ((iA 4087)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch54 : (((okM 32 35 IM2039 && ((iA 2039)).all (fun a => ((iA 4087)).contains a)) && (okM 32 35 IM4087 && cN 68719476735 4969973070 63749503665 M60_320 32 36 13 LM4015)) && ((okM 32 36 IM4015 && ((iA 4015)).all (fun a => ((iA 4079)).contains a)) && (okM 32 36 IM3951 && ((iA 3951)).all (fun a => ((iA 4079)).contains a)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch55 : (((okM 32 36 IM3823 && ((iA 3823)).all (fun a => ((iA 4079)).contains a)) && (okM 32 35 IM3567 && ((iA 3567)).all (fun a => ((iA 3583)).contains a))) && ((cN 68719476735 4969973070 63749503665 M60_320 32 36 13 LM3055 && okM 32 36 IM3055) && (((iA 3055)).all (fun a => ((iA 4079)).contains a) && okM 32 35 IM2031))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch56 : (((((iA 2031)).all (fun a => ((iA 2047)).contains a) && okM 32 36 IM4079) && (cN 68719476735 4969973070 63749503665 M60_320 32 34 13 LM3999 && okM 32 34 IM3999)) && ((cN 68719476735 4969973070 63749503665 M60_320 32 34 13 LM3935 && okM 32 34 IM3935) && (cN 68719476735 4969973070 63749503665 M60_320 32 36 13 LM3807 && okM 32 36 IM3807))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch57 : (((cN 68719476735 4969973070 63749503665 M60_320 32 35 13 LM3551 && okM 32 35 IM3551) && (cN 68719476735 4969973070 63749503665 M60_320 32 34 13 LM3039 && okM 32 34 IM3039)) && ((cN 68719476735 4969973070 63749503665 M60_320 32 35 13 LM2015 && okM 32 35 IM2015) && (cN 68719476735 4969973070 63749503665 M60_320 32 33 13 LM4063 && okM 32 33 IM4063))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mBatch58 : (((okM 32 36 IM4031 && okM 32 35 IM3967) && (okM 32 35 IM3839 && okM 32 35 IM3583)) && ((okM 32 35 IM3071 && okM 32 35 IM2047) && (okM 32 34 IM4095 && true))) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o22 : r22.all (f22 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o25 : r25.all (f25 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o27 : r27.all (f27 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o33 : r33.all (f33 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o35 : r35.all (f35 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o53 : r53.all (f53 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o59 : r59.all (f59 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eq67 : r67 = q67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j67_0 : (q67.take 3).all (f67 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j67_1 : ((q67.drop 3).take 1).all (f67 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j67_2 : (q67.drop 4).all (f67 9) = true := by decide +kernel
lemma oq67 : q67.all (f67 9) = true := all_first q67 (f67 9) 3 j67_0 (all_next q67 (f67 9) 3 1 j67_1 j67_2)
lemma o67 : r67.all (f67 9) = true := all_of_eq eq67 oq67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o74 : r74.all (f74 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eq82 : r82 = q82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j82_0 : (q82.take 3).all (f82 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j82_1 : ((q82.drop 3).take 1).all (f82 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j82_2 : (q82.drop 4).all (f82 9) = true := by decide +kernel
lemma oq82 : q82.all (f82 9) = true := all_first q82 (f82 9) 3 j82_0 (all_next q82 (f82 9) 3 1 j82_1 j82_2)
lemma o82 : r82.all (f82 9) = true := all_of_eq eq82 oq82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eq92 : r92 = q92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j92_0 : (q92.take 4).all (f92 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j92_1 : (q92.drop 4).all (f92 8) = true := by decide +kernel
lemma oq92 : q92.all (f92 8) = true := all_first q92 (f92 8) 4 j92_0 j92_1
lemma o92 : r92.all (f92 8) = true := all_of_eq eq92 oq92
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o93 : r93.all (f93 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o94 : r94.all (f94 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eq97 : r97 = q97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j97_0 : (q97.take 1).all (f97 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j97_1 : ((q97.drop 1).take 3).all (f97 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j97_2 : (q97.drop 4).all (f97 9) = true := by decide +kernel
lemma oq97 : q97.all (f97 9) = true := all_first q97 (f97 9) 1 j97_0 (all_next q97 (f97 9) 1 3 j97_1 j97_2)
lemma o97 : r97.all (f97 9) = true := all_of_eq eq97 oq97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o103 : r103.all (f103 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o106 : r106.all (f106 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqS113_8 : rS113_8 = qS113_8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gS113_8 : qS113_8.all (fun s => !isGoalW 671335694 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS113_8_0 : (KS113_8.take 9).all (fS113_8 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS113_8_1 : ((KS113_8.drop 9).take 12).all (fS113_8 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS113_8_2 : (KS113_8.drop 21).all (fS113_8 9) = true := by decide +kernel
lemma oKS113_8 : KS113_8.all (fS113_8 9) = true := all_first KS113_8 (fS113_8 9) 9 jKS113_8_0 (all_next KS113_8 (fS113_8 9) 9 12 jKS113_8_1 jKS113_8_2)
lemma oqS113_8 : qS113_8.all (fS113_8 10) = true := expand_refuteNB 1040445374 671335694 369109680 M60_99 8521760 7 qS113_8 gS113_8 oKS113_8
lemma oS113_8 : rS113_8.all (fS113_8 10) = true := all_of_eq eqS113_8 oqS113_8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqS113_9 : rS113_9 = qS113_9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gS113_9 : qS113_9.all (fun s => !isGoalW 671335694 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS113_9_0 : (KS113_9.take 15).all (fS113_9 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS113_9_1 : ((KS113_9.drop 15).take 11).all (fS113_9 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS113_9_2 : ((KS113_9.drop 26).take 3).all (fS113_9 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS113_9_3 : ((KS113_9.drop 29).take 5).all (fS113_9 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS113_9_4 : ((KS113_9.drop 34).take 3).all (fS113_9 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS113_9_5 : ((KS113_9.drop 37).take 5).all (fS113_9 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS113_9_6 : ((KS113_9.drop 42).take 15).all (fS113_9 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS113_9_7 : ((KS113_9.drop 57).take 21).all (fS113_9 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS113_9_8 : (KS113_9.drop 78).all (fS113_9 9) = true := by decide +kernel
lemma oKS113_9 : KS113_9.all (fS113_9 9) = true := all_first KS113_9 (fS113_9 9) 15 jKS113_9_0 (all_next KS113_9 (fS113_9 9) 15 11 jKS113_9_1 (all_next KS113_9 (fS113_9 9) 26 3 jKS113_9_2 (all_next KS113_9 (fS113_9 9) 29 5 jKS113_9_3 (all_next KS113_9 (fS113_9 9) 34 3 jKS113_9_4 (all_next KS113_9 (fS113_9 9) 37 5 jKS113_9_5 (all_next KS113_9 (fS113_9 9) 42 15 jKS113_9_6 (all_next KS113_9 (fS113_9 9) 57 21 jKS113_9_7 jKS113_9_8)))))))
lemma oqS113_9 : qS113_9.all (fS113_9 10) = true := expand_refuteNB 1040445374 671335694 369109680 M60_99 2233928386592 7 qS113_9 gS113_9 oKS113_9
lemma oS113_9 : rS113_9.all (fS113_9 10) = true := all_of_eq eqS113_9 oqS113_9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eq118 : r118 = q118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j118_0 : (q118.take 3).all (f118 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j118_1 : (q118.drop 3).all (f118 8) = true := by decide +kernel
lemma oq118 : q118.all (f118 8) = true := all_first q118 (f118 8) 3 j118_0 j118_1
lemma o118 : r118.all (f118 8) = true := all_of_eq eq118 oq118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eq124 : r124 = q124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g124 : q124.all (fun s => !isGoalW 4966301710 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK124_0 : (K124.take 20).all (f124 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK124_1 : (K124.drop 20).all (f124 9) = true := by decide +kernel
lemma oK124 : K124.all (f124 9) = true := all_first K124 (f124 9) 20 jK124_0 jK124_1
lemma oq124 : q124.all (f124 10) = true := expand_refuteNB 67612434494 4966301710 62646132784 M60_100 8521760 7 q124 g124 oK124
lemma o124 : r124.all (f124 10) = true := all_of_eq eq124 oq124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o132 : r132.all (f132 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eq139 : r139 = q139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g139 : q139.all (fun s => !isGoalW 4429299726 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK139_0 : (K139.take 18).all (f139 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK139_1 : (K139.drop 18).all (f139 8) = true := by decide +kernel
lemma oK139 : K139.all (f139 8) = true := all_first K139 (f139 8) 18 jK139_0 jK139_1
lemma oq139 : q139.all (f139 9) = true := expand_refuteNB 32715694110 4429299726 28286394384 0xffffffffffffffff 8521760 6 q139 g139 oK139
lemma o139 : r139.all (f139 9) = true := all_of_eq eq139 oq139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o142 : r142.all (f142 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eq144 : r144 = q144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g144 : q144.all (fun s => !isGoalW 4429301006 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK144_0 : (K144.take 5).all (f144 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK144_1 : ((K144.drop 5).take 1).all (f144 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK144_2 : (K144.drop 6).all (f144 9) = true := by decide +kernel
lemma oK144 : K144.all (f144 9) = true := all_first K144 (f144 9) 5 jK144_0 (all_next K144 (f144 9) 5 1 jK144_1 jK144_2)
lemma oq144 : q144.all (f144 10) = true := expand_refuteNB 32715696030 4429301006 28286395024 M60_100 545392672 7 q144 g144 oK144
lemma o144 : r144.all (f144 10) = true := all_of_eq eq144 oq144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o147 : r147.all (f147 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqS148_9 : rS148_9 = qS148_9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gS148_9 : qS148_9.all (fun s => !isGoalW 4966302990 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS148_9_0 : (KS148_9.take 10).all (fS148_9 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS148_9_1 : ((KS148_9.drop 10).take 7).all (fS148_9 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS148_9_2 : ((KS148_9.drop 17).take 3).all (fS148_9 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS148_9_3 : ((KS148_9.drop 20).take 3).all (fS148_9 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS148_9_4 : ((KS148_9.drop 23).take 2).all (fS148_9 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS148_9_5 : ((KS148_9.drop 25).take 2).all (fS148_9 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS148_9_6_0 : (K2KS148_9_6.take 3).all (fS148_9 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS148_9_6_1 : ((K2KS148_9_6.drop 3).take 2).all (fS148_9 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS148_9_6_2 : ((K2KS148_9_6.drop 5).take 16).all (fS148_9 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS148_9_6_3 : ((K2KS148_9_6.drop 21).take 2).all (fS148_9 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS148_9_6_4 : ((K2KS148_9_6.drop 23).take 1).all (fS148_9 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS148_9_6_5 : (K2KS148_9_6.drop 24).all (fS148_9 9) = true := by decide +kernel
lemma oK2KS148_9_6 : K2KS148_9_6.all (fS148_9 9) = true := all_first K2KS148_9_6 (fS148_9 9) 3 jK2KS148_9_6_0 (all_next K2KS148_9_6 (fS148_9 9) 3 2 jK2KS148_9_6_1 (all_next K2KS148_9_6 (fS148_9 9) 5 16 jK2KS148_9_6_2 (all_next K2KS148_9_6 (fS148_9 9) 21 2 jK2KS148_9_6_3 (all_next K2KS148_9_6 (fS148_9 9) 23 1 jK2KS148_9_6_4 jK2KS148_9_6_5))))
lemma jKS148_9_6 : ((KS148_9.drop 27).take 1).all (fS148_9 10) = true := expand_refuteNB 67612438462 4966302990 62646135472 M60_156 8521760 7 q2KS148_9_6 (m2 mBatch29) oK2KS148_9_6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS148_9_7 : ((KS148_9.drop 28).take 5).all (fS148_9 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS148_9_8 : ((KS148_9.drop 33).take 6).all (fS148_9 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS148_9_9 : (KS148_9.drop 39).all (fS148_9 10) = true := by decide +kernel
lemma oKS148_9 : KS148_9.all (fS148_9 10) = true := all_first KS148_9 (fS148_9 10) 10 jKS148_9_0 (all_next KS148_9 (fS148_9 10) 10 7 jKS148_9_1 (all_next KS148_9 (fS148_9 10) 17 3 jKS148_9_2 (all_next KS148_9 (fS148_9 10) 20 3 jKS148_9_3 (all_next KS148_9 (fS148_9 10) 23 2 jKS148_9_4 (all_next KS148_9 (fS148_9 10) 25 2 jKS148_9_5 (all_next KS148_9 (fS148_9 10) 27 1 jKS148_9_6 (all_next KS148_9 (fS148_9 10) 28 5 jKS148_9_7 (all_next KS148_9 (fS148_9 10) 33 6 jKS148_9_8 jKS148_9_9))))))))
lemma oqS148_9 : qS148_9.all (fS148_9 11) = true := expand_refuteNB 67612438462 4966302990 62646135472 M60_156 8521760 8 qS148_9 gS148_9 oKS148_9
lemma oS148_9 : rS148_9.all (fS148_9 11) = true := all_of_eq eqS148_9 oqS148_9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eq153 : r153 = q153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g153 : q153.all (fun s => !isGoalW 4969726272 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK153_0 : (K153.take 15).all (f153 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK153_1 : (K153.drop 15).all (f153 9) = true := by decide +kernel
lemma oK153 : K153.all (f153 9) = true := all_first K153 (f153 9) 15 jK153_0 jK153_1
lemma oq153 : q153.all (f153 10) = true := expand_refuteNB 51266718656 4969726272 46296992384 M60_96 8521760 7 q153 g153 oK153
lemma o153 : r153.all (f153 10) = true := all_of_eq eq153 oq153
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o183 : r183.all (f183 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqS189_2 : rS189_2 = qS189_2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gS189_2 : qS189_2.all (fun s => !isGoalW 2851904 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS189_2_0 : (KS189_2.take 3).all (fS189_2 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS189_2_1 : ((KS189_2.drop 3).take 4).all (fS189_2 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS189_2_2 : ((KS189_2.drop 7).take 6).all (fS189_2 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS189_2_3 : ((KS189_2.drop 13).take 3).all (fS189_2 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS189_2_4 : (KS189_2.drop 16).all (fS189_2 9) = true := by decide +kernel
lemma oKS189_2 : KS189_2.all (fS189_2 9) = true := all_first KS189_2 (fS189_2 9) 3 jKS189_2_0 (all_next KS189_2 (fS189_2 9) 3 4 jKS189_2_1 (all_next KS189_2 (fS189_2 9) 7 6 jKS189_2_2 (all_next KS189_2 (fS189_2 9) 13 3 jKS189_2_3 jKS189_2_4)))
lemma oqS189_2 : qS189_2.all (fS189_2 10) = true := expand_refuteNB 15711936 2851904 12860032 0xffffffffffffff 142971416741920 7 qS189_2 gS189_2 oKS189_2
lemma oS189_2 : rS189_2.all (fS189_2 10) = true := all_of_eq eqS189_2 oqS189_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o194 : r194.all (f194 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o196 : r196.all (f196 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqS197_2 : rS197_2 = qS197_2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gS197_2 : qS197_2.all (fun s => !isGoalW 1787200 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS197_2_0 : (KS197_2.take 2).all (fS197_2 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS197_2_1 : ((KS197_2.drop 2).take 1).all (fS197_2 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS197_2_2 : ((KS197_2.drop 3).take 1).all (fS197_2 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS197_2_3 : ((KS197_2.drop 4).take 5).all (fS197_2 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS197_2_4 : (KS197_2.drop 9).all (fS197_2 9) = true := by decide +kernel
lemma oKS197_2 : KS197_2.all (fS197_2 9) = true := all_first KS197_2 (fS197_2 9) 2 jKS197_2_0 (all_next KS197_2 (fS197_2 9) 2 1 jKS197_2_1 (all_next KS197_2 (fS197_2 9) 3 1 jKS197_2_2 (all_next KS197_2 (fS197_2 9) 4 5 jKS197_2_3 jKS197_2_4)))
lemma oqS197_2 : qS197_2.all (fS197_2 10) = true := expand_refuteNB 14646720 1787200 12859520 0xffffffffffffff 34905131040 7 qS197_2 gS197_2 oKS197_2
lemma oS197_2 : rS197_2.all (fS197_2 10) = true := all_of_eq eqS197_2 oqS197_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o199 : r199.all (f199 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o202 : r202.all (f202 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o203 : r203.all (f203 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eq206 : r206 = q206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g206 : q206.all (fun s => !isGoalW 538591552 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK206_0 : (K206.take 4).all (f206 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK206_1 : (K206.drop 4).all (f206 9) = true := by decide +kernel
lemma oK206 : K206.all (f206 9) = true := all_first K206 (f206 9) 4 jK206_0 jK206_1
lemma oq206 : q206.all (f206 10) = true := expand_refuteNB 664697280 538591552 126105728 0x7fffffffffffffff 133152 7 q206 g206 oK206
lemma o206 : r206.all (f206 10) = true := all_of_eq eq206 oq206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eq211 : r211 = q211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g211 : q211.all (fun s => !isGoalW 538658112 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK211_0 : (K211.take 1).all (f211 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK211_1 : ((K211.drop 1).take 1).all (f211 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK211_2 : ((K211.drop 2).take 4).all (f211 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK211_3 : (K211.drop 6).all (f211 10) = true := by decide +kernel
lemma oK211 : K211.all (f211 10) = true := all_first K211 (f211 10) 1 jK211_0 (all_next K211 (f211 10) 1 1 jK211_1 (all_next K211 (f211 10) 2 4 jK211_2 jK211_3))
lemma oq211 : q211.all (f211 11) = true := expand_refuteNB 937393600 538658112 398735488 M60_99 8521760 8 q211 g211 oK211
lemma o211 : r211.all (f211 11) = true := all_of_eq eq211 oq211
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqS213_6 : rS213_6 = qS213_6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gS213_6 : qS213_6.all (fun s => !isGoalW 537085254 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_6_0 : (KS213_6.take 1).all (fS213_6 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_6_1 : ((KS213_6.drop 1).take 2).all (fS213_6 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_6_2 : ((KS213_6.drop 3).take 2).all (fS213_6 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_6_3 : ((KS213_6.drop 5).take 3).all (fS213_6 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_6_4 : ((KS213_6.drop 8).take 1).all (fS213_6 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_6_5 : ((KS213_6.drop 9).take 2).all (fS213_6 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_6_6 : (KS213_6.drop 11).all (fS213_6 10) = true := by decide +kernel
lemma oKS213_6 : KS213_6.all (fS213_6 10) = true := all_first KS213_6 (fS213_6 10) 1 jKS213_6_0 (all_next KS213_6 (fS213_6 10) 1 2 jKS213_6_1 (all_next KS213_6 (fS213_6 10) 3 2 jKS213_6_2 (all_next KS213_6 (fS213_6 10) 5 3 jKS213_6_3 (all_next KS213_6 (fS213_6 10) 8 1 jKS213_6_4 (all_next KS213_6 (fS213_6 10) 9 2 jKS213_6_5 jKS213_6_6)))))
lemma oqS213_6 : qS213_6.all (fS213_6 11) = true := expand_refuteNB 922975735 537085254 385890481 M60_99 34905131040 8 qS213_6 gS213_6 oKS213_6
lemma oS213_6 : rS213_6.all (fS213_6 11) = true := all_of_eq eqS213_6 oqS213_6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqS213_7 : rS213_7 = qS213_7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gS213_7 : qS213_7.all (fun s => !isGoalW 537085254 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_0 : (KS213_7.take 2).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_1 : ((KS213_7.drop 2).take 2).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS213_7_2_0 : (K2KS213_7_2.take 4).all (fS213_7 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS213_7_2_1 : (K2KS213_7_2.drop 4).all (fS213_7 9) = true := by decide +kernel
lemma oK2KS213_7_2 : K2KS213_7_2.all (fS213_7 9) = true := all_first K2KS213_7_2 (fS213_7 9) 4 jK2KS213_7_2_0 jK2KS213_7_2_1
lemma jKS213_7_2 : ((KS213_7.drop 4).take 1).all (fS213_7 10) = true := expand_refuteNB 922975735 537085254 385890481 M60_99 2233928386592 7 q2KS213_7_2 (m0 mBatch43) oK2KS213_7_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_3 : ((KS213_7.drop 5).take 3).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_4 : ((KS213_7.drop 8).take 2).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS213_7_5_0 : (K2KS213_7_5.take 14).all (fS213_7 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS213_7_5_1 : (K2KS213_7_5.drop 14).all (fS213_7 9) = true := by decide +kernel
lemma oK2KS213_7_5 : K2KS213_7_5.all (fS213_7 9) = true := all_first K2KS213_7_5 (fS213_7 9) 14 jK2KS213_7_5_0 jK2KS213_7_5_1
lemma jKS213_7_5 : ((KS213_7.drop 10).take 1).all (fS213_7 10) = true := expand_refuteNB 922975735 537085254 385890481 M60_99 2233928386592 7 q2KS213_7_5 (m1 mBatch43) oK2KS213_7_5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_6 : ((KS213_7.drop 11).take 2).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_7 : ((KS213_7.drop 13).take 1).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_8 : ((KS213_7.drop 14).take 3).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_9 : ((KS213_7.drop 17).take 1).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS213_7_10_0 : (K2KS213_7_10.take 23).all (fS213_7 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS213_7_10_1 : (K2KS213_7_10.drop 23).all (fS213_7 9) = true := by decide +kernel
lemma oK2KS213_7_10 : K2KS213_7_10.all (fS213_7 9) = true := all_first K2KS213_7_10 (fS213_7 9) 23 jK2KS213_7_10_0 jK2KS213_7_10_1
lemma jKS213_7_10 : ((KS213_7.drop 18).take 1).all (fS213_7 10) = true := expand_refuteNB 922975735 537085254 385890481 M60_99 2233928386592 7 q2KS213_7_10 (m2 mBatch43) oK2KS213_7_10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_11 : ((KS213_7.drop 19).take 2).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_12 : ((KS213_7.drop 21).take 1).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_13 : ((KS213_7.drop 22).take 2).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_14 : ((KS213_7.drop 24).take 1).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_15 : ((KS213_7.drop 25).take 2).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_16 : ((KS213_7.drop 27).take 1).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_17 : ((KS213_7.drop 28).take 3).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_18 : ((KS213_7.drop 31).take 1).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS213_7_19_0 : (K2KS213_7_19.take 15).all (fS213_7 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS213_7_19_1 : (K2KS213_7_19.drop 15).all (fS213_7 9) = true := by decide +kernel
lemma oK2KS213_7_19 : K2KS213_7_19.all (fS213_7 9) = true := all_first K2KS213_7_19 (fS213_7 9) 15 jK2KS213_7_19_0 jK2KS213_7_19_1
lemma jKS213_7_19 : ((KS213_7.drop 32).take 1).all (fS213_7 10) = true := expand_refuteNB 922975735 537085254 385890481 M60_99 2233928386592 7 q2KS213_7_19 (m3 mBatch43) oK2KS213_7_19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_20 : ((KS213_7.drop 33).take 1).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS213_7_21_0 : (K2KS213_7_21.take 14).all (fS213_7 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS213_7_21_1 : (K2KS213_7_21.drop 14).all (fS213_7 9) = true := by decide +kernel
lemma oK2KS213_7_21 : K2KS213_7_21.all (fS213_7 9) = true := all_first K2KS213_7_21 (fS213_7 9) 14 jK2KS213_7_21_0 jK2KS213_7_21_1
lemma jKS213_7_21 : ((KS213_7.drop 34).take 1).all (fS213_7 10) = true := expand_refuteNB 922975735 537085254 385890481 M60_99 2233928386592 7 q2KS213_7_21 (m4 mBatch43) oK2KS213_7_21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_22 : ((KS213_7.drop 35).take 2).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_23 : ((KS213_7.drop 37).take 1).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS213_7_24_0 : (K2KS213_7_24.take 6).all (fS213_7 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS213_7_24_1 : ((K2KS213_7_24.drop 6).take 10).all (fS213_7 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS213_7_24_2 : (K2KS213_7_24.drop 16).all (fS213_7 9) = true := by decide +kernel
lemma oK2KS213_7_24 : K2KS213_7_24.all (fS213_7 9) = true := all_first K2KS213_7_24 (fS213_7 9) 6 jK2KS213_7_24_0 (all_next K2KS213_7_24 (fS213_7 9) 6 10 jK2KS213_7_24_1 jK2KS213_7_24_2)
lemma jKS213_7_24 : ((KS213_7.drop 38).take 1).all (fS213_7 10) = true := expand_refuteNB 922975735 537085254 385890481 M60_99 2233928386592 7 q2KS213_7_24 (m5 mBatch43) oK2KS213_7_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS213_7_25_0 : (K2KS213_7_25.take 18).all (fS213_7 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK2KS213_7_25_1 : (K2KS213_7_25.drop 18).all (fS213_7 9) = true := by decide +kernel
lemma oK2KS213_7_25 : K2KS213_7_25.all (fS213_7 9) = true := all_first K2KS213_7_25 (fS213_7 9) 18 jK2KS213_7_25_0 jK2KS213_7_25_1
lemma jKS213_7_25 : ((KS213_7.drop 39).take 1).all (fS213_7 10) = true := expand_refuteNB 922975735 537085254 385890481 M60_99 2233928386592 7 q2KS213_7_25 (m6 mBatch43) oK2KS213_7_25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_26 : ((KS213_7.drop 40).take 1).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_27 : ((KS213_7.drop 41).take 3).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_28 : ((KS213_7.drop 44).take 1).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_29 : ((KS213_7.drop 45).take 1).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_30 : ((KS213_7.drop 46).take 1).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_31 : ((KS213_7.drop 47).take 2).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_32 : ((KS213_7.drop 49).take 5).all (fS213_7 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jKS213_7_33 : (KS213_7.drop 54).all (fS213_7 10) = true := by decide +kernel
lemma oKS213_7 : KS213_7.all (fS213_7 10) = true := all_first KS213_7 (fS213_7 10) 2 jKS213_7_0 (all_next KS213_7 (fS213_7 10) 2 2 jKS213_7_1 (all_next KS213_7 (fS213_7 10) 4 1 jKS213_7_2 (all_next KS213_7 (fS213_7 10) 5 3 jKS213_7_3 (all_next KS213_7 (fS213_7 10) 8 2 jKS213_7_4 (all_next KS213_7 (fS213_7 10) 10 1 jKS213_7_5 (all_next KS213_7 (fS213_7 10) 11 2 jKS213_7_6 (all_next KS213_7 (fS213_7 10) 13 1 jKS213_7_7 (all_next KS213_7 (fS213_7 10) 14 3 jKS213_7_8 (all_next KS213_7 (fS213_7 10) 17 1 jKS213_7_9 (all_next KS213_7 (fS213_7 10) 18 1 jKS213_7_10 (all_next KS213_7 (fS213_7 10) 19 2 jKS213_7_11 (all_next KS213_7 (fS213_7 10) 21 1 jKS213_7_12 (all_next KS213_7 (fS213_7 10) 22 2 jKS213_7_13 (all_next KS213_7 (fS213_7 10) 24 1 jKS213_7_14 (all_next KS213_7 (fS213_7 10) 25 2 jKS213_7_15 (all_next KS213_7 (fS213_7 10) 27 1 jKS213_7_16 (all_next KS213_7 (fS213_7 10) 28 3 jKS213_7_17 (all_next KS213_7 (fS213_7 10) 31 1 jKS213_7_18 (all_next KS213_7 (fS213_7 10) 32 1 jKS213_7_19 (all_next KS213_7 (fS213_7 10) 33 1 jKS213_7_20 (all_next KS213_7 (fS213_7 10) 34 1 jKS213_7_21 (all_next KS213_7 (fS213_7 10) 35 2 jKS213_7_22 (all_next KS213_7 (fS213_7 10) 37 1 jKS213_7_23 (all_next KS213_7 (fS213_7 10) 38 1 jKS213_7_24 (all_next KS213_7 (fS213_7 10) 39 1 jKS213_7_25 (all_next KS213_7 (fS213_7 10) 40 1 jKS213_7_26 (all_next KS213_7 (fS213_7 10) 41 3 jKS213_7_27 (all_next KS213_7 (fS213_7 10) 44 1 jKS213_7_28 (all_next KS213_7 (fS213_7 10) 45 1 jKS213_7_29 (all_next KS213_7 (fS213_7 10) 46 1 jKS213_7_30 (all_next KS213_7 (fS213_7 10) 47 2 jKS213_7_31 (all_next KS213_7 (fS213_7 10) 49 5 jKS213_7_32 jKS213_7_33))))))))))))))))))))))))))))))))
lemma oqS213_7 : qS213_7.all (fS213_7 11) = true := expand_refuteNB 922975735 537085254 385890481 M60_99 2233928386592 8 qS213_7 gS213_7 oKS213_7
lemma oS213_7 : rS213_7.all (fS213_7 11) = true := all_of_eq eqS213_7 oqS213_7

lemma s0 : SubRefuteFromNB 39258832896 INP_ALL 3 := prove_submatSRNB (m0 mBatch0) ball_nil (m1 mBatch0)
lemma s1 : SubRefuteFromNB 203840 INP_ALL 3 := transportAFastNB [(32,35),(29,35),(26,29),(17,35),(16,35),(14,26),(12,32),(11,29),(10,26),(6,14)] (m2 mBatch0) s0
lemma s2 : SubRefuteFromNB 704643114 INP_ALL 3 := transportAFastNB [(32,35),(27,35),(25,32),(17,27),(14,17),(5,26),(3,17),(1,14)] (m3 mBatch0) s0
lemma s3 : SubRefuteFromNB 749731840 INP_ALL 3 := transportAFastNB [(32,35),(27,35),(26,32),(23,32),(21,27),(20,21),(17,27),(14,21)] (m4 mBatch0) s0
lemma s4 : SubRefuteFromNB 13086277632 INP_ALL 3 := transportAFastNB [(33,35),(27,29),(15,17)] (m5 mBatch0) s0
lemma s5 : SubRefuteFromNB 47982837760 INP_ALL 3 := prove_submatSRNB (m6 mBatch0) ball_nil (m7 mBatch0)
lemma s6 : SubRefuteFromNB 872418560 INP_ALL 3 := transportAFastNB [(29,32),(28,35),(26,33),(11,33),(10,32),(8,27)] (m0 mBatch1) s5
lemma s7 : SubRefuteFromNB 56706993408 INP_ALL 5 := prove_submatSRNB (m1 mBatch1) (bc s6 ball_nil) (m2 mBatch1)
lemma s8 : SubRefuteFromNB 208050 INP_ALL 5 := transportAFastNB [(34,35),(32,35),(29,34),(17,35),(16,34),(13,32),(11,13),(10,17),(8,16),(7,29),(5,28),(4,26),(1,8)] (m3 mBatch1) s7
lemma s9 : SubRefuteFromNB 637536678 INP_ALL 5 := transportAFastNB [(32,35),(28,35),(25,35),(11,32),(8,28),(7,34),(5,32),(2,28),(1,10)] (m4 mBatch1) s7
lemma s10 : SubRefuteFromNB 839065650 INP_ALL 5 := transportAFastNB [(32,34),(29,34),(28,32),(25,35),(17,34),(16,32),(13,26),(11,13),(10,16),(8,17),(5,11),(4,10),(1,8)] (m5 mBatch1) s7
lemma s11 : SubRefuteFromNB 872418612 INP_ALL 5 := transportAFastNB [(5,35),(4,34),(2,32)] (m6 mBatch1) s7
lemma s12 : SubRefuteFromNB 939527736 INP_ALL 5 := transportAFastNB [(34,35),(32,35),(27,35),(26,34),(11,28),(10,29),(9,34),(8,27),(5,32),(4,26),(3,8)] (m7 mBatch1) s7
lemma s13 : SubRefuteFromNB 30534534912 INP_ALL 5 := transportAFastNB [(33,35),(27,29),(9,11)] (m0 mBatch2) s7
lemma s14 : SubRefuteFromNB 40349206848 INP_ALL 5 := transportAFastNB [(30,34),(24,28),(6,10)] (m1 mBatch2) s7
lemma s15 : SubRefuteFromNB 41439723558 INP_ALL 5 := transportAFastNB [(31,34),(25,28),(8,10),(5,11),(2,10),(1,8)] (m2 mBatch2) s7
lemma s16 : SubRefuteFromNB 47994372096 INP_ALL 5 := prove_submatSRNB (m3 mBatch2) (bc s3 ball_nil) (m4 mBatch2)
lemma s17 : SubRefuteFromNB 108186 INP_ALL 5 := transportAFastNB [(32,35),(29,35),(27,33),(26,32),(23,32),(21,33),(20,35),(16,35),(15,33),(13,32),(10,29),(9,27),(7,26),(4,23),(3,21),(1,20)] (m5 mBatch2) s16
lemma s18 : SubRefuteFromNB 477103872 INP_ALL 5 := transportAFastNB [(32,33),(29,32),(28,35),(27,33),(26,29),(23,33),(22,33),(20,21),(10,32),(9,29),(8,23)] (m6 mBatch2) s16
lemma s19 : SubRefuteFromNB 637689894 INP_ALL 5 := transportAFastNB [(32,33),(29,33),(27,32),(26,27),(25,35),(23,27),(21,32),(20,33),(17,33),(14,32),(13,27),(5,23),(2,21),(1,20)] (m7 mBatch2) s16
lemma s20 : SubRefuteFromNB 52613553216 INP_ALL 4 := prove_submatSRNB (m0 mBatch3) (bc s1 ball_nil) (m1 mBatch3)
lemma s21 : SubRefuteFromNB 15267323904 INP_ALL 4 := transportAFastNB [(33,35),(32,34),(31,33),(30,33),(27,32),(26,33),(25,26),(17,32),(16,33),(15,33),(14,15),(13,27),(12,26),(11,33),(10,15),(6,27)] (m2 mBatch3) s20
lemma s22 : SubRefuteFromNB 1022365440 INP_ALL 7 := prove_submatSRNB (m3 mBatch3) (bc s18 ball_nil) o22
lemma s23 : SubRefuteFromNB 1006636860 INP_ALL 7 := transportAFastNB [(5,23),(4,22),(3,21),(2,20)] (m4 mBatch3) s22
lemma s24 : SubRefuteFromNB 65431146240 INP_ALL 6 := prove_submatSRNB (m5 mBatch3) (bc s13 ball_nil) (m6 mBatch3)
lemma s25 : SubRefuteFromNB 65446871040 INP_ALL 6 := prove_submatSRNB (m7 mBatch3) (bc s16 ball_nil) o25
lemma s26 : SubRefuteFromNB 27917395610 INP_ALL 6 := transportAFastNB [(34,35),(33,34),(31,35),(29,32),(28,34),(27,32),(26,33),(23,26),(22,33),(21,29),(20,21),(16,32),(15,29),(13,28),(10,27),(9,26),(7,23),(4,22),(3,21),(1,20)] (m0 mBatch4) s25
lemma s27 : SubRefuteFromNB 65446874880 INP_ALL 8 := prove_submatSRNB (m1 mBatch4) (bc s22 (bc s24 ball_nil)) o27
lemma s28 : SubRefuteFromNB 49085156160 INP_ALL 8 := transportAFastNB [(30,34),(24,28),(18,22),(6,10)] (m2 mBatch4) s27
lemma s29 : SubRefuteFromNB 65431146300 INP_ALL 8 := transportAFastNB [(5,23),(4,22),(3,21),(2,20)] (m3 mBatch4) s27
lemma s30 : SubRefuteFromNB 6922240 (iA 4091) 4 := prove_submatSRNB (m4 mBatch4) ball_nil (m5 mBatch4)
lemma s31 : SubRefuteFromNB 19332145152 (iA 4091) 4 := prove_submatSRNB (m6 mBatch4) ball_nil (m7 mBatch4)
lemma s32 : SubRefuteFromNB 30534647808 (iA 4091) 5 := prove_submatSRNB (m0 mBatch5) (bc (sF 4091 s4) ball_nil) (m1 mBatch5)
lemma s33 : SubRefuteFromNB 30541987840 (iA 4091) 7 := prove_submatSRNB (m2 mBatch5) (bc s32 ball_nil) o33
lemma s34 : SubRefuteFromNB 6922240 (iA 3967) 4 := prove_submatSRNB (m3 mBatch5) ball_nil (m4 mBatch5)
lemma s35 : SubRefuteFromNB 32715694080 (iA 3967) 6 := prove_submatSRNB (m5 mBatch5) (bc (sF 3967 s21) ball_nil) o35
lemma s36 : SubRefuteFromNB 1820 (iA 4094) 4 := transportAFastNB [(21,22),(19,22),(15,16),(13,16),(10,22),(9,21),(8,19),(4,16),(3,15),(2,13)] (m6 mBatch5) s30
lemma s37 : SubRefuteFromNB 203840 (iA 4093) 4 := transportAFastNB [(21,22),(19,22),(17,22),(16,19),(13,19),(12,21),(11,19),(10,15),(6,13)] (m7 mBatch5) s30
lemma s38 : SubRefuteFromNB 553785408 (iA 4093) 4 := prove_submatSRNB (m0 mBatch6) ball_nil (m1 mBatch6)
lemma s39 : SubRefuteFromNB 402654744 (iA 4093) 4 := transportAFastNB [(28,29),(27,28),(24,28),(11,12),(10,17),(9,12),(6,10),(4,11),(3,6)] (m2 mBatch6) s38
lemma s40 : SubRefuteFromNB 822287424 (iA 4093) 6 := prove_submatSRNB (m3 mBatch6) (bc s37 ball_nil) (m4 mBatch6)
lemma s41 : SubRefuteFromNB 104025 (iA 4093) 6 := transportAFastNB [(24,28),(17,29),(15,29),(11,28),(9,28),(4,24),(3,17),(0,11)] (m5 mBatch6) s40
lemma s42 : SubRefuteFromNB 218104653 (iA 4093) 6 := transportAFastNB [(27,29),(26,28),(16,17),(12,16),(11,17),(10,16),(9,17),(8,16),(3,12),(2,11),(0,10)] (m6 mBatch6) s40
lemma s43 : SubRefuteFromNB 419534400 (iA 4093) 6 := transportAFastNB [(27,29),(15,17),(9,11)] (m7 mBatch6) s40
lemma s44 : SubRefuteFromNB 469763868 (iA 4093) 6 := transportAFastNB [(27,29),(26,28),(24,28),(11,17),(10,16),(9,17),(8,16),(6,10),(4,12),(3,11),(2,6)] (m0 mBatch7) s40
lemma s45 : SubRefuteFromNB 620910912 (iA 4093) 6 := transportAFastNB [(26,28),(14,16),(8,10)] (m1 mBatch7) s40
lemma s46 : SubRefuteFromNB 939527736 (iA 4093) 6 := prove_submatSRNB (m2 mBatch7) (bc s39 ball_nil) (m3 mBatch7)
lemma s47 : SubRefuteFromNB 170601 (iA 4093) 6 := transportAFastNB [(27,28),(17,29),(15,28),(12,27),(6,10),(0,4)] (m4 mBatch7) s46
lemma s48 : SubRefuteFromNB 687868521 (iA 4093) 6 := transportAFastNB [(24,28),(6,10),(0,4)] (m5 mBatch7) s46
lemma s49 : SubRefuteFromNB 120669 (iA 4093) 7 := prove_submatSRNB (m6 mBatch7) (bc s41 ball_nil) (m7 mBatch7)
lemma s50 : SubRefuteFromNB 187245 (iA 4093) 7 := prove_submatSRNB (m0 mBatch8) (bc s47 ball_nil) (m1 mBatch8)
lemma s51 : SubRefuteFromNB 237177 (iA 4093) 7 := prove_submatSRNB (m2 mBatch8) (bc s41 ball_nil) (m3 mBatch8)
lemma s52 : SubRefuteFromNB 956538432 (iA 4093) 7 := prove_submatSRNB (m4 mBatch8) (bc s43 ball_nil) (m5 mBatch8)
lemma s53 : SubRefuteFromNB 956305017 (iA 4093) 7 := prove_submatSRNB (m6 mBatch8) (bc s48 ball_nil) o53
lemma s54 : SubRefuteFromNB 486659933 (iA 4093) 9 := prove_submatSRNB (m7 mBatch8) (bc s49 (bc s42 (bc s43 (bc s44 ball_nil)))) (m0 mBatch9)
lemma s55 : SubRefuteFromNB 956538489 (iA 4093) 9 := prove_submatSRNB (m1 mBatch9) (bc s51 (bc s53 (bc s52 (bc s41 (bc s48 ball_nil))))) (m2 mBatch9)
lemma s56 : SubRefuteFromNB 233016 (iA 4091) 5 := transportAFastNB [(32,34),(28,33),(27,32),(26,28),(17,34),(16,17),(15,16),(14,15),(11,33),(10,32),(9,28),(5,27),(4,26),(3,14)] (m3 mBatch9) s32
lemma s57 : SubRefuteFromNB 153920 (iA 4091) 4 := transportAFastNB [(17,22),(16,17),(15,21),(14,21),(13,19),(12,19),(11,16),(8,15),(6,13)] (m4 mBatch9) s30
lemma s58 : SubRefuteFromNB 889412928 (iA 4091) 6 := prove_submatSRNB (m5 mBatch9) (bc s57 ball_nil) (m6 mBatch9)
lemma s59 : SubRefuteFromNB 939757112 (iA 4091) 7 := prove_submatSRNB (m7 mBatch9) (bc s56 ball_nil) o59
lemma s60 : SubRefuteFromNB 872631604 (iA 4091) 7 := transportAFastNB [(26,27),(16,17),(14,15),(11,28),(10,29),(9,26),(8,9),(4,5),(2,3)] (m0 mBatch10) s59
lemma s61 : SubRefuteFromNB 187245 (iA 3839) 7 := transportAFastNB [(27,29),(17,27),(16,27),(15,29),(14,29),(12,28),(10,16),(9,12),(8,27),(6,16),(4,11),(3,17),(2,10),(0,4)] (m1 mBatch10) s59
lemma s62 : SubRefuteFromNB 218157901 (iA 3839) 6 := transportAFastNB [(27,29),(26,28),(16,17),(15,28),(14,17),(12,26),(11,17),(10,15),(9,17),(8,16),(6,27),(3,16),(2,11),(0,10)] (m2 mBatch10) s58
lemma s63 : SubRefuteFromNB 738380588 (iA 3839) 7 := transportAFastNB [(26,27),(17,27),(16,29),(15,27),(14,15),(12,26),(10,17),(9,26),(8,14),(6,8),(5,11),(4,5),(3,29),(2,17),(0,11)] (m3 mBatch10) s49
lemma s64 : SubRefuteFromNB 738200364 (iA 3839) 6 := transportAFastNB [(27,28),(24,26),(17,27),(12,17),(11,26),(10,16),(9,17),(8,16),(6,8),(5,12),(3,10),(2,6)] (m4 mBatch10) s40
lemma s65 : SubRefuteFromNB 604127268 (iA 3839) 4 := transportAFastNB [(26,29),(22,26),(21,29),(19,29),(17,19),(16,26),(15,16),(14,16),(13,26),(5,15),(2,13)] (m5 mBatch10) s30
lemma s66 : SubRefuteFromNB 201376512 (iA 3839) 4 := transportAFastNB [(26,27),(22,26),(21,27),(19,27),(16,26),(15,19),(14,19),(13,26),(9,16),(8,13)] (m6 mBatch10) s30
lemma s67 : SubRefuteFromNB 755161965 (iA 3839) 9 := prove_submatSRNB (m7 mBatch10) (bc s63 (bc s64 (bc s61 (bc s65 (bc s66 (bc s62 ball_nil)))))) o67
lemma s68 : SubRefuteFromNB 486659933 (iA 3583) 9 := transportAFastNB [(12,26),(8,15),(6,27),(3,10),(2,16),(0,28)] (m0 mBatch11) s54
lemma s69 : SubRefuteFromNB 620910949 (iA 2047) 7 := transportAFastNB [(24,29),(17,29),(16,24),(15,26),(14,24),(12,26),(11,24),(10,17),(9,11),(8,12),(6,29),(5,24),(4,12),(3,6),(2,3),(0,24)] (m1 mBatch11) s51
lemma s70 : SubRefuteFromNB 872631604 (iA 2047) 7 := transportAFastNB [(26,28),(17,29),(16,29),(15,17),(12,26),(11,28),(9,11),(8,17),(6,29),(5,28),(4,28),(3,10),(2,16),(0,28)] (m2 mBatch11) s50
lemma s71 : SubRefuteFromNB 620759397 (iA 2047) 6 := transportAFastNB [(27,29),(26,28),(24,27),(10,29),(9,11),(8,10),(6,9),(5,6),(4,24),(3,6),(2,4),(0,3)] (m3 mBatch11) s46
lemma s72 : SubRefuteFromNB 822287424 (iA 2047) 6 := transportAFastNB [(12,28),(10,17),(6,29)] (m4 mBatch11) s40
lemma s73 : SubRefuteFromNB 822287473 (iA 2047) 7 := prove_submatSRNB (m5 mBatch11) (bc s72 ball_nil) (m6 mBatch11)
lemma s74 : SubRefuteFromNB 889412981 (iA 2047) 9 := prove_submatSRNB (m7 mBatch11) (bc s69 (bc s73 (bc s70 (bc s71 ball_nil)))) o74
lemma s75 : SubRefuteFromNB 95703 (iA 4094) 7 := transportAFastNB [(16,17),(13,15),(11,13),(10,11),(9,12),(8,14),(7,9),(6,16),(5,12),(4,5),(3,16),(2,14),(1,3),(0,13)] (m0 mBatch12) s50
lemma s76 : SubRefuteFromNB 234939278 (iA 4094) 7 := transportAFastNB [(33,34),(32,34),(28,34),(25,34),(22,33),(15,21),(14,20),(13,33),(9,32),(8,28),(7,22),(3,21),(2,20),(1,16)] (m1 mBatch12) s33
lemma s77 : SubRefuteFromNB 79059 (iA 4094) 6 := transportAFastNB [(28,29),(16,29),(13,28),(12,27),(11,16),(10,12),(9,13),(7,11),(6,9),(5,12),(4,13),(3,16),(1,5),(0,3)] (m2 mBatch12) s46
lemma s78 : SubRefuteFromNB 108186 (iA 4094) 6 := transportAFastNB [(28,29),(24,29),(17,29),(16,29),(15,29),(13,28),(12,13),(11,12),(10,11),(9,24),(7,17),(4,12),(3,11),(1,6)] (m3 mBatch12) s40
lemma s79 : SubRefuteFromNB 1430 (iA 4094) 4 := transportAFastNB [(19,22),(13,16),(10,22),(8,21),(7,19),(4,16),(2,15),(1,13)] (m4 mBatch12) s30
lemma s80 : SubRefuteFromNB 90134 (iA 4094) 4 := transportAFastNB [(21,22),(16,19),(15,19),(14,22),(13,21),(4,21),(2,19),(1,15)] (m5 mBatch12) s30
lemma s81 : SubRefuteFromNB 301991058 (iA 4094) 4 := transportAFastNB [(31,34),(28,34),(25,31),(19,22),(13,16),(10,22),(7,19),(4,16),(1,13)] (m6 mBatch12) s31
lemma s82 : SubRefuteFromNB 503441310 (iA 4094) 9 := prove_submatSRNB (m7 mBatch12) (bc s78 (bc s76 (bc s79 (bc s36 (bc s80 ball_nil))))) o82
lemma s83 : SubRefuteFromNB 251720655 (iA 4093) 9 := transportAFastNB [(27,29),(26,28),(25,28),(15,17),(14,16),(13,16),(12,26),(10,15),(9,11),(8,10),(7,10),(6,27),(5,7),(4,13),(3,5),(2,4),(1,4),(0,25)] (m0 mBatch13) s74
lemma s84 : SubRefuteFromNB 455 (iA 4093) 4 := transportAFastNB [(21,22),(19,22),(16,19),(15,22),(13,21),(8,22),(7,21),(6,19),(2,16),(1,15),(0,13)] (m1 mBatch13) s30
lemma s85 : SubRefuteFromNB 1430 (iA 4093) 4 := transportAFastNB [(16,22),(15,21),(13,19),(10,22),(8,21),(7,19),(4,16),(2,15),(1,13)] (m2 mBatch13) s30
lemma s86 : SubRefuteFromNB 106522 (iA 4091) 4 := transportAFastNB [(4,22),(3,21),(1,19)] (m3 mBatch13) s30
lemma s87 : SubRefuteFromNB 224694 (iA 4094) 7 := transportAFastNB [(15,16),(12,13),(9,10),(6,7),(5,11),(4,10),(3,10),(2,8),(1,7),(0,7)] (m4 mBatch13) s50
lemma s88 : SubRefuteFromNB 208050 (iA 4094) 6 := transportAFastNB [(27,28),(17,29),(16,28),(13,27),(7,9),(5,11),(4,7),(3,10),(1,3)] (m5 mBatch13) s46
lemma s89 : SubRefuteFromNB 839065650 (iA 4094) 6 := transportAFastNB [(25,27),(17,25),(16,29),(13,28),(11,25),(10,29),(9,28),(5,28),(4,25),(3,29),(1,3)] (m6 mBatch13) s46
lemma s90 : SubRefuteFromNB 838864050 (iA 4094) 5 := prove_submatSRNB (m7 mBatch13) (bc s81 ball_nil) (m0 mBatch14)
lemma s91 : SubRefuteFromNB 145635 (iA 4094) 5 := transportAFastNB [(25,28),(17,29),(13,28),(12,25),(6,10),(0,4)] (m1 mBatch14) s90
lemma s92 : SubRefuteFromNB 212211 (iA 4094) 8 := prove_submatSRNB (m2 mBatch14) (bc s77 (bc s88 (bc s91 ball_nil))) o92
lemma s93 : SubRefuteFromNB 839068850 (iA 4094) 8 := prove_submatSRNB (m3 mBatch14) (bc s88 (bc s89 ball_nil)) o93
lemma s94 : SubRefuteFromNB 228855 (iA 4094) 9 := prove_submatSRNB (m4 mBatch14) (bc s92 (bc s75 (bc s87 ball_nil))) o94
lemma s95 : SubRefuteFromNB 654473664 (iA 4093) 7 := transportAFastNB [(26,28),(17,25),(16,17),(14,17),(13,25),(12,26),(10,17),(8,13),(7,25),(6,29),(5,7),(4,13),(0,25)] (m5 mBatch14) s73
lemma s96 : SubRefuteFromNB 145635 (iA 4093) 5 := transportAFastNB [(17,29),(13,28),(12,25),(6,10),(5,11),(4,7),(1,6),(0,4)] (m6 mBatch14) s90
lemma s97 : SubRefuteFromNB 654473703 (iA 4093) 9 := prove_submatSRNB (m7 mBatch14) (bc s95 (bc s45 (bc s84 (bc s96 (bc (sF 4093 s9) ball_nil))))) o97
lemma s98 : SubRefuteFromNB 839068850 (iA 4091) 7 := prove_submatSRNB (m0 mBatch15) (bc (sF 4091 s8) ball_nil) (m1 mBatch15)
lemma s99 : SubRefuteFromNB 654313959 (iA 4079) 8 := transportAFastNB [(17,29),(16,26),(13,25),(12,24),(11,25),(10,26),(8,10),(7,24),(6,29),(5,24),(4,26),(2,4),(1,29),(0,25)] (m2 mBatch15) s92
lemma s100 : SubRefuteFromNB 905973174 (iA 4079) 8 := transportAFastNB [(28,29),(25,28),(17,25),(16,29),(13,26),(12,28),(11,26),(10,25),(8,29),(7,28),(6,29),(5,28),(4,26),(2,25),(1,29),(0,25)] (m3 mBatch15) s92
lemma s101 : SubRefuteFromNB 906194358 (iA 4079) 9 := prove_submatSRNB (m4 mBatch15) (bc s100 ball_nil) (m5 mBatch15)
lemma s102 : SubRefuteFromNB 906194358 (iA 3967) 9 := transportAFastNB [(13,26),(8,16),(7,28),(4,11),(2,17),(1,29)] (m6 mBatch15) s101
lemma s103 : SubRefuteFromNB 973319866 (iA 4094) 9 := prove_submatSRNB (m7 mBatch15) (bc s93 (bc s78 ball_nil)) o103
lemma s104 : SubRefuteFromNB 906194358 (iA 4094) 9 := transportAFastNB [(26,27),(16,17),(14,15),(11,28),(10,29),(9,26),(8,9),(7,25),(4,5),(2,3)] (m0 mBatch16) s103
lemma s105 : SubRefuteFromNB 973082298 (iA 4093) 8 := transportAFastNB [(27,28),(17,29),(16,27),(13,28),(12,25),(9,10),(7,9),(6,10),(5,11),(4,9),(3,7),(1,10),(0,7)] (m1 mBatch16) s92
lemma s106 : SubRefuteFromNB 1040191422 (iA 4093) 9 := prove_submatSRNB (m2 mBatch16) (bc s105 (bc s44 (bc s85 ball_nil))) o106
lemma s107 : SubRefuteFromNB 172074 (iA 4091) 4 := transportAFastNB [(21,22),(19,22),(17,22),(16,17),(5,21),(3,19),(1,16)] (m3 mBatch16) s30
lemma s108 : SubRefuteFromNB 1040191422 (iA 4079) 9 := transportAFastNB [(11,28),(10,29),(9,26),(8,27),(7,25),(4,5),(2,3)] (m4 mBatch16) s106
lemma s109 : SubRefuteFromNB 771943342 (iA 3839) 9 := transportAFastNB [(28,29),(25,29),(17,27),(16,27),(14,15),(13,26),(11,29),(10,29),(9,26),(8,17),(7,11),(5,26),(4,26),(3,14),(2,14),(1,8)] (m5 mBatch16) s82
lemma s110 : SubRefuteFromNB 503441310 (iA 3583) 9 := transportAFastNB [(13,26),(8,16),(7,28),(4,9),(2,15),(1,27)] (m6 mBatch16) s82
lemma s111 : SubRefuteFromNB 973319866 (iA 3071) 9 := transportAFastNB [(17,27),(11,25),(9,13),(5,28),(3,16),(1,10)] (m7 mBatch16) s103
lemma s112 : SubRefuteFromNB 906194358 (iA 2047) 9 := transportAFastNB [(26,27),(25,28),(17,26),(16,17),(14,15),(13,26),(11,25),(10,29),(9,13),(8,9),(7,25),(5,11),(4,5),(3,17),(2,3),(1,29)] (m0 mBatch17) s103
lemma tS113_0 : RootFreeNB 1040445374 (iA 4094) 10 [] := prove_rootFreeSRNB (m1 mBatch17) (bc s82 (bc s93 ball_nil)) (m2 mBatch17)
lemma tS113_1 : RootFreeNB 1040445374 (iA 4093) 10 [63] := prove_rootFreeSRNB (m3 mBatch17) (bc s106 ball_nil) (m4 mBatch17)
lemma tS113_2 : RootFreeNB 1040445374 (iA 4079) 10 [4032,63] := prove_rootFreeSRNB (m5 mBatch17) (bc s108 ball_nil) (m6 mBatch17)
lemma tS113_3 : RootFreeNB 1040445374 (iA 3967) 10 [1056964608,4032,63] := prove_rootFreeSRNB (m7 mBatch17) (bc s102 ball_nil) (m0 mBatch18)
lemma tS113_4 : RootFreeNB 1040445374 (iA 3839) 10 [2181570690,1056964608,4032,63] := prove_rootFreeSRNB (m1 mBatch18) (bc s109 ball_nil) (m2 mBatch18)
lemma tS113_5 : RootFreeNB 1040445374 (iA 3583) 10 [4363141380,2181570690,1056964608,4032,63] := prove_rootFreeSRNB (m3 mBatch18) (bc s110 ball_nil) (m4 mBatch18)
lemma tS113_6 : RootFreeNB 1040445374 (iA 3071) 10 [8726282760,4363141380,2181570690,1056964608,4032,63] := prove_rootFreeSRNB (m5 mBatch18) (bc s111 ball_nil) (m6 mBatch18)
lemma tS113_7 : RootFreeNB 1040445374 (iA 2047) 10 [17452565520,8726282760,4363141380,2181570690,1056964608,4032,63] := prove_rootFreeSRNB (m7 mBatch18) (bc s112 ball_nil) (m0 mBatch19)
lemma tS113_8 : RootFreeNB 1040445374 (iA 4091) 10 [34905131040,17452565520,8726282760,4363141380,2181570690,1056964608,4032,63] := prove_rootFreeSRNB (m1 mBatch19) (bc s98 (bc s60 (bc s107 (bc s86 ball_nil)))) oS113_8
lemma tS113_9 : RootFreeNB 1040445374 INP_ALL 10 [258048,34905131040,17452565520,8726282760,4363141380,2181570690,1056964608,4032,63] := prove_rootFreeSRNB (m2 mBatch19) (bc s23 (bc s17 (bc s19 (bc s8 (bc s10 (bc s11 (bc s12 ball_nil))))))) oS113_9
lemma tS113_10 : RootFreeNB 1040445374 INP_ALL 10 [34905131040,17452565520,8726282760,4363141380,2181570690,1056964608,4032,63] := rootFreeNB_split 258048 (m3 mBatch19) tS113_8 tS113_9
lemma tS113_11 : RootFreeNB 1040445374 INP_ALL 10 [17452565520,8726282760,4363141380,2181570690,1056964608,4032,63] := rootFreeNB_split 34905131040 (m4 mBatch19) tS113_7 tS113_10
lemma tS113_12 : RootFreeNB 1040445374 INP_ALL 10 [8726282760,4363141380,2181570690,1056964608,4032,63] := rootFreeNB_split 17452565520 (m5 mBatch19) tS113_6 tS113_11
lemma tS113_13 : RootFreeNB 1040445374 INP_ALL 10 [4363141380,2181570690,1056964608,4032,63] := rootFreeNB_split 8726282760 (m6 mBatch19) tS113_5 tS113_12
lemma tS113_14 : RootFreeNB 1040445374 INP_ALL 10 [2181570690,1056964608,4032,63] := rootFreeNB_split 4363141380 (m7 mBatch19) tS113_4 tS113_13
lemma tS113_15 : RootFreeNB 1040445374 INP_ALL 10 [1056964608,4032,63] := rootFreeNB_split 2181570690 (m0 mBatch20) tS113_3 tS113_14
lemma tS113_16 : RootFreeNB 1040445374 INP_ALL 10 [4032,63] := rootFreeNB_split 1056964608 (m1 mBatch20) tS113_2 tS113_15
lemma tS113_17 : RootFreeNB 1040445374 INP_ALL 10 [63] := rootFreeNB_split 4032 (m2 mBatch20) tS113_1 tS113_16
lemma tS113_18 : RootFreeNB 1040445374 INP_ALL 10 [] := rootFreeNB_split 63 (m3 mBatch20) tS113_0 tS113_17
lemma s113 : SubRefuteFromNB 1040445374 INP_ALL 10 := subRefuteFromNB_of_rootFreeNB tS113_18
lemma s114 : SubRefuteFromNB 178923 (iA 4031) 8 := transportAFastNB [(17,29),(15,29),(13,25),(12,28),(11,13),(10,16),(9,25),(6,16),(5,12),(3,10),(1,6),(0,4)] (m4 mBatch20) s93
lemma s115 : SubRefuteFromNB 28360417280 (iA 4063) 6 := transportAFastNB [(32,33),(31,34),(28,31),(27,33),(26,33),(25,31),(22,32),(21,26),(19,21),(16,27),(15,21),(14,15),(13,33)] (m5 mBatch20) s35
lemma s116 : SubRefuteFromNB 13086228492 (iA 4063) 4 := transportAFastNB [(32,33),(27,32),(26,27),(22,26),(21,33),(19,32),(16,27),(13,33),(3,15),(2,13)] (m6 mBatch20) s34
lemma s117 : SubRefuteFromNB 13086277632 (iA 4063) 4 := transportAFastNB [(32,33),(27,32),(26,27),(22,26),(21,33),(19,32),(16,27),(14,33),(13,33)] (m7 mBatch20) s34
lemma s118 : SubRefuteFromNB 32723558400 (iA 4063) 8 := prove_submatSRNB (m0 mBatch21) (bc s115 (bc s117 ball_nil)) o118
lemma s119 : SubRefuteFromNB 32715694110 (iA 4063) 8 := transportAFastNB [(4,22),(3,21),(2,20),(1,19)] (m1 mBatch21) s118
lemma s120 : SubRefuteFromNB 839065650 (iA 3935) 6 := transportAFastNB [(25,27),(17,25),(11,25),(10,16),(9,13),(5,28),(3,16),(1,3)] (m2 mBatch21) s46
lemma s121 : SubRefuteFromNB 108186 (iA 3039) 6 := transportAFastNB [(17,24),(16,29),(15,29),(13,28),(12,24),(11,12),(10,16),(9,24),(7,17),(6,10),(4,12),(3,11),(1,6)] (m3 mBatch21) s40
lemma s122 : SubRefuteFromNB 58888249398 (iA 3935) 8 := prove_submatSRNB (m4 mBatch21) (bc (sF 3935 s15) ball_nil) (m5 mBatch21)
lemma s123 : SubRefuteFromNB 63250341946 (iA 3935) 8 := prove_submatSRNB (m6 mBatch21) (bc s120 ball_nil) (m7 mBatch21)
lemma s124 : SubRefuteFromNB 67612434494 (iA 3935) 10 := prove_submatSRNB (m0 mBatch22) (bc (subRefuteFromNB_mono (m1 mBatch22) s119) (bc s122 (bc s123 (bc (sF 3935 s15) ball_nil)))) o124
lemma s125 : SubRefuteFromNB 55834578176 (iA 3807) 3 := prove_submatSRNB (m2 mBatch22) ball_nil (m3 mBatch22)
lemma s126 : SubRefuteFromNB 40802189350 (iA 3807) 3 := transportAFastNB [(31,34),(8,10),(5,11),(2,10),(1,8)] (m4 mBatch22) s125
lemma s127 : SubRefuteFromNB 56706990080 (iA 3807) 4 := prove_submatSRNB (m5 mBatch22) ball_nil (m6 mBatch22)
lemma s128 : SubRefuteFromNB 47982837760 (iA 3807) 4 := prove_submatSRNB (m7 mBatch22) ball_nil (m0 mBatch23)
lemma s129 : SubRefuteFromNB 40802344998 (iA 3807) 5 := prove_submatSRNB (m1 mBatch23) (bc s126 ball_nil) (m2 mBatch23)
lemma s130 : SubRefuteFromNB 47982837804 (iA 3807) 6 := prove_submatSRNB (m3 mBatch23) (bc s128 ball_nil) (m4 mBatch23)
lemma s131 : SubRefuteFromNB 49392312366 (iA 3807) 7 := prove_submatSRNB (m5 mBatch23) (bc s129 ball_nil) (m6 mBatch23)
lemma s132 : SubRefuteFromNB 50163875886 (iA 3807) 8 := prove_submatSRNB (m7 mBatch23) (bc s130 ball_nil) o132
lemma s133 : SubRefuteFromNB 30534533120 (iA 3551) 4 := prove_submatSRNB (m0 mBatch24) ball_nil (m1 mBatch24)
lemma s134 : SubRefuteFromNB 45801799722 (iA 3551) 5 := prove_submatSRNB (m2 mBatch24) (bc (sF 3551 s2) ball_nil) (m3 mBatch24)
lemma s135 : SubRefuteFromNB 27917393946 (iA 3551) 5 := transportAFastNB [(34,35),(16,29),(15,27),(13,25),(4,5)] (m4 mBatch24) s134
lemma s136 : SubRefuteFromNB 30534534912 (iA 3551) 6 := prove_submatSRNB (m5 mBatch24) (bc s133 ball_nil) (m6 mBatch24)
lemma s137 : SubRefuteFromNB 27917395610 (iA 3551) 7 := prove_submatSRNB (m7 mBatch24) (bc s135 ball_nil) (m0 mBatch25)
lemma s138 : SubRefuteFromNB 28353601562 (iA 3551) 7 := prove_submatSRNB (m1 mBatch25) (bc s135 ball_nil) (m2 mBatch25)
lemma s139 : SubRefuteFromNB 32715694110 (iA 3551) 9 := prove_submatSRNB (m3 mBatch25) (bc s138 (bc s133 (bc (subRefuteFromNB_mono (m4 mBatch25) s116) (bc s135 ball_nil)))) o139
lemma s140 : SubRefuteFromNB 32715573150 (iA 3039) 8 := transportAFastNB [(33,35),(31,34),(27,29),(25,28),(16,17),(10,17),(9,16),(8,14),(7,13),(5,9),(4,7),(3,5),(2,8),(1,10)] (m5 mBatch25) s122
lemma s141 : SubRefuteFromNB 27917395610 (iA 3039) 7 := prove_submatSRNB (m6 mBatch25) (bc s121 ball_nil) (m7 mBatch25)
lemma s142 : SubRefuteFromNB 58888252800 (iA 3039) 8 := prove_submatSRNB (m0 mBatch26) (bc (sF 3039 s7) ball_nil) o142
lemma s143 : SubRefuteFromNB 32715696000 (iA 3039) 8 := transportAFastNB [(33,35),(27,29),(15,17),(9,11)] (m1 mBatch26) s142
lemma s144 : SubRefuteFromNB 32715696030 (iA 3039) 10 := prove_submatSRNB (m2 mBatch26) (bc s141 (bc s140 (bc (subRefuteFromNB_mono (m3 mBatch26) s119) (bc s143 (bc (sF 3039 s13) ball_nil))))) o144
lemma s145 : SubRefuteFromNB 41439723558 (iA 2015) 6 := transportAFastNB [(34,35),(33,35),(31,33),(28,29),(27,29),(25,27),(9,10),(8,9),(5,10),(2,9),(1,8)] (m4 mBatch26) s136
lemma s146 : SubRefuteFromNB 56706993408 (iA 2015) 6 := transportAFastNB [(33,35),(27,29),(9,11)] (m5 mBatch26) s136
lemma s147 : SubRefuteFromNB 58888031670 (iA 2015) 9 := prove_submatSRNB (m6 mBatch26) (bc s145 (bc s146 ball_nil)) o147
lemma tS148_0 : RootFreeNB 67612438462 (iA 3935) 11 [] := prove_rootFreeSRNB (m7 mBatch26) (bc s124 ball_nil) (m0 mBatch27)
lemma tS148_1 : RootFreeNB 67612438462 (iA 3807) 11 [2181570690] := prove_rootFreeSRNB (m1 mBatch27) (bc s132 ball_nil) (m2 mBatch27)
lemma tS148_2 : RootFreeNB 67612438462 (iA 3551) 11 [4363141380,2181570690] := prove_rootFreeSRNB (m3 mBatch27) (bc s139 ball_nil) (m4 mBatch27)
lemma tS148_3 : RootFreeNB 67612438462 (iA 3039) 11 [8726282760,4363141380,2181570690] := prove_rootFreeSRNB (m5 mBatch27) (bc s144 ball_nil) (m6 mBatch27)
lemma tS148_4 : RootFreeNB 67612438462 (iA 2015) 11 [17452565520,8726282760,4363141380,2181570690] := prove_rootFreeSRNB (m7 mBatch27) (bc s147 ball_nil) (m0 mBatch28)
lemma tS148_5 : RootFreeNB 67612438462 (iA 4061) 11 [34905131040,17452565520,8726282760,4363141380,2181570690] := prove_rootFreeSRNB (m1 mBatch28) ball_nil (m2 mBatch28)
lemma tS148_6 : RootFreeNB 67612438462 (iA 4059) 11 [4032,34905131040,17452565520,8726282760,4363141380,2181570690] := prove_rootFreeSRNB (m3 mBatch28) ball_nil (m4 mBatch28)
lemma tS148_7 : RootFreeNB 67612438462 (iA 4062) 11 [258048,4032,34905131040,17452565520,8726282760,4363141380,2181570690] := prove_rootFreeSRNB (m5 mBatch28) ball_nil (m6 mBatch28)
lemma tS148_8 : RootFreeNB 67612438462 (iA 4047) 11 [63,258048,4032,34905131040,17452565520,8726282760,4363141380,2181570690] := prove_rootFreeSRNB (m7 mBatch28) ball_nil (m0 mBatch29)
lemma tS148_9 : RootFreeNB 67612438462 (iA 4063) 11 [1056964608,63,258048,4032,34905131040,17452565520,8726282760,4363141380,2181570690] := prove_rootFreeSRNB (m1 mBatch29) (bc (sF 4063 s29) (bc s119 (bc (sF 4063 s26) (bc s117 ball_nil)))) oS148_9
lemma tS148_10 : RootFreeNB 67612438462 (iA 4063) 11 [63,258048,4032,34905131040,17452565520,8726282760,4363141380,2181570690] := rootFreeNB_split 1056964608 (m3 mBatch29) tS148_8 tS148_9
lemma tS148_11 : RootFreeNB 67612438462 (iA 4063) 11 [258048,4032,34905131040,17452565520,8726282760,4363141380,2181570690] := rootFreeNB_split 63 (m4 mBatch29) tS148_7 tS148_10
lemma tS148_12 : RootFreeNB 67612438462 (iA 4063) 11 [4032,34905131040,17452565520,8726282760,4363141380,2181570690] := rootFreeNB_split 258048 (m5 mBatch29) tS148_6 tS148_11
lemma tS148_13 : RootFreeNB 67612438462 (iA 4063) 11 [34905131040,17452565520,8726282760,4363141380,2181570690] := rootFreeNB_split 4032 (m6 mBatch29) tS148_5 tS148_12
lemma tS148_14 : RootFreeNB 67612438462 (iA 4063) 11 [17452565520,8726282760,4363141380,2181570690] := rootFreeNB_split 34905131040 (m7 mBatch29) tS148_4 tS148_13
lemma tS148_15 : RootFreeNB 67612438462 (iA 4063) 11 [8726282760,4363141380,2181570690] := rootFreeNB_split 17452565520 (m0 mBatch30) tS148_3 tS148_14
lemma tS148_16 : RootFreeNB 67612438462 (iA 4063) 11 [4363141380,2181570690] := rootFreeNB_split 8726282760 (m1 mBatch30) tS148_2 tS148_15
lemma tS148_17 : RootFreeNB 67612438462 (iA 4063) 11 [2181570690] := rootFreeNB_split 4363141380 (m2 mBatch30) tS148_1 tS148_16
lemma tS148_18 : RootFreeNB 67612438462 (iA 4063) 11 [] := rootFreeNB_split 2181570690 (m3 mBatch30) tS148_0 tS148_17
lemma s148 : SubRefuteFromNB 67612438462 (iA 4063) 11 := subRefuteFromNB_of_rootFreeNB tS148_18
lemma s149 : SubRefuteFromNB 14646720 (iA 4087) 9 := transportAFastNB [(5,23),(4,22),(2,20),(1,19),(0,18)] (m4 mBatch30) s94
lemma s150 : SubRefuteFromNB 15179328 (iA 3575) 8 := transportAFastNB [(31,35),(23,35),(22,33),(21,32),(18,31),(17,29),(16,27),(15,26),(12,25),(11,12),(10,16),(9,15),(6,17),(5,12),(3,16),(2,15),(1,17)] (m5 mBatch30) s132
lemma s151 : SubRefuteFromNB 16361718720 (iA 3999) 8 := transportAFastNB [(33,35),(31,34),(30,34),(27,29),(25,28),(24,28),(19,20),(17,21),(16,19),(14,20),(13,18),(7,8),(5,9),(4,7),(2,8),(1,6)] (m6 mBatch30) s122
lemma s152 : SubRefuteFromNB 732695232 (iA 3999) 8 := transportAFastNB [(27,28),(24,27),(23,24),(21,24),(18,24),(17,27),(16,21),(13,18),(11,25),(10,19),(9,18),(5,24),(4,18),(1,6)] (m7 mBatch30) s93
lemma s153 : SubRefuteFromNB 51266718656 (iA 3999) 10 := prove_submatSRNB (m0 mBatch31) (bc s152 (bc s151 (bc (sF 3999 s28) (bc (sF 3999 s14) ball_nil)))) o153
lemma s154 : SubRefuteFromNB 654473703 (iA 4086) 9 := transportAFastNB [(24,25),(12,13),(5,11),(2,8),(1,6),(0,7)] (m1 mBatch31) s97
lemma s155 : SubRefuteFromNB 212211 (iA 4086) 8 := transportAFastNB [] (m2 mBatch31) s92
lemma s156 : SubRefuteFromNB 839068850 (iA 4086) 8 := transportAFastNB [] (m3 mBatch31) s93
lemma s157 : SubRefuteFromNB 79059 (iA 4086) 6 := transportAFastNB [(28,29),(16,29),(13,28),(12,27),(11,16),(10,12),(9,13),(7,11),(6,9),(5,12),(4,13),(3,16),(1,5),(0,3)] (m4 mBatch31) s46
lemma s158 : SubRefuteFromNB 208050 (iA 4086) 6 := transportAFastNB [(27,28),(17,29),(16,28),(13,27),(7,9),(5,11),(4,7),(3,10),(1,3)] (m5 mBatch31) s46
lemma s159 : SubRefuteFromNB 6923904 (iA 4086) 6 := transportAFastNB [(28,29),(22,29),(21,28),(19,24),(16,17),(15,17),(12,13),(11,22),(10,21),(9,11),(7,19),(6,19)] (m6 mBatch31) s40
lemma s160 : SubRefuteFromNB 637689894 (iA 4086) 6 := transportAFastNB [(26,28),(24,25),(14,16),(12,13),(5,11),(2,10),(1,6)] (m7 mBatch31) s40
lemma s161 : SubRefuteFromNB 839065650 (iA 4086) 6 := transportAFastNB [(25,27),(17,25),(16,29),(13,28),(11,25),(10,29),(9,28),(5,28),(4,25),(3,29),(1,3)] (m0 mBatch32) s46
lemma s162 : SubRefuteFromNB 1835456 (iA 4086) 4 := transportAFastNB [(20,22),(19,21),(18,21),(16,19),(15,20),(13,18),(8,16),(7,15),(6,13)] (m1 mBatch32) s30
lemma s163 : SubRefuteFromNB 5768576 (iA 4086) 4 := transportAFastNB [(20,21),(16,19),(15,20),(13,22),(10,16),(8,15),(7,13)] (m2 mBatch32) s30
lemma s164 : SubRefuteFromNB 10117120 (iA 4086) 4 := transportAFastNB [(22,23),(20,21),(17,19),(16,19),(15,20),(14,15),(13,23)] (m3 mBatch32) s30
lemma s165 : SubRefuteFromNB 11182080 (iA 4086) 4 := transportAFastNB [(22,23),(17,19),(16,19),(15,21),(13,23)] (m4 mBatch32) s30
lemma s166 : SubRefuteFromNB 13312000 (iA 3958) 4 := transportAFastNB [(23,35),(22,33),(19,32),(17,29),(16,27),(13,26)] (m5 mBatch32) s128
lemma s167 : SubRefuteFromNB 852172800 (iA 3958) 7 := prove_submatSRNB (m6 mBatch32) (bc s166 ball_nil) (m7 mBatch32)
lemma s168 : SubRefuteFromNB 13315200 (iA 3958) 7 := transportAFastNB [(28,29),(22,23),(16,17),(11,29),(10,28),(7,25)] (m0 mBatch33) s167
lemma s169 : SubRefuteFromNB 839065650 (iA 3062) 6 := transportAFastNB [(33,34),(29,34),(28,33),(27,32),(25,33),(17,32),(16,27),(13,26),(10,29),(9,10),(8,17),(5,10),(4,9),(1,8)] (m1 mBatch33) s136
lemma s170 : SubRefuteFromNB 13110400 (iA 3062) 4 := transportAFastNB [(23,34),(22,33),(19,32),(11,28),(10,27),(7,26)] (m2 mBatch33) s133
lemma s171 : SubRefuteFromNB 851971200 (iA 3062) 7 := prove_submatSRNB (m3 mBatch33) (bc s170 ball_nil) (m4 mBatch33)
lemma s172 : SubRefuteFromNB 838864050 (iA 3062) 7 := transportAFastNB [(5,23),(4,22),(1,19)] (m5 mBatch33) s171
lemma s173 : SubRefuteFromNB 9320640 (iA 4022) 7 := transportAFastNB [(28,29),(22,29),(18,29),(17,28),(13,25),(12,22),(6,10)] (m6 mBatch33) s171
lemma s174 : SubRefuteFromNB 2884288 (iA 4022) 4 := prove_submatSRNB (m7 mBatch33) ball_nil (m0 mBatch34)
lemma s175 : SubRefuteFromNB 2929344 (iA 4022) 6 := prove_submatSRNB (m1 mBatch34) (bc s174 ball_nil) (m2 mBatch34)
lemma s176 : SubRefuteFromNB 5059776 (iA 3958) 7 := transportAFastNB [(25,29),(23,29),(22,29),(18,29),(17,25),(16,17),(13,23),(12,28),(10,25),(7,23),(6,17)] (m3 mBatch34) s167
lemma s177 : SubRefuteFromNB 15179328 (iA 3574) 8 := transportAFastNB [(31,35),(23,35),(22,33),(21,32),(18,31),(17,29),(16,27),(15,26),(12,25),(11,12),(10,16),(9,15),(6,17),(5,12),(3,16),(2,15),(1,17)] (m4 mBatch34) s132
lemma s178 : SubRefuteFromNB 6657600 (iA 3574) 6 := transportAFastNB [(33,35),(32,33),(27,29),(26,29),(22,35),(21,33),(18,32),(16,29),(15,27),(12,26),(10,12),(9,16),(6,15),(5,12),(3,16),(2,15)] (m5 mBatch34) s130
lemma s179 : SubRefuteFromNB 6555200 (iA 3574) 4 := transportAFastNB [(32,33),(26,27),(22,35),(21,33),(18,32),(10,29),(9,27),(6,26)] (m6 mBatch34) s128
lemma s180 : SubRefuteFromNB 10750528 (iA 3574) 4 := transportAFastNB [(34,35),(32,34),(28,29),(26,28),(23,35),(21,34),(18,32),(11,29),(9,28),(6,26)] (m7 mBatch34) s127
lemma s181 : SubRefuteFromNB 14683648 (iA 3574) 4 := transportAFastNB [(34,35),(28,29),(23,35),(22,34),(21,32),(11,29),(10,28),(9,26)] (m0 mBatch35) s127
lemma s182 : SubRefuteFromNB 11451072 (iA 3574) 7 := prove_submatSRNB (m1 mBatch35) (bc s180 ball_nil) (m2 mBatch35)
lemma s183 : SubRefuteFromNB 15445632 (iA 3574) 8 := prove_submatSRNB (m3 mBatch35) (bc (subRefuteFromNB_mono (m4 mBatch35) s159) (bc s181 ball_nil)) o183
lemma s184 : SubRefuteFromNB 79059 (iA 3062) 6 := transportAFastNB [(19,21),(16,21),(12,13),(10,19),(9,13),(7,13),(6,15),(4,18),(1,15),(0,9)] (m5 mBatch35) s175
lemma s185 : SubRefuteFromNB 208050 (iA 3062) 6 := transportAFastNB [(19,21),(17,21),(16,19),(15,17),(13,18),(11,18),(10,15),(9,13),(5,12),(4,9),(1,6)] (m6 mBatch35) s175
lemma s186 : SubRefuteFromNB 6817408 (iA 3062) 4 := transportAFastNB [(18,22),(6,10)] (m7 mBatch35) s174
lemma s187 : SubRefuteFromNB 6923904 (iA 3062) 7 := prove_submatSRNB (m0 mBatch36) (bc s186 ball_nil) (m1 mBatch36)
lemma s188 : SubRefuteFromNB 9320640 (iA 2038) 7 := transportAFastNB [(28,29),(23,29),(22,23),(18,29),(17,28),(13,25),(12,22),(11,12),(10,17),(7,13),(6,10)] (m2 mBatch36) s171
lemma tS189_0 : RootFreeNB 15711936 (iA 3510) 10 [] := prove_rootFreeSRNB (m3 mBatch36) ball_nil (m4 mBatch36)
lemma tS189_1 : RootFreeNB 15711936 (iA 3446) 10 [1090785345] := prove_rootFreeSRNB (m5 mBatch36) ball_nil (m6 mBatch36)
lemma tS189_2 : RootFreeNB 15711936 (iA 3574) 10 [2181570690,1090785345] := prove_rootFreeSRNB (m7 mBatch36) (bc s177 (bc s183 (bc s178 (bc (subRefuteFromNB_mono (m4 mBatch35) s159) (bc s182 (bc s180 (bc (subRefuteFromNB_mono (m4 mBatch35) s165) (bc s179 ball_nil)))))))) oS189_2
lemma tS189_3 : RootFreeNB 15711936 (iA 3574) 10 [1090785345] := rootFreeNB_split 2181570690 (m0 mBatch37) tS189_1 tS189_2
lemma tS189_4 : RootFreeNB 15711936 (iA 3574) 10 [] := rootFreeNB_split 1090785345 (m1 mBatch37) tS189_0 tS189_3
lemma s189 : SubRefuteFromNB 15711936 (iA 3574) 10 := subRefuteFromNB_of_rootFreeNB tS189_4
lemma s190 : SubRefuteFromNB 596379840 (iA 4022) 7 := transportAFastNB [(24,28),(18,22),(6,10)] (m2 mBatch37) s171
lemma s191 : SubRefuteFromNB 822287473 (iA 3062) 7 := transportAFastNB [(29,34),(28,33),(24,31),(16,17),(15,16),(12,13),(11,28),(10,29),(9,28),(7,24),(6,7),(5,10),(4,11),(3,10),(1,6),(0,1)] (m3 mBatch37) s137
lemma s192 : SubRefuteFromNB 596379840 (iA 2038) 7 := transportAFastNB [(24,28),(22,23),(18,22),(11,24),(10,29),(7,25),(6,10)] (m4 mBatch37) s171
lemma s193 : SubRefuteFromNB 14114112 (iA 3830) 7 := transportAFastNB [(23,35),(22,33),(20,32),(18,31),(15,16),(12,13),(5,11),(3,10),(2,8),(1,6)] (m5 mBatch37) s131
lemma s194 : SubRefuteFromNB 14380416 (iA 3830) 8 := prove_submatSRNB (m6 mBatch37) (bc (subRefuteFromNB_mono (m7 mBatch37) s163) ball_nil) o194
lemma s195 : SubRefuteFromNB 6124992 (iA 3830) 8 := transportAFastNB [(18,23),(12,17),(11,12),(10,16),(8,14),(7,13),(6,11)] (m0 mBatch38) s194
lemma s196 : SubRefuteFromNB 10385856 (iA 3830) 8 := prove_submatSRNB (m1 mBatch38) (bc (subRefuteFromNB_mono (m7 mBatch37) s162) ball_nil) o196
lemma tS197_0 : RootFreeNB 14646720 (iA 3766) 10 [] := prove_rootFreeSRNB (m2 mBatch38) ball_nil (m3 mBatch38)
lemma tS197_1 : RootFreeNB 14646720 (iA 2806) 10 [1090785345] := prove_rootFreeSRNB (m4 mBatch38) ball_nil (m5 mBatch38)
lemma tS197_2 : RootFreeNB 14646720 (iA 3830) 10 [17452565520,1090785345] := prove_rootFreeSRNB (m6 mBatch38) (bc s195 (bc s196 (bc s194 (bc s193 (bc (subRefuteFromNB_mono (m7 mBatch37) s162) (bc (subRefuteFromNB_mono (m7 mBatch37) s164) ball_nil)))))) oS197_2
lemma tS197_3 : RootFreeNB 14646720 (iA 3830) 10 [1090785345] := rootFreeNB_split 17452565520 (m7 mBatch38) tS197_1 tS197_2
lemma tS197_4 : RootFreeNB 14646720 (iA 3830) 10 [] := rootFreeNB_split 1090785345 (m0 mBatch39) tS197_0 tS197_3
lemma s197 : SubRefuteFromNB 14646720 (iA 3830) 10 := subRefuteFromNB_of_rootFreeNB tS197_4
lemma s198 : SubRefuteFromNB 187433664 (iA 4022) 6 := transportAFastNB [(15,27),(13,25),(12,24)] (m1 mBatch39) s175
lemma s199 : SubRefuteFromNB 255591360 (iA 4022) 8 := prove_submatSRNB (m2 mBatch39) (bc s198 ball_nil) o199
lemma s200 : SubRefuteFromNB 664694784 (iA 4022) 7 := transportAFastNB [(33,34),(31,33),(29,34),(26,33),(25,31),(24,26),(20,26),(19,26),(18,25),(17,23),(16,20),(15,17),(14,17),(13,26),(12,29),(10,19),(9,13),(7,25),(4,23),(3,17),(1,29)] (m3 mBatch39) s141
lemma s201 : SubRefuteFromNB 698616384 (iA 4022) 6 := transportAFastNB [(32,34),(29,34),(28,29),(26,33),(24,33),(23,32),(21,28),(18,26),(11,29),(10,29),(9,24),(8,27),(6,8)] (m4 mBatch39) s136
lemma s202 : SubRefuteFromNB 766774080 (iA 4022) 8 := prove_submatSRNB (m5 mBatch39) (bc s201 ball_nil) o202
lemma s203 : SubRefuteFromNB 800852928 (iA 4022) 10 := prove_submatSRNB (m6 mBatch39) (bc s190 (bc s199 (bc s202 ball_nil))) o203
lemma s204 : SubRefuteFromNB 647653760 (iA 3958) 8 := transportAFastNB [(33,35),(31,33),(27,31),(26,35),(25,27),(23,35),(20,33),(19,32),(17,31),(14,27),(13,26),(11,14),(8,20),(7,8),(5,26),(3,14),(2,20),(1,8)] (m7 mBatch39) s132
lemma s205 : SubRefuteFromNB 1056444288 (iA 3062) 10 := transportAFastNB [(24,28),(18,22),(6,10)] (m0 mBatch40) s203
lemma s206 : SubRefuteFromNB 664697280 (iA 4022) 10 := prove_submatSRNB (m1 mBatch40) (bc s173 (bc s190 (bc s200 ball_nil))) o206
lemma s207 : SubRefuteFromNB 647651328 (iA 2038) 7 := transportAFastNB [(26,29),(25,26),(23,25),(22,23),(21,29),(20,29),(17,26),(16,17),(15,25),(14,25),(10,29),(9,26),(7,25)] (m2 mBatch40) s187
lemma s208 : SubRefuteFromNB 664697280 (iA 2038) 10 := prove_submatSRNB (m3 mBatch40) (bc s188 (bc s207 (bc s192 ball_nil))) (m4 mBatch40)
lemma s209 : SubRefuteFromNB 654473703 (iA 4022) 10 := transportAFastNB [(5,23),(2,20),(1,19),(0,18)] (m5 mBatch40) s206
lemma s210 : SubRefuteFromNB 654473703 (iA 2038) 10 := transportAFastNB [(5,23),(2,20),(1,19),(0,18)] (m6 mBatch40) s208
lemma s211 : SubRefuteFromNB 937393600 (iA 3958) 11 := prove_submatSRNB (m7 mBatch40) (bc s176 (bc s167 (bc s168 (bc s204 ball_nil)))) o211
lemma s212 : SubRefuteFromNB 228855 (iA 3830) 10 := transportAFastNB [(5,23),(4,22),(2,20),(1,19),(0,18)] (m0 mBatch41) s197
lemma tS213_0 : RootFreeNB 922975735 (iA 4022) 11 [] := prove_rootFreeSRNB (m1 mBatch41) (bc s209 ball_nil) (m2 mBatch41)
lemma tS213_1 : RootFreeNB 922975735 (iA 3830) 11 [1090785345] := prove_rootFreeSRNB (m3 mBatch41) (bc s212 ball_nil) (m4 mBatch41)
lemma tS213_2 : RootFreeNB 922975735 (iA 2038) 11 [4363141380,1090785345] := prove_rootFreeSRNB (m5 mBatch41) (bc s210 ball_nil) (m6 mBatch41)
lemma tS213_3 : RootFreeNB 922975735 (iA 4070) 11 [34905131040,4363141380,1090785345] := prove_rootFreeSRNB (m7 mBatch41) ball_nil (m0 mBatch42)
lemma tS213_4 : RootFreeNB 922975735 (iA 4084) 11 [1056964608,34905131040,4363141380,1090785345] := prove_rootFreeSRNB (m1 mBatch42) ball_nil (m2 mBatch42)
lemma tS213_5 : RootFreeNB 922975735 (iA 4082) 11 [4032,1056964608,34905131040,4363141380,1090785345] := prove_rootFreeSRNB (m3 mBatch42) ball_nil (m4 mBatch42)
lemma tS213_6 : RootFreeNB 922975735 (iA 3062) 11 [258048,4032,1056964608,34905131040,4363141380,1090785345] := prove_rootFreeSRNB (m5 mBatch42) (bc s172 (bc (subRefuteFromNB_mono (m6 mBatch42) s92) (bc s184 (bc s169 (bc s191 (bc s185 ball_nil)))))) oS213_6
lemma tS213_7 : RootFreeNB 922975735 (iA 4086) 11 [17452565520,258048,4032,1056964608,34905131040,4363141380,1090785345] := prove_rootFreeSRNB (m7 mBatch42) (bc s155 (bc s156 (bc s154 (bc s160 (bc s157 (bc s161 (bc s158 ball_nil))))))) oS213_7
lemma tS213_8 : RootFreeNB 922975735 (iA 4086) 11 [258048,4032,1056964608,34905131040,4363141380,1090785345] := rootFreeNB_split 17452565520 (m7 mBatch43) tS213_6 tS213_7
lemma tS213_9 : RootFreeNB 922975735 (iA 4086) 11 [4032,1056964608,34905131040,4363141380,1090785345] := rootFreeNB_split 258048 (m0 mBatch44) tS213_5 tS213_8
lemma tS213_10 : RootFreeNB 922975735 (iA 4086) 11 [1056964608,34905131040,4363141380,1090785345] := rootFreeNB_split 4032 (m1 mBatch44) tS213_4 tS213_9
lemma tS213_11 : RootFreeNB 922975735 (iA 4086) 11 [34905131040,4363141380,1090785345] := rootFreeNB_split 1056964608 (m2 mBatch44) tS213_3 tS213_10
lemma tS213_12 : RootFreeNB 922975735 (iA 4086) 11 [4363141380,1090785345] := rootFreeNB_split 34905131040 (m3 mBatch44) tS213_2 tS213_11
lemma tS213_13 : RootFreeNB 922975735 (iA 4086) 11 [1090785345] := rootFreeNB_split 4363141380 (m4 mBatch44) tS213_1 tS213_12
lemma tS213_14 : RootFreeNB 922975735 (iA 4086) 11 [] := rootFreeNB_split 1090785345 (m5 mBatch44) tS213_0 tS213_13
lemma s213 : SubRefuteFromNB 922975735 (iA 4086) 11 := subRefuteFromNB_of_rootFreeNB tS213_14
lemma tM4022 : RootFreeNB 68719476735 (iA 4022) 13 (iA 4022) := prove_rootFreeExactNB (m6 mBatch44) (bc s203 ball_nil) (m7 mBatch44)
lemma tM3958 : RootFreeNB 68719476735 (iA 3958) 13 (iA 3958) := prove_rootFreeExactNB (m0 mBatch45) (bc s211 ball_nil) (m1 mBatch45)
lemma tM3830 : RootFreeNB 68719476735 (iA 3830) 13 (iA 3830) := prove_rootFreeExactNB (m2 mBatch45) (bc s197 ball_nil) (m3 mBatch45)
lemma tM3574 : RootFreeNB 68719476735 (iA 3574) 13 (iA 3574) := prove_rootFreeExactNB (m4 mBatch45) (bc s189 ball_nil) (m5 mBatch45)
lemma tM3062 : RootFreeNB 68719476735 (iA 3062) 13 (iA 3062) := prove_rootFreeExactNB (m6 mBatch45) (bc s205 ball_nil) (m7 mBatch45)
lemma tM2038 : RootFreeNB 68719476735 (iA 2038) 13 (iA 2038) := prove_rootFreeExactNB (m0 mBatch46) (bc s208 ball_nil) (m1 mBatch46)
lemma tM4086 : RootFreeNB 68719476735 (iA 4086) 13 (iA 4086) := prove_rootFreeExactNB (m2 mBatch46) (bc s213 ball_nil) (m3 mBatch46)
lemma tM4030 : RootFreeNB 68719476735 (iA 4030) 13 (iA 4030) := prove_rootFreeExactNB (m4 mBatch46) (bc (subRefuteFromNB_mono (m6 mBatch46) s114) ball_nil) (m5 mBatch46)
lemma tM3966 : RootFreeNB 68719476735 (iA 3966) 13 (iA 3966) := prove_rootFreeExactNB (m7 mBatch46) (bc (subRefuteFromNB_mono (m1 mBatch47) s93) ball_nil) (m0 mBatch47)
lemma tM3838 : RootFreeNB 68719476735 (iA 3838) 13 (iA 3838) := prove_rootFreeExactNB (m2 mBatch47) (bc (subRefuteFromNB_mono (m4 mBatch47) s104) ball_nil) (m3 mBatch47)
lemma tM3582 : RootFreeNB 68719476735 (iA 3582) 13 (iA 3582) := prove_rootFreeExactNB (m5 mBatch47) (bc (subRefuteFromNB_mono (m7 mBatch47) s68) ball_nil) (m6 mBatch47)
lemma tM3070 : RootFreeNB 68719476735 (iA 3070) 13 (iA 3070) := prove_rootFreeExactNB (m7 mBatch46) (bc (subRefuteFromNB_mono (m1 mBatch48) s93) ball_nil) (m0 mBatch48)
lemma tM2046 : RootFreeNB 68719476735 (iA 2046) 13 (iA 2046) := prove_rootFreeExactNB (m7 mBatch46) (bc (subRefuteFromNB_mono (m3 mBatch48) s93) ball_nil) (m2 mBatch48)
lemma tM4094 : RootFreeNB 68719476735 (iA 4094) 13 (iA 4094) := prove_rootFreeExactNB (m7 mBatch46) (bc s93 ball_nil) (m4 mBatch48)
lemma tM4029 : RootFreeNB 68719476735 (iA 4029) 13 (iA 4029) := prove_rootFreeExactNB (m5 mBatch47) (bc (subRefuteFromNB_mono (m6 mBatch48) s54) ball_nil) (m5 mBatch48)
lemma tM3965 : RootFreeNB 68719476735 (iA 3965) 13 (iA 3965) := prove_rootFreeExactNB (m7 mBatch48) (bc (subRefuteFromNB_mono (m1 mBatch49) s83) ball_nil) (m0 mBatch49)
lemma tM3837 : RootFreeNB 68719476735 (iA 3837) 13 (iA 3837) := prove_rootFreeExactNB (m5 mBatch47) (bc (subRefuteFromNB_mono (m3 mBatch49) s54) ball_nil) (m2 mBatch49)
lemma tM3581 : RootFreeNB 68719476735 (iA 3581) 13 (iA 3581) := prove_rootFreeExactNB (m5 mBatch47) (bc (subRefuteFromNB_mono (m5 mBatch49) s54) ball_nil) (m4 mBatch49)
lemma tM3069 : RootFreeNB 68719476735 (iA 3069) 13 (iA 3069) := prove_rootFreeExactNB (m5 mBatch47) (bc (subRefuteFromNB_mono (m7 mBatch49) s54) ball_nil) (m6 mBatch49)
lemma tM2045 : RootFreeNB 68719476735 (iA 2045) 13 (iA 2045) := prove_rootFreeExactNB (m0 mBatch50) (bc (subRefuteFromNB_mono (m2 mBatch50) s55) ball_nil) (m1 mBatch50)
lemma tM4093 : RootFreeNB 68719476735 (iA 4093) 13 (iA 4093) := prove_rootFreeExactNB (m5 mBatch47) (bc s54 ball_nil) (m3 mBatch50)
lemma tM4027 : RootFreeNB 68719476735 (iA 4027) 13 (iA 4027) := prove_rootFreeExactNB (m4 mBatch46) (bc (subRefuteFromNB_mono (m5 mBatch50) s114) ball_nil) (m4 mBatch50)
lemma tM3963 : RootFreeNB 68719476735 (iA 3963) 13 (iA 3963) := prove_rootFreeExactNB (m2 mBatch47) (bc (subRefuteFromNB_mono (m7 mBatch50) s102) ball_nil) (m6 mBatch50)
lemma tM3835 : RootFreeNB 68719476735 (iA 3835) 13 (iA 3835) := prove_rootFreeExactNB (m0 mBatch51) (bc (subRefuteFromNB_mono (m2 mBatch51) s67) ball_nil) (m1 mBatch51)
lemma tM3579 : RootFreeNB 68719476735 (iA 3579) 13 (iA 3579) := prove_rootFreeExactNB (m5 mBatch47) (bc (subRefuteFromNB_mono (m4 mBatch51) s68) ball_nil) (m3 mBatch51)
lemma tM3067 : RootFreeNB 68719476735 (iA 3067) 13 (iA 3067) := prove_rootFreeExactNB (m5 mBatch51) (bc (subRefuteFromNB_mono (m7 mBatch51) s111) ball_nil) (m6 mBatch51)
lemma tM2043 : RootFreeNB 68719476735 (iA 2043) 13 (iA 2043) := prove_rootFreeExactNB (m0 mBatch52) (bc (subRefuteFromNB_mono (m2 mBatch52) s74) ball_nil) (m1 mBatch52)
lemma tM4091 : RootFreeNB 68719476735 (iA 4091) 13 (iA 4091) := prove_rootFreeExactNB (m3 mBatch52) (bc (sF 4091 s113) ball_nil) (m4 mBatch52)
lemma tM4023 : RootFreeNB 68719476735 (iA 4023) 13 (iA 4023) := prove_rootFreeExactNB (m5 mBatch52) (bc (subRefuteFromNB_mono (m7 mBatch52) s149) ball_nil) (m6 mBatch52)
lemma tM3959 : RootFreeNB 68719476735 (iA 3959) 13 (iA 3959) := prove_rootFreeExactNB (m5 mBatch52) (bc (subRefuteFromNB_mono (m1 mBatch53) s149) ball_nil) (m0 mBatch53)
lemma tM3831 : RootFreeNB 68719476735 (iA 3831) 13 (iA 3831) := prove_rootFreeExactNB (m5 mBatch52) (bc (subRefuteFromNB_mono (m3 mBatch53) s149) ball_nil) (m2 mBatch53)
lemma tM3575 : RootFreeNB 68719476735 (iA 3575) 13 (iA 3575) := prove_rootFreeExactNB (m4 mBatch53) (bc s150 ball_nil) (m5 mBatch53)
lemma tM3063 : RootFreeNB 68719476735 (iA 3063) 13 (iA 3063) := prove_rootFreeExactNB (m5 mBatch52) (bc (subRefuteFromNB_mono (m7 mBatch53) s149) ball_nil) (m6 mBatch53)
lemma tM2039 : RootFreeNB 68719476735 (iA 2039) 13 (iA 2039) := prove_rootFreeExactNB (m5 mBatch52) (bc (subRefuteFromNB_mono (m1 mBatch54) s149) ball_nil) (m0 mBatch54)
lemma tM4087 : RootFreeNB 68719476735 (iA 4087) 13 (iA 4087) := prove_rootFreeExactNB (m5 mBatch52) (bc s149 ball_nil) (m2 mBatch54)
lemma tM4015 : RootFreeNB 68719476735 (iA 4015) 13 (iA 4015) := prove_rootFreeExactNB (m3 mBatch54) (bc (subRefuteFromNB_mono (m5 mBatch54) s99) ball_nil) (m4 mBatch54)
lemma tM3951 : RootFreeNB 68719476735 (iA 3951) 13 (iA 3951) := prove_rootFreeExactNB (m3 mBatch54) (bc (subRefuteFromNB_mono (m7 mBatch54) s99) ball_nil) (m6 mBatch54)
lemma tM3823 : RootFreeNB 68719476735 (iA 3823) 13 (iA 3823) := prove_rootFreeExactNB (m3 mBatch54) (bc (subRefuteFromNB_mono (m1 mBatch55) s99) ball_nil) (m0 mBatch55)
lemma tM3567 : RootFreeNB 68719476735 (iA 3567) 13 (iA 3567) := prove_rootFreeExactNB (m5 mBatch47) (bc (subRefuteFromNB_mono (m3 mBatch55) s68) ball_nil) (m2 mBatch55)
lemma tM3055 : RootFreeNB 68719476735 (iA 3055) 13 (iA 3055) := prove_rootFreeExactNB (m4 mBatch55) (bc (subRefuteFromNB_mono (m6 mBatch55) s100) ball_nil) (m5 mBatch55)
lemma tM2031 : RootFreeNB 68719476735 (iA 2031) 13 (iA 2031) := prove_rootFreeExactNB (m0 mBatch52) (bc (subRefuteFromNB_mono (m0 mBatch56) s74) ball_nil) (m7 mBatch55)
lemma tM4079 : RootFreeNB 68719476735 (iA 4079) 13 (iA 4079) := prove_rootFreeExactNB (m3 mBatch54) (bc s99 ball_nil) (m1 mBatch56)
lemma tM3999 : RootFreeNB 68719476735 (iA 3999) 13 (iA 3999) := prove_rootFreeExactNB (m2 mBatch56) (bc s153 ball_nil) (m3 mBatch56)
lemma tM3935 : RootFreeNB 68719476735 (iA 3935) 13 (iA 3935) := prove_rootFreeExactNB (m4 mBatch56) (bc s124 ball_nil) (m5 mBatch56)
lemma tM3807 : RootFreeNB 68719476735 (iA 3807) 13 (iA 3807) := prove_rootFreeExactNB (m6 mBatch56) (bc s132 ball_nil) (m7 mBatch56)
lemma tM3551 : RootFreeNB 68719476735 (iA 3551) 13 (iA 3551) := prove_rootFreeExactNB (m0 mBatch57) (bc s139 ball_nil) (m1 mBatch57)
lemma tM3039 : RootFreeNB 68719476735 (iA 3039) 13 (iA 3039) := prove_rootFreeExactNB (m2 mBatch57) (bc s144 ball_nil) (m3 mBatch57)
lemma tM2015 : RootFreeNB 68719476735 (iA 2015) 13 (iA 2015) := prove_rootFreeExactNB (m4 mBatch57) (bc s147 ball_nil) (m5 mBatch57)
lemma tM4063 : RootFreeNB 68719476735 (iA 4063) 13 (iA 4063) := prove_rootFreeExactNB (m6 mBatch57) (bc s148 ball_nil) (m7 mBatch57)
lemma tM4031 : RootFreeNB 68719476735 (iA 4031) 13 (iA 4031) := prove_rootFreeExactNB (m4 mBatch46) (bc s114 ball_nil) (m0 mBatch58)
lemma tM3967 : RootFreeNB 68719476735 (iA 3967) 13 (iA 3967) := prove_rootFreeExactNB (m2 mBatch47) (bc s102 ball_nil) (m1 mBatch58)
lemma tM3839 : RootFreeNB 68719476735 (iA 3839) 13 (iA 3839) := prove_rootFreeExactNB (m0 mBatch51) (bc s67 ball_nil) (m2 mBatch58)
lemma tM3583 : RootFreeNB 68719476735 (iA 3583) 13 (iA 3583) := prove_rootFreeExactNB (m5 mBatch47) (bc s68 ball_nil) (m3 mBatch58)
lemma tM3071 : RootFreeNB 68719476735 (iA 3071) 13 (iA 3071) := prove_rootFreeExactNB (m5 mBatch51) (bc s111 ball_nil) (m4 mBatch58)
lemma tM2047 : RootFreeNB 68719476735 (iA 2047) 13 (iA 2047) := prove_rootFreeExactNB (m0 mBatch52) (bc s74 ball_nil) (m5 mBatch58)
lemma tM4095 : RootFreeNB 68719476735 (iA 4095) 13 (iA 4095) := prove_rootFreeExactNB (m3 mBatch52) (bc s113 ball_nil) (m6 mBatch58)
abbrev allMasks : List ℕ := [4022,3958,3830,3574,3062,2038,4086,4030,3966,3838,3582,3070,2046,4094,4029,3965,3837,3581,3069,2045,4093,4027,3963,3835,3579,3067,2043,4091,4023,3959,3831,3575,3063,2039,4087,4015,3951,3823,3567,3055,2031,4079,3999,3935,3807,3551,3039,2015,4063,4031,3967,3839,3583,3071,2047,4095]
abbrev allRootW : List W := mkInpwA 68719476735 4969973070 [] INP_ALL
abbrev validRoots : List (List W) := allRootW.sublists.filter (fun l => reqIn 68719476735 [] l && okRoot M60_320 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootsCovered : validRoots.all (fun l => allMasks.any (fun m => l.map W.tt == inpA m)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullInputProper : INP_ALL.all (fun x => (Nat.land x 68719476735 == x) && (x != 0) && (x != 68719476735)) = true := by decide +kernel
abbrev PM (m : ℕ) : Prop := RootFreeNB 68719476735 (inpA m) 13 (inpA m)
theorem fullRootImpossible {m : ℕ} (h : RootFreeNB 68719476735 (inpA m) 13 (inpA m)) (zs : List ℕ)
    (hk : zs.length ≤ 13) :
    ¬livePorNB (bopM 68719476735) (uopM 68719476735) 4969973070 true 0 zs (inpA m).toFinset := by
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
  have chk : checkNodeS 68719476735 4969973070 63749503665 M60_320 0 0 13 [] = true := by decide +kernel
  apply coverByRootsNB (checkNodeA_mk (A := INP_ALL) chk) ball_nil
  intro l hl zs hz hp
  have h := List.all_eq_true.mp rootsCovered l hl
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp h
  have e := beq_iff_eq.mp he
  rw [e] at hp
  exact fullRootImpossible (every m hm) zs hz hp
lemma main_refute : SubRefuteNB 68719476735 13 := fullRefute (bc (P := PM) tM4022 (bc (P := PM) tM3958 (bc (P := PM) tM3830 (bc (P := PM) tM3574 (bc (P := PM) tM3062 (bc (P := PM) tM2038 (bc (P := PM) tM4086 (bc (P := PM) tM4030 (bc (P := PM) tM3966 (bc (P := PM) tM3838 (bc (P := PM) tM3582 (bc (P := PM) tM3070 (bc (P := PM) tM2046 (bc (P := PM) tM4094 (bc (P := PM) tM4029 (bc (P := PM) tM3965 (bc (P := PM) tM3837 (bc (P := PM) tM3581 (bc (P := PM) tM3069 (bc (P := PM) tM2045 (bc (P := PM) tM4093 (bc (P := PM) tM4027 (bc (P := PM) tM3963 (bc (P := PM) tM3835 (bc (P := PM) tM3579 (bc (P := PM) tM3067 (bc (P := PM) tM2043 (bc (P := PM) tM4091 (bc (P := PM) tM4023 (bc (P := PM) tM3959 (bc (P := PM) tM3831 (bc (P := PM) tM3575 (bc (P := PM) tM3063 (bc (P := PM) tM2039 (bc (P := PM) tM4087 (bc (P := PM) tM4015 (bc (P := PM) tM3951 (bc (P := PM) tM3823 (bc (P := PM) tM3567 (bc (P := PM) tM3055 (bc (P := PM) tM2031 (bc (P := PM) tM4079 (bc (P := PM) tM3999 (bc (P := PM) tM3935 (bc (P := PM) tM3807 (bc (P := PM) tM3551 (bc (P := PM) tM3039 (bc (P := PM) tM2015 (bc (P := PM) tM4063 (bc (P := PM) tM4031 (bc (P := PM) tM3967 (bc (P := PM) tM3839 (bc (P := PM) tM3583 (bc (P := PM) tM3071 (bc (P := PM) tM2047 (bc (P := PM) tM4095 ball_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g)
    (hnc : PEqualNP.NotBracket.notCount C ≤ 1) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (4969973070 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
      (4969973070 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_124763__k14_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) hnc (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 6]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [11, 17]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [16, 19]⟩, ⟨.not, [14]⟩, ⟨.or, [2, 21]⟩, ⟨.and, [15, 18]⟩, ⟨.and, [20, 22]⟩, ⟨.or, [23, 24]⟩], 25⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124763__k14_aux

open PEqualNP.Outside.V_meta_124763__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124763__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4969973070 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4969973070 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_, ?_⟩, fun C hb hrb hnc hr => lower C hb hrb hnc hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
