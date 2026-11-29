import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_2908

namespace LiftLean.KW2908
open PEqualNP.MetaComplexity Finset

section Generic
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem card3_le (s : Finset α) (p q r t : α → Prop) [DecidablePred p] [DecidablePred q] [DecidablePred r]
    [DecidablePred t] (hpq : ∀ x ∈ s, p x → ¬q x) (hpr : ∀ x ∈ s, p x → ¬r x) (hqr : ∀ x ∈ s, q x → ¬r x)
    (ht : ∀ x ∈ s, p x ∨ q x ∨ r x → t x) :
    (s.filter p).card + (s.filter q).card + (s.filter r).card ≤ (s.filter t).card := by
  have h1 : Disjoint (s.filter p) (s.filter q) := disjoint_filter.2 hpq
  have h2 : Disjoint (s.filter p ∪ s.filter q) (s.filter r) :=
    disjoint_union_left.2 ⟨disjoint_filter.2 hpr, disjoint_filter.2 hqr⟩
  rw [← card_union_of_disjoint h1, ← card_union_of_disjoint h2]
  apply card_le_card
  intro x hx
  simp only [mem_union, mem_filter] at hx ⊢
  rcases hx with (⟨hs, h⟩ | ⟨hs, h⟩) | ⟨hs, h⟩ <;> exact ⟨hs, ht x hs (by tauto)⟩

theorem card4_le (s : Finset α) (p q r u t : α → Prop) [DecidablePred p] [DecidablePred q] [DecidablePred r]
    [DecidablePred u] [DecidablePred t] (hpq : ∀ x ∈ s, p x → ¬q x) (hpr : ∀ x ∈ s, p x → ¬r x)
    (hpu : ∀ x ∈ s, p x → ¬u x) (hqr : ∀ x ∈ s, q x → ¬r x) (hqu : ∀ x ∈ s, q x → ¬u x)
    (hru : ∀ x ∈ s, r x → ¬u x) (ht : ∀ x ∈ s, p x ∨ q x ∨ r x ∨ u x → t x) :
    (s.filter p).card + (s.filter q).card + (s.filter r).card + (s.filter u).card ≤ (s.filter t).card := by
  have h1 : Disjoint (s.filter p) (s.filter q) := disjoint_filter.2 hpq
  have h2 : Disjoint (s.filter p ∪ s.filter q) (s.filter r) :=
    disjoint_union_left.2 ⟨disjoint_filter.2 hpr, disjoint_filter.2 hqr⟩
  have h3 : Disjoint (s.filter p ∪ s.filter q ∪ s.filter r) (s.filter u) :=
    disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨disjoint_filter.2 hpu, disjoint_filter.2 hqu⟩,
      disjoint_filter.2 hru⟩
  rw [← card_union_of_disjoint h1, ← card_union_of_disjoint h2, ← card_union_of_disjoint h3]
  apply card_le_card
  intro x hx
  simp only [mem_union, mem_filter] at hx ⊢
  rcases hx with ((⟨hs, h⟩ | ⟨hs, h⟩) | ⟨hs, h⟩) | ⟨hs, h⟩ <;> exact ⟨hs, ht x hs (by tauto)⟩

theorem card_u5 (a b c d e : Finset α) : (a ∪ b ∪ c ∪ d ∪ e).card ≤ a.card + b.card + c.card + d.card + e.card := by
  have h1 := card_union_le (a ∪ b ∪ c ∪ d) e
  have h2 := card_union_le (a ∪ b ∪ c) d
  have h3 := card_union_le (a ∪ b) c
  have h4 := card_union_le a b
  omega

theorem star_fst (R : Finset (α × β)) (hR : ∀ e ∈ R, ∀ e' ∈ R, e.1 = e'.1) (sA : Finset α) (sB : Finset β) :
    ∃ CA : Finset α, (∀ e ∈ R, e.1 ∈ CA) ∧
      CA.card + R.card ≤ (sA.filter (· ∈ R.image Prod.fst)).card + (sB.filter (· ∈ R.image Prod.snd)).card +
        (R.filter (fun e => e.1 ∉ sA)).card + (R.filter (fun e => e.2 ∉ sB)).card := by
  rcases R.eq_empty_or_nonempty with rfl | ⟨e0, he0⟩
  · exact ⟨∅, by simp, by simp⟩
  refine ⟨{e0.1}, fun e he => by rw [hR e he e0 he0]; exact mem_singleton_self _, ?_⟩
  have hs := R.card_filter_add_card_filter_not (fun e => e.2 ∈ sB)
  have hinj : (R.filter (fun e => e.2 ∈ sB)).card ≤ (sB.filter (· ∈ R.image Prod.snd)).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro e he
      rw [mem_coe, mem_filter] at he ⊢
      exact ⟨he.2, mem_image_of_mem _ he.1⟩
    · intro e he e' he' h
      rw [mem_coe, mem_filter] at he he'
      exact Prod.ext (hR e he.1 e' he'.1) h
  have hc : 1 ≤ (sA.filter (· ∈ R.image Prod.fst)).card + (R.filter (fun e => e.1 ∉ sA)).card := by
    by_cases h : e0.1 ∈ sA
    · have : 0 < (sA.filter (· ∈ R.image Prod.fst)).card :=
        card_pos.2 ⟨e0.1, mem_filter.2 ⟨h, mem_image_of_mem _ he0⟩⟩
      omega
    · have : 0 < (R.filter (fun e => e.1 ∉ sA)).card := card_pos.2 ⟨e0, mem_filter.2 ⟨he0, h⟩⟩
      omega
  rw [card_singleton]
  omega

theorem star_snd (R : Finset (α × β)) (hR : ∀ e ∈ R, ∀ e' ∈ R, e.2 = e'.2) (sA : Finset α) (sB : Finset β) :
    ∃ CB : Finset β, (∀ e ∈ R, e.2 ∈ CB) ∧
      CB.card + R.card ≤ (sA.filter (· ∈ R.image Prod.fst)).card + (sB.filter (· ∈ R.image Prod.snd)).card +
        (R.filter (fun e => e.1 ∉ sA)).card + (R.filter (fun e => e.2 ∉ sB)).card := by
  rcases R.eq_empty_or_nonempty with rfl | ⟨e0, he0⟩
  · exact ⟨∅, by simp, by simp⟩
  refine ⟨{e0.2}, fun e he => by rw [hR e he e0 he0]; exact mem_singleton_self _, ?_⟩
  have hs := R.card_filter_add_card_filter_not (fun e => e.1 ∈ sA)
  have hinj : (R.filter (fun e => e.1 ∈ sA)).card ≤ (sA.filter (· ∈ R.image Prod.fst)).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro e he
      rw [mem_coe, mem_filter] at he ⊢
      exact ⟨he.2, mem_image_of_mem _ he.1⟩
    · intro e he e' he' h
      rw [mem_coe, mem_filter] at he he'
      exact Prod.ext h (hR e he.1 e' he'.1)
  have hc : 1 ≤ (sB.filter (· ∈ R.image Prod.snd)).card + (R.filter (fun e => e.2 ∉ sB)).card := by
    by_cases h : e0.2 ∈ sB
    · have : 0 < (sB.filter (· ∈ R.image Prod.snd)).card :=
        card_pos.2 ⟨e0.2, mem_filter.2 ⟨h, mem_image_of_mem _ he0⟩⟩
      omega
    · have : 0 < (R.filter (fun e => e.2 ∉ sB)).card := card_pos.2 ⟨e0, mem_filter.2 ⟨he0, h⟩⟩
      omega
  rw [card_singleton]
  omega

end Generic

variable {P L : ℕ} (I : Fin P → Fin L → Prop) [DecidableRel I]

def C4 : Prop := ∀ l l' : Fin L, l ≠ l' → ∀ p p' : Fin P, I p l → I p l' → I p' l → I p' l' → p = p'

def Lp (p : Fin P) : Finset (Fin L) := univ.filter (fun l => I p l)

omit [DecidableRel I] in
theorem mem_Lp [DecidableRel I] {p : Fin P} {l : Fin L} : l ∈ Lp I p ↔ I p l := by simp [Lp]

def XP (B : Finset (Fin L)) (p : Fin P) : Prop := ¬ B ⊆ Lp I p ∧ ¬ Disjoint B (Lp I p)

def XL (B : Finset (Fin L)) (l : Fin L) : Prop := l ∈ B ∧ B ≠ {l}

def Hit (B : Finset (Fin L)) (SP : Finset (Fin P)) (SL : Finset (Fin L)) (e : Fin P × Fin L) : Prop :=
  (e.1 ∈ SP ∧ B ⊆ Lp I e.1) ∨ (e.2 ∈ SL ∧ e.2 ∉ B)

instance (B : Finset (Fin L)) : DecidablePred (XP I B) := fun _ => by unfold XP; infer_instance
instance (B : Finset (Fin L)) : DecidablePred (XL B) := fun _ => by unfold XL; infer_instance
instance (B : Finset (Fin L)) (SP : Finset (Fin P)) (SL : Finset (Fin L)) : DecidablePred (Hit I B SP SL) :=
  fun _ => by unfold Hit; infer_instance

def Valid (A : Finset (Fin P × Fin L)) (B : Finset (Fin L)) (SP : Finset (Fin P)) (SL : Finset (Fin L)) : Prop :=
  ∀ e ∈ A, XP I B e.1 → XL B e.2 → e.1 ∈ SP ∨ e.2 ∈ SL

def cost (A : Finset (Fin P × Fin L)) (B : Finset (Fin L)) (SP : Finset (Fin P)) (SL : Finset (Fin L)) : ℕ :=
  (SP.filter (fun p => ¬ Disjoint B (Lp I p))).card + (SL.filter (fun l => B ≠ {l})).card +
    (A.filter (fun e => ¬ Hit I B SP SL e)).card

def Rs (A : Finset (Fin P × Fin L)) (Bi B : Finset (Fin L)) : Finset (Fin P × Fin L) :=
  A.filter (fun e => e.2 ∈ Bi ∧ Bi ⊆ Lp I e.1 ∧ ¬ B ⊆ Lp I e.1)

def DD (A : Finset (Fin P × Fin L)) (B1 B2 : Finset (Fin L)) (e : Fin P × Fin L) : Prop :=
  (XP I B1 e.1 ∧ XL B1 e.2) ∨ (XP I B2 e.1 ∧ XL B2 e.2) ∨ e ∈ Rs I A B1 (B1 ∪ B2) ∨ e ∈ Rs I A B2 (B1 ∪ B2)

instance (A : Finset (Fin P × Fin L)) (B1 B2 : Finset (Fin L)) : DecidablePred (DD I A B1 B2) :=
  fun _ => by unfold DD; infer_instance

theorem hit_mono {B : Finset (Fin L)} {SP SP' : Finset (Fin P)} {SL SL' : Finset (Fin L)} (hP : SP ⊆ SP')
    (hL : SL ⊆ SL') {e : Fin P × Fin L} (h : Hit I B SP SL e) : Hit I B SP' SL' e := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [Or.inl ⟨hP h1, h2⟩, Or.inr ⟨hL h1, h2⟩]

theorem cost_or (A A1 A2 : Finset (Fin P × Fin L)) (B : Finset (Fin L)) (SP1 SP2 : Finset (Fin P))
    (SL1 SL2 : Finset (Fin L)) (hA : ∀ e ∈ A, e ∈ A1 ∨ e ∈ A2) :
    cost I A B (SP1 ∪ SP2) (SL1 ∪ SL2) ≤ cost I A1 B SP1 SL1 + cost I A2 B SP2 SL2 := by
  unfold cost
  rw [filter_union, filter_union]
  have h1 := card_union_le (SP1.filter (fun p => ¬ Disjoint B (Lp I p))) (SP2.filter (fun p => ¬ Disjoint B (Lp I p)))
  have h2 := card_union_le (SL1.filter (fun l => B ≠ {l})) (SL2.filter (fun l => B ≠ {l}))
  have h3 : (A.filter (fun e => ¬ Hit I B (SP1 ∪ SP2) (SL1 ∪ SL2) e)).card ≤
      (A1.filter (fun e => ¬ Hit I B SP1 SL1 e)).card + (A2.filter (fun e => ¬ Hit I B SP2 SL2 e)).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro e he
    rw [mem_filter] at he
    rw [mem_union, mem_filter, mem_filter]
    rcases hA e he.1 with h | h
    · exact Or.inl ⟨h, fun hh => he.2 (hit_mono I subset_union_left subset_union_left hh)⟩
    · exact Or.inr ⟨h, fun hh => he.2 (hit_mono I subset_union_right subset_union_right hh)⟩
  omega

theorem rs_star (hC4 : C4 I) (A : Finset (Fin P × Fin L)) (Bi B : Finset (Fin L)) :
    (∀ e ∈ Rs I A Bi B, ∀ e' ∈ Rs I A Bi B, e.1 = e'.1) ∨ (∀ e ∈ Rs I A Bi B, ∀ e' ∈ Rs I A Bi B, e.2 = e'.2) := by
  by_cases h : ∃ l ∈ Bi, ∃ l' ∈ Bi, l ≠ l'
  · obtain ⟨l, hl, l', hl', hne⟩ := h
    left
    intro e he e' he'
    simp only [Rs, mem_filter] at he he'
    exact hC4 l l' hne _ _ ((mem_Lp I).1 (he.2.2.1 hl)) ((mem_Lp I).1 (he.2.2.1 hl'))
      ((mem_Lp I).1 (he'.2.2.1 hl)) ((mem_Lp I).1 (he'.2.2.1 hl'))
  · right
    push Not at h
    intro e he e' he'
    simp only [Rs, mem_filter] at he he'
    exact h _ he.2.1 _ he'.2.1

theorem rs_cover (hC4 : C4 I) (A : Finset (Fin P × Fin L)) (Bi B : Finset (Fin L)) (sP : Finset (Fin P))
    (sL : Finset (Fin L)) :
    ∃ (CP : Finset (Fin P)) (CL : Finset (Fin L)), (∀ e ∈ Rs I A Bi B, e.1 ∈ CP ∨ e.2 ∈ CL) ∧
      CP.card + CL.card + (Rs I A Bi B).card ≤ (sP.filter (· ∈ (Rs I A Bi B).image Prod.fst)).card +
        (sL.filter (· ∈ (Rs I A Bi B).image Prod.snd)).card + ((Rs I A Bi B).filter (fun e => e.1 ∉ sP)).card +
        ((Rs I A Bi B).filter (fun e => e.2 ∉ sL)).card := by
  rcases rs_star I hC4 A Bi B with h | h
  · obtain ⟨C, hC, hb⟩ := star_fst _ h sP sL
    exact ⟨C, ∅, fun e he => Or.inl (hC e he), by rw [card_empty]; omega⟩
  · obtain ⟨C, hC, hb⟩ := star_snd _ h sP sL
    exact ⟨∅, C, fun e he => Or.inr (hC e he), by rw [card_empty]; omega⟩

theorem mem_rs_of {A : Finset (Fin P × Fin L)} (hA : ∀ e ∈ A, I e.1 e.2) {Bi B : Finset (Fin L)} {e : Fin P × Fin L} (he : e ∈ A)
    (hx : XP I B e.1) (hl : e.2 ∈ Bi) (hn : ¬ (XP I Bi e.1 ∧ XL Bi e.2)) : e ∈ Rs I A Bi B := by
  have hI : e.2 ∈ Lp I e.1 := (mem_Lp I).2 (hA e he)
  have hsub : Bi ⊆ Lp I e.1 := by
    by_contra hns
    apply hn
    refine ⟨⟨hns, fun hdis => disjoint_left.1 hdis hl hI⟩, hl, fun hBi => hns ?_⟩
    rw [hBi]
    exact singleton_subset_iff.2 hI
  exact mem_filter.2 ⟨he, hl, hsub, hx.1⟩

theorem world_pts (A : Finset (Fin P × Fin L)) (Bi Bj B : Finset (Fin L)) (hB : B = Bi ∪ Bj) (hne : Bi.Nonempty)
    (SPi : Finset (Fin P)) :
    (SPi.filter (fun p => B ⊆ Lp I p)).card + (SPi.filter (XP I Bi)).card +
      (SPi.filter (· ∈ (Rs I A Bi B).image Prod.fst)).card ≤ (SPi.filter (fun p => ¬ Disjoint Bi (Lp I p))).card := by
  have hsub : Bi ⊆ B := hB ▸ subset_union_left
  obtain ⟨x, hx⟩ := hne
  apply card3_le
  · intro p _ h hX
    exact hX.1 (hsub.trans h)
  · intro p _ h hr
    obtain ⟨e, he, rfl⟩ := mem_image.1 hr
    exact (mem_filter.1 he).2.2.2 h
  · intro p _ hX hr
    obtain ⟨e, he, rfl⟩ := mem_image.1 hr
    exact hX.1 (mem_filter.1 he).2.2.1
  · intro p _ h
    rcases h with h | h | h
    · exact fun hdis => disjoint_left.1 hdis hx (h (hsub hx))
    · exact h.2
    · obtain ⟨e, he, rfl⟩ := mem_image.1 h
      exact fun hdis => disjoint_left.1 hdis hx ((mem_filter.1 he).2.2.1 hx)

theorem world_lns (A : Finset (Fin P × Fin L)) (Bi Bj B : Finset (Fin L)) (hB : B = Bi ∪ Bj) (hd : Disjoint Bi Bj)
    (SLi : Finset (Fin L)) :
    (SLi.filter (fun l => l ∉ B)).card + (SLi.filter (XL Bi)).card +
      (SLi.filter (· ∈ (Rs I A Bj B).image Prod.snd)).card ≤ (SLi.filter (fun l => Bi ≠ {l})).card := by
  have hsi : Bi ⊆ B := hB ▸ subset_union_left
  have hsj : Bj ⊆ B := hB ▸ subset_union_right
  apply card3_le
  · intro l _ h hX
    exact h (hsi hX.1)
  · intro l _ h hr
    obtain ⟨e, he, rfl⟩ := mem_image.1 hr
    exact h (hsj (mem_filter.1 he).2.1)
  · intro l _ hX hr
    obtain ⟨e, he, rfl⟩ := mem_image.1 hr
    exact disjoint_left.1 hd hX.1 (mem_filter.1 he).2.1
  · intro l _ h
    rcases h with h | h | h
    · intro hBi
      exact h (hsi (by rw [hBi]; exact mem_singleton_self l))
    · exact h.2
    · obtain ⟨e, he, rfl⟩ := mem_image.1 h
      intro hBi
      exact disjoint_left.1 hd (by rw [hBi]; exact mem_singleton_self _) (mem_filter.1 he).2.1

theorem world_miss (A : Finset (Fin P × Fin L)) (Bi Bj B : Finset (Fin L)) (hB : B = Bi ∪ Bj) (hd : Disjoint Bi Bj)
    (SPi : Finset (Fin P)) (SLi : Finset (Fin L)) (Q : Fin P × Fin L → Prop) [DecidablePred Q]
    (hQ : ∀ e, ((XP I Bi e.1 ∧ XL Bi e.2) ∨ e ∈ Rs I A Bi B ∨ e ∈ Rs I A Bj B) → Q e) :
    (A.filter (fun e => ¬ Hit I Bi SPi SLi e ∧ ¬ Q e)).card + (A.filter (fun e => XP I Bi e.1 ∧ XL Bi e.2)).card +
      ((Rs I A Bi B).filter (fun e => e.1 ∉ SPi)).card + ((Rs I A Bj B).filter (fun e => e.2 ∉ SLi)).card ≤
      (A.filter (fun e => ¬ Hit I Bi SPi SLi e)).card := by
  unfold Rs
  rw [filter_filter, filter_filter]
  apply card4_le
  · intro e _ hp hq
    exact hp.2 (hQ e (Or.inl hq))
  · intro e hs hp hr
    exact hp.2 (hQ e (Or.inr (Or.inl (mem_filter.2 ⟨hs, hr.1⟩))))
  · intro e hs hp hu
    exact hp.2 (hQ e (Or.inr (Or.inr (mem_filter.2 ⟨hs, hu.1⟩))))
  · intro e _ hq hr
    exact hq.1.1 hr.1.2.1
  · intro e _ hq hu
    exact disjoint_left.1 hd hq.2.1 hu.1.1
  · intro e _ hr hu
    exact disjoint_left.1 hd hr.1.1 hu.1.1
  · intro e _ h
    rcases h with h | h | h | h
    · exact h.1
    · rintro (⟨-, h'⟩ | ⟨-, h'⟩)
      exacts [h.1.1 h', h' h.2.1]
    · rintro (⟨h', -⟩ | ⟨-, h'⟩)
      exacts [h.2 h', h' h.1.1]
    · rintro (⟨-, h'⟩ | ⟨h', -⟩)
      · exact h.1.2.2 (hB ▸ union_subset h' h.1.2.1)
      · exact h.2 h'

theorem miss_B (A : Finset (Fin P × Fin L)) (B1 B2 : Finset (Fin L)) (SP1 SP2 SP : Finset (Fin P))
    (SL1 SL2 SL : Finset (Fin L)) (hP : ∀ p, (p ∈ SP1 ∨ p ∈ SP2) → B1 ∪ B2 ⊆ Lp I p → p ∈ SP)
    (hL : ∀ l, (l ∈ SL1 ∨ l ∈ SL2) → l ∉ B1 ∪ B2 → l ∈ SL) (Q : Fin P × Fin L → Prop) [DecidablePred Q]
    (hQ : ∀ e ∈ A, (e ∈ Rs I A B1 (B1 ∪ B2) ∨ e ∈ Rs I A B2 (B1 ∪ B2)) → Q e) :
    (A.filter (fun e => ¬ Hit I (B1 ∪ B2) SP SL e)).card ≤ (A.filter Q).card +
      (A.filter (fun e => ¬ Hit I B1 SP1 SL1 e ∧ ¬ Q e)).card +
      (A.filter (fun e => ¬ Hit I B2 SP2 SL2 e ∧ ¬ Q e)).card := by
  have h1 := card_union_le (A.filter Q ∪ A.filter (fun e => ¬ Hit I B1 SP1 SL1 e ∧ ¬ Q e))
    (A.filter (fun e => ¬ Hit I B2 SP2 SL2 e ∧ ¬ Q e))
  have h2 := card_union_le (A.filter Q) (A.filter (fun e => ¬ Hit I B1 SP1 SL1 e ∧ ¬ Q e))
  refine le_trans (card_le_card ?_) (h1.trans (by omega))
  intro e he
  rw [mem_filter] at he
  simp only [mem_union, mem_filter]
  by_cases hq : Q e
  · exact Or.inl (Or.inl ⟨he.1, hq⟩)
  by_cases k1 : Hit I B1 SP1 SL1 e
  · by_cases k2 : Hit I B2 SP2 SL2 e
    · exfalso
      rcases k1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases k2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
      · exact he.2 (Or.inl ⟨hP _ (Or.inl a1) (union_subset b1 b2), union_subset b1 b2⟩)
      · by_cases hb : B2 ⊆ Lp I e.1
        · exact he.2 (Or.inl ⟨hP _ (Or.inl a1) (union_subset b1 hb), union_subset b1 hb⟩)
        by_cases hl : e.2 ∈ B1
        · exact hq (hQ e he.1 (Or.inl (mem_filter.2 ⟨he.1, hl, b1, fun h => hb (subset_union_right.trans h)⟩)))
        · have : e.2 ∉ B1 ∪ B2 := by rw [mem_union]; tauto
          exact he.2 (Or.inr ⟨hL _ (Or.inr a2) this, this⟩)
      · by_cases hb : B1 ⊆ Lp I e.1
        · exact he.2 (Or.inl ⟨hP _ (Or.inr a2) (union_subset hb b2), union_subset hb b2⟩)
        by_cases hl : e.2 ∈ B2
        · exact hq (hQ e he.1 (Or.inr (mem_filter.2 ⟨he.1, hl, b2, fun h => hb (subset_union_left.trans h)⟩)))
        · have : e.2 ∉ B1 ∪ B2 := by rw [mem_union]; tauto
          exact he.2 (Or.inr ⟨hL _ (Or.inl a1) this, this⟩)
      · have : e.2 ∉ B1 ∪ B2 := by rw [mem_union]; tauto
        exact he.2 (Or.inr ⟨hL _ (Or.inl a1) this, this⟩)
    · exact Or.inr ⟨he.1, k2, hq⟩
  · exact Or.inl (Or.inr ⟨he.1, k1, hq⟩)

theorem lemmaD (hC4 : C4 I) (A : Finset (Fin P × Fin L)) (hA : ∀ e ∈ A, I e.1 e.2) (B1 B2 : Finset (Fin L))
    (hd : Disjoint B1 B2) (h1 : B1.Nonempty) (h2 : B2.Nonempty) (SP1 SP2 : Finset (Fin P))
    (SL1 SL2 : Finset (Fin L)) (v1 : Valid I A B1 SP1 SL1) (v2 : Valid I A B2 SP2 SL2) :
    ∃ SP SL, Valid I A (B1 ∪ B2) SP SL ∧
      cost I A (B1 ∪ B2) SP SL ≤ cost I A B1 SP1 SL1 + cost I A B2 SP2 SL2 := by
  obtain ⟨CP1, CL1, hC1, hs1⟩ := rs_cover I hC4 A B1 (B1 ∪ B2) SP1 SL2
  obtain ⟨CP2, CL2, hC2, hs2⟩ := rs_cover I hC4 A B2 (B1 ∪ B2) SP2 SL1
  refine ⟨(SP1 ∪ SP2).filter (fun p => B1 ∪ B2 ⊆ Lp I p) ∪ SP1.filter (XP I B1) ∪ SP2.filter (XP I B2) ∪ CP1 ∪ CP2,
    (SL1 ∪ SL2).filter (fun l => l ∉ B1 ∪ B2) ∪ SL1.filter (XL B1) ∪ SL2.filter (XL B2) ∪ CL1 ∪ CL2, ?_, ?_⟩
  · intro e he hx hy
    rcases mem_union.1 hy.1 with hl | hl
    · by_cases hxx : XP I B1 e.1 ∧ XL B1 e.2
      · rcases v1 e he hxx.1 hxx.2 with h | h
        · left; simp only [mem_union, mem_filter]; tauto
        · right; simp only [mem_union, mem_filter]; tauto
      · rcases hC1 e (mem_rs_of I hA he hx hl hxx) with h | h
        · left; simp only [mem_union]; tauto
        · right; simp only [mem_union]; tauto
    · by_cases hxx : XP I B2 e.1 ∧ XL B2 e.2
      · rcases v2 e he hxx.1 hxx.2 with h | h
        · left; simp only [mem_union, mem_filter]; tauto
        · right; simp only [mem_union, mem_filter]; tauto
      · rcases hC2 e (mem_rs_of I hA he hx hl hxx) with h | h
        · left; simp only [mem_union]; tauto
        · right; simp only [mem_union]; tauto
  · unfold cost
    have hvP := (card_filter_le _ (fun p => ¬ Disjoint (B1 ∪ B2) (Lp I p))).trans
      (card_u5 ((SP1 ∪ SP2).filter (fun p => B1 ∪ B2 ⊆ Lp I p)) (SP1.filter (XP I B1)) (SP2.filter (XP I B2)) CP1 CP2)
    have hvL := (card_filter_le _ (fun l => B1 ∪ B2 ≠ {l})).trans
      (card_u5 ((SL1 ∪ SL2).filter (fun l => l ∉ B1 ∪ B2)) (SL1.filter (XL B1)) (SL2.filter (XL B2)) CL1 CL2)
    have hzP : ((SP1 ∪ SP2).filter (fun p => B1 ∪ B2 ⊆ Lp I p)).card ≤
        (SP1.filter (fun p => B1 ∪ B2 ⊆ Lp I p)).card + (SP2.filter (fun p => B1 ∪ B2 ⊆ Lp I p)).card := by
      rw [filter_union]; exact card_union_le _ _
    have hzL : ((SL1 ∪ SL2).filter (fun l => l ∉ B1 ∪ B2)).card ≤
        (SL1.filter (fun l => l ∉ B1 ∪ B2)).card + (SL2.filter (fun l => l ∉ B1 ∪ B2)).card := by
      rw [filter_union]; exact card_union_le _ _
    have hmB := miss_B I A B1 B2 SP1 SP2
      ((SP1 ∪ SP2).filter (fun p => B1 ∪ B2 ⊆ Lp I p) ∪ SP1.filter (XP I B1) ∪ SP2.filter (XP I B2) ∪ CP1 ∪ CP2)
      SL1 SL2 ((SL1 ∪ SL2).filter (fun l => l ∉ B1 ∪ B2) ∪ SL1.filter (XL B1) ∪ SL2.filter (XL B2) ∪ CL1 ∪ CL2)
      (fun p hp hz => by simp only [mem_union, mem_filter]; tauto)
      (fun l hl hz => by simp only [mem_union, mem_filter] at hz ⊢; tauto) (DD I A B1 B2)
      (fun e _ h => Or.inr (Or.inr h))
    have hDD : (A.filter (DD I A B1 B2)).card ≤ (A.filter (fun e => XP I B1 e.1 ∧ XL B1 e.2)).card +
        (A.filter (fun e => XP I B2 e.1 ∧ XL B2 e.2)).card + (Rs I A B1 (B1 ∪ B2)).card +
        (Rs I A B2 (B1 ∪ B2)).card := by
      have k1 := card_union_le (A.filter (fun e => XP I B1 e.1 ∧ XL B1 e.2) ∪
        A.filter (fun e => XP I B2 e.1 ∧ XL B2 e.2) ∪ Rs I A B1 (B1 ∪ B2)) (Rs I A B2 (B1 ∪ B2))
      have k2 := card_union_le (A.filter (fun e => XP I B1 e.1 ∧ XL B1 e.2) ∪
        A.filter (fun e => XP I B2 e.1 ∧ XL B2 e.2)) (Rs I A B1 (B1 ∪ B2))
      have k3 := card_union_le (A.filter (fun e => XP I B1 e.1 ∧ XL B1 e.2))
        (A.filter (fun e => XP I B2 e.1 ∧ XL B2 e.2))
      refine le_trans (card_le_card ?_) (k1.trans (by omega))
      intro e he
      rw [mem_filter] at he
      simp only [mem_union, mem_filter]
      unfold DD at he
      tauto
    have hB' : B1 ∪ B2 = B2 ∪ B1 := union_comm _ _
    have w1p := world_pts I A B1 B2 (B1 ∪ B2) rfl h1 SP1
    have w1l := world_lns I A B1 B2 (B1 ∪ B2) rfl hd SL1
    have w1m := world_miss I A B1 B2 (B1 ∪ B2) rfl hd SP1 SL1 (DD I A B1 B2) (fun e h => by unfold DD; tauto)
    have w2p := world_pts I A B2 B1 (B1 ∪ B2) hB' h2 SP2
    have w2l := world_lns I A B2 B1 (B1 ∪ B2) hB' hd.symm SL2
    have w2m := world_miss I A B2 B1 (B1 ∪ B2) hB' hd.symm SP2 SL2 (DD I A B1 B2) (fun e h => by unfold DD; tauto)
    omega

def edgeIn (e : Fin P × Fin L) : Fin (P + L) → Bool :=
  fun k => decide (k = Fin.castAdd L e.1 ∨ k = Fin.natAdd P e.2)

def negIn (m : Fin L) : Fin (P + L) → Bool :=
  fun k => decide ((∃ p : Fin P, k = Fin.castAdd L p ∧ ¬ I p m) ∨ k = Fin.natAdd P m)

omit [DecidableRel I] in
theorem edgeIn_castAdd (e : Fin P × Fin L) (p : Fin P) : edgeIn e (Fin.castAdd L p) = true ↔ p = e.1 := by
  unfold edgeIn
  rw [decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · exact Fin.ext (by simpa using congrArg Fin.val h)
    · have h' := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
      have := p.isLt
      omega
  · rintro rfl
    exact Or.inl rfl

omit [DecidableRel I] in
theorem edgeIn_natAdd (e : Fin P × Fin L) (l : Fin L) : edgeIn e (Fin.natAdd P l) = true ↔ l = e.2 := by
  unfold edgeIn
  rw [decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · have h' := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
      have := e.1.isLt
      omega
    · have h' := congrArg Fin.val h
      simp only [Fin.val_natAdd] at h'
      exact Fin.ext (by omega)
  · rintro rfl
    exact Or.inr rfl

theorem negIn_castAdd (m : Fin L) (p : Fin P) : negIn I m (Fin.castAdd L p) = false ↔ I p m := by
  unfold negIn
  rw [decide_eq_false_iff_not]
  constructor
  · intro h
    by_contra hI
    exact h (Or.inl ⟨p, rfl, hI⟩)
  · rintro hI (⟨q, hq, hq'⟩ | h)
    · have : p = q := Fin.ext (by simpa using congrArg Fin.val hq)
      exact hq' (this ▸ hI)
    · have h' := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
      have := p.isLt
      omega

theorem negIn_natAdd (m : Fin L) (l : Fin L) : negIn I m (Fin.natAdd P l) = false ↔ l ≠ m := by
  unfold negIn
  rw [decide_eq_false_iff_not]
  constructor
  · intro h hlm
    exact h (Or.inr (by rw [hlm]))
  · rintro hne (⟨q, hq, -⟩ | h)
    · have h' := congrArg Fin.val hq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
      have := q.isLt
      omega
    · have h' := congrArg Fin.val h
      simp only [Fin.val_natAdd] at h'
      exact hne (Fin.ext (by omega))

def PosF {n : ℕ} (φ : DMFormula n) : Prop :=
  DMFormula.rec (motive := fun _ => Prop) (fun _ c => c = true) (fun _ _ a b => a ∧ b) (fun _ _ a b => a ∧ b) φ

theorem inv (hC4 : C4 I) (φ : DMFormula (P + L)) (hpos : PosF φ) :
    ∀ (A : Finset (Fin P × Fin L)) (B : Finset (Fin L)), (∀ e ∈ A, I e.1 e.2) → B.Nonempty →
      (∀ e ∈ A, φ.eval (edgeIn e) = true) → (∀ m ∈ B, φ.eval (negIn I m) = false) →
      ∃ SP SL, Valid I A B SP SL ∧ cost I A B SP SL ≤ φ.leaves := by
  induction φ with
  | lit i c =>
    intro A B _ _ hrows hcols
    have hc : c = true := hpos
    subst hc
    have hev : ∀ x, (DMFormula.lit i true).eval x = x i := fun x => rfl
    simp only [hev] at hrows hcols
    show ∃ SP SL, Valid I A B SP SL ∧ cost I A B SP SL ≤ 1
    induction i using Fin.addCases with
    | left p =>
      have hsub : B ⊆ Lp I p := fun m hm => (mem_Lp I).2 ((negIn_castAdd I m p).1 (hcols m hm))
      have hrow : ∀ e ∈ A, e.1 = p := fun e he => ((edgeIn_castAdd e p).1 (hrows e he)).symm
      refine ⟨{p}, ∅, fun e he _ _ => Or.inl (by rw [hrow e he]; exact mem_singleton_self _), ?_⟩
      unfold cost
      have k1 : (({p} : Finset (Fin P)).filter (fun q => ¬ Disjoint B (Lp I q))).card ≤ 1 :=
        (card_filter_le _ _).trans (card_singleton p).le
      have k3 : (A.filter (fun e => ¬ Hit I B {p} ∅ e)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro e he hh
        apply hh
        left
        rw [hrow e he]
        exact ⟨mem_singleton_self _, hsub⟩
      simp only [filter_empty, card_empty]
      omega
    | right l =>
      have hnot : l ∉ B := fun hl => (negIn_natAdd I l l).1 (hcols l hl) rfl
      have hrow : ∀ e ∈ A, e.2 = l := fun e he => ((edgeIn_natAdd e l).1 (hrows e he)).symm
      refine ⟨∅, {l}, fun e he _ _ => Or.inr (by rw [hrow e he]; exact mem_singleton_self _), ?_⟩
      unfold cost
      have k2 : (({l} : Finset (Fin L)).filter (fun l' => B ≠ {l'})).card ≤ 1 :=
        (card_filter_le _ _).trans (card_singleton l).le
      have k3 : (A.filter (fun e => ¬ Hit I B ∅ {l} e)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro e he hh
        apply hh
        right
        rw [hrow e he]
        exact ⟨mem_singleton_self _, hnot⟩
      simp only [filter_empty, card_empty]
      omega
  | and a b iha ihb =>
    intro A B hA hB hrows hcols
    have hev : ∀ x, (DMFormula.and a b).eval x = (a.eval x && b.eval x) := fun x => rfl
    have hra : ∀ e ∈ A, a.eval (edgeIn e) = true := fun e he => by
      have := hrows e he
      rw [hev, Bool.and_eq_true] at this
      exact this.1
    have hrb : ∀ e ∈ A, b.eval (edgeIn e) = true := fun e he => by
      have := hrows e he
      rw [hev, Bool.and_eq_true] at this
      exact this.2
    have hb2 : ∀ m ∈ B.filter (fun m => ¬ a.eval (negIn I m) = false), b.eval (negIn I m) = false := by
      intro m hm
      rw [mem_filter] at hm
      have := hcols m hm.1
      rw [hev, Bool.and_eq_false_iff] at this
      exact this.resolve_left hm.2
    have hlv : (DMFormula.and a b).leaves = a.leaves + b.leaves := rfl
    rw [hlv]
    by_cases k1 : (B.filter (fun m => a.eval (negIn I m) = false)).Nonempty
    · by_cases k2 : (B.filter (fun m => ¬ a.eval (negIn I m) = false)).Nonempty
      · obtain ⟨SP1, SL1, v1, c1⟩ := iha hpos.1 A _ hA k1 hra (fun m hm => (mem_filter.1 hm).2)
        obtain ⟨SP2, SL2, v2, c2⟩ := ihb hpos.2 A _ hA k2 hrb hb2
        obtain ⟨SP, SL, v, c⟩ := lemmaD I hC4 A hA _ _ (disjoint_filter_filter_not B B _) k1 k2 SP1 SP2 SL1 SL2 v1 v2
        rw [filter_union_filter_not_eq] at v c
        exact ⟨SP, SL, v, by omega⟩
      · have : ∀ m ∈ B, a.eval (negIn I m) = false := fun m hm => by
          by_contra h
          exact k2 ⟨m, mem_filter.2 ⟨hm, h⟩⟩
        obtain ⟨SP, SL, v, c⟩ := iha hpos.1 A B hA hB hra this
        exact ⟨SP, SL, v, by omega⟩
    · have : ∀ m ∈ B, b.eval (negIn I m) = false := fun m hm => by
        by_cases h : a.eval (negIn I m) = false
        · exact absurd ⟨m, mem_filter.2 ⟨hm, h⟩⟩ k1
        · exact hb2 m (mem_filter.2 ⟨hm, h⟩)
      obtain ⟨SP, SL, v, c⟩ := ihb hpos.2 A B hA hB hrb this
      exact ⟨SP, SL, v, by omega⟩
  | or a b iha ihb =>
    intro A B hA hB hrows hcols
    have hev : ∀ x, (DMFormula.or a b).eval x = (a.eval x || b.eval x) := fun x => rfl
    have hca : ∀ m ∈ B, a.eval (negIn I m) = false := fun m hm => by
      have := hcols m hm
      rw [hev, Bool.or_eq_false_iff] at this
      exact this.1
    have hcb : ∀ m ∈ B, b.eval (negIn I m) = false := fun m hm => by
      have := hcols m hm
      rw [hev, Bool.or_eq_false_iff] at this
      exact this.2
    obtain ⟨SP1, SL1, v1, c1⟩ := iha hpos.1 (A.filter (fun e => a.eval (edgeIn e) = true)) B
      (fun e he => hA e (mem_filter.1 he).1) hB (fun e he => (mem_filter.1 he).2) hca
    obtain ⟨SP2, SL2, v2, c2⟩ := ihb hpos.2 (A.filter (fun e => ¬ a.eval (edgeIn e) = true)) B
      (fun e he => hA e (mem_filter.1 he).1) hB (fun e he => by
        rw [mem_filter] at he
        have := hrows e he.1
        rw [hev, Bool.or_eq_true] at this
        exact this.resolve_left he.2) hcb
    have hlv : (DMFormula.or a b).leaves = a.leaves + b.leaves := rfl
    rw [hlv]
    refine ⟨SP1 ∪ SP2, SL1 ∪ SL2, ?_, ?_⟩
    · intro e he hx hy
      by_cases h : a.eval (edgeIn e) = true
      · rcases v1 e (mem_filter.2 ⟨he, h⟩) hx hy with h' | h'
        exacts [Or.inl (mem_union_left _ h'), Or.inr (mem_union_left _ h')]
      · rcases v2 e (mem_filter.2 ⟨he, h⟩) hx hy with h' | h'
        exacts [Or.inl (mem_union_right _ h'), Or.inr (mem_union_right _ h')]
    · have := cost_or I A _ _ B SP1 SP2 SL1 SL2 (fun e he => by
        by_cases h : a.eval (edgeIn e) = true
        exacts [Or.inl (mem_filter.2 ⟨he, h⟩), Or.inr (mem_filter.2 ⟨he, h⟩)])
      omega

theorem main : ∀ (P L : ℕ) (I : Fin P → Fin L → Prop) [DecidableRel I]
    (φ : PEqualNP.MetaComplexity.DMFormula (P + L)),
    (∀ l l' : Fin L, l ≠ l' → ∀ p p' : Fin P, I p l → I p l' → I p' l → I p' l' → p = p') →
    (∀ l : Fin L, 2 ≤ (Finset.univ.filter (fun p : Fin P => I p l)).card) →
    (∀ p : Fin P, 2 ≤ (Finset.univ.filter (fun l : Fin L => I p l)).card) →
    PEqualNP.MetaComplexity.DMFormula.rec (motive := fun _ : PEqualNP.MetaComplexity.DMFormula (P + L) => Prop)
      (fun (_ : Fin (P + L)) (c : Bool) => c = true) (fun _ _ a b => a ∧ b) (fun _ _ a b => a ∧ b) φ →
    (∀ (p : Fin P) (l : Fin L), I p l →
      φ.eval (fun k => decide (k = Fin.castAdd L p ∨ k = Fin.natAdd P l)) = true) →
    (∀ m : Fin L,
      φ.eval (fun k => decide ((∃ p : Fin P, k = Fin.castAdd L p ∧ ¬ I p m) ∨ k = Fin.natAdd P m)) = false) →
    ∃ (TP : Finset (Fin P)) (TL : Finset (Fin L)),
      (∀ (p : Fin P) (l : Fin L), I p l → p ∈ TP ∨ l ∈ TL) ∧
      (Finset.univ.filter (fun f : Fin P × Fin L => I f.1 f.2)).card + TP.card + TL.card ≤ φ.leaves := by
  intro P L I _ φ hC4 hdL hdP hpos hedge hneg
  rcases Nat.eq_zero_or_pos L with hL0 | hLpos
  · subst hL0
    refine ⟨∅, ∅, fun _ l => l.elim0, ?_⟩
    have : (Finset.univ.filter (fun f : Fin P × Fin 0 => I f.1 f.2)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro f
      exact f.2.elim0
    rw [this]
    simp
  obtain ⟨SP, SL, hv, hc⟩ := inv I hC4 φ hpos (univ.filter (fun f : Fin P × Fin L => I f.1 f.2)) univ
    (fun e he => (mem_filter.1 he).2) ⟨⟨0, hLpos⟩, mem_univ _⟩ (fun e he => hedge e.1 e.2 (mem_filter.1 he).2)
    (fun m _ => hneg m)
  have hnz : ∀ p, ¬ (univ : Finset (Fin L)) ⊆ Lp I p := by
    intro p h
    have hall : ∀ l, I p l := fun l => (mem_Lp I).1 (h (mem_univ l))
    let l0 : Fin L := ⟨0, hLpos⟩
    obtain ⟨q, hq, hqp⟩ := exists_mem_ne
      (by have := hdL l0; omega : 1 < (univ.filter (fun q : Fin P => I q l0)).card) p
    obtain ⟨l', hl', hl'0⟩ := exists_mem_ne
      (by have := hdP q; omega : 1 < (univ.filter (fun l : Fin L => I q l)).card) l0
    exact hqp (hC4 l0 l' (Ne.symm hl'0) q p (mem_filter.1 hq).2 (mem_filter.1 hl').2 (hall l0) (hall l'))
  have hnd : ∀ p, ¬ Disjoint (univ : Finset (Fin L)) (Lp I p) := by
    intro p hdis
    obtain ⟨l, hl⟩ : (Lp I p).Nonempty := card_pos.1 (by have := hdP p; unfold Lp; omega)
    exact disjoint_left.1 hdis (mem_univ l) hl
  have hns : ∀ l : Fin L, (univ : Finset (Fin L)) ≠ {l} := by
    intro l h
    obtain ⟨p, -⟩ := card_pos.1 (by have := hdL l; omega : 0 < (univ.filter (fun p : Fin P => I p l)).card)
    have k := hdP p
    have k' : (univ.filter (fun l' : Fin L => I p l')).card ≤ 1 := by
      rw [← card_singleton l, ← h]
      exact card_filter_le _ _
    omega
  refine ⟨SP, SL, fun p l hpl => hv (p, l) (mem_filter.2 ⟨mem_univ _, hpl⟩) ⟨hnz p, hnd p⟩ ⟨mem_univ _, hns l⟩, ?_⟩
  unfold cost at hc
  have e3 : (univ.filter (fun f : Fin P × Fin L => I f.1 f.2)).filter (fun e => ¬ Hit I univ SP SL e) =
      univ.filter (fun f : Fin P × Fin L => I f.1 f.2) :=
    filter_true_of_mem (fun e _ => by
      rintro (⟨-, h⟩ | ⟨-, h⟩)
      exacts [hnz _ h, h (mem_univ _)])
  rw [filter_true_of_mem (fun p _ => hnd p), filter_true_of_mem (fun l _ => hns l), e3] at hc
  omega

end LiftLean.KW2908

end PEqualNP.Outside.L_meta_2908

theorem PEqualNP.Outside.L_meta_2908 : ∀ (P L : ℕ) (I : Fin P → Fin L → Prop) [DecidableRel I] (φ : PEqualNP.MetaComplexity.DMFormula (P + L)),
  (∀ l l' : Fin L, l ≠ l' → ∀ p p' : Fin P, I p l → I p l' → I p' l → I p' l' → p = p') →
  (∀ l : Fin L, 2 ≤ (Finset.univ.filter (fun p : Fin P => I p l)).card) →
  (∀ p : Fin P, 2 ≤ (Finset.univ.filter (fun l : Fin L => I p l)).card) →
  PEqualNP.MetaComplexity.DMFormula.rec (motive := fun _ : PEqualNP.MetaComplexity.DMFormula (P + L) => Prop)
    (fun (_ : Fin (P + L)) (c : Bool) => c = true) (fun _ _ a b => a ∧ b) (fun _ _ a b => a ∧ b) φ →
  (∀ (p : Fin P) (l : Fin L), I p l →
    φ.eval (fun k => decide (k = Fin.castAdd L p ∨ k = Fin.natAdd P l)) = true) →
  (∀ m : Fin L,
    φ.eval (fun k => decide ((∃ p : Fin P, k = Fin.castAdd L p ∧ ¬ I p m) ∨ k = Fin.natAdd P m)) = false) →
  ∃ (TP : Finset (Fin P)) (TL : Finset (Fin L)),
    (∀ (p : Fin P) (l : Fin L), I p l → p ∈ TP ∨ l ∈ TL) ∧
    (Finset.univ.filter (fun f : Fin P × Fin L => I f.1 f.2)).card + TP.card + TL.card ≤ φ.leaves :=
  PEqualNP.Outside.L_meta_2908.LiftLean.KW2908.main
