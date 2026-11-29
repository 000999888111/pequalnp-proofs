import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_677

private def vec {m : ℕ} (A : Finset (Fin m)) (a b : Fin 3) : Fin m → Fin 3 :=
  fun s => if s ∈ A then a else b

private lemma fin3_ne_pair (a b c y : Fin 3) :
    a ≠ b → c ≠ a → c ≠ b → y ≠ c → y = a ∨ y = b := by
  revert a b c y; decide

private lemma fin3_exists_third (a b : Fin 3) : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fin3_eq_of_ne_add (x y : Fin 3) :
    (∀ δ : Fin 3, δ ≠ 0 → x ≠ y + δ) → x = y := by
  intro h
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  revert x y h1 h2; decide

private lemma vec_range {m : ℕ} {f : (Fin m → Fin 3) → Fin 3}
    (hadj : ∀ u v : Fin m → Fin 3, (∀ s, u s ≠ v s) → f u ≠ f v)
    (hdiag : ∀ j : Fin 3, f (fun _ => j) = j)
    (A : Finset (Fin m)) {a b : Fin 3} (hab : a ≠ b) :
    f (vec A a b) = a ∨ f (vec A a b) = b := by
  rcases fin3_exists_third a b with ⟨c, hca, hcb⟩
  have hne : ∀ s, vec A a b s ≠ c := by
    intro s; simp only [vec]; split_ifs <;> [exact hca.symm; exact hcb.symm]
  have hfc : f (vec A a b) ≠ c := by
    have h := hadj (vec A a b) (fun _ => c) hne
    rwa [hdiag c] at h
  exact fin3_ne_pair a b c (f (vec A a b)) hab hca hcb hfc

private lemma uab_mono_cycle {m : ℕ} {f : (Fin m → Fin 3) → Fin 3}
    (hadj : ∀ u v : Fin m → Fin 3, (∀ s, u s ≠ v s) → f u ≠ f v)
    (hdiag : ∀ j : Fin 3, f (fun _ => j) = j)
    {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {A B : Finset (Fin m)} (hsub : A ⊆ B)
    (hA : f (vec A a b) = a) : f (vec B c a) = c := by
  have hne : ∀ s, vec A a b s ≠ vec B c a s := by
    intro s
    simp only [vec]
    by_cases hsA : s ∈ A
    · simp [hsA, hsub hsA, hac]
    · by_cases hsB : s ∈ B
      · simp [hsA, hsB, hbc]
      · simp [hsA, hsB, hab.symm]
  have hneq : f (vec A a b) ≠ f (vec B c a) := hadj _ _ hne
  rw [hA] at hneq
  rcases vec_range hadj hdiag B hac.symm with h1 | h2
  · exact h1
  · exact absurd h2.symm hneq

private lemma uab_compl {m : ℕ} {f : (Fin m → Fin 3) → Fin 3}
    (hadj : ∀ u v : Fin m → Fin 3, (∀ s, u s ≠ v s) → f u ≠ f v)
    (hdiag : ∀ j : Fin 3, f (fun _ => j) = j)
    {a b : Fin 3} (hab : a ≠ b) (A : Finset (Fin m)) :
    f (vec Aᶜ a b) = a ↔ f (vec A a b) ≠ a := by
  have heq : vec Aᶜ a b = vec A b a := by ext s; simp [vec]
  rw [heq]
  have hne : ∀ s, vec A a b s ≠ vec A b a s := by
    intro s; simp only [vec]; split_ifs <;> [exact hab; exact hab.symm]
  have hneq : f (vec A a b) ≠ f (vec A b a) := hadj _ _ hne
  rcases vec_range hadj hdiag A hab with h1 | h2 <;>
    rcases vec_range hadj hdiag A hab.symm with h3 | h4
  · simp [h1, h3, hab.symm]
  · exact absurd (h1.trans h4.symm) hneq
  · exact absurd (h2.trans h3.symm) hneq
  · simp [h2, h4, hab.symm]

private lemma uab_swap_iff {m : ℕ} {f : (Fin m → Fin 3) → Fin 3}
    (hadj : ∀ u v : Fin m → Fin 3, (∀ s, u s ≠ v s) → f u ≠ f v)
    (hdiag : ∀ j : Fin 3, f (fun _ => j) = j)
    {a b : Fin 3} (hab : a ≠ b) (A : Finset (Fin m)) :
    f (vec A b a) = b ↔ f (vec A a b) = a := by
  have hne : ∀ s, vec A a b s ≠ vec A b a s := by
    intro s; simp only [vec]; split_ifs <;> [exact hab; exact hab.symm]
  have hneq : f (vec A a b) ≠ f (vec A b a) := hadj _ _ hne
  rcases vec_range hadj hdiag A hab with ha | hb <;>
    rcases vec_range hadj hdiag A hab.symm with hb2 | ha2
  · exact ⟨fun _ => ha, fun _ => hb2⟩
  · exact absurd (ha.trans ha2.symm) hneq
  · exact absurd (hb.trans hb2.symm) hneq
  · exact ⟨fun h => absurd (ha2.symm.trans h) hab, fun h => absurd (hb.symm.trans h) hab.symm⟩

private lemma triangle_pow_unique_proj {m : ℕ} {f : (Fin m → Fin 3) → Fin 3}
    (hadj : ∀ u v : Fin m → Fin 3, (∀ s, u s ≠ v s) → f u ≠ f v)
    (hdiag : ∀ j : Fin 3, f (fun _ => j) = j) :
    ∃! s : Fin m, ∀ u, f u = u s := by
  let U : Finset (Fin m) → Prop := fun A => f (vec A 0 1) = 0
  have hU_02 : ∀ A, f (vec A 0 2) = 0 ↔ U A := by
    intro A
    have h1 := uab_swap_iff hadj hdiag (by decide : (2 : Fin 3) ≠ 0) A
    rw [h1]
    constructor
    · intro h
      have h2 := uab_mono_cycle hadj hdiag (by decide : (2 : Fin 3) ≠ 0) (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1) (Finset.Subset.refl A) h
      exact uab_mono_cycle hadj hdiag (by decide : (1 : Fin 3) ≠ 2) (by decide : (2 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 0) (Finset.Subset.refl A) h2
    · intro h
      exact uab_mono_cycle hadj hdiag (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2) (Finset.Subset.refl A) h
  have hU_12 : ∀ A, U A → f (vec A 1 2) = 1 := by
    intro A hA
    have h2 := uab_mono_cycle hadj hdiag (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2) (Finset.Subset.refl A) hA
    exact uab_mono_cycle hadj hdiag (by decide : (2 : Fin 3) ≠ 0) (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1) (Finset.Subset.refl A) h2
  have hU_all : ∀ a b : Fin 3, a ≠ b → ∀ A, U A → f (vec A a b) = a := by
    intro a b hab A hA
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact hA
    · exact (hU_02 A).mpr hA
    · exact (uab_swap_iff hadj hdiag (by decide : (0 : Fin 3) ≠ 1) A).mpr hA
    · exact absurd rfl hab
    · exact hU_12 A hA
    · exact uab_mono_cycle hadj hdiag (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2) (Finset.Subset.refl A) hA
    · exact (uab_swap_iff hadj hdiag (by decide : (1 : Fin 3) ≠ 2) A).mpr (hU_12 A hA)
    · exact absurd rfl hab
  have hU_empty : ¬ U ∅ := by
    have h : vec (∅ : Finset (Fin m)) 0 1 = fun _ => 1 := by ext s; simp [vec]
    dsimp [U]; rw [h, hdiag 1]; decide
  have hU_univ : U Finset.univ := by
    have h : vec (Finset.univ : Finset (Fin m)) 0 1 = fun _ => 0 := by ext s; simp [vec]
    dsimp [U]; rw [h, hdiag 0]
  have hU_compl : ∀ A, U Aᶜ ↔ ¬ U A := fun A => uab_compl hadj hdiag (by decide) A
  have hU_inter : ∀ A B, U A → U B → U (A ∩ B) := by
    intro A B hA hB
    let p : Fin m → Fin 3 := fun s => if s ∉ A then 0 else if s ∉ B then 1 else 2
    have hpA : ∀ s, p s ≠ vec A 0 1 s := by
      intro s; dsimp [p, vec]; by_cases hsA : s ∈ A <;> by_cases hsB : s ∈ B <;> simp [hsA, hsB]
    have hpB : ∀ s, p s ≠ vec B 1 2 s := by
      intro s; dsimp [p, vec]; by_cases hsA : s ∈ A <;> by_cases hsB : s ∈ B <;> simp [hsA, hsB]
    have hpAB : ∀ s, p s ≠ vec (A ∩ B) 0 2 s := by
      intro s; dsimp [p, vec]; by_cases hsA : s ∈ A <;> by_cases hsB : s ∈ B <;> simp [hsA, hsB]
    have fp0 : f p ≠ 0 := by
      have h := hadj p (vec A 0 1) hpA
      rwa [show f (vec A 0 1) = 0 from hA] at h
    have fp1 : f p ≠ 1 := by
      have h := hadj p (vec B 1 2) hpB
      rwa [hU_12 B hB] at h
    have fp2 : f p = 2 := by
      generalize f p = y at fp0 fp1
      fin_cases y <;> simp_all
    have hneq : f (vec (A ∩ B) 0 2) ≠ 2 := by
      have h := hadj (vec (A ∩ B) 0 2) p (fun s => (hpAB s).symm)
      rwa [fp2] at h
    rcases vec_range hadj hdiag (A ∩ B) (by decide : (0 : Fin 3) ≠ 2) with h0 | h2
    · exact (hU_02 (A ∩ B)).mp h0
    · exact absurd h2 hneq
  have hex_s : ∃ s : Fin m, U {s} := by
    by_contra hnone
    push Not at hnone
    have hcomp : ∀ T : Finset (Fin m), U (Finset.univ \ T) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simpa using hU_univ
      | @insert a T ha ih =>
        have heq : Finset.univ \ insert a T = (Finset.univ \ T) ∩ ({a} : Finset (Fin m))ᶜ := by
          ext x; simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_compl, Finset.mem_singleton]
          tauto
        rw [heq]
        exact hU_inter _ _ ih ((hU_compl {a}).mpr (hnone a))
    have hbad := hcomp Finset.univ
    rw [Finset.sdiff_self] at hbad
    exact hU_empty hbad
  rcases hex_s with ⟨s, hs⟩
  refine ⟨s, ?_, ?_⟩
  · intro u
    let c := u s
    let A := Finset.univ.filter (fun i => u i = c)
    have hsA : {s} ⊆ A := by
      intro i hi
      rw [Finset.mem_singleton] at hi
      subst hi
      simp [A, c]
    have hUA : U A := by
      have h2 := uab_mono_cycle hadj hdiag (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2) hsA hs
      have h3 := uab_mono_cycle hadj hdiag (by decide : (2 : Fin 3) ≠ 0) (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1) (Finset.Subset.refl A) h2
      exact uab_mono_cycle hadj hdiag (by decide : (1 : Fin 3) ≠ 2) (by decide : (2 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 0) (Finset.Subset.refl A) h3
    have hne : ∀ a : Fin 3, a ≠ c → f u ≠ a := by
      intro a hac
      have hadj_ua : ∀ i, u i ≠ vec A a c i := by
        intro i
        simp only [vec, A, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h
        · rw [h]; exact hac.symm
        · exact h
      have h := hadj u (vec A a c) hadj_ua
      rwa [hU_all a c hac A hUA] at h
    by_contra hne_c
    exact hne (f u) hne_c rfl
  · intro s' hs'
    by_contra hne_s
    let u : Fin m → Fin 3 := fun i => if i = s then 0 else 1
    have hu1 : f u = 0 := by
      have hne : ∀ a : Fin 3, a ≠ 0 → f u ≠ a := by
        intro a ha
        let A := Finset.univ.filter (fun i => u i = (0 : Fin 3))
        have hsA : {s} ⊆ A := by
          intro i hi; rw [Finset.mem_singleton] at hi; subst hi; simp [A, u]
        have hUA : U A := by
          have h2 := uab_mono_cycle hadj hdiag (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2) hsA hs
          have h3 := uab_mono_cycle hadj hdiag (by decide : (2 : Fin 3) ≠ 0) (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1) (Finset.Subset.refl A) h2
          exact uab_mono_cycle hadj hdiag (by decide : (1 : Fin 3) ≠ 2) (by decide : (2 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 0) (Finset.Subset.refl A) h3
        have hadj_ua : ∀ i, u i ≠ vec A a 0 i := by
          intro i; simp only [vec, A, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h
          · rw [h]; exact ha.symm
          · exact h
        have h := hadj u (vec A a 0) hadj_ua
        rwa [hU_all a 0 ha A hUA] at h
      by_contra hne0
      exact hne (f u) hne0 rfl
    have hu2 : f u = 1 := by
      rw [hs' u]
      simp [u, hne_s]
    have h01 : (0 : Fin 3) = 1 := hu1.symm.trans hu2
    revert h01; decide

private lemma gadget_iff {r m : ℕ} (τ : Fin m → (Fin r → Fin 3))
    (σ : Equiv.Perm (Fin 3)) (z : Fin r → Fin 3)
    (f : (Fin m → Fin 3) → Fin 3) :
    ((∀ u v : Fin m → Fin 3, (∀ s, u s ≠ v s) → f u ≠ f v) ∧
     (∀ j k : Fin 3, j ≠ k → f (fun _ => j) ≠ σ k) ∧
     (∀ j : Fin r, ∀ δ : Fin 3, δ ≠ 0 → z j ≠ f (fun s => τ s j + δ))) ↔
    (∃ s : Fin m, (∀ j, z j = σ (τ s j)) ∧ f = fun u => σ (u s)) := by
  constructor
  · rintro ⟨hadj, hdiag_ne, hiface⟩
    have hdiag : ∀ j : Fin 3, σ.symm (f (fun _ => j)) = j := by
      intro j
      by_contra hne
      exact hdiag_ne j (σ.symm (f (fun _ => j))) (Ne.symm hne) (by simp)
    have hadj' : ∀ u v : Fin m → Fin 3, (∀ s, u s ≠ v s) → σ.symm (f u) ≠ σ.symm (f v) := by
      intro u v huv h
      exact hadj u v huv (σ.symm.injective h)
    obtain ⟨s, hs, _⟩ := triangle_pow_unique_proj hadj' hdiag
    refine ⟨s, ?_, ?_⟩
    · intro j
      apply σ.symm.injective
      apply fin3_eq_of_ne_add
      intro δ hδ hbad
      apply hiface j δ hδ
      have hfu : f (fun s' => τ s' j + δ) = σ (τ s j + δ) := by
        apply σ.symm.injective
        simpa using hs (fun s' => τ s' j + δ)
      rw [hfu]
      have hbad' : z j = σ (τ s j + δ) := by
        have := congrArg σ hbad
        simpa using this
      exact hbad'
    · funext u
      apply σ.symm.injective
      simpa using hs u
  · rintro ⟨s, hz, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro u v huv
      exact σ.injective.ne (huv s)
    · intro j k hjk
      exact σ.injective.ne hjk
    · intro j δ hδ
      rw [hz j]
      apply σ.injective.ne
      intro hbad
      have h0 : δ = 0 := by
        have h := congrArg (fun t => t - τ s j) hbad
        simpa using h.symm
      exact hδ h0

private lemma gadget_unique_s {r m : ℕ} (τ : Fin m → (Fin r → Fin 3))
    (hτ : Function.Injective τ) (σ : Equiv.Perm (Fin 3)) (z : Fin r → Fin 3)
    {s₁ s₂ : Fin m} (h₁ : ∀ j, z j = σ (τ s₁ j)) (h₂ : ∀ j, z j = σ (τ s₂ j)) :
    s₁ = s₂ := by
  apply hτ
  funext j
  apply σ.injective
  exact (h₁ j).symm.trans (h₂ j)

private def enterRel (x : Fin 2 → Fin 3) : Bool :=
  (x 0 == 0 && x 1 == 0) || (x 0 == 0 && x 1 == 1) || (x 0 == 2 && x 1 == 2)

private def pinRel (target : Fin 3) (x : Fin 2 → Fin 3) : Bool :=
  x 0 == 0 || x 0 == 2 || (x 0 == 1 && x 1 == target)

private def initRel (x : Fin 2 → Fin 3) : Bool :=
  (x 0 == 0 && x 1 == 0) || (x 0 == 1 && x 1 == 1) || (x 0 == 2 && x 1 == 0)

private def bitRel (aBit dBit : Bool) (x : Fin 4 → Fin 3) : Bool :=
  (x 0 == 0 || x 0 == 1) &&
  let t : Fin 3 := if (if x 0 == 0 then aBit else dBit) then 1 else 0
  (x 1 == 0 && x 2 == 0 && x 3 == 0) ||
  (x 1 == 2 && (x 2 == 0 || x 2 == 1) && x 3 == 2) ||
  (x 1 == 1 && ((x 2 == 0 && t == 0 && x 3 == 1) ||
                (x 2 == 1 && t == 1 && x 3 == 1) ||
                (x 2 == 0 && t == 1 && x 3 == 2)))

private def exitRel (x : Fin 3 → Fin 3) : Bool :=
  (x 0 == 0 && x 1 == 0 && x 2 == 0) ||
  (x 0 == 1 && x 1 == 2 && x 2 == 2) ||
  (x 0 == 2 && x 1 == 0 && x 2 == 2)

private lemma enterRel_card : (Finset.univ.filter (fun x => enterRel x = true)).card = 3 := by decide
private lemma pinRel_card (target : Fin 3) : (Finset.univ.filter (fun x => pinRel target x = true)).card = 7 := by
  fin_cases target <;> decide
private lemma initRel_card : (Finset.univ.filter (fun x => initRel x = true)).card = 3 := by decide
private lemma bitRel_card_pos (aBit dBit : Bool) : 0 < (Finset.univ.filter (fun x => bitRel aBit dBit x = true)).card := by
  fin_cases aBit <;> fin_cases dBit <;> decide
private lemma bitRel_card_le (aBit dBit : Bool) : (Finset.univ.filter (fun x => bitRel aBit dBit x = true)).card ≤ 10 := by
  fin_cases aBit <;> fin_cases dBit <;> decide
private lemma exitRel_card : (Finset.univ.filter (fun x => exitRel x = true)).card = 3 := by decide

private noncomputable def enumSet {r : ℕ} (S : Finset (Fin r → Fin 3)) :
    Fin S.card → (Fin r → Fin 3) :=
  fun s => (S.equivFin.symm s).1

private lemma enumSet_inj {r : ℕ} (S : Finset (Fin r → Fin 3)) :
    Function.Injective (enumSet S) := by
  intro s₁ s₂ h
  apply S.equivFin.symm.injective
  exact Subtype.ext h

private lemma enumSet_mem {r : ℕ} (S : Finset (Fin r → Fin 3)) (x : Fin r → Fin 3) :
    (∃ s : Fin S.card, enumSet S s = x) ↔ x ∈ S := by
  constructor
  · rintro ⟨s, rfl⟩
    exact (S.equivFin.symm s).2
  · intro hx
    refine ⟨S.equivFin ⟨x, hx⟩, ?_⟩
    simp [enumSet]

private def mkSymmGraph {α : Type*} (R : α → α → Prop) : SimpleGraph α where
  Adj u v := u ≠ v ∧ (R u v ∨ R v u)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private lemma trivial_k4_impossible :
    ∀ c : Fin 8 → Fin 3, ¬ (∀ x y : Fin 8, 4 ≤ x.1 → 4 ≤ y.1 → x ≠ y → c x ≠ c y) := by
  intro c hc
  have h45 := hc 4 5 (by decide) (by decide) (by decide)
  have h46 := hc 4 6 (by decide) (by decide) (by decide)
  have h47 := hc 4 7 (by decide) (by decide) (by decide)
  have h56 := hc 5 6 (by decide) (by decide) (by decide)
  have h57 := hc 5 7 (by decide) (by decide) (by decide)
  have h67 := hc 6 7 (by decide) (by decide) (by decide)
  generalize c 4 = a at h45 h46 h47
  generalize c 5 = b at h45 h56 h57
  generalize c 6 = d at h46 h56 h67
  generalize c 7 = e at h47 h57 h67
  revert a b d e h45 h46 h47 h56 h57 h67; decide

private lemma degenerate_case (C : ℕ) (hC : 70000 ≤ C) (t k b : ℕ)
    (row : Fin k → (Fin t → Fin 3)) (a d : Fin k → ℕ)
    (hbd : ∀ i, a i < 2 ^ b ∧ d i < 2 ^ b)
    (hdeg : k = 0 ∨ b = 0) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    let V := Fin t
    let Word := V → Fin 3
    let rename := fun (σ : Equiv.Perm (Fin 3)) (x : Word) (v : V) => σ (x v)
    let cnt := fun (h : ℕ) (G : SimpleGraph (V ⊕ Fin h)) (x : Word) =>
      (Finset.univ.filter (fun y : Fin h → Fin 3 =>
        let c : V ⊕ Fin h → Fin 3 := Sum.elim x y
        ∀ v w, G.Adj v w → c v ≠ c w)).card
    let swap := fun (h : ℕ) (G H : SimpleGraph (V ⊕ Fin h)) =>
      ∃ p : Fin 4 ↪ Fin h,
        let edge := fun (i j : Fin 4) (v w : V ⊕ Fin h) =>
          (v = Sum.inr (p i) ∧ w = Sum.inr (p j)) ∨
          (v = Sum.inr (p j) ∧ w = Sum.inr (p i))
        ∀ v w, ((G.Adj v w ∧ ¬ H.Adj v w) ↔ edge 0 1 v w) ∧
          ((H.Adj v w ∧ ¬ G.Adj v w) ↔ edge 2 3 v w)
    let narrow := fun (h limit : ℕ) (G H : SimpleGraph (V ⊕ Fin h)) =>
      let E := fun v w => G.Adj v w ∨ H.Adj v w
      (∀ u v : V, ¬ E (.inl u) (.inl v)) ∧
      ∃ (l : ℕ) (B : Fin l → Finset (Fin h)), h + l ≤ limit ∧
        (∀ v, ∃ i, v ∈ B i) ∧
        (∀ u v : Fin h, E (.inr u) (.inr v) → ∃ i, u ∈ B i ∧ v ∈ B i) ∧
        (∀ i j k, i ≤ j → j ≤ k → ∀ v, v ∈ B i → v ∈ B k → v ∈ B j) ∧
        (∀ i, (B i).card ≤ C ∧ (Finset.univ.filter (fun u : V =>
          ∃ v ∈ B i, E (.inl u) (.inr v))).card ≤ 1)
    let value := fun (w : Fin k → ℕ) (x : Word) =>
      Finset.univ.sum (fun i => w i *
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => rename σ (row i) = x)).card)
    ∃ (h : ℕ) (G H : SimpleGraph (V ⊕ Fin h)), swap h G H ∧
      narrow h (C * (1 + k * (t+b+1))) G H ∧
      cnt h G = value a ∧ cnt h H = value d := by
  classical
  let baseR : Fin t ⊕ Fin 8 → Fin t ⊕ Fin 8 → Prop := fun u v =>
    ∃ x y : Fin 8, u = .inr x ∧ v = .inr y ∧ 4 ≤ x.1 ∧ 4 ≤ y.1 ∧ x ≠ y
  let rawG : Fin t ⊕ Fin 8 → Fin t ⊕ Fin 8 → Prop := fun u v =>
    baseR u v ∨ (u = .inr 0 ∧ v = .inr 1)
  let rawH : Fin t ⊕ Fin 8 → Fin t ⊕ Fin 8 → Prop := fun u v =>
    baseR u v ∨ (u = .inr 2 ∧ v = .inr 3)
  let G := mkSymmGraph rawG
  let H := mkSymmGraph rawH
  refine ⟨8, G, H, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨Fin.castAdd 4, fun x y h => Fin.ext (by simpa using congrArg Fin.val h)⟩, ?_⟩
    dsimp only
    intro v w
    constructor
    · constructor
      · rintro ⟨⟨hne, hr⟩, hnh⟩
        rcases hr with h | h
        · rcases h with ⟨x, y, hx, hy, hx4, hy4, hxy⟩ | ⟨rfl, rfl⟩
          · exact False.elim (hnh ⟨hne, Or.inl (Or.inl ⟨x, y, hx, hy, hx4, hy4, hxy⟩)⟩)
          · exact Or.inl ⟨rfl, rfl⟩
        · rcases h with ⟨x, y, hx, hy, hx4, hy4, hxy⟩ | ⟨rfl, rfl⟩
          · exact False.elim (hnh ⟨hne, Or.inr (Or.inl ⟨x, y, hx, hy, hx4, hy4, hxy⟩)⟩)
          · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · refine ⟨⟨by simp, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩, ?_⟩
          rintro ⟨_, h⟩
          rcases h with ⟨⟨x, y, hx, hy, hx4, hy4, _⟩ | ⟨h2, _⟩⟩ | ⟨⟨x, y, hx, hy, hx4, hy4, _⟩ | ⟨h2, _⟩⟩
          · cases hx; cases hy; exact absurd hx4 (by decide)
          · cases h2
          · cases hx; cases hy; exact absurd hy4 (by decide)
          · cases h2
        · refine ⟨⟨by simp, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, ?_⟩
          rintro ⟨_, h⟩
          rcases h with ⟨⟨x, y, hx, hy, hx4, hy4, _⟩ | ⟨_, h3⟩⟩ | ⟨⟨x, y, hx, hy, hx4, hy4, _⟩ | ⟨_, h3⟩⟩
          · cases hx; cases hy; exact absurd hy4 (by decide)
          · cases h3
          · cases hx; cases hy; exact absurd hx4 (by decide)
          · cases h3
    · constructor
      · rintro ⟨⟨hne, hr⟩, hng⟩
        rcases hr with h | h
        · rcases h with ⟨x, y, hx, hy, hx4, hy4, hxy⟩ | ⟨rfl, rfl⟩
          · exact False.elim (hng ⟨hne, Or.inl (Or.inl ⟨x, y, hx, hy, hx4, hy4, hxy⟩)⟩)
          · exact Or.inl ⟨rfl, rfl⟩
        · rcases h with ⟨x, y, hx, hy, hx4, hy4, hxy⟩ | ⟨rfl, rfl⟩
          · exact False.elim (hng ⟨hne, Or.inr (Or.inl ⟨x, y, hx, hy, hx4, hy4, hxy⟩)⟩)
          · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · refine ⟨⟨by simp, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩, ?_⟩
          rintro ⟨_, h⟩
          rcases h with ⟨⟨x, y, hx, hy, hx4, hy4, _⟩ | ⟨h0, _⟩⟩ | ⟨⟨x, y, hx, hy, hx4, hy4, _⟩ | ⟨h0, _⟩⟩
          · cases hx; cases hy; exact absurd hx4 (by decide)
          · cases h0
          · cases hx; cases hy; exact absurd hy4 (by decide)
          · cases h0
        · refine ⟨⟨by simp, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, ?_⟩
          rintro ⟨_, h⟩
          rcases h with ⟨⟨x, y, hx, hy, hx4, hy4, _⟩ | ⟨_, h1⟩⟩ | ⟨⟨x, y, hx, hy, hx4, hy4, _⟩ | ⟨_, h1⟩⟩
          · cases hx; cases hy; exact absurd hy4 (by decide)
          · cases h1
          · cases hx; cases hy; exact absurd hx4 (by decide)
          · cases h1
  · have hno_inl : ∀ (u : Fin t) (w : Fin t ⊕ Fin 8), ¬ (G.Adj (.inl u) w ∨ H.Adj (.inl u) w) := by
      intro u w hE
      dsimp only [G, H, mkSymmGraph] at hE
      rcases hE with ⟨_, h⟩ | ⟨_, h⟩ <;>
        rcases h with (⟨_, _, hx, hy, _⟩ | ⟨hx, hy⟩) | (⟨_, _, hx, hy, _⟩ | ⟨hx, hy⟩) <;>
        first | exact absurd hx (by simp) | exact absurd hy (by simp)
    refine ⟨fun u v => hno_inl u (.inl v), 1, fun _ => Finset.univ, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : 9 ≤ C := by omega
      have h2 : C ≤ C * (1 + k * (t + b + 1)) := Nat.le_mul_of_pos_right C (by omega)
      exact le_trans h1 h2
    · intro v; exact ⟨0, Finset.mem_univ v⟩
    · intro u v _; exact ⟨0, Finset.mem_univ u, Finset.mem_univ v⟩
    · intro i j l _ _ v _ _; exact Finset.mem_univ v
    · intro i
      refine ⟨by simp only [Finset.card_univ, Fintype.card_fin]; omega, ?_⟩
      apply Finset.card_le_one.mpr
      intro u₁ hu₁
      simp only [Finset.mem_filter] at hu₁
      rcases hu₁.2 with ⟨v, _, hE⟩
      exact False.elim (hno_inl u₁ (.inr v) hE)
  · funext x
    have hzero_a : ∀ i : Fin k, a i = 0 := by
      intro i
      rcases hdeg with rfl | rfl
      · exact Fin.elim0 i
      · have := (hbd i).1; simpa using this
    dsimp only
    rw [Finset.sum_eq_zero (fun i _ => by simp [hzero_a i])]
    rw [Finset.card_eq_zero]
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hy
    apply trivial_k4_impossible y
    intro p q hp hq hpq
    exact hy (.inr p) (.inr q) ⟨fun h => hpq (Sum.inr.inj h), Or.inl (Or.inl ⟨p, q, rfl, rfl, hp, hq, hpq⟩)⟩
  · funext x
    have hzero_d : ∀ i : Fin k, d i = 0 := by
      intro i
      rcases hdeg with rfl | rfl
      · exact Fin.elim0 i
      · have := (hbd i).2; simpa using this
    dsimp only
    rw [Finset.sum_eq_zero (fun i _ => by simp [hzero_d i])]
    rw [Finset.card_eq_zero]
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hy
    apply trivial_k4_impossible y
    intro p q hp hq hpq
    exact hy (.inr p) (.inr q) ⟨fun h => hpq (Sum.inr.inj h), Or.inl (Or.inl ⟨p, q, rfl, rfl, hp, hq, hpq⟩)⟩

private def aBit (k b : ℕ) (a : Fin k → ℕ) (i : Fin k) (j : Fin b) : Bool :=
  decide ((a i / 2 ^ (b - 1 - j.1)) % 2 = 1)

private def dBit (k b : ℕ) (d : Fin k → ℕ) (i : Fin k) (j : Fin b) : Bool :=
  decide ((d i / 2 ^ (b - 1 - j.1)) % 2 = 1)

private def enterSet : Finset (Fin 2 → Fin 3) :=
  Finset.univ.filter (fun x => enterRel x = true)

private def pinSet (target : Fin 3) : Finset (Fin 2 → Fin 3) :=
  Finset.univ.filter (fun x => pinRel target x = true)

private def initSet : Finset (Fin 2 → Fin 3) :=
  Finset.univ.filter (fun x => initRel x = true)

private def bitSet (k b : ℕ) (a d : Fin k → ℕ) (i : Fin k) (j : Fin b) : Finset (Fin 4 → Fin 3) :=
  Finset.univ.filter (fun x => bitRel (aBit k b a i j) (dBit k b d i j) x = true)

private def exitSet : Finset (Fin 3 → Fin 3) :=
  Finset.univ.filter (fun x => exitRel x = true)

private def mBit (k b : ℕ) (a d : Fin k → ℕ) (i : Fin k) (j : Fin b) : ℕ :=
  (bitSet k b a d i j).card

private abbrev Skel (k b : ℕ) :=
  Fin 3 ⊕ Fin 4 ⊕ Fin (k + 1) ⊕ Fin k ⊕ (Fin k × Fin (b + 1)) ⊕ (Fin k × Fin b)

private abbrev Gad (t k b : ℕ) (row : Fin k → (Fin t → Fin 3)) (a d : Fin k → ℕ) :=
  (Fin k × (Fin enterSet.card → Fin 3)) ⊕
  ((i : Fin k) × (v : Fin t) × (Fin (pinSet (row i v)).card → Fin 3)) ⊕
  (Fin k × (Fin initSet.card → Fin 3)) ⊕
  ((i : Fin k) × (j : Fin b) × (Fin (mBit k b a d i j) → Fin 3)) ⊕
  (Fin k × (Fin exitSet.card → Fin 3))

private abbrev Node (t k b : ℕ) (row : Fin k → (Fin t → Fin 3)) (a d : Fin k → ℕ) :=
  Skel k b ⊕ Gad t k b row a d

private abbrev vPal {t k b : ℕ} {row : Fin k → (Fin t → Fin 3)} {a d : Fin k → ℕ}
    (c : Fin 3) : Node t k b row a d := .inl (.inl c)
private abbrev vP {t k b : ℕ} {row : Fin k → (Fin t → Fin 3)} {a d : Fin k → ℕ}
    (idx : Fin 4) : Node t k b row a d := .inl (.inr (.inl idx))
private abbrev vPhase {t k b : ℕ} {row : Fin k → (Fin t → Fin 3)} {a d : Fin k → ℕ}
    (i : Fin (k + 1)) : Node t k b row a d := .inl (.inr (.inr (.inl i)))
private abbrev vMid {t k b : ℕ} {row : Fin k → (Fin t → Fin 3)} {a d : Fin k → ℕ}
    (i : Fin k) : Node t k b row a d := .inl (.inr (.inr (.inr (.inl i))))
private abbrev vCmp {t k b : ℕ} {row : Fin k → (Fin t → Fin 3)} {a d : Fin k → ℕ}
    (i : Fin k) (j : Fin (b + 1)) : Node t k b row a d := .inl (.inr (.inr (.inr (.inr (.inl (i, j))))))
private abbrev vGuess {t k b : ℕ} {row : Fin k → (Fin t → Fin 3)} {a d : Fin k → ℕ}
    (i : Fin k) (j : Fin b) : Node t k b row a d := .inl (.inr (.inr (.inr (.inr (.inr (i, j))))))

private abbrev vEnter {t k b : ℕ} {row : Fin k → (Fin t → Fin 3)} {a d : Fin k → ℕ}
    (i : Fin k) (u : Fin enterSet.card → Fin 3) : Node t k b row a d := .inr (.inl (i, u))
private abbrev vPin {t k b : ℕ} {row : Fin k → (Fin t → Fin 3)} {a d : Fin k → ℕ}
    (i : Fin k) (v : Fin t) (u : Fin (pinSet (row i v)).card → Fin 3) : Node t k b row a d :=
  .inr (.inr (.inl ⟨i, v, u⟩))
private abbrev vInit {t k b : ℕ} {row : Fin k → (Fin t → Fin 3)} {a d : Fin k → ℕ}
    (i : Fin k) (u : Fin initSet.card → Fin 3) : Node t k b row a d := .inr (.inr (.inr (.inl (i, u))))
private abbrev vBit {t k b : ℕ} {row : Fin k → (Fin t → Fin 3)} {a d : Fin k → ℕ}
    (i : Fin k) (j : Fin b) (u : Fin (mBit k b a d i j) → Fin 3) : Node t k b row a d :=
  .inr (.inr (.inr (.inr (.inl ⟨i, j, u⟩))))
private abbrev vExit {t k b : ℕ} {row : Fin k → (Fin t → Fin 3)} {a d : Fin k → ℕ}
    (i : Fin k) (u : Fin exitSet.card → Fin 3) : Node t k b row a d := .inr (.inr (.inr (.inr (.inr (i, u)))))

private noncomputable def gadgetEdge {t k b : ℕ} {row : Fin k → (Fin t → Fin 3)} {a d : Fin k → ℕ}
    {r m : ℕ} (τ : Fin m → (Fin r → Fin 3))
    (iface : Fin r → (Fin t ⊕ Node t k b row a d))
    (mkV : (Fin m → Fin 3) → Node t k b row a d)
    (x y : Fin t ⊕ Node t k b row a d) : Prop :=
  (∃ u v : Fin m → Fin 3, (∀ s, u s ≠ v s) ∧ x = .inr (mkV u) ∧ y = .inr (mkV v)) ∨
  (∃ j c : Fin 3, j ≠ c ∧ x = .inr (mkV (fun _ => j)) ∧ y = .inr (vPal c)) ∨
  (∃ (j : Fin r) (δ : Fin 3), δ ≠ 0 ∧ x = iface j ∧ y = .inr (mkV (fun s => τ s j + δ)))

private noncomputable def rawEdge (t k b : ℕ) (row : Fin k → (Fin t → Fin 3)) (a d : Fin k → ℕ)
    (x y : Fin t ⊕ Node t k b row a d) : Prop :=
  (∃ c₁ c₂ : Fin 3, c₁ ≠ c₂ ∧ x = .inr (vPal c₁) ∧ y = .inr (vPal c₂)) ∨
  (x = .inr (vP 0) ∧ (y = .inr (vPal 1) ∨ y = .inr (vPal 2))) ∨
  (x = .inr (vP 2) ∧ (y = .inr (vPal 1) ∨ y = .inr (vPal 2))) ∨
  (x = .inr (vP 1) ∧ y = .inr (vPal 2)) ∨
  (x = .inr (vP 3) ∧ y = .inr (vPal 2)) ∨
  (x = .inr (vP 1) ∧ y = .inr (vP 3)) ∨
  (x = .inr (vPhase 0) ∧ (y = .inr (vPal 1) ∨ y = .inr (vPal 2))) ∨
  (x = .inr (vPhase ⟨k, Nat.lt_succ_self k⟩) ∧ (y = .inr (vPal 0) ∨ y = .inr (vPal 1))) ∨
  (∃ i : Fin k, gadgetEdge (enumSet enterSet) ![.inr (vPhase i.castSucc), .inr (vMid i)] (vEnter i) x y) ∨
  (∃ (i : Fin k) (v : Fin t), gadgetEdge (enumSet (pinSet (row i v))) ![.inr (vMid i), .inl v] (vPin i v) x y) ∨
  (∃ i : Fin k, gadgetEdge (enumSet initSet) ![.inr (vMid i), .inr (vCmp i 0)] (vInit i) x y) ∨
  (∃ (i : Fin k) (j : Fin b), gadgetEdge (enumSet (bitSet k b a d i j))
    ![.inr (vP 3), .inr (vCmp i j.castSucc), .inr (vGuess i j), .inr (vCmp i j.succ)] (vBit i j) x y) ∨
  (∃ i : Fin k, gadgetEdge (enumSet exitSet) ![.inr (vMid i), .inr (vCmp i (Fin.last b)), .inr (vPhase i.succ)] (vExit i) x y)

private noncomputable def graphG (t k b : ℕ) (row : Fin k → (Fin t → Fin 3)) (a d : Fin k → ℕ) :
    SimpleGraph (Fin t ⊕ Node t k b row a d) :=
  mkSymmGraph (fun x y => rawEdge t k b row a d x y ∨ (x = .inr (vP 0) ∧ y = .inr (vP 1)))

private noncomputable def graphH (t k b : ℕ) (row : Fin k → (Fin t → Fin 3)) (a d : Fin k → ℕ) :
    SimpleGraph (Fin t ⊕ Node t k b row a d) :=
  mkSymmGraph (fun x y => rawEdge t k b row a d x y ∨ (x = .inr (vP 2) ∧ y = .inr (vP 3)))

private def bagS (t b : ℕ) : ℕ := t + b + 3
private def bagL (t k b : ℕ) : ℕ := k * bagS t b

private def inBag (t k b : ℕ) (row : Fin k → (Fin t → Fin 3)) (a d : Fin k → ℕ)
    (q : ℕ) (w : Node t k b row a d) : Bool :=
  let S := bagS t b
  let l := bagL t k b
  match w with
  | .inl (.inl _) => true
  | .inl (.inr (.inl idx)) => if idx == 3 then true else decide (q = 0)
  | .inl (.inr (.inr (.inl i))) =>
      if i.1 == 0 then decide (q = 0)
      else if i.1 < k then decide (i.1 * S - 1 ≤ q ∧ q ≤ i.1 * S)
      else decide (q = l - 1)
  | .inl (.inr (.inr (.inr (.inl i)))) => decide (i.1 * S ≤ q ∧ q ≤ i.1 * S + S - 1)
  | .inl (.inr (.inr (.inr (.inr (.inl (i, j)))))) =>
      decide (i.1 * S + t + 1 + j.1 ≤ q ∧ q ≤ i.1 * S + t + 2 + j.1)
  | .inl (.inr (.inr (.inr (.inr (.inr (i, j)))))) => decide (q = i.1 * S + t + 2 + j.1)
  | .inr (.inl (i, _)) => decide (q = i.1 * S)
  | .inr (.inr (.inl ⟨i, v, _⟩)) => decide (q = i.1 * S + 1 + v.1)
  | .inr (.inr (.inr (.inl (i, _)))) => decide (q = i.1 * S + t + 1)
  | .inr (.inr (.inr (.inr (.inl ⟨i, j, _⟩)))) => decide (q = i.1 * S + t + 2 + j.1)
  | .inr (.inr (.inr (.inr (.inr (i, _))))) => decide (q = i.1 * S + t + 2 + b)

private lemma node_card_bound (t k b : ℕ) (row : Fin k → (Fin t → Fin 3)) (a d : Fin k → ℕ) :
    Fintype.card (Node t k b row a d) + bagL t k b ≤ 70000 * (1 + k * (t + b + 1)) := by
  have h1 : Fintype.card (Node t k b row a d) =
      3 + 4 + (k + 1) + k + k * (b + 1) + k * b +
      (k * 27 + (∑ i : Fin k, ∑ v : Fin t, 3 ^ (pinSet (row i v)).card) + k * 27 +
        (∑ i : Fin k, ∑ j : Fin b, 3 ^ mBit k b a d i j) + k * 27) := by
    simp only [Node, Skel, Gad, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
      Fintype.card_pi, Fintype.card_fin]
    have hE : (3 : ℕ) ^ enterSet.card = 27 := by rw [enterSet, enterRel_card]; norm_num
    have hI : (3 : ℕ) ^ initSet.card = 27 := by rw [initSet, initRel_card]; norm_num
    have hX : (3 : ℕ) ^ exitSet.card = 27 := by rw [exitSet, exitRel_card]; norm_num
    simp only [hE, hI, hX, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hpin : (∑ i : Fin k, ∑ v : Fin t, (3 : ℕ) ^ (pinSet (row i v)).card) = 2187 * (k * t) := by
    have hp : ∀ i v, (3 : ℕ) ^ (pinSet (row i v)).card = 2187 := by
      intro i v; rw [pinSet, pinRel_card (row i v)]; norm_num
    simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hbit : (∑ i : Fin k, ∑ j : Fin b, (3 : ℕ) ^ mBit k b a d i j) ≤ 59049 * (k * b) := by
    have hb_le : ∀ i j, (3 : ℕ) ^ mBit k b a d i j ≤ 3 ^ 10 := by
      intro i j
      exact Nat.pow_le_pow_right (by decide) (bitRel_card_le _ _)
    calc (∑ i : Fin k, ∑ j : Fin b, (3 : ℕ) ^ mBit k b a d i j)
        ≤ ∑ _i : Fin k, ∑ _j : Fin b, (3 : ℕ) ^ 10 :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hb_le i j))
      _ = 59049 * (k * b) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  have hL : bagL t k b = k * t + k * b + 3 * k := by
    simp only [bagL, bagS]; ring
  rw [h1, hpin, hL]
  have hmul1 : 70000 * (1 + k * (t + b + 1)) = 70000 + 70000 * k + 70000 * (k * t) + 70000 * (k * b) := by ring
  rw [hmul1]
  have hkb : k * (b + 1) = k * b + k := by ring
  omega

private lemma rawEdge_not_p0_p1 (t k b : ℕ) (row : Fin k → (Fin t → Fin 3)) (a d : Fin k → ℕ) :
    ¬ rawEdge t k b row a d (.inr (vP 0)) (.inr (vP 1)) ∧
    ¬ rawEdge t k b row a d (.inr (vP 1)) (.inr (vP 0)) ∧
    ¬ rawEdge t k b row a d (.inr (vP 2)) (.inr (vP 3)) ∧
    ¬ rawEdge t k b row a d (.inr (vP 3)) (.inr (vP 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · intro h
    rcases h with ⟨c₁, c₂, _, hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ |
        ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨i, hg⟩ | ⟨i, v, hg⟩ | ⟨i, hg⟩ | ⟨i, j, hg⟩ | ⟨i, hg⟩
    · cases hx
    · rcases hy with hy | hy <;> cases hy
    · rcases hy with hy | hy <;> cases hy
    · cases hy
    · cases hy
    · exfalso; simp only [vP, Sum.inr.injEq, Sum.inl.injEq] at hx hy; revert hx hy; decide
    · cases hx
    · cases hx
    · rcases hg with ⟨_, _, _, _, hy⟩ | ⟨_, _, _, _, hy⟩ | ⟨_, _, _, _, hy⟩ <;> cases hy
    · rcases hg with ⟨_, _, _, _, hy⟩ | ⟨_, _, _, _, hy⟩ | ⟨_, _, _, _, hy⟩ <;> cases hy
    · rcases hg with ⟨_, _, _, _, hy⟩ | ⟨_, _, _, _, hy⟩ | ⟨_, _, _, _, hy⟩ <;> cases hy
    · rcases hg with ⟨_, _, _, _, hy⟩ | ⟨_, _, _, _, hy⟩ | ⟨_, _, _, _, hy⟩ <;> cases hy
    · rcases hg with ⟨_, _, _, _, hy⟩ | ⟨_, _, _, _, hy⟩ | ⟨_, _, _, _, hy⟩ <;> cases hy

private lemma main_swap (t k b : ℕ) (row : Fin k → (Fin t → Fin 3)) (a d : Fin k → ℕ)
    (h : ℕ) (e : Node t k b row a d ≃ Fin h) :
    let lift := Equiv.sumCongr (Equiv.refl (Fin t)) e
    let G := (graphG t k b row a d).comap lift.symm
    let H := (graphH t k b row a d).comap lift.symm
    ∃ p : Fin 4 ↪ Fin h,
      let edge := fun (i j : Fin 4) (v w : Fin t ⊕ Fin h) =>
        (v = Sum.inr (p i) ∧ w = Sum.inr (p j)) ∨
        (v = Sum.inr (p j) ∧ w = Sum.inr (p i))
      ∀ v w, ((G.Adj v w ∧ ¬ H.Adj v w) ↔ edge 0 1 v w) ∧
        ((H.Adj v w ∧ ¬ G.Adj v w) ↔ edge 2 3 v w) := by
  intro lift G H
  have hnot := rawEdge_not_p0_p1 t k b row a d
  let p : Fin 4 ↪ Fin h := ⟨fun idx => e (vP idx), fun idx₁ idx₂ hidx =>
    Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (e.injective hidx)))⟩
  refine ⟨p, ?_⟩
  dsimp only
  intro v w
  have hl_p : ∀ idx : Fin 4, lift.symm (.inr (p idx)) = .inr (vP idx) := by
    intro idx
    change lift.symm (.inr (e (vP idx))) = .inr (vP idx)
    simp [lift]
  constructor
  · constructor
    · rintro ⟨⟨hne, hrG⟩, hnH⟩
      have hne' : lift.symm v ≠ lift.symm w := hne
      rcases hrG with (hr | ⟨hv, hw⟩) | (hr | ⟨hv, hw⟩)
      · exact False.elim (hnH ⟨hne', Or.inl (Or.inl hr)⟩)
      · left
        refine ⟨?_, ?_⟩
        · apply lift.symm.injective; rw [hv, hl_p 0]
        · apply lift.symm.injective; rw [hw, hl_p 1]
      · exact False.elim (hnH ⟨hne', Or.inr (Or.inl hr)⟩)
      · right
        refine ⟨?_, ?_⟩
        · apply lift.symm.injective; rw [hw, hl_p 1]
        · apply lift.symm.injective; rw [hv, hl_p 0]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨⟨?_, Or.inl (Or.inr ⟨hl_p 0, hl_p 1⟩)⟩, ?_⟩
        · intro h01; exact absurd (p.injective (Sum.inr.inj (lift.symm.injective h01))) (by decide)
        · rintro ⟨_, hH⟩
          rw [hl_p 0, hl_p 1] at hH
          rcases hH with (hr | ⟨h0, _⟩) | (hr | ⟨_, h0⟩)
          · exact hnot.1 hr
          · cases h0
          · exact hnot.2.1 hr
          · cases h0
      · refine ⟨⟨?_, Or.inr (Or.inr ⟨hl_p 0, hl_p 1⟩)⟩, ?_⟩
        · intro h10; exact absurd (p.injective (Sum.inr.inj (lift.symm.injective h10))) (by decide)
        · rintro ⟨_, hH⟩
          rw [hl_p 1, hl_p 0] at hH
          rcases hH with (hr | ⟨h1, _⟩) | (hr | ⟨_, h1⟩)
          · exact hnot.2.1 hr
          · cases h1
          · exact hnot.1 hr
          · cases h1
  · constructor
    · rintro ⟨⟨hne, hrH⟩, hnG⟩
      have hne' : lift.symm v ≠ lift.symm w := hne
      rcases hrH with (hr | ⟨hv, hw⟩) | (hr | ⟨hv, hw⟩)
      · exact False.elim (hnG ⟨hne', Or.inl (Or.inl hr)⟩)
      · left
        refine ⟨?_, ?_⟩
        · apply lift.symm.injective; rw [hv, hl_p 2]
        · apply lift.symm.injective; rw [hw, hl_p 3]
      · exact False.elim (hnG ⟨hne', Or.inr (Or.inl hr)⟩)
      · right
        refine ⟨?_, ?_⟩
        · apply lift.symm.injective; rw [hw, hl_p 3]
        · apply lift.symm.injective; rw [hv, hl_p 2]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨⟨?_, Or.inl (Or.inr ⟨hl_p 2, hl_p 3⟩)⟩, ?_⟩
        · intro h23; exact absurd (p.injective (Sum.inr.inj (lift.symm.injective h23))) (by decide)
        · rintro ⟨_, hG⟩
          rw [hl_p 2, hl_p 3] at hG
          rcases hG with (hr | ⟨h2, _⟩) | (hr | ⟨_, h2⟩)
          · exact hnot.2.2.1 hr
          · cases h2
          · exact hnot.2.2.2 hr
          · cases h2
      · refine ⟨⟨?_, Or.inr (Or.inr ⟨hl_p 2, hl_p 3⟩)⟩, ?_⟩
        · intro h32; exact absurd (p.injective (Sum.inr.inj (lift.symm.injective h32))) (by decide)
        · rintro ⟨_, hG⟩
          rw [hl_p 3, hl_p 2] at hG
          rcases hG with (hr | ⟨h3, _⟩) | (hr | ⟨_, h3⟩)
          · exact hnot.2.2.2 hr
          · cases h3
          · exact hnot.2.2.1 hr
          · cases h3

private def witnessQ (t k b : ℕ) (row : Fin k → (Fin t → Fin 3)) (a d : Fin k → ℕ)
    (w : Node t k b row a d) : ℕ :=
  let S := bagS t b
  let l := bagL t k b
  match w with
  | .inl (.inl _) => 0
  | .inl (.inr (.inl _)) => 0
  | .inl (.inr (.inr (.inl i))) =>
      if i.1 = 0 then 0 else if i.1 < k then i.1 * S else l - 1
  | .inl (.inr (.inr (.inr (.inl i)))) => i.1 * S
  | .inl (.inr (.inr (.inr (.inr (.inl (i, j)))))) => i.1 * S + t + 1 + j.1
  | .inl (.inr (.inr (.inr (.inr (.inr (i, j)))))) => i.1 * S + t + 2 + j.1
  | .inr (.inl (i, _)) => i.1 * S
  | .inr (.inr (.inl ⟨i, v, _⟩)) => i.1 * S + 1 + v.1
  | .inr (.inr (.inr (.inl (i, _)))) => i.1 * S + t + 1
  | .inr (.inr (.inr (.inr (.inl ⟨i, j, _⟩)))) => i.1 * S + t + 2 + j.1
  | .inr (.inr (.inr (.inr (.inr (i, _))))) => i.1 * S + t + 2 + b

private lemma witnessQ_lt (t k b : ℕ) (hk : 0 < k) (hb : 0 < b)
    (row : Fin k → (Fin t → Fin 3)) (a d : Fin k → ℕ) (w : Node t k b row a d) :
    witnessQ t k b row a d w < bagL t k b := by
  have hS : 4 ≤ bagS t b := by simp only [bagS]; omega
  have hL : 0 < bagL t k b := Nat.mul_pos hk (by omega)
  rcases w with (c | idx | i | i | ⟨i, j⟩ | ⟨i, j⟩) |
      (⟨i, _⟩ | ⟨i, v, _⟩ | ⟨i, _⟩ | ⟨i, j, _⟩ | ⟨i, _⟩) <;>
    simp only [witnessQ, bagL, bagS] at *
  · exact hL
  · exact hL
  · split_ifs with h0 hk'
    · exact hL
    · exact Nat.mul_lt_mul_of_pos_right hk' (by omega)
    · exact Nat.sub_lt hL (by omega)
  · have hi : i.1 < k := i.2
    have hmul : i.1 * (t + b + 3) + (t + b + 3) ≤ k * (t + b + 3) := by
      have := Nat.mul_le_mul_right (t + b + 3) (Nat.succ_le_of_lt hi)
      simpa [Nat.succ_mul] using this
    omega
  · have hi := i.2; have hj := j.2
    have hmul : (i.1 + 1) * (t + b + 3) ≤ k * (t + b + 3) := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · have hi := i.2; have hj := j.2
    have hmul : (i.1 + 1) * (t + b + 3) ≤ k * (t + b + 3) := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · have hi := i.2
    exact Nat.mul_lt_mul_of_pos_right hi (by omega)
  · have hi := i.2; have hv := v.2
    have hmul : (i.1 + 1) * (t + b + 3) ≤ k * (t + b + 3) := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · have hi := i.2
    have hmul : (i.1 + 1) * (t + b + 3) ≤ k * (t + b + 3) := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · have hi := i.2; have hj := j.2
    have hmul : (i.1 + 1) * (t + b + 3) ≤ k * (t + b + 3) := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · have hi := i.2
    have hmul : (i.1 + 1) * (t + b + 3) ≤ k * (t + b + 3) := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

private lemma inBag_witnessQ (t k b : ℕ) (_hk : 0 < k) (_hb : 0 < b)
    (row : Fin k → (Fin t → Fin 3)) (a d : Fin k → ℕ) (w : Node t k b row a d) :
    inBag t k b row a d (witnessQ t k b row a d w) w = true := by
  have hS : 4 ≤ bagS t b := by simp only [bagS]; omega
  rcases w with (c | idx | i | i | ⟨i, j⟩ | ⟨i, j⟩) |
      (⟨i, _⟩ | ⟨i, v, _⟩ | ⟨i, _⟩ | ⟨i, j, _⟩ | ⟨i, _⟩) <;>
    dsimp only [inBag, witnessQ]
  · split_ifs <;> decide
  · by_cases h0 : i.1 = 0 <;> by_cases hk' : i.1 < k <;>
      simp [h0, hk', bagS]
  · rw [decide_eq_true_eq]; exact ⟨le_refl _, by simp only [bagS]; omega⟩
  · rw [decide_eq_true_eq]; omega
  all_goals rw [decide_eq_true_eq]

private lemma inBag_card_bound (t k b : ℕ) (hk : 0 < k) (hb : 0 < b)
    (row : Fin k → (Fin t → Fin 3)) (a d : Fin k → ℕ) (q : ℕ) :
    (Finset.univ.filter (fun w : Node t k b row a d => inBag t k b row a d q w = true)).card ≤ 70000 := by
  let S := bagS t b
  have hS : 4 ≤ S := by simp only [S, bagS]; omega
  rw [Finset.card_filter]
  simp only [Node, Skel, Gad, Fintype.sum_sum_type]
  have hpal : (∑ c : Fin 3, if inBag t k b row a d q (vPal c) = true then 1 else 0) ≤ 3 := by
    calc _ ≤ ∑ _c : Fin 3, 1 := Finset.sum_le_sum (fun _ _ => by split_ifs <;> omega)
      _ = 3 := by simp
  have hp : (∑ idx : Fin 4, if inBag t k b row a d q (vP idx) = true then 1 else 0) ≤ 4 := by
    calc _ ≤ ∑ _idx : Fin 4, 1 := Finset.sum_le_sum (fun _ _ => by split_ifs <;> omega)
      _ = 4 := by simp
  have hphase : (∑ i : Fin (k + 1), if inBag t k b row a d q (vPhase i) = true then 1 else 0) ≤ 1 := by
    rw [← Finset.card_filter]
    apply Finset.card_le_one.mpr
    intro i₁ hi₁ i₂ hi₂
    rw [Finset.mem_filter] at hi₁ hi₂
    have hi₁' := hi₁.2; have hi₂' := hi₂.2
    dsimp only [inBag] at hi₁' hi₂'
    have hbd_i : ∀ i : Fin (k + 1),
        (if (i.1 == 0) = true then decide (q = 0)
         else if i.1 < k then decide (i.1 * bagS t b - 1 ≤ q ∧ q ≤ i.1 * bagS t b)
         else decide (q = bagL t k b - 1)) = true →
        i.1 * S ≤ q + 1 ∧ q ≤ i.1 * S := by
      intro i hi
      dsimp only [S]
      split_ifs at hi with h0 hk'
      · simp only [beq_iff_eq] at h0; simp only [decide_eq_true_eq] at hi; rw [h0, hi]; omega
      · simp only [decide_eq_true_eq] at hi; omega
      · simp only [decide_eq_true_eq] at hi
        simp only [beq_iff_eq] at h0
        have hik : i.1 = k := by have := i.2; omega
        rw [hik]; rw [bagL] at hi
        have hkS : 1 ≤ k * bagS t b := Nat.mul_pos hk (by omega)
        omega
    have h1 := hbd_i i₁ hi₁'
    have h2 := hbd_i i₂ hi₂'
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : i₁.1 * S + S ≤ i₂.1 * S := by
        calc i₁.1 * S + S = (i₁.1 + 1) * S := by ring
          _ ≤ i₂.1 * S := Nat.mul_le_mul_right S hlt
      omega
    · have : i₂.1 * S + S ≤ i₁.1 * S := by
        calc i₂.1 * S + S = (i₂.1 + 1) * S := by ring
          _ ≤ i₁.1 * S := Nat.mul_le_mul_right S hgt
      omega
  have hmid : (∑ i : Fin k, if inBag t k b row a d q (vMid i) = true then 1 else 0) ≤ 1 := by
    rw [← Finset.card_filter]
    apply Finset.card_le_one.mpr
    intro i₁ hi₁ i₂ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, inBag, decide_eq_true_eq] at hi₁ hi₂
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : i₁.1 * bagS t b + bagS t b ≤ i₂.1 * bagS t b := by
        calc i₁.1 * bagS t b + bagS t b = (i₁.1 + 1) * bagS t b := by ring
          _ ≤ i₂.1 * bagS t b := Nat.mul_le_mul_right (bagS t b) hlt
      omega
    · have : i₂.1 * bagS t b + bagS t b ≤ i₁.1 * bagS t b := by
        calc i₂.1 * bagS t b + bagS t b = (i₂.1 + 1) * bagS t b := by ring
          _ ≤ i₁.1 * bagS t b := Nat.mul_le_mul_right (bagS t b) hgt
      omega
  have hcmp : (∑ p : Fin k × Fin (b + 1), if inBag t k b row a d q (vCmp p.1 p.2) = true then 1 else 0) ≤ 2 := by
    rw [← Finset.card_filter]
    let i₀ : Fin k := ⟨min (k - 1) (q / S), by omega⟩
    let j₁ : Fin (b + 1) := ⟨min b (q % S - (t + 1)), by omega⟩
    let j₂ : Fin (b + 1) := ⟨min b (q % S - (t + 2)), by omega⟩
    calc (Finset.univ.filter (fun p : Fin k × Fin (b + 1) => inBag t k b row a d q (vCmp p.1 p.2) = true)).card
        ≤ ({(i₀, j₁), (i₀, j₂)} : Finset (Fin k × Fin (b + 1))).card := by
          apply Finset.card_le_card
          rintro ⟨i, j⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, inBag, decide_eq_true_eq] at hp
          have hq_lo : i.1 * S ≤ q := by dsimp only [S]; omega
          have hq_hi : q < (i.1 + 1) * S := by
            have hj := j.2
            simp only [S, bagS] at hp ⊢
            rw [Nat.add_mul, Nat.one_mul]
            omega
          have hdiv : q / S = i.1 := by
            apply Nat.div_eq_of_lt_le <;> [exact hq_lo; exact hq_hi]
          have hmod : q % S = q - i.1 * S := by
            have hdm := Nat.div_add_mod q S
            rw [hdiv, Nat.mul_comm S i.1] at hdm
            dsimp only [S] at hdm ⊢
            omega
          have hi_eq : i = i₀ := by
            apply Fin.ext
            dsimp [i₀]
            have hi := i.2
            have : q / S < k := by rw [hdiv]; exact hi
            omega
          rw [Finset.mem_insert, Finset.mem_singleton]
          have hj_cases : j.1 = q % S - (t + 1) ∨ j.1 = q % S - (t + 2) := by
            dsimp only [S] at hmod hp ⊢; omega
          rcases hj_cases with hj1 | hj2
          · left; refine Prod.ext hi_eq (Fin.ext ?_); dsimp [j₁]; have := j.2; omega
          · right; refine Prod.ext hi_eq (Fin.ext ?_); dsimp [j₂]; have := j.2; omega
      _ ≤ 2 := Finset.card_le_two
  have hguess : (∑ p : Fin k × Fin b, if inBag t k b row a d q (vGuess p.1 p.2) = true then 1 else 0) ≤ 1 := by
    rw [← Finset.card_filter]
    apply Finset.card_le_one.mpr
    rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, inBag, decide_eq_true_eq] at h₁ h₂
    have hi : i₁ = i₂ := by
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (i₁.1 + 1) * bagS t b ≤ i₂.1 * bagS t b := Nat.mul_le_mul_right (bagS t b) hlt
        rw [Nat.add_mul, Nat.one_mul] at this
        simp only [bagS] at h₁ h₂ this
        have := j₁.2; omega
      · have : (i₂.1 + 1) * bagS t b ≤ i₁.1 * bagS t b := Nat.mul_le_mul_right (bagS t b) hgt
        rw [Nat.add_mul, Nat.one_mul] at this
        simp only [bagS] at h₁ h₂ this
        have := j₂.2; omega
    subst hi
    exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
  have henter : (∑ p : Fin k × (Fin enterSet.card → Fin 3), if inBag t k b row a d q (.inr (.inl p)) = true then 1 else 0) ≤ 27 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin k, (∑ u : Fin enterSet.card → Fin 3,
        if inBag t k b row a d q (.inr (.inl (i, u))) = true then (1 : ℕ) else 0) =
        (if q = i.1 * S then 1 else 0) * 27 := by
      intro i
      by_cases hq : q = i.1 * S
      · simp only [inBag, S, hq, decide_true, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
          Fintype.card_fin, Finset.prod_const, smul_eq_mul, mul_one, one_mul]
        rw [enterSet, enterRel_card]; norm_num
      · simp only [inBag, S, hq, decide_false, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_mul]
    simp_rw [hinner]
    rw [← Finset.sum_mul]
    have hcnt : (∑ i : Fin k, if q = i.1 * S then (1 : ℕ) else 0) ≤ 1 := by
      rw [← Finset.card_filter]
      apply Finset.card_le_one.mpr
      intro i₁ hi₁ i₂ hi₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      apply Fin.ext
      have hmul : i₁.1 * S = i₂.1 * S := hi₁.symm.trans hi₂
      exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
    omega
  have hpin : (∑ p : (i : Fin k) × (v : Fin t) × (Fin (pinSet (row i v)).card → Fin 3),
      if inBag t k b row a d q (.inr (.inr (.inl p))) = true then 1 else 0) ≤ 2187 := by
    simp only [Fintype.sum_sigma]
    have hinner : ∀ (i : Fin k) (v : Fin t), (∑ u : Fin (pinSet (row i v)).card → Fin 3,
        if inBag t k b row a d q (.inr (.inr (.inl ⟨i, ⟨v, u⟩⟩))) = true then (1 : ℕ) else 0) =
        (if q = i.1 * S + 1 + v.1 then 1 else 0) * 2187 := by
      intro i v
      by_cases hq : q = i.1 * S + 1 + v.1
      · simp only [inBag, S, hq, decide_true, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
          Fintype.card_fin, Finset.prod_const, smul_eq_mul, mul_one, one_mul]
        rw [pinSet, pinRel_card (row i v)]; norm_num
      · simp only [inBag, S, hq, decide_false, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_mul]
    simp_rw [hinner]
    have hsum : (∑ i : Fin k, ∑ v : Fin t, (if q = i.1 * S + 1 + v.1 then (1 : ℕ) else 0) * 2187) =
        (∑ i : Fin k, ∑ v : Fin t, if q = i.1 * S + 1 + v.1 then (1 : ℕ) else 0) * 2187 := by
      simp only [← Finset.sum_mul]
    rw [hsum]
    have hcnt : (∑ i : Fin k, ∑ v : Fin t, if q = i.1 * S + 1 + v.1 then (1 : ℕ) else 0) ≤ 1 := by
      have heq : (∑ i : Fin k, ∑ v : Fin t, if q = i.1 * S + 1 + v.1 then (1 : ℕ) else 0) =
          (Finset.univ.filter (fun p : Fin k × Fin t => q = p.1.1 * S + 1 + p.2.1)).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
      rw [heq]
      apply Finset.card_le_one.mpr
      rintro ⟨i₁, v₁⟩ h₁ ⟨i₂, v₂⟩ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      have hi : i₁ = i₂ := by
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (i₁.1 + 1) * S ≤ i₂.1 * S := Nat.mul_le_mul_right S hlt
          rw [Nat.add_mul, Nat.one_mul] at this
          simp only [S, bagS] at h₁ h₂ this
          have := v₁.2; omega
        · have : (i₂.1 + 1) * S ≤ i₁.1 * S := Nat.mul_le_mul_right S hgt
          rw [Nat.add_mul, Nat.one_mul] at this
          simp only [S, bagS] at h₁ h₂ this
          have := v₂.2; omega
      subst hi
      exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
    exact Nat.mul_le_mul_right 2187 hcnt |>.trans (by omega)
  have hinit : (∑ p : Fin k × (Fin initSet.card → Fin 3), if inBag t k b row a d q (.inr (.inr (.inr (.inl p)))) = true then 1 else 0) ≤ 27 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin k, (∑ u : Fin initSet.card → Fin 3,
        if inBag t k b row a d q (.inr (.inr (.inr (.inl (i, u))))) = true then (1 : ℕ) else 0) =
        (if q = i.1 * S + t + 1 then 1 else 0) * 27 := by
      intro i
      by_cases hq : q = i.1 * S + t + 1
      · simp only [inBag, S, hq, decide_true, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
          Fintype.card_fin, Finset.prod_const, smul_eq_mul, mul_one, one_mul]
        rw [initSet, initRel_card]; norm_num
      · simp only [inBag, S, hq, decide_false, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_mul]
    simp_rw [hinner]
    rw [← Finset.sum_mul]
    have hcnt : (∑ i : Fin k, if q = i.1 * S + t + 1 then (1 : ℕ) else 0) ≤ 1 := by
      rw [← Finset.card_filter]
      apply Finset.card_le_one.mpr
      intro i₁ hi₁ i₂ hi₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      apply Fin.ext
      have hmul : i₁.1 * S = i₂.1 * S := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
    omega
  have hbit : (∑ p : (i : Fin k) × (j : Fin b) × (Fin (mBit k b a d i j) → Fin 3),
      if inBag t k b row a d q (.inr (.inr (.inr (.inr (.inl p))))) = true then 1 else 0) ≤ 59049 := by
    simp only [Fintype.sum_sigma]
    have hinner : ∀ (i : Fin k) (j : Fin b), (∑ u : Fin (mBit k b a d i j) → Fin 3,
        if inBag t k b row a d q (.inr (.inr (.inr (.inr (.inl ⟨i, ⟨j, u⟩⟩))))) = true then (1 : ℕ) else 0) ≤
        (if q = i.1 * S + t + 2 + j.1 then 1 else 0) * 59049 := by
      intro i j
      by_cases hq : q = i.1 * S + t + 2 + j.1
      · simp only [inBag, S, hq, decide_true, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
          Fintype.card_fin, Finset.prod_const, smul_eq_mul, mul_one, one_mul]
        have hle := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (bitRel_card_le (aBit k b a i j) (dBit k b d i j))
        exact hle.trans (by norm_num)
      · simp only [inBag, S, hq, decide_false, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_mul, le_refl]
    have hsum : (∑ i : Fin k, ∑ j : Fin b, ∑ u : Fin (mBit k b a d i j) → Fin 3,
          if inBag t k b row a d q (.inr (.inr (.inr (.inr (.inl ⟨i, ⟨j, u⟩⟩))))) = true then 1 else 0) ≤
        (∑ i : Fin k, ∑ j : Fin b, if q = i.1 * S + t + 2 + j.1 then (1 : ℕ) else 0) * 59049 := by
      calc _ ≤ ∑ i : Fin k, ∑ j : Fin b, (if q = i.1 * S + t + 2 + j.1 then (1 : ℕ) else 0) * 59049 :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hinner i j))
        _ = _ := by simp only [← Finset.sum_mul]
    have hcnt : (∑ i : Fin k, ∑ j : Fin b, if q = i.1 * S + t + 2 + j.1 then (1 : ℕ) else 0) ≤ 1 := by
      have heq : (∑ i : Fin k, ∑ j : Fin b, if q = i.1 * S + t + 2 + j.1 then (1 : ℕ) else 0) =
          (Finset.univ.filter (fun p : Fin k × Fin b => q = p.1.1 * S + t + 2 + p.2.1)).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
      rw [heq]
      apply Finset.card_le_one.mpr
      rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      have hi : i₁ = i₂ := by
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (i₁.1 + 1) * S ≤ i₂.1 * S := Nat.mul_le_mul_right S hlt
          rw [Nat.add_mul, Nat.one_mul] at this
          simp only [S, bagS] at h₁ h₂ this
          have := j₁.2; omega
        · have : (i₂.1 + 1) * S ≤ i₁.1 * S := Nat.mul_le_mul_right S hgt
          rw [Nat.add_mul, Nat.one_mul] at this
          simp only [S, bagS] at h₁ h₂ this
          have := j₂.2; omega
      subst hi
      exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
    exact hsum.trans (Nat.mul_le_mul_right 59049 hcnt |>.trans (by omega))
  have hexit : (∑ p : Fin k × (Fin exitSet.card → Fin 3), if inBag t k b row a d q (.inr (.inr (.inr (.inr (.inr p))))) = true then 1 else 0) ≤ 27 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin k, (∑ u : Fin exitSet.card → Fin 3,
        if inBag t k b row a d q (.inr (.inr (.inr (.inr (.inr (i, u)))))) = true then (1 : ℕ) else 0) =
        (if q = i.1 * S + t + 2 + b then 1 else 0) * 27 := by
      intro i
      by_cases hq : q = i.1 * S + t + 2 + b
      · simp only [inBag, S, hq, decide_true, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
          Fintype.card_fin, Finset.prod_const, smul_eq_mul, mul_one, one_mul]
        rw [exitSet, exitRel_card]; norm_num
      · simp only [inBag, S, hq, decide_false, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_mul]
    simp_rw [hinner]
    rw [← Finset.sum_mul]
    have hcnt : (∑ i : Fin k, if q = i.1 * S + t + 2 + b then (1 : ℕ) else 0) ≤ 1 := by
      rw [← Finset.card_filter]
      apply Finset.card_le_one.mpr
      intro i₁ hi₁ i₂ hi₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      apply Fin.ext
      have hmul : i₁.1 * S = i₂.1 * S := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
    omega
  dsimp only [vPal, vP, vPhase, vMid, vCmp, vGuess] at hpal hp hphase hmid hcmp hguess
  simp only [Prod.mk.eta] at hcmp hguess
  omega

private lemma node_edge_inBag (t k b : ℕ) (hk : 0 < k) (hb : 0 < b)
    (row : Fin k → (Fin t → Fin 3)) (a d : Fin k → ℕ)
    (w₁ w₂ : Node t k b row a d) :
    (rawEdge t k b row a d (.inr w₁) (.inr w₂) ∨
     (w₁ = vP 0 ∧ w₂ = vP 1) ∨ (w₁ = vP 2 ∧ w₂ = vP 3)) →
    ∃ q < bagL t k b, inBag t k b row a d q w₁ = true ∧ inBag t k b row a d q w₂ = true := by
  intro hrel
  let S := bagS t b
  let l := bagL t k b
  have hS : 4 ≤ S := by simp only [S, bagS]; omega
  have hl_pos : 0 < l := Nat.mul_pos hk (by omega)
  have hbag_gad : ∀ {r m : ℕ} {τ : Fin m → (Fin r → Fin 3)}
      {iface : Fin r → (Fin t ⊕ Node t k b row a d)}
      {mkV : (Fin m → Fin 3) → Node t k b row a d} {q : ℕ},
      q < l →
      (∀ u, inBag t k b row a d q (mkV u) = true) →
      (∀ j w', iface j = .inr w' → inBag t k b row a d q w' = true) →
      (∀ c, inBag t k b row a d q (vPal (t := t) (k := k) (b := b) (row := row) (a := a) (d := d) c) = true) →
      gadgetEdge τ iface mkV (.inr w₁) (.inr w₂) →
      ∃ q' < l, inBag t k b row a d q' w₁ = true ∧ inBag t k b row a d q' w₂ = true := by
    intro r m τ iface mkV q hq hmk hif hpal hg
    refine ⟨q, hq, ?_⟩
    rcases hg with ⟨u₁, u₂, _, h1, h2⟩ | ⟨j, c, _, h1, h2⟩ | ⟨j, δ, _, h1, h2⟩
    · cases h1; cases h2; exact ⟨hmk u₁, hmk u₂⟩
    · cases h1; cases h2; exact ⟨hmk _, hpal c⟩
    · cases h2; exact ⟨hif j w₁ h1.symm, hmk _⟩
  rcases hrel with hr | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hr with ⟨c₁, c₂, _, h1, h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨i, hg⟩ | ⟨i, v', hg⟩ | ⟨i, hg⟩ | ⟨i, j, hg⟩ | ⟨i, hg⟩
    · cases h1; cases h2; exact ⟨0, hl_pos, rfl, rfl⟩
    · cases h1; cases h2; exact ⟨0, hl_pos, by simp [inBag], rfl⟩
    · cases h1; cases h2; exact ⟨0, hl_pos, by simp [inBag], rfl⟩
    · cases h1; cases h2; exact ⟨0, hl_pos, by simp [inBag], rfl⟩
    · cases h1; cases h2; exact ⟨0, hl_pos, by simp [inBag], rfl⟩
    · cases h1; cases h2; exact ⟨0, hl_pos, by simp [inBag], rfl⟩
    · cases h1; cases h2; exact ⟨0, hl_pos, by simp [inBag], rfl⟩
    · cases h1; cases h2; exact ⟨0, hl_pos, by simp [inBag], by simp [inBag]⟩
    · cases h1; cases h2; exact ⟨0, hl_pos, by simp [inBag], rfl⟩
    · cases h1; cases h2; exact ⟨0, hl_pos, by simp [inBag], rfl⟩
    · cases h1; cases h2; refine ⟨l - 1, Nat.sub_lt hl_pos (by decide), ?_, rfl⟩
      dsimp only [inBag]
      split_ifs with h0 hk'
      · simp only [beq_iff_eq] at h0; exact absurd h0 (by omega)
      · exact absurd hk' (by omega)
      · rw [decide_eq_true_eq]
    · cases h1; cases h2; refine ⟨l - 1, Nat.sub_lt hl_pos (by decide), ?_, rfl⟩
      dsimp only [inBag]
      split_ifs with h0 hk'
      · simp only [beq_iff_eq] at h0; exact absurd h0 (by omega)
      · exact absurd hk' (by omega)
      · rw [decide_eq_true_eq]
    · refine hbag_gad (witnessQ_lt t k b hk hb row a d (vEnter i (fun _ => 0))) ?_ ?_ (fun _ => rfl) hg
      · intro u'; exact inBag_witnessQ t k b hk hb row a d (vEnter i u')
      · intro j w' hj
        fin_cases j
        · cases hj; dsimp only [witnessQ, inBag]
          simp only [beq_iff_eq]
          split_ifs with h0 hk'
          · rw [decide_eq_true_eq]; simp only [Fin.val_castSucc] at h0; simp [h0]
          · rw [decide_eq_true_eq]; exact ⟨Nat.sub_le _ _, le_refl _⟩
          · exact absurd i.2 hk'
        · cases hj; dsimp only [witnessQ, inBag]; rw [decide_eq_true_eq]; simp [bagS]
    · refine hbag_gad (witnessQ_lt t k b hk hb row a d (vPin i v' (fun _ => 0))) ?_ ?_ (fun _ => rfl) hg
      · intro u'; exact inBag_witnessQ t k b hk hb row a d (vPin i v' u')
      · intro j w' hj
        fin_cases j
        · cases hj; dsimp only [witnessQ, inBag]; rw [decide_eq_true_eq]; simp [bagS]; have := v'.2; omega
        · cases hj
    · refine hbag_gad (witnessQ_lt t k b hk hb row a d (vInit i (fun _ => 0))) ?_ ?_ (fun _ => rfl) hg
      · intro u'; exact inBag_witnessQ t k b hk hb row a d (vInit i u')
      · intro j w' hj
        fin_cases j
        · cases hj; dsimp only [witnessQ, inBag]; rw [decide_eq_true_eq]; simp [bagS]; omega
        · cases hj; dsimp only [witnessQ, inBag]; rw [decide_eq_true_eq]; simp
    · refine hbag_gad (witnessQ_lt t k b hk hb row a d (vBit i j (fun _ => 0))) ?_ ?_ (fun _ => rfl) hg
      · intro u'; exact inBag_witnessQ t k b hk hb row a d (vBit i j u')
      · intro r' w' hr'
        fin_cases r'
        · cases hr'; simp [inBag]
        · cases hr'; dsimp only [witnessQ, inBag]; rw [decide_eq_true_eq]; simp
        · cases hr'; dsimp only [witnessQ, inBag]; simp
        · cases hr'; dsimp only [witnessQ, inBag]; rw [decide_eq_true_eq]; simp; have := j.2; omega
    · refine hbag_gad (witnessQ_lt t k b hk hb row a d (vExit i (fun _ => 0))) ?_ ?_ (fun _ => rfl) hg
      · intro u'; exact inBag_witnessQ t k b hk hb row a d (vExit i u')
      · intro r' w' hr'
        fin_cases r'
        · cases hr'; dsimp only [witnessQ, inBag]; rw [decide_eq_true_eq]; simp [bagS]; omega
        · cases hr'; dsimp only [witnessQ, inBag]; rw [decide_eq_true_eq]; simp
        · cases hr'; dsimp only [witnessQ, inBag]
          simp only [beq_iff_eq, Fin.val_succ]
          split_ifs <;> first
            | contradiction
            | (rw [decide_eq_true_eq]; simp only [bagS]; rw [Nat.add_mul, Nat.one_mul]; omega)
            | (rw [decide_eq_true_eq]
               have hik : i.1 + 1 = k := by have := i.2; omega
               have hmul : (i.1 + 1) * bagS t b = k * bagS t b := congrArg (· * bagS t b) hik
               simp only [bagL, bagS] at hmul ⊢
               rw [Nat.add_mul, Nat.one_mul] at hmul
               omega)
  · exact ⟨0, hl_pos, by simp [inBag], by simp [inBag]⟩
  · exact ⟨0, hl_pos, by simp [inBag], by simp [inBag]⟩

private lemma main_narrow (C : ℕ) (hC : 70000 ≤ C) (t k b : ℕ) (hk : 0 < k) (hb : 0 < b)
    (row : Fin k → (Fin t → Fin 3)) (a d : Fin k → ℕ)
    (h : ℕ) (e : Node t k b row a d ≃ Fin h) (hh : h = Fintype.card (Node t k b row a d)) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    let lift := Equiv.sumCongr (Equiv.refl (Fin t)) e
    let G := (graphG t k b row a d).comap lift.symm
    let H := (graphH t k b row a d).comap lift.symm
    let E := fun v w => G.Adj v w ∨ H.Adj v w
    (∀ u v : Fin t, ¬ E (.inl u) (.inl v)) ∧
    ∃ (l : ℕ) (B : Fin l → Finset (Fin h)), h + l ≤ C * (1 + k * (t + b + 1)) ∧
      (∀ v, ∃ i, v ∈ B i) ∧
      (∀ u v : Fin h, E (.inr u) (.inr v) → ∃ i, u ∈ B i ∧ v ∈ B i) ∧
      (∀ i j m, i ≤ j → j ≤ m → ∀ v, v ∈ B i → v ∈ B m → v ∈ B j) ∧
      (∀ i, (B i).card ≤ C ∧ (Finset.univ.filter (fun u : Fin t =>
        ∃ v ∈ B i, E (.inl u) (.inr v))).card ≤ 1) := by
  intro lift G H E
  let l := bagL t k b
  let S := bagS t b
  have hS : 4 ≤ S := by simp only [S, bagS]; omega
  have hl_pos : 0 < l := Nat.mul_pos hk (by omega)
  let B : Fin l → Finset (Fin h) := fun q =>
    (Finset.univ.filter (fun w : Node t k b row a d => inBag t k b row a d q.1 w = true)).image e
  have hmem_B : ∀ (q : Fin l) (v : Fin h), v ∈ B q ↔ inBag t k b row a d q.1 (e.symm v) = true := by
    intro q v
    simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro hv; exact ⟨e.symm v, hv, by simp⟩
  have hno_inl : ∀ (u : Fin t) (x : Fin t ⊕ Node t k b row a d),
      (rawEdge t k b row a d (.inl u) x ∨ rawEdge t k b row a d x (.inl u)) →
      ∃ (i : Fin k) (s : Fin (pinSet (row i u)).card → Fin 3), x = .inr (vPin i u s) := by
    intro u x hrx
    have hdir : ∀ y, rawEdge t k b row a d (.inl u) y →
        ∃ (i : Fin k) (s : Fin (pinSet (row i u)).card → Fin 3), y = .inr (vPin i u s) := by
      intro y hy
      rcases hy with ⟨c₁, c₂, _, hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ |
          ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨i, hg⟩ | ⟨i, v, hg⟩ | ⟨i, hg⟩ | ⟨i, j, hg⟩ | ⟨i, hg⟩
      · cases hx
      · cases hx
      · cases hx
      · cases hx
      · cases hx
      · cases hx
      · cases hx
      · cases hx
      · rcases hg with ⟨_, _, _, hx, _⟩ | ⟨_, _, _, hx, _⟩ | ⟨j, δ, _, hx, _⟩
        · cases hx
        · cases hx
        · fin_cases j <;> cases hx
      · rcases hg with ⟨_, _, _, hx, _⟩ | ⟨_, _, _, hx, _⟩ | ⟨j, δ, _, hx, hy⟩
        · cases hx
        · cases hx
        · fin_cases j
          · cases hx
          · simp at hx; subst hx; exact ⟨i, _, hy⟩
      · rcases hg with ⟨_, _, _, hx, _⟩ | ⟨_, _, _, hx, _⟩ | ⟨j, δ, _, hx, _⟩
        · cases hx
        · cases hx
        · fin_cases j <;> cases hx
      · rcases hg with ⟨_, _, _, hx, _⟩ | ⟨_, _, _, hx, _⟩ | ⟨j, δ, _, hx, _⟩
        · cases hx
        · cases hx
        · fin_cases j <;> cases hx
      · rcases hg with ⟨_, _, _, hx, _⟩ | ⟨_, _, _, hx, _⟩ | ⟨j, δ, _, hx, _⟩
        · cases hx
        · cases hx
        · fin_cases j <;> cases hx
    have hrev : ∀ y, rawEdge t k b row a d y (.inl u) → False := by
      intro y hy
      rcases hy with ⟨_, _, _, _, hy⟩ | ⟨_, hy | hy⟩ | ⟨_, hy | hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ |
          ⟨_, hy | hy⟩ | ⟨_, hy | hy⟩ | ⟨i, hg⟩ | ⟨i, v, hg⟩ | ⟨i, hg⟩ | ⟨i, j, hg⟩ | ⟨i, hg⟩ <;>
        first
        | cases hy
        | (rcases hg with ⟨_, _, _, _, hy⟩ | ⟨_, _, _, _, hy⟩ | ⟨_, _, _, _, hy⟩ <;> cases hy)
    rcases hrx with h | h
    · exact hdir x h
    · exact False.elim (hrev x h)
  refine ⟨?_, l, B, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v hE
    rcases hE with ⟨_, h⟩ | ⟨_, h⟩
    · rcases h with (hr | ⟨hx, _⟩) | (hr | ⟨_, hx⟩)
      · obtain ⟨i, s, hs⟩ := hno_inl u (.inl v) (Or.inl hr); cases hs
      · cases hx
      · obtain ⟨i, s, hs⟩ := hno_inl u (.inl v) (Or.inr hr); cases hs
      · cases hx
    · rcases h with (hr | ⟨hx, _⟩) | (hr | ⟨_, hx⟩)
      · obtain ⟨i, s, hs⟩ := hno_inl u (.inl v) (Or.inl hr); cases hs
      · cases hx
      · obtain ⟨i, s, hs⟩ := hno_inl u (.inl v) (Or.inr hr); cases hs
      · cases hx
  · rw [hh]
    exact le_trans (node_card_bound t k b row a d) (Nat.mul_le_mul_right _ hC)
  · intro v
    refine ⟨⟨witnessQ t k b row a d (e.symm v), witnessQ_lt t k b hk hb row a d (e.symm v)⟩, ?_⟩
    rw [hmem_B]
    exact inBag_witnessQ t k b hk hb row a d (e.symm v)
  · intro u v hE
    have hcase : (rawEdge t k b row a d (.inr (e.symm u)) (.inr (e.symm v)) ∨
         (e.symm u = vP 0 ∧ e.symm v = vP 1) ∨ (e.symm u = vP 2 ∧ e.symm v = vP 3)) ∨
        (rawEdge t k b row a d (.inr (e.symm v)) (.inr (e.symm u)) ∨
         (e.symm v = vP 0 ∧ e.symm u = vP 1) ∨ (e.symm v = vP 2 ∧ e.symm u = vP 3)) := by
      rcases hE with ⟨_, h⟩ | ⟨_, h⟩ <;>
        rcases h with (hr | ⟨hx, hy⟩) | (hr | ⟨hx, hy⟩)
      · left; left; exact hr
      · left; right; left; exact ⟨Sum.inr.inj hx, Sum.inr.inj hy⟩
      · right; left; exact hr
      · right; right; left; exact ⟨Sum.inr.inj hx, Sum.inr.inj hy⟩
      · left; left; exact hr
      · left; right; right; exact ⟨Sum.inr.inj hx, Sum.inr.inj hy⟩
      · right; left; exact hr
      · right; right; right; exact ⟨Sum.inr.inj hx, Sum.inr.inj hy⟩
    rcases hcase with h1 | h2
    · obtain ⟨q, hq, hqu, hqv⟩ := node_edge_inBag t k b hk hb row a d (e.symm u) (e.symm v) h1
      exact ⟨⟨q, hq⟩, (hmem_B ⟨q, hq⟩ u).mpr hqu, (hmem_B ⟨q, hq⟩ v).mpr hqv⟩
    · obtain ⟨q, hq, hqv, hqu⟩ := node_edge_inBag t k b hk hb row a d (e.symm v) (e.symm u) h2
      exact ⟨⟨q, hq⟩, (hmem_B ⟨q, hq⟩ u).mpr hqu, (hmem_B ⟨q, hq⟩ v).mpr hqv⟩
  · intro q₁ q₂ q₃ h₁₂ h₂₃ v hv₁ hv₃
    rw [hmem_B] at hv₁ hv₃ ⊢
    generalize e.symm v = w at hv₁ hv₃ ⊢
    rcases w with (c | idx | i | i | ⟨i, j⟩ | ⟨i, j⟩) |
        (⟨i, _⟩ | ⟨i, v', _⟩ | ⟨i, _⟩ | ⟨i, j, _⟩ | ⟨i, _⟩) <;>
      simp only [inBag] at hv₁ hv₃ ⊢
    all_goals simp only [apply_ite (fun x => x = true), beq_iff_eq, decide_eq_true_eq] at hv₁ hv₃ ⊢
    all_goals (try split_ifs at hv₁ hv₃ ⊢) <;> omega
  · intro q
    refine ⟨?_, ?_⟩
    · calc (B q).card ≤ (Finset.univ.filter (fun w : Node t k b row a d => inBag t k b row a d q.1 w = true)).card :=
            Finset.card_image_le
        _ ≤ 70000 := inBag_card_bound t k b hk hb row a d q.1
        _ ≤ C := hC
    · apply Finset.card_le_one.mpr
      intro u₁ hu₁ u₂ hu₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      have extract_pin : ∀ u : Fin t, (∃ v ∈ B q, E (.inl u) (.inr v)) →
          ∃ i : Fin k, q.1 = i.1 * S + 1 + u.1 := by
        rintro u ⟨v, hv, hE⟩
        rw [hmem_B] at hv
        have hr : rawEdge t k b row a d (.inl u) (.inr (e.symm v)) ∨
            rawEdge t k b row a d (.inr (e.symm v)) (.inl u) := by
          rcases hE with ⟨_, h⟩ | ⟨_, h⟩ <;>
            rcases h with (hr | ⟨hx, _⟩) | (hr | ⟨_, hx⟩)
          · left; exact hr
          · cases hx
          · right; exact hr
          · cases hx
          · left; exact hr
          · cases hx
          · right; exact hr
          · cases hx
        obtain ⟨i, s, hs⟩ := hno_inl u (.inr (e.symm v)) hr
        have hweq : e.symm v = vPin i u s := Sum.inr.inj hs
        rw [hweq] at hv
        simp only [inBag, decide_eq_true_eq] at hv
        exact ⟨i, hv⟩
      obtain ⟨i₁, h₁⟩ := extract_pin u₁ hu₁
      obtain ⟨i₂, h₂⟩ := extract_pin u₂ hu₂
      have hi : i₁ = i₂ := by
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (i₁.1 + 1) * S ≤ i₂.1 * S := Nat.mul_le_mul_right S hlt
          rw [Nat.add_mul, Nat.one_mul] at this
          simp only [S, bagS] at h₁ h₂ this
          have := u₁.2; omega
        · have : (i₂.1 + 1) * S ≤ i₁.1 * S := Nat.mul_le_mul_right S hgt
          rw [Nat.add_mul, Nat.one_mul] at this
          simp only [S, bagS] at h₁ h₂ this
          have := u₂.2; omega
      subst hi
      simp only [S, bagS] at h₁ h₂
      exact Fin.ext (by omega)

private def bitOf (b j n : ℕ) : ℕ :=
  (n / 2 ^ (b - 1 - j)) % 2

private def pref (b j n : ℕ) : ℕ :=
  n / 2 ^ (b - j)

private lemma bitOf_lt_two (b j n : ℕ) : bitOf b j n < 2 :=
  Nat.mod_lt _ (by decide)

private lemma pref_zero {b n : ℕ} (hn : n < 2 ^ b) : pref b 0 n = 0 :=
  Nat.div_eq_of_lt (by simpa [pref] using hn)

private lemma pref_self (b n : ℕ) : pref b b n = n := by
  simp [pref]

private lemma pref_le_of_le {b j n m : ℕ} (h : n ≤ m) : pref b j n ≤ pref b j m :=
  Nat.div_le_div_right h

private lemma pref_succ (b j n : ℕ) (hj : j < b) :
    pref b (j + 1) n = 2 * pref b j n + bitOf b j n := by
  dsimp only [pref, bitOf]
  have hm : b - j = (b - 1 - j) + 1 := by omega
  have hp : 2 ^ (b - j) = 2 ^ (b - 1 - j) * 2 := by rw [hm, pow_succ]
  have hdiv : n / 2 ^ (b - j) = (n / 2 ^ (b - 1 - j)) / 2 := by
    rw [hp, ← Nat.div_div_eq_div_mul]
  have hsub : b - (j + 1) = b - 1 - j := by omega
  rw [hsub, hdiv]
  have hdm := Nat.div_add_mod (n / 2 ^ (b - 1 - j)) 2
  omega

private lemma pref_lt_succ {b j n W : ℕ} (hj : j < b) (h : pref b j n < pref b j W) :
    pref b (j + 1) n < pref b (j + 1) W := by
  rw [pref_succ b j n hj, pref_succ b j W hj]
  have := bitOf_lt_two b j n
  omega

private def evalPrefix (b : ℕ) (g : Fin b → Bool) : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 * evalPrefix b g j + if hj : j < b then (if g ⟨j, hj⟩ then 1 else 0) else 0

private lemma evalPrefix_lt (b : ℕ) (g : Fin b → Bool) (j : ℕ) : evalPrefix b g j < 2 ^ j := by
  induction j with
  | zero => simp [evalPrefix]
  | succ j ih =>
    rw [evalPrefix, pow_succ]
    split_ifs <;> omega

private lemma evalPrefix_div (b : ℕ) (g : Fin b → Bool) (j k' : ℕ) (hjk : j + k' ≤ b) :
    evalPrefix b g (j + k') / 2 ^ k' = evalPrefix b g j := by
  induction k' with
  | zero => simp
  | succ k' ih =>
    have hj : j + k' < b := by omega
    have heq : j + (k' + 1) = (j + k') + 1 := by omega
    rw [heq, evalPrefix, pow_succ', ← Nat.div_div_eq_div_mul]
    have hstep : (if hj' : j + k' < b then (if g ⟨j + k', hj'⟩ = true then 1 else 0) else 0) =
        if g ⟨j + k', hj⟩ = true then 1 else 0 := by simp [hj]
    rw [hstep]
    have h2 : (2 * evalPrefix b g (j + k') + if g ⟨j + k', hj⟩ = true then 1 else 0) / 2 =
        evalPrefix b g (j + k') := by
      split_ifs <;> omega
    rw [h2]
    exact ih (by omega)

private lemma pref_evalPrefix (b : ℕ) (g : Fin b → Bool) (j : ℕ) (hj : j ≤ b) :
    pref b j (evalPrefix b g b) = evalPrefix b g j := by
  have h := evalPrefix_div b g j (b - j) (by omega)
  have hbj : j + (b - j) = b := by omega
  rw [hbj] at h
  exact h

private lemma bitOf_evalPrefix (b : ℕ) (g : Fin b → Bool) (j : Fin b) :
    bitOf b j.1 (evalPrefix b g b) = if g j then 1 else 0 := by
  dsimp only [bitOf]
  have hsub : b - 1 - j.1 = b - (j.1 + 1) := by omega
  rw [hsub]
  change (pref b (j.1 + 1) (evalPrefix b g b)) % 2 = _
  rw [pref_evalPrefix b g (j.1 + 1) j.2, evalPrefix]
  by_cases hg : g j = true <;> simp [j.2, hg]

private lemma evalPrefix_of_bits (b n : ℕ) (hn : n < 2 ^ b) (j : ℕ) (hj : j ≤ b) :
    evalPrefix b (fun j' => decide (bitOf b j'.1 n = 1)) j = pref b j n := by
  induction j with
  | zero => exact (pref_zero hn).symm
  | succ j ih =>
    have hjb : j < b := by omega
    rw [evalPrefix, pref_succ b j n hjb, ih (by omega)]
    have := bitOf_lt_two b j n
    by_cases hb1 : bitOf b j n = 1
    · simp [hjb, hb1]
    · have hb0 : bitOf b j n = 0 := by omega
      simp [hjb, hb0]

private noncomputable def palPerm (f : Fin 3 → Fin 3) (hf : ∀ a b : Fin 3, a ≠ b → f a ≠ f b) :
    Equiv.Perm (Fin 3) :=
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun a b hab =>
    by_contra fun hne => hf a b hne hab)

private noncomputable def evalGad {r : ℕ} (S : Finset (Fin r → Fin 3)) (σ : Equiv.Perm (Fin 3))
    (z_iface : Fin r → Fin 3) (u : Fin S.card → Fin 3) : Fin 3 :=
  if hz : z_iface ∈ S then σ (u (S.equivFin ⟨z_iface, hz⟩)) else 0

private lemma evalGad_eq {r : ℕ} {S : Finset (Fin r → Fin 3)} {σ : Equiv.Perm (Fin 3)}
    {z₁ z₂ : Fin r → Fin 3} (heq : z₁ = z₂) (hz : z₁ ∈ S) (u : Fin S.card → Fin 3) :
    σ (u (S.equivFin ⟨z₁, hz⟩)) = evalGad S σ z₂ u := by
  subst heq
  simp [evalGad, hz]

private lemma gadget_extract_set {t k b : ℕ} {row : Fin k → (Fin t → Fin 3)} {a d : Fin k → ℕ}
    {R : Fin t ⊕ Node t k b row a d → Fin t ⊕ Node t k b row a d → Prop}
    {c : Fin t ⊕ Node t k b row a d → Fin 3} (σ : Equiv.Perm (Fin 3))
    (hpal : ∀ c' : Fin 3, c (.inr (vPal c')) = σ c')
    (hcol : ∀ u v, u ≠ v → R u v → c u ≠ c v)
    {r : ℕ} (S : Finset (Fin r → Fin 3)) (hS : 0 < S.card)
    (iface : Fin r → Fin t ⊕ Node t k b row a d)
    (mkV : (Fin S.card → Fin 3) → Node t k b row a d)
    (hmkV : Function.Injective mkV)
    (hne_pal : ∀ u c', mkV u ≠ vPal c')
    (hne_iface : ∀ j u, iface j ≠ .inr (mkV u))
    (hR : ∀ u v, gadgetEdge (enumSet S) iface mkV u v → R u v) :
    ∃ hz : (fun j => σ.symm (c (iface j))) ∈ S,
      ∀ u, c (.inr (mkV u)) = σ (u (S.equivFin ⟨fun j => σ.symm (c (iface j)), hz⟩)) := by
  have h1 : ∀ u v : Fin S.card → Fin 3, (∀ s, u s ≠ v s) →
      c (.inr (mkV u)) ≠ c (.inr (mkV v)) := by
    intro u v huv
    have huv_ne : u ≠ v := fun h => huv ⟨0, hS⟩ (congrFun h ⟨0, hS⟩)
    exact hcol _ _ (fun h => huv_ne (hmkV (Sum.inr.inj h)))
      (hR _ _ (Or.inl ⟨u, v, huv, rfl, rfl⟩))
  have h2 : ∀ j k' : Fin 3, j ≠ k' → c (.inr (mkV (fun _ => j))) ≠ σ k' := by
    intro j k' hjk
    rw [← hpal k']
    exact hcol _ _ (fun h => hne_pal _ k' (Sum.inr.inj h))
      (hR _ _ (Or.inr (Or.inl ⟨j, k', hjk, rfl, rfl⟩)))
  have h3 : ∀ (j : Fin r) (δ : Fin 3), δ ≠ 0 →
      c (iface j) ≠ c (.inr (mkV (fun s => enumSet S s j + δ))) := by
    intro j δ hδ
    exact hcol _ _ (hne_iface j _) (hR _ _ (Or.inr (Or.inr ⟨j, δ, hδ, rfl, rfl⟩)))
  obtain ⟨s, hs, hf⟩ := (gadget_iff (enumSet S) σ (fun j => c (iface j))
    (fun u => c (.inr (mkV u)))).mp ⟨h1, h2, h3⟩
  have hmem : (fun j => σ.symm (c (iface j))) ∈ S := by
    have heq : (fun j => σ.symm (c (iface j))) = enumSet S s := by
      funext j; simp [hs j]
    rw [heq]
    exact (S.equivFin.symm s).2
  refine ⟨hmem, fun u => ?_⟩
  have hs_eq : s = S.equivFin ⟨fun j => σ.symm (c (iface j)), hmem⟩ := by
    apply enumSet_inj S
    funext j
    have hL : enumSet S s j = σ.symm (c (iface j)) := by simp [hs j]
    have hR' : enumSet S (S.equivFin ⟨fun j => σ.symm (c (iface j)), hmem⟩) j =
        σ.symm (c (iface j)) := by
      dsimp only [enumSet]
      rw [Equiv.symm_apply_apply]
    exact hL.trans hR'.symm
  rw [← hs_eq]
  exact congrFun hf u

private lemma enterRel_cases {a b : Fin 3} :
    enterRel ![a, b] = true → (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 2) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma pinRel_active {tgt v : Fin 3} :
    pinRel tgt ![1, v] = true → v = tgt := by
  fin_cases tgt <;> fin_cases v <;> decide

private lemma initRel_cases {a b : Fin 3} :
    initRel ![a, b] = true → (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 0) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma exitRel_cases {a b c : Fin 3} :
    exitRel ![a, b, c] = true →
      (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 2 ∧ c = 2) ∨ (a = 2 ∧ b = 0 ∧ c = 2) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma bitRel_step0 {aB dB isH : Bool} {g₁ c₂ : Fin 3} :
    bitRel aB dB ![if isH then 1 else 0, 0, g₁, c₂] = true → g₁ = 0 ∧ c₂ = 0 := by
  cases isH <;> cases aB <;> cases dB <;> fin_cases g₁ <;> fin_cases c₂ <;> decide

private lemma bitRel_step1 {aB dB isH : Bool} {g₁ c₂ : Fin 3} :
    bitRel aB dB ![if isH then 1 else 0, 1, g₁, c₂] = true →
    ((g₁ = 0 ∧ (if isH then dB else aB) = false ∧ c₂ = 1) ∨
     (g₁ = 1 ∧ (if isH then dB else aB) = true ∧ c₂ = 1) ∨
     (g₁ = 0 ∧ (if isH then dB else aB) = true ∧ c₂ = 2)) := by
  cases isH <;> cases aB <;> cases dB <;> fin_cases g₁ <;> fin_cases c₂ <;> decide

private lemma bitRel_step2 {aB dB isH : Bool} {g₁ c₂ : Fin 3} :
    bitRel aB dB ![if isH then 1 else 0, 2, g₁, c₂] = true → (g₁ = 0 ∨ g₁ = 1) ∧ c₂ = 2 := by
  cases isH <;> cases aB <;> cases dB <;> fin_cases g₁ <;> fin_cases c₂ <;> decide

private def canonZSkel (k b : ℕ) (a d : Fin k → ℕ) (isH : Bool) (i₀ : Fin k) (n : ℕ)
    (w : Skel k b) : Fin 3 :=
  let W := if isH then d i₀ else a i₀
  match w with
  | .inl c => c
  | .inr (.inl idx) =>
      if idx = 0 then 0 else if idx = 1 then (if isH then 0 else 1) else
      if idx = 2 then 0 else (if isH then 1 else 0)
  | .inr (.inr (.inl i)) => if i.1 ≤ i₀.1 then 0 else 2
  | .inr (.inr (.inr (.inl i))) => if i.1 < i₀.1 then 0 else if i = i₀ then 1 else 2
  | .inr (.inr (.inr (.inr (.inl (i, j))))) =>
      if i ≠ i₀ then 0 else if pref b j.1 n = pref b j.1 W then 1 else 2
  | .inr (.inr (.inr (.inr (.inr (i, j))))) =>
      if i = i₀ then (if bitOf b j.1 n = 1 then 1 else 0) else 0

private noncomputable def canonCol (t k b : ℕ) (row : Fin k → (Fin t → Fin 3)) (a d : Fin k → ℕ)
    (isH : Bool) (x : Fin t → Fin 3) (σ : Equiv.Perm (Fin 3)) (i₀ : Fin k) (n : ℕ) :
    Node t k b row a d → Fin 3 :=
  let zSk : Skel k b → Fin 3 := canonZSkel k b a d isH i₀ n
  let cBase : Fin t → Fin 3 := fun v => σ.symm (x v)
  fun w => match w with
  | .inl s => σ (zSk s)
  | .inr (.inl (i, u)) =>
      evalGad enterSet σ ![zSk (.inr (.inr (.inl i.castSucc))), zSk (.inr (.inr (.inr (.inl i))))] u
  | .inr (.inr (.inl ⟨i, v, u⟩)) =>
      evalGad (pinSet (row i v)) σ ![zSk (.inr (.inr (.inr (.inl i)))), cBase v] u
  | .inr (.inr (.inr (.inl (i, u)))) =>
      evalGad initSet σ
        ![zSk (.inr (.inr (.inr (.inl i)))), zSk (.inr (.inr (.inr (.inr (.inl (i, 0))))))] u
  | .inr (.inr (.inr (.inr (.inl ⟨i, j, u⟩)))) =>
      evalGad (bitSet k b a d i j) σ
        ![zSk (.inr (.inl 3)),
          zSk (.inr (.inr (.inr (.inr (.inl (i, j.castSucc)))))),
          zSk (.inr (.inr (.inr (.inr (.inr (i, j)))))),
          zSk (.inr (.inr (.inr (.inr (.inl (i, j.succ))))))] u
  | .inr (.inr (.inr (.inr (.inr (i, u))))) =>
      evalGad exitSet σ
        ![zSk (.inr (.inr (.inr (.inl i)))),
          zSk (.inr (.inr (.inr (.inr (.inl (i, Fin.last b)))))),
          zSk (.inr (.inr (.inl i.succ)))] u

private lemma canon_enter_mem (k b : ℕ) (a d : Fin k → ℕ) (isH : Bool) (i₀ i : Fin k) (n : ℕ) :
    ![canonZSkel k b a d isH i₀ n (.inr (.inr (.inl i.castSucc))),
      canonZSkel k b a d isH i₀ n (.inr (.inr (.inr (.inl i))))] ∈ enterSet := by
  simp only [enterSet, Finset.mem_filter, Finset.mem_univ, true_and, canonZSkel, Fin.val_castSucc]
  by_cases hlt : i.1 < i₀.1
  · have hle : i.1 ≤ i₀.1 := Nat.le_of_lt hlt
    simp only [hle, hlt, ↓reduceIte]; decide
  · by_cases heq : i = i₀
    · subst heq
      simp only [le_refl, lt_irrefl, ↓reduceIte]; decide
    · have hle : ¬ i.1 ≤ i₀.1 := by
        intro h
        exact heq (Fin.ext (le_antisymm h (Nat.not_lt.mp hlt)))
      simp only [hle, hlt, heq, ↓reduceIte]; decide

private lemma canon_pin_mem (t k b : ℕ) (row : Fin k → (Fin t → Fin 3)) (a d : Fin k → ℕ)
    (isH : Bool) (x : Fin t → Fin 3) (σ : Equiv.Perm (Fin 3)) (i₀ : Fin k)
    (hrow : ∀ v, σ (row i₀ v) = x v) (n : ℕ) (i : Fin k) (v : Fin t) :
    ![canonZSkel k b a d isH i₀ n (.inr (.inr (.inr (.inl i)))), σ.symm (x v)] ∈ pinSet (row i v) := by
  simp only [pinSet, Finset.mem_filter, Finset.mem_univ, true_and, canonZSkel]
  by_cases hlt : i.1 < i₀.1
  · simp only [hlt, ↓reduceIte]
    generalize row i v = tgt
    generalize σ.symm (x v) = xv
    fin_cases tgt <;> fin_cases xv <;> decide
  · by_cases heq : i = i₀
    · subst heq
      have hxv : σ.symm (x v) = row i v := by
        rw [← hrow v, Equiv.symm_apply_apply]
      rw [hxv]
      simp only [hlt, ↓reduceIte]
      generalize row i v = tgt
      fin_cases tgt <;> decide
    · simp only [hlt, heq, ↓reduceIte]
      generalize row i v = tgt
      generalize σ.symm (x v) = xv
      fin_cases tgt <;> fin_cases xv <;> decide

private lemma canon_init_mem (k b : ℕ) (a d : Fin k → ℕ)
    (hbd : ∀ i, a i < 2 ^ b ∧ d i < 2 ^ b) (isH : Bool) (i₀ i : Fin k) (n : ℕ)
    (hn : n < if isH then d i₀ else a i₀) :
    ![canonZSkel k b a d isH i₀ n (.inr (.inr (.inr (.inl i)))),
      canonZSkel k b a d isH i₀ n (.inr (.inr (.inr (.inr (.inl (i, 0))))))] ∈ initSet := by
  simp only [initSet, Finset.mem_filter, Finset.mem_univ, true_and, canonZSkel, Fin.val_zero]
  have hW : (if isH then d i₀ else a i₀) < 2 ^ b := by
    cases isH <;> [exact (hbd i₀).1; exact (hbd i₀).2]
  have hn_lt : n < 2 ^ b := lt_trans hn hW
  by_cases heq : i = i₀
  · subst heq
    have hp0 : pref b 0 n = pref b 0 (if isH then d i else a i) := by
      rw [pref_zero hn_lt, pref_zero hW]
    simp only [lt_irrefl, ne_eq, not_true_eq_false, hp0, ↓reduceIte]; decide
  · by_cases hlt : i.1 < i₀.1
    · simp only [hlt, heq, ne_eq, not_false_eq_true, ↓reduceIte]; decide
    · simp only [hlt, heq, ne_eq, not_false_eq_true, ↓reduceIte]; decide

private lemma canon_bit_mem (k b : ℕ) (a d : Fin k → ℕ)
    (isH : Bool) (i₀ i : Fin k) (n : ℕ)
    (hn : n < if isH then d i₀ else a i₀) (j : Fin b) :
    ![canonZSkel k b a d isH i₀ n (.inr (.inl 3)),
      canonZSkel k b a d isH i₀ n (.inr (.inr (.inr (.inr (.inl (i, j.castSucc)))))),
      canonZSkel k b a d isH i₀ n (.inr (.inr (.inr (.inr (.inr (i, j)))))),
      canonZSkel k b a d isH i₀ n (.inr (.inr (.inr (.inr (.inl (i, j.succ))))))] ∈
      bitSet k b a d i j := by
  simp only [bitSet, Finset.mem_filter, Finset.mem_univ, true_and, canonZSkel,
    Fin.val_castSucc, Fin.val_succ]
  have h30 : ¬ (3 : Fin 4) = 0 := by decide
  have h31 : ¬ (3 : Fin 4) = 1 := by decide
  have h32 : ¬ (3 : Fin 4) = 2 := by decide
  simp only [h30, h31, h32, ↓reduceIte]
  by_cases heq : i = i₀
  · subst heq
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    have hle_j : pref b j.1 n ≤ pref b j.1 (if isH then d i else a i) :=
      pref_le_of_le (le_of_lt hn)
    have hle_s : pref b (j.1 + 1) n ≤ pref b (j.1 + 1) (if isH then d i else a i) :=
      pref_le_of_le (le_of_lt hn)
    have hps_n := pref_succ b j.1 n j.2
    have hps_W := pref_succ b j.1 (if isH then d i else a i) j.2
    have hbn := bitOf_lt_two b j.1 n
    have hbW := bitOf_lt_two b j.1 (if isH then d i else a i)
    have hbit_a : (aBit k b a i j = true) ↔ bitOf b j.1 (a i) = 1 := by
      simp [aBit, bitOf]
    have hbit_d : (dBit k b d i j = true) ↔ bitOf b j.1 (d i) = 1 := by
      simp [dBit, bitOf]
    cases isH
    · simp only [Bool.false_eq_true, ↓reduceIte] at hle_j hle_s hps_W hbW hn ⊢
      rcases (by omega : bitOf b j.1 n = 0 ∨ bitOf b j.1 n = 1) with hn0 | hn1 <;>
        rcases (by omega : bitOf b j.1 (a i) = 0 ∨ bitOf b j.1 (a i) = 1) with hW0 | hW1
      · have hba : aBit k b a i j = false := Bool.eq_false_iff.mpr (by rw [ne_eq, hbit_a]; omega)
        by_cases hpe : pref b j.1 n = pref b j.1 (a i)
        · have hps : pref b (j.1 + 1) n = pref b (j.1 + 1) (a i) := by omega
          simp [hpe, hps, hn0, hba, bitRel]
        · have hps : ¬ pref b (j.1 + 1) n = pref b (j.1 + 1) (a i) := by omega
          simp [hpe, hps, hn0, hba, bitRel]
      · have hba : aBit k b a i j = true := hbit_a.mpr hW1
        by_cases hpe : pref b j.1 n = pref b j.1 (a i)
        · have hps : ¬ pref b (j.1 + 1) n = pref b (j.1 + 1) (a i) := by omega
          simp [hpe, hps, hn0, hba, bitRel]
        · have hps : ¬ pref b (j.1 + 1) n = pref b (j.1 + 1) (a i) := by omega
          simp [hpe, hps, hn0, hba, bitRel]
      · have hba : aBit k b a i j = false := Bool.eq_false_iff.mpr (by rw [ne_eq, hbit_a]; omega)
        have hpe : ¬ pref b j.1 n = pref b j.1 (a i) := by intro h; omega
        have hps : ¬ pref b (j.1 + 1) n = pref b (j.1 + 1) (a i) := by omega
        simp [hpe, hps, hn1, hba, bitRel]
      · have hba : aBit k b a i j = true := hbit_a.mpr hW1
        by_cases hpe : pref b j.1 n = pref b j.1 (a i)
        · have hps : pref b (j.1 + 1) n = pref b (j.1 + 1) (a i) := by omega
          simp [hpe, hps, hn1, hba, bitRel]
        · have hps : ¬ pref b (j.1 + 1) n = pref b (j.1 + 1) (a i) := by omega
          simp [hpe, hps, hn1, hba, bitRel]
    · simp only [↓reduceIte] at hle_j hle_s hps_W hbW hn ⊢
      rcases (by omega : bitOf b j.1 n = 0 ∨ bitOf b j.1 n = 1) with hn0 | hn1 <;>
        rcases (by omega : bitOf b j.1 (d i) = 0 ∨ bitOf b j.1 (d i) = 1) with hW0 | hW1
      · have hbd' : dBit k b d i j = false := Bool.eq_false_iff.mpr (by rw [ne_eq, hbit_d]; omega)
        by_cases hpe : pref b j.1 n = pref b j.1 (d i)
        · have hps : pref b (j.1 + 1) n = pref b (j.1 + 1) (d i) := by omega
          simp [hpe, hps, hn0, hbd', bitRel]
        · have hps : ¬ pref b (j.1 + 1) n = pref b (j.1 + 1) (d i) := by omega
          simp [hpe, hps, hn0, hbd', bitRel]
      · have hbd' : dBit k b d i j = true := hbit_d.mpr hW1
        by_cases hpe : pref b j.1 n = pref b j.1 (d i)
        · have hps : ¬ pref b (j.1 + 1) n = pref b (j.1 + 1) (d i) := by omega
          simp [hpe, hps, hn0, hbd', bitRel]
        · have hps : ¬ pref b (j.1 + 1) n = pref b (j.1 + 1) (d i) := by omega
          simp [hpe, hps, hn0, hbd', bitRel]
      · have hbd' : dBit k b d i j = false := Bool.eq_false_iff.mpr (by rw [ne_eq, hbit_d]; omega)
        have hpe : ¬ pref b j.1 n = pref b j.1 (d i) := by intro h; omega
        have hps : ¬ pref b (j.1 + 1) n = pref b (j.1 + 1) (d i) := by omega
        simp [hpe, hps, hn1, hbd', bitRel]
      · have hbd' : dBit k b d i j = true := hbit_d.mpr hW1
        by_cases hpe : pref b j.1 n = pref b j.1 (d i)
        · have hps : pref b (j.1 + 1) n = pref b (j.1 + 1) (d i) := by omega
          simp [hpe, hps, hn1, hbd', bitRel]
        · have hps : ¬ pref b (j.1 + 1) n = pref b (j.1 + 1) (d i) := by omega
          simp [hpe, hps, hn1, hbd', bitRel]
  · simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte]
    cases isH <;> cases ha : aBit k b a i j <;> cases hd : dBit k b d i j <;> simp [bitRel]

private lemma canon_exit_mem (k b : ℕ) (a d : Fin k → ℕ) (isH : Bool) (i₀ i : Fin k) (n : ℕ)
    (hn : n < if isH then d i₀ else a i₀) :
    ![canonZSkel k b a d isH i₀ n (.inr (.inr (.inr (.inl i)))),
      canonZSkel k b a d isH i₀ n (.inr (.inr (.inr (.inr (.inl (i, Fin.last b)))))),
      canonZSkel k b a d isH i₀ n (.inr (.inr (.inl i.succ)))] ∈ exitSet := by
  simp only [exitSet, Finset.mem_filter, Finset.mem_univ, true_and, canonZSkel, Fin.val_last,
    Fin.val_succ]
  by_cases hlt : i.1 < i₀.1
  · have hne : i ≠ i₀ := Fin.ne_of_lt hlt
    have hsle : i.1 + 1 ≤ i₀.1 := hlt
    simp only [hlt, hne, ne_eq, not_false_eq_true, hsle, ↓reduceIte]; decide
  · by_cases heq : i = i₀
    · subst heq
      have hsle : ¬ (i.1 + 1 ≤ i.1) := by omega
      have hpe : ¬ pref b b n = pref b b (if isH then d i else a i) := by
        rw [pref_self, pref_self]; exact Nat.ne_of_lt hn
      simp only [lt_irrefl, ne_eq, not_true_eq_false, hpe, hsle, ↓reduceIte]; decide
    · have hgt : i₀.1 < i.1 := lt_of_le_of_ne (Nat.not_lt.mp hlt) (fun h => heq (Fin.ext h.symm))
      have hsle : ¬ (i.1 + 1 ≤ i₀.1) := by omega
      simp only [hlt, heq, ne_eq, not_false_eq_true, hsle, ↓reduceIte]; decide

private lemma canonCol_proper (t k b : ℕ)
    (row : Fin k → (Fin t → Fin 3)) (a d : Fin k → ℕ)
    (hbd : ∀ i, a i < 2 ^ b ∧ d i < 2 ^ b) (isH : Bool) (x : Fin t → Fin 3)
    (σ : Equiv.Perm (Fin 3)) (i₀ : Fin k) (hrow : ∀ v, σ (row i₀ v) = x v)
    (n : Fin (if isH then d i₀ else a i₀)) :
    let G := if isH then graphH t k b row a d else graphG t k b row a d
    let c := Sum.elim x (canonCol t k b row a d isH x σ i₀ n.1)
    ∀ u v, G.Adj u v → c u ≠ c v := by
  intro G c u v huv
  let y := canonCol t k b row a d isH x σ i₀ n.1
  have hsymm : ∀ {R : Fin t ⊕ Node t k b row a d → Fin t ⊕ Node t k b row a d → Prop},
      (∀ u₁ v₁, R u₁ v₁ → c u₁ ≠ c v₁) →
      ∀ u₁ v₁, (mkSymmGraph R).Adj u₁ v₁ → c u₁ ≠ c v₁ := by
    intro R hR u₁ v₁ ⟨_, hr⟩
    rcases hr with hr | hr
    · exact hR u₁ v₁ hr
    · exact (hR v₁ u₁ hr).symm
  have hraw : ∀ u₁ v₁, rawEdge t k b row a d u₁ v₁ → c u₁ ≠ c v₁ := by
    intro u₁ v₁ hr
    rcases hr with ⟨c₁, c₂, hne, rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
        ⟨i, hg⟩ | ⟨i, v', hg⟩ | ⟨i, hg⟩ | ⟨i, j, hg⟩ | ⟨i, hg⟩
    · exact σ.injective.ne (by simpa [c, y, canonCol, canonZSkel] using hne)
    · apply σ.injective.ne; simp [canonZSkel]
    · apply σ.injective.ne; simp [canonZSkel]
    · apply σ.injective.ne; simp [canonZSkel]
    · apply σ.injective.ne; simp [canonZSkel]
    · apply σ.injective.ne; simp [canonZSkel]; cases isH <;> decide
    · apply σ.injective.ne; simp [canonZSkel]; cases isH <;> decide
    · apply σ.injective.ne; simp [canonZSkel]; cases isH <;> decide
    · apply σ.injective.ne; simp [canonZSkel]
    · apply σ.injective.ne; simp [canonZSkel]
    · apply σ.injective.ne
      have hki : ¬ (k ≤ i₀.1) := by have := i₀.2; omega
      simp [canonZSkel, hki]
    · apply σ.injective.ne
      have hki : ¬ (k ≤ i₀.1) := by have := i₀.2; omega
      simp [canonZSkel, hki]
    · let zif : Fin 2 → Fin 3 :=
        ![canonZSkel k b a d isH i₀ n.1 (.inr (.inr (.inl i.castSucc))),
          canonZSkel k b a d isH i₀ n.1 (.inr (.inr (.inr (.inl i))))]
      have hm : zif ∈ enterSet := canon_enter_mem k b a d isH i₀ i n.1
      have hs := (gadget_iff (enumSet enterSet) σ
        (fun j => c (![.inr (vPhase i.castSucc), .inr (vMid i)] j))
        (fun u' => c (.inr (vEnter i u')))).mpr
        ⟨enterSet.equivFin ⟨zif, hm⟩, fun j => by
          have he : enumSet enterSet (enterSet.equivFin ⟨zif, hm⟩) j = zif j := by
            dsimp only [enumSet]; rw [Equiv.symm_apply_apply]
          rw [he]; fin_cases j <;> rfl, funext fun u' => by
          change evalGad enterSet σ zif u' = σ (u' (enterSet.equivFin ⟨zif, hm⟩))
          simp [evalGad, hm]⟩
      rcases hg with ⟨u', v', huv', rfl, rfl⟩ | ⟨j', c', hjc', rfl, rfl⟩ | ⟨j', δ, hδ, rfl, rfl⟩
      · exact hs.1 u' v' huv'
      · exact hs.2.1 j' c' hjc'
      · exact hs.2.2 j' δ hδ
    · let zif : Fin 2 → Fin 3 :=
        ![canonZSkel k b a d isH i₀ n.1 (.inr (.inr (.inr (.inl i)))), σ.symm (x v')]
      have hm : zif ∈ pinSet (row i v') := canon_pin_mem t k b row a d isH x σ i₀ hrow n.1 i v'
      have hs := (gadget_iff (enumSet (pinSet (row i v'))) σ
        (fun j => c (![.inr (vMid i), .inl v'] j))
        (fun u' => c (.inr (vPin i v' u')))).mpr
        ⟨(pinSet (row i v')).equivFin ⟨zif, hm⟩, fun j => by
          have he : enumSet (pinSet (row i v')) ((pinSet (row i v')).equivFin ⟨zif, hm⟩) j = zif j := by
            dsimp only [enumSet]; rw [Equiv.symm_apply_apply]
          rw [he]
          fin_cases j
          · rfl
          · simp [c, zif], funext fun u' => by
          change evalGad (pinSet (row i v')) σ zif u' = σ (u' ((pinSet (row i v')).equivFin ⟨zif, hm⟩))
          simp [evalGad, hm]⟩
      rcases hg with ⟨u', v'', huv', rfl, rfl⟩ | ⟨j', c', hjc', rfl, rfl⟩ | ⟨j', δ, hδ, rfl, rfl⟩
      · exact hs.1 u' v'' huv'
      · exact hs.2.1 j' c' hjc'
      · exact hs.2.2 j' δ hδ
    · let zif : Fin 2 → Fin 3 :=
        ![canonZSkel k b a d isH i₀ n.1 (.inr (.inr (.inr (.inl i)))),
          canonZSkel k b a d isH i₀ n.1 (.inr (.inr (.inr (.inr (.inl (i, 0))))))]
      have hm : zif ∈ initSet := canon_init_mem k b a d hbd isH i₀ i n.1 n.2
      have hs := (gadget_iff (enumSet initSet) σ
        (fun j => c (![.inr (vMid i), .inr (vCmp i 0)] j))
        (fun u' => c (.inr (vInit i u')))).mpr
        ⟨initSet.equivFin ⟨zif, hm⟩, fun j => by
          have he : enumSet initSet (initSet.equivFin ⟨zif, hm⟩) j = zif j := by
            dsimp only [enumSet]; rw [Equiv.symm_apply_apply]
          rw [he]; fin_cases j <;> rfl, funext fun u' => by
          change evalGad initSet σ zif u' = σ (u' (initSet.equivFin ⟨zif, hm⟩))
          simp [evalGad, hm]⟩
      rcases hg with ⟨u', v', huv', rfl, rfl⟩ | ⟨j', c', hjc', rfl, rfl⟩ | ⟨j', δ, hδ, rfl, rfl⟩
      · exact hs.1 u' v' huv'
      · exact hs.2.1 j' c' hjc'
      · exact hs.2.2 j' δ hδ
    · let zif : Fin 4 → Fin 3 :=
        ![canonZSkel k b a d isH i₀ n.1 (.inr (.inl 3)),
          canonZSkel k b a d isH i₀ n.1 (.inr (.inr (.inr (.inr (.inl (i, j.castSucc)))))),
          canonZSkel k b a d isH i₀ n.1 (.inr (.inr (.inr (.inr (.inr (i, j)))))),
          canonZSkel k b a d isH i₀ n.1 (.inr (.inr (.inr (.inr (.inl (i, j.succ))))))]
      have hm : zif ∈ bitSet k b a d i j := canon_bit_mem k b a d isH i₀ i n.1 n.2 j
      have hs := (gadget_iff (enumSet (bitSet k b a d i j)) σ
        (fun r' => c (![.inr (vP 3), .inr (vCmp i j.castSucc), .inr (vGuess i j), .inr (vCmp i j.succ)] r'))
        (fun u' => c (.inr (vBit i j u')))).mpr
        ⟨(bitSet k b a d i j).equivFin ⟨zif, hm⟩, fun r' => by
          have he : enumSet (bitSet k b a d i j) ((bitSet k b a d i j).equivFin ⟨zif, hm⟩) r' = zif r' := by
            dsimp only [enumSet]; rw [Equiv.symm_apply_apply]
          rw [he]; fin_cases r' <;> rfl, funext fun u' => by
          change evalGad (bitSet k b a d i j) σ zif u' = σ (u' ((bitSet k b a d i j).equivFin ⟨zif, hm⟩))
          simp [evalGad, hm]⟩
      rcases hg with ⟨u', v', huv', rfl, rfl⟩ | ⟨j', c', hjc', rfl, rfl⟩ | ⟨j', δ, hδ, rfl, rfl⟩
      · exact hs.1 u' v' huv'
      · exact hs.2.1 j' c' hjc'
      · exact hs.2.2 j' δ hδ
    · let zif : Fin 3 → Fin 3 :=
        ![canonZSkel k b a d isH i₀ n.1 (.inr (.inr (.inr (.inl i)))),
          canonZSkel k b a d isH i₀ n.1 (.inr (.inr (.inr (.inr (.inl (i, Fin.last b)))))),
          canonZSkel k b a d isH i₀ n.1 (.inr (.inr (.inl i.succ)))]
      have hm : zif ∈ exitSet := canon_exit_mem k b a d isH i₀ i n.1 n.2
      have hs := (gadget_iff (enumSet exitSet) σ
        (fun r' => c (![.inr (vMid i), .inr (vCmp i (Fin.last b)), .inr (vPhase i.succ)] r'))
        (fun u' => c (.inr (vExit i u')))).mpr
        ⟨exitSet.equivFin ⟨zif, hm⟩, fun r' => by
          have he : enumSet exitSet (exitSet.equivFin ⟨zif, hm⟩) r' = zif r' := by
            dsimp only [enumSet]; rw [Equiv.symm_apply_apply]
          rw [he]; fin_cases r' <;> rfl, funext fun u' => by
          change evalGad exitSet σ zif u' = σ (u' (exitSet.equivFin ⟨zif, hm⟩))
          simp [evalGad, hm]⟩
      rcases hg with ⟨u', v', huv', rfl, rfl⟩ | ⟨j', c', hjc', rfl, rfl⟩ | ⟨j', δ, hδ, rfl, rfl⟩
      · exact hs.1 u' v' huv'
      · exact hs.2.1 j' c' hjc'
      · exact hs.2.2 j' δ hδ
  cases isH
  · dsimp only [G, Bool.false_eq_true, ↓reduceIte, graphG] at huv
    refine hsymm ?_ u v huv
    rintro u₁ v₁ (hr | ⟨rfl, rfl⟩)
    · exact hraw u₁ v₁ hr
    · apply σ.injective.ne; simp [canonZSkel]
  · dsimp only [G, ↓reduceIte, graphH] at huv
    refine hsymm ?_ u v huv
    rintro u₁ v₁ (hr | ⟨rfl, rfl⟩)
    · exact hraw u₁ v₁ hr
    · apply σ.injective.ne; simp [canonZSkel]

private lemma proper_extract (t k b : ℕ) (_hk : 0 < k) (_hb : 0 < b)
    (row : Fin k → (Fin t → Fin 3)) (a d : Fin k → ℕ)
    (hbd : ∀ i, a i < 2 ^ b ∧ d i < 2 ^ b) (isH : Bool) (x : Fin t → Fin 3)
    (y : Node t k b row a d → Fin 3) :
    let G := if isH then graphH t k b row a d else graphG t k b row a d
    let c := Sum.elim x y
    (∀ u v, G.Adj u v → c u ≠ c v) →
    ∃ (σ : Equiv.Perm (Fin 3)) (i₀ : Fin k) (_hrow : ∀ v, σ (row i₀ v) = x v)
      (n : Fin (if isH then d i₀ else a i₀)),
      y = canonCol t k b row a d isH x σ i₀ n.1 := by
  intro G c hcol_adj
  have hcol : ∀ u v, u ≠ v →
      (if isH then rawEdge t k b row a d u v ∨ (u = .inr (vP 2) ∧ v = .inr (vP 3))
       else rawEdge t k b row a d u v ∨ (u = .inr (vP 0) ∧ v = .inr (vP 1))) →
      c u ≠ c v := by
    intro u v hne hr
    apply hcol_adj u v
    cases isH
    · simp only [G, Bool.false_eq_true, ↓reduceIte, graphG, mkSymmGraph]
      exact ⟨hne, Or.inl hr⟩
    · simp only [G, ↓reduceIte, graphH, mkSymmGraph]
      exact ⟨hne, Or.inl hr⟩
  have hpal_ne : ∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ → y (vPal c₁) ≠ y (vPal c₂) := by
    intro c₁ c₂ hne
    exact hcol (.inr (vPal c₁)) (.inr (vPal c₂))
      (fun h => hne (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h))))
      (by cases isH <;> exact Or.inl (Or.inl ⟨c₁, c₂, hne, rfl, rfl⟩))
  let σ := palPerm (fun c' => y (vPal c')) hpal_ne
  have hpal : ∀ c' : Fin 3, c (.inr (vPal c')) = σ c' := fun _ => rfl
  let zSk : Skel k b → Fin 3 := fun s => σ.symm (y (.inl s))
  have hz_eq : ∀ s : Skel k b, y (.inl s) = σ (zSk s) := fun s => (σ.apply_symm_apply _).symm
  have hraw : ∀ u v, u ≠ v → rawEdge t k b row a d u v → c u ≠ c v :=
    fun u v hne hr => hcol u v hne (by cases isH <;> exact Or.inl hr)
  have hz_skel : ∀ s₁ s₂ : Skel k b, s₁ ≠ s₂ →
      rawEdge t k b row a d (.inr (.inl s₁)) (.inr (.inl s₂)) → zSk s₁ ≠ zSk s₂ := by
    intro s₁ s₂ hs hr hbad
    apply hraw (.inr (.inl s₁)) (.inr (.inl s₂)) (fun h => hs (Sum.inl.inj (Sum.inr.inj h))) hr
    simp only [c, Sum.elim_inr]
    rw [hz_eq s₁, hz_eq s₂, hbad]
  have hz_pal : ∀ (s : Skel k b) (c' : Fin 3), s ≠ .inl c' →
      rawEdge t k b row a d (.inr (.inl s)) (.inr (vPal c')) → zSk s ≠ c' := by
    intro s c' hs hr hbad
    apply hraw (.inr (.inl s)) (.inr (vPal c')) (fun h => hs (Sum.inl.inj (Sum.inr.inj h))) hr
    have hc' : y (vPal c') = σ c' := hpal c'
    simp only [c, Sum.elim_inr]
    rw [hz_eq s, hc', hbad]
  have hzP0 : zSk (.inr (.inl 0)) = 0 := by
    have h1 := hz_pal (.inr (.inl 0)) 1 (by intro h; cases h) (by simp [rawEdge])
    have h2 := hz_pal (.inr (.inl 0)) 2 (by intro h; cases h) (by simp [rawEdge])
    exact (by decide : ∀ v : Fin 3, v ≠ 1 → v ≠ 2 → v = 0) _ h1 h2
  have hzP2 : zSk (.inr (.inl 2)) = 0 := by
    have h1 := hz_pal (.inr (.inl 2)) 1 (by intro h; cases h) (by simp [rawEdge])
    have h2 := hz_pal (.inr (.inl 2)) 2 (by intro h; cases h) (by simp [rawEdge])
    exact (by decide : ∀ v : Fin 3, v ≠ 1 → v ≠ 2 → v = 0) _ h1 h2
  have hzP1_2 : zSk (.inr (.inl 1)) ≠ 2 :=
    hz_pal (.inr (.inl 1)) 2 (by intro h; cases h) (by simp [rawEdge])
  have hzP3_2 : zSk (.inr (.inl 3)) ≠ 2 :=
    hz_pal (.inr (.inl 3)) 2 (by intro h; cases h) (by simp [rawEdge])
  have hzP13 : zSk (.inr (.inl 1)) ≠ zSk (.inr (.inl 3)) :=
    hz_skel (.inr (.inl 1)) (.inr (.inl 3)) (by intro h; cases h) (by simp [rawEdge])
  have hzP1 : zSk (.inr (.inl 1)) = if isH then 0 else 1 := by
    cases isH
    · have h01 : zSk (.inr (.inl 0)) ≠ zSk (.inr (.inl 1)) := by
        intro hbad
        apply hcol (.inr (vP 0)) (.inr (vP 1)) (by intro h; cases h) (Or.inr ⟨rfl, rfl⟩)
        simp only [c, Sum.elim_inr]
        rw [hz_eq (.inr (.inl 0)), hz_eq (.inr (.inl 1)), hbad]
      rw [hzP0] at h01
      exact (by decide : ∀ v : Fin 3, (0 : Fin 3) ≠ v → v ≠ 2 → v = 1) _ h01 hzP1_2
    · have h23 : zSk (.inr (.inl 2)) ≠ zSk (.inr (.inl 3)) := by
        intro hbad
        apply hcol (.inr (vP 2)) (.inr (vP 3)) (by intro h; cases h) (Or.inr ⟨rfl, rfl⟩)
        simp only [c, Sum.elim_inr]
        rw [hz_eq (.inr (.inl 2)), hz_eq (.inr (.inl 3)), hbad]
      rw [hzP2] at h23
      have hz3 : zSk (.inr (.inl 3)) = 1 :=
        (by decide : ∀ v : Fin 3, (0 : Fin 3) ≠ v → v ≠ 2 → v = 1) _ h23 hzP3_2
      rw [hz3] at hzP13
      exact (by decide : ∀ v : Fin 3, v ≠ 1 → v ≠ 2 → v = 0) _ hzP13 hzP1_2
  have hzP3 : zSk (.inr (.inl 3)) = if isH then 1 else 0 := by
    cases isH <;> simp only [hzP1] at hzP13 <;>
      [exact (by decide : ∀ v : Fin 3, (1 : Fin 3) ≠ v → v ≠ 2 → v = 0) _ hzP13 hzP3_2;
       exact (by decide : ∀ v : Fin 3, (0 : Fin 3) ≠ v → v ≠ 2 → v = 1) _ hzP13 hzP3_2]
  have hzPhase0 : zSk (.inr (.inr (.inl 0))) = 0 := by
    have h1 := hz_pal (.inr (.inr (.inl 0))) 1 (by intro h; cases h) (by simp [rawEdge])
    have h2 := hz_pal (.inr (.inr (.inl 0))) 2 (by intro h; cases h) (by simp [rawEdge])
    exact (by decide : ∀ v : Fin 3, v ≠ 1 → v ≠ 2 → v = 0) _ h1 h2
  have hzPhaseK : zSk (.inr (.inr (.inl ⟨k, Nat.lt_succ_self k⟩))) = 2 := by
    have h0 := hz_pal (.inr (.inr (.inl ⟨k, Nat.lt_succ_self k⟩))) 0 (by intro h; cases h)
      (by simp [rawEdge])
    have h1 := hz_pal (.inr (.inr (.inl ⟨k, Nat.lt_succ_self k⟩))) 1 (by intro h; cases h)
      (by simp [rawEdge])
    exact (by decide : ∀ v : Fin 3, v ≠ 0 → v ≠ 1 → v = 2) _ h0 h1
  have henter_all : ∀ i : Fin k,
      ∃ hz : (fun r' => σ.symm (c (![.inr (vPhase i.castSucc), .inr (vMid i)] r'))) ∈ enterSet,
        ∀ u, y (vEnter i u) = σ (u (enterSet.equivFin ⟨_, hz⟩)) := by
    intro i
    refine gadget_extract_set σ hpal hraw enterSet
      (by rw [enterSet, enterRel_card]; decide)
      ![.inr (vPhase i.castSucc), .inr (vMid i)] (vEnter i)
      (fun u₁ u₂ h => by cases h; rfl) (fun u c' h => by cases h)
      (fun r' u => by fin_cases r' <;> intro h <;> cases h)
      (fun u v hg =>
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hg⟩)))))))))
  have henter_rel : ∀ i : Fin k, enterRel ![zSk (.inr (.inr (.inl i.castSucc))), zSk (.inr (.inr (.inr (.inl i))))] = true := by
    intro i
    obtain ⟨hz, _⟩ := henter_all i
    have heq : (fun r' => σ.symm (c (![.inr (vPhase i.castSucc), .inr (vMid i)] r'))) =
        ![zSk (.inr (.inr (.inl i.castSucc))), zSk (.inr (.inr (.inr (.inl i))))] := by
      funext r'; fin_cases r' <;> simp [c, zSk]
    rw [heq] at hz
    exact (Finset.mem_filter.mp hz).2
  have hpin_all : ∀ (i : Fin k) (v : Fin t),
      ∃ hz : (fun r' => σ.symm (c (![.inr (vMid i), .inl v] r'))) ∈ pinSet (row i v),
        ∀ u, y (vPin i v u) = σ (u ((pinSet (row i v)).equivFin ⟨_, hz⟩)) := by
    intro i v
    refine gadget_extract_set σ hpal hraw (pinSet (row i v))
      (by rw [pinSet, pinRel_card (row i v)]; decide)
      ![.inr (vMid i), .inl v] (vPin i v)
      (fun u₁ u₂ h => by
        have h1 := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))
        have h2 : (⟨v, u₁⟩ : (v : Fin t) × (Fin (pinSet (row i v)).card → Fin 3)) = ⟨v, u₂⟩ :=
          eq_of_heq (Sigma.mk.inj h1).2
        exact eq_of_heq (Sigma.mk.inj h2).2)
      (fun u c' h => by cases h)
      (fun r' u => by fin_cases r' <;> intro h <;> cases h)
      (fun u v' hg => by
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, v, hg⟩))))))))))
  have hpin_rel : ∀ (i : Fin k) (v : Fin t), pinRel (row i v) ![zSk (.inr (.inr (.inr (.inl i)))), σ.symm (x v)] = true := by
    intro i v
    obtain ⟨hz, _⟩ := hpin_all i v
    have heq : (fun r' => σ.symm (c (![.inr (vMid i), .inl v] r'))) =
        ![zSk (.inr (.inr (.inr (.inl i)))), σ.symm (x v)] := by
      funext r'; fin_cases r' <;> simp [c, zSk]
    rw [heq] at hz
    exact (Finset.mem_filter.mp hz).2
  have hinit_all : ∀ i : Fin k,
      ∃ hz : (fun r' => σ.symm (c (![.inr (vMid i), .inr (vCmp i 0)] r'))) ∈ initSet,
        ∀ u, y (vInit i u) = σ (u (initSet.equivFin ⟨_, hz⟩)) := by
    intro i
    refine gadget_extract_set σ hpal hraw initSet
      (by rw [initSet, initRel_card]; decide)
      ![.inr (vMid i), .inr (vCmp i 0)] (vInit i)
      (fun u₁ u₂ h => by cases h; rfl) (fun u c' h => by cases h)
      (fun r' u => by fin_cases r' <;> intro h <;> cases h)
      (fun u v hg => by
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hg⟩)))))))))))
  have hinit_rel : ∀ i : Fin k, initRel ![zSk (.inr (.inr (.inr (.inl i)))), zSk (.inr (.inr (.inr (.inr (.inl (i, 0))))))] = true := by
    intro i
    obtain ⟨hz, _⟩ := hinit_all i
    have heq : (fun r' => σ.symm (c (![.inr (vMid i), .inr (vCmp i 0)] r'))) =
        ![zSk (.inr (.inr (.inr (.inl i)))), zSk (.inr (.inr (.inr (.inr (.inl (i, 0))))))] := by
      funext r'; fin_cases r' <;> simp [c, zSk]
    rw [heq] at hz
    exact (Finset.mem_filter.mp hz).2
  have hbit_all : ∀ (i : Fin k) (j : Fin b),
      ∃ hz : (fun r' => σ.symm (c (![.inr (vP 3), .inr (vCmp i j.castSucc), .inr (vGuess i j), .inr (vCmp i j.succ)] r'))) ∈
          bitSet k b a d i j,
        ∀ u, y (vBit i j u) = σ (u ((bitSet k b a d i j).equivFin ⟨_, hz⟩)) := by
    intro i j
    refine gadget_extract_set σ hpal hraw (bitSet k b a d i j)
      (by rw [bitSet]; exact bitRel_card_pos (aBit k b a i j) (dBit k b d i j))
      ![.inr (vP 3), .inr (vCmp i j.castSucc), .inr (vGuess i j), .inr (vCmp i j.succ)] (vBit i j)
      (fun u₁ u₂ h => by
        have h1 := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
        have h2 : (⟨j, u₁⟩ : (j : Fin b) × (Fin (mBit k b a d i j) → Fin 3)) = ⟨j, u₂⟩ :=
          eq_of_heq (Sigma.mk.inj h1).2
        exact eq_of_heq (Sigma.mk.inj h2).2)
      (fun u c' h => by cases h)
      (fun r' u => by fin_cases r' <;> intro h <;> cases h)
      (fun u v hg => by
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hg⟩))))))))))))
  have hbit_rel : ∀ (i : Fin k) (j : Fin b),
      bitRel (aBit k b a i j) (dBit k b d i j)
        ![zSk (.inr (.inl 3)), zSk (.inr (.inr (.inr (.inr (.inl (i, j.castSucc)))))),
          zSk (.inr (.inr (.inr (.inr (.inr (i, j)))))), zSk (.inr (.inr (.inr (.inr (.inl (i, j.succ))))))] = true := by
    intro i j
    obtain ⟨hz, _⟩ := hbit_all i j
    have heq : (fun r' => σ.symm (c (![.inr (vP 3), .inr (vCmp i j.castSucc), .inr (vGuess i j), .inr (vCmp i j.succ)] r'))) =
        ![zSk (.inr (.inl 3)), zSk (.inr (.inr (.inr (.inr (.inl (i, j.castSucc)))))),
          zSk (.inr (.inr (.inr (.inr (.inr (i, j)))))), zSk (.inr (.inr (.inr (.inr (.inl (i, j.succ))))))] := by
      funext r'; fin_cases r' <;> simp [c, zSk]
    rw [heq] at hz
    exact (Finset.mem_filter.mp hz).2
  have hexit_all : ∀ i : Fin k,
      ∃ hz : (fun r' => σ.symm (c (![.inr (vMid i), .inr (vCmp i (Fin.last b)), .inr (vPhase i.succ)] r'))) ∈ exitSet,
        ∀ u, y (vExit i u) = σ (u (exitSet.equivFin ⟨_, hz⟩)) := by
    intro i
    refine gadget_extract_set σ hpal hraw exitSet
      (by rw [exitSet, exitRel_card]; decide)
      ![.inr (vMid i), .inr (vCmp i (Fin.last b)), .inr (vPhase i.succ)] (vExit i)
      (fun u₁ u₂ h => by cases h; rfl) (fun u c' h => by cases h)
      (fun r' u => by fin_cases r' <;> intro h <;> cases h)
      (fun u v hg => by
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hg⟩))))))))))))
  have hexit_rel : ∀ i : Fin k,
      exitRel ![zSk (.inr (.inr (.inr (.inl i)))), zSk (.inr (.inr (.inr (.inr (.inl (i, Fin.last b)))))),
        zSk (.inr (.inr (.inl i.succ)))] = true := by
    intro i
    obtain ⟨hz, _⟩ := hexit_all i
    have heq : (fun r' => σ.symm (c (![.inr (vMid i), .inr (vCmp i (Fin.last b)), .inr (vPhase i.succ)] r'))) =
        ![zSk (.inr (.inr (.inr (.inl i)))), zSk (.inr (.inr (.inr (.inr (.inl (i, Fin.last b)))))),
          zSk (.inr (.inr (.inl i.succ)))] := by
      funext r'; fin_cases r' <;> simp [c, zSk]
    rw [heq] at hz
    exact (Finset.mem_filter.mp hz).2
  have hP2_ex : ∃ m : ℕ, ∃ hm : m ≤ k, zSk (.inr (.inr (.inl ⟨m, Nat.lt_succ_of_le hm⟩))) = 2 :=
    ⟨k, le_refl k, hzPhaseK⟩
  let m₀ := @Nat.find _ (Classical.decPred _) hP2_ex
  have hm₀_spec := @Nat.find_spec _ (Classical.decPred _) hP2_ex
  have hm₀_le : m₀ ≤ k := hm₀_spec.1
  have hm₀_val : zSk (.inr (.inr (.inl ⟨m₀, Nat.lt_succ_of_le hm₀_le⟩))) = 2 := hm₀_spec.2
  have hm₀_pos : 0 < m₀ := by
    by_contra h0
    have hm0 : m₀ = 0 := by omega
    have hz0 : zSk (.inr (.inr (.inl 0))) = 2 := by
      have hm₀' : (⟨m₀, Nat.lt_succ_of_le hm₀_le⟩ : Fin (k + 1)) = 0 := Fin.ext hm0
      simpa [hm₀'] using hm₀_val
    exact absurd (hzPhase0.symm.trans hz0) (by decide)
  let i₀ : Fin k := ⟨m₀ - 1, by omega⟩
  have hph_before : ∀ (m : ℕ) (hm : m ≤ i₀.1), zSk (.inr (.inr (.inl ⟨m, by omega⟩))) = 0 := by
    intro m hm
    have hlt_m₀ : m < m₀ := by dsimp [i₀] at hm; omega
    have hnot2 : zSk (.inr (.inr (.inl ⟨m, by omega⟩))) ≠ 2 := by
      intro hbad
      exact @Nat.find_min _ (Classical.decPred _) hP2_ex m hlt_m₀ ⟨by omega, hbad⟩
    rcases enterRel_cases (henter_rel ⟨m, by omega⟩) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact h
    · exact absurd h hnot2
  have hph_after : ∀ (m : ℕ) (hlo : i₀.1 < m) (hm : m ≤ k),
      zSk (.inr (.inr (.inl ⟨m, Nat.lt_succ_of_le hm⟩))) = 2 := by
    intro m hlo hm
    obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le (show m₀ ≤ m by dsimp [i₀] at hlo; omega)
    subst hd'
    induction d' with
    | zero => simpa using hm₀_val
    | succ d' ih =>
      have hm1 : m₀ + d' < k := by omega
      have hlo' : i₀.1 < m₀ + d' := by dsimp [i₀]; omega
      have hcur : zSk (.inr (.inr (.inl (⟨m₀ + d', hm1⟩ : Fin k).castSucc))) = 2 := ih hlo' (by omega)
      have he1 := enterRel_cases (henter_rel ⟨m₀ + d', hm1⟩)
      have hmid2 : zSk (.inr (.inr (.inr (.inl ⟨m₀ + d', hm1⟩)))) = 2 := by
        rcases he1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd (hcur.symm.trans h) (by decide)
        · exact absurd (hcur.symm.trans h) (by decide)
        · exact h
      have he2 := exitRel_cases (hexit_rel ⟨m₀ + d', hm1⟩)
      rcases he2 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩
      · exact absurd (hmid2.symm.trans h) (by decide)
      · exact absurd (hmid2.symm.trans h) (by decide)
      · exact h
  have hph_all : ∀ m : Fin (k + 1), zSk (.inr (.inr (.inl m))) = if m.1 ≤ i₀.1 then 0 else 2 := by
    intro m
    by_cases hle : m.1 ≤ i₀.1
    · simp only [hle, ↓reduceIte]; exact hph_before m.1 hle
    · simp only [hle, ↓reduceIte]; exact hph_after m.1 (Nat.not_le.mp hle) (Nat.le_of_lt_succ m.2)
  have hmid_all : ∀ i : Fin k, zSk (.inr (.inr (.inr (.inl i)))) =
      if i.1 < i₀.1 then 0 else if i = i₀ then 1 else 2 := by
    intro i
    by_cases hlt : i.1 < i₀.1
    · simp only [hlt, ↓reduceIte]
      have h1 : zSk (.inr (.inr (.inl i.castSucc))) = 0 := by rw [hph_all]; simp [Fin.val_castSucc, Nat.le_of_lt hlt]
      have h2 : zSk (.inr (.inr (.inl i.succ))) = 0 := by rw [hph_all]; simp [Fin.val_succ]; omega
      rcases enterRel_cases (henter_rel i) with ⟨_, hm⟩ | ⟨_, hm⟩ | ⟨hp, _⟩
      · exact hm
      · rcases exitRel_cases (hexit_rel i) with ⟨hm0, _, _⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩
        · exact absurd (hm.symm.trans hm0) (by decide)
        · exact absurd (h2.symm.trans hs) (by decide)
        · exact absurd (h2.symm.trans hs) (by decide)
      · exact absurd (h1.symm.trans hp) (by decide)
    · by_cases heq : i = i₀
      · rw [heq]
        simp only [lt_irrefl, ↓reduceIte]
        have h1 : zSk (.inr (.inr (.inl i₀.castSucc))) = 0 := by rw [hph_all]; simp
        have h2 : zSk (.inr (.inr (.inl i₀.succ))) = 2 := by rw [hph_all]; simp
        rcases exitRel_cases (hexit_rel i₀) with ⟨hm, _, hs⟩ | ⟨hm, _, _⟩ | ⟨hm, _, _⟩
        · exact absurd (h2.symm.trans hs) (by decide)
        · exact hm
        · rcases enterRel_cases (henter_rel i₀) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨hp, _⟩
          · exact absurd (hm.symm.trans h) (by decide)
          · exact absurd (hm.symm.trans h) (by decide)
          · exact absurd (h1.symm.trans hp) (by decide)
      · simp only [hlt, heq, ↓reduceIte]
        have hgt : i₀.1 < i.1 := lt_of_le_of_ne (Nat.not_lt.mp hlt) (fun h => heq (Fin.ext h.symm))
        have h1 : zSk (.inr (.inr (.inl i.castSucc))) = 2 := by
          rw [hph_all]; simp [Fin.val_castSucc, Nat.not_le_of_gt hgt]
        rcases enterRel_cases (henter_rel i) with ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨_, hm⟩
        · exact absurd (h1.symm.trans hp) (by decide)
        · exact absurd (h1.symm.trans hp) (by decide)
        · exact hm
  have hrow : ∀ v : Fin t, σ (row i₀ v) = x v := by
    intro v
    have hp := hpin_rel i₀ v
    have hm : zSk (.inr (.inr (.inr (.inl i₀)))) = 1 := by rw [hmid_all]; simp
    rw [hm] at hp
    have hv := pinRel_active hp
    have := congrArg σ hv
    simpa using this.symm
  have hcmp_other : ∀ (i : Fin k), i ≠ i₀ →
      (∀ j : Fin (b + 1), zSk (.inr (.inr (.inr (.inr (.inl (i, j)))))) = 0) ∧
      (∀ j : Fin b, zSk (.inr (.inr (.inr (.inr (.inr (i, j)))))) = 0) := by
    intro i hne
    have hm0 : zSk (.inr (.inr (.inr (.inl i)))) = 0 ∨ zSk (.inr (.inr (.inr (.inl i)))) = 2 := by
      by_cases hlt : i.1 < i₀.1 <;> simp [hmid_all, hlt, hne]
    have hc0 : zSk (.inr (.inr (.inr (.inr (.inl (i, 0)))))) = 0 := by
      rcases initRel_cases (hinit_rel i) with ⟨_, h⟩ | ⟨hm, _⟩ | ⟨_, h⟩
      · exact h
      · rcases hm0 with h | h
        · exact absurd (hm.symm.trans h) (by decide)
        · exact absurd (hm.symm.trans h) (by decide)
      · exact h
    have hcj : ∀ (j : ℕ) (hj : j ≤ b), zSk (.inr (.inr (.inr (.inr (.inl (i, ⟨j, Nat.lt_succ_of_le hj⟩)))))) = 0 := by
      intro j hj
      induction j with
      | zero => exact hc0
      | succ j ih =>
        have hjb : j < b := by omega
        have hc_prev : zSk (.inr (.inr (.inr (.inr (.inl (i, (⟨j, hjb⟩ : Fin b).castSucc)))))) = 0 :=
          ih (by omega)
        have hb' := hbit_rel i ⟨j, hjb⟩
        rw [hzP3, hc_prev] at hb'
        exact (bitRel_step0 hb').2
    refine ⟨fun j => ?_, fun j => ?_⟩
    · exact hcj j.1 (Nat.le_of_lt_succ j.2)
    · have hc_prev : zSk (.inr (.inr (.inr (.inr (.inl (i, j.castSucc)))))) = 0 :=
        hcj j.1 (Nat.le_of_lt j.2)
      have hb' := hbit_rel i j
      rw [hzP3, hc_prev] at hb'
      exact (bitRel_step0 hb').1
  let g : Fin b → Bool := fun j => decide (zSk (.inr (.inr (.inr (.inr (.inr (i₀, j)))))) = 1)
  let nNat := evalPrefix b g b
  let W := if isH then d i₀ else a i₀
  have hW_lt : W < 2 ^ b := by cases isH <;> [exact (hbd i₀).1; exact (hbd i₀).2]
  have hind : ∀ (j : ℕ) (hj : j ≤ b),
      (zSk (.inr (.inr (.inr (.inr (.inl (i₀, ⟨j, Nat.lt_succ_of_le hj⟩)))))) = 1 ∧ evalPrefix b g j = pref b j W) ∨
      (zSk (.inr (.inr (.inr (.inr (.inl (i₀, ⟨j, Nat.lt_succ_of_le hj⟩)))))) = 2 ∧ evalPrefix b g j < pref b j W) := by
    intro j hj
    induction j with
    | zero =>
      left
      refine ⟨?_, ?_⟩
      · have hm : zSk (.inr (.inr (.inr (.inl i₀)))) = 1 := by rw [hmid_all]; simp
        have hi0 := hinit_rel i₀
        rw [hm] at hi0
        rcases initRel_cases hi0 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd h (by decide)
        · exact h
        · exact absurd h (by decide)
      · rw [evalPrefix, pref_zero hW_lt]
    | succ j ih =>
      have hjb : j < b := by omega
      have hb' := hbit_rel i₀ ⟨j, hjb⟩
      rw [hzP3] at hb'
      have hbit_W : ((if isH then dBit k b d i₀ ⟨j, hjb⟩ else aBit k b a i₀ ⟨j, hjb⟩) = true) ↔
          bitOf b j W = 1 := by
        cases isH <;> simp [W, aBit, dBit, bitOf]
      have hbW := bitOf_lt_two b j W
      have hps := pref_succ b j W hjb
      rcases ih (by omega) with ⟨hc1, hp1⟩ | ⟨hc2, hp2⟩
      · have hc_prev : zSk (.inr (.inr (.inr (.inr (.inl (i₀, (⟨j, hjb⟩ : Fin b).castSucc)))))) = 1 := hc1
        rw [hc_prev] at hb'
        rcases bitRel_step1 hb' with ⟨hg0, htf, hc_next⟩ | ⟨hg1, htt, hc_next⟩ | ⟨hg0, htt, hc_next⟩
        · left
          have hgf : g ⟨j, hjb⟩ = false := by simp [g, hg0]
          have hW0 : bitOf b j W = 0 := by
            have : ¬ (bitOf b j W = 1) := by rw [← hbit_W]; simp [htf]
            omega
          refine ⟨hc_next, ?_⟩
          simp only [evalPrefix, hjb, ↓reduceDIte, hgf, Bool.false_eq_true, ↓reduceIte, hp1, hps, hW0]
        · left
          have hgt : g ⟨j, hjb⟩ = true := by simp [g, hg1]
          have hW1 : bitOf b j W = 1 := hbit_W.mp htt
          refine ⟨hc_next, ?_⟩
          simp only [evalPrefix, hjb, ↓reduceDIte, hgt, ↓reduceIte, hp1, hps, hW1]
        · right
          have hgf : g ⟨j, hjb⟩ = false := by simp [g, hg0]
          have hW1 : bitOf b j W = 1 := hbit_W.mp htt
          refine ⟨hc_next, ?_⟩
          simp only [evalPrefix, hjb, ↓reduceDIte, hgf, Bool.false_eq_true, ↓reduceIte, hp1, hps, hW1]
          omega
      · have hc_prev : zSk (.inr (.inr (.inr (.inr (.inl (i₀, (⟨j, hjb⟩ : Fin b).castSucc)))))) = 2 := hc2
        rw [hc_prev] at hb'
        obtain ⟨_, hc_next⟩ := bitRel_step2 hb'
        right
        refine ⟨hc_next, ?_⟩
        by_cases hg : g ⟨j, hjb⟩ = true <;>
          simp only [evalPrefix, hjb, ↓reduceDIte, hg, Bool.false_eq_true, ↓reduceIte, hps] <;> omega
  have hcb2 : zSk (.inr (.inr (.inr (.inr (.inl (i₀, Fin.last b)))))) = 2 := by
    have hm : zSk (.inr (.inr (.inr (.inl i₀)))) = 1 := by rw [hmid_all]; simp
    have he := hexit_rel i₀
    rw [hm] at he
    rcases exitRel_cases he with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩
    · exact absurd h (by decide)
    · exact h
    · exact absurd h (by decide)
  have hn_lt : nNat < W := by
    rcases hind b (le_refl b) with ⟨h1, _⟩ | ⟨_, hp2⟩
    · have h1' : zSk (.inr (.inr (.inr (.inr (.inl (i₀, Fin.last b)))))) = 1 := h1
      exact absurd (hcb2.symm.trans h1') (by decide)
    · rw [pref_self] at hp2; exact hp2
  have hg_vals : ∀ j : Fin b, zSk (.inr (.inr (.inr (.inr (.inr (i₀, j)))))) = 0 ∨
      zSk (.inr (.inr (.inr (.inr (.inr (i₀, j)))))) = 1 := by
    intro j
    have hb' := hbit_rel i₀ j
    rw [hzP3] at hb'
    rcases hind j.1 (Nat.le_of_lt j.2) with ⟨hc1, _⟩ | ⟨hc2, _⟩
    · have hc_prev : zSk (.inr (.inr (.inr (.inr (.inl (i₀, j.castSucc)))))) = 1 := hc1
      rw [hc_prev] at hb'
      rcases bitRel_step1 hb' with ⟨hg0, _⟩ | ⟨hg1, _⟩ | ⟨hg0, _⟩ <;> [left; right; left] <;> assumption
    · have hc_prev : zSk (.inr (.inr (.inr (.inr (.inl (i₀, j.castSucc)))))) = 2 := hc2
      rw [hc_prev] at hb'
      exact (bitRel_step2 hb').1
  let n : Fin (if isH then d i₀ else a i₀) := ⟨nNat, hn_lt⟩
  have hsk_eq : ∀ s : Skel k b, zSk s = canonZSkel k b a d isH i₀ n.1 s := by
    intro s
    rcases s with c' | idx | m | i | ⟨i, j⟩ | ⟨i, j⟩
    · have := hz_eq (.inl c')
      have hc' : y (.inl (.inl c')) = σ c' := hpal c'
      rw [hc'] at this
      exact σ.injective this.symm
    · fin_cases idx <;> simp only [canonZSkel] <;> [exact hzP0; exact hzP1; exact hzP2; exact hzP3]
    · exact hph_all m
    · exact hmid_all i
    · dsimp only [canonZSkel]
      by_cases heq : i = i₀
      · rw [heq]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        rcases hind j.1 (Nat.le_of_lt_succ j.2) with ⟨hc1, hp1⟩ | ⟨hc2, hp2⟩
        · have hp' : pref b j.1 n.1 = pref b j.1 (if isH then d i₀ else a i₀) := by
            rw [pref_evalPrefix b g j.1 (Nat.le_of_lt_succ j.2)]; exact hp1
          simp only [hp', ↓reduceIte]; exact hc1
        · have hp' : ¬ pref b j.1 n.1 = pref b j.1 (if isH then d i₀ else a i₀) := by
            rw [pref_evalPrefix b g j.1 (Nat.le_of_lt_succ j.2)]; exact Nat.ne_of_lt hp2
          simp only [hp', ↓reduceIte]; exact hc2
      · simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte]; exact (hcmp_other i heq).1 j
    · dsimp only [canonZSkel]
      by_cases heq : i = i₀
      · rw [heq]
        simp only [↓reduceIte]
        have hbit_g : bitOf b j.1 n.1 = if g j then 1 else 0 := bitOf_evalPrefix b g j
        rw [hbit_g]
        rcases hg_vals j with h0 | h1
        · have hgf : g j = false := by simp [g, h0]
          simp [hgf, h0]
        · have hgt : g j = true := by simp [g, h1]
          simp [hgt, h1]
      · simp only [heq, ↓reduceIte]; exact (hcmp_other i heq).2 j
  refine ⟨σ, i₀, hrow, n, ?_⟩
  funext w
  rcases w with s | (⟨i, u⟩ | ⟨i, v, u⟩ | ⟨i, u⟩ | ⟨i, j, u⟩ | ⟨i, u⟩)
  · dsimp only [canonCol]; rw [hz_eq s, hsk_eq s]
  · obtain ⟨hz, hu⟩ := henter_all i
    dsimp only [canonCol]
    rw [hu u]
    apply evalGad_eq _ hz u
    funext r'; fin_cases r' <;> simp [c, zSk, hsk_eq]
  · obtain ⟨hz, hu⟩ := hpin_all i v
    dsimp only [canonCol]
    rw [hu u]
    apply evalGad_eq _ hz u
    funext r'; fin_cases r' <;> simp [c, zSk, hsk_eq]
  · obtain ⟨hz, hu⟩ := hinit_all i
    dsimp only [canonCol]
    rw [hu u]
    apply evalGad_eq _ hz u
    funext r'; fin_cases r' <;> simp [c, zSk, hsk_eq]
  · obtain ⟨hz, hu⟩ := hbit_all i j
    dsimp only [canonCol]
    rw [hu u]
    apply evalGad_eq _ hz u
    funext r'; fin_cases r' <;> simp [c, zSk, hsk_eq]
  · obtain ⟨hz, hu⟩ := hexit_all i
    dsimp only [canonCol]
    rw [hu u]
    apply evalGad_eq _ hz u
    funext r'; fin_cases r' <;> simp [c, zSk, hsk_eq]

private lemma canonCol_inj (t k b : ℕ)
    (row : Fin k → (Fin t → Fin 3)) (a d : Fin k → ℕ)
    (hbd : ∀ i, a i < 2 ^ b ∧ d i < 2 ^ b) (isH : Bool) (x : Fin t → Fin 3)
    {σ₁ σ₂ : Equiv.Perm (Fin 3)} {i₁ i₂ : Fin k}
    {n₁ : Fin (if isH then d i₁ else a i₁)} {n₂ : Fin (if isH then d i₂ else a i₂)}
    (heq : canonCol t k b row a d isH x σ₁ i₁ n₁.1 =
           canonCol t k b row a d isH x σ₂ i₂ n₂.1) :
    σ₁ = σ₂ ∧ i₁ = i₂ ∧ n₁.1 = n₂.1 := by
  have hσ : σ₁ = σ₂ := by
    apply Equiv.ext; intro c
    have h := congrFun heq (vPal c)
    simpa [canonCol, canonZSkel] using h
  subst hσ
  have hi : i₁ = i₂ := by
    have h := congrFun heq (vMid i₁)
    have h' : canonZSkel k b a d isH i₁ n₁.1 (.inr (.inr (.inr (.inl i₁)))) =
        canonZSkel k b a d isH i₂ n₂.1 (.inr (.inr (.inr (.inl i₁)))) :=
      σ₁.injective (by simpa [canonCol] using h)
    dsimp only [canonZSkel] at h'
    simp only [lt_irrefl, ↓reduceIte] at h'
    split_ifs at h' with hlt heq'
    · cases h'
    · exact heq'
    · cases h'
  subst hi
  refine ⟨rfl, rfl, ?_⟩
  have hbits : ∀ j : Fin b, bitOf b j.1 n₁.1 = bitOf b j.1 n₂.1 := by
    intro j
    have h := congrFun heq (vGuess i₁ j)
    have h' : canonZSkel k b a d isH i₁ n₁.1 (.inr (.inr (.inr (.inr (.inr (i₁, j)))))) =
        canonZSkel k b a d isH i₁ n₂.1 (.inr (.inr (.inr (.inr (.inr (i₁, j)))))) :=
      σ₁.injective (by simpa [canonCol] using h)
    simp only [canonZSkel, ↓reduceIte] at h'
    have hb1 := bitOf_lt_two b j.1 n₁.1
    have hb2 := bitOf_lt_two b j.1 n₂.1
    by_cases h1 : bitOf b j.1 n₁.1 = 1 <;> by_cases h2 : bitOf b j.1 n₂.1 = 1 <;>
      simp [h1, h2] at h' <;> omega
  have hW : (if isH then d i₁ else a i₁) < 2 ^ b := by
    cases isH <;> [exact (hbd i₁).1; exact (hbd i₁).2]
  have hn1 : n₁.1 < 2 ^ b := lt_trans n₁.2 hW
  have hn2 : n₂.1 < 2 ^ b := lt_trans n₂.2 hW
  have hfn : (fun j' : Fin b => decide (bitOf b j'.1 n₁.1 = 1)) =
      (fun j' : Fin b => decide (bitOf b j'.1 n₂.1 = 1)) := by
    funext j'; simp [hbits j']
  have he1 := evalPrefix_of_bits b n₁.1 hn1 b (le_refl b)
  have he2 := evalPrefix_of_bits b n₂.1 hn2 b (le_refl b)
  rw [pref_self] at he1 he2
  rw [← he1, ← he2, hfn]

private lemma main_count (t k b : ℕ) (hk : 0 < k) (hb : 0 < b)
    (row : Fin k → (Fin t → Fin 3)) (a d : Fin k → ℕ)
    (hbd : ∀ i, a i < 2 ^ b ∧ d i < 2 ^ b) (isH : Bool)
    (h : ℕ) (e : Node t k b row a d ≃ Fin h) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    let lift := Equiv.sumCongr (Equiv.refl (Fin t)) e
    let G := ((if isH then graphH t k b row a d else graphG t k b row a d)).comap lift.symm
    let rename := fun (σ : Equiv.Perm (Fin 3)) (x : Fin t → Fin 3) (v : Fin t) => σ (x v)
    let cnt := fun (x : Fin t → Fin 3) =>
      (Finset.univ.filter (fun y : Fin h → Fin 3 =>
        let c : Fin t ⊕ Fin h → Fin 3 := Sum.elim x y
        ∀ v w, G.Adj v w → c v ≠ c w)).card
    let value := fun (w : Fin k → ℕ) (x : Fin t → Fin 3) =>
      Finset.univ.sum (fun i => w i *
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => rename σ (row i) = x)).card)
    cnt = value (if isH then d else a) := by
  intro lift G rename cnt value
  funext x
  let Graw := if isH then graphH t k b row a d else graphG t k b row a d
  let T := Σ (σ : Equiv.Perm (Fin 3)) (i₀ : Fin k),
    Fin (if rename σ (row i₀) = x then 1 else 0) × Fin (if isH then d i₀ else a i₀)
  have hG_eq : ∀ u v, G.Adj (lift u) (lift v) ↔ Graw.Adj u v := by
    intro u v; cases isH <;> simp [G, Graw, lift]
  have hG_symm : ∀ v w, G.Adj v w → Graw.Adj (lift.symm v) (lift.symm w) := by
    intro v w hvw; cases isH <;> simpa [G, Graw] using hvw
  have hequiv1 :
      { y : Fin h → Fin 3 // ∀ v w, G.Adj v w → Sum.elim x y v ≠ Sum.elim x y w } ≃
      { y : Node t k b row a d → Fin 3 // ∀ u v, Graw.Adj u v → Sum.elim x y u ≠ Sum.elim x y v } :=
    { toFun := fun ⟨y, hy⟩ => ⟨y ∘ e, fun u v huv => by
        have hadj : G.Adj (lift u) (lift v) := (hG_eq u v).mpr huv
        have hne := hy (lift u) (lift v) hadj
        have hu : Sum.elim x y (lift u) = Sum.elim x (y ∘ e) u := by
          cases u <;> simp [lift]
        have hv : Sum.elim x y (lift v) = Sum.elim x (y ∘ e) v := by
          cases v <;> simp [lift]
        rwa [hu, hv] at hne⟩
      invFun := fun ⟨y, hy⟩ => ⟨y ∘ e.symm, fun v w hvw => by
        have hadj : Graw.Adj (lift.symm v) (lift.symm w) := hG_symm v w hvw
        have hne := hy (lift.symm v) (lift.symm w) hadj
        have hv : Sum.elim x (y ∘ e.symm) v = Sum.elim x y (lift.symm v) := by
          cases v <;> simp [lift]
        have hw : Sum.elim x (y ∘ e.symm) w = Sum.elim x y (lift.symm w) := by
          cases w <;> simp [lift]
        rw [hv, hw]; exact hne⟩
      left_inv := fun ⟨y, _⟩ => Subtype.ext (by funext i; simp)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (by funext w; simp) }
  have hex_unique : ∀ y : { y : Node t k b row a d → Fin 3 //
      ∀ u v, Graw.Adj u v → Sum.elim x y u ≠ Sum.elim x y v },
      ∃! p : T, y.1 = canonCol t k b row a d isH x p.1 p.2.1 p.2.2.2.1 := by
    intro ⟨y, hy⟩
    obtain ⟨σ, i₀, hrow, n, heq⟩ := proper_extract t k b hk hb row a d hbd isH x y hy
    have hren : rename σ (row i₀) = x := funext hrow
    let m : Fin (if rename σ (row i₀) = x then 1 else 0) := ⟨0, by simp [hren]⟩
    refine ⟨⟨σ, i₀, m, n⟩, heq, ?_⟩
    rintro ⟨σ', i₀', m', n'⟩ heq'
    have hcomb : canonCol t k b row a d isH x σ' i₀' n'.1 =
        canonCol t k b row a d isH x σ i₀ n.1 := heq'.symm.trans heq
    obtain ⟨hσ, hi, hn⟩ := canonCol_inj t k b row a d hbd isH x hcomb
    subst hσ; subst hi
    have hn' : n' = n := Fin.ext hn
    have hm' : m' = m := Fin.ext (by have h1 := m'.2; have h2 := m.2; split_ifs at h1 h2; omega)
    subst hn'; subst hm'
    rfl
  have hequiv2 :
      { y : Node t k b row a d → Fin 3 // ∀ u v, Graw.Adj u v → Sum.elim x y u ≠ Sum.elim x y v } ≃ T :=
    { toFun := fun y => Classical.choose (hex_unique y)
      invFun := fun ⟨σ, i₀, m, n⟩ =>
        have hren : rename σ (row i₀) = x := by
          by_contra hbad
          have hm := m.2
          simp [hbad] at hm
        ⟨canonCol t k b row a d isH x σ i₀ n.1,
         canonCol_proper t k b row a d hbd isH x σ i₀ (congrFun hren) n⟩
      left_inv := fun y => Subtype.ext (Classical.choose_spec (hex_unique y)).1.symm
      right_inv := fun ⟨σ, i₀, m, n⟩ => by
        dsimp only
        have hren : rename σ (row i₀) = x := by
          by_contra hbad
          have hm := m.2
          simp [hbad] at hm
        have hspec := Classical.choose_spec (hex_unique ⟨canonCol t k b row a d isH x σ i₀ n.1,
          canonCol_proper t k b row a d hbd isH x σ i₀ (congrFun hren) n⟩)
        exact (hspec.2 ⟨σ, i₀, m, n⟩ rfl).symm }
  have hcard : cnt x = Fintype.card T := by
    classical
    dsimp only [cnt]
    trans Fintype.card { y : Fin h → Fin 3 // ∀ v w, G.Adj v w → Sum.elim x y v ≠ Sum.elim x y w }
    · convert (Fintype.card_subtype (fun y : Fin h → Fin 3 =>
        ∀ v w, G.Adj v w → Sum.elim x y v ≠ Sum.elim x y w)).symm
    · exact Fintype.card_congr (hequiv1.trans hequiv2)
  rw [hcard]
  dsimp only [T]
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  rw [Finset.sum_comm]
  dsimp only [value]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_mul, mul_comm]
  congr 1
  · cases isH <;> simp
  · convert (Finset.card_filter (fun σ : Equiv.Perm (Fin 3) => rename σ (row i) = x) Finset.univ).symm

private lemma final_proof : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∃ C : ℕ, 0 < C ∧ ∀ (t k b : ℕ),
  let V := Fin t
  let Word := V → Fin 3
  let rename := fun (σ : Equiv.Perm (Fin 3)) (x : Word) (v : V) => σ (x v)
  let cnt := fun (h : ℕ) (G : SimpleGraph (V ⊕ Fin h)) (x : Word) =>
    (Finset.univ.filter (fun y : Fin h → Fin 3 =>
      let c : V ⊕ Fin h → Fin 3 := Sum.elim x y
      ∀ v w, G.Adj v w → c v ≠ c w)).card
  let swap := fun (h : ℕ) (G H : SimpleGraph (V ⊕ Fin h)) =>
    ∃ p : Fin 4 ↪ Fin h,
      let edge := fun (i j : Fin 4) (v w : V ⊕ Fin h) =>
        (v = Sum.inr (p i) ∧ w = Sum.inr (p j)) ∨
        (v = Sum.inr (p j) ∧ w = Sum.inr (p i))
      ∀ v w, ((G.Adj v w ∧ ¬ H.Adj v w) ↔ edge 0 1 v w) ∧
        ((H.Adj v w ∧ ¬ G.Adj v w) ↔ edge 2 3 v w)
  let narrow := fun (h limit : ℕ) (G H : SimpleGraph (V ⊕ Fin h)) =>
    let E := fun v w => G.Adj v w ∨ H.Adj v w
    (∀ u v : V, ¬ E (.inl u) (.inl v)) ∧
    ∃ (l : ℕ) (B : Fin l → Finset (Fin h)), h + l ≤ limit ∧
      (∀ v, ∃ i, v ∈ B i) ∧
      (∀ u v : Fin h, E (.inr u) (.inr v) → ∃ i, u ∈ B i ∧ v ∈ B i) ∧
      (∀ i j k, i ≤ j → j ≤ k → ∀ v, v ∈ B i → v ∈ B k → v ∈ B j) ∧
      (∀ i, (B i).card ≤ C ∧ (Finset.univ.filter (fun u : V =>
        ∃ v ∈ B i, E (.inl u) (.inr v))).card ≤ 1)
  ∀ (row : Fin k → Word) (a d : Fin k → ℕ),
    (∀ i, a i < 2 ^ b ∧ d i < 2 ^ b) →
    let value := fun (w : Fin k → ℕ) (x : Word) =>
      Finset.univ.sum (fun i => w i *
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => rename σ (row i) = x)).card)
    ∃ (h : ℕ) (G H : SimpleGraph (V ⊕ Fin h)), swap h G H ∧
      narrow h (C * (1 + k * (t+b+1))) G H ∧
      cnt h G = value a ∧ cnt h H = value d) := by
  refine ⟨70000, by omega, ?_⟩
  intro t k b V Word rename cnt swap narrow row a d hbd value
  by_cases hdeg : k = 0 ∨ b = 0
  · exact degenerate_case 70000 (le_refl 70000) t k b row a d hbd hdeg
  · have hk : 0 < k := by omega
    have hb : 0 < b := by omega
    let h := Fintype.card (Node t k b row a d)
    let e := Fintype.equivFin (Node t k b row a d)
    let lift := Equiv.sumCongr (Equiv.refl (Fin t)) e
    let G := (graphG t k b row a d).comap lift.symm
    let H := (graphH t k b row a d).comap lift.symm
    refine ⟨h, G, H, ?_, ?_, ?_, ?_⟩
    · exact main_swap t k b row a d h e
    · exact main_narrow 70000 (le_refl 70000) t k b hk hb row a d h e rfl
    · have hcnt := main_count t k b hk hb row a d hbd false h e
      convert hcnt <;> simp
    · have hcnt := main_count t k b hk hb row a d hbd true h e
      convert hcnt <;> simp

end PEqualNP.Outside.L_pcx_677

theorem PEqualNP.Outside.L_pcx_677 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∃ C : ℕ, 0 < C ∧ ∀ (t k b : ℕ),
  let V := Fin t
  let Word := V → Fin 3
  let rename := fun (σ : Equiv.Perm (Fin 3)) (x : Word) (v : V) => σ (x v)
  let cnt := fun (h : ℕ) (G : SimpleGraph (V ⊕ Fin h)) (x : Word) =>
    (Finset.univ.filter (fun y : Fin h → Fin 3 =>
      let c : V ⊕ Fin h → Fin 3 := Sum.elim x y
      ∀ v w, G.Adj v w → c v ≠ c w)).card
  let swap := fun (h : ℕ) (G H : SimpleGraph (V ⊕ Fin h)) =>
    ∃ p : Fin 4 ↪ Fin h,
      let edge := fun (i j : Fin 4) (v w : V ⊕ Fin h) =>
        (v = Sum.inr (p i) ∧ w = Sum.inr (p j)) ∨
        (v = Sum.inr (p j) ∧ w = Sum.inr (p i))
      ∀ v w, ((G.Adj v w ∧ ¬ H.Adj v w) ↔ edge 0 1 v w) ∧
        ((H.Adj v w ∧ ¬ G.Adj v w) ↔ edge 2 3 v w)
  let narrow := fun (h limit : ℕ) (G H : SimpleGraph (V ⊕ Fin h)) =>
    let E := fun v w => G.Adj v w ∨ H.Adj v w
    (∀ u v : V, ¬ E (.inl u) (.inl v)) ∧
    ∃ (l : ℕ) (B : Fin l → Finset (Fin h)), h + l ≤ limit ∧
      (∀ v, ∃ i, v ∈ B i) ∧
      (∀ u v : Fin h, E (.inr u) (.inr v) → ∃ i, u ∈ B i ∧ v ∈ B i) ∧
      (∀ i j k, i ≤ j → j ≤ k → ∀ v, v ∈ B i → v ∈ B k → v ∈ B j) ∧
      (∀ i, (B i).card ≤ C ∧ (Finset.univ.filter (fun u : V =>
        ∃ v ∈ B i, E (.inl u) (.inr v))).card ≤ 1)
  ∀ (row : Fin k → Word) (a d : Fin k → ℕ),
    (∀ i, a i < 2 ^ b ∧ d i < 2 ^ b) →
    let value := fun (w : Fin k → ℕ) (x : Word) =>
      Finset.univ.sum (fun i => w i *
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => rename σ (row i) = x)).card)
    ∃ (h : ℕ) (G H : SimpleGraph (V ⊕ Fin h)), swap h G H ∧
      narrow h (C * (1 + k * (t+b+1))) G H ∧
      cnt h G = value a ∧ cnt h H = value d) := by
  exact PEqualNP.Outside.L_pcx_677.final_proof
