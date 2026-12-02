import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib
import PEqualNP.MetaComplexity.L115530

/-!
# L-meta-115544

Edge `{i, j}` with `i < j` sits at input `j * (j - 1) / 2 + i`. Two cases on whether some
graph with edges only inside `S` and no `k` pairwise joined vertices has `B` true.
-/

namespace PEqualNP.MetaComplexity.Cut115544

open PEqualNP.MetaComplexity.Star115530

/-- The input of the pair `i < j`. -/
def rd {v : ℕ} (x : Fin (v * (v - 1) / 2) → Bool) (i j : Fin v) : Bool :=
  (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false

theorem rd_eq {v : ℕ} (x : Fin (v * (v - 1) / 2) → Bool) (i j : Fin v) (hij : (i : ℕ) < (j : ℕ)) :
    rd x i j = x ⟨(j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ), e_lt hij j.isLt⟩ :=
  getD_ofFn x _ _

theorem rd_false {v : ℕ} (i j : Fin v) (hij : (i : ℕ) < (j : ℕ)) :
    rd (fun _ : Fin (v * (v - 1) / 2) => false) i j = false := by
  rw [rd_eq _ i j hij]

theorem le_of_pairs {v : ℕ} (h x : Fin (v * (v - 1) / 2) → Bool)
    (hp : ∀ i j : Fin v, (i : ℕ) < (j : ℕ) → rd h i j = true → rd x i j = true) :
    ∀ e, h e = true → x e = true := by
  intro e he
  obtain ⟨i, j, hij, hjv, hej⟩ := e_surj v e e.isLt
  have hiv : i < v := by omega
  have hq := hp ⟨i, hiv⟩ ⟨j, hjv⟩ hij
  rw [rd_eq h _ _ hij, rd_eq x _ _ hij] at hq
  have hE : (⟨j * (j - 1) / 2 + i, e_lt hij hjv⟩ : Fin (v * (v - 1) / 2)) = e := Fin.ext hej.symm
  rw [hE] at hq
  exact hq he

theorem caseA {v : ℕ} (k : ℕ) (S : Finset (Fin v)) (B : (Fin (v * (v - 1) / 2) → Bool) → Bool)
    (hB : ∀ x y : Fin (v * (v - 1) / 2) → Bool, (∀ e, x e = true → y e = true) →
      B x = true → B y = true)
    (h : Fin (v * (v - 1) / 2) → Bool)
    (hoff : ∀ i j : Fin v, (i : ℕ) < (j : ℕ) → ¬ (i ∈ S ∧ j ∈ S) → rd h i j = false)
    (hfree : ¬ ∃ K : Finset (Fin v), K.card = k ∧
      ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → rd h i j = true)
    (hBh : B h = true) (x : Fin (v * (v - 1) / 2) → Bool)
    (hx : ∀ i j : Fin v, (i : ℕ) < (j : ℕ) → (i ∈ S ∨ j ∈ S) → rd x i j = rd h i j) :
    ((∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → rd x i j = true)
        ∧ B x = true) ↔
      (∃ K : Finset (Fin v), K.card = k ∧ (∀ i ∈ K, i ∉ S) ∧
        ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → rd x i j = true) := by
  constructor
  · rintro ⟨⟨K, hK, hcl⟩, _⟩
    refine ⟨K, hK, ?_, hcl⟩
    intro a haK haS
    have hsub : ∀ b ∈ K, b ∈ S := by
      intro b hb
      rcases lt_trichotomy (a : ℕ) b with h1 | h1 | h1
      · have hj := hcl a haK b hb h1
        rw [hx a b h1 (Or.inl haS)] at hj
        by_contra hbS
        rw [hoff a b h1 (fun hp => hbS hp.2)] at hj
        exact Bool.false_ne_true hj
      · rw [show b = a from Fin.ext h1.symm]
        exact haS
      · have hj := hcl b hb a haK h1
        rw [hx b a h1 (Or.inr haS)] at hj
        by_contra hbS
        rw [hoff b a h1 (fun hp => hbS hp.1)] at hj
        exact Bool.false_ne_true hj
    apply hfree
    refine ⟨K, hK, fun i hi j hj hij => ?_⟩
    rw [← hx i j hij (Or.inl (hsub i hi))]
    exact hcl i hi j hj hij
  · rintro ⟨K, hK, _, hcl⟩
    refine ⟨⟨K, hK, hcl⟩, hB h x ?_ hBh⟩
    apply le_of_pairs
    intro i j hij hh
    by_cases hs : i ∈ S ∨ j ∈ S
    · rw [hx i j hij hs]
      exact hh
    · exfalso
      rw [hoff i j hij (fun hp => hs (Or.inl hp.1))] at hh
      exact Bool.false_ne_true hh

theorem caseB {v : ℕ} (k : ℕ) (S : Finset (Fin v)) (B : (Fin (v * (v - 1) / 2) → Bool) → Bool)
    (hk1 : k = 1 → ∃ w : Fin v, w ∈ S)
    (hnot : ∀ h : Fin (v * (v - 1) / 2) → Bool,
      (∀ i j : Fin v, (i : ℕ) < (j : ℕ) → ¬ (i ∈ S ∧ j ∈ S) → rd h i j = false) →
      B h = true →
      ∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → rd h i j = true)
    (x : Fin (v * (v - 1) / 2) → Bool)
    (hx : ∀ i j : Fin v, (i : ℕ) < (j : ℕ) → (i ∉ S ∨ j ∉ S) →
      rd x i j = rd (fun _ : Fin (v * (v - 1) / 2) => false) i j) :
    ((∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → rd x i j = true)
        ∨ B x = true) ↔
      (∃ K : Finset (Fin v), K.card = k ∧ (∀ i ∈ K, i ∈ S) ∧
        ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → rd x i j = true) := by
  have hoffx : ∀ i j : Fin v, (i : ℕ) < (j : ℕ) → ¬ (i ∈ S ∧ j ∈ S) → rd x i j = false := by
    intro i j hij hn
    rw [hx i j hij (not_and_or.mp hn), rd_false i j hij]
  constructor
  · intro hf
    have hcl : ∃ K : Finset (Fin v), K.card = k ∧
        ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → rd x i j = true :=
      hf.elim id (fun hb => hnot x hoffx hb)
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k
      · exact ⟨∅, by simp, by simp, by simp⟩
      · obtain ⟨w, hw⟩ := hk1 rfl
        refine ⟨{w}, by simp, by simpa using hw, ?_⟩
        intro i hi j hj hij
        rw [Finset.mem_singleton] at hi hj
        subst hi
        subst hj
        exact absurd hij (lt_irrefl _)
    · obtain ⟨K, hK, hcl⟩ := hcl
      refine ⟨K, hK, ?_, hcl⟩
      intro a ha
      obtain ⟨b, hb, hab⟩ := Finset.exists_mem_ne (show 1 < K.card by omega) a
      rcases lt_trichotomy (a : ℕ) b with h1 | h1 | h1
      · have hj := hcl a ha b hb h1
        by_contra haS
        rw [hoffx a b h1 (fun hp => haS hp.1)] at hj
        exact Bool.false_ne_true hj
      · exact absurd (Fin.ext h1.symm) hab
      · have hj := hcl b hb a ha h1
        by_contra haS
        rw [hoffx b a h1 (fun hp => haS hp.2)] at hj
        exact Bool.false_ne_true hj
  · rintro ⟨K, hK, _, hcl⟩
    exact Or.inl ⟨K, hK, hcl⟩

end PEqualNP.MetaComplexity.Cut115544

theorem PEqualNP.MetaComplexity.L115544 : ∀ (v k : ℕ) (S : Finset (Fin v)) (B : (Fin (v * (v - 1) / 2) → Bool) → Bool),
  (k = 1 → ∃ w : Fin v, w ∈ S) →
  (∀ x y : Fin (v * (v - 1) / 2) → Bool, (∀ e, x e = true → y e = true) → B x = true → B y = true) →
  (∃ ρ : Fin (v * (v - 1) / 2) → Bool, ∀ x : Fin (v * (v - 1) / 2) → Bool,
    (∀ i j : Fin v, (i : ℕ) < (j : ℕ) → (i ∈ S ∨ j ∈ S) →
      (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = (List.ofFn ρ).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false) →
    (((∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ∧ B x = true) ↔
      (∃ K : Finset (Fin v), K.card = k ∧ (∀ i ∈ K, i ∉ S) ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) ∨
  (∃ ρ : Fin (v * (v - 1) / 2) → Bool, ∀ x : Fin (v * (v - 1) / 2) → Bool,
    (∀ i j : Fin v, (i : ℕ) < (j : ℕ) → (i ∉ S ∨ j ∉ S) →
      (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = (List.ofFn ρ).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false) →
    (((∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ∨ B x = true) ↔
      (∃ K : Finset (Fin v), K.card = k ∧ (∀ i ∈ K, i ∈ S) ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) := by
  intro v k S B hk1 hB
  by_cases hP : ∃ h : Fin (v * (v - 1) / 2) → Bool,
      (∀ i j : Fin v, (i : ℕ) < (j : ℕ) → ¬ (i ∈ S ∧ j ∈ S) →
        PEqualNP.MetaComplexity.Cut115544.rd h i j = false) ∧
      (¬ ∃ K : Finset (Fin v), K.card = k ∧
        ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → PEqualNP.MetaComplexity.Cut115544.rd h i j = true) ∧
      B h = true
  · obtain ⟨h, hoff, hfree, hBh⟩ := hP
    exact Or.inl ⟨h, fun x hx =>
      PEqualNP.MetaComplexity.Cut115544.caseA k S B hB h hoff hfree hBh x hx⟩
  · refine Or.inr ⟨fun _ => false, fun x hx =>
      PEqualNP.MetaComplexity.Cut115544.caseB k S B hk1 ?_ x hx⟩
    intro h hoff hBh
    by_contra hc
    exact hP ⟨h, hoff, hc, hBh⟩
