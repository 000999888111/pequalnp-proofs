import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_meta_61210_aux

open Classical in
private lemma card_perm_maps_to_block {m t : ℕ} (ht : t ≤ m)
    (S T : Finset (Fin m)) (hT : T.card = t) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
      Finset.univ.filter (fun x : Fin m => σ x ∈ T) = S)).card ≤
    t.factorial * (m - t).factorial := by
  by_cases hS : S.card = t
  · let Valid := Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
      Finset.univ.filter (fun x : Fin m => σ x ∈ T) = S)
    let Sc : Finset (Fin m) := Finset.univ \ S
    let Tc : Finset (Fin m) := Finset.univ \ T
    have hSc : Sc.card = m - t := by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) S
      simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at this
      dsimp [Sc]; omega
    have hTc : Tc.card = m - t := by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) T
      simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at this
      dsimp [Tc]; omega
    let E1 := {x : Fin m // x ∈ S} ≃ {y : Fin m // y ∈ T}
    let E2 := {x : Fin m // x ∈ Sc} ≃ {y : Fin m // y ∈ Tc}
    let toPair : (σ : Equiv.Perm (Fin m)) → σ ∈ Valid → E1 × E2 := fun σ hσ =>
      have hpre : ∀ x : Fin m, σ x ∈ T ↔ x ∈ S := by
        intro x
        have heq := (Finset.mem_filter.mp hσ).2
        have hx : x ∈ Finset.univ.filter (fun x : Fin m => σ x ∈ T) ↔ x ∈ S := by rw [heq]
        simpa using hx
      let f1 : E1 := Equiv.ofBijective (fun x => ⟨σ x.1, (hpre x.1).mpr x.2⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h =>
          Subtype.ext (σ.injective (congrArg Subtype.val h)),
          by rw [Fintype.card_coe, Fintype.card_coe, hS, hT]⟩)
      let f2 : E2 := Equiv.ofBijective (fun x => ⟨σ x.1,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
            (Finset.mem_sdiff.mp x.2).2 ((hpre x.1).mp h)⟩⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h =>
          Subtype.ext (σ.injective (congrArg Subtype.val h)),
          by rw [Fintype.card_coe, Fintype.card_coe, hSc, hTc]⟩)
      (f1, f2)
    have hdef1 : E1 :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS])).trans
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT])).symm
    have hdef2 : E2 :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSc])).trans
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTc])).symm
    let mapFn : Equiv.Perm (Fin m) → E1 × E2 := fun σ =>
      if hσ : σ ∈ Valid then toPair σ hσ else (hdef1, hdef2)
    have hle : Valid.card ≤ (Finset.univ : Finset (E1 × E2)).card := by
      apply Finset.card_le_card_of_injOn mapFn
      · intro σ _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
      · intro σ1 h1 σ2 h2 heq
        simp only [Finset.mem_coe] at h1 h2
        dsimp [mapFn] at heq; simp only [h1, h2, ↓reduceDIte] at heq
        apply Equiv.ext; intro x
        by_cases hxS : x ∈ S
        · have h1' := congrArg (fun p : E1 × E2 => (p.1 ⟨x, hxS⟩).1) heq
          dsimp only [toPair] at h1'
          rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply] at h1'
          exact h1'
        · have hxSc : x ∈ Sc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩
          have h2' := congrArg (fun p : E1 × E2 => (p.2 ⟨x, hxSc⟩).1) heq
          dsimp only [toPair] at h2'
          rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply] at h2'
          exact h2'
    have hE1 : Fintype.card E1 = t.factorial := by
      have e : {x : Fin m // x ∈ S} ≃ Fin t := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS])
      have e' : {y : Fin m // y ∈ T} ≃ Fin t := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT])
      rw [Fintype.card_equiv (e.trans e'.symm), Fintype.card_coe, hS]
    have hE2 : Fintype.card E2 = (m - t).factorial := by
      have e : {x : Fin m // x ∈ Sc} ≃ Fin (m - t) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSc])
      have e' : {y : Fin m // y ∈ Tc} ≃ Fin (m - t) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTc])
      rw [Fintype.card_equiv (e.trans e'.symm), Fintype.card_coe, hSc]
    rw [Finset.card_univ, Fintype.card_prod, hE1, hE2] at hle
    exact hle
  · have hemp : Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
        Finset.univ.filter (fun x : Fin m => σ x ∈ T) = S) = ∅ := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hEq
      have hcard : (Finset.univ.filter (fun x : Fin m => σ x ∈ T)).card = T.card := by
        have himg : Finset.univ.filter (fun x : Fin m => σ x ∈ T) = T.image σ.symm := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hx; exact ⟨σ x, hx, σ.symm_apply_apply x⟩
          · rintro ⟨y, hy, rfl⟩; simpa using hy
        rw [himg, Finset.card_image_of_injective _ σ.symm.injective]
      rw [hEq, hT] at hcard
      exact hS hcard
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _

private lemma no_col2_triangle {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (a b c : Fin n) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    ¬ (∃ f : Fin n → Fin 2, ∀ i ∈ U, ∀ j ∈ U, G.Adj i j → f i ≠ f j) := by
  rintro ⟨f, hf⟩
  have h1 := hf a ha b hb hab
  have h2 := hf b hb c hc hbc
  have h3 := hf a ha c hc hac
  have : ∀ x y z : Fin 2, x ≠ y → y ≠ z → x ≠ z → False := by decide
  exact this (f a) (f b) (f c) h1 h2 h3

private lemma no_col3_k4 {n : ℕ} (hn : 4 ≤ n) :
    let K : SimpleGraph (Fin n) := ⊤
    ¬ (∃ f : Fin n → Fin 3, ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ (Finset.univ : Finset (Fin n)),
      K.Adj i j → f i ≠ f j) := by
  intro K
  rintro ⟨f, hf⟩
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  let v3 : Fin n := ⟨3, by omega⟩
  have h01 : (f v0).val ≠ (f v1).val := Fin.val_ne_of_ne (hf v0 (Finset.mem_univ _) v1 (Finset.mem_univ _) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1] at this; omega))
  have h02 : (f v0).val ≠ (f v2).val := Fin.val_ne_of_ne (hf v0 (Finset.mem_univ _) v2 (Finset.mem_univ _) (by intro h; have := congrArg Fin.val h; dsimp [v0, v2] at this; omega))
  have h03 : (f v0).val ≠ (f v3).val := Fin.val_ne_of_ne (hf v0 (Finset.mem_univ _) v3 (Finset.mem_univ _) (by intro h; have := congrArg Fin.val h; dsimp [v0, v3] at this; omega))
  have h12 : (f v1).val ≠ (f v2).val := Fin.val_ne_of_ne (hf v1 (Finset.mem_univ _) v2 (Finset.mem_univ _) (by intro h; have := congrArg Fin.val h; dsimp [v1, v2] at this; omega))
  have h13 : (f v1).val ≠ (f v3).val := Fin.val_ne_of_ne (hf v1 (Finset.mem_univ _) v3 (Finset.mem_univ _) (by intro h; have := congrArg Fin.val h; dsimp [v1, v3] at this; omega))
  have h23 : (f v2).val ≠ (f v3).val := Fin.val_ne_of_ne (hf v2 (Finset.mem_univ _) v3 (Finset.mem_univ _) (by intro h; have := congrArg Fin.val h; dsimp [v2, v3] at this; omega))
  have hb0 := (f v0).isLt; have hb1 := (f v1).isLt; have hb2 := (f v2).isLt; have hb3 := (f v3).isLt
  omega

open Classical in
private lemma main_thm (n d R eYes eNo : Nat) (hn : 6 ≤ n) (hR : 0 < R)
    (ask : Fin R → List Bool → Option (Finset (Fin n)))
    (answer : Fin R → List Bool → Bool) :
    let V := Fin n
    let proper := fun (G : SimpleGraph V) (U : Finset V) (k : Nat) =>
      ∃ f : V → Fin k, ∀ i ∈ U, ∀ j ∈ U, G.Adj i j → f i ≠ f j
    let pass := fun (G : SimpleGraph V) (A : Finset V) =>
      (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) ∧ proper G (Finset.univ \ A) 2
    let run := fun (s : Fin R) (G : SimpleGraph V) =>
      let history := (List.range d).foldl (fun (h : List Bool) _ =>
        ((ask s h).elim false (fun A => decide (pass G A))) :: h) [decide (proper G Finset.univ 2)]
      answer s history
    let cost := ∑ s : Fin R, ((Finset.range d).filter (fun j =>
      (ask s (List.replicate (j + 1) false)).isSome)).card
    (∀ G : SimpleGraph V, proper G Finset.univ 3 →
      (Finset.univ.filter (fun s : Fin R => run s G = false)).card ≤ eYes) →
    (∀ G : SimpleGraph V, ¬ proper G Finset.univ 3 →
      (Finset.univ.filter (fun s : Fin R => run s G = true)).card ≤ eNo) →
    (R - (eYes + eNo)) * (3 * (n / 3)).choose (n / 3) ≤ 3 * cost := by
  intro V proper pass run cost hYes hNo
  let t := n / 3
  have ht2 : 2 ≤ t := by dsimp [t]; omega
  have h3t : 3 * t ≤ n := by dsimp [t]; omega
  let blk : Fin (3 * t) → Fin 3 := fun x =>
    if x.val < t then 0 else if x.val < 2 * t then 1 else 2
  let GOf : Equiv.Perm (Fin (3 * t)) → SimpleGraph V := fun σ =>
    { Adj := fun u v => ∃ (hu : u.val < 3 * t) (hv : v.val < 3 * t),
        blk (σ ⟨u.val, hu⟩) ≠ blk (σ ⟨v.val, hv⟩)
      symm := ⟨fun _ _ ⟨hu, hv, hne⟩ => ⟨hv, hu, hne.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, hne⟩ => hne rfl⟩ }
  have hG_col3 : ∀ σ, proper (GOf σ) Finset.univ 3 := by
    intro σ
    refine ⟨fun v => if hv : v.val < 3 * t then blk (σ ⟨v.val, hv⟩) else 0, ?_⟩
    rintro i _ j _ ⟨hi, hj, hne⟩
    simp only [hi, hj, ↓reduceDIte]
    exact hne
  have hG_not2 : ∀ σ, ¬ proper (GOf σ) Finset.univ 2 := by
    intro σ
    let x0 : Fin (3 * t) := σ.symm ⟨0, by omega⟩
    let x1 : Fin (3 * t) := σ.symm ⟨t, by omega⟩
    let x2 : Fin (3 * t) := σ.symm ⟨2 * t, by omega⟩
    let v0 : V := ⟨x0.val, by omega⟩
    let v1 : V := ⟨x1.val, by omega⟩
    let v2 : V := ⟨x2.val, by omega⟩
    have hb0 : blk (σ x0) = 0 := by dsimp [x0, blk]; simp [show 0 < t by omega]
    have hb1 : blk (σ x1) = 1 := by
      dsimp [x1, blk]
      have h1 : ¬ (t < t) := by omega
      have h2 : t < 2 * t := by omega
      simp [h1, h2]
    have hb2 : blk (σ x2) = 2 := by
      dsimp [x2, blk]
      have h1 : ¬ (2 * t < t) := by omega
      have h2 : ¬ (2 * t < 2 * t) := by omega
      simp [h1, h2]
    exact no_col2_triangle (GOf σ) Finset.univ v0 v1 v2 (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
      ⟨x0.isLt, x1.isLt, by simp [v0, v1, hb0, hb1]⟩
      ⟨x1.isLt, x2.isLt, by simp [v1, v2, hb1, hb2]⟩
      ⟨x0.isLt, x2.isLt, by simp [v0, v2, hb0, hb2]⟩
  let Tblk : Fin 3 → Finset (Fin (3 * t)) := fun c => Finset.univ.filter (fun y => blk y = c)
  have hTblk_card : ∀ c : Fin 3, (Tblk c).card = t := by
    intro c
    let f : Fin t → Fin (3 * t) := fun j => ⟨c.val * t + j.val, by
      have hc : c.val ≤ 2 := by omega
      have hj : j.val < t := j.isLt
      nlinarith⟩
    have hinj : Function.Injective f := by
      intro j1 j2 heq
      have := congrArg Fin.val heq; dsimp [f] at this; exact Fin.ext (by omega)
    have himg : Tblk c = Finset.univ.image f := by
      ext y
      simp only [Tblk, blk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hy
        fin_cases c
        · have hy1 : y.val < t := by
            by_contra h1; by_cases h2 : y.val < 2 * t <;> simp [h1, h2] at hy
          exact ⟨⟨y.val, hy1⟩, Fin.ext (by dsimp [f]; omega)⟩
        · have hy1 : ¬ (y.val < t) ∧ y.val < 2 * t := by
            by_cases h1 : y.val < t
            · simp [h1] at hy
            · by_cases h2 : y.val < 2 * t
              · exact ⟨h1, h2⟩
              · simp [h1, h2] at hy
          exact ⟨⟨y.val - t, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
        · have hy1 : ¬ (y.val < t) ∧ ¬ (y.val < 2 * t) := by
            by_cases h1 : y.val < t
            · simp [h1] at hy
            · by_cases h2 : y.val < 2 * t
              · simp [h1, h2] at hy
              · exact ⟨h1, h2⟩
          exact ⟨⟨y.val - 2 * t, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
      · rintro ⟨j, rfl⟩
        fin_cases c
        · dsimp [f]; split_ifs <;> omega
        · dsimp [f]; split_ifs <;> omega
        · dsimp [f]; split_ifs <;> omega
    rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hpass_iff : ∀ (σ : Equiv.Perm (Fin (3 * t))) (A : Finset V),
      pass (GOf σ) A →
      ∃ c : Fin 3, Finset.univ.filter (fun x : Fin (3 * t) => σ x ∈ Tblk c) =
        Finset.univ.filter (fun x : Fin (3 * t) => (⟨x.val, by omega⟩ : V) ∈ A) := by
    intro σ A ⟨hind, hcol2⟩
    let SA : Finset (Fin (3 * t)) := Finset.univ.filter (fun x : Fin (3 * t) => (⟨x.val, by omega⟩ : V) ∈ A)
    have hsame_blk : ∀ x ∈ SA, ∀ y ∈ SA, blk (σ x) = blk (σ y) := by
      intro x hx y hy
      by_contra hne
      have hxA : (⟨x.val, by omega⟩ : V) ∈ A := (Finset.mem_filter.mp hx).2
      have hyA : (⟨y.val, by omega⟩ : V) ∈ A := (Finset.mem_filter.mp hy).2
      exact hind _ hxA _ hyA ⟨x.isLt, y.isLt, hne⟩
    have hex_blk : ∃ c : Fin 3, ∀ x ∈ SA, blk (σ x) = c := by
      by_cases hemp : SA = ∅
      · exact ⟨0, fun x hx => by rw [hemp] at hx; simp at hx⟩
      · obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        exact ⟨blk (σ x0), fun x hx => hsame_blk x hx x0 hx0⟩
    obtain ⟨c, hc⟩ := hex_blk
    refine ⟨c, ?_⟩
    ext x
    simp only [Tblk, SA, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hbx
      by_contra hxnot
      have hne_c : ∀ c' : Fin 3, c' ≠ c → ∃ z : Fin (3 * t), blk (σ z) = c' ∧ (⟨z.val, by omega⟩ : V) ∉ A := by
        intro c' hc'
        have hneT : (Tblk c').Nonempty := Finset.card_pos.mp (by rw [hTblk_card c']; omega)
        obtain ⟨y, hy⟩ := hneT
        refine ⟨σ.symm y, ?_, ?_⟩
        · simpa [Tblk] using hy
        · intro hzA
          have hzS : σ.symm y ∈ SA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzA⟩
          have h1 := hc (σ.symm y) hzS
          have h2 : blk y = c' := (Finset.mem_filter.mp hy).2
          rw [Equiv.apply_symm_apply] at h1
          exact hc' (h2.symm.trans h1)
      have hother : ∃ c1 c2 : Fin 3, c1 ≠ c ∧ c2 ≠ c ∧ c1 ≠ c2 := by
        fin_cases c
        · exact ⟨1, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 1, by decide, by decide, by decide⟩
      obtain ⟨c1, c2, h1c, h2c, h12⟩ := hother
      obtain ⟨z1, hz1b, hz1n⟩ := hne_c c1 h1c
      obtain ⟨z2, hz2b, hz2n⟩ := hne_c c2 h2c
      have hxU : (⟨x.val, by omega⟩ : V) ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxnot⟩
      have hz1U : (⟨z1.val, by omega⟩ : V) ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz1n⟩
      have hz2U : (⟨z2.val, by omega⟩ : V) ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz2n⟩
      exact no_col2_triangle (GOf σ) (Finset.univ \ A)
        ⟨x.val, by omega⟩ ⟨z1.val, by omega⟩ ⟨z2.val, by omega⟩ hxU hz1U hz2U
        ⟨x.isLt, z1.isLt, by rw [hbx, hz1b]; exact h1c.symm⟩
        ⟨z1.isLt, z2.isLt, by rw [hz1b, hz2b]; exact h12⟩
        ⟨x.isLt, z2.isLt, by rw [hbx, hz2b]; exact h2c.symm⟩ hcol2
    · intro hxA
      exact hc x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA⟩)
  have hpass_card : ∀ A : Finset V,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin (3 * t)) => pass (GOf σ) A)).card ≤
      3 * (t.factorial * (2 * t).factorial) := by
    intro A
    let SA : Finset (Fin (3 * t)) := Finset.univ.filter (fun x : Fin (3 * t) => (⟨x.val, by omega⟩ : V) ∈ A)
    have hsub : Finset.univ.filter (fun σ : Equiv.Perm (Fin (3 * t)) => pass (GOf σ) A) ⊆
        (Finset.univ : Finset (Fin 3)).biUnion (fun c =>
          Finset.univ.filter (fun σ : Equiv.Perm (Fin (3 * t)) =>
            Finset.univ.filter (fun x : Fin (3 * t) => σ x ∈ Tblk c) = SA)) := by
      intro σ hσ
      obtain ⟨c, hc⟩ := hpass_iff σ A (Finset.mem_filter.mp hσ).2
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hc⟩⟩
    have h1 := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have h2 : ∀ c ∈ (Finset.univ : Finset (Fin 3)),
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin (3 * t)) =>
          Finset.univ.filter (fun x : Fin (3 * t) => σ x ∈ Tblk c) = SA)).card ≤
        t.factorial * (2 * t).factorial := by
      intro c _
      have hb := card_perm_maps_to_block (m := 3 * t) (t := t) (by omega) SA (Tblk c) (hTblk_card c)
      have hsub2 : 3 * t - t = 2 * t := by omega
      rwa [hsub2] at hb
    have h3 := Finset.sum_le_sum h2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at h3
    exact le_trans h1 h3
  let K : SimpleGraph V := ⊤
  have hK_not3 : ¬ proper K Finset.univ 3 := no_col3_k4 (by omega)
  have hK_not2 : ¬ proper K Finset.univ 2 := by
    exact no_col2_triangle K Finset.univ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  have hK_nopass : ∀ A : Finset V, ¬ pass K A := by
    intro A ⟨hind, hcol2⟩
    have hA1 : A.card ≤ 1 := by
      by_contra h2
      have hgt : 1 < A.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
      exact hind a ha b hb hab
    have hAc : (Finset.univ \ A).card ≥ 3 := by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) A
      simp only [Finset.univ_inter, Finset.card_univ, V, Fintype.card_fin] at this
      omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ A).card)
    have h1 : ((Finset.univ \ A).erase a).card ≥ 2 := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ \ A).erase a).card)
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hbU : b ∈ Finset.univ \ A := (Finset.mem_erase.mp hb).2
    have h2 : (((Finset.univ \ A).erase a).erase b).card ≥ 1 := by rw [Finset.card_erase_of_mem hb]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (((Finset.univ \ A).erase a).erase b).card)
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    have hcU : c ∈ Finset.univ \ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
    exact no_col2_triangle K (Finset.univ \ A) a b c ha hbU hcU hba.symm hcb.symm hca.symm hcol2
  have hfold_all_false : ∀ (s : Fin R) (G : SimpleGraph V) (k : ℕ),
      ¬ proper G Finset.univ 2 →
      (∀ j < k, ∀ A : Finset V, ask s (List.replicate (j + 1) false) = some A → ¬ pass G A) →
      (List.range k).foldl (fun (h : List Bool) _ =>
        ((ask s h).elim false (fun A => decide (pass G A))) :: h) [decide (proper G Finset.univ 2)] =
      List.replicate (k + 1) false := by
    intro s G k hnot2 hno
    induction k with
    | zero =>
      simp [hnot2]
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, ih (fun j hj => hno j (by omega))]
      simp only [List.foldl_cons, List.foldl_nil]
      have hbit : (ask s (List.replicate (k + 1) false)).elim false (fun A => decide (pass G A)) = false := by
        cases hq : ask s (List.replicate (k + 1) false) with
        | none => rfl
        | some A =>
          have hnp := hno k (Nat.lt_succ_self k) A hq
          simp [hnp]
      rw [hbit]
      rfl
  have hK_run : ∀ s : Fin R, run s K = answer s (List.replicate (d + 1) false) := by
    intro s
    dsimp [run]
    rw [hfold_all_false s K d hK_not2 (fun _ _ A _ => hK_nopass A)]
  have hdiff_imp_hit : ∀ (s : Fin R) (σ : Equiv.Perm (Fin (3 * t))),
      run s (GOf σ) ≠ run s K →
      ∃ j ∈ (Finset.range d).filter (fun j => (ask s (List.replicate (j + 1) false)).isSome),
        ∃ A, ask s (List.replicate (j + 1) false) = some A ∧ pass (GOf σ) A := by
    intro s σ hne
    by_contra hno
    push Not at hno
    have hno' : ∀ j < d, ∀ A : Finset V, ask s (List.replicate (j + 1) false) = some A → ¬ pass (GOf σ) A := by
      intro j hj A hq
      have hmem : j ∈ (Finset.range d).filter (fun j => (ask s (List.replicate (j + 1) false)).isSome) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, by simp [hq]⟩
      exact hno j hmem A hq
    have hrunG : run s (GOf σ) = answer s (List.replicate (d + 1) false) := by
      dsimp [run]
      rw [hfold_all_false s (GOf σ) d (hG_not2 σ) hno']
    exact hne (hrunG.trans (hK_run s).symm)
  let Diff := (Finset.univ : Finset (Fin R × Equiv.Perm (Fin (3 * t)))).filter
    (fun p => run p.1 (GOf p.2) ≠ run p.1 K)
  have hLB : Fintype.card (Equiv.Perm (Fin (3 * t))) * (R - (eYes + eNo)) ≤ Diff.card := by
    have hper_σ : ∀ σ : Equiv.Perm (Fin (3 * t)),
        R - (eYes + eNo) ≤ (Finset.univ.filter (fun s : Fin R => run s (GOf σ) ≠ run s K)).card := by
      intro σ
      let Sgood := Finset.univ.filter (fun s : Fin R => run s (GOf σ) = false)
      let Sbad := Finset.univ.filter (fun s : Fin R => run s K = true)
      have h1 : Sgood.card ≤ eYes := hYes (GOf σ) (hG_col3 σ)
      have h2 : Sbad.card ≤ eNo := hNo K hK_not3
      have hcov : (Finset.univ : Finset (Fin R)) ⊆
          (Finset.univ.filter (fun s : Fin R => run s (GOf σ) ≠ run s K)) ∪ (Sgood ∪ Sbad) := by
        intro s _
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Sgood, Sbad]
        cases hG : run s (GOf σ) <;> cases hK : run s K <;> simp
      have hc := Finset.card_le_card hcov
      have hcu1 := Finset.card_union_le (Finset.univ.filter (fun s : Fin R => run s (GOf σ) ≠ run s K)) (Sgood ∪ Sbad)
      have hcu2 := Finset.card_union_le Sgood Sbad
      rw [Finset.card_univ, Fintype.card_fin] at hc
      omega
    have hpart : Diff.card = ∑ σ : Equiv.Perm (Fin (3 * t)),
        (Finset.univ.filter (fun s : Fin R => run s (GOf σ) ≠ run s K)).card := by
      have hbi : Diff = (Finset.univ : Finset (Equiv.Perm (Fin (3 * t)))).biUnion (fun σ =>
          (Finset.univ.filter (fun s : Fin R => run s (GOf σ) ≠ run s K)).image (fun s => (s, σ))) := by
        ext ⟨s, σ⟩
        simp only [Diff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · intro h; exact ⟨σ, s, h, rfl⟩
        · rintro ⟨σ', s', h, heq⟩; cases heq; exact h
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun σ _ => ?_)
        rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
      · intro σ1 _ σ2 _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro p h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne (congrArg Prod.snd heq).symm
    rw [hpart]
    have hsum := Finset.sum_le_sum (fun σ (_ : σ ∈ Finset.univ) => hper_σ σ)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at hsum
    exact hsum
  have hUB : Diff.card ≤ cost * (3 * (t.factorial * (2 * t).factorial)) := by
    have hpart : Diff.card = ∑ s : Fin R,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin (3 * t)) => run s (GOf σ) ≠ run s K)).card := by
      have hbi : Diff = (Finset.univ : Finset (Fin R)).biUnion (fun s =>
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin (3 * t)) => run s (GOf σ) ≠ run s K)).image (fun σ => (s, σ))) := by
        ext ⟨s, σ⟩
        simp only [Diff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · intro h; exact ⟨s, σ, h, rfl⟩
        · rintro ⟨s', σ', h, heq⟩; cases heq; exact h
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
      · intro s1 _ s2 _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro p h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne (congrArg Prod.fst heq).symm
    rw [hpart]
    have hper_s : ∀ s : Fin R,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin (3 * t)) => run s (GOf σ) ≠ run s K)).card ≤
        ((Finset.range d).filter (fun j => (ask s (List.replicate (j + 1) false)).isSome)).card *
          (3 * (t.factorial * (2 * t).factorial)) := by
      intro s
      let Js := (Finset.range d).filter (fun j => (ask s (List.replicate (j + 1) false)).isSome)
      have hsub : Finset.univ.filter (fun σ : Equiv.Perm (Fin (3 * t)) => run s (GOf σ) ≠ run s K) ⊆
          Js.biUnion (fun j => Finset.univ.filter (fun σ : Equiv.Perm (Fin (3 * t)) =>
            ∃ A, ask s (List.replicate (j + 1) false) = some A ∧ pass (GOf σ) A)) := by
        intro σ hσ
        obtain ⟨j, hj, A, hq, hp⟩ := hdiff_imp_hit s σ (Finset.mem_filter.mp hσ).2
        exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, A, hq, hp⟩⟩
      have h1 := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      have h2 : ∀ j ∈ Js,
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin (3 * t)) =>
            ∃ A, ask s (List.replicate (j + 1) false) = some A ∧ pass (GOf σ) A)).card ≤
          3 * (t.factorial * (2 * t).factorial) := by
        intro j hj
        cases hq : ask s (List.replicate (j + 1) false) with
        | none =>
          have := (Finset.mem_filter.mp hj).2; simp [hq] at this
        | some A =>
          have heq : Finset.univ.filter (fun σ : Equiv.Perm (Fin (3 * t)) =>
              ∃ A', some A = some A' ∧ pass (GOf σ) A') =
              Finset.univ.filter (fun σ : Equiv.Perm (Fin (3 * t)) => pass (GOf σ) A) := by
            ext σ; simp
          rw [heq]
          exact hpass_card A
      have h3 := Finset.sum_le_sum h2
      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at h3
      exact le_trans h1 h3
    have hsum := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => hper_s s)
    rw [← Finset.sum_mul] at hsum
    exact hsum
  have hcomb : (3 * t).factorial * (R - (eYes + eNo)) ≤ cost * (3 * (t.factorial * (2 * t).factorial)) := by
    have hcard : Fintype.card (Equiv.Perm (Fin (3 * t))) = (3 * t).factorial := by
      rw [Fintype.card_perm, Fintype.card_fin]
    rw [hcard] at hLB
    exact le_trans hLB hUB
  have hchoose : (3 * t).choose t * (t.factorial * (2 * t).factorial) = (3 * t).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show t ≤ 3 * t by omega)
    have hsub : 3 * t - t = 2 * t := by omega
    rw [hsub] at h
    linarith
  have hmul_pos : 0 < t.factorial * (2 * t).factorial :=
    Nat.mul_pos (Nat.factorial_pos t) (Nat.factorial_pos (2 * t))
  have hrew : (R - (eYes + eNo)) * (3 * t).choose t * (t.factorial * (2 * t).factorial) ≤
      (3 * cost) * (t.factorial * (2 * t).factorial) := by
    have h1 : (R - (eYes + eNo)) * (3 * t).choose t * (t.factorial * (2 * t).factorial) =
        (3 * t).factorial * (R - (eYes + eNo)) := by
      rw [← hchoose]; ring
    have h2 : (3 * cost) * (t.factorial * (2 * t).factorial) =
        cost * (3 * (t.factorial * (2 * t).factorial)) := by ring
    omega
  exact Nat.le_of_mul_le_mul_right hrew hmul_pos

end PEqualNP.Outside.L_meta_61210_aux

theorem PEqualNP.Outside.L_meta_61210 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n d R eYes eNo : Nat, 6 ≤ n → 0 < R →
  let V := Fin n
  let proper := fun (G : SimpleGraph V) (U : Finset V) (k : Nat) =>
    ∃ f : V → Fin k, ∀ i ∈ U, ∀ j ∈ U, G.Adj i j → f i ≠ f j
  let pass := fun (G : SimpleGraph V) (A : Finset V) =>
    (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) ∧ proper G (Finset.univ \ A) 2
  ∀ (ask : Fin R → List Bool → Option (Finset V)) (answer : Fin R → List Bool → Bool),
    let run := fun (s : Fin R) (G : SimpleGraph V) =>
      let history := (List.range d).foldl (fun (h : List Bool) _ =>
        ((ask s h).elim false (fun A => decide (pass G A))) :: h) [decide (proper G Finset.univ 2)]
      answer s history
    let cost := ∑ s : Fin R, ((Finset.range d).filter (fun j =>
      (ask s (List.replicate (j+1) false)).isSome)).card
    (∀ G : SimpleGraph V, proper G Finset.univ 3 →
      (Finset.univ.filter (fun s : Fin R => run s G = false)).card ≤ eYes) →
    (∀ G : SimpleGraph V, ¬ proper G Finset.univ 3 →
      (Finset.univ.filter (fun s : Fin R => run s G = true)).card ≤ eNo) →
    (R - (eYes + eNo)) * (3*(n/3)).choose (n/3) ≤ 3*cost := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  intro n d R eYes eNo hn hR V proper pass ask answer run cost hYes hNo
  dsimp only [V, proper, pass, run, cost] at hYes hNo ⊢
  have h := PEqualNP.Outside.L_meta_61210_aux.main_thm n d R eYes eNo hn hR ask answer
  dsimp only at h
  convert h (by convert hYes) (by convert hNo)
