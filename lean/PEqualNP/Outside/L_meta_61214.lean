import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_meta_61214_aux

private lemma fin3_third_ne (x y : Fin 3) : ∃ z : Fin 3, z ≠ x ∧ z ≠ y := by
  fin_cases x <;> fin_cases y <;> decide

private lemma fin3_third_uniq {a b : Fin 3} (hab : a ≠ b) :
    ∃ c : Fin 3, c ≠ a ∧ c ≠ b ∧ ∀ x : Fin 3, x = a ∨ x = b ∨ x = c := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

private lemma no_col2_triangle {V : Type*} (G : SimpleGraph V) (U : Finset V)
    (v0 v1 v2 : V) (h0 : v0 ∈ U) (h1 : v1 ∈ U) (h2 : v2 ∈ U)
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h02 : G.Adj v0 v2) :
    ¬ ∃ f : V → Fin 2, ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → f x ≠ f y := by
  rintro ⟨f, hf⟩
  have c01 : (f v0).val ≠ (f v1).val := Fin.val_ne_of_ne (hf v0 h0 v1 h1 h01)
  have c12 : (f v1).val ≠ (f v2).val := Fin.val_ne_of_ne (hf v1 h1 v2 h2 h12)
  have c02 : (f v0).val ≠ (f v2).val := Fin.val_ne_of_ne (hf v0 h0 v2 h2 h02)
  have l0 := (f v0).isLt
  have l1 := (f v1).isLt
  have l2 := (f v2).isLt
  omega

private lemma card_slice_eq {p : Nat} (hp : 0 < p) (i : Fin p) (a : Fin 3) :
    (Finset.univ.filter (fun w : Fin p → Fin 3 => w i = a)).card = 3 ^ (p - 1) := by
  let S : Finset (Fin p → Fin 3) := Finset.univ.filter (fun w : Fin p → Fin 3 => w i = a)
  let Φ : {w : Fin p → Fin 3 // w ∈ S} × Fin 3 → (Fin p → Fin 3) :=
    fun ⟨w, c⟩ j => w.val j + c
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨⟨w1, hw1⟩, c1⟩ ⟨⟨w2, hw2⟩, c2⟩ hEq
    have h1 : w1 i = a := (Finset.mem_filter.mp hw1).2
    have h2 : w2 i = a := (Finset.mem_filter.mp hw2).2
    have hi : w1 i + c1 = w2 i + c2 := congrFun hEq i
    rw [h1, h2] at hi
    have hc : c1 = c2 := add_left_cancel hi
    subst hc
    have hw : w1 = w2 := by
      funext j
      exact add_right_cancel (congrFun hEq j)
    subst hw; rfl
  have hΦ_surj : Function.Surjective Φ := by
    intro u
    let c : Fin 3 := u i - a
    let w : Fin p → Fin 3 := fun j => u j - c
    have hw : w ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
      dsimp [w, c]; abel
    refine ⟨(⟨w, hw⟩, c), ?_⟩
    funext j; dsimp [Φ, w]; abel
  have hcard : Fintype.card ({w : Fin p → Fin 3 // w ∈ S} × Fin 3) =
      Fintype.card (Fin p → Fin 3) :=
    Fintype.card_of_bijective ⟨hΦ_inj, hΦ_surj⟩
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin] at hcard
  have hpow : 3 ^ p = 3 ^ (p - 1) * 3 := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
  rw [hpow] at hcard
  dsimp [S] at hcard
  omega

open Classical in
private lemma classify_exact_one :
    ∀ (p : Nat), 0 < p →
      ∀ (S : Finset (Fin p → Fin 3)),
        (∀ w : Fin 3 → Fin p → Fin 3,
          (∀ i : Fin p, Function.Injective (fun a => w a i)) →
          (Finset.univ.filter (fun a : Fin 3 => w a ∈ S)).card = 1) →
        ∃ (i : Fin p) (a : Fin 3), S = Finset.univ.filter (fun w : Fin p → Fin 3 => w i = a)
  | 0, hp, _, _ => by omega
  | 1, _, S, hex => by
    let w0 : Fin 3 → Fin 1 → Fin 3 := fun a _ => a
    have hinj : ∀ i : Fin 1, Function.Injective (fun a => w0 a i) := fun _ _ _ h => h
    have hcard := hex w0 hinj
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    refine ⟨0, a, ?_⟩
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hu_eq : u = w0 (u 0) := by funext i; fin_cases i; rfl
    rw [hu_eq]
    have hmem : u 0 ∈ Finset.univ.filter (fun b : Fin 3 => w0 b ∈ S) ↔ u 0 = a := by
      rw [ha, Finset.mem_singleton]
    simpa [w0] using hmem
  | p + 2, _, S, hex => by
    let m := p + 1
    let Sa : Fin 3 → Finset (Fin m → Fin 3) := fun a =>
      Finset.univ.filter (fun x => Fin.cons a x ∈ S)
    let ind : Fin 3 → (Fin m → Fin 3) → ℤ := fun a x => if x ∈ Sa a then 1 else 0
    have hsum_rainbow : ∀ (a b c : Fin 3) (x y z : Fin m → Fin 3),
        a ≠ b → b ≠ c → a ≠ c →
        (∀ i : Fin m, x i ≠ y i ∧ y i ≠ z i ∧ x i ≠ z i) →
        ind a x + ind b y + ind c z = 1 := by
      intro a b c x y z hab hbc hac hxyz
      let w : Fin 3 → Fin (m + 1) → Fin 3 := fun t =>
        match t with
        | ⟨0, _⟩ => Fin.cons a x
        | ⟨1, _⟩ => Fin.cons b y
        | ⟨2, _⟩ => Fin.cons c z
      have hinj : ∀ i : Fin (m + 1), Function.Injective (fun t => w t i) := by
        intro i
        refine Fin.cases ?_ ?_ i
        · intro t1 t2 hEq
          fin_cases t1 <;> fin_cases t2 <;>
            simp [w] at hEq ⊢ <;>
            first | rfl | exact absurd hEq hab | exact absurd hEq.symm hab
                  | exact absurd hEq hbc | exact absurd hEq.symm hbc
                  | exact absurd hEq hac | exact absurd hEq.symm hac
        · intro j t1 t2 hEq
          have h3 := hxyz j
          fin_cases t1 <;> fin_cases t2 <;>
            simp [w] at hEq ⊢ <;>
            first | rfl | exact absurd hEq h3.1 | exact absurd hEq.symm h3.1
                  | exact absurd hEq h3.2.1 | exact absurd hEq.symm h3.2.1
                  | exact absurd hEq h3.2.2 | exact absurd hEq.symm h3.2.2
      have hcard := hex w hinj
      have hnat : (if w 0 ∈ S then (1 : ℕ) else 0) + (if w 1 ∈ S then 1 else 0) + (if w 2 ∈ S then 1 else 0) = 1 := by
        rw [Finset.card_filter] at hcard
        have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
        rw [hu] at hcard
        simpa [add_assoc] using hcard
      dsimp [ind, Sa, w] at hnat ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs at hnat ⊢ <;> omega
    have hdiff_disj : ∀ (a b : Fin 3), a ≠ b →
        ∀ (x y : Fin m → Fin 3), (∀ i : Fin m, x i ≠ y i) →
        ind a x - ind b x = ind a y - ind b y := by
      intro a b hab x y hxy
      obtain ⟨c, hca, hcb, _⟩ := fin3_third_uniq hab
      let z : Fin m → Fin 3 := fun i => Classical.choose (fin3_third_ne (x i) (y i))
      have hz : ∀ i : Fin m, z i ≠ x i ∧ z i ≠ y i := fun i => Classical.choose_spec (fin3_third_ne (x i) (y i))
      have h1 := hsum_rainbow a b c x y z hab (Ne.symm hcb) (Ne.symm hca)
        (fun i => ⟨hxy i, (hz i).2.symm, (hz i).1.symm⟩)
      have h2 := hsum_rainbow b a c x y z (Ne.symm hab) (Ne.symm hca) (Ne.symm hcb)
        (fun i => ⟨hxy i, (hz i).2.symm, (hz i).1.symm⟩)
      linarith
    have hdiff_const : ∀ (a b : Fin 3) (u v : Fin m → Fin 3),
        ind a u - ind b u = ind a v - ind b v := by
      intro a b u v
      by_cases hab : a = b
      · subst hab; ring
      · let z : Fin m → Fin 3 := fun i => Classical.choose (fin3_third_ne (u i) (v i))
        have hz : ∀ i : Fin m, z i ≠ u i ∧ z i ≠ v i := fun i => Classical.choose_spec (fin3_third_ne (u i) (v i))
        have h1 := hdiff_disj a b hab u z (fun i => (hz i).1.symm)
        have h2 := hdiff_disj a b hab v z (fun i => (hz i).2.symm)
        linarith
    by_cases heq_all : ∀ (a b : Fin 3) (x : Fin m → Fin 3), ind a x = ind b x
    · have hS0_eq : ∀ a : Fin 3, Sa a = Sa 0 := by
        intro a; ext x
        have h := heq_all a 0 x
        dsimp [ind] at h
        split_ifs at h with h1 h2 <;> simp_all
      have hS0_ex : ∀ w' : Fin 3 → Fin m → Fin 3,
          (∀ i : Fin m, Function.Injective (fun a => w' a i)) →
          (Finset.univ.filter (fun a : Fin 3 => w' a ∈ Sa 0)).card = 1 := by
        intro w' hinj'
        let w : Fin 3 → Fin (m + 1) → Fin 3 := fun a => Fin.cons a (w' a)
        have hinj : ∀ i : Fin (m + 1), Function.Injective (fun a => w a i) := by
          intro i
          refine Fin.cases ?_ ?_ i
          · intro a1 a2 hEq; simpa [w] using hEq
          · intro j a1 a2 hEq; exact hinj' j (by simpa [w] using hEq)
        have hcard := hex w hinj
        have hfilt : Finset.univ.filter (fun a : Fin 3 => w' a ∈ Sa 0) =
            Finset.univ.filter (fun a : Fin 3 => w a ∈ S) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hS0_eq a]
          simp [Sa, w]
        rw [hfilt]; exact hcard
      obtain ⟨i0, c0, hi0⟩ := classify_exact_one m (by omega) (Sa 0) hS0_ex
      refine ⟨i0.succ, c0, ?_⟩
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hcons : Fin.cons (u 0) (fun j : Fin m => u j.succ) = u := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      have hmem : u ∈ S ↔ (fun j : Fin m => u j.succ) ∈ Sa (u 0) := by
        simp [Sa, hcons]
      rw [hmem, hS0_eq (u 0), hi0]
      simp
    · push Not at heq_all
      obtain ⟨a, b, x0, hne⟩ := heq_all
      have hab : a ≠ b := by intro h; subst h; exact hne rfl
      have hcase : (∀ x : Fin m → Fin 3, x ∈ Sa a) ∨ (∀ x : Fin m → Fin 3, x ∈ Sa b) := by
        have h0 : ind a x0 - ind b x0 = 1 ∨ ind a x0 - ind b x0 = -1 := by
          dsimp [ind] at hne ⊢
          split_ifs at hne ⊢ <;> omega
        rcases h0 with hpos | hneg
        · left; intro x
          have hx := hdiff_const a b x x0
          rw [hpos] at hx
          dsimp [ind] at hx
          split_ifs at hx with h1 h2 <;> first | exact h1 | omega
        · right; intro x
          have hx := hdiff_const a b x x0
          rw [hneg] at hx
          dsimp [ind] at hx
          split_ifs at hx with h1 h2 <;> first | exact h2 | omega
      have hfinish : ∀ a0 : Fin 3, (∀ x : Fin m → Fin 3, x ∈ Sa a0) →
          S = Finset.univ.filter (fun u : Fin (m + 1) → Fin 3 => u 0 = a0) := by
        intro a0 hall
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hcons : Fin.cons (u 0) (fun j : Fin m => u j.succ) = u := by
          funext i; refine Fin.cases rfl (fun _ => rfl) i
        constructor
        · intro huS
          by_contra hne0
          obtain ⟨c, hca, hcb, _⟩ := fin3_third_uniq (Ne.symm hne0)
          let y : Fin m → Fin 3 := fun j => u j.succ
          let x : Fin m → Fin 3 := fun j => y j + 1
          let z : Fin m → Fin 3 := fun j => y j + 2
          have hxyz : ∀ j : Fin m, x j ≠ y j ∧ y j ≠ z j ∧ x j ≠ z j := by
            intro j; dsimp [x, z]
            generalize y j = r; fin_cases r <;> decide
          have h1 := hsum_rainbow a0 (u 0) c x y z (Ne.symm hne0) (Ne.symm hcb) (Ne.symm hca) hxyz
          have hxa0 : ind a0 x = 1 := by dsimp [ind]; rw [if_pos (hall x)]
          have hyu0 : ind (u 0) y = 1 := by
            dsimp [ind]; rw [if_pos]; simp [Sa, y, hcons, huS]
          have hzc : 0 ≤ ind c z := by dsimp [ind]; split_ifs <;> omega
          omega
        · intro hu0
          have := hall (fun j : Fin m => u j.succ)
          simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and] at this
          rwa [← hu0, hcons] at this
      rcases hcase with ha_all | hb_all
      · exact ⟨0, a, hfinish a ha_all⟩
      · exact ⟨0, b, hfinish b hb_all⟩

open Classical in
private lemma main_thm (p : Nat) (hp : 0 < p) :
    let V := Fin p × Fin 3
    let W := Fin p → Fin 3
    let mask := fun (w : W) => Finset.univ.filter (fun v : V => v.2 = w v.1)
    let star := fun (i : Fin p) (a : Fin 3) =>
      (Finset.univ.filter (fun w : W => w i = a)).image mask
    let proper := fun (G : SimpleGraph V) (U : Finset V) (q : Nat) =>
      ∃ f : V → Fin q, ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → f x ≠ f y
    let works := fun (F : Finset (Finset V)) =>
      ∀ G : SimpleGraph V, (∀ i : Fin p, ∀ a b : Fin 3, a ≠ b → G.Adj (i, a) (i, b)) →
        (proper G Finset.univ 3 ↔ ∃ A ∈ F,
          (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧ proper G (Finset.univ \ A) 2)
    let hits := fun (F : Finset (Finset V)) =>
      ∀ w : Fin 3 → W, (∀ i : Fin p, Function.Injective (fun a => w a i)) →
        ∃ a : Fin 3, mask (w a) ∈ F
    (∀ F, works F ↔ hits F) ∧
    (∀ F, works F → 3 ^ (p - 1) ≤ F.card) ∧
    (∀ i a, works (star i a) ∧ (star i a).card = 3 ^ (p - 1)) ∧
    (∀ F, works F ∧ F.card = 3 ^ (p - 1) ↔ ∃ i a, F = star i a) := by
  intro V W mask star proper works hits
  have hmask_inj : Function.Injective mask := by
    intro w1 w2 hEq
    funext i
    have hmem : (i, w1 i) ∈ mask w1 := by simp [mask]
    rw [hEq] at hmem
    simpa [mask] using hmem
  have hpart1 : ∀ F, works F ↔ hits F := by
    intro F
    constructor
    · intro hW w hinj
      let e : Fin p → Equiv.Perm (Fin 3) := fun i =>
        Equiv.ofBijective (fun a => w a i) (Finite.injective_iff_bijective.mp (hinj i))
      let col : V → Fin 3 := fun v => (e v.1).symm v.2
      let G : SimpleGraph V :=
        { Adj := fun u v => col u ≠ col v
          symm := ⟨fun _ _ h => h.symm⟩
          loopless := ⟨fun _ h => h rfl⟩ }
      have htri : ∀ i : Fin p, ∀ a b : Fin 3, a ≠ b → G.Adj (i, a) (i, b) := by
        intro i a b hab
        dsimp [G, col]
        exact (e i).symm.injective.ne hab
      have hG3 : proper G Finset.univ 3 := ⟨col, fun _ _ _ _ h => h⟩
      obtain ⟨A, hAF, hAind, hA2⟩ := (hW G htri).mp hG3
      have hAne : A.Nonempty := by
        by_contra hEmpty
        rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
        subst hEmpty
        have hU : (Finset.univ \ (∅ : Finset V)) = Finset.univ := by simp
        rw [hU] at hA2
        let i0 : Fin p := ⟨0, hp⟩
        exact no_col2_triangle G Finset.univ (i0, 0) (i0, 1) (i0, 2)
          (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
          (htri i0 0 1 (by decide)) (htri i0 1 2 (by decide)) (htri i0 0 2 (by decide)) hA2
      obtain ⟨v0, hv0⟩ := hAne
      let c : Fin 3 := col v0
      have hAsub : A ⊆ mask (w c) := by
        intro v hv
        have hcol : col v = c := by
          by_contra hne
          exact hAind v hv v0 hv0 hne
        simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and]
        have : e v.1 (col v) = v.2 := (e v.1).apply_symm_apply v.2
        rw [hcol] at this
        exact this.symm
      have hAeq : A = mask (w c) := by
        apply Finset.Subset.antisymm hAsub
        intro v hv
        by_contra hnot
        have hveq : v.2 = w c v.1 := (Finset.mem_filter.mp hv).2
        have hmem_sdiff : ∀ a : Fin 3, (v.1, w a v.1) ∈ Finset.univ \ A := by
          intro a
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          by_cases hac : a = c
          · subst hac; intro hmem
            have hv' : v = (v.1, w c v.1) := Prod.ext rfl hveq
            exact hnot (hv' ▸ hmem)
          · intro hmem
            have h1 := (Finset.mem_filter.mp (hAsub hmem)).2
            exact hac (hinj v.1 h1)
        exact no_col2_triangle G (Finset.univ \ A)
          (v.1, w 0 v.1) (v.1, w 1 v.1) (v.1, w 2 v.1)
          (hmem_sdiff 0) (hmem_sdiff 1) (hmem_sdiff 2)
          (htri v.1 _ _ (hinj v.1 |>.ne (by decide)))
          (htri v.1 _ _ (hinj v.1 |>.ne (by decide)))
          (htri v.1 _ _ (hinj v.1 |>.ne (by decide))) hA2
      exact ⟨c, hAeq ▸ hAF⟩
    · intro hH G htri
      constructor
      · rintro ⟨f, hf⟩
        have hbi : ∀ i : Fin p, Function.Bijective (fun a : Fin 3 => f (i, a)) := fun i =>
          Finite.injective_iff_bijective.mp fun a b hab => by
            by_contra hne
            exact hf (i, a) (Finset.mem_univ _) (i, b) (Finset.mem_univ _) (htri i a b hne) hab
        let e : Fin p → Equiv.Perm (Fin 3) := fun i => Equiv.ofBijective (fun a => f (i, a)) (hbi i)
        let w : Fin 3 → W := fun c i => (e i).symm c
        have hinj : ∀ i : Fin p, Function.Injective (fun c => w c i) := fun i => (e i).symm.injective
        obtain ⟨c, hcF⟩ := hH w hinj
        refine ⟨mask (w c), hcF, ?_, ?_⟩
        · intro x hx y hy hadj
          have hfx : f x = c := by
            have hx2 : x.2 = (e x.1).symm c := (Finset.mem_filter.mp hx).2
            have : e x.1 x.2 = c := by rw [hx2]; exact (e x.1).apply_symm_apply c
            exact this
          have hfy : f y = c := by
            have hy2 : y.2 = (e y.1).symm c := (Finset.mem_filter.mp hy).2
            have : e y.1 y.2 = c := by rw [hy2]; exact (e y.1).apply_symm_apply c
            exact this
          exact hf x (Finset.mem_univ _) y (Finset.mem_univ _) hadj (hfx.trans hfy.symm)
        · let g : V → Fin 2 := fun v =>
            if hlt : (f v).val < c.val then ⟨(f v).val, by have := c.isLt; omega⟩
            else ⟨(f v).val - 1, by have := (f v).isLt; omega⟩
          refine ⟨g, fun x hx y hy hadj => ?_⟩
          have hne_c : ∀ v ∈ Finset.univ \ mask (w c), f v ≠ c := by
            intro v hv hfv
            have hnot := (Finset.mem_sdiff.mp hv).2
            apply hnot
            simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and, w]
            have : e v.1 v.2 = c := hfv
            rw [← this]; exact ((e v.1).symm_apply_apply v.2).symm
          have hfx_ne : f x ≠ c := hne_c x hx
          have hfy_ne : f y ≠ c := hne_c y hy
          have hxy : f x ≠ f y := hf x (Finset.mem_univ _) y (Finset.mem_univ _) hadj
          have hvx := Fin.val_ne_of_ne hfx_ne
          have hvy := Fin.val_ne_of_ne hfy_ne
          have hvxy := Fin.val_ne_of_ne hxy
          intro hgeq
          have hgval := congrArg Fin.val hgeq
          dsimp [g] at hgval
          split_ifs at hgval with h1 h2 <;> (dsimp at hgval; omega)
      · rintro ⟨A, _, hAind, g, hg⟩
        refine ⟨fun v => if v ∈ A then 2 else ⟨(g v).val, by have := (g v).isLt; omega⟩, ?_⟩
        intro x _ y _ hadj
        by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
        · exact False.elim (hAind x hx y hy hadj)
        · simp only [hx, hy, ↓reduceIte]
          intro hEq; have : (2 : ℕ) = (g y).val := congrArg Fin.val hEq; have := (g y).isLt; omega
        · simp only [hx, hy, ↓reduceIte]
          intro hEq; have : (g x).val = 2 := congrArg Fin.val hEq; have := (g x).isLt; omega
        · simp only [hx, hy, ↓reduceIte]
          intro hEq
          exact hg x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩)
            y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩) hadj
            (Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; exact this))
  have hpart2 : ∀ F, works F → 3 ^ (p - 1) ≤ F.card := by
    intro F hW
    have hH := (hpart1 F).mp hW
    let i0 : Fin p := ⟨0, hp⟩
    let W0 : Finset W := Finset.univ.filter (fun w : W => w i0 = 0)
    have hW0 : W0.card = 3 ^ (p - 1) := card_slice_eq hp i0 0
    have hpick : ∀ u : W, ∃ a : Fin 3, mask (fun i => u i + a) ∈ F := fun u =>
      hH (fun a i => u i + a) (fun _ _ _ h => add_left_cancel h)
    let f : W → Finset V := fun u => mask (fun i => u i + Classical.choose (hpick u))
    have hf_sub : W0.image f ⊆ F := by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨u, _, rfl⟩
      exact Classical.choose_spec (hpick u)
    have hf_inj : Set.InjOn f (W0 : Set W) := by
      intro u1 hu1 u2 hu2 hEq
      have hw : (fun i => u1 i + Classical.choose (hpick u1)) =
          (fun i => u2 i + Classical.choose (hpick u2)) := hmask_inj hEq
      have h1 : u1 i0 = 0 := (Finset.mem_filter.mp hu1).2
      have h2 : u2 i0 = 0 := (Finset.mem_filter.mp hu2).2
      have ha : Classical.choose (hpick u1) = Classical.choose (hpick u2) := by
        have := congrFun hw i0
        simpa [h1, h2] using this
      funext i
      have := congrFun hw i
      rw [ha] at this
      exact add_right_cancel this
    rw [← hW0, ← Finset.card_image_of_injOn hf_inj]
    exact Finset.card_le_card hf_sub
  have hpart3 : ∀ i a, works (star i a) ∧ (star i a).card = 3 ^ (p - 1) := by
    intro i a
    constructor
    · rw [hpart1]
      intro w hinj
      have hsurj : Function.Surjective (fun b : Fin 3 => w b i) :=
        (Finite.injective_iff_bijective.mp (hinj i)).2
      obtain ⟨b, hb⟩ := hsurj a
      exact ⟨b, Finset.mem_image.mpr ⟨w b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩⟩
    · dsimp [star]
      rw [Finset.card_image_of_injective _ hmask_inj]
      exact card_slice_eq hp i a
  refine ⟨hpart1, hpart2, hpart3, ?_⟩
  intro F
  constructor
  · rintro ⟨hW, hFcard⟩
    have hH := (hpart1 F).mp hW
    let S : Finset W := Finset.univ.filter (fun w : W => mask w ∈ F)
    have hSim_sub : S.image mask ⊆ F := by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨w, hw, rfl⟩
      exact (Finset.mem_filter.mp hw).2
    have hSworks : works (S.image mask) := by
      rw [hpart1]
      intro w hinj
      obtain ⟨a, ha⟩ := hH w hinj
      exact ⟨a, Finset.mem_image.mpr ⟨w a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩⟩
    have hSle : 3 ^ (p - 1) ≤ (S.image mask).card := hpart2 _ hSworks
    have hSeq_F : S.image mask = F :=
      Finset.eq_of_subset_of_card_le hSim_sub (by omega)
    have hScard : S.card = 3 ^ (p - 1) := by
      rw [← Finset.card_image_of_injective S hmask_inj, hSeq_F, hFcard]
    have hex1 : ∀ w : Fin 3 → W, (∀ i : Fin p, Function.Injective (fun a => w a i)) →
        (Finset.univ.filter (fun a : Fin 3 => w a ∈ S)).card = 1 := by
      intro w hinj
      let i0 : Fin p := ⟨0, hp⟩
      let W0 : Finset W := Finset.univ.filter (fun u : W => u i0 = 0)
      have hW0 : W0.card = 3 ^ (p - 1) := card_slice_eq hp i0 0
      let Φ : {u : W // u ∈ W0} × Fin 3 → W := fun ⟨u, a⟩ i => w a i + u.val i
      have hΦ_inj : Function.Injective Φ := by
        rintro ⟨⟨u1, hu1⟩, a1⟩ ⟨⟨u2, hu2⟩, a2⟩ hEq
        have h1 : u1 i0 = 0 := (Finset.mem_filter.mp hu1).2
        have h2 : u2 i0 = 0 := (Finset.mem_filter.mp hu2).2
        have ha : a1 = a2 := by
          have := congrFun hEq i0
          simp only [Φ, h1, h2, add_zero] at this
          exact hinj i0 this
        subst ha
        have hu : u1 = u2 := by
          funext i
          exact add_left_cancel (congrFun hEq i)
        subst hu; rfl
      have hΦ_bij : Function.Bijective Φ := by
        refine (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, ?_⟩
        rw [Fintype.card_prod, Fintype.card_coe, hW0, Fintype.card_fin,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        conv_rhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
      let eΦ : {u : W // u ∈ W0} × Fin 3 ≃ W := Equiv.ofBijective Φ hΦ_bij
      have hsum_eq : (∑ u : {u : W // u ∈ W0},
          (Finset.univ.filter (fun a : Fin 3 => (fun i => w a i + u.val i) ∈ S)).card) = 3 ^ (p - 1) := by
        have h1 : (∑ u : {u : W // u ∈ W0}, ∑ a : Fin 3, if Φ (u, a) ∈ S then 1 else 0) =
            ∑ y : W, if y ∈ S then 1 else 0 := by
          rw [← Fintype.sum_prod_type']
          exact Equiv.sum_comp eΦ (fun y : W => if y ∈ S then 1 else 0)
        simp only [Finset.card_filter]
        rw [h1, ← Finset.card_filter]
        have hSfilt : (Finset.univ.filter (fun y : W => y ∈ S)) = S := by ext y; simp
        rw [hSfilt, hScard]
      have hge1 : ∀ u : {u : W // u ∈ W0},
          1 ≤ (Finset.univ.filter (fun a : Fin 3 => (fun i => w a i + u.val i) ∈ S)).card := by
        intro u
        have hinj_u : ∀ i : Fin p, Function.Injective (fun a => w a i + u.val i) :=
          fun i a1 a2 h => hinj i (add_right_cancel h)
        obtain ⟨a, ha⟩ := hH (fun a i => w a i + u.val i) hinj_u
        exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr
          ⟨Finset.mem_univ a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩⟩
      let u0 : {u : W // u ∈ W0} := ⟨fun _ => 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hrest : (Finset.univ.erase u0).card ≤
          ∑ u ∈ Finset.univ.erase u0,
            (Finset.univ.filter (fun a : Fin 3 => (fun i => w a i + u.val i) ∈ S)).card := by
        have hle := Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ.erase u0) => hge1 u)
        simpa using hle
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun u : {u : W // u ∈ W0} =>
          (Finset.univ.filter (fun a : Fin 3 => (fun i => w a i + u.val i) ∈ S)).card)
        (Finset.mem_univ u0)
      have hcard_er : (Finset.univ.erase u0).card = 3 ^ (p - 1) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u0), Finset.card_univ, Fintype.card_coe, hW0]
      have hu0_pos : 1 ≤ (Finset.univ.filter (fun a : Fin 3 => (fun i => w a i + u0.val i) ∈ S)).card := hge1 u0
      have hu0_eq : (Finset.univ.filter (fun a : Fin 3 => (fun i => w a i + u0.val i) ∈ S)).card = 1 := by
        have hpos3 : 0 < 3 ^ (p - 1) := by positivity
        omega
      simpa [u0] using hu0_eq
    obtain ⟨i, a, hi⟩ := classify_exact_one p hp S hex1
    refine ⟨i, a, ?_⟩
    rw [← hSeq_F, hi]
  · rintro ⟨i, a, rfl⟩
    exact hpart3 i a

end PEqualNP.Outside.L_meta_61214_aux

theorem PEqualNP.Outside.L_meta_61214 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ p : Nat, 0 < p →
  let V := Fin p × Fin 3
  let W := Fin p → Fin 3
  let mask := fun (w : W) => Finset.univ.filter (fun v : V => v.2 = w v.1)
  let star := fun (i : Fin p) (a : Fin 3) =>
    (Finset.univ.filter (fun w : W => w i = a)).image mask
  let proper := fun (G : SimpleGraph V) (U : Finset V) (q : Nat) =>
    ∃ f : V → Fin q, ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → f x ≠ f y
  let works := fun (F : Finset (Finset V)) =>
    ∀ G : SimpleGraph V, (∀ i : Fin p, ∀ a b : Fin 3, a ≠ b → G.Adj (i,a) (i,b)) →
      (proper G Finset.univ 3 ↔ ∃ A ∈ F,
        (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧ proper G (Finset.univ \ A) 2)
  let hits := fun (F : Finset (Finset V)) =>
    ∀ w : Fin 3 → W, (∀ i : Fin p, Function.Injective (fun a => w a i)) →
      ∃ a : Fin 3, mask (w a) ∈ F
  (∀ F, works F ↔ hits F) ∧
  (∀ F, works F → 3^(p-1) ≤ F.card) ∧
  (∀ i a, works (star i a) ∧ (star i a).card = 3^(p-1)) ∧
  (∀ F, works F ∧ F.card = 3^(p-1) ↔ ∃ i a, F = star i a) := by
  intro p hp
  dsimp only
  convert PEqualNP.Outside.L_meta_61214_aux.main_thm p hp
