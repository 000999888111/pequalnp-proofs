import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2687
open Finset

section Rado
variable {Ω : Type} [DecidableEq Ω] {k : ℕ}

theorem rado (rk : Finset Ω → ℕ) (mono : ∀ A B, A ⊆ B → rk A ≤ rk B)
    (sub : ∀ A B, rk (A ∪ B) + rk (A ∩ B) ≤ rk A + rk B) (Z : Finset Ω) (m : ℕ) (c : ℕ) :
    ∀ O : Fin k → Finset Ω, (∀ j, (O j).Nonempty) → ∑ j, (O j).card ≤ c →
      (∀ X : Finset (Fin k), m ≤ rk (Z ∪ X.biUnion O) + (k - X.card)) →
      ∃ y : Fin k → Ω, (∀ j, y j ∈ O j) ∧ m ≤ rk (Z ∪ univ.image y) := by
  induction c with
  | zero =>
    intro O hO hc hm
    have hk : ∀ j : Fin k, False := fun j => by
      have h1 := card_pos.2 (hO j)
      have h2 : (O j).card ≤ ∑ j, (O j).card := single_le_sum (f := fun j => (O j).card) (fun _ _ => Nat.zero_le _) (mem_univ j)
      omega
    refine ⟨fun j => (hk j).elim, fun j => (hk j).elim, ?_⟩
    refine (hm univ).trans ?_
    rw [card_univ, Fintype.card_fin]
    have : (univ : Finset (Fin k)) = ∅ := eq_empty_of_forall_notMem fun j _ => hk j
    rw [this]; simp
  | succ c ih =>
    intro O hO hc hm
    by_cases h1 : ∀ j, (O j).card ≤ 1
    · choose y hy using hO
      refine ⟨y, hy, (hm univ).trans ?_⟩
      rw [card_univ, Fintype.card_fin, Nat.sub_self, add_zero]
      apply mono
      refine union_subset_union_right fun a ha => ?_
      obtain ⟨j, _, hj⟩ := mem_biUnion.1 ha
      exact mem_image.2 ⟨j, mem_univ _, card_le_one.1 (h1 j) _ (hy j) _ hj⟩
    · push Not at h1
      obtain ⟨j, hj⟩ := h1
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 hj
      have step : ∀ z ∈ O j, (∀ X : Finset (Fin k), m ≤ rk (Z ∪ X.biUnion (Function.update O j ((O j).erase z))) + (k - X.card)) →
          ∃ y : Fin k → Ω, (∀ j, y j ∈ O j) ∧ m ≤ rk (Z ∪ univ.image y) := by
        intro z hz hX
        have hcard : ∑ i, (Function.update O j ((O j).erase z) i).card + 1 = ∑ i, (O i).card := by
          rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ (fun i => (O i).card) (mem_univ j), Function.update_self,
            sum_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.1 hi).1], card_erase_of_mem hz]
          omega
        obtain ⟨y, hy, hm'⟩ := ih (Function.update O j ((O j).erase z)) (fun i => by
          by_cases hi : i = j
          · subst hi; rw [Function.update_self]
            exact card_pos.1 (by rw [card_erase_of_mem hz]; omega)
          · rw [Function.update_of_ne hi]; exact hO i) (by omega) hX
        refine ⟨y, fun i => ?_, hm'⟩
        have := hy i
        by_cases hi : i = j
        · subst hi; rw [Function.update_self] at this; exact mem_of_mem_erase this
        · rwa [Function.update_of_ne hi] at this
      by_cases pa : ∀ X : Finset (Fin k), m ≤ rk (Z ∪ X.biUnion (Function.update O j ((O j).erase a))) + (k - X.card)
      · exact step a ha pa
      by_cases pb : ∀ X : Finset (Fin k), m ≤ rk (Z ∪ X.biUnion (Function.update O j ((O j).erase b))) + (k - X.card)
      · exact step b hb pb
      exfalso
      push Not at pa pb
      obtain ⟨X, hX⟩ := pa
      obtain ⟨Y, hY⟩ := pb
      have inX : ∀ (z : Ω) (X : Finset (Fin k)), rk (Z ∪ X.biUnion (Function.update O j ((O j).erase z))) + (k - X.card) < m → j ∈ X := by
        intro z X hX
        by_contra hjX
        have : X.biUnion (Function.update O j ((O j).erase z)) = X.biUnion O :=
          biUnion_congr rfl fun i hi => Function.update_of_ne (fun e => hjX (by rw [← e]; exact hi)) _ _
        rw [this] at hX
        have := hm X; omega
      have jX := inX a X hX
      have jY := inX b Y hY
      have s := sub (Z ∪ X.biUnion (Function.update O j ((O j).erase a))) (Z ∪ Y.biUnion (Function.update O j ((O j).erase b)))
      have u1 : Z ∪ (X ∪ Y).biUnion O ⊆ (Z ∪ X.biUnion (Function.update O j ((O j).erase a))) ∪ (Z ∪ Y.biUnion (Function.update O j ((O j).erase b))) := by
        intro w hw
        rcases mem_union.1 hw with h | h
        · exact mem_union_left _ (mem_union_left _ h)
        · obtain ⟨i, hi, hwi⟩ := mem_biUnion.1 h
          by_cases hij : i = j
          · subst hij
            by_cases hwa : w = a
            · subst hwa
              exact mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨i, jY, by rw [Function.update_self]; exact mem_erase.2 ⟨hab, hwi⟩⟩))
            · exact mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨i, jX, by rw [Function.update_self]; exact mem_erase.2 ⟨hwa, hwi⟩⟩))
          · rcases mem_union.1 hi with hi | hi
            · exact mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨i, hi, by rw [Function.update_of_ne hij]; exact hwi⟩))
            · exact mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨i, hi, by rw [Function.update_of_ne hij]; exact hwi⟩))
      have u2 : Z ∪ ((X ∩ Y).erase j).biUnion O ⊆ (Z ∪ X.biUnion (Function.update O j ((O j).erase a))) ∩ (Z ∪ Y.biUnion (Function.update O j ((O j).erase b))) := by
        intro w hw
        rcases mem_union.1 hw with h | h
        · exact mem_inter.2 ⟨mem_union_left _ h, mem_union_left _ h⟩
        · obtain ⟨i, hi, hwi⟩ := mem_biUnion.1 h
          obtain ⟨hij, hi⟩ := mem_erase.1 hi
          obtain ⟨h1, h2⟩ := mem_inter.1 hi
          exact mem_inter.2 ⟨mem_union_right _ (mem_biUnion.2 ⟨i, h1, by rw [Function.update_of_ne hij]; exact hwi⟩),
            mem_union_right _ (mem_biUnion.2 ⟨i, h2, by rw [Function.update_of_ne hij]; exact hwi⟩)⟩
      have m1 := mono _ _ u1
      have m2 := mono _ _ u2
      have h1 := hm (X ∪ Y)
      have h2 := hm ((X ∩ Y).erase j)
      have jXY : j ∈ X ∩ Y := mem_inter.2 ⟨jX, jY⟩
      rw [card_erase_of_mem jXY] at h2
      have c0 := card_union_add_card_inter X Y
      have c1 : (X ∪ Y).card ≤ k := by simpa using card_le_univ (X ∪ Y)
      have c2 : 0 < (X ∩ Y).card := card_pos.2 ⟨j, jXY⟩
      have c3 : (X ∩ Y).card ≤ X.card := card_le_card inter_subset_left
      have c4 : X.card ≤ (X ∪ Y).card := card_le_card subset_union_left
      have c5 : Y.card ≤ (X ∪ Y).card := card_le_card subset_union_right
      omega
end Rado

section Greedy
variable {Ω : Type} [DecidableEq Ω] (ρ : Finset Ω → ℕ) (mono : ∀ A B, A ⊆ B → ρ A ≤ ρ B)
    (sub : ∀ A B, ρ (A ∪ B) + ρ (A ∩ B) ≤ ρ A + ρ B) (unit : ∀ A a, ρ (insert a A) ≤ ρ A + 1)

include unit in
theorem unit_set (A B : Finset Ω) : ρ (A ∪ B) ≤ ρ A + B.card := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert b B hb ih =>
    rw [union_insert, card_insert_of_notMem hb]
    have := unit (A ∪ B) b; omega

include mono sub in
theorem clo (A B C : Finset Ω) (hAB : A ⊆ B) (h : ρ B ≤ ρ A) : ρ (B ∪ C) ≤ ρ (A ∪ C) := by
  have s := sub (A ∪ C) B
  have m1 : ρ (B ∪ C) ≤ ρ ((A ∪ C) ∪ B) := mono _ _ (by intro x hx; simp only [mem_union] at hx ⊢; tauto)
  have m2 : ρ A ≤ ρ ((A ∪ C) ∩ B) := mono _ _ (fun x hx => mem_inter.2 ⟨mem_union_left _ hx, hAB hx⟩)
  omega

include mono sub in
theorem clo_set (B S : Finset Ω) (h : ∀ e ∈ S, ρ (insert e B) ≤ ρ B) : ρ (B ∪ S) ≤ ρ B := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    have i1 := ih fun x hx => h x (mem_insert_of_mem hx)
    have i2 := h e (mem_insert_self _ _)
    have := clo ρ mono sub B (insert e B) S (subset_insert _ _) i2
    have e1 : B ∪ insert e S = insert e B ∪ S := by rw [union_insert, insert_union]
    rw [e1]; omega

include mono sub in
theorem coloop (Z S : Finset Ω) (hS : S ⊆ Z) (h : ∀ e ∈ S, ρ (Z.erase e) + 1 ≤ ρ Z) : ρ (Z \ S) + S.card ≤ ρ Z := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    have i1 := ih (fun x hx => hS (mem_insert_of_mem hx)) fun x hx => h x (mem_insert_of_mem hx)
    have i2 := h e (mem_insert_self _ _)
    have s := sub (Z \ S) (Z.erase e)
    have heZ := hS (mem_insert_self e S)
    have m1 : ρ Z ≤ ρ ((Z \ S) ∪ Z.erase e) := mono _ _ fun x hx => by
      by_cases hxe : x = e
      · subst hxe; exact mem_union_left _ (mem_sdiff.2 ⟨hx, he⟩)
      · exact mem_union_right _ (mem_erase.2 ⟨hxe, hx⟩)
    have m2 : ρ (Z \ insert e S) ≤ ρ ((Z \ S) ∩ Z.erase e) := mono _ _ fun x hx => by
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
      rw [mem_insert, not_or] at h2
      exact mem_inter.2 ⟨mem_sdiff.2 ⟨h1, h2.2⟩, mem_erase.2 ⟨h2.1, h1⟩⟩
    rw [card_insert_of_notMem he]
    omega

end Greedy

def lay {n : ℕ} (β : Bool) (A : Finset (Fin n)) : Finset (Fin n × Bool) := A.map ⟨fun i => (i, β), fun _ _ e => (Prod.mk.inj e).1⟩

theorem mem_lay {n : ℕ} (β : Bool) (A : Finset (Fin n)) (z : Fin n × Bool) : z ∈ lay β A ↔ z.1 ∈ A ∧ z.2 = β := by
  unfold lay
  rw [mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨hi, rfl⟩
  · rintro ⟨h1, h2⟩; exact ⟨z.1, h1, by subst h2; rfl⟩

theorem card_lay {n : ℕ} (β : Bool) (A : Finset (Fin n)) : (lay β A).card = A.card := card_map _

theorem lay_sub {n : ℕ} (β : Bool) {A B : Finset (Fin n)} (h : A ⊆ B) : lay β A ⊆ lay β B := fun z hz => by
  rw [mem_lay] at hz ⊢; exact ⟨h hz.1, hz.2⟩

theorem greedy {n r N : ℕ} (ρ : Finset (Fin n × Bool) → ℕ) (mono : ∀ A B, A ⊆ B → ρ A ≤ ρ B)
    (sub : ∀ A B, ρ (A ∪ B) + ρ (A ∩ B) ≤ ρ A + ρ B) (unit : ∀ A a, ρ (insert a A) ≤ ρ A + 1) (hN : ∀ A, ρ A ≤ N) (β : Bool)
    (good : ∀ S : Finset (Fin n), S.card = r → ρ (lay β Sᶜ ∪ lay (!β) S) = N)
    (bad : ∀ S : Finset (Fin n), S.card ≠ r → ρ (lay β Sᶜ ∪ lay (!β) S) < N)
    (h2 : 2 * r ≤ n + 1) : ρ (lay β univ) + r ≤ N := by
  by_contra hcon
  push Not at hcon
  have hf := hN (lay β univ)
  obtain ⟨δ, hδ⟩ : ∃ δ, ρ (lay β univ) + δ = N := ⟨N - ρ (lay β univ), by omega⟩
  have hδr : δ < r := by omega
  have fS : ∀ S : Finset (Fin n), S.card = r → N ≤ ρ (lay β Sᶜ) + r := fun S hS => by
    have := unit_set ρ unit (lay β Sᶜ) (lay (!β) S)
    rw [good S hS, card_lay, hS] at this; exact this
  have key : ∀ m ≤ δ, ∃ D : Finset (Fin n), D.card = m ∧ ρ (lay β univ) ≤ ρ (lay β Dᶜ) ∧
      ρ (lay β univ) + m ≤ ρ (lay β univ ∪ lay (!β) D) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨∅, rfl, by simp, by simp [lay]⟩
    | succ m ih =>
      intro hm
      obtain ⟨D, hD, d1, d2⟩ := ih (by omega)
      let B := lay β univ ∪ lay (!β) D
      have hB : ρ B ≤ ρ (lay β univ) + m := by
        have := unit_set ρ unit (lay β univ) (lay (!β) D); rwa [card_lay, hD] at this
      let A1 : Finset (Fin n) := univ.filter fun e => ρ (insert (e, !β) B) ≤ ρ B
      let A2 : Finset (Fin n) := univ.filter fun e => ρ (lay β (insert e D)ᶜ) < ρ (lay β univ)
      have c1 : A1.card < r := by
        by_contra hc
        obtain ⟨S, hS, hSr⟩ := exists_subset_card_eq (not_lt.1 hc)
        have q := clo_set ρ mono sub B (lay (!β) S) (fun e he => by
          rw [mem_lay] at he
          have := (mem_filter.1 (hS he.1)).2
          rwa [← he.2] at this)
        have q2 : ρ (lay β Sᶜ ∪ lay (!β) S) ≤ ρ (B ∪ lay (!β) S) := mono _ _
          (union_subset_union_left ((lay_sub β (subset_univ _)).trans subset_union_left))
        rw [good S hSr] at q2; omega
      have c2 : A2.card < r := by
        by_contra hc
        obtain ⟨S, hS, hSr⟩ := exists_subset_card_eq (not_lt.1 hc)
        have hSD : ∀ e ∈ S, e ∉ D := fun e he heD => by
          have := (mem_filter.1 (hS he)).2
          rw [insert_eq_of_mem heD] at this; omega
        have q := coloop ρ mono sub (lay β Dᶜ) (lay β S) (lay_sub β fun e he => mem_compl.2 (hSD e he)) (fun z hz => by
          rw [mem_lay] at hz
          have h1 := (mem_filter.1 (hS hz.1)).2
          have h2 : ρ ((lay β Dᶜ).erase z) ≤ ρ (lay β (insert z.1 D)ᶜ) := mono _ _ fun x hx => by
            obtain ⟨x1, x2⟩ := mem_erase.1 hx
            rw [mem_lay] at x2 ⊢
            refine ⟨?_, x2.2⟩
            rw [mem_compl, mem_insert, not_or]
            exact ⟨fun e => x1 (Prod.ext e (x2.2.trans hz.2.symm)), mem_compl.1 x2.1⟩
          omega)
        rw [card_lay, hSr] at q
        have q2 : ρ (lay β Sᶜ) ≤ ρ (lay β Dᶜ \ lay β S) + m := by
          have u := unit_set ρ unit (lay β Dᶜ \ lay β S) (lay β D)
          rw [card_lay, hD] at u
          refine (mono _ _ fun x hx => ?_).trans u
          rw [mem_lay, mem_compl] at hx
          by_cases hxD : x.1 ∈ D
          · exact mem_union_right _ ((mem_lay _ _ _).2 ⟨hxD, hx.2⟩)
          · exact mem_union_left _ (mem_sdiff.2 ⟨(mem_lay _ _ _).2 ⟨mem_compl.2 hxD, hx.2⟩, fun h => hx.1 ((mem_lay _ _ _).1 h).1⟩)
        have q3 := fS S hSr
        have q4 := mono _ _ (lay_sub β (subset_univ Dᶜ))
        omega
      obtain ⟨e, he⟩ : ∃ e, e ∉ A1 ∪ A2 := by
        by_contra hall
        push Not at hall
        have : (univ : Finset (Fin n)).card ≤ (A1 ∪ A2).card := card_le_card fun e _ => hall e
        have := card_union_le A1 A2
        rw [card_univ, Fintype.card_fin] at *
        omega
      rw [mem_union, not_or] at he
      have e1 : ρ B < ρ (insert (e, !β) B) := by
        by_contra h; exact he.1 (mem_filter.2 ⟨mem_univ _, not_lt.1 h⟩)
      have e2 : ρ (lay β univ) ≤ ρ (lay β (insert e D)ᶜ) := by
        by_contra h; exact he.2 (mem_filter.2 ⟨mem_univ _, not_le.1 h⟩)
      have heD : e ∉ D := fun h => by
        have : insert (e, !β) B = B := insert_eq_of_mem (mem_union_right _ ((mem_lay _ _ _).2 ⟨h, rfl⟩))
        rw [this] at e1; omega
      refine ⟨insert e D, by rw [card_insert_of_notMem heD, hD], e2, ?_⟩
      have : insert (e, !β) B ⊆ lay β univ ∪ lay (!β) (insert e D) := by
        intro x hx
        rcases mem_insert.1 hx with h | h
        · subst h; exact mem_union_right _ ((mem_lay _ _ _).2 ⟨mem_insert_self _ _, rfl⟩)
        · exact union_subset_union_right (lay_sub _ (subset_insert _ _)) h
      have := mono _ _ this
      change _ ≤ ρ B at d2
      omega
  obtain ⟨D, hD, d1, d2⟩ := key δ le_rfl
  have b := bad D (by omega)
  have c := clo ρ mono sub (lay β Dᶜ) (lay β univ) (lay (!β) D) (lay_sub β (subset_univ _)) d1
  omega

def rho {Ω Ω' : Type} [DecidableEq Ω'] {k : ℕ} (rk : Finset Ω' → ℕ) (g : Finset Ω → Finset Ω') (O : Fin k → Finset Ω') (Z : Finset Ω) : ℕ :=
  ((univ : Finset (Fin k)).powerset).inf' ⟨∅, by simp⟩ fun X => rk (g Z ∪ X.biUnion O) + (k - X.card)

section Rho
variable {Ω Ω' : Type} [DecidableEq Ω] [DecidableEq Ω'] {k : ℕ} (rk : Finset Ω' → ℕ) (e : Ω ↪ Ω') (O : Fin k → Finset Ω')

theorem rho_le (Z : Finset Ω) (X : Finset (Fin k)) : rho rk (fun Z => Z.map e) O Z ≤ rk (Z.map e ∪ X.biUnion O) + (k - X.card) :=
  inf'_le (f := fun X : Finset (Fin k) => rk (Z.map e ∪ X.biUnion O) + (k - X.card)) (mem_powerset.2 (subset_univ X))

theorem rho_att (Z : Finset Ω) : ∃ X : Finset (Fin k), rho rk (fun Z => Z.map e) O Z = rk (Z.map e ∪ X.biUnion O) + (k - X.card) := by
  obtain ⟨X, _, h⟩ := exists_mem_eq_inf' (⟨∅, by simp⟩ : ((univ : Finset (Fin k)).powerset).Nonempty)
    (fun X : Finset (Fin k) => rk (Z.map e ∪ X.biUnion O) + (k - X.card))
  exact ⟨X, h⟩

variable (mono : ∀ A B, A ⊆ B → rk A ≤ rk B) (sub : ∀ A B, rk (A ∪ B) + rk (A ∩ B) ≤ rk A + rk B)
  (unit : ∀ A a, rk (insert a A) ≤ rk A + 1)

include mono in
theorem rho_mono (A B : Finset Ω) (h : A ⊆ B) : rho rk (fun Z => Z.map e) O A ≤ rho rk (fun Z => Z.map e) O B := by
  obtain ⟨X, hX⟩ := rho_att rk e O B
  rw [hX]
  refine (rho_le rk e O A X).trans (Nat.add_le_add_right (mono _ _ (union_subset_union_left (map_subset_map.2 h))) _)

include unit in
theorem rho_unit (A : Finset Ω) (a : Ω) : rho rk (fun Z => Z.map e) O (insert a A) ≤ rho rk (fun Z => Z.map e) O A + 1 := by
  obtain ⟨X, hX⟩ := rho_att rk e O A
  rw [hX]
  refine (rho_le rk e O _ X).trans ?_
  rw [map_insert, insert_union]
  have := unit (A.map e ∪ X.biUnion O) (e a); omega

include mono sub in
theorem rho_sub (A B : Finset Ω) : rho rk (fun Z => Z.map e) O (A ∪ B) + rho rk (fun Z => Z.map e) O (A ∩ B) ≤
    rho rk (fun Z => Z.map e) O A + rho rk (fun Z => Z.map e) O B := by
  obtain ⟨X, hX⟩ := rho_att rk e O A
  obtain ⟨Y, hY⟩ := rho_att rk e O B
  rw [hX, hY]
  have r1 := rho_le rk e O (A ∪ B) (X ∪ Y)
  have r2 := rho_le rk e O (A ∩ B) (X ∩ Y)
  have s := sub (A.map e ∪ X.biUnion O) (B.map e ∪ Y.biUnion O)
  have m1 : rk ((A ∪ B).map e ∪ (X ∪ Y).biUnion O) ≤ rk ((A.map e ∪ X.biUnion O) ∪ (B.map e ∪ Y.biUnion O)) := mono _ _ fun x hx => by
    simp only [mem_union, mem_map, mem_biUnion] at hx ⊢
    rcases hx with ⟨a, ha | ha, rfl⟩ | ⟨i, hi | hi, hx⟩
    · exact Or.inl (Or.inl ⟨a, ha, rfl⟩)
    · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, hi, hx⟩)
    · exact Or.inr (Or.inr ⟨i, hi, hx⟩)
  have m2 : rk ((A ∩ B).map e ∪ (X ∩ Y).biUnion O) ≤ rk ((A.map e ∪ X.biUnion O) ∩ (B.map e ∪ Y.biUnion O)) := mono _ _ fun x hx => by
    simp only [mem_inter, mem_union, mem_map, mem_biUnion] at hx ⊢
    rcases hx with ⟨a, ⟨ha, hb⟩, rfl⟩ | ⟨i, ⟨hi, hj⟩, hx⟩
    · exact ⟨Or.inl ⟨a, ha, rfl⟩, Or.inl ⟨a, hb, rfl⟩⟩
    · exact ⟨Or.inr ⟨i, hi, hx⟩, Or.inr ⟨i, hj, hx⟩⟩
  have c0 := card_union_add_card_inter X Y
  have c1 : (X ∪ Y).card ≤ k := by simpa using card_le_univ (X ∪ Y)
  have c4 : X.card ≤ (X ∪ Y).card := card_le_card subset_union_left
  have c5 : Y.card ≤ (X ∪ Y).card := card_le_card subset_union_right
  have c3 : (X ∩ Y).card ≤ X.card := card_le_card inter_subset_left
  omega
end Rho

section Lin
variable {K M Ω : Type} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M] [DecidableEq Ω] (v : Ω → M)

noncomputable def rkv (A : Finset Ω) : ℕ := Module.finrank K ↥(Submodule.span K (v '' (A : Set Ω)))

theorem rkv_mono (A B : Finset Ω) (h : A ⊆ B) : rkv (K := K) v A ≤ rkv (K := K) v B :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (coe_subset.2 h)))

theorem span_union (A B : Finset Ω) : Submodule.span K (v '' ((A ∪ B : Finset Ω) : Set Ω)) =
    Submodule.span K (v '' (A : Set Ω)) ⊔ Submodule.span K (v '' (B : Set Ω)) := by
  rw [coe_union, Set.image_union, Submodule.span_union]

theorem rkv_sub (A B : Finset Ω) : rkv (K := K) v (A ∪ B) + rkv (K := K) v (A ∩ B) ≤ rkv (K := K) v A + rkv (K := K) v B := by
  unfold rkv
  rw [span_union, ← Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K (v '' (A : Set Ω))) (Submodule.span K (v '' (B : Set Ω)))]
  refine Nat.add_le_add_left (Submodule.finrank_mono (le_inf ?_ ?_)) _
  · exact Submodule.span_mono (Set.image_mono (coe_subset.2 inter_subset_left))
  · exact Submodule.span_mono (Set.image_mono (coe_subset.2 inter_subset_right))

theorem rkv_card (A : Finset Ω) : rkv (K := K) v A ≤ A.card := by
  classical
  unfold rkv
  have := finrank_span_finset_le_card (R := K) (A.image v)
  rw [coe_image] at this
  exact this.trans card_image_le

theorem rkv_unit (A : Finset Ω) (a : Ω) : rkv (K := K) v (insert a A) ≤ rkv (K := K) v A + 1 := by
  have h1 := rkv_sub (K := K) v A {a}
  have h2 := rkv_card (K := K) v {a}
  rw [union_comm, ← insert_eq] at h1
  simp at h2
  omega
end Lin

end PEqualNP.Outside.L_lib_2687

namespace PEqualNP.Outside.L_lib_2687

open Finset

theorem rep_map {K M : Type} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M] {n r d : ℕ}
    (v : Fin n → M) (hd : Module.finrank K M ≤ d)
    (hv : ∀ S : Finset (Fin n), S.card ≤ r → LinearIndependent K (fun i : ↥S => v i.val)) :
    ∃ P : Fin n → Fin d → K, ∀ S : Finset (Fin n), S.card ≤ r → LinearIndependent K (fun i : ↥S => P i.val) := by
  classical
  have h : Module.finrank K M ≤ Module.finrank K (Fin d → K) := by simpa using hd
  obtain ⟨g, hg⟩ : ∃ g : M →ₗ[K] (Fin d → K), Function.Injective g := finrank_le_iff_exists_linearMap.mp h
  exact ⟨fun i => g (v i), fun S hS => (hv S hS).map' g (LinearMap.ker_eq_bot_of_injective hg)⟩

theorem rep_ker {K M : Type} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M] {n r d : ℕ} (hrn : r ≤ n)
    (f : Fin n → M) (Q : Submodule K M)
    (hs : ∀ S : Finset (Fin n), S.card = r → ∀ i, f i ∈ Submodule.span K (f '' {j | j ∉ S}) ⊔ Q)
    (hd : n + Module.finrank K Q ≤ d + Module.finrank K ↥(Submodule.span K (Set.range f) ⊔ Q)) :
    ∃ P : Fin n → Fin d → K, ∀ S : Finset (Fin n), S.card ≤ r → LinearIndependent K (fun i : ↥S => P i.val) := by
  classical
  let A := (Finsupp.linearCombination K f).coprod Q.subtype
  let v (i : Fin n) : A.ker →ₗ[K] K :=
    (Finsupp.lapply i).comp ((LinearMap.fst K (Fin n →₀ K) Q).comp A.ker.subtype)
  apply rep_map v
  · have h := A.finrank_range_add_finrank_ker
    have hr : A.range = Submodule.span K (Set.range f) ⊔ Q := by
      simp [A, LinearMap.range_coprod, Finsupp.range_linearCombination]
    rw [hr, Module.finrank_prod, Module.finrank_finsupp] at h
    simp at h
    have hdual : Module.finrank K (A.ker →ₗ[K] K) = Module.finrank K A.ker := @Subspace.dual_finrank_eq K A.ker _ _ _
    omega
  intro S hS
  obtain ⟨T, hST, hT⟩ := S.exists_superset_card_eq hS (by simpa using hrn)
  rw [linearIndependent_iff']
  intro L c hc i hi
  let e : {j : Fin n // j ∉ T} ↪ Fin n := Function.Embedding.subtype _
  have hR : Set.range (f ∘ e) = f '' {j | j ∉ T} := by ext; simp [e, Function.comp_def]
  obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp (hs T hT i.val)
  rw [← hR, ← Finsupp.range_linearCombination] at hy
  obtain ⟨a, rfl⟩ := hy
  let x : A.ker := ⟨(Finsupp.single i.val 1 - a.embDomain e, - (⟨z,hz⟩ : Q)), by
    change Finsupp.linearCombination K f (_ - _) + (-z) = 0
    rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_embDomain, one_smul, ← he]
    abel⟩
  have hx (j : ↥S) : v j.val x = if i = j then 1 else 0 := by
    change (Finsupp.single i.val (1 : K) - a.embDomain e) j.val = _
    rw [Finsupp.sub_apply, Finsupp.embDomain_of_notMem_range]
    · rw [sub_zero, Finsupp.single_apply]
      simp only [Subtype.ext_iff]
    · rintro ⟨k,hk⟩
      exact k.property (show e k ∈ T from hk.symm ▸ hST j.property)
  have hh := LinearMap.congr_fun hc x
  simpa [LinearMap.sum_apply, hx, hi] using hh

theorem rep_quot {K M : Type} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M] {n r d : ℕ} (hrn : r ≤ n)
    (t : Fin n → M) (U : Submodule K M)
    (hs : ∀ S : Finset (Fin n), S.card = r → LinearIndependent K (fun i : ↥S => t i.val) ∧
      Disjoint (Submodule.span K (t '' {j | j ∈ S})) U)
    (hd : Module.finrank K M ≤ d + Module.finrank K U) :
    ∃ P : Fin n → Fin d → K, ∀ S : Finset (Fin n), S.card ≤ r → LinearIndependent K (fun i : ↥S => P i.val) := by
  classical
  apply rep_map (fun i => U.mkQ (t i))
  · have := U.finrank_quotient_add_finrank
    omega
  intro S hS
  obtain ⟨T, hST, hT⟩ := S.exists_superset_card_eq hS (by simpa using hrn)
  obtain ⟨hi, hdis⟩ := hs T hT
  have hR : Set.range (fun i : ↥T => t i.val) = t '' {j | j ∈ T} := by ext; simp
  have h := hi.map (f := U.mkQ) (by rwa [hR, U.ker_mkQ])
  exact h.comp (Set.inclusion hST) (Set.inclusion_injective _)

end PEqualNP.Outside.L_lib_2687

namespace PEqualNP.Outside.L_lib_2687
open Finset

section Main
variable {K : Type} [Field K] {n r k : ℕ}

abbrev Vv (n k : ℕ) := Sum (Fin n) (Fin k)
abbrev Om (n k : ℕ) := (Fin n × Bool) ⊕ (Fin k × Bool)

def vec (A : Bool → Matrix (Vv n k) (Vv n k) K) : Om n k → (Vv n k → K)
  | .inl z => A z.2 (.inl z.1)
  | .inr z => A z.2 (.inr z.1)

def idx (S : Finset (Fin n)) (y : Fin k → Bool) : Vv n k → Om n k
  | .inl i => .inl (i, decide (i ∈ S))
  | .inr j => .inr (j, y j)

theorem idx_inj (S : Finset (Fin n)) (y : Fin k → Bool) : Function.Injective (idx S y) := by
  rintro (i | i) (j | j) h <;> simp [idx] at h
  · rw [h.1]
  · rw [h.1]

def Op (j : Fin k) : Finset (Om n k) := {.inr (j, false), .inr (j, true)}

theorem mem_Op (j : Fin k) (b : Bool) : (Sum.inr (j, b) : Om n k) ∈ Op (n := n) j := by cases b <;> simp [Op]

theorem op_card (X : Finset (Fin k)) : (X.biUnion (Op (n := n))).card ≤ 2 * X.card := by
  refine card_biUnion_le.trans ?_
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun j _ => card_le_two

def eL : (Fin n × Bool) ↪ Om n k := ⟨Sum.inl, Sum.inl_injective⟩

def Zx (S : Finset (Fin n)) : Finset (Fin n × Bool) := lay false Sᶜ ∪ lay true S

theorem mem_Zx (S : Finset (Fin n)) (i : Fin n) (b : Bool) : (i, b) ∈ Zx S ↔ b = decide (i ∈ S) := by
  unfold Zx
  rw [mem_union, mem_lay, mem_lay]
  cases b <;> by_cases h : i ∈ S <;> simp [h]

theorem rows_set (S : Finset (Fin n)) (y : Fin k → Bool) :
    (Zx S).map eL ∪ univ.image (fun j => (Sum.inr (j, y j) : Om n k)) = univ.image (idx S y) := by
  ext z
  simp only [mem_union, mem_map, mem_image, mem_univ, true_and]
  constructor
  · rintro (⟨⟨i, b⟩, h, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨.inl i, by rw [(mem_Zx S i b).1 h]; rfl⟩
    · exact ⟨.inr j, rfl⟩
  · rintro ⟨i | j, rfl⟩
    · exact Or.inl ⟨(i, decide (i ∈ S)), (mem_Zx S i _).2 rfl, rfl⟩
    · exact Or.inr ⟨j, rfl⟩

variable (A : Bool → Matrix (Vv n k) (Vv n k) K)

noncomputable abbrev rk' : Finset (Om n k) → ℕ := rkv (K := K) (vec A)

def Ind (S : Finset (Fin n)) (y : Fin k → Bool) : Prop := LinearIndependent K (fun i => vec A (idx S y i))

theorem det_iff (S : Finset (Fin n)) (y : Fin k → Bool) :
    Matrix.det (fun i j : Vv n k => A (Sum.elim (fun i => decide (i ∈ S)) y i) i j) ≠ 0 ↔ Ind A S y := by
  have e : (fun i j : Vv n k => A (Sum.elim (fun i => decide (i ∈ S)) y i) i j) = Matrix.of (fun i => vec A (idx S y i)) := by
    ext i j; rcases i with i | i <;> rfl
  rw [e, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
  rfl

theorem det_iff' (dV : DecidableEq (Vv n k)) (S : Finset (Fin n)) (y : Fin k → Bool) :
    @Matrix.det (Vv n k) dV _ K _ (fun i j : Vv n k => A (Sum.elim (fun i => decide (i ∈ S)) y i) i j) ≠ 0 ↔ Ind A S y := by
  have : dV = instDecidableEqSum := Subsingleton.elim _ _
  subst this
  exact det_iff A S y

theorem fr : Module.finrank K (Vv n k → K) = n + k := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

theorem rk_rows (S : Finset (Fin n)) (y : Fin k → Bool) : rk' A (univ.image (idx S y)) = n + k ↔ Ind A S y := by
  unfold rk' rkv Ind
  rw [coe_image, coe_univ, Set.image_univ, ← Set.range_comp]
  constructor
  · intro h
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by rw [fr, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin])
    exact (Submodule.eq_top_of_finrank_eq (h.trans fr.symm)).ge
  · intro h
    have := finrank_span_eq_card h
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
    exact this

theorem rk_le (Q : Finset (Om n k)) : rk' A Q ≤ n + k := by
  have := Submodule.finrank_le (Submodule.span K (vec A '' (Q : Set (Om n k))))
  rwa [fr] at this

noncomputable def rh : Finset (Fin n × Bool) → ℕ := rho (rk' A) (fun Z => Z.map eL) Op

variable (hgood : ∀ S : Finset (Fin n), S.card = r → ∃ y, Ind A S y) (hbad : ∀ S : Finset (Fin n), S.card ≠ r → ∀ y, ¬ Ind A S y)

include hgood in
theorem rh_good (S : Finset (Fin n)) (hS : S.card = r) : rh A (Zx S) = n + k := by
  have hle : rh A (Zx S) ≤ n + k := by
    refine (rho_le (rk' A) eL Op _ univ).trans ?_
    have := rk_le A ((Zx S).map eL ∪ univ.biUnion Op)
    simpa using this
  refine le_antisymm hle ?_
  obtain ⟨y, hy⟩ := hgood S hS
  obtain ⟨X, hX⟩ := rho_att (rk' A) eL (Op (n := n)) (Zx S)
  unfold rh
  rw [hX, ← (rk_rows A S y).2 hy, ← rows_set]
  have u := unit_set (rk' A) (rkv_unit (vec A)) ((Zx S).map eL ∪ X.biUnion Op) (Xᶜ.image fun j => (Sum.inr (j, y j) : Om n k))
  have c : (Xᶜ.image fun j => (Sum.inr (j, y j) : Om n k)).card ≤ k - X.card := by
    refine card_image_le.trans ?_
    rw [card_compl, Fintype.card_fin]
  refine le_trans ?_ (u.trans (Nat.add_le_add_left c _))
  refine rkv_mono (vec A) _ _ fun z hz => ?_
  simp only [mem_union, mem_image, mem_univ, true_and, mem_biUnion, mem_compl] at hz ⊢
  rcases hz with hz | ⟨j, rfl⟩
  · exact Or.inl (Or.inl hz)
  · by_cases hj : j ∈ X
    · exact Or.inl (Or.inr ⟨j, hj, mem_Op j _⟩)
    · exact Or.inr ⟨j, hj, rfl⟩

include hbad in
theorem rh_bad (S : Finset (Fin n)) (hS : S.card ≠ r) : rh A (Zx S) < n + k := by
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨y, hy, hm⟩ := rado (rk' A) (rkv_mono (vec A)) (rkv_sub (vec A)) ((Zx S).map eL) (n + k) _ (Op (n := n))
    (fun j => ⟨_, mem_Op j true⟩) le_rfl (fun X => hcon.trans (rho_le (rk' A) eL Op _ X))
  have hyb : ∀ j, ∃ b, y j = Sum.inr (j, b) := fun j => by
    have := hy j
    simp only [Op, mem_insert, mem_singleton] at this
    rcases this with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  choose b hb using hyb
  have : y = fun j => Sum.inr (j, b j) := funext hb
  rw [this, rows_set] at hm
  exact hbad S hS b ((rk_rows A S b).1 (le_antisymm (rk_le A _) hm))

theorem rh_N (Z : Finset (Fin n × Bool)) : rh A Z ≤ n + k := by
  refine (rho_le (rk' A) eL Op _ univ).trans ?_
  have := rk_le A (Z.map eL ∪ univ.biUnion Op)
  simpa using this

def Sp (Q : Finset (Om n k)) : Submodule K (Vv n k → K) := Submodule.span K (vec A '' (Q : Set (Om n k)))

theorem mem_Sp {Q : Finset (Om n k)} {z : Om n k} (h : z ∈ Q) : vec A z ∈ Sp A Q :=
  Submodule.subset_span ⟨z, h, rfl⟩

def vc (b : Bool) (i : Fin n) : Vv n k → K := vec A (.inl (i, b))

theorem tight (b : Bool) (S : Finset (Fin n)) (y : Fin k → Bool) (hI : Ind A S y) (X : Finset (Fin k))
    (hc : Module.finrank K ↥(Sp A ((lay b univ).map eL ∪ X.biUnion Op)) ≤ (univ.filter fun i : Fin n => decide (i ∈ S) = b).card + X.card) :
    Sp A ((lay b univ).map eL ∪ X.biUnion Op) =
      Submodule.span K ((fun i => vec A (idx S y i)) '' {z | Sum.elim (fun i => decide (i ∈ S) = b) (fun j => j ∈ X) z}) ∧
    Module.finrank K ↥(Sp A ((lay b univ).map eL ∪ X.biUnion Op)) = (univ.filter fun i : Fin n => decide (i ∈ S) = b).card + X.card := by
  classical
  let P : Set (Vv n k) := {z | Sum.elim (fun i => decide (i ∈ S) = b) (fun j => j ∈ X) z}
  have hle : Submodule.span K ((fun i => vec A (idx S y i)) '' P) ≤ Sp A ((lay b univ).map eL ∪ X.biUnion Op) := by
    rw [Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    rcases z with i | j
    · have hz' : decide (i ∈ S) = b := hz
      refine mem_Sp A (mem_union_left _ (mem_map.2 ⟨(i, decide (i ∈ S)), (mem_lay _ _ _).2 ⟨mem_univ _, hz'⟩, rfl⟩))
    · have hz' : j ∈ X := hz
      exact mem_Sp A (mem_union_right _ (mem_biUnion.2 ⟨j, hz', mem_Op j _⟩))
  have hcard : Module.finrank K ↥(Submodule.span K ((fun i => vec A (idx S y i)) '' P)) = (univ.filter fun i : Fin n => decide (i ∈ S) = b).card + X.card := by
    have h1 := finrank_span_eq_card (hI.comp (fun z : P => z.val) Subtype.val_injective)
    rw [Set.range_comp, Subtype.range_coe] at h1
    rw [h1, Fintype.card_subtype]
    rw [← card_map (s := univ.filter fun i : Fin n => decide (i ∈ S) = b) ⟨(Sum.inl : Fin n → Vv n k), Sum.inl_injective⟩,
      ← card_map (s := X) ⟨(Sum.inr : Fin k → Vv n k), Sum.inr_injective⟩, ← card_union_of_disjoint]
    · congr 1
      ext z
      rcases z with i | j <;> simp [P]
    · rw [disjoint_left]
      rintro z h1 h2
      obtain ⟨i, _, rfl⟩ := mem_map.1 h1
      obtain ⟨j, _, e⟩ := mem_map.1 h2
      cases e
  have heq := Submodule.eq_of_le_of_finrank_le hle (by rw [hcard]; exact hc)
  exact ⟨heq.symm, by rw [← heq, hcard]⟩

theorem lay_ind (b : Bool) (S : Finset (Fin n)) (y : Fin k → Bool) (hI : Ind A S y) :
    LinearIndependent K (fun i : {i : Fin n // decide (i ∈ S) = b} => vc A b i.val) := by
  have := hI.comp (fun i : {i : Fin n // decide (i ∈ S) = b} => (Sum.inl i.val : Vv n k)) (fun i j e => Subtype.ext (Sum.inl.inj e))
  convert this using 1
  funext i
  change vec A (.inl (i.val, b)) = vec A (.inl (i.val, decide (i.val ∈ S)))
  rw [i.2]

theorem filt_true (S : Finset (Fin n)) : (univ.filter fun i : Fin n => decide (i ∈ S) = true) = S := by ext; simp
theorem filt_false (S : Finset (Fin n)) : (univ.filter fun i : Fin n => decide (i ∈ S) = false) = Sᶜ := by ext; simp

include hgood hbad in
theorem result (hrn : r < n) : ∃ P : Fin n → Fin (r + k / 2) → K, ∀ S : Finset (Fin n), S.card ≤ r → LinearIndependent K (fun i : ↥S => P i.val) := by
  classical
  have tind : ∀ S : Finset (Fin n), S.card = r → LinearIndependent K (fun i : ↥S => vc A true i.val) := by
    intro S hS
    obtain ⟨y, hy⟩ := hgood S hS
    exact (lay_ind A true S y hy).comp (fun i : ↥S => ⟨i.val, by simp⟩) (fun i j e => Subtype.ext (congrArg (fun z => z.val) e))
  obtain ⟨S0, hS0⟩ : ∃ S : Finset (Fin n), S.card = r := by
    obtain ⟨S, _, h⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (show r ≤ _ by simp; omega)
    exact ⟨S, h⟩
  have rowF : ∀ (S : Finset (Fin n)) (y : Fin k → Bool) (i : Fin n), i ∉ S → vec A (idx S y (.inl i)) = vc A false i := fun S y i h => by
    simp [vc, idx, h]
  have rowT : ∀ (S : Finset (Fin n)) (y : Fin k → Bool) (i : Fin n), i ∈ S → vec A (idx S y (.inl i)) = vc A true i := fun S y i h => by
    simp [vc, idx, h]
  have layU : ∀ (b : Bool) (X : Finset (Fin k)), Sp A ((lay b univ).map eL ∪ X.biUnion Op) = Submodule.span K (Set.range (vc A b)) ⊔ Sp A (X.biUnion Op) := by
    intro b X
    unfold Sp
    rw [span_union]
    congr 2
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨⟨i, b'⟩, h, rfl⟩ := mem_map.1 (mem_coe.1 hw)
      rw [mem_lay] at h
      exact ⟨i, by rw [← h.2]; rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨.inl (i, b), mem_coe.2 (mem_map.2 ⟨(i, b), (mem_lay _ _ _).2 ⟨mem_univ _, rfl⟩, rfl⟩), rfl⟩
  have opc : ∀ X : Finset (Fin k), Module.finrank K ↥(Sp A (X.biUnion Op)) ≤ 2 * X.card := fun X =>
    (rkv_card (K := K) (vec A) _).trans (op_card X)
  have cS : ∀ S : Finset (Fin n), S.card = r → Sᶜ.card = n - r := fun S hS => by rw [card_compl, Fintype.card_fin, hS]
  by_cases hcase : 2 * r ≤ n + 1
  ·
    have g := greedy (r := r) (N := n + k) (rh A) (rho_mono (rk' A) eL Op (rkv_mono (vec A)))
      (rho_sub (rk' A) eL Op (rkv_mono (vec A)) (rkv_sub (vec A))) (rho_unit (rk' A) eL Op (rkv_unit (vec A))) (rh_N A) false
      (fun S hS => rh_good A hgood S hS) (fun S hS => rh_bad A hbad S hS) hcase
    obtain ⟨X, hX⟩ := rho_att (rk' A) eL (Op (n := n)) (lay false univ)
    have hX' : rh A (lay false univ) = Module.finrank K ↥(Sp A ((lay false univ).map eL ∪ X.biUnion Op)) + (k - X.card) := hX
    have hXk : X.card ≤ k := by simpa using card_le_univ X
    have tg : ∀ S : Finset (Fin n), S.card = r → ∀ y, Ind A S y → _ := fun S hS y hy => tight A false S y hy X (by
      rw [filt_false, cS S hS]; omega)
    obtain ⟨y0, hy0⟩ := hgood S0 hS0
    have hfin := (tg S0 hS0 y0 hy0).2
    rw [filt_false, cS S0 hS0] at hfin
    by_cases hs : k ≤ k / 2 + X.card
    · refine rep_quot hrn.le (vc A true) (Sp A ((lay false univ).map eL ∪ X.biUnion Op)) (fun S hS => ⟨tind S hS, ?_⟩) (by rw [fr, hfin]; omega)
      obtain ⟨y, hy⟩ := hgood S hS
      rw [(tg S hS y hy).1]
      have e1 : (vc A true '' {j | j ∈ S} : Set (Vv n k → K)) = (fun i => vec A (idx S y i)) '' (Sum.inl '' {j | j ∈ S}) := by
        rw [Set.image_image]
        exact Set.image_congr fun j hj => (rowT S y j hj).symm
      rw [e1]
      refine hy.disjoint_span_image ?_
      rw [Set.disjoint_left]
      rintro _ ⟨j, hj, rfl⟩ h
      have h' : decide (j ∈ S) = false := h
      have : j ∈ S := hj
      simp [this] at h'
    · refine rep_ker hrn.le (vc A false) (Sp A (X.biUnion Op)) (fun S hS i => ?_) ?_
      · obtain ⟨y, hy⟩ := hgood S hS
        have hi : vc A false i ∈ Sp A ((lay false univ).map eL ∪ X.biUnion Op) :=
          mem_Sp A (mem_union_left _ (mem_map.2 ⟨(i, false), (mem_lay _ _ _).2 ⟨mem_univ _, rfl⟩, rfl⟩))
        rw [(tg S hS y hy).1] at hi
        refine Submodule.span_le.2 ?_ hi
        rintro _ ⟨z, hz, rfl⟩
        rcases z with j | j
        · have hz' : decide (j ∈ S) = false := hz
          have hj : j ∉ S := by simpa using hz'
          dsimp only
          rw [rowF S y j hj]
          exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, hj, rfl⟩)
        · have hz' : j ∈ X := hz
          exact Submodule.mem_sup_right (mem_Sp A (mem_biUnion.2 ⟨j, hz', mem_Op j _⟩))
      · rw [← layU, hfin]
        have := opc X; omega
  ·
    have sw : ∀ S : Finset (Fin n), lay true Sᶜ ∪ lay (!true) S = Zx Sᶜ := fun S => by
      unfold Zx; rw [compl_compl, union_comm]; rfl
    have hcc : ∀ S : Finset (Fin n), S.card = n - r ↔ Sᶜ.card = r := fun S => by
      have : S.card ≤ n := by simpa using card_le_univ S
      rw [card_compl, Fintype.card_fin]; omega
    have g := greedy (r := n - r) (N := n + k) (rh A) (rho_mono (rk' A) eL Op (rkv_mono (vec A)))
      (rho_sub (rk' A) eL Op (rkv_mono (vec A)) (rkv_sub (vec A))) (rho_unit (rk' A) eL Op (rkv_unit (vec A))) (rh_N A) true
      (fun S hS => by rw [sw]; exact rh_good A hgood _ ((hcc S).1 hS))
      (fun S hS => by rw [sw]; exact rh_bad A hbad _ (fun e => hS ((hcc S).2 e))) (by omega)
    obtain ⟨X, hX⟩ := rho_att (rk' A) eL (Op (n := n)) (lay true univ)
    have hX' : rh A (lay true univ) = Module.finrank K ↥(Sp A ((lay true univ).map eL ∪ X.biUnion Op)) + (k - X.card) := hX
    have hXk : X.card ≤ k := by simpa using card_le_univ X
    have hU : Module.finrank K ↥(Sp A ((lay true univ).map eL ∪ X.biUnion Op)) ≤ r + X.card := by omega
    by_cases hs : k ≤ k / 2 + X.card
    · refine rep_ker hrn.le (vc A false) (Sp A ((lay true univ).map eL ∪ X.biUnion Op) ⊔ Sp A (Xᶜ.biUnion Op)) (fun S hS i => ?_) ?_
      · obtain ⟨y, hy⟩ := hgood S hS
        have htop : Submodule.span K (Set.range fun i => vec A (idx S y i)) = ⊤ :=
          hy.span_eq_top_of_card_eq_finrank' (by rw [fr, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin])
        have hi : vc A false i ∈ Submodule.span K (Set.range fun i => vec A (idx S y i)) := by rw [htop]; trivial
        refine Submodule.span_le.2 ?_ hi
        rintro _ ⟨z, rfl⟩
        rcases z with j | j
        · by_cases hj : j ∈ S
          · dsimp only
            rw [rowT S y j hj]
            exact Submodule.mem_sup_right (Submodule.mem_sup_left (mem_Sp A (mem_union_left _ (mem_map.2 ⟨(j, true), (mem_lay _ _ _).2 ⟨mem_univ _, rfl⟩, rfl⟩))))
          · dsimp only
            rw [rowF S y j hj]
            exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, hj, rfl⟩)
        · by_cases hj : j ∈ X
          · exact Submodule.mem_sup_right (Submodule.mem_sup_left (mem_Sp A (mem_union_right _ (mem_biUnion.2 ⟨j, hj, mem_Op j _⟩))))
          · exact Submodule.mem_sup_right (Submodule.mem_sup_right (mem_Sp A (mem_biUnion.2 ⟨j, mem_compl.2 hj, mem_Op j _⟩)))
      · obtain ⟨y, hy⟩ := hgood S0 hS0
        have htop : Submodule.span K (Set.range fun i => vec A (idx S0 y i)) = ⊤ :=
          hy.span_eq_top_of_card_eq_finrank' (by rw [fr, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin])
        have hall : Submodule.span K (Set.range (vc A false)) ⊔ (Sp A ((lay true univ).map eL ∪ X.biUnion Op) ⊔ Sp A (Xᶜ.biUnion Op)) = ⊤ := by
          rw [eq_top_iff, ← htop, Submodule.span_le]
          rintro _ ⟨z, rfl⟩
          rcases z with j | j
          · by_cases hj : j ∈ S0
            · dsimp only
              rw [rowT S0 y j hj]
              exact Submodule.mem_sup_right (Submodule.mem_sup_left (mem_Sp A (mem_union_left _ (mem_map.2 ⟨(j, true), (mem_lay _ _ _).2 ⟨mem_univ _, rfl⟩, rfl⟩))))
            · dsimp only
              rw [rowF S0 y j hj]
              exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩)
          · by_cases hj : j ∈ X
            · exact Submodule.mem_sup_right (Submodule.mem_sup_left (mem_Sp A (mem_union_right _ (mem_biUnion.2 ⟨j, hj, mem_Op j _⟩))))
            · exact Submodule.mem_sup_right (Submodule.mem_sup_right (mem_Sp A (mem_biUnion.2 ⟨j, mem_compl.2 hj, mem_Op j _⟩)))
        rw [hall, finrank_top, fr]
        have q1 := Submodule.finrank_add_le_finrank_add_finrank (Sp A ((lay true univ).map eL ∪ X.biUnion Op)) (Sp A (Xᶜ.biUnion Op))
        have q2 := opc Xᶜ
        rw [card_compl, Fintype.card_fin] at q2
        omega
    · let U := Sp A ((lay true univ).map eL ∪ X.biUnion Op)
      have hmU : ∀ i, vc A true i ∈ U := fun i =>
        mem_Sp A (mem_union_left _ (mem_map.2 ⟨(i, true), (mem_lay _ _ _).2 ⟨mem_univ _, rfl⟩, rfl⟩))
      refine rep_map (r := r) (fun i => (⟨vc A true i, hmU i⟩ : U)) (le_trans hU (by omega)) (fun S hS => ?_)
      obtain ⟨S', hSS, hS'⟩ : ∃ S', S ⊆ S' ∧ S'.card = r := by
        obtain ⟨S', h1, _, h3⟩ := exists_subsuperset_card_eq (subset_univ S) hS (show r ≤ _ by simp; omega)
        exact ⟨S', h1, h3⟩
      refine LinearIndependent.of_comp U.subtype ?_
      exact (tind S' hS').comp (fun i : ↥S => ⟨i.val, hSS i.2⟩) (fun i j e => Subtype.ext (congrArg (fun z => z.val) e))

end Main
end PEqualNP.Outside.L_lib_2687

theorem PEqualNP.Outside.L_lib_2687 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (K : Type) [Field K] (n r k : Nat), 0 < r → r < n →
  let V := Sum (Fin n) (Fin k)
  ∀ A : Bool → Matrix V V K,
    (∀ x : Fin n → Bool,
      (∃ y : Fin k → Bool, Matrix.det (fun i j : V => A (Sum.elim x y i) i j) ≠ 0) ↔
        (Finset.univ.filter (fun i => x i = true)).card = r) →
    ∃ P : Fin n → Fin (r + k/2) → K, ∀ S : Finset (Fin n),
      S.card ≤ r → LinearIndependent K (fun i : ↥S => P i.val)) := by
  intro K _ n r k _ hrn V A hA
  have key : ∀ S : Finset (Fin n), (∃ y : Fin k → Bool, PEqualNP.Outside.L_lib_2687.Ind A S y) ↔ S.card = r := by
    intro S
    have h := hA (fun i => decide (i ∈ S))
    have e : (Finset.univ.filter (fun i : Fin n => decide (i ∈ S) = true)).card = S.card := by
      rw [PEqualNP.Outside.L_lib_2687.filt_true]
    constructor
    · rintro ⟨y, hy⟩
      have := h.1 ⟨y, (PEqualNP.Outside.L_lib_2687.det_iff' A _ S y).2 hy⟩
      rw [← e, ← this]; congr!
    · intro hS
      obtain ⟨y, hy⟩ := h.2 (by rw [← hS, ← e]; congr!)
      exact ⟨y, (PEqualNP.Outside.L_lib_2687.det_iff' A _ S y).1 hy⟩
  exact PEqualNP.Outside.L_lib_2687.result A (fun S hS => (key S).2 hS) (fun S hS y hy => hS ((key S).1 ⟨y, hy⟩)) hrn
