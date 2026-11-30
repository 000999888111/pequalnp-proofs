import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_703_aux
open Finset

def cnt (x y : Bool) : ℕ := if x = y then 0 else 1

lemma cnt_align_eq : ∀ x y a : Bool, cnt (xor x a) (xor y a) = cnt x y := by decide
lemma cnt_align_ne : ∀ x y a : Bool, cnt x y + cnt (xor x a) (xor y (!a)) = 1 := by decide
lemma cnt_xor : ∀ x s g : Bool, cnt (xor x s) g = cnt x (xor s g) := by decide
lemma cnt_comm : ∀ x y : Bool, cnt x y = cnt y x := by decide
lemma cnt_tri : ∀ x y z : Bool, cnt x z ≤ cnt x y + cnt y z := by decide
lemma cnt_sep : ∀ x y d : Bool, 1 ≤ cnt x y + cnt x d + cnt y (!d) := by decide
lemma col6 : ∀ b1 b2 b3 b4 b5 : Bool, cnt b1 b2 + cnt b1 b3 + cnt b1 b4 + cnt b1 b5 + cnt b2 b3
    + cnt b2 b4 + cnt b2 b5 + cnt b3 b4 + cnt b3 b5 + cnt b4 b5 ≤ 6 := by decide
lemma colt : ∀ b1 b2 b3 b4 b5 g : Bool, cnt b1 b2 + cnt b1 b3 + cnt b1 b4 + cnt b1 b5 + cnt b2 b3
    + cnt b2 b4 + cnt b2 b5 + cnt b3 b4 + cnt b3 b5 + cnt b4 b5 ≤
    2*(cnt b1 g + cnt b2 g + cnt b3 g + cnt b4 g + cnt b5 g) + 2 := by decide

lemma card_filter_ne_sum {n : ℕ} (s : Finset (Fin n)) (F G : Fin n → Bool) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (s.filter (fun j => F j ≠ G j)).card = ∑ j ∈ s, cnt (F j) (G j) := by
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : F j = G j <;> simp [cnt, h]

lemma five_contra {n r : ℕ} (hn : 13*r < n) (E : Fin n → Fin n → Bool) (X H : Finset (Fin n))
    (f : Fin n → Bool) (D : Fin n → Fin n → Bool) (hD : ∀ v j, D v j = xor (f v) (f j))
    (hX : X.card ≤ r) (hH : ∀ j, j ∈ H ↔ j ∉ X)
    (hyp : ∀ v ∈ H, 4 * (∑ j ∈ H, cnt (E v j) (D v j)) ≤ H.card)
    (u : Fin 5 → Fin n) (huH : ∀ i, u i ∈ H)
    (hb : ∀ i k, i ≠ k → n ≤ 2*(∑ j, cnt (E (u i) j) (E (u k) j)) + r ∧
      2*(∑ j, cnt (E (u i) j) (E (u k) j)) ≤ n + r) : False := by
  have hXc : Hᶜ = X := by ext j; simp [hH]
  have hcard : H.card + X.card = n := by
    rw [← hXc]; simpa using Finset.card_add_card_compl H
  have hsplit : ∀ g : Fin n → ℕ, ∑ j, g j = ∑ j ∈ H, g j + ∑ j ∈ X, g j := by
    intro g; rw [← Finset.sum_add_sum_compl H g, hXc]
  let w : Fin n → Fin n → Bool := fun v j => xor (E v j) (f v)
  have pair : ∀ i k, i ≠ k → n ≤ 2 * (∑ j, cnt (w (u i) j) (w (u k) j)) + r := by
    intro i k hik
    obtain ⟨h1, h2⟩ := hb i k hik
    by_cases hf : f (u i) = f (u k)
    · have : ∑ j, cnt (E (u i) j) (E (u k) j) = ∑ j, cnt (w (u i) j) (w (u k) j) := by
        apply Finset.sum_congr rfl; intro j _
        simp only [w, hf, cnt_align_eq]
      omega
    · have hk : f (u k) = !f (u i) := by
        cases a : f (u i) <;> cases c : f (u k) <;> simp_all
      have : ∑ j, cnt (E (u i) j) (E (u k) j) + ∑ j, cnt (w (u i) j) (w (u k) j) = n := by
        rw [← Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl (g := fun _ => 1)]
        · simp
        · intro j _
          simp only [w, hk]
          exact cnt_align_ne _ _ _
      omega
  let c : Fin n → ℕ := fun j =>
    cnt (w (u 0) j) (w (u 1) j) + cnt (w (u 0) j) (w (u 2) j) + cnt (w (u 0) j) (w (u 3) j)
    + cnt (w (u 0) j) (w (u 4) j) + cnt (w (u 1) j) (w (u 2) j) + cnt (w (u 1) j) (w (u 3) j)
    + cnt (w (u 1) j) (w (u 4) j) + cnt (w (u 2) j) (w (u 3) j) + cnt (w (u 2) j) (w (u 4) j)
    + cnt (w (u 3) j) (w (u 4) j)
  have hc : ∑ j, c j = ∑ j, cnt (w (u 0) j) (w (u 1) j) + ∑ j, cnt (w (u 0) j) (w (u 2) j)
      + ∑ j, cnt (w (u 0) j) (w (u 3) j) + ∑ j, cnt (w (u 0) j) (w (u 4) j)
      + ∑ j, cnt (w (u 1) j) (w (u 2) j) + ∑ j, cnt (w (u 1) j) (w (u 3) j)
      + ∑ j, cnt (w (u 1) j) (w (u 4) j) + ∑ j, cnt (w (u 2) j) (w (u 3) j)
      + ∑ j, cnt (w (u 2) j) (w (u 4) j) + ∑ j, cnt (w (u 3) j) (w (u 4) j) := by
    simp only [c, Finset.sum_add_distrib]
  have p01 := pair 0 1 (by decide)
  have p02 := pair 0 2 (by decide)
  have p03 := pair 0 3 (by decide)
  have p04 := pair 0 4 (by decide)
  have p12 := pair 1 2 (by decide)
  have p13 := pair 1 3 (by decide)
  have p14 := pair 1 4 (by decide)
  have p23 := pair 2 3 (by decide)
  have p24 := pair 2 4 (by decide)
  have p34 := pair 3 4 (by decide)
  have hXpart : ∑ j ∈ X, c j ≤ 6 * X.card := by
    have := Finset.sum_le_card_nsmul X c 6 (fun j _ => col6 _ _ _ _ _)
    simpa [mul_comm] using this
  let t : Fin 5 → Fin n → ℕ := fun i j => cnt (w (u i) j) (f j)
  have hHpart : ∑ j ∈ H, c j ≤ 2 * (∑ i : Fin 5, ∑ j ∈ H, t i j) + 2 * H.card := by
    calc ∑ j ∈ H, c j ≤ ∑ j ∈ H, (2 * (∑ i : Fin 5, t i j) + 2) := by
          apply Finset.sum_le_sum; intro j _
          simpa [c, t, Fin.sum_univ_five] using colt (w (u 0) j) (w (u 1) j) (w (u 2) j)
            (w (u 3) j) (w (u 4) j) (f j)
      _ = 2 * (∑ i : Fin 5, ∑ j ∈ H, t i j) + 2 * H.card := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
          simp [mul_comm]
  have herr : ∀ i, 4 * (∑ j ∈ H, t i j) ≤ H.card := by
    intro i
    have := hyp (u i) (huH i)
    have e : ∑ j ∈ H, t i j = ∑ j ∈ H, cnt (E (u i) j) (D (u i) j) := by
      apply Finset.sum_congr rfl; intro j _
      simp only [t, w, cnt_xor, hD]
    rwa [e]
  have e0 := herr 0
  have e1 := herr 1
  have e2 := herr 2
  have e3 := herr 3
  have e4 := herr 4
  rw [Fin.sum_univ_five] at hHpart
  have htot := hsplit c
  omega

lemma sep {n r : ℕ} (E : Fin n → Fin n → Bool) (X H : Finset (Fin n))
    (f : Fin n → Bool) (D : Fin n → Fin n → Bool) (hD : ∀ v j, D v j = xor (f v) (f j))
    (hX : X.card ≤ r) (hH : ∀ j, j ∈ H ↔ j ∉ X)
    (hyp : ∀ v ∈ H, 4 * (∑ j ∈ H, cnt (E v j) (D v j)) ≤ H.card)
    (u v : Fin n) (hu : u ∈ H) (hv : v ∈ H) :
    (f u = f v → 2 * (∑ j, cnt (E u j) (E v j)) ≤ n + r) ∧
    (f u ≠ f v → n ≤ 2 * (∑ j, cnt (E u j) (E v j)) + r) := by
  have hXc : Hᶜ = X := by ext j; simp [hH]
  have hcard : H.card + X.card = n := by
    rw [← hXc]; simpa using Finset.card_add_card_compl H
  have hsplit : ∀ g : Fin n → ℕ, ∑ j, g j = ∑ j ∈ H, g j + ∑ j ∈ X, g j := by
    intro g; rw [← Finset.sum_add_sum_compl H g, hXc]
  have hXs : ∑ j ∈ X, cnt (E u j) (E v j) ≤ X.card := by
    have := Finset.sum_le_card_nsmul X (fun j => cnt (E u j) (E v j)) 1
      (fun j _ => by unfold cnt; split_ifs <;> simp)
    simpa using this
  have hu' := hyp u hu
  have hv' := hyp v hv
  have hm : ∑ j ∈ H, (1 : ℕ) = H.card := by simp
  have key := hsplit (fun j => cnt (E u j) (E v j))
  constructor
  · intro hf
    have : ∑ j ∈ H, cnt (E u j) (E v j) ≤ ∑ j ∈ H, (cnt (E u j) (D u j) + cnt (E v j) (D v j)) := by
      apply Finset.sum_le_sum; intro j _
      have hd : D u j = D v j := by rw [hD, hD, hf]
      have := cnt_tri (E u j) (D u j) (E v j)
      have h2 : cnt (D u j) (E v j) = cnt (E v j) (D v j) := by
        rw [hd]; exact cnt_comm _ _
      omega
    rw [Finset.sum_add_distrib] at this
    omega
  · intro hf
    have : ∑ j ∈ H, (1 : ℕ) ≤ ∑ j ∈ H, (cnt (E u j) (E v j) + cnt (E u j) (D u j) + cnt (E v j) (D v j)) := by
      apply Finset.sum_le_sum; intro j _
      have hd : D v j = !D u j := by
        rw [hD, hD]; revert hf; generalize f u = a; generalize f v = c; generalize f j = g
        revert a c g; decide
      have := cnt_sep (E u j) (E v j) (D u j)
      rw [hd]; exact this
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at this
    omega


def pa : Fin 10 → Fin 5 := ![0,0,0,0,1,1,1,2,2,3]
def pb : Fin 10 → Fin 5 := ![1,2,3,4,2,3,4,3,4,4]
def pc : Fin 5 → Fin 10 := ![6,1,5,8,2]

abbrev Vx (b : ℕ) := (Fin 5 × Fin (18*b)) ⊕ (Fin 10 × (Fin b ⊕ Fin (3*b)))

def Rr {b : ℕ} (k : Fin 5) : Vx b → Bool
  | .inl (g,_) => decide (g = k)
  | .inr (c,_) => decide (pa c = k ∨ pb c = k)

def piv {b : ℕ} (hb : 0 < b) (k : Fin 5) : Vx b := .inr (pc k, .inr ⟨0, by omega⟩)

def Ee {b : ℕ} (hb : 0 < b) (u v : Vx b) : Bool :=
  decide ((∃ k, u = piv hb k ∧ Rr k v = true) ∨ (∃ k, v = piv hb k ∧ Rr k u = true))

def Xp {b : ℕ} : Vx b → Bool
  | .inr (_, .inl _) => true
  | _ => false

lemma pc_inj : Function.Injective pc := by decide
lemma piv_inj {b : ℕ} (hb : 0 < b) : Function.Injective (piv hb) := by
  intro k l h
  simp only [piv, Sum.inr.injEq, Prod.mk.injEq] at h
  exact pc_inj h.1
lemma R_piv_symm : ∀ i k : Fin 5, (pa (pc i) = k ∨ pb (pc i) = k) ↔ (pa (pc k) = i ∨ pb (pc k) = i) := by decide
lemma R_piv_self : ∀ k : Fin 5, ¬ (pa (pc k) = k ∨ pb (pc k) = k) := by decide

lemma Rr_piv {b : ℕ} (hb : 0 < b) (i k : Fin 5) : Rr (b := b) i (piv hb k) = decide (pa (pc k) = i ∨ pb (pc k) = i) := rfl

lemma Ee_comm {b : ℕ} (hb : 0 < b) (u v : Vx b) : Ee hb u v = Ee hb v u := by
  unfold Ee; exact decide_eq_decide.mpr or_comm

lemma Ee_self {b : ℕ} (hb : 0 < b) (u : Vx b) : Ee hb u u = false := by
  unfold Ee
  rw [decide_eq_false_iff_not]
  rintro (⟨k, rfl, h⟩ | ⟨k, rfl, h⟩) <;>
  · rw [Rr_piv] at h; exact R_piv_self k (decide_eq_true_iff.mp h)

lemma Ee_piv {b : ℕ} (hb : 0 < b) (i : Fin 5) (v : Vx b) : Ee hb (piv hb i) v = Rr i v := by
  have : (∃ k, piv hb i = piv hb k ∧ Rr k v = true) ∨ (∃ k, v = piv hb k ∧ Rr k (piv hb i) = true) ↔ Rr i v = true := by
    constructor
    · rintro (⟨k, hk, h⟩ | ⟨k, rfl, h⟩)
      · rwa [piv_inj hb hk]
      · rw [Rr_piv] at h; rw [Rr_piv]
        have := (R_piv_symm i k).1 (by simpa using h)
        simpa using this
    · intro h; exact Or.inl ⟨i, rfl, h⟩
  unfold Ee
  cases h : Rr i v
  · simp_all
  · simp_all

lemma Ee_nonpiv {b : ℕ} (hb : 0 < b) (v a : Vx b) (hv : ¬ ∃ i, v = piv hb i)
    (h : Ee hb v a = true) : ∃ k, a = piv hb k := by
  unfold Ee at h
  rw [decide_eq_true_iff] at h
  rcases h with ⟨k, hk, _⟩ | ⟨k, hk, _⟩
  · exact absurd ⟨k, hk⟩ hv
  · exact ⟨k, hk⟩

lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (q : α → Prop)
    [DecidablePred q] (q' : β → Prop) [DecidablePred q'] (h : ∀ a, q a ↔ q' (e a)) :
    (univ.filter q).card = (univ.filter q').card :=
  Finset.card_equiv e (by intro i; simp [h])

lemma dist_count (b : ℕ) (i j : Fin 5) (hij : i ≠ j) :
    (univ.filter (fun a : Vx b => Rr i a ≠ Rr j a)).card = 60*b := by
  rw [Finset.card_filter]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_sum, smul_eq_mul, Rr]
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> simp [Fin.sum_univ_succ, pa, pb] <;> ring

lemma deg_count (b : ℕ) (i : Fin 5) :
    (univ.filter (fun a : Vx b => Xp a = false ∧ Rr i a = true)).card = 30*b := by
  rw [Finset.card_filter]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_sum, smul_eq_mul, Rr, Xp]
  fin_cases i <;> simp [Fin.sum_univ_succ, pa, pb] <;> ring

lemma X_count (b : ℕ) : (univ.filter (fun a : Vx b => Xp a = true)).card = 10*b := by
  rw [Finset.card_filter]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_sum, smul_eq_mul, Xp]
  simp [Fin.sum_univ_succ]

theorem partB : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ b : ℕ, 0 < b →
  let n := 130*b
  let r := 10*b
  let V : Finset (Fin n) := Finset.univ
  ∃ (E : Fin n → Fin n → Bool) (X P : Finset (Fin n)),
    (∀ v, E v v = false) ∧ (∀ u v, E u v = E v u) ∧ X.card = r ∧
    P ⊆ V \ X ∧ P.card = 5 ∧
    (∀ v ∈ V \ X, 4*((V \ X).filter (fun j => E v j = true)).card ≤ n-r) ∧
    ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
      2*(V.filter (fun j => E u j ≠ E v j)).card = n-r := by
  intro b hb n r V
  have hcard : Fintype.card (Vx b) = 130*b := by simp; ring
  let e : Vx b ≃ Fin (130*b) := Fintype.equivFinOfCardEq hcard
  refine ⟨fun u v => Ee hb (e.symm u) (e.symm v), univ.filter (fun j => Xp (e.symm j) = true),
    univ.image (fun k => e (piv hb k)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; exact Ee_self hb _
  · intro u v; exact Ee_comm hb _ _
  · rw [card_filter_equiv e.symm _ (fun a => Xp a = true) (by intro a; simp)]
    exact X_count b
  · intro u hu
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hu
    obtain ⟨k, rfl⟩ := hu
    simp only [V, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, Equiv.symm_apply_apply, true_and]
    simp [piv, Xp]
  · rw [Finset.card_image_of_injective _ (fun k l h => piv_inj hb (e.injective h))]
    simp
  · intro v hv
    simp only [V, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hv
    have hv' : Xp (e.symm v) = false := by simpa using hv
    refine le_trans (Nat.mul_le_mul_left 4 (le_of_eq (Finset.card_equiv e.symm
      (t := univ.filter (fun a : Vx b => Xp a = false ∧ Ee hb (e.symm v) a = true)) ?_))) ?_
    · intro j
      simp [V]
    by_cases hp : ∃ i, e.symm v = piv hb i
    · obtain ⟨i, hi⟩ := hp
      rw [hi]
      simp only [Ee_piv]
      rw [deg_count]; omega
    · have : (univ.filter (fun a : Vx b => Xp a = false ∧ Ee hb (e.symm v) a = true)).card ≤ 5 := by
        calc _ ≤ (univ.image (piv hb)).card := by
              apply Finset.card_le_card
              intro a ha
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
              obtain ⟨k, hk⟩ := Ee_nonpiv hb _ _ hp ha.2
              simp [hk]
          _ ≤ Finset.univ.card := Finset.card_image_le
          _ = 5 := by simp
      omega
  · intro u hu w hw huw
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hu hw
    obtain ⟨i, rfl⟩ := hu
    obtain ⟨j, rfl⟩ := hw
    have hij : i ≠ j := fun h => huw (by rw [h])
    refine (congrArg (2 * ·) (Finset.card_equiv e.symm
      (t := univ.filter (fun a : Vx b => Rr i a ≠ Rr j a)) ?_)).trans ?_
    · intro a
      simp [V, Ee_piv]
    ·       rw [dist_count b i j hij]; omega

lemma exists_max_clique {n : ℕ} (H : Finset (Fin n)) (band : Fin n → Fin n → Prop) :
    ∃ P ⊆ H, (∀ u ∈ P, ∀ v ∈ P, u ≠ v → band u v) ∧
      ∀ Q ⊆ H, (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → band u v) → Q.card ≤ P.card := by
  classical
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image
    (H.powerset.filter (fun P => ∀ u ∈ P, ∀ v ∈ P, u ≠ v → band u v)) Finset.card
    ⟨∅, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hP
  refine ⟨P, hP.1, hP.2, fun Q hQ hQb => hmax Q ?_⟩
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hQ, hQb⟩

end PEqualNP.Outside.L_pcx_703_aux

open PEqualNP.Outside.L_pcx_703_aux in
theorem PEqualNP.Outside.L_pcx_703 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
(∀ n r : ℕ, 13*r < n → ∀ (E : Fin n → Fin n → Bool) (X : Finset (Fin n))
    (f : Fin n → Bool), X.card ≤ r →
  let V : Finset (Fin n) := Finset.univ
  let H := V \ X
  let dist := fun (u v : Fin n) => (V.filter (fun j => E u j ≠ E v j)).card
  let band := fun (u v : Fin n) =>
    n ≤ 2*dist u v+r ∧ 2*dist u v ≤ n+r
  (∀ v ∈ H, 4*(H.filter (fun j => E v j ≠ decide (f v ≠ f j))).card ≤ H.card) →
  (∀ P : Finset (Fin n), P ⊆ H → (∀ u ∈ P, ∀ v ∈ P, u ≠ v → band u v) →
      P.card ≤ 4) ∧
    ∃ P : Finset (Fin n), P ⊆ H ∧ P.card ≤ 4 ∧
      (∀ v ∈ H, ∃ u ∈ P, ¬ band u v) ∧
      ∀ u ∈ P, ∀ v ∈ H, ¬ band u v → (f u = f v ↔ 2*dist u v < n)) ∧
∀ b : ℕ, 0 < b →
  let n := 130*b
  let r := 10*b
  let V : Finset (Fin n) := Finset.univ
  ∃ (E : Fin n → Fin n → Bool) (X P : Finset (Fin n)),
    (∀ v, E v v = false) ∧ (∀ u v, E u v = E v u) ∧ X.card = r ∧
    P ⊆ V \ X ∧ P.card = 5 ∧
    (∀ v ∈ V \ X, 4*((V \ X).filter (fun j => E v j = true)).card ≤ n-r) ∧
    ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
      2*(V.filter (fun j => E u j ≠ E v j)).card = n-r := by
  refine ⟨?_, partB⟩
  intro n r hn E X f hX V H dist band hyp
  have hHmem : ∀ j, j ∈ H ↔ j ∉ X := by intro j; simp [H, V]
  let D : Fin n → Fin n → Bool := fun v j => xor (f v) (f j)
  have hD : ∀ v j, D v j = xor (f v) (f j) := fun _ _ => rfl
  have hyp' : ∀ v ∈ H, 4 * (∑ j ∈ H, cnt (E v j) (D v j)) ≤ H.card := by
    intro v hv
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    have h1 := card_filter_ne_sum H (E v) (D v)
    have h2 : H.filter (fun j => E v j ≠ decide (f v ≠ f j)) = H.filter (fun j => E v j ≠ D v j) := by
      apply Finset.filter_congr
      intro j _
      simp only [D]
      generalize f v = a
      generalize f j = c
      cases a <;> cases c <;> simp
    rw [← h1, ← h2]
    exact hyp v hv
  have hdist : ∀ u v, dist u v = ∑ j, cnt (E u j) (E v j) :=
    fun u v => card_filter_ne_sum Finset.univ (E u) (E v)
  have dsymm : ∀ u v, dist u v = dist v u := by
    intro u v; rw [hdist, hdist]; exact Finset.sum_congr rfl (fun j _ => cnt_comm _ _)
  have bsymm : ∀ u v, band u v → band v u := by
    intro u v h; simp only [band] at h ⊢; rw [dsymm] at h; exact h
  have bself : ∀ v, ¬ band v v := by
    intro v h
    simp only [band] at h
    have : dist v v = 0 := by rw [hdist]; simp [cnt]
    omega
  have hA : ∀ P : Finset (Fin n), P ⊆ H → (∀ u ∈ P, ∀ v ∈ P, u ≠ v → band u v) → P.card ≤ 4 := by
    intro P hPH hband
    by_contra hlt
    push_neg at hlt
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 5) (β := P) (by simp; omega)
    refine five_contra hn E X H f D hD hX hHmem hyp' (fun i => (emb i).1)
      (fun i => hPH (emb i).2) (fun i k hik => ?_)
    have := hband _ (emb i).2 _ (emb k).2 (fun h => hik (emb.injective (Subtype.ext h)))
    simp only [band] at this
    rw [hdist] at this
    exact this
  refine ⟨hA, ?_⟩
  obtain ⟨P, hPH, hPb, hmax⟩ := exists_max_clique H band
  refine ⟨P, hPH, hA P hPH hPb, ?_, ?_⟩
  · intro v hv
    by_contra hcon
    push_neg at hcon
    have hvP : v ∉ P := fun h => bself v (hcon v h)
    have hmem : insert v P ⊆ H ∧ ∀ u ∈ insert v P, ∀ w ∈ insert v P, u ≠ w → band u w := by
      refine ⟨Finset.insert_subset hv hPH, ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.1 ha with h1 | h1 <;> rcases Finset.mem_insert.1 hb with h2 | h2
      · exact absurd (h1.trans h2.symm) hab
      · subst h1; exact bsymm _ _ (hcon b h2)
      · subst h2; exact hcon a h1
      · exact hPb a h1 b h2 hab
    have := hmax _ hmem.1 hmem.2
    rw [Finset.card_insert_of_notMem hvP] at this
    omega
  · intro u hu v hv hnb
    have huH := hPH hu
    obtain ⟨s1, s2⟩ := sep E X H f D hD hX hHmem hyp' u v huH hv
    rw [← hdist] at s1 s2
    simp only [band] at hnb
    constructor
    · intro h
      have := s1 h
      by_contra h2
      exact hnb ⟨by omega, this⟩
    · intro h
      by_contra hne
      have := s2 hne
      exact hnb ⟨this, by omega⟩
