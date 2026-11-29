import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61215

def isEdge (p a b : Nat) : Prop :=
  (a = 0 ∧ b = 3 * p) ∨
  ∃ i < p, (a = 3 * i ∧ b = 3 * i + 1) ∨ (a = 3 * i ∧ b = 3 * i + 2) ∨
    (a = 3 * i + 1 ∧ b = 3 * i + 2) ∨ (a = 3 * i + 1 ∧ b = 3 * i + 3) ∨
    (a = 3 * i + 2 ∧ b = 3 * i + 3)

def properGraph (p : Nat) (S : Finset (Nat × Nat)) (U : Finset (Fin (3 * p + 1))) (q : Nat) : Prop :=
  ∃ f : Fin (3 * p + 1) → Fin q, ∀ x ∈ U, ∀ y ∈ U, (x.val, y.val) ∈ S → f x ≠ f y

def idx (u : Nat) : Nat :=
  if u % 3 = 0 then 2 * (u / 3) else 2 * (u / 3) + 1

lemma bool_cases (b : Bool) : b = true ∨ b = false := by
  cases b <;> simp

lemma fin3_diamond (a b c d : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : a = d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

lemma fin2_step (a b c : Fin 2) (hab : a ≠ b) (hbc : b ≠ c) : a = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

lemma properGraph_mono {p : Nat} {S : Finset (Nat × Nat)} {U₁ U₂ : Finset (Fin (3 * p + 1))}
    {q : Nat} (hU : U₁ ⊆ U₂) (h : properGraph p S U₂ q) : properGraph p S U₁ q := by
  rcases h with ⟨f, hf⟩
  exact ⟨f, fun x hx y hy hxy => hf x (hU hx) y (hU hy) hxy⟩

lemma diamond_card (i : Nat) [DecidableEq (Nat × Nat)] :
    ({(3*i, 3*i+1), (3*i, 3*i+2), (3*i+1, 3*i+2), (3*i+1, 3*i+3), (3*i+2, 3*i+3)} : Finset (Nat × Nat)).card = 5 := by
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton, Prod.mk.injEq]; omega)]
  rw [Finset.card_singleton]

lemma diamond_disjoint {i j : Nat} (hij : i ≠ j) [DecidableEq (Nat × Nat)] :
    Disjoint
      ({(3*i, 3*i+1), (3*i, 3*i+2), (3*i+1, 3*i+2), (3*i+1, 3*i+3), (3*i+2, 3*i+3)} : Finset (Nat × Nat))
      ({(3*j, 3*j+1), (3*j, 3*j+2), (3*j+1, 3*j+2), (3*j+1, 3*j+3), (3*j+2, 3*j+3)} : Finset (Nat × Nat)) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
  rcases e with ⟨a, b⟩
  rcases he1 with h | h | h | h | h <;> rcases he2 with g | g | g | g | g <;>
    simp only [Prod.mk.injEq] at h g <;> omega

lemma edgeSet_card {p : Nat} [DecidableEq (Nat × Nat)] :
    (insert (0, 3*p) ((Finset.range p).biUnion (fun i =>
      ({(3*i, 3*i+1), (3*i, 3*i+2), (3*i+1, 3*i+2), (3*i+1, 3*i+3), (3*i+2, 3*i+3)} : Finset (Nat × Nat))))).card = 5 * p + 1 := by
  have hnot : (0, 3 * p) ∉ (Finset.range p).biUnion (fun i =>
      ({(3*i, 3*i+1), (3*i, 3*i+2), (3*i+1, 3*i+2), (3*i+1, 3*i+3), (3*i+2, 3*i+3)} : Finset (Nat × Nat))) := by
    rw [Finset.mem_biUnion]
    rintro ⟨i, -, hi⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hi
    omega
  rw [Finset.card_insert_of_notMem hnot, Finset.card_biUnion]
  · simp_rw [diamond_card, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    exact diamond_disjoint hij

lemma not_proper_3 {p : Nat} (hp : 0 < p) {E : Finset (Nat × Nat)}
    (hE : ∀ a b, (a, b) ∈ E ↔ isEdge p a b) :
    ¬ properGraph p E Finset.univ 3 := by
  rintro ⟨f, hf⟩
  have htip : ∀ k (hk : k ≤ p), f ⟨0, by omega⟩ = f ⟨3 * k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' : k < p := by omega
      have h01 : f ⟨3*k, by omega⟩ ≠ f ⟨3*k+1, by omega⟩ :=
        hf _ (Finset.mem_univ _) _ (Finset.mem_univ _)
          ((hE _ _).2 (Or.inr ⟨k, hk', Or.inl ⟨rfl, rfl⟩⟩))
      have h02 : f ⟨3*k, by omega⟩ ≠ f ⟨3*k+2, by omega⟩ :=
        hf _ (Finset.mem_univ _) _ (Finset.mem_univ _)
          ((hE _ _).2 (Or.inr ⟨k, hk', Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))
      have h12 : f ⟨3*k+1, by omega⟩ ≠ f ⟨3*k+2, by omega⟩ :=
        hf _ (Finset.mem_univ _) _ (Finset.mem_univ _)
          ((hE _ _).2 (Or.inr ⟨k, hk', Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩))
      have h13 : f ⟨3*k+1, by omega⟩ ≠ f ⟨3*k+3, by omega⟩ :=
        hf _ (Finset.mem_univ _) _ (Finset.mem_univ _)
          ((hE _ _).2 (Or.inr ⟨k, hk', Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩))
      have h23 : f ⟨3*k+2, by omega⟩ ≠ f ⟨3*k+3, by omega⟩ :=
        hf _ (Finset.mem_univ _) _ (Finset.mem_univ _)
          ((hE _ _).2 (Or.inr ⟨k, hk', Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩))
      have heq : f ⟨3*k, by omega⟩ = f ⟨3*k+3, by omega⟩ :=
        fin3_diamond _ _ _ _ h01 h02 h12 h13 h23
      have h3 : (⟨3 * k + 3, by omega⟩ : Fin (3 * p + 1)) = ⟨3 * (k + 1), by omega⟩ := by
        ext; dsimp; omega
      exact (ih (by omega)).trans (heq.trans (congrArg f h3))
  have h0p := htip p (le_refl p)
  have hclose : f ⟨0, by omega⟩ ≠ f ⟨3 * p, by omega⟩ :=
    hf _ (Finset.mem_univ _) _ (Finset.mem_univ _) ((hE _ _).2 (Or.inl ⟨rfl, rfl⟩))
  exact hclose h0p

def shiftColor (p k : Nat) (c1 c2 : Fin 3) (v : Fin (3 * p + 1)) : Fin 3 :=
  if v.val ≤ 3 * k then ⟨v.val % 3, by omega⟩
  else if v.val = 3 * k + 1 then c1
  else if v.val = 3 * k + 2 then c2
  else ⟨(v.val + 1) % 3, by omega⟩

lemma proper_ssub_3_of_diamond {p : Nat} {E S : Finset (Nat × Nat)}
    (hE : ∀ a b, (a, b) ∈ E ↔ isEdge p a b) (hSE : S ⊆ E)
    {k : Nat} (hk : k < p) (c1 c2 : Fin 3)
    (h01 : (3*k, 3*k+1) ∈ S → (0 : Nat) ≠ c1.val)
    (h02 : (3*k, 3*k+2) ∈ S → (0 : Nat) ≠ c2.val)
    (h12 : (3*k+1, 3*k+2) ∈ S → c1.val ≠ c2.val)
    (h13 : (3*k+1, 3*k+3) ∈ S → c1.val ≠ (1 : Nat))
    (h23 : (3*k+2, 3*k+3) ∈ S → c2.val ≠ (1 : Nat)) :
    properGraph p S Finset.univ 3 := by
  refine ⟨shiftColor p k c1 c2, fun x _ y _ hxy => ?_⟩
  have hmemE : isEdge p x.val y.val := (hE x.val y.val).1 (hSE hxy)
  rcases hmemE with ⟨hx0, hy3p⟩ | ⟨i, hi, hdia⟩
  · intro heq
    have hv := congrArg Fin.val heq
    simp only [shiftColor, hx0, hy3p] at hv
    have hle : 0 ≤ 3 * k := Nat.zero_le _
    have hgt1 : ¬ (3 * p ≤ 3 * k) := by omega
    have hgt2 : 3 * p ≠ 3 * k + 1 := by omega
    have hgt3 : 3 * p ≠ 3 * k + 2 := by omega
    simp only [hle, ↓reduceIte, hgt1, hgt2, hgt3] at hv
    omega
  · by_cases hik : i < k
    · intro heq
      have hv := congrArg Fin.val heq
      have h1 : x.val ≤ 3 * k := by rcases hdia with h | h | h | h | h <;> omega
      have h2 : y.val ≤ 3 * k := by rcases hdia with h | h | h | h | h <;> omega
      simp only [shiftColor, h1, h2, ↓reduceIte] at hv
      rcases hdia with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> omega
    · by_cases hki : k < i
      · intro heq
        have hv := congrArg Fin.val heq
        have hxgt : ¬ (x.val ≤ 3 * k) ∧ x.val ≠ 3 * k + 1 ∧ x.val ≠ 3 * k + 2 := by
          rcases hdia with h | h | h | h | h <;> omega
        have hygt : ¬ (y.val ≤ 3 * k) ∧ y.val ≠ 3 * k + 1 ∧ y.val ≠ 3 * k + 2 := by
          rcases hdia with h | h | h | h | h <;> omega
        simp only [shiftColor, hxgt.1, hxgt.2.1, hxgt.2.2, hygt.1, hygt.2.1, hygt.2.2, ↓reduceIte] at hv
        rcases hdia with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> omega
      · have hik_eq : i = k := by omega
        subst hik_eq
        intro heq
        have hv := congrArg Fin.val heq
        rcases hdia with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have hxy' : (3*i, 3*i+1) ∈ S := by simpa [hx, hy] using hxy
          have hne := h01 hxy'
          simp only [shiftColor, hx, hy] at hv
          have ha : 3 * i ≤ 3 * i := le_refl _
          have hb1 : ¬ (3 * i + 1 ≤ 3 * i) := by omega
          simp only [ha, hb1, ↓reduceIte] at hv
          omega
        · have hxy' : (3*i, 3*i+2) ∈ S := by simpa [hx, hy] using hxy
          have hne := h02 hxy'
          simp only [shiftColor, hx, hy] at hv
          have ha : 3 * i ≤ 3 * i := le_refl _
          have hb1 : ¬ (3 * i + 2 ≤ 3 * i) := by omega
          have hb2 : 3 * i + 2 ≠ 3 * i + 1 := by omega
          simp only [ha, hb1, hb2, ↓reduceIte] at hv
          omega
        · have hxy' : (3*i+1, 3*i+2) ∈ S := by simpa [hx, hy] using hxy
          have hne := h12 hxy'
          simp only [shiftColor, hx, hy] at hv
          have ha1 : ¬ (3 * i + 1 ≤ 3 * i) := by omega
          have hb1 : ¬ (3 * i + 2 ≤ 3 * i) := by omega
          have hb2 : 3 * i + 2 ≠ 3 * i + 1 := by omega
          simp only [ha1, hb1, hb2, ↓reduceIte] at hv
          exact hne hv
        · have hxy' : (3*i+1, 3*i+3) ∈ S := by simpa [hx, hy] using hxy
          have hne := h13 hxy'
          simp only [shiftColor, hx, hy] at hv
          have ha1 : ¬ (3 * i + 1 ≤ 3 * i) := by omega
          have hb1 : ¬ (3 * i + 3 ≤ 3 * i) := by omega
          have hb2 : 3 * i + 3 ≠ 3 * i + 1 := by omega
          have hb3 : 3 * i + 3 ≠ 3 * i + 2 := by omega
          simp only [ha1, hb1, hb2, hb3, ↓reduceIte] at hv
          omega
        · have hxy' : (3*i+2, 3*i+3) ∈ S := by simpa [hx, hy] using hxy
          have hne := h23 hxy'
          simp only [shiftColor, hx, hy] at hv
          have ha1 : ¬ (3 * i + 2 ≤ 3 * i) := by omega
          have ha2 : 3 * i + 2 ≠ 3 * i + 1 := by omega
          have hb1 : ¬ (3 * i + 3 ≤ 3 * i) := by omega
          have hb2 : 3 * i + 3 ≠ 3 * i + 1 := by omega
          have hb3 : 3 * i + 3 ≠ 3 * i + 2 := by omega
          simp only [ha1, ha2, hb1, hb2, hb3, ↓reduceIte] at hv
          omega

lemma proper_ssub_3 {p : Nat} {E S : Finset (Nat × Nat)}
    (hE : ∀ a b, (a, b) ∈ E ↔ isEdge p a b) (hSE : S ⊆ E) (hne : S ≠ E) :
    properGraph p S Finset.univ 3 := by
  have hss : S ⊂ E := ssubset_iff_subset_ne.2 ⟨hSE, hne⟩
  obtain ⟨⟨a, b⟩, heE, heS⟩ := Finset.exists_of_ssubset hss
  rcases (hE a b).1 heE with ⟨rfl, rfl⟩ | ⟨k, hk, hdia⟩
  · refine ⟨fun v => ⟨v.val % 3, by omega⟩, fun x _ y _ hxy => ?_⟩
    have hmemE : isEdge p x.val y.val := (hE x.val y.val).1 (hSE hxy)
    rcases hmemE with ⟨hx0, hy3p⟩ | ⟨i, _, hdia⟩
    · exfalso
      apply heS
      simpa [hx0, hy3p] using hxy
    · intro heq
      have hv := congrArg Fin.val heq
      simp only at hv
      rcases hdia with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> omega
  · rcases hdia with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact proper_ssub_3_of_diamond hE hSE hk 0 2
        (fun h => absurd h heS) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
    · exact proper_ssub_3_of_diamond hE hSE hk 2 0
        (fun _ => by decide) (fun h => absurd h heS) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
    · exact proper_ssub_3_of_diamond hE hSE hk 2 2
        (fun _ => by decide) (fun _ => by decide) (fun h => absurd h heS) (fun _ => by decide) (fun _ => by decide)
    · exact proper_ssub_3_of_diamond hE hSE hk 1 2
        (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun h => absurd h heS) (fun _ => by decide)
    · exact proper_ssub_3_of_diamond hE hSE hk 2 1
        (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun h => absurd h heS)

lemma mask_indep {p : Nat} {E : Finset (Nat × Nat)}
    (hE : ∀ a b, (a, b) ∈ E ↔ isEdge p a b)
    (w : Fin p → Bool) {M : Finset (Fin (3 * p + 1))}
    (hM : ∀ v, v ∈ M ↔ ∃ i : Fin p, v.val = 3 * i.val + cond (w i) 1 2) :
    ∀ x ∈ M, ∀ y ∈ M, (x.val, y.val) ∉ E := by
  intro x hx y hy hxy
  obtain ⟨ix, hix⟩ := (hM x).1 hx
  obtain ⟨iy, hiy⟩ := (hM y).1 hy
  have hixlt := ix.isLt
  have hiylt := iy.isLt
  rcases (hE x.val y.val).1 hxy with ⟨hx0, _⟩ | ⟨i, hi, hdia⟩
  · rcases bool_cases (w ix) with h1 | h1 <;> simp [h1] at hix <;> omega
  · rcases hdia with ⟨hx', hy'⟩ | ⟨hx', hy'⟩ | ⟨hx', hy'⟩ | ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · rcases bool_cases (w ix) with h1 | h1 <;> rcases bool_cases (w iy) with h2 | h2 <;> simp [h1, h2] at hix hiy <;> omega
    · rcases bool_cases (w ix) with h1 | h1 <;> rcases bool_cases (w iy) with h2 | h2 <;> simp [h1, h2] at hix hiy <;> omega
    · have hix_eq : ix.val = i := by
        rcases bool_cases (w ix) with h1 | h1 <;> simp [h1] at hix <;> omega
      have hiy_eq : iy.val = i := by
        rcases bool_cases (w iy) with h2 | h2 <;> simp [h2] at hiy <;> omega
      have hix_fin : ix = ⟨i, hi⟩ := Fin.ext hix_eq
      have hiy_fin : iy = ⟨i, hi⟩ := Fin.ext hiy_eq
      rw [hix_fin] at hix
      rw [hiy_fin] at hiy
      rcases bool_cases (w ⟨i, hi⟩) with hw | hw <;> simp [hw] at hix hiy <;> omega
    · rcases bool_cases (w ix) with h1 | h1 <;> rcases bool_cases (w iy) with h2 | h2 <;> simp [h1, h2] at hix hiy <;> omega
    · rcases bool_cases (w ix) with h1 | h1 <;> rcases bool_cases (w iy) with h2 | h2 <;> simp [h1, h2] at hix hiy <;> omega

lemma mask_dom {p : Nat} (hp : 0 < p) {E : Finset (Nat × Nat)}
    (hE : ∀ a b, (a, b) ∈ E ↔ isEdge p a b)
    (w : Fin p → Bool) {M : Finset (Fin (3 * p + 1))}
    (hM : ∀ v, v ∈ M ↔ ∃ i : Fin p, v.val = 3 * i.val + cond (w i) 1 2) :
    ∀ v : Fin (3 * p + 1), v ∉ M → ∃ u ∈ M, (u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E := by
  intro v hv
  by_cases hvp : v.val = 3 * p
  · rcases bool_cases (w ⟨p - 1, by omega⟩) with hw | hw
    · refine ⟨⟨3 * (p - 1) + 1, by omega⟩, (hM _).2 ⟨⟨p - 1, by omega⟩, by simp [hw]⟩,
        Or.inl ((hE _ _).2 (Or.inr ⟨p - 1, by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))⟩))⟩
    · refine ⟨⟨3 * (p - 1) + 2, by omega⟩, (hM _).2 ⟨⟨p - 1, by omega⟩, by simp [hw]⟩,
        Or.inl ((hE _ _).2 (Or.inr ⟨p - 1, by omega, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩)))⟩))⟩
  · have hvlt : v.val < 3 * p := by omega
    have hilt : v.val / 3 < p := by omega
    have hmod : v.val % 3 = 0 ∨ v.val % 3 = 1 ∨ v.val % 3 = 2 := by omega
    rcases hmod with hm | hm | hm
    · rcases bool_cases (w ⟨v.val / 3, hilt⟩) with hw | hw
      · refine ⟨⟨3 * (v.val / 3) + 1, by omega⟩, (hM _).2 ⟨⟨v.val / 3, hilt⟩, by simp [hw]⟩,
          Or.inr ((hE _ _).2 (Or.inr ⟨v.val / 3, hilt, Or.inl ⟨by omega, rfl⟩⟩))⟩
      · refine ⟨⟨3 * (v.val / 3) + 2, by omega⟩, (hM _).2 ⟨⟨v.val / 3, hilt⟩, by simp [hw]⟩,
          Or.inr ((hE _ _).2 (Or.inr ⟨v.val / 3, hilt, Or.inr (Or.inl ⟨by omega, rfl⟩)⟩))⟩
    · have hwf : w ⟨v.val / 3, hilt⟩ = false := by
        rcases bool_cases (w ⟨v.val / 3, hilt⟩) with hwt | hwf
        · exfalso; exact hv ((hM v).2 ⟨⟨v.val / 3, hilt⟩, by simp [hwt]; omega⟩)
        · exact hwf
      refine ⟨⟨3 * (v.val / 3) + 2, by omega⟩, (hM _).2 ⟨⟨v.val / 3, hilt⟩, by simp [hwf]⟩,
        Or.inr ((hE _ _).2 (Or.inr ⟨v.val / 3, hilt, Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))⟩))⟩
    · have hwt : w ⟨v.val / 3, hilt⟩ = true := by
        rcases bool_cases (w ⟨v.val / 3, hilt⟩) with hwt | hwf
        · exact hwt
        · exfalso; exact hv ((hM v).2 ⟨⟨v.val / 3, hilt⟩, by simp [hwf]; omega⟩)
      refine ⟨⟨3 * (v.val / 3) + 1, by omega⟩, (hM _).2 ⟨⟨v.val / 3, hilt⟩, by simp [hwt]⟩,
        Or.inl ((hE _ _).2 (Or.inr ⟨v.val / 3, hilt, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩))⟩

lemma not_proper_rest_2 {p : Nat} (hp : 0 < p) {E : Finset (Nat × Nat)}
    (hE : ∀ a b, (a, b) ∈ E ↔ isEdge p a b)
    (w : Fin p → Bool) {R : Finset (Fin (3 * p + 1))}
    (hR : ∀ v, v ∈ R ↔ ¬ ∃ i : Fin p, v.val = 3 * i.val + cond (w i) 1 2) :
    ¬ properGraph p E R 2 := by
  rintro ⟨f, hf⟩
  have htipR : ∀ k (hk : k ≤ p), (⟨3 * k, by omega⟩ : Fin (3 * p + 1)) ∈ R := by
    intro k hk
    apply (hR _).2
    rintro ⟨i, hi⟩
    change 3 * k = 3 * i.val + cond (w i) 1 2 at hi
    rcases bool_cases (w i) with hw | hw <;> simp [hw] at hi <;> omega
  have htip : ∀ k (hk : k ≤ p), f ⟨0, by omega⟩ = f ⟨3 * k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' : k < p := by omega
      have h03 : f ⟨3 * k, by omega⟩ = f ⟨3 * k + 3, by omega⟩ := by
        rcases bool_cases (w ⟨k, hk'⟩) with hw | hw
        · let m : Fin (3 * p + 1) := ⟨3 * k + 2, by omega⟩
          have hmR : m ∈ R := by
            apply (hR _).2
            rintro ⟨j, hj⟩
            change 3 * k + 2 = 3 * j.val + cond (w j) 1 2 at hj
            have hjk : j.val = k := by
              rcases bool_cases (w j) with hwj | hwj <;> simp [hwj] at hj <;> omega
            have hjf : j = ⟨k, hk'⟩ := Fin.ext hjk
            rw [hjf] at hj
            simp [hw] at hj
          have h1 : f ⟨3 * k, by omega⟩ ≠ f m :=
            hf _ (htipR k (by omega)) _ hmR ((hE _ _).2 (Or.inr ⟨k, hk', Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))
          have h2 : f m ≠ f ⟨3 * k + 3, by omega⟩ :=
            hf _ hmR _ (htipR (k + 1) hk) ((hE _ _).2 (Or.inr ⟨k, hk', Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩))
          exact fin2_step _ _ _ h1 h2
        · let m : Fin (3 * p + 1) := ⟨3 * k + 1, by omega⟩
          have hmR : m ∈ R := by
            apply (hR _).2
            rintro ⟨j, hj⟩
            change 3 * k + 1 = 3 * j.val + cond (w j) 1 2 at hj
            have hjk : j.val = k := by
              rcases bool_cases (w j) with hwj | hwj <;> simp [hwj] at hj <;> omega
            have hjf : j = ⟨k, hk'⟩ := Fin.ext hjk
            rw [hjf] at hj
            simp [hw] at hj
          have h1 : f ⟨3 * k, by omega⟩ ≠ f m :=
            hf _ (htipR k (by omega)) _ hmR ((hE _ _).2 (Or.inr ⟨k, hk', Or.inl ⟨rfl, rfl⟩⟩))
          have h2 : f m ≠ f ⟨3 * k + 3, by omega⟩ :=
            hf _ hmR _ (htipR (k + 1) hk) ((hE _ _).2 (Or.inr ⟨k, hk', Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩))
          exact fin2_step _ _ _ h1 h2
      have h3 : (⟨3 * k + 3, by omega⟩ : Fin (3 * p + 1)) = ⟨3 * (k + 1), by omega⟩ := by
        ext; dsimp; omega
      exact (ih (by omega)).trans (h03.trans (congrArg f h3))
  have h0p := htip p (le_refl p)
  have hclose : f ⟨0, by omega⟩ ≠ f ⟨3 * p, by omega⟩ :=
    hf _ (htipR 0 (Nat.zero_le p)) _ (htipR p (le_refl p)) ((hE _ _).2 (Or.inl ⟨rfl, rfl⟩))
  exact hclose h0p

lemma idx_inj_rest {p : Nat} (w : Fin p → Bool) {R : Finset (Fin (3 * p + 1))}
    (hR : ∀ v, v ∈ R ↔ ¬ ∃ i : Fin p, v.val = 3 * i.val + cond (w i) 1 2)
    {x y : Fin (3 * p + 1)} (hx : x ∈ R) (hy : y ∈ R) (hxy : idx x.val = idx y.val) : x = y := by
  have hxlt := x.isLt
  have hylt := y.isLt
  dsimp [idx] at hxy
  split_ifs at hxy with h1 h2 h2
  · exact Fin.ext (by omega)
  · omega
  · omega
  · have hdiv : x.val / 3 = y.val / 3 := by omega
    have hxp : x.val < 3 * p := by omega
    let i : Fin p := ⟨x.val / 3, by omega⟩
    have hxm := (hR x).1 hx
    have hym := (hR y).1 hy
    have hx_not : x.val ≠ 3 * i.val + cond (w i) 1 2 := fun h => hxm ⟨i, h⟩
    have hy_not : y.val ≠ 3 * i.val + cond (w i) 1 2 := fun h => hym ⟨i, h⟩
    rcases bool_cases (w i) with hw | hw <;> simp [hw] at hx_not hy_not <;> exact Fin.ext (by dsimp [i] at *; omega)

lemma edge_rest_idx {p : Nat} {E : Finset (Nat × Nat)}
    (hE : ∀ a b, (a, b) ∈ E ↔ isEdge p a b)
    (w : Fin p → Bool) {R : Finset (Fin (3 * p + 1))}
    (hR : ∀ v, v ∈ R ↔ ¬ ∃ i : Fin p, v.val = 3 * i.val + cond (w i) 1 2)
    {x y : Fin (3 * p + 1)} (hx : x ∈ R) (hy : y ∈ R) (hxy : (x.val, y.val) ∈ E) :
    (x.val = 0 ∧ y.val = 3 * p) ∨ idx y.val = idx x.val + 1 := by
  rcases (hE x.val y.val).1 hxy with ⟨hx0, hy3p⟩ | ⟨i, hi, hdia⟩
  · exact Or.inl ⟨hx0, hy3p⟩
  · right
    rcases hdia with ⟨hx', hy'⟩ | ⟨hx', hy'⟩ | ⟨hx', hy'⟩ | ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · dsimp [idx]; simp [hx', hy']; omega
    · dsimp [idx]; simp [hx', hy']; omega
    · exfalso
      rcases bool_cases (w ⟨i, hi⟩) with hw | hw
      · exact (hR x).1 hx ⟨⟨i, hi⟩, by simp [hw, hx']⟩
      · exact (hR y).1 hy ⟨⟨i, hi⟩, by simp [hw, hy']⟩
    · dsimp [idx]; simp [hx', hy']; omega
    · dsimp [idx]; simp [hx', hy']; omega

lemma proper_rest_erase_2 {p : Nat} {E : Finset (Nat × Nat)}
    (hE : ∀ a b, (a, b) ∈ E ↔ isEdge p a b)
    (w : Fin p → Bool) {R R' : Finset (Fin (3 * p + 1))}
    (hR : ∀ v, v ∈ R ↔ ¬ ∃ i : Fin p, v.val = 3 * i.val + cond (w i) 1 2)
    {v : Fin (3 * p + 1)} (hv : v ∈ R)
    (hR' : ∀ u, u ∈ R' ↔ u ≠ v ∧ u ∈ R) :
    properGraph p E R' 2 := by
  by_cases hv_end : idx v.val = 0 ∨ idx v.val = 2 * p
  · refine ⟨fun u => ⟨idx u.val % 2, by omega⟩, fun x hx y hy hxy => ?_⟩
    have hxR : x ∈ R := ((hR' x).1 hx).2
    have hyR : y ∈ R := ((hR' y).1 hy).2
    have hxv : x ≠ v := ((hR' x).1 hx).1
    have hyv : y ≠ v := ((hR' y).1 hy).1
    rcases edge_rest_idx hE w hR hxR hyR hxy with ⟨hx0, hy3p⟩ | hstep
    · exfalso
      rcases hv_end with h0 | h2p
      · apply hxv
        exact idx_inj_rest w hR hxR hv (by dsimp [idx]; simp [hx0]; exact h0.symm)
      · apply hyv
        exact idx_inj_rest w hR hyR hv (by dsimp [idx]; simp [hy3p]; exact h2p.symm)
    · intro heq
      have hval := congrArg Fin.val heq
      simp only at hval
      omega
  · have hvlt := v.isLt
    have hbound : 0 < idx v.val ∧ idx v.val < 2 * p := by
      dsimp [idx] at hv_end ⊢
      by_cases hmod : v.val % 3 = 0 <;> simp [hmod] at hv_end ⊢ <;> omega
    refine ⟨fun u => ⟨(if idx u.val < idx v.val then idx u.val else idx u.val + 1) % 2, by omega⟩,
      fun x hx y hy hxy => ?_⟩
    have hxR : x ∈ R := ((hR' x).1 hx).2
    have hyR : y ∈ R := ((hR' y).1 hy).2
    have hxv : idx x.val ≠ idx v.val := fun h => ((hR' x).1 hx).1 (idx_inj_rest w hR hxR hv h)
    have hyv : idx y.val ≠ idx v.val := fun h => ((hR' y).1 hy).1 (idx_inj_rest w hR hyR hv h)
    rcases edge_rest_idx hE w hR hxR hyR hxy with ⟨hx0, hy3p⟩ | hstep
    · intro heq
      have hval := congrArg Fin.val heq
      have hix0 : idx x.val = 0 := by dsimp [idx]; simp [hx0]
      have hiy2p : idx y.val = 2 * p := by dsimp [idx]; simp [hy3p]
      simp only [hix0, hiy2p] at hval
      split_ifs at hval <;> omega
    · intro heq
      have hval := congrArg Fin.val heq
      simp only at hval
      split_ifs at hval <;> omega

end PEqualNP.Outside.L_meta_61215

theorem PEqualNP.Outside.L_meta_61215 : (letI : ∀ q : Prop, Decidable q := Classical.propDecidable
∀ p : Nat, 0 < p →
  let V := Fin (3*p+1)
  let E : Finset (Nat × Nat) := insert (0,3*p) ((Finset.range p).biUnion (fun i =>
    {(3*i,3*i+1),(3*i,3*i+2),(3*i+1,3*i+2),(3*i+1,3*i+3),(3*i+2,3*i+3)}))
  let proper := fun (S : Finset (Nat × Nat)) (U : Finset V) (q : Nat) =>
    ∃ f : V → Fin q, ∀ x ∈ U, ∀ y ∈ U, (x.val,y.val) ∈ S → f x ≠ f y
  let mask := fun (w : Fin p → Bool) => Finset.univ.filter (fun v : V =>
    ∃ i : Fin p, v.val = 3*i.val + (if w i then 1 else 2))
  let rest := fun (w : Fin p → Bool) => Finset.univ \ mask w
  let forced := fun (I : Finset (Fin p)) (w : Fin p → Bool) =>
    (rest w).filter (fun v => v.val % 3 = 0 ∨ ∃ i ∈ I, v.val/3 = i.val)
  let needed := Finset.univ.image rest
  let covers := fun (D : Finset (Finset V)) =>
    (∀ C ∈ D, ¬ proper E C 2) ∧ ∀ w, ∃ C ∈ D, C ⊆ rest w
  E.card = 5*p+1 ∧ (∀ S ⊆ E, proper S Finset.univ 3 ↔ S ≠ E) ∧
  Function.Injective mask ∧
  (∀ w, (∀ x ∈ mask w, ∀ y ∈ mask w, (x.val,y.val) ∉ E) ∧
    (∀ v : V, v ∉ mask w → ∃ u ∈ mask w, (u.val,v.val) ∈ E ∨ (v.val,u.val) ∈ E) ∧
    (rest w).card = 2*p+1 ∧ ¬ proper E (rest w) 2 ∧
    ∀ v ∈ rest w, proper E ((rest w).erase v) 2) ∧
  (∀ w I, proper E (forced I w) 2 ↔ I ≠ Finset.univ) ∧
  covers needed ∧ needed.card = 2^p ∧ (∀ D, covers D → needed ⊆ D)) := by
  intro p hp V E proper mask rest forced needed covers
  have hE_eq : E = insert (0, 3 * p) ((Finset.range p).biUnion (fun i =>
      ({(3*i, 3*i+1), (3*i, 3*i+2), (3*i+1, 3*i+2), (3*i+1, 3*i+3), (3*i+2, 3*i+3)} : Finset (Nat × Nat)))) := by
    ext ⟨a, b⟩
    dsimp only [E]
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range, Finset.mem_singleton, Prod.mk.injEq]
  have hE_mem : ∀ a b, (a, b) ∈ E ↔ PEqualNP.Outside.L_meta_61215.isEdge p a b := by
    intro a b
    dsimp only [E]
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range, Finset.mem_singleton,
      Prod.mk.injEq, PEqualNP.Outside.L_meta_61215.isEdge]
  have hmask_mem : ∀ w v, v ∈ mask w ↔ ∃ i : Fin p, v.val = 3 * i.val + cond (w i) 1 2 := by
    intro w v
    dsimp only [mask]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      rcases PEqualNP.Outside.L_meta_61215.bool_cases (w i) with hb | hb <;> simp [hb] at hi ⊢ <;> omega
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      rcases PEqualNP.Outside.L_meta_61215.bool_cases (w i) with hb | hb <;> simp [hb] at hi ⊢ <;> omega
  have hrest_mem : ∀ w v, v ∈ rest w ↔ ¬ ∃ i : Fin p, v.val = 3 * i.val + cond (w i) 1 2 := by
    intro w v
    dsimp only [rest]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hmask_mem]
  have h_rest_not2 : ∀ w, ¬ proper E (rest w) 2 := by
    intro w
    exact PEqualNP.Outside.L_meta_61215.not_proper_rest_2 hp hE_mem w (hrest_mem w)
  have h_mask_inj : Function.Injective mask := by
    intro w1 w2 hw
    funext i
    have hilt := i.isLt
    have hm1 : 3 * i.val + cond (w1 i) 1 2 < 3 * p + 1 := by
      rcases PEqualNP.Outside.L_meta_61215.bool_cases (w1 i) with hb | hb
      · simp [hb]
      · simp [hb]; omega
    let v : V := ⟨3 * i.val + cond (w1 i) 1 2, hm1⟩
    have hv1 : v ∈ mask w1 := (hmask_mem w1 v).2 ⟨i, rfl⟩
    rw [hw] at hv1
    obtain ⟨j, hj⟩ := (hmask_mem w2 v).1 hv1
    have hjlt := j.isLt
    have hij : i.val = j.val := by
      dsimp [v] at hj
      rcases PEqualNP.Outside.L_meta_61215.bool_cases (w1 i) with h1 | h1 <;>
        rcases PEqualNP.Outside.L_meta_61215.bool_cases (w2 j) with h2 | h2 <;>
        simp [h1, h2] at hj <;> omega
    have hij_fin : i = j := Fin.ext hij
    rw [← hij_fin] at hj
    dsimp [v] at hj
    rcases PEqualNP.Outside.L_meta_61215.bool_cases (w1 i) with h1 | h1 <;>
      rcases PEqualNP.Outside.L_meta_61215.bool_cases (w2 i) with h2 | h2 <;>
      simp [h1, h2] at hj ⊢
  have h_rest_inj : Function.Injective rest := by
    intro w1 w2 hw
    apply h_mask_inj
    ext v
    have h1 := congrArg (fun S => v ∈ S) hw
    simp only [hrest_mem] at h1
    simp only [hmask_mem]
    tauto
  have hneeded_mem : ∀ C, C ∈ needed ↔ ∃ w : Fin p → Bool, C = rest w := by
    intro C
    dsimp only [needed]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨w, hw⟩ => ⟨w, hw.symm⟩, fun ⟨w, hw⟩ => ⟨w, hw.symm⟩⟩
  refine ⟨?_, ?_, h_mask_inj, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hE_eq]
    exact PEqualNP.Outside.L_meta_61215.edgeSet_card
  · intro S hSE
    constructor
    · intro hS hEq
      subst hEq
      exact PEqualNP.Outside.L_meta_61215.not_proper_3 hp hE_mem hS
    · intro hne
      exact PEqualNP.Outside.L_meta_61215.proper_ssub_3 hE_mem hSE hne
  · intro w
    refine ⟨?_, ?_, ?_, h_rest_not2 w, ?_⟩
    · exact PEqualNP.Outside.L_meta_61215.mask_indep hE_mem w (hmask_mem w)
    · exact PEqualNP.Outside.L_meta_61215.mask_dom hp hE_mem w (hmask_mem w)
    · have hg_lt : ∀ i : Fin p, 3 * i.val + cond (w i) 1 2 < 3 * p + 1 := by
        intro i; have := i.isLt
        rcases PEqualNP.Outside.L_meta_61215.bool_cases (w i) with hb | hb
        · simp [hb]
        · simp [hb]; omega
      let g : Fin p → V := fun i => ⟨3 * i.val + cond (w i) 1 2, hg_lt i⟩
      have hg_inj : Function.Injective g := by
        intro a b hab
        have hval := congrArg Fin.val hab
        dsimp [g] at hval
        exact Fin.ext (by
          rcases PEqualNP.Outside.L_meta_61215.bool_cases (w a) with ha | ha <;>
            rcases PEqualNP.Outside.L_meta_61215.bool_cases (w b) with hb | hb <;>
            simp [ha, hb] at hval <;> omega)
      have hmask_eq : mask w = Finset.univ.image g := by
        ext v
        simp only [hmask_mem w v, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨i, Fin.ext hi.symm⟩
        · rintro ⟨i, rfl⟩
          exact ⟨i, rfl⟩
      have hmask_card : (mask w).card = p := by
        rw [hmask_eq, Finset.card_image_of_injective Finset.univ hg_inj, Finset.card_univ, Fintype.card_fin]
      have hrest_eq : rest w = (Finset.univ : Finset V) \ mask w := by
        ext v
        simp only [hrest_mem w v, Finset.mem_sdiff, Finset.mem_univ, true_and, hmask_mem w v]
      rw [hrest_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hmask_card]
      omega
    · intro v hv
      exact PEqualNP.Outside.L_meta_61215.proper_rest_erase_2 hE_mem w (hrest_mem w) hv
        (fun u => by simp only [Finset.mem_erase])
  · intro w I
    constructor
    · intro hprop hI
      apply h_rest_not2 w
      have hfeq : forced I w = rest w := by
        ext v
        simp only [forced, Finset.mem_filter, and_iff_left_iff_imp]
        intro hv
        by_cases hmod : v.val % 3 = 0
        · exact Or.inl hmod
        · right
          have hvlt : v.val < 3 * p := by have := v.isLt; omega
          refine ⟨⟨v.val / 3, by omega⟩, ?_, rfl⟩
          rw [hI]
          exact Finset.mem_univ _
      rw [← hfeq]
      exact hprop
    · intro hne
      obtain ⟨i0, hi0⟩ : ∃ i0 : Fin p, i0 ∉ I := by
        by_contra h
        push Not at h
        exact hne (Finset.eq_univ_iff_forall.2 h)
      have hi0lt := i0.isLt
      have hm0lt : 3 * i0.val + cond (w i0) 2 1 < 3 * p + 1 := by
        rcases PEqualNP.Outside.L_meta_61215.bool_cases (w i0) with hb | hb
        · simp [hb]; omega
        · simp [hb]
      let m0 : V := ⟨3 * i0.val + cond (w i0) 2 1, hm0lt⟩
      have hm0R : m0 ∈ rest w := by
        apply (hrest_mem w m0).2
        rintro ⟨j, hj⟩
        dsimp [m0] at hj
        have hji : j.val = i0.val := by
          rcases PEqualNP.Outside.L_meta_61215.bool_cases (w i0) with h1 | h1 <;>
            rcases PEqualNP.Outside.L_meta_61215.bool_cases (w j) with h2 | h2 <;>
            simp [h1, h2] at hj <;> omega
        have hjf : j = i0 := Fin.ext hji
        rw [hjf] at hj
        rcases PEqualNP.Outside.L_meta_61215.bool_cases (w i0) with h1 | h1 <;> simp [h1] at hj
      refine PEqualNP.Outside.L_meta_61215.properGraph_mono (U₂ := {u ∈ rest w | u ≠ m0}) ?_
        (PEqualNP.Outside.L_meta_61215.proper_rest_erase_2 hE_mem w (hrest_mem w) hm0R
          (fun u => ⟨fun h => ⟨(Finset.mem_filter.1 h).2, (Finset.mem_filter.1 h).1⟩,
            fun h => Finset.mem_filter.2 ⟨h.2, h.1⟩⟩))
      intro v hv
      simp only [forced, Finset.mem_filter] at hv ⊢
      refine ⟨hv.1, ?_⟩
      intro hvm
      subst hvm
      rcases hv.2 with hm0_mod | ⟨j, hjI, hjdiv⟩
      · dsimp [m0] at hm0_mod
        rcases PEqualNP.Outside.L_meta_61215.bool_cases (w i0) with h1 | h1 <;> simp [h1] at hm0_mod
      · have hj_eq : j.val = i0.val := by
          dsimp [m0] at hjdiv
          rcases PEqualNP.Outside.L_meta_61215.bool_cases (w i0) with h1 | h1 <;> simp [h1] at hjdiv <;> omega
        have hjf : j = i0 := Fin.ext hj_eq
        rw [hjf] at hjI
        exact hi0 hjI
  · refine ⟨?_, ?_⟩
    · intro C hC
      rw [hneeded_mem] at hC
      rcases hC with ⟨w, rfl⟩
      exact h_rest_not2 w
    · intro w
      exact ⟨rest w, (hneeded_mem (rest w)).2 ⟨w, rfl⟩, Finset.Subset.refl _⟩
  · have hneeded_eq : needed = Finset.univ.image rest := by
      ext C
      rw [hneeded_mem]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨w, hw⟩ => ⟨w, hw.symm⟩, fun ⟨w, hw⟩ => ⟨w, hw.symm⟩⟩
    rw [hneeded_eq, Finset.card_image_of_injective Finset.univ h_rest_inj, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  · intro D hD C hC
    rw [hneeded_mem] at hC
    rcases hC with ⟨w, rfl⟩
    obtain ⟨C', hC'D, hC'sub⟩ := hD.2 w
    have hC'eq : C' = rest w := by
      by_contra hne
      have hss : C' ⊂ rest w := ssubset_iff_subset_ne.2 ⟨hC'sub, hne⟩
      obtain ⟨v, hvR, hvC'⟩ := Finset.exists_of_ssubset hss
      have hsub : C' ⊆ {u ∈ rest w | u ≠ v} := fun u hu =>
        Finset.mem_filter.2 ⟨hC'sub hu, fun huv => hvC' (huv ▸ hu)⟩
      exact hD.1 C' hC'D (PEqualNP.Outside.L_meta_61215.properGraph_mono hsub
        (PEqualNP.Outside.L_meta_61215.proper_rest_erase_2 hE_mem w (hrest_mem w) hvR
          (fun u => ⟨fun h => ⟨(Finset.mem_filter.1 h).2, (Finset.mem_filter.1 h).1⟩,
            fun h => Finset.mem_filter.2 ⟨h.2, h.1⟩⟩)))
    rwa [← hC'eq]
