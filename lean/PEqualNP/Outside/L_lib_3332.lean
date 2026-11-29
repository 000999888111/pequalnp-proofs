import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3332

def Fits {k r : ℕ} (E : Fin k → Fin r → Prop) (x : Fin k → Fin 3) (y : Fin r → Fin 3) : Prop :=
  ∀ i j, E i j → x i ≠ y j

def Closed {k : ℕ} (R : Finset (Fin k → Fin 3)) : Prop :=
  ∀ x ∈ R, ∀ p : Equiv.Perm (Fin 3), (fun i => p (x i)) ∈ R

def Faith {k r : ℕ} (E : Fin k → Fin r → Prop) : Prop :=
  ∀ R S : Finset (Fin k → Fin 3), Closed R → Closed S →
    (∀ y, (∃ x ∈ R, Fits E x y) ↔ (∃ x ∈ S, Fits E x y)) → R = S

def C1 {k r : ℕ} (E : Fin k → Fin r → Prop) : Prop :=
  ∀ j a b c, E a j → E b j → E c j → a = b ∨ a = c ∨ b = c

def C2 {k r : ℕ} (E : Fin k → Fin r → Prop) : Prop :=
  ∀ i, ∃ j1 j2, E i j1 ∧ E i j2 ∧ j1 ≠ j2

def C3 {k r : ℕ} (E : Fin k → Fin r → Prop) : Prop :=
  ∀ i, ∃ j, E i j ∧ ∀ u, E u j → u = i

theorem f3_rainbow0 : ∀ a b c d : Fin 3, a = b ∨ a = c ∨ b = c ∨ a = d ∨ b = d ∨ c = d := by
  decide

theorem f3_rainbow (a b c d : Fin 3) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) (h4 : a ≠ d)
    (h5 : b ≠ d) (h6 : c ≠ d) : False := by
  rcases f3_rainbow0 a b c d with h | h | h | h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h
  · exact h5 h
  · exact h6 h

theorem f3_avoid : ∀ a b : Fin 3, ∃ c, c ≠ a ∧ c ≠ b := by
  decide

theorem f3_pin : ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by
  decide

theorem other {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : ∃ u : Fin k, u ≠ i := by
  by_cases h : i.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
  · exact ⟨⟨0, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem not_c1 {k r : ℕ} (E : Fin k → Fin r → Prop) (h : ¬ C1 E) : ¬ Faith E := by
  classical
  intro hF
  simp only [C1, not_forall, not_or] at h
  obtain ⟨j, a, b, c, ha, hb, hc, hab, hac, hbc⟩ := h
  let R : Finset (Fin k → Fin 3) :=
    Finset.univ.filter (fun x => x a ≠ x b ∧ x a ≠ x c ∧ x b ≠ x c)
  have hR : Closed R := by
    intro x hx p
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨p.injective.ne hx.1, p.injective.ne hx.2.1, p.injective.ne hx.2.2⟩
  have h0 : Closed (∅ : Finset (Fin k → Fin 3)) := by
    intro x hx; simp at hx
  have key := hF R ∅ hR h0 (by
    intro y
    simp only [Finset.notMem_empty, false_and, exists_false, iff_false]
    rintro ⟨x, hx, hfit⟩
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact f3_rainbow _ _ _ _ hx.1 hx.2.1 hx.2.2 (hfit a j ha) (hfit b j hb) (hfit c j hc))
  let x0 : Fin k → Fin 3 := fun u => if u = a then 0 else if u = b then 1 else 2
  have hx0 : x0 ∈ R := by
    simp [R, x0, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
  rw [key] at hx0
  simp at hx0

theorem not_c2 {k r : ℕ} (hk : 2 ≤ k) (E : Fin k → Fin r → Prop) (h : ¬ C2 E) :
    ¬ Faith E := by
  classical
  intro hF
  simp only [C2, not_forall, not_exists, not_and, not_not] at h
  obtain ⟨i, hi⟩ := h
  obtain ⟨u, hu⟩ := other hk i
  let R : Finset (Fin k → Fin 3) :=
    Finset.univ.filter (fun x => ∀ v w, v ≠ i → w ≠ i → x v = x w)
  let S : Finset (Fin k → Fin 3) :=
    Finset.univ.filter (fun x => (∀ v w, v ≠ i → w ≠ i → x v = x w) ∧ x i ≠ x u)
  have hR : Closed R := by
    intro x hx p
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro v w hv hw
    rw [hx v w hv hw]
  have hS : Closed S := by
    intro x hx p
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨fun v w hv hw => ?_, p.injective.ne hx.2⟩
    rw [hx.1 v w hv hw]
  have key := hF R S hR hS (by
    intro y
    constructor
    · rintro ⟨x, hx, hfit⟩
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      by_cases hxi : x i = x u
      · obtain ⟨d, hdc, hdy⟩ : ∃ d : Fin 3, d ≠ x u ∧ ∀ j, E i j → d ≠ y j := by
          by_cases hj : ∃ j0, E i j0
          · obtain ⟨j0, hj0⟩ := hj
            obtain ⟨d, h1, h2⟩ := f3_avoid (x u) (y j0)
            refine ⟨d, h1, fun j hj => ?_⟩
            rw [hi j j0 hj hj0]; exact h2
          · obtain ⟨d, h1, _⟩ := f3_avoid (x u) (x u)
            exact ⟨d, h1, fun j hjj => absurd ⟨j, hjj⟩ hj⟩
        refine ⟨Function.update x i d, ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun v w hv hw => ?_, ?_⟩
          · rw [Function.update_of_ne hv, Function.update_of_ne hw]; exact hx v w hv hw
          · rw [Function.update_self, Function.update_of_ne hu]; exact hdc
        · intro v j hvj
          by_cases hv : v = i
          · subst hv; rw [Function.update_self]; exact hdy j hvj
          · rw [Function.update_of_ne hv]; exact hfit v j hvj
      · refine ⟨x, ?_, hfit⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hx, hxi⟩
    · rintro ⟨x, hx, hfit⟩
      refine ⟨x, ?_, hfit⟩
      simp only [R, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.1)
  have h0 : (fun _ => (0 : Fin 3)) ∈ R := by
    simp [R]
  rw [key] at h0
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h0
  exact h0.2 rfl

theorem not_c3 {k r : ℕ} (hk : 2 ≤ k) (E : Fin k → Fin r → Prop) (h : ¬ C3 E) :
    ¬ Faith E := by
  classical
  intro hF
  simp only [C3, not_forall, not_exists, not_and] at h
  obtain ⟨i, hi⟩ := h
  obtain ⟨u, hu⟩ := other hk i
  let R : Finset (Fin k → Fin 3) :=
    Finset.univ.filter (fun x => ∀ v w, v ≠ i → w ≠ i → x v = x w)
  let S : Finset (Fin k → Fin 3) :=
    Finset.univ.filter (fun x => ∀ v w, x v = x w)
  have hR : Closed R := by
    intro x hx p
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro v w hv hw
    rw [hx v w hv hw]
  have hS : Closed S := by
    intro x hx p
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro v w
    rw [hx v w]
  have key := hF R S hR hS (by
    intro y
    constructor
    · rintro ⟨x, hx, hfit⟩
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨fun _ => x u, ?_, ?_⟩
      · simp [S]
      · intro v j hvj
        by_cases hv : v = i
        · subst hv
          obtain ⟨w, hw, hwi⟩ := hi j hvj
          rw [← hx w u hwi hu]
          exact hfit w j hw
        · rw [← hx v u hv hu]
          exact hfit v j hvj
    · rintro ⟨x, hx, hfit⟩
      refine ⟨x, ?_, hfit⟩
      simp only [R, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro v w _ _; exact hx v w)
  have h0 : (fun v => if v = i then (1 : Fin 3) else 0) ∈ R := by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    intro v w hv hw
    simp only [if_neg hv, if_neg hw]
  rw [key] at h0
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h0
  have := h0 i u
  simp only [if_pos rfl, if_neg hu] at this
  exact absurd this (by decide)

theorem sep {k r : ℕ} (E : Fin k → Fin r → Prop) (h1 : C1 E) (h2 : C2 E) (h3 : C3 E)
    (x : Fin k → Fin 3) : ∃ y, Fits E x y ∧ ∀ x', Fits E x' y → x' = x := by
  classical
  choose p hp using h3
  have pinj : ∀ a b, p a = p b → a = b := by
    intro a b e
    exact (hp b).2 a (e ▸ (hp a).1)
  have hq0 : ∀ i, ∃ j, E i j ∧ ∀ i', p i' ≠ j := by
    intro i
    obtain ⟨j1, j2, e1, e2, ne⟩ := h2 i
    have hj : ∀ j, E i j → j ≠ p i → ∀ i', p i' ≠ j := by
      intro j hj hne i' e
      apply hne
      rw [← e, (hp i').2 i (e ▸ hj)]
    by_cases hj1 : j1 = p i
    · refine ⟨j2, e2, hj j2 e2 ?_⟩
      rw [← hj1]; exact Ne.symm ne
    · exact ⟨j1, e1, hj j1 e1 hj1⟩
  choose q hq using hq0
  have hb0 : ∀ j, ∃ c : Fin 3, ∀ u, E u j → x u ≠ c := by
    intro j
    by_contra hc
    simp only [not_exists, not_forall, not_not] at hc
    choose g hg1 hg2 using hc
    rcases h1 j (g 0) (g 1) (g 2) (hg1 0) (hg1 1) (hg1 2) with e | e | e
    · have := hg2 0; rw [e, hg2 1] at this; exact absurd this (by decide)
    · have := hg2 0; rw [e, hg2 2] at this; exact absurd this (by decide)
    · have := hg2 1; rw [e, hg2 2] at this; exact absurd this (by decide)
  choose b hb using hb0
  choose t ht using f3_avoid
  obtain ⟨y, hy1, hy2⟩ : ∃ y : Fin r → Fin 3,
      (∀ i, y (p i) = t (x i) (b (q i))) ∧ (∀ j, (∀ i, p i ≠ j) → y j = b j) := by
    refine ⟨fun j => if h : ∃ i, p i = j then t (x h.choose) (b (q h.choose)) else b j,
      fun i => ?_, fun j hj => ?_⟩
    · have h : ∃ i', p i' = p i := ⟨i, rfl⟩
      have e : h.choose = i := pinj _ _ h.choose_spec
      simp only [dif_pos h, e]
    · have h : ¬ ∃ i, p i = j := fun ⟨i, hi⟩ => hj i hi
      simp only [dif_neg h]
  refine ⟨y, ?_, ?_⟩
  · intro v j hvj
    by_cases hj : ∃ i, p i = j
    · obtain ⟨i, rfl⟩ := hj
      have : v = i := (hp i).2 v hvj
      subst this
      rw [hy1]
      exact Ne.symm (ht _ _).1
    · rw [hy2 j (fun i hi => hj ⟨i, hi⟩)]
      exact hb j v hvj
  · intro x' hx'
    funext i
    have e1 := hx' i (p i) (hp i).1
    have e2 := hx' i (q i) (hq i).1
    rw [hy1] at e1
    rw [hy2 _ (hq i).2] at e2
    have e3 : x i ≠ b (q i) := hb (q i) i (hq i).1
    exact f3_pin (t (x i) (b (q i))) (b (q i)) (x' i) (x i) (ht _ _).2 e1 e2
      (Ne.symm (ht _ _).1) e3

theorem part1 {k r : ℕ} (hk : 2 ≤ k) (E : Fin k → Fin r → Prop) :
    Faith E ↔ C1 E ∧ C2 E ∧ C3 E := by
  constructor
  · intro hF
    refine ⟨?_, ?_, ?_⟩
    · by_contra h; exact not_c1 E h hF
    · by_contra h; exact not_c2 hk E h hF
    · by_contra h; exact not_c3 hk E h hF
  · rintro ⟨h1, h2, h3⟩ R S _ _ hRS
    ext x
    obtain ⟨y, hy, hu⟩ := sep E h1 h2 h3 x
    constructor
    · intro hx
      obtain ⟨x', hx', hf⟩ := (hRS y).1 ⟨x, hx, hy⟩
      rw [← hu x' hf]; exact hx'
    · intro hx
      obtain ⟨x', hx', hf⟩ := (hRS y).2 ⟨x, hx, hy⟩
      rw [← hu x' hf]; exact hx'

theorem lower {k r : ℕ} (E : Fin k → Fin r → Prop) (h1 : C1 E) (h2 : C2 E) (h3 : C3 E) :
    k + (k + 1) / 2 ≤ r := by
  classical
  choose p hp using h3
  have pinj : Function.Injective p := by
    intro a b e
    exact (hp b).2 a (e ▸ (hp a).1)
  have hq0 : ∀ i, ∃ j, E i j ∧ ∀ i', p i' ≠ j := by
    intro i
    obtain ⟨j1, j2, e1, e2, ne⟩ := h2 i
    have hj : ∀ j, E i j → j ≠ p i → ∀ i', p i' ≠ j := by
      intro j hj hne i' e
      apply hne
      rw [← e, (hp i').2 i (e ▸ hj)]
    by_cases hj1 : j1 = p i
    · refine ⟨j2, e2, hj j2 e2 ?_⟩
      rw [← hj1]; exact Ne.symm ne
    · exact ⟨j1, e1, hj j1 e1 hj1⟩
  choose q hq using hq0
  have hP : (Finset.univ.image p).card = k := by
    rw [Finset.card_image_of_injective _ pinj]; simp
  have hdisj : Disjoint (Finset.univ.image p) (Finset.univ.image q) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj hj'
    obtain ⟨i, rfl⟩ := hj
    obtain ⟨i', e⟩ := hj'
    exact (hq i').2 i e.symm
  have hU : (Finset.univ.image p).card + (Finset.univ.image q).card ≤ r := by
    rw [← Finset.card_union_of_disjoint hdisj]
    calc _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
      _ = r := by simp
  have hQ : (Finset.univ : Finset (Fin k)).card ≤ 2 * (Finset.univ.image q).card := by
    apply Finset.card_le_mul_card_image
    intro j _
    by_contra hc
    rw [not_le, Finset.two_lt_card_iff] at hc
    obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc'
    have ea := (hq a).1; have eb := (hq b).1; have ec := (hq c).1
    rw [ha] at ea; rw [hb] at eb; rw [hc'] at ec
    rcases h1 j a b c ea eb ec with e | e | e
    · exact hab e
    · exact hac e
    · exact hbc e
  simp only [Finset.card_univ, Fintype.card_fin] at hQ
  omega

theorem upper {k r : ℕ} (h : k + (k + 1) / 2 ≤ r) :
    ∃ E : Fin k → Fin r → Prop, C1 E ∧ C2 E ∧ C3 E := by
  refine ⟨fun i j => j.val = i.val ∨ j.val = k + i.val / 2, ?_, ?_, ?_⟩
  · intro j a b c ha hb hc
    have := a.isLt; have := b.isLt; have := c.isLt
    simp only [Fin.ext_iff]
    omega
  · intro i
    have := i.isLt
    refine ⟨⟨i.val, by omega⟩, ⟨k + i.val / 2, by omega⟩, Or.inl rfl, Or.inr rfl, ?_⟩
    intro e
    have := congrArg Fin.val e
    simp only at this
    omega
  · intro i
    have := i.isLt
    refine ⟨⟨i.val, by omega⟩, Or.inl rfl, ?_⟩
    intro u hu
    have := u.isLt
    simp only at hu
    apply Fin.ext
    omega

theorem part2 {k r : ℕ} (hk : 2 ≤ k) :
    (∃ E : Fin k → Fin r → Prop, Faith E) ↔ k + (k + 1) / 2 ≤ r := by
  constructor
  · rintro ⟨E, hE⟩
    obtain ⟨h1, h2, h3⟩ := (part1 hk E).1 hE
    exact lower E h1 h2 h3
  · intro h
    obtain ⟨E, hE⟩ := upper h
    exact ⟨E, (part1 hk E).2 hE⟩

theorem le2_iff {n : ℕ} (P : Fin n → Prop) {d : DecidablePred P} :
    (@Finset.filter _ P d Finset.univ).card ≤ 2 ↔
      ∀ a b c, P a → P b → P c → a = b ∨ a = c ∨ b = c := by
  rw [← not_lt, Finset.two_lt_card_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h a b c ha hb hc
    by_contra hn
    simp only [not_or] at hn
    exact h ⟨a, b, c, ha, hb, hc, hn.1, hn.2.1, hn.2.2⟩
  · rintro h ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
    rcases h a b c ha hb hc with e | e | e
    · exact hab e
    · exact hac e
    · exact hbc e

theorem ge2_iff {n : ℕ} (P : Fin n → Prop) {d : DecidablePred P} :
    2 ≤ (@Finset.filter _ P d Finset.univ).card ↔ ∃ a b, P a ∧ P b ∧ a ≠ b := by
  rw [show (2 ≤ (@Finset.filter _ P d Finset.univ).card) ↔
    1 < (@Finset.filter _ P d Finset.univ).card from Iff.rfl, Finset.one_lt_card_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem faith_bridge {k r : ℕ} (E : Fin k → Fin r → Prop)
    {F : Fintype (Finset (Fin k → Fin 3))}
    {dc : DecidablePred (fun R : Finset (Fin k → Fin 3) =>
      ∀ x ∈ R, ∀ p : Equiv.Perm (Fin 3), (fun i => p (x i)) ∈ R)}
    {dA : ∀ (R : Finset (Fin k → Fin 3)) (y : Fin r → Fin 3),
      Decidable (∃ x ∈ R, ∀ i j, E i j → x i ≠ y j)} :
    (∀ R ∈ @Finset.filter _ (fun R : Finset (Fin k → Fin 3) =>
        ∀ x ∈ R, ∀ p : Equiv.Perm (Fin 3), (fun i => p (x i)) ∈ R) dc (@Finset.univ _ F),
      ∀ S ∈ @Finset.filter _ (fun R : Finset (Fin k → Fin 3) =>
        ∀ x ∈ R, ∀ p : Equiv.Perm (Fin 3), (fun i => p (x i)) ∈ R) dc (@Finset.univ _ F),
      (fun y => @decide _ (dA R y)) = (fun y => @decide _ (dA S y)) → R = S) ↔ Faith E := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h R S hR hS hRS
    refine h R hR S hS ?_
    funext y
    exact (@decide_eq_decide _ _ (dA R y) (dA S y)).2 (hRS y)
  · intro h R hR S hS hRS
    refine h R S hR hS (fun y => ?_)
    exact (@decide_eq_decide _ _ (dA R y) (dA S y)).1 (congrFun hRS y)

end PEqualNP.Outside.L_lib_3332

theorem PEqualNP.Outside.L_lib_3332 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k r : Nat, 2 ≤ k →
  let W := Fin k → Fin 3
  let rels := (Finset.univ : Finset (Finset W)).filter (fun R =>
    ∀ x ∈ R, ∀ p : Equiv.Perm (Fin 3), (fun i => p (x i)) ∈ R)
  let faithful := fun (E : Fin k → Fin r → Prop) =>
    let ans := fun (R : Finset W) (y : Fin r → Fin 3) =>
      decide (∃ x ∈ R, ∀ i j, E i j → x i ≠ y j)
    ∀ R ∈ rels, ∀ S ∈ rels, ans R = ans S → R = S
  (∀ E : Fin k → Fin r → Prop, faithful E ↔
    (∀ j, ((Finset.univ : Finset (Fin k)).filter (fun i => E i j)).card ≤ 2) ∧
    (∀ i, 2 ≤ ((Finset.univ : Finset (Fin r)).filter (fun j => E i j)).card) ∧
    (∀ i, ∃ j, E i j ∧ ∀ u, E u j → u = i)) ∧
    ((∃ E : Fin k → Fin r → Prop, faithful E) ↔ k+(k+1)/2 ≤ r)) := by
  intro k r hk
  dsimp only
  simp only [PEqualNP.Outside.L_lib_3332.faith_bridge, PEqualNP.Outside.L_lib_3332.le2_iff,
    PEqualNP.Outside.L_lib_3332.ge2_iff]
  exact ⟨fun E => PEqualNP.Outside.L_lib_3332.part1 hk E, PEqualNP.Outside.L_lib_3332.part2 hk⟩
