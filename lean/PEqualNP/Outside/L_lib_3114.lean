import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3114_aux

open Classical

private lemma fin3_eq_of_ne_two :
    ∀ x y z w : Fin 3, z ≠ w → x ≠ z → x ≠ w → y ≠ z → y ≠ w → x = y := by
  decide

private lemma sq_le_two_mul_pow : ∀ k : ℕ, k * k ≤ 2 * 2 ^ k
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | k + 4 => by
    have ih := sq_le_two_mul_pow (k + 3)
    set m := k + 3
    have hm3 : 3 ≤ m := by omega
    have hmul : 3 * m ≤ m * m := Nat.mul_le_mul_right m hm3
    have h1 : (m + 1) * (m + 1) ≤ 2 * (m * m) := by
      have hexp : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
      omega
    calc
      (m + 1) * (m + 1) ≤ 2 * (m * m) := h1
      _ ≤ 2 * (2 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
      _ = 2 * 2 ^ (m + 1) := by ring

private lemma sixteen_one_add_le_pow : ∀ m : ℕ, 8 ≤ m → 16 * (1 + m) ≤ 2 ^ m := by
  intro m hm
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 8 := ⟨m - 8, by omega⟩
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hd8 : 8 ≤ d + 8 := by omega
    have ih' := ih hd8
    have hpow : 2 ^ (d + 1 + 8) = 2 * 2 ^ (d + 8) := by ring
    omega

private lemma cube_succ_le_two_cube {x : ℕ} (hx : 20 ≤ x) :
    64 * (x + 1) * (x + 1) * (x + 1) ≤ 2 * (64 * x * x * x) := by
  have hx2 : 20 * x ≤ x * x := Nat.mul_le_mul_right x hx
  have hx3 : 20 * (x * x) ≤ x * x * x := by
    have h1 := Nat.mul_le_mul_right x hx2
    simpa [Nat.mul_assoc] using h1
  have hstep : (x + 1) * (x + 1) * (x + 1) ≤ 2 * (x * x * x) := by
    have hexp : (x + 1) * (x + 1) * (x + 1) = x * x * x + 3 * (x * x) + 3 * x + 1 := by ring
    omega
  calc
    64 * (x + 1) * (x + 1) * (x + 1)
      = 64 * ((x + 1) * (x + 1) * (x + 1)) := by ring
    _ ≤ 64 * (2 * (x * x * x)) := Nat.mul_le_mul_left 64 hstep
    _ = 2 * (64 * x * x * x) := by ring

private lemma sixtyfour_cube_le_pow : ∀ h : ℕ, 20 ≤ h → 64 * h * h * h ≤ 2 ^ h
  | 0, hh => absurd hh (by decide)
  | x + 1, hh => by
    by_cases hx : 20 ≤ x
    · calc
        64 * (x + 1) * (x + 1) * (x + 1)
          ≤ 2 * (64 * x * x * x) := cube_succ_le_two_cube hx
        _ ≤ 2 * 2 ^ x := Nat.mul_le_mul_left 2 (sixtyfour_cube_le_pow x hx)
        _ = 2 ^ (x + 1) := by ring
    · have hx20 : x + 1 = 20 := by omega
      rw [hx20]
      decide

private lemma two_cube_le_pow_half {L : ℕ} (hL : 256 ≤ L) : 2 * L * L * L ≤ 2 ^ (L / 2) := by
  set h := L / 2
  have hh : 20 ≤ h := by omega
  have hL3 : L ≤ 3 * h := by omega
  have hc1 : L * L ≤ (3 * h) * (3 * h) := Nat.mul_le_mul hL3 hL3
  have hc2 : L * L * L ≤ (3 * h) * (3 * h) * (3 * h) := Nat.mul_le_mul hc1 hL3
  have hc3 : 2 * (L * L * L) ≤ 2 * ((3 * h) * (3 * h) * (3 * h)) := Nat.mul_le_mul_left 2 hc2
  have heq1 : 2 * L * L * L = 2 * (L * L * L) := by ring
  have heq2 : 2 * ((3 * h) * (3 * h) * (3 * h)) = 54 * h * h * h := by ring
  have h64 := sixtyfour_cube_le_pow h hh
  have h54 : 54 * h * h * h ≤ 64 * h * h * h := by
    have : 54 * (h * h * h) ≤ 64 * (h * h * h) := Nat.mul_le_mul_right _ (by omega)
    have a1 : 54 * h * h * h = 54 * (h * h * h) := by ring
    have a2 : 64 * h * h * h = 64 * (h * h * h) := by ring
    omega
  omega

private lemma descFactorial_le_pow (n : ℕ) : ∀ k : ℕ, n.descFactorial k ≤ n ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Nat.descFactorial_succ, Nat.pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le n k) (descFactorial_le_pow n k)

private lemma pow_le_two_pow_mul_descFactorial (d k : ℕ) (hdk : 2 * k ≤ d) :
    ∀ j : ℕ, j ≤ k → d ^ j ≤ 2 ^ j * d.descFactorial j
  | 0, _ => by simp
  | j + 1, hj => by
    have ih := pow_le_two_pow_mul_descFactorial d k hdk j (by omega)
    rw [Nat.descFactorial_succ, Nat.pow_succ', Nat.pow_succ']
    have hsub : d ≤ 2 * (d - j) := by omega
    calc
      d * d ^ j ≤ (2 * (d - j)) * (2 ^ j * d.descFactorial j) := Nat.mul_le_mul hsub ih
      _ = 2 * 2 ^ j * ((d - j) * d.descFactorial j) := by ring

private lemma high_deg_mul_pow_le {d k : ℕ} (hdk : 2 * k ≤ d) :
    d ^ k ≤ 2 ^ k * (k.factorial * d.choose k) := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact pow_le_two_pow_mul_descFactorial d k hdk k (le_refl k)

-- Graph definitions
private def okGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → Fin 3, ∀ u v, G.Adj u v → f u ≠ f v

private noncomputable def contSet {n : ℕ}
    (G : SimpleGraph (Fin n)) : Finset (SimpleGraph (Fin n)) :=
  Finset.univ.filter (fun J => okGraph (G ⊔ J))

private noncomputable def countVal (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (SimpleGraph (Fin n))).image contSet).card

-- Part 1: Lower Bound
private def bipGraph {n : ℕ} (B : Fin (n / 2) × Fin (n - n / 2) → Bool) :
    SimpleGraph (Fin n) where
  Adj u v :=
    (∃ (i : Fin (n / 2)) (j : Fin (n - n / 2)),
      ((u.val = i.val ∧ v.val = n / 2 + j.val) ∨
       (v.val = i.val ∧ u.val = n / 2 + j.val)) ∧ B (i, j) = true)
  symm := ⟨fun u v => by
    rintro ⟨i, j, h1 | h2, hB⟩
    · exact ⟨i, j, Or.inr h1, hB⟩
    · exact ⟨i, j, Or.inl h2, hB⟩⟩
  loopless := ⟨fun v => by
    rintro ⟨i, j, ⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩ <;> omega⟩

private def diamondGraph {n : ℕ} (a b c d : Fin n)
    (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    SimpleGraph (Fin n) where
  Adj u v :=
    (u = c ∧ v = d) ∨ (u = d ∧ v = c) ∨
    (u = a ∧ v = c) ∨ (u = c ∧ v = a) ∨
    (u = a ∧ v = d) ∨ (u = d ∧ v = a) ∨
    (u = b ∧ v = c) ∨ (u = c ∧ v = b) ∨
    (u = b ∧ v = d) ∨ (u = d ∧ v = b)
  symm := ⟨fun u v h => by tauto⟩
  loopless := ⟨fun v h => by
    rcases h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ |
      ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩
    · exact hcd h'
    · exact hcd h'.symm
    · exact hac h'
    · exact hac h'.symm
    · exact had h'
    · exact had h'.symm
    · exact hbc h'
    · exact hbc h'.symm
    · exact hbd h'
    · exact hbd h'.symm⟩

private lemma lower_bound (n : ℕ) (hn : 4 ≤ n) :
    2 ^ ((n / 2) * (n - n / 2)) ≤ countVal n := by
  set m := n / 2
  set r := n - m
  have hm2 : 2 ≤ m := by omega
  have hr2 : 2 ≤ r := by omega
  have hinj : Function.Injective (fun B : Fin m × Fin r → Bool => contSet (bipGraph B)) := by
    intro B1 B2 heq
    by_contra hne
    have hex : ∃ p : Fin m × Fin r, B1 p ≠ B2 p := by
      by_contra hall
      push_neg at hall
      exact hne (funext hall)
    obtain ⟨⟨i, j⟩, hij⟩ := hex
    have hsep : ∀ (X Y : Fin m × Fin r → Bool), X (i, j) = true → Y (i, j) = false →
        contSet (bipGraph X) ≠ contSet (bipGraph Y) := by
      intro X Y hX hY hEqXY
      let i' : Fin m := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      let j' : Fin r := if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hii' : i.val ≠ i'.val := by
        by_cases h0 : i.val = 0 <;> simp [i', h0] <;> omega
      have hjj' : j.val ≠ j'.val := by
        by_cases h0 : j.val = 0 <;> simp [j', h0] <;> omega
      let a : Fin n := ⟨i.val, by omega⟩
      let b : Fin n := ⟨m + j.val, by omega⟩
      let c : Fin n := ⟨i'.val, by omega⟩
      let d : Fin n := ⟨m + j'.val, by omega⟩
      have hcd : c ≠ d := fun h => by have := congrArg Fin.val h; dsimp [c, d] at this; omega
      have hac : a ≠ c := fun h => by have hv := congrArg Fin.val h; dsimp [a, c] at hv; exact hii' hv
      have had : a ≠ d := fun h => by have := congrArg Fin.val h; dsimp [a, d] at this; omega
      have hbc : b ≠ c := fun h => by have := congrArg Fin.val h; dsimp [b, c] at this; omega
      have hbd : b ≠ d := fun h => by
        have := congrArg Fin.val h; dsimp [b, d] at this; omega
      let J := diamondGraph a b c d hcd hac had hbc hbd
      have hnotX : J ∉ contSet (bipGraph X) := by
        simp only [contSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨f, hf⟩
        have hfc_fd : f c ≠ f d := hf c d (SimpleGraph.sup_adj _ _ _ _ |>.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have hfa_fc : f a ≠ f c := hf a c (SimpleGraph.sup_adj _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        have hfa_fd : f a ≠ f d := hf a d (SimpleGraph.sup_adj _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
        have hfb_fc : f b ≠ f c := hf b c (SimpleGraph.sup_adj _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))
        have hfb_fd : f b ≠ f d := hf b d (SimpleGraph.sup_adj _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))))
        have hfab : f a = f b := fin3_eq_of_ne_two (f a) (f b) (f c) (f d) hfc_fd hfa_fc hfa_fd hfb_fc hfb_fd
        have hadjX : (bipGraph X).Adj a b := ⟨i, j, Or.inl ⟨rfl, rfl⟩, hX⟩
        exact hf a b (SimpleGraph.sup_adj _ _ _ _ |>.mpr (Or.inl hadjX)) hfab
      have hinY : J ∈ contSet (bipGraph Y) := by
        simp only [contSet, Finset.mem_filter, Finset.mem_univ, true_and]
        let f : Fin n → Fin 3 := fun v =>
          if v = a ∨ v = b then 0 else if v.val < m then 1 else 2
        have hfa : f a = 0 := by simp [f]
        have hfb : f b = 0 := by simp [f]
        have hfc : f c = 1 := by
          have hca : c ≠ a := hac.symm
          have hcb : c ≠ b := hbc.symm
          have hcm : c.val < m := i'.isLt
          simp [f, hca, hcb, hcm]
        have hfd : f d = 2 := by
          have hda : d ≠ a := had.symm
          have hdb : d ≠ b := hbd.symm
          have hdm : ¬ d.val < m := by dsimp [d]; omega
          simp [f, hda, hdb, hdm]
        refine ⟨f, fun u v huv => ?_⟩
        rcases (SimpleGraph.sup_adj _ _ u v).mp huv with hBuv | hJuv
        · obtain ⟨i0, j0, ⟨hu, hv⟩ | ⟨hv, hu⟩, hY0⟩ := hBuv
          · have hne_ij : ¬ (i0 = i ∧ j0 = j) := by
              rintro ⟨rfl, rfl⟩; rw [hY] at hY0; cases hY0
            have hum : u.val < m := by omega
            have hvm : ¬ v.val < m := by omega
            have hub : u ≠ b := fun h => by have := congrArg Fin.val h; dsimp [b] at this; omega
            have hva : v ≠ a := fun h => by have := congrArg Fin.val h; dsimp [a] at this; omega
            by_cases hua : u = a
            · have hvb : v ≠ b := by
                intro hvb
                apply hne_ij
                have h1 : i0 = i := Fin.ext (by have := congrArg Fin.val hua; dsimp [a] at this; omega)
                have h2 : j0 = j := Fin.ext (by have := congrArg Fin.val hvb; dsimp [b] at this; omega)
                exact ⟨h1, h2⟩
              simp [f, hua, hva, hvb, hvm]
            · by_cases hvb : v = b
              · simp [f, hvb, hua, hub, hum]
              · simp [f, hua, hub, hva, hvb, hum, hvm]
          · have hne_ij : ¬ (i0 = i ∧ j0 = j) := by
              rintro ⟨rfl, rfl⟩; rw [hY] at hY0; cases hY0
            have hvm : v.val < m := by omega
            have hum : ¬ u.val < m := by omega
            have hvb : v ≠ b := fun h => by have := congrArg Fin.val h; dsimp [b] at this; omega
            have hua : u ≠ a := fun h => by have := congrArg Fin.val h; dsimp [a] at this; omega
            by_cases hva : v = a
            · have hub : u ≠ b := by
                intro hub
                apply hne_ij
                have h1 : i0 = i := Fin.ext (by have := congrArg Fin.val hva; dsimp [a] at this; omega)
                have h2 : j0 = j := Fin.ext (by have := congrArg Fin.val hub; dsimp [b] at this; omega)
                exact ⟨h1, h2⟩
              simp [f, hva, hua, hub, hum]
            · by_cases hub : u = b
              · simp [f, hub, hva, hvb, hvm]
              · simp [f, hva, hvb, hua, hub, hum, hvm]
        · rcases hJuv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [hfa, hfb, hfc, hfd]
      rw [← hEqXY] at hinY
      exact hnotX hinY
    cases h1 : B1 (i, j) <;> cases h2 : B2 (i, j)
    · rw [h1, h2] at hij; exact hij rfl
    · exact hsep B2 B1 h2 h1 heq.symm
    · exact hsep B1 B2 h1 h2 heq
    · rw [h1, h2] at hij; exact hij rfl
  have hsub : Finset.univ.image (fun B : Fin m × Fin r → Bool => contSet (bipGraph B)) ⊆
      (Finset.univ : Finset (SimpleGraph (Fin n))).image contSet := by
    intro S hS
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_image.mpr ⟨bipGraph B, Finset.mem_univ _, rfl⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
  exact hcard

-- Part 2: Upper Bound
-- Trivial bound for all n
private lemma countVal_le_two_pow_sq (n : ℕ) :
    countVal n ≤ 2 ^ (n ^ 2) := by
  have h1 : countVal n ≤ (Finset.univ : Finset (SimpleGraph (Fin n))).card :=
    Finset.card_image_le
  rw [Finset.card_univ] at h1
  have hinj : Function.Injective
      (fun (G : SimpleGraph (Fin n)) (p : Fin n × Fin n) => decide (G.Adj p.1 p.2)) := by
    intro G1 G2 heq
    ext u v
    have h := congrFun heq (u, v)
    simpa using h
  have h2 := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin] at h2
  have hsq : n * n = n ^ 2 := by ring
  rw [hsq] at h2
  exact h1.trans h2

-- Canonical closure and twins
private def Col {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Fin n → Fin 3) :=
  {f | ∀ u v, G.Adj u v → f u ≠ f v}

private def sameCol {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  ∀ f ∈ Col G, f u = f v

private noncomputable def pickElem {n : ℕ} (S : Set (Fin n)) (h : S.Nonempty) : Fin n :=
  Classical.choose h

private lemma pickElem_congr {n : ℕ} {S1 S2 : Set (Fin n)} (hS : S1 = S2)
    (h1 : S1.Nonempty) (h2 : S2.Nonempty) :
    pickElem S1 h1 = pickElem S2 h2 := by
  subst hS
  rfl

private noncomputable def repFn {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Fin n :=
  pickElem {u | sameCol G u v} ⟨v, fun _ _ => rfl⟩

private lemma sameCol_repFn {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    sameCol G (repFn G v) v :=
  Classical.choose_spec (⟨v, fun _ _ => rfl⟩ : ({u | sameCol G u v} : Set (Fin n)).Nonempty)

private lemma sameCol_iff_repFn_eq {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    sameCol G u v ↔ repFn G u = repFn G v := by
  constructor
  · intro huv
    apply pickElem_congr
    ext w
    simp only [Set.mem_setOf_eq, sameCol]
    exact ⟨fun hw f hf => (hw f hf).trans (huv f hf),
           fun hw f hf => (hw f hf).trans (huv f hf).symm⟩
  · intro heq f hf
    have hu := sameCol_repFn G u f hf
    have hv := sameCol_repFn G v f hf
    rw [← hu, heq, hv]

private lemma repFn_idem {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    repFn G (repFn G v) = repFn G v :=
  (sameCol_iff_repFn_eq G (repFn G v) v).mp (sameCol_repFn G v)

private def HClosure {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := repFn G u = u ∧ repFn G v = v ∧ u ≠ v ∧ ∀ f ∈ Col G, f u ≠ f v
  symm := ⟨fun u v => by
    rintro ⟨hu, hv, hne, hall⟩
    exact ⟨hv, hu, hne.symm, fun f hf h => hall f hf h.symm⟩⟩
  loopless := ⟨fun v => by
    rintro ⟨_, _, hne, _⟩
    exact hne rfl⟩

private lemma col_iff_rep_HClosure {n : ℕ} (G : SimpleGraph (Fin n)) (hok : okGraph G)
    (f : Fin n → Fin 3) :
    f ∈ Col G ↔ (∀ v, f v = f (repFn G v)) ∧ ∀ u v, (HClosure G).Adj u v → f u ≠ f v := by
  constructor
  · intro hf
    refine ⟨fun v => (sameCol_repFn G v f hf).symm, fun u v huv => huv.2.2.2 f hf⟩
  · rintro ⟨hrep, hH⟩ x y hxy
    obtain ⟨g0, hg0⟩ := hok
    have hdiff : ∀ g ∈ Col G, g (repFn G x) ≠ g (repFn G y) := by
      intro g hg
      rw [sameCol_repFn G x g hg, sameCol_repFn G y g hg]
      exact hg x y hxy
    have hne : repFn G x ≠ repFn G y := fun h => hdiff g0 hg0 (congrArg g0 h)
    have hadj : (HClosure G).Adj (repFn G x) (repFn G y) :=
      ⟨repFn_idem G x, repFn_idem G y, hne, hdiff⟩
    rw [hrep x, hrep y]
    exact hH _ _ hadj

private lemma contSet_eq_of_rep_HClosure {n : ℕ}
    {G1 G2 : SimpleGraph (Fin n)} (hok1 : okGraph G1) (hok2 : okGraph G2)
    (hrep : repFn G1 = repFn G2) (hH : HClosure G1 = HClosure G2) :
    contSet G1 = contSet G2 := by
  have hCol : Col G1 = Col G2 := by
    ext f
    rw [col_iff_rep_HClosure G1 hok1, col_iff_rep_HClosure G2 hok2, hrep, hH]
  ext J
  simp only [contSet, Finset.mem_filter, Finset.mem_univ, true_and, okGraph, SimpleGraph.sup_adj]
  have hiff : ∀ (G : SimpleGraph (Fin n)),
      (∃ f : Fin n → Fin 3, ∀ u v, G.Adj u v ∨ J.Adj u v → f u ≠ f v) ↔
      ∃ f ∈ Col G, ∀ u v, J.Adj u v → f u ≠ f v := by
    intro G
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨f, fun u v h => hf u v (Or.inl h), fun u v h => hf u v (Or.inr h)⟩
    · rintro ⟨f, hfG, hfJ⟩
      refine ⟨f, fun u v h => ?_⟩
      rcases h with h1 | h2
      · exact hfG u v h1
      · exact hfJ u v h2
  rw [hiff G1, hiff G2, hCol]

private def UCN {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ∀ u v w1 w2 : Fin n, H.Adj u v → H.Adj u w1 → H.Adj v w1 → H.Adj u w2 → H.Adj v w2 → w1 = w2

private lemma ucn_HClosure {n : ℕ} (G : SimpleGraph (Fin n)) : UCN (HClosure G) := by
  intro u v w1 w2 huv huw1 hvw1 huw2 hvw2
  have hw1 : repFn G w1 = w1 := huw1.2.1
  have hw2 : repFn G w2 = w2 := huw2.2.1
  have hsame : sameCol G w1 w2 := by
    intro f hf
    exact fin3_eq_of_ne_two (f w1) (f w2) (f u) (f v)
      (huv.2.2.2 f hf) (huw1.2.2.2 f hf).symm (hvw1.2.2.2 f hf).symm
      (huw2.2.2.2 f hf).symm (hvw2.2.2.2 f hf).symm
  rw [← hw1, ← hw2]
  exact (sameCol_iff_repFn_eq G w1 w2).mp hsame

-- K_{k,k} blocks and UCN consequences
private def isBlock {n : ℕ} (H : SimpleGraph (Fin n)) (k : ℕ)
    (A B : Finset (Fin n)) : Prop :=
  A.card = k ∧ B.card = k ∧ Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, H.Adj a b

private lemma block_indep_left {n : ℕ} {H : SimpleGraph (Fin n)} {k : ℕ}
    {A B : Finset (Fin n)} (hk : 2 ≤ k) (hucn : UCN H) (hblk : isBlock H k A B) :
    ∀ a1 ∈ A, ∀ a2 ∈ A, ¬ H.Adj a1 a2 := by
  intro a1 ha1 a2 ha2 hadj
  have h1lt : 1 < B.card := by rw [hblk.2.1]; omega
  obtain ⟨b1, hb1, b2, hb2, hne⟩ := Finset.one_lt_card.mp h1lt
  exact hne (hucn a1 a2 b1 b2 hadj (hblk.2.2.2 a1 ha1 b1 hb1) (hblk.2.2.2 a2 ha2 b1 hb1)
    (hblk.2.2.2 a1 ha1 b2 hb2) (hblk.2.2.2 a2 ha2 b2 hb2))

private lemma block_indep_right {n : ℕ} {H : SimpleGraph (Fin n)} {k : ℕ}
    {A B : Finset (Fin n)} (hk : 2 ≤ k) (hucn : UCN H) (hblk : isBlock H k A B) :
    ∀ b1 ∈ B, ∀ b2 ∈ B, ¬ H.Adj b1 b2 := by
  have hsym : isBlock H k B A :=
    ⟨hblk.2.1, hblk.1, hblk.2.2.1.symm, fun b hb a ha => H.adj_symm (hblk.2.2.2 a ha b hb)⟩
  exact block_indep_left hk hucn hsym

private noncomputable def validNbrs {n : ℕ} (A B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  A.powerset ∪ B.powerset ∪ (A ×ˢ B).image (fun ab => {ab.1, ab.2})

private lemma validNbrs_card_le {n : ℕ} (A B : Finset (Fin n)) (k : ℕ)
    (hA : A.card = k) (hB : B.card = k) :
    (validNbrs A B).card ≤ 2 ^ (k + 2) := by
  have h1 : (validNbrs A B).card ≤
      (A.powerset ∪ B.powerset).card + ((A ×ˢ B).image (fun ab => ({ab.1, ab.2} : Finset (Fin n)))).card :=
    Finset.card_union_le _ _
  have h2 : (A.powerset ∪ B.powerset).card ≤ A.powerset.card + B.powerset.card :=
    Finset.card_union_le _ _
  have h3 : ((A ×ˢ B).image (fun ab => ({ab.1, ab.2} : Finset (Fin n)))).card ≤ (A ×ˢ B).card :=
    Finset.card_image_le
  rw [Finset.card_powerset, Finset.card_powerset, hA, hB] at h2
  rw [Finset.card_product, hA, hB] at h3
  have hsq := sq_le_two_mul_pow k
  have hp4 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  omega

private lemma mem_validNbrs_of_ext {n : ℕ} {H : SimpleGraph (Fin n)} {k : ℕ}
    {A B : Finset (Fin n)} (hucn : UCN H) (hblk : isBlock H k A B)
    (x : Fin n) :
    ((A ∪ B).filter (H.Adj x)) ∈ validNbrs A B := by
  set NA := A.filter (H.Adj x)
  set NB := B.filter (H.Adj x)
  have hsplit : (A ∪ B).filter (H.Adj x) = NA ∪ NB := Finset.filter_union _ _ _
  by_cases hB0 : NB = ∅
  · rw [hsplit, hB0, Finset.union_empty]
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · by_cases hA0 : NA = ∅
    · rw [hsplit, hA0, Finset.empty_union]
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    · obtain ⟨a1, ha1⟩ := Finset.nonempty_iff_ne_empty.mpr hA0
      obtain ⟨b1, hb1⟩ := Finset.nonempty_iff_ne_empty.mpr hB0
      have ha1A : a1 ∈ A := (Finset.mem_filter.mp ha1).1
      have hxa1 : H.Adj x a1 := (Finset.mem_filter.mp ha1).2
      have hb1B : b1 ∈ B := (Finset.mem_filter.mp hb1).1
      have hxb1 : H.Adj x b1 := (Finset.mem_filter.mp hb1).2
      have hNAeq : NA = {a1} := by
        ext a2
        simp only [Finset.mem_singleton]
        constructor
        · intro ha2
          have ha2A : a2 ∈ A := (Finset.mem_filter.mp ha2).1
          have hxa2 : H.Adj x a2 := (Finset.mem_filter.mp ha2).2
          exact hucn x b1 a2 a1 hxb1 hxa2 (H.adj_symm (hblk.2.2.2 a2 ha2A b1 hb1B))
            hxa1 (H.adj_symm (hblk.2.2.2 a1 ha1A b1 hb1B))
        · rintro rfl; exact ha1
      have hNBeq : NB = {b1} := by
        ext b2
        simp only [Finset.mem_singleton]
        constructor
        · intro hb2
          have hb2B : b2 ∈ B := (Finset.mem_filter.mp hb2).1
          have hxb2 : H.Adj x b2 := (Finset.mem_filter.mp hb2).2
          exact hucn x a1 b2 b1 hxa1 hxb2 (hblk.2.2.2 a1 ha1A b2 hb2B)
            hxb1 (hblk.2.2.2 a1 ha1A b1 hb1B)
        · rintro rfl; exact hb1
      rw [hsplit, hNAeq, hNBeq]
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨(a1, b1), Finset.mem_product.mpr ⟨ha1A, hb1B⟩, ?_⟩
      ext z
      simp

-- Greedy K_{k,k} block extraction by fuel
private noncomputable def extractBlocksFuel {n : ℕ} (H : SimpleGraph (Fin n)) (k : ℕ) :
    ℕ → Finset (Fin n) → List (Finset (Fin n) × Finset (Fin n))
  | 0, _ => []
  | fuel + 1, U =>
    if h : ∃ P : Finset (Fin n) × Finset (Fin n), P.1 ⊆ U ∧ P.2 ⊆ U ∧ isBlock H k P.1 P.2 then
      let P := Classical.choose h
      P :: extractBlocksFuel H k fuel (U \ (P.1 ∪ P.2))
    else []

private def blocksUnion {n : ℕ} : List (Finset (Fin n) × Finset (Fin n)) → Finset (Fin n)
  | [] => ∅
  | P :: rest => (P.1 ∪ P.2) ∪ blocksUnion rest

private inductive BlocksDisj {n : ℕ} : List (Finset (Fin n) × Finset (Fin n)) → Prop
  | nil : BlocksDisj []
  | cons (P : Finset (Fin n) × Finset (Fin n)) (rest : List (Finset (Fin n) × Finset (Fin n))) :
      Disjoint (P.1 ∪ P.2) (blocksUnion rest) → BlocksDisj rest → BlocksDisj (P :: rest)

private lemma extractBlocksFuel_spec {n : ℕ} (H : SimpleGraph (Fin n)) (k : ℕ) (hk : 1 ≤ k) :
    ∀ (fuel : ℕ) (U : Finset (Fin n)), U.card ≤ fuel →
      let blks := extractBlocksFuel H k fuel U
      (∀ P ∈ blks, P.1 ⊆ U ∧ P.2 ⊆ U ∧ isBlock H k P.1 P.2) ∧
      blocksUnion blks ⊆ U ∧
      BlocksDisj blks ∧
      (blocksUnion blks).card = 2 * k * blks.length ∧
      ∀ A B : Finset (Fin n), A ⊆ U \ blocksUnion blks → B ⊆ U \ blocksUnion blks →
        ¬ isBlock H k A B := by
  intro fuel
  induction fuel with
  | zero =>
    intro U hU
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hU0
    simp only [extractBlocksFuel, blocksUnion]
    refine ⟨by simp, by simp, BlocksDisj.nil, by simp, ?_⟩
    intro A B hA _ hblk
    have hA0 : A = ∅ := Finset.subset_empty.mp (by simpa using hA)
    have := hblk.1
    rw [hA0, Finset.card_empty] at this
    omega
  | succ fuel ih =>
    intro U hU
    by_cases hex : ∃ P : Finset (Fin n) × Finset (Fin n), P.1 ⊆ U ∧ P.2 ⊆ U ∧ isBlock H k P.1 P.2
    · set P := Classical.choose hex
      obtain ⟨hP1, hP2, hPblk⟩ := Classical.choose_spec hex
      have hPU : P.1 ∪ P.2 ⊆ U := Finset.union_subset hP1 hP2
      have hPcard : (P.1 ∪ P.2).card = 2 * k := by
        rw [Finset.card_union_of_disjoint hPblk.2.2.1, hPblk.1, hPblk.2.1]
        ring
      set U' := U \ (P.1 ∪ P.2)
      have hU'card : U'.card ≤ fuel := by
        have h1 : U'.card = U.card - ((P.1 ∪ P.2) ∩ U).card := Finset.card_sdiff
        rw [Finset.inter_eq_left.mpr hPU, hPcard] at h1
        omega
      obtain ⟨hMem, hSub, hDisj, hCard, hFree⟩ := ih U' hU'card
      set rest := extractBlocksFuel H k fuel U'
      have hex_eq : extractBlocksFuel H k (fuel + 1) U = P :: rest := by
        simp [extractBlocksFuel, hex, P, rest, U']
      rw [hex_eq]
      have hDisjHead : Disjoint (P.1 ∪ P.2) (blocksUnion rest) := by
        rw [Finset.disjoint_left]
        intro x hxP hxR
        have hxU' : x ∈ U' := hSub hxR
        exact (Finset.mem_sdiff.mp hxU').2 hxP
      refine ⟨?_, ?_, BlocksDisj.cons P rest hDisjHead hDisj, ?_, ?_⟩
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQr
        · exact ⟨hP1, hP2, hPblk⟩
        · obtain ⟨h1, h2, h3⟩ := hMem Q hQr
          exact ⟨h1.trans Finset.sdiff_subset, h2.trans Finset.sdiff_subset, h3⟩
      · simp only [blocksUnion]
        exact Finset.union_subset hPU (hSub.trans Finset.sdiff_subset)
      · simp only [blocksUnion, List.length_cons]
        rw [Finset.card_union_of_disjoint hDisjHead, hPcard, hCard]
        ring
      · intro A B hA hB
        have hsdiff : U \ blocksUnion (P :: rest) = U' \ blocksUnion rest := by
          ext x
          simp only [blocksUnion, U', Finset.mem_sdiff, Finset.mem_union]
          tauto
        rw [hsdiff] at hA hB
        exact hFree A B hA hB
    · have hex_eq : extractBlocksFuel H k (fuel + 1) U = [] := by
        simp [extractBlocksFuel, hex]
      rw [hex_eq]
      simp only [blocksUnion, Finset.sdiff_empty]
      refine ⟨by simp, by simp, BlocksDisj.nil, by simp, ?_⟩
      intro A B hA hB hblk
      exact hex ⟨(A, B), hA, hB, hblk⟩

-- Kővári–Sós–Turán on K_{k,k}-free R'
private lemma kst_sum_choose_le {n : ℕ} (H : SimpleGraph (Fin n)) (R' : Finset (Fin n))
    (k : ℕ) (hk : 1 ≤ k)
    (hfree : ∀ A B : Finset (Fin n), A ⊆ R' → B ⊆ R' → ¬ isBlock H k A B) :
    (∑ v ∈ R', ((R'.filter (H.Adj v)).card).choose k) ≤ k * n.choose k := by
  have hlhs : ∑ v ∈ R', ((R'.filter (H.Adj v)).card).choose k =
      ∑ v ∈ R', (Finset.powersetCard k (R'.filter (H.Adj v))).card := by
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.card_powersetCard]
  rw [hlhs]
  have hsub_ps : ∀ v ∈ R', Finset.powersetCard k (R'.filter (H.Adj v)) =
      (Finset.powersetCard k R').filter (fun S => ∀ s ∈ S, H.Adj v s) := by
    intro v _
    ext S
    simp only [Finset.mem_powersetCard, Finset.mem_filter]
    constructor
    · rintro ⟨hSsub, hScard⟩
      refine ⟨⟨fun s hs => (Finset.mem_filter.mp (hSsub hs)).1, hScard⟩,
              fun s hs => (Finset.mem_filter.mp (hSsub hs)).2⟩
    · rintro ⟨⟨hSR, hScard⟩, hall⟩
      exact ⟨fun s hs => Finset.mem_filter.mpr ⟨hSR hs, hall s hs⟩, hScard⟩
  have hswap : ∑ v ∈ R', (Finset.powersetCard k (R'.filter (H.Adj v))).card =
      ∑ S ∈ Finset.powersetCard k R', (R'.filter (fun v => ∀ s ∈ S, H.Adj v s)).card := by
    calc
      ∑ v ∈ R', (Finset.powersetCard k (R'.filter (H.Adj v))).card
        = ∑ v ∈ R', ((Finset.powersetCard k R').filter (fun S => ∀ s ∈ S, H.Adj v s)).card := by
            apply Finset.sum_congr rfl
            intro v hv
            rw [hsub_ps v hv]
      _ = ∑ v ∈ R', ∑ S ∈ Finset.powersetCard k R', (if ∀ s ∈ S, H.Adj v s then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro v _
            rw [Finset.card_filter]
      _ = ∑ S ∈ Finset.powersetCard k R', ∑ v ∈ R', (if ∀ s ∈ S, H.Adj v s then 1 else 0) :=
            Finset.sum_comm
      _ = ∑ S ∈ Finset.powersetCard k R', (R'.filter (fun v => ∀ s ∈ S, H.Adj v s)).card := by
            apply Finset.sum_congr rfl
            intro S _
            rw [Finset.card_filter]
  rw [hswap]
  have hcn : ∀ S ∈ Finset.powersetCard k R',
      (R'.filter (fun v => ∀ s ∈ S, H.Adj v s)).card ≤ k := by
    intro S hS
    obtain ⟨hSR, hScard⟩ := Finset.mem_powersetCard.mp hS
    by_contra hgt
    have hle : k ≤ (R'.filter (fun v => ∀ s ∈ S, H.Adj v s)).card := by omega
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hle
    have hBR : B ⊆ R' := hBsub.trans (Finset.filter_subset _ _)
    have hdisj : Disjoint S B := by
      rw [Finset.disjoint_left]
      intro x hxS hxB
      have hall := (Finset.mem_filter.mp (hBsub hxB)).2
      exact H.ne_of_adj (hall x hxS) rfl
    have hblk : isBlock H k S B :=
      ⟨hScard, hBcard, hdisj, fun s hs b hb => H.adj_symm ((Finset.mem_filter.mp (hBsub hb)).2 s hs)⟩
    exact hfree S B hSR hBR hblk
  calc
    ∑ S ∈ Finset.powersetCard k R', (R'.filter (fun v => ∀ s ∈ S, H.Adj v s)).card
      ≤ ∑ _S ∈ Finset.powersetCard k R', k := Finset.sum_le_sum hcn
    _ = (Finset.powersetCard k R').card * k := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = k * R'.card.choose k := by
        rw [Finset.card_powersetCard, Nat.mul_comm]
    _ ≤ k * n.choose k := by
        apply Nat.mul_le_mul_left
        exact Nat.choose_le_choose k (by
          have : R'.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ R'
          simpa using this)

private lemma residue_edges_bound {n : ℕ} (H : SimpleGraph (Fin n)) (R' : Finset (Fin n))
    (hL256 : 256 ≤ Nat.log2 n)
    (hfree : ∀ A B : Finset (Fin n),
      A ⊆ R' → B ⊆ R' → ¬ isBlock H (Nat.log2 n / (8 * (1 + Nat.log2 (Nat.log2 n)))) A B) :
    ((R' ×ˢ R').filter (fun uv => H.Adj uv.1 uv.2)).card ≤
      2 * (n * n / (Nat.log2 n * Nat.log2 n)) := by
  set L := Nat.log2 n
  set m := Nat.log2 L
  set k := L / (8 * (1 + m))
  have hn0 : n ≠ 0 := by
    intro h0; subst h0; simp [L] at hL256
  have hpowL : 2 ^ L ≤ n := Nat.log2_self_le hn0
  have hm8 : 8 ≤ m := by
    by_contra hlt
    have h1 : L < 2 ^ 8 := (Nat.log2_lt (by omega : L ≠ 0)).mp (by omega)
    omega
  have hk2 : 2 ≤ k := by
    have h16 := sixteen_one_add_le_pow m hm8
    have hpowm : 2 ^ m ≤ L := Nat.log2_self_le (by omega)
    have hdiv : 2 * (8 * (1 + m)) ≤ L := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hdiv
  set D0 := n / (L * L)
  have h2cube : 2 * L * L * L ≤ 2 ^ (L / 2) := two_cube_le_pow_half hL256
  have hhalf_le : 2 ^ (L / 2) * 2 ^ (L / 2) ≤ 2 ^ L := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h2kD0 : 2 * k ≤ D0 := by
    have hkL : k ≤ L := Nat.div_le_self _ _
    have h1 : 2 * k * (L * L) ≤ 2 * L * L * L := by
      have : 2 * k * (L * L) = (2 * (L * L)) * k := by ring
      have : 2 * L * L * L = (2 * (L * L)) * L := by ring
      have hmul := Nat.mul_le_mul_left (2 * (L * L)) hkL
      omega
    have h2 : 2 ^ (L / 2) ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 2 * k * (L * L) ≤ n := by omega
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr h3
  have hD0_pos : 0 < D0 := by omega
  let degR : Fin n → ℕ := fun v => (R'.filter (H.Adj v)).card
  let High := R'.filter (fun v => D0 ≤ degR v)
  have hkst := kst_sum_choose_le H R' k (by omega) hfree
  have hHigh_choose : High.card * D0.choose k ≤ ∑ v ∈ R', (degR v).choose k := by
    calc
      High.card * D0.choose k
        = ∑ _v ∈ High, D0.choose k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ High, (degR v).choose k := by
          apply Finset.sum_le_sum
          intro v hv
          exact Nat.choose_le_choose k (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v ∈ R', (degR v).choose k :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hHigh_pow : High.card * D0 ^ k ≤ k * (2 * n) ^ k := by
    have h1 := high_deg_mul_pow_le h2kD0
    calc
      High.card * D0 ^ k
        ≤ High.card * (2 ^ k * (k.factorial * D0.choose k)) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ k * k.factorial * (High.card * D0.choose k) := by ring
      _ ≤ 2 ^ k * k.factorial * (k * n.choose k) :=
          Nat.mul_le_mul_left _ (hHigh_choose.trans hkst)
      _ = 2 ^ k * k * (k.factorial * n.choose k) := by ring
      _ = 2 ^ k * k * n.descFactorial k := by rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ 2 ^ k * k * n ^ k := Nat.mul_le_mul_left _ (descFactorial_le_pow n k)
      _ = k * (2 * n) ^ k := by rw [Nat.mul_pow]; ring
  have h2n_le : 2 * n ≤ 4 * L * L * D0 := by
    have hmod : n < (D0 + 1) * (L * L) := by
      have hdiv : (L * L) * D0 + n % (L * L) = n := Nat.div_add_mod n (L * L)
      have hlt : n % (L * L) < L * L := Nat.mod_lt n (by positivity : 0 < L * L)
      calc
        n = (L * L) * D0 + n % (L * L) := hdiv.symm
        _ < (L * L) * D0 + L * L := Nat.add_lt_add_left hlt _
        _ = (D0 + 1) * (L * L) := by ring
    have hD1 : D0 + 1 ≤ 2 * D0 := by omega
    calc
      2 * n ≤ 2 * ((D0 + 1) * (L * L)) := Nat.mul_le_mul_left 2 (le_of_lt hmod)
      _ ≤ 2 * ((2 * D0) * (L * L)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hD1)
      _ = 4 * L * L * D0 := by ring
  have hHigh_le1 : High.card ≤ k * (4 * L * L) ^ k := by
    have hp1 : (2 * n) ^ k ≤ (4 * L * L * D0) ^ k := Nat.pow_le_pow_left h2n_le k
    have hp2 : k * (2 * n) ^ k ≤ (k * (4 * L * L) ^ k) * D0 ^ k := by
      calc
        k * (2 * n) ^ k ≤ k * (4 * L * L * D0) ^ k := Nat.mul_le_mul_left k hp1
        _ = (k * (4 * L * L) ^ k) * D0 ^ k := by rw [Nat.mul_pow]; ring
    have hD0k_pos : 0 < D0 ^ k := Nat.pow_pos hD0_pos
    exact Nat.le_of_mul_le_mul_right (hHigh_pow.trans hp2) hD0k_pos
  have h4L2 : 4 * L * L ≤ 2 ^ (4 * (1 + m)) := by
    have hLlt : L < 2 ^ (m + 1) := Nat.lt_log2_self
    have hLle : L ≤ 2 ^ (1 + m) := by rw [Nat.add_comm 1 m]; omega
    calc
      4 * L * L ≤ 2 ^ 2 * 2 ^ (1 + m) * 2 ^ (1 + m) := by
        have h1 := Nat.mul_le_mul hLle hLle
        have h2 := Nat.mul_le_mul_left 4 h1
        have heq1 : 4 * (L * L) = 4 * L * L := by ring
        have heq2 : 4 * (2 ^ (1 + m) * 2 ^ (1 + m)) = 2 ^ 2 * 2 ^ (1 + m) * 2 ^ (1 + m) := by ring
        omega
      _ = 2 ^ (2 + (1 + m) + (1 + m)) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ ≤ 2 ^ (4 * (1 + m)) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_half : (4 * L * L) ^ k ≤ 2 ^ (L / 2) := by
    calc
      (4 * L * L) ^ k ≤ (2 ^ (4 * (1 + m))) ^ k := Nat.pow_le_pow_left h4L2 k
      _ = 2 ^ (4 * (1 + m) * k) := (Nat.pow_mul _ _ _).symm
      _ ≤ 2 ^ (L / 2) := by
          apply Nat.pow_le_pow_right (by omega)
          have hmul : 8 * (1 + m) * k ≤ L := Nat.mul_div_le L (8 * (1 + m))
          have h2y : 2 * (4 * (1 + m) * k) = 8 * (1 + m) * k := by ring
          omega
  have hHigh_card : High.card ≤ D0 := by
    have hkL : k ≤ L := Nat.div_le_self _ _
    have hkLL : k * (L * L) ≤ 2 ^ (L / 2) := by
      have h1 : k * (L * L) ≤ L * (L * L) := Nat.mul_le_mul_right _ hkL
      have h2 : L * (L * L) ≤ 2 * L * L * L := by
        have heq : 2 * L * L * L = 2 * (L * (L * L)) := by ring
        omega
      omega
    have hmul : High.card * (L * L) ≤ n := by
      calc
        High.card * (L * L)
          ≤ (k * (4 * L * L) ^ k) * (L * L) := Nat.mul_le_mul_right _ hHigh_le1
        _ = (k * (L * L)) * (4 * L * L) ^ k := by ring
        _ ≤ 2 ^ (L / 2) * 2 ^ (L / 2) := Nat.mul_le_mul hkLL hpow_half
        _ ≤ 2 ^ L := hhalf_le
        _ ≤ n := hpowL
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr hmul
  -- Count directed edges in R' ×ˢ R'
  have hcard_prod : ((R' ×ˢ R').filter (fun uv => H.Adj uv.1 uv.2)).card =
      ∑ v ∈ R', degR v := by
    have hbij : (R' ×ˢ R').filter (fun uv => H.Adj uv.1 uv.2) =
        R'.biUnion (fun v => (R'.filter (H.Adj v)).image (fun w => (v, w))) := by
      ext ⟨u, w⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨hu, hw⟩, hadj⟩
        exact ⟨u, hu, w, ⟨hw, hadj⟩, rfl⟩
      · rintro ⟨v, hv, w', ⟨hw', hadj⟩, heq⟩
        cases heq
        exact ⟨⟨hv, hw'⟩, hadj⟩
    rw [hbij, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro v _
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    · intro u _ v _ huv
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hpu hpv
      obtain ⟨w1, _, rfl⟩ := Finset.mem_image.mp hpu
      obtain ⟨w2, _, heq⟩ := Finset.mem_image.mp hpv
      exact huv (Prod.mk.inj heq).1.symm
  rw [hcard_prod]
  let Low := R'.filter (fun v => ¬ D0 ≤ degR v)
  have hsplit_sum : ∑ v ∈ R', degR v = (∑ v ∈ Low, degR v) + (∑ v ∈ High, degR v) := by
    have hun : Low ∪ High = R' := by
      ext v
      simp only [Low, High, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint Low High := by
      rw [Finset.disjoint_left]
      intro v hvL hvH
      exact (Finset.mem_filter.mp hvL).2 (Finset.mem_filter.mp hvH).2
    rw [← hun, Finset.sum_union hdisj]
  rw [hsplit_sum]
  have hLow_le : ∑ v ∈ Low, degR v ≤ n * D0 := by
    calc
      ∑ v ∈ Low, degR v ≤ ∑ _v ∈ Low, D0 := by
        apply Finset.sum_le_sum
        intro v hv
        have := (Finset.mem_filter.mp hv).2
        omega
      _ = Low.card * D0 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ n * D0 := Nat.mul_le_mul_right D0 (by
          have : Low.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ Low
          simpa using this)
  have hHigh_sum : ∑ v ∈ High, degR v ≤ D0 * n := by
    calc
      ∑ v ∈ High, degR v ≤ ∑ _v ∈ High, n := by
        apply Finset.sum_le_sum
        intro v _
        have : degR v ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        simpa using this
      _ = High.card * n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ D0 * n := Nat.mul_le_mul_right n hHigh_card
  have hD0_mul : n * D0 ≤ n * n / (L * L) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    have h := Nat.mul_div_le n (L * L)
    calc
      n * D0 * (L * L) = n * ((L * L) * D0) := by ring
      _ ≤ n * n := Nat.mul_le_mul_left n h
  have hcomm : D0 * n = n * D0 := Nat.mul_comm D0 n
  omega

-- Block assignment encoding
private def shoreA {n t : ℕ} (ba : Fin n → Fin (2 * t + 1)) (p : Fin t) : Finset (Fin n) :=
  Finset.univ.filter (fun v => (ba v).val = 2 * p.val)

private def shoreB {n t : ℕ} (ba : Fin n → Fin (2 * t + 1)) (p : Fin t) : Finset (Fin n) :=
  Finset.univ.filter (fun v => (ba v).val = 2 * p.val + 1)

private def isValidBA (n k t : ℕ) (ba : Fin n → Fin (2 * t + 1)) : Prop :=
  ∀ p : Fin t, (shoreA ba p).card = k ∧ (shoreB ba p).card = k

private def laterPairs {n t : ℕ} (ba : Fin n → Fin (2 * t + 1)) : Finset (Fin n × Fin t) :=
  Finset.univ.filter (fun xp => 2 * xp.2.val + 2 ≤ (ba xp.1).val)

private lemma sum_two_mul_add_two : ∀ m : ℕ, (∑ p : Fin m, (2 * p.val + 2)) = m * (m + 1)
  | 0 => by simp
  | m + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_two_mul_add_two m]
    ring

private lemma laterPairs_card_le {n k t : ℕ} (hk : 1 ≤ k)
    (ba : Fin n → Fin (2 * t + 1)) (hba : isValidBA n k t ba) :
    (laterPairs ba).card ≤ n * n / (4 * k) := by
  -- For each m ≤ t, count {v | (ba v).val < 2 * m} = 2 * k * m
  have hprefix : ∀ m : ℕ, m ≤ t →
      (Finset.univ.filter (fun v : Fin n => (ba v).val < 2 * m)).card = 2 * k * m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ihm =>
      have hm_lt : m < t := by omega
      let pm : Fin t := ⟨m, hm_lt⟩
      have hsplit : Finset.univ.filter (fun v : Fin n => (ba v).val < 2 * (m + 1)) =
          (Finset.univ.filter (fun v : Fin n => (ba v).val < 2 * m)) ∪
          (shoreA ba pm ∪ shoreB ba pm) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          shoreA, shoreB, pm]
        omega
      have hdisj1 : Disjoint (shoreA ba pm) (shoreB ba pm) := by
        rw [Finset.disjoint_left]
        intro v hvA hvB
        simp only [shoreA, shoreB, Finset.mem_filter, Finset.mem_univ, true_and] at hvA hvB
        omega
      have hdisj2 : Disjoint (Finset.univ.filter (fun v : Fin n => (ba v).val < 2 * m))
          (shoreA ba pm ∪ shoreB ba pm) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          shoreA, shoreB, pm] at hv1 hv2
        omega
      rw [hsplit, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        ihm (by omega), (hba pm).1, (hba pm).2]
      ring
  have h2kt_le : 2 * k * t ≤ n := by
    rw [← hprefix t (le_refl t)]
    have : (Finset.univ.filter (fun v : Fin n => (ba v).val < 2 * t)).card ≤
        (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    simpa using this
  have hcard_later : (laterPairs ba).card = ∑ p : Fin t, (n - 2 * k * (p.val + 1)) := by
    have hbij : laterPairs ba =
        Finset.univ.biUnion (fun p : Fin t =>
          (Finset.univ.filter (fun v : Fin n => 2 * p.val + 2 ≤ (ba v).val)).image (fun v => (v, p))) := by
      ext ⟨v, p⟩
      simp [laterPairs]
    rw [hbij, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro p _
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      have hcomp : (Finset.univ.filter (fun v : Fin n => 2 * p.val + 2 ≤ (ba v).val)).card +
          (Finset.univ.filter (fun v : Fin n => (ba v).val < 2 * (p.val + 1))).card = n := by
        have huniv : (Finset.univ.filter (fun v : Fin n => 2 * p.val + 2 ≤ (ba v).val)) ∪
            (Finset.univ.filter (fun v : Fin n => (ba v).val < 2 * (p.val + 1))) = Finset.univ := by
          ext v
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          omega
        have hdisj : Disjoint
            (Finset.univ.filter (fun v : Fin n => 2 * p.val + 2 ≤ (ba v).val))
            (Finset.univ.filter (fun v : Fin n => (ba v).val < 2 * (p.val + 1))) := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
          omega
        rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_fin]
      rw [hprefix (p.val + 1) (by omega)] at hcomp
      omega
    · intro p1 _ p2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro xp h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
      exact hne (Prod.mk.inj heq).2.symm
  have hsum_add : (laterPairs ba).card + ∑ p : Fin t, 2 * k * (p.val + 1) = t * n := by
    rw [hcard_later, ← Finset.sum_add_distrib]
    have hcongr : ∑ p : Fin t, ((n - 2 * k * (p.val + 1)) + 2 * k * (p.val + 1)) =
        ∑ _p : Fin t, n := by
      apply Finset.sum_congr rfl
      intro p _
      have hp : p.val + 1 ≤ t := by omega
      have hle : 2 * k * (p.val + 1) ≤ 2 * k * t := Nat.mul_le_mul_left _ hp
      omega
    rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_ge : k * t * t ≤ ∑ p : Fin t, 2 * k * (p.val + 1) := by
    have heq : ∑ p : Fin t, 2 * k * (p.val + 1) = k * ∑ p : Fin t, (2 * p.val + 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _; ring
    rw [heq, sum_two_mul_add_two t]
    have : t * t ≤ t * (t + 1) := Nat.mul_le_mul_left t (by omega)
    have hring : k * (t * (t + 1)) = k * t * (t + 1) := by ring
    have hring2 : k * (t * t) = k * t * t := by ring
    have hmul := Nat.mul_le_mul_left k this
    omega
  have hbound1 : (laterPairs ba).card ≤ t * n - k * t * t := by omega
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 4 * k)).mpr
  set a := 2 * k * t
  set b := n - a
  have hnab : n = a + b := by omega
  have hquad : (t * n - k * t * t) * (4 * k) ≤ n * n := by
    have hkt_le : k * t * t ≤ t * n := by
      have h1 : 2 * (k * t * t) = a * t := by ring
      have h2 : a * t ≤ n * t := Nat.mul_le_mul_right t h2kt_le
      have h3 : n * t = t * n := Nat.mul_comm n t
      omega
    have hlhs : (t * n - k * t * t) * (4 * k) = a * a + 2 * a * b := by
      rw [Nat.sub_mul]
      have p1 : t * n * (4 * k) = 2 * a * (a + b) := by rw [← hnab]; ring
      have p2 : k * t * t * (4 * k) = a * a := by ring
      have p3 : 2 * a * (a + b) = 2 * (a * a) + 2 * a * b := by ring
      omega
    have hrhs : n * n = a * a + 2 * a * b + b * b := by rw [hnab]; ring
    omega
  exact (Nat.mul_le_mul_right (4 * k) hbound1).trans hquad

-- Convert disjoint list of blocks to ba
private lemma blocksDisj_mem_unique {n : ℕ} :
    ∀ (blks : List (Finset (Fin n) × Finset (Fin n))), BlocksDisj blks →
      ∀ (i j : Fin blks.length) (v : Fin n),
        v ∈ (blks.get i).1 ∪ (blks.get i).2 →
        v ∈ (blks.get j).1 ∪ (blks.get j).2 → i = j
  | [], _, i, _, _, _, _ => Fin.elim0 i
  | P :: rest, BlocksDisj.cons _ _ hdisj hrest, i, j, v, hvi, hvj => by
    have hmem_union : ∀ (idx : Fin rest.length),
        v ∈ (rest.get idx).1 ∪ (rest.get idx).2 → v ∈ blocksUnion rest := by
      clear i j hvi hvj hdisj
      induction rest with
      | nil => intro idx; exact Fin.elim0 idx
      | cons Q rs ihr =>
        intro idx h
        cases idx using Fin.cases with
        | zero => exact Finset.mem_union_left _ h
        | succ idx' => exact Finset.mem_union_right _ (ihr (by
            cases hrest with | cons _ _ _ hr => exact hr) idx' h)
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        exfalso
        exact Finset.disjoint_left.mp hdisj hvi (hmem_union j' hvj)
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        exfalso
        exact Finset.disjoint_left.mp hdisj hvj (hmem_union i' hvi)
      | succ j' =>
        exact congrArg Fin.succ (blocksDisj_mem_unique rest hrest i' j' v hvi hvj)

private lemma mem_blocksUnion_iff {n : ℕ} :
    ∀ (blks : List (Finset (Fin n) × Finset (Fin n))) (v : Fin n),
      v ∈ blocksUnion blks ↔ ∃ p : Fin blks.length, v ∈ (blks.get p).1 ∪ (blks.get p).2
  | [], v => by simp [blocksUnion]
  | P :: rest, v => by
    simp only [blocksUnion, Finset.mem_union, mem_blocksUnion_iff rest v]
    constructor
    · rintro (hP | ⟨p, hp⟩)
      · exact ⟨0, hP⟩
      · exact ⟨p.succ, hp⟩
    · rintro ⟨p, hp⟩
      cases p using Fin.cases with
      | zero => exact Or.inl hp
      | succ p' => exact Or.inr ⟨p', hp⟩

-- Code type for L ≥ 256
private abbrev GraphCode (n k tMax mRes : ℕ) :=
  (Fin n → Fin n) ×
  (Σ (t : Fin (tMax + 1)),
   Σ (ba : {ba : Fin n → Fin (2 * t.val + 1) // isValidBA n k t.val ba}),
     ((xp : laterPairs ba.1) → {S : Finset (Fin n) // S ∈ validNbrs (shoreA ba.1 xp.1.2) (shoreB ba.1 xp.1.2)}) ×
     (Fin mRes → Fin n × Fin n))

private lemma card_graphCode_le (n k tMax mRes : ℕ) (hn1 : 1 ≤ n) (hk : 1 ≤ k) :
    Fintype.card (Option (GraphCode n k tMax mRes)) ≤
      2 * (n ^ n * ((tMax + 1) * ((2 * tMax + 1) ^ n *
        (2 ^ ((k + 2) * (n * n / (4 * k))) * (n * n) ^ mRes)))) := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [Fintype.card_sigma]
  have hinner : ∀ t : Fin (tMax + 1),
      Fintype.card (Σ (ba : {ba : Fin n → Fin (2 * t.val + 1) // isValidBA n k t.val ba}),
        ((xp : laterPairs ba.1) → {S : Finset (Fin n) // S ∈ validNbrs (shoreA ba.1 xp.1.2) (shoreB ba.1 xp.1.2)}) ×
        (Fin mRes → Fin n × Fin n)) ≤
      (2 * tMax + 1) ^ n * (2 ^ ((k + 2) * (n * n / (4 * k))) * (n * n) ^ mRes) := by
    intro t
    rw [Fintype.card_sigma]
    have hfiber : ∀ ba : {ba : Fin n → Fin (2 * t.val + 1) // isValidBA n k t.val ba},
        Fintype.card (((xp : laterPairs ba.1) →
            {S : Finset (Fin n) // S ∈ validNbrs (shoreA ba.1 xp.1.2) (shoreB ba.1 xp.1.2)}) ×
          (Fin mRes → Fin n × Fin n)) ≤
        2 ^ ((k + 2) * (n * n / (4 * k))) * (n * n) ^ mRes := by
      intro ba
      rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
      apply Nat.mul_le_mul_right
      have h1 : (∏ xp : laterPairs ba.1,
          Fintype.card {S : Finset (Fin n) // S ∈ validNbrs (shoreA ba.1 xp.1.2) (shoreB ba.1 xp.1.2)}) ≤
          ∏ _xp : laterPairs ba.1, 2 ^ (k + 2) := by
        apply Finset.prod_le_prod'
        intro xp _
        rw [Fintype.card_coe]
        exact validNbrs_card_le _ _ k (ba.2 xp.1.2).1 (ba.2 xp.1.2).2
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Nat.pow_mul] at h1
      exact h1.trans (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left (k + 2) (laterPairs_card_le hk ba.1 ba.2)))
    calc
      (∑ ba : {ba : Fin n → Fin (2 * t.val + 1) // isValidBA n k t.val ba},
          Fintype.card _)
        ≤ ∑ _ba : {ba : Fin n → Fin (2 * t.val + 1) // isValidBA n k t.val ba},
            (2 ^ ((k + 2) * (n * n / (4 * k))) * (n * n) ^ mRes) :=
          Finset.sum_le_sum (fun ba _ => hfiber ba)
      _ = Fintype.card {ba : Fin n → Fin (2 * t.val + 1) // isValidBA n k t.val ba} *
            (2 ^ ((k + 2) * (n * n / (4 * k))) * (n * n) ^ mRes) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ (2 * tMax + 1) ^ n * (2 ^ ((k + 2) * (n * n / (4 * k))) * (n * n) ^ mRes) := by
          apply Nat.mul_le_mul_right
          have hsub := Fintype.card_subtype_le (isValidBA n k t.val)
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hsub
          exact hsub.trans (Nat.pow_le_pow_left (by omega) n)
  have hsum : (∑ t : Fin (tMax + 1),
      Fintype.card (Σ (ba : {ba : Fin n → Fin (2 * t.val + 1) // isValidBA n k t.val ba}),
        ((xp : laterPairs ba.1) → {S : Finset (Fin n) // S ∈ validNbrs (shoreA ba.1 xp.1.2) (shoreB ba.1 xp.1.2)}) ×
        (Fin mRes → Fin n × Fin n))) ≤
      (tMax + 1) * ((2 * tMax + 1) ^ n * (2 ^ ((k + 2) * (n * n / (4 * k))) * (n * n) ^ mRes)) := by
    calc
      _ ≤ ∑ _t : Fin (tMax + 1),
            ((2 * tMax + 1) ^ n * (2 ^ ((k + 2) * (n * n / (4 * k))) * (n * n) ^ mRes)) :=
          Finset.sum_le_sum (fun t _ => hinner t)
      _ = (tMax + 1) * ((2 * tMax + 1) ^ n * (2 ^ ((k + 2) * (n * n / (4 * k))) * (n * n) ^ mRes)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hmul := Nat.mul_le_mul_left (n ^ n) hsum
  have hpos : 0 < n ^ n * ((tMax + 1) * ((2 * tMax + 1) ^ n *
      (2 ^ ((k + 2) * (n * n / (4 * k))) * (n * n) ^ mRes))) := by positivity
  omega

private lemma list_getD_mem_iff {α : Type*} (l : List α) (m : ℕ) (d x : α)
    (hlen : l.length ≤ m) (hne : x ≠ d) :
    (∃ i : Fin m, l.getD i.val d = x) ↔ x ∈ l := by
  constructor
  · rintro ⟨i, hi⟩
    by_cases hlt : i.val < l.length
    · rw [List.getD_eq_getElem _ _ hlt] at hi
      rw [← hi]
      exact List.getElem_mem hlt
    · rw [List.getD_eq_default _ _ (by omega)] at hi
      exact absurd hi.symm hne
  · intro hx
    obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp hx
    refine ⟨⟨idx, by omega⟩, ?_⟩
    rw [List.getD_eq_getElem _ _ hlt]
    exact hget

private noncomputable def blksToBA {n : ℕ}
    (blks : List (Finset (Fin n) × Finset (Fin n))) (v : Fin n) :
    Fin (2 * blks.length + 1) :=
  if hex : ∃ p : Fin blks.length, v ∈ (blks.get p).1 ∪ (blks.get p).2 then
    if v ∈ (blks.get (Classical.choose hex)).1 then
      ⟨2 * (Classical.choose hex).val, by have := (Classical.choose hex).isLt; omega⟩
    else
      ⟨2 * (Classical.choose hex).val + 1, by have := (Classical.choose hex).isLt; omega⟩
  else ⟨2 * blks.length, by omega⟩

private lemma blksToBA_shoreA {n k : ℕ} {H : SimpleGraph (Fin n)}
    {blks : List (Finset (Fin n) × Finset (Fin n))}
    (hdisj : BlocksDisj blks)
    (_hmem : ∀ P ∈ blks, isBlock H k P.1 P.2)
    (p : Fin blks.length) :
    shoreA (blksToBA blks) p = (blks.get p).1 := by
  ext v
  simp only [shoreA, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hv
    unfold blksToBA at hv
    by_cases hex : ∃ q : Fin blks.length, v ∈ (blks.get q).1 ∪ (blks.get q).2
    · rw [dif_pos hex] at hv
      by_cases hv1 : v ∈ (blks.get (Classical.choose hex)).1
      · rw [if_pos hv1] at hv
        dsimp only at hv
        have hpq : Classical.choose hex = p := Fin.ext (by omega)
        rwa [← hpq]
      · rw [if_neg hv1] at hv
        dsimp only at hv
        omega
    · rw [dif_neg hex] at hv
      dsimp only at hv
      have hp := p.isLt
      omega
  · intro hv1
    have hex : ∃ q : Fin blks.length, v ∈ (blks.get q).1 ∪ (blks.get q).2 :=
      ⟨p, Finset.mem_union_left _ hv1⟩
    unfold blksToBA
    rw [dif_pos hex]
    have hq := Classical.choose_spec hex
    have hpq : Classical.choose hex = p :=
      blocksDisj_mem_unique blks hdisj (Classical.choose hex) p v hq (Finset.mem_union_left _ hv1)
    have hv1' : v ∈ (blks.get (Classical.choose hex)).1 := by rwa [hpq]
    rw [if_pos hv1']
    dsimp only
    rw [hpq]

private lemma blksToBA_shoreB {n k : ℕ} {H : SimpleGraph (Fin n)}
    {blks : List (Finset (Fin n) × Finset (Fin n))}
    (hdisj : BlocksDisj blks)
    (hmem : ∀ P ∈ blks, isBlock H k P.1 P.2)
    (p : Fin blks.length) :
    shoreB (blksToBA blks) p = (blks.get p).2 := by
  ext v
  simp only [shoreB, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hv
    unfold blksToBA at hv
    by_cases hex : ∃ q : Fin blks.length, v ∈ (blks.get q).1 ∪ (blks.get q).2
    · rw [dif_pos hex] at hv
      have hq := Classical.choose_spec hex
      by_cases hv1 : v ∈ (blks.get (Classical.choose hex)).1
      · rw [if_pos hv1] at hv
        dsimp only at hv
        omega
      · rw [if_neg hv1] at hv
        dsimp only at hv
        have hpq : Classical.choose hex = p := Fin.ext (by omega)
        rw [hpq] at hq hv1
        exact (Finset.mem_union.mp hq).resolve_left hv1
    · rw [dif_neg hex] at hv
      dsimp only at hv
      have hp := p.isLt
      omega
  · intro hv2
    have hex : ∃ q : Fin blks.length, v ∈ (blks.get q).1 ∪ (blks.get q).2 :=
      ⟨p, Finset.mem_union_right _ hv2⟩
    unfold blksToBA
    rw [dif_pos hex]
    have hq := Classical.choose_spec hex
    have hpq : Classical.choose hex = p :=
      blocksDisj_mem_unique blks hdisj (Classical.choose hex) p v hq (Finset.mem_union_right _ hv2)
    have hblk_p : isBlock H k (blks.get p).1 (blks.get p).2 := hmem (blks.get p) (List.get_mem blks p)
    have hnot1 : v ∉ (blks.get (Classical.choose hex)).1 := by
      rw [hpq]
      exact Finset.disjoint_right.mp hblk_p.2.2.1 hv2
    rw [if_neg hnot1]
    dsimp only
    rw [hpq]

private lemma blksToBA_eq_two_mul {n : ℕ}
    (blks : List (Finset (Fin n) × Finset (Fin n))) (v : Fin n) :
    (blksToBA blks v).val = 2 * blks.length ↔ v ∈ Finset.univ \ blocksUnion blks := by
  rw [Finset.mem_sdiff, mem_blocksUnion_iff]
  simp only [Finset.mem_univ, true_and]
  unfold blksToBA
  by_cases hex : ∃ p : Fin blks.length, v ∈ (blks.get p).1 ∪ (blks.get p).2
  · rw [dif_pos hex]
    have hp := (Classical.choose hex).isLt
    by_cases hv1 : v ∈ (blks.get (Classical.choose hex)).1
    · rw [if_pos hv1]
      dsimp only
      exact ⟨fun h => by omega, fun h => False.elim (h hex)⟩
    · rw [if_neg hv1]
      dsimp only
      exact ⟨fun h => by omega, fun h => False.elim (h hex)⟩
  · rw [dif_neg hex]
    dsimp only
    exact ⟨fun _ => hex, fun _ => rfl⟩

private noncomputable def encodeGraphRaw {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (hk2 : 2 ≤ k)
    (G : SimpleGraph (Fin n)) :
    GraphCode n k (n / (2 * k)) (2 * (n * n / (Nat.log2 n * Nat.log2 n))) :=
  let H := HClosure G
  let blks := extractBlocksFuel H k n Finset.univ
  have hspec := extractBlocksFuel_spec H k (by omega) n Finset.univ (by simp)
  have hmem : ∀ P ∈ blks, isBlock H k P.1 P.2 := fun P hP => (hspec.1 P hP).2.2
  have ht_le : blks.length ≤ n / (2 * k) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr
    have hcard := hspec.2.2.2.1
    have hle : (blocksUnion blks).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    rw [Finset.card_univ, Fintype.card_fin, hcard] at hle
    change 2 * k * blks.length ≤ n at hle
    have hcomm : 2 * k * blks.length = blks.length * (2 * k) := by ring
    omega
  let ba := blksToBA blks
  have hba : isValidBA n k blks.length ba := by
    intro p
    have hb := hmem (blks.get p) (List.get_mem blks p)
    rw [blksToBA_shoreA hspec.2.2.1 hmem p, blksToBA_shoreB hspec.2.2.1 hmem p]
    exact ⟨hb.1, hb.2.1⟩
  let cross : (xp : laterPairs ba) →
      {S : Finset (Fin n) // S ∈ validNbrs (shoreA ba xp.1.2) (shoreB ba xp.1.2)} :=
    fun xp =>
      let p := xp.1.2
      have hb : isBlock H k (shoreA ba p) (shoreB ba p) := by
        rw [blksToBA_shoreA hspec.2.2.1 hmem p, blksToBA_shoreB hspec.2.2.1 hmem p]
        exact hmem (blks.get p) (List.get_mem blks p)
      ⟨(shoreA ba p ∪ shoreB ba p).filter (H.Adj xp.1.1),
       mem_validNbrs_of_ext (ucn_HClosure G) hb xp.1.1⟩
  let R' := Finset.univ \ blocksUnion blks
  let Eres := (R' ×ˢ R').filter (fun uv => H.Adj uv.1 uv.2)
  let v0 : Fin n := ⟨0, by omega⟩
  let resEdges : Fin (2 * (n * n / (Nat.log2 n * Nat.log2 n))) → Fin n × Fin n :=
    fun idx => Eres.toList.getD idx.val (v0, v0)
  (repFn G, ⟨⟨blks.length, by omega⟩, ⟨ba, hba⟩, cross, resEdges⟩)

private noncomputable def encodeGraph {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (hk2 : 2 ≤ k)
    (G : SimpleGraph (Fin n)) :
    GraphCode n k (n / (2 * k)) (2 * (n * n / (Nat.log2 n * Nat.log2 n))) :=
  Classical.choose (⟨encodeGraphRaw hn k hk2 G, rfl⟩ :
    ∃ c, c = encodeGraphRaw hn k hk2 G)

private lemma encodeGraph_eq_raw {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (hk2 : 2 ≤ k)
    (G : SimpleGraph (Fin n)) :
    encodeGraph hn k hk2 G = encodeGraphRaw hn k hk2 G :=
  Classical.choose_spec (⟨encodeGraphRaw hn k hk2 G, rfl⟩ :
    ∃ c, c = encodeGraphRaw hn k hk2 G)

private lemma encodeGraph_fst {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (hk2 : 2 ≤ k)
    (G : SimpleGraph (Fin n)) :
    (encodeGraph hn k hk2 G).1 = repFn G := by
  rw [encodeGraph_eq_raw]
  rfl

private lemma encodeGraph_spec {n : ℕ} (hn : 4 ≤ n) (hL256 : 256 ≤ Nat.log2 n)
    (k : ℕ) (hk_def : k = Nat.log2 n / (8 * (1 + Nat.log2 (Nat.log2 n)))) (hk2 : 2 ≤ k)
    (G : SimpleGraph (Fin n)) :
    (∀ p : Fin (encodeGraph hn k hk2 G).2.1.val,
      isBlock (HClosure G) k
        (shoreA (encodeGraph hn k hk2 G).2.2.1.1 p)
        (shoreB (encodeGraph hn k hk2 G).2.2.1.1 p)) ∧
    (∀ u v : Fin n, u ≠ v →
      ((encodeGraph hn k hk2 G).2.2.1.1 u).val = 2 * (encodeGraph hn k hk2 G).2.1.val →
      ((encodeGraph hn k hk2 G).2.2.1.1 v).val = 2 * (encodeGraph hn k hk2 G).2.1.val →
      ((HClosure G).Adj u v ↔ ∃ idx, (encodeGraph hn k hk2 G).2.2.2.2 idx = (u, v))) ∧
    (∀ (x : Fin n) (p : Fin (encodeGraph hn k hk2 G).2.1.val)
      (hxp : (x, p) ∈ laterPairs (encodeGraph hn k hk2 G).2.2.1.1) (u : Fin n),
      u ∈ shoreA (encodeGraph hn k hk2 G).2.2.1.1 p ∪ shoreB (encodeGraph hn k hk2 G).2.2.1.1 p →
      ((HClosure G).Adj x u ↔ u ∈ ((encodeGraph hn k hk2 G).2.2.2.1 ⟨(x, p), hxp⟩).1)) := by
  rw [encodeGraph_eq_raw]
  let blks := extractBlocksFuel (HClosure G) k n Finset.univ
  have hspec := extractBlocksFuel_spec (HClosure G) k (by omega) n Finset.univ (by simp)
  have hmem : ∀ P ∈ blks, isBlock (HClosure G) k P.1 P.2 := fun P hP => (hspec.1 P hP).2.2
  dsimp only [encodeGraphRaw]
  refine ⟨?_, ?_, ?_⟩
  · intro p
    rw [blksToBA_shoreA hspec.2.2.1 hmem p, blksToBA_shoreB hspec.2.2.1 hmem p]
    exact hmem (blks.get p) (List.get_mem blks p)
  · intro u v huv hu2t hv2t
    let R' := Finset.univ \ blocksUnion blks
    let Eres := (R' ×ˢ R').filter (fun uv => (HClosure G).Adj uv.1 uv.2)
    let v0 : Fin n := ⟨0, by omega⟩
    have hfree : ∀ A B : Finset (Fin n),
        A ⊆ R' → B ⊆ R' → ¬ isBlock (HClosure G) (Nat.log2 n / (8 * (1 + Nat.log2 (Nat.log2 n)))) A B := by
      rw [← hk_def]
      exact hspec.2.2.2.2
    have hlen : Eres.toList.length ≤ 2 * (n * n / (Nat.log2 n * Nat.log2 n)) := by
      rw [Finset.length_toList]
      exact residue_edges_bound (HClosure G) R' hL256 hfree
    have hne0 : (u, v) ≠ (v0, v0) := by
      rintro heq
      exact huv ((Prod.mk.inj heq).1.trans (Prod.mk.inj heq).2.symm)
    rw [list_getD_mem_iff Eres.toList _ (v0, v0) (u, v) hlen hne0, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_product]
    exact ⟨fun hadj => ⟨⟨(blksToBA_eq_two_mul blks u).mp hu2t, (blksToBA_eq_two_mul blks v).mp hv2t⟩, hadj⟩,
           fun h => h.2⟩
  · intro x p _ u huAB
    rw [Finset.mem_filter]
    exact ⟨fun hadj => ⟨huAB, hadj⟩, fun h => h.2⟩

private lemma countVal_le_graphCode (n : ℕ) (hn : 4 ≤ n)
    (hL256 : 256 ≤ Nat.log2 n) :
    let L := Nat.log2 n
    let k := L / (8 * (1 + Nat.log2 L))
    countVal n ≤ Fintype.card (Option (GraphCode n k (n / (2 * k)) (2 * (n * n / (L * L))))) := by
  intro L k
  set m := Nat.log2 L
  set tMax := n / (2 * k)
  set mRes := 2 * (n * n / (L * L))
  have hm8 : 8 ≤ m := by
    by_contra hlt
    have h1 : L < 2 ^ 8 := (Nat.log2_lt (by omega : L ≠ 0)).mp (by omega)
    omega
  have hk2 : 2 ≤ k := by
    have h16 := sixteen_one_add_le_pow m hm8
    have hpowm : 2 ^ m ≤ L := Nat.log2_self_le (by omega)
    have hdiv : 2 * (8 * (1 + m)) ≤ L := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hdiv
  let Img := (Finset.univ : Finset (SimpleGraph (Fin n))).image contSet
  have hcount : countVal n = Fintype.card Img := (Fintype.card_coe Img).symm
  rw [hcount]
  let origG : Img → SimpleGraph (Fin n) := fun S =>
    Classical.choose (Finset.mem_image.mp S.2)
  have horig_eq : ∀ S : Img, contSet (origG S) = S.1 := fun S =>
    (Classical.choose_spec (Finset.mem_image.mp S.2)).2
  let encode : Img → Option (GraphCode n k tMax mRes) := fun S =>
    if okGraph (origG S) then some (encodeGraph hn k hk2 (origG S)) else none
  have hinj : Function.Injective encode := by
    intro S1 S2 heq
    apply Subtype.ext
    rw [← horig_eq S1, ← horig_eq S2]
    by_cases h1 : okGraph (origG S1) <;> by_cases h2 : okGraph (origG S2)
    · dsimp only [encode] at heq
      rw [if_pos h1, if_pos h2] at heq
      injection heq with heq
      have hrep : repFn (origG S1) = repFn (origG S2) := by
        rw [← encodeGraph_fst hn k hk2 (origG S1), ← encodeGraph_fst hn k hk2 (origG S2), heq]
      have hr1 := encodeGraph_spec hn hL256 k rfl hk2 (origG S1)
      have hr2 := encodeGraph_spec hn hL256 k rfl hk2 (origG S2)
      rw [heq] at hr1
      set c2 := encodeGraph hn k hk2 (origG S2)
      have hHeq : HClosure (origG S1) = HClosure (origG S2) := by
        set t := c2.2.1.val
        set ba := c2.2.2.1.1
        have hadj_le : ∀ u v : Fin n, u ≠ v → (ba u).val ≤ (ba v).val →
            ((HClosure (origG S1)).Adj u v ↔ (HClosure (origG S2)).Adj u v) := by
          intro u v huv hle
          have hub_lt := (ba u).isLt
          have hvb_lt := (ba v).isLt
          by_cases hu2t : (ba u).val = 2 * t
          · have hv2t : (ba v).val = 2 * t := by omega
            rw [hr1.2.1 u v huv hu2t hv2t, hr2.2.1 u v huv hu2t hv2t]
          · have hult : (ba u).val < 2 * t := by omega
            let p : Fin t := ⟨(ba u).val / 2, by omega⟩
            have huAB : u ∈ shoreA ba p ∪ shoreB ba p := by
              simp only [Finset.mem_union, shoreA, shoreB, Finset.mem_filter, Finset.mem_univ, true_and, p]
              omega
            by_cases hvlater : 2 * p.val + 2 ≤ (ba v).val
            · have hvxp : (v, p) ∈ laterPairs ba := by
                simp [laterPairs, hvlater]
              rw [(HClosure (origG S1)).adj_comm, (HClosure (origG S2)).adj_comm]
              rw [hr1.2.2 v p hvxp u huAB, hr2.2.2 v p hvxp u huAB]
            · by_cases huA : (ba u).val = 2 * p.val
              · by_cases hvA : (ba v).val = 2 * p.val
                · have hu_m : u ∈ shoreA ba p := by simp [shoreA, huA]
                  have hv_m : v ∈ shoreA ba p := by simp [shoreA, hvA]
                  have hn1 := block_indep_left hk2 (ucn_HClosure (origG S1)) (hr1.1 p) u hu_m v hv_m
                  have hn2 := block_indep_left hk2 (ucn_HClosure (origG S2)) (hr2.1 p) u hu_m v hv_m
                  exact ⟨fun h => absurd h hn1, fun h => absurd h hn2⟩
                · have hvB : (ba v).val = 2 * p.val + 1 := by omega
                  have hu_m : u ∈ shoreA ba p := by simp [shoreA, huA]
                  have hv_m : v ∈ shoreB ba p := by simp [shoreB, hvB]
                  exact ⟨fun _ => (hr2.1 p).2.2.2 u hu_m v hv_m,
                         fun _ => (hr1.1 p).2.2.2 u hu_m v hv_m⟩
              · have huB : (ba u).val = 2 * p.val + 1 := by dsimp [p] at huA ⊢; omega
                have hvB : (ba v).val = 2 * p.val + 1 := by omega
                have hu_m : u ∈ shoreB ba p := by simp [shoreB, huB]
                have hv_m : v ∈ shoreB ba p := by simp [shoreB, hvB]
                have hn1 := block_indep_right hk2 (ucn_HClosure (origG S1)) (hr1.1 p) u hu_m v hv_m
                have hn2 := block_indep_right hk2 (ucn_HClosure (origG S2)) (hr2.1 p) u hu_m v hv_m
                exact ⟨fun h => absurd h hn1, fun h => absurd h hn2⟩
        ext u v
        by_cases huv : u = v
        · subst huv
          exact ⟨fun h => False.elim (((HClosure (origG S1)).ne_of_adj h) rfl),
                 fun h => False.elim (((HClosure (origG S2)).ne_of_adj h) rfl)⟩
        · by_cases hle : (ba u).val ≤ (ba v).val
          · exact hadj_le u v huv hle
          · rw [(HClosure (origG S1)).adj_comm, (HClosure (origG S2)).adj_comm]
            exact hadj_le v u (Ne.symm huv) (by omega)
      exact contSet_eq_of_rep_HClosure h1 h2 hrep hHeq
    · dsimp only [encode] at heq
      rw [if_pos h1, if_neg h2] at heq
      cases heq
    · dsimp only [encode] at heq
      rw [if_neg h1, if_pos h2] at heq
      cases heq
    · have hemp : ∀ (G : SimpleGraph (Fin n)), ¬ okGraph G → contSet G = ∅ := by
        intro G hnot
        ext J
        simp only [contSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨f, hf⟩
        exact hnot ⟨f, fun u v h => hf u v (SimpleGraph.sup_adj _ _ u v |>.mpr (Or.inl h))⟩
      rw [hemp _ h1, hemp _ h2]
  exact Fintype.card_le_of_injective encode hinj

private lemma upper_bound :
    ∃ C : ℕ, ∀ n : ℕ, 4 ≤ n →
      let L := Nat.log2 n
      (countVal n) ^ (4 * L) ≤ 2 ^ (n ^ 2 * L + C * n ^ 2 * (1 + Nat.log2 L)) := by
  refine ⟨1024, fun n hn => ?_⟩
  intro L
  set m := Nat.log2 L
  by_cases hL256 : 256 ≤ L
  · set k := L / (8 * (1 + m))
    set tMax := n / (2 * k)
    set mRes := 2 * (n * n / (L * L))
    have hm8 : 8 ≤ m := by
      by_contra hlt
      have h1 : L < 2 ^ 8 := (Nat.log2_lt (by omega : L ≠ 0)).mp (by omega)
      omega
    have hk2 : 2 ≤ k := by
      have h16 := sixteen_one_add_le_pow m hm8
      have hpowm : 2 ^ m ≤ L := Nat.log2_self_le (by omega)
      have hdiv : 2 * (8 * (1 + m)) ≤ L := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr hdiv
    have h1 := countVal_le_graphCode n hn hL256
    have h2 := card_graphCode_le n k tMax mRes (by omega) (by omega)
    have hc_le : countVal n ≤ 2 * (n ^ n * ((tMax + 1) * ((2 * tMax + 1) ^ n *
        (2 ^ ((k + 2) * (n * n / (4 * k))) * (n * n) ^ mRes)))) := h1.trans h2
    have hn_lt : n < 2 ^ (L + 1) := Nat.lt_log2_self
    have hn_le : n ≤ 2 ^ (L + 1) := by omega
    have h2t_le : 2 * tMax + 1 ≤ 2 ^ (L + 1) := by
      have h2t : 2 * tMax ≤ n := by
        have hdiv : (2 * k) * tMax ≤ n := Nat.mul_div_le n (2 * k)
        have hle : 2 * tMax ≤ (2 * k) * tMax := Nat.mul_le_mul_right tMax (by omega : 2 ≤ 2 * k)
        exact hle.trans hdiv
      omega
    have ht1_le : tMax + 1 ≤ 2 ^ (L + 1) := by omega
    have hnn_le : n ^ n ≤ 2 ^ ((L + 1) * n) :=
      (Nat.pow_le_pow_left hn_le n).trans (le_of_eq (Nat.pow_mul 2 (L + 1) n).symm)
    have hba_le : (2 * tMax + 1) ^ n ≤ 2 ^ ((L + 1) * n) :=
      (Nat.pow_le_pow_left h2t_le n).trans (le_of_eq (Nat.pow_mul 2 (L + 1) n).symm)
    have hres_le : (n * n) ^ mRes ≤ 2 ^ (2 * (L + 1) * mRes) := by
      have hn2 : n * n ≤ 2 ^ (2 * (L + 1)) := by
        calc
          n * n ≤ 2 ^ (L + 1) * 2 ^ (L + 1) := Nat.mul_le_mul hn_le hn_le
          _ = 2 ^ ((L + 1) + (L + 1)) := (Nat.pow_add 2 (L + 1) (L + 1)).symm
          _ = 2 ^ (2 * (L + 1)) := by ring_nf
      exact (Nat.pow_le_pow_left hn2 mRes).trans (le_of_eq (Nat.pow_mul 2 (2 * (L + 1)) mRes).symm)
    set E := 1 + (L + 1) * n + (L + 1) + (L + 1) * n +
      (k + 2) * (n * n / (4 * k)) + 2 * (L + 1) * mRes
    have hc_pow : countVal n ≤ 2 ^ E := by
      calc
        countVal n
          ≤ 2 ^ 1 * (2 ^ ((L + 1) * n) * (2 ^ (L + 1) * (2 ^ ((L + 1) * n) *
              (2 ^ ((k + 2) * (n * n / (4 * k))) * 2 ^ (2 * (L + 1) * mRes))))) := by
            have m1 := Nat.mul_le_mul (le_refl (2 ^ ((k + 2) * (n * n / (4 * k))))) hres_le
            have m2 := Nat.mul_le_mul hba_le m1
            have m3 := Nat.mul_le_mul ht1_le m2
            have m4 := Nat.mul_le_mul hnn_le m3
            have m5 := Nat.mul_le_mul (show 2 ≤ 2 ^ 1 by omega) m4
            exact hc_le.trans m5
        _ = 2 ^ E := by
            rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
            congr 1
            dsimp only [E]
            ring
    have hpowL : 2 ^ L ≤ n := Nat.log2_self_le (by omega)
    have h2cube : 2 * L * L * L ≤ 2 ^ (L / 2) := two_cube_le_pow_half hL256
    have hhalf_n : 2 ^ (L / 2) ≤ n :=
      (Nat.pow_le_pow_right (by omega) (by omega : L / 2 ≤ L)).trans hpowL
    have hLL_le_n : 8 * (L + 1) * L ≤ n := by
      have h1 : 8 * (L + 1) * L ≤ 2 * L * L * L := by
        have heq1 : 8 * (L + 1) * L = 8 * (L * L) + 8 * L := by ring
        have heq2 : 2 * L * L * L = (2 * L) * (L * L) := by ring
        have h2L : 9 ≤ 2 * L := by omega
        have hm1 := Nat.mul_le_mul_right (L * L) h2L
        have hLL : 8 * L ≤ L * L := Nat.mul_le_mul_right L (by omega : 8 ≤ L)
        omega
      omega
    have h_overhead : 4 * L * (1 + (L + 1) * n + (L + 1) + (L + 1) * n) ≤ 4 * (n * n) := by
      have h1 : 4 * L * (1 + (L + 1) * n + (L + 1) + (L + 1) * n) ≤
          4 * (8 * (L + 1) * L) * n := by
        have heq1 : 4 * L * (1 + (L + 1) * n + (L + 1) + (L + 1) * n) =
            8 * (L + 1) * L * n + 4 * L * (L + 2) := by ring
        have h2 : 4 * L * (L + 2) ≤ 8 * (L + 1) * L * n := by
          have : 4 * L * (L + 2) ≤ 8 * (L + 1) * L := by
            have a1 : 4 * L * (L + 2) = 4 * L * L + 8 * L := by ring
            have a2 : 8 * (L + 1) * L = 8 * L * L + 8 * L := by ring
            have a3 : 4 * (L * L) ≤ 8 * (L * L) := Nat.mul_le_mul_right _ (by omega)
            have a4 : 4 * L * L = 4 * (L * L) := by ring
            have a5 : 8 * L * L = 8 * (L * L) := by ring
            omega
          exact this.trans (Nat.le_mul_of_pos_right _ (by omega))
        have heq2 : 4 * (8 * (L + 1) * L) * n = 4 * (8 * (L + 1) * L * n) := by ring
        omega
      calc
        4 * L * (1 + (L + 1) * n + (L + 1) + (L + 1) * n)
          ≤ 4 * (8 * (L + 1) * L) * n := h1
        _ = 4 * ((8 * (L + 1) * L) * n) := by ring
        _ ≤ 4 * (n * n) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right n hLL_le_n)
    have h_res : 4 * L * (2 * (L + 1) * mRes) ≤ 32 * (n * n) := by
      have hL1 : L + 1 ≤ 2 * L := by omega
      have h1 : 4 * L * (2 * (L + 1) * mRes) ≤ 4 * L * (2 * (2 * L) * mRes) :=
        Nat.mul_le_mul_left (4 * L) (Nat.mul_le_mul_right mRes (Nat.mul_le_mul_left 2 hL1))
      have h2 : 4 * L * (2 * (2 * L) * mRes) = 32 * ((L * L) * (n * n / (L * L))) := by
        dsimp only [mRes]; ring
      have h3 : (L * L) * (n * n / (L * L)) ≤ n * n := Nat.mul_div_le (n * n) (L * L)
      omega
    have h_cross : 4 * L * ((k + 2) * (n * n / (4 * k))) ≤
        n * n * L + 32 * (n * n) * (1 + m) := by
      have hsplit : 4 * L * ((k + 2) * (n * n / (4 * k))) =
          L * ((4 * k) * (n * n / (4 * k))) + 8 * L * (n * n / (4 * k)) := by ring
      have hmain : L * ((4 * k) * (n * n / (4 * k))) ≤ n * n * L := by
        have h := Nat.mul_div_le (n * n) (4 * k)
        calc
          L * ((4 * k) * (n * n / (4 * k))) ≤ L * (n * n) := Nat.mul_le_mul_left L h
          _ = n * n * L := by ring
      have hL_le_k : L ≤ 16 * (1 + m) * k := by
        have hdiv := Nat.div_add_mod L (8 * (1 + m))
        have hlt := Nat.mod_lt L (by omega : 0 < 8 * (1 + m))
        have hk1 : k + 1 ≤ 2 * k := by omega
        have heq1 : (8 * (1 + m)) * (k + 1) ≤ 16 * (1 + m) * k := by
          have m1 := Nat.mul_le_mul_left (8 * (1 + m)) hk1
          have m2 : (8 * (1 + m)) * (2 * k) = 16 * (1 + m) * k := by ring
          omega
        change (8 * (1 + m)) * k + L % (8 * (1 + m)) = L at hdiv
        have heq2 : (8 * (1 + m)) * (k + 1) = (8 * (1 + m)) * k + 8 * (1 + m) := by ring
        omega
      have herr : 8 * L * (n * n / (4 * k)) ≤ 32 * (n * n) * (1 + m) := by
        calc
          8 * L * (n * n / (4 * k))
            ≤ 8 * (16 * (1 + m) * k) * (n * n / (4 * k)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hL_le_k)
          _ = 32 * (1 + m) * ((4 * k) * (n * n / (4 * k))) := by ring
          _ ≤ 32 * (1 + m) * (n * n) :=
              Nat.mul_le_mul_left (32 * (1 + m)) (Nat.mul_div_le (n * n) (4 * k))
          _ = 32 * (n * n) * (1 + m) := by ring
      omega
    have hE_tot : E * (4 * L) ≤ n ^ 2 * L + 1024 * n ^ 2 * (1 + m) := by
      calc
        E * (4 * L)
          = 4 * L * (1 + (L + 1) * n + (L + 1) + (L + 1) * n) +
            4 * L * ((k + 2) * (n * n / (4 * k))) +
            4 * L * (2 * (L + 1) * mRes) := by dsimp only [E]; ring
        _ ≤ 4 * (n * n) + (n * n * L + 32 * (n * n) * (1 + m)) + 32 * (n * n) :=
            Nat.add_le_add (Nat.add_le_add h_overhead h_cross) h_res
        _ = n ^ 2 * L + 36 * n ^ 2 * 1 + 32 * n ^ 2 * (1 + m) := by ring
        _ ≤ n ^ 2 * L + 36 * n ^ 2 * (1 + m) + 32 * n ^ 2 * (1 + m) := by
            apply Nat.add_le_add_right
            apply Nat.add_le_add_left
            exact Nat.mul_le_mul_left (36 * n ^ 2) (by omega : 1 ≤ 1 + m)
        _ = n ^ 2 * L + 68 * (n ^ 2 * (1 + m)) := by ring
        _ ≤ n ^ 2 * L + 1024 * (n ^ 2 * (1 + m)) := by
            apply Nat.add_le_add_left
            exact Nat.mul_le_mul_right (n ^ 2 * (1 + m)) (by decide : 68 ≤ 1024)
        _ = n ^ 2 * L + 1024 * n ^ 2 * (1 + m) := by ring
    calc
      (countVal n) ^ (4 * L)
        ≤ (2 ^ E) ^ (4 * L) := Nat.pow_le_pow_left hc_pow (4 * L)
      _ = 2 ^ (E * (4 * L)) := (Nat.pow_mul 2 E (4 * L)).symm
      _ ≤ 2 ^ (n ^ 2 * L + 1024 * n ^ 2 * (1 + m)) := Nat.pow_le_pow_right (by omega) hE_tot
  · have hc := countVal_le_two_pow_sq n
    calc
      (countVal n) ^ (4 * L)
        ≤ (2 ^ (n ^ 2)) ^ (4 * L) := Nat.pow_le_pow_left hc (4 * L)
      _ = 2 ^ (n ^ 2 * (4 * L)) := (Nat.pow_mul 2 (n ^ 2) (4 * L)).symm
      _ ≤ 2 ^ (n ^ 2 * L + 1024 * n ^ 2 * (1 + m)) := by
          apply Nat.pow_le_pow_right (by omega)
          have h1 : 4 * L ≤ 1024 * (1 + m) := by omega
          have h2 : n ^ 2 * (4 * L) ≤ n ^ 2 * (1024 * (1 + m)) := Nat.mul_le_mul_left _ h1
          have h3 : n ^ 2 * (1024 * (1 + m)) = 1024 * n ^ 2 * (1 + m) := by ring
          omega

private lemma card_image_filter_univ_congr {α : Type*}
    (ft1 ft2 : Fintype α)
    (de1 de2 : DecidableEq (Finset α))
    (p : α → α → Prop)
    (d1 d2 : ∀ a b, Decidable (p a b)) :
    (@Finset.image α (Finset α) de1
      (fun a => @Finset.filter α (p a) (d1 a) (@Finset.univ α ft1))
      (@Finset.univ α ft1)).card =
    (@Finset.image α (Finset α) de2
      (fun a => @Finset.filter α (p a) (d2 a) (@Finset.univ α ft2))
      (@Finset.univ α ft2)).card := by
  apply congrArg Finset.card
  ext S
  rw [@Finset.mem_image α (Finset α) de1 _ (@Finset.univ α ft1) S,
      @Finset.mem_image α (Finset α) de2 _ (@Finset.univ α ft2) S]
  constructor
  · rintro ⟨a, _, rfl⟩
    refine ⟨a, @Finset.mem_univ α ft2 a, ?_⟩
    ext b
    rw [@Finset.mem_filter α (p a) (d2 a) (@Finset.univ α ft2) b,
        @Finset.mem_filter α (p a) (d1 a) (@Finset.univ α ft1) b]
    exact ⟨fun h => ⟨@Finset.mem_univ α ft1 b, h.2⟩,
           fun h => ⟨@Finset.mem_univ α ft2 b, h.2⟩⟩
  · rintro ⟨a, _, rfl⟩
    refine ⟨a, @Finset.mem_univ α ft1 a, ?_⟩
    ext b
    rw [@Finset.mem_filter α (p a) (d1 a) (@Finset.univ α ft1) b,
        @Finset.mem_filter α (p a) (d2 a) (@Finset.univ α ft2) b]
    exact ⟨fun h => ⟨@Finset.mem_univ α ft2 b, h.2⟩,
           fun h => ⟨@Finset.mem_univ α ft1 b, h.2⟩⟩

private lemma count_eq_countVal (dec : ∀ p : Prop, Decidable p) (n : ℕ) :
    (letI : ∀ p : Prop, Decidable p := dec
     let V := Fin n
     let gs := (Finset.univ : Finset (SimpleGraph V))
     let ok := fun (G : SimpleGraph V) => ∃ f : V → Fin 3,
       ∀ u v, G.Adj u v → f u ≠ f v
     (gs.image (fun G => gs.filter (fun J => ok (G ⊔ J)))).card) = countVal n := by
  dsimp only
  unfold countVal contSet
  exact card_image_filter_univ_congr _ _ _ _ (fun G J => okGraph (G ⊔ J)) _ _

end PEqualNP.Outside.L_lib_3114_aux

theorem PEqualNP.Outside.L_lib_3114 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let count := fun (n : Nat) =>
  let V := Fin n
  let gs := (Finset.univ : Finset (SimpleGraph V))
  let ok := fun (G : SimpleGraph V) => ∃ f : V → Fin 3,
    ∀ u v, G.Adj u v → f u ≠ f v
  (gs.image (fun G => gs.filter (fun J => ok (G ⊔ J)))).card
(∀ n : Nat, 4 ≤ n → 2 ^ ((n/2)*(n-n/2)) ≤ count n) ∧
(∃ C : Nat, ∀ n : Nat, 4 ≤ n →
  let L := Nat.log2 n
  (count n)^(4*L) ≤ 2^(n^2*L + C*n^2*(1+Nat.log2 L))) := by
  have heq : ∀ n : Nat,
      (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
       let V := Fin n
       let gs := (Finset.univ : Finset (SimpleGraph V))
       let ok := fun (G : SimpleGraph V) => ∃ f : V → Fin 3,
         ∀ u v, G.Adj u v → f u ≠ f v
       (gs.image (fun G => gs.filter (fun J => ok (G ⊔ J)))).card) =
      PEqualNP.Outside.L_lib_3114_aux.countVal n :=
    PEqualNP.Outside.L_lib_3114_aux.count_eq_countVal Classical.propDecidable
  refine ⟨fun n hn => ?_, ?_⟩
  · dsimp only
    rw [heq n]
    exact PEqualNP.Outside.L_lib_3114_aux.lower_bound n hn
  · obtain ⟨C, hC⟩ := PEqualNP.Outside.L_lib_3114_aux.upper_bound
    refine ⟨C, fun n hn => ?_⟩
    dsimp only
    rw [heq n]
    exact hC n hn
