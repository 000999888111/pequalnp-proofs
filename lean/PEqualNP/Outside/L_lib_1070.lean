import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1070

def satP (n : ℕ) (A : Finset ((Fin n × Bool) × (Fin n × Bool))) (x : Fin n → Bool) : Prop :=
  ∀ c ∈ A, x c.1.1 ≠ c.1.2 ∨ x c.2.1 ≠ c.2.2

def maj (n : ℕ) (x y z : Fin n → Bool) : Fin n → Bool :=
  fun i => (x i && y i) || (x i && z i) || (y i && z i)

def Edge (n : ℕ) (A : Finset ((Fin n × Bool) × (Fin n × Bool))) (r z : Fin n → Bool)
    (i j : Fin n) : Prop :=
  i < j ∧ z i ≠ r i ∧ z j ≠ r j ∧ ∀ x, satP n A x → x i ≠ r i → x j ≠ r j → x = z

lemma bne3 : ∀ a b r : Bool, a ≠ r → b ≠ r → a = b := by decide

lemma majb : ∀ (a1 a2 a3 b1 b2 b3 p q : Bool), (a1 ≠ p ∨ b1 ≠ q) → (a2 ≠ p ∨ b2 ≠ q) →
    (a3 ≠ p ∨ b3 ≠ q) →
    (((a1 && a2) || (a1 && a3) || (a2 && a3)) ≠ p ∨
      ((b1 && b2) || (b1 && b3) || (b2 && b3)) ≠ q) := by decide

lemma mj12 : ∀ a b c r : Bool, a ≠ r → b ≠ r → ((a && b) || (a && c) || (b && c)) ≠ r := by
  decide

lemma mj13 : ∀ a b c r : Bool, a ≠ r → c ≠ r → ((a && b) || (a && c) || (b && c)) ≠ r := by
  decide

lemma mj23 : ∀ a b c r : Bool, b ≠ r → c ≠ r → ((a && b) || (a && c) || (b && c)) ≠ r := by
  decide

lemma mjeq13 : ∀ a b c : Bool, a = c → ((a && b) || (a && c) || (b && c)) = a := by decide

lemma mjeq23 : ∀ a b c : Bool, b = c → ((a && b) || (a && c) || (b && c)) = b := by decide

lemma maj_sat (n : ℕ) (A : Finset ((Fin n × Bool) × (Fin n × Bool))) (x y z : Fin n → Bool)
    (hx : satP n A x) (hy : satP n A y) (hz : satP n A z) : satP n A (maj n x y z) :=
  fun c hc => majb _ _ _ _ _ _ _ _ (hx c hc) (hy c hc) (hz c hc)

lemma noedge (n : ℕ) (A : Finset ((Fin n × Bool) × (Fin n × Bool))) (r w : Fin n → Bool)
    (u v : Fin n) (hu : w u ≠ r u) (hv : w v ≠ r v)
    (uniq : ∀ x, satP n A x → x u ≠ r u → x v = w v → x = w)
    (hne : ¬ ∃ i j, Edge n A r w i j) : u = v := by
  by_contra huv
  apply hne
  rcases lt_or_gt_of_ne huv with h | h
  · exact ⟨u, v, h, hu, hv, fun x hx h1 h2 => uniq x hx h1 (bne3 _ _ _ h2 hv)⟩
  · exact ⟨v, u, h, hv, hu, fun x hx h2 h1 => uniq x hx h1 (bne3 _ _ _ h2 hv)⟩

theorem core (n : ℕ) (A : Finset ((Fin n × Bool) × (Fin n × Bool))) (r : Fin n → Bool)
    (hr : satP n A r) (S : Finset (Fin n → Bool))
    (hS : ∀ z ∈ S, satP n A z ∧ ∃ B : Finset ((Fin n × Bool) × (Fin n × Bool)),
      ∀ x : Fin n → Bool, (satP n B x ↔ (satP n A x ∧ x ≠ z))) :
    ∃ (E : Finset (Fin n × Fin n)) (word : Fin n × Fin n → (Fin n → Bool)),
      S.card ≤ E.card + (n + 1) ∧
      (∀ e ∈ E, e.1 < e.2 ∧ word e ∈ S ∧
         ∀ x : Fin n → Bool, satP n A x →
             ((x e.1 ≠ r e.1 ∧ x e.2 ≠ r e.2) ↔ x = word e)) ∧
      (∀ e ∈ E, ∀ f ∈ E, word e = word f → e = f) ∧
      ∀ i j k : Fin n, (i, j) ∈ E → (j, k) ∈ E → (i, k) ∉ E := by
  classical
  have W1 : ∀ z ∈ S, z ≠ r → ∃ u v : Fin n, z u ≠ r u ∧
      ∀ x, satP n A x → x u ≠ r u → x v = z v → x = z := by
    intro z hz hzr
    obtain ⟨hzs, B, hB⟩ := hS z hz
    have hnz : ¬ satP n B z := fun h => ((hB z).mp h).2 rfl
    have hrB : satP n B r := (hB r).mpr ⟨hr, fun h => hzr h.symm⟩
    unfold satP at hnz
    push Not at hnz
    obtain ⟨c, hc, hc1, hc2⟩ := hnz
    rcases hrB c hc with h | h
    · have hzu : z c.1.1 ≠ r c.1.1 := by
        rw [hc1]
        exact h.symm
      refine ⟨c.1.1, c.2.1, hzu, ?_⟩
      intro x hx hxu hxv
      by_contra hxz
      have hxB : satP n B x := (hB x).mpr ⟨hx, hxz⟩
      rcases hxB c hc with h' | h'
      · apply h'
        rw [← hc1]
        exact bne3 _ _ _ hxu hzu
      · apply h'
        rw [← hc2]
        exact hxv
    · have hzu : z c.2.1 ≠ r c.2.1 := by
        rw [hc2]
        exact h.symm
      refine ⟨c.2.1, c.1.1, hzu, ?_⟩
      intro x hx hxu hxv
      by_contra hxz
      have hxB : satP n B x := (hB x).mpr ⟨hx, hxz⟩
      rcases hxB c hc with h' | h'
      · apply h'
        rw [← hc1]
        exact hxv
      · apply h'
        rw [← hc2]
        exact bne3 _ _ _ hxu hzu
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin n → Bool),
      T = S.filter (fun z => ∃ i j, Edge n A r z i j) := ⟨_, rfl⟩
  obtain ⟨NT, hNT⟩ : ∃ NT : Finset (Fin n → Bool),
      NT = S.filter (fun z => ¬ ∃ i j, Edge n A r z i j) := ⟨_, rfl⟩
  have hTm : ∀ z, z ∈ T ↔ z ∈ S ∧ ∃ i j, Edge n A r z i j := by
    intro z
    rw [hT, Finset.mem_filter]
  have hNTm : ∀ z, z ∈ NT ↔ z ∈ S ∧ ¬ ∃ i j, Edge n A r z i j := by
    intro z
    rw [hNT, Finset.mem_filter]
  have hcard : T.card + NT.card = S.card := by
    rw [hT, hNT]
    exact Finset.card_filter_add_card_filter_not _
  choose pa pb hE using (fun z : ↥T => ((hTm z.val).mp z.property).2)
  have hTS : ∀ z : ↥T, satP n A z.val := fun z => (hS _ ((hTm _).mp z.property).1).1
  have hinjE : Function.Injective (fun z : ↥T => (pa z, pb z)) := by
    intro z1 z2 h
    have h' : (pa z1, pb z1) = (pa z2, pb z2) := h
    have h1 : pa z1 = pa z2 := (Prod.mk.inj h').1
    have h2 : pb z1 = pb z2 := (Prod.mk.inj h').2
    obtain ⟨-, -, -, hu⟩ := hE z1
    obtain ⟨-, e1, e2, -⟩ := hE z2
    apply Subtype.ext
    exact (hu z2.val (hTS z2) (by rw [h1]; exact e1) (by rw [h2]; exact e2)).symm
  obtain ⟨E, hEdef⟩ : ∃ E : Finset (Fin n × Fin n),
      E = Finset.univ.image (fun z : ↥T => (pa z, pb z)) := ⟨_, rfl⟩
  have hEcard : E.card = T.card := by
    rw [hEdef, Finset.card_image_of_injective _ hinjE, Finset.card_univ, Fintype.card_coe]
  have hEm : ∀ e, e ∈ E ↔ ∃ z : ↥T, (pa z, pb z) = e := by
    intro e
    rw [hEdef]
    simp
  obtain ⟨word, hword⟩ : ∃ word : Fin n × Fin n → (Fin n → Bool),
      ∀ e ∈ E, ∃ z : ↥T, word e = z.val ∧ (pa z, pb z) = e := by
    refine ⟨fun e => if h : ∃ z : ↥T, (pa z, pb z) = e then (Classical.choose h).val else r, ?_⟩
    intro e he
    have h := (hEm e).mp he
    exact ⟨Classical.choose h, by simp only [dif_pos h], Classical.choose_spec h⟩
  have hNTcard : NT.card ≤ n + 1 := by
    have h1 : NT.card - 1 ≤ (NT.erase r).card := Finset.pred_card_le_card_erase
    have h2 : (NT.erase r).card ≤ n := by
      have hw : ∀ z : ↥(NT.erase r), ∃ u v : Fin n, z.val u ≠ r u ∧
          ∀ x, satP n A x → x u ≠ r u → x v = z.val v → x = z.val := by
        intro z
        have hz := Finset.mem_erase.mp z.property
        exact W1 z.val ((hNTm _).mp hz.2).1 hz.1
      choose uf vf hw1 hw2 using hw
      have hinj : Function.Injective uf := by
        intro z z' huu
        apply Subtype.ext
        have hz := Finset.mem_erase.mp z.property
        have hz' := Finset.mem_erase.mp z'.property
        have hne := ((hNTm _).mp hz.2).2
        have hne' := ((hNTm _).mp hz'.2).2
        have hsz := (hS _ ((hNTm _).mp hz.2).1).1
        have hsz' := (hS _ ((hNTm _).mp hz'.2).1).1
        have a1 := hw1 z
        have a1' := hw1 z'
        rw [← huu] at a1'
        have b := hw2 z
        have b' := hw2 z'
        rw [← huu] at b'
        by_cases c1 : z.val (vf z) = r (vf z)
        · by_cases c2 : z'.val (vf z') = r (vf z')
          · have hm := maj_sat n A _ _ _ hsz hsz' hr
            have m1 : maj n z.val z'.val r (uf z) ≠ r (uf z) := mj12 _ _ _ _ a1 a1'
            have e1 : maj n z.val z'.val r = z.val := b _ hm m1 (mjeq13 _ _ _ c1)
            have e2 : maj n z.val z'.val r = z'.val := b' _ hm m1 (mjeq23 _ _ _ c2)
            exact e1.symm.trans e2
          · have huv : uf z = vf z' := noedge n A r z'.val (uf z) (vf z') a1' c2 b' hne'
            exact b' z.val hsz a1 (by rw [← huv]; exact bne3 _ _ _ a1 a1')
        · have huv : uf z = vf z := noedge n A r z.val (uf z) (vf z) a1 c1 b hne
          exact (b z'.val hsz' a1' (by rw [← huv]; exact bne3 _ _ _ a1' a1)).symm
      have h3 := Fintype.card_le_of_injective uf hinj
      rw [Fintype.card_coe, Fintype.card_fin] at h3
      exact h3
    omega
  refine ⟨E, word, by omega, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨z, hwz, hze⟩ := hword e he
    obtain ⟨hlt, e1, e2, hu⟩ := hE z
    have h1 : pa z = e.1 := by rw [← hze]
    have h2 : pb z = e.2 := by rw [← hze]
    rw [h1, h2] at hlt hu
    rw [h1] at e1
    rw [h2] at e2
    refine ⟨hlt, by rw [hwz]; exact ((hTm _).mp z.property).1, ?_⟩
    intro x hx
    rw [hwz]
    constructor
    · rintro ⟨g1, g2⟩
      exact hu x hx g1 g2
    · intro hxz
      rw [hxz]
      exact ⟨e1, e2⟩
  · intro e he f hf hwf
    obtain ⟨z1, hw1, hz1⟩ := hword e he
    obtain ⟨z2, hw2, hz2⟩ := hword f hf
    have hzz : z1 = z2 := Subtype.ext (by rw [← hw1, ← hw2]; exact hwf)
    rw [← hz1, ← hz2, hzz]
  · intro i j k h1 h2 h3
    obtain ⟨z1, hz1⟩ := (hEm _).mp h1
    obtain ⟨z2, hz2⟩ := (hEm _).mp h2
    obtain ⟨z3, hz3⟩ := (hEm _).mp h3
    have E1 := hE z1
    have E2 := hE z2
    have E3 := hE z3
    rw [(Prod.mk.inj hz1).1, (Prod.mk.inj hz1).2] at E1
    rw [(Prod.mk.inj hz2).1, (Prod.mk.inj hz2).2] at E2
    rw [(Prod.mk.inj hz3).1, (Prod.mk.inj hz3).2] at E3
    obtain ⟨l1, a1, a2, u1⟩ := E1
    obtain ⟨l2, b1, b2, u2⟩ := E2
    obtain ⟨l3, c1, c2, u3⟩ := E3
    have hm := maj_sat n A _ _ _ (hTS z1) (hTS z2) (hTS z3)
    have mi : maj n z1.val z2.val z3.val i ≠ r i := mj13 _ _ _ _ a1 c1
    have mj : maj n z1.val z2.val z3.val j ≠ r j := mj12 _ _ _ _ a2 b1
    have mk : maj n z1.val z2.val z3.val k ≠ r k := mj23 _ _ _ _ b2 c2
    have e1 := u1 _ hm mi mj
    have e2 := u2 _ hm mj mk
    have hzz : z1 = z2 := Subtype.ext (e1.symm.trans e2)
    rw [hzz] at hz1
    have hpair := hz1.symm.trans hz2
    exact absurd (Prod.mk.inj hpair).1 (ne_of_lt l1)

theorem main : let W := fun n : ℕ => Fin n → Bool
  let F := fun n : ℕ => Finset ((Fin n × Bool) × (Fin n × Bool))
  let sat := fun (n : ℕ) (A : F n) (x : W n) =>
    ∀ c ∈ A, x c.1.1 ≠ c.1.2 ∨ x c.2.1 ≠ c.2.2
  ∀ (n : ℕ) (A : F n) (r : W n), sat n A r → ∀ S : Finset (W n),
    (∀ z ∈ S, sat n A z ∧ ∃ B : F n, ∀ x : W n,
      (sat n B x ↔ (sat n A x ∧ x ≠ z))) →
    ∃ (E : Finset (Fin n × Fin n)) (word : Fin n × Fin n → W n),
      S.card ≤ E.card + (n + 1) ∧
      (∀ e ∈ E, e.1 < e.2 ∧ word e ∈ S ∧
         ∀ x : W n, sat n A x →
             ((x e.1 ≠ r e.1 ∧ x e.2 ≠ r e.2) ↔ x = word e)) ∧
      (∀ e ∈ E, ∀ f ∈ E, word e = word f → e = f) ∧
      ∀ i j k : Fin n, (i, j) ∈ E → (j, k) ∈ E → (i, k) ∉ E := by
  intro W F sat n A r hr S hS
  exact core n A r hr S hS

end PEqualNP.Outside.L_lib_1070

theorem PEqualNP.Outside.L_lib_1070 : let W := fun n : ℕ => Fin n → Bool
  let F := fun n : ℕ => Finset ((Fin n × Bool) × (Fin n × Bool))
  let sat := fun (n : ℕ) (A : F n) (x : W n) =>
    ∀ c ∈ A, x c.1.1 ≠ c.1.2 ∨ x c.2.1 ≠ c.2.2
  ∀ (n : ℕ) (A : F n) (r : W n), sat n A r → ∀ S : Finset (W n),
    (∀ z ∈ S, sat n A z ∧ ∃ B : F n, ∀ x : W n,
      (sat n B x ↔ (sat n A x ∧ x ≠ z))) →
    ∃ (E : Finset (Fin n × Fin n)) (word : Fin n × Fin n → W n),
      S.card ≤ E.card + (n + 1) ∧
      (∀ e ∈ E, e.1 < e.2 ∧ word e ∈ S ∧
         ∀ x : W n, sat n A x →
             ((x e.1 ≠ r e.1 ∧ x e.2 ≠ r e.2) ↔ x = word e)) ∧
      (∀ e ∈ E, ∀ f ∈ E, word e = word f → e = f) ∧
      ∀ i j k : Fin n, (i, j) ∈ E → (j, k) ∈ E → (i, k) ∉ E :=
  PEqualNP.Outside.L_lib_1070.main
