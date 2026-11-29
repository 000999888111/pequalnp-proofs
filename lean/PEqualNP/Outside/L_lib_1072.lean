import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1072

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

def nb (n : ℕ) (E0 : Finset (Fin n × Fin n)) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => (v, u) ∈ E0 ∨ (u, v) ∈ E0)

lemma mem_nb (n : ℕ) (E0 : Finset (Fin n × Fin n)) (v u : Fin n) :
    u ∈ nb n E0 v ↔ ((v, u) ∈ E0 ∨ (u, v) ∈ E0) := by
  unfold nb
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma tri (n : ℕ) (E0 : Finset (Fin n × Fin n)) (hlt : ∀ e ∈ E0, e.1 < e.2)
    (htri : ∀ i j k : Fin n, (i, j) ∈ E0 → (j, k) ∈ E0 → (i, k) ∉ E0) (v u w : Fin n)
    (h1 : u ∈ nb n E0 v) (h2 : w ∈ nb n E0 u) : w ∉ nb n E0 v := by
  intro h3
  rw [mem_nb] at h1 h2 h3
  rcases h1 with a | a <;> rcases h2 with b | b <;> rcases h3 with c | c <;>
  first
  | exact htri _ _ _ a b c
  | exact htri _ _ _ a c b
  | exact htri _ _ _ b a c
  | exact htri _ _ _ b c a
  | exact htri _ _ _ c a b
  | exact htri _ _ _ c b a
  | exact absurd ((hlt _ a).trans ((hlt _ b).trans (hlt _ c))) (lt_irrefl _)
  | exact absurd ((hlt _ a).trans ((hlt _ c).trans (hlt _ b))) (lt_irrefl _)

lemma nb_card (n : ℕ) (E0 : Finset (Fin n × Fin n)) (v : Fin n) :
    (nb n E0 v).card = ∑ u : Fin n, if ((v, u) ∈ E0 ∨ (u, v) ∈ E0) then 1 else 0 := by
  unfold nb
  rw [Finset.card_filter]

lemma mem_sw (n : ℕ) (E0 : Finset (Fin n × Fin n)) (a b : Fin n) :
    (a, b) ∈ E0.image Prod.swap ↔ (b, a) ∈ E0 := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨c, d⟩, h, e⟩
    have e1 := Prod.mk.inj e
    rw [← e1.1, ← e1.2]
    exact h
  · intro h
    exact ⟨(b, a), h, rfl⟩

lemma deg_sum (n : ℕ) (E0 : Finset (Fin n × Fin n)) (hlt : ∀ e ∈ E0, e.1 < e.2) :
    ∑ v, (nb n E0 v).card = 2 * E0.card := by
  have hd : Disjoint E0 (E0.image Prod.swap) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    have h3 := (mem_sw n E0 a b).mp h2
    exact absurd ((hlt _ h1).trans (hlt _ h3)) (lt_irrefl _)
  calc ∑ v, (nb n E0 v).card
      = ∑ v : Fin n, ∑ u : Fin n, (if ((v, u) ∈ E0 ∨ (u, v) ∈ E0) then 1 else 0) :=
        Finset.sum_congr rfl (fun v _ => nb_card n E0 v)
    _ = ∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
          (if ((p.1, p.2) ∈ E0 ∨ (p.2, p.1) ∈ E0) then 1 else 0) :=
        (Finset.sum_product' _ _ _).symm
    _ = (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
          (fun p => (p.1, p.2) ∈ E0 ∨ (p.2, p.1) ∈ E0)).card := (Finset.card_filter _ _).symm
    _ = (E0 ∪ E0.image Prod.swap).card := by
        congr 1
        ext ⟨a, b⟩
        rw [Finset.mem_filter, Finset.mem_union, mem_sw]
        exact ⟨fun h => h.2, fun h =>
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h⟩⟩
    _ = 2 * E0.card := by
        rw [Finset.card_union_eq_card_add_card.mpr hd,
          Finset.card_image_of_injective _ Prod.swap_injective, two_mul]

def cutE (n : ℕ) (E0 : Finset (Fin n × Fin n)) (v : Fin n) : Finset (Fin n × Fin n) :=
  ((nb n E0 v) ×ˢ (Finset.univ : Finset (Fin n))).filter
    (fun p => (p.1, p.2) ∈ E0 ∨ (p.2, p.1) ∈ E0)

lemma cutE_card (n : ℕ) (E0 : Finset (Fin n × Fin n)) (v : Fin n) :
    (cutE n E0 v).card = ∑ u ∈ nb n E0 v, (nb n E0 u).card := by
  calc (cutE n E0 v).card
      = ∑ p ∈ (nb n E0 v) ×ˢ (Finset.univ : Finset (Fin n)),
          (if ((p.1, p.2) ∈ E0 ∨ (p.2, p.1) ∈ E0) then 1 else 0) := Finset.card_filter _ _
    _ = ∑ u ∈ nb n E0 v, ∑ w : Fin n, (if ((u, w) ∈ E0 ∨ (w, u) ∈ E0) then 1 else 0) :=
        Finset.sum_product' (nb n E0 v) Finset.univ
          (fun u w : Fin n => if ((u, w) ∈ E0 ∨ (w, u) ∈ E0) then 1 else 0)
    _ = ∑ u ∈ nb n E0 v, (nb n E0 u).card :=
        Finset.sum_congr rfl (fun u _ => (nb_card n E0 u).symm)

lemma sum_cut (n : ℕ) (E0 : Finset (Fin n × Fin n)) :
    ∑ v, (cutE n E0 v).card = ∑ u, (nb n E0 u).card * (nb n E0 u).card := by
  have e1 : ∀ v, (cutE n E0 v).card = ∑ u : Fin n,
      if ((v, u) ∈ E0 ∨ (u, v) ∈ E0) then (nb n E0 u).card else 0 := by
    intro v
    rw [cutE_card]
    exact Finset.sum_filter _ _
  have e2 : ∀ u, ∑ v : Fin n, (if ((v, u) ∈ E0 ∨ (u, v) ∈ E0) then (nb n E0 u).card else 0)
      = (nb n E0 u).card * (nb n E0 u).card := by
    intro u
    have hf : Finset.univ.filter (fun v : Fin n => (v, u) ∈ E0 ∨ (u, v) ∈ E0) = nb n E0 u := by
      ext v
      rw [Finset.mem_filter, mem_nb]
      exact ⟨fun h => h.2.symm, fun h => ⟨Finset.mem_univ _, h.symm⟩⟩
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hf]
  calc ∑ v, (cutE n E0 v).card
      = ∑ v : Fin n, ∑ u : Fin n,
          (if ((v, u) ∈ E0 ∨ (u, v) ∈ E0) then (nb n E0 u).card else 0) :=
        Finset.sum_congr rfl (fun v _ => e1 v)
    _ = ∑ u : Fin n, ∑ v : Fin n,
          (if ((v, u) ∈ E0 ∨ (u, v) ∈ E0) then (nb n E0 u).card else 0) := Finset.sum_comm
    _ = ∑ u, (nb n E0 u).card * (nb n E0 u).card :=
        Finset.sum_congr rfl (fun u _ => e2 u)

lemma arith2 (m c N : ℕ) (hN : 0 < N) (h : 4 * m * m ≤ N * c) : 2 * m ≤ c + N / 4 := by
  have key : 8 * m ≤ 4 * c + N := by
    by_contra hc
    have h1 : 4 * c + N + 1 ≤ 8 * m := by omega
    have h2 : (4 * c + N + 1) * N ≤ 8 * m * N := Nat.mul_le_mul_right N h1
    have h3 : (8 * m * N : ℤ) ≤ 16 * m * m + N * N := by
      nlinarith [sq_nonneg ((4 * m : ℤ) - N)]
    have h3' : 8 * m * N ≤ 16 * m * m + N * N := by exact_mod_cast h3
    nlinarith [h2, h3', h, hN]
  omega

theorem cut (n : ℕ) (E0 : Finset (Fin n × Fin n)) (hlt : ∀ e ∈ E0, e.1 < e.2)
    (htri : ∀ i j k : Fin n, (i, j) ∈ E0 → (j, k) ∈ E0 → (i, k) ∉ E0) :
    ∃ (L : Finset (Fin n)) (E : Finset (Fin n × Fin n)),
      2 * E0.card ≤ E.card + n * n / 4 ∧ E.card ≤ E0.card ∧
      ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∉ L ∧ (e ∈ E0 ∨ (e.2, e.1) ∈ E0) := by
  rcases Finset.eq_empty_or_nonempty E0 with h0 | ⟨e0, he0⟩
  · refine ⟨∅, ∅, ?_, ?_, ?_⟩
    · rw [h0]
      simp
    · simp
    · intro e he
      simp at he
  have hprop : ∀ v, ∀ e ∈ cutE n E0 v,
      e.1 ∈ nb n E0 v ∧ e.2 ∉ nb n E0 v ∧ (e ∈ E0 ∨ (e.2, e.1) ∈ E0) := by
    intro v e he
    unfold cutE at he
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
    have h3 := (Finset.mem_product.mp h1).1
    exact ⟨h3, tri n E0 hlt htri v e.1 e.2 h3 ((mem_nb n E0 e.1 e.2).mpr h2), h2⟩
  have hle : ∀ v, (cutE n E0 v).card ≤ E0.card := by
    intro v
    apply Finset.card_le_card_of_injOn (fun e => if e ∈ E0 then e else (e.2, e.1))
    · intro e he
      obtain ⟨-, -, h⟩ := hprop v e (Finset.mem_coe.mp he)
      show (if e ∈ E0 then e else (e.2, e.1)) ∈ E0
      by_cases hc : e ∈ E0
      · rw [if_pos hc]
        exact hc
      · rw [if_neg hc]
        exact h.resolve_left hc
    · intro e he f hf hef
      obtain ⟨a1, a2, a3⟩ := hprop v e (Finset.mem_coe.mp he)
      obtain ⟨b1, b2, b3⟩ := hprop v f (Finset.mem_coe.mp hf)
      have hef' : (if e ∈ E0 then e else (e.2, e.1)) = (if f ∈ E0 then f else (f.2, f.1)) := hef
      by_cases hc : e ∈ E0 <;> by_cases hd : f ∈ E0
      · rw [if_pos hc, if_pos hd] at hef'
        exact hef'
      · rw [if_pos hc, if_neg hd] at hef'
        have h5 : e.1 = f.2 := congrArg Prod.fst hef'
        rw [h5] at a1
        exact absurd a1 b2
      · rw [if_neg hc, if_pos hd] at hef'
        have h5 : e.2 = f.1 := congrArg Prod.fst hef'
        rw [h5] at a2
        exact absurd b1 a2
      · rw [if_neg hc, if_neg hd] at hef'
        exact Prod.ext (congrArg Prod.snd hef') (congrArg Prod.fst hef')
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨e0.1, Finset.mem_univ _⟩
  obtain ⟨v, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun v => (cutE n E0 v).card) hne
  refine ⟨nb n E0 v, cutE n E0 v, ?_, hle v, hprop v⟩
  have s1 := sum_cut n E0
  have s2 := deg_sum n E0 hlt
  have s3 : (∑ u, (nb n E0 u).card) ^ 2 ≤
      (Finset.univ : Finset (Fin n)).card * ∑ u, (nb n E0 u).card ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [Finset.card_univ, Fintype.card_fin, s2] at s3
  have s4 : ∑ v', (cutE n E0 v').card ≤ n * (cutE n E0 v).card := by
    have h := Finset.sum_le_card_nsmul Finset.univ (fun v' => (cutE n E0 v').card) _
      (fun v' hv' => hmax v' hv')
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    exact h
  have s5 : ∑ u, (nb n E0 u).card ^ 2 = ∑ u, (nb n E0 u).card * (nb n E0 u).card :=
    Finset.sum_congr rfl (fun u _ => sq _)
  rw [s5, ← s1] at s3
  have s6 : 4 * E0.card * E0.card ≤ n * n * (cutE n E0 v).card := by
    calc 4 * E0.card * E0.card = (2 * E0.card) ^ 2 := by ring
      _ ≤ n * ∑ v', (cutE n E0 v').card := s3
      _ ≤ n * (n * (cutE n E0 v).card) := Nat.mul_le_mul_left n s4
      _ = n * n * (cutE n E0 v).card := by ring
  have hn : 0 < n * n := Nat.mul_pos (Fin.pos e0.1) (Fin.pos e0.1)
  exact arith2 E0.card (cutE n E0 v).card (n * n) hn s6

theorem upper (n : ℕ) (A : Finset ((Fin n × Bool) × (Fin n × Bool)))
    (S : Finset (Fin n → Bool)) (hS1 : ∀ z ∈ S, satP n A z)
    (hS2 : ∀ D : Finset (Fin n → Bool), D ⊆ S →
      ∃ B : Finset ((Fin n × Bool) × (Fin n × Bool)),
        ∀ x : Fin n → Bool, (satP n B x ↔ (satP n A x ∧ x ∉ D)))
    (r : Fin n → Bool) (hr : satP n A r) :
    ∃ (L : Finset (Fin n)) (E : Finset (Fin n × Fin n)) (word : Fin n × Fin n → (Fin n → Bool)),
      2 * S.card ≤ E.card + n * n / 4 + 2 * (n + 1) ∧ S.card ≤ n * n / 4 + (n + 1) ∧
      (∀ e ∈ E, e.1 ∈ L ∧ e.2 ∉ L ∧ word e ∈ S ∧
         ∀ x : Fin n → Bool, satP n A x →
           ((x e.1 ≠ r e.1 ∧ x e.2 ≠ r e.2) ↔ x = word e)) ∧
      (∀ e ∈ E, ∀ f ∈ E, word e = word f → e = f) := by
  classical
  have hS : ∀ z ∈ S, satP n A z ∧ ∃ B : Finset ((Fin n × Bool) × (Fin n × Bool)),
      ∀ x : Fin n → Bool, (satP n B x ↔ (satP n A x ∧ x ≠ z)) := by
    intro z hz
    refine ⟨hS1 z hz, ?_⟩
    obtain ⟨B, hB⟩ := hS2 {z} (Finset.singleton_subset_iff.mpr hz)
    refine ⟨B, fun x => ?_⟩
    rw [hB x, Finset.mem_singleton]
  obtain ⟨E0, word, hc, hE, hinj, htri⟩ := core n A r hr S hS
  obtain ⟨L, E, c1, c2, c3⟩ := cut n E0 (fun e he => (hE e he).1) htri
  obtain ⟨w', hw'⟩ : ∃ w' : Fin n × Fin n → (Fin n → Bool),
      ∀ e, w' e = if e ∈ E0 then word e else word (e.2, e.1) := ⟨_, fun e => rfl⟩
  refine ⟨L, E, w', ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · intro e he
    obtain ⟨a1, a2, a3⟩ := c3 e he
    refine ⟨a1, a2, ?_⟩
    rw [hw' e]
    by_cases hc' : e ∈ E0
    · rw [if_pos hc']
      exact ⟨(hE e hc').2.1, (hE e hc').2.2⟩
    · rw [if_neg hc']
      have h := a3.resolve_left hc'
      exact ⟨(hE _ h).2.1, fun x hx => and_comm.trans ((hE _ h).2.2 x hx)⟩
  · intro e he f hf hef
    obtain ⟨a1, a2, a3⟩ := c3 e he
    obtain ⟨b1, b2, b3⟩ := c3 f hf
    rw [hw' e, hw' f] at hef
    by_cases hc' : e ∈ E0 <;> by_cases hd : f ∈ E0
    · rw [if_pos hc', if_pos hd] at hef
      exact hinj e hc' f hd hef
    · rw [if_pos hc', if_neg hd] at hef
      have h := hinj e hc' _ (b3.resolve_left hd) hef
      have h5 : e.1 = f.2 := congrArg Prod.fst h
      rw [h5] at a1
      exact absurd a1 b2
    · rw [if_neg hc', if_pos hd] at hef
      have h := hinj _ (a3.resolve_left hc') f hd hef
      have h5 : e.2 = f.1 := congrArg Prod.fst h
      rw [h5] at a2
      exact absurd b1 a2
    · rw [if_neg hc', if_neg hd] at hef
      have h := hinj _ (a3.resolve_left hc') _ (b3.resolve_left hd) hef
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

def wrd (n : ℕ) (p : Fin n × Fin n) : Fin n → Bool := fun t => decide (t = p.1 ∨ t = p.2)

lemma wrd_true (n : ℕ) (p : Fin n × Fin n) (t : Fin n) :
    wrd n p t = true ↔ (t = p.1 ∨ t = p.2) := by
  unfold wrd
  exact decide_eq_true_iff

lemma half_mul (n : ℕ) : n / 2 * (n - n / 2) = n * n / 4 := by
  rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · have a : 2 * q / 2 = q := by omega
    have b : 2 * q - q = q := by omega
    rw [a, b]
    have c : 2 * q * (2 * q) = 4 * (q * q) := by ring
    rw [c]
    omega
  · have a : (2 * q + 1) / 2 = q := by omega
    have b : 2 * q + 1 - q = q + 1 := by omega
    rw [a, b]
    have c : (2 * q + 1) * (2 * q + 1) = 4 * (q * q + q) + 1 := by ring
    have d : q * (q + 1) = q * q + q := by ring
    rw [c, d]
    omega

theorem exist (n : ℕ) : ∃ (A : Finset ((Fin n × Bool) × (Fin n × Bool)))
    (S : Finset (Fin n → Bool)),
    ((∀ z ∈ S, satP n A z) ∧ ∀ D : Finset (Fin n → Bool), D ⊆ S →
      ∃ B : Finset ((Fin n × Bool) × (Fin n × Bool)),
        ∀ x : Fin n → Bool, (satP n B x ↔ (satP n A x ∧ x ∉ D))) ∧ S.card = n * n / 4 := by
  classical
  obtain ⟨h, hh⟩ : ∃ h, h = n / 2 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset ((Fin n × Bool) × (Fin n × Bool)), ∀ c, c ∈ A ↔
      (c.1.2 = true ∧ c.2.2 = true ∧ c.1.1 ≠ c.2.1 ∧ (c.1.1.val < h ↔ c.2.1.val < h)) :=
    ⟨Finset.univ.filter (fun c : (Fin n × Bool) × (Fin n × Bool) =>
      c.1.2 = true ∧ c.2.2 = true ∧ c.1.1 ≠ c.2.1 ∧ (c.1.1.val < h ↔ c.2.1.val < h)),
      fun c => by
        rw [Finset.mem_filter]
        exact ⟨fun a => a.2, fun a => ⟨Finset.mem_univ _, a⟩⟩⟩
  have satA : ∀ x : Fin n → Bool, satP n A x ↔ ∀ i j : Fin n, i ≠ j →
      (i.val < h ↔ j.val < h) → ¬ (x i = true ∧ x j = true) := by
    intro x
    unfold satP
    constructor
    · intro hx i j hij hs hb
      rcases hx ((i, true), (j, true)) ((hA _).mpr ⟨rfl, rfl, hij, hs⟩) with h1 | h1
      · exact h1 hb.1
      · exact h1 hb.2
    · intro hx c hc
      obtain ⟨c1, c2, c3, c4⟩ := (hA c).mp hc
      by_contra hcon
      obtain ⟨d1, d2⟩ := not_or.mp hcon
      exact hx c.1.1 c.2.1 c3 c4 ⟨(not_not.mp d1).trans c1, (not_not.mp d2).trans c2⟩
  obtain ⟨P, hP, hPc⟩ : ∃ P : Finset (Fin n × Fin n),
      (∀ p, p ∈ P ↔ (p.1.val < h ∧ ¬ p.2.val < h)) ∧ P.card = n * n / 4 := by
    refine ⟨(Finset.univ.filter (fun i : Fin n => i.val < h)) ×ˢ
      (Finset.univ.filter (fun i : Fin n => ¬ i.val < h)), fun p => ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      exact ⟨fun a => ⟨a.1.2, a.2.2⟩, fun a => ⟨⟨Finset.mem_univ _, a.1⟩, ⟨Finset.mem_univ _, a.2⟩⟩⟩
    · have cL : (Finset.univ.filter (fun i : Fin n => i.val < h)).card = h := by
        rw [Fin.card_filter_val_lt]
        omega
      have cR : (Finset.univ.filter (fun i : Fin n => ¬ i.val < h)).card = n - h := by
        have h1 := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (fun i : Fin n => i.val < h)
        rw [cL, Finset.card_univ, Fintype.card_fin] at h1
        omega
      rw [Finset.card_product, cL, cR, hh]
      exact half_mul n
  have w1 : ∀ p ∈ P, satP n A (wrd n p) := by
    intro p hp
    have hp' := (hP p).mp hp
    rw [satA]
    intro i j hij hs hb
    have hi := (wrd_true n p i).mp hb.1
    have hj := (wrd_true n p j).mp hb.2
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact hij (hi.trans hj.symm)
    · rw [hi, hj] at hs
      exact hp'.2 (hs.mp hp'.1)
    · rw [hi, hj] at hs
      exact hp'.2 (hs.mpr hp'.1)
    · exact hij (hi.trans hj.symm)
  have w2 : ∀ x : Fin n → Bool, satP n A x → ∀ p ∈ P, x p.1 = true → x p.2 = true →
      x = wrd n p := by
    intro x hsat p hp hx1 hx2
    have hp' := (hP p).mp hp
    funext t
    by_cases ht : t = p.1 ∨ t = p.2
    · rw [(wrd_true n p t).mpr ht]
      rcases ht with ht | ht
      · rw [ht]
        exact hx1
      · rw [ht]
        exact hx2
    · have hwf : wrd n p t = false := by
        cases hv : wrd n p t
        · rfl
        · exact absurd ((wrd_true n p t).mp hv) ht
      rw [hwf]
      cases hv : x t
      · rfl
      · exfalso
        by_cases hs : t.val < h
        · exact (satA x).mp hsat t p.1 (fun e => ht (Or.inl e))
            ⟨fun _ => hp'.1, fun _ => hs⟩ ⟨hv, hx1⟩
        · exact (satA x).mp hsat t p.2 (fun e => ht (Or.inr e))
            ⟨fun a => absurd a hs, fun a => absurd a hp'.2⟩ ⟨hv, hx2⟩
  have w3 : ∀ p ∈ P, ∀ q ∈ P, wrd n p = wrd n q → p = q := by
    intro p hp q hq hpq
    have hp' := (hP p).mp hp
    have hq' := (hP q).mp hq
    have e1 : wrd n q p.1 = true := by
      rw [← hpq]
      exact (wrd_true n p p.1).mpr (Or.inl rfl)
    have e2 : wrd n q p.2 = true := by
      rw [← hpq]
      exact (wrd_true n p p.2).mpr (Or.inr rfl)
    have f1 : p.1 = q.1 := by
      rcases (wrd_true n q p.1).mp e1 with a | a
      · exact a
      · exfalso
        have h1 := hp'.1
        rw [a] at h1
        exact hq'.2 h1
    have f2 : p.2 = q.2 := by
      rcases (wrd_true n q p.2).mp e2 with a | a
      · exfalso
        have h1 := hp'.2
        rw [a] at h1
        exact h1 hq'.1
      · exact a
    exact Prod.ext f1 f2
  refine ⟨A, P.image (wrd n), ⟨?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    exact w1 p hp
  · intro D hD
    refine ⟨A ∪ (P.filter (fun p => wrd n p ∈ D)).image
      (fun p => ((p.1, true), (p.2, true))), fun x => ?_⟩
    constructor
    · intro hB
      have hAx : satP n A x := fun c hc => hB c (Finset.mem_union_left _ hc)
      refine ⟨hAx, fun hxD => ?_⟩
      obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp (hD hxD)
      rw [← hpx] at hxD
      have hc : ((p.1, true), (p.2, true)) ∈ A ∪ (P.filter (fun p => wrd n p ∈ D)).image
          (fun p => ((p.1, true), (p.2, true))) :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hxD⟩, rfl⟩)
      have hB' := hB _ hc
      rw [← hpx] at hB'
      rcases hB' with h1 | h1
      · exact h1 ((wrd_true n p p.1).mpr (Or.inl rfl))
      · exact h1 ((wrd_true n p p.2).mpr (Or.inr rfl))
    · rintro ⟨hAx, hxD⟩ c hc
      rcases Finset.mem_union.mp hc with h1 | h1
      · exact hAx c h1
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨hpP, hpD⟩ := Finset.mem_filter.mp hp
        by_contra hcon
        obtain ⟨d1, d2⟩ := not_or.mp hcon
        have hxw := w2 x hAx p hpP (not_not.mp d1) (not_not.mp d2)
        rw [hxw] at hxD
        exact hxD hpD
  · rw [Finset.card_image_of_injOn (fun p hp q hq hpq =>
      w3 p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq) hpq)]
    exact hPc

theorem core72 (n : ℕ) :
    (∃ (A : Finset ((Fin n × Bool) × (Fin n × Bool))) (S : Finset (Fin n → Bool)),
      ((∀ z ∈ S, satP n A z) ∧ ∀ D : Finset (Fin n → Bool), D ⊆ S →
        ∃ B : Finset ((Fin n × Bool) × (Fin n × Bool)),
          ∀ x : Fin n → Bool, (satP n B x ↔ (satP n A x ∧ x ∉ D))) ∧ S.card = n * n / 4) ∧
    ∀ (A : Finset ((Fin n × Bool) × (Fin n × Bool))) (S : Finset (Fin n → Bool)),
      ((∀ z ∈ S, satP n A z) ∧ ∀ D : Finset (Fin n → Bool), D ⊆ S →
        ∃ B : Finset ((Fin n × Bool) × (Fin n × Bool)),
          ∀ x : Fin n → Bool, (satP n B x ↔ (satP n A x ∧ x ∉ D))) →
      S.card ≤ n * n / 4 + (n + 1) ∧
      ∀ r : Fin n → Bool, satP n A r →
        ∃ (L : Finset (Fin n)) (E : Finset (Fin n × Fin n))
          (word : Fin n × Fin n → (Fin n → Bool)),
          2 * S.card ≤ E.card + n * n / 4 + 2 * (n + 1) ∧
          (∀ e ∈ E, e.1 ∈ L ∧ e.2 ∉ L ∧ word e ∈ S ∧
             ∀ x : Fin n → Bool, satP n A x →
             ((x e.1 ≠ r e.1 ∧ x e.2 ≠ r e.2) ↔ x = word e)) ∧
          (∀ e ∈ E, ∀ f ∈ E, word e = word f → e = f) := by
  refine ⟨exist n, fun A S hsw => ⟨?_, fun r hr => ?_⟩⟩
  · rcases Finset.eq_empty_or_nonempty S with h | ⟨z, hz⟩
    · rw [h]
      simp
    · obtain ⟨L, E, word, -, h2, -⟩ := upper n A S hsw.1 hsw.2 z (hsw.1 z hz)
      exact h2
  · obtain ⟨L, E, word, h1, -, h3, h4⟩ := upper n A S hsw.1 hsw.2 r hr
    exact ⟨L, E, word, h1, h3, h4⟩

theorem main : let W := fun n : ℕ => Fin n → Bool
  let F := fun n : ℕ => Finset ((Fin n × Bool) × (Fin n × Bool))
  let sat := fun (n : ℕ) (A : F n) (x : W n) =>
    ∀ c ∈ A, x c.1.1 ≠ c.1.2 ∨ x c.2.1 ≠ c.2.2
  let switches := fun (n : ℕ) (A : F n) (S : Finset (W n)) =>
    (∀ z ∈ S, sat n A z) ∧
    ∀ D : Finset (W n), D ⊆ S → ∃ B : F n, ∀ x : W n,
      (sat n B x ↔ (sat n A x ∧ x ∉ D))
  ∀ n : ℕ,
    (∃ (A : F n) (S : Finset (W n)), switches n A S ∧ S.card = n * n / 4) ∧
    ∀ (A : F n) (S : Finset (W n)), switches n A S →
      S.card ≤ n * n / 4 + (n + 1) ∧
      ∀ r : W n, sat n A r →
        ∃ (L : Finset (Fin n)) (E : Finset (Fin n × Fin n)) (word : Fin n × Fin n → W n),
          2 * S.card ≤ E.card + n * n / 4 + 2 * (n + 1) ∧
          (∀ e ∈ E, e.1 ∈ L ∧ e.2 ∉ L ∧ word e ∈ S ∧
             ∀ x : W n, sat n A x →
             ((x e.1 ≠ r e.1 ∧ x e.2 ≠ r e.2) ↔ x = word e)) ∧
          (∀ e ∈ E, ∀ f ∈ E, word e = word f → e = f) := by
  intro W F sat0 sw n
  exact core72 n

end PEqualNP.Outside.L_lib_1072

theorem PEqualNP.Outside.L_lib_1072 : let W := fun n : ℕ => Fin n → Bool
  let F := fun n : ℕ => Finset ((Fin n × Bool) × (Fin n × Bool))
  let sat := fun (n : ℕ) (A : F n) (x : W n) =>
    ∀ c ∈ A, x c.1.1 ≠ c.1.2 ∨ x c.2.1 ≠ c.2.2
  let switches := fun (n : ℕ) (A : F n) (S : Finset (W n)) =>
    (∀ z ∈ S, sat n A z) ∧
    ∀ D : Finset (W n), D ⊆ S → ∃ B : F n, ∀ x : W n,
      (sat n B x ↔ (sat n A x ∧ x ∉ D))
  ∀ n : ℕ,
    (∃ (A : F n) (S : Finset (W n)), switches n A S ∧ S.card = n * n / 4) ∧
    ∀ (A : F n) (S : Finset (W n)), switches n A S →
      S.card ≤ n * n / 4 + (n + 1) ∧
      ∀ r : W n, sat n A r →
        ∃ (L : Finset (Fin n)) (E : Finset (Fin n × Fin n)) (word : Fin n × Fin n → W n),
          2 * S.card ≤ E.card + n * n / 4 + 2 * (n + 1) ∧
          (∀ e ∈ E, e.1 ∈ L ∧ e.2 ∉ L ∧ word e ∈ S ∧
             ∀ x : W n, sat n A x →
             ((x e.1 ≠ r e.1 ∧ x e.2 ≠ r e.2) ↔ x = word e)) ∧
          (∀ e ∈ E, ∀ f ∈ E, word e = word f → e = f) :=
  PEqualNP.Outside.L_lib_1072.main
