import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2416

private def ideal (n : ℕ) (I : Finset (Fin n × Fin n)) : Prop :=
  ∀ x y : Fin n × Fin n, x.1 ≤ y.1 → x.2 ≤ y.2 → y ∈ I → x ∈ I

private def path (n h : ℕ) (P : List Bool → Fin n × Fin n) (I : Finset (Fin n × Fin n))
    (y : Fin h → Bool) : Prop :=
  ∀ i : Fin h, (y i = true ↔ P ((List.ofFn y).take i.val) ∈ I)

private def works (n h k : ℕ) : Prop :=
  ∃ P : List Bool → Fin n × Fin n, ∀ I, ideal n I → ∀ y : Fin h → Bool, path n h P I y →
    ∀ D : Finset (Fin n × Fin n),
      (∀ x, x ∈ D → ∃ J, ideal n J ∧ path n h P J y ∧ ¬ (x ∈ I ↔ x ∈ J)) → D.card ≤ k

private theorem dec_c {p : Prop} {d : Decidable p} (b : Bool) :
    b = @decide p d ↔ (b = true ↔ p) := by
  cases b <;> simp

private theorem mem_filter_g {α : Type} {p : α → Prop} {d : DecidablePred p} {s : Finset α}
    {a : α} : a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := Finset.mem_filter

private theorem exists_finset {α : Type} [Fintype α] (p : α → Prop) :
    ∃ S : Finset α, ∀ z, z ∈ S ↔ p z := by
  classical
  exact ⟨Finset.univ.filter p, fun z => by simp⟩

private def pb {a b : ℕ} (φ : Fin a → Fin b) (I : Finset (Fin b × Fin b)) :
    Finset (Fin a × Fin a) :=
  Finset.univ.filter (fun x => (φ x.1, φ x.2) ∈ I)

private theorem mem_pb {a b : ℕ} (φ : Fin a → Fin b) (I : Finset (Fin b × Fin b))
    (x : Fin a × Fin a) : x ∈ pb φ I ↔ (φ x.1, φ x.2) ∈ I := by
  simp [pb]

private theorem ideal_pb {a b : ℕ} (φ : Fin a → Fin b) (hφ : ∀ u v, u ≤ v → φ u ≤ φ v)
    (I : Finset (Fin b × Fin b)) (hI : ideal b I) : ideal a (pb φ I) := by
  intro x y h1 h2 hy
  rw [mem_pb] at hy ⊢
  exact hI _ _ (hφ _ _ h1) (hφ _ _ h2) hy

private theorem path_pb {a b h : ℕ} (φ : Fin a → Fin b) (P : List Bool → Fin a × Fin a)
    (I : Finset (Fin b × Fin b)) (y : Fin h → Bool) :
    path a h P (pb φ I) y ↔ path b h (fun l => (φ (P l).1, φ (P l).2)) I y := by
  unfold path
  simp only [mem_pb]

private theorem works_mono {n h k k' : ℕ} (hk : k ≤ k') (hw : works n h k) : works n h k' := by
  obtain ⟨P, hP⟩ := hw
  exact ⟨P, fun I hI y hy D hD => le_trans (hP I hI y hy D hD) hk⟩

private theorem works_top {n : ℕ} (h : ℕ) (hn : 0 < n) : works n h (n * n) := by
  refine ⟨fun _ => (⟨0, hn⟩, ⟨0, hn⟩), fun I _ y _ D _ => ?_⟩
  have := Finset.card_le_univ D
  simpa [Fintype.card_prod, Fintype.card_fin] using this

private theorem lower {n m h k : ℕ} (hn : 0 < n) (hnm : n ≤ m) (hw : works m h k) :
    works n h (k / (m / n) ^ 2) := by
  obtain ⟨P, hP⟩ := hw
  obtain ⟨q, hq⟩ : ∃ q, q = m / n := ⟨_, rfl⟩
  rw [← hq]
  have hq0 : 0 < q := by rw [hq]; exact Nat.div_pos hnm hn
  have hqm : q * n ≤ m := by rw [hq]; exact Nat.div_mul_le_self m n
  obtain ⟨c, hcv⟩ : ∃ c : Fin m → Fin n, ∀ a, (c a).val = min (a.val / q) (n - 1) :=
    ⟨fun a => ⟨min (a.val / q) (n - 1), by omega⟩, fun a => rfl⟩
  have hc : ∀ u v : Fin m, u ≤ v → c u ≤ c v := by
    intro u v huv
    have : u.val / q ≤ v.val / q := Nat.div_le_div_right huv
    rw [Fin.le_def, hcv, hcv]
    omega
  have hlt : ∀ (z : Fin n) (i : Fin q), q * z.val + i.val < m := by
    intro z i
    have h1 : q * (z.val + 1) ≤ q * n := Nat.mul_le_mul_left q (by have := z.isLt; omega)
    have h2 : q * (z.val + 1) = q * z.val + q := by ring
    have h3 : q * n = n * q := Nat.mul_comm q n
    have := i.isLt
    omega
  obtain ⟨e, hev⟩ : ∃ e : Fin n → Fin q → Fin m, ∀ z i, (e z i).val = q * z.val + i.val :=
    ⟨fun z i => ⟨q * z.val + i.val, hlt z i⟩, fun z i => rfl⟩
  have hce : ∀ z i, c (e z i) = z := by
    intro z i
    apply Fin.ext
    rw [hcv, hev, Nat.mul_add_div hq0, Nat.div_eq_of_lt i.isLt]
    have := z.isLt
    omega
  have he_inj : ∀ z i z' i', e z i = e z' i' → z = z' ∧ i = i' := by
    intro z i z' i' hh
    have hz : z = z' := by
      have := congrArg c hh
      rwa [hce, hce] at this
    subst hz
    refine ⟨rfl, ?_⟩
    have := congrArg Fin.val hh
    rw [hev, hev] at this
    apply Fin.ext
    omega
  refine ⟨fun l => (c (P l).1, c (P l).2), ?_⟩
  intro I hI y hy D hD
  have hqq : 0 < q ^ 2 := by positivity
  rw [Nat.le_div_iff_mul_le hqq]
  have hy' := (path_pb c P I y).2 hy
  have hinj : Function.Injective
      (fun p : (Fin n × Fin n) × (Fin q × Fin q) => (e p.1.1 p.2.1, e p.1.2 p.2.2)) := by
    rintro ⟨⟨z1, z2⟩, ⟨i1, i2⟩⟩ ⟨⟨z1', z2'⟩, ⟨i1', i2'⟩⟩ hpp
    simp only [Prod.mk.injEq] at hpp
    obtain ⟨r1, r2⟩ := he_inj _ _ _ _ hpp.1
    obtain ⟨r3, r4⟩ := he_inj _ _ _ _ hpp.2
    subst r1 r2 r3 r4
    rfl
  obtain ⟨E, hE⟩ : ∃ E : Finset (Fin m × Fin m), E =
      (D ×ˢ (Finset.univ : Finset (Fin q × Fin q))).image
        (fun p : (Fin n × Fin n) × (Fin q × Fin q) => (e p.1.1 p.2.1, e p.1.2 p.2.2)) :=
    ⟨_, rfl⟩
  have hEc : E.card = D.card * q ^ 2 := by
    rw [hE, Finset.card_image_of_injective _ hinj, Finset.card_product]
    simp [Fintype.card_prod, pow_two]
  rw [← hEc]
  apply hP (pb c I) (ideal_pb c hc I hI) y hy' E
  intro x hx
  rw [hE] at hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
  have hpD := (Finset.mem_product.1 hp).1
  obtain ⟨J, hJ, hJy, hne⟩ := hD _ hpD
  refine ⟨pb c J, ideal_pb c hc J hJ, (path_pb c P J y).2 hJy, ?_⟩
  rw [mem_pb, mem_pb]
  simp only [hce]
  exact hne

private theorem upper {n m h k : ℕ} (hn : 0 < n) (hnm : n ≤ m) (hw : works n h k) :
    works m h (((m + n - 1) / n) ^ 2 * (k + (2 * n - 1))) := by
  obtain ⟨P, hP⟩ := hw
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (m + n - 1) / n := ⟨_, rfl⟩
  rw [← hQ]
  have hmQ : m ≤ n * Q := by
    have h1 := Nat.div_add_mod (m + n - 1) n
    have h2 := Nat.mod_lt (m + n - 1) hn
    rw [← hQ] at h1
    omega
  have hQ0 : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with h0 | h0
    · rw [h0, Nat.mul_zero] at hmQ
      omega
    · exact h0
  obtain ⟨g, hg⟩ : ∃ g : Fin n → Fin m, ∀ i, (g i).val = min (i.val * Q) (m - 1) :=
    ⟨fun i => ⟨min (i.val * Q) (m - 1), by omega⟩, fun i => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin m → Fin n, ∀ a, (c a).val = a.val / Q :=
    ⟨fun a => ⟨a.val / Q, by rw [Nat.div_lt_iff_lt_mul hQ0]; have := a.isLt; omega⟩,
      fun a => rfl⟩
  have hgm : ∀ u v : Fin n, u ≤ v → g u ≤ g v := by
    intro u v huv
    rw [Fin.le_def, hg, hg]
    have : u.val * Q ≤ v.val * Q := Nat.mul_le_mul_right Q huv
    omega
  have hg1 : ∀ a : Fin m, g (c a) ≤ a := by
    intro a
    rw [Fin.le_def, hg, hc]
    have := Nat.div_mul_le_self a.val Q
    omega
  have hg2 : ∀ (a : Fin m) (w : Fin n), w.val = (c a).val + 1 → a ≤ g w := by
    intro a w hw
    rw [Fin.le_def, hg, hw, hc]
    have h1 := Nat.div_add_mod a.val Q
    have h2 := Nat.mod_lt a.val hQ0
    have h3 : (a.val / Q + 1) * Q = Q * (a.val / Q) + Q := by ring
    have := a.isLt
    omega
  refine ⟨fun l => (g (P l).1, g (P l).2), ?_⟩
  intro I hI y hy D hD
  have hK : ideal n (pb g I) := ideal_pb g hgm I hI
  have hKy : path n h P (pb g I) y := (path_pb g P I y).2 hy
  obtain ⟨Mn, hMn⟩ : ∃ Mn : Finset (Fin n × Fin n), ∀ z, z ∈ Mn ↔
      ∀ J, ideal n J → path n h P J y → z ∈ J :=
    exists_finset _
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin n × Fin n), ∀ z, z ∈ B ↔
      (z ∈ Mn ∧ ∀ w : Fin n × Fin n, w.1.val = z.1.val + 1 → w.2.val = z.2.val + 1 →
        w ∉ Mn) :=
    exists_finset _
  obtain ⟨D', hD'⟩ : ∃ D' : Finset (Fin n × Fin n), ∀ z, z ∈ D' ↔
      ∃ J, ideal n J ∧ path n h P J y ∧ ¬ (z ∈ pb g I ↔ z ∈ J) :=
    exists_finset _
  have hD'card : D'.card ≤ k := hP _ hK y hKy D' (fun x hx => (hD' x).1 hx)
  have hMn_down : ∀ z z' : Fin n × Fin n, z.1 ≤ z'.1 → z.2 ≤ z'.2 → z' ∈ Mn → z ∈ Mn := by
    intro z z' h1 h2 hz'
    rw [hMn] at hz' ⊢
    intro J hJ hJy
    exact hJ _ _ h1 h2 (hz' J hJ hJy)
  have hBcard : B.card ≤ 2 * n - 1 := by
    have key : ∀ z z' : Fin n × Fin n, z ∈ B → z' ∈ Mn → z.1.val < z'.1.val →
        z.1.val + z'.2.val = z'.1.val + z.2.val → False := by
      intro z z' hz hz' hlt heq
      have hz2 := ((hB z).1 hz).2
      have hw1 : z.1.val + 1 < n := by have := z'.1.isLt; omega
      have hw2 : z.2.val + 1 < n := by have := z'.2.isLt; omega
      refine hz2 (⟨z.1.val + 1, hw1⟩, ⟨z.2.val + 1, hw2⟩) rfl rfl
        (hMn_down _ z' ?_ ?_ hz')
      · rw [Fin.le_def]
        show z.1.val + 1 ≤ z'.1.val
        omega
      · rw [Fin.le_def]
        show z.2.val + 1 ≤ z'.2.val
        omega
    have h1 : B.card ≤ (Finset.range (2 * n - 1)).card := by
      apply Finset.card_le_card_of_injOn
        (fun z : Fin n × Fin n => z.1.val + (n - 1) - z.2.val)
      · intro z _
        simp only [Finset.coe_range, Set.mem_Iio]
        have := z.1.isLt
        have := z.2.isLt
        omega
      · intro z hz z' hz' heq
        have heq' : z.1.val + (n - 1) - z.2.val = z'.1.val + (n - 1) - z'.2.val := heq
        have a1 := z.1.isLt
        have a2 := z.2.isLt
        have a3 := z'.1.isLt
        have a4 := z'.2.isLt
        rcases Nat.lt_trichotomy z.1.val z'.1.val with hl | he | hl
        · exact (key z z' hz ((hB z').1 hz').1 hl (by omega)).elim
        · apply Prod.ext <;> apply Fin.ext <;> omega
        · exact (key z' z hz' ((hB z).1 hz).1 hl (by omega)).elim
    simpa using h1
  have claim : ∀ x ∈ D, (c x.1, c x.2) ∈ D' ∪ B := by
    intro x hx
    obtain ⟨J, hJ, hJy, hne⟩ := hD x hx
    have hKJ : ideal n (pb g J) := ideal_pb g hgm J hJ
    have hKJy : path n h P (pb g J) y := (path_pb g P J y).2 hJy
    have fa : ∀ A : Finset (Fin m × Fin m), ideal m A → x ∈ A →
        (c x.1, c x.2) ∈ pb g A := by
      intro A hA hxA
      rw [mem_pb]
      exact hA _ x (hg1 x.1) (hg1 x.2) hxA
    have fb : ∀ A : Finset (Fin m × Fin m), ideal m A → x ∉ A →
        ∀ w : Fin n × Fin n, w.1.val = (c x.1).val + 1 → w.2.val = (c x.2).val + 1 →
          w ∉ pb g A := by
      intro A hA hxA w h1 h2 hw
      rw [mem_pb] at hw
      exact hxA (hA x _ (hg2 x.1 w.1 h1) (hg2 x.2 w.2 h2) hw)
    have fin : ∀ A A' : Finset (Fin n × Fin n), ideal n A → path n h P A y →
        ideal n A' → path n h P A' y → (c x.1, c x.2) ∈ A →
        (∀ w : Fin n × Fin n, w.1.val = (c x.1).val + 1 → w.2.val = (c x.2).val + 1 →
          w ∉ A') → (c x.1, c x.2) ∈ D' ∪ B := by
      intro A A' hA hAy hA' hA'y hzA hwA'
      rw [Finset.mem_union]
      by_cases hzM : (c x.1, c x.2) ∈ Mn
      · right
        rw [hB]
        exact ⟨hzM, fun w h1 h2 hw => hwA' w h1 h2 ((hMn w).1 hw A' hA' hA'y)⟩
      · left
        rw [hMn] at hzM
        simp only [not_forall] at hzM
        obtain ⟨J2, hJ2, hJ2y, hz2⟩ := hzM
        rw [hD']
        by_cases hzK : (c x.1, c x.2) ∈ pb g I
        · exact ⟨J2, hJ2, hJ2y, fun hiff => hz2 (hiff.1 hzK)⟩
        · exact ⟨A, hA, hAy, fun hiff => hzK (hiff.2 hzA)⟩
    by_cases hxI : x ∈ I
    · have hxJ : x ∉ J := fun hxJ => hne ⟨fun _ => hxJ, fun _ => hxI⟩
      exact fin _ _ hK hKy hKJ hKJy (fa I hI hxI) (fb J hJ hxJ)
    · have hxJ : x ∈ J := by
        by_contra hxJ
        exact hne ⟨fun h => (hxI h).elim, fun h => (hxJ h).elim⟩
      exact fin _ _ hKJ hKJy hK hKy (fa J hJ hxJ) (fb I hI hxI)
  have hcount : D.card ≤ (D' ∪ B).card * (Q * Q) := by
    have h1 : D.card ≤ ((D' ∪ B) ×ˢ (Finset.univ : Finset (Fin Q × Fin Q))).card := by
      apply Finset.card_le_card_of_injOn (fun x : Fin m × Fin m =>
        ((c x.1, c x.2), ((⟨x.1.val % Q, Nat.mod_lt _ hQ0⟩ : Fin Q),
          (⟨x.2.val % Q, Nat.mod_lt _ hQ0⟩ : Fin Q))))
      · intro x hx
        exact Finset.mem_product.2 ⟨claim x hx, Finset.mem_univ _⟩
      · intro x _ x' _ heq
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        obtain ⟨⟨e1, e2⟩, e3, e4⟩ := heq
        have e1' := congrArg Fin.val e1
        rw [hc, hc] at e1'
        have e2' := congrArg Fin.val e2
        rw [hc, hc] at e2'
        have d1 := Nat.div_add_mod x.1.val Q
        have d1' := Nat.div_add_mod x'.1.val Q
        have d2 := Nat.div_add_mod x.2.val Q
        have d2' := Nat.div_add_mod x'.2.val Q
        rw [e1', e3] at d1
        rw [e2', e4] at d2
        apply Prod.ext <;> apply Fin.ext
        · exact d1.symm.trans d1'
        · exact d2.symm.trans d2'
    rw [Finset.card_product] at h1
    simpa [Fintype.card_prod] using h1
  calc D.card ≤ (D' ∪ B).card * (Q * Q) := hcount
    _ ≤ (k + (2 * n - 1)) * (Q * Q) := Nat.mul_le_mul_right _
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add hD'card hBcard))
    _ = Q ^ 2 * (k + (2 * n - 1)) := by ring

private theorem main : ∃ F : ℕ → ℕ → ℕ, (∀ n h k : ℕ, 0 < n → (works n h k ↔ F n h ≤ k)) ∧
    (∀ n m h : ℕ, 0 < n → n ≤ m →
      (m/n)^2 * F n h ≤ F m h ∧
      F m h ≤ ((m+n-1)/n)^2 * (F n h + (2*n-1))) ∧
    ∀ h : ℕ, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
      ∀ n : ℕ, 0 < n →
        (F n h : ℝ) ≤ a*(n : ℝ)^2 ∧
        a*(n : ℝ)^2 ≤ (F n h : ℝ) + (2*n-1 : ℕ) := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ → ℕ, ∀ n h k : ℕ, 0 < n → (works n h k ↔ F n h ≤ k) := by
    refine ⟨fun n h => sInf {k | works n h k}, ?_⟩
    intro n h k hn
    constructor
    · intro hw
      exact Nat.sInf_le hw
    · intro hle
      have : works n h (sInf {k | works n h k}) :=
        Nat.sInf_mem (s := {k | works n h k}) ⟨n * n, works_top h hn⟩
      exact works_mono hle this
  have hFF : ∀ n h, 0 < n → works n h (F n h) := fun n h hn => (hF n h _ hn).2 le_rfl
  have h2 : ∀ n m h : ℕ, 0 < n → n ≤ m →
      (m/n)^2 * F n h ≤ F m h ∧ F m h ≤ ((m+n-1)/n)^2 * (F n h + (2*n-1)) := by
    intro n m h hn hnm
    have hm : 0 < m := lt_of_lt_of_le hn hnm
    constructor
    · have h3 := (hF n h _ hn).1 (lower hn hnm (hFF m h hm))
      have hpos : 0 < (m / n) ^ 2 := by
        have := Nat.div_pos hnm hn
        positivity
      rw [Nat.le_div_iff_mul_le hpos] at h3
      rw [Nat.mul_comm]
      exact h3
    · exact (hF m h _ hm).1 (upper hn hnm (hFF n h hn))
  refine ⟨F, hF, h2, ?_⟩
  intro h
  have hle : ∀ n, 0 < n → F n h ≤ n * n := fun n hn => (hF n h _ hn).1 (works_top h hn)
  have key : ∀ m n : ℕ, 0 < m → 0 < n → F m h * n ^ 2 ≤ m ^ 2 * (F n h + (2 * n - 1)) := by
    intro m n hm hn
    have a1 := (h2 m (m * n) h hm (Nat.le_mul_of_pos_right m hn)).1
    have a2 := (h2 n (m * n) h hn (Nat.le_mul_of_pos_left n hm)).2
    rw [Nat.mul_div_cancel_left n hm] at a1
    have e : (m * n + n - 1) / n = m := by
      have e1 : m * n + n - 1 = n * m + (n - 1) := by
        rw [Nat.mul_comm m n]
        omega
      rw [e1, Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega)]
      rfl
    rw [e] at a2
    calc F m h * n ^ 2 = n ^ 2 * F m h := Nat.mul_comm _ _
      _ ≤ F (m * n) h := a1
      _ ≤ _ := a2
  have hone : ∀ i : ℕ, (F (i + 1) h : ℝ) / (((i + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 := by
    intro i
    have hp : (0 : ℝ) < (((i + 1 : ℕ) : ℝ)) ^ 2 := by positivity
    rw [div_le_one hp]
    have h3 := hle (i + 1) (Nat.succ_pos i)
    have h4 : ((F (i + 1) h : ℕ) : ℝ) ≤ (((i + 1) * (i + 1) : ℕ) : ℝ) := by exact_mod_cast h3
    rw [pow_two]
    rw [Nat.cast_mul] at h4
    exact h4
  have bdd : BddAbove (Set.range (fun i : ℕ => (F (i + 1) h : ℝ) / (((i + 1 : ℕ) : ℝ)) ^ 2)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hone i
  refine ⟨⨆ i : ℕ, (F (i + 1) h : ℝ) / (((i + 1 : ℕ) : ℝ)) ^ 2, ?_, ?_, ?_⟩
  · exact le_ciSup_of_le bdd 0 (by positivity)
  · exact ciSup_le hone
  · intro n hn
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hp : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    constructor
    · rw [← div_le_iff₀ hp]
      obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
      exact le_ciSup bdd i
    · obtain ⟨t, ht⟩ : ∃ t, t = 2 * n - 1 := ⟨_, rfl⟩
      rw [← ht]
      rw [← le_div_iff₀ hp]
      apply ciSup_le
      intro i
      have hp2 : (0 : ℝ) < (((i + 1 : ℕ) : ℝ)) ^ 2 := by positivity
      rw [div_le_div_iff₀ hp2 hp]
      have h3 := key (i + 1) n (Nat.succ_pos i) hn
      rw [← ht] at h3
      have h4 : ((F (i + 1) h * n ^ 2 : ℕ) : ℝ) ≤ (((i + 1) ^ 2 * (F n h + t) : ℕ) : ℝ) := by
        exact_mod_cast h3
      push_cast at h4 ⊢
      linarith

end PEqualNP.Outside.L_lib_2416

theorem PEqualNP.Outside.L_lib_2416 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let works := fun (n h k : Nat) =>
  let X := Fin n × Fin n
  let U := Finset X
  let ideal := fun (I : U) => ∀ x y : X, x.1 ≤ y.1 → x.2 ≤ y.2 → y ∈ I → x ∈ I
  ∃ P : List Bool → X,
    let path := fun (I : U) (y : Fin h → Bool) => ∀ i : Fin h,
      let hist := (List.ofFn y).take i.val
      y i = decide (P hist ∈ I)
    ∀ I : U, ideal I → ∀ y : Fin h → Bool, path I y →
      (Finset.univ.filter (fun x : X => ∃ J : U, ideal J ∧ path J y ∧
        ¬ (x ∈ I ↔ x ∈ J))).card ≤ k
∃ F : Nat → Nat → Nat, (∀ n h k : Nat, 0 < n → (works n h k ↔ F n h ≤ k)) ∧
  (∀ n m h : Nat, 0 < n → n ≤ m →
    (m/n)^2 * F n h ≤ F m h ∧
    F m h ≤ ((m+n-1)/n)^2 * (F n h + (2*n-1))) ∧
  ∀ h : Nat, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
    ∀ n : Nat, 0 < n →
      (F n h : ℝ) ≤ a*(n : ℝ)^2 ∧
      a*(n : ℝ)^2 ≤ (F n h : ℝ) + (2*n-1 : Nat)) := by
  intro works
  obtain ⟨F, h1, h2, h3⟩ := PEqualNP.Outside.L_lib_2416.main
  refine ⟨F, fun n h k hn => Iff.trans ?_ (h1 n h k hn), h2, h3⟩
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨P, fun I hI y hy D hD => ?_⟩
    refine le_trans (Finset.card_le_card ?_)
      (hP I hI y (fun i => (PEqualNP.Outside.L_lib_2416.dec_c _).2 (hy i)))
    intro x hx
    obtain ⟨J, hJ, hJy, hne⟩ := hD x hx
    rw [PEqualNP.Outside.L_lib_2416.mem_filter_g]
    exact ⟨Finset.mem_univ _, J, hJ,
      fun i => (PEqualNP.Outside.L_lib_2416.dec_c _).2 (hJy i), hne⟩
  · rintro ⟨P, hP⟩
    refine ⟨P, fun I hI y hy => ?_⟩
    apply hP I hI y (fun i => (PEqualNP.Outside.L_lib_2416.dec_c _).1 (hy i))
    intro x hx
    rw [PEqualNP.Outside.L_lib_2416.mem_filter_g] at hx
    obtain ⟨_, J, hJ, hJy, hne⟩ := hx
    exact ⟨J, hJ, fun i => (PEqualNP.Outside.L_lib_2416.dec_c _).1 (hJy i), hne⟩
