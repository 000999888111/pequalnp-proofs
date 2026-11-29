import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62384

def Proper {n q : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Fin q) : Prop :=
  ∀ i j, G.Adj i j → x i ≠ x j

theorem not_inj {n q : ℕ} (hn : q < n) (x : Fin n → Fin q) : ∃ u v, u ≠ v ∧ x u = x v := by
  obtain ⟨u, v, h1, h2⟩ := Fintype.exists_ne_map_eq_of_card_lt x (by simp only [Fintype.card_fin]; omega)
  exact ⟨u, v, h1, h2⟩

theorem top_not_proper {n q : ℕ} (hn : q < n) (x : Fin n → Fin q) : ¬ Proper ⊤ x := by
  intro h
  obtain ⟨u, v, h1, h2⟩ := not_inj hn x
  exact h u v ((SimpleGraph.top_adj u v).2 h1) h2

theorem refine_surj {n q : ℕ} (hn : q < n) (G : SimpleGraph (Fin n)) (x : Fin n → Fin q)
    (hx : Proper G x) : ∃ z : Fin n → Fin q, Proper G z ∧ Function.Surjective z := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin n → Fin q), ∀ z, z ∈ S ↔ Proper G z :=
    ⟨Finset.univ.filter (fun z => Proper G z), fun z => by simp⟩
  obtain ⟨x0, hx0S, hmax⟩ := Finset.exists_max_image S (fun z => (Finset.univ.image z).card)
    ⟨x, (hS x).2 hx⟩
  have hp0 : Proper G x0 := (hS x0).1 hx0S
  refine ⟨x0, hp0, ?_⟩
  by_contra hns
  simp only [Function.Surjective, not_forall, not_exists] at hns
  obtain ⟨c, hc⟩ := hns
  obtain ⟨u, v, huv, hxuv⟩ := not_inj hn x0
  let x' := Function.update x0 u c
  have hp' : Proper G x' := by
    intro i j hij
    by_cases hi : i = u
    · subst hi
      have hj : j ≠ i := fun e => G.irrefl (e ▸ hij)
      simp only [x', Function.update_self, Function.update_of_ne hj]
      exact fun e => hc j e.symm
    · by_cases hj : j = u
      · subst hj
        simp only [x', Function.update_self, Function.update_of_ne hi]
        exact hc i
      · simp only [x', Function.update_of_ne hi, Function.update_of_ne hj]
        exact hp0 i j hij
  have hsub : insert c (Finset.univ.image x0) ⊆ Finset.univ.image x' := by
    intro a ha
    rw [Finset.mem_insert] at ha
    rw [Finset.mem_image]
    rcases ha with ha | ha
    · exact ⟨u, Finset.mem_univ _, by simp only [x', Function.update_self, ha]⟩
    · obtain ⟨t, -, ht⟩ := Finset.mem_image.1 ha
      by_cases htu : t = u
      · refine ⟨v, Finset.mem_univ _, ?_⟩
        simp only [x', Function.update_of_ne (Ne.symm huv)]
        rw [← hxuv, ← htu, ht]
      · exact ⟨t, Finset.mem_univ _, by simp only [x', Function.update_of_ne htu, ht]⟩
  have hcn : c ∉ Finset.univ.image x0 := by
    intro h
    obtain ⟨t, -, ht⟩ := Finset.mem_image.1 h
    exact hc t ht
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hcn] at h1
  have h2 := hmax x' ((hS x').2 hp')
  omega

theorem comp_inj {n q : ℕ} (z : Fin n → Fin q) (hz : Function.Surjective z) :
    Function.Injective (fun (s : Equiv.Perm (Fin q)) => fun v => s (z v)) := by
  intro s s' h
  ext a
  obtain ⟨v, rfl⟩ := hz a
  exact congrArg Fin.val (congrFun h v)

theorem perm_proper {n q : ℕ} (G : SimpleGraph (Fin n)) (z : Fin n → Fin q) (hz : Proper G z)
    (s : Equiv.Perm (Fin q)) : Proper G (fun v => s (z v)) := by
  intro i j hij e
  exact hz i j hij (s.injective e)

def Hg {n q : ℕ} (z : Fin n → Fin q) : SimpleGraph (Fin n) where
  Adj u v := z u ≠ z v
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem multi_char {n q : ℕ} (z : Fin n → Fin q) (hz : Function.Surjective z) (x : Fin n → Fin q) :
    Proper (Hg z) x ↔ ∃ s : Equiv.Perm (Fin q), x = fun v => s (z v) := by
  constructor
  · intro hx
    let k : Fin q → Fin q := fun a => x (Function.surjInv hz a)
    have hsz : ∀ a, z (Function.surjInv hz a) = a := Function.surjInv_eq hz
    have hk : Function.Injective k := by
      intro a b hab
      by_contra hne
      have hadj : (Hg z).Adj (Function.surjInv hz a) (Function.surjInv hz b) := by
        show z _ ≠ z _
        rw [hsz, hsz]; exact hne
      exact hx _ _ hadj hab
    have hkb : Function.Bijective k := ⟨hk, Finite.surjective_of_injective hk⟩
    refine ⟨Equiv.ofBijective k hkb, ?_⟩
    funext v
    obtain ⟨b, hb⟩ := hkb.2 (x v)
    have hzv : z v = b := by
      by_contra hne
      have hadj : (Hg z).Adj v (Function.surjInv hz b) := by
        show z _ ≠ z _
        rw [hsz]; exact hne
      exact hx _ _ hadj hb.symm
    show x v = k (z v)
    rw [hzv, hb]
  · rintro ⟨s, rfl⟩ i j hij e
    exact hij (s.injective e)

def bld (r : ℕ → List ℚ → ℚ) : ℕ → List ℚ
  | 0 => []
  | k+1 => bld r k ++ [r k (bld r k)]

theorem bld_len (r : ℕ → List ℚ → ℚ) (k : ℕ) : (bld r k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bld, ih]

theorem bld_add (r : ℕ → List ℚ → ℚ) (k l : ℕ) : ∃ t, bld r (k + l) = bld r k ++ t := by
  induction l with
  | zero => exact ⟨[], by simp⟩
  | succ l ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ [r (k + l) (bld r (k + l))], ?_⟩
    rw [← Nat.add_assoc]
    show bld r (k + l) ++ [r (k + l) (bld r (k + l))] = _
    rw [ht, List.append_assoc]

theorem bld_take (r : ℕ → List ℚ → ℚ) (j k : ℕ) (h : j ≤ k) : (bld r k).take j = bld r j := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨t, ht⟩ := bld_add r j l
  rw [ht, List.take_append_of_le_length (by rw [bld_len])]
  rw [List.take_of_length_le (by rw [bld_len])]

theorem bld_get (r : ℕ → List ℚ → ℚ) (j k : ℕ) (h : j < k) :
    (bld r k).getD j 0 = r j (bld r j) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨t, ht⟩ := bld_add r (j + 1) l
  rw [ht]
  show (bld r j ++ [r j (bld r j)] ++ t).getD j 0 = _
  rw [List.append_assoc]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, bld_len]

theorem mass_nonneg {n q m : ℕ} (w : Fin m → (Fin n → Fin q) → ℚ) (hw0 : ∀ i z, 0 ≤ w i z)
    (z : Fin n → Fin q) (i : Fin m) : 0 ≤ ∑ s : Equiv.Perm (Fin q), w i (fun v => s (z v)) :=
  Finset.sum_nonneg (fun s _ => hw0 i _)

theorem main (n q : ℕ) (hn : q < n)
    (words : SimpleGraph (Fin n) → Finset (Fin n → Fin q))
    (hw : ∀ G z, z ∈ words G ↔ ∀ i j, G.Adj i j → z i ≠ z j)
    (m d : ℕ) (hm : 0 < m) (w : Fin m → (Fin n → Fin q) → ℚ) (e : Fin m → ℚ)
    (hw0 : ∀ i z, 0 ≤ w i z) (he0 : ∀ i, 0 ≤ e i)
    (mass : (Fin n → Fin q) → Fin m → ℚ)
    (hmass : ∀ z i, mass z i = ∑ s : Equiv.Perm (Fin q), w i (fun v => s (z v))) :
    (∃ (ask : Fin d → List ℚ → Fin m) (accept : (Fin d → ℚ) → Bool),
      ∀ (G : SimpleGraph (Fin n)) (y : Fin d → ℚ),
        (∀ j, |y j - (words G).sum (w (ask j ((List.ofFn y).take j.val)))|
            ≤ e (ask j ((List.ofFn y).take j.val))) →
        (accept y = true ↔ (words G).Nonempty)) ↔
      ∃ C : Finset (Fin m), C.card ≤ d ∧ ∀ z : Fin n → Fin q, Function.Surjective z →
        ∃ i ∈ C, 2*e i < mass z i := by
  have hwp : ∀ G z, z ∈ words G ↔ Proper G z := fun G z => hw G z
  have hempty : ∀ G, ¬ (words G).Nonempty → ∀ i, (words G).sum (w i) = 0 := by
    intro G h i
    rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty]
  have htop : ¬ (words ⊤).Nonempty := by
    rintro ⟨x, hx⟩
    exact top_not_proper hn x ((hwp _ _).1 hx)
  have hlow : ∀ G z, Proper G z → Function.Surjective z → ∀ i,
      mass z i ≤ (words G).sum (w i) := by
    intro G z hz hs i
    rw [hmass, ← Finset.sum_image (fun s _ t _ h => comp_inj z hs h)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hx
      exact (hwp _ _).2 (perm_proper G z hz s)
    · intro x _ _; exact hw0 i x
  have hH : ∀ z, Function.Surjective z → ∀ i, (words (Hg z)).sum (w i) = mass z i := by
    intro z hs i
    have heq : words (Hg z) = Finset.univ.image (fun (s : Equiv.Perm (Fin q)) => fun v => s (z v)) := by
      ext x
      rw [hwp, multi_char z hs, Finset.mem_image]
      constructor
      · rintro ⟨s, rfl⟩; exact ⟨s, Finset.mem_univ _, rfl⟩
      · rintro ⟨s, -, rfl⟩; exact ⟨s, rfl⟩
    rw [heq, hmass, Finset.sum_image (fun s _ t _ h => comp_inj z hs h)]
  constructor
  · rintro ⟨ask, accept, hA⟩
    let r : ℕ → List ℚ → ℚ := fun k L => if h : k < d then e (ask ⟨k, h⟩ L) else 0
    let y : Fin d → ℚ := fun j => (bld r d).getD j.val 0
    have hof : List.ofFn y = bld r d := by
      apply List.ext_getElem
      · simp [bld_len]
      · intro k h1 h2
        simp only [List.getElem_ofFn, y]
        rw [List.getD_eq_getElem]
    have htk : ∀ j : Fin d, (List.ofFn y).take j.val = bld r j.val := by
      intro j; rw [hof, bld_take r _ _ j.isLt.le]
    have hy : ∀ j : Fin d, y j = e (ask j (bld r j.val)) := by
      intro j
      show (bld r d).getD j.val 0 = _
      rw [bld_get r _ _ j.isLt]
      simp only [r, dif_pos j.isLt]
    refine ⟨Finset.univ.image (fun j : Fin d => ask j (bld r j.val)), ?_, ?_⟩
    · refine (Finset.card_image_le).trans ?_
      simp
    · intro z hs
      by_contra hcon
      push_neg at hcon
      have hfalse : accept y ≠ true := by
        intro h
        refine htop ((hA ⊤ y ?_).1 h)
        intro j
        rw [htk j, hy j, hempty ⊤ htop, sub_zero, abs_of_nonneg (he0 _)]
      apply hfalse
      refine (hA (Hg z) y ?_).2 ⟨z, (hwp _ _).2 ((multi_char z hs z).2 ⟨1, rfl⟩)⟩
      intro j
      rw [htk j, hy j, hH z hs]
      have h1 := hcon _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)
      have h2 : 0 ≤ mass z (ask j (bld r j.val)) := by rw [hmass]; exact mass_nonneg w hw0 z _
      rw [abs_le]
      constructor <;> linarith
  · rintro ⟨C, hC, hcov⟩
    obtain ⟨c, hc⟩ : ∃ c : Fin d → Fin m, ∀ i ∈ C, ∃ j, c j = i := by
      refine ⟨fun j => C.toList.getD j.val ⟨0, hm⟩, ?_⟩
      intro i hi
      obtain ⟨k, hk, hki⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hi)
      have hk' : k < d := by rw [Finset.length_toList] at hk; omega
      refine ⟨⟨k, hk'⟩, ?_⟩
      show C.toList.getD k ⟨0, hm⟩ = i
      rw [List.getD_eq_getElem _ _ hk, hki]
    refine ⟨fun j _ => c j, fun y => decide (∃ j, e (c j) < y j), ?_⟩
    intro G y hy
    simp only at hy
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨j, hj⟩
      by_contra hne
      have h1 := hy j
      rw [hempty G hne, sub_zero] at h1
      have h2 := (abs_le.1 h1).2
      linarith
    · rintro ⟨x, hx⟩
      obtain ⟨z, hz, hs⟩ := refine_surj hn G x ((hwp _ _).1 hx)
      obtain ⟨i, hiC, hi⟩ := hcov z hs
      obtain ⟨j, rfl⟩ := hc i hiC
      refine ⟨j, ?_⟩
      have h1 := hlow G z hz hs (c j)
      have h2 := (abs_le.1 (hy j)).1
      linarith

theorem mem_filter_univ_g {α : Type} {F : Fintype α} {p : α → Prop} {dp : DecidablePred p} (x : α) :
    x ∈ @Finset.filter α p dp (@Finset.univ α F) ↔ p x := by
  simp

theorem univ_g {α : Type} {F G : Fintype α} : @Finset.univ α F = @Finset.univ α G :=
  congrArg (@Finset.univ α) (Subsingleton.elim F G)

end PEqualNP.Outside.L_meta_62384

theorem PEqualNP.Outside.L_meta_62384 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n q : Nat), 2 ≤ q → q < n →
  let V := Fin n
  let W := V → Fin q
  let words := fun (G : SimpleGraph V) =>
    (Finset.univ : Finset W).filter (fun z => ∀ i j, G.Adj i j → z i ≠ z j)
  ∀ (m d : Nat), 0 < m →
    ∀ (w : Fin m → W → ℚ) (e : Fin m → ℚ),
    (∀ i z, 0 ≤ w i z) → (∀ i, 0 ≤ e i) →
    let score := fun (G : SimpleGraph V) (i : Fin m) => (words G).sum (w i)
    let mass := fun (z : W) (i : Fin m) =>
      (Finset.univ : Finset (Equiv.Perm (Fin q))).sum (fun s => w i (fun v => s (z v)))
    (∃ (ask : Fin d → List ℚ → Fin m) (accept : (Fin d → ℚ) → Bool),
      ∀ (G : SimpleGraph V) (y : Fin d → ℚ),
        (∀ j, let i := ask j ((List.ofFn y).take j.val)
              |y j - score G i| ≤ e i) →
        (accept y = true ↔ (words G).Nonempty)) ↔
      ∃ C : Finset (Fin m), C.card ≤ d ∧ ∀ z : W, Function.Surjective z →
        ∃ i ∈ C, 2*e i < mass z i) := by
  intro n q hq hn V W words m d hm w e hw he score mass
  exact PEqualNP.Outside.L_meta_62384.main n q hn words
    (fun G z => PEqualNP.Outside.L_meta_62384.mem_filter_univ_g z) m d hm w e hw he mass
    (fun z i => Finset.sum_congr PEqualNP.Outside.L_meta_62384.univ_g (fun _ _ => rfl))
