import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Relation

namespace PEqualNP.Outside.L_pcx_570_aux

def shiftNext {n : ℕ} (L : List (Fin n)) (x : Fin n) : Fin n :=
  if h : x ∈ L then
    L[(L.idxOf x + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_of_mem h))
  else x

lemma shiftNext_inj {n : ℕ} (L : List (Fin n)) (hnd : L.Nodup) :
    Function.Injective (shiftNext L) := by
  intro x y hxy
  by_cases hx : x ∈ L
  · by_cases hy : y ∈ L
    · simp only [shiftNext, dite_eq_left, hx, hy] at hxy
      have hlen : 0 < L.length := List.length_pos_of_mem hx
      have hix : L.idxOf x < L.length := List.idxOf_lt_length_of_mem hx
      have hiy : L.idxOf y < L.length := List.idxOf_lt_length_of_mem hy
      have hmod := (List.Nodup.getElem_inj_iff hnd).mp hxy
      have heq_idx : L.idxOf x = L.idxOf y := by
        by_cases hx1 : L.idxOf x + 1 < L.length
        · by_cases hy1 : L.idxOf y + 1 < L.length
          · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hmod
            omega
          · have hy2 : L.idxOf y + 1 = L.length := by omega
            rw [Nat.mod_eq_of_lt hx1, hy2, Nat.mod_self] at hmod
            omega
        · have hx2 : L.idxOf x + 1 = L.length := by omega
          by_cases hy1 : L.idxOf y + 1 < L.length
          · rw [hx2, Nat.mod_self, Nat.mod_eq_of_lt hy1] at hmod
            omega
          · have hy2 : L.idxOf y + 1 = L.length := by omega
            omega
      have hgx : L[L.idxOf x]'hix = x := List.getElem_idxOf hix
      have hgy : L[L.idxOf y]'hiy = y := List.getElem_idxOf hiy
      rw [← hgx, ← hgy]
      congr 1
    · simp only [shiftNext, dif_pos hx, dif_neg hy] at hxy
      exfalso
      exact hy (hxy ▸ List.getElem_mem _)
  · by_cases hy : y ∈ L
    · simp only [shiftNext, dif_neg hx, dif_pos hy] at hxy
      exfalso
      exact hx (hxy.symm ▸ List.getElem_mem _)
    · simp only [shiftNext, dif_neg hx, dif_neg hy] at hxy
      exact hxy

noncomputable def cyclePerm {n : ℕ} (a₀ : Equiv.Perm (Fin n))
    (L : List (Fin n)) (hnd : L.Nodup) : Equiv.Perm (Fin n) :=
  (Equiv.ofBijective (shiftNext L) (Finite.injective_iff_bijective.mp (shiftNext_inj L hnd))).trans a₀

lemma cyclePerm_of_not_mem {n : ℕ} (a₀ : Equiv.Perm (Fin n))
    (L : List (Fin n)) (hnd : L.Nodup) {x : Fin n} (hx : x ∉ L) :
    cyclePerm a₀ L hnd x = a₀ x := by
  simp only [cyclePerm, Equiv.trans_apply, Equiv.ofBijective_apply, shiftNext, dif_neg hx]

lemma cyclePerm_getElem_succ {n : ℕ} (a₀ : Equiv.Perm (Fin n))
    (L : List (Fin n)) (hnd : L.Nodup) (i : ℕ) (hi : i + 1 < L.length) :
    cyclePerm a₀ L hnd (L[i]'(by omega)) = a₀ (L[i + 1]'hi) := by
  have hmem : L[i]'(by omega) ∈ L := List.getElem_mem _
  simp only [cyclePerm, Equiv.trans_apply, Equiv.ofBijective_apply, shiftNext, dif_pos hmem]
  have hidx : L.idxOf (L[i]'(by omega)) = i := List.Nodup.idxOf_getElem hnd i (by omega)
  congr 1
  simp only [hidx, Nat.mod_eq_of_lt hi]

lemma cyclePerm_getLast {n : ℕ} (a₀ : Equiv.Perm (Fin n))
    (L : List (Fin n)) (hnd : L.Nodup) (hne : L ≠ []) :
    cyclePerm a₀ L hnd (L.getLast hne) = a₀ (L.head hne) := by
  have hlen : 0 < L.length := List.length_pos_of_ne_nil hne
  have hlast : L.getLast hne = L[L.length - 1]'(by omega) := List.getLast_eq_getElem hne
  have hhead : L.head hne = L[0]'hlen := List.head_eq_getElem hne
  have hmem : L[L.length - 1]'(by omega) ∈ L := List.getElem_mem _
  rw [hlast, hhead]
  simp only [cyclePerm, Equiv.trans_apply, Equiv.ofBijective_apply, shiftNext, dif_pos hmem]
  have hidx : L.idxOf (L[L.length - 1]'(by omega)) = L.length - 1 :=
    List.Nodup.idxOf_getElem hnd (L.length - 1) (by omega)
  have hadd : L.length - 1 + 1 = L.length := by omega
  congr 1
  simp only [hidx, hadd, Nat.mod_self]

lemma cyclePerm_mem_of_chain {n : ℕ} (a₀ : Equiv.Perm (Fin n))
    (L : List (Fin n)) (hnd : L.Nodup) (hne : L ≠ []) (P : Fin n × Fin n → Prop)
    (hstep : ∀ i (hi : i + 1 < L.length), P (L[i]'(by omega), a₀ (L[i + 1]'hi)))
    (hwrap : P (L.getLast hne, a₀ (L.head hne)))
    (hout : ∀ x, x ∉ L → P (x, a₀ x)) :
    ∀ x, P (x, cyclePerm a₀ L hnd x) := by
  intro x
  by_cases hx : x ∈ L
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    by_cases h1 : i + 1 < L.length
    · rw [cyclePerm_getElem_succ a₀ L hnd i h1]
      exact hstep i h1
    · have heq : i = L.length - 1 := by omega
      have hlast : L[i]'hi = L.getLast hne := by
        rw [List.getLast_eq_getElem hne]
        congr 1
      rw [hlast, cyclePerm_getLast a₀ L hnd hne]
      exact hwrap
  · rw [cyclePerm_of_not_mem a₀ L hnd hx]
    exact hout x hx

def StepRow {n : ℕ} (E : Finset (Fin n × Fin n)) (a₀ : Equiv.Perm (Fin n))
    (forbid : Fin n → Prop) (x y : Fin n) : Prop :=
  ¬ forbid y ∧ (x, a₀ y) ∈ E

lemma exists_nodup_chain {n : ℕ} (E : Finset (Fin n × Fin n)) (a₀ : Equiv.Perm (Fin n))
    (forbid : Fin n → Prop) {s t : Fin n}
    (h : Relation.ReflTransGen (StepRow E a₀ forbid) s t) :
    ∃ L : List (Fin n), ∃ hne : L ≠ [],
      L.Nodup ∧ L.head hne = s ∧ L.getLast hne = t ∧
      (∀ i (hi : i + 1 < L.length), StepRow E a₀ forbid (L[i]'(by omega)) (L[i + 1]'hi)) ∧
      (∀ w ∈ L, Relation.ReflTransGen (StepRow E a₀ forbid) s w ∧
        Relation.ReflTransGen (StepRow E a₀ forbid) w t) := by
  classical
  induction h with
  | refl =>
    refine ⟨[s], List.cons_ne_nil _ _, List.nodup_singleton s, rfl, rfl, ?_, ?_⟩
    · intro i hi; simp at hi
    · intro w hw
      rw [List.mem_singleton] at hw
      subst hw
      exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | @tail b c hab hbc ih =>
    obtain ⟨L, hne, hnd, hhead, hlast, hstep, hmem⟩ := ih
    by_cases hc : c ∈ L
    · obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem hc
      let L' := L.take (k + 1)
      have hlen' : L'.length = k + 1 := by
        simp only [L', List.length_take]
        omega
      have hne' : L' ≠ [] := by
        intro h0
        have := congrArg List.length h0
        simp only [hlen', List.length_nil] at this
        omega
      have hnd' : L'.Nodup := hnd.sublist (List.take_sublist _ _)
      have hhead' : L'.head hne' = s := by
        rw [List.head_eq_getElem hne', ← hhead, List.head_eq_getElem hne]
        simp only [L', List.getElem_take]
      have hlast' : L'.getLast hne' = c := by
        rw [List.getLast_eq_getElem hne']
        have hk' : L'.length - 1 = k := by omega
        simp only [L', hk', List.getElem_take, hLk]
      refine ⟨L', hne', hnd', hhead', hlast', ?_, ?_⟩
      · intro i hi
        have hiL : i + 1 < L.length := by omega
        have h1 : L'[i]'(by omega) = L[i]'(by omega) := by simp [L']
        have h2 : L'[i + 1]'hi = L[i + 1]'hiL := by simp [L']
        rw [h1, h2]
        exact hstep i hiL
      · intro w hw
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
        have hjL : j < L.length := by omega
        have hjeq : L'[j]'hj = L[j]'hjL := by simp [L']
        rw [hjeq]
        refine ⟨(hmem _ (List.getElem_mem hjL)).1, ?_⟩
        have hchain : ∀ m (hm : j + m ≤ k),
            Relation.ReflTransGen (StepRow E a₀ forbid) (L[j]'hjL) (L[j + m]'(by omega)) := by
          intro m
          induction m with
          | zero => intro _; exact Relation.ReflTransGen.refl
          | succ m ihm =>
            intro hm
            have h1 := ihm (by omega)
            have h2 := hstep (j + m) (by omega)
            exact Relation.ReflTransGen.tail h1 h2
        have hjk := hchain (k - j) (by omega)
        have hadd : j + (k - j) = k := by omega
        simp only [hadd, hLk] at hjk
        exact hjk
    · let L' := L ++ [c]
      have hne' : L' ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hnd' : L'.Nodup := List.nodup_append.mpr ⟨hnd, List.nodup_singleton c, by
        intro x hx y hy
        rw [List.mem_singleton] at hy
        subst hy
        intro hxy
        exact hc (hxy ▸ hx)⟩
      have hhead' : L'.head hne' = s := by
        rw [List.head_append_of_ne_nil hne, hhead]
      have hlast' : L'.getLast hne' = c := by simp [L']
      refine ⟨L', hne', hnd', hhead', hlast', ?_, ?_⟩
      · intro i hi
        have hlen' : L'.length = L.length + 1 := by simp [L']
        by_cases hi1 : i + 1 < L.length
        · have h1 : L'[i]'(by omega) = L[i]'(by omega) := List.getElem_append_left (by omega)
          have h2 : L'[i + 1]'hi = L[i + 1]'hi1 := List.getElem_append_left hi1
          rw [h1, h2]
          exact hstep i hi1
        · have heqi : i = L.length - 1 := by omega
          have h1 : L'[i]'(by omega) = b := by
            rw [List.getElem_append_left (by omega : i < L.length), ← hlast, List.getLast_eq_getElem hne]
            congr 1
          have h2 : L'[i + 1]'hi = c := by
            have : i + 1 = L.length := by omega
            simp only [L', this, List.getElem_append_right (le_refl L.length), Nat.sub_self, List.getElem_singleton]
          rw [h1, h2]
          exact hbc
      · intro w hw
        rw [List.mem_append, List.mem_singleton] at hw
        rcases hw with hwL | rfl
        · exact ⟨(hmem w hwL).1, Relation.ReflTransGen.tail (hmem w hwL).2 hbc⟩
        · exact ⟨Relation.ReflTransGen.tail hab hbc, Relation.ReflTransGen.refl⟩

lemma exists_pow_apply_eq {n : ℕ} (f : Equiv.Perm (Fin n)) (s : Fin n) :
    ∃ m : ℕ, 0 < m ∧ (f ^ m) s = s := by
  classical
  have hnotinj : ¬ Function.Injective (fun k : ℕ => (f ^ k) s) := by
    intro hinj
    haveI : Finite ℕ := Finite.of_injective _ hinj
    exact not_finite ℕ
  unfold Function.Injective at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij, hne⟩ := hnotinj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨j - i, by omega, ?_⟩
    have h1 : (f ^ i) ((f ^ (j - i)) s) = (f ^ i) s := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      exact hij.symm
    exact (f ^ i).injective h1
  · refine ⟨i - j, by omega, ?_⟩
    have h1 : (f ^ j) ((f ^ (i - j)) s) = (f ^ j) s := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
      exact hij
    exact (f ^ j).injective h1

lemma orbit_arc {n : ℕ} (a₀ a : Equiv.Perm (Fin n)) (S : Finset (Fin n)) {s : Fin n} (hs : s ∈ S) :
    let f := a.trans a₀.symm
    ∃ m : ℕ, 0 < m ∧ (f ^ m) s ∈ S ∧
      (∀ k, 0 < k → k < m → (f ^ k) s ∉ S) ∧
      (List.ofFn fun i : Fin m => (f ^ i.val) s).Nodup := by
  classical
  intro f
  have hex : ∃ m : ℕ, 0 < m ∧ (f ^ m) s ∈ S := by
    obtain ⟨m, hm, hfix⟩ := exists_pow_apply_eq f s
    exact ⟨m, hm, hfix.symm ▸ hs⟩
  let m := Nat.find hex
  have hm_spec := Nat.find_spec hex
  have hm_min : ∀ k, k < m → ¬ (0 < k ∧ (f ^ k) s ∈ S) := fun k hk => Nat.find_min hex hk
  refine ⟨m, hm_spec.1, hm_spec.2, fun k hk1 hk2 => ?_, ?_⟩
  · intro hmem
    exact hm_min k hk2 ⟨hk1, hmem⟩
  · rw [List.nodup_ofFn]
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 : (f ^ i.val) ((f ^ (j.val - i.val)) s) = (f ^ i.val) s := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        exact hij.symm
      have h2 : (f ^ (j.val - i.val)) s = s := (f ^ i.val).injective h1
      exact hm_min (j.val - i.val) (by omega) ⟨by omega, h2.symm ▸ hs⟩
    · have h1 : (f ^ j.val) ((f ^ (i.val - j.val)) s) = (f ^ j.val) s := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
        exact hij
      have h2 : (f ^ (i.val - j.val)) s = s := (f ^ j.val).injective h1
      exact hm_min (i.val - j.val) (by omega) ⟨by omega, h2.symm ▸ hs⟩

lemma step_of_orbit {n : ℕ} (a₀ a : Equiv.Perm (Fin n)) (k : ℕ) (s : Fin n) :
    let f := a.trans a₀.symm
    a ((f ^ k) s) = a₀ ((f ^ (k + 1)) s) := by
  intro f
  rw [pow_succ', Equiv.Perm.mul_apply]
  simp only [f, Equiv.trans_apply, Equiv.apply_symm_apply]

lemma case1_contradiction {p q n : ℕ}
    (G : Finset (Fin p × Fin q)) (A C J : Finset (Fin n)) (F : Finset (Fin n × Fin n))
    (P : Fin p → Fin n × Fin n) (Q : Fin q → Fin n × Fin n)
    (hP : Finset.univ.image P ⊆ A.product (C ∪ (Finset.univ \ (C ∪ J))))
    (hQ : Finset.univ.image Q ⊆ (Finset.univ \ A).product (J ∪ (Finset.univ \ (C ∪ J))))
    (hFdisj : Disjoint F (Finset.univ.image P ∪ Finset.univ.image Q))
    (h3 : ∃ (u : Fin 3 → Fin p) (v : Fin 3 → Fin q), ∀ i j, (u i, v j) ∈ G ↔ i = j)
    (hmatch : ∀ (X : Finset (Fin p)) (Y : Finset (Fin q)), X.card + Y.card ≤ 2 →
      ((∃ a : Equiv.Perm (Fin n), ∀ i, (i, a i) ∈ F ∪ (X.image P ∪ Y.image Q)) ↔
        ∃ i ∈ X, ∃ j ∈ Y, (i, j) ∈ G))
    (hnodef1 : ¬ ∃ (a₀ : Equiv.Perm (Fin n)) (r₀ : Fin n), ∀ r, r ≠ r₀ → (r, a₀ r) ∈ F) :
    False := by
  classical
  obtain ⟨u, v, huv⟩ := h3
  have hP_row : ∀ i : Fin p, (P i).1 ∈ A := fun i =>
    (Finset.mem_product.mp (hP (Finset.mem_image_of_mem P (Finset.mem_univ i)))).1
  have hQ_row : ∀ j : Fin q, (Q j).1 ∉ A := fun j =>
    (Finset.mem_sdiff.mp (Finset.mem_product.mp (hQ (Finset.mem_image_of_mem Q (Finset.mem_univ j)))).1).2
  have hPQ_ne : ∀ (i : Fin p) (j : Fin q), P i ≠ Q j := by
    intro i j heq
    exact hQ_row j (heq ▸ hP_row i)
  have hP_not_F : ∀ i : Fin p, P i ∉ F := fun i hmem =>
    Finset.disjoint_left.mp hFdisj hmem (Finset.mem_union_left _ (Finset.mem_image_of_mem P (Finset.mem_univ i)))
  have hQ_not_F : ∀ j : Fin q, Q j ∉ F := fun j hmem =>
    Finset.disjoint_left.mp hFdisj hmem (Finset.mem_union_right _ (Finset.mem_image_of_mem Q (Finset.mem_univ j)))
  have hno_single_P : ∀ (i : Fin p) (a : Equiv.Perm (Fin n)),
      ¬ ∀ r, (r, a r) ∈ F ∪ {P i} := by
    intro i a ha
    have hcard : ({i} : Finset (Fin p)).card + (∅ : Finset (Fin q)).card ≤ 2 := by simp
    have hiff := (hmatch {i} ∅ hcard).mp ⟨a, by
      intro r
      have hr := ha r
      simpa using hr⟩
    obtain ⟨_, _, j, hj, _⟩ := hiff
    simp at hj
  have hno_single_Q : ∀ (j : Fin q) (a : Equiv.Perm (Fin n)),
      ¬ ∀ r, (r, a r) ∈ F ∪ {Q j} := by
    intro j a ha
    have hcard : (∅ : Finset (Fin p)).card + ({j} : Finset (Fin q)).card ≤ 2 := by simp
    have hiff := (hmatch ∅ {j} hcard).mp ⟨a, by
      intro r
      have hr := ha r
      simpa using hr⟩
    obtain ⟨i, hi, _⟩ := hiff
    simp at hi
  have hno_pair_P : ∀ (i₁ i₂ : Fin p) (a : Equiv.Perm (Fin n)),
      ¬ ∀ r, (r, a r) ∈ F ∪ {P i₁, P i₂} := by
    intro i₁ i₂ a ha
    have hcard : ({i₁, i₂} : Finset (Fin p)).card + (∅ : Finset (Fin q)).card ≤ 2 := by
      simp only [Finset.card_empty, add_zero]
      exact Finset.card_le_two
    have hiff := (hmatch {i₁, i₂} ∅ hcard).mp ⟨a, by
      intro r
      have hr := ha r
      simpa [Finset.image_insert] using hr⟩
    obtain ⟨_, _, j, hj, _⟩ := hiff
    simp at hj
  have hno_pair_Q : ∀ (j₁ j₂ : Fin q) (a : Equiv.Perm (Fin n)),
      ¬ ∀ r, (r, a r) ∈ F ∪ {Q j₁, Q j₂} := by
    intro j₁ j₂ a ha
    have hcard : (∅ : Finset (Fin p)).card + ({j₁, j₂} : Finset (Fin q)).card ≤ 2 := by
      simp only [Finset.card_empty, zero_add]
      exact Finset.card_le_two
    have hiff := (hmatch ∅ {j₁, j₂} hcard).mp ⟨a, by
      intro r
      have hr := ha r
      simpa [Finset.image_insert] using hr⟩
    obtain ⟨i, hi, _⟩ := hiff
    simp at hi
  have hno_non_G : ∀ (i : Fin p) (j : Fin q), (i, j) ∉ G →
      ∀ (a : Equiv.Perm (Fin n)), ¬ ∀ r, (r, a r) ∈ F ∪ {P i, Q j} := by
    intro i j hnotG a ha
    have hcard : ({i} : Finset (Fin p)).card + ({j} : Finset (Fin q)).card ≤ 2 := by simp
    have hiff := (hmatch {i} {j} hcard).mp ⟨a, by
      intro r
      have hr := ha r
      simpa [Finset.union_assoc] using hr⟩
    obtain ⟨i', hi', j', hj', hG⟩ := hiff
    rw [Finset.mem_singleton] at hi' hj'
    subst hi'; subst hj'
    exact hnotG hG
  have h00G : (u 0, v 0) ∈ G := (huv 0 0).mpr rfl
  obtain ⟨a₀, ha₀⟩ := (hmatch {u 0} {v 0} (by simp)).mpr ⟨u 0, by simp, v 0, by simp, h00G⟩
  let p₀ := P (u 0)
  let q₀ := Q (v 0)
  let r₁ := p₀.1
  let r₂ := q₀.1
  have hr₁₂ : r₁ ≠ r₂ := fun heq => hQ_row (v 0) (by change r₂ ∈ A; rw [← heq]; exact hP_row (u 0))
  have ha₀_mem : ∀ r, (r, a₀ r) ∈ F ∪ {p₀, q₀} := by
    intro r
    have hr := ha₀ r
    simpa [p₀, q₀, Finset.union_assoc] using hr
  have ha₀_r₁ : a₀ r₁ = p₀.2 := by
    by_contra hne
    apply hno_single_Q (v 0) a₀
    intro r
    have hr := ha₀_mem r
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hr ⊢
    rcases hr with hF | hp | hq
    · exact Or.inl hF
    · exfalso
      have hr1 : r = r₁ := congrArg Prod.fst hp
      subst hr1
      exact hne (congrArg Prod.snd hp)
    · exact Or.inr hq
  have ha₀_r₂ : a₀ r₂ = q₀.2 := by
    by_contra hne
    apply hno_single_P (u 0) a₀
    intro r
    have hr := ha₀_mem r
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hr ⊢
    rcases hr with hF | hp | hq
    · exact Or.inl hF
    · exact Or.inr hp
    · exfalso
      have hr2 : r = r₂ := congrArg Prod.fst hq
      subst hr2
      exact hne (congrArg Prod.snd hq)
  have ha₀_F : ∀ r, r ≠ r₁ → r ≠ r₂ → (r, a₀ r) ∈ F := by
    intro r h1 h2
    have hr := ha₀_mem r
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with hF | hp | hq
    · exact hF
    · exact absurd (congrArg Prod.fst hp) h1
    · exact absurd (congrArg Prod.fst hq) h2
  let forb : Fin n → Prop := fun r => r = r₁ ∨ r = r₂
  let R := Relation.ReflTransGen (StepRow F a₀ forb)
  have hno_F_path : ∀ α β : Fin n, forb α → forb β →
      ∀ x, R α x → (x, a₀ β) ∈ F → False := by
    intro α β hα hβ x hRx hxF
    obtain ⟨L, hne, hnd, hhead, hlast, hstep, hmem⟩ := exists_nodup_chain F a₀ forb hRx
    have hL_not_other : ∀ γ, forb γ → γ ≠ α → γ ∉ L := by
      intro γ hγ hneγ hγL
      obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem hγL
      cases i with
      | zero =>
        rw [← List.head_eq_getElem hne, hhead] at hLi
        exact hneγ hLi.symm
      | succ j =>
        have hst := hstep j hi
        exact hst.1 (hLi.symm ▸ hγ)
    by_cases hαβ : α = β
    · subst hαβ
      let γ := if α = r₁ then r₂ else r₁
      have hγforb : forb γ := by
        simp only [γ, forb]
        split_ifs <;> simp
      have hγne : γ ≠ α := by
        rcases hα with rfl | rfl
        · simp [γ, hr₁₂.symm]
        · simp [γ, hr₁₂, hr₁₂.symm]
      have hγL : γ ∉ L := hL_not_other γ hγforb hγne
      apply hnodef1
      refine ⟨cyclePerm a₀ L hnd, γ, fun r hr => ?_⟩
      by_cases hrL : r ∈ L
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrL
        by_cases h1 : i + 1 < L.length
        · rw [cyclePerm_getElem_succ a₀ L hnd i h1]
          exact (hstep i h1).2
        · have hlast' : L[i]'hi = L.getLast hne := by
            rw [List.getLast_eq_getElem hne]; congr 1; omega
          rw [hlast', cyclePerm_getLast a₀ L hnd hne, hlast, hhead]
          exact hxF
      · rw [cyclePerm_of_not_mem a₀ L hnd hrL]
        have hrα : r ≠ α := fun h => hrL (h ▸ hhead ▸ List.head_mem hne)
        rcases hα with rfl | rfl
        · exact ha₀_F r hrα (by simpa [γ] using hr)
        · exact ha₀_F r (by simpa [γ, hr₁₂.symm] using hr) hrα
    · have hβL : β ∉ L := hL_not_other β hβ (Ne.symm hαβ)
      let L' := L ++ [β]
      have hne' : L' ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hnd' : L'.Nodup := List.nodup_append.mpr ⟨hnd, List.nodup_singleton β, by
        intro a ha b hb hab
        rw [List.mem_singleton] at hb
        subst hb
        exact hβL (hab ▸ ha)⟩
      apply hnodef1
      refine ⟨cyclePerm a₀ L' hnd', β, fun r hr => ?_⟩
      by_cases hrL : r ∈ L
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrL
        have hlen' : L'.length = L.length + 1 := by simp [L']
        have hi' : i + 1 < L'.length := by omega
        have hLi : L[i]'hi = L'[i]'(by omega) := (List.getElem_append_left hi).symm
        rw [hLi, cyclePerm_getElem_succ a₀ L' hnd' i hi']
        by_cases h1 : i + 1 < L.length
        · rw [← hLi, List.getElem_append_left h1]
          exact (hstep i h1).2
        · have heqi : i = L.length - 1 := by omega
          have hlast_eq : L'[i]'(by omega) = x := by
            rw [← hLi, ← hlast, List.getLast_eq_getElem hne]; congr 1
          have hnext_eq : L'[i + 1]'hi' = β := by
            have : i + 1 = L.length := by omega
            simp only [L', this, List.getElem_append_right (le_refl L.length), Nat.sub_self, List.getElem_singleton]
          rw [hlast_eq, hnext_eq]
          exact hxF
      · have hrL' : r ∉ L' := by
          simp only [L', List.mem_append, List.mem_singleton, not_or]
          exact ⟨hrL, hr⟩
        rw [cyclePerm_of_not_mem a₀ L' hnd' hrL']
        have hrα : r ≠ α := fun h => hrL (h ▸ hhead ▸ List.head_mem hne)
        rcases hα with rfl | rfl
        · rcases hβ with rfl | rfl
          · exact absurd rfl hαβ
          · exact ha₀_F r hrα hr
        · rcases hβ with rfl | rfl
          · exact ha₀_F r hr hrα
          · exact absurd rfl hαβ
  have hsingle_perm : ∀ (e : Fin n × Fin n) (α : Fin n), forb α →
      R α e.1 → (e.2 = a₀ α ∨ ∃ z, ¬ forb (a₀.symm e.2) ∧ R (a₀.symm e.2) z ∧ (z, a₀ α) ∈ F) →
      ∃ a : Equiv.Perm (Fin n), ∀ r, (r, a r) ∈ F ∪ {e, if α = r₁ then q₀ else p₀} := by
    intro e α hα hpre hsuf
    obtain ⟨L1, hne1, hnd1, hh1, hl1, hst1, hm1⟩ := exists_nodup_chain F a₀ forb hpre
    have hL1_not_other : ∀ γ, forb γ → γ ≠ α → γ ∉ L1 := by
      intro γ hγ hneγ hγL
      obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem hγL
      cases i with
      | zero => rw [← List.head_eq_getElem hne1, hh1] at hLi; exact hneγ hLi.symm
      | succ j => exact (hst1 j hi).1 (hLi.symm ▸ hγ)
    rcases hsuf with he2 | ⟨z, hnf, hRz, hzF⟩
    · refine ⟨cyclePerm a₀ L1 hnd1, fun r => ?_⟩
      by_cases hrL : r ∈ L1
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrL
        by_cases h1 : i + 1 < L1.length
        · rw [cyclePerm_getElem_succ a₀ L1 hnd1 i h1]
          exact Finset.mem_union_left _ (hst1 i h1).2
        · have hl' : L1[i]'hi = L1.getLast hne1 := by
            rw [List.getLast_eq_getElem hne1]; congr 1; omega
          rw [hl', cyclePerm_getLast a₀ L1 hnd1 hne1, hl1, hh1, ← he2]
          exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · rw [cyclePerm_of_not_mem a₀ L1 hnd1 hrL]
        have hrα : r ≠ α := fun h => hrL (h ▸ hh1 ▸ List.head_mem hne1)
        rcases hα with rfl | rfl
        · by_cases hr2 : r = r₂
          · subst hr2
            simp only [ite_true]
            exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
              (Finset.mem_singleton.mpr (Prod.ext rfl ha₀_r₂)))
          · exact Finset.mem_union_left _ (ha₀_F r hrα hr2)
        · by_cases hr1 : r = r₁
          · subst hr1
            simp only [hr₁₂.symm, ite_false]
            exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
              (Finset.mem_singleton.mpr (Prod.ext rfl ha₀_r₁)))
          · exact Finset.mem_union_left _ (ha₀_F r hr1 hrα)
    · obtain ⟨L2, hne2, hnd2, hh2, hl2, hst2, hm2⟩ := exists_nodup_chain F a₀ forb hRz
      have hL2_not_forb : ∀ w ∈ L2, ¬ forb w := by
        intro w hw
        obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem hw
        cases i with
        | zero => rw [← List.head_eq_getElem hne2, hh2] at hLi; exact hLi ▸ hnf
        | succ j => exact hLi ▸ (hst2 j hi).1
      have hdisj : List.Disjoint L1 L2 := by
        intro w hw1 hw2
        exact hno_F_path α α hα hα z (Relation.ReflTransGen.trans (hm1 w hw1).1 (hm2 w hw2).2) hzF
      let L := L1 ++ L2
      have hne : L ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 _
      have hnd : L.Nodup := List.nodup_append.mpr ⟨hnd1, hnd2, fun a ha b hb hab => hdisj ha (hab ▸ hb)⟩
      refine ⟨cyclePerm a₀ L hnd, fun r => ?_⟩
      by_cases hrL : r ∈ L
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrL
        have hlen : L.length = L1.length + L2.length := List.length_append
        by_cases h1 : i + 1 < L1.length
        · have hiL : i + 1 < L.length := by omega
          rw [cyclePerm_getElem_succ a₀ L hnd i hiL,
            List.getElem_append_left (by omega : i < L1.length),
            List.getElem_append_left h1]
          exact Finset.mem_union_left _ (hst1 i h1).2
        · by_cases h2 : i < L1.length
          · have heqi : i = L1.length - 1 := by omega
            have hiL : i + 1 < L.length := by
              have := List.length_pos_of_ne_nil hne2; omega
            rw [cyclePerm_getElem_succ a₀ L hnd i hiL]
            have hcur : L[i]'hi = e.1 := by
              rw [List.getElem_append_left h2, ← hl1, List.getLast_eq_getElem hne1]; congr 1
            have hnxt : L[i + 1]'hiL = a₀.symm e.2 := by
              have hlen2 : 0 < L2.length := List.length_pos_of_ne_nil hne2
              have : i + 1 = L1.length := by omega
              rw [List.getElem_append_right (by omega : L1.length ≤ i + 1)]
              simp only [this, Nat.sub_self, ← List.head_eq_getElem hne2, hh2]
            rw [hcur, hnxt, Equiv.apply_symm_apply]
            exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
          · by_cases h3 : i + 1 < L.length
            · rw [cyclePerm_getElem_succ a₀ L hnd i h3,
                List.getElem_append_right (by omega : L1.length ≤ i),
                List.getElem_append_right (by omega : L1.length ≤ i + 1)]
              have hsub : i + 1 - L1.length = (i - L1.length) + 1 := by omega
              have hj : (i - L1.length) + 1 < L2.length := by omega
              simpa only [hsub] using Finset.mem_union_left _ (hst2 (i - L1.length) hj).2
            · have hlastL : L[i]'hi = L.getLast hne := by
                rw [List.getLast_eq_getElem hne]; congr 1; omega
              rw [hlastL, cyclePerm_getLast a₀ L hnd hne,
                List.getLast_append_of_ne_nil _ hne2, hl2,
                List.head_append_of_ne_nil hne1, hh1]
              exact Finset.mem_union_left _ hzF
      · rw [cyclePerm_of_not_mem a₀ L hnd hrL]
        have hr1L : r ∉ L1 := fun h => hrL (List.mem_append_left _ h)
        have hrα : r ≠ α := fun h => hr1L (h ▸ hh1 ▸ List.head_mem hne1)
        rcases hα with rfl | rfl
        · by_cases hr2 : r = r₂
          · subst hr2
            simp only [ite_true]
            exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
              (Finset.mem_singleton.mpr (Prod.ext rfl ha₀_r₂)))
          · exact Finset.mem_union_left _ (ha₀_F r hrα hr2)
        · by_cases hr1 : r = r₁
          · subst hr1
            simp only [hr₁₂.symm, ite_false]
            exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
              (Finset.mem_singleton.mpr (Prod.ext rfl ha₀_r₁)))
          · exact Finset.mem_union_left _ (ha₀_F r hr1 hrα)
  have hcombine : ∀ (e₁ e₂ : Fin n × Fin n),
      R r₁ e₁.1 →
      (e₁.2 = a₀ r₂ ∨ ∃ z₁, ¬ forb (a₀.symm e₁.2) ∧ R (a₀.symm e₁.2) z₁ ∧ (z₁, a₀ r₂) ∈ F) →
      R r₂ e₂.1 →
      (e₂.2 = a₀ r₁ ∨ ∃ z₂, ¬ forb (a₀.symm e₂.2) ∧ R (a₀.symm e₂.2) z₂ ∧ (z₂, a₀ r₁) ∈ F) →
      (¬ ∃ a : Equiv.Perm (Fin n), ∀ r, (r, a r) ∈ F ∪ {e₂, q₀}) →
      (¬ ∃ a : Equiv.Perm (Fin n), ∀ r, (r, a r) ∈ F ∪ {e₂, p₀}) →
      ∃ a : Equiv.Perm (Fin n), ∀ r, (r, a r) ∈ F ∪ {e₁, e₂} := by
    intro e₁ e₂ hpre1 hsuf1 hpre2 hsuf2 hno2q hno2p
    obtain ⟨A1, hneA1, hndA1, hhA1, hlA1, hstA1, hmA1⟩ := exists_nodup_chain F a₀ forb hpre1
    obtain ⟨A2, hneA2, hndA2, hhA2, hlA2, hstA2, hmA2⟩ := exists_nodup_chain F a₀ forb hpre2
    have hA1_nr2 : r₂ ∉ A1 := by
      intro hr2
      obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem hr2
      cases i with
      | zero => rw [← List.head_eq_getElem hneA1, hhA1] at hLi; exact hr₁₂ hLi
      | succ j => exact (hstA1 j hi).1 (Or.inr hLi)
    have hA2_nr1 : r₁ ∉ A2 := by
      intro hr1
      obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem hr1
      cases i with
      | zero => rw [← List.head_eq_getElem hneA2, hhA2] at hLi; exact hr₁₂ hLi.symm
      | succ j => exact (hstA2 j hi).1 (Or.inl hLi)
    have hA12_disj : List.Disjoint A1 A2 := by
      intro w hw1 hw2
      have hR1e2 : R r₁ e₂.1 := Relation.ReflTransGen.trans (hmA1 w hw1).1 (hmA2 w hw2).2
      have hres := hsingle_perm e₂ r₁ (Or.inl rfl) hR1e2 hsuf2
      simp only [ite_true] at hres
      exact hno2q hres
    have hbuild_side : ∀ (e : Fin n × Fin n) (α β : Fin n) (A : List (Fin n)) (hneA : A ≠ []),
        A.Nodup → A.head hneA = α → A.getLast hneA = e.1 →
        (∀ i (hi : i + 1 < A.length), StepRow F a₀ forb (A[i]'(by omega)) (A[i + 1]'hi)) →
        (∀ w ∈ A, R α w ∧ R w e.1) →
        forb α → forb β →
        (e.2 = a₀ β ∨ ∃ z, ¬ forb (a₀.symm e.2) ∧ R (a₀.symm e.2) z ∧ (z, a₀ β) ∈ F) →
        ∃ (B : List (Fin n)), B.Nodup ∧ (∀ w ∈ B, ¬ forb w) ∧
          List.Disjoint A B ∧
          (∀ i (hi : i + 1 < (A ++ B).length), ((A ++ B)[i]'(by omega), a₀ ((A ++ B)[i + 1]'hi)) ∈ F ∪ {e}) ∧
          (((A ++ B).getLast (List.append_ne_nil_of_left_ne_nil hneA _), a₀ β) ∈ F ∪ {e}) ∧
          (∀ w ∈ B, ∃ z, R (a₀.symm e.2) w ∧ R w z ∧ (z, a₀ β) ∈ F) := by
      intro e α β A hneA hndA hhA hlA hstA hmA hα hβ hsuf
      rcases hsuf with he2 | ⟨z, hnf, hRz, hzF⟩
      · refine ⟨[], List.nodup_nil, by simp, by simp, ?_, ?_, by simp⟩
        · intro i hi
          simp only [List.append_nil] at hi ⊢
          exact Finset.mem_union_left _ (hstA i hi).2
        · simp only [List.append_nil, hlA, ← he2]
          exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · obtain ⟨B, hneB, hndB, hhB, hlB, hstB, hmB⟩ := exists_nodup_chain F a₀ forb hRz
        have hBnf : ∀ w ∈ B, ¬ forb w := by
          intro w hw
          obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem hw
          cases i with
          | zero => rw [← List.head_eq_getElem hneB, hhB] at hLi; exact hLi ▸ hnf
          | succ j => exact hLi ▸ (hstB j hi).1
        have hABdisj : List.Disjoint A B := by
          intro w hwA hwB
          exact hno_F_path α β hα hβ z (Relation.ReflTransGen.trans (hmA w hwA).1 (hmB w hwB).2) hzF
        refine ⟨B, hndB, hBnf, hABdisj, ?_, ?_, fun w hw => ⟨z, (hmB w hw).1, (hmB w hw).2, hzF⟩⟩
        · intro i hi
          by_cases h1 : i + 1 < A.length
          · rw [List.getElem_append_left (by omega : i < A.length), List.getElem_append_left h1]
            exact Finset.mem_union_left _ (hstA i h1).2
          · by_cases h2 : i < A.length
            · have hcur : (A ++ B)[i]'(by omega) = e.1 := by
                rw [List.getElem_append_left h2, ← hlA, List.getLast_eq_getElem hneA]; congr 1; omega
              have hnxt : (A ++ B)[i + 1]'hi = a₀.symm e.2 := by
                have : i + 1 = A.length := by omega
                rw [List.getElem_append_right (by omega : A.length ≤ i + 1)]
                simp only [this, Nat.sub_self, ← List.head_eq_getElem hneB, hhB]
              rw [hcur, hnxt, Equiv.apply_symm_apply]
              exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
            · rw [List.getElem_append_right (by omega : A.length ≤ i),
                List.getElem_append_right (by omega : A.length ≤ i + 1)]
              have hsub : i + 1 - A.length = (i - A.length) + 1 := by omega
              have hj : (i - A.length) + 1 < B.length := by
                have : (A ++ B).length = A.length + B.length := List.length_append
                omega
              simpa only [hsub] using Finset.mem_union_left _ (hstB (i - A.length) hj).2
        · rw [List.getLast_append_of_ne_nil _ hneB, hlB]
          exact Finset.mem_union_left _ hzF
    obtain ⟨B1, hndB1, hB1nf, hA1B1, hst1, hlast1, hmB1⟩ :=
      hbuild_side e₁ r₁ r₂ A1 hneA1 hndA1 hhA1 hlA1 hstA1 hmA1 (Or.inl rfl) (Or.inr rfl) hsuf1
    obtain ⟨B2, hndB2, hB2nf, hA2B2, hst2, hlast2, hmB2⟩ :=
      hbuild_side e₂ r₂ r₁ A2 hneA2 hndA2 hhA2 hlA2 hstA2 hmA2 (Or.inr rfl) (Or.inl rfl) hsuf2
    have hA1B2 : List.Disjoint A1 B2 := by
      intro w hw1 hw2
      obtain ⟨z₂, _, hRwz, hzF⟩ := hmB2 w hw2
      exact hno_F_path r₁ r₁ (Or.inl rfl) (Or.inl rfl) z₂
        (Relation.ReflTransGen.trans (hmA1 w hw1).1 hRwz) hzF
    have hA2B1 : List.Disjoint A2 B1 := by
      intro w hw2 hw1
      obtain ⟨z₁, _, hRwz, hzF⟩ := hmB1 w hw1
      exact hno_F_path r₂ r₂ (Or.inr rfl) (Or.inr rfl) z₁
        (Relation.ReflTransGen.trans (hmA2 w hw2).1 hRwz) hzF
    have hB1B2 : List.Disjoint B1 B2 := by
      intro w hw1 hw2
      obtain ⟨z₁, _, hRwz1, hz1F⟩ := hmB1 w hw1
      obtain ⟨z₂, hRy2w, _, _⟩ := hmB2 w hw2
      have hnf2 : ¬ forb (a₀.symm e₂.2) := by
        rcases hsuf2 with he2 | ⟨_, hnf, _, _⟩
        · exfalso
          have hRw : R r₁ w := by rwa [he2, Equiv.symm_apply_apply] at hRy2w
          exact hno_F_path r₁ r₂ (Or.inl rfl) (Or.inr rfl) z₁
            (Relation.ReflTransGen.trans hRw hRwz1) hz1F
        · exact hnf
      have hres := hsingle_perm e₂ r₂ (Or.inr rfl) hpre2
        (Or.inr ⟨z₁, hnf2, Relation.ReflTransGen.trans hRy2w hRwz1, hz1F⟩)
      simp only [hr₁₂.symm, ite_false] at hres
      exact hno2p hres
    let L1 := A1 ++ B1
    let L2 := A2 ++ B2
    let L := L1 ++ L2
    have hne1 : L1 ≠ [] := List.append_ne_nil_of_left_ne_nil hneA1 _
    have hne2 : L2 ≠ [] := List.append_ne_nil_of_left_ne_nil hneA2 _
    have hneL : L ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 _
    have hnd1 : L1.Nodup := List.nodup_append.mpr ⟨hndA1, hndB1, fun a ha b hb h => hA1B1 ha (h ▸ hb)⟩
    have hnd2 : L2.Nodup := List.nodup_append.mpr ⟨hndA2, hndB2, fun a ha b hb h => hA2B2 ha (h ▸ hb)⟩
    have hdisj12 : List.Disjoint L1 L2 := by
      intro w hw1 hw2
      rw [List.mem_append] at hw1 hw2
      rcases hw1 with h1 | h1 <;> rcases hw2 with h2 | h2
      · exact hA12_disj h1 h2
      · exact hA1B2 h1 h2
      · exact hA2B1 h2 h1
      · exact hB1B2 h1 h2
    have hndL : L.Nodup := List.nodup_append.mpr ⟨hnd1, hnd2, fun a ha b hb h => hdisj12 ha (h ▸ hb)⟩
    refine ⟨cyclePerm a₀ L hndL, cyclePerm_mem_of_chain a₀ L hndL hneL
      (fun x => x ∈ F ∪ {e₁, e₂}) ?_ ?_ ?_⟩
    · intro i hi
      by_cases h1 : i + 1 < L1.length
      · rw [List.getElem_append_left (by omega : i < L1.length), List.getElem_append_left h1]
        have hm := hst1 i h1
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with hF | he
        · exact Or.inl hF
        · exact Or.inr (Or.inl he)
      · by_cases h2 : i < L1.length
        · have hcur : L[i]'(by omega) = L1.getLast hne1 := by
            rw [List.getElem_append_left h2, List.getLast_eq_getElem hne1]; congr 1; omega
          have hnxt : L[i + 1]'hi = r₂ := by
            have : i + 1 = L1.length := by omega
            rw [List.getElem_append_right (by omega : L1.length ≤ i + 1)]
            simp only [this, Nat.sub_self, ← List.head_eq_getElem hne2, L2,
              List.head_append_of_ne_nil hneA2, hhA2]
          rw [hcur, hnxt]
          have hm := hlast1
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with hF | he
          · exact Or.inl hF
          · exact Or.inr (Or.inl he)
        · rw [List.getElem_append_right (by omega : L1.length ≤ i),
            List.getElem_append_right (by omega : L1.length ≤ i + 1)]
          have hsub : i + 1 - L1.length = (i - L1.length) + 1 := by omega
          have hj : (i - L1.length) + 1 < L2.length := by
            have : L.length = L1.length + L2.length := List.length_append
            omega
          have hm := hst2 (i - L1.length) hj
          simp only [hsub, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with hF | he
          · exact Or.inl hF
          · exact Or.inr (Or.inr he)
    · rw [List.getLast_append_of_ne_nil _ hne2, List.head_append_of_ne_nil hne1,
        List.head_append_of_ne_nil hneA1, hhA1]
      have hm := hlast2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with hF | he
      · exact Or.inl hF
      · exact Or.inr (Or.inr he)
    · intro r hrL
      have hr1 : r ≠ r₁ := fun h => hrL (List.mem_append_left _ (List.mem_append_left _ (h ▸ hhA1 ▸ List.head_mem hneA1)))
      have hr2 : r ≠ r₂ := fun h => hrL (List.mem_append_right _ (List.mem_append_left _ (h ▸ hhA2 ▸ List.head_mem hneA2)))
      exact Finset.mem_union_left _ (ha₀_F r hr1 hr2)
  have hextract : ∀ k : Fin 3, k ≠ 0 →
      (R r₁ (P (u k)).1 ∧
        ((P (u k)).2 = a₀ r₂ ∨ ∃ z, ¬ forb (a₀.symm (P (u k)).2) ∧ R (a₀.symm (P (u k)).2) z ∧ (z, a₀ r₂) ∈ F) ∧
       R r₂ (Q (v k)).1 ∧
        ((Q (v k)).2 = a₀ r₁ ∨ ∃ z, ¬ forb (a₀.symm (Q (v k)).2) ∧ R (a₀.symm (Q (v k)).2) z ∧ (z, a₀ r₁) ∈ F)) ∨
      (R r₂ (P (u k)).1 ∧
        ((P (u k)).2 = a₀ r₁ ∨ ∃ z, ¬ forb (a₀.symm (P (u k)).2) ∧ R (a₀.symm (P (u k)).2) z ∧ (z, a₀ r₁) ∈ F) ∧
       R r₁ (Q (v k)).1 ∧
        ((Q (v k)).2 = a₀ r₂ ∨ ∃ z, ¬ forb (a₀.symm (Q (v k)).2) ∧ R (a₀.symm (Q (v k)).2) z ∧ (z, a₀ r₂) ∈ F)) := by
    intro k hk0
    have hkkG : (u k, v k) ∈ G := (huv k k).mpr rfl
    have hk0G : (u k, v 0) ∉ G := fun h => hk0 ((huv k 0).mp h)
    have h0kG : (u 0, v k) ∉ G := fun h => hk0 ((huv 0 k).mp h).symm
    obtain ⟨ak, hak⟩ := (hmatch {u k} {v k} (by simp)).mpr ⟨u k, by simp, v k, by simp, hkkG⟩
    let pk := P (u k)
    let qk := Q (v k)
    have hak_mem : ∀ r, (r, ak r) ∈ F ∪ {pk, qk} := by
      intro r
      have hr := hak r
      simpa [pk, qk, Finset.union_assoc] using hr
    let S : Finset (Fin n) := {r₁, r₂}
    let f := ak.trans a₀.symm
    obtain ⟨m1, hm1_pos, hm1_mem, hm1_out, hnd1⟩ := orbit_arc a₀ ak S (Finset.mem_insert_self r₁ {r₂})
    obtain ⟨m2, hm2_pos, hm2_mem, hm2_out, hnd2⟩ :=
      orbit_arc a₀ ak S (Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂))
    let t1 := (f ^ m1) r₁
    let t2 := (f ^ m2) r₂
    have ht_ne : t1 ≠ t2 := by
      intro heq
      have ht1S : t1 = r₁ ∨ t1 = r₂ := by
        simpa [S, t1] using hm1_mem
      rcases ht1S with ht1 | ht1
      · change (f ^ m1) r₁ = r₁ at ht1
        have ht2 : (f ^ m2) r₂ = r₁ := heq.symm.trans ht1
        by_cases hle : m1 ≤ m2
        · have hsub : (f ^ (m2 - m1)) r₂ = r₁ := by
            have h1 : (f ^ m1) ((f ^ (m2 - m1)) r₂) = (f ^ m1) r₁ := by
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle, ht2, ht1]
            exact (f ^ m1).injective h1
          by_cases heqm : m2 = m1
          · simp only [heqm, Nat.sub_self, pow_zero, Equiv.Perm.one_apply] at hsub
            exact hr₁₂ hsub.symm
          · exact hm2_out (m2 - m1) (by omega) (by omega)
              (hsub.symm ▸ Finset.mem_insert_self r₁ {r₂})
        · have hsub : (f ^ (m1 - m2)) r₁ = r₂ := by
            have h1 : (f ^ m2) ((f ^ (m1 - m2)) r₁) = (f ^ m2) r₂ := by
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (by omega), ht1, ht2]
            exact (f ^ m2).injective h1
          exact hm1_out (m1 - m2) (by omega) (by omega)
            (hsub.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂))
      · change (f ^ m1) r₁ = r₂ at ht1
        have ht2 : (f ^ m2) r₂ = r₂ := heq.symm.trans ht1
        by_cases hle : m2 ≤ m1
        · have hsub : (f ^ (m1 - m2)) r₁ = r₂ := by
            have h1 : (f ^ m2) ((f ^ (m1 - m2)) r₁) = (f ^ m2) r₂ := by
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle, ht1, ht2]
            exact (f ^ m2).injective h1
          by_cases heqm : m1 = m2
          · simp only [heqm, Nat.sub_self, pow_zero, Equiv.Perm.one_apply] at hsub
            exact hr₁₂ hsub
          · exact hm1_out (m1 - m2) (by omega) (by omega)
              (hsub.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂))
        · have hsub : (f ^ (m2 - m1)) r₂ = r₁ := by
            have h1 : (f ^ m1) ((f ^ (m2 - m1)) r₂) = (f ^ m1) r₁ := by
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (by omega), ht2, ht1]
            exact (f ^ m1).injective h1
          exact hm2_out (m2 - m1) (by omega) (by omega)
            (hsub.symm ▸ Finset.mem_insert_self r₁ {r₂})
    have hdisj_arcs : ∀ i1 i2, i1 < m1 → i2 < m2 → (f ^ i1) r₁ ≠ (f ^ i2) r₂ := by
      intro i1 i2 hi1 hi2 heq
      by_cases hle : i1 ≤ i2
      · have h1 : (f ^ i1) r₁ = (f ^ i1) ((f ^ (i2 - i1)) r₂) := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle]; exact heq
        have h2 : r₁ = (f ^ (i2 - i1)) r₂ := (f ^ i1).injective h1
        by_cases heqi : i1 = i2
        · simp only [heqi, Nat.sub_self, pow_zero, Equiv.Perm.one_apply] at h2
          exact hr₁₂ h2
        · exact hm2_out (i2 - i1) (by omega) (by omega)
            (h2 ▸ Finset.mem_insert_self r₁ {r₂})
      · have h1 : (f ^ i2) ((f ^ (i1 - i2)) r₁) = (f ^ i2) r₂ := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (by omega)]; exact heq
        have h2 : (f ^ (i1 - i2)) r₁ = r₂ := (f ^ i2).injective h1
        exact hm1_out (i1 - i2) (by omega) (by omega)
          (h2.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂))
    have harc_needs_mark : ∀ (α : Fin n) (m : ℕ), forb α → 0 < m → (f ^ m) α ∈ S →
        (∀ j, 0 < j → j < m → (f ^ j) α ∉ S) →
        ∃ j < m, ((f ^ j) α, ak ((f ^ j) α)) ∉ F := by
      intro α m hα hmpos hmS hout
      by_contra hallF
      push Not at hallF
      have hreach : ∀ j, j < m → R α ((f ^ j) α) := by
        intro j
        induction j with
        | zero => intro _; exact Relation.ReflTransGen.refl
        | succ j ih =>
          intro hj
          have h1 := ih (by omega)
          have hnf : ¬ forb ((f ^ (j + 1)) α) := by
            intro hfb
            apply hout (j + 1) (by omega) hj
            rcases hfb with h | h <;> simp [S, h]
          have hF := hallF j (by omega)
          rw [step_of_orbit a₀ ak j α] at hF
          exact Relation.ReflTransGen.tail h1 ⟨hnf, hF⟩
      have hlastF := hallF (m - 1) (by omega)
      have hsub : m - 1 + 1 = m := by omega
      rw [step_of_orbit a₀ ak (m - 1) α, hsub] at hlastF
      have hβ : forb ((f ^ m) α) := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmS
        exact hmS
      exact hno_F_path α ((f ^ m) α) hα hβ ((f ^ (m - 1)) α) (hreach (m - 1) (by omega)) hlastF
    have harc_has_unique_mark : ∀ (α : Fin n) (m : ℕ) (e : Fin n × Fin n),
        forb α → 0 < m → (f ^ m) α ∈ S →
        (∀ j, 0 < j → j < m → (f ^ j) α ∉ S) →
        (∀ j, j < m → ((f ^ j) α, ak ((f ^ j) α)) ∈ F ∪ {e}) →
        R α e.1 ∧
          (e.2 = a₀ ((f ^ m) α) ∨
            ∃ z, ¬ forb (a₀.symm e.2) ∧ R (a₀.symm e.2) z ∧ (z, a₀ ((f ^ m) α)) ∈ F) := by
      intro α m e hα hmpos hmS hout hsub
      obtain ⟨j₀, hj₀lt, hj₀nF⟩ := harc_needs_mark α m hα hmpos hmS hout
      have hj₀_eq : ((f ^ j₀) α, ak ((f ^ j₀) α)) = e := by
        have hm := hsub j₀ hj₀lt
        rw [Finset.mem_union, Finset.mem_singleton] at hm
        exact hm.resolve_left hj₀nF
      have hother_F : ∀ j, j < m → j ≠ j₀ → ((f ^ j) α, ak ((f ^ j) α)) ∈ F := by
        intro j hj hne
        have hm := hsub j hj
        rw [Finset.mem_union, Finset.mem_singleton] at hm
        refine hm.resolve_right fun heq => hne ?_
        have hrow : (f ^ j) α = (f ^ j₀) α := (congrArg Prod.fst heq).trans (congrArg Prod.fst hj₀_eq).symm
        by_contra hne'
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have h1 : (f ^ j) ((f ^ (j₀ - j)) α) = (f ^ j) α := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
            exact hrow.symm
          have h2 := (f ^ j).injective h1
          exact hout (j₀ - j) (by omega) (by omega) (h2.symm ▸ (by rcases hα with rfl | rfl <;> simp [S]))
        · have h1 : (f ^ j₀) ((f ^ (j - j₀)) α) = (f ^ j₀) α := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
            exact hrow
          have h2 := (f ^ j₀).injective h1
          exact hout (j - j₀) (by omega) (by omega) (h2.symm ▸ (by rcases hα with rfl | rfl <;> simp [S]))
      have hpre : R α e.1 := by
        have hgo : ∀ j, j ≤ j₀ → R α ((f ^ j) α) := by
          intro j
          induction j with
          | zero => intro _; exact Relation.ReflTransGen.refl
          | succ j ih =>
            intro hj
            have h1 := ih (by omega)
            have hnf : ¬ forb ((f ^ (j + 1)) α) := fun hfb =>
              hout (j + 1) (by omega) (by omega) (by rcases hfb with h | h <;> simp [S, h])
            have hF := hother_F j (by omega) (by omega)
            rw [step_of_orbit a₀ ak j α] at hF
            exact Relation.ReflTransGen.tail h1 ⟨hnf, hF⟩
        have h0 := hgo j₀ (le_refl j₀)
        have hfst : (f ^ j₀) α = e.1 := congrArg Prod.fst hj₀_eq
        rwa [hfst] at h0
      refine ⟨hpre, ?_⟩
      by_cases hlast : j₀ + 1 = m
      · left
        have hs := congrArg Prod.snd hj₀_eq
        rw [← hs, step_of_orbit a₀ ak j₀ α, hlast]
      · right
        have hj1lt : j₀ + 1 < m := by omega
        have hsymm : a₀.symm e.2 = (f ^ (j₀ + 1)) α := by
          have hs := congrArg Prod.snd hj₀_eq
          rw [← hs, step_of_orbit a₀ ak j₀ α, Equiv.symm_apply_apply]
        have hnf : ¬ forb (a₀.symm e.2) := by
          rw [hsymm]
          intro hfb
          exact hout (j₀ + 1) (by omega) hj1lt (by rcases hfb with h | h <;> simp [S, h])
        have hsuf : ∀ d, j₀ + 1 + d < m → R ((f ^ (j₀ + 1)) α) ((f ^ (j₀ + 1 + d)) α) := by
          intro d
          induction d with
          | zero => intro _; exact Relation.ReflTransGen.refl
          | succ d ih =>
            intro hd
            have h1 := ih (by omega)
            have hnf' : ¬ forb ((f ^ (j₀ + 1 + d + 1)) α) := fun hfb =>
              hout (j₀ + 1 + d + 1) (by omega) hd (by rcases hfb with h | h <;> simp [S, h])
            have hF := hother_F (j₀ + 1 + d) (by omega) (by omega)
            rw [step_of_orbit a₀ ak (j₀ + 1 + d) α] at hF
            exact Relation.ReflTransGen.tail h1 ⟨hnf', hF⟩
        refine ⟨(f ^ (m - 1)) α, hnf, ?_, ?_⟩
        · rw [hsymm]
          have h1 := hsuf (m - 1 - (j₀ + 1)) (by omega)
          have heq : j₀ + 1 + (m - 1 - (j₀ + 1)) = m - 1 := by omega
          rwa [heq] at h1
        · have hF := hother_F (m - 1) (by omega) (by omega)
          have hsub : m - 1 + 1 = m := by omega
          rwa [step_of_orbit a₀ ak (m - 1) α, hsub] at hF
    obtain ⟨j1, hj1lt, hj1nF⟩ := harc_needs_mark r₁ m1 (Or.inl rfl) hm1_pos hm1_mem hm1_out
    obtain ⟨j2, hj2lt, hj2nF⟩ := harc_needs_mark r₂ m2 (Or.inr rfl) hm2_pos hm2_mem hm2_out
    have h1_pq : ((f ^ j1) r₁, ak ((f ^ j1) r₁)) = pk ∨ ((f ^ j1) r₁, ak ((f ^ j1) r₁)) = qk := by
      have hm := hak_mem ((f ^ j1) r₁)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_left hj1nF
    have h2_pq : ((f ^ j2) r₂, ak ((f ^ j2) r₂)) = pk ∨ ((f ^ j2) r₂, ak ((f ^ j2) r₂)) = qk := by
      have hm := hak_mem ((f ^ j2) r₂)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_left hj2nF
    have h12_ne : ((f ^ j1) r₁, ak ((f ^ j1) r₁)) ≠ ((f ^ j2) r₂, ak ((f ^ j2) r₂)) := fun h =>
      hdisj_arcs j1 j2 hj1lt hj2lt (congrArg Prod.fst h)
    have hcases : (∀ j < m1, ((f ^ j) r₁, ak ((f ^ j) r₁)) ∈ F ∪ {pk}) ∧
                  (∀ j < m2, ((f ^ j) r₂, ak ((f ^ j) r₂)) ∈ F ∪ {qk}) ∨
                  (∀ j < m1, ((f ^ j) r₁, ak ((f ^ j) r₁)) ∈ F ∪ {qk}) ∧
                  (∀ j < m2, ((f ^ j) r₂, ak ((f ^ j) r₂)) ∈ F ∪ {pk}) := by
      rcases h1_pq with h1p | h1q
      · rcases h2_pq with h2p | h2q
        · exact absurd (h1p.trans h2p.symm) h12_ne
        · left
          refine ⟨fun j hj => ?_, fun j hj => ?_⟩
          · have hm := hak_mem ((f ^ j) r₁)
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with hF | hp | hq
            · exact Or.inl hF
            · exact Or.inr hp
            · exfalso
              exact hdisj_arcs j j2 hj hj2lt ((congrArg Prod.fst hq).trans (congrArg Prod.fst h2q).symm)
          · have hm := hak_mem ((f ^ j) r₂)
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with hF | hp | hq
            · exact Or.inl hF
            · exfalso
              exact hdisj_arcs j1 j hj1lt hj ((congrArg Prod.fst h1p).trans (congrArg Prod.fst hp).symm)
            · exact Or.inr hq
      · rcases h2_pq with h2p | h2q
        · right
          refine ⟨fun j hj => ?_, fun j hj => ?_⟩
          · have hm := hak_mem ((f ^ j) r₁)
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with hF | hp | hq
            · exact Or.inl hF
            · exfalso
              exact hdisj_arcs j j2 hj hj2lt ((congrArg Prod.fst hp).trans (congrArg Prod.fst h2p).symm)
            · exact Or.inr hq
          · have hm := hak_mem ((f ^ j) r₂)
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with hF | hp | hq
            · exact Or.inl hF
            · exact Or.inr hp
            · exfalso
              exact hdisj_arcs j1 j hj1lt hj ((congrArg Prod.fst h1q).trans (congrArg Prod.fst hq).symm)
        · exact absurd (h1q.trans h2q.symm) h12_ne
    have ht1_cases : t1 = r₁ ∧ t2 = r₂ ∨ t1 = r₂ ∧ t2 = r₁ := by
      have h1 : t1 = r₁ ∨ t1 = r₂ := by simpa [S, t1] using hm1_mem
      have h2 : t2 = r₁ ∨ t2 = r₂ := by simpa [S, t2] using hm2_mem
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) ht_ne
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) ht_ne
    rcases hcases with ⟨h1p, h2q⟩ | ⟨h1q, h2p⟩
    · obtain ⟨hp_pre, hp_suf⟩ := harc_has_unique_mark r₁ m1 pk (Or.inl rfl) hm1_pos hm1_mem hm1_out h1p
      obtain ⟨hq_pre, hq_suf⟩ := harc_has_unique_mark r₂ m2 qk (Or.inr rfl) hm2_pos hm2_mem hm2_out h2q
      rcases ht1_cases with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
      · exfalso
        have hp_suf' : pk.2 = a₀ r₁ ∨ ∃ z, ¬ forb (a₀.symm pk.2) ∧ R (a₀.symm pk.2) z ∧ (z, a₀ r₁) ∈ F := by
          simpa [t1, ht1] using hp_suf
        have hres := hsingle_perm pk r₁ (Or.inl rfl) hp_pre hp_suf'
        simp only [ite_true] at hres
        exact hno_non_G (u k) (v 0) hk0G hres.choose hres.choose_spec
      · left
        exact ⟨hp_pre, by simpa [t1, ht1] using hp_suf, hq_pre, by simpa [t2, ht2] using hq_suf⟩
    · obtain ⟨hq_pre, hq_suf⟩ := harc_has_unique_mark r₁ m1 qk (Or.inl rfl) hm1_pos hm1_mem hm1_out h1q
      obtain ⟨hp_pre, hp_suf⟩ := harc_has_unique_mark r₂ m2 pk (Or.inr rfl) hm2_pos hm2_mem hm2_out h2p
      rcases ht1_cases with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
      · exfalso
        have hp_suf' : pk.2 = a₀ r₂ ∨ ∃ z, ¬ forb (a₀.symm pk.2) ∧ R (a₀.symm pk.2) z ∧ (z, a₀ r₂) ∈ F := by
          simpa [t2, ht2] using hp_suf
        have hres := hsingle_perm pk r₂ (Or.inr rfl) hp_pre hp_suf'
        simp only [hr₁₂.symm, ite_false] at hres
        exact hno_pair_P (u k) (u 0) hres.choose hres.choose_spec
      · right
        exact ⟨hp_pre, by simpa [t2, ht2] using hp_suf, hq_pre, by simpa [t1, ht1] using hq_suf⟩
  have he1 := hextract 1 (by decide)
  have he2 := hextract 2 (by decide)
  have h12nG : (u 1, v 2) ∉ G := fun h => by have := (huv 1 2).mp h; exact absurd this (by decide)
  have h21nG : (u 2, v 1) ∉ G := fun h => by have := (huv 2 1).mp h; exact absurd this (by decide)
  have h10nG : (u 1, v 0) ∉ G := fun h => by have := (huv 1 0).mp h; exact absurd this (by decide)
  have h20nG : (u 2, v 0) ∉ G := fun h => by have := (huv 2 0).mp h; exact absurd this (by decide)
  have h01nG : (u 0, v 1) ∉ G := fun h => by have := (huv 0 1).mp h; exact absurd this (by decide)
  have h02nG : (u 0, v 2) ∉ G := fun h => by have := (huv 0 2).mp h; exact absurd this (by decide)
  rcases he1 with ⟨hp1_1, hp1_2, hq1_1, hq1_2⟩ | ⟨hp1_1, hp1_2, hq1_1, hq1_2⟩
  · rcases he2 with ⟨hp2_1, hp2_2, hq2_1, hq2_2⟩ | ⟨hp2_1, hp2_2, hq2_1, hq2_2⟩
    · obtain ⟨a, ha⟩ := hcombine (P (u 1)) (Q (v 2)) hp1_1 hp1_2 hq2_1 hq2_2
        (fun ⟨a, ha⟩ => hno_pair_Q (v 2) (v 0) a ha)
        (fun ⟨a, ha⟩ => hno_non_G (u 0) (v 2) h02nG a (fun r => by
          have hr := ha r
          rw [Finset.pair_comm] at hr
          exact hr))
      exact hno_non_G (u 1) (v 2) h12nG a ha
    · obtain ⟨a, ha⟩ := hcombine (P (u 1)) (P (u 2)) hp1_1 hp1_2 hp2_1 hp2_2
        (fun ⟨a, ha⟩ => hno_non_G (u 2) (v 0) h20nG a ha)
        (fun ⟨a, ha⟩ => hno_pair_P (u 2) (u 0) a ha)
      exact hno_pair_P (u 1) (u 2) a ha
  · rcases he2 with ⟨hp2_1, hp2_2, hq2_1, hq2_2⟩ | ⟨hp2_1, hp2_2, hq2_1, hq2_2⟩
    · obtain ⟨a, ha⟩ := hcombine (P (u 2)) (P (u 1)) hp2_1 hp2_2 hp1_1 hp1_2
        (fun ⟨a, ha⟩ => hno_non_G (u 1) (v 0) h10nG a ha)
        (fun ⟨a, ha⟩ => hno_pair_P (u 1) (u 0) a ha)
      exact hno_pair_P (u 2) (u 1) a ha
    · obtain ⟨a, ha⟩ := hcombine (Q (v 1)) (P (u 2)) hq1_1 hq1_2 hp2_1 hp2_2
        (fun ⟨a, ha⟩ => hno_non_G (u 2) (v 0) h20nG a ha)
        (fun ⟨a, ha⟩ => hno_pair_P (u 2) (u 0) a ha)
      exact hno_non_G (u 2) (v 1) h21nG a (fun r => by
        have hr := ha r
        rw [Finset.pair_comm] at hr
        exact hr)

lemma case2_construct {p q n : ℕ}
    (G : Finset (Fin p × Fin q)) (A C J : Finset (Fin n)) (F : Finset (Fin n × Fin n))
    (P : Fin p → Fin n × Fin n) (Q : Fin q → Fin n × Fin n)
    (hCJ : Disjoint C J)
    (hP : Finset.univ.image P ⊆ A.product (C ∪ (Finset.univ \ (C ∪ J))))
    (hQ : Finset.univ.image Q ⊆ (Finset.univ \ A).product (J ∪ (Finset.univ \ (C ∪ J))))
    (hF : F ⊆ A.product (C ∪ (Finset.univ \ (C ∪ J))) ∪
      (Finset.univ \ A).product (J ∪ (Finset.univ \ (C ∪ J))))
    (hFdisj : Disjoint F (Finset.univ.image P ∪ Finset.univ.image Q))
    (hmatch : ∀ (X : Finset (Fin p)) (Y : Finset (Fin q)), X.card + Y.card ≤ 2 →
      ((∃ a : Equiv.Perm (Fin n), ∀ i, (i, a i) ∈ F ∪ (X.image P ∪ Y.image Q)) ↔
        ∃ i ∈ X, ∃ j ∈ Y, (i, j) ∈ G))
    (a₀ : Equiv.Perm (Fin n)) (r₀ : Fin n) (ha₀_F : ∀ r, r ≠ r₀ → (r, a₀ r) ∈ F) :
    let S := Finset.univ \ (C ∪ J)
    let k := A.card - C.card
    ∃ (H K : Finset (Fin n)) (U : Fin n → Finset (Fin p))
      (V : Fin n → Finset (Fin q)) (x : Fin p → Bool) (y : Fin q → Bool),
      H ∪ K ⊆ S ∧ Disjoint H K ∧
      H.card ≤ S.card - k + 1 ∧ K.card ≤ k + 1 ∧
      (∀ i j, (i, j) ∈ G ↔ ∃ h ∈ H ∪ K, i ∈ U h ∧ j ∈ V h) ∧
      (∀ h ∈ H ∪ K, ∀ i ∈ U h, ∀ j ∈ V h,
        x i = decide (h ∈ H) ∧ y j = decide (h ∈ H)) := by
  classical
  intro S k
  let c₀ := a₀ r₀
  let forb : Fin n → Prop := fun r => r = r₀
  let R := Relation.ReflTransGen (StepRow F a₀ forb)
  let Reach0 : Fin n → Prop := fun r => R r₀ r
  let ReachC : Fin n → Prop := fun c => c = c₀ ∨ ∃ z, z ≠ r₀ ∧ R (a₀.symm c) z ∧ (z, c₀) ∈ F
  let ReachRC : Fin n → Fin n → Prop := fun c r => c ≠ c₀ ∧ R (a₀.symm c) r
  have hP_mem : ∀ i : Fin p, (P i).1 ∈ A ∧ (P i).2 ∈ C ∪ S := fun i =>
    Finset.mem_product.mp (hP (Finset.mem_image_of_mem P (Finset.mem_univ i)))
  have hQ_mem : ∀ j : Fin q, (Q j).1 ∉ A ∧ (Q j).2 ∈ J ∪ S := fun j => by
    have h := Finset.mem_product.mp (hQ (Finset.mem_image_of_mem Q (Finset.mem_univ j)))
    exact ⟨(Finset.mem_sdiff.mp h.1).2, h.2⟩
  have hF_col_of_A : ∀ {r c}, (r, c) ∈ F → r ∈ A → c ∈ C ∪ S := by
    intro r c hrc hrA
    have h := hF hrc
    rw [Finset.mem_union] at h
    rcases h with hl | hr
    · exact (Finset.mem_product.mp hl).2
    · exact absurd hrA (Finset.mem_sdiff.mp (Finset.mem_product.mp hr).1).2
  have hF_col_of_notA : ∀ {r c}, (r, c) ∈ F → r ∉ A → c ∈ J ∪ S := by
    intro r c hrc hrnA
    have h := hF hrc
    rw [Finset.mem_union] at h
    rcases h with hl | hr
    · exact absurd (Finset.mem_product.mp hl).1 hrnA
    · exact (Finset.mem_product.mp hr).2
  have hF_row_of_C : ∀ {r c}, (r, c) ∈ F → c ∈ C → r ∈ A := by
    intro r c hrc hcC
    by_contra hrnA
    have hcJS := hF_col_of_notA hrc hrnA
    rw [Finset.mem_union] at hcJS
    rcases hcJS with hcJ | hcS
    · exact Finset.disjoint_left.mp hCJ hcC hcJ
    · exact (Finset.mem_sdiff.mp hcS).2 (Finset.mem_union_left _ hcC)
  have hno_F : ∀ z, R r₀ z → (z, c₀) ∈ F → False := by
    intro z hRz hzF
    obtain ⟨L, hne, hnd, hh, hl, hst, _⟩ := exists_nodup_chain F a₀ forb hRz
    have ha : ∀ r, (r, cyclePerm a₀ L hnd r) ∈ F :=
      cyclePerm_mem_of_chain a₀ L hnd hne (· ∈ F)
        (fun i hi => (hst i hi).2) (by rw [hl, hh]; exact hzF)
        (fun r hrL => ha₀_F r (fun h => hrL (h ▸ hh ▸ List.head_mem hne)))
    have hiff := (hmatch ∅ ∅ (by simp)).mp ⟨cyclePerm a₀ L hnd, fun r => by
      simpa using ha r⟩
    obtain ⟨i, hi, _⟩ := hiff
    simp at hi
  have hno_single_e : ∀ (e : Fin n × Fin n),
      (¬ ∃ a : Equiv.Perm (Fin n), ∀ r, (r, a r) ∈ F ∪ {e}) →
      ¬ (Reach0 e.1 ∧ ReachC e.2) := by
    intro e hnoe ⟨hpre, hsuf⟩
    obtain ⟨L1, hne1, hnd1, hh1, hl1, hst1, hm1⟩ := exists_nodup_chain F a₀ forb hpre
    rcases hsuf with he2 | ⟨z, hzr0, hRz, hzF⟩
    · apply hnoe
      refine ⟨cyclePerm a₀ L1 hnd1, cyclePerm_mem_of_chain a₀ L1 hnd1 hne1
        (· ∈ F ∪ {e}) (fun i hi => Finset.mem_union_left _ (hst1 i hi).2)
        (by
          rw [hl1, hh1]
          change (e.1, c₀) ∈ F ∪ {e}
          rw [← he2]
          exact Finset.mem_union_right _ (Finset.mem_singleton_self _))
        (fun r hrL => Finset.mem_union_left _ (ha₀_F r (fun h => hrL (h ▸ hh1 ▸ List.head_mem hne1))))⟩
    · have hnf : a₀.symm e.2 ≠ r₀ := by
        intro hEq
        rw [hEq] at hRz
        exact hno_F z hRz hzF
      obtain ⟨L2, hne2, hnd2, hh2, hl2, hst2, hm2⟩ := exists_nodup_chain F a₀ forb hRz
      have hdisj : List.Disjoint L1 L2 := by
        intro w hw1 hw2
        exact hno_F z (Relation.ReflTransGen.trans (hm1 w hw1).1 (hm2 w hw2).2) hzF
      let L := L1 ++ L2
      have hne : L ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 _
      have hnd : L.Nodup := List.nodup_append.mpr ⟨hnd1, hnd2, fun a ha b hb h => hdisj ha (h ▸ hb)⟩
      apply hnoe
      refine ⟨cyclePerm a₀ L hnd, cyclePerm_mem_of_chain a₀ L hnd hne (· ∈ F ∪ {e}) ?_ ?_ ?_⟩
      · intro i hi
        by_cases h1 : i + 1 < L1.length
        · rw [List.getElem_append_left (by omega : i < L1.length), List.getElem_append_left h1]
          exact Finset.mem_union_left _ (hst1 i h1).2
        · by_cases h2 : i < L1.length
          · have hcur : L[i]'(by omega) = e.1 := by
              rw [List.getElem_append_left h2, ← hl1, List.getLast_eq_getElem hne1]; congr 1; omega
            have hnxt : L[i + 1]'hi = a₀.symm e.2 := by
              have : i + 1 = L1.length := by omega
              rw [List.getElem_append_right (by omega : L1.length ≤ i + 1)]
              simp only [this, Nat.sub_self, ← List.head_eq_getElem hne2, hh2]
            rw [hcur, hnxt, Equiv.apply_symm_apply]
            exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          · rw [List.getElem_append_right (by omega : L1.length ≤ i),
              List.getElem_append_right (by omega : L1.length ≤ i + 1)]
            have hsub : i + 1 - L1.length = (i - L1.length) + 1 := by omega
            have hj : (i - L1.length) + 1 < L2.length := by
              have : L.length = L1.length + L2.length := List.length_append
              omega
            simpa only [hsub] using Finset.mem_union_left _ (hst2 (i - L1.length) hj).2
      · rw [List.getLast_append_of_ne_nil _ hne2, hl2, List.head_append_of_ne_nil hne1, hh1]
        exact Finset.mem_union_left _ hzF
      · intro r hrL
        exact Finset.mem_union_left _ (ha₀_F r fun h => hrL (List.mem_append_left _ (h ▸ hh1 ▸ List.head_mem hne1)))
  have hno_P : ∀ i : Fin p, ¬ (Reach0 (P i).1 ∧ ReachC (P i).2) := by
    intro i
    refine hno_single_e (P i) fun ⟨a, ha⟩ => ?_
    have hiff := (hmatch {i} ∅ (by simp)).mp ⟨a, fun r => by simpa using ha r⟩
    obtain ⟨_, _, j, hj, _⟩ := hiff
    simp at hj
  have hno_Q : ∀ j : Fin q, ¬ (Reach0 (Q j).1 ∧ ReachC (Q j).2) := by
    intro j
    refine hno_single_e (Q j) fun ⟨a, ha⟩ => ?_
    have hiff := (hmatch ∅ {j} (by simp)).mp ⟨a, fun r => by simpa using ha r⟩
    obtain ⟨i, hi, _⟩ := hiff
    simp at hi
  have hsplice : ∀ (e₁ e₂ : Fin n × Fin n),
      ¬ (Reach0 e₁.1 ∧ ReachC e₁.2) →
      ¬ (Reach0 e₂.1 ∧ ReachC e₂.2) →
      Reach0 e₁.1 → ReachRC e₁.2 e₂.1 → ReachC e₂.2 →
      ∃ a : Equiv.Perm (Fin n), ∀ r, (r, a r) ∈ F ∪ {e₁, e₂} := by
    intro e₁ e₂ hno1 hno2 hpre hmid hsuf
    obtain ⟨L1, hne1, hnd1, hh1, hl1, hst1, hm1⟩ := exists_nodup_chain F a₀ forb hpre
    obtain ⟨L2, hne2, hnd2, hh2, hl2, hst2, hm2⟩ := exists_nodup_chain F a₀ forb hmid.2
    have h12 : List.Disjoint L1 L2 := by
      intro w hw1 hw2
      exact hno2 ⟨Relation.ReflTransGen.trans (hm1 w hw1).1 (hm2 w hw2).2, hsuf⟩
    let L12 := L1 ++ L2
    have hne12 : L12 ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 _
    have hnd12 : L12.Nodup := List.nodup_append.mpr ⟨hnd1, hnd2, fun a ha b hb h => h12 ha (h ▸ hb)⟩
    have hst12 : ∀ i (hi : i + 1 < L12.length), (L12[i]'(by omega), a₀ (L12[i + 1]'hi)) ∈ F ∪ {e₁} := by
      intro i hi
      by_cases h1 : i + 1 < L1.length
      · rw [List.getElem_append_left (by omega : i < L1.length), List.getElem_append_left h1]
        exact Finset.mem_union_left _ (hst1 i h1).2
      · by_cases h2 : i < L1.length
        · have hcur : L12[i]'(by omega) = e₁.1 := by
            rw [List.getElem_append_left h2, ← hl1, List.getLast_eq_getElem hne1]; congr 1; omega
          have hnxt : L12[i + 1]'hi = a₀.symm e₁.2 := by
            have : i + 1 = L1.length := by omega
            rw [List.getElem_append_right (by omega : L1.length ≤ i + 1)]
            simp only [this, Nat.sub_self, ← List.head_eq_getElem hne2, hh2]
          rw [hcur, hnxt, Equiv.apply_symm_apply]
          exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        · rw [List.getElem_append_right (by omega : L1.length ≤ i),
            List.getElem_append_right (by omega : L1.length ≤ i + 1)]
          have hsub : i + 1 - L1.length = (i - L1.length) + 1 := by omega
          have hj : (i - L1.length) + 1 < L2.length := by
            have : L12.length = L1.length + L2.length := List.length_append
            omega
          simpa only [hsub] using Finset.mem_union_left _ (hst2 (i - L1.length) hj).2
    rcases hsuf with he2 | ⟨z, hzr0, hRz, hzF⟩
    · refine ⟨cyclePerm a₀ L12 hnd12, cyclePerm_mem_of_chain a₀ L12 hnd12 hne12
        (· ∈ F ∪ {e₁, e₂}) ?_ ?_ ?_⟩
      · intro i hi
        have hm := hst12 i hi
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with hF | he
        · exact Or.inl hF
        · exact Or.inr (Or.inl he)
      · rw [List.getLast_append_of_ne_nil _ hne2, hl2, List.head_append_of_ne_nil hne1, hh1]
        change (e₂.1, c₀) ∈ F ∪ {e₁, e₂}
        rw [← he2]
        exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · intro r hrL
        exact Finset.mem_union_left _ (ha₀_F r fun h => hrL (List.mem_append_left _ (h ▸ hh1 ▸ List.head_mem hne1)))
    · obtain ⟨L3, hne3, hnd3, hh3, hl3, hst3, hm3⟩ := exists_nodup_chain F a₀ forb hRz
      have h13 : List.Disjoint L1 L3 := by
        intro w hw1 hw3
        exact hno_F z (Relation.ReflTransGen.trans (hm1 w hw1).1 (hm3 w hw3).2) hzF
      have h23 : List.Disjoint L2 L3 := by
        intro w hw2 hw3
        exact hno1 ⟨hpre, Or.inr ⟨z, hzr0, Relation.ReflTransGen.trans (hm2 w hw2).1 (hm3 w hw3).2, hzF⟩⟩
      have h123 : List.Disjoint L12 L3 := by
        intro w hw12 hw3
        rw [List.mem_append] at hw12
        rcases hw12 with hw1 | hw2
        · exact h13 hw1 hw3
        · exact h23 hw2 hw3
      let L := L12 ++ L3
      have hne : L ≠ [] := List.append_ne_nil_of_left_ne_nil hne12 _
      have hnd : L.Nodup := List.nodup_append.mpr ⟨hnd12, hnd3, fun a ha b hb h => h123 ha (h ▸ hb)⟩
      refine ⟨cyclePerm a₀ L hnd, cyclePerm_mem_of_chain a₀ L hnd hne (· ∈ F ∪ {e₁, e₂}) ?_ ?_ ?_⟩
      · intro i hi
        by_cases h1 : i + 1 < L12.length
        · rw [List.getElem_append_left (by omega : i < L12.length), List.getElem_append_left h1]
          have hm := hst12 i h1
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with hF | he
          · exact Or.inl hF
          · exact Or.inr (Or.inl he)
        · by_cases h2 : i < L12.length
          · have hcur : L[i]'(by omega) = e₂.1 := by
              have hi_eq : i = L12.length - 1 := by omega
              rw [List.getElem_append_left h2]
              have hlast12 : L12[L12.length - 1]'(by omega) = e₂.1 := by
                rw [← List.getLast_eq_getElem hne12, List.getLast_append_of_ne_nil _ hne2, hl2]
              simpa [hi_eq] using hlast12
            have hnxt : L[i + 1]'hi = a₀.symm e₂.2 := by
              have : i + 1 = L12.length := by omega
              rw [List.getElem_append_right (by omega : L12.length ≤ i + 1)]
              simp only [this, Nat.sub_self, ← List.head_eq_getElem hne3, hh3]
            rw [hcur, hnxt, Equiv.apply_symm_apply]
            exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · rw [List.getElem_append_right (by omega : L12.length ≤ i),
              List.getElem_append_right (by omega : L12.length ≤ i + 1)]
            have hsub : i + 1 - L12.length = (i - L12.length) + 1 := by omega
            have hj : (i - L12.length) + 1 < L3.length := by
              have : L.length = L12.length + L3.length := List.length_append
              omega
            simpa only [hsub] using Finset.mem_union_left _ (hst3 (i - L12.length) hj).2
      · rw [List.getLast_append_of_ne_nil _ hne3, hl3, List.head_append_of_ne_nil hne12,
          List.head_append_of_ne_nil hne1, hh1]
        exact Finset.mem_union_left _ hzF
      · intro r hrL
        exact Finset.mem_union_left _ (ha₀_F r fun h => hrL (List.mem_append_left _ (List.mem_append_left _ (h ▸ hh1 ▸ List.head_mem hne1))))
  have hchar : ∀ (i : Fin p) (j : Fin q), (i, j) ∈ G →
      (Reach0 (P i).1 ∧ ReachRC (P i).2 (Q j).1 ∧ ReachC (Q j).2) ∨
      (Reach0 (Q j).1 ∧ ReachRC (Q j).2 (P i).1 ∧ ReachC (P i).2) := by
    intro i j hijG
    obtain ⟨a, ha⟩ := (hmatch {i} {j} (by simp)).mpr ⟨i, by simp, j, by simp, hijG⟩
    have ha_mem : ∀ r, (r, a r) ∈ F ∪ {P i, Q j} := fun r => by
      have hr := ha r
      simpa [Finset.union_assoc] using hr
    let f := a.trans a₀.symm
    obtain ⟨m, hm_pos, hm_mem, hm_out, hnd⟩ := orbit_arc a₀ a {r₀} (Finset.mem_singleton_self r₀)
    have hm_r0 : (f ^ m) r₀ = r₀ := Finset.mem_singleton.mp hm_mem
    have hnot_all_one : ∀ e : Fin n × Fin n, (¬ ∃ b : Equiv.Perm (Fin n), ∀ r, (r, b r) ∈ F ∪ {e}) →
        ¬ ∀ t < m, ((f ^ t) r₀, a ((f ^ t) r₀)) ∈ F ∪ {e} := by
      intro e hnoe hall
      let L := List.ofFn fun t : Fin m => (f ^ t.val) r₀
      have hneL : L ≠ [] := by simp [L, Nat.ne_of_gt hm_pos]
      apply hnoe
      refine ⟨cyclePerm a₀ L hnd, cyclePerm_mem_of_chain a₀ L hnd hneL (· ∈ F ∪ {e}) ?_ ?_ ?_⟩
      · intro t ht
        have hlenL : L.length = m := by simp [L]
        have ht' : t + 1 < m := by omega
        have h1 : L[t]'(by omega) = (f ^ t) r₀ := by simp [L]
        have h2 : L[t + 1]'ht = (f ^ (t + 1)) r₀ := by simp [L]
        rw [h1, h2, ← step_of_orbit a₀ a t r₀]
        exact hall t (by omega)
      · have hlenL : L.length = m := by simp [L]
        have hlastL : L.getLast hneL = (f ^ (m - 1)) r₀ := by
          rw [List.getLast_eq_getElem hneL]; simp [L, hlenL]
        have hheadL : L.head hneL = r₀ := by
          rw [List.head_eq_getElem hneL]; simp [L]
        have hpow : (f ^ ((m - 1) + 1)) r₀ = r₀ := by
          have hsub : m - 1 + 1 = m := by omega
          rw [hsub, hm_r0]
        have hcol : a₀ r₀ = a ((f ^ (m - 1)) r₀) :=
          (congrArg a₀ hpow.symm).trans (step_of_orbit a₀ a (m - 1) r₀).symm
        rw [hlastL, hheadL, hcol]
        exact hall (m - 1) (by omega)
      · intro r hrL
        refine Finset.mem_union_left _ (ha₀_F r fun hr0 => hrL ?_)
        subst hr0
        rw [List.mem_ofFn]
        exact ⟨⟨0, hm_pos⟩, rfl⟩
    have hhasP : ∃ t1 < m, ((f ^ t1) r₀, a ((f ^ t1) r₀)) = P i := by
      by_contra hno
      push Not at hno
      refine hnot_all_one (Q j) (fun ⟨b, hb⟩ => ?_) (fun t ht => ?_)
      · have hiff := (hmatch ∅ {j} (by simp)).mp ⟨b, fun r => by simpa using hb r⟩
        obtain ⟨x, hx, _⟩ := hiff; simp at hx
      · have hm := ha_mem ((f ^ t) r₀)
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with hF | hP' | hQ'
        · exact Or.inl hF
        · exact absurd hP' (hno t ht)
        · exact Or.inr hQ'
    have hhasQ : ∃ t2 < m, ((f ^ t2) r₀, a ((f ^ t2) r₀)) = Q j := by
      by_contra hno
      push Not at hno
      refine hnot_all_one (P i) (fun ⟨b, hb⟩ => ?_) (fun t ht => ?_)
      · have hiff := (hmatch {i} ∅ (by simp)).mp ⟨b, fun r => by simpa using hb r⟩
        obtain ⟨_, _, y, hy, _⟩ := hiff; simp at hy
      · have hm := ha_mem ((f ^ t) r₀)
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with hF | hP' | hQ'
        · exact Or.inl hF
        · exact Or.inr hP'
        · exact absurd hQ' (hno t ht)
    obtain ⟨t1, ht1, hPt1⟩ := hhasP
    obtain ⟨t2, ht2, hQt2⟩ := hhasQ
    have ht12_ne : t1 ≠ t2 := by
      intro heq
      subst heq
      have := hPt1.symm.trans hQt2
      exact (hQ_mem j).1 ((congrArg Prod.fst this) ▸ (hP_mem i).1)
    have hinj_t : ∀ a1 a2, a1 < m → a2 < m → (f ^ a1) r₀ = (f ^ a2) r₀ → a1 = a2 := by
      intro a1 a2 ha1 ha2 heq
      have h : (⟨a1, ha1⟩ : Fin m) = ⟨a2, ha2⟩ := (List.nodup_ofFn.mp hnd) heq
      exact congrArg Fin.val h
    have hF_other : ∀ t, t < m → t ≠ t1 → t ≠ t2 → ((f ^ t) r₀, a ((f ^ t) r₀)) ∈ F := by
      intro t ht hn1 hn2
      have hm := ha_mem ((f ^ t) r₀)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hF | hP' | hQ'
      · exact hF
      · exact absurd (hinj_t t t1 ht ht1 ((congrArg Prod.fst hP').trans (congrArg Prod.fst hPt1).symm)) hn1
      · exact absurd (hinj_t t t2 ht ht2 ((congrArg Prod.fst hQ').trans (congrArg Prod.fst hQt2).symm)) hn2
    have hseg : ∀ (s len : ℕ), s + len < m → (∀ t, s ≤ t → t < s + len → t ≠ t1 ∧ t ≠ t2) →
        R ((f ^ s) r₀) ((f ^ (s + len)) r₀) := by
      intro s len
      induction len with
      | zero => intro _ _; exact Relation.ReflTransGen.refl
      | succ d ih =>
        intro hlt hne
        have h1 := ih (by omega) (fun t ht1' ht2' => hne t ht1' (by omega))
        have hnf : (f ^ (s + d + 1)) r₀ ≠ r₀ := fun heq =>
          hm_out (s + d + 1) (by omega) hlt (Finset.mem_singleton.mpr heq)
        have hF := hF_other (s + d) (by omega) (hne (s + d) (by omega) (by omega)).1
          (hne (s + d) (by omega) (by omega)).2
        rw [step_of_orbit a₀ a (s + d) r₀] at hF
        exact Relation.ReflTransGen.tail h1 ⟨hnf, hF⟩
    rcases lt_or_gt_of_ne ht12_ne with hlt | hgt
    · left
      have hpre : Reach0 (P i).1 := by
        have h := hseg 0 t1 (by omega) (fun t _ ht => ⟨by omega, by omega⟩)
        have h1 : (f ^ t1) r₀ = (P i).1 := congrArg Prod.fst hPt1
        simpa [Reach0, h1] using h
      have hmid : ReachRC (P i).2 (Q j).1 := by
        have hne_c0 : (P i).2 ≠ c₀ := by
          intro heq
          have hs := congrArg Prod.snd hPt1
          rw [← hs, step_of_orbit a₀ a t1 r₀] at heq
          have hr : (f ^ (t1 + 1)) r₀ = r₀ := a₀.injective heq
          exact hm_out (t1 + 1) (by omega) (by omega) (Finset.mem_singleton.mpr hr)
        have hsymm : a₀.symm (P i).2 = (f ^ (t1 + 1)) r₀ := by
          have hs := congrArg Prod.snd hPt1
          rw [← hs, step_of_orbit a₀ a t1 r₀, Equiv.symm_apply_apply]
        refine ⟨hne_c0, ?_⟩
        rw [hsymm]
        have h := hseg (t1 + 1) (t2 - (t1 + 1)) (by omega) (fun t h1 h2 => ⟨by omega, by omega⟩)
        have heq : t1 + 1 + (t2 - (t1 + 1)) = t2 := by omega
        have h2 : (f ^ t2) r₀ = (Q j).1 := congrArg Prod.fst hQt2
        rwa [heq, h2] at h
      have hsuf : ReachC (Q j).2 := by
        by_cases hlast : t2 + 1 = m
        · left
          have hs := congrArg Prod.snd hQt2
          rw [← hs, step_of_orbit a₀ a t2 r₀, hlast, hm_r0]
        · right
          have hsymm : a₀.symm (Q j).2 = (f ^ (t2 + 1)) r₀ := by
            have hs := congrArg Prod.snd hQt2
            rw [← hs, step_of_orbit a₀ a t2 r₀, Equiv.symm_apply_apply]
          have hzr0 : (f ^ (m - 1)) r₀ ≠ r₀ := fun heq =>
            hm_out (m - 1) (by omega) (by omega) (Finset.mem_singleton.mpr heq)
          refine ⟨(f ^ (m - 1)) r₀, hzr0, ?_, ?_⟩
          · rw [hsymm]
            have h := hseg (t2 + 1) (m - 1 - (t2 + 1)) (by omega) (fun t h1 h2 => ⟨by omega, by omega⟩)
            have heq : t2 + 1 + (m - 1 - (t2 + 1)) = m - 1 := by omega
            rwa [heq] at h
          · have hF := hF_other (m - 1) (by omega) (by omega) (by omega)
            have hsub : m - 1 + 1 = m := by omega
            rwa [step_of_orbit a₀ a (m - 1) r₀, hsub, hm_r0] at hF
      exact ⟨hpre, hmid, hsuf⟩
    · right
      have hpre : Reach0 (Q j).1 := by
        have h := hseg 0 t2 (by omega) (fun t _ ht => ⟨by omega, by omega⟩)
        have h1 : (f ^ t2) r₀ = (Q j).1 := congrArg Prod.fst hQt2
        simpa [Reach0, h1] using h
      have hmid : ReachRC (Q j).2 (P i).1 := by
        have hne_c0 : (Q j).2 ≠ c₀ := by
          intro heq
          have hs := congrArg Prod.snd hQt2
          rw [← hs, step_of_orbit a₀ a t2 r₀] at heq
          have hr : (f ^ (t2 + 1)) r₀ = r₀ := a₀.injective heq
          exact hm_out (t2 + 1) (by omega) (by omega) (Finset.mem_singleton.mpr hr)
        have hsymm : a₀.symm (Q j).2 = (f ^ (t2 + 1)) r₀ := by
          have hs := congrArg Prod.snd hQt2
          rw [← hs, step_of_orbit a₀ a t2 r₀, Equiv.symm_apply_apply]
        refine ⟨hne_c0, ?_⟩
        rw [hsymm]
        have h := hseg (t2 + 1) (t1 - (t2 + 1)) (by omega) (fun t h1 h2 => ⟨by omega, by omega⟩)
        have heq : t2 + 1 + (t1 - (t2 + 1)) = t1 := by omega
        have h2 : (f ^ t1) r₀ = (P i).1 := congrArg Prod.fst hPt1
        rwa [heq, h2] at h
      have hsuf : ReachC (P i).2 := by
        by_cases hlast : t1 + 1 = m
        · left
          have hs := congrArg Prod.snd hPt1
          rw [← hs, step_of_orbit a₀ a t1 r₀, hlast, hm_r0]
        · right
          have hsymm : a₀.symm (P i).2 = (f ^ (t1 + 1)) r₀ := by
            have hs := congrArg Prod.snd hPt1
            rw [← hs, step_of_orbit a₀ a t1 r₀, Equiv.symm_apply_apply]
          have hzr0 : (f ^ (m - 1)) r₀ ≠ r₀ := fun heq =>
            hm_out (m - 1) (by omega) (by omega) (Finset.mem_singleton.mpr heq)
          refine ⟨(f ^ (m - 1)) r₀, hzr0, ?_, ?_⟩
          · rw [hsymm]
            have h := hseg (t1 + 1) (m - 1 - (t1 + 1)) (by omega) (fun t h1 h2 => ⟨by omega, by omega⟩)
            have heq : t1 + 1 + (m - 1 - (t1 + 1)) = m - 1 := by omega
            rwa [heq] at h
          · have hF := hF_other (m - 1) (by omega) (by omega) (by omega)
            have hsub : m - 1 + 1 = m := by omega
            rwa [step_of_orbit a₀ a (m - 1) r₀, hsub, hm_r0] at hF
      exact ⟨hpre, hmid, hsuf⟩
  have hcross_AB : ∀ {w t : Fin n}, R w t → w ∈ A → t ∉ A →
      ∃ u v : Fin n, u ∈ A ∧ v ∉ A ∧ StepRow F a₀ forb u v ∧ R w u ∧ R v t := by
    intro w t hR
    induction hR with
    | refl => intro h1 h2; exact absurd h1 h2
    | @tail b c hwb hbc ih =>
      intro hwA hcnA
      by_cases hbA : b ∈ A
      · exact ⟨b, c, hbA, hcnA, hbc, hwb, Relation.ReflTransGen.refl⟩
      · obtain ⟨u, v, hu, hv, hst, hwu, hvb⟩ := ih hwA hbA
        exact ⟨u, v, hu, hv, hst, hwu, Relation.ReflTransGen.tail hvb hbc⟩
  have hcross_BA : ∀ {w t : Fin n}, R w t → w ∉ A → t ∈ A →
      ∃ u v : Fin n, u ∉ A ∧ v ∈ A ∧ StepRow F a₀ forb u v ∧ R w u ∧ R v t := by
    intro w t hR
    induction hR with
    | refl => intro h1 h2; exact absurd h2 h1
    | @tail b c hwb hbc ih =>
      intro hwnA hcA
      by_cases hbA : b ∈ A
      · obtain ⟨u, v, hu, hv, hst, hwu, hvb⟩ := ih hwnA hbA
        exact ⟨u, v, hu, hv, hst, hwu, Relation.ReflTransGen.tail hvb hbc⟩
      · exact ⟨b, c, hbA, hcA, hbc, hwb, Relation.ReflTransGen.refl⟩
  let H : Finset (Fin n) := S.filter fun h => h ≠ c₀ ∧ a₀.symm h ∉ A
  let K : Finset (Fin n) := S.filter fun h => h ≠ c₀ ∧ a₀.symm h ∈ A
  let U : Fin n → Finset (Fin p) := fun h =>
    if h ∈ H then Finset.univ.filter fun i => Reach0 (P i).1 ∧ ReachRC (P i).2 (a₀.symm h)
    else if h ∈ K then Finset.univ.filter fun i => R (a₀.symm h) (P i).1 ∧ ReachC (P i).2
    else ∅
  let V : Fin n → Finset (Fin q) := fun h =>
    if h ∈ H then Finset.univ.filter fun j => R (a₀.symm h) (Q j).1 ∧ ReachC (Q j).2
    else if h ∈ K then Finset.univ.filter fun j => Reach0 (Q j).1 ∧ ReachRC (Q j).2 (a₀.symm h)
    else ∅
  let x : Fin p → Bool := fun i => decide (Reach0 (P i).1)
  let y : Fin q → Bool := fun j => decide (ReachC (Q j).2)
  have hHK_sub : H ∪ K ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hHK_disj : Disjoint H K := by
    rw [Finset.disjoint_left]
    intro h hH hK
    exact (Finset.mem_filter.mp hH).2.2 (Finset.mem_filter.mp hK).2.2
  have hHK_union : H ∪ K = S.erase c₀ := by
    ext h
    simp only [H, K, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hHK_card : H.card + K.card ≤ S.card := by
    rw [← Finset.card_union_of_disjoint hHK_disj, hHK_union]
    exact Finset.card_le_card (Finset.erase_subset _ _)
  have hA_eq : (A.erase r₀).image a₀ = C.erase c₀ ∪ K := by
    ext c
    simp only [K, Finset.mem_image, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨r, ⟨hr0, hrA⟩, rfl⟩
      have hrc0 : a₀ r ≠ c₀ := fun h => hr0 (a₀.injective h)
      have hcCS := hF_col_of_A (ha₀_F r hr0) hrA
      rw [Finset.mem_union] at hcCS
      rcases hcCS with hcC | hcS
      · exact Or.inl ⟨hrc0, hcC⟩
      · exact Or.inr ⟨hcS, hrc0, by simpa using hrA⟩
    · rintro (⟨hcc0, hcC⟩ | ⟨hcS, hcc0, hrA⟩)
      · refine ⟨a₀.symm c, ⟨fun h => hcc0 (by simpa [c₀] using congrArg a₀ h), ?_⟩,
          Equiv.apply_symm_apply _ _⟩
        have hF' : (a₀.symm c, c) ∈ F := by
          have := ha₀_F (a₀.symm c) (fun h => hcc0 (by simpa [c₀] using congrArg a₀ h))
          simpa using this
        exact hF_row_of_C hF' hcC
      · exact ⟨a₀.symm c, ⟨fun h => hcc0 (by simpa [c₀] using congrArg a₀ h), hrA⟩,
          Equiv.apply_symm_apply _ _⟩
  have hCK_disj : Disjoint (C.erase c₀) K := by
    rw [Finset.disjoint_left]
    intro c hcC hcK
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hcK).1).2
      (Finset.mem_union_left _ (Finset.mem_erase.mp hcC).2)
  have hA_card : (A.erase r₀).card = (C.erase c₀).card + K.card := by
    rw [← Finset.card_image_of_injective (A.erase r₀) a₀.injective, hA_eq,
      Finset.card_union_of_disjoint hCK_disj]
  have hA_er_le : (A.erase r₀).card ≤ A.card := Finset.card_le_card (Finset.erase_subset _ _)
  have hA_er_ge : A.card - 1 ≤ (A.erase r₀).card := Finset.pred_card_le_card_erase
  have hC_er_le : (C.erase c₀).card ≤ C.card := Finset.card_le_card (Finset.erase_subset _ _)
  have hC_er_ge : C.card - 1 ≤ (C.erase c₀).card := Finset.pred_card_le_card_erase
  have hK_le : K.card ≤ k + 1 := by omega
  have hH_le : H.card ≤ S.card - k + 1 := by omega
  refine ⟨H, K, U, V, x, y, hHK_sub, hHK_disj, hH_le, hK_le, ?_, ?_⟩
  · intro i j
    constructor
    · intro hijG
      rcases hchar i j hijG with ⟨hpre, hmid, hsuf⟩ | ⟨hpre, hmid, hsuf⟩
      · have hw0_ne : a₀.symm (P i).2 ≠ r₀ := fun h => hmid.1 (by simpa [c₀] using congrArg a₀ h)
        by_cases hwA : a₀.symm (P i).2 ∈ A
        · obtain ⟨u, v, huA, hvnA, hst, hwu, hvt⟩ := hcross_AB hmid.2 hwA (hQ_mem j).1
          let h := a₀ v
          have hhc0 : h ≠ c₀ := fun heq => hst.1 (a₀.injective heq)
          have hhCS : h ∈ C ∪ S := hF_col_of_A hst.2 huA
          have hhJS : h ∈ J ∪ S := hF_col_of_notA (ha₀_F v hst.1) hvnA
          have hhS : h ∈ S := by
            rw [Finset.mem_union] at hhCS hhJS
            rcases hhCS with hC | hS
            · rcases hhJS with hJ | hS
              · exact absurd hJ (Finset.disjoint_left.mp hCJ hC)
              · exact hS
            · exact hS
          have hhH : h ∈ H := Finset.mem_filter.mpr ⟨hhS, hhc0, by simpa [h] using hvnA⟩
          refine ⟨h, Finset.mem_union_left _ hhH, ?_, ?_⟩
          · simp only [U, if_pos hhH, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hpre, hmid.1, by
              simp only [h, Equiv.symm_apply_apply]
              exact Relation.ReflTransGen.tail hwu hst⟩
          · simp only [V, if_pos hhH, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by simpa [h] using hvt, hsuf⟩
        · let h := (P i).2
          have hhCS : h ∈ C ∪ S := (hP_mem i).2
          have hhJS : h ∈ J ∪ S := by
            have hF' : (a₀.symm h, h) ∈ F := by simpa using ha₀_F (a₀.symm h) hw0_ne
            exact hF_col_of_notA hF' hwA
          have hhS : h ∈ S := by
            rw [Finset.mem_union] at hhCS hhJS
            rcases hhCS with hC | hS
            · rcases hhJS with hJ | hS
              · exact absurd hJ (Finset.disjoint_left.mp hCJ hC)
              · exact hS
            · exact hS
          have hhH : h ∈ H := Finset.mem_filter.mpr ⟨hhS, hmid.1, hwA⟩
          refine ⟨h, Finset.mem_union_left _ hhH, ?_, ?_⟩
          · simp only [U, if_pos hhH, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hpre, hmid.1, Relation.ReflTransGen.refl⟩
          · simp only [V, if_pos hhH, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hmid.2, hsuf⟩
      · have hw0_ne : a₀.symm (Q j).2 ≠ r₀ := fun h => hmid.1 (by simpa [c₀] using congrArg a₀ h)
        by_cases hwA : a₀.symm (Q j).2 ∈ A
        · let h := (Q j).2
          have hhJS : h ∈ J ∪ S := (hQ_mem j).2
          have hhCS : h ∈ C ∪ S := by
            have hF' : (a₀.symm h, h) ∈ F := by simpa using ha₀_F (a₀.symm h) hw0_ne
            exact hF_col_of_A hF' hwA
          have hhS : h ∈ S := by
            rw [Finset.mem_union] at hhCS hhJS
            rcases hhCS with hC | hS
            · rcases hhJS with hJ | hS
              · exact absurd hJ (Finset.disjoint_left.mp hCJ hC)
              · exact hS
            · exact hS
          have hhK : h ∈ K := Finset.mem_filter.mpr ⟨hhS, hmid.1, hwA⟩
          have hhnH : h ∉ H := Finset.disjoint_right.mp hHK_disj hhK
          refine ⟨h, Finset.mem_union_right _ hhK, ?_, ?_⟩
          · simp only [U, if_neg hhnH, if_pos hhK, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hmid.2, hsuf⟩
          · simp only [V, if_neg hhnH, if_pos hhK, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hpre, hmid.1, Relation.ReflTransGen.refl⟩
        · obtain ⟨u, v, hunA, hvA, hst, hwu, hvt⟩ := hcross_BA hmid.2 hwA (hP_mem i).1
          let h := a₀ v
          have hhc0 : h ≠ c₀ := fun heq => hst.1 (a₀.injective heq)
          have hhJS : h ∈ J ∪ S := hF_col_of_notA hst.2 hunA
          have hhCS : h ∈ C ∪ S := hF_col_of_A (ha₀_F v hst.1) hvA
          have hhS : h ∈ S := by
            rw [Finset.mem_union] at hhCS hhJS
            rcases hhCS with hC | hS
            · rcases hhJS with hJ | hS
              · exact absurd hJ (Finset.disjoint_left.mp hCJ hC)
              · exact hS
            · exact hS
          have hhK : h ∈ K := Finset.mem_filter.mpr ⟨hhS, hhc0, by simpa [h] using hvA⟩
          have hhnH : h ∉ H := Finset.disjoint_right.mp hHK_disj hhK
          refine ⟨h, Finset.mem_union_right _ hhK, ?_, ?_⟩
          · simp only [U, if_neg hhnH, if_pos hhK, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by simpa [h] using hvt, hsuf⟩
          · simp only [V, if_neg hhnH, if_pos hhK, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hpre, hmid.1, by
              simp only [h, Equiv.symm_apply_apply]
              exact Relation.ReflTransGen.tail hwu hst⟩
    · rintro ⟨h, hhHK, hiU, hjV⟩
      rw [Finset.mem_union] at hhHK
      rcases hhHK with hhH | hhK
      · simp only [U, V, if_pos hhH, Finset.mem_filter, Finset.mem_univ, true_and] at hiU hjV
        obtain ⟨a, ha⟩ := hsplice (P i) (Q j) (hno_P i) (hno_Q j)
          hiU.1 ⟨hiU.2.1, Relation.ReflTransGen.trans hiU.2.2 hjV.1⟩ hjV.2
        have hiff := (hmatch {i} {j} (by simp)).mp ⟨a, fun r => by
          have hr := ha r
          simpa [Finset.union_assoc] using hr⟩
        obtain ⟨i', hi', j', hj', hG⟩ := hiff
        rw [Finset.mem_singleton] at hi' hj'
        subst hi'; subst hj'
        exact hG
      · have hhnH : h ∉ H := Finset.disjoint_right.mp hHK_disj hhK
        simp only [U, V, if_neg hhnH, if_pos hhK, Finset.mem_filter, Finset.mem_univ, true_and] at hiU hjV
        obtain ⟨a, ha⟩ := hsplice (Q j) (P i) (hno_Q j) (hno_P i)
          hjV.1 ⟨hjV.2.1, Relation.ReflTransGen.trans hjV.2.2 hiU.1⟩ hiU.2
        have hiff := (hmatch {i} {j} (by simp)).mp ⟨a, fun r => by
          have hr := ha r
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.image_singleton] at hr ⊢
          tauto⟩
        obtain ⟨i', hi', j', hj', hG⟩ := hiff
        rw [Finset.mem_singleton] at hi' hj'
        subst hi'; subst hj'
        exact hG
  · intro h hhHK i hiU j hjV
    rw [Finset.mem_union] at hhHK
    rcases hhHK with hhH | hhK
    · simp only [U, V, if_pos hhH, Finset.mem_filter, Finset.mem_univ, true_and] at hiU hjV
      simp only [x, y, decide_eq_true_eq, hhH, decide_true]
      exact ⟨hiU.1, hjV.2⟩
    · have hhnH : h ∉ H := Finset.disjoint_right.mp hHK_disj hhK
      simp only [U, V, if_neg hhnH, if_pos hhK, Finset.mem_filter, Finset.mem_univ, true_and] at hiU hjV
      simp only [x, y, hhnH, decide_false, decide_eq_false_iff_not]
      exact ⟨fun h0 => hno_P i ⟨h0, hiU.2⟩, fun hc => hno_Q j ⟨hjV.1, hc⟩⟩

end PEqualNP.Outside.L_pcx_570_aux

theorem PEqualNP.Outside.L_pcx_570 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p q n : Nat) (G : Finset (Fin p × Fin q))
  (A C J : Finset (Fin n)) (F : Finset (Fin n × Fin n))
  (P : Fin p → Fin n × Fin n) (Q : Fin q → Fin n × Fin n),
  let S := Finset.univ \ (C ∪ J)
  let k := A.card - C.card
  let left := A.product (C ∪ S)
  let right := (Finset.univ \ A).product (J ∪ S)
  Disjoint C J → Function.Injective P → Function.Injective Q →
  Finset.univ.image P ⊆ left → Finset.univ.image Q ⊆ right →
  F ⊆ left ∪ right → Disjoint F (Finset.univ.image P ∪ Finset.univ.image Q) →
  (∃ (u : Fin 3 → Fin p) (v : Fin 3 → Fin q),
    ∀ i j, (u i, v j) ∈ G ↔ i = j) →
  (∀ (X : Finset (Fin p)) (Y : Finset (Fin q)), X.card + Y.card ≤ 2 →
    ((∃ a : Equiv.Perm (Fin n), ∀ i, (i, a i) ∈ F ∪ (X.image P ∪ Y.image Q)) ↔
      ∃ i ∈ X, ∃ j ∈ Y, (i,j) ∈ G)) →
  ∃ (H K : Finset (Fin n)) (U : Fin n → Finset (Fin p))
    (V : Fin n → Finset (Fin q)) (x : Fin p → Bool) (y : Fin q → Bool),
    H ∪ K ⊆ S ∧ Disjoint H K ∧
    H.card ≤ S.card - k + 1 ∧ K.card ≤ k + 1 ∧
    (∀ i j, (i,j) ∈ G ↔ ∃ h ∈ H ∪ K, i ∈ U h ∧ j ∈ V h) ∧
    (∀ h ∈ H ∪ K, ∀ i ∈ U h, ∀ j ∈ V h,
      x i = decide (h ∈ H) ∧ y j = decide (h ∈ H))) := by
  intro p q n G A C J F P Q
  dsimp only
  intro hCJ _ _ hP hQ hF hFdisj h3 hmatch
  have hS_eq : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable; Finset.univ \ (C ∪ J)) =
      Finset.univ \ (C ∪ J) := by
    ext z; simp
  have hP' : Finset.univ.image P ⊆ A.product (C ∪ (Finset.univ \ (C ∪ J))) := by
    intro e he
    have hm : e ∈ (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
        Finset.univ.image P) := by
      simpa [Finset.mem_image] using he
    have := hP hm
    simpa [Finset.mem_product, Finset.mem_union, Finset.mem_sdiff] using this
  have hQ' : Finset.univ.image Q ⊆ (Finset.univ \ A).product (J ∪ (Finset.univ \ (C ∪ J))) := by
    intro e he
    have hm : e ∈ (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
        Finset.univ.image Q) := by
      simpa [Finset.mem_image] using he
    have := hQ hm
    simpa [Finset.mem_product, Finset.mem_union, Finset.mem_sdiff] using this
  have hF' : F ⊆ A.product (C ∪ (Finset.univ \ (C ∪ J))) ∪
      (Finset.univ \ A).product (J ∪ (Finset.univ \ (C ∪ J))) := by
    intro e he
    have hm := hF he
    simp [Finset.mem_union, Finset.mem_product, Finset.mem_sdiff] at hm ⊢
    tauto
  have hFdisj' : Disjoint F (Finset.univ.image P ∪ Finset.univ.image Q) := by
    rw [Finset.disjoint_left]
    intro e he hPQ
    have hPQ' : e ∈ (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
        Finset.univ.image P ∪ Finset.univ.image Q) := by
      simpa [Finset.mem_union, Finset.mem_image] using hPQ
    exact Finset.disjoint_left.mp hFdisj he hPQ'
  have hmatch' : ∀ (X : Finset (Fin p)) (Y : Finset (Fin q)), X.card + Y.card ≤ 2 →
      ((∃ a : Equiv.Perm (Fin n), ∀ i, (i, a i) ∈ F ∪ (X.image P ∪ Y.image Q)) ↔
        ∃ i ∈ X, ∃ j ∈ Y, (i, j) ∈ G) := by
    intro X Y hXY
    have hm := hmatch X Y hXY
    refine Iff.trans ?_ hm
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, fun i => by simpa [Finset.mem_union, Finset.mem_image] using ha i⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, fun i => by simpa [Finset.mem_union, Finset.mem_image] using ha i⟩
  by_cases hdef1 : ∃ (a₀ : Equiv.Perm (Fin n)) (r₀ : Fin n), ∀ r, r ≠ r₀ → (r, a₀ r) ∈ F
  · obtain ⟨a₀, r₀, ha₀_F⟩ := hdef1
    obtain ⟨H, K, U, V, x, y, hsub, hdisj, hH, hK, hG, hxy⟩ :=
      PEqualNP.Outside.L_pcx_570_aux.case2_construct G A C J F P Q hCJ hP' hQ' hF' hFdisj' hmatch' a₀ r₀ ha₀_F
    refine ⟨H, K, U, V, x, y, ?_, hdisj, ?_, hK, ?_, ?_⟩
    · intro z hz
      have hz' : z ∈ H ∪ K := by simpa [Finset.mem_union] using hz
      have := hsub hz'
      simpa [Finset.mem_sdiff, Finset.mem_union] using this
    · simpa only [hS_eq] using hH
    · intro i j
      rw [hG i j]
      simp [Finset.mem_union]
    · intro h hh i hi j hj
      have hh' : h ∈ H ∪ K := by simpa [Finset.mem_union] using hh
      have := hxy h hh' i hi j hj
      by_cases hH' : h ∈ H
      · simp [hH'] at this ⊢; exact this
      · simp [hH'] at this ⊢; exact this
  · exact False.elim (PEqualNP.Outside.L_pcx_570_aux.case1_contradiction G A C J F P Q hP' hQ' hFdisj' h3 hmatch' hdef1)
