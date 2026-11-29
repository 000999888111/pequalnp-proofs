import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1904

open Finset

section Graph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def vec (a c : E → V) (e : E) : V → ℤ :=
  fun q => (if a e = q then 1 else 0) - (if c e = q then 1 else 0)

def bd (a c : E → V) (k : E → ℤ) : V → ℤ := fun q => ∑ e, k e * vec a c e q

def box (m : E → ℕ) : Finset (E → ℤ) := Fintype.piFinset (fun e => Finset.Icc 0 (m e : ℤ))

def img (a c : E → V) (m : E → ℕ) : Finset (V → ℤ) := (box m).image (bd a c)

def Indep (a c : E → V) (T : Finset E) : Prop :=
  ∀ d : E → ℤ, (∀ e, e ∉ T → d e = 0) → bd a c d = 0 → d = 0

lemma mem_box (m : E → ℕ) (k : E → ℤ) : k ∈ box m ↔ ∀ e, 0 ≤ k e ∧ k e ≤ (m e : ℤ) := by
  simp [box, Fintype.mem_piFinset]

lemma bd_add (a c : E → V) (k k' : E → ℤ) : bd a c (k + k') = bd a c k + bd a c k' := by
  funext q
  simp [bd, add_mul, Finset.sum_add_distrib]

lemma bd_sub (a c : E → V) (k k' : E → ℤ) : bd a c (k - k') = bd a c k - bd a c k' := by
  funext q
  simp [bd, sub_mul, Finset.sum_sub_distrib]

lemma bd_zero (a c : E → V) : bd a c 0 = 0 := by
  funext q
  simp [bd]

lemma bd_single (a c : E → V) (e : E) (n : ℤ) : bd a c (Pi.single e n) = n • vec a c e := by
  funext q
  unfold bd
  rw [Finset.sum_eq_single e]
  · simp
  · intro f _ hf
    simp [hf]
  · simp

lemma vec_ne_zero (a c : E → V) (e : E) (h : a e ≠ c e) : vec a c e ≠ 0 := by
  intro hh
  have := congrFun hh (a e)
  simp [vec, Ne.symm h] at this

lemma sum_vec_mul (a c : E → V) (d : E → ℤ) (R : Finset V) :
    ∑ q ∈ R, bd a c d q =
      ∑ e, d e * ((if a e ∈ R then 1 else 0) - (if c e ∈ R then 1 else 0)) := by
  unfold bd vec
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]

def Arc (a c : E → V) (d : E → ℤ) (x y : V) : Prop :=
  ∃ f, (0 < d f ∧ a f = x ∧ c f = y) ∨ (d f < 0 ∧ c f = x ∧ a f = y)

def layer (a c : E → V) (d : E → ℤ) (s : V) : ℕ → Set V
  | 0 => {s}
  | n+1 => layer a c d s n ∪ {y | ∃ x ∈ layer a c d s n, Arc a c d x y}

def Conf (d d' : E → ℤ) : Prop := ∀ f, (0 ≤ d' f ∧ d' f ≤ d f) ∨ (d f ≤ d' f ∧ d' f ≤ 0)

lemma layer_path (a c : E → V) (d : E → ℤ) (s : V) (n : ℕ) :
    ∀ v ∈ layer a c d s n, ∃ d' : E → ℤ, Conf d d' ∧
      bd a c d' = (fun q => (if s = q then 1 else 0) - (if v = q then 1 else 0)) ∧
      ∀ f, d' f ≠ 0 → a f ∈ layer a c d s n ∧ c f ∈ layer a c d s n := by
  induction n with
  | zero =>
    intro v hv
    have : v = s := hv
    subst this
    refine ⟨0, ?_, ?_, ?_⟩
    · intro f
      simp only [Pi.zero_apply]
      omega
    · rw [bd_zero]
      funext q
      simp
    · simp
  | succ n ih =>
    intro v hv
    have hsub : layer a c d s n ⊆ layer a c d s (n+1) := Set.subset_union_left
    by_cases hvn : v ∈ layer a c d s n
    · obtain ⟨d', h1, h2, h3⟩ := ih v hvn
      exact ⟨d', h1, h2, fun f hf => ⟨hsub (h3 f hf).1, hsub (h3 f hf).2⟩⟩
    · have hv' := hv
      rcases hv with hv | ⟨x, hx, f, hf⟩
      · exact absurd hv hvn
      obtain ⟨d', h1, h2, h3⟩ := ih x hx
      have hd0 : d' f = 0 := by
        by_contra h
        have := h3 f h
        rcases hf with ⟨_, _, hc⟩ | ⟨_, _, ha⟩
        · exact hvn (hc ▸ this.2)
        · exact hvn (ha ▸ this.1)
      have key : ∃ z : ℤ, ((0 < d f ∧ z = 1) ∨ (d f < 0 ∧ z = -1)) ∧
          z • vec a c f = (fun q => (if x = q then 1 else 0) - (if v = q then (1:ℤ) else 0)) ∧
          a f ∈ layer a c d s (n+1) ∧ c f ∈ layer a c d s (n+1) := by
        rcases hf with ⟨hp, ha, hc⟩ | ⟨hp, hc, ha⟩
        · refine ⟨1, Or.inl ⟨hp, rfl⟩, ?_, ha ▸ hsub hx, hc ▸ hv'⟩
          funext q
          simp [vec, ha, hc]
        · refine ⟨-1, Or.inr ⟨hp, rfl⟩, ?_, ha ▸ hv', hc ▸ hsub hx⟩
          funext q
          simp [vec, ha, hc]
      obtain ⟨z, hz, hvec, haf, hcf⟩ := key
      refine ⟨d' + Pi.single f z, ?_, ?_, ?_⟩
      · intro g
        by_cases hg : g = f
        · subst hg
          simp only [Pi.add_apply, Pi.single_eq_same, hd0, zero_add]
          omega
        · simpa [hg] using h1 g
      · rw [bd_add, bd_single, h2, hvec]
        funext q
        simp only [Pi.add_apply]
        ring
      · intro g hg
        by_cases hgf : g = f
        · subst hgf
          exact ⟨haf, hcf⟩
        · have : d' g ≠ 0 := by simpa [hgf] using hg
          exact ⟨hsub (h3 g this).1, hsub (h3 g this).2⟩

lemma unit_flow (a c : E → V) (d : E → ℤ) (e : E) (n : ℤ) (hn : 0 < n) (he : a e ≠ c e)
    (hd : bd a c d = n • vec a c e) :
    ∃ d' : E → ℤ, Conf d d' ∧ bd a c d' = vec a c e := by
  classical
  have : ∃ j, c e ∈ layer a c d (a e) j := by
    by_contra hcon
    let R : Finset V := Finset.univ.filter (fun v => ∃ j, v ∈ layer a c d (a e) j)
    have haR : a e ∈ R := by
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨0, rfl⟩
    have hcR : c e ∉ R := by simpa [R] using hcon
    have hcl : ∀ x y, x ∈ R → Arc a c d x y → y ∈ R := by
      intro x y hx hxy
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨j, hj⟩ := hx
      exact ⟨j+1, Or.inr ⟨x, hj, hxy⟩⟩
    have h1 : ∑ q ∈ R, bd a c d q = n := by
      rw [hd]
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, vec, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, haR, hcR, if_true, if_false, sub_zero, mul_one]
    have h2 : ∑ q ∈ R, bd a c d q ≤ 0 := by
      rw [sum_vec_mul]
      refine Finset.sum_nonpos (fun f _ => ?_)
      by_cases h1 : a f ∈ R <;> by_cases h2 : c f ∈ R <;> simp [h1, h2]
      · by_contra h
        exact h2 (hcl _ _ h1 ⟨f, Or.inl ⟨by omega, rfl, rfl⟩⟩)
      · by_contra h
        exact h1 (hcl _ _ h2 ⟨f, Or.inr ⟨by omega, rfl, rfl⟩⟩)
    omega
  obtain ⟨j, hj⟩ := this
  obtain ⟨d', h1, h2, _⟩ := layer_path a c d (a e) j _ hj
  exact ⟨d', h1, h2⟩

lemma convex_img (a c : E → V) (m : E → ℕ) (e : E) (he : a e ≠ c e) (x : V → ℤ) (n : ℤ)
    (hn : 0 < n) (hx : x ∈ img a c m) (hy : x + n • vec a c e ∈ img a c m) :
    x + vec a c e ∈ img a c m := by
  simp only [img, Finset.mem_image] at hx hy ⊢
  obtain ⟨k, hk, rfl⟩ := hx
  obtain ⟨k', hk', h⟩ := hy
  have hd : bd a c (k' - k) = n • vec a c e := by
    rw [bd_sub, h]
    abel
  obtain ⟨d', hc, hb⟩ := unit_flow a c _ e n hn he hd
  refine ⟨k + d', ?_, by rw [bd_add, hb]⟩
  rw [mem_box] at hk hk' ⊢
  intro f
  have h1 := hk f
  have h2 := hk' f
  have h3 := hc f
  simp only [Pi.sub_apply] at h3
  simp only [Pi.add_apply]
  omega

lemma card_union_shift {M P : Type} [AddCommGroup M] [DecidableEq M] [DecidableEq P]
    (A : Finset M) (v : M) (π : M → P)
    (hinj : Function.Injective (fun n : ℕ => n • v))
    (hpi : ∀ x (n : ℕ), π (x + n • v) = π x)
    (hfib : ∀ x y, π x = π y → ∃ n : ℕ, y = x + n • v ∨ x = y + n • v)
    (hconv : ∀ x (n : ℕ), 0 < n → x ∈ A → x + n • v ∈ A → x + v ∈ A) :
    (A ∪ A.image (· + v)).card = A.card + (A.image π).card := by
  rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  congr 1
  refine Finset.card_bij (fun w _ => π w) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_sdiff, Finset.mem_image] at hw
    obtain ⟨⟨x, hx, rfl⟩, _⟩ := hw
    rw [Finset.mem_image]
    refine ⟨x, hx, ?_⟩
    have := hpi x 1
    rw [one_nsmul] at this
    exact this.symm
  · have key : ∀ w1 w2 : M, (∃ x ∈ A, x + v = w1) → w1 ∉ A → (∃ x ∈ A, x + v = w2) →
        ∀ n : ℕ, w2 = w1 + n • v → w1 = w2 := by
      rintro w1 w2 ⟨x1, hx1, rfl⟩ hn1 ⟨x2, hx2, h2⟩ n h
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        rw [zero_nsmul, add_zero] at h
        exact h.symm
      · have hx : x2 = x1 + n • v := by
          have : x2 + v = (x1 + n • v) + v := by
            rw [h2, h]
            abel
          exact add_right_cancel this
        exact absurd (hconv x1 n h0 hx1 (hx ▸ hx2)) hn1
    intro w1 hw1 w2 hw2 h
    rw [Finset.mem_sdiff, Finset.mem_image] at hw1 hw2
    obtain ⟨n, hn | hn⟩ := hfib w1 w2 h
    · exact key w1 w2 hw1.1 hw1.2 hw2.1 n hn
    · exact (key w2 w1 hw2.1 hw2.2 hw1.1 n hn).symm
  · intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hfin : Set.Finite {n : ℕ | x + n • v ∈ A} := by
      have : Set.InjOn (fun n : ℕ => x + n • v) ((fun n : ℕ => x + n • v) ⁻¹' (A : Set M)) := by
        intro p _ q _ hpq
        exact hinj (add_left_cancel hpq)
      exact Set.Finite.preimage this A.finite_toSet
    have hne : hfin.toFinset.Nonempty := ⟨0, by simpa using hx⟩
    set N := hfin.toFinset.max' hne with hN
    have hNm : x + N • v ∈ A := by
      have := hfin.toFinset.max'_mem hne
      simpa [← hN] using this
    have hN1 : x + (N+1) • v ∉ A := by
      intro h
      have : N + 1 ≤ N := hfin.toFinset.le_max' (N+1) (by simpa using h)
      omega
    refine ⟨x + (N+1) • v, ?_, hpi x (N+1)⟩
    rw [Finset.mem_sdiff, Finset.mem_image]
    refine ⟨⟨x + N • v, hNm, ?_⟩, hN1⟩
    rw [succ_nsmul]
    abel

def push (σ : V → V) (x : V → ℤ) : V → ℤ := fun q => ∑ z, if σ z = q then x z else 0

lemma push_add (σ : V → V) (x y : V → ℤ) : push σ (x + y) = push σ x + push σ y := by
  funext q
  simp only [push, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  split <;> simp

lemma push_bd (σ : V → V) (a c : E → V) (k : E → ℤ) :
    push σ (bd a c k) = bd (σ ∘ a) (σ ∘ c) k := by
  funext q
  have h : ∀ z, (if σ z = q then bd a c k z else 0) =
      ∑ e, k e * ((if a e = z then (if σ z = q then 1 else 0) else 0)
        - (if c e = z then (if σ z = q then 1 else 0) else 0)) := by
    intro z
    unfold bd vec
    split
    · rfl
    · simp
  unfold push
  rw [Finset.sum_congr rfl (fun z _ => h z), Finset.sum_comm]
  unfold bd vec
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp

def mrg (u w : V) : V → V := fun z => if z = u then w else z

lemma push_vec_zero (a c : E → V) (e : E) :
    push (mrg (a e) (c e)) (vec a c e) = 0 := by
  have h := push_bd (mrg (a e) (c e)) a c (Pi.single e 1)
  rw [bd_single, bd_single, one_smul, one_smul] at h
  rw [h]
  funext q
  have : mrg (a e) (c e) (a e) = mrg (a e) (c e) (c e) := by
    unfold mrg
    simp
  simp [vec, this]

lemma push_nsmul (σ : V → V) (x : V → ℤ) (n : ℕ) : push σ (n • x) = n • push σ x := by
  induction n with
  | zero =>
    funext q
    simp [push]
  | succ n ih => rw [succ_nsmul, succ_nsmul, push_add, ih]

lemma push_ker (a c : E → V) (e : E) (he : a e ≠ c e) (x y : V → ℤ)
    (h : push (mrg (a e) (c e)) x = push (mrg (a e) (c e)) y) :
    y - x = (y (a e) - x (a e)) • vec a c e := by
  have hq : ∀ q, q ≠ a e → q ≠ c e → ∀ z : V → ℤ, push (mrg (a e) (c e)) z q = z q := by
    intro q h1 h2 z
    unfold push
    rw [Finset.sum_eq_single q]
    · simp [mrg, h1]
    · intro t _ ht
      rw [if_neg]
      unfold mrg
      split
      · exact fun hh => h2 hh.symm
      · exact ht
    · simp
  have hw : ∀ z : V → ℤ, push (mrg (a e) (c e)) z (c e) = z (a e) + z (c e) := by
    intro z
    unfold push
    have : ∀ t, (if mrg (a e) (c e) t = c e then z t else 0) =
        (if t = a e then z t else 0) + (if t = c e then z t else 0) := by
      intro t
      unfold mrg
      by_cases h1 : t = a e
      · subst h1
        simp [he]
      · simp [h1]
    rw [Finset.sum_congr rfl (fun t _ => this t), Finset.sum_add_distrib]
    simp
  funext q
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vec]
  by_cases h1 : q = a e
  · subst h1
    simp [he.symm]
  by_cases h2 : q = c e
  · subst h2
    have := congrFun h (c e)
    rw [hw, hw] at this
    simp [he]
    omega
  · have := congrFun h q
    rw [hq q h1 h2, hq q h1 h2] at this
    simp [Ne.symm h1, Ne.symm h2, this]

lemma indep_contract (a c : E → V) (e : E) (he : a e ≠ c e) (T : Finset E) (heT : e ∉ T) :
    Indep a c (insert e T) ↔ Indep (mrg (a e) (c e) ∘ a) (mrg (a e) (c e) ∘ c) T := by
  constructor
  · intro h d hd hz
    have h0 : push (mrg (a e) (c e)) (0 : V → ℤ) = push (mrg (a e) (c e)) (bd a c d) := by
      rw [push_bd, hz]
      funext q
      simp [push]
    have hk := push_ker a c e he _ _ h0
    simp only [sub_zero, Pi.zero_apply] at hk
    set n := bd a c d (a e) with hn
    have h1 : d - Pi.single e n = 0 := by
      apply h
      · intro f hf
        rw [Finset.mem_insert, not_or] at hf
        simp [hf.1, hd f hf.2]
      · rw [bd_sub, bd_single, hk, sub_self]
    funext f
    by_cases hf : f = e
    · subst hf
      exact hd f heT
    · have := congrFun h1 f
      simpa [hf] using this
  · intro h d hd hz
    have h1 : d - Pi.single e (d e) = 0 := by
      apply h
      · intro f hf
        by_cases hfe : f = e
        · subst hfe
          simp
        · have : f ∉ insert e T := by
            rw [Finset.mem_insert, not_or]
            exact ⟨hfe, hf⟩
          simp [hfe, hd f this]
      · rw [← push_bd, bd_sub, bd_single, hz, zero_sub]
        have : push (mrg (a e) (c e)) (-(d e • vec a c e)) = 0 := by
          have hh : -(d e • vec a c e) = bd a c (Pi.single e (-(d e))) := by
            rw [bd_single, neg_smul]
          rw [hh, push_bd]
          funext q
          unfold bd
          refine Finset.sum_eq_zero (fun f _ => ?_)
          by_cases hf : f = e
          · subst hf
            have : mrg (a f) (c f) (a f) = mrg (a f) (c f) (c f) := by
              unfold mrg
              simp
            simp [vec, this]
          · simp [hf]
        exact this
    have h2 : d = Pi.single e (d e) := sub_eq_zero.mp h1
    have h3 : d e = 0 := by
      rw [h2, bd_single] at hz
      rcases smul_eq_zero.mp hz with h4 | h4
      · exact h4
      · exact absurd h4 (vec_ne_zero a c e he)
    rw [h2, h3]
    simp

lemma not_indep_loop (a c : E → V) (e : E) (he : a e = c e) (T : Finset E) (heT : e ∈ T) :
    ¬ Indep a c T := by
  intro h
  have h1 : (Pi.single e 1 : E → ℤ) = 0 := by
    apply h
    · intro f hf
      have : f ≠ e := fun hh => hf (hh ▸ heT)
      simp [this]
    · rw [bd_single]
      funext q
      simp [vec, he]
  have := congrFun h1 e
  simp at this

lemma img_split (a c : E → V) (m : E → ℕ) (e : E) (he : 0 < m e) :
    img a c m = img a c (Function.update m e (m e - 1)) ∪
      (img a c (Function.update m e (m e - 1))).image (· + vec a c e) := by
  have hone : bd a c (Pi.single e 1) = vec a c e := by rw [bd_single, one_smul]
  ext w
  simp only [img, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [mem_box] at hk
    by_cases h : k e < (m e : ℤ)
    · left
      refine ⟨k, ?_, rfl⟩
      rw [mem_box]
      intro f
      by_cases hf : f = e
      · subst hf
        rw [Function.update_self]
        have := hk f
        omega
      · rw [Function.update_of_ne hf]
        exact hk f
    · right
      refine ⟨bd a c (k - Pi.single e 1), ⟨k - Pi.single e 1, ?_, rfl⟩, ?_⟩
      · rw [mem_box]
        intro f
        by_cases hf : f = e
        · subst hf
          rw [Function.update_self]
          have := hk f
          simp only [Pi.sub_apply, Pi.single_eq_same]
          omega
        · rw [Function.update_of_ne hf]
          simpa [hf] using hk f
      · rw [bd_sub, hone, sub_add_cancel]
  · rintro (⟨k, hk, rfl⟩ | ⟨x, ⟨k, hk, rfl⟩, rfl⟩)
    · refine ⟨k, ?_, rfl⟩
      rw [mem_box] at hk ⊢
      intro f
      have := hk f
      by_cases hf : f = e
      · subst hf
        rw [Function.update_self] at this
        omega
      · rwa [Function.update_of_ne hf] at this
    · refine ⟨k + Pi.single e 1, ?_, by rw [bd_add, hone]⟩
      rw [mem_box] at hk ⊢
      intro f
      have := hk f
      by_cases hf : f = e
      · subst hf
        rw [Function.update_self] at this
        simp only [Pi.add_apply, Pi.single_eq_same]
        omega
      · rw [Function.update_of_ne hf] at this
        simpa [hf] using this

lemma img_loop (a c : E → V) (m : E → ℕ) (e : E) (he : a e = c e) (n : ℕ) :
    img a c m = img a c (Function.update m e n) := by
  have hv : vec a c e = 0 := by
    funext q
    simp [vec, he]
  have key : ∀ m m' : E → ℕ, (∀ f, f ≠ e → m f = m' f) → img a c m ⊆ img a c m' := by
    intro m m' h w hw
    simp only [img, Finset.mem_image] at hw ⊢
    obtain ⟨k, hk, rfl⟩ := hw
    rw [mem_box] at hk
    refine ⟨k - Pi.single e (k e), ?_, ?_⟩
    · rw [mem_box]
      intro f
      by_cases hf : f = e
      · subst hf
        simp
      · simp only [Pi.sub_apply, Pi.single_eq_of_ne hf, sub_zero]
        rw [← h f hf]
        exact hk f
    · rw [bd_sub, bd_single, hv, smul_zero, sub_zero]
  apply Finset.Subset.antisymm
  · exact key _ _ (fun f hf => by rw [Function.update_of_ne hf])
  · exact key _ _ (fun f hf => by rw [Function.update_of_ne hf])

open Classical in
noncomputable def poly (a c : E → V) (m : E → ℕ) : ℕ :=
  ∑ T ∈ (Finset.univ : Finset E).powerset.filter (Indep a c), ∏ f ∈ T, m f

lemma card_img (n : ℕ) : ∀ (a c : E → V) (m : E → ℕ), ∑ e, m e = n →
    (img a c m).card = poly a c m := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a c m hm
    by_cases h0 : ∀ e, m e = 0
    · have h1 : img a c m = {0} := by
        ext w
        simp only [img, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨k, hk, rfl⟩
          rw [mem_box] at hk
          have : k = 0 := by
            funext e
            have := hk e
            rw [h0 e] at this
            simp only [Pi.zero_apply]
            omega
          rw [this, bd_zero]
        · rintro rfl
          refine ⟨0, ?_, bd_zero a c⟩
          rw [mem_box]
          simp
      rw [h1, Finset.card_singleton]
      unfold poly
      rw [Finset.sum_eq_single (∅ : Finset E)]
      · simp
      · intro T _ hT
        obtain ⟨f, hf⟩ := Finset.nonempty_of_ne_empty hT
        exact Finset.prod_eq_zero hf (h0 f)
      · intro h
        refine absurd ?_ h
        rw [Finset.mem_filter]
        refine ⟨by simp, ?_⟩
        intro d hd _
        funext f
        exact hd f (by simp)
    · push Not at h0
      obtain ⟨e, he⟩ := h0
      have hpos : 0 < m e := Nat.pos_of_ne_zero he
      have hlt : ∀ k, k < m e → ∑ f, Function.update m e k f < n := by
        intro k hk
        rw [← hm]
        refine Finset.sum_lt_sum (fun f _ => ?_) ⟨e, Finset.mem_univ _, by simpa using hk⟩
        by_cases hf : f = e
        · subst hf
          rw [Function.update_self]
          omega
        · rw [Function.update_of_ne hf]
      set m1 := Function.update m e (m e - 1) with hm1
      have ih1 : (img a c m1).card = poly a c m1 :=
        ih _ (hlt _ (by omega)) a c m1 rfl
      set S := (Finset.univ : Finset E).powerset.filter (Indep a c) with hS
      have hprod : ∀ (k : ℕ) (T : Finset E), e ∉ T →
          ∏ f ∈ T, Function.update m e k f = ∏ f ∈ T, m f := by
        intro k T hT
        refine Finset.prod_congr rfl (fun f hf => ?_)
        rw [Function.update_of_ne]
        exact fun h => hT (h ▸ hf)
      by_cases hloop : a e = c e
      · rw [img_loop a c m e hloop (m e - 1), ← hm1, ih1]
        unfold poly
        refine Finset.sum_congr rfl (fun T hT => ?_)
        rw [Finset.mem_filter] at hT
        have : e ∉ T := fun h => not_indep_loop a c e hloop T h hT.2
        exact hprod _ T this
      · set σ := mrg (a e) (c e) with hσ
        have hloop' : (σ ∘ a) e = (σ ∘ c) e := by
          simp [hσ, mrg]
        have hcard : (img a c m).card = (img a c m1).card + ((img a c m1).image (push σ)).card := by
          rw [img_split a c m e hpos, ← hm1]
          refine card_union_shift _ _ _ ?_ ?_ ?_ ?_
          · intro p q hpq
            have := congrFun hpq (a e)
            simpa [vec, Ne.symm hloop] using this
          · intro x k
            rw [push_add, push_nsmul, hσ, push_vec_zero, smul_zero, add_zero]
          · intro x y hxy
            have hk := push_ker a c e hloop x y hxy
            rcases Int.eq_nat_or_neg (y (a e) - x (a e)) with ⟨k, hk' | hk'⟩
            · refine ⟨k, Or.inl ?_⟩
              rw [hk', natCast_zsmul] at hk
              rw [← hk]
              abel
            · refine ⟨k, Or.inr ?_⟩
              rw [hk', neg_smul, natCast_zsmul] at hk
              have : x - y = k • vec a c e := by
                rw [← neg_sub, hk, neg_neg]
              rw [← this]
              abel
          · intro x k hk hx hy
            have := convex_img a c m1 e hloop x k (by exact_mod_cast hk) hx
              (by rwa [natCast_zsmul])
            exact this
        have himg : (img a c m1).image (push σ) = img (σ ∘ a) (σ ∘ c) (Function.update m e 0) := by
          have h1 : (img a c m1).image (push σ) = img (σ ∘ a) (σ ∘ c) m1 := by
            unfold img
            rw [Finset.image_image]
            refine Finset.image_congr (fun k _ => ?_)
            exact push_bd σ a c k
          rw [h1, img_loop _ _ m1 e hloop' 0, hm1, Function.update_idem]
        have ih2 : (img (σ ∘ a) (σ ∘ c) (Function.update m e 0)).card
            = poly (σ ∘ a) (σ ∘ c) (Function.update m e 0) :=
          ih _ (hlt 0 hpos) _ _ _ rfl
        have hP : poly (σ ∘ a) (σ ∘ c) (Function.update m e 0)
            = ∑ T ∈ (Finset.univ : Finset E).powerset.filter (Indep (σ ∘ a) (σ ∘ c)),
                ∏ f ∈ T, m f := by
          unfold poly
          refine Finset.sum_congr rfl (fun T hT => ?_)
          rw [Finset.mem_filter] at hT
          have : e ∉ T := fun h => not_indep_loop _ _ e hloop' T h hT.2
          exact hprod _ T this
        set Q := ∑ T ∈ (Finset.univ : Finset E).powerset.filter (Indep (σ ∘ a) (σ ∘ c)),
                ∏ f ∈ T, m f with hQ
        have hsplit : ∀ m' : E → ℕ, (∀ f, f ≠ e → m' f = m f) →
            poly a c m' = (∑ T ∈ S.filter (fun T => e ∉ T), ∏ f ∈ T, m f) + m' e * Q := by
          intro m' hm'
          have hp : poly a c m' = ∑ T ∈ S, ∏ f ∈ T, m' f := by
            unfold poly
            rw [hS]
          rw [hp, ← Finset.sum_filter_not_add_sum_filter S (fun T => e ∈ T)]
          congr 1
          · refine Finset.sum_congr rfl (fun T hT => ?_)
            rw [Finset.mem_filter] at hT
            exact Finset.prod_congr rfl (fun f hf => hm' f (fun h => hT.2 (h ▸ hf)))
          · rw [hQ, Finset.mul_sum]
            symm
            refine Finset.sum_bij (fun T _ => insert e T) ?_ ?_ ?_ ?_
            · intro T hT
              rw [Finset.mem_filter] at hT
              have heT : e ∉ T := fun h => not_indep_loop _ _ e hloop' T h hT.2
              rw [Finset.mem_filter, hS, Finset.mem_filter]
              refine ⟨⟨by simp, ?_⟩, Finset.mem_insert_self _ _⟩
              exact (indep_contract a c e hloop T heT).2 hT.2
            · intro T1 h1 T2 h2 h
              rw [Finset.mem_filter] at h1 h2
              have e1 : e ∉ T1 := fun h => not_indep_loop _ _ e hloop' T1 h h1.2
              have e2 : e ∉ T2 := fun h => not_indep_loop _ _ e hloop' T2 h h2.2
              rw [← Finset.erase_insert e1, ← Finset.erase_insert e2, h]
            · intro U hU
              rw [Finset.mem_filter, hS, Finset.mem_filter] at hU
              have hins : insert e (U.erase e) = U := Finset.insert_erase hU.2
              refine ⟨U.erase e, ?_, hins⟩
              rw [Finset.mem_filter]
              refine ⟨by simp, ?_⟩
              apply (indep_contract a c e hloop _ (Finset.notMem_erase _ _)).1
              rw [hins]
              exact hU.1.2
            · intro T hT
              rw [Finset.mem_filter] at hT
              have heT : e ∉ T := fun h => not_indep_loop _ _ e hloop' T h hT.2
              rw [Finset.prod_insert heT]
              congr 1
              exact Finset.prod_congr rfl (fun f hf => (hm' f (fun h => heT (h ▸ hf))).symm)
        have hA := hsplit m (fun _ _ => rfl)
        have hB := hsplit m1 (fun f hf => by rw [hm1, Function.update_of_ne hf])
        have hm1e : m1 e = m e - 1 := by rw [hm1, Function.update_self]
        rw [hcard, himg, ih1, ih2, hP, hA, hB, hm1e]
        have : m e * Q = (m e - 1) * Q + Q := by
          have : m e = (m e - 1) + 1 := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mul, one_mul]
        rw [this]
        ring

lemma card_img_ge (a c : E → V) (m : E → ℕ) (T : Finset E) (hT : Indep a c T) :
    ∏ e ∈ T, (m e + 1) ≤ (img a c m).card := by
  classical
  let A : Finset (E → ℤ) :=
    Fintype.piFinset (fun e => if e ∈ T then Finset.Icc 0 (m e : ℤ) else {0})
  have hA : A.card = ∏ e ∈ T, (m e + 1) := by
    simp only [A, Fintype.card_piFinset]
    rw [← Finset.prod_subset (Finset.subset_univ T)]
    · refine Finset.prod_congr rfl (fun e he => ?_)
      rw [if_pos he, Int.card_Icc]
      omega
    · intro e _ he
      simp [he]
  have hmem : ∀ k ∈ A, ∀ e, (e ∉ T → k e = 0) ∧ 0 ≤ k e ∧ k e ≤ (m e : ℤ) := by
    intro k hk e
    simp only [A, Fintype.mem_piFinset] at hk
    have := hk e
    split at this
    · rename_i h
      rw [Finset.mem_Icc] at this
      exact ⟨fun h' => absurd h h', this⟩
    · rw [Finset.mem_singleton] at this
      exact ⟨fun _ => this, by omega, by omega⟩
  rw [← hA]
  refine Finset.card_le_card_of_injOn (bd a c) (fun k hk => ?_) (fun k hk k' hk' h => ?_)
  · rw [Finset.mem_coe, img, Finset.mem_image]
    refine ⟨k, ?_, rfl⟩
    rw [mem_box]
    exact fun e => (hmem k hk e).2
  · have h1 : k - k' = 0 := by
      apply hT
      · intro e he
        simp [(hmem k hk e).1 he, (hmem k' hk' e).1 he]
      · rw [bd_sub, h, sub_self]
    exact sub_eq_zero.mp h1

lemma indep_of_leaf (a c : E → V) (hac : ∀ e, a e ≠ c e) (T : Finset E)
    (h : ∀ U ⊆ T, U.Nonempty → ∃ q, (U.filter (fun e => a e = q ∨ c e = q)).card = 1) :
    Indep a c T := by
  intro d hd hz
  by_contra hne
  have hU : (T.filter (fun e => d e ≠ 0)).Nonempty := by
    obtain ⟨e, he⟩ := Function.ne_iff.mp hne
    refine ⟨e, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨?_, he⟩
    by_contra h
    exact he (hd e h)
  obtain ⟨q, hq⟩ := h _ (Finset.filter_subset _ _) hU
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hq
  have hee : e ∈ (T.filter (fun e => d e ≠ 0)).filter (fun e => a e = q ∨ c e = q) := by
    rw [he]
    exact Finset.mem_singleton_self _
  rw [Finset.mem_filter, Finset.mem_filter] at hee
  have h1 : bd a c d q = d e * vec a c e q := by
    unfold bd
    refine Finset.sum_eq_single e (fun f _ hf => ?_) (by simp)
    by_cases hdf : d f = 0
    · simp [hdf]
    have hfq : ¬ (a f = q ∨ c f = q) := by
      intro hh
      have : f ∈ (T.filter (fun e => d e ≠ 0)).filter (fun e => a e = q ∨ c e = q) := by
        rw [Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨?_, hdf⟩, hh⟩
        by_contra h
        exact hdf (hd f h)
      rw [he, Finset.mem_singleton] at this
      exact hf this
    rw [not_or] at hfq
    simp [vec, hfq.1, hfq.2]
  rw [hz] at h1
  have h2 : vec a c e q ≠ 0 := by
    rcases hee.2 with h | h
    · have : c e ≠ q := fun hh => hac e (h.trans hh.symm)
      simp [vec, h, this]
    · have : a e ≠ q := fun hh => hac e (hh.trans h.symm)
      simp [vec, h, this]
  exact mul_ne_zero hee.1.2 h2 h1.symm

lemma leaf_of_indep (a c : E → V) (hac : ∀ e, a e ≠ c e) (T : Finset E) (hT : Indep a c T)
    (U : Finset E) (hU : U ⊆ T) (hne : U.Nonempty) :
    ∃ q, (U.filter (fun e => a e = q ∨ c e = q)).card = 1 := by
  by_contra hcon
  push Not at hcon
  set W := U.image a ∪ U.image c with hW
  have hdeg : ∀ q ∈ W, 2 ≤ (U.filter (fun e => a e = q ∨ c e = q)).card := by
    intro q hq
    have h0 : 0 < (U.filter (fun e => a e = q ∨ c e = q)).card := by
      rw [Finset.card_pos]
      rw [hW, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hq
      rcases hq with ⟨e, he, h⟩ | ⟨e, he, h⟩
      · exact ⟨e, Finset.mem_filter.mpr ⟨he, Or.inl h⟩⟩
      · exact ⟨e, Finset.mem_filter.mpr ⟨he, Or.inr h⟩⟩
    have := hcon q
    omega
  have hcount : W.card ≤ U.card := by
    have h1 : ∑ q ∈ W, (U.filter (fun e => a e = q ∨ c e = q)).card ≤ ∑ e ∈ U, 2 := by
      have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := W) (t := U) (fun q e => a e = q ∨ c e = q)
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
      rw [this]
      refine Finset.sum_le_sum (fun e _ => ?_)
      have : W.filter (fun q => a e = q ∨ c e = q) ⊆ {a e, c e} := by
        intro q hq
        rw [Finset.mem_filter] at hq
        rcases hq.2 with h | h <;> simp [← h]
      exact le_trans (Finset.card_le_card this) Finset.card_le_two
    have h2 := Finset.sum_le_sum hdeg
    simp only [Finset.sum_const, smul_eq_mul] at h1 h2
    omega
  obtain ⟨e0, he0⟩ := hne
  have hq0 : a e0 ∈ W := by
    rw [hW]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he0)
  set q0 := a e0 with hq0d
  let g : ↥(W.erase q0) → (V → ℤ) := fun w q =>
    (if w.1 = q then 1 else 0) - (if q0 = q then 1 else 0)
  have hli : LinearIndependent ℤ (fun e : ↥U => vec a c e.1) := by
    rw [Fintype.linearIndependent_iff]
    intro d hd i
    let d' : E → ℤ := fun e => if h : e ∈ U then d ⟨e, h⟩ else 0
    have hd' : d' = 0 := by
      apply hT
      · intro e he
        have : e ∉ U := fun h => he (hU h)
        simp [d', this]
      · funext q
        have := congrFun hd q
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
        unfold bd
        rw [← Finset.sum_subset (Finset.subset_univ U), ← Finset.sum_attach]
        · rw [← this, Finset.univ_eq_attach]
          refine Finset.sum_congr rfl (fun e _ => ?_)
          simp [d', e.2]
        · intro e _ he
          simp [d', he]
    have := congrFun hd' i.1
    simpa [d', i.2] using this
  have hsp : Set.range (fun e : ↥U => vec a c e.1) ≤ Submodule.span ℤ (Set.range g) := by
    intro v hv
    obtain ⟨e, rfl⟩ := hv
    show vec a c e.1 ∈ Submodule.span ℤ (Set.range g)
    have hone : ∀ z ∈ W, (fun q => (if z = q then (1:ℤ) else 0) - (if q0 = q then 1 else 0))
        ∈ Submodule.span ℤ (Set.range g) := by
      intro z hz
      by_cases h : z = q0
      · have : (fun q => (if z = q then (1:ℤ) else 0) - (if q0 = q then 1 else 0)) = 0 := by
          funext q
          simp [h]
        rw [this]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨z, Finset.mem_erase.mpr ⟨h, hz⟩⟩, rfl⟩
    have ha : a e.1 ∈ W := by
      rw [hW]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ e.2)
    have hc : c e.1 ∈ W := by
      rw [hW]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ e.2)
    have := Submodule.sub_mem _ (hone _ ha) (hone _ hc)
    convert this using 1
    funext q
    simp only [vec, Pi.sub_apply]
    ring
  have := linearIndependent_le_span' (fun e : ↥U => vec a c e.1) hli (Set.range g) hsp
  have h2 : Fintype.card (Set.range g) ≤ (W.erase q0).card := by
    refine le_trans (Fintype.card_range_le g) ?_
    rw [Fintype.card_coe]
  rw [Cardinal.mk_fintype, Nat.cast_le, Fintype.card_coe] at this
  have h3 := Finset.card_erase_of_mem hq0
  have h4 : 0 < W.card := Finset.card_pos.mpr ⟨q0, hq0⟩
  omega

end Graph

section Strip

abbrev up (a c : Fin 3) : Prop := (a.val+1)%3 = c.val

def stp (a c : Fin 3) : ℤ := if up a c then 1 else -1

def pref (A : ℕ → Fin 3) (j : ℕ) : ℕ := ((Finset.range j).filter (fun i => up (A i) (A (i+1)))).card

lemma stp_mod (a c : Fin 3) (h : a ≠ c) : (c.val : ℤ) % 3 = ((a.val : ℤ) + stp a c) % 3 := by
  revert a c
  decide

lemma stp_plaq (a b c d : Fin 3) (h1 : a ≠ b) (h2 : b ≠ d) (h3 : a ≠ c) (h4 : c ≠ d) :
    stp a b + stp b d - stp c d - stp a c = 0 := by
  revert a b c d
  decide

lemma stp_odd (a c : Fin 3) : stp a c % 2 = 1 := by
  unfold stp
  split <;> rfl

lemma sum_stp (A : ℕ → Fin 3) (j : ℕ) :
    ∑ i ∈ Finset.range j, stp (A i) (A (i+1)) = 2 * (pref A j : ℤ) - j := by
  induction j with
  | zero => simp [pref]
  | succ j ih =>
    have : pref A (j+1) = pref A j + (if up (A j) (A (j+1)) then 1 else 0) := by
      unfold pref
      rw [Finset.range_add_one, Finset.filter_insert]
      split
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    rw [Finset.sum_range_succ, ih, this]
    unfold stp
    split <;> push_cast <;> ring

lemma tele (A : ℕ → Fin 3) (j : ℕ) (h : ∀ i < j, A i ≠ A (i+1)) :
    ((A j).val : ℤ) % 3 = (((A 0).val : ℤ) + ∑ i ∈ Finset.range j, stp (A i) (A (i+1))) % 3 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := stp_mod _ _ (h j (by omega))
    rw [Finset.sum_range_succ]
    omega

def Prop3 (b l : ℕ) (g : ℕ → ℕ → Fin 3) : Prop :=
  (∀ u < b, ∀ v ≤ l, g u v ≠ g (u+1) v) ∧ (∀ u ≤ b, ∀ v < l, g u v ≠ g u (v+1))

lemma strip_nec (b l : ℕ) (g : ℕ → ℕ → Fin 3) (hg : Prop3 b l g) :
    (∀ u ≤ b, (pref (g u) l : ℤ) =
      pref (g 0) l + pref (fun i => g i l) u - pref (fun i => g i 0) u) ∧
    (((g 0 0).val : ℤ) + 2 * (pref (g 0) l : ℤ) - l) % 3 = ((g 0 l).val : ℤ) := by
  constructor
  · intro u
    induction u with
    | zero => simp [pref]
    | succ u ih =>
      intro hu
      have h1 := ih (by omega)
      have h2 : ∀ w ≤ l,
          ∑ v ∈ Finset.range w, stp (g (u+1) v) (g (u+1) (v+1))
            - ∑ v ∈ Finset.range w, stp (g u v) (g u (v+1))
          = stp (g u w) (g (u+1) w) - stp (g u 0) (g (u+1) 0) := by
        intro w
        induction w with
        | zero => simp
        | succ w ih2 =>
          intro hw
          have h3 := ih2 (by omega)
          have h4 := stp_plaq (g u w) (g (u+1) w) (g u (w+1)) (g (u+1) (w+1))
            (hg.1 u (by omega) w (by omega)) (hg.2 (u+1) hu w (by omega))
            (hg.2 u (by omega) w (by omega)) (hg.1 u (by omega) (w+1) hw)
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          omega
      have h5 := h2 l le_rfl
      rw [sum_stp, sum_stp] at h5
      have hs : ∀ A : ℕ → Fin 3, stp (A u) (A (u+1))
          = (2 * (pref A (u+1) : ℤ) - (u+1 : ℕ)) - (2 * (pref A u : ℤ) - u) := by
        intro A
        rw [← sum_stp, ← sum_stp, Finset.sum_range_succ]
        ring
      have h6 := hs (fun i => g i l)
      have h7 := hs (fun i => g i 0)
      rw [h6, h7] at h5
      push_cast at h5
      omega
  · have h := tele (g 0) l (fun i hi => hg.2 0 (Nat.zero_le _) i hi)
    rw [sum_stp] at h
    have := (g 0 l).isLt
    omega

def col (z : ℤ) : Fin 3 := ⟨(z % 3).toNat, by omega⟩

lemma col_val (z : ℤ) : ((col z).val : ℤ) = z % 3 := by
  show ((z % 3).toNat : ℤ) = z % 3
  omega

lemma col_ne (z z' : ℤ) (h : z' = z + 1 ∨ z' = z - 1) : col z ≠ col z' := by
  intro hh
  have := congrArg (fun a : Fin 3 => (a.val : ℤ)) hh
  simp only [col_val] at this
  omega

lemma stp_col (z z' : ℤ) (h : z' = z + 1 ∨ z' = z - 1) : stp (col z) (col z') = z' - z := by
  have h1 := stp_mod _ _ (col_ne z z' h)
  rw [col_val, col_val] at h1
  have h2 : stp (col z) (col z') = 1 ∨ stp (col z) (col z') = -1 := by
    unfold stp
    split <;> simp
  omega

lemma strip_suf (b l t : ℕ) (A C : ℕ → Fin 3) (hA : ∀ u < b, A u ≠ A (u+1))
    (hC : ∀ u < b, C u ≠ C (u+1))
    (ht : ∀ j ≤ b, 0 ≤ (t : ℤ) + (pref C j : ℤ) - (pref A j : ℤ) ∧
      (t : ℤ) + (pref C j : ℤ) - (pref A j : ℤ) ≤ (l : ℤ))
    (hr : (((A 0).val : ℤ) + 2 * (t : ℤ) - l) % 3 = ((C 0).val : ℤ)) :
    ∃ g : ℕ → ℕ → Fin 3, Prop3 b l g ∧ (∀ u ≤ b, g u 0 = A u) ∧ (∀ u ≤ b, g u l = C u) ∧
      pref (g 0) l = t := by
  obtain ⟨H0, hH0⟩ : ∃ H0 : ℕ → ℤ, ∀ u, H0 u = 2 * (pref A u : ℤ) - u := ⟨_, fun _ => rfl⟩
  obtain ⟨HT, hHT⟩ : ∃ HT : ℕ → ℤ, ∀ u, HT u = 2 * (t : ℤ) - l + (2 * (pref C u : ℤ) - u) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℕ → ℤ, ∀ u v, h u v = max (H0 u - v) (HT u - ((l:ℤ) - v)) :=
    ⟨_, fun _ _ => rfl⟩
  have step0 : ∀ u, H0 (u+1) = H0 u + 1 ∨ H0 (u+1) = H0 u - 1 := by
    intro u
    have h1 := sum_stp A (u+1)
    rw [Finset.sum_range_succ, sum_stp] at h1
    have h2 : stp (A u) (A (u+1)) = 1 ∨ stp (A u) (A (u+1)) = -1 := by
      unfold stp
      split <;> simp
    rw [hH0, hH0]
    omega
  have stepT : ∀ u, HT (u+1) = HT u + 1 ∨ HT (u+1) = HT u - 1 := by
    intro u
    have h1 := sum_stp C (u+1)
    rw [Finset.sum_range_succ, sum_stp] at h1
    have h2 : stp (C u) (C (u+1)) = 1 ∨ stp (C u) (C (u+1)) = -1 := by
      unfold stp
      split <;> simp
    rw [hHT, hHT]
    omega
  have hu : ∀ u v, h (u+1) v = h u v + 1 ∨ h (u+1) v = h u v - 1 := by
    intro u v
    have h1 := step0 u
    have h2 := stepT u
    rw [hh, hh]
    have e1 := hH0 u
    have e2 := hHT u
    omega
  have hv : ∀ u v, h u (v+1) = h u v + 1 ∨ h u (v+1) = h u v - 1 := by
    intro u v
    rw [hh, hh]
    have e1 := hH0 u
    have e2 := hHT u
    push_cast
    omega
  have h0 : ∀ u ≤ b, h u 0 = H0 u := by
    intro u hu'
    have := ht u hu'
    rw [hh]
    have e1 := hH0 u
    have e2 := hHT u
    push_cast
    omega
  have hl : ∀ u ≤ b, h u l = HT u := by
    intro u hu'
    have := ht u hu'
    rw [hh]
    have e1 := hH0 u
    have e2 := hHT u
    omega
  let g : ℕ → ℕ → Fin 3 := fun u v => col ((A 0).val + h u v)
  have hg : Prop3 b l g := by
    constructor
    · intro u _ v _
      apply col_ne
      have := hu u v
      omega
    · intro u _ v _
      apply col_ne
      have := hv u v
      omega
  have g0 : ∀ u ≤ b, g u 0 = A u := by
    intro u hu'
    have h1 := tele A u (fun i hi => hA i (by omega))
    rw [sum_stp, ← hH0] at h1
    apply Fin.ext
    have h2 : ((g u 0).val : ℤ) = ((A u).val : ℤ) := by
      simp only [g, col_val, h0 u hu']
      have := (A u).isLt
      omega
    exact_mod_cast h2
  have gl : ∀ u ≤ b, g u l = C u := by
    intro u hu'
    have h1 := tele C u (fun i hi => hC i (by omega))
    rw [sum_stp] at h1
    apply Fin.ext
    have h2 : ((g u l).val : ℤ) = ((C u).val : ℤ) := by
      simp only [g, col_val, hl u hu', hHT]
      have := (C u).isLt
      omega
    exact_mod_cast h2
  refine ⟨g, hg, g0, gl, ?_⟩
  have h1 : ∑ v ∈ Finset.range l, stp (g 0 v) (g 0 (v+1))
      = ∑ v ∈ Finset.range l, (h 0 (v+1) - h 0 v) := by
    refine Finset.sum_congr rfl (fun v _ => ?_)
    simp only [g]
    rw [stp_col]
    · ring
    · have := hv 0 v
      omega
  rw [sum_stp, Finset.sum_range_sub (fun v => h 0 v), hl 0 (Nat.zero_le _),
    h0 0 (Nat.zero_le _), hHT, hH0] at h1
  have p0 : ∀ X : ℕ → Fin 3, pref X 0 = 0 := fun X => by simp [pref]
  rw [p0, p0] at h1
  push_cast at h1
  omega

end Strip

lemma ap3 (V : Finset ℕ) (hne : V.Nonempty) (hmod : ∀ x ∈ V, ∀ y ∈ V, x % 3 = y % 3)
    (hconv : ∀ x ∈ V, ∀ y ∈ V, ∀ z, x ≤ z → z ≤ y → z % 3 = x % 3 → z ∈ V) :
    ∃ t0, ∀ t, t ∈ V ↔ ∃ k, k < V.card ∧ t = t0 + 3 * k := by
  set t0 := V.min' hne with ht0
  set M := V.max' hne with hM
  have h0 : t0 ∈ V := V.min'_mem hne
  have h1 : M ∈ V := V.max'_mem hne
  have h01 : t0 ≤ M := V.min'_le M h1
  have hm : M % 3 = t0 % 3 := hmod _ h1 _ h0
  have hV : V = (Finset.range ((M - t0)/3+1)).image (fun k => t0 + 3*k) := by
    ext t
    rw [Finset.mem_image]
    constructor
    · intro ht
      have a1 : t0 ≤ t := V.min'_le t ht
      have a2 : t ≤ M := V.le_max' t ht
      have a3 := hmod _ ht _ h0
      exact ⟨(t - t0)/3, Finset.mem_range.mpr (by omega), by omega⟩
    · rintro ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      exact hconv _ h0 _ h1 _ (by omega) (by omega) (by omega)
  have hc : V.card = (M - t0)/3+1 := by
    conv_lhs => rw [hV]
    rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h), Finset.card_range]
  refine ⟨t0, fun t => ?_⟩
  rw [hc]
  conv_lhs => rw [hV]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, Finset.mem_range.mp hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, Finset.mem_range.mpr hk, rfl⟩

section Grid

variable (s b l : ℕ)

abbrev Hole := Fin s × Fin s

abbrev Pr := Hole s × Hole s

def Band (x : ℕ) : Prop := x % (b+l) ≤ b

def Border (x : ℕ) : Prop := x ≤ b ∨ s*(b+l) ≤ x

def Mesh (x y : ℕ) : Prop := Band b l x ∨ Band b l y

def Fixd (x y : ℕ) : Prop := Border s b l x ∨ Border s b l y ∨ (Band b l x ∧ Band b l y)

def Dm : ℕ := s*(b+l)+b

def Legal (T : ℕ → ℕ → Prop) (f : ℕ → ℕ → Fin 3) : Prop :=
  ∀ x ≤ Dm s b l, ∀ y ≤ Dm s b l, T x y →
    (x < Dm s b l → T (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < Dm s b l → T x (y+1) → f x y ≠ f x (y+1))

def Agree (B f : ℕ → ℕ → Fin 3) : Prop :=
  ∀ x ≤ Dm s b l, ∀ y ≤ Dm s b l, Fixd s b l x y → f x y = B x y

def edg : Finset (Pr s) := Finset.univ.filter (fun e : Pr s =>
    (e.1.1.val+1 = e.2.1.val ∧ e.1.2 = e.2.2) ∨
    (e.1.2.val+1 = e.2.2.val ∧ e.1.1 = e.2.1))

variable {s}

def pos (e : Pr s) (u v : ℕ) : ℕ × ℕ :=
  if e.1.1 ≠ e.2.1 then (e.2.1.val*(b+l)+u, e.1.2.val*(b+l)+b+v)
  else (e.1.1.val*(b+l)+b+v, e.2.2.val*(b+l)+u)

def cg (f : ℕ → ℕ → Fin 3) (e : Pr s) (u v : ℕ) : Fin 3 := f (pos b l e u v).1 (pos b l e u v).2

def Vs (B : ℕ → ℕ → Fin 3) (e : Pr s) : Finset ℕ :=
  (Finset.range (l+1)).filter (fun (t : ℕ) =>
    (((cg b l B e 0 0).val : ℤ) + 2*(t : ℤ) - (l : ℤ)) % 3 = ((cg b l B e 0 l).val : ℤ) ∧
    ∀ j ≤ b, 0 ≤ (t : ℤ) + (pref (fun i => cg b l B e i l) j : ℤ)
        - (pref (fun i => cg b l B e i 0) j : ℤ) ∧
      (t : ℤ) + (pref (fun i => cg b l B e i l) j : ℤ)
        - (pref (fun i => cg b l B e i 0) j : ℤ) ≤ (l : ℤ))

def delta (B : ℕ → ℕ → Fin 3) (e : Pr s) : ℤ :=
  (pref (fun i => cg b l B e i l) b : ℤ) - (pref (fun i => cg b l B e i 0) b : ℤ)

lemma mem_edg (e : Pr s) : e ∈ edg s ↔
    (e.1.1.val+1 = e.2.1.val ∧ e.1.2 = e.2.2) ∨
    (e.1.2.val+1 = e.2.2.val ∧ e.1.1 = e.2.1) := by
  simp [edg]

lemma edg_x (e : Pr s) (he : e ∈ edg s) (h : e.1.1 ≠ e.2.1) :
    e.1.1.val+1 = e.2.1.val ∧ e.1.2 = e.2.2 := by
  rcases (mem_edg e).1 he with h1 | h1
  · exact h1
  · exact absurd h1.2 h

lemma edg_y (e : Pr s) (he : e ∈ edg s) (h : ¬ e.1.1 ≠ e.2.1) :
    e.1.2.val+1 = e.2.2.val ∧ e.1.1 = e.2.1 := by
  rcases (mem_edg e).1 he with h1 | h1
  · have : e.1.1 = e.2.1 := not_not.mp h
    rw [this] at h1
    omega
  · exact h1

lemma edg_ne (e : Pr s) (he : e ∈ edg s) : e.1 ≠ e.2 := by
  intro h
  rcases (mem_edg e).1 he with h1 | h1
  · rw [h] at h1
    omega
  · rw [h] at h1
    omega

lemma dm (p k r : ℕ) (h : r < p) : (k*p+r) % p = r ∧ (k*p+r) / p = k := by
  constructor
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  · have hp : 0 < p := by omega
    rw [add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h, zero_add]

lemma mul_le_s (p k s : ℕ) (h : k < s) : k*p + p ≤ s*p := by
  have := Nat.mul_le_mul_right p (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at this
  exact this

variable (hl : 2 ≤ l)
include hl

lemma corr_pts (k j : ℕ) (hk : k < s) (hj : j < s) (u v : ℕ) (hu : u ≤ b) (hv : v ≤ l) :
    k*(b+l)+u ≤ Dm s b l ∧ j*(b+l)+b+v ≤ Dm s b l ∧ Band b l (k*(b+l)+u) ∧
      ((v = 0 ∨ v = l) → Band b l (j*(b+l)+b+v)) := by
  have h1 := mul_le_s (b+l) k s hk
  have h2 := mul_le_s (b+l) j s hj
  refine ⟨by unfold Dm; omega, by unfold Dm; omega, ?_, ?_⟩
  · unfold Band
    rw [(dm (b+l) k u (by omega)).1]
    exact hu
  · rintro (h | h)
    · unfold Band
      rw [h, add_zero, (dm (b+l) j b (by omega)).1]
    · unfold Band
      have : j*(b+l)+b+v = (j+1)*(b+l) + 0 := by
        rw [h]
        ring
      rw [this,(dm (b+l) (j+1) 0 (by omega)).1]
      exact Nat.zero_le _

lemma corr_int (k j : ℕ) (hk0 : 0 < k) (hk : k < s) (hj : j < s) (u v : ℕ) (hu : u ≤ b)
    (hv0 : 0 < v) (hv : v < l) :
    ¬ Fixd s b l (k*(b+l)+u) (j*(b+l)+b+v) ∧ ¬ Fixd s b l (j*(b+l)+b+v) (k*(b+l)+u) := by
  have h1 := mul_le_s (b+l) k s hk
  have h2 := mul_le_s (b+l) j s hj
  have h3 : b+l ≤ k*(b+l) := Nat.le_mul_of_pos_left _ hk0
  have n1 : ¬ Border s b l (k*(b+l)+u) := by
    unfold Border
    omega
  have n2 : ¬ Border s b l (j*(b+l)+b+v) := by
    unfold Border
    omega
  have n3 : ¬ Band b l (j*(b+l)+b+v) := by
    unfold Band
    rw [add_assoc, (dm (b+l) j (b+v) (by omega)).1]
    omega
  constructor
  · rintro (h | h | h)
    exacts [n1 h, n2 h, n3 h.2]
  · rintro (h | h | h)
    exacts [n2 h, n1 h, n3 h.1]

lemma pos_closed (e : Pr s) (u v : ℕ) (hu : u ≤ b) (hv : v ≤ l) :
    (pos b l e u v).1 ≤ Dm s b l ∧ (pos b l e u v).2 ≤ Dm s b l ∧
      Mesh b l (pos b l e u v).1 (pos b l e u v).2 ∧
      ((v = 0 ∨ v = l) → Fixd s b l (pos b l e u v).1 (pos b l e u v).2) := by
  unfold pos
  split
  · obtain ⟨h1, h2, h3, h4⟩ := corr_pts b l hl e.2.1.val e.1.2.val e.2.1.isLt e.1.2.isLt u v hu hv
    exact ⟨h1, h2, Or.inl h3, fun h => Or.inr (Or.inr ⟨h3, h4 h⟩)⟩
  · obtain ⟨h1, h2, h3, h4⟩ := corr_pts b l hl e.2.2.val e.1.1.val e.2.2.isLt e.1.1.isLt u v hu hv
    exact ⟨h2, h1, Or.inr h3, fun h => Or.inr (Or.inr ⟨h4 h, h3⟩)⟩

lemma pos_int (e : Pr s) (he : e ∈ edg s) (u v : ℕ) (hu : u ≤ b) (hv0 : 0 < v) (hv : v < l) :
    ¬ Fixd s b l (pos b l e u v).1 (pos b l e u v).2 := by
  unfold pos
  split
  · rename_i h
    have := edg_x e he h
    exact (corr_int b l hl e.2.1.val e.1.2.val (by omega) e.2.1.isLt e.1.2.isLt u v hu hv0 hv).1
  · rename_i h
    have := edg_y e he h
    exact (corr_int b l hl e.2.2.val e.1.1.val (by omega) e.2.2.isLt e.1.1.isLt u v hu hv0 hv).2

lemma pos_inj (e e' : Pr s) (he : e ∈ edg s) (he' : e' ∈ edg s) (u v u' v' : ℕ)
    (hu : u ≤ b) (hv : v < l) (hu' : u' ≤ b) (hv0' : 0 < v') (hv' : v' < l) (hv0 : 0 < v)
    (h : pos b l e u v = pos b l e' u' v') : e = e' ∧ u = u' ∧ v = v' := by
  have A : ∀ k u : ℕ, u ≤ b → (k*(b+l)+u) % (b+l) = u ∧ (k*(b+l)+u) / (b+l) = k :=
    fun k u h => dm _ _ _ (by omega)
  have C : ∀ k v : ℕ, v < l → (k*(b+l)+b+v) % (b+l) = b+v ∧ (k*(b+l)+b+v) / (b+l) = k := by
    intro k v h
    rw [add_assoc]
    exact dm _ _ _ (by omega)
  unfold pos at h
  split at h <;> split at h <;> rw [Prod.mk.injEq] at h <;> obtain ⟨h1, h2⟩ := h
  · rename_i t t'
    have a := congrArg (· % (b+l)) h1
    have a' := congrArg (· / (b+l)) h1
    have c := congrArg (· % (b+l)) h2
    have c' := congrArg (· / (b+l)) h2
    simp only [(A _ _ hu).1, (A _ _ hu').1, (A _ _ hu).2, (A _ _ hu').2, (C _ _ hv).1,
      (C _ _ hv').1, (C _ _ hv).2, (C _ _ hv').2] at a a' c c'
    have x := edg_x e he t
    have x' := edg_x e' he' t'
    refine ⟨?_, a, by omega⟩
    have r1 : e.2.1 = e'.2.1 := Fin.ext a'
    have r2 : e.1.2 = e'.1.2 := Fin.ext c'
    have r3 : e.1.1 = e'.1.1 := Fin.ext (by omega)
    have r4 : e.2.2 = e'.2.2 := by rw [← x.2, ← x'.2, r2]
    exact Prod.ext (Prod.ext r3 r2) (Prod.ext r1 r4)
  · have a := congrArg (· % (b+l)) h1
    simp only [(A _ _ hu).1, (C _ _ hv').1] at a
    omega
  · have a := congrArg (· % (b+l)) h1
    simp only [(A _ _ hu').1, (C _ _ hv).1] at a
    omega
  · rename_i t t'
    have a := congrArg (· % (b+l)) h1
    have a' := congrArg (· / (b+l)) h1
    have c := congrArg (· % (b+l)) h2
    have c' := congrArg (· / (b+l)) h2
    simp only [(A _ _ hu).1, (A _ _ hu').1, (A _ _ hu).2, (A _ _ hu').2, (C _ _ hv).1,
      (C _ _ hv').1, (C _ _ hv).2, (C _ _ hv').2] at a a' c c'
    have x := edg_y e he t
    have x' := edg_y e' he' t'
    refine ⟨?_, c, by omega⟩
    have r1 : e.1.1 = e'.1.1 := Fin.ext a'
    have r2 : e.2.2 = e'.2.2 := Fin.ext c'
    have r3 : e.1.2 = e'.1.2 := Fin.ext (by omega)
    have r4 : e.2.1 = e'.2.1 := by rw [← x.2, ← x'.2, r1]
    exact Prod.ext (Prod.ext r1 r3) (Prod.ext r4 r2)

lemma pos_ex (x y : ℕ) (hm : Mesh b l x y) (hf : ¬ Fixd s b l x y) :
    ∃ e : Pr s, e ∈ edg s ∧ ∃ u v, u ≤ b ∧ 0 < v ∧ v < l ∧ pos b l e u v = (x, y) := by
  unfold Fixd at hf
  rw [not_or, not_or] at hf
  obtain ⟨bx, by', hb⟩ := hf
  unfold Border at bx by'
  rw [not_or] at bx by'
  have hp : 0 < b+l := by omega
  have key : ∀ z, b < z → z < s*(b+l) → z / (b+l) < s ∧
      z / (b+l) * (b+l) + z % (b+l) = z ∧ z % (b+l) < b+l ∧
      (z % (b+l) ≤ b → 0 < z / (b+l)) := by
    intro z h1 h2
    refine ⟨(Nat.div_lt_iff_lt_mul hp).2 h2, Nat.div_add_mod' _ _, Nat.mod_lt _ hp, ?_⟩
    intro h
    apply Nat.pos_of_ne_zero
    intro h0
    have := Nat.div_add_mod' z (b+l)
    rw [h0, zero_mul, zero_add] at this
    omega
  obtain ⟨x1, x2, x3, x4⟩ := key x (by omega) (by omega)
  obtain ⟨y1, y2, y3, y4⟩ := key y (by omega) (by omega)
  unfold Mesh at hm
  unfold Band at hm hb
  by_cases hx : x % (b+l) ≤ b
  · have hy : ¬ y % (b+l) ≤ b := fun h => hb ⟨hx, h⟩
    have k0 := x4 hx
    let e : Pr s := ((⟨x/(b+l)-1, by omega⟩, ⟨y/(b+l), y1⟩), (⟨x/(b+l), x1⟩, ⟨y/(b+l), y1⟩))
    have ht : e.1.1 ≠ e.2.1 := by
      intro h
      have := congrArg Fin.val h
      simp only [e] at this
      omega
    have he : e ∈ edg s := by
      rw [mem_edg]
      left
      refine ⟨?_, rfl⟩
      simp only [e]
      omega
    refine ⟨e, he, x % (b+l), y % (b+l) - b, hx, by omega, by omega, ?_⟩
    unfold pos
    rw [if_pos ht]
    simp only [e, Prod.mk.injEq]
    omega
  · have hy : y % (b+l) ≤ b := by
      rcases hm with h | h
      · exact absurd h hx
      · exact h
    have k0 := y4 hy
    let e : Pr s := ((⟨x/(b+l), x1⟩, ⟨y/(b+l)-1, by omega⟩), (⟨x/(b+l), x1⟩, ⟨y/(b+l), y1⟩))
    have ht : ¬ e.1.1 ≠ e.2.1 := not_not.mpr rfl
    have he : e ∈ edg s := by
      rw [mem_edg]
      right
      refine ⟨?_, rfl⟩
      simp only [e]
      omega
    refine ⟨e, he, y % (b+l), x % (b+l) - b, hy, by omega, by omega, ?_⟩
    unfold pos
    rw [if_neg ht]
    simp only [e, Prod.mk.injEq]
    omega

lemma nb (k j u v a w : ℕ) (hk : 0 < k) (hu : u ≤ b) (hv0 : 0 < v) (hv : v < l)
    (hadj : ((a = k*(b+l)+u+1 ∨ a+1 = k*(b+l)+u) ∧ w = j*(b+l)+b+v) ∨
      (a = k*(b+l)+u ∧ (w = j*(b+l)+b+v+1 ∨ w+1 = j*(b+l)+b+v)))
    (hm : Band b l a ∨ Band b l w) :
    ∃ u' v', u' ≤ b ∧ v' ≤ l ∧ a = k*(b+l)+u' ∧ w = j*(b+l)+b+v' ∧
      (((u' = u+1 ∨ u'+1 = u) ∧ v' = v) ∨ (u' = u ∧ (v' = v+1 ∨ v'+1 = v))) := by
  rcases hadj with ⟨ha, hw⟩ | ⟨ha, hw⟩
  · have nw : ¬ Band b l w := by
      unfold Band
      rw [hw, add_assoc, (dm (b+l) j (b+v) (by omega)).1]
      omega
    have na : Band b l a := hm.resolve_right nw
    unfold Band at na
    rcases ha with ha | ha
    · have : u < b := by
        by_contra h
        have e : a = k*(b+l)+(b+1) := by omega
        rw [e, (dm (b+l) k (b+1) (by omega)).1] at na
        omega
      exact ⟨u+1, v, this, by omega, by omega, hw, Or.inl ⟨Or.inl rfl, rfl⟩⟩
    · have : 0 < u := by
        by_contra h
        have h1 : (k-1)*(b+l) + (b+l) = k*(b+l) := by
          have : k - 1 + 1 = k := by omega
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, this]
        have e : a = (k-1)*(b+l)+(b+l-1) := by omega
        rw [e, (dm (b+l) (k-1) (b+l-1) (by omega)).1] at na
        omega
      exact ⟨u-1, v, by omega, by omega, by omega, hw, Or.inl ⟨Or.inr (by omega), rfl⟩⟩
  · rcases hw with hw | hw
    · exact ⟨u, v+1, hu, by omega, ha, by omega, Or.inr ⟨rfl, Or.inl rfl⟩⟩
    · exact ⟨u, v-1, hu, by omega, ha, by omega, Or.inr ⟨rfl, Or.inr (by omega)⟩⟩

def Adj (P Q : ℕ × ℕ) : Prop :=
  ((Q.1 = P.1+1 ∨ Q.1+1 = P.1) ∧ Q.2 = P.2) ∨ (Q.1 = P.1 ∧ (Q.2 = P.2+1 ∨ Q.2+1 = P.2))

lemma pos_nb (e : Pr s) (he : e ∈ edg s) (u v : ℕ) (hu : u ≤ b) (hv0 : 0 < v) (hv : v < l)
    (Q : ℕ × ℕ) (hadj : Adj (pos b l e u v) Q) (hm : Mesh b l Q.1 Q.2) :
    ∃ u' v', u' ≤ b ∧ v' ≤ l ∧ Q = pos b l e u' v' ∧
      (((u' = u+1 ∨ u'+1 = u) ∧ v' = v) ∨ (u' = u ∧ (v' = v+1 ∨ v'+1 = v))) := by
  obtain ⟨a, w⟩ := Q
  unfold pos at hadj ⊢
  unfold Adj at hadj
  unfold Mesh at hm
  by_cases h : e.1.1 ≠ e.2.1
  · have x := edg_x e he h
    simp only [if_pos h, Prod.mk.injEq] at hadj ⊢
    obtain ⟨u', v', h1, h2, h3, h4, h5⟩ :=
      nb b l hl e.2.1.val e.1.2.val u v a w (by omega) hu hv0 hv hadj hm
    exact ⟨u', v', h1, h2, ⟨h3, h4⟩, h5⟩
  · have y := edg_y e he h
    simp only [if_neg h, Prod.mk.injEq] at hadj ⊢
    obtain ⟨u', v', h1, h2, h3, h4, h5⟩ :=
      nb b l hl e.2.2.val e.1.1.val u v w a (by omega) hu hv0 hv (by omega) hm.symm
    exact ⟨u', v', h1, h2, ⟨h4, h3⟩, h5⟩


lemma legal_adj (T : ℕ → ℕ → Prop) (f : ℕ → ℕ → Fin 3) (hf : Legal s b l T f) (P Q : ℕ × ℕ)
    (h : Adj P Q) (p1 : P.1 ≤ Dm s b l) (p2 : P.2 ≤ Dm s b l) (q1 : Q.1 ≤ Dm s b l)
    (q2 : Q.2 ≤ Dm s b l) (tp : T P.1 P.2) (tq : T Q.1 Q.2) : f P.1 P.2 ≠ f Q.1 Q.2 := by
  obtain ⟨x, y⟩ := P
  obtain ⟨x', y'⟩ := Q
  simp only [Adj] at *
  rcases h with ⟨h | h, h'⟩ | ⟨h', h | h⟩
  · subst h h'
    exact (hf x p1 y' p2 tp).1 (by omega) tq
  · subst h h'
    exact ((hf x' q1 y' q2 tq).1 (by omega) tp).symm
  · subst h h'
    exact (hf x' p1 y p2 tp).2 (by omega) tq
  · subst h h'
    exact ((hf x' q1 y' q2 tq).2 (by omega) tp).symm

lemma pos_adj (e : Pr s) (u v u' v' : ℕ)
    (h : ((u' = u+1 ∨ u'+1 = u) ∧ v' = v) ∨ (u' = u ∧ (v' = v+1 ∨ v'+1 = v))) :
    Adj (pos b l e u v) (pos b l e u' v') := by
  unfold pos Adj
  split <;> simp only <;> omega

lemma cg_prop (T : ℕ → ℕ → Prop) (f : ℕ → ℕ → Fin 3) (hf : Legal s b l T f) (e : Pr s)
    (hT : ∀ u ≤ b, ∀ v ≤ l, T (pos b l e u v).1 (pos b l e u v).2) :
    Prop3 b l (cg b l f e) := by
  have key : ∀ u v u' v', u ≤ b → v ≤ l → u' ≤ b → v' ≤ l →
      (((u' = u+1 ∨ u'+1 = u) ∧ v' = v) ∨ (u' = u ∧ (v' = v+1 ∨ v'+1 = v))) →
      cg b l f e u v ≠ cg b l f e u' v' := by
    intro u v u' v' hu hv hu' hv' h
    have c := pos_closed b l hl e u v hu hv
    have c' := pos_closed b l hl e u' v' hu' hv'
    exact legal_adj b l hl T f hf _ _ (pos_adj b l hl e u v u' v' h) c.1 c.2.1 c'.1 c'.2.1
      (hT u hu v hv) (hT u' hu' v' hv')
  constructor
  · intro u hu v hv
    exact key u v (u+1) v (by omega) hv hu hv (Or.inl ⟨Or.inl rfl, rfl⟩)
  · intro u hu v hv
    exact key u v u (v+1) hu (by omega) hu hv (Or.inr ⟨rfl, Or.inl rfl⟩)

lemma glue (B : ℕ → ℕ → Fin 3) (hB : Legal s b l (Fixd s b l) B)
    (G : Pr s → ℕ → ℕ → Fin 3) (hG : ∀ e ∈ edg s, Prop3 b l (G e))
    (h0 : ∀ e ∈ edg s, ∀ u ≤ b, G e u 0 = cg b l B e u 0)
    (h1 : ∀ e ∈ edg s, ∀ u ≤ b, G e u l = cg b l B e u l) :
    ∃ f, Legal s b l (Mesh b l) f ∧ Agree s b l B f ∧
      ∀ e ∈ edg s, ∀ u ≤ b, ∀ v ≤ l, cg b l f e u v = G e u v := by
  classical
  let P : ℕ → ℕ → Pr s × ℕ × ℕ → Prop := fun x y z =>
    z.1 ∈ edg s ∧ z.2.1 ≤ b ∧ 0 < z.2.2 ∧ z.2.2 < l ∧ pos b l z.1 z.2.1 z.2.2 = (x, y)
  let f : ℕ → ℕ → Fin 3 := fun x y =>
    if Fixd s b l x y then B x y
    else if h : ∃ z, P x y z then G h.choose.1 h.choose.2.1 h.choose.2.2 else B x y
  have hfix : ∀ x y, Fixd s b l x y → f x y = B x y := fun x y h => if_pos h
  have hint : ∀ e ∈ edg s, ∀ u ≤ b, ∀ v, 0 < v → v < l → cg b l f e u v = G e u v := by
    intro e he u hu v hv0 hv
    have nf := pos_int b l hl e he u v hu hv0 hv
    have ex : ∃ z, P (pos b l e u v).1 (pos b l e u v).2 z := ⟨(e, u, v), he, hu, hv0, hv, rfl⟩
    unfold cg
    simp only [f, if_neg nf, dif_pos ex]
    obtain ⟨c1, c2, c3, c4, c5⟩ := ex.choose_spec
    obtain ⟨r1, r2, r3⟩ := pos_inj b l hl _ e c1 he _ _ u v c2 c4 hu hv0 hv c3 c5
    rw [r1, r2, r3]
  have hall : ∀ e ∈ edg s, ∀ u ≤ b, ∀ v ≤ l, cg b l f e u v = G e u v := by
    intro e he u hu v hv
    have c := pos_closed b l hl e u v hu hv
    by_cases hv0 : v = 0
    · unfold cg
      rw [hfix _ _ (c.2.2.2 (Or.inl hv0)), hv0, h0 e he u hu]
      rfl
    by_cases hvl : v = l
    · unfold cg
      rw [hfix _ _ (c.2.2.2 (Or.inr hvl)), hvl, h1 e he u hu]
      rfl
    exact hint e he u hu v (by omega) (by omega)
  have main : ∀ P Q : ℕ × ℕ, Adj P Q → ¬ Fixd s b l P.1 P.2 → Mesh b l P.1 P.2 →
      Mesh b l Q.1 Q.2 → f P.1 P.2 ≠ f Q.1 Q.2 := by
    intro P Q hadj nf mp mq
    obtain ⟨e, he, u, v, hu, hv0, hv, hp⟩ := pos_ex b l hl P.1 P.2 mp nf
    have hp' : pos b l e u v = P := hp
    subst hp'
    obtain ⟨u', v', hu', hv', rfl, hn⟩ := pos_nb b l hl e he u v hu hv0 hv Q hadj mq
    have r1 := hall e he u hu v (by omega)
    have r2 := hall e he u' hu' v' hv'
    unfold cg at r1 r2
    rw [r1, r2]
    have g := hG e he
    rcases hn with ⟨h | h, hv''⟩ | ⟨hu'', h | h⟩
    · rw [h, hv'']
      exact g.1 u (by omega) v (by omega)
    · rw [← h, hv'']
      exact (g.1 u' (by omega) v (by omega)).symm
    · rw [hu'', h]
      exact g.2 u hu v hv
    · rw [hu'', ← h]
      exact (g.2 u hu v' (by omega)).symm
  have two : ∀ P Q : ℕ × ℕ, Adj P Q → Adj Q P → P.1 ≤ Dm s b l → P.2 ≤ Dm s b l →
      Q.1 ≤ Dm s b l → Q.2 ≤ Dm s b l → Mesh b l P.1 P.2 → Mesh b l Q.1 Q.2 →
      f P.1 P.2 ≠ f Q.1 Q.2 := by
    intro P Q h h' p1 p2 q1 q2 mp mq
    by_cases fp : Fixd s b l P.1 P.2
    · by_cases fq : Fixd s b l Q.1 Q.2
      · rw [hfix _ _ fp, hfix _ _ fq]
        exact legal_adj b l hl _ B hB P Q h p1 p2 q1 q2 fp fq
      · exact (main Q P h' fq mq mp).symm
    · exact main P Q h fp mp mq
  refine ⟨f, ?_, fun x _ y _ h => hfix x y h, hall⟩
  intro x hx y hy hm
  constructor
  · intro hx' hm'
    exact two (x, y) (x+1, y) (Or.inl ⟨Or.inl rfl, rfl⟩) (Or.inl ⟨Or.inr rfl, rfl⟩)
      hx hy hx' hy hm hm'
  · intro hy' hm'
    exact two (x, y) (x, y+1) (Or.inr ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨rfl, Or.inr rfl⟩)
      hx hy hx hy' hm hm'

omit hl

def SideV (f : ℕ → ℕ → Fin 3) (k j u : ℕ) : ℤ :=
  ∑ v ∈ Finset.range l, stp (f (k*(b+l)+u) (j*(b+l)+b+v)) (f (k*(b+l)+u) (j*(b+l)+b+v+1))

def SideH (f : ℕ → ℕ → Fin 3) (i k u : ℕ) : ℤ :=
  ∑ v ∈ Finset.range l, stp (f (i*(b+l)+b+v) (k*(b+l)+u)) (f (i*(b+l)+b+v+1) (k*(b+l)+u))

def side (f : ℕ → ℕ → Fin 3) (e : Pr s) (u : ℕ) : ℤ :=
  ∑ v ∈ Finset.range l, stp (cg b l f e u v) (cg b l f e u (v+1))

def face (f : ℕ → ℕ → Fin 3) (q : Hole s) : ℤ :=
  ∑ i ∈ Finset.range l,
    (stp (f (q.1.val*(b+l)+b+i) (q.2.val*(b+l)+b)) (f (q.1.val*(b+l)+b+i+1) (q.2.val*(b+l)+b)) +
     stp (f (q.1.val*(b+l)+b+l) (q.2.val*(b+l)+b+i))
       (f (q.1.val*(b+l)+b+l) (q.2.val*(b+l)+b+i+1)) -
     stp (f (q.1.val*(b+l)+b+i) (q.2.val*(b+l)+b+l))
       (f (q.1.val*(b+l)+b+i+1) (q.2.val*(b+l)+b+l)) -
     stp (f (q.1.val*(b+l)+b) (q.2.val*(b+l)+b+i)) (f (q.1.val*(b+l)+b) (q.2.val*(b+l)+b+i+1)))

lemma face_sides (f : ℕ → ℕ → Fin 3) (q : Hole s) :
    face b l f q = SideH b l f q.1.val q.2.val b + SideV b l f (q.1.val+1) q.2.val 0
      - SideH b l f q.1.val (q.2.val+1) 0 - SideV b l f q.1.val q.2.val b := by
  have e1 : ∀ k : ℕ, (k+1)*(b+l)+0 = k*(b+l)+b+l := by
    intro k
    ring
  unfold face SideH SideV
  simp only [e1]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]

lemma side_x (f : ℕ → ℕ → Fin 3) (e : Pr s) (h : e.1.1 ≠ e.2.1) (u : ℕ) :
    side b l f e u = SideV b l f e.2.1.val e.1.2.val u := by
  unfold side SideV cg pos
  simp only [if_pos h, ← add_assoc]

lemma side_y (f : ℕ → ℕ → Fin 3) (e : Pr s) (h : ¬ e.1.1 ≠ e.2.1) (u : ℕ) :
    side b l f e u = SideH b l f e.1.1.val e.2.2.val u := by
  unfold side SideH cg pos
  simp only [if_neg h, ← add_assoc]

def Face (B : ℕ → ℕ → Fin 3) (t : Pr s → ℤ) (q : Hole s) : ℤ :=
  (if h : 0 < q.2.val then
      2*(t ((q.1, ⟨q.2.val-1, by omega⟩), q) + delta b l B ((q.1, ⟨q.2.val-1, by omega⟩), q)) - l
    else SideH b l B q.1.val q.2.val b)
  + (if h : q.1.val+1 < s then 2*t (q, (⟨q.1.val+1, h⟩, q.2)) - l
    else SideV b l B (q.1.val+1) q.2.val 0)
  - (if h : q.2.val+1 < s then 2*t (q, (q.1, ⟨q.2.val+1, h⟩)) - l
    else SideH b l B q.1.val (q.2.val+1) 0)
  - (if h : 0 < q.1.val then
      2*(t ((⟨q.1.val-1, by omega⟩, q.2), q) + delta b l B ((⟨q.1.val-1, by omega⟩, q.2), q)) - l
    else SideV b l B q.1.val q.2.val b)

lemma sum_out (h : Pr s → ℤ) (q : Hole s) :
    ∑ e ∈ edg s, h e * (if e.1 = q then 1 else 0) =
      (if hx : q.1.val+1 < s then h (q, (⟨q.1.val+1, hx⟩, q.2)) else 0) +
      (if hy : q.2.val+1 < s then h (q, (q.1, ⟨q.2.val+1, hy⟩)) else 0) := by
  have h1 : ∑ e ∈ edg s, h e * (if e.1 = q then 1 else 0)
      = ∑ c ∈ Finset.univ.filter (fun c => (q, c) ∈ edg s), h (q, c) := by
    rw [Finset.sum_filter]
    have : ∑ e ∈ edg s, h e * (if e.1 = q then 1 else 0)
        = ∑ e : Pr s, if e.1 = q then (if e ∈ edg s then h e else 0) else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ (edg s))]
      · refine Finset.sum_congr rfl (fun e he => ?_)
        simp [he]
      · intro e _ he
        simp [he]
    rw [this, Fintype.sum_prod_type, Finset.sum_eq_single q]
    · simp
    · intro a _ ha
      simp [ha]
    · simp
  have h2 : Finset.univ.filter (fun c => (q, c) ∈ edg s) =
      (if hx : q.1.val+1 < s then {(⟨q.1.val+1, hx⟩, q.2)} else ∅) ∪
      (if hy : q.2.val+1 < s then {(q.1, ⟨q.2.val+1, hy⟩)} else ∅) := by
    ext c
    rw [Finset.mem_filter, Finset.mem_union, mem_edg]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro (⟨a, d⟩ | ⟨a, d⟩)
      · left
        have hx : q.1.val+1 < s := by
          have := c.1.isLt
          omega
        rw [dif_pos hx, Finset.mem_singleton]
        exact Prod.ext (Fin.ext a.symm) d.symm
      · right
        have hy : q.2.val+1 < s := by
          have := c.2.isLt
          omega
        rw [dif_pos hy, Finset.mem_singleton]
        exact Prod.ext d.symm (Fin.ext a.symm)
    · rintro (hc | hc)
      · split at hc
        · rw [Finset.mem_singleton] at hc
          subst hc
          exact Or.inl ⟨rfl, rfl⟩
        · simp at hc
      · split at hc
        · rw [Finset.mem_singleton] at hc
          subst hc
          exact Or.inr ⟨rfl, rfl⟩
        · simp at hc
  rw [h1, h2, Finset.sum_union]
  · congr 1
    · split <;> simp
    · split <;> simp
  · rw [Finset.disjoint_left]
    intro c hc hc'
    split at hc
    · split at hc'
      · rw [Finset.mem_singleton] at hc hc'
        rw [hc] at hc'
        have := congrArg (fun z : Hole s => z.1.val) hc'
        simp at this
      · simp at hc'
    · simp at hc

lemma sum_in (h : Pr s → ℤ) (q : Hole s) :
    ∑ e ∈ edg s, h e * (if e.2 = q then 1 else 0) =
      (if hx : 0 < q.1.val then
        h ((⟨q.1.val-1, lt_of_le_of_lt (Nat.sub_le _ _) q.1.isLt⟩, q.2), q) else 0) +
      (if hy : 0 < q.2.val then
        h ((q.1, ⟨q.2.val-1, lt_of_le_of_lt (Nat.sub_le _ _) q.2.isLt⟩), q) else 0) := by
  have h1 : ∑ e ∈ edg s, h e * (if e.2 = q then 1 else 0)
      = ∑ c ∈ Finset.univ.filter (fun c => (c, q) ∈ edg s), h (c, q) := by
    rw [Finset.sum_filter]
    have : ∑ e ∈ edg s, h e * (if e.2 = q then 1 else 0)
        = ∑ e : Pr s, if e.2 = q then (if e ∈ edg s then h e else 0) else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ (edg s))]
      · refine Finset.sum_congr rfl (fun e he => ?_)
        simp [he]
      · intro e _ he
        simp [he]
    rw [this, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_ite_eq']
    simp
  have h2 : Finset.univ.filter (fun c => (c, q) ∈ edg s) =
      (if hx : 0 < q.1.val then
        {(⟨q.1.val-1, lt_of_le_of_lt (Nat.sub_le _ _) q.1.isLt⟩, q.2)} else ∅) ∪
      (if hy : 0 < q.2.val then
        {(q.1, ⟨q.2.val-1, lt_of_le_of_lt (Nat.sub_le _ _) q.2.isLt⟩)} else ∅) := by
    ext c
    rw [Finset.mem_filter, Finset.mem_union, mem_edg]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro (⟨a, d⟩ | ⟨a, d⟩)
      · left
        have hx : 0 < q.1.val := by omega
        rw [dif_pos hx, Finset.mem_singleton]
        exact Prod.ext (Fin.ext (show c.1.val = q.1.val - 1 by omega)) d
      · right
        have hy : 0 < q.2.val := by omega
        rw [dif_pos hy, Finset.mem_singleton]
        exact Prod.ext d (Fin.ext (show c.2.val = q.2.val - 1 by omega))
    · rintro (hc | hc)
      · split at hc
        · rw [Finset.mem_singleton] at hc
          subst hc
          exact Or.inl ⟨show q.1.val - 1 + 1 = q.1.val by omega, rfl⟩
        · simp at hc
      · split at hc
        · rw [Finset.mem_singleton] at hc
          subst hc
          exact Or.inr ⟨show q.2.val - 1 + 1 = q.2.val by omega, rfl⟩
        · simp at hc
  rw [h1, h2, Finset.sum_union]
  · congr 1
    · split <;> simp
    · split <;> simp
  · rw [Finset.disjoint_left]
    intro c hc hc'
    split at hc
    · split at hc'
      · rw [Finset.mem_singleton] at hc hc'
        rw [hc] at hc'
        have := congrArg (fun z : Hole s => z.1.val) hc'
        simp at this
        omega
      · simp at hc'
    · simp at hc

def eps (e : Pr s) : ℤ := if e.1.1 ≠ e.2.1 then 1 else -1

lemma Face_diff (B : ℕ → ℕ → Fin 3) (t t' : Pr s → ℤ) (q : Hole s) :
    Face b l B t q - Face b l B t' q = 2 * ∑ e ∈ edg s,
      (eps e * (t e - t' e)) * ((if e.1 = q then 1 else 0) - (if e.2 = q then 1 else 0)) := by
  simp only [mul_sub (eps _ * (t _ - t' _))]
  rw [Finset.sum_sub_distrib, sum_out (fun e => eps e * (t e - t' e)),
    sum_in (fun e => eps e * (t e - t' e))]
  have ex : ∀ (i j k : Fin s), i.val + 1 = j.val → eps ((i, k), (j, k)) = 1 := by
    intro i j k h
    unfold eps
    rw [if_pos]
    intro hh
    have : i = j := hh
    rw [this] at h
    omega
  have ey : ∀ (i j k : Fin s), eps ((k, i), (k, j)) = -1 := by
    intro i j k
    unfold eps
    rw [if_neg (not_not.mpr rfl)]
  have a1 : (if hx : q.1.val+1 < s then
        eps (q, (⟨q.1.val+1, hx⟩, q.2)) * (t (q, (⟨q.1.val+1, hx⟩, q.2))
          - t' (q, (⟨q.1.val+1, hx⟩, q.2))) else 0)
      = (if hx : q.1.val+1 < s then
        t (q, (⟨q.1.val+1, hx⟩, q.2)) - t' (q, (⟨q.1.val+1, hx⟩, q.2)) else 0) := by
    split
    · rename_i h
      have : eps (q, ((⟨q.1.val+1, h⟩ : Fin s), q.2)) = 1 := ex q.1 ⟨q.1.val+1, h⟩ q.2 rfl
      rw [this, one_mul]
    · rfl
  have a2 : (if hy : q.2.val+1 < s then
        eps (q, (q.1, ⟨q.2.val+1, hy⟩)) * (t (q, (q.1, ⟨q.2.val+1, hy⟩))
          - t' (q, (q.1, ⟨q.2.val+1, hy⟩))) else 0)
      = -(if hy : q.2.val+1 < s then
        t (q, (q.1, ⟨q.2.val+1, hy⟩)) - t' (q, (q.1, ⟨q.2.val+1, hy⟩)) else 0) := by
    split
    · rename_i h
      have : eps (q, (q.1, (⟨q.2.val+1, h⟩ : Fin s))) = -1 := ey q.2 ⟨q.2.val+1, h⟩ q.1
      rw [this, neg_one_mul]
    · rw [neg_zero]
  have a3 : (if hx : 0 < q.1.val then
        eps ((⟨q.1.val-1, by omega⟩, q.2), q) * (t ((⟨q.1.val-1, by omega⟩, q.2), q)
          - t' ((⟨q.1.val-1, by omega⟩, q.2), q)) else 0)
      = (if hx : 0 < q.1.val then
        t ((⟨q.1.val-1, by omega⟩, q.2), q) - t' ((⟨q.1.val-1, by omega⟩, q.2), q) else 0) := by
    split
    · rename_i h
      have : eps (((⟨q.1.val-1, by omega⟩ : Fin s), q.2), q) = 1 :=
        ex ⟨q.1.val-1, by omega⟩ q.1 q.2 (show q.1.val - 1 + 1 = q.1.val by omega)
      rw [this, one_mul]
    · rfl
  have a4 : (if hy : 0 < q.2.val then
        eps ((q.1, ⟨q.2.val-1, by omega⟩), q) * (t ((q.1, ⟨q.2.val-1, by omega⟩), q)
          - t' ((q.1, ⟨q.2.val-1, by omega⟩), q)) else 0)
      = -(if hy : 0 < q.2.val then
        t ((q.1, ⟨q.2.val-1, by omega⟩), q) - t' ((q.1, ⟨q.2.val-1, by omega⟩), q) else 0) := by
    split
    · have : eps ((q.1, (⟨q.2.val-1, by omega⟩ : Fin s)), q) = -1 :=
        ey ⟨q.2.val-1, by omega⟩ q.2 q.1
      rw [this, neg_one_mul]
    · rw [neg_zero]
  rw [a1, a2, a3, a4]
  unfold Face
  have gen : ∀ (P : Prop) [Decidable P] (x y : P → ℤ) (z : ℤ),
      (if h : P then x h else z) - (if h : P then y h else z)
        = (if h : P then x h - y h else 0) := by
    intro P _ x y z
    split <;> simp
  have two : ∀ (P : Prop) [Decidable P] (x y : P → ℤ),
      (if h : P then 2 * x h - 2 * y h else 0) = 2 * (if h : P then x h - y h else 0) := by
    intro P _ x y
    split <;> ring
  have r : ∀ a b c d a' b' c' d' : ℤ, (a + b - c - d) - (a' + b' - c' - d')
      = (a - a') + (b - b') - (c - c') - (d - d') := by
    intros
    ring
  have s1 : ∀ x y d : ℤ, (2*(x+d) - l) - (2*(y+d) - l) = 2*x - 2*y := by
    intros
    ring
  have s2 : ∀ x y : ℤ, (2*x - l) - (2*y - l) = 2*x - 2*y := by
    intros
    ring
  rw [r, gen, gen, gen, gen]
  simp only [s1, s2, two]
  ring

lemma Face_congr (B : ℕ → ℕ → Fin 3) (t t' : Pr s → ℤ) (h : ∀ e ∈ edg s, t e = t' e)
    (q : Hole s) : Face b l B t q = Face b l B t' q := by
  have := Face_diff b l B t t' q
  rw [Finset.sum_eq_zero, mul_zero] at this
  · omega
  · intro e he
    rw [h e he]
    simp

lemma pref_congr (A A' : ℕ → Fin 3) (j : ℕ) (h : ∀ i ≤ j, A i = A' i) : pref A j = pref A' j := by
  unfold pref
  congr 1
  refine Finset.filter_congr (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  rw [h i (by omega), h (i+1) (by omega)]

include hl

lemma side_facts (B f : ℕ → ℕ → Fin 3) (hf : Legal s b l (Mesh b l) f) (ha : Agree s b l B f)
    (e : Pr s) :
    pref (cg b l f e 0) l ∈ Vs b l B e ∧
      side b l f e 0 = 2 * (pref (cg b l f e 0) l : ℤ) - l ∧
      side b l f e b = 2 * ((pref (cg b l f e 0) l : ℤ) + delta b l B e) - l := by
  have hp := cg_prop b l hl (Mesh b l) f hf e
    (fun u hu v hv => (pos_closed b l hl e u v hu hv).2.2.1)
  obtain ⟨n1, n2⟩ := strip_nec b l _ hp
  have ag : ∀ u ≤ b, ∀ v, (v = 0 ∨ v = l) → cg b l f e u v = cg b l B e u v := by
    intro u hu v hv
    have c := pos_closed b l hl e u v hu (by omega)
    exact ha _ c.1 _ c.2.1 (c.2.2.2 hv)
  have p0 : ∀ u ≤ b, pref (fun i => cg b l f e i 0) u = pref (fun i => cg b l B e i 0) u :=
    fun u hu => pref_congr _ _ _ (fun i hi => ag i (by omega) 0 (Or.inl rfl))
  have pl : ∀ u ≤ b, pref (fun i => cg b l f e i l) u = pref (fun i => cg b l B e i l) u :=
    fun u hu => pref_congr _ _ _ (fun i hi => ag i (by omega) l (Or.inr rfl))
  have hP : ∀ u ≤ b, (pref (cg b l f e u) l : ℤ) = pref (cg b l f e 0) l
      + pref (fun i => cg b l B e i l) u - pref (fun i => cg b l B e i 0) u := by
    intro u hu
    rw [n1 u hu, p0 u hu, pl u hu]
  have bnd : ∀ u, pref (cg b l f e u) l ≤ l := by
    intro u
    unfold pref
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · unfold Vs
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le (bnd 0), ?_, ?_⟩
    · rw [← ag 0 (Nat.zero_le _) 0 (Or.inl rfl), ← ag 0 (Nat.zero_le _) l (Or.inr rfl)]
      exact n2
    · intro j hj
      rw [← hP j hj]
      have := bnd j
      omega
  · unfold side
    rw [sum_stp]
  · unfold side
    rw [sum_stp, hP b le_rfl]
    unfold delta
    ring

lemma border_V (B f : ℕ → ℕ → Fin 3) (ha : Agree s b l B f) (k j u : ℕ) (hj : j < s)
    (hx : k*(b+l)+u ≤ Dm s b l) (hb : Border s b l (k*(b+l)+u)) :
    SideV b l f k j u = SideV b l B k j u := by
  have h2 := mul_le_s (b+l) j s hj
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  rw [ha _ hx _ (show j*(b+l)+b+v ≤ Dm s b l by unfold Dm; omega) (Or.inl hb),
    ha _ hx _ (show j*(b+l)+b+v+1 ≤ Dm s b l by unfold Dm; omega) (Or.inl hb)]

lemma border_H (B f : ℕ → ℕ → Fin 3) (ha : Agree s b l B f) (i k u : ℕ) (hi : i < s)
    (hy : k*(b+l)+u ≤ Dm s b l) (hb : Border s b l (k*(b+l)+u)) :
    SideH b l f i k u = SideH b l B i k u := by
  have h2 := mul_le_s (b+l) i s hi
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  rw [ha _ (show i*(b+l)+b+v ≤ Dm s b l by unfold Dm; omega) _ hy (Or.inr (Or.inl hb)),
    ha _ (show i*(b+l)+b+v+1 ≤ Dm s b l by unfold Dm; omega) _ hy (Or.inr (Or.inl hb))]

lemma face_eq (B f : ℕ → ℕ → Fin 3) (hf : Legal s b l (Mesh b l) f) (ha : Agree s b l B f)
    (q : Hole s) : face b l f q = Face b l B (fun e => (pref (cg b l f e 0) l : ℤ)) q := by
  have h1 := q.1.isLt
  have h2 := q.2.isLt
  have z : 0*(b+l)+b = b := by simp
  have zD : b ≤ Dm s b l := by
    unfold Dm
    omega
  have last : ∀ k : ℕ, k+1 = s → (k+1)*(b+l)+0 ≤ Dm s b l ∧ Border s b l ((k+1)*(b+l)+0) := by
    intro k h
    rw [h]
    unfold Dm Border
    omega
  have first : ∀ k : ℕ, k = 0 → k*(b+l)+b ≤ Dm s b l ∧ Border s b l (k*(b+l)+b) := by
    intro k h
    rw [h, z]
    exact ⟨zD, Or.inl le_rfl⟩
  rw [face_sides]
  unfold Face
  congr 1
  congr 1
  congr 1
  · split
    · rename_i h
      have t : ¬ ((q.1, (⟨q.2.val-1, by omega⟩ : Fin s)), q).1.1
          ≠ ((q.1, (⟨q.2.val-1, by omega⟩ : Fin s)), q).2.1 := not_not.mpr rfl
      have := (side_facts b l hl B f hf ha ((q.1, ⟨q.2.val-1, by omega⟩), q)).2.2
      rw [side_y b l f _ t] at this
      exact this
    · exact border_H b l hl B f ha _ _ _ h1 (first _ (by omega)).1 (first _ (by omega)).2
  · split
    · rename_i h
      have t : (q, ((⟨q.1.val+1, h⟩ : Fin s), q.2)).1.1
          ≠ (q, ((⟨q.1.val+1, h⟩ : Fin s), q.2)).2.1 := by
        intro hh
        have := congrArg Fin.val hh
        simp at this
      have := (side_facts b l hl B f hf ha (q, (⟨q.1.val+1, h⟩, q.2))).2.1
      rw [side_x b l f _ t] at this
      exact this
    · exact border_V b l hl B f ha _ _ _ h2 (last _ (by omega)).1 (last _ (by omega)).2
  · split
    · rename_i h
      have t : ¬ (q, (q.1, (⟨q.2.val+1, h⟩ : Fin s))).1.1
          ≠ (q, (q.1, (⟨q.2.val+1, h⟩ : Fin s))).2.1 := not_not.mpr rfl
      have := (side_facts b l hl B f hf ha (q, (q.1, ⟨q.2.val+1, h⟩))).2.1
      rw [side_y b l f _ t] at this
      exact this
    · exact border_H b l hl B f ha _ _ _ h1 (last _ (by omega)).1 (last _ (by omega)).2
  · split
    · rename_i h
      have t : (((⟨q.1.val-1, by omega⟩ : Fin s), q.2), q).1.1
          ≠ (((⟨q.1.val-1, by omega⟩ : Fin s), q.2), q).2.1 := by
        intro hh
        have := congrArg Fin.val hh
        simp at this
        omega
      have := (side_facts b l hl B f hf ha ((⟨q.1.val-1, by omega⟩, q.2), q)).2.2
      rw [side_x b l f _ t] at this
      exact this
    · exact border_V b l hl B f ha _ _ _ h2 (first _ (by omega)).1 (first _ (by omega)).2

lemma face_six (f : ℕ → ℕ → Fin 3) (hf : Legal s b l (Mesh b l) f) (q : Hole s) :
    face b l f q % 6 = 0 := by
  have hi := q.1.isLt
  have hj := q.2.isLt
  have m1 := mul_le_s (b+l) _ s hi
  have m2 := mul_le_s (b+l) _ s hj
  have bnd : ∀ k : ℕ, Band b l (k*(b+l)+b) ∧ Band b l (k*(b+l)+b+l) := by
    intro k
    constructor
    · unfold Band
      rw [(dm (b+l) k b (by omega)).1]
    · unfold Band
      have : k*(b+l)+b+l = (k+1)*(b+l) + 0 := by ring
      rw [this, (dm (b+l) (k+1) 0 (by omega)).1]
      exact Nat.zero_le _
  have sideF : ∀ g : ℕ → Fin 3, (∀ v < l, g v ≠ g (v+1)) →
      (∑ v ∈ Finset.range l, stp (g v) (g (v+1))) % 2 = (l:ℤ) % 2 ∧
      ((g l).val : ℤ) % 3 = (((g 0).val : ℤ) + ∑ v ∈ Finset.range l, stp (g v) (g (v+1))) % 3 := by
    intro g hg
    refine ⟨?_, tele g l hg⟩
    rw [sum_stp]
    omega
  have H : ∀ y, y ≤ Dm s b l → Band b l y → ∀ v < l,
      f (q.1.val*(b+l)+b+v) y ≠ f (q.1.val*(b+l)+b+(v+1)) y := by
    intro y hy by' v hv
    exact legal_adj b l hl _ f hf (q.1.val*(b+l)+b+v, y) (q.1.val*(b+l)+b+(v+1), y)
      (Or.inl ⟨Or.inl rfl, rfl⟩) (by unfold Dm; dsimp only; omega) hy
      (by unfold Dm; dsimp only; omega) hy (Or.inr by') (Or.inr by')
  have V : ∀ x, x ≤ Dm s b l → Band b l x → ∀ v < l,
      f x (q.2.val*(b+l)+b+v) ≠ f x (q.2.val*(b+l)+b+(v+1)) := by
    intro x hx bx v hv
    exact legal_adj b l hl _ f hf (x, q.2.val*(b+l)+b+v) (x, q.2.val*(b+l)+b+(v+1))
      (Or.inr ⟨rfl, Or.inl rfl⟩) hx (by unfold Dm; dsimp only; omega) hx
      (by unfold Dm; dsimp only; omega) (Or.inl bx) (Or.inl bx)
  have h1 := sideF (fun v => f (q.1.val*(b+l)+b+v) (q.2.val*(b+l)+b))
    (H _ (by unfold Dm; omega) (bnd _).1)
  have h2 := sideF (fun v => f (q.1.val*(b+l)+b+l) (q.2.val*(b+l)+b+v))
    (V _ (by unfold Dm; omega) (bnd _).2)
  have h3 := sideF (fun v => f (q.1.val*(b+l)+b+v) (q.2.val*(b+l)+b+l))
    (H _ (by unfold Dm; omega) (bnd _).2)
  have h4 := sideF (fun v => f (q.1.val*(b+l)+b) (q.2.val*(b+l)+b+v))
    (V _ (by unfold Dm; omega) (bnd _).1)
  unfold face
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [add_zero, ← add_assoc] at h1 h2 h3 h4
  omega

lemma realize (B : ℕ → ℕ → Fin 3) (hB : Legal s b l (Fixd s b l) B) (t : Pr s → ℕ)
    (ht : ∀ e ∈ edg s, t e ∈ Vs b l B e) :
    ∃ f, Legal s b l (Mesh b l) f ∧ Agree s b l B f ∧
      ∀ q, face b l f q = Face b l B (fun e => (t e : ℤ)) q := by
  have ex : ∀ e : Pr s, ∃ g : ℕ → ℕ → Fin 3, e ∈ edg s → Prop3 b l g ∧
      (∀ u ≤ b, g u 0 = cg b l B e u 0) ∧ (∀ u ≤ b, g u l = cg b l B e u l) ∧
      pref (g 0) l = t e := by
    intro e
    by_cases he : e ∈ edg s
    · have hv := ht e he
      unfold Vs at hv
      rw [Finset.mem_filter] at hv
      have fx : ∀ v, (v = 0 ∨ v = l) → ∀ u < b, cg b l B e u v ≠ cg b l B e (u+1) v := by
        intro v hv u hu
        have c := pos_closed b l hl e u v (by omega) (by omega)
        have c' := pos_closed b l hl e (u+1) v hu (by omega)
        exact legal_adj b l hl _ B hB _ _
          (pos_adj b l hl e u v (u+1) v (Or.inl ⟨Or.inl rfl, rfl⟩))
          c.1 c.2.1 c'.1 c'.2.1 (c.2.2.2 hv) (c'.2.2.2 hv)
      obtain ⟨g, g1, g2, g3, g4⟩ := strip_suf b l (t e) (fun u => cg b l B e u 0)
        (fun u => cg b l B e u l) (fx 0 (Or.inl rfl)) (fx l (Or.inr rfl)) hv.2.2 hv.2.1
      exact ⟨g, fun _ => ⟨g1, g2, g3, g4⟩⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h he⟩
  choose G hG using ex
  obtain ⟨f, f1, f2, f3⟩ := glue b l hl B hB G (fun e he => (hG e he).1)
    (fun e he => (hG e he).2.1) (fun e he => (hG e he).2.2.1)
  refine ⟨f, f1, f2, fun q => ?_⟩
  rw [face_eq b l hl B f f1 f2]
  refine Face_congr b l B _ _ (fun e he => ?_) q
  have : pref (cg b l f e 0) l = pref (G e 0) l :=
    pref_congr _ _ _ (fun i hi => f3 e he 0 (Nat.zero_le _) i hi)
  rw [this, (hG e he).2.2.2]

lemma Vs_ap (B : ℕ → ℕ → Fin 3) (e : Pr s) (h : 0 < (Vs b l B e).card) :
    ∃ t0, ∀ t, t ∈ Vs b l B e ↔ ∃ k, k < (Vs b l B e).card ∧ t = t0 + 3 * k := by
  refine ap3 _ (Finset.card_pos.mp h) ?_ ?_
  · intro x hx y hy
    unfold Vs at hx hy
    rw [Finset.mem_filter] at hx hy
    have h1 := hx.2.1
    have h2 := hy.2.1
    omega
  · intro x hx y hy z h1 h2 h3
    unfold Vs at hx hy ⊢
    rw [Finset.mem_filter, Finset.mem_range] at hx hy ⊢
    refine ⟨by omega, ?_, ?_⟩
    · have := hx.2.1
      omega
    · intro j hj
      have a := hx.2.2 j hj
      have c := hy.2.2 j hj
      omega

lemma Vs_big (B : ℕ → ℕ → Fin 3) (e : Pr s) (hbl : b+2 ≤ l) :
    (l+1-b)/3 ≤ (Vs b l B e).card := by
  set A : ℕ → Fin 3 := fun i => cg b l B e i 0 with hA
  set C : ℕ → Fin 3 := fun i => cg b l B e i l with hC
  set d : ℕ → ℤ := fun j => (pref C j : ℤ) - pref A j with hd
  have p0 : ∀ X : ℕ → Fin 3, pref X 0 = 0 := fun X => by simp [pref]
  have d0 : d 0 = 0 := by simp [hd, p0]
  have ps : ∀ (X : ℕ → Fin 3) (j : ℕ), pref X j ≤ pref X (j+1) ∧ pref X (j+1) ≤ pref X j + 1 := by
    intro X j
    unfold pref
    rw [Finset.range_add_one, Finset.filter_insert]
    split
    · rw [Finset.card_insert_of_notMem (by simp)]
      omega
    · omega
  have lip : ∀ i k, d (i+k) - d i ≤ k ∧ d i - d (i+k) ≤ k := by
    intro i k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ps C (i+k)
      have h2 := ps A (i+k)
      simp only [hd, ← add_assoc] at ih ⊢
      push_cast
      omega
  have lip2 : ∀ i j, i ≤ b → j ≤ b → d j - d i ≤ b := by
    intro i j hi hj
    rcases le_total i j with h | h
    · have := (lip i (j-i)).1
      rw [Nat.add_sub_cancel' h] at this
      omega
    · have := (lip j (i-j)).2
      rw [Nat.add_sub_cancel' h] at this
      omega
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.range (b+1)) d ⟨0, by simp⟩
  rw [Finset.mem_range] at hm
  have hm0 : d m ≤ 0 := by
    have := hmin 0 (by simp)
    omega
  set lo : ℤ := -(d m) with hlo
  set r : ℤ := 2 * (((cg b l B e 0 l).val : ℤ) - ((cg b l B e 0 0).val : ℤ) + l) with hr
  set t1 : ℕ := (lo + (r - lo) % 3).toNat with ht1
  have ht1' : (t1 : ℤ) = lo + (r - lo) % 3 := by
    rw [ht1]
    omega
  have sub : (Finset.range ((l+1-b)/3)).image (fun k => t1 + 3*k) ⊆ Vs b l B e := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨k, hk, rfl⟩ := ht
    rw [Finset.mem_range] at hk
    have hk3 : 3*k + 3 ≤ l+1-b := by omega
    have cond : ∀ j ≤ b, 0 ≤ ((t1+3*k : ℕ) : ℤ) + d j ∧ ((t1+3*k : ℕ) : ℤ) + d j ≤ l := by
      intro j hj
      have a := hmin j (Finset.mem_range.mpr (by omega))
      have c := lip2 m j (by omega) hj
      push_cast
      omega
    unfold Vs
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_, ?_⟩
    · have := (cond 0 (Nat.zero_le _)).2
      rw [d0] at this
      omega
    · have := (cg b l B e 0 l).isLt
      push_cast
      omega
    · intro j hj
      have := cond j hj
      simp only [hd, hA, hC] at this
      omega
  have := Finset.card_le_card sub
  rwa [Finset.card_image_of_injective _ (fun x y h => by simpa using h), Finset.card_range] at this

omit hl

def prev (q : Hole s) : Hole s :=
  if 0 < q.1.val then (⟨q.1.val-1, lt_of_le_of_lt (Nat.sub_le _ _) q.1.isLt⟩, q.2)
  else (q.1, ⟨q.2.val-1, lt_of_le_of_lt (Nat.sub_le _ _) q.2.isLt⟩)

lemma prev_facts (q : Hole s) (h : ¬ (q.1.val = 0 ∧ q.2.val = 0)) :
    (prev q, q) ∈ edg s ∧ (prev q).1.val + (prev q).2.val + 1 = q.1.val + q.2.val := by
  unfold prev
  split
  · rw [mem_edg]
    refine ⟨Or.inl ⟨?_, rfl⟩, ?_⟩
    · show q.1.val - 1 + 1 = q.1.val
      omega
    · show q.1.val - 1 + q.2.val + 1 = q.1.val + q.2.val
      omega
  · rw [mem_edg]
    refine ⟨Or.inr ⟨?_, rfl⟩, ?_⟩
    · show q.2.val - 1 + 1 = q.2.val
      omega
    · show q.1.val + (q.2.val - 1) + 1 = q.1.val + q.2.val
      omega

lemma tree (hs : 0 < s) : ∃ T : Finset ↥(edg s), T.card = s*s-1 ∧
    Indep (fun e : ↥(edg s) => e.1.1) (fun e => e.1.2) T := by
  classical
  set T : Finset ↥(edg s) := Finset.univ.filter (fun e =>
    e.1.1 = prev e.1.2 ∧ ¬ (e.1.2.1.val = 0 ∧ e.1.2.2.val = 0)) with hT
  refine ⟨T, ?_, ?_⟩
  · set o : Hole s := (⟨0, hs⟩, ⟨0, hs⟩) with ho
    have iff0 : ∀ q : Hole s, q ≠ o ↔ ¬ (q.1.val = 0 ∧ q.2.val = 0) := by
      intro q
      rw [ho, Ne, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
    have : T.card = (Finset.univ.erase o).card := by
      refine Finset.card_bij (fun e _ => e.1.2) ?_ ?_ ?_
      · intro e he
        rw [hT, Finset.mem_filter] at he
        rw [Finset.mem_erase]
        exact ⟨(iff0 _).2 he.2.2, Finset.mem_univ _⟩
      · intro e1 h1 e2 h2 h
        rw [hT, Finset.mem_filter] at h1 h2
        apply Subtype.ext
        refine Prod.ext ?_ h
        rw [h1.2.1, h2.2.1, h]
      · intro q hq
        rw [Finset.mem_erase] at hq
        have hq' := (iff0 q).1 hq.1
        refine ⟨⟨(prev q, q), (prev_facts q hq').1⟩, ?_, rfl⟩
        rw [hT, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, rfl, hq'⟩
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
  · refine indep_of_leaf _ _ (fun e => edg_ne e.1 e.2) T (fun U hU hne => ?_)
    obtain ⟨e, he, hmax⟩ := Finset.exists_max_image U (fun e => e.1.2.1.val + e.1.2.2.val) hne
    refine ⟨e.1.2, ?_⟩
    rw [Finset.card_eq_one]
    refine ⟨e, ?_⟩
    ext e'
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he', h | h⟩
      · have t' := hU he'
        rw [hT, Finset.mem_filter] at t'
        have a := (prev_facts _ t'.2.2).2
        rw [← t'.2.1, h] at a
        have := hmax e' he'
        omega
      · have t := hU he
        have t' := hU he'
        rw [hT, Finset.mem_filter] at t t'
        apply Subtype.ext
        refine Prod.ext ?_ h
        rw [t.2.1, t'.2.1, h]
    · rintro rfl
      exact ⟨he, Or.inr rfl⟩

def Forest (T : Finset (Pr s)) : Prop := ∀ U ⊆ T, U.Nonempty →
    ∃ q : Hole s, (U.filter (fun e => e.1 = q ∨ e.2 = q)).card = 1

lemma forest_sum [DecidablePred (Forest (s := s))] (w : Pr s → ℕ) :
    ∑ T ∈ (edg s).powerset.filter Forest, ∏ e ∈ T, w e
      = poly (fun e : ↥(edg s) => e.1.1) (fun e => e.1.2) (fun e => w e.1) := by
  classical
  set emb : ↥(edg s) ↪ Pr s := Function.Embedding.subtype _ with hemb
  have cardf : ∀ (U : Finset ↥(edg s)) (q : Hole s),
      ((U.map emb).filter (fun e => e.1 = q ∨ e.2 = q)).card
        = (U.filter (fun e => e.1.1 = q ∨ e.1.2 = q)).card := by
    intro U q
    rw [Finset.filter_map, Finset.card_map]
    rfl
  have sub : ∀ (T : Finset ↥(edg s)), T.map emb ⊆ edg s := by
    intro T x hx
    rw [Finset.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  have iff1 : ∀ T : Finset ↥(edg s), Forest (T.map emb) ↔
      Indep (fun e : ↥(edg s) => e.1.1) (fun e => e.1.2) T := by
    intro T
    constructor
    · intro h
      refine indep_of_leaf _ _ (fun e => edg_ne e.1 e.2) T (fun U hU hne => ?_)
      obtain ⟨q, hq⟩ := h (U.map emb) (Finset.map_subset_map.2 hU) (hne.map)
      exact ⟨q, by rwa [cardf] at hq⟩
    · intro h U hU hne
      obtain ⟨U', hU', rfl⟩ := Finset.subset_map_iff.1 hU
      obtain ⟨q, hq⟩ := leaf_of_indep (fun e : ↥(edg s) => e.1.1) (fun e => e.1.2)
        (fun e => edg_ne e.1 e.2) T h U' hU' (Finset.map_nonempty.1 hne)
      exact ⟨q, by rwa [cardf]⟩
  unfold poly
  symm
  refine Finset.sum_bij (fun T _ => T.map emb) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_filter] at hT ⊢
    exact ⟨Finset.mem_powerset.2 (sub T), (iff1 T).2 hT.2⟩
  · intro T1 _ T2 _ h
    exact Finset.map_injective emb h
  · intro U hU
    rw [Finset.mem_filter, Finset.mem_powerset] at hU
    have : (U.subtype (fun e => e ∈ edg s)).map emb = U := Finset.subtype_map_of_mem hU.1
    refine ⟨U.subtype (fun e => e ∈ edg s), ?_, this⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_powerset.2 (Finset.subset_univ _), (iff1 _).1 ?_⟩
    rw [this]
    exact hU.2
  · intro T _
    rw [Finset.prod_map]
    rfl

open Classical in
lemma main (s b l : ℕ) (hs : 0 < s) (hl : 2 ≤ l) (B : ℕ → ℕ → Fin 3)
    (hB : Legal s b l (Fixd s b l) B) :
    ∃ S : Finset (Hole s → ℤ),
      (∀ w, w ∈ S ↔ ∃ f, Legal s b l (Mesh b l) f ∧ Agree s b l B f ∧
        ∀ q, face b l f q = 6 * w q) ∧
      S.card = (if ∀ e ∈ edg s, 0 < (Vs b l B e).card then
        ∑ T ∈ (edg s).powerset.filter Forest, ∏ e ∈ T, ((Vs b l B e).card - 1) else 0) ∧
      (b+2 ≤ l → ((l+1-b)/3)^(s*s-1) ≤ S.card) := by
  by_cases hpos : ∀ e ∈ edg s, 0 < (Vs b l B e).card
  swap
  · refine ⟨∅, fun w => ?_, ?_, fun hbl => ?_⟩
    · constructor
      · simp
      · rintro ⟨f, f1, f2, _⟩
        refine absurd (fun e (_ : e ∈ edg s) => ?_) hpos
        exact Finset.card_pos.2 ⟨_, (side_facts b l hl B f f1 f2 e).1⟩
    · rw [if_neg hpos, Finset.card_empty]
    · refine absurd (fun e (_ : e ∈ edg s) => ?_) hpos
      have := Vs_big b l hl B e hbl
      omega
  have ex : ∀ e : Pr s, ∃ t0, e ∈ edg s →
      ∀ t, t ∈ Vs b l B e ↔ ∃ k, k < (Vs b l B e).card ∧ t = t0 + 3 * k := by
    intro e
    by_cases he : e ∈ edg s
    · obtain ⟨t0, h⟩ := Vs_ap b l hl B e (hpos e he)
      exact ⟨t0, fun _ => h⟩
    · exact ⟨0, fun h => absurd h he⟩
  choose t0 ht0 using ex
  set a : ↥(edg s) → Hole s := fun e => e.1.1 with ha
  set c : ↥(edg s) → Hole s := fun e => e.1.2 with hc
  set cap : ↥(edg s) → ℕ := fun e => (Vs b l B e.1).card - 1 with hcap
  let flip : (↥(edg s) → ℤ) → ↥(edg s) → ℤ := fun k e =>
    if e.1.1.1 ≠ e.1.2.1 then k e else (cap e : ℤ) - k e
  let tk : (↥(edg s) → ℤ) → Pr s → ℤ := fun k e =>
    if h : e ∈ edg s then (t0 e : ℤ) + 3 * flip k ⟨e, h⟩ else 0
  have flipbox : ∀ k ∈ box cap, ∀ e, 0 ≤ flip k e ∧ flip k e ≤ cap e := by
    intro k hk e
    rw [mem_box] at hk
    have := hk e
    simp only [flip]
    split <;> omega
  have diff : ∀ k q, Face b l B (tk k) q = Face b l B (tk 0) q + 6 * bd a c k q := by
    intro k q
    have h := Face_diff b l B (tk k) (tk 0) q
    have : ∑ e ∈ edg s, (eps e * (tk k e - tk 0 e))
        * ((if e.1 = q then 1 else 0) - (if e.2 = q then 1 else 0))
        = 3 * bd a c k q := by
      unfold bd vec
      rw [Finset.mul_sum, ← Finset.sum_attach, Finset.univ_eq_attach]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      have : eps e.1 * (tk k e.1 - tk 0 e.1) = 3 * k e := by
        simp only [tk, dif_pos e.2, flip, Subtype.coe_eta, eps, Pi.zero_apply]
        split <;> ring
      rw [this, ha, hc]
      ring
    rw [this] at h
    omega
  have real : ∀ k ∈ box cap, ∃ f, Legal s b l (Mesh b l) f ∧ Agree s b l B f ∧
      ∀ q, face b l f q = Face b l B (tk k) q := by
    intro k hk
    have tk_nat : ∀ e ∈ edg s, ((tk k e).toNat : ℤ) = tk k e ∧ (tk k e).toNat ∈ Vs b l B e := by
      intro e he
      have fb := flipbox k hk ⟨e, he⟩
      have e1 : tk k e = (t0 e : ℤ) + 3 * flip k ⟨e, he⟩ := dif_pos he
      refine ⟨by omega, (ht0 e he _).2 ⟨(flip k ⟨e, he⟩).toNat, ?_, by omega⟩⟩
      have := hpos e he
      have : (cap ⟨e, he⟩ : ℤ) = ((Vs b l B e).card - 1 : ℕ) := rfl
      omega
    obtain ⟨f, f1, f2, f3⟩ := realize b l hl B hB (fun e => (tk k e).toNat)
      (fun e he => (tk_nat e he).2)
    refine ⟨f, f1, f2, fun q => ?_⟩
    rw [f3]
    exact Face_congr b l B _ _ (fun e he => (tk_nat e he).1) q
  set d : Hole s → ℤ := fun q => Face b l B (tk 0) q / 6 with hd
  have h6 : ∀ q, Face b l B (tk 0) q = 6 * d q := by
    intro q
    have z : (0 : ↥(edg s) → ℤ) ∈ box cap := by
      rw [mem_box]
      simp
    obtain ⟨f, f1, _, f3⟩ := real 0 z
    have := face_six b l hl f f1 q
    rw [f3] at this
    simp only [hd]
    omega
  set S : Finset (Hole s → ℤ) := (img a c cap).image (fun x => d + x) with hS
  have scard : S.card = (img a c cap).card :=
    Finset.card_image_of_injective _ (add_right_injective d)
  have memS : ∀ w, w ∈ S ↔ ∃ k ∈ box cap, d + bd a c k = w := by
    intro w
    simp only [hS, img, Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨_, ⟨k, hk, rfl⟩, rfl⟩
  refine ⟨S, fun w => ?_, ?_, fun hbl => ?_⟩
  · rw [memS]
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨f, f1, f2, f3⟩ := real k hk
      refine ⟨f, f1, f2, fun q => ?_⟩
      rw [f3, diff, h6, Pi.add_apply]
      ring
    · rintro ⟨f, f1, f2, f3⟩
      have jx : ∀ e : ↥(edg s), ∃ j, j < (Vs b l B e.1).card ∧
          pref (cg b l f e.1 0) l = t0 e.1 + 3 * j :=
        fun e => (ht0 e.1 e.2 _).1 (side_facts b l hl B f f1 f2 e.1).1
      choose j hj1 hj2 using jx
      let k : ↥(edg s) → ℤ := fun e =>
        if e.1.1.1 ≠ e.1.2.1 then (j e : ℤ) else (cap e : ℤ) - j e
      have hk : k ∈ box cap := by
        rw [mem_box]
        intro e
        have := hj1 e
        have : cap e = (Vs b l B e.1).card - 1 := rfl
        simp only [k]
        split <;> omega
      have fk : ∀ e, flip k e = j e := by
        intro e
        simp only [flip, k]
        split <;> ring
      refine ⟨k, hk, funext (fun q => ?_)⟩
      have h1 := f3 q
      rw [face_eq b l hl B f f1 f2] at h1
      have h2 : Face b l B (fun e => (pref (cg b l f e 0) l : ℤ)) q = Face b l B (tk k) q := by
        refine Face_congr b l B _ _ (fun e he => ?_) q
        simp only [tk, dif_pos he, fk]
        rw [hj2 ⟨e, he⟩]
        push_cast
        rfl
      rw [h2, diff, h6] at h1
      rw [Pi.add_apply]
      omega
  · rw [if_pos hpos, scard, card_img _ a c cap rfl,
      forest_sum (fun e => (Vs b l B e).card - 1)]
  · obtain ⟨T, T1, T2⟩ := tree hs
    have h1 := card_img_ge a c cap T T2
    rw [scard, ← T1, ← Finset.prod_const]
    refine le_trans (Finset.prod_le_prod' (fun e _ => ?_)) h1
    have := Vs_big b l hl B e.1 hbl
    have := hpos e.1 e.2
    simp only [hcap]
    omega

end Grid

end PEqualNP.Outside.L_lib_1904

theorem PEqualNP.Outside.L_lib_1904 :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ s b l : Nat, 0 < s → 0 < b → 2 ≤ l →
  let p := b+l
  let D := s*p+b
  let C := Nat → Nat → Fin 3
  let W := Nat → Fin 3
  let F := Fin s × Fin s
  let E := F × F
  let band := fun (x : Nat) => x % p ≤ b
  let border := fun (x : Nat) => x ≤ b ∨ s*p ≤ x
  let mesh := fun (x y : Nat) => band x ∨ band y
  let fixed := fun (x y : Nat) => border x ∨ border y ∨ (band x ∧ band y)
  let legal := fun (T : Nat → Nat → Prop) (f : C) => ∀ x ≤ D, ∀ y ≤ D, T x y →
    (x < D → T (x+1) y → f x y ≠ f (x+1) y) ∧ (y < D → T x (y+1) → f x y ≠ f x (y+1))
  let up := fun (a c : Fin 3) => (a.val+1)%3 = c.val
  let step := fun (a c : Fin 3) => if up a c then (1 : Int) else -1
  let pref := fun (A : W) (j : Nat) => ((Finset.range j).filter (fun i => up (A i) (A (i+1)))).card
  let ways := fun (A B : W) => ((Finset.range (l+1)).filter (fun (t : Nat) =>
    (((A 0).val : Int) + 2*(t : Int) - (l : Int)) % 3 = ((B 0).val : Int) ∧
    ∀ j ≤ b, 0 ≤ (t : Int) + (pref B j : Int) - (pref A j : Int) ∧
      (t : Int) + (pref B j : Int) - (pref A j : Int) ≤ (l : Int))).card
  let edges := Finset.univ.filter (fun e : E =>
    (e.1.1.val+1 = e.2.1.val ∧ e.1.2 = e.2.2) ∨
    (e.1.2.val+1 = e.2.2.val ∧ e.1.1 = e.2.1))
  let forest := fun (T : Finset E) => ∀ U ⊆ T, U.Nonempty →
    ∃ q : F, (U.filter (fun e => e.1 = q ∨ e.2 = q)).card = 1
  let face := fun (f : C) (q : F) =>
    let x := q.1.val*p+b
    let y := q.2.val*p+b
    ∑ i ∈ Finset.range l,
      (step (f (x+i) y) (f (x+i+1) y) + step (f (x+l) (y+i)) (f (x+l) (y+i+1)) -
       step (f (x+i) (y+l)) (f (x+i+1) (y+l)) - step (f x (y+i)) (f x (y+i+1)))
  ∀ B : C, legal fixed B →
    let m := fun (e : E) =>
      if e.1.1 ≠ e.2.1 then
        let x := e.2.1.val*p
        let y := e.1.2.val*p+b
        ways (fun j => B (x+j) y) (fun j => B (x+j) (y+l))
      else
        let x := e.1.1.val*p+b
        let y := e.2.2.val*p
        ways (fun j => B x (y+j)) (fun j => B (x+l) (y+j))
    ∃ S : Finset (F → Int),
      (∀ w, w ∈ S ↔ ∃ f : C, legal mesh f ∧
        (∀ x ≤ D, ∀ y ≤ D, fixed x y → f x y = B x y) ∧ ∀ q, face f q = 6*w q) ∧
      S.card = (if ∀ e ∈ edges, 0 < m e then
        ∑ T ∈ edges.powerset.filter forest, ∏ e ∈ T, (m e - 1) else 0) ∧
      (b+2 ≤ l → ((l+1-b)/3)^(s*s-1) ≤ S.card) := by
  intro s b l hs hb hl p D C W F E band border mesh fixed legal up step pref ways edges forest
    face B hB m
  have hstep : step = PEqualNP.Outside.L_lib_1904.stp := by
    funext a c
    unfold PEqualNP.Outside.L_lib_1904.stp
    show @ite Int (up a c) (Classical.propDecidable _) 1 (-1) = _
    by_cases h : PEqualNP.Outside.L_lib_1904.up a c
    · exact (@if_pos (up a c) (Classical.propDecidable _) h Int 1 (-1)).trans (if_pos h).symm
    · exact (@if_neg (up a c) (Classical.propDecidable _) h Int 1 (-1)).trans (if_neg h).symm
  have hpref : pref = PEqualNP.Outside.L_lib_1904.pref := by
    funext A j
    unfold PEqualNP.Outside.L_lib_1904.pref
    show Finset.card _ = Finset.card _
    congr 1
    ext i
    simp only [Finset.mem_filter]
    exact Iff.rfl
  have hedges : edges = PEqualNP.Outside.L_lib_1904.edg s := by
    ext e
    rw [PEqualNP.Outside.L_lib_1904.mem_edg]
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and]
  have hm : ∀ e, m e = (PEqualNP.Outside.L_lib_1904.Vs b l B e).card := by
    intro e
    by_cases h : e.1.1 ≠ e.2.1
    · simp only [m, if_pos h, ways, hpref]
      unfold PEqualNP.Outside.L_lib_1904.Vs PEqualNP.Outside.L_lib_1904.cg
        PEqualNP.Outside.L_lib_1904.pos
      simp only [if_pos h, add_zero, p]
      try (congr 1; ext t; simp only [Finset.mem_filter])
    · simp only [m, if_neg h, ways, hpref]
      unfold PEqualNP.Outside.L_lib_1904.Vs PEqualNP.Outside.L_lib_1904.cg
        PEqualNP.Outside.L_lib_1904.pos
      simp only [if_neg h, add_zero, p]
      try (congr 1; ext t; simp only [Finset.mem_filter])
  have hface : ∀ f q, face f q = PEqualNP.Outside.L_lib_1904.face b l f q := by
    intro f q
    simp only [face, hstep, p]
    rfl
  obtain ⟨S, h1, h2, h3⟩ := PEqualNP.Outside.L_lib_1904.main s b l hs hl B hB
  refine ⟨S, fun w => ?_, ?_, h3⟩
  · simp only [hface]
    exact h1 w
  · rw [h2]
    simp only [hm, hedges]
    refine if_congr Iff.rfl ?_ rfl
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext T
    simp only [Finset.mem_filter]
    refine and_congr Iff.rfl ⟨fun h U hU hne => ?_, fun h U hU hne => ?_⟩
    · obtain ⟨q, hq⟩ := h U hU hne
      exact ⟨q, by convert hq⟩
    · obtain ⟨q, hq⟩ := h U hU hne
      exact ⟨q, by convert hq⟩
