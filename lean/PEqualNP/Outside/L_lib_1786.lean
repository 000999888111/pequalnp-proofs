import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1786

open Finset

lemma z2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma z2add (a b : ZMod 2) : a + b = 0 ↔ a = b := by revert a b; decide

variable {n : ℕ}

def chk (σ : Equiv.Perm (Fin n)) (Q : Finset (Fin n)) (u : Fin n → ZMod 2) : ZMod 2 :=
  ∑ a ∈ Q, (u a + u (σ.symm a))

def wt (u : Fin n → ZMod 2) : ℕ := (univ.filter (fun i => u i = 1)).card

def Good {h : ℕ} (σ : Equiv.Perm (Fin n)) (P : Fin h → Finset (Fin n)) : Prop :=
  ∀ u : Fin n → ZMod 2, (∀ j, chk σ (P j) u = 0) → 2 * wt u < n → u = 0

lemma invariant (σ : Equiv.Perm (Fin n)) (htr : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y)
    (p : Fin n → Prop) (hp : ∀ i, p i → p (σ i)) (x : Fin n) (hx : p x) (y : Fin n) : p y := by
  obtain ⟨j, hj⟩ := htr x y
  have : ∀ k, p ((σ^[k]) x) := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hp _ ih
  exact hj ▸ this j

def chi (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

lemma chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by revert a b; decide

lemma chi_sum {ι : Type} [Fintype ι] (u : ι → ZMod 2) :
    ∑ i, chi (u i) = (Fintype.card ι : ℤ) - 2 * ((univ.filter (fun i => u i = 1)).card : ℤ) := by
  have : ∀ i, chi (u i) = 1 - 2 * (if u i = 1 then (1:ℤ) else 0) := by
    intro i
    rcases z2 (u i) with h | h <;> rw [h] <;> decide
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp

lemma dualcard (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [Finite V] :
    Nat.card (Module.Dual (ZMod 2) V) = Nat.card V :=
  (Nat.card_congr (Module.finBasis (ZMod 2) V).toDualEquiv.toEquiv).symm

lemma lower {h : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (htr : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y)
    (P : Fin h → Finset (Fin n)) (hg : Good σ P) :
    ∃ d e : ℕ, d + e + 1 = n ∧ e ≤ h ∧ 2^d ∣ n ∧ e ≤ ∑ j, (P j).card ∧
      (1 ≤ d → 2 * e + 2^d ≤ (∑ j, (P j).card) + n) := by
  classical
  let M : Matrix (Fin h) (Fin n) (ZMod 2) := fun j i =>
    (if i ∈ P j then 1 else 0) + (if σ i ∈ P j then 1 else 0)
  have hM : ∀ u j, M.mulVecLin u j = chk σ (P j) u := by
    intro u j
    have h2 : ∑ i, (if σ i ∈ P j then (1:ZMod 2) else 0) * u i = ∑ a ∈ P j, u (σ.symm a) := by
      rw [← Equiv.sum_comp σ.symm]
      simp [ite_mul]
    have h1 : ∑ i, (if i ∈ P j then (1:ZMod 2) else 0) * u i = ∑ a ∈ P j, u a := by
      simp [ite_mul]
    show ∑ i, ((if i ∈ P j then (1:ZMod 2) else 0) + (if σ i ∈ P j then 1 else 0)) * u i = _
    unfold chk
    simp only [add_mul, Finset.sum_add_distrib]
    rw [h1, h2]
  let K : Submodule (ZMod 2) (Fin n → ZMod 2) := LinearMap.ker M.mulVecLin
  have hK : ∀ u, u ∈ K ↔ ∀ j, chk σ (P j) u = 0 := by
    intro u
    simp only [K, LinearMap.mem_ker, funext_iff, hM, Pi.zero_apply]
  let i0 : Fin n := ⟨0, by omega⟩
  have hone : (fun _ => 1 : Fin n → ZMod 2) ∈ K := by
    rw [hK]
    intro j
    exact Finset.sum_eq_zero (fun a _ => show (1:ZMod 2) + 1 = 0 by decide)
  let ev : K →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj i0).comp K.subtype
  let K0 : Submodule (ZMod 2) K := LinearMap.ker ev
  have hevs : LinearMap.range ev = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro a
    refine ⟨a • ⟨_, hone⟩, ?_⟩
    simp [ev]
  set e := M.rank with he
  set d := Module.finrank (ZMod 2) K0 with hd
  have hde : d + e + 1 = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker ev
    rw [hevs, finrank_top, Module.finrank_self] at h2
    rw [Module.finrank_fin_fun] at h1
    have h3 : e = Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) := rfl
    have h4 : Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) := rfl
    have h5 : d = Module.finrank (ZMod 2) (LinearMap.ker ev) := rfl
    omega
  have heh : e ≤ h := by
    have := M.rank_le_card_height
    simpa using this
  let t : Fin n → Module.Dual (ZMod 2) K0 := fun i =>
    (LinearMap.proj i).comp (K.subtype.comp K0.subtype)
  have ht : ∀ i (u : K0), t i u = (u.1.1 : Fin n → ZMod 2) i := fun i u => rfl
  haveI : Finite K0 := inferInstance
  haveI : Fintype K0 := Fintype.ofFinite _
  have hcard : Fintype.card K0 = 2^d := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hbal : ∀ u : K0, u ≠ 0 → ∑ i, chi ((u.1.1 : Fin n → ZMod 2) i) = 0 := by
    intro u hu
    set w : Fin n → ZMod 2 := u.1.1 with hw
    have hw0 : w i0 = 0 := u.2
    have hwK : ∀ j, chk σ (P j) w = 0 := (hK w).1 u.1.2
    have hwne : w ≠ 0 := by
      intro hc
      apply hu
      apply Subtype.ext
      apply Subtype.ext
      exact hc
    have h1 : ¬ 2 * wt w < n := fun hlt => hwne (hg w hwK hlt)
    let w' : Fin n → ZMod 2 := fun i => w i + 1
    have hw'K : ∀ j, chk σ (P j) w' = 0 := by
      intro j
      rw [← hwK j]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have : ∀ x y : ZMod 2, (x + 1) + (y + 1) = x + y := by decide
      exact this _ _
    have h2 : ¬ 2 * wt w' < n := by
      intro hlt
      have := congrFun (hg w' hw'K hlt) i0
      simp [w', hw0] at this
    have h3 : wt w + wt w' = n := by
      have : univ.filter (fun i => w' i = 1) = univ.filter (fun i => ¬ w i = 1) := by
        apply Finset.filter_congr
        intro i _
        have : ∀ x : ZMod 2, x + 1 = 1 ↔ ¬ x = 1 := by decide
        exact this _
      unfold wt
      rw [this, Finset.card_filter_add_card_filter_not]
      simp
    rw [chi_sum, Fintype.card_fin]
    unfold wt at h1 h2 h3
    omega
  have hfib : ∀ v : Module.Dual (ZMod 2) K0,
      (2^d : ℤ) * ((univ.filter (fun i => t i = v)).card : ℤ) = n := by
    intro v
    have h1 : ∀ i, ∑ u : K0, chi (t i u + v u) = if t i = v then (2^d : ℤ) else 0 := by
      intro i
      split_ifs with hiv
      · have : ∀ u : K0, chi (t i u + v u) = 1 := by
          intro u
          rw [hiv, (z2add _ _).2 rfl]
          rfl
        simp [this, hcard]
      · have : ∃ u0 : K0, t i u0 + v u0 = 1 := by
          by_contra hc
          apply hiv
          apply LinearMap.ext
          intro u
          rcases z2 (t i u + v u) with h0 | h0
          · exact (z2add _ _).1 h0
          · exact absurd ⟨u, h0⟩ hc
        obtain ⟨u0, hu0⟩ := this
        have h2 : ∑ u : K0, chi (t i (u + u0) + v (u + u0)) = ∑ u : K0, chi (t i u + v u) :=
          Equiv.sum_comp (Equiv.addRight u0) (fun u => chi (t i u + v u))
        have h3 : ∀ u : K0, chi (t i (u + u0) + v (u + u0)) = - chi (t i u + v u) := by
          intro u
          rw [map_add, map_add, add_add_add_comm, chi_add, hu0]
          simp [chi]
        simp only [h3, Finset.sum_neg_distrib] at h2
        omega
    have h2 : ∑ u : K0, ∑ i, chi (t i u + v u) = (n:ℤ) := by
      rw [Finset.sum_eq_single (0 : K0)]
      · have : ∀ i, chi (t i 0 + v 0) = 1 := by
          intro i
          rw [map_zero, map_zero]
          rfl
        simp [chi]
      · intro u _ hu
        simp only [chi_add, ← Finset.sum_mul]
        have : ∑ i, chi (t i u) = 0 := hbal u hu
        rw [this, zero_mul]
      · simp
    rw [Finset.sum_comm] at h2
    simp only [h1] at h2
    rw [← h2, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  have hdvd : 2^d ∣ n := by
    have := hfib 0
    have h2 : ((2^d : ℕ) : ℤ) ∣ (n:ℤ) := ⟨_, by push_cast; exact this.symm⟩
    exact_mod_cast h2
  let q : Fin h → (Fin n → ZMod 2) := fun j => M.row j
  obtain ⟨b, hbs, hbspan, hbli⟩ := exists_linearIndependent (ZMod 2) (Set.range q)
  have hbfin : b.Finite := (Set.finite_range q).subset hbs
  haveI : Fintype b := hbfin.fintype
  have hbcard : Fintype.card b = e := by
    have h1 := finrank_span_eq_card hbli
    rw [Subtype.range_coe, hbspan] at h1
    rw [← h1, he, M.rank_eq_finrank_span_row]
  have hch : ∀ w : b, ∃ j, q j = w.1 := fun w => hbs w.2
  choose J hJ using hch
  have hJinj : Function.Injective J := by
    intro a c hac
    apply Subtype.ext
    rw [← hJ a, ← hJ c, hac]
  have hsum : ∑ w : b, (P (J w)).card ≤ ∑ j, (P j).card := by
    rw [← Finset.sum_image (f := fun j => (P j).card) (g := J) (s := univ)
      (fun a _ c _ hac => hJinj hac)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hpos : ∀ w : b, 1 ≤ (P (J w)).card := by
    intro w
    rw [Nat.one_le_iff_ne_zero]
    intro hc
    rw [Finset.card_eq_zero] at hc
    apply hbli.ne_zero w
    rw [← hJ w]
    funext i
    simp [q, M, Matrix.row, hc]
  have hle : e ≤ ∑ j, (P j).card := by
    refine le_trans ?_ hsum
    have := Finset.sum_le_sum (s := (univ : Finset b)) (fun w _ => hpos w)
    simpa [hbcard] using this
  refine ⟨d, e, hde, heh, hdvd, hle, fun hd1 => ?_⟩
  let Z := univ.filter (fun a => t a = t (σ.symm a))
  let C := univ.filter (fun i => ¬ t (σ i) = t i)
  have hsurj : ∀ v, ∃ i, t i = v := by
    intro v
    by_contra hc
    have : univ.filter (fun i => t i = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ hi
      exact hc ⟨i, hi⟩
    have h1 := hfib v
    rw [this] at h1
    simp at h1
    omega
  have hC : 2^d ≤ C.card := by
    have hdual : Nat.card (Module.Dual (ZMod 2) K0) = 2^d := by
      refine (dualcard K0).trans ?_
      rw [Nat.card_eq_fintype_card, hcard]
    haveI : Finite (Module.Dual (ZMod 2) K0) := Module.finite_of_finite (ZMod 2)
    haveI : Fintype (Module.Dual (ZMod 2) K0) := Fintype.ofFinite _
    have hsub : (univ : Finset (Module.Dual (ZMod 2) K0)) ⊆ C.image t := by
      intro v _
      rw [Finset.mem_image]
      by_contra hc
      have hinv : ∀ i, t i = v → t (σ i) = v := by
        intro i hi
        by_contra hne
        apply hc
        refine ⟨i, ?_, hi⟩
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hi]
        exact hne
      obtain ⟨x, hx⟩ := hsurj v
      have hall := invariant σ htr (fun i => t i = v) hinv x hx
      have h2 : 1 < Fintype.card (Module.Dual (ZMod 2) K0) := by
        rw [← Nat.card_eq_fintype_card, hdual]
        exact Nat.one_lt_two_pow (by omega)
      obtain ⟨v', hv'⟩ := Fintype.exists_ne_of_one_lt_card h2 v
      obtain ⟨y, hy⟩ := hsurj v'
      exact hv' (hy.symm.trans (hall y))
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rwa [Finset.card_univ, ← Nat.card_eq_fintype_card, hdual] at h1
  have hZC : Z.card + C.card = n := by
    have h1 : Z.card = (univ.filter (fun i => t (σ i) = t i)).card := by
      apply Finset.card_equiv σ.symm
      intro a
      simp [Z]
    rw [h1]
    simp only [C]
    rw [Finset.card_filter_add_card_filter_not]
    simp
  let S1 := univ.filter (fun w : b => (P (J w)).card = 1)
  have hS1 : S1.card ≤ Z.card := by
    have hex : ∀ w ∈ S1, ∃ a, P (J w) = {a} := by
      intro w hw
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact Finset.card_eq_one.1 hw
    let f : b → Fin n := fun w => if hw : ∃ a, P (J w) = {a} then hw.choose else i0
    have hf : ∀ w ∈ S1, P (J w) = {f w} := by
      intro w hw
      simp only [f, dif_pos (hex w hw)]
      exact (hex w hw).choose_spec
    apply Finset.card_le_card_of_injOn f
    · intro w hw
      have hw' : w ∈ S1 := hw
      simp only [Z, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      apply LinearMap.ext
      intro u
      have h1 : chk σ (P (J w)) (u.1.1 : Fin n → ZMod 2) = 0 := (hK _).1 u.1.2 _
      rw [hf w hw'] at h1
      unfold chk at h1
      rw [Finset.sum_singleton] at h1
      rw [ht, ht]
      exact (z2add _ _).1 h1
    · intro a ha c hc hac
      have h1 : P (J a) = P (J c) := by rw [hf a ha, hf c hc, hac]
      apply Subtype.ext
      rw [← hJ a, ← hJ c]
      funext i
      simp only [q, Matrix.row, M, h1]
  have h2 : 2 * e ≤ (∑ w : b, (P (J w)).card) + S1.card := by
    have h3 : ∀ w : b, 2 ≤ (P (J w)).card + (if (P (J w)).card = 1 then 1 else 0) := by
      intro w
      have := hpos w
      split_ifs <;> omega
    have h4 := Finset.sum_le_sum (s := (univ : Finset b)) (fun w _ => h3 w)
    rw [Finset.sum_add_distrib, Finset.sum_boole] at h4
    simp only [Finset.sum_const, Finset.card_univ, hbcard, smul_eq_mul, Nat.cast_id] at h4
    simp only [S1]
    omega
  omega

def gb (b k : ℕ) : ZMod 2 := (((k + 2^b) / 2^(b+1) : ℕ) : ZMod 2)

lemma gb_bits (b k : ℕ) : gb b k = ((k / 2^b : ℕ) : ZMod 2) + ((k / 2^(b+1) : ℕ) : ZMod 2) := by
  have h1 : (k + 2^b) / 2^(b+1) = (k / 2^b + 1) / 2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.add_div_right _ (by positivity)]
  have h2 : k / 2^(b+1) = (k / 2^b) / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  unfold gb
  rw [h1, h2]
  generalize k / 2^b = x
  have h3 : (x + 1) / 2 = x % 2 + x / 2 := by omega
  rw [h3, Nat.cast_add, ZMod.natCast_mod]

lemma gb_testBit (b k : ℕ) :
    gb b k = (if k.testBit b then 1 else 0) + (if k.testBit (b+1) then 1 else 0) := by
  have : ∀ i, ((k / 2^i : ℕ) : ZMod 2) = if k.testBit i then 1 else 0 := by
    intro i
    rw [← ZMod.natCast_mod, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (k / 2^i) with h | h <;> simp [h]
  rw [gb_bits, this, this]

lemma gb_flip (b k c : ℕ) (hc : c < b + 1 ∨ True) :
    gb c (k ^^^ (2^(b+1) - 1)) = gb c k + (if c = b then 1 else 0) := by
  rw [gb_testBit, gb_testBit]
  simp only [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  have key : ∀ x y : Bool, ∀ p q : Bool,
      ((if (x ^^ p) then (1:ZMod 2) else 0) + (if (y ^^ q) then 1 else 0))
        = ((if x then 1 else 0) + (if y then 1 else 0)) + (if (p ^^ q) then 1 else 0) := by decide
  rw [key]
  congr 1
  by_cases h1 : c = b
  · subst h1
    simp
  · by_cases h2 : c < b
    · have h3 : c < b + 1 := by omega
      have h4 : c + 1 < b + 1 := by omega
      simp [h1, h3, h4]
    · have h3 : ¬ c < b + 1 := by omega
      have h4 : ¬ c + 1 < b + 1 := by omega
      simp [h1, h3]
      omega

lemma gb_step (b v t : ℕ) (k : ℕ) (hk : k + 1 = 2^v * (2*t+1)) :
    gb b (k+1) = gb b k + (if b = v then 1 else 0) := by
  have hiff : 2^(b+1) ∣ k + 2^b + 1 ↔ b = v := by
    have e1 : k + 2^b + 1 = 2^v * (2*t+1) + 2^b := by omega
    rw [e1]
    have hodd : ¬ 2^(v+1) ∣ 2^v * (2*t+1) := by
      rw [pow_succ, Nat.mul_dvd_mul_iff_left (by positivity)]
      omega
    constructor
    · intro hd
      rcases lt_trichotomy b v with h | h | h
      · exfalso
        have h1 : 2^(b+1) ∣ 2^v * (2*t+1) := Dvd.dvd.mul_right (pow_dvd_pow 2 h) _
        have h2 := (Nat.dvd_add_right h1).1 hd
        rw [Nat.pow_dvd_pow_iff_le_right (by norm_num)] at h2
        omega
      · exact h
      · exfalso
        have h1 : 2^(v+1) ∣ 2^b := pow_dvd_pow 2 h
        have h2 : 2^(v+1) ∣ 2^v * (2*t+1) + 2^b :=
          dvd_trans (pow_dvd_pow 2 (by omega)) hd
        exact hodd ((Nat.dvd_add_left h1).1 h2)
    · intro h
      subst h
      refine ⟨t+1, ?_⟩
      rw [pow_succ]
      ring
  have e2 : k + 1 + 2^b = (k + 2^b) + 1 := by omega
  unfold gb
  rw [e2, Nat.succ_div, Nat.cast_add]
  congr 1
  simp only [hiff]
  split_ifs <;> simp

lemma place {h : ℕ} {ι : Type} [Fintype ι] (f : ι → Finset (Fin n)) (hc : Fintype.card ι ≤ h)
    (h2 : ∀ i, (f i).card ≤ 2) :
    ∃ P : Fin h → Finset (Fin n), (∑ j, (P j).card) = (∑ i, (f i).card) ∧
      (∀ j, (P j).card ≤ 2) ∧ ∀ i, ∃ j, P j = f i := by
  classical
  have : Nonempty (ι ↪ Fin h) := Function.Embedding.nonempty_of_card_le (by simpa using hc)
  obtain ⟨g⟩ := this
  let P : Fin h → Finset (Fin n) := Function.extend g f (fun _ => ∅)
  have hP : ∀ i, P (g i) = f i := fun i => g.injective.extend_apply _ _ i
  have hP0 : ∀ j, (¬ ∃ i, g i = j) → P j = ∅ := fun j hj => Function.extend_apply' _ _ _ hj
  refine ⟨P, ?_, ?_, fun i => ⟨g i, hP i⟩⟩
  · rw [← Finset.sum_subset (Finset.subset_univ (univ.image g))]
    · rw [Finset.sum_image (fun a _ c _ hac => g.injective hac)]
      exact Finset.sum_congr rfl (fun i _ => by rw [hP])
    · intro j _ hj
      rw [hP0 j, Finset.card_empty]
      rintro ⟨i, hi⟩
      exact hj (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
  · intro j
    by_cases hj : ∃ i, g i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hP]
      exact h2 i
    · rw [hP0 j hj]
      simp

lemma coords (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (htr : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) :
    ∃ x : ℕ → Fin n, (∀ p, σ.symm (x (p+1)) = x p) ∧ (∀ a, ∃ p < n, x p = a) ∧
      (∀ p < n, ∀ q < n, x p = x q → p = q) := by
  let x0 : Fin n := ⟨0, by omega⟩
  let T := Function.minimalPeriod σ x0
  have hper : x0 ∈ Function.periodicPts σ :=
    σ.injective.mem_periodicPts x0
  have hT : 0 < T := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hinj : ∀ p < T, ∀ q < T, (σ^[p]) x0 = (σ^[q]) x0 → p = q := by
    intro p hp q hq hpq
    exact Function.iterate_injOn_Iio_minimalPeriod (f := σ) (x := x0) hp hq hpq
  have hsur : ∀ a, ∃ p < T, (σ^[p]) x0 = a := by
    intro a
    obtain ⟨j, hj⟩ := htr x0 a
    refine ⟨j % T, Nat.mod_lt _ hT, ?_⟩
    rw [← hj]
    exact Function.iterate_mod_minimalPeriod_eq
  have hTn : T = n := by
    have h1 : Function.Injective (fun p : Fin T => (σ^[p.1]) x0) := by
      intro p q hpq
      exact Fin.ext (hinj p.1 p.2 q.1 q.2 hpq)
    have h2 : Function.Surjective (fun p : Fin T => (σ^[p.1]) x0) := by
      intro a
      obtain ⟨p, hp, he⟩ := hsur a
      exact ⟨⟨p, hp⟩, he⟩
    have h3 := Fintype.card_le_of_injective _ h1
    have h4 := Fintype.card_le_of_surjective _ h2
    simp only [Fintype.card_fin] at h3 h4
    omega
  refine ⟨fun p => (σ^[p]) x0, ?_, ?_, ?_⟩
  · intro p
    simp only [Function.iterate_succ_apply', Equiv.symm_apply_apply]
  · intro a
    obtain ⟨p, hp, he⟩ := hsur a
    exact ⟨p, lt_of_lt_of_eq hp hTn, he⟩
  · intro p hp q hq
    exact hinj p (lt_of_lt_of_eq hp hTn.symm) q (lt_of_lt_of_eq hq hTn.symm)

lemma upperOdd {h budget : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (htr : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (hh : n - 1 ≤ h) (hb : n - 1 ≤ budget) :
    ∃ P : Fin h → Finset (Fin n), (∑ j, (P j).card) ≤ budget ∧ (∀ j, (P j).card ≤ 2) ∧
      Good σ P := by
  obtain ⟨x, hstep, hsur, hinj⟩ := coords σ hn htr
  obtain ⟨P, hs, h2, hmem⟩ := place (h := h) (fun i : Fin (n-1) => ({x (i.1+1)} : Finset (Fin n)))
    (by simpa using hh) (fun i => by simp)
  refine ⟨P, ?_, h2, ?_⟩
  · rw [hs]
    simpa using hb
  · intro u hu hwt
    have hc : ∀ p < n, u (x p) = u (x 0) := by
      intro p
      induction p with
      | zero => intro _; rfl
      | succ p ih =>
        intro hp
        obtain ⟨j, hj⟩ := hmem ⟨p, by omega⟩
        have h1 := hu j
        rw [hj] at h1
        unfold chk at h1
        rw [Finset.sum_singleton, hstep, z2add] at h1
        rw [h1]
        exact ih (by omega)
    have hall : ∀ a, u a = u (x 0) := by
      intro a
      obtain ⟨p, hp, rfl⟩ := hsur a
      exact hc p hp
    rcases z2 (u (x 0)) with h0 | h0
    · funext a
      rw [hall a, h0]
      rfl
    · exfalso
      have : wt u = n := by
        unfold wt
        rw [Finset.filter_true_of_mem (fun a _ => by rw [hall a, h0])]
        simp
      omega

lemma upperEven {h budget r : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (htr : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (hdvd : 2^r ∣ n) (hh : n - 1 - r ≤ h)
    (hb : n + 2^r ≤ budget + 2*r + 2) (hr : 1 ≤ r) :
    ∃ P : Fin h → Finset (Fin n), (∑ j, (P j).card) ≤ budget ∧ (∀ j, (P j).card ≤ 2) ∧
      Good σ P := by
  classical
  obtain ⟨x, hstep, hsur, hinj⟩ := coords σ hn htr
  obtain ⟨m, hm⟩ := hdvd
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero] at hm
      omega
    · exact h0
  have hnm : n = m * 2^r := by rw [hm, mul_comm]
  have hlt : ∀ k s, k < 2^r → s < m → m * k + s < n := by
    intro k s hk hs
    have : m * (k+1) ≤ m * 2^r := Nat.mul_le_mul_left m hk
    rw [mul_add, mul_one] at this
    omega
  let v : ℕ → ℕ := fun k => k.factorization 2
  let S := (range n).filter (fun p => ¬ m ∣ p)
  let R := (range r).image (fun b => 2^b)
  let T := Ico 1 (2^r) \ R
  have hS : S.card + 2^r = n := by
    have h1 : (range n).filter (fun p => m ∣ p) = (range (2^r)).image (fun k => m * k) := by
      ext p
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hp, k, rfl⟩
        rw [hnm] at hp
        exact ⟨k, Nat.lt_of_mul_lt_mul_left hp, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨by simpa using hlt k 0 hk hm0, dvd_mul_right _ _⟩
    have h2 : ((range n).filter (fun p => m ∣ p)).card = 2^r := by
      rw [h1, card_image_of_injective _ (fun a c hac => Nat.eq_of_mul_eq_mul_left hm0 hac),
        card_range]
    have h3 := Finset.card_filter_add_card_filter_not (s := range n) (fun p => m ∣ p)
    rw [h2, card_range] at h3
    simp only [S]
    omega
  have hT : T.card + r + 1 = 2^r := by
    have hRsub : R ⊆ Ico 1 (2^r) := by
      intro k hk
      simp only [R, mem_image, mem_range] at hk
      obtain ⟨b, hb', rfl⟩ := hk
      rw [mem_Ico]
      exact ⟨Nat.one_le_two_pow, Nat.pow_lt_pow_right (by norm_num) hb'⟩
    have hRc : R.card = r := by
      rw [card_image_of_injective _ (Nat.pow_right_injective (le_refl 2)), card_range]
    have h1 := card_sdiff_add_card_eq_card hRsub
    rw [hRc, Nat.card_Ico] at h1
    have : 1 ≤ 2^r := Nat.one_le_two_pow
    simp only [T]
    omega
  let f : S ⊕ T → Finset (Fin n) := Sum.elim (fun p => {x p.1})
    (fun k => {x (m * k.1), x (m * 2^(v k.1))})
  have hf2 : ∀ i, (f i).card ≤ 2 := by
    rintro (p | k)
    · simp [f]
    · exact card_le_two
  have hcard : Fintype.card (S ⊕ T) ≤ h := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    omega
  obtain ⟨P, hs, h2, hmem⟩ := place (h := h) f hcard hf2
  refine ⟨P, ?_, h2, ?_⟩
  · rw [hs, Fintype.sum_sum_type]
    have h1 : ∑ p : S, (f (Sum.inl p)).card = S.card := by
      simp [f]
    have h3 : ∑ k : T, (f (Sum.inr k)).card ≤ T.card * 2 := by
      have := Finset.sum_le_card_nsmul (univ : Finset T) (fun k => (f (Sum.inr k)).card) 2
        (fun k _ => hf2 _)
      simpa using this
    omega
  · intro u hu hwt
    let V : ℕ → ZMod 2 := fun p => u (x p) + u (σ.symm (x p))
    have hVstep : ∀ p, V (p+1) = u (x (p+1)) + u (x p) := by
      intro p
      simp only [V, hstep]
    have hSV : ∀ p < n, ¬ m ∣ p → V p = 0 := by
      intro p hp hnd
      have hpS : p ∈ S := by simp [S, hp, hnd]
      obtain ⟨j, hj⟩ := hmem (Sum.inl ⟨p, hpS⟩)
      have h1 := hu j
      rw [hj] at h1
      simpa [chk, f, V] using h1
    have hblock : ∀ k < 2^r, ∀ s < m, u (x (m*k+s)) = u (x (m*k)) := by
      intro k hk s
      induction s with
      | zero => intro _; rfl
      | succ s ih =>
        intro hs'
        have h1 : V (m*k+s+1) = 0 := by
          apply hSV
          · exact hlt k (s+1) hk hs'
          · intro hc
            rw [add_assoc, Nat.dvd_add_right (dvd_mul_right m k)] at hc
            have := Nat.le_of_dvd (by omega) hc
            omega
        rw [hVstep, z2add] at h1
        rw [← add_assoc, h1]
        exact ih (by omega)
    have hTV : ∀ k, 1 ≤ k → k < 2^r → V (m*k) = V (m * 2^(v k)) := by
      intro k hk1 hk
      by_cases hR : k ∈ R
      · simp only [R, mem_image, mem_range] at hR
        obtain ⟨b, _, rfl⟩ := hR
        simp [v, Nat.prime_two.factorization_pow]
      · have hkT : k ∈ T := by simp [T, hR, hk1, hk]
        obtain ⟨j, hj⟩ := hmem (Sum.inr ⟨k, hkT⟩)
        have h1 := hu j
        rw [hj] at h1
        by_cases heq : x (m*k) = x (m * 2^(v k))
        · simp only [V, heq]
        · simp only [chk, f, Sum.elim_inr] at h1
          rw [sum_pair heq, z2add] at h1
          exact h1
    let A : ℕ → ZMod 2 := fun b => V (m * 2^b)
    have hf : ∀ k < 2^r, u (x (m*k)) = u (x 0) + ∑ b ∈ range r, A b * gb b k := by
      intro k
      induction k with
      | zero =>
        intro _
        have : ∀ b, gb b 0 = 0 := by
          intro b
          rw [gb_testBit]
          simp
        simp [this]
      | succ k ih =>
        intro hk
        obtain ⟨w, o, ho, hwo⟩ := Nat.exists_eq_two_pow_mul_odd (n := k+1) (by omega)
        obtain ⟨t, ht⟩ := ho
        rw [ht] at hwo
        have hvw : v (k+1) = w := by
          simp only [v]
          have n2 : ¬ 2 ∣ 2*t+1 := by omega
          have n3 : 2*t+1 ≠ 0 := by omega
          rw [hwo, Nat.factorization_mul (pow_ne_zero _ two_ne_zero) n3]
          simp [Nat.prime_two.factorization_pow, Nat.factorization_eq_zero_of_not_dvd n2]
        have hwr : w < r := by
          have h1 : 2^w ≤ k+1 := by
            rw [hwo]
            exact Nat.le_mul_of_pos_right _ (by omega)
          exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (lt_of_le_of_lt h1 hk)
        have h1 := hTV (k+1) (by omega) hk
        rw [hvw] at h1
        have hmk : m * (k+1) = (m*k + (m-1)) + 1 := by
          rw [mul_add, mul_one]
          omega
        have h2 : V (m * (k+1)) = u (x (m*(k+1))) + u (x (m*k)) := by
          rw [hmk, hVstep, hblock k (by omega) (m-1) (by omega)]
        have h3 : u (x (m*(k+1))) = u (x (m*k)) + A w := by
          have e : ∀ a b c : ZMod 2, a + b = c → a = b + c := by decide
          exact e _ _ _ (h2.symm.trans h1)
        have h4 : ∑ b ∈ range r, A b * gb b (k+1) = (∑ b ∈ range r, A b * gb b k) + A w := by
          have : ∀ b, A b * gb b (k+1) = A b * gb b k + (if b = w then A b else 0) := by
            intro b
            rw [gb_step b w t k hwo, mul_add, mul_ite, mul_one, mul_zero]
          simp only [this, sum_add_distrib, sum_ite_eq', mem_range, if_pos hwr]
        rw [h3, ih (by omega), h4, add_assoc]
    have hu_eq : ∀ k < 2^r, ∀ s < m,
        u (x (m*k+s)) = u (x 0) + ∑ b ∈ range r, A b * gb b k := by
      intro k hk s hs'
      rw [hblock k hk s hs', hf k hk]
    have hdec : ∀ a, ∃ k s, k < 2^r ∧ s < m ∧ a = x (m*k+s) := by
      intro a
      obtain ⟨p, hp, rfl⟩ := hsur a
      refine ⟨p / m, p % m, ?_, Nat.mod_lt _ hm0, by rw [Nat.div_add_mod]⟩
      rw [Nat.div_lt_iff_lt_mul hm0, mul_comm, ← hnm]
      exact hp
    by_cases hA : ∀ b ∈ range r, A b = 0
    · have hall : ∀ a, u a = u (x 0) := by
        intro a
        obtain ⟨k, s, hk, hs', rfl⟩ := hdec a
        rw [hu_eq k hk s hs', sum_eq_zero (fun b hb' => by rw [hA b hb', zero_mul]), add_zero]
      rcases z2 (u (x 0)) with h0 | h0
      · funext a
        rw [hall a, h0]
        rfl
      · exfalso
        have : wt u = n := by
          unfold wt
          rw [filter_true_of_mem (fun a _ => by rw [hall a, h0])]
          simp
        omega
    · exfalso
      push Not at hA
      obtain ⟨b, hbr, hAb⟩ := hA
      have hAb1 : A b = 1 := (z2 _).resolve_left hAb
      rw [mem_range] at hbr
      have hflip : ∀ a, ∃ a', u a' = u a + 1 := by
        intro a
        obtain ⟨k, s, hk, hs', rfl⟩ := hdec a
        have hk' : k ^^^ (2^(b+1) - 1) < 2^r := by
          apply Nat.xor_lt_two_pow hk
          have h1 : 2^(b+1) ≤ 2^r := Nat.pow_le_pow_right (by norm_num) hbr
          have : 1 ≤ 2^(b+1) := Nat.one_le_two_pow
          omega
        refine ⟨x (m * (k ^^^ (2^(b+1) - 1)) + s), ?_⟩
        rw [hu_eq _ hk' s hs', hu_eq k hk s hs', add_assoc]
        congr 1
        have : ∀ c, A c * gb c (k ^^^ (2^(b+1) - 1))
            = A c * gb c k + (if c = b then A c else 0) := by
          intro c
          rw [gb_flip b k c (Or.inr trivial), mul_add, mul_ite, mul_one, mul_zero]
        simp only [this, sum_add_distrib, sum_ite_eq', mem_range, if_pos hbr, hAb1]
      choose g hg using hflip
      have hginj : ∀ c : ZMod 2,
          (univ.filter (fun a => u a = c)).card ≤ (univ.filter (fun a => u a = c + 1)).card := by
        intro c
        have himg : ∀ a, u a = c → ∃ a', u a' = c + 1 := fun a ha => ⟨g a, by rw [hg, ha]⟩
        by_contra hcon
        have hA' : ∀ a, ∃ k s, k < 2^r ∧ s < m ∧ a = x (m*k+s) := hdec
        choose K Sx hK hSx ha using hA'
        let φ : Fin n → Fin n := fun a => x (m * (K a ^^^ (2^(b+1) - 1)) + Sx a)
        have hK' : ∀ a, K a ^^^ (2^(b+1) - 1) < 2^r := by
          intro a
          apply Nat.xor_lt_two_pow (hK a)
          have h1 : 2^(b+1) ≤ 2^r := Nat.pow_le_pow_right (by norm_num) hbr
          have : 1 ≤ 2^(b+1) := Nat.one_le_two_pow
          omega
        have hφ : ∀ a, u (φ a) = u a + 1 := by
          intro a
          have e1 : u a = u (x 0) + ∑ c ∈ range r, A c * gb c (K a) := by
            conv_lhs => rw [ha a]
            exact hu_eq _ (hK a) _ (hSx a)
          simp only [φ]
          rw [hu_eq _ (hK' a) _ (hSx a), e1, add_assoc]
          congr 1
          have : ∀ c, A c * gb c (K a ^^^ (2^(b+1) - 1))
              = A c * gb c (K a) + (if c = b then A c else 0) := by
            intro c
            rw [gb_flip b (K a) c (Or.inr trivial), mul_add, mul_ite, mul_one, mul_zero]
          simp only [this, sum_add_distrib, sum_ite_eq', mem_range, if_pos hbr, hAb1]
        have hφinj : Function.Injective φ := by
          intro a a' haa
          have h1 := hinj _ (hlt _ _ (hK' a) (hSx a)) _ (hlt _ _ (hK' a') (hSx a')) haa
          have hs1 : Sx a = Sx a' := by
            have := congrArg (· % m) h1
            simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (hSx a), Nat.mod_eq_of_lt (hSx a')] using this
          rw [hs1] at h1
          have h3 := Nat.eq_of_mul_eq_mul_left hm0 (Nat.add_right_cancel h1)
          have h4 : K a = K a' := Nat.xor_left_injective h3
          rw [ha a, ha a', h4, hs1]
        apply hcon
        apply card_le_card_of_injOn φ
        · intro a haa
          simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at haa ⊢
          rw [hφ, haa]
        · exact hφinj.injOn
      have h01 := hginj 0
      have h10 := hginj 1
      rw [zero_add] at h01
      have e11 : (1:ZMod 2) + 1 = 0 := by decide
      rw [e11] at h10
      have htot : (univ.filter (fun a => u a = 1)).card + (univ.filter (fun a => u a = 0)).card
          = n := by
        have : univ.filter (fun a => u a = 0) = univ.filter (fun a => ¬ u a = 1) := by
          apply filter_congr
          intro a _
          have : ∀ c : ZMod 2, c = 0 ↔ ¬ c = 1 := by decide
          exact this _
        rw [this, card_filter_add_card_filter_not]
        simp
      unfold wt at hwt
      omega

lemma pow_mono (r d : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d) : 2^r + 2*d ≤ 2^d + 2*r := by
  induction d, hrd using Nat.le_induction with
  | base => omega
  | succ d hrd ih =>
    have : 2 ≤ 2^d := by
      calc 2 = 2^1 := rfl
        _ ≤ 2^d := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]
    omega

lemma core (n h budget : ℕ) (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (htr : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y)
    (within : (Fin h → Finset (Fin n)) → Prop)
    (hw : ∀ P, within P ↔ (∑ j, (P j).card) ≤ budget ∧ Good σ P)
    (fits : Prop)
    (hfits : fits ↔ (if n % 2 = 0 then
        2^(max 1 (n - 1 - h)) ∣ n ∧ n + 2^(max 1 (n - 1 - h)) ≤ budget + 2*(max 1 (n - 1 - h)) + 2
      else n - 1 ≤ h ∧ n - 1 ≤ budget)) :
    ((∃ P, within P) ↔ fits) ∧ ((∃ P, within P ∧ ∀ j, (P j).card ≤ 2) ↔ fits) := by
  have fwd : (∃ P, within P) → fits := by
    rintro ⟨P, hP⟩
    rw [hw] at hP
    obtain ⟨hsum, hg⟩ := hP
    obtain ⟨d, e, hde, heh, hdvd, hle, hbig⟩ := lower σ hn htr P hg
    rw [hfits]
    split_ifs with hpar
    · set r := max 1 (n - 1 - h) with hr
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · have hr1 : r = 1 := by omega
        rw [hr1]
        refine ⟨by omega, ?_⟩
        omega
      · have hrd : r ≤ d := by omega
        have hr1 : 1 ≤ r := by omega
        refine ⟨dvd_trans (pow_dvd_pow 2 hrd) hdvd, ?_⟩
        have h1 := pow_mono r d hr1 hrd
        have h2 := hbig hd0
        omega
    · have hd0 : d = 0 := by
        by_contra hc
        have h2 : 2 ∣ n := dvd_trans (dvd_pow_self 2 hc) hdvd
        omega
      omega
  have bwd : fits → ∃ P, within P ∧ ∀ j, (P j).card ≤ 2 := by
    intro hf
    rw [hfits] at hf
    split_ifs at hf with hpar
    · obtain ⟨h1, h2⟩ := hf
      obtain ⟨P, hs, hc, hg⟩ := upperEven (h := h) (budget := budget) σ hn htr h1 (by omega) h2
        (le_max_left _ _)
      exact ⟨P, (hw P).2 ⟨hs, hg⟩, hc⟩
    · obtain ⟨P, hs, hc, hg⟩ := upperOdd (h := h) (budget := budget) σ hn htr hf.1 hf.2
      exact ⟨P, (hw P).2 ⟨hs, hg⟩, hc⟩
  refine ⟨⟨fwd, fun hf => ?_⟩, ⟨fun ⟨P, hP, _⟩ => fwd ⟨P, hP⟩, bwd⟩⟩
  obtain ⟨P, hP, _⟩ := bwd hf
  exact ⟨P, hP⟩

lemma good_cases (σ : Equiv.Perm (Fin n)) (htr : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y)
    (π : Equiv.Perm (Fin n)) (hπ : ∀ i, π i = i ∨ π i = σ i) : π = 1 ∨ π = σ := by
  by_cases h : ∀ i, π i = i
  · left
    exact Equiv.ext h
  · right
    push Not at h
    obtain ⟨x, hx⟩ := h
    apply Equiv.ext
    intro y
    have key : π y = σ y ∧ π y ≠ y := by
      refine invariant σ htr (fun i => π i = σ i ∧ π i ≠ i) ?_ x ⟨(hπ x).resolve_left hx, hx⟩ y
      rintro i ⟨h1, h2⟩
      have h3 : π (σ i) ≠ σ i := by
        intro hc
        rw [← h1] at hc
        exact h2 (π.injective hc)
      exact ⟨(hπ (σ i)).resolve_left h3, h3⟩
    exact key.1

lemma image_symm_inv (σ : Equiv.Perm (Fin n)) (htr : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y)
    (U : Finset (Fin n)) (hU : 2 * U.card < n) (h : ∀ a, a ∈ U ↔ σ.symm a ∈ U) :
    ∀ a, a ∉ U := by
  intro a ha
  have hinv : ∀ i, i ∈ U → σ i ∈ U := by
    intro i hi
    rw [h, Equiv.symm_apply_apply]
    exact hi
  have hall := invariant σ htr (fun i => i ∈ U) hinv a ha
  have : U = univ := eq_univ_iff_forall.2 hall
  rw [this, card_univ, Fintype.card_fin] at hU
  omega

lemma card_inter_cast (U Q : Finset (Fin n)) (u : Fin n → ZMod 2)
    (hu : ∀ a, u a = if a ∈ U then 1 else 0) (S : Finset (Fin n)) (τ : Fin n → Fin n)
    (hS : ∀ a, a ∈ S ↔ τ a ∈ U) :
    (((S ∩ Q).card : ℕ) : ZMod 2) = ∑ a ∈ Q, u (τ a) := by
  classical
  have : S ∩ Q = Q.filter (fun a => τ a ∈ U) := by
    ext a
    rw [mem_inter, mem_filter, hS, and_comm]
  rw [this, ← sum_boole]
  exact sum_congr rfl (fun a _ => (hu _).symm)

lemma parity (a b : ℕ) : a % 2 = b % 2 ↔ (a : ZMod 2) = (b : ZMod 2) :=
  (ZMod.natCast_eq_natCast_iff' a b 2).symm

end PEqualNP.Outside.L_lib_1786

theorem PEqualNP.Outside.L_lib_1786 :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (n h budget : Nat) (σ : Equiv.Perm (Fin n)), 3 ≤ n →
  (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
  let Col := Finset (Fin n)
  let good := fun π : Equiv.Perm (Fin n) => ∀ i, π i = i ∨ π i = σ i
  let within := fun (P : Fin h → Col) =>
    (∑ j, (P j).card) ≤ budget ∧
    ∀ (U : Col) (π ρ : Equiv.Perm (Fin n)), 2 * U.card < n → good π → good ρ →
      let S := U.image (fun i => π i)
      let T := U.image (fun i => ρ i)
      (∀ j, (S ∩ P j).card % 2 = (T ∩ P j).card % 2) → S = T
  let r := max 1 (n - 1 - h)
  let fits := if n % 2 = 0 then 2^r ∣ n ∧ n + 2^r ≤ budget + 2*r + 2
    else n - 1 ≤ h ∧ n - 1 ≤ budget
  ((∃ P, within P) ↔ fits) ∧
  ((∃ P, within P ∧ ∀ j, (P j).card ≤ 2) ↔ fits) := by
  intro n h budget σ hn htr Col good within r fits
  refine PEqualNP.Outside.L_lib_1786.core n h budget σ hn htr within ?_ fits ?_
  swap
  · simp only [fits, r]
  intro P
  refine and_congr Iff.rfl ?_
  have hmem1 : ∀ (U : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)),
      (∀ a, a ∈ S ↔ ∃ i ∈ U, π i = a) → ∀ a, a ∈ S ↔ π.symm a ∈ U := by
    intro U π S hS a
    rw [hS]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rwa [Equiv.symm_apply_apply]
    · intro ha
      exact ⟨_, ha, π.apply_symm_apply a⟩
  constructor
  · intro H u hu hwt
    let U : Finset (Fin n) := Finset.univ.filter (fun i => u i = 1)
    have hUc : 2 * U.card < n := hwt
    have huU : ∀ a, u a = if a ∈ U then 1 else 0 := by
      intro a
      rcases PEqualNP.Outside.L_lib_1786.z2 (u a) with h0 | h0 <;> simp [U, h0]
    have g1 : good 1 := fun i => Or.inl rfl
    have gσ : good σ := fun i => Or.inr rfl
    have H1 := H U 1 σ hUc g1 gσ
    extract_lets S T at H1
    have hS : ∀ a, a ∈ S ↔ (id a) ∈ U := by
      intro a
      exact hmem1 U 1 S (fun a => by simp [S]) a
    have hT : ∀ a, a ∈ T ↔ σ.symm a ∈ U :=
      hmem1 U σ T (fun a => by simp [T])
    have hST : S = T := by
      apply H1
      intro j
      have h3 : (S ∩ P j).card % 2 = (T ∩ P j).card % 2 := by
        rw [PEqualNP.Outside.L_lib_1786.parity,
          PEqualNP.Outside.L_lib_1786.card_inter_cast U (P j) u huU S id hS,
          PEqualNP.Outside.L_lib_1786.card_inter_cast U (P j) u huU T σ.symm hT,
          ← PEqualNP.Outside.L_lib_1786.z2add, ← Finset.sum_add_distrib]
        exact hu j
      convert h3
    have hno := PEqualNP.Outside.L_lib_1786.image_symm_inv σ htr U hUc (fun a => by
      rw [← hT, ← hST, hS]
      rfl)
    funext a
    rw [huU a, if_neg (hno a)]
    rfl
  · intro H U π ρ hUc hπ hρ S T hpar
    let u : Fin n → ZMod 2 := fun a => if a ∈ U then 1 else 0
    have huU : ∀ a, u a = if a ∈ U then 1 else 0 := fun a => rfl
    have hS : ∀ a, a ∈ S ↔ π.symm a ∈ U := hmem1 U π S (fun a => by simp [S])
    have hT : ∀ a, a ∈ T ↔ ρ.symm a ∈ U := hmem1 U ρ T (fun a => by simp [T])
    have hwt : 2 * PEqualNP.Outside.L_lib_1786.wt u < n := by
      have : Finset.univ.filter (fun i => u i = 1) = U := by
        ext a
        by_cases ha : a ∈ U <;> simp [u, ha]
      unfold PEqualNP.Outside.L_lib_1786.wt
      rw [this]
      exact hUc
    have hpar' : ∀ j, ∑ a ∈ P j, u (π.symm a) = ∑ a ∈ P j, u (ρ.symm a) := by
      intro j
      rw [← PEqualNP.Outside.L_lib_1786.card_inter_cast U (P j) u huU S π.symm hS,
        ← PEqualNP.Outside.L_lib_1786.card_inter_cast U (P j) u huU T ρ.symm hT,
        ← PEqualNP.Outside.L_lib_1786.parity]
      convert hpar j
    have hzero : (∀ j, PEqualNP.Outside.L_lib_1786.chk σ (P j) u = 0) → S = T := by
      intro hc
      have h0 := H u hc hwt
      have hU : ∀ a, a ∉ U := by
        intro a ha
        have := congrFun h0 a
        simp [u, ha] at this
      ext a
      rw [hS, hT]
      exact iff_of_false (hU _) (hU _)
    have h1 : (1 : Equiv.Perm (Fin n)).symm = Equiv.refl _ := rfl
    rcases PEqualNP.Outside.L_lib_1786.good_cases σ htr π hπ with e1 | e1 <;>
      rcases PEqualNP.Outside.L_lib_1786.good_cases σ htr ρ hρ with e2 | e2
    · ext a
      rw [hS, hT, e1, e2]
    · apply hzero
      intro j
      have := hpar' j
      rw [e1, e2, h1] at this
      unfold PEqualNP.Outside.L_lib_1786.chk
      rw [Finset.sum_add_distrib, PEqualNP.Outside.L_lib_1786.z2add]
      exact this
    · apply hzero
      intro j
      have := hpar' j
      rw [e1, e2, h1] at this
      unfold PEqualNP.Outside.L_lib_1786.chk
      rw [Finset.sum_add_distrib, PEqualNP.Outside.L_lib_1786.z2add]
      exact this.symm
    · ext a
      rw [hS, hT, e1, e2]
