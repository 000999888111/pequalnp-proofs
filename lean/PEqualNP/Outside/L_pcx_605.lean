import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_605

def sgn (σ : Equiv.Perm (Fin 3)) : ZMod 2 :=
  if (Equiv.Perm.sign σ : ℤ) = -1 then 1 else 0

def rd {t : ℕ} (M : Finset (Fin t × (Fin 3 × Fin 3))) (π : Fin t → Equiv.Perm (Fin 3)) :
    ZMod 2 :=
  ((M.filter (fun e => π e.1 e.2.1 = e.2.2)).card : ZMod 2)

abbrev Legal {t : ℕ} (H : Fin t → Finset (Fin 3 × Fin 3)) (π : Fin t → Equiv.Perm (Fin 3)) :
    Prop :=
  ∀ i r, (r, π i r) ∈ H i

def pastV {d : ℕ} (a : Fin d → ZMod 2) (i : Fin d) : Fin i.val → ZMod 2 :=
  fun j => a ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩

abbrev Correct {t k d : ℕ} (H : Fin t → Finset (Fin 3 × Fin 3))
    (L : (Fin t → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2))
    (ask : (i : Fin d) → (Fin i.val → ZMod 2) → Finset (Fin t × (Fin 3 × Fin 3)))
    (out : (Fin d → ZMod 2) → (Fin k → ZMod 2)) : Prop :=
  ∀ (π : Fin t → Equiv.Perm (Fin 3)) (a : Fin d → ZMod 2), Legal H π →
    (∀ i, a i = rd (ask i (pastV a i)) π) → out a = L (fun i => sgn (π i))

def eps (x : ZMod 2) : ℤ := if x = 1 then -1 else 1

theorem eps_zero : eps 0 = 1 := by decide

theorem eps_one : eps 1 = -1 := by decide

theorem eps_add : ∀ x y : ZMod 2, eps (x + y) = eps x * eps y := by decide

theorem eps_natCast (n : ℕ) : eps (n : ZMod 2) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, eps_zero, pow_zero]
  | succ n ih => rw [Nat.cast_succ, eps_add, ih, eps_one, pow_succ]

theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

theorem eps_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ZMod 2) :
    eps (∑ i ∈ s, f i) = ∏ i ∈ s, eps (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, eps_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eps_add, ih]

theorem eps_linear {t : ℕ} (φ : (Fin t → ZMod 2) →ₗ[ZMod 2] ZMod 2) (v : Fin t → ZMod 2) :
    ∏ i, eps (φ (Pi.single i 1) * v i) = eps (φ v) := by
  have hv : v = ∑ i, v i • Pi.single i 1 := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum, eps_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

def evenPerm (k : Fin 3) : Equiv.Perm (Fin 3) where
  toFun r := r + k
  invFun r := r - k
  left_inv r := by simp
  right_inv r := by simp

def oddPerm (k : Fin 3) : Equiv.Perm (Fin 3) where
  toFun r := k - r
  invFun r := k - r
  left_inv r := by simp
  right_inv r := by simp

theorem evenPerm_injective : Function.Injective evenPerm := by
  intro a b h
  have h0 : evenPerm a 0 = evenPerm b 0 := congrArg (fun f => f 0) h
  simpa [evenPerm] using h0

theorem oddPerm_injective : Function.Injective oddPerm := by
  intro a b h
  have h0 : oddPerm a 0 = oddPerm b 0 := congrArg (fun f => f 0) h
  simpa [oddPerm] using h0

theorem evenPerm_sign (k : Fin 3) : (Equiv.Perm.sign (evenPerm k) : ℤ) = 1 := by
  rcases k with ⟨k, hk⟩
  interval_cases k
  · have h : evenPerm ⟨0, hk⟩ = 1 := by ext r; fin_cases r <;> rfl
    rw [h]; simp
  · have h : evenPerm ⟨1, hk⟩ = Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 := by
      ext r; fin_cases r <;> rfl
    rw [h, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2),
        Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
    norm_num
  · have h : evenPerm ⟨2, hk⟩ = Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 := by
      ext r; fin_cases r <;> rfl
    rw [h, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)]
    norm_num

theorem oddPerm_sign (k : Fin 3) : (Equiv.Perm.sign (oddPerm k) : ℤ) = -1 := by
  rcases k with ⟨k, hk⟩
  interval_cases k
  · have h : oddPerm ⟨0, hk⟩ = Equiv.swap (1 : Fin 3) 2 := by ext r; fin_cases r <;> rfl
    rw [h, Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]
    norm_num
  · have h : oddPerm ⟨1, hk⟩ = Equiv.swap (0 : Fin 3) 1 := by ext r; fin_cases r <;> rfl
    rw [h, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
    norm_num
  · have h : oddPerm ⟨2, hk⟩ = Equiv.swap (0 : Fin 3) 2 := by ext r; fin_cases r <;> rfl
    rw [h, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)]
    norm_num

theorem evenPerm_ne_oddPerm (a b : Fin 3) : evenPerm a ≠ oddPerm b := by
  intro h
  have h1 := evenPerm_sign a
  have h2 := oddPerm_sign b
  rw [h] at h1
  linarith

theorem perm3_eq_even_or_odd (σ : Equiv.Perm (Fin 3)) :
    (∃ k : Fin 3, σ = evenPerm k) ∨ (∃ k : Fin 3, σ = oddPerm k) := by
  let S_even : Finset (Equiv.Perm (Fin 3)) := Finset.univ.image evenPerm
  let S_odd : Finset (Equiv.Perm (Fin 3)) := Finset.univ.image oddPerm
  have hdisj : Disjoint S_even S_odd := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, hab⟩
    exact evenPerm_ne_oddPerm a b hab.symm
  have hcard : (S_even ∪ S_odd).card = Fintype.card (Equiv.Perm (Fin 3)) := by
    rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ evenPerm_injective,
        Finset.card_image_of_injective _ oddPerm_injective,
        Finset.card_univ, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]
    decide
  have huniv : S_even ∪ S_odd = Finset.univ := Finset.eq_univ_of_card _ hcard
  have hmem : σ ∈ S_even ∪ S_odd := by rw [huniv]; exact Finset.mem_univ σ
  rcases Finset.mem_union.mp hmem with h1 | h2
  · left
    rcases Finset.mem_image.mp h1 with ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩
  · right
    rcases Finset.mem_image.mp h2 with ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩

theorem sgn_evenPerm (k : Fin 3) : sgn (evenPerm k) = 0 := by
  unfold sgn
  rw [evenPerm_sign]
  decide

theorem sgn_oddPerm (k : Fin 3) : sgn (oddPerm k) = 1 := by
  unfold sgn
  rw [oddPerm_sign]
  decide

theorem card_filter_slice_sum {t : ℕ}
    (M : Finset (Fin t × (Fin 3 × Fin 3))) (π : Fin t → Equiv.Perm (Fin 3)) :
    (M.filter (fun e => π e.1 e.2.1 = e.2.2)).card =
      ∑ i : Fin t, (((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => (i, p) ∈ M)).filter
        (fun p => π i p.1 = p.2)).card := by
  have h1 : (M.filter (fun e => π e.1 e.2.1 = e.2.2)).card =
      ∑ i : Fin t, ((M.filter (fun e => π e.1 e.2.1 = e.2.2)).filter (fun e => e.1 = i)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext e
      simp
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_filter] at he1 he2
      exact hij (he1.2.symm.trans he2.2)
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rcases he with ⟨⟨heM, hpe⟩, rfl⟩
    exact ⟨heM, hpe⟩
  · intro e1 he1 e2 he2 heq
    simp only [Finset.mem_filter] at he1 he2
    exact Prod.ext (he1.2.trans he2.2.symm) heq
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(i, p), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp.1, hp.2⟩, rfl⟩

def runAux {t d : ℕ}
    (ask : (i : Fin d) → (Fin i.val → ZMod 2) → Finset (Fin t × (Fin 3 × Fin 3)))
    (π : Fin t → Equiv.Perm (Fin 3)) : (n : ℕ) → n < d → ZMod 2
  | n, hn => rd (ask ⟨n, hn⟩ (fun j => runAux ask π j.val (Nat.lt_trans j.isLt hn))) π

def runTree {t d : ℕ}
    (ask : (i : Fin d) → (Fin i.val → ZMod 2) → Finset (Fin t × (Fin 3 × Fin 3)))
    (π : Fin t → Equiv.Perm (Fin 3)) : Fin d → ZMod 2 :=
  fun i => runAux ask π i.val i.isLt

theorem runTree_spec {t d : ℕ}
    (ask : (i : Fin d) → (Fin i.val → ZMod 2) → Finset (Fin t × (Fin 3 × Fin 3)))
    (π : Fin t → Equiv.Perm (Fin 3)) (i : Fin d) :
    runTree ask π i = rd (ask i (pastV (runTree ask π) i)) π := by
  cases i with
  | mk n hn =>
    show runAux ask π n hn = _
    rw [runAux]
    rfl

theorem runTree_unique {t d : ℕ}
    (ask : (i : Fin d) → (Fin i.val → ZMod 2) → Finset (Fin t × (Fin 3 × Fin 3)))
    (π : Fin t → Equiv.Perm (Fin 3)) (a : Fin d → ZMod 2)
    (ha : ∀ i, a i = rd (ask i (pastV a i)) π) :
    a = runTree ask π := by
  funext i
  cases i with
  | mk n hn =>
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rw [ha ⟨n, hn⟩, runTree_spec]
      have hp : pastV a ⟨n, hn⟩ = pastV (runTree ask π) ⟨n, hn⟩ := by
        funext j
        exact ih j.val j.isLt (Nat.lt_trans j.isLt hn)
      rw [hp]

theorem mem_filter_univ_iff {α : Type*} [Fintype α] (p : α → Prop) (inst : DecidablePred p)
    (x : α) : x ∈ @Finset.filter α p inst Finset.univ ↔ p x := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem sgn_bridge (instD : DecidableEq (Fin 3)) (instF : Fintype (Fin 3))
    (σ : Equiv.Perm (Fin 3))
    (h : Decidable (((@Equiv.Perm.sign (Fin 3) instD instF σ : ℤˣ) : ℤ) = -1)) :
    @ite (ZMod 2) (((@Equiv.Perm.sign (Fin 3) instD instF σ : ℤˣ) : ℤ) = -1) h 1 0 = sgn σ := by
  obtain rfl : instD = instDecidableEqFin 3 := Subsingleton.elim _ _
  obtain rfl : instF = Fin.fintype 3 := Subsingleton.elim _ _
  unfold sgn
  split_ifs <;> rfl

theorem ite_mod_two_cast (n : ℕ) (h : Decidable (n % 2 = 1)) :
    @ite (ZMod 2) (n % 2 = 1) h 1 0 = (n : ZMod 2) := by
  rw [← ZMod.natCast_mod n 2]
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
  · rw [ite_eq_right (by omega), h0]
    simp
  · rw [ite_eq_left h0, h0]
    simp

theorem rd_bridge {t : ℕ} (M : Finset (Fin t × (Fin 3 × Fin 3))) (π : Fin t → Equiv.Perm (Fin 3))
    (instP : DecidablePred (fun e : Fin t × (Fin 3 × Fin 3) => π e.1 e.2.1 = e.2.2))
    (h : Decidable ((@Finset.filter _ (fun e => π e.1 e.2.1 = e.2.2) instP M).card % 2 = 1)) :
    @ite (ZMod 2) ((@Finset.filter _ (fun e => π e.1 e.2.1 = e.2.2) instP M).card % 2 = 1) h 1 0 =
      rd M π := by
  rw [ite_mod_two_cast]
  unfold rd
  congr 2
  ext e
  simp only [Finset.mem_filter]

theorem ite_one_zero_eq_one {p : Prop} (h : Decidable p) : (@ite (ZMod 2) p h 1 0 = 1) ↔ p := by
  by_cases hp : p
  · rw [ite_eq_left hp]
    exact ⟨fun _ => hp, fun _ => rfl⟩
  · rw [ite_eq_right hp]
    exact ⟨fun h0 => absurd h0 (by decide), fun h1 => absurd h1 hp⟩

theorem single_bridge {t : ℕ} (i : Fin t) (inst : (j : Fin t) → Decidable (j = i)) :
    (fun j => @ite (ZMod 2) (j = i) (inst j) 1 0) = Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · rw [ite_eq_left h, h, Pi.single_eq_same]
  · rw [ite_eq_right h, Pi.single_eq_of_ne h]

theorem hu_bridge {t k : ℕ} (L : (Fin t → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2))
    (full : Finset (Fin t)) (e : Fin t → Fin t → ZMod 2)
    (hu : ∃ u : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2, ∀ i ∈ full, u (L (e i)) = 1)
    (he : ∀ i, e i = Pi.single i 1) :
    ∃ u : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2, ∀ i ∈ full, u (L (Pi.single i 1)) = 1 := by
  obtain ⟨u, hu⟩ := hu
  exact ⟨u, fun i hi => he i ▸ hu i hi⟩

namespace TwoBatch

def mask (r c : Fin 3) : Finset (Fin 3 × Fin 3) :=
  (![![{(0, 1), (2, 0)}, {(0, 0), (1, 1)}, {(0, 0), (2, 2)}],
    ![{(0, 0), (1, 1)}, {(0, 0), (2, 2)}, {(0, 1), (2, 0)}],
    ![{(0, 0), (2, 2)}, {(0, 1), (2, 0)}, {(0, 0), (1, 1)}]] :
      Fin 3 → Fin 3 → Finset (Fin 3 × Fin 3)) r c

theorem mask_even : ∀ r c k : Fin 3, evenPerm k r ≠ c →
    ((mask r c).filter (fun e => evenPerm k e.1 = e.2)).card % 2 = 0 := by decide

theorem mask_odd : ∀ r c k : Fin 3, oddPerm k r ≠ c →
    ((mask r c).filter (fun e => oddPerm k e.1 = e.2)).card % 2 = 1 := by decide

theorem mask_correct (r c : Fin 3) (σ : Equiv.Perm (Fin 3)) (h : σ r ≠ c) :
    ((((mask r c).filter (fun e => σ e.1 = e.2)).card : ℕ) : ZMod 2) = sgn σ := by
  rw [← ZMod.natCast_mod]
  rcases perm3_eq_even_or_odd σ with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [mask_even r c k h, sgn_evenPerm, Nat.cast_zero]
  · rw [mask_odd r c k h, sgn_oddPerm, Nat.cast_one]

noncomputable def zH (Hi : Finset (Fin 3 × Fin 3)) : Fin 3 × Fin 3 :=
  if h : ∃ z, z ∉ Hi then h.choose else (0, 0)

theorem zH_not_mem (Hi : Finset (Fin 3 × Fin 3)) (h : Hi ≠ Finset.univ) : zH Hi ∉ Hi := by
  have hex : ∃ z, z ∉ Hi := by
    by_contra hc
    exact h (Finset.eq_univ_iff_forall.mpr fun z =>
      Classical.byContradiction fun hz => hc ⟨z, hz⟩)
  unfold zH
  rw [dite_eq_left hex]
  exact hex.choose_spec

noncomputable def zcell (Hi : Finset (Fin 3 × Fin 3)) (b : ZMod 2) : Fin 3 × Fin 3 :=
  if Hi = Finset.univ then (if b = 1 then (0, 0) else (0, 1)) else zH Hi

noncomputable def bmask (Hi : Finset (Fin 3 × Fin 3)) (b : ZMod 2) : Finset (Fin 3 × Fin 3) :=
  mask (zcell Hi b).1 (zcell Hi b).2

noncomputable def Nmask {t k : ℕ} (H : Fin t → Finset (Fin 3 × Fin 3))
    (L : (Fin t → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)) (a : Fin t → ZMod 2) (j : Fin k) :
    Finset (Fin t × (Fin 3 × Fin 3)) :=
  Finset.univ.filter (fun e => L (Pi.single e.1 1) j = 1 ∧ e.2 ∈ bmask (H e.1) (a e.1))

theorem avoid_zcell (Hi : Finset (Fin 3 × Fin 3)) (b : ZMod 2) (σ : Equiv.Perm (Fin 3))
    (hσ : ∀ r, (r, σ r) ∈ Hi) (hb : Hi = Finset.univ → (b = 1 ↔ σ 0 = 1)) :
    σ (zcell Hi b).1 ≠ (zcell Hi b).2 := by
  unfold zcell
  by_cases hH : Hi = Finset.univ
  · rw [ite_eq_left hH]
    by_cases hb1 : b = 1
    · rw [ite_eq_left hb1]
      show σ 0 ≠ 0
      rw [(hb hH).1 hb1]
      decide
    · rw [ite_eq_right hb1]
      show σ 0 ≠ 1
      intro h01
      exact hb1 ((hb hH).2 h01)
  · rw [ite_eq_right hH]
    intro heq
    apply zH_not_mem Hi hH
    have hmem := hσ (zH Hi).1
    rw [heq] at hmem
    exact hmem

theorem linear_apply_eq_sum {t k : ℕ} (L : (Fin t → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2))
    (v : Fin t → ZMod 2) (j : Fin k) :
    L v j = ∑ i, L (Pi.single i 1) j * v i := by
  have hv : v = ∑ i, v i • Pi.single i 1 := by
    ext m
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_comm _ _

theorem Nmask_slice {t k : ℕ} (H : Fin t → Finset (Fin 3 × Fin 3))
    (L : (Fin t → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)) (a : Fin t → ZMod 2) (j : Fin k)
    (i : Fin t) :
    (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => (i, p) ∈ Nmask H L a j) =
      if L (Pi.single i 1) j = 1 then bmask (H i) (a i) else ∅ := by
  ext p
  simp only [Nmask, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem two_batch {t k : ℕ} (H : Fin t → Finset (Fin 3 × Fin 3))
    (L : (Fin t → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2))
    (π : Fin t → Equiv.Perm (Fin 3)) (hπ : Legal H π)
    (a : Fin t → ZMod 2) (ha : ∀ i, H i = Finset.univ → (a i = 1 ↔ π i 0 = 1)) (j : Fin k) :
    L (fun i => sgn (π i)) j = rd (Nmask H L a j) π := by
  have hblk : ∀ i, ((((bmask (H i) (a i)).filter (fun p => π i p.1 = p.2)).card : ℕ) : ZMod 2) =
      sgn (π i) := by
    intro i
    unfold bmask
    exact mask_correct _ _ _ (avoid_zcell _ _ _ (hπ i) (ha i))
  have hterm : ∀ i, ((((Finset.univ : Finset (Fin 3 × Fin 3)).filter
      (fun p => (i, p) ∈ Nmask H L a j)).filter (fun p => π i p.1 = p.2)).card : ZMod 2) =
        L (Pi.single i 1) j * sgn (π i) := by
    intro i
    rcases zmod2_cases (L (Pi.single i 1) j) with h | h
    · have hne : ¬ L (Pi.single i 1) j = 1 := by
        rw [h]
        decide
      rw [Nmask_slice, ite_eq_right hne, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
        h, zero_mul]
    · rw [Nmask_slice, ite_eq_left h, hblk i, h, one_mul]
  rw [linear_apply_eq_sum L (fun i => sgn (π i)) j]
  unfold rd
  rw [card_filter_slice_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => (hterm i).symm

end TwoBatch

namespace Upper

noncomputable def recon {t n : ℕ} (full : Finset (Fin t)) (b : Fin n → ZMod 2) : Fin t → ZMod 2 :=
  fun i => if h : i ∈ full then
    (if h2 : (full.equivFin ⟨i, h⟩).val < n then b ⟨(full.equivFin ⟨i, h⟩).val, h2⟩ else 0)
  else 0

noncomputable def askU {t k d : ℕ} (H : Fin t → Finset (Fin 3 × Fin 3))
    (L : (Fin t → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)) (full : Finset (Fin t))
    (i : Fin d) (b : Fin i.val → ZMod 2) : Finset (Fin t × (Fin 3 × Fin 3)) :=
  if h1 : i.val < full.card then {((full.equivFin.symm ⟨i.val, h1⟩).val, ((0 : Fin 3), (1 : Fin 3)))}
  else if h2 : i.val < full.card + k then
    TwoBatch.Nmask H L (recon full b) ⟨i.val - full.card, by omega⟩
  else ∅

def outU {k d : ℕ} (q : ℕ) (a : Fin d → ZMod 2) (j : Fin k) : ZMod 2 :=
  if h : q + j.val < d then a ⟨q + j.val, h⟩ else 0

theorem upper_correct {t k d : ℕ} (H : Fin t → Finset (Fin 3 × Fin 3))
    (L : (Fin t → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2))
    (full : Finset (Fin t)) (hfull : ∀ i, i ∈ full ↔ H i = Finset.univ)
    (hd : full.card + k ≤ d) :
    Correct H L (askU (d := d) H L full) (outU full.card) := by
  intro π a hπ ha
  funext j
  have hj := j.isLt

  have hfirst : ∀ (i : Fin d) (hi : i.val < full.card),
      a i = if π ((full.equivFin.symm ⟨i.val, hi⟩).val) 0 = 1 then (1 : ZMod 2) else 0 := by
    intro i hi
    rw [ha i]
    unfold askU
    rw [dite_eq_left hi]
    unfold rd
    rw [Finset.filter_singleton]
    dsimp only
    split_ifs <;> simp

  have hrec : ∀ i : Fin d, full.card ≤ i.val → ∀ i', H i' = Finset.univ →
      (recon full (pastV a i) i' = 1 ↔ π i' 0 = 1) := by
    intro i hi i' hi'
    have h : i' ∈ full := (hfull i').2 hi'
    have hp := (full.equivFin ⟨i', h⟩).isLt
    dsimp only [recon]
    rw [dite_eq_left h]
    have h2 : (full.equivFin ⟨i', h⟩).val < i.val := by omega
    have h3 : (full.equivFin ⟨i', h⟩).val < d := by omega
    rw [dite_eq_left h2]
    dsimp only [pastV]
    rw [hfirst ⟨(full.equivFin ⟨i', h⟩).val, h3⟩ hp]
    show (if π ((full.equivFin.symm (full.equivFin ⟨i', h⟩)).val) 0 = 1 then (1 : ZMod 2)
      else 0) = 1 ↔ π i' 0 = 1
    rw [Equiv.symm_apply_apply]
    exact ite_one_zero_eq_one _

  have hout : ∀ i : Fin d, i.val = full.card + j.val → a i = L (fun i => sgn (π i)) j := by
    intro i hi
    rw [ha i]
    unfold askU
    rw [dite_eq_right (show ¬ i.val < full.card by omega),
      dite_eq_left (show i.val < full.card + k by omega)]
    have hidx : ∀ h : i.val - full.card < k, (⟨i.val - full.card, h⟩ : Fin k) = j := fun h =>
      Fin.ext (show i.val - full.card = j.val by omega)
    rw [hidx]
    exact (TwoBatch.two_batch H L π hπ (recon full (pastV a i)) (hrec i (by omega)) j).symm
  unfold outU
  rw [dite_eq_left (show full.card + j.val < d by omega)]
  exact hout _ rfl

theorem upper {t k d : ℕ} (H : Fin t → Finset (Fin 3 × Fin 3))
    (L : (Fin t → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2))
    (full : Finset (Fin t)) (hfull : ∀ i, i ∈ full ↔ H i = Finset.univ)
    (hd : full.card + k ≤ d) :
    ∃ (ask : (i : Fin d) → (Fin i.val → ZMod 2) → Finset (Fin t × (Fin 3 × Fin 3)))
      (out : (Fin d → ZMod 2) → (Fin k → ZMod 2)), Correct H L ask out :=
  ⟨askU H L full, outU full.card, upper_correct H L full hfull hd⟩

end Upper

namespace Leaf

theorem neg_one_pow_eq_one_sub_two_mod (n : ℕ) :
    (-1 : ℤ) ^ n = 1 - 2 * ((n % 2 : ℕ) : ℤ) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hm : (k + k) % 2 = 0 := by omega
    rw [hm]
    have h2 : k + k = 2 * k := by omega
    rw [h2, pow_mul]
    norm_num
  · have hm : (2 * k + 1) % 2 = 1 := by omega
    rw [hm, pow_add, pow_mul]
    norm_num

theorem four_dvd_sub_sum_neg_one_pow (c d : Fin 3 → ℕ)
    (h : ∑ k : Fin 3, c k = ∑ k : Fin 3, d k) :
    (4 : ℤ) ∣ (∑ k : Fin 3, (-1 : ℤ) ^ (c k)) - (∑ k : Fin 3, (-1 : ℤ) ^ (d k)) := by
  have hrewrite :
      (∑ k : Fin 3, (-1 : ℤ) ^ (c k)) - (∑ k : Fin 3, (-1 : ℤ) ^ (d k)) =
      2 * ((∑ k : Fin 3, ((d k % 2 : ℕ) : ℤ)) - (∑ k : Fin 3, ((c k % 2 : ℕ) : ℤ))) := by
    simp_rw [neg_one_pow_eq_one_sub_two_mod, Finset.sum_sub_distrib, Finset.sum_const,
             Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
    ring
  rw [hrewrite]
  have hdiff_even : (2 : ℤ) ∣
      (∑ k : Fin 3, ((d k % 2 : ℕ) : ℤ)) - (∑ k : Fin 3, ((c k % 2 : ℕ) : ℤ)) := by
    refine ⟨(∑ k : Fin 3, ((c k / 2 : ℕ) : ℤ)) - (∑ k : Fin 3, ((d k / 2 : ℕ) : ℤ)), ?_⟩
    have hc : ∑ k : Fin 3, (c k : ℤ) =
        2 * (∑ k : Fin 3, ((c k / 2 : ℕ) : ℤ)) + ∑ k : Fin 3, ((c k % 2 : ℕ) : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hdiv := Nat.div_add_mod (c k) 2
      omega
    have hd : ∑ k : Fin 3, (d k : ℤ) =
        2 * (∑ k : Fin 3, ((d k / 2 : ℕ) : ℤ)) + ∑ k : Fin 3, ((d k % 2 : ℕ) : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hdiv := Nat.div_add_mod (d k) 2
      omega
    have heq : ∑ k : Fin 3, (c k : ℤ) = ∑ k : Fin 3, (d k : ℤ) := by
      exact_mod_cast h
    linarith
  rcases hdiff_even with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  rw [hq]
  ring

theorem sum_card_filter_evenPerm (M : Finset (Fin 3 × Fin 3)) :
    ∑ k : Fin 3, (M.filter (fun p => evenPerm k p.1 = p.2)).card = M.card := by
  have h1 : ∀ k : Fin 3, (M.filter (fun p => evenPerm k p.1 = p.2)).card =
      ∑ p ∈ M, if evenPerm k p.1 = p.2 then 1 else 0 := fun k => by
    rw [Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ p ∈ M, (∑ k : Fin 3, if evenPerm k p.1 = p.2 then 1 else 0) = 1 := by
    intro p _
    have huniq : ∀ k : Fin 3, (evenPerm k p.1 = p.2) ↔ k = p.2 - p.1 := by
      intro k
      simp only [evenPerm, Equiv.coe_fn_mk]
      constructor
      · intro h; rw [← h]; simp
      · intro h; rw [h]; simp
    simp_rw [huniq]
    simp
  rw [Finset.sum_congr rfl h2]
  simp

theorem sum_card_filter_oddPerm (M : Finset (Fin 3 × Fin 3)) :
    ∑ k : Fin 3, (M.filter (fun p => oddPerm k p.1 = p.2)).card = M.card := by
  have h1 : ∀ k : Fin 3, (M.filter (fun p => oddPerm k p.1 = p.2)).card =
      ∑ p ∈ M, if oddPerm k p.1 = p.2 then 1 else 0 := fun k => by
    rw [Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ p ∈ M, (∑ k : Fin 3, if oddPerm k p.1 = p.2 then 1 else 0) = 1 := by
    intro p _
    have huniq : ∀ k : Fin 3, (oddPerm k p.1 = p.2) ↔ k = p.2 + p.1 := by
      intro k
      simp only [oddPerm, Equiv.coe_fn_mk]
      constructor
      · intro h; rw [← h]; simp
      · intro h; rw [h]; simp
    simp_rw [huniq]
    simp
  rw [Finset.sum_congr rfl h2]
  simp

theorem four_dvd_full_block {d : ℕ} (J : Finset (Fin d)) (N : Fin d → Finset (Fin 3 × Fin 3)) :
    (4 : ℤ) ∣ ∑ σ : Equiv.Perm (Fin 3),
      eps (sgn σ) *
        (-1 : ℤ) ^ (∑ j ∈ J, ((N j).filter (fun p => σ p.1 = p.2)).card) := by
  let f : Equiv.Perm (Fin 3) → ℤ := fun σ =>
    eps (sgn σ) *
      (-1 : ℤ) ^ (∑ j ∈ J, ((N j).filter (fun p => σ p.1 = p.2)).card)
  let S_even : Finset (Equiv.Perm (Fin 3)) := Finset.univ.image evenPerm
  let S_odd : Finset (Equiv.Perm (Fin 3)) := Finset.univ.image oddPerm
  have hdisj : Disjoint S_even S_odd := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, hab⟩
    exact evenPerm_ne_oddPerm a b hab.symm
  have huniv : S_even ∪ S_odd = Finset.univ := by
    ext σ
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, S_even, S_odd, Finset.mem_image,
               true_and]
    rcases perm3_eq_even_or_odd σ with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; exact ⟨k, rfl⟩
    · right; exact ⟨k, rfl⟩
  have hsplit : ∑ σ : Equiv.Perm (Fin 3), f σ =
      (∑ k : Fin 3, (-1 : ℤ) ^ (∑ j ∈ J, ((N j).filter (fun p => evenPerm k p.1 = p.2)).card)) -
      (∑ k : Fin 3, (-1 : ℤ) ^ (∑ j ∈ J, ((N j).filter (fun p => oddPerm k p.1 = p.2)).card)) := by
    rw [← huniv, Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h => evenPerm_injective h),
        Finset.sum_image (fun a _ b _ h => oddPerm_injective h)]
    have hev : ∀ k : Fin 3, f (evenPerm k) =
        (-1 : ℤ) ^ (∑ j ∈ J, ((N j).filter (fun p => evenPerm k p.1 = p.2)).card) := by
      intro k
      simp only [f, sgn_evenPerm, eps_zero, one_mul]
    have hod : ∀ k : Fin 3, f (oddPerm k) =
        -((-1 : ℤ) ^ (∑ j ∈ J, ((N j).filter (fun p => oddPerm k p.1 = p.2)).card)) := by
      intro k
      simp only [f, sgn_oddPerm, eps_one, neg_one_mul]
    simp_rw [hev, hod, Finset.sum_neg_distrib]
    ring
  rw [hsplit]
  apply four_dvd_sub_sum_neg_one_pow
  calc
    ∑ k : Fin 3, ∑ j ∈ J, ((N j).filter (fun p => evenPerm k p.1 = p.2)).card
        = ∑ j ∈ J, ∑ k : Fin 3, ((N j).filter (fun p => evenPerm k p.1 = p.2)).card := Finset.sum_comm
    _ = ∑ j ∈ J, (N j).card := Finset.sum_congr rfl fun j _ => sum_card_filter_evenPerm (N j)
    _ = ∑ j ∈ J, ∑ k : Fin 3, ((N j).filter (fun p => oddPerm k p.1 = p.2)).card :=
        Finset.sum_congr rfl fun j _ => (sum_card_filter_oddPerm (N j)).symm
    _ = ∑ k : Fin 3, ∑ j ∈ J, ((N j).filter (fun p => oddPerm k p.1 = p.2)).card := Finset.sum_comm

theorem odd_eps (z : ZMod 2) : Odd (eps z) := by
  rcases zmod2_cases z with rfl | rfl
  · rw [eps_zero]
    exact odd_one
  · rw [eps_one]
    exact odd_neg_one

def nJ {t d : ℕ} (M : Fin d → Finset (Fin t × (Fin 3 × Fin 3))) (J : Finset (Fin d))
    (i : Fin t) (σ : Equiv.Perm (Fin 3)) : ℕ :=
  ∑ j ∈ J, (((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => (i, p) ∈ M j)).filter
    (fun p => σ p.1 = p.2)).card

theorem prod_eps_rd {t d : ℕ} (M : Fin d → Finset (Fin t × (Fin 3 × Fin 3)))
    (J : Finset (Fin d)) (π : Fin t → Equiv.Perm (Fin 3)) :
    ∏ j ∈ J, eps (rd (M j) π) = ∏ i, (-1 : ℤ) ^ nJ M J i (π i) := by
  have h1 : ∀ j ∈ J, eps (rd (M j) π) = ∏ i, (-1 : ℤ) ^
      (((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => (i, p) ∈ M j)).filter
        (fun p => π i p.1 = p.2)).card := by
    intro j _
    unfold rd
    rw [eps_natCast, card_filter_slice_sum, Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_congr rfl h1, Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold nJ
  exact Finset.prod_pow_eq_pow_sum _ _ _

theorem indicator_eq {t d : ℕ}
    (ask : (i : Fin d) → (Fin i.val → ZMod 2) → Finset (Fin t × (Fin 3 × Fin 3)))
    (a : Fin d → ZMod 2) (π : Fin t → Equiv.Perm (Fin 3)) :
    (if a = runTree ask π then (2 : ℤ) ^ d else 0) =
      ∏ j, (1 + eps (a j) * eps (rd (ask j (pastV a j)) π)) := by
  have hfac : ∀ x y : ZMod 2, 1 + eps x * eps y = if x = y then 2 else 0 := by decide
  by_cases h : a = runTree ask π
  · rw [ite_eq_left h]
    have h2 : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        1 + eps (a j) * eps (rd (ask j (pastV a j)) π) = 2 := by
      intro j _
      have hj : a j = rd (ask j (pastV a j)) π := by
        rw [h]
        exact runTree_spec ask π j
      rw [hfac, ite_eq_left hj]
    rw [Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [ite_eq_right h]
    have hex : ∃ j, ¬ (a j = rd (ask j (pastV a j)) π) :=
      not_forall.mp fun hall => h (runTree_unique ask π a hall)
    obtain ⟨j, hj⟩ := hex
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [hfac, ite_eq_right hj]

theorem leaf_expand {t d : ℕ}
    (ask : (i : Fin d) → (Fin i.val → ZMod 2) → Finset (Fin t × (Fin 3 × Fin 3)))
    (a : Fin d → ZMod 2) (π : Fin t → Equiv.Perm (Fin 3)) :
    (if a = runTree ask π then (2 : ℤ) ^ d else 0) =
      ∑ J ∈ (Finset.univ : Finset (Fin d)).powerset,
        (∏ j ∈ J, eps (a j)) * ∏ i, (-1 : ℤ) ^ nJ (fun j => ask j (pastV a j)) J i (π i) := by
  rw [indicator_eq, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  exact prod_eps_rd (fun j => ask j (pastV a j)) J π

theorem pow_eq_prod_ite {t : ℕ} (full : Finset (Fin t)) :
    (2 : ℤ) ^ (t + full.card) = ∏ i : Fin t, (if i ∈ full then (4 : ℤ) else 2) := by
  have h4 : ∀ i : Fin t,
      (if i ∈ full then (4 : ℤ) else 2) = 2 * (if i ∈ full then 2 else 1) := by
    intro i
    split_ifs <;> norm_num
  rw [Finset.prod_congr rfl (fun i _ => h4 i), Finset.prod_mul_distrib, Fintype.prod_ite_mem,
    Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_add]

theorem box_sum_dvd {t d : ℕ} (full : Finset (Fin t)) (D : Fin t → Finset (Equiv.Perm (Fin 3)))
    (hDf : ∀ i ∈ full, D i = Finset.univ) (hDp : ∀ i ∉ full, (D i).card = 2)
    (c : Fin t → ZMod 2) (hc : ∀ i ∈ full, c i = 1)
    (M : Fin d → Finset (Fin t × (Fin 3 × Fin 3))) (J : Finset (Fin d)) :
    (2 : ℤ) ^ (t + full.card) ∣ ∑ π ∈ Fintype.piFinset D,
      ∏ i, (eps (c i * sgn (π i)) * (-1 : ℤ) ^ nJ M J i (π i)) := by
  have hbox : ∑ π ∈ Fintype.piFinset D,
        ∏ i, (eps (c i * sgn (π i)) * (-1 : ℤ) ^ nJ M J i (π i)) =
      ∏ i, ∑ σ ∈ D i, eps (c i * sgn σ) * (-1 : ℤ) ^ nJ M J i σ :=
    (Finset.prod_univ_sum D (fun i σ => eps (c i * sgn σ) * (-1 : ℤ) ^ nJ M J i σ)).symm
  rw [hbox, pow_eq_prod_ite full]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  by_cases hi : i ∈ full
  · rw [ite_eq_left hi, hDf i hi, hc i hi]
    simp only [one_mul]
    exact four_dvd_full_block J
      (fun j => (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => (i, p) ∈ M j))
  · rw [ite_eq_right hi]
    obtain ⟨x, y, hxy, hD⟩ := Finset.card_eq_two.mp (hDp i hi)
    rw [hD, Finset.sum_pair hxy]
    exact even_iff_two_dvd.mp (Odd.add_odd ((odd_eps _).mul odd_neg_one.pow)
      ((odd_eps _).mul odd_neg_one.pow))

theorem leaf_dvd {t d : ℕ} (full : Finset (Fin t)) (D : Fin t → Finset (Equiv.Perm (Fin 3)))
    (hDf : ∀ i ∈ full, D i = Finset.univ) (hDp : ∀ i ∉ full, (D i).card = 2)
    (c : Fin t → ZMod 2) (hc : ∀ i ∈ full, c i = 1)
    (ask : (i : Fin d) → (Fin i.val → ZMod 2) → Finset (Fin t × (Fin 3 × Fin 3)))
    (a : Fin d → ZMod 2) :
    (2 : ℤ) ^ (t + full.card) ∣ (2 : ℤ) ^ d *
      ∑ π ∈ (Fintype.piFinset D).filter (fun π => runTree ask π = a),
        ∏ i, eps (c i * sgn (π i)) := by
  have h1 : (2 : ℤ) ^ d * ∑ π ∈ (Fintype.piFinset D).filter (fun π => runTree ask π = a),
        ∏ i, eps (c i * sgn (π i)) =
      ∑ π ∈ Fintype.piFinset D, (∏ i, eps (c i * sgn (π i))) *
        (if a = runTree ask π then (2 : ℤ) ^ d else 0) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases h : runTree ask π = a
    · rw [ite_eq_left h, ite_eq_left h.symm]
      exact mul_comm _ _
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      exact (mul_zero _).symm
  have h2 : ∀ π ∈ Fintype.piFinset D, (∏ i, eps (c i * sgn (π i))) *
        (if a = runTree ask π then (2 : ℤ) ^ d else 0) =
      ∑ J ∈ (Finset.univ : Finset (Fin d)).powerset, (∏ j ∈ J, eps (a j)) *
        ∏ i, (eps (c i * sgn (π i)) *
          (-1 : ℤ) ^ nJ (fun j => ask j (pastV a j)) J i (π i)) := by
    intro π _
    rw [leaf_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.prod_mul_distrib]
    exact mul_left_comm _ _ _
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.dvd_sum fun J _ => ?_
  rw [← Finset.mul_sum]
  exact dvd_mul_of_dvd_right
    (box_sum_dvd full D hDf hDp c hc (fun j => ask j (pastV a j)) J) _

end Leaf

namespace Fibre

theorem fibre_dvd {t k d : ℕ} (H : Fin t → Finset (Fin 3 × Fin 3))
    (L : (Fin t → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2))
    (full : Finset (Fin t)) (D : Fin t → Finset (Equiv.Perm (Fin 3)))
    (hDf : ∀ i ∈ full, D i = Finset.univ) (hDp : ∀ i ∉ full, (D i).card = 2)
    (hDl : ∀ π ∈ Fintype.piFinset D, Legal H π)
    (u : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2) (hu : ∀ i ∈ full, u (L (Pi.single i 1)) = 1)
    (ask : (i : Fin d) → (Fin i.val → ZMod 2) → Finset (Fin t × (Fin 3 × Fin 3)))
    (out : (Fin d → ZMod 2) → (Fin k → ZMod 2)) (hc : Correct H L ask out)
    (y : Fin k → ZMod 2) :
    (2 : ℤ) ^ (t + full.card) ∣ (2 : ℤ) ^ d *
      (((Fintype.piFinset D).filter (fun π => L (fun i => sgn (π i)) = y)).card : ℤ) := by

  have hout : ∀ π ∈ Fintype.piFinset D, out (runTree ask π) = L (fun i => sgn (π i)) :=
    fun π hπ => hc π (runTree ask π) (hDl π hπ) (runTree_spec ask π)
  have hmaps : ∀ π ∈ (Fintype.piFinset D).filter (fun π => L (fun i => sgn (π i)) = y),
      runTree ask π ∈ (Finset.univ : Finset (Fin d → ZMod 2)).filter (fun a => out a = y) := by
    intro π hπ
    have hπ' := Finset.mem_filter.mp hπ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hout π hπ'.1).trans hπ'.2⟩

  have hZ : ((Fintype.piFinset D).filter (fun π => L (fun i => sgn (π i)) = y)).card =
      ∑ a ∈ (Finset.univ : Finset (Fin d → ZMod 2)).filter (fun a => out a = y),
        ((Fintype.piFinset D).filter (fun π => runTree ask π = a)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := runTree ask)
      (s := (Fintype.piFinset D).filter (fun π => L (fun i => sgn (π i)) = y))
      (t := (Finset.univ : Finset (Fin d → ZMod 2)).filter (fun a => out a = y))
      (fun π hπ => hmaps π hπ)]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hay : out a = y := (Finset.mem_filter.mp ha).2
    congr 1
    ext π
    constructor
    · intro hπ
      obtain ⟨h12, h3⟩ := Finset.mem_filter.mp hπ
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h12).1, h3⟩
    · intro hπ
      obtain ⟨h1, h3⟩ := Finset.mem_filter.mp hπ
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h1, ?_⟩, h3⟩
      rw [← hout π h1, h3, hay]

  have hleaf : ∀ a ∈ (Finset.univ : Finset (Fin d → ZMod 2)).filter (fun a => out a = y),
      (2 : ℤ) ^ (t + full.card) ∣ (2 : ℤ) ^ d *
        (((Fintype.piFinset D).filter (fun π => runTree ask π = a)).card : ℤ) := by
    intro a ha
    have hay : out a = y := (Finset.mem_filter.mp ha).2
    have h : (2 : ℤ) ^ (t + full.card) ∣ (2 : ℤ) ^ d *
        ∑ π ∈ (Fintype.piFinset D).filter (fun π => runTree ask π = a),
          ∏ i, eps (u (L (Pi.single i 1)) * sgn (π i)) :=
      Leaf.leaf_dvd full D hDf hDp (fun i => u (L (Pi.single i 1))) hu ask a
    have hsum : ∑ π ∈ (Fintype.piFinset D).filter (fun π => runTree ask π = a),
          ∏ i, eps (u (L (Pi.single i 1)) * sgn (π i)) =
        ∑ π ∈ (Fintype.piFinset D).filter (fun π => runTree ask π = a), eps (u y) := by
      refine Finset.sum_congr rfl fun π hπ => ?_
      have hπ' := Finset.mem_filter.mp hπ
      have e1 : ∏ i, eps (u (L (Pi.single i 1)) * sgn (π i)) =
          eps (u (L (fun i => sgn (π i)))) :=
        eps_linear (u.comp L) (fun i => sgn (π i))
      rw [e1, ← hout π hπ'.1, hπ'.2, hay]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h
    rcases zmod2_cases (u y) with h0 | h0
    · rwa [h0, eps_zero, mul_one] at h
    · rwa [h0, eps_one, mul_neg_one, dvd_neg] at h
  rw [hZ, Nat.cast_sum, Finset.mul_sum]
  exact Finset.dvd_sum hleaf

end Fibre

namespace Lower

theorem card_sgn_eq (b : ZMod 2) :
    ((Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun σ => sgn σ = b)).card = 3 := by
  rcases zmod2_cases b with rfl | rfl
  · have he : (Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun σ => sgn σ = 0) =
        Finset.univ.image evenPerm := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        rcases perm3_eq_even_or_odd σ with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k, rfl⟩
        · rw [sgn_oddPerm] at h
          exact absurd h (by decide)
      · rintro ⟨k, rfl⟩
        exact sgn_evenPerm k
    rw [he, Finset.card_image_of_injective _ evenPerm_injective]
    simp
  · have ho : (Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun σ => sgn σ = 1) =
        Finset.univ.image oddPerm := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        rcases perm3_eq_even_or_odd σ with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [sgn_evenPerm] at h
          exact absurd h (by decide)
        · exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩
        exact sgn_oddPerm k
    rw [ho, Finset.card_image_of_injective _ oddPerm_injective]
    simp

theorem box_fiber_card {t : ℕ} (full : Finset (Fin t)) (D : Fin t → Finset (Equiv.Perm (Fin 3)))
    (hDf : ∀ i ∈ full, D i = Finset.univ)
    (hDp : ∀ i ∉ full, ∀ b : ZMod 2, ((D i).filter (fun σ => sgn σ = b)).card = 1)
    (v : Fin t → ZMod 2) :
    ((Fintype.piFinset D).filter (fun π => (fun i => sgn (π i)) = v)).card = 3 ^ full.card := by
  have hset : (Fintype.piFinset D).filter (fun π => (fun i => sgn (π i)) = v) =
      Fintype.piFinset (fun i => (D i).filter (fun σ => sgn σ = v i)) := by
    ext π
    rw [Finset.mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact Finset.mem_filter.mpr ⟨h1 i, congrFun h2 i⟩
    · intro h
      exact ⟨fun i => (Finset.mem_filter.mp (h i)).1,
        funext fun i => (Finset.mem_filter.mp (h i)).2⟩
  rw [hset, Fintype.card_piFinset]
  have hcf : ∀ i : Fin t,
      ((D i).filter (fun σ => sgn σ = v i)).card = if i ∈ full then 3 else 1 := by
    intro i
    by_cases hf : i ∈ full
    · rw [ite_eq_left hf, hDf i hf]
      exact card_sgn_eq (v i)
    · rw [ite_eq_right hf]
      exact hDp i hf (v i)
  rw [Finset.prod_congr rfl (fun i _ => hcf i), Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one]
  congr 2
  ext i
  simp

theorem box_target_card {t k : ℕ} (full : Finset (Fin t))
    (D : Fin t → Finset (Equiv.Perm (Fin 3)))
    (hDf : ∀ i ∈ full, D i = Finset.univ)
    (hDp : ∀ i ∉ full, ∀ b : ZMod 2, ((D i).filter (fun σ => sgn σ = b)).card = 1)
    (L : (Fin t → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)) (y : Fin k → ZMod 2) :
    ((Fintype.piFinset D).filter (fun π => L (fun i => sgn (π i)) = y)).card =
      3 ^ full.card * ((Finset.univ : Finset (Fin t → ZMod 2)).filter (fun v => L v = y)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun π => fun i => sgn (π i))
    (s := (Fintype.piFinset D).filter (fun π => L (fun i => sgn (π i)) = y))
    (t := (Finset.univ : Finset (Fin t → ZMod 2)).filter (fun v => L v = y))
    (fun π hπ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩)]
  have hterm : ∀ v ∈ (Finset.univ : Finset (Fin t → ZMod 2)).filter (fun v => L v = y),
      (((Fintype.piFinset D).filter (fun π => L (fun i => sgn (π i)) = y)).filter
        (fun π => (fun i => sgn (π i)) = v)).card = 3 ^ full.card := by
    intro v hv
    have hLv : L v = y := (Finset.mem_filter.mp hv).2
    rw [Finset.filter_filter, ← box_fiber_card full D hDf hDp v]
    congr 1
    apply Finset.filter_congr
    intro π _
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by rw [h, hLv], h⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

theorem depth_arith {t k d q : ℕ} (m : (Fin k → ZMod 2) → ℕ) (hm : ∀ y, 1 ≤ m y)
    (hsum : ∑ y, m y = 2 ^ t) (hdvd : ∀ y, 2 ^ (t + q) ∣ 2 ^ d * (3 ^ q * m y)) :
    q + k ≤ d := by
  have hcop : Nat.Coprime (2 ^ (t + q)) (3 ^ q) := Nat.Coprime.pow _ _ (by norm_num)
  have hle : ∀ y, 2 ^ (t + q) ≤ 2 ^ d * m y := by
    intro y
    have h1 : 2 ^ (t + q) ∣ 3 ^ q * (2 ^ d * m y) := by
      have h0 := hdvd y
      rwa [mul_left_comm] at h0
    have h2 : 2 ^ (t + q) ∣ 2 ^ d * m y := hcop.dvd_of_dvd_mul_left h1
    exact Nat.le_of_dvd (Nat.mul_pos (by positivity) (hm y)) h2
  have hsum2 : 2 ^ k * 2 ^ (t + q) ≤ 2 ^ d * 2 ^ t := by
    calc 2 ^ k * 2 ^ (t + q) = ∑ _y : Fin k → ZMod 2, 2 ^ (t + q) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
            smul_eq_mul]
      _ ≤ ∑ y, 2 ^ d * m y := Finset.sum_le_sum fun y _ => hle y
      _ = 2 ^ d * 2 ^ t := by rw [← Finset.mul_sum, hsum]
  rw [← pow_add, ← pow_add] at hsum2
  have h3 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hsum2
  omega

theorem lower {t k d : ℕ} (H : Fin t → Finset (Fin 3 × Fin 3))
    (L : (Fin t → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2))
    (full : Finset (Fin t)) (hfull : ∀ i, i ∈ full ↔ H i = Finset.univ)
    (hb : ∀ i (b : ZMod 2), ∃ σ : Equiv.Perm (Fin 3), (∀ r, (r, σ r) ∈ H i) ∧ sgn σ = b)
    (hs : Function.Surjective L)
    (hu : ∃ u : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2, ∀ i ∈ full, u (L (Pi.single i 1)) = 1)
    (ask : (i : Fin d) → (Fin i.val → ZMod 2) → Finset (Fin t × (Fin 3 × Fin 3)))
    (out : (Fin d → ZMod 2) → (Fin k → ZMod 2))
    (hc : Correct H L ask out) :
    full.card + k ≤ d := by
  obtain ⟨u, hu⟩ := hu
  choose pick hpickL hpickS using hb
  have hne : ∀ i, pick i 0 ≠ pick i 1 := by
    intro i h
    have h0 := hpickS i 0
    rw [h, hpickS i 1] at h0
    exact absurd h0 (by decide)
  let D : Fin t → Finset (Equiv.Perm (Fin 3)) := fun i =>
    if i ∈ full then Finset.univ else {pick i 0, pick i 1}
  have hDf : ∀ i ∈ full, D i = Finset.univ := fun i hi => ite_eq_left hi
  have hDo : ∀ i ∉ full, D i = {pick i 0, pick i 1} := fun i hi => ite_eq_right hi
  have hDp : ∀ i ∉ full, (D i).card = 2 := fun i hi => by
    rw [hDo i hi]
    exact Finset.card_pair (hne i)
  have hDp' : ∀ i ∉ full, ∀ b : ZMod 2, ((D i).filter (fun σ => sgn σ = b)).card = 1 := by
    intro i hi b
    rw [Finset.card_eq_one]
    refine ⟨pick i b, ?_⟩
    rw [hDo i hi]
    ext σ
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hσ⟩
      · rw [hpickS] at hσ
        subst hσ
        rfl
      · rw [hpickS] at hσ
        subst hσ
        rfl
    · rintro rfl
      refine ⟨?_, hpickS i b⟩
      rcases zmod2_cases b with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hDl : ∀ π ∈ Fintype.piFinset D, Legal H π := by
    intro π hπ i r
    have hi := Fintype.mem_piFinset.mp hπ i
    by_cases hf : i ∈ full
    · rw [(hfull i).1 hf]
      exact Finset.mem_univ _
    · rw [hDo i hf, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with h | h
      · rw [h]
        exact hpickL i 0 r
      · rw [h]
        exact hpickL i 1 r
  have hdvd : ∀ y : Fin k → ZMod 2, 2 ^ (t + full.card) ∣ 2 ^ d * (3 ^ full.card *
      ((Finset.univ : Finset (Fin t → ZMod 2)).filter (fun v => L v = y)).card) := by
    intro y
    have h1 := Fibre.fibre_dvd H L full D hDf hDp hDl u hu ask out hc y
    rw [box_target_card full D hDf hDp' L y] at h1
    exact_mod_cast h1
  refine depth_arith
    (fun y => ((Finset.univ : Finset (Fin t → ZMod 2)).filter (fun v => L v = y)).card)
    (fun y => ?_) ?_ hdvd
  · obtain ⟨v, hv⟩ := hs y
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  · rw [← Finset.card_eq_sum_card_fiberwise (fun v _ => Finset.mem_univ (L v)),
      Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

end Lower

end PEqualNP.Outside.L_pcx_605

theorem PEqualNP.Outside.L_pcx_605 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (t k d : ℕ),
  let F := ZMod 2
  let E := Fin t × (Fin 3 × Fin 3)
  let S := Fin t → Equiv.Perm (Fin 3)
  ∀ (H : Fin t → Finset (Fin 3 × Fin 3))
    (L : (Fin t → F) →ₗ[F] (Fin k → F)),
    let legal := fun (i : Fin t) (σ : Equiv.Perm (Fin 3)) => ∀ r, (r, σ r) ∈ H i
    let signBit := fun (σ : Equiv.Perm (Fin 3)) => if (Equiv.Perm.sign σ : ℤ) = -1 then (1 : F) else 0
    let full := (Finset.univ : Finset (Fin t)).filter (fun i => H i = Finset.univ)
    let read := fun (M : Finset E) (π : S) =>
      if (M.filter (fun e => π e.1 e.2.1 = e.2.2)).card % 2 = 1 then (1 : F) else 0
    let target := fun (π : S) => L (fun i => signBit (π i))
    let past := fun (a : Fin d → F) (i : Fin d) (j : Fin i.val) =>
      a ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
    (∀ i b, ∃ σ, legal i σ ∧ signBit σ = b) → Function.Surjective L →
    (∃ u : (Fin k → F) →ₗ[F] F, ∀ i ∈ full,
      u (L (fun j => if j = i then 1 else 0)) = 1) →
    ((∃ (ask : (i : Fin d) → (Fin i.val → F) → Finset E)
        (out : (Fin d → F) → (Fin k → F)), ∀ (π : S) (a : Fin d → F),
        (∀ i, legal i (π i)) → (∀ i, a i = read (ask i (past a i)) π) →
        out a = target π) ↔ full.card + k ≤ d) ∧
    ∃ (N : (Fin t → F) → Fin k → Finset E) (c : (Fin t → F) → Fin k → F),
      ∀ π : S, (∀ i, legal i (π i)) →
      let a := fun i => if i ∈ full ∧ π i 0 = 1 then (1 : F) else 0
      ∀ j, target π j = c a j + read (N a j) π) := by
  intro t k d F E S H L legal signBit full read target past hb hs hu
  have hfull : ∀ i, i ∈ full ↔ H i = Finset.univ := fun i =>
    PEqualNP.Outside.L_pcx_605.mem_filter_univ_iff _ _ i
  have hsb : ∀ σ, signBit σ = PEqualNP.Outside.L_pcx_605.sgn σ := fun σ =>
    PEqualNP.Outside.L_pcx_605.sgn_bridge _ _ σ _
  have hrd : ∀ (M : Finset E) (π : S), read M π = PEqualNP.Outside.L_pcx_605.rd M π :=
    fun M π => PEqualNP.Outside.L_pcx_605.rd_bridge M π _ _
  have htg : ∀ π : S, target π = L (fun i => PEqualNP.Outside.L_pcx_605.sgn (π i)) :=
    fun π => congrArg L (funext fun i => hsb (π i))
  have hb' : ∀ i (b : ZMod 2), ∃ σ : Equiv.Perm (Fin 3),
      (∀ r, (r, σ r) ∈ H i) ∧ PEqualNP.Outside.L_pcx_605.sgn σ = b := fun i b =>
    (hb i b).imp fun σ hσ => ⟨hσ.1, (hsb σ).symm.trans hσ.2⟩
  have hu' : ∃ u : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2, ∀ i ∈ full,
      u (L (Pi.single i 1)) = 1 :=
    PEqualNP.Outside.L_pcx_605.hu_bridge L full _ hu fun i =>
      PEqualNP.Outside.L_pcx_605.single_bridge i (fun j => Classical.propDecidable (j = i))
  refine ⟨⟨?_, ?_⟩, PEqualNP.Outside.L_pcx_605.TwoBatch.Nmask H L, fun _ _ => 0, ?_⟩
  · rintro ⟨ask, out, h⟩
    exact PEqualNP.Outside.L_pcx_605.Lower.lower H L full hfull hb' hs hu' ask out
      (fun π a hπ ha => (h π a hπ (fun i => (ha i).trans (hrd _ _).symm)).trans (htg π))
  · intro hd
    obtain ⟨ask, out, h⟩ := PEqualNP.Outside.L_pcx_605.Upper.upper H L full hfull hd
    exact ⟨ask, out, fun π a hπ ha =>
      (h π a hπ (fun i => (ha i).trans (hrd _ _))).trans (htg π).symm⟩
  · intro π hπ a j
    have ha : ∀ i, H i = Finset.univ → (a i = 1 ↔ π i 0 = 1) := fun i hi =>
      (PEqualNP.Outside.L_pcx_605.ite_one_zero_eq_one _).trans
        ⟨fun h => h.2, fun h => ⟨(hfull i).2 hi, h⟩⟩
    calc target π j = L (fun i => PEqualNP.Outside.L_pcx_605.sgn (π i)) j := congrFun (htg π) j
      _ = PEqualNP.Outside.L_pcx_605.rd (PEqualNP.Outside.L_pcx_605.TwoBatch.Nmask H L a j) π :=
          PEqualNP.Outside.L_pcx_605.TwoBatch.two_batch H L π hπ a ha j
      _ = 0 + read (PEqualNP.Outside.L_pcx_605.TwoBatch.Nmask H L a j) π := by
          rw [hrd, zero_add]
