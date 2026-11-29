import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_lib_1814

open Finset Module

private theorem z2 (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private theorem nat_mod2_one (m : ℕ) : m % 2 = 1 ↔ (m : ZMod 2) = 1 := by
  have h := ZMod.natCast_eq_natCast_iff' m 1 2
  rw [Nat.cast_one] at h
  exact ⟨fun h1 => h.2 (by omega), fun h1 => by have := h.1 h1; omega⟩

private theorem nat_mod2_zero (m : ℕ) : m % 2 = 0 ↔ (m : ZMod 2) = 0 := by
  have h := ZMod.natCast_eq_natCast_iff' m 0 2
  rw [Nat.cast_zero] at h
  exact ⟨fun h1 => h.2 (by omega), fun h1 => by have := h.1 h1; omega⟩

private theorem nat_mod2_eq (a b : ℕ) : a % 2 = b % 2 ↔ (a : ZMod 2) + (b : ZMod 2) = 0 := by
  rw [← ZMod.natCast_eq_natCast_iff', ← sub_eq_zero, CharTwo.sub_eq_add]

private def ind {α : Type} [DecidableEq α] (P : Finset α) : α → ZMod 2 :=
  fun x => if x ∈ P then 1 else 0

private def supp {α : Type} [Fintype α] (p : α → ZMod 2) : Finset α :=
  univ.filter (fun x => p x = 1)

private theorem mem_supp {α : Type} [Fintype α] (p : α → ZMod 2) (x : α) :
    x ∈ supp p ↔ p x = 1 := by
  simp [supp]

private theorem ind_supp {α : Type} [Fintype α] [DecidableEq α] (p : α → ZMod 2) :
    ind (supp p) = p := by
  funext x
  rcases z2 (p x) with h | h
  · simp [ind, mem_supp, h]
  · simp [ind, mem_supp, h]

private theorem supp_ind {α : Type} [Fintype α] [DecidableEq α] (P : Finset α) :
    supp (ind P) = P := by
  ext x
  rw [mem_supp]
  by_cases h : x ∈ P
  · simp [ind, h]
  · simp [ind, h]

private theorem card_inter_cast {α : Type} [Fintype α] [DecidableEq α] (P Q : Finset α) :
    (((P ∩ Q).card : ℕ) : ZMod 2) = ∑ x, ind P x * ind Q x := by
  have h : ∀ x, ind P x * ind Q x = if x ∈ P ∩ Q then 1 else 0 := by
    intro x; by_cases h1 : x ∈ P <;> by_cases h2 : x ∈ Q <;> simp [ind, h1, h2]
  simp only [h, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem cnt {ι : Type} (I : Finset ι) (f : ι → ℕ) (T : ℕ) :
    ∑ u ∈ range T, (I.filter (fun i => u < f i)).card = ∑ i ∈ I, min (f i) T := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.card_filter]
  have : (range T).filter (fun u => u < f i) = range (min (f i) T) := by
    ext u; simp only [mem_filter, mem_range]; omega
  rw [this, Finset.card_range]

private theorem range_split (s : ℕ) (hs : 1 ≤ s) (g : ℕ → ℕ) :
    ∑ u ∈ range (s + 1), g u = g 0 + g 1 + ∑ u ∈ Icc 2 s, g u := by
  have : range (s + 1) = insert 0 (insert 1 (Icc 2 s)) := by
    ext u; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [this, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  omega

private theorem greedy {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [DecidableEq V] (C : Finset V) (w : V → ℕ) (T : ℕ)
    (hT : ∀ v ∈ C, w v ≤ T) :
    ∃ B : Finset V, B ⊆ C ∧ LinearIndepOn K id (B : Set V) ∧
      Submodule.span K (B : Set V) = Submodule.span K (C : Set V) ∧
      ∀ u, finrank K (Submodule.span K ((C.filter (fun v => w v ≤ u) : Finset V) : Set V))
        ≤ (B.filter (fun v => w v ≤ u)).card := by
  have Q : ∀ t, ∃ B : Finset V, B ⊆ C.filter (fun v => w v < t) ∧
      LinearIndepOn K id (B : Set V) ∧
      ((C.filter (fun v => w v < t) : Finset V) : Set V) ⊆ Submodule.span K (B : Set V) ∧
      ∀ u < t, finrank K (Submodule.span K ((C.filter (fun v => w v ≤ u) : Finset V) : Set V))
        ≤ (B.filter (fun v => w v ≤ u)).card := by
    intro t
    induction t with
    | zero =>
      refine ⟨∅, by simp, ?_, by simp, by intro u hu; omega⟩
      rw [Finset.coe_empty]; exact linearIndepOn_empty K id
    | succ t ih =>
      obtain ⟨B, hBC, hBi, _, hBc⟩ := ih
      have hsub : (B : Set V) ⊆ ((C.filter (fun v => w v < t + 1) : Finset V) : Set V) := by
        intro v hv
        have := hBC hv
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_filter] at this ⊢
        exact ⟨this.1, by omega⟩
      obtain ⟨b, hbt, hBb, htb, hbi⟩ := exists_linearIndepOn_id_extension hBi hsub
      have hbfin : b.Finite := (Finset.finite_toSet _).subset hbt
      have hmem : ∀ v ∈ hbfin.toFinset, v ∈ C ∧ w v < t + 1 := by
        intro v hv
        have := hbt (hbfin.mem_toFinset.1 hv)
        simpa only [Finset.coe_filter, Set.mem_ofPred_eq] using this
      refine ⟨hbfin.toFinset, ?_, ?_, ?_, ?_⟩
      · intro v hv
        exact Finset.mem_filter.2 (hmem v hv)
      · rwa [Set.Finite.coe_toFinset]
      · rwa [Set.Finite.coe_toFinset]
      · intro u hu
        rcases Nat.lt_succ_iff_lt_or_eq.1 hu with h | rfl
        · refine le_trans (hBc u h) (Finset.card_le_card ?_)
          intro v hv
          rw [mem_filter] at hv ⊢
          exact ⟨hbfin.mem_toFinset.2 (hBb hv.1), hv.2⟩
        · have e1 : hbfin.toFinset.filter (fun v => w v ≤ u) = hbfin.toFinset :=
            Finset.filter_true_of_mem (fun v hv => by have := (hmem v hv).2; omega)
          have hbi' : LinearIndepOn K id ((hbfin.toFinset : Finset V) : Set V) := by
            rwa [Set.Finite.coe_toFinset]
          rw [e1, ← finrank_span_finset_eq_card hbi']
          apply Submodule.finrank_mono
          rw [Set.Finite.coe_toFinset]
          apply Submodule.span_le.2
          intro v hv
          apply htb
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hv ⊢
          exact ⟨hv.1, by omega⟩
  obtain ⟨B, hBC, hBi, hBs, hBc⟩ := Q (T + 1)
  have hCe : C.filter (fun v => w v < T + 1) = C :=
    Finset.filter_true_of_mem (fun v hv => by have := hT v hv; omega)
  rw [hCe] at hBC hBs
  have hsp : Submodule.span K (B : Set V) = Submodule.span K (C : Set V) :=
    le_antisymm (Submodule.span_mono (by exact_mod_cast hBC)) (Submodule.span_le.2 hBs)
  refine ⟨B, hBC, hBi, hsp, ?_⟩
  intro u
  by_cases hu : u < T + 1
  · exact hBc u hu
  · have e1 : B.filter (fun v => w v ≤ u) = B :=
      Finset.filter_true_of_mem (fun v hv => by have := hT v (hBC hv); omega)
    rw [e1, ← finrank_span_finset_eq_card hBi, hsp]
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    intro v hv
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hv
    exact hv.1

private theorem finrank_map_ker {K V V' : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup V'] [Module K V'] (f : V →ₗ[K] V')
    (S : Submodule K V) (h : LinearMap.ker f ≤ S) :
    finrank K S = finrank K (S.map f) + finrank K (LinearMap.ker f) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  have h2 : LinearMap.range (f.domRestrict S) = S.map f := by
    rw [LinearMap.domRestrict, LinearMap.range_comp, Submodule.range_subtype]
  have h3 : finrank K (LinearMap.ker (f.domRestrict S)) = finrank K (LinearMap.ker f) := by
    rw [LinearMap.domRestrict, LinearMap.ker_comp]
    exact (Submodule.comapSubtypeEquivOfLe h).finrank_eq
  rw [h2, h3] at h1; omega

private def Kp {n h : ℕ} (w : Fin h → Fin n → ZMod 2) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.ker (Matrix.mulVecLin (Matrix.of w))

private theorem mem_Kp {n h : ℕ} (w : Fin h → Fin n → ZMod 2) (u : Fin n → ZMod 2) :
    u ∈ Kp w ↔ ∀ j, ∑ x, w j x * u x = 0 := by
  simp [Kp, LinearMap.mem_ker, funext_iff, Matrix.mulVec, dotProduct]

private theorem finrank_Kp {n h : ℕ} (w : Fin h → Fin n → ZMod 2) :
    finrank (ZMod 2) (Kp w) + finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range w)) = n := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (Matrix.of w))
  have h2 : finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin (Matrix.of w))) =
      finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range w)) :=
    Matrix.rank_eq_finrank_span_row (Matrix.of w)
  rw [h2, Module.finrank_fin_fun] at h1
  unfold Kp; omega

private theorem exact_iff {n h : ℕ} (A W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (Dl : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (e : Fin n → ZMod 2) (s : ℕ)
    (he : e ≠ 0) (hker : LinearMap.ker Dl = Submodule.span (ZMod 2) {e})
    (hA : finrank (ZMod 2) A = s + 1) (hW : finrank (ZMod 2) W + s = n)
    (hAW : ∀ p, p ∈ W ↔ ∀ u ∈ A, ∑ x, Dl p x * u x = 0) (p : Fin h → Fin n → ZMod 2) :
    Kp (fun j => Dl (p j)) = A ↔
      (∀ j, p j ∈ W) ∧ W ≤ Submodule.span (ZMod 2) (insert e (Set.range p)) := by
  have hDe : Dl e = 0 := by
    have : e ∈ LinearMap.ker Dl := by rw [hker]; exact Submodule.mem_span_singleton_self e
    exact this
  have heW : e ∈ W := by
    rw [hAW]; intro u _
    simp [hDe]
  have hkS : LinearMap.ker Dl ≤ Submodule.span (ZMod 2) (insert e (Set.range p)) := by
    rw [hker, Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span (Set.mem_insert _ _)
  have h1 := finrank_map_ker Dl _ hkS
  have h2 : finrank (ZMod 2) (LinearMap.ker Dl) = 1 := by
    rw [hker]; exact finrank_span_singleton he
  have h3 : (Submodule.span (ZMod 2) (insert e (Set.range p))).map Dl =
      Submodule.span (ZMod 2) (Set.range (fun j => Dl (p j))) := by
    rw [Submodule.map_span, Set.image_insert_eq, hDe, Submodule.span_insert_zero,
      ← Set.range_comp]
    rfl
  have h4 := finrank_Kp (fun j => Dl (p j))
  rw [h3, h2] at h1
  have hSW : (∀ j, p j ∈ W) → Submodule.span (ZMod 2) (insert e (Set.range p)) ≤ W := by
    intro hp
    refine Submodule.span_le.2 ?_
    rintro v (rfl | ⟨j, rfl⟩)
    · exact heW
    · exact hp j
  constructor
  · intro hK
    have hp : ∀ j, p j ∈ W := by
      intro j; rw [hAW]; intro u hu; rw [← hK] at hu; exact (mem_Kp _ _).1 hu j
    refine ⟨hp, ?_⟩
    have : Submodule.span (ZMod 2) (insert e (Set.range p)) = W :=
      Submodule.eq_of_le_of_finrank_eq (hSW hp) (by rw [hK] at h4; omega)
    exact this.ge
  · rintro ⟨hp, hWS⟩
    have hSW' : Submodule.span (ZMod 2) (insert e (Set.range p)) = W := le_antisymm (hSW hp) hWS
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · intro u hu; rw [mem_Kp]; intro j; exact (hAW (p j)).1 (hp j) u hu
    · rw [hSW'] at h1; omega

private theorem span_induct {α : Type} [Fintype α] [DecidableEq α] (X S : Submodule (ZMod 2) (α → ZMod 2))
    (hstep : ∀ p ∈ X, p ≠ 0 → ∃ q ∈ S, q ≠ 0 ∧ (∀ x, q x = 1 → p x = 1) ∧ p + q ∈ X) :
    X ≤ S := by
  have key : ∀ m (p : α → ZMod 2), (supp p).card ≤ m → p ∈ X → p ∈ S := by
    intro m
    induction m with
    | zero =>
      intro p hp _
      have : p = 0 := by
        funext x
        rcases z2 (p x) with h | h
        · exact h
        · exfalso
          have hx : x ∈ supp p := (mem_supp p x).2 h
          rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hp)] at hx
          exact absurd hx (Finset.notMem_empty x)
      rw [this]; exact S.zero_mem
    | succ m ih =>
      intro p hp hpX
      by_cases h0 : p = 0
      · rw [h0]; exact S.zero_mem
      obtain ⟨q, hqS, hq0, hqp, hpq⟩ := hstep p hpX h0
      have hlt : (supp (p + q)).card < (supp p).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · obtain ⟨x, hx⟩ : ∃ x, q x = 1 := by
            by_contra hne
            push Not at hne
            apply hq0; funext x
            rcases z2 (q x) with h | h
            · exact h
            · exact absurd h (hne x)
          refine ⟨x, (mem_supp p x).2 (hqp x hx), ?_⟩
          rw [mem_supp, Pi.add_apply, hqp x hx, hx]; decide
        · intro x hx
          rw [mem_supp] at hx ⊢
          rcases z2 (q x) with h | h
          · rw [Pi.add_apply, h, add_zero] at hx; exact hx
          · exact hqp x h
      have h1 : p + q ∈ S := ih (p + q) (by omega) hpq
      have h2 : p = (p + q) + q := by
        funext x
        simp only [Pi.add_apply]
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rw [h2]; exact S.add_mem h1 hqS
  intro p hp; exact key _ p le_rfl hp

private theorem span_F2 {ι M : Type} [AddCommGroup M] [Module (ZMod 2) M] [DecidableEq ι]
    (gens : Finset ι) (f : ι → M) (x : M)
    (hx : x ∈ Submodule.span (ZMod 2) (f '' (gens : Set ι))) :
    ∃ Y ⊆ gens, x = ∑ S ∈ Y, f S := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination (ZMod 2)).1 hx
  refine ⟨l.support, by simpa [Finsupp.mem_supported] using hl, ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rcases z2 (l S) with h | h
  · exact absurd h (Finsupp.mem_support_iff.1 hS)
  · rw [h, one_smul]

section concrete
variable {n s : ℕ}

private def dlt (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) :
    Fin n → Finset (Fin s) :=
  fun x => (F x \ F (σ.symm x)) ∪ (F (σ.symm x) \ F x)

private theorem ind_dlt (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) (x : Fin n) :
    ind (dlt σ F x) = ind (F x) + ind (F (σ.symm x)) := by
  funext i
  simp only [ind, dlt, Finset.mem_union, Finset.mem_sdiff, Pi.add_apply]
  by_cases h1 : i ∈ F x <;> by_cases h2 : i ∈ F (σ.symm x) <;> simp [h1, h2] <;> decide

private def Dl (σ : Equiv.Perm (Fin n)) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
  LinearMap.id + LinearMap.funLeft (ZMod 2) (ZMod 2) σ

private theorem Dl_apply (σ : Equiv.Perm (Fin n)) (p : Fin n → ZMod 2) (x : Fin n) :
    Dl σ p x = p x + p (σ x) := rfl

private def Phi (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin s → ZMod 2) :=
  Fintype.linearCombination (ZMod 2) (fun x => ind (dlt σ F x))

private theorem Phi_apply (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s))
    (p : Fin n → ZMod 2) (i : Fin s) : Phi σ F p i = ∑ x, p x * ind (dlt σ F x) i := by
  simp [Phi, Fintype.linearCombination_apply]

private def alpha (F : Fin n → Finset (Fin s)) :
    ((Fin s → ZMod 2) × ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun ab := fun x => ∑ i, ind (F x) i * ab.1 i + ab.2
  map_add' a b := by
    funext x
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c a := by
    funext x
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring

private theorem alpha_apply (F : Fin n → Finset (Fin s)) (a : Fin s → ZMod 2) (b : ZMod 2)
    (x : Fin n) : alpha F (a, b) x = ∑ i, ind (F x) i * a i + b := rfl

private theorem dot_Dl_alpha (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s))
    (p : Fin n → ZMod 2) (a : Fin s → ZMod 2) (b : ZMod 2) :
    ∑ x, Dl σ p x * alpha F (a, b) x = ∑ i, a i * Phi σ F p i := by
  have h1 : ∑ x, p (σ x) * alpha F (a, b) x = ∑ x, p x * alpha F (a, b) (σ.symm x) := by
    rw [← Equiv.sum_comp σ (fun x => p x * alpha F (a, b) (σ.symm x))]
    simp
  have h2 : ∀ x, alpha F (a, b) x + alpha F (a, b) (σ.symm x) =
      ∑ i, ind (dlt σ F x) i * a i := by
    intro x
    rw [alpha_apply, alpha_apply]
    have : ∀ i, ind (dlt σ F x) i * a i =
        ind (F x) i * a i + ind (F (σ.symm x)) i * a i := by
      intro i; rw [ind_dlt, Pi.add_apply, add_mul]
    simp only [this, Finset.sum_add_distrib]
    have hb := CharTwo.add_self_eq_zero b
    linear_combination hb
  calc ∑ x, Dl σ p x * alpha F (a, b) x
      = ∑ x, p x * alpha F (a, b) x + ∑ x, p (σ x) * alpha F (a, b) x := by
        simp only [Dl_apply, add_mul, Finset.sum_add_distrib]
    _ = ∑ x, p x * (∑ i, ind (dlt σ F x) i * a i) := by
        rw [h1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [← mul_add, h2]
    _ = ∑ i, a i * Phi σ F p i := by
        simp only [Phi_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun x _ => ?_))
        ring

private def Asub (F : Fin n → Finset (Fin s)) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.range (alpha F)

private theorem finrank_A (F : Fin n → Finset (Fin s)) (hF : Function.Surjective F) :
    finrank (ZMod 2) (Asub F) = s + 1 := by
  have hinj : Function.Injective (alpha F) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, b⟩ hab
    have hx : ∀ x, ∑ i, ind (F x) i * a i + b = 0 := fun x => congrFun hab x
    obtain ⟨x0, hx0⟩ := hF ∅
    have hb : b = 0 := by
      have := hx x0
      rw [hx0] at this
      simpa [ind] using this
    have ha : a = 0 := by
      funext i
      obtain ⟨x, hxi⟩ := hF {i}
      have := hx x
      rw [hxi, hb, add_zero] at this
      simpa [ind] using this
    rw [ha, hb]; rfl
  unfold Asub
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_fin_fun,
    Module.finrank_self]

private def Wsub (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.ker (Phi σ F)

private theorem mem_W (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s))
    (p : Fin n → ZMod 2) : p ∈ Wsub σ F ↔ Phi σ F p = 0 := LinearMap.mem_ker

private theorem hAW (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s))
    (p : Fin n → ZMod 2) :
    p ∈ Wsub σ F ↔ ∀ u ∈ Asub F, ∑ x, Dl σ p x * u x = 0 := by
  constructor
  · rintro hp u ⟨⟨a, b⟩, rfl⟩
    rw [dot_Dl_alpha, (mem_W σ F p).1 hp]; simp
  · intro h
    rw [mem_W]
    funext i
    have := h (alpha F (Pi.single i 1, 0)) ⟨_, rfl⟩
    rw [dot_Dl_alpha] at this
    simpa [Pi.single_apply] using this

private theorem Phi_single (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) (x : Fin n) :
    Phi σ F (ind {x}) = ind (dlt σ F x) := by
  funext i; rw [Phi_apply]
  rw [Finset.sum_eq_single x]
  · simp [ind]
  · intro y _ hy; simp [ind, hy]
  · intro h; exact absurd (mem_univ x) h

private theorem Phi_surj (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s))
    (hF : Function.Surjective F) (htr : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y) :
    LinearMap.range (Phi σ F) = ⊤ := by
  have tele : ∀ (j : ℕ) (x : Fin n),
      ind (F ((σ^[j]) x)) + ind (F x) ∈ LinearMap.range (Phi σ F) := by
    intro j x
    induction j with
    | zero =>
      have : ind (F ((σ^[0]) x)) + ind (F x) = 0 := by
        funext i
        simp only [Function.iterate_zero, id_eq, Pi.add_apply, Pi.zero_apply]
        exact CharTwo.add_self_eq_zero _
      rw [this]; exact Submodule.zero_mem _
    | succ j ih =>
      have h1 : ind (F ((σ^[j + 1]) x)) + ind (F x) =
          Phi σ F (ind {(σ^[j + 1]) x}) + (ind (F ((σ^[j]) x)) + ind (F x)) := by
        rw [Phi_single, ind_dlt, Function.iterate_succ_apply', Equiv.symm_apply_apply]
        funext i
        simp only [Pi.add_apply]
        have := CharTwo.add_self_eq_zero (ind (F ((σ^[j]) x)) i)
        linear_combination -this
      rw [h1]
      exact Submodule.add_mem _ ⟨_, rfl⟩ ih
  rw [eq_top_iff]
  intro c _
  obtain ⟨x0, hx0⟩ := hF ∅
  obtain ⟨y, hy⟩ := hF (supp c)
  obtain ⟨j, hj⟩ := htr x0 y
  have := tele j x0
  rw [hj, hy, hx0, ind_supp] at this
  have h0 : ind (∅ : Finset (Fin s)) = 0 := by funext i; simp [ind]
  rwa [h0, add_zero] at this

private theorem finrank_W (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s))
    (hF : Function.Surjective F) (htr : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y) :
    finrank (ZMod 2) (Wsub σ F) + s = n := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Phi σ F)
  rw [Phi_surj σ F hF htr, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
  unfold Wsub; omega

private theorem Dl_one (σ : Equiv.Perm (Fin n)) : Dl σ (1 : Fin n → ZMod 2) = 0 := by
  funext x; rw [Dl_apply]; exact CharTwo.add_self_eq_zero _

private theorem ker_Dl (σ : Equiv.Perm (Fin n)) (hn : 0 < n)
    (htr : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y) :
    LinearMap.ker (Dl σ) = Submodule.span (ZMod 2) {(1 : Fin n → ZMod 2)} := by
  apply le_antisymm
  · intro p hp
    have hp' : ∀ x, p x + p (σ x) = 0 := fun x => congrFun (LinearMap.mem_ker.1 hp) x
    have h1 : ∀ x, p (σ x) = p x := by
      intro x
      have := hp' x
      have h2 := CharTwo.add_self_eq_zero (p x)
      linear_combination this - h2
    have h2 : ∀ (j : ℕ) x, p ((σ^[j]) x) = p x := by
      intro j x
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', h1, ih]
    rw [Submodule.mem_span_singleton]
    refine ⟨p ⟨0, hn⟩, ?_⟩
    funext y
    obtain ⟨j, hj⟩ := htr ⟨0, hn⟩ y
    rw [← hj, h2]; simp
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact Dl_one σ

private theorem one_mem_W (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) :
    (1 : Fin n → ZMod 2) ∈ Wsub σ F := by
  rw [hAW]; intro u _; rw [Dl_one]; simp

private theorem bridge_left (σ : Equiv.Perm (Fin n)) (U P : Finset (Fin n)) :
    ((U ∩ P).card % 2 = ((U.image (fun x => σ x)) ∩ P).card % 2) ↔
      ∑ x, Dl σ (ind P) x * ind U x = 0 := by
  rw [nat_mod2_eq, card_inter_cast, card_inter_cast]
  have h1 : ∀ x, ind (U.image (fun x => σ x)) x = ind U (σ.symm x) := by
    intro x
    simp only [ind, Finset.mem_image]
    have : (∃ a ∈ U, σ a = x) ↔ σ.symm x ∈ U := by
      constructor
      · rintro ⟨a, ha, rfl⟩; simpa using ha
      · intro h; exact ⟨σ.symm x, h, by simp⟩
    simp only [this]
  have h2 : ∑ x, ind (U.image (fun x => σ x)) x * ind P x = ∑ x, ind U x * ind P (σ x) := by
    rw [← Equiv.sum_comp σ (fun x => ind (U.image (fun x => σ x)) x * ind P x)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [h1, Equiv.symm_apply_apply]
  rw [h2, ← Finset.sum_add_distrib]
  have : ∀ x, ind U x * ind P x + ind U x * ind P (σ x) = Dl σ (ind P) x * ind U x := by
    intro x; rw [Dl_apply]; ring
  simp only [this]

private theorem bridge_right (F : Fin n → Finset (Fin s)) (U : Finset (Fin n)) :
    (∃ (a : Finset (Fin s)) (b : Fin 2), ∀ x : Fin n,
      x ∈ U ↔ ((F x ∩ a).card + b.val) % 2 = 1) ↔ ind U ∈ Asub F := by
  have key : ∀ (a : Finset (Fin s)) (b : ZMod 2) (x : Fin n),
      alpha F (ind a, b) x = ((F x ∩ a).card : ZMod 2) + b := by
    intro a b x
    rw [card_inter_cast, alpha_apply]
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨(ind a, ((b.val : ℕ) : ZMod 2)), ?_⟩
    funext x
    rw [key, ← Nat.cast_add]
    by_cases hx : x ∈ U
    · rw [(nat_mod2_one _).1 ((hab x).1 hx)]; simp [ind, hx]
    · have hne : ¬ ((((F x ∩ a).card + b.val : ℕ) : ZMod 2) = 1) :=
        fun h => hx ((hab x).2 ((nat_mod2_one _).2 h))
      rcases z2 ((((F x ∩ a).card + b.val : ℕ)) : ZMod 2) with h | h
      · rw [h]; simp [ind, hx]
      · exact absurd h hne
  · rintro ⟨⟨a, b⟩, hab⟩
    refine ⟨supp a, ⟨ZMod.val b, ZMod.val_lt b⟩, ?_⟩
    intro x
    have h1 := congrFun hab x
    rw [← ind_supp a, key] at h1
    rw [nat_mod2_one, Nat.cast_add, ZMod.natCast_zmod_val, h1]
    simp [ind]

private theorem exactOn_iff (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) (h : ℕ)
    (P : Fin h → Finset (Fin n)) :
    (∀ U : Finset (Fin n),
      (∀ j, (U ∩ P j).card % 2 = ((U.image (fun x => σ x)) ∩ P j).card % 2) ↔
      ∃ (a : Finset (Fin s)) (b : Fin 2), ∀ x : Fin n,
        x ∈ U ↔ ((F x ∩ a).card + b.val) % 2 = 1) ↔
    Kp (fun j => Dl σ (ind (P j))) = Asub F := by
  constructor
  · intro hex
    ext u
    rw [← ind_supp u, mem_Kp, ← bridge_right, ← hex]
    exact forall_congr' (fun j => (bridge_left σ (supp u) (P j)).symm)
  · intro hK U
    rw [bridge_right, ← hK, mem_Kp]
    exact forall_congr' (fun j => bridge_left σ U (P j))

private theorem exists_one {α : Type} (p : α → ZMod 2) (h0 : p ≠ 0) : ∃ x, p x = 1 := by
  by_contra hne
  push Not at hne
  apply h0; funext x
  rcases z2 (p x) with h | h
  · exact h
  · exact absurd h (hne x)

private theorem ind_empty {α : Type} [DecidableEq α] : ind (∅ : Finset α) = 0 := by
  funext i; simp [ind]

private theorem ind_single_ne {α : Type} [DecidableEq α] (x : α) : ind ({x} : Finset α) ≠ 0 := by
  intro h; have := congrFun h x; simp [ind] at this

private theorem ind_single_one {α : Type} [DecidableEq α] (x y : α)
    (h : ind ({x} : Finset α) y = 1) : y = x := by
  by_contra hyx; simp [ind, hyx] at h

private theorem ind_pair {α : Type} [DecidableEq α] (x y : α) (hxy : y ≠ x) :
    ind ({x, y} : Finset α) = ind {x} + ind {y} := by
  funext z
  simp only [ind, Finset.mem_insert, Finset.mem_singleton, Pi.add_apply]
  by_cases h1 : z = x
  · subst h1
    have : ¬ z = y := fun h => hxy h.symm
    simp [this]
  · simp [h1]

private theorem supp_card_zero {α : Type} [Fintype α] [DecidableEq α] (p : α → ZMod 2)
    (h : (supp p).card = 0) : p = 0 := by
  rw [← ind_supp p, Finset.card_eq_zero.1 h, ind_empty]

private theorem one_ne_zero' (hn : 0 < n) : (1 : Fin n → ZMod 2) ≠ 0 := by
  intro h; have := congrFun h ⟨0, hn⟩; simp at this

private def Adm (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) (t : ℕ) :
    Set (Fin n → ZMod 2) :=
  {p | p ∈ Wsub σ F ∧ (p = 1 ∨ (supp p).card ≤ t)}

private def St (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) (t : ℕ) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) (Adm σ F t)

private theorem St_le_W (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) (t : ℕ) :
    St σ F t ≤ Wsub σ F :=
  Submodule.span_le.2 (fun _ hp => hp.1)

private theorem rho0 (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) (hn : 0 < n) :
    finrank (ZMod 2) (St σ F 0) = 1 := by
  have : St σ F 0 = Submodule.span (ZMod 2) {(1 : Fin n → ZMod 2)} := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro p ⟨_, rfl | hp⟩
      · exact Submodule.mem_span_singleton_self _
      · rw [supp_card_zero p (Nat.le_zero.1 hp)]; exact Submodule.zero_mem _
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨one_mem_W σ F, Or.inl rfl⟩
  rw [this]; exact finrank_span_singleton (one_ne_zero' hn)

private theorem ind_single_mem_Adm (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s))
    (x : Fin n) (hx : dlt σ F x = ∅) (t : ℕ) (ht : 1 ≤ t) : ind {x} ∈ Adm σ F t := by
  refine ⟨?_, Or.inr ?_⟩
  · rw [mem_W, Phi_single, hx, ind_empty]
  · rw [supp_ind]; simpa using ht

private theorem rho1 (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s))
    (hne : ∃ x, ¬ dlt σ F x = ∅) :
    finrank (ZMod 2) (St σ F 1) = (univ.filter (fun x : Fin n => dlt σ F x = ∅)).card + 1 := by
  classical
  obtain ⟨res, res_apply⟩ : ∃ res : (Fin n → ZMod 2) →ₗ[ZMod 2]
      ({x // ¬ dlt σ F x = ∅} → ZMod 2), ∀ p y, res p y = p y.1 :=
    ⟨LinearMap.funLeft (ZMod 2) (ZMod 2) (Subtype.val : {x // ¬ dlt σ F x = ∅} → Fin n),
      fun _ _ => rfl⟩
  have hsurj : Function.Surjective res := by
    intro g
    refine ⟨fun x => if hx : ¬ dlt σ F x = ∅ then g ⟨x, hx⟩ else 0, ?_⟩
    funext y
    rw [res_apply, dif_pos y.2]
  have hker : LinearMap.ker res ≤ St σ F 1 := by
    refine span_induct (LinearMap.ker res) (St σ F 1) ?_
    intro p hp h0
    obtain ⟨x, hx⟩ := exists_one p h0
    have hdx : dlt σ F x = ∅ := by
      by_contra hd
      have := congrFun (LinearMap.mem_ker.1 hp) ⟨x, hd⟩
      rw [res_apply] at this
      have h10 : (1 : ZMod 2) = 0 := by rw [← hx]; exact this
      exact absurd h10 (by decide)
    refine ⟨ind {x}, Submodule.subset_span (ind_single_mem_Adm σ F x hdx 1 le_rfl),
      ind_single_ne x, ?_, ?_⟩
    · intro y hy; rw [ind_single_one x y hy]; exact hx
    · refine Submodule.add_mem _ hp ?_
      rw [LinearMap.mem_ker]; funext y
      rw [res_apply]
      have : y.1 ≠ x := fun h => y.2 (h ▸ hdx)
      simp [ind, this]
  have hmap : (St σ F 1).map res = Submodule.span (ZMod 2) {res 1} := by
    unfold St
    rw [Submodule.map_span]
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨p, ⟨hpW, rfl | hp⟩, rfl⟩
      · exact Submodule.mem_span_singleton_self _
      · have : res p = 0 := by
          funext y
          rw [res_apply]
          rcases z2 (p y.1) with h | h
          · exact h
          · exfalso
            have hs1 : supp p = {y.1} :=
              Finset.eq_singleton_iff_unique_mem.2
                ⟨(mem_supp p _).2 h,
                  fun z hz => Finset.card_le_one.1 hp z hz y.1 ((mem_supp p _).2 h)⟩
            have hp1 : p = ind {y.1} := by rw [← hs1, ind_supp]
            rw [mem_W, hp1, Phi_single] at hpW
            apply y.2
            rw [← supp_ind (dlt σ F y.1), hpW]
            ext i; simp [supp]
        rw [this]; exact Submodule.zero_mem _
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨1, ⟨one_mem_W σ F, Or.inl rfl⟩, rfl⟩
  have hres1 : res 1 ≠ 0 := by
    obtain ⟨x, hx⟩ := hne
    intro h; have := congrFun h ⟨x, hx⟩; rw [res_apply] at this; simp at this
  have hk : finrank (ZMod 2) (LinearMap.ker res) =
      (univ.filter (fun x : Fin n => dlt σ F x = ∅)).card := by
    have h1 := LinearMap.finrank_range_add_finrank_ker res
    have h2 : LinearMap.range res = ⊤ := LinearMap.range_eq_top.2 hsurj
    rw [h2, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fin_fun,
      Fintype.card_subtype] at h1
    have h3 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun x => dlt σ F x = ∅)
    rw [Finset.card_univ, Fintype.card_fin] at h3
    omega
  have := finrank_map_ker res (St σ F 1) hker
  rw [hmap, finrank_span_singleton hres1, hk] at this
  omega

private def dirs (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) :
    Finset (Finset (Fin s)) :=
  (univ.image (dlt σ F)).erase ∅

private theorem mem_dirs (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s))
    (v : Finset (Fin s)) : v ∈ dirs σ F ↔ v ≠ ∅ ∧ ∃ x, dlt σ F x = v := by
  simp [dirs]

private def phi (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (↥(dirs σ F) → ZMod 2) :=
  LinearMap.pi (fun v : ↥(dirs σ F) => ∑ x ∈ univ.filter (fun x => dlt σ F x = v.1),
    (LinearMap.proj x : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2))

private theorem phi_apply (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s))
    (p : Fin n → ZMod 2) (v : ↥(dirs σ F)) :
    phi σ F p v = ∑ x ∈ univ.filter (fun x => dlt σ F x = v.1), p x := by
  simp [phi]

private def indd (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s))
    (L : Finset (Finset (Fin s))) : ↥(dirs σ F) → ZMod 2 :=
  fun v => if v.1 ∈ L then 1 else 0

private def Xl (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) :
    (↥(dirs σ F) → ZMod 2) →ₗ[ZMod 2] (Fin s → ZMod 2) :=
  Fintype.linearCombination (ZMod 2) (fun v : ↥(dirs σ F) => ind v.1)

private theorem Phi_eq (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s))
    (p : Fin n → ZMod 2) : Phi σ F p = Xl σ F (phi σ F p) := by
  unfold Phi Xl
  rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]
  have h1 : ∀ v : ↥(dirs σ F), phi σ F p v • ind v.1 =
      ∑ x ∈ univ.filter (fun x => dlt σ F x = v.1), p x • ind (dlt σ F x) := by
    intro v
    rw [phi_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [(Finset.mem_filter.1 hx).2]
  simp only [h1]
  have h2 : (∑ v : ↥(dirs σ F), ∑ x ∈ univ.filter (fun x => dlt σ F x = v.1),
      p x • ind (dlt σ F x)) =
      ∑ v ∈ dirs σ F, ∑ x ∈ univ.filter (fun x => dlt σ F x = v), p x • ind (dlt σ F x) :=
    Finset.sum_coe_sort (dirs σ F)
      (fun v => ∑ x ∈ univ.filter (fun x => dlt σ F x = v), p x • ind (dlt σ F x))
  have h3 : (∑ v : Finset (Fin s), ∑ x ∈ univ.filter (fun x => dlt σ F x = v),
      p x • ind (dlt σ F x)) = ∑ x, p x • ind (dlt σ F x) :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  rw [h2, ← h3]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v _ hv
  apply Finset.sum_eq_zero
  intro x hx
  have hxv := (Finset.mem_filter.1 hx).2
  have : v = ∅ := by
    by_contra hne
    exact hv ((mem_dirs σ F v).2 ⟨hne, x, hxv⟩)
  rw [hxv, this, ind_empty, smul_zero]

private theorem zeroSum_iff (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s))
    (L : Finset (Finset (Fin s))) (hL : L ⊆ dirs σ F) :
    (∀ j : Fin s, (L.filter (fun v => j ∈ v)).card % 2 = 0) ↔ Xl σ F (indd σ F L) = 0 := by
  have key : ∀ j, Xl σ F (indd σ F L) j = ((L.filter (fun v => j ∈ v)).card : ZMod 2) := by
    intro j
    unfold Xl
    rw [Fintype.linearCombination_apply, Finset.sum_apply]
    have h2 : (∑ v : ↥(dirs σ F), (indd σ F L v • ind v.1) j) =
        ∑ v ∈ dirs σ F, (if v ∈ L.filter (fun v => j ∈ v) then (1 : ZMod 2) else 0) := by
      rw [← Finset.sum_coe_sort (dirs σ F)
        (fun v => if v ∈ L.filter (fun v => j ∈ v) then (1 : ZMod 2) else 0)]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      simp only [indd, ind, Pi.smul_apply, smul_eq_mul, Finset.mem_filter]
      by_cases h1 : v.1 ∈ L <;> by_cases h2 : j ∈ v.1 <;> simp [h1, h2]
    rw [h2, Finset.sum_boole]
    congr 2
    ext v; simp only [Finset.mem_filter]; constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨hL h.1, h⟩
  constructor
  · intro h; funext j; rw [key]; exact (nat_mod2_zero _).1 (h j)
  · intro h j; rw [nat_mod2_zero, ← key, h]; rfl

private theorem indd_sum (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s))
    (Y : Finset (Finset (Finset (Fin s)))) (v : ↥(dirs σ F)) :
    (∑ S ∈ Y, indd σ F S) v = ((Y.filter (fun S => v.1 ∈ S)).card : ZMod 2) := by
  rw [Finset.sum_apply]; simp only [indd]; rw [Finset.sum_boole]

private theorem Lset_iff (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s))
    (gens : Finset (Finset (Finset (Fin s)))) (L : Finset (Finset (Fin s))) :
    (∃ Y ∈ gens.powerset, ∀ v ∈ dirs σ F,
      (v ∈ L ↔ (Y.filter (fun S => v ∈ S)).card % 2 = 1)) ↔
      indd σ F L ∈ Submodule.span (ZMod 2) ((indd σ F) '' (gens : Set _)) := by
  have key : ∀ Y : Finset (Finset (Finset (Fin s))),
      (∀ v ∈ dirs σ F, (v ∈ L ↔ (Y.filter (fun S => v ∈ S)).card % 2 = 1)) ↔
        indd σ F L = ∑ S ∈ Y, indd σ F S := by
    intro Y
    constructor
    · intro h; funext v
      rw [indd_sum]
      have := h v.1 v.2
      rw [nat_mod2_one] at this
      by_cases hv : v.1 ∈ L
      · rw [this.1 hv]; simp [indd, hv]
      · rcases z2 ((Y.filter (fun S => v.1 ∈ S)).card : ZMod 2) with h0 | h1
        · rw [h0]; simp [indd, hv]
        · exact absurd (this.2 h1) hv
    · intro h v hv
      have := congrFun h ⟨v, hv⟩
      rw [indd_sum] at this
      rw [nat_mod2_one, ← this]
      simp [indd]
  constructor
  · rintro ⟨Y, hY, hv⟩
    rw [(key Y).1 hv]
    exact Submodule.sum_mem _
      (fun S hS => Submodule.subset_span ⟨S, Finset.mem_powerset.1 hY hS, rfl⟩)
  · intro h
    obtain ⟨Y, hY, hx⟩ := span_F2 gens (indd σ F) _ h
    exact ⟨Y, Finset.mem_powerset.2 hY, (key Y).2 hx⟩

private theorem indd_sset (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s))
    (g : ↥(dirs σ F) → ZMod 2) : ∃ L ⊆ dirs σ F, indd σ F L = g := by
  refine ⟨(univ.filter (fun v : ↥(dirs σ F) => g v = 1)).image Subtype.val, ?_, ?_⟩
  · intro v hv; obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hv; exact w.2
  · funext v
    have hm : (v.1 ∈ (univ.filter (fun v : ↥(dirs σ F) => g v = 1)).image Subtype.val) ↔
        g v = 1 := by
      constructor
      · intro h
        obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 h
        rw [← Subtype.ext hwv]; exact (Finset.mem_filter.1 hw).2
      · intro h; exact Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩
    simp only [indd, hm]
    rcases z2 (g v) with h | h <;> simp [h]

private theorem card_Lset (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s))
    (G : Submodule (ZMod 2) (↥(dirs σ F) → ZMod 2)) (Ls : Finset (Finset (Finset (Fin s))))
    (hLs : ∀ L, L ∈ Ls ↔ L ⊆ dirs σ F ∧ indd σ F L ∈ G) :
    Ls.card = 2 ^ finrank (ZMod 2) G := by
  classical
  have h1 : Nat.card G = 2 ^ finrank (ZMod 2) G := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  rw [← h1, ← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  refine Equiv.ofBijective (fun L => ⟨indd σ F L.1, ((hLs L.1).1 L.2).2⟩) ⟨?_, ?_⟩
  · intro L1 L2 h
    have h' : indd σ F L1.1 = indd σ F L2.1 := congrArg Subtype.val h
    apply Subtype.ext
    ext v
    by_cases hv : v ∈ dirs σ F
    · have := congrFun h' ⟨v, hv⟩
      simp only [indd] at this
      by_cases h1 : v ∈ L1.1 <;> by_cases h2 : v ∈ L2.1 <;> simp_all
    · have a1 : v ∉ L1.1 := fun h => hv (((hLs L1.1).1 L1.2).1 h)
      have a2 : v ∉ L2.1 := fun h => hv (((hLs L2.1).1 L2.2).1 h)
      simp [a1, a2]
  · rintro ⟨g, hg⟩
    obtain ⟨L, hL, hLg⟩ := indd_sset σ F g
    exact ⟨⟨L, (hLs L).2 ⟨hL, by rw [hLg]; exact hg⟩⟩, Subtype.ext hLg⟩

private theorem exists_rep (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) (hn : 0 < n) :
    ∃ rep : Finset (Fin s) → Fin n, ∀ v ∈ dirs σ F, dlt σ F (rep v) = v := by
  have : ∀ v, ∃ x, v ∈ dirs σ F → dlt σ F x = v := by
    intro v
    by_cases hv : v ∈ dirs σ F
    · obtain ⟨_, x, hx⟩ := (mem_dirs σ F v).1 hv
      exact ⟨x, fun _ => hx⟩
    · exact ⟨⟨0, hn⟩, fun h => absurd h hv⟩
  choose rep hrep using this
  exact ⟨rep, hrep⟩

private theorem phi_lift (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s))
    (rep : Finset (Fin s) → Fin n) (hrep : ∀ v ∈ dirs σ F, dlt σ F (rep v) = v)
    (S : Finset (Finset (Fin s))) (hS : S ⊆ dirs σ F) :
    phi σ F (ind (S.image rep)) = indd σ F S := by
  funext v
  rw [phi_apply]
  by_cases hv : v.1 ∈ S
  · rw [Finset.sum_eq_single (rep v.1)]
    · have h1 : rep v.1 ∈ S.image rep := Finset.mem_image_of_mem rep hv
      simp [indd, ind, hv, h1]
    · intro x hx hne
      have hxv := (Finset.mem_filter.1 hx).2
      have : x ∉ S.image rep := by
        intro hm
        obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hm
        rw [hrep v' (hS hv')] at hxv
        exact hne (by rw [hxv])
      simp [ind, this]
    · intro h
      exact (h (Finset.mem_filter.2 ⟨mem_univ _, hrep v.1 v.2⟩)).elim
  · have h0 : indd σ F S v = 0 := by simp [indd, hv]
    rw [h0]
    apply Finset.sum_eq_zero
    intro x hx
    have hxv := (Finset.mem_filter.1 hx).2
    have : x ∉ S.image rep := by
      intro hm
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hm
      rw [hrep v' (hS hv')] at hxv
      exact hv (hxv ▸ hv')
    simp [ind, this]

private theorem finrank_ker_phi (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s))
    (hn : 0 < n) : finrank (ZMod 2) (LinearMap.ker (phi σ F)) + (dirs σ F).card = n := by
  obtain ⟨rep, hrep⟩ := exists_rep σ F hn
  have hsurj : LinearMap.range (phi σ F) = ⊤ := by
    rw [eq_top_iff]; intro g _
    obtain ⟨L, hL, rfl⟩ := indd_sset σ F g
    exact ⟨_, phi_lift σ F rep hrep L hL⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (phi σ F)
  rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fin_fun,
    Fintype.card_coe] at h1
  omega

private theorem phi_single (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) (x : Fin n)
    (v : ↥(dirs σ F)) : phi σ F (ind {x}) v = if dlt σ F x = v.1 then 1 else 0 := by
  rw [phi_apply]
  by_cases h : dlt σ F x = v.1
  · rw [if_pos h, Finset.sum_eq_single x]
    · simp [ind]
    · intro y _ hy; simp [ind, hy]
    · intro hx; exact (hx (Finset.mem_filter.2 ⟨mem_univ _, h⟩)).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro y hy
    have : y ≠ x := by rintro rfl; exact h (Finset.mem_filter.1 hy).2
    simp [ind, this]

private theorem ker_phi_le (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) (t : ℕ)
    (ht : 2 ≤ t) : LinearMap.ker (phi σ F) ≤ St σ F t := by
  refine span_induct (LinearMap.ker (phi σ F)) (St σ F t) ?_
  intro p hp h0
  obtain ⟨x, hx⟩ := exists_one p h0
  by_cases hdx : dlt σ F x = ∅
  · refine ⟨ind {x}, Submodule.subset_span (ind_single_mem_Adm σ F x hdx t (by omega)),
      ind_single_ne x, ?_, ?_⟩
    · intro y hy; rw [ind_single_one x y hy]; exact hx
    · refine Submodule.add_mem _ hp ?_
      rw [LinearMap.mem_ker]
      funext v
      rw [phi_single, if_neg]
      · rfl
      · intro h; exact ((mem_dirs σ F v.1).1 v.2).1 (h ▸ hdx)
  · have hvd : dlt σ F x ∈ dirs σ F := (mem_dirs σ F _).2 ⟨hdx, x, rfl⟩
    have hsum := congrFun (LinearMap.mem_ker.1 hp) ⟨dlt σ F x, hvd⟩
    rw [phi_apply] at hsum
    obtain ⟨y, hyx, hyd, hy1⟩ : ∃ y, y ≠ x ∧ dlt σ F y = dlt σ F x ∧ p y = 1 := by
      by_contra hno
      push Not at hno
      rw [Finset.sum_eq_single x] at hsum
      · have h10 : (1 : ZMod 2) = 0 := by rw [← hx]; exact hsum
        exact absurd h10 (by decide)
      · intro y hy hyx
        rcases z2 (p y) with h | h
        · exact h
        · exact absurd h (hno y hyx (Finset.mem_filter.1 hy).2)
      · intro h; exact (h (Finset.mem_filter.2 ⟨mem_univ _, rfl⟩)).elim
    have hPhi : Phi σ F (ind {x, y}) = 0 := by
      rw [ind_pair x y hyx, map_add, Phi_single, Phi_single, hyd]
      funext i; exact CharTwo.add_self_eq_zero _
    have hphi : phi σ F (ind {x, y}) = 0 := by
      rw [ind_pair x y hyx, map_add]
      funext v
      rw [Pi.add_apply, phi_single, phi_single, hyd]
      exact CharTwo.add_self_eq_zero _
    refine ⟨ind {x, y}, Submodule.subset_span ⟨(mem_W σ F _).2 hPhi, Or.inr ?_⟩, ?_, ?_, ?_⟩
    · rw [supp_ind]; exact le_trans Finset.card_le_two ht
    · intro h; have := congrFun h x; simp [ind] at this
    · intro z hz
      have : z = x ∨ z = y := by
        by_contra hn
        push Not at hn
        simp [ind, hn.1, hn.2] at hz
      rcases this with rfl | rfl
      · exact hx
      · exact hy1
    · exact Submodule.add_mem _ hp (LinearMap.mem_ker.2 hphi)

private theorem indd_odd (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) :
    indd σ F ((dirs σ F).filter
      (fun v => (univ.filter (fun x : Fin n => dlt σ F x = v)).card % 2 = 1)) =
      phi σ F 1 := by
  funext v
  rw [phi_apply]
  simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one, indd, Finset.mem_filter]
  rcases z2 ((univ.filter (fun x : Fin n => dlt σ F x = v.1)).card : ZMod 2) with h | h
  · rw [h]
    have : ¬ ((univ.filter (fun x : Fin n => dlt σ F x = v.1)).card % 2 = 1) := by
      rw [nat_mod2_one, h]; decide
    simp [this]
  · rw [h]
    have := (nat_mod2_one _).2 h
    simp [this, v.2]

private theorem map_St (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) (hn : 0 < n)
    (t : ℕ) (odd : Finset (Finset (Fin s))) (gens : Finset (Finset (Finset (Fin s))))
    (hodd : indd σ F odd = phi σ F 1)
    (hgens : ∀ S, S ∈ gens ↔ S = odd ∨ (S ∈ (dirs σ F).powerset ∧ (S.card ≤ t ∧
      ∀ j : Fin s, (S.filter (fun v => j ∈ v)).card % 2 = 0))) :
    (St σ F t).map (phi σ F) = Submodule.span (ZMod 2) ((indd σ F) '' (gens : Set _)) := by
  obtain ⟨rep, hrep⟩ := exists_rep σ F hn
  unfold St
  rw [Submodule.map_span]
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨p, ⟨hpW, rfl | hp⟩, rfl⟩
    · rw [← hodd]; exact Submodule.subset_span ⟨odd, (hgens odd).2 (Or.inl rfl), rfl⟩
    · obtain ⟨L, hL, hLp⟩ := indd_sset σ F (phi σ F p)
      rw [← hLp]
      refine Submodule.subset_span
        ⟨L, (hgens L).2 (Or.inr ⟨Finset.mem_powerset.2 hL, ?_, ?_⟩), rfl⟩
      · refine le_trans (Finset.card_le_card ?_)
          (le_trans (Finset.card_image_le (s := supp p) (f := dlt σ F)) hp)
        intro v hv
        have hvd := hL hv
        have h1 : phi σ F p ⟨v, hvd⟩ = 1 := by rw [← hLp]; simp [indd, hv]
        rw [phi_apply] at h1
        obtain ⟨x, hx, hpx⟩ := Finset.exists_ne_zero_of_sum_ne_zero
          (show ∑ x ∈ univ.filter (fun x => dlt σ F x = v), p x ≠ 0 by rw [h1]; decide)
        refine Finset.mem_image.2 ⟨x, (mem_supp p x).2 ?_, (Finset.mem_filter.1 hx).2⟩
        rcases z2 (p x) with h | h
        · exact absurd h hpx
        · exact h
      · rw [zeroSum_iff σ F L hL, hLp, ← Phi_eq]; exact (mem_W σ F p).1 hpW
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨S, hS, rfl⟩
    rcases (hgens S).1 hS with hSo | ⟨hSd, hSc, hSz⟩
    · rw [hSo, hodd]; exact Submodule.subset_span ⟨1, ⟨one_mem_W σ F, Or.inl rfl⟩, rfl⟩
    · have hSd' := Finset.mem_powerset.1 hSd
      rw [← phi_lift σ F rep hrep S hSd']
      refine Submodule.subset_span ⟨_, ⟨?_, Or.inr ?_⟩, rfl⟩
      · rw [mem_W, Phi_eq, phi_lift σ F rep hrep S hSd', ← zeroSum_iff σ F S hSd']; exact hSz
      · rw [supp_ind]; exact le_trans Finset.card_image_le hSc

private def lev (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) (t : ℕ) : ℕ :=
  Nat.log2 (((dirs σ F).powerset.filter (fun L => ∃ Y ∈ (insert ((dirs σ F).filter
    (fun v => (univ.filter (fun x : Fin n => dlt σ F x = v)).card % 2 = 1))
    ((dirs σ F).powerset.filter (fun L => L.card ≤ t ∧
      ∀ j : Fin s, (L.filter (fun v => j ∈ v)).card % 2 = 0))).powerset,
    ∀ v ∈ dirs σ F, (v ∈ L ↔ (Y.filter (fun S => v ∈ S)).card % 2 = 1))).card)

private theorem rho_t (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) (hn : 0 < n)
    (t : ℕ) (ht : 2 ≤ t) :
    finrank (ZMod 2) (St σ F t) + (dirs σ F).card = n + lev σ F t := by
  have h1 := finrank_map_ker (phi σ F) (St σ F t) (ker_phi_le σ F t ht)
  have h2 := finrank_ker_phi σ F hn
  have h3 := map_St σ F hn t _ (insert ((dirs σ F).filter
    (fun v => (univ.filter (fun x : Fin n => dlt σ F x = v)).card % 2 = 1))
    ((dirs σ F).powerset.filter (fun L => L.card ≤ t ∧
      ∀ j : Fin s, (L.filter (fun v => j ∈ v)).card % 2 = 0))) (indd_odd σ F)
    (by intro S; rw [Finset.mem_insert, Finset.mem_filter])
  have h4 := card_Lset σ F ((St σ F t).map (phi σ F)) ((dirs σ F).powerset.filter (fun L => ∃ Y ∈ (insert
    ((dirs σ F).filter
    (fun v => (univ.filter (fun x : Fin n => dlt σ F x = v)).card % 2 = 1))
    ((dirs σ F).powerset.filter (fun L => L.card ≤ t ∧
      ∀ j : Fin s, (L.filter (fun v => j ∈ v)).card % 2 = 0))).powerset,
    ∀ v ∈ dirs σ F, (v ∈ L ↔ (Y.filter (fun S => v ∈ S)).card % 2 = 1)))
    (by intro L; simp only [Finset.mem_filter]; rw [Lset_iff, h3]; simp only [Finset.mem_powerset])
  unfold lev
  rw [h4, Nat.log2_two_pow]
  omega

private theorem Phi_ind (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s))
    (Q : Finset (Fin n)) : Phi σ F (ind Q) = ∑ x ∈ Q, ind (dlt σ F x) := by
  unfold Phi
  rw [Fintype.linearCombination_apply]
  have : ∀ x, ind Q x • ind (dlt σ F x) = if x ∈ Q then ind (dlt σ F x) else 0 := by
    intro x
    by_cases h : x ∈ Q
    · show (if x ∈ Q then (1 : ZMod 2) else 0) • _ = _
      rw [if_pos h, if_pos h, one_smul]
    · show (if x ∈ Q then (1 : ZMod 2) else 0) • _ = _
      rw [if_neg h, if_neg h, zero_smul]
  simp only [this]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

private theorem St_top (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) :
    Wsub σ F ≤ St σ F (s + 1) := by
  classical
  refine span_induct (Wsub σ F) (St σ F (s + 1)) ?_
  intro p hp h0
  by_cases hc : (supp p).card ≤ s + 1
  · refine ⟨p, Submodule.subset_span ⟨hp, Or.inr hc⟩, h0, fun x hx => hx, ?_⟩
    have : p + p = 0 := by funext x; exact CharTwo.add_self_eq_zero _
    rw [this]; exact Submodule.zero_mem _
  · obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (show s + 1 ≤ (supp p).card by omega)
    have hker : LinearMap.ker (Fintype.linearCombination (ZMod 2)
        (fun y : ↥T => ind (dlt σ F y.1))) ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hTc]
      omega
    obtain ⟨c, hc1, hc0⟩ := (Submodule.ne_bot_iff _).1 hker
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hc1
    obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Fin n),
        Q = (univ.filter (fun y : ↥T => c y = 1)).image Subtype.val := ⟨_, rfl⟩
    have hQT : Q ⊆ T := by
      intro x hx; rw [hQ] at hx; obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hx; exact y.2
    have hPhiQ : Phi σ F (ind Q) = 0 := by
      rw [Phi_ind, hQ, Finset.sum_image (fun a _ b _ h => Subtype.ext h), Finset.sum_filter]
      refine Eq.trans (Finset.sum_congr rfl (fun y _ => ?_)) hc1
      rcases z2 (c y) with h | h
      · rw [h]; simp
      · rw [h]; simp
    obtain ⟨y, hy⟩ := exists_one c hc0
    have hyQ : y.1 ∈ Q := by
      rw [hQ]; exact Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨mem_univ _, hy⟩, rfl⟩
    refine ⟨ind Q, Submodule.subset_span ⟨(mem_W σ F _).2 hPhiQ, Or.inr ?_⟩, ?_, ?_, ?_⟩
    · rw [supp_ind]; exact le_trans (Finset.card_le_card hQT) (le_of_eq hTc)
    · intro h; have := congrFun h y.1; simp [ind, hyQ] at this
    · intro x hx
      have hxQ : x ∈ Q := by
        by_contra hn; simp [ind, hn] at hx
      exact (mem_supp p x).1 (hT (hQT hxQ))
    · exact Submodule.add_mem _ hp ((mem_W σ F _).2 hPhiQ)

private theorem main (n s h cap budget : ℕ) (σ : Equiv.Perm (Fin n)) (hs : 0 < s) (hn : 0 < n)
    (htr : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y) (F : Fin n → Finset (Fin s))
    (hF : Function.Surjective F) :
    (∃ P : Fin h → Finset (Fin n),
      (∀ U : Finset (Fin n),
        (∀ j, (U ∩ P j).card % 2 = ((U.image (fun x => σ x)) ∩ P j).card % 2) ↔
        ∃ (a : Finset (Fin s)) (b : Fin 2), ∀ x : Fin n,
          x ∈ U ↔ ((F x ∩ a).card + b.val) % 2 = 1) ∧
      (∀ j, (P j).card ≤ cap) ∧ (∑ j, (P j).card) ≤ budget) ↔
    n - s - 1 ≤ h ∧
      2 * (n - s - 1) + ∑ t ∈ Finset.Icc 2 s, ((dirs σ F).card - s - lev σ F t) ≤
        budget + (univ.filter (fun x : Fin n => dlt σ F x = ∅)).card ∧
      (if cap = 0 then n - s - 1 = 0
        else if cap = 1 then (univ.filter (fun x : Fin n => dlt σ F x = ∅)).card = n - s - 1
        else lev σ F cap = (dirs σ F).card - s) := by
  classical
  have hA := finrank_A F hF
  have hW := finrank_W σ F hF htr
  have hker := ker_Dl σ hn htr
  have hone := one_ne_zero' (n := n) hn
  have hex : ∀ (h : ℕ) (P : Fin h → Finset (Fin n)),
      (∀ U : Finset (Fin n),
        (∀ j, (U ∩ P j).card % 2 = ((U.image (fun x => σ x)) ∩ P j).card % 2) ↔
        ∃ (a : Finset (Fin s)) (b : Fin 2), ∀ x : Fin n,
          x ∈ U ↔ ((F x ∩ a).card + b.val) % 2 = 1) ↔
      ((∀ j, ind (P j) ∈ Wsub σ F) ∧
        Wsub σ F ≤ Submodule.span (ZMod 2) (insert 1 (Set.range (fun j => ind (P j))))) := by
    intro h P
    rw [exactOn_iff σ F h P]
    exact exact_iff (Asub F) (Wsub σ F) (Dl σ) 1 s hone hker hA hW (hAW σ F)
      (fun j => ind (P j))
  have hne : ∃ x, ¬ dlt σ F x = ∅ := by
    by_contra hno
    push Not at hno
    have : Wsub σ F = ⊤ := by
      rw [eq_top_iff]; intro p _
      rw [mem_W]; funext i; rw [Phi_apply]
      apply Finset.sum_eq_zero; intro x _; rw [hno x]; simp [ind]
    rw [this, finrank_top, Module.finrank_fin_fun] at hW
    omega
  have r0 := rho0 σ F hn
  have r1 := rho1 σ F hne
  have rt := fun t (ht : 2 ≤ t) => rho_t σ F hn t ht
  have rtop : finrank (ZMod 2) (St σ F (s + 1)) + s = n := by
    have : St σ F (s + 1) = Wsub σ F := le_antisymm (St_le_W σ F _) (St_top σ F)
    rw [this]; exact hW
  have rle : ∀ t, finrank (ZMod 2) (St σ F t) + s ≤ n := by
    intro t
    have := Submodule.finrank_mono (St_le_W σ F t)
    omega
  have hns : s + 1 ≤ n := by have := rle 0; omega
  generalize hz : (univ.filter (fun x : Fin n => dlt σ F x = ∅)).card = z at r1 ⊢
  generalize hdc : (dirs σ F).card = dc at rt ⊢
  have hds : s ≤ dc := by have := rt (s + 1) (by omega); omega
  have hlev : ∀ t, 2 ≤ t → lev σ F t + s ≤ dc := by
    intro t ht; have := rt t ht; have := rle t; omega
  have hzR : z + s + 1 ≤ n := by have := rle 1; omega
  constructor
  · rintro ⟨P, hPex, hPcap, hPbud⟩
    obtain ⟨hPW, hWsp⟩ := (hex h P).1 hPex
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ,
        ∀ t, c t = (univ.filter (fun j : Fin h => t < (P j).card)).card := ⟨_, fun _ => rfl⟩
    have hct : ∀ t, n ≤ finrank (ZMod 2) (St σ F t) + c t + s := by
      intro t
      obtain ⟨I, hI⟩ : ∃ I : Finset (Fin n → ZMod 2),
          I = (univ.filter (fun j : Fin h => t < (P j).card)).image (fun j => ind (P j)) :=
        ⟨_, rfl⟩
      have hsub : (insert 1 (Set.range (fun j => ind (P j))) : Set (Fin n → ZMod 2)) ⊆
          Adm σ F t ∪ (I : Set (Fin n → ZMod 2)) := by
        rintro v (rfl | ⟨j, rfl⟩)
        · exact Or.inl ⟨one_mem_W σ F, Or.inl rfl⟩
        · by_cases hj : t < (P j).card
          · refine Or.inr (Finset.mem_coe.2 ?_)
            rw [hI]
            exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨mem_univ _, hj⟩, rfl⟩
          · exact Or.inl ⟨hPW j, Or.inr (by rw [supp_ind]; omega)⟩
      have h1 : finrank (ZMod 2) (Wsub σ F) ≤ finrank (ZMod 2)
          (St σ F t ⊔ Submodule.span (ZMod 2) (I : Set (Fin n → ZMod 2)) :
            Submodule (ZMod 2) (Fin n → ZMod 2)) := by
        apply Submodule.finrank_mono
        refine le_trans hWsp ?_
        rw [St, ← Submodule.span_union]
        exact Submodule.span_mono hsub
      have h2 := Submodule.finrank_add_le_finrank_add_finrank (St σ F t)
        (Submodule.span (ZMod 2) (I : Set (Fin n → ZMod 2)))
      have h3 : finrank (ZMod 2) (Submodule.span (ZMod 2) (I : Set (Fin n → ZMod 2))) ≤
          I.card := finrank_span_finset_le_card I
      have h4 : I.card ≤ c t := by rw [hc, hI]; exact Finset.card_image_le
      omega
    have hsum : ∑ u ∈ range (s + 1), c u ≤ ∑ j, (P j).card := by
      have := cnt (univ : Finset (Fin h)) (fun j => (P j).card) (s + 1)
      simp only [← hc] at this
      rw [this]
      exact Finset.sum_le_sum (fun j _ => min_le_left _ _)
    rw [range_split s hs c] at hsum
    have hc0 := hct 0
    have hc1 := hct 1
    have hcI : ∑ t ∈ Icc 2 s, (dc - s - lev σ F t) ≤ ∑ t ∈ Icc 2 s, c t := by
      apply Finset.sum_le_sum
      intro t ht
      have := rt t (Finset.mem_Icc.1 ht).1
      have := hct t
      omega
    have hch : c 0 ≤ h := by
      rw [hc]
      exact le_trans (Finset.card_le_univ _) (by simp)
    refine ⟨by omega, by omega, ?_⟩
    have hccap : c cap = 0 := by
      rw [hc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _; have := hPcap j; omega
    have hcc := hct cap
    by_cases h0 : cap = 0
    · rw [if_pos h0]; subst h0; omega
    · rw [if_neg h0]
      by_cases h1 : cap = 1
      · rw [if_pos h1]; subst h1; omega
      · rw [if_neg h1]
        have := rt cap (by omega)
        have := hlev cap (by omega)
        omega
  · rintro ⟨hRh, hbud, hcap⟩
    obtain ⟨C, hC⟩ : ∃ C : Finset (Fin n → ZMod 2),
        C = univ.filter (fun p => p ∈ Wsub σ F) := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : (Fin n → ZMod 2) → ℕ,
        ∀ p, w p = if p = 1 then 0 else (supp p).card := ⟨_, fun _ => rfl⟩
    have hCw : ∀ u, ((C.filter (fun v => w v ≤ u) : Finset (Fin n → ZMod 2)) :
        Set (Fin n → ZMod 2)) = Adm σ F u := by
      intro u
      ext p
      rw [Finset.mem_coe, Finset.mem_filter, hC, Finset.mem_filter, hw]
      constructor
      · rintro ⟨⟨_, hpW⟩, hp⟩
        refine ⟨hpW, ?_⟩
        by_cases h1 : p = 1
        · exact Or.inl h1
        · rw [if_neg h1] at hp; exact Or.inr hp
      · rintro ⟨hpW, hp⟩
        refine ⟨⟨mem_univ _, hpW⟩, ?_⟩
        by_cases h1 : p = 1
        · rw [if_pos h1]; exact Nat.zero_le _
        · rw [if_neg h1]
          rcases hp with hp | hp
          · exact absurd hp h1
          · exact hp
    have hwn : ∀ v ∈ C, w v ≤ n := by
      intro v _
      rw [hw]
      split_ifs
      · exact Nat.zero_le _
      · exact le_trans (Finset.card_le_univ _) (by simp)
    obtain ⟨B, hBC, hBi, hBs, hBc⟩ := greedy (K := ZMod 2) C w n hwn
    have hBc' : ∀ u, finrank (ZMod 2) (St σ F u) ≤ (B.filter (fun v => w v ≤ u)).card := by
      intro u
      have := hBc u
      rw [hCw u] at this
      exact this
    have hCW : (C : Set (Fin n → ZMod 2)) = (Wsub σ F : Set (Fin n → ZMod 2)) := by
      ext p; rw [hC]; simp
    have hspanB : Submodule.span (ZMod 2) (B : Set (Fin n → ZMod 2)) = Wsub σ F := by
      rw [hBs, hCW, Submodule.span_eq]
    have hBcard : B.card + s = n := by
      rw [← finrank_span_finset_eq_card hBi, hspanB]; exact hW
    have hBW : ∀ v ∈ B, v ∈ Wsub σ F := by
      intro v hv
      have := hBC hv
      rw [hC, Finset.mem_filter] at this
      exact this.2
    have h1B : (1 : Fin n → ZMod 2) ∈ B := by
      have h0 := hBc' 0
      rw [r0] at h0
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (lt_of_lt_of_le Nat.zero_lt_one h0)
      obtain ⟨hvB, hvw⟩ := Finset.mem_filter.1 hv
      by_cases hv1 : v = 1
      · rw [← hv1]; exact hvB
      · exfalso
        rw [hw, if_neg hv1] at hvw
        have hv0 : v = 0 := supp_card_zero v (Nat.le_zero.1 hvw)
        exact hBi.ne_zero (Finset.mem_coe.2 hvB) hv0
    have hfill : ∀ u, finrank (ZMod 2) (St σ F u) + s = n → ∀ v ∈ B, w v ≤ u := by
      intro u hu v hv
      have h1 := hBc' u
      have h2 : B.filter (fun v => w v ≤ u) = B :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      rw [← h2] at hv
      exact (Finset.mem_filter.1 hv).2
    have hwtop := hfill (s + 1) rtop
    have hg : ∀ u, (B.filter (fun v => u < w v)).card + finrank (ZMod 2) (St σ F u) ≤
        B.card := by
      intro u
      have h1 := hBc' u
      have h2 := Finset.card_filter_add_card_filter_not (s := B) (fun v => w v ≤ u)
      have h3 : B.filter (fun v => ¬ w v ≤ u) = B.filter (fun v => u < w v) :=
        Finset.filter_congr (fun v _ => not_le)
      rw [h3] at h2
      omega
    have hcost : ∑ v ∈ B, w v ≤ budget := by
      have e1 : ∑ v ∈ B, w v = ∑ v ∈ B, min (w v) (s + 1) :=
        Finset.sum_congr rfl (fun v hv => (min_eq_left (hwtop v hv)).symm)
      rw [e1, ← cnt B w (s + 1), range_split s hs]
      have g0 := hg 0
      have g1 := hg 1
      have gI : ∑ u ∈ Icc 2 s, (B.filter (fun v => u < w v)).card ≤
          ∑ u ∈ Icc 2 s, (dc - s - lev σ F u) := by
        apply Finset.sum_le_sum
        intro u hu
        have := hg u
        have := rt u (Finset.mem_Icc.1 hu).1
        omega
      omega
    obtain ⟨B1, hB1⟩ : ∃ B1 : Finset (Fin n → ZMod 2), B1 = B.erase 1 := ⟨_, rfl⟩
    have hB1card : B1.card = n - s - 1 := by
      rw [hB1, Finset.card_erase_of_mem h1B]; omega
    have hw1 : ∀ v ∈ B1, w v = (supp v).card := by
      intro v hv
      rw [hB1] at hv
      rw [hw, if_neg (Finset.ne_of_mem_erase hv)]
    have hB1B : ∀ v ∈ B1, v ∈ B := by
      intro v hv
      rw [hB1] at hv
      exact Finset.mem_of_mem_erase hv
    have hcapB : ∀ v ∈ B1, (supp v).card ≤ cap := by
      intro v hv
      rw [← hw1 v hv]
      by_cases h0 : cap = 0
      · rw [if_pos h0] at hcap
        exfalso
        rw [hcap, Finset.card_eq_zero] at hB1card
        rw [hB1card] at hv
        exact absurd hv (Finset.notMem_empty v)
      · rw [if_neg h0] at hcap
        by_cases h1 : cap = 1
        · rw [if_pos h1] at hcap
          subst h1
          exact hfill 1 (by omega) v (hB1B v hv)
        · rw [if_neg h1] at hcap
          have := rt cap (by omega)
          exact hfill cap (by omega) v (hB1B v hv)
    obtain ⟨d, rfl⟩ : ∃ d, h = B1.card + d := ⟨h - B1.card, by omega⟩
    obtain ⟨Pf, hPl, hPr⟩ : ∃ Pf : Fin (B1.card + d) → Finset (Fin n),
        (∀ i, Pf (Fin.castAdd d i) = supp ((B1.equivFin.symm i).1)) ∧
        (∀ i, Pf (Fin.natAdd B1.card i) = ∅) :=
      ⟨fun j => Fin.addCases (fun i => supp ((B1.equivFin.symm i).1)) (fun _ => ∅) j,
        fun i => by simp, fun i => by simp⟩
    have hall : ∀ j, (Pf j = ∅) ∨ ∃ v ∈ B1, Pf j = supp v := by
      intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · exact Or.inr ⟨_, (B1.equivFin.symm i).2, hPl i⟩
      · exact Or.inl (hPr i)
    refine ⟨Pf, (hex _ Pf).2 ⟨?_, ?_⟩, ?_, ?_⟩
    · intro j
      rcases hall j with h0 | ⟨v, hv, hjv⟩
      · rw [h0, ind_empty]; exact Submodule.zero_mem _
      · rw [hjv, ind_supp]; exact hBW v (hB1B v hv)
    · rw [← hspanB]
      apply Submodule.span_mono
      intro v hv
      by_cases hv1 : v = 1
      · exact Or.inl hv1
      · right
        have hvB1 : v ∈ B1 := by
          rw [hB1]; exact Finset.mem_erase.2 ⟨hv1, Finset.mem_coe.1 hv⟩
        refine ⟨Fin.castAdd d (B1.equivFin ⟨v, hvB1⟩), ?_⟩
        show ind (Pf (Fin.castAdd d (B1.equivFin ⟨v, hvB1⟩))) = v
        rw [hPl, Equiv.symm_apply_apply, ind_supp]
    · intro j
      rcases hall j with h0 | ⟨v, hv, hjv⟩
      · rw [h0]; simp
      · rw [hjv]; exact hcapB v hv
    · have e1 : ∑ j, (Pf j).card = ∑ v ∈ B1, (supp v).card := by
        rw [Fin.sum_univ_add]
        simp only [hPl, hPr, Finset.card_empty, Finset.sum_const_zero, add_zero]
        rw [← Finset.sum_coe_sort B1 (fun v => (supp v).card)]
        exact Equiv.sum_comp B1.equivFin.symm (fun v : ↥B1 => (supp v.1).card)
      rw [e1, Finset.sum_congr rfl (fun v hv => (hw1 v hv).symm)]
      have e2 : ∑ v ∈ B1, w v = ∑ v ∈ B, w v := by
        rw [hB1]; exact Finset.sum_erase B (by rw [hw, if_pos rfl])
      rw [e2]; exact hcost

end concrete

private theorem inter_c {α : Type} [DecidableEq α] (A B : Finset α) :
    @Min.min _ (@Finset.instMin α (fun a b => Classical.propDecidable (a = b))) A B = A ∩ B := by
  ext x; simp only [Finset.mem_inter]

private theorem sdiff_c {α : Type} [DecidableEq α] (A B : Finset α) :
    @SDiff.sdiff _ (@Finset.instSDiff α (fun a b => Classical.propDecidable (a = b))) A B =
      A \ B := by
  ext x; simp only [Finset.mem_sdiff]

private theorem union_c {α : Type} [DecidableEq α] (A B : Finset α) :
    @Max.max _ (@Finset.instMax α (fun a b => Classical.propDecidable (a = b))) A B = A ∪ B := by
  ext x; simp only [Finset.mem_union]

private theorem image_c {α β : Type} [DecidableEq β] (f : α → β) (A : Finset α) :
    @Finset.image α β (fun a b => Classical.propDecidable (a = b)) f A = A.image f := by
  ext x; simp only [Finset.mem_image]

private theorem erase_c {α : Type} [DecidableEq α] (A : Finset α) (a : α) :
    @Finset.erase α (fun a b => Classical.propDecidable (a = b)) A a = A.erase a := by
  ext x; simp only [Finset.mem_erase]

private theorem insert_c {α : Type} [DecidableEq α] (a : α) (A : Finset α) :
    @Insert.insert _ _ (@Finset.instInsert α (fun a b => Classical.propDecidable (a = b))) a A =
      insert a A := by
  ext x; simp only [Finset.mem_insert]

private theorem filter_c {α : Type} (p : α → Prop) [DecidablePred p] (A : Finset α) :
    @Finset.filter α p (fun x => Classical.propDecidable (p x)) A = A.filter p := by
  ext x; simp only [Finset.mem_filter]

end PEqualNP.Outside.L_lib_1814

theorem PEqualNP.Outside.L_lib_1814 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (n s h cap budget : Nat) (σ : Equiv.Perm (Fin n)), 0 < s → 0 < n →
  (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
  let Word := Finset (Fin s)
  let Col := Finset (Fin n)
  ∀ F : Fin n → Word, Function.Surjective F →
    let exactOn := fun (P : Fin h → Col) => ∀ U : Col,
      (∀ j, (U ∩ P j).card % 2 = ((U.image (fun x => σ x)) ∩ P j).card % 2) ↔
      ∃ (a : Word) (b : Fin 2), ∀ x : Fin n, x ∈ U ↔ ((F x ∩ a).card + b.val) % 2 = 1
    let delta := fun x : Fin n => (F x \ F (σ.symm x)) ∪ (F (σ.symm x) \ F x)
    let dirs := (Finset.univ.image delta).erase ∅
    let count := fun v : Word => (Finset.univ.filter (fun x : Fin n => delta x = v)).card
    let odd := dirs.filter (fun v => count v % 2 = 1)
    let zeroSum := fun L : Finset Word => ∀ j : Fin s, (L.filter (fun v => j ∈ v)).card % 2 = 0
    let level := fun t : Nat =>
      let gens := insert odd (dirs.powerset.filter (fun L => L.card ≤ t ∧ zeroSum L))
      Nat.log2 ((dirs.powerset.filter (fun L => ∃ Y ∈ gens.powerset, ∀ v ∈ dirs,
        (v ∈ L ↔ (Y.filter (fun S => v ∈ S)).card % 2 = 1))).card)
    let R := n - s - 1
    let k := dirs.card - s
    let excess := ∑ t ∈ Finset.Icc 2 s, (k - level t)
    (∃ P, exactOn P ∧ (∀ j, (P j).card ≤ cap) ∧ (∑ j, (P j).card) ≤ budget) ↔
      R ≤ h ∧ 2 * R + excess ≤ budget + count ∅ ∧
      (if cap = 0 then R = 0 else if cap = 1 then count ∅ = R else level cap = k)) := by
  intro n s h cap budget σ hs hn htr
  dsimp only
  intro F hF
  have key := PEqualNP.Outside.L_lib_1814.main n s h cap budget σ hs hn htr F hF
  simp only [PEqualNP.Outside.L_lib_1814.filter_c, PEqualNP.Outside.L_lib_1814.inter_c,
    PEqualNP.Outside.L_lib_1814.sdiff_c, PEqualNP.Outside.L_lib_1814.union_c,
    PEqualNP.Outside.L_lib_1814.image_c, PEqualNP.Outside.L_lib_1814.erase_c,
    PEqualNP.Outside.L_lib_1814.insert_c]
  simp only [PEqualNP.Outside.L_lib_1814.lev, PEqualNP.Outside.L_lib_1814.dirs] at key
  delta PEqualNP.Outside.L_lib_1814.dlt at key
  beta_reduce at key
  convert key
  all_goals congr
