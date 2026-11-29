import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3181_aux

open scoped BigOperators
open Polynomial

theorem triangular_unit {I F : Type} [Fintype I] [DecidableEq I] [Field F]
    (M : Matrix I I F) (height : I → Nat)
    (diag : ∀ i, M i i = 1)
    (off : ∀ i j, i ≠ j → M i j ≠ 0 → height i < height j) :
    IsUnit M := by
  classical
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro f g eq
  by_contra ne
  let v := f - g
  have hz : M.mulVec v = 0 := by
    change M.mulVec (f - g) = 0
    rw [Matrix.mulVec_sub, eq, sub_self]
  let S := Finset.univ.filter (fun j : I => v j ≠ 0)
  have nn : S.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, f i ≠ g i := by
      by_contra! h
      exact ne (funext h)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_ne_zero.mpr hi⟩⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image S height nn
  have hh : (M.mulVec v) j = v j := by
    unfold Matrix.mulVec dotProduct
    rw [Finset.sum_eq_single j]
    · simp [diag]
    · intro i _ hi
      by_contra h
      have hf : i ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, right_ne_zero_of_mul h⟩
      exact (not_lt_of_ge (hmax i hf)) (off j i hi.symm (left_ne_zero_of_mul h))
    · simp
  exact (Finset.mem_filter.mp hj).2 (by rw [← hh, hz]; rfl)

theorem binomial_residue {p e s t : Nat} [Fact p.Prime] (ht : t < p ^ e) :
    ((s.choose t : Nat) : ZMod p) = ((s % p ^ e).choose t : Nat) := by
  let q := p ^ e
  let A : (ZMod p)[X] := 1 + X
  have hA : A ^ q = 1 + X ^ q := by
    simp [A, q, add_pow_char_pow (R := (ZMod p)[X]) _ _ p]
  have hd : X ^ q ∣ (1 + (X : (ZMod p)[X]) ^ q) ^ (s / q) - 1 := by
    simpa using sub_dvd_pow_sub_pow (1 + (X : (ZMod p)[X]) ^ q) 1 (s / q)
  have he : A ^ s - A ^ (s % q) =
      A ^ (s % q) * ((1 + X ^ q) ^ (s / q) - 1) := by
    have hs : s % q + q * (s / q) = s := Nat.mod_add_div _ _
    conv_lhs => congr; rw [← hs, pow_add, pow_mul, hA]
    rw [mul_sub, mul_one]
  obtain ⟨f, hf⟩ := hd
  have hz : (A ^ s - A ^ (s % q)).coeff t = 0 := by
    rw [he, hf, mul_left_comm, coeff_X_pow_mul']
    simp [show ¬ q ≤ t from not_le_of_gt ht]
  simpa [A, q, coeff_one_add_X_pow, sub_eq_zero] using hz

abbrev Small (q m : Nat) := {T : Finset (Fin m) // T.card < q}

noncomputable def weightCoeff (F : Type) [Field F] {m : Nat}
    (w : Fin m → Nat) (T : Finset (Fin m)) (t : Nat) : F :=
  (∏ j ∈ T, ((1 + X : F[X]) ^ (w j) - 1)).coeff t

theorem weightCoeff_zero {F : Type} [Field F] {m : Nat}
    (w : Fin m → Nat) (T : Finset (Fin m)) {t : Nat} (ht : t < T.card) :
    weightCoeff F w T t = 0 := by
  have h : X ^ T.card ∣ ∏ j ∈ T, ((1 + X : F[X]) ^ w j - 1) := by
    calc
      X ^ T.card = ∏ _j ∈ T, (X : F[X]) := (Finset.prod_const _).symm
      _ ∣ _ := Finset.prod_dvd_prod_of_dvd _ _ fun j _ => by
        simpa using sub_dvd_pow_sub_pow (1 + (X : F[X])) 1 (w j)
  obtain ⟨f, hf⟩ := h
  rw [weightCoeff, hf, coeff_X_pow_mul']
  simp [not_le_of_gt ht]

theorem coeff_active {F : Type} [Field F] {m q : Nat}
    (w : Fin m → Nat) (H : Finset (Fin m)) (t : Fin q) :
    ((H.sum w).choose t.val : F) =
      ∑ T : Small q m, if T.val ⊆ H then weightCoeff F w T.val t else 0 := by
  classical
  have he : (1 + X : F[X]) ^ H.sum w =
      ∑ T ∈ H.powerset, ∏ j ∈ T, ((1 + X : F[X]) ^ w j - 1) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_add_one]
    simp
  have hh := congrArg (fun f : F[X] => f.coeff t) he
  simp only [coeff_one_add_X_pow, finsetSum_coeff] at hh
  rw [hh]
  change ∑ T ∈ H.powerset, weightCoeff F w T t =
    ∑ T : Small q m, if T.val ⊆ H then weightCoeff F w T.val t else 0
  let S := H.powerset.filter (fun T => T.card < q)
  calc
    _ = ∑ T ∈ S, weightCoeff F w T t := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro T hT hn
      apply weightCoeff_zero
      have hcard : q ≤ T.card := by
        by_contra! ht
        exact hn (Finset.mem_filter.mpr ⟨hT, ht⟩)
      exact t.isLt.trans_le hcard
    _ = _ := by
      let D := (Finset.univ : Finset (Finset (Fin m))).filter (fun T => T.card < q)
      rw [← Finset.sum_subtype D
        (p := fun T : Finset (Fin m) => T.card < q) (by simp [D])
        (fun T => if T ⊆ H then weightCoeff F w T t else 0), ← Finset.sum_filter]
      have hD : D.filter (fun T => T ⊆ H) = S := by
        ext T
        simp [D, S, and_comm]
      rw [hD]

theorem small_card (q m : Nat) :
    Fintype.card (Small q m) = ∑ t ∈ Finset.range q, m.choose t := by
  classical
  rw [Fintype.card_subtype]
  let S : Finset (Finset (Fin m)) := Finset.univ.filter (fun T => T.card < q)
  change S.card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range q)]
  · apply Finset.sum_congr rfl
    intro t ht
    have he : S.filter (fun T => T.card = t) = (Finset.univ : Finset (Fin m)).powersetCard t := by
      ext T
      have ht' := Finset.mem_range.mp ht
      simp [S, Finset.mem_powersetCard, and_iff_right_of_imp (fun h : T.card = t => h ▸ ht')]
    simp [he, Finset.card_powersetCard]
  · intro T hT
    simpa [S] using hT

theorem local_features (p e m : Nat) [Fact p.Prime] (w : Fin m → Nat) :
    ∃ a : Fin (p ^ e) → Small (p ^ e) m → ZMod p,
      ∀ (H : Finset (Fin m)) (r : Fin (p ^ e)),
        (if H.sum w % p ^ e = r.val then 1 else 0) =
          ∑ T : Small (p ^ e) m, if T.val ⊆ H then a r T else 0 := by
  classical
  let q := p ^ e
  let M : Matrix (Fin q) (Fin q) (ZMod p) := fun r t => r.val.choose t.val
  have hu : IsUnit M := triangular_unit M (fun r => q - r.val)
    (fun r => by simp [M]) (by
      intro r t hne hn
      have hle : t.val ≤ r.val := by
        by_contra! hh
        exact hn (by simp [M, Nat.choose_eq_zero_of_lt hh])
      have hne' : t.val ≠ r.val := fun h => hne (Fin.ext h.symm)
      have := r.isLt
      omega)
  obtain ⟨N, hN⟩ := hu.exists_right_inv
  refine ⟨fun r T => ∑ t : Fin q, weightCoeff (ZMod p) w T.val t * N t r, ?_⟩
  intro H r
  let u : Fin q := ⟨H.sum w % q, Nat.mod_lt _ (pow_pos (Fact.out : p.Prime).pos _)⟩
  have hentry : (M * N) u r = (1 : Matrix (Fin q) (Fin q) (ZMod p)) u r :=
    congrArg (fun K : Matrix (Fin q) (Fin q) (ZMod p) => K u r) hN
  have hc (t : Fin q) : M u t =
      ∑ T : Small q m, if T.val ⊆ H then weightCoeff (ZMod p) w T.val t else 0 := by
    rw [← coeff_active]
    exact (binomial_residue t.isLt).symm
  calc
    _ = (1 : Matrix (Fin q) (Fin q) (ZMod p)) u r := by
      simp [Matrix.one_apply, u, q, Fin.ext_iff]
    _ = (M * N) u r := hentry.symm
    _ = _ := by
      rw [Matrix.mul_apply]
      simp_rw [hc, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T _
      split_ifs <;> simp


theorem decoder_factor {I J : Type} (p h : Nat) [Fact p.Prime]
    (e m : Fin h → Nat) (w : ∀ i, Fin (m i) → Nat)
    (L : ∀ i, Fin (m i) → I → Prop) (R : ∀ i, Fin (m i) → J → Prop)
    (decode : (Fin h → Nat) → ZMod p) :
    let Q := fun i => p ^ e i
    let K := ∀ i, Small (Q i) (m i)
    ∃ a : I → K → ZMod p, ∃ b : K → J → ZMod p, ∀ x y,
      decode (fun i =>
        ((@Finset.filter _ (fun j => L i j x ∧ R i j y)
          (fun _ => Classical.propDecidable _) Finset.univ).sum (w i)) % Q i) =
        ∑ T : K, a x T * b T y := by
  classical
  let Q := fun i => p ^ e i
  let K := ∀ i, Small (Q i) (m i)
  let V := ∀ i, Fin (Q i)
  choose a ha using fun i => local_features p (e i) (m i) (w i)
  let C (T : K) := ∑ r : V, decode (fun i => (r i).val) * ∏ i, a i (r i) (T i)
  refine ⟨fun x T => if ∀ i j, j ∈ (T i).val → L i j x then C T else 0,
    fun T y => if ∀ i j, j ∈ (T i).val → R i j y then 1 else 0, ?_⟩
  intro x y
  let H (i : Fin h) := @Finset.filter _ (fun j => L i j x ∧ R i j y)
    (fun _ => Classical.propDecidable _) Finset.univ
  have memH (i : Fin h) (j : Fin (m i)) : j ∈ H i ↔ L i j x ∧ R i j y := by
    change j ∈ @Finset.filter _ (fun j => L i j x ∧ R i j y)
      (fun _ => Classical.propDecidable _) Finset.univ ↔ _
    rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)]
    simp
  let u : V := fun i => ⟨(H i).sum (w i) % Q i, Nat.mod_lt _ (pow_pos (Fact.out : p.Prime).pos _)⟩
  have hprod (r : V) : (∏ i, (if (u i).val = (r i).val then 1 else 0) : ZMod p) =
      if u = r then 1 else 0 := by
    by_cases hr : u = r
    · simp [hr]
    · obtain ⟨i, hi⟩ : ∃ i, u i ≠ r i := by
        by_contra! hh
        exact hr (funext hh)
      rw [ite_eq_right hr]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact ite_eq_right (fun h => hi (Fin.ext h))
  change decode (fun i => (u i).val) = _
  calc
    _ = ∑ r : V, decode (fun i => (r i).val) *
          ∏ i, (if (u i).val = (r i).val then 1 else 0) := by
      simp [hprod]
    _ = ∑ T : K, ∑ r : V, decode (fun i => (r i).val) *
          ∏ i, (if (T i).val ⊆ H i then a i (r i) (T i) else 0) := by
      simp_rw [show ∀ i (r : Fin (Q i)), (if (u i).val = r.val then (1 : ZMod p) else 0) =
        ∑ T : Small (Q i) (m i), if T.val ⊆ H i then a i r T else 0 from fun i r => ha i (H i) r]
      simp_rw [Fintype.prod_sum, Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro T _
      by_cases hl : ∀ i j, j ∈ (T i).val → L i j x
      · by_cases hr : ∀ i j, j ∈ (T i).val → R i j y
        · have hh (i) : (T i).val ⊆ H i := fun j hj =>
            (memH i j).mpr ⟨hl i j hj, hr i j hj⟩
          calc
            _ = C T := by simp only [C, hh, ↓reduceIte]
            _ = _ := by
              dsimp only
              split_ifs <;> exact (mul_one _).symm
        · have hbad := hr
          push Not at hbad
          obtain ⟨i, j, hj, hn⟩ := hbad
          have he : ¬ (T i).val ⊆ H i := fun ht => hn ((memH i j).mp (ht hj)).2
          have hz (r : V) : (∏ u, (if (T u).val ⊆ H u then a u (r u) (T u) else 0)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right he)
          simp only [hz, mul_zero, Finset.sum_const_zero, hr, ↓reduceIte]
      · have hn := hl
        push Not at hn
        obtain ⟨i, j, hj, hn⟩ := hn
        have he : ¬ (T i).val ⊆ H i := fun ht => hn ((memH i j).mp (ht hj)).1
        have hz (r : V) : (∏ u, (if (T u).val ⊆ H u then a u (r u) (T u) else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right he)
        simp only [hz, mul_zero, Finset.sum_const_zero, hl, ↓reduceIte, zero_mul]

end PEqualNP.Outside.L_lib_3181_aux

namespace PEqualNP.Outside.L_lib_3181_aux

open scoped BigOperators

theorem neighbor_count {I K F : Type} [Fintype I] [Fintype K] [DecidableEq I] [Field F]
    (M : Matrix I I F) (hM : IsUnit M) (a : I → K → F) (b : K → I → F)
    (S T : Finset I) (hcover : ∀ x ∈ S, ∀ y ∉ T, M x y = ∑ i : K, a x i * b i y) :
    S.card ≤ Fintype.card K + T.card := by
  classical
  let P : Matrix I I F := fun x y => ∑ i : K, a x i * b i y
  let H := K ⊕ ({x // x ∉ S} ⊕ {y // y ∈ T})
  let A : Matrix I H F := fun x =>
    Sum.elim (a x) (Sum.elim
      (fun u : {x // x ∉ S} => if x = u.val then 1 else 0)
      (fun v : {y // y ∈ T} => if x ∈ S then M x v.val - P x v.val else 0))
  let B : Matrix H I F := fun j y =>
    Sum.elim (fun i => b i y) (Sum.elim
      (fun u : {x // x ∉ S} => M u.val y - P u.val y)
      (fun v : {y // y ∈ T} => if v.val = y then 1 else 0)) j
  have he : A * B = M := by
    ext x y
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
    change P x y + (∑ u : {x // x ∉ S}, (if x = u.val then 1 else 0) *
      (M u.val y - P u.val y)) + _ = _
    by_cases hx : x ∈ S
    · have hzero : ∀ u : {x // x ∉ S}, x ≠ u.val := fun u h => u.property (h ▸ hx)
      simp only [hzero, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
      change P x y + (∑ v : {y // y ∈ T},
        (if x ∈ S then M x v.val - P x v.val else 0) * (if v.val = y then 1 else 0)) = _
      by_cases hy : y ∈ T
      · let v : {y // y ∈ T} := ⟨y, hy⟩
        rw [Finset.sum_eq_single v]
        · simp [v, hx]
        · intro u _ hn
          have hne : u.val ≠ y := fun h => hn (Subtype.ext h)
          simp [hne]
        · simp
      · have hzero : ∀ v : {y // y ∈ T}, v.val ≠ y := fun v h => hy (h ▸ v.property)
        simp [hx, hzero, P, hcover x hx y hy]
    · have hz : (∑ v : {y // y ∈ T},
          (if x ∈ S then M x v.val - P x v.val else 0) * (if v.val = y then 1 else 0)) = 0 := by
        simp [hx]
      change P x y + (∑ u : {x // x ∉ S}, (if x = u.val then 1 else 0) *
          (M u.val y - P u.val y)) + (∑ v : {y // y ∈ T},
          (if x ∈ S then M x v.val - P x v.val else 0) * (if v.val = y then 1 else 0)) = _
      rw [hz, add_zero]
      let u : {x // x ∉ S} := ⟨x, hx⟩
      rw [Finset.sum_eq_single u]
      · simp [u]
      · intro v _ hn
        have hne : x ≠ v.val := fun h => hn (Subtype.ext h.symm)
        simp [hne]
      · simp
  have hr := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
  rw [he, Matrix.rank_of_isUnit _ hM] at hr
  change Fintype.card I ≤ Fintype.card H at hr
  simp only [H, Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_coe] at hr
  have hs := Finset.card_le_univ S
  omega

theorem extract_errors {I K F : Type} [Fintype I] [Fintype K] [DecidableEq I] [Field F]
    (M : Matrix I I F) (hM : IsUnit M) (a : I → K → F) (b : K → I → F)
    (err : I → I → Prop)
    (heq : ∀ x y, ¬ err x y → M x y = ∑ i : K, a x i * b i y) :
    ∃ X Y : Fin (Fintype.card I - Fintype.card K) ↪ I, ∀ t, err (X t) (Y t) := by
  classical
  let q := Fintype.card K
  let E (x : I) := Finset.univ.filter (err x)
  let N (x : I) : Finset (I ⊕ Fin q) := (E x).disjSum Finset.univ
  have hall : ∀ S : Finset I, S.card ≤ (S.biUnion N).card := by
    intro S
    by_cases hS : S.Nonempty
    · let T := S.biUnion E
      have he : S.biUnion N = T.disjSum (Finset.univ : Finset (Fin q)) := by
        ext y
        cases y with
        | inl y => simp [N, T]
        | inr i => simpa [N] using (show ∃ a, a ∈ S from hS)
      rw [he, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin, add_comm]
      apply neighbor_count M hM a b S T
      intro x hx y hy
      apply heq x y
      intro h
      exact hy (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS]
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hall
  let Real (x : I) := ∃ y : I, f x = Sum.inl y
  have hDummy (x : {x // ¬ Real x}) : ∃ d : Fin q, f x.val = Sum.inr d := by
    cases h : f x.val with
    | inl y => exact (x.property ⟨y, h⟩).elim
    | inr d => exact ⟨d, rfl⟩
  choose g hg using hDummy
  have hgInj : Function.Injective g := by
    intro x y h
    exact Subtype.ext (hf ((hg x).trans (h ▸ (hg y).symm)))
  have hbound := Fintype.card_le_of_injective g hgInj
  rw [Fintype.card_subtype_compl, Fintype.card_fin] at hbound
  obtain ⟨emb⟩ : Nonempty (Fin (Fintype.card I - q) ↪ {x // Real x}) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    omega
  choose right hright using fun x : {x // Real x} => x.property
  have hrInj : Function.Injective right := by
    intro x y h
    exact Subtype.ext (hf ((hright x).trans (h ▸ (hright y).symm)))
  refine ⟨emb.trans ⟨Subtype.val, Subtype.val_injective⟩, emb.trans ⟨right, hrInj⟩, ?_⟩
  intro t
  have hh := hmem (emb t).val
  rw [hright (emb t)] at hh
  simpa [N, E] using hh

end PEqualNP.Outside.L_lib_3181_aux

namespace PEqualNP.Outside.L_lib_3181_aux

open scoped BigOperators

abbrev Graph (V : Type) := Finset (Finset V)

def edge {V : Type} [DecidableEq V] (u v : V) : Finset V := {u, v}

theorem edge_eq_iff {V : Type} [DecidableEq V] {a b c d : V}
    (hab : a ≠ b) (hcd : c ≠ d) :
    edge a b = edge c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a = c ∨ a = d := by
      have : a ∈ edge c d := h ▸ (by simp [edge] : a ∈ edge a b)
      simpa [edge] using this
    have hb : b = c ∨ b = d := by
      have : b ∈ edge c d := h ▸ (by simp [edge] : b ∈ edge a b)
      simpa [edge] using this
    aesop
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Finset.pair_comm _ _

noncomputable def edges (n : Nat) : Graph (Fin n) :=
  @Finset.filter _ (fun a => a.card = 2) (fun _ => Classical.propDecidable _) Finset.univ

def arcFin (n : Nat) (A : Graph (Fin n)) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n)).offDiag |>.filter (fun u => edge u.1 u.2 ∈ A)

theorem mem_edges {n : Nat} {u v : Fin n} (h : u ≠ v) : edge u v ∈ edges n := by
  simp [edges, edge, h]

theorem arc_card {n : Nat} (A : Graph (Fin n)) (hA : A ⊆ edges n) :
    (arcFin n A).card = 2 * A.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun u => edge u.1 u.2) (t := A)]
  · have hc (e) (he : e ∈ A) :
        ((arcFin n A).filter (fun u => edge u.1 u.2 = e)).card = 2 := by
      have hs : e.card = 2 := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp (hA he) |>.2
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
      have hset : (arcFin n A).filter (fun u => edge u.1 u.2 = edge a b) =
          {(a,b), (b,a)} := by
        ext ⟨x,y⟩
        by_cases hxy : x = y
        · subst y
          simp [arcFin]
          aesop
        · simp only [arcFin, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rw [edge_eq_iff hxy hab]
          constructor
          · exact fun h => h.2
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨hab, he⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨hab.symm, by simpa only [edge, Finset.pair_comm y x] using he⟩,
                Or.inr ⟨rfl, rfl⟩⟩
      change ((arcFin n A).filter (fun u => edge u.1 u.2 = edge a b)).card = 2
      rw [hset]
      simp [hab]
    rw [Finset.sum_congr rfl hc]
    simp [Nat.mul_comm]
  · intro u hu
    exact (Finset.mem_filter.mp hu).2

theorem all_arc_card (n : Nat) : (arcFin n (edges n)).card = n * n - n := by
  suffices arcFin n (edges n) = (Finset.univ : Finset (Fin n)).offDiag by
    rw [this, Finset.offDiag_card]
    simp
  ext ⟨a,b⟩
  simpa [arcFin] using (fun h : a ≠ b => mem_edges h)

def frameOf {n : Nat} (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Fin 4 ↪ Fin n :=
  ⟨![a,b,c,d], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩

noncomputable def goodFrames {n : Nat} (A B : Graph (Fin n)) : Finset (Fin 4 ↪ Fin n) :=
  Finset.univ.filter (fun f => edge (f 0) (f 1) ∈ A ∧ edge (f 2) (f 3) ∈ B)

theorem avoid_card {n : Nat} (B : Graph (Fin n)) (a b : Fin n) :
    (arcFin n B).card ≤
      ((arcFin n B).filter (fun u => u.1 ≠ a ∧ u.1 ≠ b ∧ u.2 ≠ a ∧ u.2 ≠ b)).card + 4*n := by
  let bad (u : Fin n × Fin n) := ¬ (u.1 ≠ a ∧ u.1 ≠ b ∧ u.2 ≠ a ∧ u.2 ≠ b)
  let C (v : Fin n) := (Finset.univ : Finset (Fin n)).image (fun x => (v,x))
  let D (v : Fin n) := (Finset.univ : Finset (Fin n)).image (fun x => (x,v))
  have sub : (arcFin n B).filter bad ⊆ C a ∪ C b ∪ D a ∪ D b := by
    intro ⟨u,v⟩ hm
    have hb := (Finset.mem_filter.mp hm).2
    change ¬ (u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b) at hb
    have ha : u = a ∨ u = b ∨ v = a ∨ v = b := by
      push Not at hb
      tauto
    simpa [C, D, or_assoc, eq_comm] using ha
  have hC (v) : (C v).card ≤ n := (Finset.card_image_le).trans_eq (by simp)
  have hD (v) : (D v).card ≤ n := (Finset.card_image_le).trans_eq (by simp)
  have h1 := Finset.card_union_le (C a) (C b)
  have h2 := Finset.card_union_le (C a ∪ C b) (D a)
  have h3 := Finset.card_union_le (C a ∪ C b ∪ D a) (D b)
  have h4 := Finset.card_le_card sub
  have ht := Finset.card_filter_add_card_filter_not (s := arcFin n B)
    (fun u => u.1 ≠ a ∧ u.1 ≠ b ∧ u.2 ≠ a ∧ u.2 ≠ b)
  change _ + ((arcFin n B).filter bad).card = _ at ht
  have := hC a
  have := hC b
  have := hD a
  have := hD b
  omega

theorem frames_dense {n : Nat} (hn : 33 ≤ n) (A B : Graph (Fin n))
    (hA : A ⊆ edges n) (hB : B ⊆ edges n)
    (ba : (edges n).card ≤ 4*A.card) (bb : (edges n).card ≤ 4*B.card) :
    Fintype.card (Fin 4 ↪ Fin n) ≤ 32*(goodFrames A B).card := by
  classical
  let N := n*n-n
  have hN : 2 * (edges n).card = N := (arc_card _ (Finset.Subset.rfl)).symm.trans (all_arc_card n)
  have hred : N ≤ 4*(arcFin n A).card := by rw [arc_card A hA, ← hN]; omega
  have hblue : N ≤ 4*(arcFin n B).card := by rw [arc_card B hB, ← hN]; omega
  have hnN : 32*n ≤ N := by
    have h := Nat.mul_le_mul_left n (show 33 ≤ n from hn)
    change 32*n ≤ n*n-n
    omega
  let F := goodFrames A B
  let proj (f : Fin 4 ↪ Fin n) := (f 0, f 1)
  have fmem : ∀ f ∈ F, proj f ∈ arcFin n A := by
    intro f hf
    have hr := (Finset.mem_filter.mp hf).2.1
    simp [proj, arcFin, hr, show f 0 ≠ f 1 from fun h => by have := f.injective h; contradiction]
  have hFib (u) (hu : u ∈ arcFin n A) : N ≤ 8*(F.filter (fun f => proj f = u)).card := by
    let V := (arcFin n B).filter (fun v => v.1 ≠ u.1 ∧ v.1 ≠ u.2 ∧ v.2 ≠ u.1 ∧ v.2 ≠ u.2)
    have hV : N ≤ 8*V.card := by
      have := avoid_card B u.1 u.2
      change (arcFin n B).card ≤ V.card + 4*n at this
      omega
    have hc : V.card ≤ (F.filter (fun f => proj f = u)).card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      have ha : u.1 ≠ u.2 := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hu).1).2.2
      let map (v : V) : Fin 4 ↪ Fin n := by
        have hh := Finset.mem_filter.mp v.property
        exact frameOf u.1 u.2 v.val.1 v.val.2 ha hh.2.1.symm hh.2.2.2.1.symm
          hh.2.2.1.symm hh.2.2.2.2.symm
          (Finset.mem_offDiag.mp (Finset.mem_filter.mp hh.1).1).2.2
      have hm (v : V) : map v ∈ F.filter (fun f => proj f = u) := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · exact (Finset.mem_filter.mp hu).2
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp v.property).1).2
        · exact Prod.ext rfl rfl
      apply Fintype.card_le_of_injective (fun v : V => (⟨map v, hm v⟩ : ↥(F.filter (fun f => proj f = u))))
      intro v w h
      have hh := congrArg Subtype.val h
      exact Subtype.ext (Prod.ext
        (congrArg (fun f : Fin 4 ↪ Fin n => f 2) hh)
        (congrArg (fun f : Fin 4 ↪ Fin n => f 3) hh))
    exact hV.trans (Nat.mul_le_mul_left _ hc)
  have hb : (arcFin n A).card * N ≤ 8*F.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := proj) fmem, Finset.mul_sum]
    simpa using Finset.sum_le_sum hFib
  have hb' : N*N ≤ 32*F.card := by
    calc
      N*N ≤ (4*(arcFin n A).card)*N := Nat.mul_le_mul_right _ hred
      _ = 4*((arcFin n A).card*N) := Nat.mul_assoc _ _ _
      _ ≤ 4*(8*F.card) := Nat.mul_le_mul_left _ hb
      _ = _ := by omega
  apply le_trans _ hb'
  let U := arcFin n (edges n)
  have hu : U.card = N := all_arc_card n
  rw [← hu, ← Fintype.card_coe, ← Fintype.card_prod]
  let g (f : Fin 4 ↪ Fin n) : U × U := by
    have h01 : f 0 ≠ f 1 := fun h => by have := f.injective h; contradiction
    have h23 : f 2 ≠ f 3 := fun h => by have := f.injective h; contradiction
    exact (⟨(f 0, f 1), by simp [U, arcFin, h01, mem_edges h01]⟩,
      ⟨(f 2, f 3), by simp [U, arcFin, h23, mem_edges h23]⟩)
  apply Fintype.card_le_of_injective g
  intro f f' he
  apply Function.Embedding.ext
  intro i
  fin_cases i
  · simpa [g] using congrArg (fun v : U × U => v.1.val.1) he
  · simpa [g] using congrArg (fun v : U × U => v.1.val.2) he
  · simpa [g] using congrArg (fun v : U × U => v.2.val.1) he
  · simpa [g] using congrArg (fun v : U × U => v.2.val.2) he


theorem permutation_dense {n : Nat} {F : Finset (Fin 4 ↪ Fin n)}
    (hF : Fintype.card (Fin 4 ↪ Fin n) ≤ 32*F.card) (f : Fin 4 ↪ Fin n) :
    Fintype.card (Equiv.Perm (Fin n)) ≤
      32*((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ => f.trans σ.toEmbedding ∈ F)).card := by
  classical
  let P := (Finset.univ : Finset (Equiv.Perm (Fin n)))
  let e (σ : Equiv.Perm (Fin n)) := f.trans σ.toEmbedding
  let W (g : Fin 4 ↪ Fin n) := P.filter (fun σ => e σ = g)
  have hW (g : Fin 4 ↪ Fin n) : (W g).card = (W f).card := by
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair g f g.injective f.injective
    let sh : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
      { toFun := fun σ => σ.trans τ
        invFun := fun σ => σ.trans τ.symm
        left_inv := fun σ => by ext x; simp
        right_inv := fun σ => by ext x; simp }
    have h : (W g).map sh.toEmbedding = W f := by
      ext σ
      rw [Finset.mem_map]
      simp only [W, P, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨γ, hγ, rfl⟩
        apply Function.Embedding.ext
        intro i
        change τ (γ (f i)) = f i
        rw [show γ (f i) = g i from congrArg (fun u : Fin 4 ↪ Fin n => u i) hγ, hτ]
      · intro hσ
        refine ⟨sh.symm σ, ?_, sh.apply_symm_apply σ⟩
        apply Function.Embedding.ext
        intro i
        change τ.symm (σ (f i)) = g i
        rw [show σ (f i) = f i from congrArg (fun u : Fin 4 ↪ Fin n => u i) hσ, ← hτ]
        simp
    rw [← h, Finset.card_map]
  have hc (V : Finset (Fin 4 ↪ Fin n)) : (P.filter (fun σ => e σ ∈ V)).card = V.card*(W f).card := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter P V e]
    change (∑ g ∈ V, (W g).card) = _
    simp only [hW, Finset.sum_const, Nat.nsmul_eq_mul]
  have hall := hc Finset.univ
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] at hall
  change P.card ≤ 32*(P.filter (fun σ => e σ ∈ F)).card
  rw [hall, hc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hF

theorem select_cells {n k : Nat} {F : Finset (Fin 4 ↪ Fin n)}
    (hF : Fintype.card (Fin 4 ↪ Fin n) ≤ 32*F.card) (f : Fin k × Fin k → Fin 4 ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), ∃ S : Finset (Fin k × Fin k),
      S.card = (k*k+31)/32 ∧ ∀ c ∈ S, (f c).trans σ.toEmbedding ∈ F := by
  classical
  let P := (Finset.univ : Finset (Equiv.Perm (Fin n)))
  let C := (Finset.univ : Finset (Fin k × Fin k))
  let good (σ : Equiv.Perm (Fin n)) (c : Fin k × Fin k) := (f c).trans σ.toEmbedding ∈ F
  have b : ∀ c ∈ C, P.card ≤ 32*(P.filter (fun σ => good σ c)).card := by
    intro c _
    simpa [P, good] using permutation_dense hF (f c)
  have e : ∑ c ∈ C, (P.filter (fun σ => good σ c)).card =
      ∑ σ ∈ P, (C.filter (good σ)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have sum_le := Finset.sum_le_sum b
  simp only [Finset.sum_const, Nat.nsmul_eq_mul, ← Finset.mul_sum, e] at sum_le
  have find : ∃ σ : Equiv.Perm (Fin n), C.card ≤ 32*(C.filter (good σ)).card := by
    by_contra! no
    have hlt : ∑ σ ∈ P, 32*(C.filter (good σ)).card < ∑ _σ ∈ P, C.card :=
      Finset.sum_lt_sum_of_nonempty (by exact ⟨1, Finset.mem_univ _⟩) (fun σ _ => no σ)
    rw [← Finset.mul_sum, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm P.card] at hlt
    omega
  obtain ⟨σ, hσ⟩ := find
  have hcard : (k*k+31)/32 ≤ (C.filter (good σ)).card := by
    have hC : C.card = k*k := by simp [C, Fintype.card_prod]
    omega
  obtain ⟨S, hS, he⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨σ, S, he, fun c hc => (Finset.mem_filter.mp (hS hc)).2⟩

end PEqualNP.Outside.L_lib_3181_aux

namespace PEqualNP.Outside.L_lib_3181_aux

abbrev Vert (k : Nat) := (Fin 10 × Fin k) ⊕ Fin 3

def slot (g : Fin 5) (b : Fin 2) : Fin 10 := finProdFinEquiv (g, b)

def vtx {k : Nat} (g : Fin 5) (b : Fin 2) (i : Fin k) : Vert k := Sum.inl (slot g b, i)

def pal {k : Nat} (j : Fin 3) : Vert k := Sum.inr j

theorem vtx_eq {k : Nat} {g g' : Fin 5} {b b' : Fin 2} {i i' : Fin k} :
    vtx g b i = vtx g' b' i' ↔ g = g' ∧ b = b' ∧ i = i' := by
  simp [vtx, slot, and_assoc]

@[simp] theorem vtx_ne_pal {k : Nat} (g : Fin 5) (b : Fin 2) (i : Fin k) (j : Fin 3) :
    vtx g b i ≠ pal j := by simp [vtx, pal]

def other (b : Fin 2) : Fin 3 := if b = 0 then 1 else 2

def lastColor (b : Fin 2) : Fin 3 := if b = 0 then 2 else 1

theorem other_ne_zero (b : Fin 2) : other b ≠ 0 := by fin_cases b <;> decide
theorem last_ne_zero (b : Fin 2) : lastColor b ≠ 0 := by fin_cases b <;> decide
theorem other_ne_last (b : Fin 2) : other b ≠ lastColor b := by fin_cases b <;> decide

theorem color_options (b : Fin 2) (x : Fin 3) :
    x = 0 ∨ x = other b ∨ x = lastColor b := by fin_cases b <;> fin_cases x <;> decide

def pathV {k : Nat} (b : Fin 2) (i : Fin (k+1)) : Vert k :=
  if i.val = 0 then pal 0
  else if hi : i.val < k then vtx 4 b ⟨i.val, hi⟩
  else pal (lastColor b)

def basePair {k : Nat} (u v : Vert k) : Prop :=
  (∃ a b : Fin 3, a ≠ b ∧ u = pal a ∧ v = pal b) ∨
  (∃ (g : Fin 5) (b : Fin 2) (i : Fin k), g.val ≤ 2 ∧ u = vtx g b i ∧ v = pal (lastColor b)) ∨
  (∃ (g : Fin 5) (b : Fin 2) (i : Fin k), g.val ≤ 1 ∧ u = vtx g b i ∧ v = vtx 2 b i) ∨
  (∃ (b : Fin 2) (i : Fin k), u = vtx 3 b i ∧ v = vtx 0 b i) ∨
  (∃ (b : Fin 2) (i : Fin k), u = vtx 3 b i ∧ (v = pathV b i.castSucc ∨ v = pathV b i.succ)) ∨
  (∃ (b : Fin 2) (i : Fin (k+1)), u = pathV b i ∧ v = pal (other b))

theorem path_ne_vtx {k : Nat} (b : Fin 2) (i : Fin (k+1))
    (g : Fin 5) (h : g ≠ 4) (d : Fin 2) (j : Fin k) :
    pathV b i ≠ vtx g d j := by
  unfold pathV
  split_ifs <;> simp [vtx_eq, h, Ne.symm]

theorem basePair_ne {k : Nat} {u v : Vert k} (hb : basePair u v) : u ≠ v := by
  rcases hb with (⟨a,b,h,rfl,rfl⟩ | ⟨g,b,i,_,rfl,rfl⟩ | ⟨g,b,i,h,rfl,rfl⟩ |
    ⟨b,i,rfl,rfl⟩ | ⟨b,i,rfl,h⟩ | ⟨b,i,rfl,rfl⟩)
  · simpa [pal] using h
  · exact vtx_ne_pal _ _ _ _
  · have hg : g ≠ 2 := fun hh => by subst g; contradiction
    simp [vtx_eq, hg]
  · simp [vtx_eq]
  · rcases h with rfl | rfl <;>
      exact (path_ne_vtx _ _ _ (by decide) _ _).symm
  · unfold pathV
    split_ifs
    · simpa [pal] using (other_ne_zero b).symm
    · exact vtx_ne_pal _ _ _ _
    · simpa [pal] using (other_ne_last b).symm

theorem no_base_cell {k : Nat} (g : Fin 5) (hg : g.val ≤ 1) (i j : Fin k) :
    ¬ basePair (vtx g 0 i) (vtx g 1 j) ∧ ¬ basePair (vtx g 1 j) (vtx g 0 i) := by
  have HH (b d : Fin 2) (x y : Fin k) : ¬ basePair (vtx g b x) (vtx g d y) := by
    rintro (⟨a,e,_,ha,_⟩ | ⟨q,e,z,_,_,ha⟩ | ⟨q,e,z,_,_,ha⟩ |
      ⟨e,z,ha,_⟩ | ⟨e,z,ha,_⟩ | ⟨e,z,_,ha⟩)
    · exact vtx_ne_pal _ _ _ _ ha
    · exact vtx_ne_pal _ _ _ _ ha
    · have hh := (vtx_eq.mp ha).1
      subst g
      contradiction
    · have hh := (vtx_eq.mp ha).1
      subst g
      contradiction
    · have hh := (vtx_eq.mp ha).1
      subst g
      contradiction
    · exact vtx_ne_pal _ _ _ _ ha
  exact ⟨HH 0 1 i j, HH 1 0 j i⟩

def matVert {n k : Nat} (hn : 10*k+3 ≤ n) : Vert k ↪ Fin n :=
  ((Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin 3))).trans finSumFinEquiv).toEmbedding.trans
    ⟨Fin.castLE hn, Fin.castLE_injective hn⟩

def gridFrame {n k : Nat} (hn : 10*k+3 ≤ n) (z : Fin k × Fin k) : Fin 4 ↪ Fin n :=
  frameOf (matVert hn (vtx 0 0 z.1)) (matVert hn (vtx 0 1 z.2))
    (matVert hn (vtx 1 0 z.1)) (matVert hn (vtx 1 1 z.2))
    (fun hh => by have h := vtx_eq.mp ((matVert hn).injective hh); simp at h)
    (fun hh => by have h := vtx_eq.mp ((matVert hn).injective hh); simp at h)
    (fun hh => by have h := vtx_eq.mp ((matVert hn).injective hh); simp at h)
    (fun hh => by have h := vtx_eq.mp ((matVert hn).injective hh); simp at h)
    (fun hh => by have h := vtx_eq.mp ((matVert hn).injective hh); simp at h)
    (fun hh => by have h := vtx_eq.mp ((matVert hn).injective hh); simp at h)

theorem exists_zero_on_path {k : Nat} (r : Fin k → Fin 3) (s : Fin (k+1) → Fin 3)
    (z : Fin k → Fin 3) (b : Fin 2)
    (hstart : s 0 = 0) (hend : s (Fin.last k) = lastColor b)
    (hr : ∀ i, r i ≠ lastColor b) (hs : ∀ i, s i ≠ other b)
    (hz : ∀ i, z i ≠ r i ∧ z i ≠ s i.castSucc ∧ z i ≠ s i.succ) :
    ∃ i, r i = 0 := by
  by_contra! hno
  have r' (i) : r i = other b := by
    rcases color_options b (r i) with h | h | h
    · exact (hno i h).elim
    · exact h
    · exact (hr i h).elim
  have step (i : Fin k) : s i.castSucc = s i.succ := by
    obtain ⟨ha, hb, hc⟩ := hz i
    rw [r' i] at ha
    rcases color_options b (z i) with hv | hv | hv
    · have H (j : Fin (k+1)) (hj : z i ≠ s j) : s j = lastColor b := by
        rcases color_options b (s j) with h | h | h
        · exact (hj (hv.trans h.symm)).elim
        · exact (hs j h).elim
        · exact h
      rw [H _ hb, H _ hc]
    · exact (ha hv).elim
    · have H (j : Fin (k+1)) (hj : z i ≠ s j) : s j = 0 := by
        rcases color_options b (s j) with h | h | h
        · exact h
        · exact (hs j h).elim
        · exact (hj (hv.trans h.symm)).elim
      rw [H _ hb, H _ hc]
  have hs0 (i : Fin (k+1)) : s i = 0 := by
    induction i using Fin.induction with
    | zero => exact hstart
    | succ i ih => exact (step i).symm.trans ih
  exact last_ne_zero b (hend.symm.trans (hs0 (Fin.last k)))

theorem palette_normalize {k : Nat} (c : Vert k → Fin 3)
    (h : ∀ u v, basePair u v → c u ≠ c v) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, σ (c (pal i)) = i := by
  have hinj : Function.Injective (fun i : Fin 3 => c (pal i)) := by
    intro i j eq
    by_contra ne
    exact h _ _ (Or.inl ⟨i,j,ne,rfl,rfl⟩) eq
  exact Equiv.Perm.exists_extending_pair _ id hinj Function.injective_id

theorem normalized_cell {k : Nat} (hk : 0 < k) (c : Vert k → Fin 3)
    (hp : ∀ i, c (pal i) = i)
    (h : ∀ u v, basePair u v → c u ≠ c v) :
    ∃ ij : Fin k × Fin k, ∀ g : Fin 5, g.val ≤ 1 →
      c (vtx g 0 ij.1) = 0 ∧ c (vtx g 1 ij.2) = 0 := by
  have hlim (g : Fin 5) (b : Fin 2) (i : Fin k) (hg : g.val ≤ 2) :
      c (vtx g b i) ≠ lastColor b := by
    simpa only [hp] using h _ _ (Or.inr (Or.inl ⟨g,b,i,hg,rfl,rfl⟩))
  have hpath (b : Fin 2) : ∃ i : Fin k, c (vtx 0 b i) = 0 := by
    apply exists_zero_on_path (fun i => c (vtx 0 b i)) (fun i => c (pathV b i))
      (fun i => c (vtx 3 b i)) b
    · simp [pathV, hp]
    · have hk' : k ≠ 0 := by omega
      simp [pathV, hp, hk']
    · exact fun i => hlim 0 b i (by decide)
    · intro i
      simpa only [hp] using h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b,i,rfl,rfl⟩)))))
    · intro i
      exact ⟨h _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨b,i,rfl,rfl⟩)))),
        h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b,i,rfl,Or.inl rfl⟩))))),
        h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b,i,rfl,Or.inr rfl⟩)))))⟩
  obtain ⟨i, hi⟩ := hpath 0
  obtain ⟨j, hj⟩ := hpath 1
  have hcopy (g : Fin 5) (b : Fin 2) (i : Fin k) (hg : g.val ≤ 1)
      (h0 : c (vtx 0 b i) = 0) : c (vtx g b i) = 0 := by
    have hz : c (vtx 2 b i) = other b := by
      have hn := h (vtx 0 b i) (vtx 2 b i)
        (Or.inr (Or.inr (Or.inl ⟨0,b,i,by decide,rfl,rfl⟩)))
      rw [h0] at hn
      rcases color_options b (c (vtx 2 b i)) with hh | hh | hh
      · exact (hn hh.symm).elim
      · exact hh
      · exact (hlim 2 b i (by decide) hh).elim
    have hn := h (vtx g b i) (vtx 2 b i) (Or.inr (Or.inr (Or.inl ⟨g,b,i,hg,rfl,rfl⟩)))
    rw [hz] at hn
    rcases color_options b (c (vtx g b i)) with hh | hh | hh
    · exact hh
    · exact (hn hh).elim
    · exact (hlim g b i (by omega) hh).elim
  exact ⟨(i,j), fun g hg => ⟨hcopy g 0 i hg hi, hcopy g 1 j hg hj⟩⟩


def selColor (b : Fin 2) {k : Nat} (t : Fin k) (i : Fin k) : Fin 3 :=
  if i = t then 0 else other b

def midColor (b : Fin 2) {k : Nat} (t : Fin k) (i : Fin k) : Fin 3 :=
  if i = t then other b else 0

def gateColor (b : Fin 2) {k : Nat} (t : Fin k) (i : Fin k) : Fin 3 :=
  if i = t then other b else if i.val < t.val then lastColor b else 0

def trackColor (b : Fin 2) {k : Nat} (t : Fin k) (i : Nat) : Fin 3 :=
  if i ≤ t.val then 0 else lastColor b

def witnessColor {k : Nat} (ij : Fin k × Fin k) : Vert k → Fin 3 :=
  Sum.elim (fun x =>
    let gb := (finProdFinEquiv (m := 5) (n := 2)).symm x.1
    let t := if gb.2 = 0 then ij.1 else ij.2
    if gb.1.val ≤ 1 then selColor gb.2 t x.2
    else if gb.1 = 2 then midColor gb.2 t x.2
    else if gb.1 = 3 then gateColor gb.2 t x.2
    else trackColor gb.2 t x.2.val) id

@[simp] theorem witness_pal {k : Nat} (ij : Fin k × Fin k) (a : Fin 3) :
    witnessColor ij (pal a) = a := rfl

theorem witness_vtx {k : Nat} (ij : Fin k × Fin k) (g : Fin 5) (b : Fin 2) (i : Fin k) :
    witnessColor ij (vtx g b i) =
    let t := if b = 0 then ij.1 else ij.2
    if g.val ≤ 1 then selColor b t i
    else if g = 2 then midColor b t i
    else if g = 3 then gateColor b t i
    else trackColor b t i.val := by
  simp [witnessColor, vtx, slot]

theorem witness_path {k : Nat} (ij : Fin k × Fin k) (b : Fin 2) (i : Fin (k+1)) :
    witnessColor ij (pathV b i) = trackColor b (if b = 0 then ij.1 else ij.2) i.val := by
  let t := if b = 0 then ij.1 else ij.2
  have ht : t.val < k := t.isLt
  change _ = trackColor b t i.val
  unfold pathV
  split_ifs with hi hk
  · simp [trackColor, hi]
  · simp [witness_vtx, trackColor, t]
  · have ht' : ¬ i.val ≤ t.val := by omega
    simp [trackColor, ht']

theorem witness_base {k : Nat} (ij : Fin k × Fin k) (u v : Vert k) (h : basePair u v) :
    witnessColor ij u ≠ witnessColor ij v := by
  rcases h with (⟨a,b,h,rfl,rfl⟩ | ⟨g,b,i,h,rfl,rfl⟩ | ⟨g,b,i,h,rfl,rfl⟩ |
    ⟨b,i,rfl,rfl⟩ | ⟨b,i,rfl,h⟩ | ⟨b,i,rfl,rfl⟩)
  · simpa using h
  · rw [witness_vtx, witness_pal]
    have hg : g.val ≤ 1 ∨ g = 2 := by
      by_cases hg : g.val ≤ 1
      · exact Or.inl hg
      · exact Or.inr (Fin.ext (by omega))
    rcases hg with hg | hg
    · simp only [hg, ↓reduceIte, selColor]
      split_ifs <;> first | exact (last_ne_zero b).symm | exact other_ne_last b
    · subst g
      simp [midColor]
      split_ifs <;> first | exact other_ne_last b | exact (last_ne_zero b).symm
  · simp only [witness_vtx, h, ↓reduceIte, show ¬ ((2 : Fin 5).val ≤ 1) by decide, selColor, midColor]
    split_ifs <;> first | exact (other_ne_zero b).symm | exact other_ne_zero b
  · simp only [witness_vtx, show ¬ ((3 : Fin 5).val ≤ 1) by decide,
      show (3 : Fin 5) ≠ 2 by decide, show (0 : Fin 5).val ≤ 1 by decide, ↓reduceIte, gateColor, selColor]
    split_ifs <;> first | exact other_ne_zero b | exact (other_ne_last b).symm |
      exact (other_ne_zero b).symm
  · rcases h with rfl | rfl
    · simp only [witness_path, witness_vtx, show ¬ ((3 : Fin 5).val ≤ 1) by decide,
        show (3 : Fin 5) ≠ 2 by decide, ↓reduceIte, gateColor, trackColor, Fin.val_castSucc]
      split_ifs with h1 h2 h3 h4 h5
      all_goals first | exact other_ne_zero b | exact other_ne_last b |
        exact last_ne_zero b | exact (last_ne_zero b).symm |
        (exfalso; simp only [Fin.ext_iff] at *; omega)
    · simp only [witness_path, witness_vtx, show ¬ ((3 : Fin 5).val ≤ 1) by decide,
        show (3 : Fin 5) ≠ 2 by decide, ↓reduceIte, gateColor, trackColor, Fin.val_succ]
      split_ifs with h1 h2 h3 h4 h5
      all_goals first | exact other_ne_zero b | exact other_ne_last b |
        exact last_ne_zero b | exact (last_ne_zero b).symm |
        (exfalso; simp only [Fin.ext_iff] at *; omega)
  · rw [witness_path, witness_pal]
    unfold trackColor
    split_ifs <;> first | exact (other_ne_zero b).symm | exact (other_ne_last b).symm

theorem witness_grid {k : Nat} (ij c : Fin k × Fin k) (g : Fin 5)
    (hg : g.val ≤ 1) (hc : c ≠ ij) :
    witnessColor ij (vtx g 0 c.1) ≠ witnessColor ij (vtx g 1 c.2) := by
  simp only [witness_vtx, hg, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, selColor]
  split_ifs with h1 h2 h3
  · exact (hc (Prod.ext h1 h2)).elim
  · decide
  · decide
  · decide


def Proper {V : Type} (G : Graph V) : Prop :=
  ∃ c : V → Fin 3, ∀ a ∈ G, ∀ u ∈ a, ∀ v ∈ a, u ≠ v → c u ≠ c v

theorem pair_color {V : Type} [DecidableEq V] (c : V → Fin 3) {a b : V}
    (h : c a ≠ c b) :
    ∀ u ∈ edge a b, ∀ v ∈ edge a b, u ≠ v → c u ≠ c v := by
  simp only [edge, Finset.mem_insert, Finset.mem_singleton]
  rintro u (rfl | rfl) v (rfl | rfl) huv
  · exact (huv rfl).elim
  · exact h
  · exact h.symm
  · exact (huv rfl).elim

noncomputable def baseGraph {n k : Nat} (f : Vert k ↪ Fin n) : Graph (Fin n) := by
  classical
  exact Finset.univ.filter (fun a => ∃ u v, basePair u v ∧ a = edge (f u) (f v))

theorem mem_baseGraph {n k : Nat} (f : Vert k ↪ Fin n) (a : Finset (Fin n)) :
    a ∈ baseGraph f ↔ ∃ u v, basePair u v ∧ a = edge (f u) (f v) := by
  simp [baseGraph]

def cellEdge {n k : Nat} (f : Vert k ↪ Fin n) (g : Fin 5) (c : Fin k × Fin k) : Finset (Fin n) :=
  edge (f (vtx g 0 c.1)) (f (vtx g 1 c.2))

theorem cellEnd_ne {n k : Nat} (f : Vert k ↪ Fin n) (g : Fin 5) (c : Fin k × Fin k) :
    f (vtx g 0 c.1) ≠ f (vtx g 1 c.2) := by
  intro eq
  have h := vtx_eq.mp (f.injective eq)
  simp at h

theorem cellEdge_inj {n k : Nat} (f : Vert k ↪ Fin n) (g : Fin 5) :
    Function.Injective (cellEdge f g) := by
  intro i j hh
  rcases (edge_eq_iff (cellEnd_ne f g i) (cellEnd_ne f g j)).mp hh with ⟨h1,h2⟩ | ⟨h1,_⟩
  · exact Prod.ext (vtx_eq.mp (f.injective h1)).2.2 (vtx_eq.mp (f.injective h2)).2.2
  · have h := vtx_eq.mp (f.injective h1)
    simp at h

theorem red_blue_ne {n k : Nat} (f : Vert k ↪ Fin n) (c d : Fin k × Fin k) :
    cellEdge f 0 c ≠ cellEdge f 1 d := by
  intro hh
  rcases (edge_eq_iff (cellEnd_ne f 0 c) (cellEnd_ne f 1 d)).mp hh with ⟨h,_⟩ | ⟨h,_⟩
  all_goals have hh := vtx_eq.mp (f.injective h); simp at hh

theorem cell_no_base {n k : Nat} (f : Vert k ↪ Fin n) (g : Fin 5) (hg : g.val ≤ 1)
    (c : Fin k × Fin k) : cellEdge f g c ∉ baseGraph f := by
  intro h
  obtain ⟨u,v,hb,he⟩ := (mem_baseGraph f _).mp h
  have hn : f u ≠ f v := fun h => basePair_ne hb (f.injective h)
  rcases (edge_eq_iff (cellEnd_ne f g c) hn).mp he with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · have h1 := f.injective h1
    have h2 := f.injective h2
    exact (no_base_cell g hg c.1 c.2).1 (h1.symm ▸ h2.symm ▸ hb)
  · have h1 := f.injective h1
    have h2 := f.injective h2
    exact (no_base_cell g hg c.1 c.2).2 (h1.symm ▸ h2.symm ▸ hb)

theorem baseGraph_sub {n k : Nat} (f : Vert k ↪ Fin n) : baseGraph f ⊆ edges n := by
  intro e he
  obtain ⟨u,v,hb,rfl⟩ := (mem_baseGraph f _).mp he
  exact mem_edges (fun h => basePair_ne hb (f.injective h))

theorem local_membership {V C : Type} [DecidableEq V] [DecidableEq C]
    (G : Graph V) (e : C → Finset V) (hinj : Function.Injective e)
    (no : ∀ c, e c ∉ G) (T : Finset C) (c : C) :
    e c ∈ G ∪ T.image e ↔ c ∈ T := by
  simp [no c, Finset.mem_image, hinj.eq_iff]

theorem grid_encoding {n k : Nat} (hk : 0 < k)
    (A : Graph (Fin n)) (f : Vert k ↪ Fin n) (S : Finset (Fin k × Fin k))
    (good : ∀ c ∈ S, cellEdge f 0 c ∈ A ∧ cellEdge f 1 c ∈ edges n \ A) :
    ∃ x y : Finset ↥S ↪ Graph (Fin n),
      (∀ T, x T ⊆ A) ∧ (∀ T, y T ⊆ edges n \ A) ∧
      (∀ T U, Proper (x T ∪ y U) ↔ ¬ T ⊆ U) := by
  classical
  let Extra := ((Finset.univ : Finset (Fin k × Fin k)) \ S).image (cellEdge f 0)
  let B := baseGraph f ∪ Extra
  let r (c : ↥S) := cellEdge f 0 c.val
  let l (c : ↥S) := cellEdge f 1 c.val
  let R (T : Finset ↥S) : Graph (Fin n) := (B ∩ A) ∪ (Finset.univ \ T).image r
  let L (U : Finset ↥S) : Graph (Fin n) := (B \ A) ∪ U.image l
  have rn : Function.Injective r := (cellEdge_inj f 0).comp Subtype.val_injective
  have ln : Function.Injective l := (cellEdge_inj f 1).comp Subtype.val_injective
  have rb (c : ↥S) : r c ∉ B := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact cell_no_base f 0 (by decide) c.val h
    · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
      have hh : i = c.val := cellEdge_inj f 0 he
      exact (Finset.mem_sdiff.mp hi).2 (hh.symm ▸ c.property)
  have lb (c : ↥S) : l c ∉ B := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact cell_no_base f 1 (by decide) c.val h
    · obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
      exact red_blue_ne f i c.val he
  have bsub : B ⊆ edges n := by
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · exact baseGraph_sub f h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact mem_edges (cellEnd_ne f 0 i)
  have xmem (T : Finset ↥S) (c : ↥S) : r c ∈ R T ↔ c ∉ T := by
    have hh := local_membership (B ∩ A) r rn
      (fun i h => rb i (Finset.mem_inter.mp h).1) (Finset.univ \ T) c
    simpa [R] using hh
  have ymem (U : Finset ↥S) (c : ↥S) : l c ∈ L U ↔ c ∈ U :=
    local_membership (B \ A) l ln (fun i h => lb i (Finset.mem_sdiff.mp h).1) U c
  have xinj : Function.Injective R := by
    intro T U eq
    ext c
    have hh := (xmem T c).symm.trans ((show r c ∈ R T ↔ r c ∈ R U by rw [eq]).trans (xmem U c))
    tauto
  have yinj : Function.Injective L := by
    intro T U eq
    ext c
    exact (ymem T c).symm.trans ((show l c ∈ L T ↔ l c ∈ L U by rw [eq]).trans (ymem U c))
  have xsub (T : Finset ↥S) : R T ⊆ A := by
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · exact (Finset.mem_inter.mp h).2
    · obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp h
      exact (good c.val c.property).1
  have ysub (U : Finset ↥S) : L U ⊆ edges n \ A := by
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · exact Finset.mem_sdiff.mpr ⟨bsub (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
    · obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp h
      exact (good c.val c.property).2
  refine ⟨⟨R,xinj⟩,⟨L,yinj⟩,xsub,ysub,?_⟩
  intro T U
  change Proper (R T ∪ L U) ↔ ¬ T ⊆ U
  have base_sub : B ⊆ R T ∪ L U := by
    intro a ha
    by_cases h : a ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ha,h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,h⟩))
  constructor
  · rintro ⟨c,hc⟩
    have he (u v : Vert k) (h : edge (f u) (f v) ∈ R T ∪ L U) (hne : f u ≠ f v) :
        c (f u) ≠ c (f v) := hc _ h _ (by simp [edge]) _ (by simp [edge]) hne
    have hb (u v : Vert k) (h : basePair u v) : c (f u) ≠ c (f v) :=
      he u v (base_sub (Finset.mem_union_left _ ((mem_baseGraph f _).mpr ⟨u,v,h,rfl⟩)))
        (fun h' => basePair_ne h (f.injective h'))
    obtain ⟨σ, hσ⟩ := palette_normalize (fun u => c (f u)) hb
    obtain ⟨ij, hij⟩ := normalized_cell hk (fun u => σ (c (f u))) hσ
      (fun u v h h' => hb u v h (σ.injective h'))
    have no (g : Fin 5) (hg : g.val ≤ 1) : cellEdge f g ij ∉ R T ∪ L U := by
      intro h
      obtain ⟨h1,h2⟩ := hij g hg
      exact he _ _ h (cellEnd_ne f g ij) (σ.injective (h1.trans h2.symm))
    by_contra hincl
    by_cases hS : ij ∈ S
    · let z : ↥S := ⟨ij,hS⟩
      have ht : z ∈ T := by
        by_contra hn
        exact no 0 (by decide) (Finset.mem_union_left _ ((xmem T z).2 hn))
      exact no 1 (by decide) (Finset.mem_union_right _ ((ymem U z).2 (hincl ht)))
    · exact no 0 (by decide) (base_sub (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨ij, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hS⟩, rfl⟩)))
  · intro hn
    have he : ∃ z ∈ T, z ∉ U := by
      by_contra! h
      exact hn h
    obtain ⟨z,hT,hU⟩ := he
    let d := witnessColor z.val
    let c := Function.extend f d (fun _ => 0)
    have hcf (v : Vert k) : c (f v) = d v := f.injective.extend_apply _ _ _
    refine ⟨c,?_⟩
    have colCell (g : Fin 5) (hg : g.val ≤ 1) (a : Fin k × Fin k) (ha : a ≠ z.val) :
        ∀ u ∈ cellEdge f g a, ∀ v ∈ cellEdge f g a, u ≠ v → c u ≠ c v := by
      apply pair_color
      rw [hcf, hcf]
      exact witness_grid z.val a g hg ha
    have colB (a : Finset (Fin n)) (ha : a ∈ B) :
        ∀ u ∈ a, ∀ v ∈ a, u ≠ v → c u ≠ c v := by
      rcases Finset.mem_union.mp ha with h | h
      · obtain ⟨u,v,hv,rfl⟩ := (mem_baseGraph f _).mp h
        apply pair_color
        rw [hcf, hcf]
        exact witness_base z.val u v hv
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
        exact colCell 0 (by decide) i (fun h => (Finset.mem_sdiff.mp hi).2 (h.symm ▸ z.property))
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact colB a (Finset.mem_inter.mp h).1
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
        exact colCell 0 (by decide) i.val (fun h => (Finset.mem_sdiff.mp hi).2 (Subtype.ext h ▸ hT))
    · rcases Finset.mem_union.mp h with h | h
      · exact colB a (Finset.mem_sdiff.mp h).1
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
        exact colCell 1 (by decide) i.val (fun h => hU (Subtype.ext h ▸ hi))

theorem diff_congr {V : Type} (D D' : DecidableEq V) (P Q : Finset V) :
    @sdiff _ (@Finset.instSDiff V D) P Q = @sdiff _ (@Finset.instSDiff V D') P Q := by
  ext x
  rw [@Finset.mem_sdiff V D, @Finset.mem_sdiff V D']

def unionUsing {V : Type} (D : DecidableEq V) (P Q : Finset V) : Finset V :=
  letI := D
  P ∪ Q

theorem union_congr {V : Type} (D D' : DecidableEq V) (P Q : Finset V) :
    unionUsing D P Q = unionUsing D' P Q := by
  unfold unionUsing
  ext x
  rw [@Finset.mem_union V D, @Finset.mem_union V D']

end PEqualNP.Outside.L_lib_3181_aux

theorem PEqualNP.Outside.L_lib_3181 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n k : Nat, 33 ≤ n → 0 < k → 12*k+5 ≤ n →
  let U := Finset (Finset (Fin n))
  let E := (Finset.univ : U).filter (fun a => a.card = 2)
  let proper := fun G : U =>
    ∃ c : Fin n → Fin 3, ∀ a ∈ G, ∀ u ∈ a, ∀ v ∈ a, u ≠ v → c u ≠ c v
  ∀ A ⊆ E, E.card ≤ 4*A.card → E.card ≤ 4*(E \ A).card →
    ∀ (p h : Nat) (e m : Fin h → Nat), p.Prime → (∀ i, 0 < e i) →
      let Q := fun i => p ^ e i
      let B := Finset.univ.prod (fun i => (Finset.range (Q i)).sum (fun j => (m i).choose j))
      let D := 2^((k*k+31)/32) - B
      ∀ (L R : ∀ i, Fin (m i) → U → Prop) (w : ∀ i, Fin (m i) → Nat)
        (decode : (Fin h → Nat) → Bool),
        ∃ X Y : Fin D ↪ U, ∀ t,
          X t ⊆ A ∧ Y t ⊆ E \ A ∧
          decode (fun i =>
            ((Finset.univ.filter (fun j => L i j (X t) ∧ R i j (Y t))).sum (w i)) % Q i) ≠
            decide (proper (X t ∪ Y t)) := by
  classical
  dsimp only
  intro n k hn hk hnk A hA balA balB p h e m hprime he L R w decode
  exact
    letI : Fact p.Prime := ⟨hprime⟩
    by
      let d := (k*k+31)/32
      let Q := fun i => p ^ e i
      let K := ∀ i : Fin h, PEqualNP.Outside.L_lib_3181_aux.Small (Q i) (m i)
      have hsB : Fintype.card K =
          ∏ i : Fin h, ∑ j ∈ Finset.range (Q i), (m i).choose j := by
        rw [Fintype.card_pi]
        simp_rw [PEqualNP.Outside.L_lib_3181_aux.small_card]
      have h10 : 10*k+3 ≤ n := by omega
      have hdiff := PEqualNP.Outside.L_lib_3181_aux.diff_congr
        (fun a b : Finset (Fin n) => Classical.propDecidable (a = b)) inferInstance
        (PEqualNP.Outside.L_lib_3181_aux.edges n) A
      change (PEqualNP.Outside.L_lib_3181_aux.edges n).card ≤
        4 * (@sdiff _ (@Finset.instSDiff _ (fun a b => Classical.propDecidable (a = b)))
          (PEqualNP.Outside.L_lib_3181_aux.edges n) A).card at balB
      rw [hdiff] at balB
      have dense := PEqualNP.Outside.L_lib_3181_aux.frames_dense hn A
        (PEqualNP.Outside.L_lib_3181_aux.edges n \ A) hA Finset.sdiff_subset balA balB
      obtain ⟨σ, S, hS, hs⟩ := PEqualNP.Outside.L_lib_3181_aux.select_cells dense
        (PEqualNP.Outside.L_lib_3181_aux.gridFrame h10)
      let f := (PEqualNP.Outside.L_lib_3181_aux.matVert h10).trans σ.toEmbedding
      have hf (c) (hc : c ∈ S) :
          PEqualNP.Outside.L_lib_3181_aux.cellEdge f 0 c ∈ A ∧
          PEqualNP.Outside.L_lib_3181_aux.cellEdge f 1 c ∈ PEqualNP.Outside.L_lib_3181_aux.edges n \ A := by
        have hm := hs c hc
        unfold PEqualNP.Outside.L_lib_3181_aux.goodFrames at hm
        exact (Finset.mem_filter.mp hm).2
      obtain ⟨x, y, hx, hy, htruth⟩ := PEqualNP.Outside.L_lib_3181_aux.grid_encoding hk A f S hf
      let I := Finset ↥S
      have hi : Fintype.card I = 2^d := by
        simp [I, d, Fintype.card_finset, hS]
      let M : Matrix I I (ZMod p) := fun x y => if x ⊆ y then 1 else 0
      have hM : IsUnit M := PEqualNP.Outside.L_lib_3181_aux.triangular_unit M Finset.card
        (fun T => by simp [M]) (by
          intro U V hn h
          have hs : U ⊆ V := by
            by_contra hn
            exact h (by simp [M, hn])
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hn⟩))
      let dec (v : Fin h → Nat) : ZMod p := if decode v = false then 1 else 0
      obtain ⟨a, b, hab⟩ := PEqualNP.Outside.L_lib_3181_aux.decoder_factor p h e m w
        (fun i j U => L i j (x U)) (fun i j V => R i j (y V)) dec
      let answer (U V : I) : Bool := decode (fun i =>
        ((@Finset.filter _ (fun j => L i j (x U) ∧ R i j (y V))
          (fun _ => Classical.propDecidable _) Finset.univ).sum (w i)) % Q i)
      let target (U V : I) :=
        @decide (PEqualNP.Outside.L_lib_3181_aux.Proper (x U ∪ y V)) (Classical.propDecidable _)
      let err (U V : I) := answer U V ≠ target U V
      have hAgree (U V : I) (hUV : ¬ err U V) :
          M U V = ∑ j : K, a U j * b j V := by
        have heq : answer U V = target U V := not_not.mp hUV
        have hb : (if answer U V = false then (1 : ZMod p) else 0) = ∑ j : K, a U j * b j V :=
          hab U V
        rw [← hb, heq]
        by_cases hs : U ⊆ V
        · have ht : ¬ PEqualNP.Outside.L_lib_3181_aux.Proper (x U ∪ y V) :=
            fun hh => (htruth U V).1 hh hs
          simp [target, M, hs, ht]
        · have ht := (htruth U V).2 hs
          simp [target, M, hs, ht]
      obtain ⟨ii, jj, hh⟩ := PEqualNP.Outside.L_lib_3181_aux.extract_errors M hM a b err hAgree
      revert ii jj hh
      rw [hi, hsB]
      intro ii jj hh
      refine ⟨ii.trans x, jj.trans y, fun t => ⟨hx _, ?_, ?_⟩⟩
      · change y (jj t) ⊆ @sdiff _ (@Finset.instSDiff _ (fun a b => Classical.propDecidable (a = b)))
          (PEqualNP.Outside.L_lib_3181_aux.edges n) A
        rw [hdiff]
        exact hy _
      · have hu := PEqualNP.Outside.L_lib_3181_aux.union_congr
          (fun a b : Finset (Fin n) => Classical.propDecidable (a = b)) inferInstance
          (x (ii t)) (y (jj t))
        change answer (ii t) (jj t) ≠ @decide (PEqualNP.Outside.L_lib_3181_aux.Proper
          (PEqualNP.Outside.L_lib_3181_aux.unionUsing (fun a b => Classical.propDecidable (a = b)) (x (ii t)) (y (jj t))))
          (Classical.propDecidable _)
        rw [hu]
        exact hh t
