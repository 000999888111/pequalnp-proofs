import PEqualNP.Defs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_gct_211_aux

open Finset
open scoped BigOperators

 

private def emb {n k : ℕ} (R : {R : Finset (Fin n) // R.card = k}) (τ : Equiv.Perm (Fin k)) :
    Fin k ↪ Fin n :=
  ⟨fun a => R.1.orderEmbOfFin R.2 (τ a), (R.1.orderEmbOfFin R.2).injective.comp τ.injective⟩

@[simp] private theorem emb_apply {n k : ℕ} (R : {R : Finset (Fin n) // R.card = k})
    (τ : Equiv.Perm (Fin k)) (a : Fin k) : emb R τ a = R.1.orderEmbOfFin R.2 (τ a) := rfl


private theorem range_emb {n k : ℕ} (R : {R : Finset (Fin n) // R.card = k}) (τ : Equiv.Perm (Fin k)) :
    Set.range (emb R τ) = (R.1 : Set (Fin n)) := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact Finset.orderEmbOfFin_mem R.1 R.2 _
  · intro hx
    rw [← Finset.range_orderEmbOfFin R.1 R.2] at hx
    obtain ⟨b, rfl⟩ := hx
    exact ⟨τ⁻¹ b, by simp⟩

private theorem emb_bijective {n k : ℕ} :
    Function.Bijective
      (fun x : (Σ _ : {R : Finset (Fin n) // R.card = k}, Equiv.Perm (Fin k)) => emb x.1 x.2) := by
  constructor
  · rintro ⟨R, τ⟩ ⟨R', τ'⟩ h
    have h' : emb R τ = emb R' τ' := h
    have hRR : R = R' := by
      have := congrArg (fun g : Fin k ↪ Fin n => Set.range g) h'
      simp only [range_emb, Finset.coe_inj] at this
      exact Subtype.ext this
    subst hRR
    have hττ : τ = τ' := by
      ext a
      have := DFunLike.congr_fun h' a
      simp only [emb_apply] at this
      rw [(R.1.orderEmbOfFin R.2).injective this]
    subst hττ
    rfl
  · intro f
    have hc : (univ.map f).card = k := by simp
    have hm : ∀ a, f a ∈ univ.map f := fun a => by simp
    let g : Fin k → Fin k := fun a => ((univ.map f).orderIsoOfFin hc).symm ⟨f a, hm a⟩
    have hg : Function.Injective g := by
      intro a b hab
      simp only [g, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq] at hab
      exact hab
    refine ⟨⟨⟨univ.map f, hc⟩, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)⟩, ?_⟩
    ext a
    simp only [emb_apply, Equiv.ofBijective_apply, g]
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

 
private theorem sum_embedding {n k : ℕ} (G : (Fin k ↪ Fin n) → ℂ) :
    ∑ f, G f = ∑ R : {R : Finset (Fin n) // R.card = k}, ∑ τ : Equiv.Perm (Fin k),
      G (emb R τ) := by
  rw [← (emb_bijective (n := n) (k := k)).sum_comp G]
  exact Fintype.sum_sigma _


 
private noncomputable def Mk (n k : ℕ) (t : Fin n × Fin n → ℂ) : ℂ :=
  ∑ S : {S : Finset (Fin n) // S.card = k}, ∑ T : {T : Finset (Fin n) // T.card = k},
    Matrix.permanent (Matrix.of fun i j : Fin k =>
      t (S.1.orderEmbOfFin S.2 i, T.1.orderEmbOfFin T.2 j))

private theorem sum_subtype_dite {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : {a // p a} → ℂ) :
    (∑ a, f a) = ∑ a, if h : p a then f ⟨a,h⟩ else 0 := by
  classical
  have h := Fintype.sum_subtype_add_sum_subtype p
    (fun a => if h : p a then f ⟨a,h⟩ else 0)
  have hp (a : {a // p a}) :
      (if h : p a.val then f ⟨a.val,h⟩ else 0) = f a := by
    rw [dite_eq_left a.property]
  have hn (a : {a // ¬p a}) :
      (if h : p a.val then f ⟨a.val,h⟩ else 0) = 0 := by
    rw [dite_eq_right a.property]
  simpa only [hp,hn,Finset.sum_const_zero,add_zero] using h

private theorem Mk_dite (n k : ℕ) (t : Fin n × Fin n → ℂ) :
    Mk n k t = ∑ R : Finset (Fin n), ∑ C : Finset (Fin n),
      if h : R.card = k ∧ C.card = k then
        Matrix.permanent (Matrix.of fun a b =>
          t (R.orderEmbOfFin h.1 a, C.orderEmbOfFin h.2 b)) else 0 := by
  classical
  rw [Mk, sum_subtype_dite]
  apply Finset.sum_congr rfl
  intro R _
  by_cases hR : R.card = k
  · simp only [dite_eq_left hR]
    rw [sum_subtype_dite]
    apply Finset.sum_congr rfl
    intro C _
    by_cases hC : C.card = k <;> simp [hR,hC]
  · simp [hR]

private theorem ordered_pair {n k : ℕ} (t : Fin n × Fin n → ℂ)
    (R C : {S : Finset (Fin n) // S.card = k}) (τ : Equiv.Perm (Fin k)) :
    (∑ σ : Equiv.Perm (Fin k), ∏ i, t (emb R τ i, emb C σ i)) =
      Matrix.permanent (Matrix.of fun i j : Fin k =>
        t (R.1.orderEmbOfFin R.2 i, C.1.orderEmbOfFin C.2 j)) := by
  let M : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j =>
    t (R.1.orderEmbOfFin R.2 i, C.1.orderEmbOfFin C.2 j)
  change (M.submatrix τ id).transpose.permanent = M.permanent
  rw [Matrix.permanent_transpose, Matrix.permanent_permute_cols]

 
theorem ordered211 {n k : ℕ} (t : Fin n × Fin n → ℂ) :
    (∑ a : Fin k ↪ Fin n, ∑ b : Fin k ↪ Fin n, ∏ i, t (a i, b i)) =
      (k.factorial : ℂ) *
        (∑ R : Finset (Fin n), ∑ C : Finset (Fin n),
          if h : R.card = k ∧ C.card = k then
            Matrix.permanent (Matrix.of fun a b =>
              t (R.orderEmbOfFin h.1 a, C.orderEmbOfFin h.2 b)) else 0) := by
  classical
  rw [← Mk_dite, sum_embedding, Mk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro R _
  have inner (τ : Equiv.Perm (Fin k)) :
      (∑ b : Fin k ↪ Fin n, ∏ i, t (emb R τ i, b i)) =
        ∑ C : {C : Finset (Fin n) // C.card = k},
          Matrix.permanent (Matrix.of fun i j : Fin k =>
            t (R.1.orderEmbOfFin R.2 i, C.1.orderEmbOfFin C.2 j)) := by
    rw [sum_embedding]
    exact Finset.sum_congr rfl fun C _ => ordered_pair t R C τ
  simp_rw [inner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

end PEqualNP.Outside.L_gct_211_aux

open scoped BigOperators

namespace PEqualNP.Outside.L_gct_211_aux

private theorem polar211_degree {k : ℕ} (f : Fin k → Fin k) :
    (∑ i, Finsupp.single (f i) (1 : ℕ)) = (∑ i : Fin k, Finsupp.single i (1 : ℕ)) ↔
      Function.Injective f := by
  classical
  constructor
  · intro h
    apply Finite.injective_iff_surjective.mpr
    intro j
    by_contra hj
    have hnone (i : Fin k) : f i ≠ j := fun hi => hj ⟨i, hi⟩
    have hj' := congrArg (fun s : Fin k →₀ ℕ => s j) h
    simp [Finset.sum_apply', Finsupp.single_apply, hnone] at hj'
  · intro hf
    let e := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
    exact Equiv.sum_comp e (fun j => Finsupp.single j (1 : ℕ))

private theorem polar211_reindex {n k : ℕ}
    (t : Fin k → (Fin n × Fin n → ℂ)) (f : Fin k → Fin k) (hf : Function.Injective f) :
    (∑ a : Fin k ↪ Fin n, ∑ b : Fin k ↪ Fin n, ∏ i, t (f i) (a i, b i)) =
      ∑ a : Fin k ↪ Fin n, ∑ b : Fin k ↪ Fin n, ∏ i, t i (a i, b i) := by
  classical
  let e := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  let E := Equiv.embeddingCongr e (Equiv.refl (Fin n))
  calc
    _ = ∑ a : Fin k ↪ Fin n, ∑ b : Fin k ↪ Fin n,
        ∏ i, t (e i) ((E a) (e i), (E b) (e i)) := by
      simp [E, Function.Embedding.congr, e] <;> rfl
    _ = ∑ a : Fin k ↪ Fin n, ∑ b : Fin k ↪ Fin n,
        ∏ i, t i ((E a) i, (E b) i) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      exact Equiv.prod_comp e (fun i => t i ((E a) i, (E b) i))
    _ = ∑ a : Fin k ↪ Fin n, ∑ b : Fin k ↪ Fin n,
        ∏ i, t i ((E a) i, b i) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      exact Equiv.sum_comp E (fun b => ∏ i, t i ((E a) i, b i))
    _ = _ := Equiv.sum_comp E (fun a => ∑ b : Fin k ↪ Fin n, ∏ i, t i (a i, b i))

theorem polar211 {n k : ℕ} (L : Submodule ℂ (Fin n × Fin n → ℂ))
    (t : Fin k → (Fin n × Fin n → ℂ)) (ht : ∀ i, t i ∈ L)
    (h : ∀ x ∈ L,
      (∑ a : Fin k ↪ Fin n, ∑ b : Fin k ↪ Fin n, ∏ i, x (a i, b i)) = 0) :
    (∑ a : Fin k ↪ Fin n, ∑ b : Fin k ↪ Fin n, ∏ i, t i (a i, b i)) = 0 := by
  classical
  let P : MvPolynomial (Fin k) ℂ :=
    ∑ a : Fin k ↪ Fin n, ∑ b : Fin k ↪ Fin n,
      ∏ i : Fin k, ∑ j : Fin k, MvPolynomial.C (t j (a i, b i)) * MvPolynomial.X j
  have hp : P = 0 := by
    apply MvPolynomial.funext
    intro z
    have hz : (∑ i, z i • t i) ∈ L := L.sum_mem fun i _ => L.smul_mem (z i) (ht i)
    simpa [P, MvPolynomial.eval_sum, MvPolynomial.eval_prod, MvPolynomial.eval_mul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h _ hz
  let d : Fin k →₀ ℕ := ∑ j : Fin k, Finsupp.single j (1 : ℕ)
  have hterm (a b : Fin k ↪ Fin n) :
      (∏ i : Fin k, ∑ j : Fin k, MvPolynomial.C (t j (a i, b i)) * MvPolynomial.X j).coeff d =
      ∑ f : Fin k → Fin k, if Function.Injective f then ∏ i, t (f i) (a i, b i) else 0 := by
    rw [Fintype.prod_sum]
    simp only [MvPolynomial.coeff_sum, MvPolynomial.C_mul_X_eq_monomial]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← MvPolynomial.monomial_sum_prod, MvPolynomial.coeff_monomial]
    have hf' : (∑ i, Finsupp.single (f i) (1 : ℕ)) = d ↔ Function.Injective f :=
      polar211_degree f
    by_cases hf : Function.Injective f
    · rw [ite_eq_left (hf'.mpr hf), ite_eq_left hf]
    · rw [ite_eq_right (fun h => hf (hf'.mp h)), ite_eq_right hf]
  let S := (Finset.univ : Finset (Fin k → Fin k)).filter Function.Injective
  have hc := congrArg (fun p : MvPolynomial (Fin k) ℂ => p.coeff d) hp
  have hzero : (0 : MvPolynomial (Fin k) ℂ).coeff d = 0 := by
    simp
  simp only [P, MvPolynomial.coeff_sum, hterm, hzero] at hc
  have hc' : (∑ a : Fin k ↪ Fin n, ∑ b : Fin k ↪ Fin n,
      ∑ f ∈ S, ∏ i, t (f i) (a i, b i)) = 0 := by
    simpa only [S, Finset.sum_filter] using hc
  have hc'' : (∑ f ∈ S, ∑ a : Fin k ↪ Fin n, ∑ b : Fin k ↪ Fin n,
      ∏ i, t (f i) (a i, b i)) = 0 := by
    calc
      _ = ∑ a : Fin k ↪ Fin n, ∑ f ∈ S, ∑ b : Fin k ↪ Fin n,
          ∏ i, t (f i) (a i, b i) := Finset.sum_comm
      _ = ∑ a : Fin k ↪ Fin n, ∑ b : Fin k ↪ Fin n, ∑ f ∈ S,
          ∏ i, t (f i) (a i, b i) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = 0 := hc'
  let w : ℂ := ∑ a : Fin k ↪ Fin n, ∑ b : Fin k ↪ Fin n, ∏ i, t i (a i, b i)
  have hw : (S.card : ℂ) * w = 0 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_congr rfl (fun f hf => ?_)).trans hc''
    exact (polar211_reindex t f (Finset.mem_filter.mp hf).2).symm
  have hSn : S.card ≠ 0 := Finset.card_ne_zero.mpr ⟨id, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Function.injective_id⟩⟩
  have hS : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hSn
  exact (mul_eq_zero.mp hw).resolve_left hS

end PEqualNP.Outside.L_gct_211_aux

namespace PEqualNP.Outside.L_gct_211_aux

open Fin.NatCast

theorem shiftMem211 {n : ℕ} [NeZero n]
    {L : Submodule ℂ (Fin n × Fin n → ℂ)}
    (rot : ∀ t ∈ L, (fun x : Fin n × Fin n => t (finRotate n x.1, x.2)) ∈ L)
    {t : Fin n × Fin n → ℂ} (ht : t ∈ L) (s : Fin n) :
    (fun x : Fin n × Fin n => t (x.1 + s, x.2)) ∈ L := by
  have aux (m : ℕ) : (fun x : Fin n × Fin n => t (x.1 + (m : Fin n), x.2)) ∈ L := by
    induction m with
    | zero => simpa using ht
    | succ m ih =>
      simpa only [finRotate_apply, Nat.cast_succ, add_assoc, add_comm (1 : Fin n) (m : Fin n)]
        using rot _ ih
  simpa using aux s.val

theorem diagonalLevel211 {n k : ℕ} [NeZero n]
    {L : Submodule ℂ (Fin n × Fin n → ℂ)}
    (rot : ∀ t ∈ L, (fun x : Fin n × Fin n => t (finRotate n x.1, x.2)) ∈ L)
    (pol : ∀ u : Fin k → (Fin n × Fin n → ℂ), (∀ i, u i ∈ L) →
      (∑ a : Fin k ↪ Fin n, ∑ b : Fin k ↪ Fin n, ∏ i, u i (a i, b i)) = 0)
    (diag : ∀ F : (Fin k → Fin n) → ℂ,
      (∀ s : Fin k → Fin n, (∑ a : Fin k ↪ Fin n, F (fun i => a i + s i)) = 0) →
      (∑ r : Fin n, F (fun _ => r)) = 0)
    {t : Fin n × Fin n → ℂ} (ht : t ∈ L) :
    (∑ r : Fin n, ∑ b : Fin k ↪ Fin n, ∏ i, t (r, b i)) = 0 := by
  apply diag (fun v => ∑ b : Fin k ↪ Fin n, ∏ i, t (v i, b i))
  intro s
  exact pol (fun i x => t (x.1 + s i, x.2)) (fun i => shiftMem211 rot ht (s i))

end PEqualNP.Outside.L_gct_211_aux

namespace PEqualNP.Outside.L_gct_211_aux

open Finset
open scoped BigOperators

private noncomputable def embeddingFiberEquiv {n k : ℕ} (s : Finset (Fin n)) :
    {b : Fin k ↪ Fin n // univ.map b = s} ≃ (Fin k ≃ s) where
  toFun b := Equiv.ofBijective
    (fun i => ⟨b.1 i,
      (congrArg (fun u : Finset (Fin n) => b.1 i ∈ u) b.property).mp
        (mem_map.mpr ⟨i, mem_univ i, rfl⟩)⟩)
    ⟨fun i j h => b.1.injective (congrArg Subtype.val h), fun j => by
      have h : j.val ∈ univ.map b.1 := by
        rw [b.2]
        exact j.property
      obtain ⟨i, _, hi⟩ := mem_map.mp h
      exact ⟨i, Subtype.ext hi⟩⟩
  invFun e :=
    ⟨e.toEmbedding.trans (Function.Embedding.subtype _), by
      ext j
      constructor
      · intro h
        obtain ⟨i, _, hi⟩ := mem_map.mp h
        rw [← hi]
        exact (e i).property
      · intro h
        exact mem_map.mpr ⟨e.symm ⟨j,h⟩, mem_univ _, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
  left_inv b := Subtype.ext (Function.Embedding.ext fun _ => rfl)
  right_inv e := Equiv.ext fun _ => Subtype.ext rfl

private theorem embeddingFiberCard {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) :
    ((univ : Finset (Fin k ↪ Fin n)).filter (fun b => univ.map b = s)).card = k.factorial := by
  classical
  rw [← Fintype.card_subtype]
  let e := (embeddingFiberEquiv (k := k) s).trans
    (Equiv.equivCongr (Equiv.refl (Fin k)) (s.equivFinOfCardEq hs))
  rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]

private theorem sumEmbeddings211 (n k : ℕ) (f : Fin n → ℂ) :
    (∑ b : Fin k ↪ Fin n, ∏ i, f (b i)) =
      (k.factorial : ℂ) * ∑ s ∈ (univ : Finset (Fin n)).powersetCard k, ∏ j ∈ s, f j := by
  classical
  have mapped (b : Fin k ↪ Fin n) (_ : b ∈ univ) :
      univ.map b ∈ (univ : Finset (Fin n)).powersetCard k := by
    simp [mem_powersetCard]
  rw [← sum_fiberwise_of_maps_to mapped, mul_sum]
  apply sum_congr rfl
  intro s hs
  calc
    ∑ b ∈ univ.filter (fun b : Fin k ↪ Fin n => univ.map b = s), ∏ i, f (b i) =
        ∑ _b ∈ univ.filter (fun b : Fin k ↪ Fin n => univ.map b = s), ∏ j ∈ s, f j := by
      apply sum_congr rfl
      intro b hb
      exact (prod_map univ b f).symm.trans
        (congrArg (fun u : Finset (Fin n) => ∏ j ∈ u, f j) (mem_filter.mp hb).2)
    _ = _ := by
      rw [sum_const, embeddingFiberCard s (mem_powersetCard.mp hs).2, nsmul_eq_mul]

private theorem sumByCard211 {n : ℕ} (f : Finset (Fin n) → ℂ) :
    (∑ s ∈ (univ : Finset (Fin n)).powerset, f s) =
      ∑ k ∈ range (n+1), ∑ s ∈ (univ : Finset (Fin n)).powersetCard k, f s := by
  have size (s : Finset (Fin n)) (hs : s ∈ (univ : Finset (Fin n)).powerset) :
      s.card ∈ range (n+1) := by
    have h := card_le_card (mem_powerset.mp hs)
    simp only [card_univ, Fintype.card_fin] at h
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  simpa only [powersetCard_eq_filter] using (sum_fiberwise_of_maps_to size f).symm

theorem rowProd211 (n : ℕ) (t : Fin n × Fin n → ℂ)
    (h : ∀ k : ℕ, 0 < k → k ≤ n →
      (∑ r : Fin n, ∑ b : Fin k ↪ Fin n, ∏ i, t (r,b i)) = 0) :
    (∑ r : Fin n, ∏ j : Fin n, (1+t (r,j))) = (n : ℂ) := by
  classical
  let coeff (k : ℕ) :=
    ∑ r : Fin n, ∑ s ∈ (univ : Finset (Fin n)).powersetCard k, ∏ j ∈ s, t (r,j)
  have coeffZero (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) : coeff k = 0 := by
    have hv := h k hk hkn
    have eq :
        (∑ r : Fin n, ∑ b : Fin k ↪ Fin n, ∏ i, t (r,b i)) =
          (k.factorial : ℂ) * coeff k := by
      simp only [coeff, mul_sum]
      apply sum_congr rfl
      intro r _
      simpa only [Finset.mul_sum] using sumEmbeddings211 n k (fun j => t (r,j))
    rw [eq] at hv
    exact (mul_eq_zero.mp hv).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have expand :
      (∑ r : Fin n, ∏ j : Fin n, (1+t (r,j))) = ∑ k ∈ range (n+1), coeff k := by
    simp_rw [prod_one_add, sumByCard211]
    exact sum_comm
  rw [expand, sum_eq_single 0]
  · simp [coeff, powersetCard_zero]
  · intro k hk hn
    exact coeffZero k (Nat.pos_of_ne_zero hn) (Nat.le_of_lt_succ (mem_range.mp hk))
  · simp

end PEqualNP.Outside.L_gct_211_aux

namespace PEqualNP.Outside.L_gct_211_aux.Gct211

 
theorem complex_mulVec_eq_zero_of_zmod_det_ne_zero {G : Type*} [Fintype G] [DecidableEq G]
    (p : ℕ) (M : Matrix G G ℤ)
    (h : ((Int.castRingHom (ZMod p)).mapMatrix M).det ≠ 0)
    {v : G → ℂ} (hv : ((Int.castRingHom ℂ).mapMatrix M).mulVec v = 0) : v = 0 := by
  have hInt : M.det ≠ 0 := by
    intro hz
    apply h
    rw [← (Int.castRingHom (ZMod p)).map_det M, hz, map_zero]
  refine Matrix.eq_zero_of_mulVec_eq_zero ?_ hv
  rw [← (Int.castRingHom ℂ).map_det M]
  exact Int.cast_ne_zero.mpr hInt

 
theorem complex_mulVec_eq_zero_of_zmod_det_isUnit {G : Type*} [Fintype G] [DecidableEq G]
    (p : ℕ) [Nontrivial (ZMod p)] (M : Matrix G G ℤ)
    (h : IsUnit (((Int.castRingHom (ZMod p)).mapMatrix M).det))
    {v : G → ℂ} (hv : ((Int.castRingHom ℂ).mapMatrix M).mulVec v = 0) : v = 0 :=
  complex_mulVec_eq_zero_of_zmod_det_ne_zero p M h.ne_zero hv

end PEqualNP.Outside.L_gct_211_aux.Gct211


namespace PEqualNP.Outside.L_gct_211_aux.Gct211

 
abbrev AnchoredEmbedding (p k : ℕ) [NeZero p] :=
  { b : Fin (k + 1) ↪ Fin p // b 0 = 0 }

private theorem tail_ne_zero {p k : ℕ} (b : AnchoredEmbedding (p + 1) k)
    (i : Fin k) : b.val i.succ ≠ 0 := by
  intro h
  exact i.succ_ne_zero (b.val.injective (h.trans b.property.symm))

private def anchoredEquiv (p k : ℕ) :
    AnchoredEmbedding (p + 1) k ≃ (Fin k ↪ Fin p) where
  toFun b :=
    ⟨fun i => (b.val i.succ).pred (tail_ne_zero b i), by
      intro i j h
      apply Fin.succ_injective _
      apply b.val.injective
      simpa only [Fin.succ_pred] using congrArg Fin.succ h⟩
  invFun b :=
    ⟨⟨Fin.cons (0 : Fin (p + 1)) (fun i => (b i).succ), by
      apply Fin.cons_injective_of_injective
      · rintro ⟨i, hi⟩
        exact (b i).succ_ne_zero hi
      · exact (Fin.succ_injective _).comp b.injective⟩, by
      simp only [Function.Embedding.coeFn_mk, Fin.cons_zero]⟩
  left_inv b := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Function.Embedding.coeFn_mk, Fin.cons_zero] using b.property.symm
    | succ i =>
      simp only [Function.Embedding.coeFn_mk, Fin.cons_succ]
      exact Fin.succ_pred (b.val i.succ) (tail_ne_zero b i)
  right_inv b := by
    apply Function.Embedding.ext
    intro i
    apply Fin.succ_injective _
    simp only [Function.Embedding.coeFn_mk, Fin.succ_pred, Fin.cons_succ]

 
theorem card_anchoredEmbedding (p k : ℕ) [NeZero p] :
    Fintype.card (AnchoredEmbedding p k) = (p - 1).descFactorial k := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ p =>
    simpa only [Fintype.card_embedding_eq, Fintype.card_fin, Nat.succ_sub_one] using
      Fintype.card_congr (anchoredEquiv p k)

 
theorem card_anchoredEmbedding_ne_zero (p k : ℕ) [NeZero p] [Fact p.Prime]
    (hk : k + 1 ≤ p) : (Fintype.card (AnchoredEmbedding p k) : ZMod p) ≠ 0 := by
  rw [card_anchoredEmbedding]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul]
    apply mul_ne_zero _ (ih (by omega))
    intro hz
    have hdvd := (ZMod.natCast_eq_zero_iff (p - 1 - k) p).mp hz
    have hle := Nat.le_of_dvd (show 0 < p - 1 - k by omega) hdvd
    omega

end PEqualNP.Outside.L_gct_211_aux.Gct211


open scoped BigOperators

namespace PEqualNP.Outside.L_gct_211_aux

abbrev AnchoredEmbedding (k p : ℕ) [NeZero p] :=
  {b : Fin (k + 1) ↪ Fin p // b 0 = 0}

 
def anchoredEmbeddingEquiv (k p : ℕ) [NeZero p] :
    (Fin (k + 1) ↪ Fin p) ≃ AnchoredEmbedding k p × Fin p where
  toFun b :=
    (⟨⟨fun i => b i - b 0, fun _ _ h => b.injective (sub_left_inj.mp h)⟩,
      sub_self (b 0)⟩, b 0)
  invFun x :=
    ⟨fun i => x.2 + x.1.val i, fun _ _ h => x.1.val.injective (add_left_cancel h)⟩
  left_inv b := by
    apply Function.Embedding.ext
    intro i
    change b 0 + (b i - b 0) = b i
    rw [add_comm, sub_add_cancel]
  right_inv x := by
    rcases x with ⟨b, r⟩
    apply Prod.ext
    · apply Subtype.ext
      apply Function.Embedding.ext
      intro i
      change (r + b.val i) - (r + b.val 0) = b.val i
      rw [b.property, add_zero, add_comm r, add_sub_cancel_right]
    · change r + b.val 0 = r
      rw [b.property, add_zero]

theorem sum_anchored_eq_sum_embeddings {k p : ℕ} [NeZero p]
    (F : (Fin (k + 1) → Fin p) → ℂ) (s : Fin (k + 1) → Fin p) :
    (∑ b : AnchoredEmbedding k p, ∑ r : Fin p, F (fun i => r + (b.val i + s i))) =
      ∑ b : Fin (k + 1) ↪ Fin p, F (fun i => b i + s i) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (anchoredEmbeddingEquiv k p).symm _ _ ?_
  intro x
  rcases x with ⟨b, r⟩
  change F (fun i => r + (b.val i + s i)) = F (fun i => (r + b.val i) + s i)
  simp only [add_assoc]

theorem sum_anchored_eq_zero {k p : ℕ} [NeZero p]
    (F : (Fin (k + 1) → Fin p) → ℂ)
    (h : ∀ s : Fin (k + 1) → Fin p,
      (∑ b : Fin (k + 1) ↪ Fin p, F (fun i => b i + s i)) = 0)
    (s : Fin (k + 1) → Fin p) :
    (∑ b : AnchoredEmbedding k p, ∑ r : Fin p, F (fun i => r + (b.val i + s i))) = 0 :=
  (sum_anchored_eq_sum_embeddings F s).trans (h s)

end PEqualNP.Outside.L_gct_211_aux

namespace PEqualNP.Outside.L_gct_211_aux

open scoped BigOperators
open Matrix

private def tr211 (R : Type*) [CommRing R] {G : Type*} [AddCommGroup G] [DecidableEq G]
    (b : G) : Matrix G G R := fun i j => if i + b = j then 1 else 0

private theorem tr211_add (R : Type*) [CommRing R] {G : Type*} [AddCommGroup G] [DecidableEq G]
    [Fintype G] (b c : G) : tr211 R b * tr211 R c = tr211 R (b+c) := by
  ext i j
  simp only [Matrix.mul_apply, tr211, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, add_assoc]

private theorem tr211_pow (R : Type*) [CommRing R] {G : Type*} [AddCommGroup G] [DecidableEq G]
    [Fintype G] (b : G) (n : Nat) : tr211 R b ^ n = tr211 R (n • b) := by
  induction n with
  | zero => ext i j; simp [tr211, Matrix.one_apply]
  | succ n ih => rw [pow_succ, ih, tr211_add, succ_nsmul]

private theorem map_tr211 (R : Type*) [CommRing R] {G : Type*} [AddCommGroup G]
    [DecidableEq G] [Fintype G] (b : G) :
    (Int.castRingHom R).mapMatrix (tr211 ℤ b) = tr211 R b := by
  ext i j
  change (Int.castRingHom R) (if i+b=j then 1 else 0) = (if i+b=j then 1 else 0)
  split <;> simp

private theorem tr211_injective {p : Nat} [Fact p.Prime]
    {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {B : Type*} [Fintype B] (b : B → G) (hpG : ∀ x : G, p • x = 0)
    (hn : (Fintype.card B : ZMod p) ≠ 0) (v : G → ℂ) (hv : ∀ s, (∑ i, v (s + b i)) = 0) :
    v = 0 := by
  classical
  let M := ∑ i, tr211 ℤ (b i)
  have convertM (R : Type) [CommRing R] :
      (Int.castRingHom R).mapMatrix M = ∑ i, tr211 R (b i) := by
    simp only [M, map_sum, map_tr211]
  have frob (s : Finset B) :
      (∑ i ∈ s, tr211 (ZMod p) (b i))^p = ∑ i ∈ s, (tr211 (ZMod p) (b i))^p := by
    induction s using Finset.induction_on with
    | empty => simp [zero_pow (Fact.out : p.Prime).ne_zero]
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [add_pow_char_of_commute _ (Commute.sum_right s _ _ (fun i _ => by
        show tr211 (ZMod p) (b a) * tr211 (ZMod p) (b i) =
             tr211 (ZMod p) (b i) * tr211 (ZMod p) (b a)
        rw [tr211_add, tr211_add, add_comm (b a)])), ih]
  have onepow (i : B) : tr211 (ZMod p) (b i) ^ p = 1 := by
    rw [tr211_pow, hpG]
    ext s t
    simp [tr211, Matrix.one_apply]
  have hc : (∑ i, tr211 (ZMod p) (b i))^p = (Fintype.card B : ZMod p) • (1 : Matrix G G (ZMod p)) := by
    rw [frob]
    simp only [onepow, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  apply Gct211.complex_mulVec_eq_zero_of_zmod_det_ne_zero p M
  · rw [convertM (ZMod p)]
    intro he
    have eqdet := congrArg Matrix.det hc
    rw [Matrix.det_pow, he, zero_pow (Fact.out : p.Prime).ne_zero, Matrix.det_smul,
        Matrix.det_one, mul_one] at eqdet
    exact (pow_ne_zero _ hn) eqdet.symm
  · rw [convertM ℂ, Matrix.sum_mulVec]
    funext s
    simpa [Finset.sum_apply, Matrix.mulVec, dotProduct, tr211, ite_mul] using hv s

theorem diagonal211 {p k : ℕ} (hp : p.Prime) (hk : 0<k) (hle : k≤p) [NeZero p]
    (F : (Fin k → Fin p) → ℂ)
    (h : ∀ s : Fin k → Fin p, (∑ b : Fin k ↪ Fin p, F (fun i => b i + s i)) = 0) :
    (∑ r : Fin p, F (fun _ => r)) = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    classical
    let : Fact p.Prime := ⟨hp⟩
    let b : AnchoredEmbedding k p → (Fin (k+1) → Fin p) := fun a i => a.val i
    let v : (Fin (k+1) → Fin p) → ℂ := fun s => ∑ r : Fin p, F (fun i => r + s i)
    have hG (x : Fin (k+1) → Fin p) : p • x = 0 := by
      funext i
      change p • x i = 0
      simpa only [Fintype.card_fin] using (show Fintype.card (Fin p) • x i = 0 from card_nsmul_eq_zero)
    have hv : ∀ s, (∑ i, v (s + b i)) = 0 := by
      intro s
      simpa only [v, b, Pi.add_apply, add_assoc, add_comm, add_left_comm] using sum_anchored_eq_zero F h s
    have hz := tr211_injective b hG (Gct211.card_anchoredEmbedding_ne_zero p k hle) v hv
    simpa [v] using congrFun hz 0

end PEqualNP.Outside.L_gct_211_aux

namespace PEqualNP.Outside.L_gct_211_aux
open Module Fin.NatCast

private abbrev Grid (n : ℕ) := Fin n × Fin n → ℂ
private def shift {n : ℕ} (x : Grid n) : Grid n :=
  fun a => x (finRotate n a.1, a.2)

private lemma chooseColumn {n : ℕ} [NeZero n] (W : Submodule ℂ (Grid n))
    (hd : 0 < finrank ℂ W) (a : Fin n) (j : Fin n)
    (hs : ∀ x ∈ W, x (a,j) = 0 → shift x ∈ W) :
    ∃ c : Fin n, (∃ y ∈ W, y (a,c) ≠ 0) ∧
      ∀ x ∈ W, x (a,c) = 0 → shift x ∈ W := by
  classical
  by_cases e : ∃ y ∈ W, y (a,j) ≠ 0
  · exact ⟨j,e,hs⟩
  push Not at e
  have inv : ∀ x ∈ W, shift x ∈ W := fun x hx => hs x hx (e x hx)
  by_cases some : ∃ c : Fin n, ∃ y ∈ W, y (a,c) ≠ 0
  · obtain ⟨c,hc⟩ := some
    exact ⟨c,hc,fun x hx _ => inv x hx⟩
  push Not at some
  have z := some
  have allz (k : ℕ) : ∀ (x : Grid n), x ∈ W → ∀ c, x (a + (k : Fin n),c) = 0 := by
    induction k with
    | zero => simpa using fun x hx c => z c x hx
    | succ k ih =>
      intro x hx c
      simpa [shift,finRotate_apply,Nat.cast_succ,add_assoc] using ih (shift x) (inv x hx) c
  have bot : W = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    change x = 0
    funext p
    obtain ⟨r,c⟩ := p
    simpa using allz (r-a).val x hx c
  rw [bot, finrank_bot] at hd
  omega

theorem rowBound211 (n : ℕ) (hp : n.Prime) (L : Submodule ℂ (Fin n × Fin n → ℂ))
    (rot : ∀ t ∈ L, (fun x : Fin n × Fin n => t (finRotate n x.1, x.2)) ∈ L)
    (h : ∀ t ∈ L, (∑ r : Fin n, ∏ j : Fin n, (1 + t (r,j))) = (n : ℂ)) :
    Module.finrank ℂ L ≤ n-1 := by
  classical
  haveI : NeZero n := ⟨hp.ne_zero⟩
  by_contra! hf
  have dim : n ≤ finrank ℂ L := by omega
  have step (k : ℕ) (hk : k ≤ n) :
      ∃ (W : Submodule ℂ (Grid n)) (t : Grid n) (j : Fin n),
      W ≤ L ∧ t ∈ L ∧ n ≤ finrank ℂ W + k ∧
      (∀ r : Fin n, r.val < k → ∃ c, t (r,c) = -1 ∧ ∀ x ∈ W, x (r,c) = 0) ∧
      ∀ x ∈ W, x ((k : Fin n),j) = 0 → shift x ∈ W := by
    induction k with
    | zero =>
      exact ⟨L,0,0,le_rfl,L.zero_mem,by simpa using dim,by simp,fun x hx _ => rot x hx⟩
    | succ k ih =>
      obtain ⟨W,t,j,wl,ht,d,prior,transition⟩ := ih (by omega)
      obtain ⟨c,⟨y,hy,hn⟩,hs⟩ := chooseColumn W (by omega) (k : Fin n) j transition
      let f : W →ₗ[ℂ] ℂ := (LinearMap.proj ((k : Fin n),c)).comp W.subtype
      let U := (LinearMap.ker f).map W.subtype
      have mem (x : Grid n) : x ∈ U ↔ x ∈ W ∧ x ((k : Fin n),c) = 0 := by
        constructor
        · rintro ⟨z,hz,rfl⟩
          exact ⟨z.property,hz⟩
        · rintro ⟨hx,hz⟩
          exact ⟨⟨x,hx⟩,hz,rfl⟩
      have fn : f ≠ 0 := fun hh => hn (show f ⟨y,hy⟩ = 0 by rw [hh]; rfl)
      have fd := Module.Dual.finrank_ker_add_one_of_ne_zero fn
      have eqd : finrank ℂ (LinearMap.ker f) = finrank ℂ U :=
        ((LinearMap.ker f).equivMapOfInjective W.subtype W.subtype_injective).finrank_eq
      let b := (-1 - t ((k : Fin n),c)) / y ((k : Fin n),c)
      refine ⟨U,t+b • y,c,fun x hx => wl ((mem x).mp hx).1,
        L.add_mem ht (L.smul_mem _ (wl hy)),by omega,?_,?_⟩
      · intro r hr
        by_cases lt : r.val < k
        · obtain ⟨a,hta,ha⟩ := prior r lt
          exact ⟨a,by simp [hta,ha y hy],fun x hx => ha x ((mem x).mp hx).1⟩
        · have er : r = (k : Fin n) := by apply Fin.ext; simp [Fin.val_natCast,Nat.mod_eq_of_lt (show k < n by omega)]; omega
          subst r
          refine ⟨c,?_,fun x hx => ((mem x).mp hx).2⟩
          change t _ + b * y _ = -1
          dsimp [b]
          field_simp [hn]
          <;> ring
      · intro x hx hz
        have m := (mem x).mp hx
        exact (mem _).mpr ⟨hs x m.1 m.2,by simpa [shift,finRotate_apply,Nat.cast_succ] using hz⟩
  obtain ⟨_,t,_,_,ht,_,hrows,_⟩ := step n le_rfl
  have emptyProd (r : Fin n) : (∏ j : Fin n, (1 + t (r,j))) = 0 := by
    obtain ⟨j,hj,_⟩ := hrows r r.isLt
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  have hz : (n : ℂ) = 0 := by simpa only [emptyProd, Finset.sum_const_zero] using (h t ht).symm
  exact hp.ne_zero (Nat.cast_eq_zero.mp hz)

end PEqualNP.Outside.L_gct_211_aux

open PEqualNP.Outside.L_gct_211_aux in
theorem PEqualNP.Outside.L_gct_211 : ∀ n : ℕ, n.Prime → ∀ L : Submodule ℂ (Fin n × Fin n → ℂ), (∀ t ∈ L, (fun x : Fin n × Fin n => t (finRotate n x.1, x.2)) ∈ L) → (∀ t ∈ L, ∀ k : ℕ, 1 ≤ k → k ≤ n → (∑ R : Finset (Fin n), ∑ C : Finset (Fin n), if h : R.card = k ∧ C.card = k then Matrix.permanent (Matrix.of fun a b => t (R.orderEmbOfFin h.1 a, C.orderEmbOfFin h.2 b)) else 0) = 0) → Module.finrank ℂ L ≤ n - 1 := by
  classical
  intro n hp L rot vanish
  letI : NeZero n := ⟨hp.ne_zero⟩
  apply rowBound211 n hp L rot
  intro t ht
  apply rowProd211 n t
  intro k hk hle
  apply diagonalLevel211 rot _ (diagonal211 hp hk hle) ht
  intro u hu
  apply polar211 L u hu
  intro x hx
  rw [ordered211, vanish x hx k hk hle, mul_zero]
