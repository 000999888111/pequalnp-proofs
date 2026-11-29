import Mathlib.Tactic.CongrExclamation
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Powerset


namespace PEqualNP.Outside.L_meta_61156

def Factors {X Y K : Type*} [CommRing K] (d : Nat) (C : X → Y → K) : Prop :=
  ∃ L : X → Fin d → K, ∃ R : Y → Fin d → K, ∀ x y, C x y = ∑ j, L x j * R y j

theorem factors_flip {X Y K : Type*} [CommRing K] {C : X → Y → K} {d : Nat}
    (h : Factors d C) : Factors d (fun y x => C x y) := by
  obtain ⟨L, R, h⟩ := h
  exact ⟨R, L, fun y x => (h x y).trans (by simp only [mul_comm])⟩

theorem factors_rows {α Y K : Type*} [DecidableEq α] [CommRing K]
    (F : Finset α → Y → K) (d : Nat) :
    Factors d (fun (x : Finset α) y => ∑ t ∈ x.powerset, F t y) ↔ Factors d F := by
  constructor
  · rintro ⟨L, R, h⟩
    refine ⟨(fun (x : Finset α) j => ∑ t ∈ x.powerset, IncidenceAlgebra.mu K t x * L t j), R, ?_⟩
    intro x y
    have hi := IncidenceAlgebra.moebius_inversion_bot (fun t => F t y)
      (fun u => ∑ j, L u j * R y j)
      (fun u => by rw [Finset.Iic_eq_powerset]; exact (h u y).symm) x
    rw [Finset.Iic_eq_powerset] at hi
    rw [hi]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  · rintro ⟨L, R, h⟩
    refine ⟨(fun (x : Finset α) j => ∑ t ∈ x.powerset, L t j), R, ?_⟩
    intro x y
    simp_rw [h, Finset.sum_mul]
    rw [Finset.sum_comm]

theorem crt_factors {X Y : Type*} (C : X → Y → Nat) {a b d : Nat}
    (hab : a.Coprime b) (ha : Factors d (fun x y => (C x y : ZMod a)))
    (hb : Factors d (fun x y => (C x y : ZMod b))) :
    Factors d (fun x y => (C x y : ZMod (a * b))) := by
  obtain ⟨La, Ra, ha⟩ := ha
  obtain ⟨Lb, Rb, hb⟩ := hb
  let e := ZMod.chineseRemainder hab
  refine ⟨(fun x j => e.symm (La x j, Lb x j)), (fun y j => e.symm (Ra y j, Rb y j)), ?_⟩
  intro x y
  apply e.injective
  simp only [map_natCast, map_sum, map_mul, RingEquiv.apply_symm_apply]
  apply Prod.ext
  · change (C x y : ZMod a) = (RingHom.fst (ZMod a) (ZMod b)) _
    rw [map_sum]; exact ha x y
  · change (C x y : ZMod b) = (RingHom.snd (ZMod a) (ZMod b)) _
    rw [map_sum]; exact hb x y

theorem factor_from_powers {X Y : Type*} (C : X → Y → Nat) (d M : Nat) (hM : 0 < M)
    (H : ∀ p e : Nat, p.Prime → 0 < e → p ^ e ∣ M → Factors d (fun x y => (C x y : ZMod (p^e)))) :
    Factors d (fun x y => (C x y : ZMod M)) := by
  induction M using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he => exact H p e hp he dvd_rfl
  | zero => omega
  | one => exact ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => Subsingleton.elim _ _⟩
  | coprime a b ha hb hab ia ib =>
    exact crt_factors C hab (ia (by omega) (fun p e hp he h => H p e hp he (dvd_mul_of_dvd_left h b)))
      (ib (by omega) (fun p e hp he h => H p e hp he (dvd_mul_of_dvd_right h a)))

theorem dvd_of_annihilator {p e : Nat} (hp : p.Prime) (he : 0 < e)
    (c : Int) (a : ZMod (p ^ e)) (ha : a ≠ 0) (h : (c : ZMod (p ^ e)) * a = 0) :
    (p : Int) ∣ c := by
  by_contra hn
  have hn' : ¬ p ∣ c.natAbs := fun h => hn (Int.natAbs_dvd_natAbs.mp (by simpa using h))
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).2 hn'
  have hc : IsUnit (c : ZMod (p ^ e)) := by
    rcases Int.natAbs_eq c with eq | eq
    · conv => arg 1; rw [eq]
      simpa using hu
    · conv => arg 1; rw [eq]
      simpa using hu.neg
  exact ha (hc.mul_right_eq_zero.mp h)

theorem independent_of_relation_dvd {k d p : Nat} (hp : 1 < p)
    (U : Fin k → Fin d → Int)
    (H : ∀ c : Fin k → Int, (∀ j, ∑ i, c i * U i j = 0) → ∀ i, (p : Int) ∣ c i) :
    LinearIndependent Int U := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hrel : ∀ j, ∑ i, c i * U i j = 0 := fun j => by
    simpa [Finset.sum_apply] using congrFun hc j
  generalize hn : (c i).natAbs = n
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_contra hne
    choose c' h' using H c hrel
    have hrel' : ∀ j, ∑ i, c' i * U i j = 0 := by
      intro j
      have h := hrel j
      simp_rw [h', mul_assoc, ← Finset.mul_sum] at h
      exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (Nat.ne_zero_of_lt hp))
    have hsmall : (c' i).natAbs < n := by
      rw [← hn, h' i, Int.natAbs_mul, Int.natAbs_natCast]
      exact (lt_mul_iff_one_lt_left (by
        by_contra! hz
        exact hne (by rw [h' i, Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hz), mul_zero]))).2 hp
    have hz := ih _ hsmall c' (by ext j; simpa [Finset.sum_apply] using hrel' j) hrel' rfl
    exact hne (by rw [h' i, hz, mul_zero])

theorem diagonal_lower {k d p e : Nat} (hp : p.Prime) (he : 0 < e)
    (L R : Fin k → Fin d → ZMod (p^e)) (a : Fin k → ZMod (p^e)) (ha : ∀ i, a i ≠ 0)
    (diag : ∀ i t, (∑ j, L i j * R t j) = if i = t then a t else 0) : k ≤ d := by
  let U : Fin k → Fin d → Int := fun i j => (L i j).cast
  have hu : LinearIndependent Int U := by
    apply independent_of_relation_dvd hp.one_lt U
    intro c hc t
    apply dvd_of_annihilator hp he _ (a t) (ha t)
    have hcast (j : Fin d) : (∑ i, (c i : ZMod (p ^ e)) * L i j) = 0 := by
      have h := congrArg (fun z : Int => (z : ZMod (p^e))) (hc j)
      simpa [U, ZMod.intCast_zmod_cast] using h
    calc
      (c t : ZMod (p ^ e)) * a t = ∑ i, (c i : ZMod (p^e)) * (if i = t then a t else 0) := by simp
      _ = ∑ i, (c i : ZMod (p^e)) * ∑ j, L i j * R t j := by simp_rw [diag]
      _ = ∑ j, (∑ i, (c i : ZMod (p^e)) * L i j) * R t j := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      _ = 0 := by simp [hcast]
  simpa using (Pi.basisFun Int (Fin d)).card_le_card_of_linearIndependent hu

def weight {m : Nat} (v : Fin m → Nat) (S : Finset (Fin m)) := ∏ i ∈ S, v i

def load {m h : Nat} (w : Fin m → Fin h → Nat) (S : Finset (Fin m)) : Fin h → Nat :=
  fun j => ∑ i ∈ S, w i j

theorem split_union {α : Type*} [DecidableEq α] (S A : Finset α) : (S ∩ A) ∪ (S \ A) = S := by
  ext a
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

theorem split_pair {α : Type*} [DecidableEq α] {X Y A : Finset α} (hx : X ⊆ A) (hy : Disjoint Y A) :
    (X ∪ Y) ∩ A = X ∧ (X ∪ Y) \ A = Y := by
  constructor <;> ext a <;> have h1 := @hx a <;> have h2 := @Finset.disjoint_left.mp hy a <;>
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] <;> tauto

theorem load_union {m h : Nat} (w : Fin m → Fin h → Nat) {X Y : Finset (Fin m)} (hxy : Disjoint X Y) :
    load w (X ∪ Y) = load w X + load w Y := by
  funext j
  exact Finset.sum_union hxy

noncomputable def exactPair {m h : Nat} (w : Fin m → Fin h → Nat) (v : Fin m → Nat) (b : Fin h → Nat)
    (A X Y : Finset (Fin m)) : Nat := by
  classical
  exact if X ⊆ A ∧ Disjoint Y A ∧ load w X + load w Y = b then weight v X * weight v Y else 0

theorem prefix_count {m h : Nat} (w : Fin m → Fin h → Nat) (v : Fin m → Nat) (b : Fin h → Nat)
    (A x y : Finset (Fin m)) :
    (∑ S ∈ ((x ∩ A ∪ y \ A).powerset.filter (fun S => load w S = b)), weight v S) =
      ∑ X ∈ x.powerset, ∑ Y ∈ y.powerset, exactPair w v b A X Y := by
  classical
  let valid := fun P : Finset (Fin m) × Finset (Fin m) =>
    P.1 ⊆ A ∧ Disjoint P.2 A ∧ load w P.1 + load w P.2 = b
  rw [← Finset.sum_product']
  change _ = ∑ P ∈ x.powerset ×ˢ y.powerset, if valid P then weight v P.1 * weight v P.2 else 0
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun S => (S ∩ A, S \ A)) (fun P => P.1 ∪ P.2)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_product] at hS ⊢
    have hdis : Disjoint (S \ A) A := disjoint_sdiff_self_left
    constructor
    · constructor
      · intro a ha
        obtain ⟨haS, haA⟩ := Finset.mem_inter.mp ha
        have ht := hS.1 haS
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at ht
        tauto
      · intro a ha
        obtain ⟨haS, haA⟩ := Finset.mem_sdiff.mp ha
        have ht := hS.1 haS
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at ht
        tauto
    · refine ⟨Finset.inter_subset_right, hdis, ?_⟩
      rw [← load_union w (hdis.symm.mono_left Finset.inter_subset_right), split_union, hS.2]
  · intro P hP
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_product, valid] at hP ⊢
    obtain ⟨⟨hx, hy⟩, hxa, hya, hw⟩ := hP
    constructor
    · refine Finset.union_subset_union (Finset.subset_inter hx hxa) ?_
      intro a ha
      exact Finset.mem_sdiff.mpr ⟨hy ha, Finset.disjoint_left.mp hya ha⟩
    · exact (load_union w (hya.symm.mono_left hxa)).trans hw
  · intro S _
    exact split_union S A
  · intro P hP
    obtain ⟨hxa, hya, _⟩ := (Finset.mem_filter.mp hP).2
    exact Prod.ext (split_pair hxa hya).1 (split_pair hxa hya).2
  · intro S _
    exact (Finset.prod_inter_mul_prod_sdiff S A v).symm

theorem factors_mono {X Y K : Type*} [CommRing K] {C : X → Y → K} {k d : Nat}
    (hd : k ≤ d) (h : Factors k C) : Factors d C := by
  induction d, hd using Nat.le_induction with
  | base => exact h
  | succ d hd ih =>
    obtain ⟨L, R, h⟩ := ih
    refine ⟨fun x => Fin.cons 0 (L x), fun y => Fin.cons 0 (R y), ?_⟩
    intro x y
    simpa [Fin.sum_univ_succ] using h x y

noncomputable def liveSet {m h : Nat} (w : Fin m → Fin h → Nat) (v : Fin m → Nat) (b : Fin h → Nat)
    (A : Finset (Fin m)) (q : Nat) : Finset (Fin h → Nat) := by
  classical
  exact ((Finset.univ : Finset (Fin m)).powerset.filter (fun S => load w S = b ∧ ¬ q ∣ weight v S)).image
    (fun S => load w (S ∩ A))

theorem mem_liveSet {m h : Nat} (w : Fin m → Fin h → Nat) (v : Fin m → Nat) (b : Fin h → Nat)
    (A : Finset (Fin m)) (q : Nat) (u : Fin h → Nat) :
    u ∈ liveSet w v b A q ↔ ∃ S, (load w S = b ∧ ¬ q ∣ weight v S) ∧ load w (S ∩ A) = u := by
  classical
  simp [liveSet]

theorem exact_upper {m h : Nat} (w : Fin m → Fin h → Nat) (v : Fin m → Nat) (b : Fin h → Nat)
    (A : Finset (Fin m)) (q : Nat) : Factors (liveSet w v b A q).card
      (fun X Y => (exactPair w v b A X Y : ZMod q)) := by
  classical
  let H := liveSet w v b A q
  let idx := H.equivFin
  let L := fun (X : Finset (Fin m)) (u : Fin h → Nat) =>
    if X ⊆ A ∧ load w X = u then (weight v X : ZMod q) else 0
  let R := fun (Y : Finset (Fin m)) (u : Fin h → Nat) =>
    if Disjoint Y A ∧ u + load w Y = b then (weight v Y : ZMod q) else 0
  refine ⟨fun X j => L X (idx.symm j).1, fun Y j => R Y (idx.symm j).1, ?_⟩
  intro X Y
  change _ = ∑ j, (fun u : H => L X u.1 * R Y u.1) (idx.symm j)
  rw [idx.symm.sum_comp (fun u : H => L X u.1 * R Y u.1), Finset.sum_coe_sort H (fun u => L X u * R Y u)]
  have off (u : Fin h → Nat) (hne : u ≠ load w X) : L X u * R Y u = 0 := by simp [L, hne.symm]
  have atLoad : L X (load w X) * R Y (load w X) = (exactPair w v b A X Y : ZMod q) := by
    by_cases h1 : X ⊆ A <;> by_cases h2 : Disjoint Y A <;> by_cases h3 : load w X + load w Y = b <;>
      simp [L, R, exactPair, h1, h2, h3]
  rw [Finset.sum_eq_single (load w X) (fun u _ h => off u h)]
  · exact atLoad.symm
  · intro hn
    rw [atLoad]
    by_contra hne
    have hv : X ⊆ A ∧ Disjoint Y A ∧ load w X + load w Y = b := by
      by_contra hall
      exact hne (by simp [exactPair, hall])
    have hdis := hv.2.1.symm.mono_left hv.1
    apply hn
    refine (mem_liveSet w v b A q _).2 ⟨X ∪ Y, ⟨(load_union w hdis).trans hv.2.2, ?_⟩, ?_⟩
    · intro hw
      apply hne
      rw [ZMod.natCast_eq_zero_iff]
      simpa [weight, Finset.prod_union hdis, exactPair, hv] using hw
    · rw [(split_pair hv.1 hv.2.1).1]

theorem exact_lower {m h : Nat} (w : Fin m → Fin h → Nat) (v : Fin m → Nat) (b : Fin h → Nat)
    (A : Finset (Fin m)) {p e d : Nat} (hp : p.Prime) (he : 0 < e)
    (fac : Factors d (fun X Y => (exactPair w v b A X Y : ZMod (p ^ e)))) :
    (liveSet w v b A (p ^ e)).card ≤ d := by
  classical
  let H := liveSet w v b A (p ^ e)
  let u := fun i : Fin H.card => (H.equivFin.symm i).1
  have hx (i : Fin H.card) := (mem_liveSet w v b A (p ^ e) (u i)).1 (H.equivFin.symm i).2
  choose S hS hlu using hx
  let X := fun i => S i ∩ A
  let Y := fun i => S i \ A
  have xsub (i : Fin H.card) : X i ⊆ A := Finset.inter_subset_right
  have ydis (i : Fin H.card) : Disjoint (Y i) A := disjoint_sdiff_self_left
  have full (i : Fin H.card) : load w (X i) + load w (Y i) = b := by
    rw [← load_union w ((ydis i).symm.mono_left (xsub i))]
    simpa [X,Y,split_union] using (hS i).1
  let a := fun i => (weight v (S i) : ZMod (p ^ e))
  obtain ⟨L, R, hf⟩ := fac
  apply diagonal_lower hp he (fun i => L (X i)) (fun j => R (Y j)) a
  · intro i h
    exact (hS i).2 ((ZMod.natCast_eq_zero_iff _ _).1 h)
  intro i j
  rw [← hf]
  by_cases hij : i = j
  · subst j
    have hwt := Finset.prod_inter_mul_prod_sdiff (S i) A v
    change (exactPair w v b A (X i) (Y i) : ZMod (p^e)) = if i = i then a i else 0
    have hv : X i ⊆ A ∧ Disjoint (Y i) A ∧ load w (X i) + load w (Y i) = b := ⟨xsub i, ydis i, full i⟩
    simp only [exactPair, hv, ↓reduceIte]
    exact congrArg (fun n : Nat => (n : ZMod (p^e))) hwt
  · have hne : load w (X i) + load w (Y j) ≠ b := by
      intro hb
      have hl := add_right_cancel (hb.trans (full j).symm)
      have hu : u i = u j := (hlu i).symm.trans (hl.trans (hlu j))
      exact hij (H.equivFin.symm.injective (Subtype.ext hu))
    simp [exactPair,hij,hne]

def countNat {m h : Nat} (w : Fin m → Fin h → Nat) (v : Fin m → Nat) (b : Fin h → Nat)
    (A x y : Finset (Fin m)) : Nat :=
  ∑ S ∈ ((x ∩ A ∪ y \ A).powerset.filter (fun S => load w S = b)), weight v S

theorem local_iff {m h : Nat} (w : Fin m → Fin h → Nat) (v : Fin m → Nat) (b : Fin h → Nat)
    (A : Finset (Fin m)) (q d : Nat) :
    Factors d (fun (x y : Finset (Fin m)) => ((∑ S ∈ ((x ∩ A ∪ y \ A).powerset.filter
      (fun S => load w S = b)), weight v S : Nat) : ZMod q)) ↔
    Factors d (fun X Y => (exactPair w v b A X Y : ZMod q)) := by
  classical
  let F := fun X Y => (exactPair w v b A X Y : ZMod q)
  let G := fun (X y : Finset (Fin m)) => ∑ Y ∈ y.powerset, F X Y
  have hc (x y : Finset (Fin m)) := congrArg (fun n : Nat => (n : ZMod q)) (prefix_count w v b A x y)
  simp only [Nat.cast_sum] at hc ⊢
  simp_rw [hc]
  change Factors d (fun (x : Finset (Fin m)) y => ∑ X ∈ x.powerset, G X y) ↔ Factors d F
  rw [factors_rows]
  have h := factors_rows (fun Y X => F X Y) d
  exact ⟨fun hG => factors_flip (h.mp (factors_flip hG)), fun hF => factors_flip (h.mpr (factors_flip hF))⟩

end PEqualNP.Outside.L_meta_61156



theorem PEqualNP.Outside.L_meta_61156 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m h M : Nat), 2 ≤ M →
  ∀ (w : Fin m → Fin h → Nat) (v : Fin m → Nat) (b : Fin h → Nat) (A : Finset (Fin m)),
  let T := Finset (Fin m)
  let load := fun (S : T) (j : Fin h) => ∑ i ∈ S, w i j
  let mass := fun (S : T) => ∏ i ∈ S, v i
  let good := fun S => load S = b
  let count := fun (x y : T) =>
    ∑ S ∈ (((x ∩ A) ∪ (y \ A)).powerset.filter good), mass S
  let live := fun (q : Nat) =>
    ((((Finset.univ : T).powerset).filter (fun S => good S ∧ ¬q ∣ mass S)).image
      (fun S => load (S ∩ A))).card
  ∀ d : Nat, (∃ L R : T → Fin d → ZMod M, ∀ x y,
    (count x y : ZMod M) = ∑ j, L x j * R y j) ↔
    ∀ p e : Nat, p.Prime → 0 < e → p^e ∣ M → live (p^e) ≤ d := by
  classical
  intro m h M hm w v b A T ld mass good count live d
  have hc (x y : T) : count x y = PEqualNP.Outside.L_meta_61156.countNat w v b A x y := by
    dsimp only [count, good, ld, mass, PEqualNP.Outside.L_meta_61156.countNat,
      PEqualNP.Outside.L_meta_61156.load, PEqualNP.Outside.L_meta_61156.weight]
    congr!
  have hf (q : Nat) : PEqualNP.Outside.L_meta_61156.Factors d (fun x y => (count x y : ZMod q)) ↔
      PEqualNP.Outside.L_meta_61156.Factors d (fun X Y => (PEqualNP.Outside.L_meta_61156.exactPair w v b A X Y : ZMod q)) :=
    by simp_rw [hc]; exact PEqualNP.Outside.L_meta_61156.local_iff w v b A q d
  have hl (q : Nat) : live q = (PEqualNP.Outside.L_meta_61156.liveSet w v b A q).card := by
    dsimp only [live, good, ld, mass, PEqualNP.Outside.L_meta_61156.liveSet, PEqualNP.Outside.L_meta_61156.load, PEqualNP.Outside.L_meta_61156.weight]
    congr! <;> unfold PEqualNP.Outside.L_meta_61156.load <;> congr!
    funext S
    ext U
    simp only [Finset.mem_filter]
    symm
    first
    | apply Finset.mem_filter
    | exact @Finset.mem_filter (Finset (Fin m)) (fun U => (fun j => ∑ i ∈ U, w i j) = b ∧ ¬ q ∣ (∏ i ∈ U, v i)) _ S U
  constructor
  · intro hfac p e hp he hd
    rw [hl]
    obtain ⟨L, R, hfac⟩ := hfac
    let f := ZMod.castHom hd (ZMod (p^e))
    apply PEqualNP.Outside.L_meta_61156.exact_lower w v b A hp he
    apply (hf _).1
    refine ⟨fun x j => f (L x j), fun y j => f (R y j), ?_⟩
    intro x y
    simpa only [map_natCast, map_sum, map_mul] using congrArg f (hfac x y)
  · intro H
    apply PEqualNP.Outside.L_meta_61156.factor_from_powers count d M (by omega)
    intro p e hp he hd
    exact (hf _).2 (PEqualNP.Outside.L_meta_61156.factors_mono (by simpa only [← hl] using H p e hp he hd)
      (PEqualNP.Outside.L_meta_61156.exact_upper w v b A _))