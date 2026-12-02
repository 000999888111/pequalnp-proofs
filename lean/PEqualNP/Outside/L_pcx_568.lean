import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_568

open MvPolynomial

open scoped Classical in
theorem grid_bad_count {E K : Type} [Fintype E] [DecidableEq E] [Field K] {q : ℕ}
    (g : Fin q → K) (hg : Function.Injective g) (hq : 0 < q)
    (p : MvPolynomial E K) (hp : p ≠ 0) :
    ((Finset.univ : Finset (E → Fin q)).filter
      (fun s => eval (fun i => g (s i)) p = 0)).card * q
        ≤ p.totalDegree * Fintype.card (E → Fin q) := by
  let e : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  let S : Finset K := Finset.univ.image g
  let P : MvPolynomial (Fin (Fintype.card E)) K := rename e p
  have hS : S.card = q := by
    change (Finset.univ.image g).card = q
    rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
  have hP : P ≠ 0 := by
    intro h
    exact hp ((rename_eq_zero_iff_of_injective p e.injective).mp h)
  have hcard : ((Finset.univ : Finset (E → Fin q)).filter
      (fun s => eval (fun i => g (s i)) p = 0)).card ≤
      ((Fintype.piFinset fun _ : Fin (Fintype.card E) => S).filter
        (fun f => eval f P = 0)).card := by
    apply Finset.card_le_card_of_injOn (fun s j => g (s (e.symm j)))
    · intro s hs
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ,
        true_and, Fintype.mem_piFinset] at hs ⊢
      refine ⟨fun j => Finset.mem_image.mpr ⟨s (e.symm j), Finset.mem_univ _, rfl⟩, ?_⟩
      change eval (fun j => g (s (e.symm j))) (rename e p) = 0
      rw [eval_rename]
      simpa only [Function.comp_def, Equiv.symm_apply_apply] using hs
    · intro s _ t _ hst
      funext i
      apply hg
      simpa only [Equiv.symm_apply_apply] using congrFun hst (e i)
  have hSZ := schwartz_zippel_totalDegree hP S
  have hpos : (0 : NNRat) < S.card := by
    rw [hS]
    exact_mod_cast hq
  rw [div_le_div_iff₀ (pow_pos hpos _) hpos] at hSZ
  have hSZ' : ((Fintype.piFinset fun _ : Fin (Fintype.card E) => S).filter
      (fun f => eval f P = 0)).card * S.card ≤ P.totalDegree * S.card ^ Fintype.card E := by
    exact_mod_cast hSZ
  rw [hS] at hSZ'
  rw [Fintype.card_fun, Fintype.card_fin]
  exact (Nat.mul_le_mul_right q hcard).trans
    (hSZ'.trans (Nat.mul_le_mul_right _ (totalDegree_rename_le e p)))


open scoped Classical in
lemma matched_minor_bad {n f : ℕ} [Fact f.Prime] (A : Finset (Fin n))
    (U : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n))
    (hπ : ∀ i ∈ A, (i, π i) ∈ U) :
    let mat := fun (w : (Fin n × Fin n) → Fin f) =>
      (Matrix.of fun i j : A => if (i.val, π j.val) ∈ U then
        ZMod.finEquiv f (w (i.val, π j.val)) else 0)
    (Finset.univ.filter (fun w => (mat w).det = 0)).card * f ≤
      A.card * Fintype.card ((Fin n × Fin n) → Fin f) := by
  classical
  intro mat
  let K := ZMod f
  let M : Matrix A A (MvPolynomial (Fin n × Fin n) K) := Matrix.of fun i j =>
    if (i.val, π j.val) ∈ U then X (i.val, π j.val) else 0
  have heval (w : (Fin n × Fin n) → K) :
      eval w M.det = (Matrix.of fun i j : A => if (i.val, π j.val) ∈ U then
        w (i.val, π j.val) else 0).det := by
    rw [RingHom.map_det]; congr 1; ext i j
    by_cases h : (i.val, π j.val) ∈ U <;> simp [M, RingHom.mapMatrix_apply, h]
  have hne : M.det ≠ 0 := by
    intro hz
    let w : (Fin n × Fin n) → K := fun e => if e.2 = π e.1 then 1 else 0
    have hId : (Matrix.of fun i j : A => if (i.val, π j.val) ∈ U then
        w (i.val, π j.val) else 0) = 1 := by
      ext i j
      by_cases h : i = j
      · subst j; simp [hπ i i.property, w]
      · have hd : π j.val ≠ π i.val := fun eq => h (Subtype.ext ((π.injective eq).symm))
        simp [Matrix.one_apply, h, Ne.symm h, w, hd]
    have hh := heval w
    rw [hz, map_zero, hId, Matrix.det_one] at hh
    exact zero_ne_one hh
  have hdeg : M.det.totalDegree ≤ A.card := by
    rw [Matrix.det_apply']; apply totalDegree_finsetSum_le
    intro σ _
    refine (totalDegree_mul _ _).trans ?_
    have hc : totalDegree ((((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n × Fin n) K))) = 0 := by
      rw [← map_intCast (C : K →+* MvPolynomial (Fin n × Fin n) K), totalDegree_C]
    rw [hc, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (σ i) i).totalDegree ≤ ∑ _i : A, 1 := by
            apply Finset.sum_le_sum; intro i _; dsimp [M]; split <;> simp
         _ = A.card := by simp
  have h := grid_bad_count (ZMod.finEquiv f) (ZMod.finEquiv f).injective
    (Fact.out : f.Prime).pos M.det hne
  simp only [heval] at h
  exact h.trans (Nat.mul_le_mul_right _ hdeg)

noncomputable def cols {n f : ℕ} [Fact f.Prime] (A : Finset (Fin n))
    (U : Finset (Fin n × Fin n)) (w : (Fin n × Fin n) → Fin f) (j : Fin n) (i : A) : ZMod f :=
  if (i.val,j) ∈ U then ZMod.finEquiv f (w (i.val,j)) else 0

lemma minor_iff {n f : ℕ} [Fact f.Prime] (A : Finset (Fin n)) (U : Finset (Fin n × Fin n))
    (w : (Fin n × Fin n) → Fin f) (π : Equiv.Perm (Fin n)) :
    LinearIndepOn (ZMod f) (cols A U w) (↑(A.image π) : Set (Fin n)) ↔
    (Matrix.of fun i j : A => cols A U w (π j.val) i).det ≠ 0 := by
  rw [Finset.coe_image, ← linearIndepOn_equiv π]
  change LinearIndependent (ZMod f) (Matrix.of fun i j : A => cols A U w (π j.val) i).col ↔ _
  rw [Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

lemma extend_match {n f : ℕ} [Fact f.Prime] (A : Finset (Fin n)) (U V : Finset (Fin n × Fin n))
    (w : (Fin n × Fin n) → Fin f) (π : Equiv.Perm (Fin n))
    (h : LinearIndepOn (ZMod f) (cols A U w) (↑(A.image π) : Set (Fin n)))
    (hv : ∀ i ∉ A, (i,π i) ∈ V) : ∃ a : Equiv.Perm (Fin n), ∀ i, (i,a i) ∈ U ∪ V := by
  classical
  have hh := (minor_iff A U w π).mp h
  rw [Matrix.det_apply'] at hh
  obtain ⟨σ,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
  have hs' := (mul_ne_zero_iff.mp hs).2
  have hcell (i : A) : ((σ i).val, π i.val) ∈ U := by
    by_contra hm
    have hne := Finset.prod_ne_zero_iff.mp hs' i (Finset.mem_univ _)
    exact hne (by simp [cols,hm])
  refine ⟨(Equiv.Perm.ofSubtype (p := fun i => i ∈ A) σ.symm).trans π, ?_⟩
  intro i
  by_cases hi : i ∈ A
  · apply Finset.mem_union_left
    simpa [Equiv.Perm.ofSubtype_apply_of_mem _ hi] using hcell (σ.symm ⟨i,hi⟩)
  · apply Finset.mem_union_right
    simpa [Equiv.Perm.ofSubtype_apply_of_not_mem _ hi] using hv i hi

lemma split_witness {n : ℕ} (A C J : Finset (Fin n)) (hd : Disjoint C J)
    (U V : Finset (Fin n × Fin n))
    (hU : U ⊆ A.product (C ∪ (Finset.univ \ (C ∪ J))))
    (hV : V ⊆ (Finset.univ \ A).product (J ∪ (Finset.univ \ (C ∪ J))))
    (π : Equiv.Perm (Fin n)) (hp : ∀ i, (i,π i) ∈ U ∪ V) :
    ∃ T ∈ (Finset.univ \ (C ∪ J)).powersetCard (A.card-C.card),
      A.image π = C ∪ T ∧ (∀ i ∈ A, (i,π i) ∈ U) ∧ ∀ i ∉ A, (i,π i) ∈ V := by
  classical
  let B := A.image π
  have hleft (i : Fin n) (hi : i ∈ A) : (i,π i) ∈ U := by
    rcases Finset.mem_union.mp (hp i) with h|h
    · exact h
    · exact False.elim ((Finset.mem_sdiff.mp (Finset.mem_product.mp (hV h)).1).2 hi)
  have hright (i : Fin n) (hi : i ∉ A) : (i,π i) ∈ V := by
    rcases Finset.mem_union.mp (hp i) with h|h
    · exact False.elim (hi (Finset.mem_product.mp (hU h)).1)
    · exact h
  have hcb : C ⊆ B := by
    intro j hj
    obtain ⟨i,rfl⟩ := π.surjective j
    by_cases hi : i ∈ A
    · exact Finset.mem_image.mpr ⟨i,hi,rfl⟩
    · have hvj := (Finset.mem_product.mp (hV (hright i hi))).2
      rcases Finset.mem_union.mp hvj with h|h
      · exact False.elim (Finset.disjoint_left.mp hd hj h)
      · exact False.elim ((Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hj))
  refine ⟨B \ C, Finset.mem_powersetCard.mpr ⟨?_,?_⟩, ?_, hleft,hright⟩
  · intro j hj
    obtain ⟨hb,hc⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    exact (Finset.mem_union.mp (Finset.mem_product.mp (hU (hleft i hi))).2).resolve_left hc
  · rw [Finset.card_sdiff_of_subset hcb, Finset.card_image_of_injective _ π.injective]
  · change B = _; ext i; simp only [Finset.mem_union,Finset.mem_sdiff]; grind

abbrev Code {n : ℕ} (S : Finset (Fin n)) (k : ℕ) (K : Type) :=
  Option (Σ P : ↥(S.powersetCard k), ↥(S \ P.val) → ↥P.val → K)

lemma code_size {n : ℕ} (S : Finset (Fin n)) (k : ℕ) (K : Type) [Fintype K] :
    Fintype.card (Code S k K) = 1 + S.card.choose k * (Fintype.card K) ^ (k * (S.card-k)) := by
  classical
  unfold Code
  rw [Fintype.card_option, Fintype.card_sigma, Nat.add_comm]
  congr 1
  calc ∑ p : ↥(S.powersetCard k), Fintype.card (↥(S \ p.val) → ↥p.val → K) =
         ∑ _p : ↥(S.powersetCard k), (Fintype.card K) ^ (k * (S.card-k)) := by
           apply Finset.sum_congr rfl; intro p _
           obtain ⟨hs,hk⟩ := Finset.mem_powersetCard.mp p.property
           simp only [Fintype.card_fun, Fintype.card_coe, Finset.card_sdiff_of_subset hs, hk, pow_mul]
       _ = _ := by simp [Finset.card_powersetCard]

noncomputable def chartCol {n : ℕ} {S P : Finset (Fin n)} {K : Type} [Field K]
    (z : ↥(S \ P) → ↥P → K) (i : Fin n) : ↥P → K :=
  if h : i ∈ P then (fun j => if (⟨i,h⟩ : P) = j then 1 else 0)
  else if h : i ∈ S \ P then z ⟨i,h⟩ else 0

noncomputable def decode {n k : ℕ} {S : Finset (Fin n)} {K : Type} [Field K]
    (msg : Code S k K) (T : Finset (Fin n)) : Prop :=
  match msg with
  | none => False
  | some x => LinearIndepOn K (chartCol (P := x.1.val) (S := S) x.2) (T : Set (Fin n))

set_option maxHeartbeats 800000 in
lemma chart_exists {n : ℕ} {K : Type} [Field K] (A C S : Finset (Fin n))
    (hd : Disjoint C S) (col : Fin n → (↥A → K)) :
    ∃ msg : Code S (A.card-C.card) K, ∀ T ∈ S.powersetCard (A.card-C.card),
        decode msg T ↔ LinearIndepOn K col (↑C ∪ (T : Set (Fin n))) := by
  classical
  by_cases h : ∃ P ∈ S.powersetCard (A.card-C.card), LinearIndepOn K col (↑C ∪ (P : Set (Fin n)))
  · obtain ⟨P,hp,hi⟩ := h
    obtain ⟨hps,hpk⟩ := Finset.mem_powersetCard.mp hp
    have disj (T : Finset (Fin n)) (ht : T ⊆ S) : Disjoint (C : Set (Fin n)) (T : Set (Fin n)) :=
      Finset.disjoint_coe.mpr (hd.mono_right ht)
    obtain ⟨hc, hq⟩ := (linearIndepOn_union_iff_quotient (disj P hps)).mp hi
    let N := Submodule.span K (col '' (C : Set (Fin n)))
    let q := N.mkQ ∘ col
    have hpind : LinearIndependent K (fun i : P => q i.val) := hq
    have hnc : Module.finrank K N = C.card := by
      have heq : Set.range (fun i : C => col i.val) = col '' (C : Set (Fin n)) := by ext x; simp
      change Module.finrank K ↥(Submodule.span K (col '' (C : Set (Fin n)))) = _
      rw [← heq, finrank_span_eq_card (b := fun i : C => col i.val) hc.linearIndependent, Fintype.card_coe]
    have hdims := N.finrank_quotient_add_finrank
    rw [hnc, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hdims
    have hcnt : Fintype.card ↥P = Module.finrank K ((↥A → K) ⧸ N) := by rw [Fintype.card_coe]; omega
    let b := basisOfLinearIndependentOfCardEqFinrank' _ hpind hcnt
    let p : ↥(S.powersetCard (A.card-C.card)) := ⟨P,hp⟩
    let z := fun i : ↥(S \ P) => b.equivFun (q i.val)
    refine ⟨some ⟨p,z⟩, ?_⟩
    intro T ht
    have hts := (Finset.mem_powersetCard.mp ht).1
    rw [linearIndepOn_union_iff_quotient (disj T hts), and_iff_right hc]
    change LinearIndepOn K (chartCol (P := P) (S := S) z) (T : Set (Fin n)) ↔ LinearIndepOn K q (T : Set (Fin n))
    have hf : LinearIndepOn K (b.equivFun ∘ q) (T : Set (Fin n)) ↔ LinearIndepOn K q _ :=
      b.equivFun.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr b.equivFun.injective)
    refine Iff.trans (linearIndepOn_congr ?_) hf
    intro i hit
    change (if h : i ∈ P then (fun j : P => if (⟨i,h⟩ : P) = j then 1 else 0)
      else if h : i ∈ S \ P then z ⟨i,h⟩ else 0) = b.equivFun (q i)
    by_cases hip : i ∈ P
    · rw [dif_pos hip]
      have hb : b (⟨i,hip⟩ : P) = q i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' (K := K) (fun j : P => q j.val) hpind hcnt) ⟨i,hip⟩
      rw [← hb]; funext j; rw [Module.Basis.equivFun_self]
    · rw [dif_neg hip, dif_pos (Finset.mem_sdiff.mpr ⟨hts hit,hip⟩)]
  · exact ⟨none, fun T ht => ⟨False.elim, fun hi => h ⟨T,ht,hi⟩⟩⟩


end PEqualNP.Outside.L_pcx_568

open PEqualNP.Outside.L_pcx_568

set_option maxHeartbeats 950000 in
theorem PEqualNP.Outside.L_pcx_568 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n f : Nat), Nat.Prime f → ∀ A C J : Finset (Fin n), Disjoint C J →
  let S := Finset.univ \ (C ∪ J)
  let k := A.card - C.card
  let z := S.card.choose k
  let L := A.product (C ∪ S)
  let R := (Finset.univ \ A).product (J ∪ S)
  let pm := fun (W : Finset (Fin n × Fin n)) =>
    ∃ a : Equiv.Perm (Fin n), ∀ i, (i, a i) ∈ W
  C.card ≤ A.card → A.card ≤ C.card + S.card →
  let Seed := (Fin n × Fin n) → Fin f
  let Msg := Fin (1 + z * f^(k * (S.card-k)))
  ∃ (send : Seed → Finset (Fin n × Fin n) → Msg)
    (read : Msg → Finset (Fin n × Fin n) → Bool),
    (∀ U, U ⊆ L → ∀ V, V ⊆ R → ∀ w, read (send w U) V = true → pm (U ∪ V)) ∧
    (∀ U, U ⊆ L → ∀ V, V ⊆ R → pm (U ∪ V) →
      f * (Finset.univ.filter (fun w : Seed => read (send w U) V = false)).card ≤
        A.card * Fintype.card Seed) ∧
    (∀ U, U ⊆ L →
      f * (Finset.univ.filter (fun w : Seed =>
        ∃ V ⊆ R, pm (U ∪ V) ∧ read (send w U) V = false)).card ≤
        z * A.card * Fintype.card Seed)) := by
  classical
  intro n f hf A C J hd
  have hnEq : (fun i j : Fin n => Classical.propDecidable (i = j)) = instDecidableEqFin n := Subsingleton.elim _ _
  have hpEq : (fun i j : Fin n × Fin n => Classical.propDecidable (i = j)) = (inferInstance : DecidableEq (Fin n × Fin n)) := Subsingleton.elim _ _
  rw [hnEq, hpEq]
  intro S k z L R pm _ _ Seed Msg
  letI : Fact f.Prime := ⟨hf⟩
  have hcs : Disjoint C S := by
    apply Finset.disjoint_left.mpr; intro i hi hs
    exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_union_left _ hi)
  let pack (w : Seed) (U : Finset (Fin n × Fin n)) :=
    (chart_exists A C S hcs (cols A U w)).choose
  have pack_spec (w : Seed) (U : Finset (Fin n × Fin n)) :=
    (chart_exists A C S hcs (cols A U w)).choose_spec
  let enc : Code S k (ZMod f) ≃ Msg := Fintype.equivFinOfCardEq (by
    rw [code_size, ZMod.card])
  let accepts (m : Code S k (ZMod f)) (V : Finset (Fin n × Fin n)) : Prop :=
    ∃ T ∈ S.powersetCard k, decode m T ∧ ∃ π : Equiv.Perm (Fin n),
      A.image π = C ∪ T ∧ ∀ i ∉ A, (i,π i) ∈ V
  let read (m : Msg) (V : Finset (Fin n × Fin n)) := decide (accepts (enc.symm m) V)
  refine ⟨fun w U => enc (pack w U), read, ?_, ?_, ?_⟩
  · intro U _ V _ w hr
    have ha : accepts (pack w U) V := by simpa [read] using hr
    obtain ⟨T,ht,hm,π,he,hv⟩ := ha
    apply extend_match A U V w π _ hv
    rw [he, Finset.coe_union]; exact (pack_spec w U T ht).mp hm
  · intro U hu V hv ⟨π,hπ⟩
    obtain ⟨T,ht,he,hl,hr⟩ := split_witness A C J hd U V hu hv π hπ
    have hb := matched_minor_bad (f := f) A U π hl
    dsimp only at hb
    rw [Nat.mul_comm _ f] at hb
    refine le_trans (Nat.mul_le_mul_left f (Finset.card_le_card ?_)) hb
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hn : ¬accepts (pack w U) V := by simpa [read] using hw
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    by_contra hdet
    have hi := (minor_iff A U w π).mpr hdet
    rw [he, Finset.coe_union] at hi
    exact hn ⟨T,ht,(pack_spec w U T ht).mpr hi,π,he,hr⟩
  · intro U hu
    let feasible (T : Finset (Fin n)) := ∃ π : Equiv.Perm (Fin n),
      A.image π = C ∪ T ∧ ∀ i ∈ A, (i,π i) ∈ U
    let bad (T : Finset (Fin n)) : Finset Seed := Finset.univ.filter (fun w =>
      feasible T ∧ ¬ LinearIndepOn (ZMod f) (cols A U w) (↑C ∪ (T : Set (Fin n))))
    have bound (T : Finset (Fin n)) : f * (bad T).card ≤ A.card * Fintype.card Seed := by
      by_cases ht : feasible T
      · obtain ⟨π,he,hl⟩ := ht
        have hb := matched_minor_bad (f := f) A U π hl
        dsimp only at hb
        rw [Nat.mul_comm _ f] at hb
        refine le_trans (Nat.mul_le_mul_left f (Finset.card_le_card ?_)) hb
        intro w hw
        apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
        by_contra hdet
        have hi := (minor_iff A U w π).mpr hdet
        rw [he,Finset.coe_union] at hi
        exact (Finset.mem_filter.mp hw).2.2 hi
      · simp [bad,ht]
    refine le_trans (b := f * ((S.powersetCard k).biUnion bad).card) (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨V,hv,⟨π,hπ⟩,hfals⟩ := hw
      have hn : ¬accepts (pack w U) V := by simpa [read] using hfals
      obtain ⟨T,ht,he,hl,hr⟩ := split_witness A C J hd U V hu hv π hπ
      refine Finset.mem_biUnion.mpr ⟨T,ht,Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨π,he,hl⟩,?_⟩⟩
      intro hi
      exact hn ⟨T,ht,(pack_spec w U T ht).mpr hi,π,he,hr⟩
    · calc _ ≤ f * ∑ T ∈ S.powersetCard k, (bad T).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
           _ = ∑ T ∈ S.powersetCard k, f * (bad T).card := Finset.mul_sum ..
           _ ≤ ∑ _T ∈ S.powersetCard k, A.card * Fintype.card Seed := Finset.sum_le_sum (fun T _ => bound T)
           _ = _ := by simp [z,Finset.card_powersetCard,Nat.mul_assoc]
