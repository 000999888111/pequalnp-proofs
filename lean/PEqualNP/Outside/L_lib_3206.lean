import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3206
open Finset

noncomputable def TT (k : ℕ) : Finset (Finset (Fin (k + 2) × Fin (k + 2))) :=
  @Finset.filter _ (fun R => Equivalence (fun i j : Fin (k + 2) => (i, j) ∈ R) ∧ ((0 : Fin (k + 2)), (1 : Fin (k + 2))) ∉ R) (Classical.decPred _) Finset.univ

open Polynomial

private abbrev Rel (k : ℕ) := Finset (Fin (k+2) × Fin (k+2))

private theorem memTT {k} {S : Rel k} : S ∈ TT k ↔ Equivalence (fun i j => (i,j) ∈ S) ∧ (0,1) ∉ S := by
  simp [TT]

private def st {k} (S : Rel k) (h : S ∈ TT k) : Setoid (Fin (k+2)) :=
  ⟨fun i j => (i,j) ∈ S, (memTT.mp h).1⟩

private abbrev Cl {k} {S : Rel k} (h : S ∈ TT k) := Quotient (st S h)

private def pt {k} {S : Rel k} (h : S ∈ TT k) (i : Fin (k+2)) : Cl h :=
  Quotient.mk _ i

private theorem pts {k} {S : Rel k} (h : S ∈ TT k) : pt h 0 ≠ pt h 1 :=
  fun e => (memTT.mp h).2 (Quotient.exact e)

private abbrev Free {k} {S : Rel k} (h : S ∈ TT k) :=
  {x : Cl h // x ≠ pt h 0 ∧ x ≠ pt h 1}

private noncomputable def extend {k} {S : Rel k} (h : S ∈ TT k) {B : Type}
    (a b : B) (g : Free h → B) (x : Cl h) : B := by
  classical
  exact if x0 : x = pt h 0 then a else if x1 : x = pt h 1 then b else g ⟨x,x0,x1⟩

private theorem extend_inj {k} {S : Rel k} (h : S ∈ TT k) {B : Type}
    (g : Free h ↪ B) : Function.Injective
      (extend h (none : Option (Option B)) (some none) (fun x => some (some (g x)))) := by
  classical
  intro x y e
  unfold extend at e
  split_ifs at e <;> simp_all [Subtype.ext_iff, g.injective.eq_iff]

private noncomputable def weight {k} (S : Rel k) : ℚ[X] := by
  classical
  exact if h : S ∈ TT k then descPochhammer ℚ (Nat.card (Free h)) else 1

private theorem count {k} {J : Rel k} (hj : J ∈ TT k) (q : ℕ) :
    let T := (TT k).filter (fun S => J ⊆ S)
    ∑ S ∈ T, (weight S).eval (q : ℚ) = ((q : ℚ)+2) ^ Nat.card (Free hj) := by
  classical
  intro T
  let B := Option (Option (Fin q))
  let good (s : T) : s.val ∈ TT k := (mem_filter.mp s.property).1
  let paint (s : T) (g : Free (good s) ↪ Fin q) (i : Fin (k+2)) : B :=
    extend (good s) none (some none) (fun x => some (some (g x))) (pt (good s) i)
  have ker (s : T) (g : Free (good s) ↪ Fin q) (i j) :
      paint s g i = paint s g j ↔ (i,j) ∈ s.val :=
    (extend_inj (good s) g).eq_iff.trans Quotient.eq
  have base (s : T) (g : Free (good s) ↪ Fin q) :
      paint s g 0 = none ∧ paint s g 1 = some none := by
    simp [paint, extend, (pts (good s)).symm]
  let liftP (s : T) (g : Free (good s) ↪ Fin q) : Cl hj → B :=
    Quotient.lift (paint s g) (fun i j hij => (ker s g i j).2 ((mem_filter.mp s.property).2 hij))
  let F (v : Σ s : T, Free (good s) ↪ Fin q) (x : Free hj) := liftP v.1 v.2 x.val
  have recover (s : T) (g : Free (good s) ↪ Fin q) (i) :
      extend hj none (some none) (F ⟨s,g⟩) (pt hj i) = paint s g i := by
    unfold extend
    split_ifs with a b
    · exact (base s g).1.symm.trans (congrArg (liftP s g) a.symm)
    · exact (base s g).2.symm.trans (congrArg (liftP s g) b.symm)
    · rfl
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨s,g⟩ ⟨t,d⟩ e
      have he i : paint s g i = paint t d i := by rw [← recover, ← recover t, e]
      have es : s = t := Subtype.ext (Finset.ext (fun ⟨i,j⟩ => by rw [← ker s g, ← ker t d, he i, he j]))
      subst t
      congr 1
      apply Function.Embedding.ext
      intro x
      obtain ⟨i,hi⟩ := Quotient.exists_rep x.val
      apply Option.some.inj (α := Fin q)
      apply Option.some.inj (α := Option (Fin q))
      simpa only [paint, show pt (good s) i = x.val from hi, extend, dif_neg x.property.1, dif_neg x.property.2] using he i
    · intro f
      let p := extend hj none (some none) f
      let v (i : Fin (k+2)) := p (pt hj i)
      let S : Rel k := univ.filter (fun ij => v ij.1 = v ij.2)
      have hs i j : (i,j) ∈ S ↔ v i = v j := by simp [S]
      have vb : v 0 = none ∧ v 1 = some none := by simp [v,p,extend,(pts hj).symm]
      have hS : S ∈ TT k := by
        apply memTT.mpr
        refine ⟨⟨fun i => (hs i i).2 rfl, ?_, ?_⟩, ?_⟩
        · exact fun {i j} e => (hs j i).2 ((hs i j).1 e).symm
        · exact fun {i j l} e d => (hs i l).2 (((hs i j).1 e).trans ((hs j l).1 d))
        · simp [hs,vb]
      let s : T := ⟨S, mem_filter.mpr ⟨hS, fun {ij} e => (hs ij.1 ij.2).2 (congrArg p (Quotient.sound (s := st J hj) e))⟩⟩
      let u : Cl (good s) → B := Quotient.lift v (fun i j => (hs i j).1)
      have ui : Function.Injective u := by
        intro x y
        induction x using Quotient.inductionOn with | _ i =>
          induction y using Quotient.inductionOn with | _ j => exact fun e => Quotient.sound ((hs i j).2 e)
      have ex (x : Free (good s)) : ∃ z, u x.val = some (some z) := by
        cases e : u x.val with
        | none => exact (x.property.1 (ui (e.trans vb.1.symm))).elim
        | some b =>
          cases b with
          | none => exact (x.property.2 (ui (e.trans vb.2.symm))).elim
          | some z => exact ⟨z,rfl⟩
      let g : Free (good s) ↪ Fin q := ⟨fun x => (ex x).choose, fun x y e =>
        Subtype.ext (ui (((ex x).choose_spec).trans (((congrArg (fun z => some (some z)) e).trans (ex y).choose_spec.symm))))⟩
      refine ⟨⟨s,g⟩, funext fun x => ?_⟩
      obtain ⟨i, hi⟩ := Quotient.exists_rep x.val
      have hi' : pt hj i = x.val := hi
      have eqv : paint s g i = v i := by
        unfold paint extend
        split_ifs with a b
        · exact vb.1.symm.trans (congrArg u a.symm)
        · exact vb.2.symm.trans (congrArg u b.symm)
        · exact (ex _).choose_spec.symm
      change liftP s g x.val = _
      rw [← hi']
      exact eqv.trans (by simp [v,p,hi',extend,x.property.1,x.property.2])
  have hc := Fintype.card_congr (Equiv.ofBijective F bij)
  simp only [Fintype.card_sigma, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fun, B, Fintype.card_option] at hc
  rw [← sum_attach]
  calc
    _ = ∑ s : T, (q.descFactorial (Fintype.card (Free (good s))) : ℚ) := by
      apply sum_congr rfl
      intro s _
      simp [weight, good s, Nat.card_eq_fintype_card, descPochhammer_eval_eq_descFactorial]
    _ = _ := by exact_mod_cast (by simpa [Nat.card_eq_fintype_card, Nat.add_assoc] using hc :
      (∑ s : T, q.descFactorial (Fintype.card (Free (good s)))) = (q+2)^Nat.card (Free hj))

theorem ident (k : ℕ) : ∃ c : Finset (Fin (k + 2) × Fin (k + 2)) → ℚ, (∀ S, c S ≠ 0) ∧
    ∀ J ∈ TT k, ∑ S ∈ @Finset.filter _ (fun S => J ⊆ S) (Classical.decPred _) (TT k), c S = 1 := by
  classical
  refine ⟨fun S => (weight S).eval (-1), ?_, ?_⟩
  · intro S
    change (weight S).eval (-1) ≠ 0
    unfold weight
    split_ifs
    · rw [descPochhammer_eval_eq_prod_range]
      apply prod_ne_zero_iff.mpr
      intro i _
      have : (0 : ℚ) ≤ i := by positivity
      linarith
    · simp
  · intro J hj
    let T := (TT k).filter (fun S => J ⊆ S)
    have hp : ∑ S ∈ T, weight S = (X + 2) ^ Nat.card (Free hj) := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply Set.Infinite.mono _ (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ)))
      rintro _ ⟨q,rfl⟩
      simpa [Polynomial.eval_finsetSum] using count hj q
    have := congrArg (Polynomial.eval (-1 : ℚ)) hp
    norm_num [Polynomial.eval_finsetSum, T] at this ⊢
    convert this using 2
    ext
    simp

end PEqualNP.Outside.L_lib_3206

namespace PEqualNP.Outside.L_lib_3206
open Finset

def cn {I : Type} (R R' : Finset (I × I)) (i j : I) : Prop := Relation.ReflTransGen (fun a b => (a, b) ∈ R ∨ (a, b) ∈ R') i j

theorem cn_eq {I : Type} {R R' : Finset (I × I)} (h : Equivalence fun i j : I => (i, j) ∈ R) (h' : Equivalence fun i j : I => (i, j) ∈ R') : Equivalence (cn R R') := by
  refine ⟨fun _ => Relation.ReflTransGen.refl, fun {a b} hab => ?_, fun hab hbc => hab.trans hbc⟩
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.head (hs.imp (fun q => h.symm q) (fun q => h'.symm q)) ih

theorem mem_TT {k : ℕ} {R : Finset (Fin (k + 2) × Fin (k + 2))} : R ∈ TT k ↔ Equivalence (fun i j : Fin (k + 2) => (i, j) ∈ R) ∧ ((0 : Fin (k + 2)), (1 : Fin (k + 2))) ∉ R := by
  unfold TT
  rw [@mem_filter _ _ (Classical.decPred _)]
  simp

theorem rank_lb (k : ℕ) {J : Type} [Fintype J] (U V : Finset (Fin (k + 2) × Fin (k + 2)) → J → ℚ)
    (hd : ∀ R ∈ TT k, ∀ R' ∈ TT k, (cn R R' 0 1 → ∑ j, U R j * V R' j = 0) ∧ (¬ cn R R' 0 1 → ∑ j, U R j * V R' j = 1)) : (TT k).card ≤ Fintype.card J := by
  classical
  obtain ⟨c, hc, hid⟩ := ident k
  let Z : Matrix (TT k) (TT k) ℚ := fun R S => if R.1 ⊆ S.1 then 1 else 0
  let D : Matrix (TT k) (TT k) ℚ := Z * Matrix.diagonal (fun S : TT k => c S.1) * Z.transpose
  have hD : D = (Matrix.of fun (R : TT k) j => U R.1 j) * (Matrix.of fun (R : TT k) j => V R.1 j).transpose := by
    ext R R'
    have e1 : D R R' = ∑ S : TT k, if R.1 ⊆ S.1 ∧ R'.1 ⊆ S.1 then c S.1 else 0 := by
      dsimp only [D]
      rw [Matrix.mul_apply]
      refine sum_congr rfl fun S _ => ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
      dsimp only [Z]
      by_cases h1 : R.1 ⊆ S.1 <;> by_cases h2 : R'.1 ⊆ S.1 <;> simp [h1, h2]
    have e2 : ((Matrix.of fun (R : TT k) j => U R.1 j) * (Matrix.of fun (R : TT k) j => V R.1 j).transpose) R R' = ∑ j, U R.1 j * V R'.1 j := by
      rw [Matrix.mul_apply]; rfl
    rw [e1, e2]
    have eR := (mem_TT.1 R.2).1
    have eR' := (mem_TT.1 R'.2).1
    have ce := cn_eq eR eR'
    have sub : ∀ S : Finset (Fin (k + 2) × Fin (k + 2)), Equivalence (fun i j : Fin (k + 2) => (i, j) ∈ S) → R.1 ⊆ S → R'.1 ⊆ S → ∀ i j, cn R.1 R'.1 i j → (i, j) ∈ S := by
      intro S hS h1 h2 i j h
      induction h with
      | refl => exact hS.refl _
      | tail _ hs ih => exact hS.trans ih (hs.elim (fun q => h1 q) (fun q => h2 q))
    obtain ⟨d1, d2⟩ := hd R.1 R.2 R'.1 R'.2
    by_cases h : cn R.1 R'.1 0 1
    · rw [d1 h]
      refine sum_eq_zero fun S _ => ?_
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact (mem_TT.1 S.2).2 (sub S.1 (mem_TT.1 S.2).1 h1 h2 0 1 h)
    · rw [d2 h]
      let Q : Finset (Fin (k + 2) × Fin (k + 2)) := univ.filter fun z => cn R.1 R'.1 z.1 z.2
      have mQ : ∀ i j, (i, j) ∈ Q ↔ cn R.1 R'.1 i j := fun i j => by simp [Q]
      have hQ : Q ∈ TT k := mem_TT.2 ⟨by
        refine ⟨fun i => (mQ _ _).2 (ce.refl i), fun h => (mQ _ _).2 (ce.symm ((mQ _ _).1 h)), fun h h' => (mQ _ _).2 (ce.trans ((mQ _ _).1 h) ((mQ _ _).1 h'))⟩, fun hh => h ((mQ _ _).1 hh)⟩
      rw [← hid Q hQ, sum_coe_sort (TT k) (fun S => if R.1 ⊆ S ∧ R'.1 ⊆ S then c S else 0), ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext S
      rw [mem_filter, @mem_filter _ _ (Classical.decPred _)]
      refine and_congr_right fun hS => ⟨fun ⟨h1, h2⟩ => ?_, fun hs => ⟨fun z hz => hs ((mQ _ _).2 (Relation.ReflTransGen.single (Or.inl hz))), fun z hz => hs ((mQ _ _).2 (Relation.ReflTransGen.single (Or.inr hz)))⟩⟩
      rintro ⟨i, j⟩ hz
      exact sub S (mem_TT.1 hS).1 h1 h2 i j ((mQ i j).1 hz)

  have hZ : ∀ v : TT k → ℚ, Matrix.vecMul v Z = 0 → v = 0 := by
    intro v hv
    have key : ∀ N, ∀ S : TT k, S.1.card = N → v S = 0 := by
      intro N
      induction N using Nat.strong_induction_on with
      | _ N ih =>
        intro S hS
        have h1 := congrFun hv S
        simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Z] at h1
        rw [sum_eq_single S] at h1
        · simpa using h1
        · intro R _ hne
          by_cases hsub : R.1 ⊆ S.1
          · have hlt : R.1.card < S.1.card := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun e => hne (Subtype.ext e)⟩)
            rw [ih R.1.card (by omega) R rfl, zero_mul]
          · rw [if_neg hsub, mul_zero]
        · intro h; exact absurd (mem_univ _) h
    funext S
    exact key _ S rfl
  have hZu : IsUnit Z.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    exact hv (hZ v hv0)
  have hDu : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det]
    dsimp only [D]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    refine (hZu.mul ?_).mul hZu
    rw [isUnit_iff_ne_zero]
    exact prod_ne_zero_iff.2 fun S _ => hc _
  have r1 := Matrix.rank_of_isUnit D hDu
  rw [hD] at r1
  have r2 := Matrix.rank_mul_le_left (Matrix.of fun (R : TT k) j => U R.1 j) (Matrix.of fun (R : TT k) j => V R.1 j).transpose
  have r3 := Matrix.rank_le_card_width (Matrix.of fun (R : TT k) j => U R.1 j)
  rw [Fintype.card_coe] at r1
  omega

theorem mono_card (w a : ℕ) : Fintype.card (Σ d : Fin a, Sym (Fin w) (d.val + 1)) + 1 = (w + a).choose a := by
  have h : ∀ a : ℕ, ∑ d ∈ range (a + 1), Nat.multichoose w d = Nat.multichoose (w + 1) a := by
    intro a
    induction a with
    | zero => simp
    | succ a ih => rw [sum_range_succ, ih, Nat.multichoose_succ_succ, Nat.add_comm]
  have h2 := h a
  rw [sum_range_succ', Nat.multichoose_zero_right, Nat.multichoose_eq (w + 1) a] at h2
  rw [Fintype.card_sigma]
  have e : w + 1 + a - 1 = w + a := by omega
  rw [e] at h2
  rw [← h2, ← Fin.sum_univ_eq_sum_range (fun d => Nat.multichoose w (d + 1))]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  rw [Sym.card_sym_eq_multichoose, Fintype.card_fin]

theorem poly_rank {X Y : Type} (w : ℕ) (F : X → Fin w → ℕ) (G : Y → Fin w → ℕ) (al : Finset ℕ) (h0 : 0 ∉ al) :
    ∃ (U : X → (Σ d : Fin al.card, Sym (Fin w) (d.val + 1)) → ℚ) (V : Y → (Σ d : Fin al.card, Sym (Fin w) (d.val + 1)) → ℚ),
      ∀ x y, (∑ σ, F x σ * G y σ = 0 → ∑ j, U x j * V y j = 0) ∧ (∑ σ, F x σ * G y σ ∈ al → ∑ j, U x j * V y j = 1) := by
  classical
  let p : Polynomial ℚ := 1 - ∏ v ∈ al, (1 - Polynomial.C ((v : ℚ)⁻¹) * Polynomial.X)
  have ev : ∀ z : ℚ, p.eval z = 1 - ∏ v ∈ al, (1 - (v : ℚ)⁻¹ * z) := by
    intro z; simp [p, Polynomial.eval_prod]
  have p0 : p.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, ev]; simp
  have pd : p.natDegree ≤ al.card := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [Polynomial.natDegree_one, Nat.zero_max]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (sum_le_card_nsmul al _ 1 fun v _ => ?_).trans (by simp)
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [Polynomial.natDegree_one, Nat.zero_max]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have pe : ∀ z : ℚ, p.eval z = ∑ d : Fin al.card, p.coeff (d.val + 1) * z ^ (d.val + 1) := by
    intro z
    rw [Polynomial.eval_eq_sum_range' (n := al.card + 1) (by omega), sum_range_succ', p0, zero_mul, add_zero,
      ← Fin.sum_univ_eq_sum_range (fun d => p.coeff (d + 1) * z ^ (d + 1))]
  refine ⟨fun x j => p.coeff (j.1.val + 1) * (j.2.1.countPerms : ℚ) * ((j.2.1.map fun σ => (F x σ : ℚ)).prod), fun y j => ((j.2.1.map fun σ => (G y σ : ℚ)).prod), fun x y => ?_⟩
  have main : ∑ j : (Σ d : Fin al.card, Sym (Fin w) (d.val + 1)), (p.coeff (j.1.val + 1) * (j.2.1.countPerms : ℚ) * ((j.2.1.map fun σ => (F x σ : ℚ)).prod)) * ((j.2.1.map fun σ => (G y σ : ℚ)).prod) = p.eval ((∑ σ, F x σ * G y σ : ℕ) : ℚ) := by
    rw [pe, Fintype.sum_sigma]
    refine sum_congr rfl fun d _ => ?_
    push_cast
    rw [sum_pow (s := univ) (fun σ => (F x σ : ℚ) * (G y σ : ℚ)) (d.val + 1), mul_sum, sym_univ]
    refine sum_congr rfl fun m _ => ?_
    rw [Multiset.prod_map_mul]
    ring
  dsimp only
  rw [main, ev]
  constructor
  · intro h; rw [h]; simp
  · intro h
    have : ∏ v ∈ al, (1 - (v : ℚ)⁻¹ * ((∑ σ, F x σ * G y σ : ℕ) : ℚ)) = 0 := by
      refine prod_eq_zero h ?_
      have : ((∑ σ, F x σ * G y σ : ℕ) : ℚ) ≠ 0 := by
        intro h1
        rw [Nat.cast_eq_zero] at h1
        rw [h1] at h; exact h0 h
      rw [inv_mul_cancel₀ this, sub_self]
    rw [this, sub_zero]

end PEqualNP.Outside.L_lib_3206

namespace PEqualNP.Outside.L_lib_3206
open Finset

section Tree
variable {E : Type} {d : ℕ} (leaf : Fin d → Option E) (left right : Fin d → Fin d) (root : Fin d)

def chl (p c : Fin d) : Prop := leaf p = none ∧ (left p = c ∨ right p = c)
def Sub (a b : Fin d) : Prop := Relation.ReflTransGen (chl leaf left right) a b

variable (h1 : ∀ a, leaf a = none → left a < a ∧ right a < a ∧ left a ≠ right a)
  (h2 : ∀ a, a ≠ root → ∃! b, chl leaf left right b a)

include h2 in
theorem par_unique {a b b' : Fin d} (ha : chl leaf left right b a) (ha' : chl leaf left right b' a) (hr : a ≠ root) : b = b' := (h2 a hr).unique ha ha'

include h1 in
theorem chl_lt {p c : Fin d} (h : chl leaf left right p c) : c < p := by
  obtain ⟨hn, h⟩ := h
  rcases h with rfl | rfl
  · exact (h1 p hn).1
  · exact (h1 p hn).2.1

include h1 in
theorem Sub_le {a b : Fin d} (h : Sub leaf left right a b) : b ≤ a := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact (chl_lt leaf left right h1 hs).le.trans ih

include h1 h2 in
theorem Sub_root (a : Fin d) : Sub leaf left right root a := by
  have key : ∀ N, ∀ a : Fin d, d - a.val = N → Sub leaf left right root a := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro a ha
      by_cases hr : a = root
      · rw [hr]; exact Relation.ReflTransGen.refl
      · obtain ⟨b, hb, _⟩ := h2 a hr
        have hlt : a.val < b.val := chl_lt leaf left right h1 hb
        exact Relation.ReflTransGen.tail (ih (d - b.val) (by have := b.isLt; omega) b rfl) hb
  exact key _ a rfl

theorem Sub_up (hroot : ∀ b, ¬ chl leaf left right b root) (h2 : ∀ a, a ≠ root → ∃! b, chl leaf left right b a) {a b c : Fin d} (h : Sub leaf left right a c) (hne : c ≠ a) (hb : chl leaf left right b c) : Sub leaf left right a b := by
  have hc : c ≠ root := fun e => hroot b (e ▸ hb)
  rcases Relation.ReflTransGen.cases_tail h with e | ⟨b', hb', hs⟩
  · exact absurd e hne
  · rw [par_unique leaf left right root h2 hb hs hc]; exact hb'

noncomputable def wt [Fintype E] (a : Fin d) : ℕ := (@Finset.filter _ (fun e : E => ∃ b, leaf b = some e ∧ Sub leaf left right a b) (Classical.decPred _) univ).card

include h1 h2 in
theorem balanced [Fintype E] (hN : 3 ≤ Fintype.card E) (hleaf : ∀ e : E, ∃ a, leaf a = some e) :
    ∃ a, Fintype.card E ≤ 3 * wt leaf left right a ∧ 3 * wt leaf left right a ≤ 2 * Fintype.card E := by
  classical
  have wr : wt leaf left right root = Fintype.card E := by
    unfold wt
    rw [← card_univ]
    congr 1
    ext e
    rw [@mem_filter _ _ (Classical.decPred _)]
    simp only [mem_univ, true_and, iff_true]
    obtain ⟨b, hb⟩ := hleaf e
    exact ⟨b, hb, Sub_root leaf left right root h1 h2 b⟩
  let Good : ℕ → Prop := fun i => ∃ a : Fin d, a.val = i ∧ Fintype.card E ≤ 3 * wt leaf left right a
  have hg : ∃ i, Good i := ⟨root.val, root, rfl, by rw [wr]; omega⟩
  obtain ⟨a, ha, hw⟩ := Nat.find_spec hg
  have hmin : ∀ b : Fin d, b < a → 3 * wt leaf left right b < Fintype.card E := by
    intro b hb
    by_contra hh
    exact Nat.find_min hg (show b.val < Nat.find hg by rw [← ha]; exact hb) ⟨b, rfl, not_lt.1 hh⟩
  refine ⟨a, hw, ?_⟩
  cases hla : leaf a with
  | some e =>
    have : wt leaf left right a ≤ 1 := by
      unfold wt
      rw [card_le_one]
      intro x hx y hy
      rw [@mem_filter _ _ (Classical.decPred _)] at hx hy
      have key : ∀ b, Sub leaf left right a b → b = a := by
        intro b hb
        rcases Relation.ReflTransGen.cases_head hb with e | ⟨c, hc, _⟩
        · exact e.symm
        · rw [hc.1] at hla; exact absurd hla (by simp)
      obtain ⟨_, b, hb, hs⟩ := hx
      obtain ⟨_, b', hb', hs'⟩ := hy
      rw [key b hs, hla] at hb
      rw [key b' hs', hla] at hb'
      exact (Option.some.inj hb).symm.trans (Option.some.inj hb')
    omega
  | none =>
    have hl := hmin (left a) (h1 a hla).1
    have hr := hmin (right a) (h1 a hla).2.1
    have : wt leaf left right a ≤ wt leaf left right (left a) + wt leaf left right (right a) := by
      unfold wt
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro x hx
      rw [@mem_filter _ _ (Classical.decPred _)] at hx
      obtain ⟨_, b, hb, hs⟩ := hx
      rw [mem_union, @mem_filter _ _ (Classical.decPred _), @mem_filter _ _ (Classical.decPred _)]
      rcases Relation.ReflTransGen.cases_head hs with e | ⟨c, hc, hs'⟩
      · rw [← e, hla] at hb; exact absurd hb (by simp)
      · rcases hc.2 with rfl | rfl
        · exact Or.inl ⟨mem_univ _, b, hb, hs'⟩
        · exact Or.inr ⟨mem_univ _, b, hb, hs'⟩
    omega

theorem factor (hroot : ∀ b, ¬ chl leaf left right b root) (h1 : ∀ a, leaf a = none → left a < a ∧ right a < a ∧ left a ≠ right a) (h2 : ∀ a, a ≠ root → ∃! b, chl leaf left right b a)
    (a : Fin d) (w : ℕ) (read : Fin d → Bool → Fin w → Prop) (join : Fin d → Fin w → Fin w → Fin w → Prop) (accept : Fin w → Prop) :
    ∃ F G : (E → Bool) → Fin w → ℕ, ∀ x p q : E → Bool,
      (∀ e b, leaf b = some e → Sub leaf left right a b → x e = p e) → (∀ e b, leaf b = some e → ¬ Sub leaf left right a b → x e = q e) →
      (@Finset.filter (Fin d → Fin w) (fun lab => accept (lab root) ∧ ∀ a, (∀ e, leaf a = some e → read a (x e) (lab a)) ∧
            (leaf a = none → join a (lab (left a)) (lab (right a)) (lab a))) (Classical.decPred _) univ).card = ∑ σ, F p σ * G q σ := by
  classical
  let ok : (E → Bool) → (Fin d → Fin w) → Fin d → Prop := fun x lab a => (∀ e, leaf a = some e → read a (x e) (lab a)) ∧ (leaf a = none → join a (lab (left a)) (lab (right a)) (lab a))
  let inSet : (E → Bool) → Fin w → Finset (Fin d → Fin w) := fun x σ => univ.filter fun lab => lab a = σ ∧ (∀ b, Sub leaf left right a b → ok x lab b) ∧ ∀ b, ¬ Sub leaf left right a b → lab b = σ
  let outSet : (E → Bool) → Fin w → Finset (Fin d → Fin w) := fun x σ => univ.filter fun lab => lab a = σ ∧ (accept (lab root) ∧ ∀ b, ¬ Sub leaf left right a b → ok x lab b) ∧ ∀ b, Sub leaf left right a b → lab b = σ
  refine ⟨fun x σ => (inSet x σ).card, fun x σ => (outSet x σ).card, fun x p q hp hq => ?_⟩
  have raa : Sub leaf left right a a := Relation.ReflTransGen.refl

  have okS : ∀ lab lab' b, Sub leaf left right a b → (∀ c, Sub leaf left right a c → lab c = lab' c) → (ok x lab b ↔ ok p lab' b) := by
    intro lab lab' b hb hl
    dsimp only [ok]
    rw [hl b hb]
    refine and_congr (forall_congr' fun e => imp_congr_right fun he => by rw [hp e b he hb]) (imp_congr_right fun hn => ?_)
    rw [hl (left b) (hb.tail ⟨hn, Or.inl rfl⟩), hl (right b) (hb.tail ⟨hn, Or.inr rfl⟩)]
  have okO : ∀ lab lab' b, ¬ Sub leaf left right a b → (∀ c, (¬ Sub leaf left right a c ∨ c = a) → lab c = lab' c) → (ok x lab b ↔ ok q lab' b) := by
    intro lab lab' b hb hl
    dsimp only [ok]
    rw [hl b (Or.inl hb)]
    have ch : ∀ c, chl leaf left right b c → (¬ Sub leaf left right a c ∨ c = a) := by
      intro c hc
      by_contra hno
      push Not at hno
      exact hb (Sub_up leaf left right root hroot h2 hno.1 hno.2 hc)
    refine and_congr (forall_congr' fun e => imp_congr_right fun he => by rw [hq e b he hb]) (imp_congr_right fun hn => ?_)
    rw [hl (left b) (ch _ ⟨hn, Or.inl rfl⟩), hl (right b) (ch _ ⟨hn, Or.inr rfl⟩)]
  have hrr : ¬ Sub leaf left right a root ∨ root = a := by
    by_cases h : root = a
    · exact Or.inr h
    · left; intro hs
      rcases Relation.ReflTransGen.cases_tail hs with e | ⟨b, _, hb⟩
      · exact h e
      · exact hroot b hb
  have e0 : (@Finset.filter (Fin d → Fin w) (fun lab => accept (lab root) ∧ ∀ a, (∀ e, leaf a = some e → read a (x e) (lab a)) ∧
            (leaf a = none → join a (lab (left a)) (lab (right a)) (lab a))) (Classical.decPred _) univ) = univ.filter (fun lab => accept (lab root) ∧ ∀ b, ok x lab b) := by
    ext lab
    rw [@mem_filter _ _ (Classical.decPred _), mem_filter]
  rw [e0, card_eq_sum_card_fiberwise (f := fun lab => lab a) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  refine sum_congr rfl fun σ _ => ?_
  rw [← card_product]
  refine card_bij' (fun lab _ => ((fun b => if Sub leaf left right a b then lab b else σ), (fun b => if Sub leaf left right a b then σ else lab b)))
    (fun z _ => fun b => if Sub leaf left right a b then z.1 b else z.2 b) ?_ ?_ ?_ ?_
  · intro lab hl
    obtain ⟨hl1, hl2⟩ := mem_filter.1 hl
    obtain ⟨_, hacc, hok⟩ := mem_filter.1 hl1
    refine mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, ?_, fun b hb => ?_, fun b hb => ?_⟩, mem_filter.2 ⟨mem_univ _, ?_, ⟨?_, fun b hb => ?_⟩, fun b hb => ?_⟩⟩
    · dsimp only; rw [if_pos raa]; exact hl2
    · exact (okS lab _ b hb fun c hc => by dsimp only; rw [if_pos hc]).1 (hok b)
    · dsimp only; rw [if_neg hb]
    · dsimp only; rw [if_pos raa]
    · dsimp only
      rcases hrr with h | h
      · rw [if_neg h]; exact hacc
      · rw [h, if_pos raa, ← hl2, ← h]; exact hacc
    · refine (okO lab _ b hb fun c hc => ?_).1 (hok b)
      dsimp only
      rcases hc with hc | hc
      · rw [if_neg hc]
      · rw [hc, if_pos raa]; exact hl2
    · dsimp only; rw [if_pos hb]
  · rintro ⟨l1, l2⟩ hz
    obtain ⟨hz1, hz2⟩ := mem_product.1 hz
    obtain ⟨_, a1, a2, a3⟩ := mem_filter.1 hz1
    obtain ⟨_, b1, ⟨b2, b3⟩, b4⟩ := mem_filter.1 hz2
    dsimp only at a1 a2 a3 b1 b2 b3 b4 ⊢
    have mS : ∀ c, Sub leaf left right a c → (fun b => if Sub leaf left right a b then l1 b else l2 b) c = l1 c := fun c hc => by
      dsimp only; rw [if_pos hc]
    have mO : ∀ c, (¬ Sub leaf left right a c ∨ c = a) → (fun b => if Sub leaf left right a b then l1 b else l2 b) c = l2 c := by
      rintro c (hc | hc)
      · dsimp only; rw [if_neg hc]
      · dsimp only; rw [hc, if_pos raa, a1, b1]
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_, fun b => ?_⟩, ?_⟩
    · rw [mO root hrr]; exact b2
    · by_cases hb : Sub leaf left right a b
      · exact (okS _ l1 b hb mS).2 (a2 b hb)
      · exact (okO _ l2 b hb mO).2 (b3 b hb)
    · exact (mS a raa).trans a1
  · intro lab _
    funext b
    dsimp only
    split_ifs <;> rfl
  · rintro ⟨l1, l2⟩ hz
    obtain ⟨hz1, hz2⟩ := mem_product.1 hz
    obtain ⟨_, a1, a2, a3⟩ := mem_filter.1 hz1
    obtain ⟨_, b1, ⟨b2, b3⟩, b4⟩ := mem_filter.1 hz2
    dsimp only at a1 a2 a3 b1 b2 b3 b4 ⊢
    refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
    · dsimp only
      split_ifs with h
      · rfl
      · exact (a3 b h).symm
    · dsimp only
      split_ifs with h
      · exact (b4 b h).symm
      · rfl

end Tree
end PEqualNP.Outside.L_lib_3206

namespace PEqualNP.Outside.L_lib_3206
open Finset

def KK {n : ℕ} (ρ : Fin n → Fin n → Prop) [DecidableRel ρ] (O : Finset (Fin n)) (h : ℕ → Fin n) (g : ℕ) : Finset (Fin n) :=
  O.filter fun o => ∀ j ∈ range g, ¬ ρ o (h j)

theorem group {n : ℕ} (ρ : Fin n → Fin n → Prop) [DecidableRel ρ] (O F : Finset (Fin n)) (hO : ∀ o ∈ O, n ≤ 4 * (univ.filter fun m => ρ o m).card)
    (hF : 20 * (F.card + 16) ≤ n) :
    ∀ g ≤ 16, ∃ h : ℕ → Fin n, (∀ j < g, h j ∉ F) ∧ (∀ i < g, ∀ j < g, h i = h j → i = j) ∧
      5 ^ g * (KK ρ O h g).card ≤ 4 ^ g * O.card := by
  intro g
  induction g with
  | zero =>
    intro _
    exact ⟨fun _ => ⟨0, by omega⟩, fun j hj => by omega, fun j hj => by omega, by simp [KK]⟩
  | succ g ih =>
    intro hg
    obtain ⟨h, f1, f2, f3⟩ := ih (by omega)
    let F' : Finset (Fin n) := F ∪ (range g).image h
    have hF' : F'.card ≤ F.card + g := (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (by simp)) _)
    let U := KK ρ O h g
    let M := univ.filter fun m : Fin n => m ∉ F'
    have hd : ∀ o ∈ U, n ≤ 5 * (M.filter fun m => ρ o m).card := by
      intro o ho
      have h1 := hO o (mem_filter.1 ho).1
      have h2 : (univ.filter fun m => ρ o m).card ≤ (M.filter fun m => ρ o m).card + F'.card := by
        refine (card_le_card (t := (M.filter fun m => ρ o m) ∪ F') fun m hm => ?_).trans (card_union_le _ _)
        by_cases hh : m ∈ F'
        · exact mem_union_right _ hh
        · exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hh⟩, (mem_filter.1 hm).2⟩)
      omega
    have hdc : ∑ m ∈ M, (U.filter fun o => ρ o m).card = ∑ o ∈ U, (M.filter fun m => ρ o m).card := by
      simp only [card_filter]
      exact sum_comm
    have hex : ∃ m ∈ M, U.card ≤ 5 * (U.filter fun o => ρ o m).card := by
      by_contra hno
      push Not at hno
      have hMc : M.card ≤ n := (card_le_univ _).trans (by simp)
      have hMne : M.Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro he
        have hh : (univ : Finset (Fin n)).card ≤ F'.card := card_le_card fun m _ => by
          by_contra hm
          have : m ∈ M := mem_filter.2 ⟨mem_univ _, hm⟩
          rw [he] at this; simp at this
        rw [card_univ, Fintype.card_fin] at hh
        omega
      have s1 : ∑ m ∈ M, 5 * (U.filter fun o => ρ o m).card < M.card * U.card := by
        rw [← smul_eq_mul, ← sum_const]
        exact sum_lt_sum_of_nonempty hMne fun m hm => hno m hm
      have s2 : U.card * n ≤ ∑ o ∈ U, 5 * (M.filter fun m => ρ o m).card := by
        rw [← smul_eq_mul, ← sum_const]
        exact sum_le_sum hd
      rw [← mul_sum, hdc, mul_sum] at s1
      have s3 : M.card * U.card ≤ n * U.card := Nat.mul_le_mul_right _ hMc
      rw [Nat.mul_comm n] at s3
      omega
    obtain ⟨m, hm, hcov⟩ := hex
    have hmF : m ∉ F' := (mem_filter.1 hm).2
    have hmh : ∀ j < g, h j ≠ m := fun j hj e => hmF (mem_union_right _ (mem_image.2 ⟨j, mem_range.2 hj, e⟩))
    obtain ⟨h', eh⟩ : ∃ h' : ℕ → Fin n, h' = Function.update h g m := ⟨_, rfl⟩
    have up : ∀ j < g, h' j = h j := fun j hj => by rw [eh]; exact Function.update_of_ne (by omega) _ _
    have hs : h' g = m := by rw [eh]; exact Function.update_self _ _ _
    refine ⟨h', fun j hj => ?_, fun i hi j hj e => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [up j hj]; exact f1 j hj
      · rw [hs]; exact fun hh => hmF (mem_union_left _ hh)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [up i hi, up j hj] at e; exact f2 i hi j hj e
      · rw [up i hi, hs] at e; exact absurd e (hmh i hi)
      · rw [up j hj, hs] at e; exact absurd e.symm (hmh j hj)
      · rfl
    · have hsub : (KK ρ O h' (g + 1)) ⊆ U \ (U.filter fun o => ρ o m) := by
        intro o ho
        obtain ⟨ho1, ho2⟩ := mem_filter.1 ho
        refine mem_sdiff.2 ⟨mem_filter.2 ⟨ho1, fun j hj => by have hj' := mem_range.1 hj; have := ho2 j (mem_range.2 (by omega)); rwa [up j hj'] at this⟩, fun hh => ?_⟩
        have := ho2 g (mem_range.2 (by omega))
        rw [hs] at this
        exact this (mem_filter.1 hh).2
      have hc := card_le_card hsub
      rw [card_sdiff_of_subset (filter_subset _ _)] at hc
      have hle : (U.filter fun o => ρ o m).card ≤ U.card := card_le_card (filter_subset _ _)
      have e1 : 5 * (KK ρ O h' (g + 1)).card ≤ 4 * U.card := by omega
      calc 5 ^ (g + 1) * (KK ρ O h' (g + 1)).card
          = 5 ^ g * (5 * (KK ρ O h' (g + 1)).card) := by ring
        _ ≤ 5 ^ g * (4 * U.card) := Nat.mul_le_mul_left _ e1
        _ = 4 * (5 ^ g * U.card) := by ring
        _ ≤ 4 * (4 ^ g * O.card) := Nat.mul_le_mul_left _ f3
        _ = 4 ^ (g + 1) * O.card := by ring

theorem groups {n : ℕ} (ρ : Fin n → Fin n → Prop) [DecidableRel ρ] (O F : Finset (Fin n)) (hO : ∀ o ∈ O, n ≤ 4 * (univ.filter fun m => ρ o m).card) :
    0 < n → ∀ L, 20 * (F.card + 16 * L) ≤ n → ∃ h : ℕ → ℕ → Fin n, (∀ l < L, ∀ j < 16, h l j ∉ F) ∧
      (∀ l < L, ∀ j < 16, ∀ l' < L, ∀ j' < 16, h l j = h l' j' → l = l' ∧ j = j') ∧
      ∀ l < L, 32 * (O.filter fun o => ∀ j ∈ range (16), ¬ ρ o (h l j)).card ≤ O.card := by
  intro hn0 L
  induction L with
  | zero =>
    intro hF
    exact ⟨fun _ _ => ⟨0, hn0⟩, fun l hl => by omega, fun l hl => by omega, fun l hl => by omega⟩
  | succ L ih =>
    intro hF
    obtain ⟨h, a1, a2, a3⟩ := ih (by omega)
    let F' : Finset (Fin n) := F ∪ (range L ×ˢ range 16).image fun z => h z.1 z.2
    have hF' : F'.card ≤ F.card + 16 * L := (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (by simp [Nat.mul_comm])) _)
    obtain ⟨g, b1, b2, b3⟩ := group ρ O F' hO (by omega) 16 le_rfl
    have out : ∀ l < L, ∀ j < 16, ∀ j' < 16, h l j ≠ g j' := fun l hl j hj j' hj' e =>
      b1 j' hj' (mem_union_right _ (mem_image.2 ⟨(l, j), mem_product.2 ⟨mem_range.2 hl, mem_range.2 hj⟩, e⟩))
    have up : ∀ l < L, Function.update h L g l = h l := fun l hl => Function.update_of_ne (by omega) _ _
    refine ⟨Function.update h L g, fun l hl j hj => ?_, fun l hl j hj l' hl' j' hj' e => ?_, fun l hl => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
      · rw [up l hl]; exact a1 l hl j hj
      · rw [Function.update_self]; exact fun hh => b1 j hj (mem_union_left _ hh)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hl' with hl' | rfl
      · rw [up l hl, up l' hl'] at e; exact a2 l hl j hj l' hl' j' hj' e
      · rw [up l hl, Function.update_self] at e; exact absurd e (out l hl j hj j' hj')
      · rw [up l' hl', Function.update_self] at e; exact absurd e.symm (out l' hl' j' hj' j hj)
      · rw [Function.update_self] at e; exact ⟨rfl, b2 j hj j' hj' e⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
      · rw [up l hl]; exact a3 l hl
      · rw [Function.update_self]
        have e1 : (32 : ℕ) * 4 ^ 16 ≤ 5 ^ 16 := by norm_num
        have := Nat.mul_le_mul_right ((O.filter fun o => ∀ j ∈ range (16), ¬ ρ o (g j)).card) e1
        have p4 : 0 < 4 ^ 16 := by norm_num
        refine Nat.le_of_mul_le_mul_left ?_ p4
        calc 4 ^ 16 * (32 * (O.filter fun o => ∀ j ∈ range (16), ¬ ρ o (g j)).card) = 32 * 4 ^ 16 * (O.filter fun o => ∀ j ∈ range (16), ¬ ρ o (g j)).card := by ring
          _ ≤ _ := this
          _ ≤ 4 ^ 16 * O.card := b3

theorem family {n r : ℕ} (hr : 2 ≤ r) (hn : 4096 * r + 3 ≤ n) (ρ : Fin n → Fin n → Prop) [DecidableRel ρ] (F : Finset (Fin n)) (hF : F.card ≤ 96 * r + 3)
    (hρ : n * (n - 1) ≤ 3 * (univ.filter fun z : Fin n × Fin n => ρ z.1 z.2).card) :
    ∃ (h : ℕ → ℕ → Fin n) (P : Finset (Fin n)), (∀ l < 2 * r, ∀ j < 16, h l j ∉ F) ∧
      (∀ l < 2 * r, ∀ j < 16, ∀ l' < 2 * r, ∀ j' < 16, h l j = h l' j' → l = l' ∧ j = j') ∧
      140 * r ≤ P.card ∧ ∀ o ∈ P, 2 * ((range (2 * r)).filter fun l => ∀ j ∈ range (16), ¬ ρ o (h l j)).card ≤ r := by
  classical
  let O := univ.filter fun o : Fin n => n ≤ 4 * (univ.filter fun m => ρ o m).card
  have hOc : n ≤ 9 * O.card + 4 := by
    have h1 : (univ.filter fun z : Fin n × Fin n => ρ z.1 z.2).card = ∑ o : Fin n, (univ.filter fun m => ρ o m).card := by
      rw [card_filter, Fintype.sum_prod_type]
      exact sum_congr rfl fun o _ => (card_filter _ _).symm
    have h2 : ∑ o : Fin n, 4 * (univ.filter fun m => ρ o m).card ≤ ∑ o : Fin n, (n + if o ∈ O then 3 * n else 0) := by
      refine sum_le_sum fun o _ => ?_
      have hc : (univ.filter fun m => ρ o m).card ≤ n := (card_le_univ _).trans (by simp)
      split_ifs with ho
      · omega
      · have : ¬ n ≤ 4 * (univ.filter fun m => ρ o m).card := fun hh => ho (mem_filter.2 ⟨mem_univ _, hh⟩)
        omega
    rw [← mul_sum, ← h1, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_ite_mem, univ_inter, sum_const, smul_eq_mul] at h2
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hρ
    have h3 : (n' + 1) * (4 * n') ≤ (n' + 1) * (3 * (n' + 1) + 9 * O.card) := by nlinarith
    have := Nat.le_of_mul_le_mul_left h3 (by omega)
    omega
  obtain ⟨h, a1, a2, a3⟩ := groups ρ O F (fun o ho => (mem_filter.1 ho).2) (by omega) (2 * r) (by omega)
  let miss : Fin n → ℕ := fun o => ((range (2 * r)).filter fun l => ∀ j ∈ range (16), ¬ ρ o (h l j)).card
  let P := O.filter fun o => 2 * miss o ≤ r
  refine ⟨h, P, a1, a2, ?_, fun o ho => (mem_filter.1 ho).2⟩
  have s1 : ∑ o ∈ O, miss o = ∑ l ∈ range (2 * r), (O.filter fun o => ∀ j ∈ range (16), ¬ ρ o (h l j)).card := by
    simp only [miss, card_filter]
    exact sum_comm
  have s2 : 32 * ∑ o ∈ O, miss o ≤ 2 * r * O.card := by
    rw [s1, mul_sum]
    refine (sum_le_card_nsmul _ _ _ fun l hl => a3 l (mem_range.1 hl)).trans (by simp)
  let Bd := O.filter fun o => ¬ 2 * miss o ≤ r
  have s3 : Bd.card * r ≤ 2 * ∑ o ∈ O, miss o := by
    rw [mul_sum, ← smul_eq_mul, ← sum_const]
    refine (sum_le_sum fun o ho => ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
    have := (mem_filter.1 ho).2
    omega
  have s4 : P.card + Bd.card = O.card := card_filter_add_card_filter_not _
  have s5 : 8 * Bd.card ≤ O.card := by
    have : r * (8 * Bd.card) ≤ r * O.card := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  omega

end PEqualNP.Outside.L_lib_3206

namespace PEqualNP.Outside.L_lib_3206
open Finset

theorem hall' {ι α : Type} [Fintype ι] [DecidableEq α] (t : ι → Finset α) (h : ∀ i, Fintype.card ι ≤ (t i).card) : ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ t i := by
  refine (all_card_le_biUnion_card_iff_exists_injective t).1 fun s => ?_
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  · exact (card_le_univ s).trans ((h i).trans (card_le_card (subset_biUnion_of_mem t hi)))

theorem four {n r : ℕ} (hr : 2 ≤ r) (hn : 4096 * r + 3 ≤ n) (ρ : ℕ → Fin n → Fin n → Prop) [∀ c, DecidableRel (ρ c)] (F : Finset (Fin n)) (hF : F.card ≤ 3)
    (hρ : ∀ c, n * (n - 1) ≤ 3 * (univ.filter fun z : Fin n × Fin n => ρ c z.1 z.2).card) :
    ∀ k ≤ 4, ∃ (h : ℕ → ℕ → ℕ → Fin n) (P : ℕ → Finset (Fin n)), (∀ c < k, ∀ l < 2 * r, ∀ j < 16, h c l j ∉ F) ∧
      (∀ c < k, ∀ l < 2 * r, ∀ j < 16, ∀ c' < k, ∀ l' < 2 * r, ∀ j' < 16, h c l j = h c' l' j' → c = c' ∧ l = l' ∧ j = j') ∧
      ∀ c < k, 140 * r ≤ (P c).card ∧ ∀ o ∈ P c, 2 * ((range (2 * r)).filter fun l => ∀ j ∈ range 16, ¬ ρ c o (h c l j)).card ≤ r := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun _ _ _ => ⟨0, by omega⟩, fun _ => ∅, fun c hc => by omega, fun c hc => by omega, fun c hc => by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨h, P, a1, a2, a3⟩ := ih (by omega)
    let F' : Finset (Fin n) := F ∪ (range k ×ˢ range (2 * r) ×ˢ range 16).image fun z => h z.1 z.2.1 z.2.2
    have hF' : F'.card ≤ 96 * r + 3 := by
      refine (card_union_le _ _).trans ?_
      have : ((range k ×ˢ range (2 * r) ×ˢ range 16).image fun z => h z.1 z.2.1 z.2.2).card ≤ k * (2 * r * 16) := card_image_le.trans (by simp)
      have hk3 : k ≤ 3 := by omega
      have := Nat.mul_le_mul_right (2 * r * 16) hk3
      omega
    obtain ⟨g, Pg, b1, b2, b3, b4⟩ := family hr hn (ρ k) F' hF' (hρ k)
    have out : ∀ c < k, ∀ l < 2 * r, ∀ j < 16, ∀ l' < 2 * r, ∀ j' < 16, h c l j ≠ g l' j' := fun c hc l hl j hj l' hl' j' hj' e =>
      b1 l' hl' j' hj' (mem_union_right _ (mem_image.2 ⟨(c, l, j), by simp [hc, hl, hj], e⟩))
    have up : ∀ c < k, Function.update h k g c = h c := fun c hc => Function.update_of_ne (by omega) _ _
    have upP : ∀ c < k, Function.update P k Pg c = P c := fun c hc => Function.update_of_ne (by omega) _ _
    refine ⟨Function.update h k g, Function.update P k Pg, fun c hc l hl j hj => ?_, fun c hc l hl j hj c' hc' l' hl' j' hj' e => ?_, fun c hc => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
      · rw [up c hc]; exact a1 c hc l hl j hj
      · rw [Function.update_self]; exact fun hh => b1 l hl j hj (mem_union_left _ hh)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with hc' | rfl
      · rw [up c hc, up c' hc'] at e; exact a2 c hc l hl j hj c' hc' l' hl' j' hj' e
      · rw [up c hc, Function.update_self] at e; exact absurd e (out c hc l hl j hj l' hl' j' hj')
      · rw [up c' hc', Function.update_self] at e; exact absurd e.symm (out c' hc' l' hl' j' hj' l hl j hj)
      · rw [Function.update_self] at e; exact ⟨rfl, b2 l hl j hj l' hl' j' hj' e⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
      · rw [up c hc, upP c hc]; exact a3 c hc
      · rw [Function.update_self, Function.update_self]; exact ⟨b3, b4⟩

abbrev Nd (r : ℕ) := (Fin r × Bool × Bool) ⊕ (Bool × Bool × Fin (2 * r) × Fin 16) ⊕ Fin 3

def cd (a io : Bool) : ℕ := (if a then 2 else 0) + (if io then 1 else 0)
theorem cd_lt (a io : Bool) : cd a io < 4 := by cases a <;> cases io <;> decide
theorem cd_inj {a io a' io' : Bool} (h : cd a io = cd a' io') : a = a' ∧ io = io' := by
  revert h; cases a <;> cases io <;> cases a' <;> cases io' <;> decide

def rel {n : ℕ} (QA QB : Fin n → Fin n → Prop) (c : ℕ) (o m : Fin n) : Prop :=
  if c = 0 then QA o m else if c = 1 then QA m o else if c = 2 then QB o m else QB m o

def Q' {n : ℕ} (QA QB : Fin n → Fin n → Prop) (a : Bool) : Fin n → Fin n → Prop := if a then QB else QA

theorem place {n r : ℕ} (hr : 2 ≤ r) (hn : 4096 * r + 3 ≤ n) (QA QB : Fin n → Fin n → Prop)
    (hA : n * (n - 1) ≤ 3 * (@Finset.filter (Fin n × Fin n) (fun z => QA z.1 z.2) (Classical.decPred _) univ).card)
    (hB : n * (n - 1) ≤ 3 * (@Finset.filter (Fin n × Fin n) (fun z => QB z.1 z.2) (Classical.decPred _) univ).card)
    (s t u : Fin n) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    ∃ ψ : Nd r → Fin n, Function.Injective ψ ∧ ψ (.inr (.inr 0)) = s ∧ ψ (.inr (.inr 1)) = t ∧ ψ (.inr (.inr 2)) = u ∧
      (∀ a i i', ∃ T : Finset (Fin (2 * r)), r ≤ T.card ∧ ∀ l ∈ T, (∃ j, Q' QA QB a (ψ (.inl (i, a, false))) (ψ (.inr (.inl (a, false, l, j))))) ∧
        ∃ j, Q' QA QB a (ψ (.inr (.inl (a, true, l, j)))) (ψ (.inl (i', a, true)))) := by
  classical
  have hsw : ∀ q : Fin n → Fin n → Prop, n * (n - 1) ≤ 3 * (@Finset.filter (Fin n × Fin n) (fun z => q z.1 z.2) (Classical.decPred _) univ).card →
      n * (n - 1) ≤ 3 * (univ.filter fun z : Fin n × Fin n => q z.1 z.2).card ∧ n * (n - 1) ≤ 3 * (univ.filter fun z : Fin n × Fin n => q z.2 z.1).card := by
    intro q hq
    have e1 : (@Finset.filter (Fin n × Fin n) (fun z => q z.1 z.2) (Classical.decPred _) univ).card = (univ.filter fun z : Fin n × Fin n => q z.1 z.2).card := by
      congr 1
    have e2 : (univ.filter fun z : Fin n × Fin n => q z.1 z.2).card = (univ.filter fun z : Fin n × Fin n => q z.2 z.1).card := by
      refine card_bij (fun z _ => (z.2, z.1)) ?_ ?_ ?_
      · intro z hz; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2⟩
      · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
        simp only [Prod.mk.injEq] at h
        rw [h.1, h.2]
      · intro z hz; exact ⟨(z.2, z.1), mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2⟩, rfl⟩
    rw [e1] at hq
    exact ⟨hq, e2 ▸ hq⟩
  have hρ : ∀ c, n * (n - 1) ≤ 3 * (univ.filter fun z : Fin n × Fin n => rel QA QB c z.1 z.2).card := by
    intro c
    unfold rel
    by_cases c0 : c = 0
    · simp only [c0, if_true]; exact (hsw QA hA).1
    · by_cases c1 : c = 1
      · subst c1; simp only [c0, if_true, if_false]; exact (hsw QA hA).2
      · by_cases c2 : c = 2
        · subst c2; simp only [c0, c1, if_true, if_false]; exact (hsw QB hB).1
        · simp only [c0, c1, c2, if_false]; exact (hsw QB hB).2
  obtain ⟨h, P, a1, a2, a3⟩ := four hr hn (rel QA QB) {s, t, u} (card_le_three) hρ 4 le_rfl
  let Us : Finset (Fin n) := {s, t, u} ∪ (range 4 ×ˢ range (2 * r) ×ˢ range 16).image fun z => h z.1 z.2.1 z.2.2
  have hUs : Us.card ≤ 128 * r + 3 := by
    refine (card_union_le _ _).trans ?_
    have e1 : ((range 4 ×ˢ range (2 * r) ×ˢ range 16).image fun z => h z.1 z.2.1 z.2.2).card ≤ 4 * (2 * r * 16) := card_image_le.trans (by simp)
    have e2 : ({s, t, u} : Finset (Fin n)).card ≤ 3 := card_le_three
    omega
  obtain ⟨p, p1, p2⟩ := hall' (fun z : Fin r × Bool × Bool => P (cd z.2.1 z.2.2) \ Us) (fun z => by
    have h1 := (a3 _ (cd_lt z.2.1 z.2.2)).1
    have h2 := le_card_sdiff Us (P (cd z.2.1 z.2.2))
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega)
  let st : Fin 3 → Fin n := ![s, t, u]
  let ψ : Nd r → Fin n := Sum.elim p (Sum.elim (fun z => h (cd z.1 z.2.1) z.2.2.1.val z.2.2.2.val) st)
  have stU : ∀ q, st q ∈ ({s, t, u} : Finset (Fin n)) := by intro q; fin_cases q <;> simp [st]
  have hU : ∀ z : Bool × Bool × Fin (2 * r) × Fin 16, h (cd z.1 z.2.1) z.2.2.1.val z.2.2.2.val ∈ Us := fun z =>
    mem_union_right _ (mem_image.2 ⟨(cd z.1 z.2.1, z.2.2.1.val, z.2.2.2.val), by simp [cd_lt], rfl⟩)
  have pU : ∀ z, p z ∉ Us := fun z => (mem_sdiff.1 (p2 z)).2
  have hst' : ∀ z : Bool × Bool × Fin (2 * r) × Fin 16, h (cd z.1 z.2.1) z.2.2.1.val z.2.2.2.val ∉ ({s, t, u} : Finset (Fin n)) := fun z =>
    a1 _ (cd_lt _ _) _ z.2.2.1.isLt _ z.2.2.2.isLt
  refine ⟨ψ, ?_, rfl, rfl, rfl, ?_⟩
  · rintro (z | z | z) (z' | z' | z') e
    · exact congrArg _ (p1 e)
    · exact absurd (show p z ∈ Us by rw [show p z = _ from e]; exact hU z') (pU z)
    · exact absurd (show p z ∈ Us by rw [show p z = st z' from e]; exact mem_union_left _ (stU z')) (pU z)
    · exact absurd (show p z' ∈ Us by rw [← show _ = p z' from e]; exact hU z) (pU z')
    · obtain ⟨b1, b2, b3⟩ := a2 _ (cd_lt _ _) _ z.2.2.1.isLt _ z.2.2.2.isLt _ (cd_lt _ _) _ z'.2.2.1.isLt _ z'.2.2.2.isLt e
      obtain ⟨b4, b5⟩ := cd_inj b1
      obtain ⟨x1, x2, x3, x4⟩ := z
      obtain ⟨y1, y2, y3, y4⟩ := z'
      dsimp only at b2 b3 b4 b5
      rw [b4, b5, Fin.ext b2, Fin.ext b3]
    · exact absurd (by have e' : h (cd z.1 z.2.1) z.2.2.1.val z.2.2.2.val = st z' := e; rw [e']; exact stU z') (hst' z)
    · exact absurd (show p z' ∈ Us by rw [← show st z = p z' from e]; exact mem_union_left _ (stU z)) (pU z')
    · exact absurd (by have e' : st z = h (cd z'.1 z'.2.1) z'.2.2.1.val z'.2.2.2.val := e; rw [← e']; exact stU z) (hst' z')
    · have : z = z' := by
        have e' : st z = st z' := e
        revert e'
        fin_cases z <;> fin_cases z' <;> simp [st, hst, hsu, htu, hst.symm, hsu.symm, htu.symm]
      rw [this]
  · intro a i i'
    let B1 := (range (2 * r)).filter fun l => ∀ j ∈ range 16, ¬ rel QA QB (cd a false) (p (i, a, false)) (h (cd a false) l j)
    let B2 := (range (2 * r)).filter fun l => ∀ j ∈ range 16, ¬ rel QA QB (cd a true) (p (i', a, true)) (h (cd a true) l j)
    have b1 : 2 * B1.card ≤ r := (a3 _ (cd_lt a false)).2 _ (mem_sdiff.1 (p2 (i, a, false))).1
    have b2 : 2 * B2.card ≤ r := (a3 _ (cd_lt a true)).2 _ (mem_sdiff.1 (p2 (i', a, true))).1
    refine ⟨univ.filter fun l : Fin (2 * r) => l.val ∉ B1 ∪ B2, ?_, fun l hl => ?_⟩
    · have e1 : (univ.filter fun l : Fin (2 * r) => l.val ∉ B1 ∪ B2).card = (range (2 * r) \ (B1 ∪ B2)).card := by
        rw [← card_image_of_injective _ Fin.val_injective]
        congr 1
        ext x
        simp only [mem_image, mem_filter, mem_univ, true_and, mem_sdiff, mem_range]
        constructor
        · rintro ⟨l, hl, rfl⟩; exact ⟨l.isLt, hl⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨x, h1⟩, h2, rfl⟩
      have e2 := le_card_sdiff (B1 ∪ B2) (range (2 * r))
      have e3 := card_union_le B1 B2
      rw [card_range] at e2
      omega
    · have hl' := (mem_filter.1 hl).2
      rw [mem_union, not_or] at hl'
      obtain ⟨n1, n2⟩ := hl'
      have c1 : ∃ j < 16, rel QA QB (cd a false) (p (i, a, false)) (h (cd a false) l.val j) := by
        by_contra hno
        push Not at hno
        exact n1 (mem_filter.2 ⟨mem_range.2 l.isLt, fun j hj => hno j (mem_range.1 hj)⟩)
      have c2 : ∃ j < 16, rel QA QB (cd a true) (p (i', a, true)) (h (cd a true) l.val j) := by
        by_contra hno
        push Not at hno
        exact n2 (mem_filter.2 ⟨mem_range.2 l.isLt, fun j hj => hno j (mem_range.1 hj)⟩)
      obtain ⟨j, hj, q1⟩ := c1
      obtain ⟨j', hj', q2⟩ := c2
      refine ⟨⟨⟨j, hj⟩, ?_⟩, ⟨⟨j', hj'⟩, ?_⟩⟩
      · cases a
        · have q3 : QA (p (i, false, false)) (h 0 l.val j) := by simpa [rel, cd] using q1
          exact q3
        · have q3 : QB (p (i, true, false)) (h 2 l.val j) := by simpa [rel, cd] using q1
          exact q3
      · cases a
        · have q3 : QA (h 1 l.val j') (p (i', false, true)) := by simpa [rel, cd] using q2
          exact q3
        · have q3 : QB (h 3 l.val j') (p (i', true, true)) := by simpa [rel, cd] using q2
          exact q3

end PEqualNP.Outside.L_lib_3206

namespace PEqualNP.Outside.L_lib_3206
open Finset

section Wire
variable (k : ℕ)

structure WD (r : ℕ) where
  sel : Fin r → Fin (2 * r)
  ent : Fin r → Fin 16
  ext : Fin r → Fin 16
  sg : Fin r → Fin r

abbrev core {r : ℕ} (i : Fin r) (a io : Bool) : Nd r := .inl (i, a, io)
abbrev xb {r : ℕ} (a io : Bool) (l : Fin (2 * r)) (j : Fin 16) : Nd r := .inr (.inl (a, io, l, j))
abbrev tm {r : ℕ} (q : Fin 3) : Nd r := .inr (.inr q)

abbrev Ix (r : ℕ) := (Fin r × Bool × Bool) ⊕ (Bool × Bool × Fin (2 * r) × Fin 16) ⊕ Fin 3 ⊕ (Bool × Fin r × Bool)

def nxt {r : ℕ} (a io : Bool) (l : Fin (2 * r)) (j : Fin 16) : Nd r :=
  if h : j.val < 15 then xb a io l ⟨j.val + 1, by omega⟩ else if io then xb a io l j else xb a true l 0

def arc (w : Bool → WD (k + 2)) : Ix (k + 2) → Nd (k + 2) × Nd (k + 2)
  | .inl (i, a, io) => (core i a io, core i (xor a io) (!io))
  | .inr (.inl (a, io, l, j)) => (xb a io l j, nxt a io l j)
  | .inr (.inr (.inl q)) => if q = 0 then (tm 0, core 0 false false) else if q = 1 then (core 1 false false, tm 1) else (tm 1, tm 2)
  | .inr (.inr (.inr (a, i, io))) => if io then (xb a true ((w a).sel i) ((w a).ext i), core ((w a).sg i) a true) else (core i a false, xb a false ((w a).sel i) ((w a).ent i))

def Ar (w : Bool → WD (k + 2)) (p q : Nd (k + 2)) : Prop := ∃ z, arc k w z = (p, q)

variable {k}
variable (w : Bool → WD (k + 2)) (hsel : ∀ a, Function.Injective (w a).sel) (hsg : ∀ a, Function.Injective (w a).sg)

include hsel in
theorem outb (p : Nd (k + 2)) : ∃ s : Finset (Nd (k + 2)), s.card ≤ 6 ∧ ∀ q, Ar k w p q → q ∈ s := by
  classical
  rcases p with ⟨i, a, io⟩ | ⟨a, io, l, j⟩ | q0
  · refine ⟨{core i (xor a io) (!io), tm 1, xb a false ((w a).sel i) ((w a).ent i)}, card_le_three.trans (by norm_num), ?_⟩
    rintro q ⟨z | z | z | ⟨b, i', io'⟩, hz⟩
    · simp only [arc, Prod.mk.injEq, Sum.inl.injEq] at hz
      obtain ⟨h1, rfl⟩ := hz
      obtain ⟨z1, z2, z3⟩ := z
      simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl, rfl⟩ := h1
      simp
    · simp [arc] at hz
    · simp only [arc] at hz
      split_ifs at hz <;> simp_all
    · cases io' <;> simp [arc] at hz
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hz
      simp
  · refine ⟨insert (nxt a io l j) ((univ.filter fun i => (w a).sel i = l).image fun i => core ((w a).sg i) a true), ?_, ?_⟩
    · refine (card_insert_le _ _).trans ?_
      have : (univ.filter fun i => (w a).sel i = l).card ≤ 1 := card_le_one.2 fun x hx y hy => hsel a ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
      have := (card_image_le (s := univ.filter fun i => (w a).sel i = l) (f := fun i => (core ((w a).sg i) a true : Nd (k + 2)))).trans this
      omega
    · rintro q ⟨z | ⟨a', io', l', j'⟩ | z | ⟨b, i', io'⟩, hz⟩
      · simp [arc] at hz
      · simp only [arc, Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at hz
        obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := hz
        exact mem_insert_self _ _
      · simp only [arc] at hz
        split_ifs at hz <;> simp_all
      · cases io' <;> simp [arc] at hz
        obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := hz
        exact mem_insert_of_mem (mem_image.2 ⟨i', mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩)
  · refine ⟨{core 0 false false, tm 2}, card_le_two.trans (by norm_num), ?_⟩
    rintro q ⟨z | z | z | ⟨b, i', io'⟩, hz⟩
    · simp [arc] at hz
    · simp [arc] at hz
    · simp only [arc] at hz
      split_ifs at hz <;> simp_all
    · cases io' <;> simp [arc] at hz

include hsel hsg in
theorem inb (q : Nd (k + 2)) : ∃ s : Finset (Nd (k + 2)), s.card ≤ 6 ∧ ∀ p, Ar k w p q → p ∈ s := by
  classical
  rcases q with ⟨i, a, io⟩ | ⟨a, io, l, j⟩ | q0
  · refine ⟨insert (tm 0) (insert (core i (xor a (!io)) (!io)) ((univ.filter fun i' => (w a).sg i' = i).image fun i' => xb a true ((w a).sel i') ((w a).ext i'))), ?_, ?_⟩
    · refine (card_insert_le _ _).trans ?_
      have h1 := card_insert_le (core i (xor a (!io)) (!io) : Nd (k + 2)) ((univ.filter fun i' => (w a).sg i' = i).image fun i' => xb a true ((w a).sel i') ((w a).ext i'))
      have : (univ.filter fun i' => (w a).sg i' = i).card ≤ 1 := card_le_one.2 fun x hx y hy => hsg a ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
      have := (card_image_le (s := univ.filter fun i' => (w a).sg i' = i) (f := fun i' => (xb a true ((w a).sel i') ((w a).ext i') : Nd (k + 2)))).trans this
      omega
    · rintro p ⟨z | z | z | ⟨b, i', io'⟩, hz⟩
      · obtain ⟨z1, z2, z3⟩ := z
        simp only [arc, Prod.mk.injEq, Sum.inl.injEq] at hz
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hz
        refine mem_insert_of_mem (mem_insert.2 (Or.inl ?_))
        cases z2 <;> cases z3 <;> rfl
      · exfalso
        obtain ⟨a', io', l', j'⟩ := z
        simp only [arc, nxt, Prod.mk.injEq] at hz
        have := hz.2
        split_ifs at this
      · simp only [arc] at hz
        split_ifs at hz <;> simp_all
      · cases io' <;> simp [arc] at hz
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hz
        exact mem_insert_of_mem (mem_insert_of_mem (mem_image.2 ⟨i', mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩))
  · refine ⟨insert (xb a io l ⟨j.val - 1, by omega⟩) (insert (xb a false l 15) (insert (xb a io l j) ((univ.filter fun i => (w a).sel i = l).image fun i => core i a false))), ?_, ?_⟩
    · have : (univ.filter fun i => (w a).sel i = l).card ≤ 1 := card_le_one.2 fun x hx y hy => hsel a ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
      have h0 := (card_image_le (s := univ.filter fun i => (w a).sel i = l) (f := fun i => (core i a false : Nd (k + 2)))).trans this
      refine (card_insert_le _ _).trans (le_trans (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)) 1) ?_)
      omega
    · rintro p ⟨z | ⟨a', io', l', j'⟩ | z | ⟨b, i', io'⟩, hz⟩
      · simp [arc] at hz
      · simp only [arc, nxt, Prod.mk.injEq] at hz
        obtain ⟨rfl, h2⟩ := hz
        split_ifs at h2 with c1 c2
        · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
          exact mem_insert_self _ _
        · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
          exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
        · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
          have hj : j' = 15 := Fin.ext (by have := j'.isLt; change j'.val = 15; omega)
          have hio : io' = false := by simpa using c2
          rw [hj, hio]
          exact mem_insert_of_mem (mem_insert_self _ _)
      · simp only [arc] at hz
        split_ifs at hz <;> simp_all
      · cases io' <;> simp [arc] at hz
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hz
        exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_image.2 ⟨i', mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩)))
  · refine ⟨{core 1 false false, tm 1}, card_le_two.trans (by norm_num), ?_⟩
    rintro p ⟨z | z | z | ⟨b, i', io'⟩, hz⟩
    · simp [arc] at hz
    · exfalso
      obtain ⟨a', io', l', j'⟩ := z
      simp only [arc, nxt, Prod.mk.injEq] at hz
      have := hz.2
      split_ifs at this <;> simp at this
    · simp only [arc] at hz
      split_ifs at hz <;> simp_all
    · cases io' <;> simp [arc] at hz

variable (R : Bool → Finset (Fin (k + 2) × Fin (k + 2))) (hR : ∀ a i, (i, (w a).sg i) ∈ R a)
  (hR' : ∀ a i j, (i, j) ∈ R a → Relation.ReflTransGen (fun x y => y = (w a).sg x) i j)

abbrev Rch (p q : Nd (k + 2)) : Prop := Relation.ReflTransGen (Ar k w) p q

def Zt : Nd (k + 2) → Prop
  | .inl (i, _, _) => cn (R false) (R true) 0 i
  | .inr (.inl (a, _, l, _)) => ∃ i, (w a).sel i = l ∧ cn (R false) (R true) 0 i
  | .inr (.inr q) => q = 0 ∨ cn (R false) (R true) 0 1

include hsel hR in
theorem reach_only (p : Nd (k + 2)) (h : Rch w (tm 0) p) : Zt w R p := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hs ih =>
    obtain ⟨z, hz⟩ := hs
    rcases z with ⟨i, a, io⟩ | ⟨a, io, l, j⟩ | q | ⟨a, i, io⟩
    · simp only [arc, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      exact ih
    · simp only [arc, nxt, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      split_ifs <;> exact ih
    · simp only [arc] at hz
      split_ifs at hz
      · simp only [Prod.mk.injEq] at hz
        obtain ⟨rfl, rfl⟩ := hz
        exact Relation.ReflTransGen.refl
      · simp only [Prod.mk.injEq] at hz
        obtain ⟨rfl, rfl⟩ := hz
        exact Or.inr ih
      · simp only [Prod.mk.injEq] at hz
        obtain ⟨rfl, rfl⟩ := hz
        rcases ih with h | h
        · exact absurd h (by decide)
        · exact Or.inr h
    · cases io
      · simp only [arc, Prod.mk.injEq, Bool.false_eq_true, if_false] at hz
        obtain ⟨rfl, rfl⟩ := hz
        exact ⟨i, rfl, ih⟩
      · simp only [arc, Prod.mk.injEq, if_true] at hz
        obtain ⟨rfl, rfl⟩ := hz
        obtain ⟨i', e, hc⟩ := ih
        rw [hsel a e] at hc
        refine Relation.ReflTransGen.tail hc ?_
        cases a
        · exact Or.inl (hR false i)
        · exact Or.inr (hR true i)

theorem core_all (i : Fin (k + 2)) (a io a' io' : Bool) : Rch w (core i a io) (core i a' io') := by
  have st : ∀ a io, Rch w (core i a io) (core i (xor a io) (!io)) := fun a io => Relation.ReflTransGen.single ⟨.inl (i, a, io), rfl⟩
  have e1 := st false false
  have e2 := st false true
  have e3 := st true false
  have e4 := st true true
  have z0 : ∀ a io, Rch w (core i false false) (core i a io) := by
    intro a io
    cases a <;> cases io
    · exact Relation.ReflTransGen.refl
    · exact e1
    · exact e1.trans e2
    · exact (e1.trans e2).trans e3
  have z1 : ∀ a io, Rch w (core i a io) (core i false false) := by
    intro a io
    cases a <;> cases io
    · exact Relation.ReflTransGen.refl
    · exact (e2.trans e3).trans e4
    · exact e3.trans e4
    · exact e4
  exact (z1 a io).trans (z0 a' io')

theorem xb_all (a : Bool) (l : Fin (2 * (k + 2))) (j j' : Fin 16) : Rch w (xb a false l j) (xb a true l j') := by
  have step : ∀ io (j : ℕ) (hj : j < 15), Rch w (xb a io l ⟨j, by omega⟩) (xb a io l ⟨j + 1, by omega⟩) := fun io j hj =>
    Relation.ReflTransGen.single ⟨.inr (.inl (a, io, l, ⟨j, by omega⟩)), by simp [arc, nxt, hj]⟩
  have up : ∀ io (m j : ℕ) (hj : j + m < 16), Rch w (xb a io l ⟨j, by omega⟩) (xb a io l ⟨j + m, hj⟩) := by
    intro io m
    induction m with
    | zero => intro j hj; exact Relation.ReflTransGen.refl
    | succ m ih => intro j hj; exact (ih j (by omega)).trans (step io (j + m) (by omega))
  have x1 := up false (15 - j.val) j.val (by omega)
  have x2 : Rch w (xb a false l 15) (xb a true l 0) := Relation.ReflTransGen.single ⟨.inr (.inl (a, false, l, 15)), by simp [arc, nxt]⟩
  have x3 := up true j'.val 0 (by omega)
  have e1 : (⟨j.val + (15 - j.val), by omega⟩ : Fin 16) = 15 := Fin.ext (by change _ = 15; simp; omega)
  have e3 : (⟨0 + j'.val, by omega⟩ : Fin 16) = j' := Fin.ext (by simp)
  rw [e1] at x1
  rw [e3] at x3
  exact (x1.trans x2).trans x3

theorem sg_step (a : Bool) (i : Fin (k + 2)) : Rch w (core i false false) (core ((w a).sg i) false false) := by
  have h1 : Rch w (core i a false) (xb a false ((w a).sel i) ((w a).ent i)) := Relation.ReflTransGen.single ⟨.inr (.inr (.inr (a, i, false))), rfl⟩
  have h2 : Rch w (xb a true ((w a).sel i) ((w a).ext i)) (core ((w a).sg i) a true) := Relation.ReflTransGen.single ⟨.inr (.inr (.inr (a, i, true))), rfl⟩
  exact (((core_all w i _ _ _ _).trans h1).trans (xb_all w a _ _ _)).trans (h2.trans (core_all w _ _ _ _ _))

include hR' in
theorem reach_all (j : Fin (k + 2)) (h : cn (R false) (R true) 0 j) : Rch w (tm 0) (core j false false) := by
  have mv : ∀ a i j, (i, j) ∈ R a → Rch w (core i false false) (core j false false) := by
    intro a i j hij
    have h := hR' a i j hij
    clear hij
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => subst hs; exact ih.trans (sg_step w a _)
  induction h with
  | refl => exact Relation.ReflTransGen.single ⟨.inr (.inr (.inl 0)), rfl⟩
  | tail _ hs ih => exact ih.trans (hs.elim (mv false _ _) (mv true _ _))

include hsel hR hR' in
theorem reach_iff : (Rch w (tm 0) (tm 1) ↔ cn (R false) (R true) 0 1) ∧ (Rch w (tm 0) (tm 2) ↔ cn (R false) (R true) 0 1) := by
  have f1 : cn (R false) (R true) 0 1 → Rch w (tm 0) (tm 1) := fun h => (reach_all w R hR' 1 h).tail ⟨.inr (.inr (.inl 1)), rfl⟩
  refine ⟨⟨fun h => ?_, f1⟩, ⟨fun h => ?_, fun h => (f1 h).tail ⟨.inr (.inr (.inl 2)), rfl⟩⟩⟩
  · rcases reach_only w hsel R hR _ h with h | h
    · exact absurd h (by decide)
    · exact h
  · rcases reach_only w hsel R hR _ h with h | h
    · exact absurd h (by decide)
    · exact h

end Wire

theorem cyc {r : ℕ} (R : Finset (Fin r × Fin r)) (hR : Equivalence fun i j : Fin r => (i, j) ∈ R) :
    ∃ σ : Fin r → Fin r, Function.Injective σ ∧ (∀ i, (i, σ i) ∈ R) ∧ ∀ i j, (i, j) ∈ R → Relation.ReflTransGen (fun x y => y = σ x) i j := by
  classical
  let bl : Fin r → Finset (Fin r) := fun i => univ.filter fun j => (i, j) ∈ R
  have mb : ∀ i j, j ∈ bl i ↔ (i, j) ∈ R := fun i j => by simp [bl]
  have be : ∀ i j, (i, j) ∈ R → bl i = bl j := by
    intro i j h
    ext x
    rw [mb, mb]
    exact ⟨fun hx => hR.trans (hR.symm h) hx, fun hx => hR.trans h hx⟩
  let f : Finset (Fin r) → Equiv.Perm (Fin r) := fun s => (exists_cycleOn s).choose
  have hf : ∀ s, (f s).IsCycleOn s := fun s => (exists_cycleOn s).choose_spec.1
  have hi : ∀ i, (i, f (bl i) i) ∈ R := fun i => (mb _ _).1 (mem_coe.1 (((hf (bl i)).apply_mem_iff).2 (mem_coe.2 ((mb i i).2 (hR.refl i)))))
  refine ⟨fun i => f (bl i) i, fun i j e => ?_, hi, fun i j h => ?_⟩
  · have h1 := hi i
    have h2 := hi j
    dsimp only at e
    rw [← e] at h2
    have : bl i = bl j := be i j (hR.trans h1 (hR.symm h2))
    rw [this] at e
    exact (f (bl j)).injective e
  · obtain ⟨n, _, hn⟩ := (hf (bl i)).exists_pow_eq (mem_coe.2 ((mb i i).2 (hR.refl i)) |> mem_coe.1) (mem_coe.1 (mem_coe.2 ((mb i j).2 h)))
    have key : ∀ m, (i, ((f (bl i)) ^ m) i) ∈ R ∧ Relation.ReflTransGen (fun x y => y = f (bl x) x) i (((f (bl i)) ^ m) i) := by
      intro m
      induction m with
      | zero => exact ⟨hR.refl i, Relation.ReflTransGen.refl⟩
      | succ m ih =>
        have eq : ((f (bl i)) ^ (m + 1)) i = f (bl (((f (bl i)) ^ m) i)) (((f (bl i)) ^ m) i) := by
          rw [← be _ _ ih.1, pow_succ', Equiv.Perm.mul_apply]
        rw [eq]
        exact ⟨hR.trans ih.1 (hi _), ih.2.tail rfl⟩
    rw [← hn]
    exact (key n).2

end PEqualNP.Outside.L_lib_3206

namespace PEqualNP.Outside.L_lib_3206
open Finset

abbrev EE (n : ℕ) := {e : Fin n × Fin n // e.1 ≠ e.2}
def ao {n : ℕ} (x : EE n → Bool) (a b : Fin n) : Prop := ∃ e : EE n, e.val = (a, b) ∧ x e = false

theorem card_EE (n : ℕ) : Fintype.card (EE n) = n * (n - 1) := by
  have h := Fintype.card_subtype_compl (fun e : Fin n × Fin n => e.1 = e.2)
  have h2 : Fintype.card {e : Fin n × Fin n // e.1 = e.2} = n := by
    rw [Fintype.card_congr (β := Fin n) ⟨fun e => e.1.1, fun a => ⟨(a, a), rfl⟩, fun e => by
      obtain ⟨⟨a, b⟩, h⟩ := e
      dsimp only at h
      subst h; rfl, fun a => rfl⟩, Fintype.card_fin]
  rw [h2, Fintype.card_prod, Fintype.card_fin] at h
  have : Fintype.card (EE n) = n * n - n := by rw [← h]
  rw [this, Nat.mul_sub, Nat.mul_one]

theorem rel_count {n : ℕ} (p : EE n → Prop) :
    (@Finset.filter (Fin n × Fin n) (fun z => ∃ e : EE n, e.val = (z.1, z.2) ∧ p e) (Classical.decPred _) univ).card = (@Finset.filter (EE n) p (Classical.decPred _) univ).card := by
  classical
  symm
  refine card_bij (fun e _ => e.val) ?_ ?_ ?_
  · intro e he
    rw [@mem_filter _ _ (Classical.decPred _)] at he ⊢
    exact ⟨mem_univ _, e, rfl, he.2⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro z hz
    rw [@mem_filter _ _ (Classical.decPred _)] at hz
    obtain ⟨_, e, he, hp⟩ := hz
    exact ⟨e, by rw [@mem_filter _ _ (Classical.decPred _)]; exact ⟨mem_univ _, hp⟩, he⟩

section X
variable {n k : ℕ} (ψ : Nd (k + 2) → Fin n) (w : Bool → WD (k + 2))

noncomputable def inp (e : EE n) : Bool := !(@decide (∃ z, (ψ (arc k w z).1, ψ (arc k w z).2) = e.val) (Classical.propDecidable _))

theorem inp_false (e : EE n) : inp ψ w e = false ↔ ∃ z, (ψ (arc k w z).1, ψ (arc k w z).2) = e.val := by
  unfold inp
  rw [Bool.not_eq_false', @decide_eq_true_iff _ (Classical.propDecidable _)]

variable (hψ : Function.Injective ψ)

theorem ao_iff (a b : Fin n) : ao (inp ψ w) a b ↔ a ≠ b ∧ ∃ p q, Ar k w p q ∧ a = ψ p ∧ b = ψ q := by
  constructor
  · rintro ⟨e, he, hx⟩
    obtain ⟨z, hz⟩ := (inp_false ψ w e).1 hx
    rw [he, Prod.mk.injEq] at hz
    refine ⟨?_, (arc k w z).1, (arc k w z).2, ⟨z, rfl⟩, hz.1.symm, hz.2.symm⟩
    have := e.2
    rw [he] at this; exact this
  · rintro ⟨hne, p, q, ⟨z, hz⟩, rfl, rfl⟩
    exact ⟨⟨(ψ p, ψ q), hne⟩, rfl, (inp_false ψ w _).2 ⟨z, by rw [hz]⟩⟩

include hψ in
theorem rch_iff (p q : Nd (k + 2)) : Relation.ReflTransGen (ao (inp ψ w)) (ψ p) (ψ q) ↔ Rch w p q := by
  constructor
  · intro h
    have key : ∀ v, Relation.ReflTransGen (ao (inp ψ w)) (ψ p) v → ∃ q, v = ψ q ∧ Rch w p q := by
      intro v hv
      induction hv with
      | refl => exact ⟨p, rfl, Relation.ReflTransGen.refl⟩
      | tail _ hs ih =>
        obtain ⟨q, rfl, hq⟩ := ih
        obtain ⟨_, p', q', ha, e1, e2⟩ := (ao_iff ψ w _ _).1 hs
        rw [← hψ e1] at ha
        exact ⟨q', e2, hq.tail ha⟩
    obtain ⟨q', e, hq⟩ := key _ h
    rw [hψ e]; exact hq
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hs ih =>
      by_cases e : ψ b = ψ c
      · rw [← e]; exact ih
      · exact ih.tail ((ao_iff ψ w _ _).2 ⟨e, b, c, hs, rfl, rfl⟩)

theorem arcs_few : ∃ c : Finset (EE n), c.card ≤ 680 * (k + 2) ∧ ∀ e, inp ψ w e = false → e ∈ c := by
  classical
  refine ⟨univ.filter fun e => inp ψ w e = false, ?_, fun e he => mem_filter.2 ⟨mem_univ _, he⟩⟩
  have h1 : ((univ.filter fun e : EE n => inp ψ w e = false).image Subtype.val) ⊆ univ.image fun z => (ψ (arc k w z).1, ψ (arc k w z).2) := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := mem_image.1 hv
    obtain ⟨z, hz⟩ := (inp_false ψ w e).1 (mem_filter.1 he).2
    exact mem_image.2 ⟨z, mem_univ _, hz⟩
  have h2 := (card_le_card h1).trans card_image_le
  rw [card_image_of_injective _ Subtype.val_injective, card_univ] at h2
  refine h2.trans ?_
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

include hψ in
theorem degs (hsel : ∀ a, Function.Injective (w a).sel) (hsg : ∀ a, Function.Injective (w a).sg) (a : Fin n) :
    (∃ s : Finset (Fin n), s.card ≤ 6 ∧ ∀ b, ao (inp ψ w) a b → b ∈ s) ∧ ∃ s : Finset (Fin n), s.card ≤ 6 ∧ ∀ b, ao (inp ψ w) b a → b ∈ s := by
  classical
  constructor
  · by_cases h : ∃ p, a = ψ p
    · obtain ⟨p, rfl⟩ := h
      obtain ⟨s, hs, hm⟩ := outb w hsel p
      refine ⟨s.image ψ, card_image_le.trans hs, fun b hb => ?_⟩
      obtain ⟨_, p', q, ha, e1, rfl⟩ := (ao_iff ψ w _ _).1 hb
      rw [← hψ e1] at ha
      exact mem_image_of_mem _ (hm q ha)
    · refine ⟨∅, by simp, fun b hb => ?_⟩
      obtain ⟨_, p', q, ha, e1, rfl⟩ := (ao_iff ψ w _ _).1 hb
      exact absurd ⟨p', e1⟩ h
  · by_cases h : ∃ p, a = ψ p
    · obtain ⟨p, rfl⟩ := h
      obtain ⟨s, hs, hm⟩ := inb w hsel hsg p
      refine ⟨s.image ψ, card_image_le.trans hs, fun b hb => ?_⟩
      obtain ⟨_, p', q, ha, rfl, e1⟩ := (ao_iff ψ w _ _).1 hb
      rw [← hψ e1] at ha
      exact mem_image_of_mem _ (hm p' ha)
    · refine ⟨∅, by simp, fun b hb => ?_⟩
      obtain ⟨_, p', q, ha, rfl, e1⟩ := (ao_iff ψ w _ _).1 hb
      exact absurd ⟨q, e1⟩ h

end X

theorem main (k n : ℕ) (hn : 4096 * (k + 2) + 3 ≤ n) (s t u : Fin n) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    {d : ℕ} (leaf : Fin d → Option (EE n)) (left right : Fin d → Fin d) (root : Fin d)
    (h1 : ∀ a, leaf a = none → left a < a ∧ right a < a ∧ left a ≠ right a) (hroot : ∀ b, ¬ chl leaf left right b root)
    (h2 : ∀ a, a ≠ root → ∃! b, chl leaf left right b a) (hleaf : ∀ e : EE n, ∃! a, leaf a = some e)
    (w : ℕ) (read : Fin d → Bool → Fin w → Prop) (join : Fin d → Fin w → Fin w → Fin w → Prop) (accept : Fin w → Prop) (al : Finset ℕ) (h0 : 0 ∉ al)
    (H : ∀ x : EE n → Bool, (∃ c : Finset (EE n), c.card ≤ 680 * (k + 2) ∧ ∀ e, x e = false → e ∈ c) →
      (∀ a, (∃ s : Finset (Fin n), s.card ≤ 6 ∧ ∀ b, ao x a b → b ∈ s) ∧ ∃ s : Finset (Fin n), s.card ≤ 6 ∧ ∀ b, ao x b a → b ∈ s) →
      (0 < (@Finset.filter (Fin d → Fin w) (fun lab => accept (lab root) ∧ ∀ a, (∀ e, leaf a = some e → read a (x e) (lab a)) ∧
            (leaf a = none → join a (lab (left a)) (lab (right a)) (lab a))) (Classical.decPred _) univ).card ↔
        (¬ Relation.ReflTransGen (ao x) s t) ∨ ¬ Relation.ReflTransGen (ao x) s u) ∧
      (0 < (@Finset.filter (Fin d → Fin w) (fun lab => accept (lab root) ∧ ∀ a, (∀ e, leaf a = some e → read a (x e) (lab a)) ∧
            (leaf a = none → join a (lab (left a)) (lab (right a)) (lab a))) (Classical.decPred _) univ).card →
        (@Finset.filter (Fin d → Fin w) (fun lab => accept (lab root) ∧ ∀ a, (∀ e, leaf a = some e → read a (x e) (lab a)) ∧
            (leaf a = none → join a (lab (left a)) (lab (right a)) (lab a))) (Classical.decPred _) univ).card ∈ al)) :
    (TT k).card + 1 ≤ (w + al.card).choose al.card := by
  classical
  have hE := card_EE n
  have hE3 : 3 ≤ Fintype.card (EE n) := by
    rw [hE]
    have : 3 * 1 ≤ n * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  obtain ⟨a, ha1, ha2⟩ := balanced leaf left right root h1 h2 hE3 (fun e => (hleaf e).exists)
  let In : EE n → Prop := fun e => ∃ b, leaf b = some e ∧ Sub leaf left right a b
  let QA : Fin n → Fin n → Prop := fun p q => ∃ e : EE n, e.val = (p, q) ∧ In e
  let QB : Fin n → Fin n → Prop := fun p q => ∃ e : EE n, e.val = (p, q) ∧ ¬ In e
  have cA : n * (n - 1) ≤ 3 * (@Finset.filter (Fin n × Fin n) (fun z => QA z.1 z.2) (Classical.decPred _) univ).card := by
    rw [← hE]
    have := rel_count In
    dsimp only [QA]
    rw [this]
    exact ha1
  have cB : n * (n - 1) ≤ 3 * (@Finset.filter (Fin n × Fin n) (fun z => QB z.1 z.2) (Classical.decPred _) univ).card := by
    rw [← hE]
    have e1 := rel_count (fun e => ¬ In e)
    dsimp only [QB]
    rw [e1]
    have e2 : (@Finset.filter (EE n) In (Classical.decPred _) univ).card + (@Finset.filter (EE n) (fun e => ¬ In e) (Classical.decPred _) univ).card = Fintype.card (EE n) := by
      rw [← card_univ, ← card_filter_add_card_filter_not (s := (univ : Finset (EE n))) In]
      congr!
    have e3 : wt leaf left right a = (@Finset.filter (EE n) In (Classical.decPred _) univ).card := rfl
    omega
  obtain ⟨ψ, hψ, ps, pt, pu, hpl⟩ := place (r := k + 2) (by omega) hn QA QB cA cB s t u hst hsu htu
  have wex : ∀ (b : Bool) (R : TT k), ∃ W : WD (k + 2), Function.Injective W.sel ∧ Function.Injective W.sg ∧ (∀ i, (i, W.sg i) ∈ R.1) ∧
      (∀ i j, (i, j) ∈ R.1 → Relation.ReflTransGen (fun x y => y = W.sg x) i j) ∧
      (∀ i, Q' QA QB b (ψ (core i b false)) (ψ (xb b false (W.sel i) (W.ent i)))) ∧ ∀ i, Q' QA QB b (ψ (xb b true (W.sel i) (W.ext i))) (ψ (core (W.sg i) b true)) := by
    intro b R
    obtain ⟨σ, s1, s2, s3⟩ := cyc R.1 (mem_TT.1 R.2).1
    choose T T1 T2 using fun i => hpl b i (σ i)
    obtain ⟨sel, e1, e2⟩ := hall' T (fun i => by rw [Fintype.card_fin]; exact T1 i)
    choose ent hent using fun i => (T2 i (sel i) (e2 i)).1
    choose ext hext using fun i => (T2 i (sel i) (e2 i)).2
    exact ⟨⟨sel, ent, ext, σ⟩, e1, s1, s2, s3, hent, hext⟩
  choose W W1 W2 W3 W4 W5 W6 using wex
  let ww : TT k → TT k → Bool → WD (k + 2) := fun R R' b => if b then W true R' else W false R
  let X : TT k → TT k → EE n → Bool := fun R R' => inp ψ (ww R R')

  have same : ∀ (w1 w2 : Bool → WD (k + 2)) (b : Bool), w1 b = w2 b → (∀ e : EE n, (∀ i io z, z = .inr (.inr (.inr (!b, i, io))) → (ψ (arc k w1 z).1, ψ (arc k w1 z).2) ≠ e.val) →
      (inp ψ w1 e = false → inp ψ w2 e = false)) := by
    intro w1 w2 b hw e hno h
    obtain ⟨z, hz⟩ := (inp_false ψ w1 e).1 h
    refine (inp_false ψ w2 e).2 ⟨z, ?_⟩
    rw [← hz]
    rcases z with z | z | z | ⟨b', i, io⟩
    · rfl
    · rfl
    · rfl
    · have : b' = b := by
        by_contra hb
        have : b' = !b := by revert hb; cases b <;> cases b' <;> decide
        subst this
        exact hno i io _ rfl hz
      subst this
      simp only [arc, hw]
  have sideA : ∀ R R' : TT k, ∀ i io (e : EE n), (ψ (arc k (ww R R') (.inr (.inr (.inr (false, i, io))))).1, ψ (arc k (ww R R') (.inr (.inr (.inr (false, i, io))))).2) = e.val → In e := by
    intro R R' i io e he
    have : QA e.val.1 e.val.2 := by
      rw [← he]
      cases io
      · exact W5 false R i
      · exact W6 false R i
    obtain ⟨e', h', hi⟩ := this
    have : e' = e := Subtype.ext h'
    rw [← this]; exact hi
  have sideB : ∀ R R' : TT k, ∀ i io (e : EE n), (ψ (arc k (ww R R') (.inr (.inr (.inr (true, i, io))))).1, ψ (arc k (ww R R') (.inr (.inr (.inr (true, i, io))))).2) = e.val → ¬ In e := by
    intro R R' i io e he
    have : QB e.val.1 e.val.2 := by
      rw [← he]
      cases io
      · exact W5 true R' i
      · exact W6 true R' i
    obtain ⟨e', h', hi⟩ := this
    have : e' = e := Subtype.ext h'
    rw [← this]; exact hi
  have beq : ∀ b c : Bool, (b = false ↔ c = false) → b = c := by decide
  have agA : ∀ R R' R'' : TT k, ∀ e, In e → (inp ψ (ww R R') e = false → inp ψ (ww R R'') e = false) := fun R R' R'' e he =>
    same (ww R R') (ww R R'') false rfl e (fun i io z hz h => by subst hz; exact sideB R R' i io e h he)
  have agB : ∀ R R' R'' : TT k, ∀ e, ¬ In e → (inp ψ (ww R R') e = false → inp ψ (ww R'' R') e = false) := fun R R' R'' e he =>
    same (ww R R') (ww R'' R') true rfl e (fun i io z hz h => by subst hz; exact he (sideA R R' i io e h))
  obtain ⟨F, G, hFG⟩ := factor leaf left right root hroot h1 h2 a w read join accept
  have cnt : ∀ R R' : TT k, (@Finset.filter (Fin d → Fin w) (fun lab => accept (lab root) ∧ ∀ a, (∀ e, leaf a = some e → read a (X R R' e) (lab a)) ∧
            (leaf a = none → join a (lab (left a)) (lab (right a)) (lab a))) (Classical.decPred _) univ).card = ∑ σ, F (X R R) σ * G (X R' R') σ := by
    intro R R'
    refine hFG (X R R') (X R R) (X R' R') (fun e b hb hs => ?_) (fun e b hb hs => ?_)
    · have hi : In e := ⟨b, hb, hs⟩
      exact beq _ _ ⟨agA R R' R e hi, agA R R R' e hi⟩
    · have hi : ¬ In e := by
        rintro ⟨b', hb', hs'⟩
        rw [(hleaf e).unique hb hb'] at hs
        exact hs hs'
      exact beq _ _ ⟨agB R R' R' e hi, agB R' R' R e hi⟩
  obtain ⟨U, V, hUV⟩ := poly_rank w (fun R : TT k => F (X R R)) (fun R : TT k => G (X R R)) al h0
  have hr := rank_lb k (fun R j => if h : R ∈ TT k then U ⟨R, h⟩ j else 0) (fun R j => if h : R ∈ TT k then V ⟨R, h⟩ j else 0) (by
    intro R hR R' hR'
    simp only [hR, hR', dif_pos]
    obtain ⟨g1, g2⟩ := hUV ⟨R, hR⟩ ⟨R', hR'⟩
    have hsel : ∀ b, Function.Injective (ww ⟨R, hR⟩ ⟨R', hR'⟩ b).sel := by intro b; cases b; exacts [W1 _ _, W1 _ _]
    have hsg : ∀ b, Function.Injective (ww ⟨R, hR⟩ ⟨R', hR'⟩ b).sg := by intro b; cases b; exacts [W2 _ _, W2 _ _]
    obtain ⟨H1, H2⟩ := H (X ⟨R, hR⟩ ⟨R', hR'⟩) (arcs_few ψ _) (degs ψ _ hψ hsel hsg)
    rw [cnt] at H1 H2
    obtain ⟨q1, q2⟩ := reach_iff (ww ⟨R, hR⟩ ⟨R', hR'⟩) hsel (fun b => if b then R' else R) (by intro b; cases b; exacts [W3 false ⟨R, hR⟩, W3 true ⟨R', hR'⟩])
      (by intro b; cases b; exacts [W4 false ⟨R, hR⟩, W4 true ⟨R', hR'⟩])
    have q1' : Relation.ReflTransGen (ao (X ⟨R, hR⟩ ⟨R', hR'⟩)) s t ↔ cn R R' 0 1 := by
      rw [← ps, ← pt]; exact (rch_iff ψ _ hψ _ _).trans q1
    have q2' : Relation.ReflTransGen (ao (X ⟨R, hR⟩ ⟨R', hR'⟩)) s u ↔ cn R R' 0 1 := by
      rw [← ps, ← pu]; exact (rch_iff ψ _ hψ _ _).trans q2
    rw [q1', q2', or_self] at H1
    exact ⟨fun h => g1 (by by_contra hne; exact H1.1 (Nat.pos_of_ne_zero hne) h), fun h => g2 (H2 (H1.2 h))⟩)
  have := mono_card w al.card
  omega

end PEqualNP.Outside.L_lib_3206

theorem PEqualNP.Outside.L_lib_3206 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k n : Nat), 4096*(k+2)+3 ≤ n →
  let r := k+2
  let I := Fin r
  let zero : I := 0
  let one : I := 1
  let V := Fin n
  let E := {e : V × V // e.1 ≠ e.2}
  let parts := (Finset.univ : Finset (Finset (I × I))).filter
    (fun R => Equivalence (fun i j : I => (i,j) ∈ R))
  let arcOf := fun (x : E → Bool) (a b : V) => ∃ e : E, e.val = (a,b) ∧ x e = false
  let sparse := fun (x : E → Bool) =>
    ((Finset.univ : Finset E).filter (fun e => x e = false)).card ≤ 680*r ∧
    ∀ a : V, ((Finset.univ : Finset V).filter (arcOf x a)).card ≤ 6 ∧
      ((Finset.univ : Finset V).filter (fun b => arcOf x b a)).card ≤ 6
  let floorSize := (parts.filter (fun R => (zero,one) ∉ R)).card
  ∀ s t u : V, s ≠ t → s ≠ u → t ≠ u →
    ∀ (d : Nat) (root : Fin d) (leaf : Fin d → Option E) (left right : Fin d → Fin d),
      (∀ a, leaf a = none → left a < a ∧ right a < a ∧ left a ≠ right a) →
      (∀ a, ((Finset.univ : Finset (Fin d)).filter (fun b =>
        leaf b = none ∧ (left b = a ∨ right b = a))).card = (if a = root then 0 else 1)) →
      (∀ e : E, ∃! a, leaf a = some e) →
      let counts := fun (w : Nat) (read : Fin d → Bool → Fin w → Prop)
        (join : Fin d → Fin w → Fin w → Fin w → Prop) (accept : Fin w → Prop) (x : E → Bool) =>
        ((Finset.univ : Finset (Fin d → Fin w)).filter (fun lab =>
          accept (lab root) ∧ ∀ a, (∀ e, leaf a = some e → read a (x e) (lab a)) ∧
            (leaf a = none → join a (lab (left a)) (lab (right a)) (lab a)))).card
      ∀ (w : Nat) (read : Fin d → Bool → Fin w → Prop)
        (join : Fin d → Fin w → Fin w → Fin w → Prop) (accept : Fin w → Prop)
        (allowed : Finset Nat),
        (∀ x, sparse x →
          let c := counts w read join accept x
          (0 < c ↔ (¬ Relation.ReflTransGen (arcOf x) s t) ∨
            (¬ Relation.ReflTransGen (arcOf x) s u)) ∧ (0 < c → c ∈ allowed)) →
        floorSize + 1 ≤ (w + (allowed.erase 0).card).choose (allowed.erase 0).card) := by
  intro k n hn r I zero one V E parts arcOf sparse floorSize s t u hst hsu htu d root leaf left right h1 h2 h3 counts w read join accept allowed H
  have mfg : ∀ {α : Type} {p : α → Prop} {i : DecidablePred p} {s : Finset α} {a : α}, a ∈ @Finset.filter α p i s ↔ a ∈ s ∧ p a := fun {_ _ _ _ _} => Finset.mem_filter
  have mer : ∀ {i : DecidableEq ℕ} {a b : ℕ} {s : Finset ℕ}, a ∈ @Finset.erase ℕ i s b ↔ a ≠ b ∧ a ∈ s := fun {_ _ _ _} => Finset.mem_erase
  have hfl : floorSize = (PEqualNP.Outside.L_lib_3206.TT k).card := by
    refine congrArg Finset.card (Finset.ext fun R => ?_)
    rw [PEqualNP.Outside.L_lib_3206.mem_TT, mfg, mfg]
    constructor
    · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨Finset.mem_univ _, h⟩, h'⟩
  have hch : ∀ b a, PEqualNP.Outside.L_lib_3206.chl leaf left right b a ↔ (leaf b = none ∧ (left b = a ∨ right b = a)) := fun b a => Iff.rfl
  have hroot : ∀ b, ¬ PEqualNP.Outside.L_lib_3206.chl leaf left right b root := by
    intro b hb
    have h := h2 root
    rw [if_pos rfl, Finset.card_eq_zero] at h
    exact Finset.eq_empty_iff_forall_notMem.1 h b (mfg.2 ⟨Finset.mem_univ _, hb⟩)
  have h2' : ∀ a, a ≠ root → ∃! b, PEqualNP.Outside.L_lib_3206.chl leaf left right b a := by
    intro a ha
    have h := h2 a
    rw [if_neg ha, Finset.card_eq_one] at h
    obtain ⟨b, hb⟩ := h
    have mb : ∀ c, PEqualNP.Outside.L_lib_3206.chl leaf left right c a ↔ c = b := by
      intro c
      rw [← Finset.mem_singleton, ← hb, mfg]
      exact ⟨fun hc => ⟨Finset.mem_univ _, hc⟩, fun hc => hc.2⟩
    exact ⟨b, (mb b).2 rfl, fun c hc => (mb c).1 hc⟩
  have hc : ∀ x, counts w read join accept x = (@Finset.filter (Fin d → Fin w) (fun lab => accept (lab root) ∧ ∀ a, (∀ e, leaf a = some e → read a (x e) (lab a)) ∧
            (leaf a = none → join a (lab (left a)) (lab (right a)) (lab a))) (Classical.decPred _) Finset.univ).card := by
    intro x
    refine congrArg Finset.card (Finset.ext fun lab => ?_)
    rw [mfg, mfg]
    exact and_congr ⟨fun _ => @Finset.mem_univ _ (_) _, fun _ => @Finset.mem_univ _ (_) _⟩ Iff.rfl
  rw [hfl]
  refine PEqualNP.Outside.L_lib_3206.main k n hn s t u hst hsu htu leaf left right root h1 hroot h2' h3 w read join accept _ (fun h => (mer.1 h).1 rfl) ?_
  intro x ⟨c, c1, c2⟩ hdeg
  have hsp : sparse x := by
    refine ⟨(Finset.card_le_card fun e he => c2 e ((mfg.1 he).2)).trans c1, fun a => ⟨?_, ?_⟩⟩
    · obtain ⟨S, s1, s2⟩ := (hdeg a).1
      exact (Finset.card_le_card fun b hb => s2 b ((mfg.1 hb).2)).trans s1
    · obtain ⟨S, s1, s2⟩ := (hdeg a).2
      exact (Finset.card_le_card fun b hb => s2 b ((mfg.1 hb).2)).trans s1
  have hx := H x hsp
  dsimp only at hx
  rw [hc x] at hx
  exact ⟨hx.1, fun h => mer.2 ⟨h.ne', hx.2 h⟩⟩
