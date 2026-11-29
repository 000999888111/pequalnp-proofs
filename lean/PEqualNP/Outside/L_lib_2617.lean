import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Logic.Equiv.Option
import Mathlib.Tactic.ByContra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_2617_aux

open scoped BigOperators

abbrev Fits {I : Type*} (allow : I → Bool → Bool) (x : I → Bool) : Prop :=
  ∀ i, allow i (x i) = true

def pinned {I K : Type*} [DecidableEq I] [Field K] (base x : I → Bool)
    (C : Matrix I I K) : Matrix I I K :=
  fun i j => if x i = base i then (if i=j then 1 else 0) else C i j

def permitted {I K : Type*} [DecidableEq I] [Field K] (base : I → Bool)
    (C : Matrix I I K) (allow : I → Bool → Bool) : Matrix I I K :=
  fun i j =>
    (if allow i (base i) then (if i=j then 1 else 0) else 0) +
    (if allow i (!(base i)) then C i j else 0)

lemma det_apply_row {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (M : Matrix I I K) :
    M.det = ∑ σ : Equiv.Perm I, ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  simp only [Matrix.transpose_apply]

lemma bool_sum {K : Type*} [AddCommMonoid K] (f : Bool → K) :
    (∑ b, f b) = f false + f true := by
  have he : (Finset.univ : Finset Bool) = {false,true} := by decide
  simp [he]

abbrev rowChoice {I K : Type*} [DecidableEq I] [Field K] (base : I → Bool)
    (C : Matrix I I K) (allow : I → Bool → Bool) (i j : I) (b : Bool) : K :=
  if allow i b then (if b=base i then (if i=j then 1 else 0) else C i j) else 0

lemma permitted_sum {I K : Type*} [DecidableEq I] [Field K] (base : I → Bool)
    (C : Matrix I I K) (allow : I → Bool → Bool) (i j : I) :
    permitted base C allow i j = ∑ b, rowChoice base C allow i j b := by
  rw [bool_sum]
  cases h : base i <;> simp [permitted,rowChoice,h,add_comm]

lemma det_expand {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (base : I → Bool) (C : Matrix I I K) (allow : I → Bool → Bool) :
    (permitted base C allow).det =
      ∑ x : I → Bool, if Fits allow x then (pinned base x C).det else 0 := by
  classical
  rw [det_apply_row]
  simp_rw [permitted_sum, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : Fits allow x
  · rw [if_pos h, det_apply_row]
    apply Finset.sum_congr rfl
    intro σ hσ
    congr 1
    exact Finset.prod_congr rfl fun i hi => by simp [rowChoice,pinned,h i]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    apply Finset.sum_eq_zero
    intro σ hσ
    have hz : rowChoice base C allow i (σ i) (x i) = 0 := by simp [rowChoice,hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]

lemma permitted_single_pin {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (base x : I → Bool) (C : Matrix I I K) :
    permitted base C (fun i b => decide (b = x i)) = pinned base x C := by
  ext i j
  cases hb : base i <;> cases hx : x i <;> simp [permitted,pinned,hb,hx]

abbrev V (r s : ℕ) := Fin r ⊕ Fin s

def hot {r s : ℕ} (e : Fin r × Fin s) (v : V r s) : Bool :=
  Sum.elim (fun i => decide (i=e.1)) (fun j => decide (j=e.2)) v

lemma hot_inj {r s : ℕ} : Function.Injective (@hot r s) := by
  intro e f h
  apply Prod.ext
  · have he := congrFun h (Sum.inl e.1)
    simpa [hot] using he.symm
  · have he := congrFun h (Sum.inr e.2)
    simpa [hot] using he.symm

lemma det_rect {r s : ℕ} {K : Type*} [Field K] (base : Fin r × Fin s)
    (C : Matrix (V r s) (V r s) K) (allow : V r s → Bool → Bool)
    (hzero : ∀ x, (¬∃ e : Fin r × Fin s, hot e=x) → (pinned (hot base) x C).det=0) :
    (permitted (hot base) C allow).det =
      ∑ e : Fin r × Fin s, if Fits allow (hot e) then (pinned (hot base) (hot e) C).det else 0 := by
  classical
  rw [det_expand]
  let E : Finset (V r s → Bool) := Finset.univ.image hot
  let f := fun x : V r s → Bool => if Fits allow x then (pinned (hot base) x C).det else 0
  change (∑ x, f x) = ∑ e : Fin r × Fin s, f (hot e)
  calc
    _ = ∑ x ∈ E, f x := by
      apply Eq.symm
      apply Finset.sum_subset (Finset.subset_univ E)
      intro x hx hnot
      have h : ¬∃ e : Fin r × Fin s, hot e=x := by
        rintro ⟨e,he⟩
        exact hnot (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, he⟩)
      simp [f, hzero x h]
    _ = _ := by
      dsimp [E]
      exact Finset.sum_image hot_inj.injOn

def leftMenu {r s : ℕ} (allow : V r s → Bool → Bool) : Finset (Fin r) :=
  Finset.univ.filter fun i => ∀ j, allow (Sum.inl j) (decide (j=i))=true

def rightMenu {r s : ℕ} (allow : V r s → Bool → Bool) : Finset (Fin s) :=
  Finset.univ.filter fun i => ∀ j, allow (Sum.inr j) (decide (j=i))=true

lemma fits_iff_menus {r s : ℕ} (allow : V r s → Bool → Bool) (e : Fin r × Fin s) :
    Fits allow (hot e) ↔ e.1∈leftMenu allow ∧ e.2∈rightMenu allow := by
  simp only [leftMenu,rightMenu,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    exact ⟨fun i => h (Sum.inl i), fun j => h (Sum.inr j)⟩
  · rintro ⟨hL,hR⟩ x
    cases x with
    | inl i => exact hL i
    | inr j => exact hR j

lemma rect_sum {r s : ℕ} {K : Type*} [Field K] (I : Finset (Fin r)) (J : Finset (Fin s))
    (w : Fin r → Fin s → K) :
    (∑ e : Fin r × Fin s, if e.1∈I ∧ e.2∈J then w e.1 e.2 else 0) =
      ∑ i ∈ I, ∑ j ∈ J, w i j := by
  rw [Fintype.sum_prod_type]
  have he :
      ((Finset.univ : Finset (Fin r)).filter fun i => i∈I) = I := by ext i; simp
  have hj :
      ((Finset.univ : Finset (Fin s)).filter fun j => j∈J) = J := by ext j; simp
  calc
    _ = ∑ i : Fin r, if i∈I then (∑ j ∈ J, w i j) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : i∈I
      · simp only [h,true_and,if_pos]
        rw [← Finset.sum_filter,hj]
      · simp [h]
    _ = _ := by rw [← Finset.sum_filter,he]

lemma axis_allow {r s : ℕ} (I : Finset (Fin r)) (J : Finset (Fin s)) (e : Fin r × Fin s) :
    Fits (fun x b => if b then Sum.elim (fun i => decide (i∈I)) (fun j => decide (j∈J)) x
        else true) (hot e) ↔ e.1∈I ∧ e.2∈J := by
  constructor
  · intro h
    exact ⟨by simpa [hot] using h (Sum.inl e.1), by simpa [hot] using h (Sum.inr e.2)⟩
  · rintro ⟨hI,hJ⟩ x
    cases x with
    | inl i => by_cases h : i=e.1 <;> simp_all [hot]
    | inr j => by_cases h : j=e.2 <;> simp_all [hot]


lemma det_pinned_minor {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (base x : I → Bool) (C : Matrix I I K) :
    (pinned base x C).det =
      (C.submatrix (Subtype.val : {i // x i ≠ base i} → I) Subtype.val).det := by
  classical
  let P := fun i => x i ≠ base i
  let e := Equiv.sumCompl P
  let A := C.submatrix (Subtype.val : {i // P i} → I) (Subtype.val : {i // P i} → I)
  let B := C.submatrix (Subtype.val : {i // P i} → I)
    (Subtype.val : {i // ¬ P i} → I)
  have he : (pinned base x C).submatrix e e = Matrix.fromBlocks A B 0 1 := by
    ext i j
    cases i with
    | inl i =>
      have hi : x i.1 ≠ base i.1 := i.2
      cases j <;> simp [e,pinned,Matrix.submatrix_apply,Matrix.fromBlocks,A,B,hi]
    | inr i =>
      have hi : x i.1=base i.1 := not_not.mp i.2
      cases j with
      | inl j =>
        have hn : i.1 ≠ j.1 := fun h => j.2 (h ▸ hi)
        simp [e,pinned,Matrix.submatrix_apply,Matrix.fromBlocks,hi,hn]
      | inr j =>
        have hj : x j.1 = base j.1 := not_not.mp j.2
        by_cases h : i.1=j.1 <;>
          simp [e,pinned,Matrix.submatrix_apply,Matrix.fromBlocks,hi,hj,Matrix.one_apply,Subtype.ext_iff,h]
  rw [← Matrix.det_submatrix_equiv_self e (pinned base x C),he,Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one,mul_one]

lemma det_pinned_listed {I J K : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Field K] (base x : I → Bool) (C : Matrix I I K)
    (f : J → I) (hinj : Function.Injective f)
    (hex : ∀ i, x i ≠ base i ↔ ∃ j, f j=i) :
    (pinned base x C).det = (C.submatrix f f).det := by
  rw [det_pinned_minor]
  let g : J → {i // x i ≠ base i} := fun j => ⟨f j,(hex (f j)).mpr ⟨j,rfl⟩⟩
  let e : J ≃ {i // x i ≠ base i} := Equiv.ofBijective g ⟨
    fun a b h => hinj (congrArg Subtype.val h),
    fun z => by
      obtain ⟨j,hj⟩ := (hex z.1).mp z.2
      exact ⟨j,Subtype.ext hj⟩⟩
  exact (Matrix.det_submatrix_equiv_self e _).symm

def hubActive {r s : ℕ} {K : Type*} [Field K] (w : Fin r → Fin s → K) :
    Matrix (Option (V r s)) (Option (V r s)) K :=
  fun a b => match a,b with
  | none, some (Sum.inl _) => 1
  | some (Sum.inl i), some (Sum.inr j) => w i j
  | some (Sum.inr _), none => 1
  | _,_ => 0

def withHub {I : Type*} (x : I → Bool) (i : Option I) : Bool := i.elim true x

@[simp] lemma withHub_none {I : Type*} (x : I → Bool) : withHub x none = true := rfl
@[simp] lemma withHub_some {I : Type*} (x : I → Bool) (i : I) : withHub x (some i) = x i := rfl

def hub {r s : ℕ} {K : Type*} [Field K] (w : Fin r → Fin s → K)
    (x : V r s → Bool) : Matrix (Option (V r s)) (Option (V r s)) K :=
  pinned (fun _ => false) (withHub x) (hubActive w)

lemma some_row_off {r s : ℕ} {K : Type*} [Field K] (w : Fin r → Fin s → K)
    (x : V r s → Bool) (i : V r s) (a : Option (V r s)) (h : x i=false) :
    hub w x (some i) a = if some i=a then 1 else 0 := by
  simp [hub,pinned,h]

lemma some_row_on {r s : ℕ} {K : Type*} [Field K] (w : Fin r → Fin s → K)
    (x : V r s → Bool) (i : V r s) (a : Option (V r s)) (h : x i=true) :
    hub w x (some i) a = hubActive w (some i) a := by
  simp [hub,pinned,h]

lemma none_row {r s : ℕ} {K : Type*} [Field K] (w : Fin r → Fin s → K)
    (x : V r s → Bool) (a : Option (V r s)) : hub w x none a=hubActive w none a := by
  simp [hub,pinned]

lemma hub_row_congr {r s : ℕ} {K : Type*} [Field K] (w : Fin r → Fin s → K)
    (x y : V r s → Bool) (i : V r s) (a : Option (V r s)) (h : x i=y i) :
    hub w x (some i) a = hub w y (some i) a := by
  cases hx : x i
  · have hy : y i=false := h.symm.trans hx
    rw [some_row_off w x i a hx,some_row_off w y i a hy]
  · have hy : y i=true := h.symm.trans hx
    rw [some_row_on w x i a hx,some_row_on w y i a hy]

lemma nonzero_det_has_term {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    {M : Matrix I I K} (h : M.det≠0) :
    ∃ σ : Equiv.Perm I, ∀ i, M i (σ i) ≠ 0 := by
  classical
  by_contra! hn
  apply h
  rw [det_apply_row]
  apply Finset.sum_eq_zero
  intro σ hσ
  obtain ⟨i,hi⟩ := hn σ
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hi,mul_zero]

lemma hub_nonzero_is_hot {r s : ℕ} {K : Type*} [Field K] (w : Fin r → Fin s → K)
    (x : V r s → Bool) (h : (hub w x).det≠0) :
    ∃ e : Fin r × Fin s, hot e=x := by
  classical
  obtain ⟨σ,hσ⟩ := nonzero_det_has_term h
  have fix (i : V r s) (hi : x i=false) : σ (some i)=some i := by
    by_contra hn
    apply hσ (some i)
    rw [some_row_off w x i _ hi, if_neg (Ne.symm hn)]
  have left_col (i : Fin r) (hi : x (Sum.inl i)=true) :
      ∃ j : Fin s, σ (some (Sum.inl i))=some (Sum.inr j) ∧ x (Sum.inr j)=true := by
    have hn := hσ (some (Sum.inl i))
    rw [some_row_on w x _ _ hi] at hn
    generalize hσi : σ (some (Sum.inl i))=z at hn
    cases z with
    | none => exact False.elim (hn rfl)
    | some z =>
      cases z with
      | inl u => exact False.elim (hn rfl)
      | inr j =>
        refine ⟨j,rfl,?_⟩
        cases hx : x (Sum.inr j)
        · have he := σ.injective (hσi.trans (fix (Sum.inr j) hx).symm)
          simp at he
        · rfl
  have right_col (j : Fin s) (hj : x (Sum.inr j)=true) : σ (some (Sum.inr j))=none := by
    by_contra hn
    apply hσ (some (Sum.inr j))
    rw [some_row_on w x _ _ hj]
    cases hσj : σ (some (Sum.inr j)) with
    | none => exact (hn hσj).elim
    | some z => cases z <;> rfl
  have exL : ∃ i : Fin r, σ none=some (Sum.inl i) := by
    have hn := hσ none
    rw [none_row] at hn
    generalize he : σ none=z at hn
    cases z with
    | none => exact False.elim (hn rfl)
    | some z =>
      cases z with
      | inl i => exact ⟨i,rfl⟩
      | inr j => exact False.elim (hn rfl)
  obtain ⟨i,hi⟩ := exL
  have hiOn : x (Sum.inl i)=true := by
    cases hx : x (Sum.inl i)
    · have he := σ.injective (hi.trans (fix (Sum.inl i) hx).symm)
      contradiction
    · rfl
  obtain ⟨j,hij,hjOn⟩ := left_col i hiOn
  have uniqR (j' : Fin s) (hj' : x (Sum.inr j')=true) : j'=j := by
    have he := σ.injective ((right_col j' hj').trans (right_col j hjOn).symm)
    simpa using he
  have uniqL (i' : Fin r) (hi' : x (Sum.inl i')=true) : i'=i := by
    obtain ⟨j',he,hj'⟩ := left_col i' hi'
    rw [uniqR j' hj'] at he
    have h := σ.injective (he.trans hij.symm)
    simpa using h
  refine ⟨(i,j),?_⟩
  funext z
  cases z with
  | inl i' =>
    by_cases he : i'=i
    · subst i'; simp [hot,hiOn]
    · have hx : x (Sum.inl i')=false := Bool.eq_false_iff.mpr (fun ht => he (uniqL i' ht))
      simp [hot,he,hx]
  | inr j' =>
    by_cases he : j'=j
    · subst j'; simp [hot,hjOn]
    · have hx : x (Sum.inr j')=false := Bool.eq_false_iff.mpr (fun ht => he (uniqR j' ht))
      simp [hot,he,hx]

lemma hub_hot_det {r s : ℕ} {K : Type*} [Field K] (w : Fin r → Fin s → K)
    (e : Fin r × Fin s) : (hub w (hot e)).det = w e.1 e.2 := by
  classical
  let f : Fin 3 → Option (V r s) := ![none,some (Sum.inl e.1),some (Sum.inr e.2)]
  have hinj : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [f]
  have hlist : ∀ i : Option (V r s), withHub (hot e) i ≠ false ↔ ∃ a, f a=i := by
    intro i
    rcases i with _|i
    · simp [f,Fin.exists_fin_succ]
    · cases i with
      | inl i => simp [f, hot, Fin.exists_fin_succ, eq_comm]
      | inr i => simp [f, hot, Fin.exists_fin_succ, eq_comm]
  unfold hub
  rw [det_pinned_listed _ _ _ f hinj hlist,Matrix.det_fin_three]
  simp [f,Matrix.submatrix_apply,hubActive]

lemma det_hub_identity {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (M : Matrix (Option I) (Option I) K)
    (h : ∀ j, M none j = if none=j then 1 else 0) :
    M.det = (M.submatrix Option.some Option.some).det := by
  classical
  let e : I ⊕ PUnit.{1} ≃ Option I := (Equiv.optionEquivSumPUnit I).symm
  let A := M.submatrix Option.some Option.some
  let B : Matrix I PUnit.{1} K := fun i _ => M (some i) none
  have he : M.submatrix e e = Matrix.fromBlocks A B 0 1 := by
    ext i j
    rcases i with i|⟨⟩ <;> rcases j with j|⟨⟩ <;>
      simp [A,B,e,Matrix.submatrix_apply,Matrix.fromBlocks,h,Matrix.one_apply]
  rw [← Matrix.det_submatrix_equiv_self e M,he,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]

lemma normalize_hub {r s : ℕ} {K : Type*} [Field K]
    (base : Fin r × Fin s) (w : Fin r → Fin s → K) (h0 : w base.1 base.2=1) :
    ∃ C : Matrix (V r s) (V r s) K, ∀ x, (pinned (hot base) x C).det=(hub w x).det := by
  classical
  let A := hub w (hot base)
  let B := A.adjugate
  have hA : A.det=1 := (hub_hot_det w base).trans h0
  have hInv : A*B=1 := by
    change A*A.adjugate=1
    rw [Matrix.mul_adjugate,hA,one_smul]
  have hB : B.det=1 := by
    have h := congrArg Matrix.det hInv
    simpa only [Matrix.det_mul,Matrix.det_one,hA,one_mul] using h
  let D := hub w (fun i => !(hot base i)) * B
  let C := D.submatrix Option.some Option.some
  refine ⟨C,?_⟩
  intro x
  let M := hub w x * B
  have hrow : ∀ j, M none j=if none=j then 1 else 0 := by
    intro j
    have he : M none j=(A*B) none j := by
      simp only [M,A,Matrix.mul_apply,none_row]
    rw [he,hInv,Matrix.one_apply]
  have hRestricted : M.submatrix Option.some Option.some = pinned (hot base) x C := by
    ext i j
    by_cases hi : x i=hot base i
    · have he : M (some i) (some j) = (A*B) (some i) (some j) := by
        change (hub w x * B) (some i) (some j) =
          (hub w (hot base) * B) (some i) (some j)
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hub_row_congr w x (hot base) i a hi]
      simpa [Matrix.submatrix_apply,pinned,hi,hInv,Matrix.one_apply] using he
    · have hx : x i= !(hot base i) := by
        cases h : hot base i <;> cases hx : x i <;> simp_all
      have he : M (some i) (some j)=D (some i) (some j) := by
        change (hub w x * B) (some i) (some j) =
          (hub w (fun i => !(hot base i)) * B) (some i) (some j)
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hub_row_congr w x (fun i => !(hot base i)) i a hx]
      simpa [Matrix.submatrix_apply,pinned,hi,C] using he
  rw [← hRestricted,← det_hub_identity M hrow]
  simp only [M,Matrix.det_mul,hB,mul_one]

lemma menu_det {r s : ℕ} {K : Type*} [Field K] (base : Fin r × Fin s)
    (C : Matrix (V r s) (V r s) K) (allow : V r s → Bool → Bool)
    (I : Finset (Fin r)) (J : Finset (Fin s))
    (hm : ∀ e, Fits allow (hot e) ↔ e.1∈I ∧ e.2∈J)
    (hz : ∀ x, (¬∃ e : Fin r × Fin s, hot e=x) → (pinned (hot base) x C).det=0) :
    (permitted (hot base) C allow).det =
      ∑ i∈I, ∑ j∈J, (pinned (hot base) (hot (i,j)) C).det := by
  rw [det_rect base C allow hz]
  simp_rw [hm]
  exact rect_sum I J (fun i j => (pinned (hot base) (hot (i,j)) C).det)

def testPin {I : Type*} (x : I → Bool) : I → Bool → Bool :=
  fun i b => decide (b=x i)

lemma fits_testPin {I : Type*} (x y : I → Bool) : Fits (testPin x) y ↔ y=x := by
  constructor
  · intro h
    funext i
    exact of_decide_eq_true (h i)
  · rintro rfl i
    simp [testPin]

lemma forward {r s d : ℕ} {K : Type*} [Field K] (base : Fin r × Fin s)
    (G : Finset (Fin r × Fin s))
    (C : Fin d → Matrix (V r s) (V r s) K)
    (h : ∀ allow : V r s → Bool → Bool,
      (∃ l, (permitted (hot base) (C l) allow).det ≠ 0) ↔
        ∃ e∈G, Fits allow (hot e)) :
    ∃ w : Fin r → Fin s → Fin d → K, ∀ (I : Finset (Fin r)) (J : Finset (Fin s)),
      (∃ l : Fin d, (∑ i∈I, ∑ j∈J, w i j l) ≠ 0) ↔
        ∃ e∈G, e.1∈I ∧ e.2∈J := by
  classical
  have hz (l : Fin d) (x : V r s → Bool) (hn : ¬∃ e : Fin r × Fin s, hot e=x) :
      (pinned (hot base) x (C l)).det=0 := by
    by_contra hne
    have hp : (permitted (hot base) (C l) (testPin x)).det ≠ 0 := by
      change (permitted (hot base) (C l) (fun i b => decide (b=x i))).det ≠ 0
      rwa [permitted_single_pin]
    obtain ⟨e,he,hfit⟩ := (h (testPin x)).mp ⟨l,hp⟩
    exact hn ⟨e,(fits_testPin x (hot e)).mp hfit⟩
  refine ⟨fun i j l => (pinned (hot base) (hot (i,j)) (C l)).det, ?_⟩
  intro I J
  let allow : V r s → Bool → Bool := fun x b =>
    if b then Sum.elim (fun i => decide (i∈I)) (fun j => decide (j∈J)) x else true
  have hm (e : Fin r × Fin s) : Fits allow (hot e) ↔ e.1∈I ∧ e.2∈J := axis_allow I J e
  have hd (l : Fin d) := menu_det base (C l) allow I J hm (hz l)
  simp_rw [← hd]
  simpa only [hm] using h allow

def norm {r s d : ℕ} {K : Type*} [Field K] (base : Fin r × Fin s)
    (w : Fin r → Fin s → Fin d → K) (p : Fin d) (i : Fin r) (j : Fin s) (l : Fin d) : K :=
  if l=p then (w base.1 base.2 p)⁻¹ * w i j p
  else w i j l + ((1-w base.1 base.2 l)*(w base.1 base.2 p)⁻¹)*w i j p

lemma normalize {r s d : ℕ} {K : Type*} [Field K] (base : Fin r × Fin s)
    (w : Fin r → Fin s → Fin d → K) (p : Fin d) (hp : w base.1 base.2 p ≠ 0)
    (I : Finset (Fin r)) (J : Finset (Fin s)) :
    (∃ l : Fin d, (∑ i∈I, ∑ j∈J, norm base w p i j l) ≠ 0) ↔
      ∃ l : Fin d, (∑ i∈I, ∑ j∈J, w i j l) ≠ 0 := by
  let W := fun l => ∑ i∈I, ∑ j∈J, w i j l
  let N := fun l => ∑ i∈I, ∑ j∈J, norm base w p i j l
  let b := w base.1 base.2 p
  have h₁ : N p = b⁻¹ * W p := by
    dsimp [N,W,b]
    simp [norm, Finset.mul_sum]
  have h₂ (l : Fin d) (hl : l≠p) :
      N l = W l + ((1-w base.1 base.2 l)*b⁻¹)*W p := by
    dsimp [N,W,b]
    simp only [norm, if_neg hl, Finset.mul_sum, Finset.sum_add_distrib]
  change (∃ l, N l≠0) ↔ ∃ l, W l≠0
  constructor
  · rintro ⟨l,hl⟩
    by_contra! hn
    apply hl
    by_cases he : l=p
    · subst l; simp [h₁,hn]
    · simp [h₂ l he,hn]
  · rintro ⟨l,hl⟩
    by_contra! hn
    have hb : b ≠ 0 := hp
    have hpivot : W p=0 := by
      have he := hn p
      rw [h₁] at he
      exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero hb)
    apply hl
    by_cases he : l=p
    · subst l; exact hpivot
    · simpa [h₂ l he,hpivot] using hn l

lemma norm_base {r s d : ℕ} {K : Type*} [Field K] (base : Fin r × Fin s)
    (w : Fin r → Fin s → Fin d → K) (p : Fin d) (hp : w base.1 base.2 p ≠ 0)
    (l : Fin d) : norm base w p base.1 base.2 l = 1 := by
  by_cases he : l=p
  · subst l
    simp [norm,hp]
  · simp only [norm,if_neg he]
    rw [mul_assoc, inv_mul_cancel₀ hp, mul_one]
    ring

lemma reverse {r s d : ℕ} {K : Type*} [Field K] (base : Fin r × Fin s)
    (G : Finset (Fin r × Fin s)) (hbase : base∈G)
    (w : Fin r → Fin s → Fin d → K)
    (h : ∀ (I : Finset (Fin r)) (J : Finset (Fin s)),
      (∃ l : Fin d, (∑ i∈I, ∑ j∈J, w i j l) ≠ 0) ↔
        ∃ e∈G, e.1∈I ∧ e.2∈J) :
    ∃ C : Fin d → Matrix (V r s) (V r s) K, ∀ allow : V r s → Bool → Bool,
      (∃ l, (permitted (hot base) (C l) allow).det ≠ 0) ↔
        ∃ e∈G, Fits allow (hot e) := by
  classical
  have hex := (h {base.1} {base.2}).mpr ⟨base,hbase,by simp,by simp⟩
  obtain ⟨p,hp⟩ : ∃ l, w base.1 base.2 l≠0 := by simpa using hex
  let u := norm base w p
  have hExist (l : Fin d) := normalize_hub base (fun i j => u i j l) (norm_base base w p hp l)
  let C := fun l => (hExist l).choose
  have hv (l : Fin d) (x : V r s → Bool) :
      (pinned (hot base) x (C l)).det = (hub (fun i j => u i j l) x).det :=
    (hExist l).choose_spec x
  have hzero (l : Fin d) (x : V r s → Bool) (hn : ¬∃ e : Fin r × Fin s, hot e=x) :
      (pinned (hot base) x (C l)).det = 0 := by
    rw [hv]
    by_contra hp'
    exact hn (hub_nonzero_is_hot (fun i j => u i j l) x hp')
  have hw (l : Fin d) (e : Fin r × Fin s) :
      (pinned (hot base) (hot e) (C l)).det = u e.1 e.2 l :=
    (hv l (hot e)).trans (hub_hot_det (fun i j => u i j l) e)
  refine ⟨C,?_⟩
  intro allow
  let I := leftMenu allow
  let J := rightMenu allow
  have hm (e : Fin r × Fin s) : Fits allow (hot e) ↔ e.1∈I ∧ e.2∈J :=
    fits_iff_menus allow e
  have hsum (l : Fin d) : (permitted (hot base) (C l) allow).det =
      ∑ i∈I, ∑ j∈J, u i j l := by
    rw [menu_det base (C l) allow I J hm (hzero l)]
    simp_rw [hw]
  simp_rw [hsum,hm]
  exact (normalize base w p hp I J).trans (h I J)

end PEqualNP.Outside.L_lib_2617_aux

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_2617 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (r s p d : Nat), Nat.Prime p →
  ∀ (G : Finset (Fin r × Fin s)) (base : Fin r × Fin s), base ∈ G →
    let V := Sum (Fin r) (Fin s)
    let hot := fun (e : Fin r × Fin s) (v : V) =>
      Sum.elim (fun i => decide (i = e.1)) (fun j => decide (j = e.2)) v
    (∃ C : Fin d → Matrix V V (ZMod p), ∀ allow : V → Bool → Bool,
      (∃ l : Fin d, Matrix.det (fun i j : V =>
        (if allow i (hot base i) then (if i = j then 1 else 0) else 0) +
        (if allow i (!(hot base i)) then C l i j else 0)) ≠ 0) ↔
        ∃ e ∈ G, ∀ i, allow i (hot e i) = true) ↔
    ∃ w : Fin r → Fin s → Fin d → ZMod p, ∀ (I : Finset (Fin r)) (J : Finset (Fin s)),
      (∃ l : Fin d, (∑ i ∈ I, ∑ j ∈ J, w i j l) ≠ 0) ↔
        ∃ e ∈ G, e.1 ∈ I ∧ e.2 ∈ J) := by
  intro r s p d hp G base hbase V hot
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let decV : DecidableEq V := inferInstance
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have hhot : hot = @PEqualNP.Outside.L_lib_2617_aux.hot r s := by
    funext e x
    cases x with
    | inl i => by_cases h : i=e.1 <;> simp [hot,PEqualNP.Outside.L_lib_2617_aux.hot,h]
    | inr j => by_cases h : j=e.2 <;> simp [hot,PEqualNP.Outside.L_lib_2617_aux.hot,h]
  rw [hhot]
  have hMatrix (C : Matrix V V (ZMod p)) (allow : V → Bool → Bool) :
      (fun i j : V =>
        (if allow i (PEqualNP.Outside.L_lib_2617_aux.hot base i) then (if i=j then 1 else 0) else 0) +
        (if allow i (!(PEqualNP.Outside.L_lib_2617_aux.hot base i)) then C i j else 0)) =
      @PEqualNP.Outside.L_lib_2617_aux.permitted V (ZMod p) decV inferInstance
        (PEqualNP.Outside.L_lib_2617_aux.hot base) C allow := by
    apply Matrix.ext
    intro i j
    by_cases h₁ : allow i (PEqualNP.Outside.L_lib_2617_aux.hot base i) = true <;>
      by_cases h₂ : allow i (!(PEqualNP.Outside.L_lib_2617_aux.hot base i)) = true <;>
      by_cases h₃ : i=j <;>
        simp [PEqualNP.Outside.L_lib_2617_aux.permitted,h₁,h₂,h₃]
  have hd (C : Matrix V V (ZMod p)) (allow : V → Bool → Bool) :
      @Matrix.det V (fun a b => Classical.propDecidable (a=b)) inferInstance (ZMod p)
        (ZMod.commRing p)
        (fun i j : V =>
          (if allow i (PEqualNP.Outside.L_lib_2617_aux.hot base i) then (if i=j then 1 else 0) else 0) +
          (if allow i (!(PEqualNP.Outside.L_lib_2617_aux.hot base i)) then C i j else 0)) =
      @Matrix.det V decV inferInstance (ZMod p) (ZMod.instField p).toCommRing
        (@PEqualNP.Outside.L_lib_2617_aux.permitted V (ZMod p) decV inferInstance
          (PEqualNP.Outside.L_lib_2617_aux.hot base) C allow) := by
    have hdec : (fun a b : V => Classical.propDecidable (a=b)) = decV := by
      funext a b
      exact Subsingleton.elim _ _
    rw [hMatrix,hdec] <;> rfl
  constructor
  · rintro ⟨C,h⟩
    apply PEqualNP.Outside.L_lib_2617_aux.forward (K := ZMod p) base G C
    intro allow
    apply Iff.trans ?_ (h allow)
    simp_rw [hd]
  · rintro ⟨w,h⟩
    obtain ⟨C,hC⟩ := PEqualNP.Outside.L_lib_2617_aux.reverse (K := ZMod p) base G hbase w h
    refine ⟨C,?_⟩
    intro allow
    simp_rw [hd]
    exact hC allow
