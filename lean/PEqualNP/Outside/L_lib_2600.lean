import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2600.Proof

open Finset
open scoped BigOperators

variable {V K : Type*} {r s : ℕ}

abbrev Vert (r s : ℕ) := Fin r ⊕ Fin s
abbrev Edge (r s : ℕ) := Fin r × Fin s
abbrev Rows (V K : Type*) := V → Bool → V → K

def chooseRows (A : Rows V K) (sel : V → Bool) : Matrix V V K :=
  fun i j => A i (sel i) j

def Allowed (allow : V → Bool → Bool) (sel : V → Bool) : Prop :=
  ∀ i, allow i (sel i) = true

def permitRows [AddCommMonoid K] (A : Rows V K) (allow : V → Bool → Bool) : Matrix V V K :=
  fun i j => ∑ b : Bool, if allow i b = true then A i b j else 0

def hot (e : Edge r s) : Vert r s → Bool :=
  Sum.elim (fun i => decide (i = e.1)) (fun j => decide (j = e.2))

@[simp] theorem hot_left (e : Edge r s) (i : Fin r) : hot e (Sum.inl i) = true ↔ i=e.1 := by
  simp [hot]

@[simp] theorem hot_right (e : Edge r s) (j : Fin s) : hot e (Sum.inr j) = true ↔ j=e.2 := by
  simp [hot]

theorem hot_injective : Function.Injective (hot (r := r) (s := s)) := by
  intro e f he
  apply Prod.ext
  · have h : hot e (Sum.inl e.1) = true := (hot_left e e.1).mpr rfl
    rw [he] at h
    exact (hot_left f e.1).mp h
  · have h : hot e (Sum.inr e.2) = true := (hot_right e e.2).mpr rfl
    rw [he] at h
    exact (hot_right f e.2).mp h

theorem det_permit [Fintype V] [DecidableEq V] [CommRing K]
    (A : Rows V K) (allow : V → Bool → Bool) :
    (permitRows A allow).det =
      ∑ sel : V → Bool, @ite K (Allowed allow sel) (Classical.propDecidable _)
        (chooseRows A sel).det 0 := by
  classical
  let g (i : V) (b : Bool) : V → K := if allow i b = true then A i b else 0
  have h : (permitRows A allow : V → V → K) = fun i => ∑ b : Bool, g i b := by
    funext i j
    simp only [permitRows,Finset.sum_apply]
    apply sum_congr rfl
    intro b _
    by_cases hb : allow i b = true <;> simp [g,hb]
  rw [Matrix.det, h]
  change Matrix.detRowAlternating.toMultilinearMap (fun i => ∑ b : Bool, g i b) = _
  rw [MultilinearMap.map_sum]
  apply sum_congr rfl
  intro sel _
  by_cases hs : Allowed allow sel
  · have he : (fun i => g i (sel i)) = chooseRows A sel := by
      funext i j
      change (if allow i (sel i) = true then A i (sel i) else 0) j = A i (sel i) j
      rw [ite_eq_left (hs i)]
    rw [ite_eq_left hs,he]
    rfl
  · rw [ite_eq_right hs]
    unfold Allowed at hs
    push Not at hs
    obtain ⟨i,hi⟩ := hs
    exact Matrix.det_eq_zero_of_row_eq_zero i (fun j => by simp [g,hi])

noncomputable def pick (allow : V → Bool → Bool) [Fintype V] : Finset V :=
  by classical exact univ.filter (fun i => allow i true = true ∧ ∀ j, j ≠ i → allow j false = true)

private theorem pick_iff [Fintype V] (allow : V → Bool → Bool) [DecidableEq V] (i : V) :
    i ∈ pick allow ↔ ∀ j, allow j (decide (j=i)) = true := by
  classical
  simp only [pick,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨h,all⟩ j
    by_cases hj : j=i
    · subst j; simpa using h
    · simpa [hj] using all j hj
  · intro h
    exact ⟨by simpa using h i,fun j hj => by simpa [hj] using h j⟩

noncomputable def eligibleLeft (allow : Vert r s → Bool → Bool) : Finset (Fin r) :=
  pick (fun i => allow (Sum.inl i))

noncomputable def eligibleRight (allow : Vert r s → Bool → Bool) : Finset (Fin s) :=
  pick (fun j => allow (Sum.inr j))

theorem allowed_iff_eligible (allow : Vert r s → Bool → Bool) (e : Edge r s) :
    Allowed allow (hot e) ↔ e.1 ∈ eligibleLeft allow ∧ e.2 ∈ eligibleRight allow := by
  rw [eligibleLeft,eligibleRight,pick_iff,pick_iff]
  constructor
  · intro h
    exact ⟨fun i => h (Sum.inl i),fun j => h (Sum.inr j)⟩
  · rintro ⟨l,r⟩ (i|j)
    · exact l i
    · exact r j

theorem permission_rectangle [CommRing K] (A : Rows (Vert r s) K) (allow : Vert r s → Bool → Bool)
    (zero : ∀ sel, (¬ ∃ e, sel = hot e) → (chooseRows A sel).det = 0) :
    (permitRows A allow).det =
      ∑ i ∈ eligibleLeft allow, ∑ j ∈ eligibleRight allow, (chooseRows A (hot (i,j))).det := by
  classical
  rw [det_permit]
  let f (sel : Vert r s → Bool) :=
    if Allowed allow sel then (chooseRows A sel).det else 0
  change (∑ sel, f sel) = _
  calc
    _ = ∑ sel ∈ univ.image (hot (r := r) (s := s)), f sel := by
      symm
      apply sum_subset (subset_univ _)
      intro sel _ h
      simp only [mem_image,mem_univ,true_and] at h
      simp [f,zero sel (fun ⟨e,he⟩ => h ⟨e,he.symm⟩)]
    _ = ∑ e : Edge r s, f (hot e) := sum_image (fun _ _ _ _ eq => hot_injective eq)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [f,allowed_iff_eligible]
      calc
        _ = ∑ i : Fin r, if i ∈ eligibleLeft allow then
            (∑ j ∈ eligibleRight allow, (chooseRows A (hot (i,j))).det) else 0 := by
          apply sum_congr rfl
          intro i _
          by_cases hi : i ∈ eligibleLeft allow
          · simp only [hi,true_and,ite_true]
            rw [← sum_filter,filter_mem_eq_inter,univ_inter]
          · simp [hi]
        _ = _ := by rw [← sum_filter,filter_mem_eq_inter,univ_inter]

def FitsDet [CommRing K] (A : Rows (Vert r s) K)
    (G : Finset (Edge r s)) : Prop :=
  ∀ allow : Vert r s → Bool → Bool, (permitRows A allow).det ≠ 0 ↔ ∃ e ∈ G, Allowed allow (hot e)

def Rectangles [AddCommMonoid K] (w : Fin r → Fin s → K) (G : Finset (Edge r s)) : Prop :=
  ∀ (I : Finset (Fin r)) (J : Finset (Fin s)),
    (∑ i ∈ I, ∑ j ∈ J, w i j) ≠ 0 ↔ ∃ e ∈ G, e.1 ∈ I ∧ e.2 ∈ J

private def pinned (sel : V → Bool) (i : V) (b : Bool) : Bool :=
  decide (b = sel i)

private theorem pinned_rows [AddCommMonoid K] (A : Rows V K) (sel : V → Bool) :
    permitRows A (pinned sel) = chooseRows A sel := by
  ext i j
  simp [pinned,permitRows,chooseRows]

private theorem pinned_allowed (sel t : V → Bool) : Allowed (pinned sel) t ↔ t=sel := by
  simp [pinned,Allowed,funext_iff]

private def rectAllow (I : Finset (Fin r)) (J : Finset (Fin s)) : Vert r s → Bool → Bool
  | Sum.inl i, true => decide (i ∈ I)
  | Sum.inr j, true => decide (j ∈ J)
  | _, false => true

private theorem rect_left (I : Finset (Fin r)) (J : Finset (Fin s)) :
    eligibleLeft (rectAllow I J) = I := by
  ext i
  simp [eligibleLeft,pick,rectAllow]

private theorem rect_right (I : Finset (Fin r)) (J : Finset (Fin s)) :
    eligibleRight (rectAllow I J) = J := by
  ext j
  simp [eligibleRight,pick,rectAllow]

theorem weights_of_fits [CommRing K] {A : Rows (Vert r s) K} {G : Finset (Edge r s)}
    (fit : FitsDet A G) :
    Rectangles (fun i j => (chooseRows A (hot (i,j))).det) G := by
  intro I J
  have zero (sel : Vert r s → Bool) (hs : ¬ ∃ e, sel = hot e) :
      (chooseRows A sel).det = 0 := by
    have pin := fit (pinned sel)
    rw [pinned_rows] at pin
    by_contra ne
    obtain ⟨e,_,ha⟩ := pin.mp ne
    exact hs ⟨e,((pinned_allowed sel (hot e)).mp ha).symm⟩
  have h := fit (rectAllow I J)
  simp only [permission_rectangle A _ zero,allowed_iff_eligible,rect_left,rect_right] at h
  exact h

end PEqualNP.Outside.L_lib_2600.Proof

namespace PEqualNP.Outside.L_lib_2600.Proof

open Finset Matrix
open scoped BigOperators

variable {V K : Type*} [CommRing K] {r s : ℕ}

def unitRow [DecidableEq V] (i : V) : V → K :=
  fun j => if i=j then 1 else 0

def hubNeg (b : Fin r) : Vert r s → K :=
  Sum.elim (fun x => if x=b then 0 else -1) (fun _ => 0)

def weighted (w : Fin r → Fin s → K) (i : Fin r) : Vert r s → K :=
  Sum.elim (fun _ => 0) (w i)

def rawRows (b : Fin r) (w : Fin r → Fin s → K) : Rows (Vert r s) K
  | Sum.inl i, false => if i=b then hubNeg b else unitRow (Sum.inl i)
  | Sum.inl i, true => weighted w i
  | Sum.inr j, false => unitRow (Sum.inr j)
  | Sum.inr _, true => unitRow (Sum.inl b)

private theorem sum_basis [Fintype V] [DecidableEq V] (c : V → K) (j : V) :
    (∑ i, c i * unitRow i j) = c j := by
  classical
  refine (sum_eq_single j ?_ (by simp)).trans ?_
  · intro i _ ne
    simp [unitRow,ne]
  · simp [unitRow]

private theorem diag_combo [Fintype V] [DecidableEq V] (d c : V → K)
    (σ : Equiv.Perm V) (j : V) :
    (∑ i, c i • ((Matrix.diagonal d).submatrix σ id) i) j = c (σ.symm j) * d j := by
  classical
  rw [Finset.sum_apply]
  refine (sum_eq_single (σ.symm j) ?_ (by simp)).trans ?_
  · intro i _ hij
    have ne : σ i ≠ j := fun eq => hij (σ.injective (eq.trans (σ.apply_symm_apply j).symm))
    simp [Matrix.submatrix_apply,Matrix.diagonal_apply_ne _ ne]
  · simp [Matrix.submatrix_apply]

private def canonical (b i : Fin r) (j : Fin s) (w : Fin r → Fin s → K) :
    Matrix (Vert r s) (Vert r s) K :=
  fun v => if v = Sum.inl b then weighted w i
    else if v = Sum.inr j then unitRow (Sum.inl b) else unitRow v

private theorem canonical_det (b i : Fin r) (j : Fin s) (w : Fin r → Fin s → K) :
    (canonical b i j w).det = -w i j := by
  classical
  let t : Vert r s := Sum.inr j
  let a : Vert r s := Sum.inl b
  have atNe : a ≠ t := Sum.inl_ne_inr
  let σ := Equiv.swap a t
  let d (v : Vert r s) : K := if v=t then w i j else 1
  let D := (Matrix.diagonal d).submatrix σ id
  let c (v : Vert r s) : K := if v=a then 1 else
    Sum.elim (fun _ => 0) (fun q => if q=j then 0 else w i q) v
  have cA : c a = 1 := by simp [c]
  have combo : (∑ v, c v • D v) = weighted w i := by
    funext v
    change (∑ v, c v • ((Matrix.diagonal d).submatrix σ id) v) v = weighted w i v
    rw [diag_combo]
    rcases v with k | k
    · by_cases hk : k=b
      · subst k
        simp [σ,a,t,c,d,weighted]
      · have ne : (Sum.inl k : Vert r s) ≠ a := fun he => hk (Sum.inl.inj he)
        have nt : (Sum.inl k : Vert r s) ≠ t := Sum.inl_ne_inr
        simp [σ,Equiv.swap_apply_of_ne_of_ne ne nt,c,d,ne,nt,weighted]
    · by_cases hk : k=j
      · subst k
        simp [σ,a,t,c,d,weighted]
      · have ne : (Sum.inr k : Vert r s) ≠ a := Sum.inr_ne_inl
        have nt : (Sum.inr k : Vert r s) ≠ t := fun he => hk (Sum.inr.inj he)
        simp [σ,Equiv.swap_apply_of_ne_of_ne ne nt,c,d,ne,nt,weighted,hk]
  have board : canonical b i j w = D.updateRow a (weighted w i) := by
    ext v z
    by_cases hv : v=a
    · subst v
      simp [canonical,a]
    · by_cases ht : v=t
      · subst v
        by_cases hz : a=z
        · subst z
          simp [canonical,D,σ,d,a,t,unitRow]
        · simp [canonical,D,σ,d,a,t,unitRow,hz]
      · by_cases hz : v=z
        · subst z
          simp [canonical,D,σ,d,a,t,Equiv.swap_apply_of_ne_of_ne hv ht,unitRow,hv,ht]
        · simp [canonical,D,σ,d,a,t,Equiv.swap_apply_of_ne_of_ne hv ht,unitRow,hv,ht,hz]
  calc
    (canonical b i j w).det = D.det := by
      rw [board,← combo,Matrix.det_updateRow_sum,cA,one_smul]
    _ = -w i j := by
      change ((Matrix.diagonal d).submatrix σ id).det = -w i j
      rw [Matrix.det_permute,Matrix.det_diagonal]
      simp [σ,Equiv.Perm.sign_swap atNe,d]

private theorem raw_canonical_at_hub (b : Fin r) (j : Fin s) (w : Fin r → Fin s → K) :
    chooseRows (rawRows b w) (hot (b,j)) = canonical b b j w := by
  ext v z
  rcases v with k | k
  · by_cases hk : k=b <;> simp [canonical,chooseRows,rawRows,hot,hk]
  · by_cases hk : k=j <;> simp [canonical,chooseRows,rawRows,hot,hk]

theorem raw_det_hot (b i : Fin r) (j : Fin s) (w : Fin r → Fin s → K) :
    (chooseRows (rawRows b w) (hot (i,j))).det = -w i j := by
  classical
  by_cases hi : i=b
  · subst i
    rw [raw_canonical_at_hub,canonical_det]
  let a : Vert r s := Sum.inl b
  let t : Vert r s := Sum.inl i
  have atNe : a ≠ t := fun he => hi (Sum.inl.inj he).symm
  let σ := Equiv.swap a t
  let D := (canonical b i j w).submatrix σ id
  let c (v : Vert r s) : K := hubNeg b (σ v)
  have cA : c a = -1 := by simp [c,σ,a,t,hubNeg,hi]
  have combo : (∑ v, c v • D v) = hubNeg b := by
    funext z
    rw [Finset.sum_apply]
    calc
      _ = ∑ v, hubNeg b (σ v) * unitRow (σ v) z := by
        apply sum_congr rfl
        intro v _
        change hubNeg b (σ v) * canonical b i j w (σ v) z = _
        generalize he : σ v = q
        by_cases hq : q = a
        · rw [hq]
          simp [a,hubNeg]
        · by_cases hj : q = Sum.inr j
          · rw [hj]
            simp [hubNeg]
          · have hq' : q ≠ Sum.inl b := hq
            simp [canonical,hq',hj]
      _ = ∑ v, hubNeg b v * unitRow v z :=
        Fintype.sum_equiv σ _ _ (fun _ => rfl)
      _ = hubNeg b z := sum_basis _ _
  have board : chooseRows (rawRows b w) (hot (i,j)) = D.updateRow a (hubNeg b) := by
    ext v z
    rcases v with k | k
    · by_cases hb : k=b
      · subst k
        simp [chooseRows,rawRows,hot,a,Ne.symm hi]
      · by_cases ht : k=i
        · subst k
          simp [chooseRows,rawRows,hot,a,t,D,σ,canonical,hi]
        · have ha : (Sum.inl k : Vert r s) ≠ a := fun he => hb (Sum.inl.inj he)
          have hh : (Sum.inl k : Vert r s) ≠ t := fun he => ht (Sum.inl.inj he)
          simp [chooseRows,rawRows,hot,a,t,D,σ,canonical,hb,ht,ha,
            Equiv.swap_apply_of_ne_of_ne ha hh]
    · have ha : (Sum.inr k : Vert r s) ≠ a := Sum.inr_ne_inl
      have ht : (Sum.inr k : Vert r s) ≠ t := Sum.inr_ne_inl
      simp only [Matrix.updateRow_ne ha]
      change chooseRows (rawRows b w) (hot (i,j)) (Sum.inr k) z =
        canonical b i j w (σ (Sum.inr k)) z
      rw [show σ (Sum.inr k) = Sum.inr k from Equiv.swap_apply_of_ne_of_ne ha ht]
      by_cases hj : k=j <;> simp [chooseRows,rawRows,hot,canonical,hj]
  rw [board,← combo,Matrix.det_updateRow_sum,cA,smul_eq_mul]
  change (-1 : K) * ((canonical b i j w).submatrix σ id).det = -w i j
  rw [Matrix.det_permute,canonical_det]
  simp [σ,Equiv.Perm.sign_swap atNe]

private theorem raw_zero_no_left (b : Fin r) (w : Fin r → Fin s → K) (sel : Vert r s → Bool)
    (hn : ∀ i, sel (Sum.inl i) = false) : (chooseRows (rawRows b w) sel).det = 0 := by
  classical
  let D := chooseRows (rawRows b w) sel
  let c : Vert r s → K := hubNeg b
  let a : Vert r s := Sum.inl b
  have combo : (∑ v, c v • D v) = D a := by
    funext z
    rw [Finset.sum_apply]
    calc
      _ = ∑ v, c v * unitRow v z := by
        apply sum_congr rfl
        intro v _
        rcases v with i | j
        · by_cases hi : i=b <;> simp [D,c,hubNeg,chooseRows,rawRows,hn i,hi]
        · simp [c,hubNeg]
      _ = c z := sum_basis c z
      _ = D a z := by simp [D,c,a,hubNeg,chooseRows,rawRows,hn b]
  have hh := Matrix.det_updateRow_sum D a c
  rw [combo,Matrix.updateRow_eq_self] at hh
  simpa [c,hubNeg,a] using hh

private theorem raw_zero_no_right (b : Fin r) (w : Fin r → Fin s → K) (sel : Vert r s → Bool)
    (hn : ∀ j, sel (Sum.inr j) = false) : (chooseRows (rawRows b w) sel).det = 0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero (Sum.inl b)
  rintro (i|j)
  · by_cases hi : i=b
    · subst i
      cases hs : sel (Sum.inl b) <;> simp [chooseRows,rawRows,hs,hubNeg,weighted]
    · cases hs : sel (Sum.inl i) <;> simp [chooseRows,rawRows,hs,hi,unitRow,weighted]
  · simp [chooseRows,rawRows,hn j,unitRow]

private theorem raw_zero_two_right (b : Fin r) (w : Fin r → Fin s → K) (sel : Vert r s → Bool)
    {i j : Fin s} (ne : i≠j) (hi : sel (Sum.inr i) = true) (hj : sel (Sum.inr j) = true) :
    (chooseRows (rawRows b w) sel).det = 0 := by
  apply Matrix.det_zero_of_row_eq (i := Sum.inr i) (j := Sum.inr j) (fun eq => ne (Sum.inr.inj eq))
  funext v
  simp [chooseRows,rawRows,hi,hj]

private theorem raw_hub_only (b : Fin r) (w : Fin r → Fin s → K) (sel : Vert r s → Bool)
    {i : Fin r} (ne : i≠b) (hb : sel (Sum.inl b) = true) (hi : sel (Sum.inl i) = true) :
    (chooseRows (rawRows b w) sel).det = 0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero (Sum.inl i)
  rintro (k|k)
  · by_cases hk : k=b
    · subst k
      simp [chooseRows,rawRows,hb,weighted]
    · by_cases ht : k=i
      · subst k
        simp [chooseRows,rawRows,hi,weighted]
      · cases hs : sel (Sum.inl k) <;> simp [chooseRows,rawRows,hs,hk,ht,unitRow,weighted]
  · cases hs : sel (Sum.inr k) <;> simp [chooseRows,rawRows,hs,unitRow,ne.symm]

private theorem raw_zero_two_left (b : Fin r) (w : Fin r → Fin s → K) (sel : Vert r s → Bool)
    {i j : Fin r} (ne : i≠j) (hi : sel (Sum.inl i) = true) (hj : sel (Sum.inl j) = true) :
    (chooseRows (rawRows b w) sel).det = 0 := by
  by_cases hb : sel (Sum.inl b) = true
  · by_cases hbi : i=b
    · subst i
      exact raw_hub_only b w sel ne.symm hb hj
    · exact raw_hub_only b w sel hbi hb hi
  have hbi : i≠b := fun he => hb (he ▸ hi)
  have hbj : j≠b := fun he => hb (he ▸ hj)
  apply Matrix.det_zero_of_column_eq (i := Sum.inl i) (j := Sum.inl j) (fun eq => ne (Sum.inl.inj eq))
  rintro (k|k)
  · by_cases hk : k=b
    · subst k
      have hb' : sel (Sum.inl b) = false := Bool.eq_false_of_not_eq_true hb
      simp [chooseRows,rawRows,hb',hubNeg,hbi,hbj]
    · by_cases hki : k=i
      · subst k
        simp [chooseRows,rawRows,hi,weighted]
      · by_cases hkj : k=j
        · subst k
          simp [chooseRows,rawRows,hj,weighted]
        · cases hs : sel (Sum.inl k) <;>
            simp [chooseRows,rawRows,hs,hk,hki,hkj,unitRow,weighted]
  · cases hs : sel (Sum.inr k) <;>
      simp [chooseRows,rawRows,hs,unitRow,hbi.symm,hbj.symm]

theorem raw_zero_off_hot (b : Fin r) (w : Fin r → Fin s → K) (sel : Vert r s → Bool)
    (off : ¬ ∃ e, sel = hot e) : (chooseRows (rawRows b w) sel).det = 0 := by
  by_contra ne
  have lh : ∃ i, sel (Sum.inl i) = true := by
    by_contra! h
    exact ne (raw_zero_no_left b w sel (fun i => Bool.eq_false_of_not_eq_true (h i)))
  have rh : ∃ j, sel (Sum.inr j) = true := by
    by_contra! h
    exact ne (raw_zero_no_right b w sel (fun j => Bool.eq_false_of_not_eq_true (h j)))
  obtain ⟨i,hi⟩ := lh
  obtain ⟨j,hj⟩ := rh
  refine off ⟨(i,j),?_⟩
  funext v
  rcases v with k | k
  · by_cases he : k=i
    · subst k
      simpa [hot] using hi
    · have hz : sel (Sum.inl k) = false := Bool.eq_false_of_not_eq_true
        (fun hk => ne (raw_zero_two_left b w sel he hk hi))
      simpa [hot,he] using hz
  · by_cases he : k=j
    · subst k
      simpa [hot] using hj
    · have hz : sel (Sum.inr k) = false := Bool.eq_false_of_not_eq_true
        (fun hk => ne (raw_zero_two_right b w sel he hk hj))
      simpa [hot,he] using hz

theorem raw_fits_of_weights (b : Fin r) (w : Fin r → Fin s → K) (G : Finset (Edge r s))
    (hw : Rectangles w G) : FitsDet (rawRows b w) G := by
  intro allow
  rw [permission_rectangle _ _ (raw_zero_off_hot b w)]
  simp only [raw_det_hot,Finset.sum_neg_distrib,neg_ne_zero]
  simpa only [allowed_iff_eligible] using hw (eligibleLeft allow) (eligibleRight allow)

end PEqualNP.Outside.L_lib_2600.Proof

namespace PEqualNP.Outside.L_lib_2600.Normalize

variable {V K : Type*} [Fintype V] [DecidableEq V] [Field K]

def chosen (A : V → Bool → V → K) (word : V → Bool) : Matrix V V K :=
  fun i j => A i (word i) j

def allowed (A : V → Bool → V → K) (allow : V → Bool → Bool) : Matrix V V K :=
  fun i j => (if allow i false then A i false j else 0) +
    (if allow i true then A i true j else 0)

theorem normalize (A : V → Bool → V → K) (base : V → Bool)
    (baseNonzero : (chosen A base).det ≠ 0) :
    ∃ C : Matrix V V K, ∀ allow : V → Bool → Bool,
      let D : Matrix V V K := fun i j =>
        (if allow i (base i) then (if i = j then 1 else 0) else 0) +
        (if allow i (!(base i)) then C i j else 0)
      D.det ≠ 0 ↔ (allowed A allow).det ≠ 0 := by
  let B := chosen A base
  let F := chosen A fun i => !(base i)
  have determinantUnit : IsUnit B.det := isUnit_iff_ne_zero.mpr baseNonzero
  let C := F * B⁻¹
  refine ⟨C,fun allow => ?_⟩
  let T : V → K := fun i => if allow i (base i) then 1 else 0
  let S : V → K := fun i => if allow i (!(base i)) then 1 else 0
  have mix : allowed A allow = Matrix.diagonal T * B + Matrix.diagonal S * F := by
    ext i j
    simp only [Matrix.add_apply,Matrix.diagonal_mul,allowed,T,S,B,F,chosen]
    cases base i <;> by_cases w : allow i false <;> by_cases v : allow i true <;>
      simp [w,v,add_comm]
  have norm : allowed A allow * B⁻¹ = Matrix.diagonal T * 1 + Matrix.diagonal S * C := by
    rw [mix,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,B.mul_nonsing_inv determinantUnit]
  let D : Matrix V V K := fun i j =>
    (if allow i (base i) then (if i = j then 1 else 0) else 0) +
    (if allow i (!(base i)) then C i j else 0)
  have exactRows : D = allowed A allow * B⁻¹ := by
    rw [norm]
    ext i j
    simp only [D, Matrix.add_apply, Matrix.diagonal_mul,T,S]
    by_cases h : allow i (base i) <;> by_cases h' : allow i (!(base i)) <;>
      simp [h,h',Matrix.one_apply]
  change D.det ≠ 0 ↔ (allowed A allow).det ≠ 0
  rw [exactRows,Matrix.det_mul,mul_ne_zero_iff]
  exact ⟨And.left,fun h => ⟨h,(B.isUnit_nonsing_inv_det determinantUnit).ne_zero⟩⟩

end PEqualNP.Outside.L_lib_2600.Normalize

namespace PEqualNP.Outside.L_lib_2600.Proof

open PEqualNP.Outside.L_lib_2600

variable {V K : Type*} {r s : ℕ}

def selector [DecidableEq V] [AddMonoidWithOne K]
    (base : V → Bool) (C : Matrix V V K) (allow : V → Bool → Bool) : Matrix V V K :=
  fun i j =>
    (if allow i (base i) then (if i=j then 1 else 0) else 0) +
      (if allow i (!(base i)) then C i j else 0)

private def normalizedRows [DecidableEq V] [AddMonoidWithOne K]
    (base : V → Bool) (C : Matrix V V K) : Rows V K :=
  fun i b j => if b=base i then (if i=j then 1 else 0) else C i j

private theorem permit_normalized [DecidableEq V] [CommRing K]
    (base : V → Bool) (C : Matrix V V K) (allow : V → Bool → Bool) :
    permitRows (normalizedRows base C) allow = selector base C allow := by
  ext i j
  cases eq : base i <;> simp [permitRows,normalizedRows,selector,eq,add_comm]

private theorem normalize_permit [Field K]
    (A : Rows V K) (allow : V → Bool → Bool) :
    Normalize.allowed A allow = permitRows A allow := by
  ext i j
  simp [Normalize.allowed,permitRows,add_comm]

theorem exists_iff_rectangles [Field K] (G : Finset (Edge r s)) (base : Edge r s)
    (hb : base ∈ G) :
    (∃ C : Matrix (Vert r s) (Vert r s) K, ∀ allow : Vert r s → Bool → Bool,
      (selector (hot base) C allow).det ≠ 0 ↔ ∃ e ∈ G, Allowed allow (hot e)) ↔
      ∃ w : Fin r → Fin s → K, Rectangles w G := by
  constructor
  · rintro ⟨C,hC⟩
    have fit : FitsDet (normalizedRows (hot base) C) G := by
      intro allow
      rw [permit_normalized]
      exact hC allow
    exact ⟨_,weights_of_fits fit⟩
  · rintro ⟨w,hw⟩
    have baseWeight : w base.1 base.2 ≠ 0 := by
      have h := (hw {base.1} {base.2}).mpr ⟨base,hb,by simp,by simp⟩
      simpa using h
    let A := rawRows base.1 w
    have baseDet : (Normalize.chosen A (hot base)).det ≠ 0 := by
      change (chooseRows (rawRows base.1 w) (hot base)).det ≠ 0
      rcases base with ⟨i,j⟩
      simpa only [raw_det_hot,neg_ne_zero] using baseWeight
    obtain ⟨C,hC⟩ := Normalize.normalize A (hot base) baseDet
    refine ⟨C,fun allow => ?_⟩
    have hfit := raw_fits_of_weights base.1 w G hw allow
    have h := hC allow
    change (selector (hot base) C allow).det ≠ 0 ↔ (Normalize.allowed A allow).det ≠ 0 at h
    rw [normalize_permit] at h
    exact h.trans hfit

end PEqualNP.Outside.L_lib_2600.Proof

set_option maxHeartbeats 1500000 in
theorem PEqualNP.Outside.L_lib_2600 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (r s p : Nat), Nat.Prime p →
  ∀ (G : Finset (Fin r × Fin s)) (base : Fin r × Fin s), base ∈ G →
    let V := Sum (Fin r) (Fin s)
    let hot := fun (e : Fin r × Fin s) (v : V) =>
      Sum.elim (fun i => decide (i = e.1)) (fun j => decide (j = e.2)) v
    (∃ C : Matrix V V (ZMod p), ∀ allow : V → Bool → Bool,
      let D : Matrix V V (ZMod p) := fun i j =>
        (if allow i (hot base i) then (if i = j then 1 else 0) else 0) +
        (if allow i (!(hot base i)) then C i j else 0)
      Matrix.det D ≠ 0 ↔ ∃ e ∈ G, ∀ v, allow v (hot e v) = true) ↔
    ∃ w : Fin r → Fin s → ZMod p, ∀ (I : Finset (Fin r)) (J : Finset (Fin s)),
      (∑ i ∈ I, ∑ j ∈ J, w i j) ≠ 0 ↔ ∃ e ∈ G, e.1 ∈ I ∧ e.2 ∈ J) := by
  classical
  dsimp only
  intro r s p prime G base hb
  let _ : Fact (Nat.Prime p) := ⟨prime⟩
  let V := Fin r ⊕ Fin s
  let oldHot (e : Fin r × Fin s) : V → Bool :=
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    Sum.elim (fun i => decide (i=e.1)) (fun j => decide (j=e.2))
  let oldMatrix (C : Matrix V V (ZMod p)) (allow : V → Bool → Bool) : Matrix V V (ZMod p) :=
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    fun i j => (if allow i (oldHot base i) then (if i=j then 1 else 0) else 0) +
      (if allow i (!(oldHot base i)) then C i j else 0)
  let oldDE : DecidableEq V := fun i j => Classical.propDecidable (i=j)
  let newDE : DecidableEq V := fun i j => instDecidableEqSum i j
  have sameDE : oldDE = newDE := Subsingleton.elim _ _
  change (∃ C : Matrix V V (ZMod p), ∀ allow : V → Bool → Bool,
    @Matrix.det V oldDE _ (ZMod p) (ZMod.commRing p) (oldMatrix C allow) ≠ 0 ↔
      ∃ e ∈ G, ∀ v, allow v (oldHot e v) = true) ↔
      ∃ w : Fin r → Fin s → ZMod p, PEqualNP.Outside.L_lib_2600.Proof.Rectangles w G
  rw [sameDE]
  have sameHot : oldHot = PEqualNP.Outside.L_lib_2600.Proof.hot := by
    funext e v
    rcases v with i | j
    · by_cases h : i=e.1 <;> simp [oldHot,PEqualNP.Outside.L_lib_2600.Proof.hot,h]
    · by_cases h : j=e.2 <;> simp [oldHot,PEqualNP.Outside.L_lib_2600.Proof.hot,h]
  have sameMatrix (C : Matrix V V (ZMod p)) (allow : V → Bool → Bool) :
      oldMatrix C allow = PEqualNP.Outside.L_lib_2600.Proof.selector (oldHot base) C allow := by
    ext i j
    by_cases ha : allow i (oldHot base i) = true <;>
      by_cases hn : allow i (!(oldHot base i)) = true <;> by_cases he : i=j <;>
        simp [oldMatrix,PEqualNP.Outside.L_lib_2600.Proof.selector,ha,hn,he]
  simp_rw [sameMatrix,sameHot]
  exact PEqualNP.Outside.L_lib_2600.Proof.exists_iff_rectangles (K := ZMod p) G base hb
