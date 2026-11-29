import Mathlib.Data.Nat.Dist
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.CongrExclamation
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_meta_61189_aux

open Finset
open scoped BigOperators Classical

def med (a b d : ℕ) := max (min a b) (min (max a b) d)
def maj (a b d : Bool) := (a && b) || (a && d) || (b && d)
def sm {C : Type*} (a b d : C → ℕ) (j : C) := med (a j) (b j) (d j)
def wm {I : Type*} (x y z : I → Bool) (i : I) := maj (x i) (y i) (z i)
def Stable {C I : Type*} (R : (C → ℕ) → (I → Bool) → Prop) :=
  ∀ a b d x y z, R a x → R b y → R d z → R (sm a b d) (wm x y z)
def Tape {C I : Type*} (T : (I → Bool) → Prop) :=
  ∃ A B : (C → ℕ) → (I → Bool) → Prop, Stable A ∧ Stable B ∧
    ∀ x y, (∃ s, A s x ∧ B s y) ↔ T x ∧ x = y
def Ordered {C I : Type*} (ax : I → Option C) (f : I → Bool) (j : C) (x y : I → Bool) :=
  ∀ i, ax i = some j → (xor (x i) (f i)).toNat ≤ (xor (y i) (f i)).toNat
def Blocks {C I : Type*} (T : (I → Bool) → Prop) :=
  ∃ (ax : I → Option C) (f : I → Bool),
    (∀ i, ax i = none → ∀ x y, T x → T y → x i = y i) ∧
    ∀ j x y, T x → T y → Ordered ax f j x y ∨ Ordered ax f j y x

def distance {C : Type*} [Fintype C] (a b : C → ℕ) := ∑ j, Nat.dist (a j) (b j)

theorem distance_zero {C : Type*} [Fintype C] {a b : C → ℕ} (h : distance a b = 0) : a = b := by
  funext j
  apply Nat.eq_of_dist_eq_zero
  have le := Finset.single_le_sum (f := fun i => Nat.dist (a i) (b i)) (fun i _ => Nat.zero_le _) (mem_univ j)
  exact Nat.eq_zero_of_le_zero (le.trans_eq h)

theorem between_dist {C : Type*} [Fintype C] (a b t : C → ℕ) :
    distance a (sm a b t) + distance (sm a b t) b = distance a b := by
  simp only [distance,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [sm,med,Nat.dist]
  omega

theorem separating {C I : Type*} [Fintype C] {R : (C → ℕ) → (I → Bool) → Prop}
    (stable : Stable R) (single : ∀ a x y, R a x → R a y → x = y) (i : I)
    (both : ∃ a b x y, R a x ∧ R b y ∧ x i = false ∧ y i = true) :
    ∃ j : C, ∃ flip : Bool, ∀ s t x y, R s x → R t y → s j ≤ t j →
      (xor (x i) flip).toNat ≤ (xor (y i) flip).toNat := by
  classical
  let P (n : ℕ) := ∃ a b x y, R a x ∧ R b y ∧ x i = false ∧ y i = true ∧ distance a b = n
  have hit : ∃ n, P n := by
    obtain ⟨a,b,x,y,ha,hb,hx,hy⟩ := both
    exact ⟨_,a,b,x,y,ha,hb,hx,hy,rfl⟩
  obtain ⟨a,b,x,y,ha,hb,hx,hy,hmin⟩ := Nat.find_spec hit
  have diff : ∃ j, a j ≠ b j := by
    by_contra! no
    have eq := funext no
    obtain rfl := eq
    have hxy := congrFun (single _ _ _ ha hb) i
    simp [hx,hy] at hxy
  obtain ⟨j,hj⟩ := diff
  have clamp (t z) (ht : R t z) : med (a j) (b j) (t j) = if z i then b j else a j := by
    have r := stable a b t x y z ha hb ht
    have hz : wm x y z i = z i := by simp [wm,maj,hx,hy]
    have sum := between_dist a b t
    cases hi : z i with
    | false =>
      have le := Nat.find_min' hit (show P (distance (sm a b t) b) from
        ⟨_,_,_,_,r,hb,hz.trans hi,hy,rfl⟩)
      have zero : distance a (sm a b t) = 0 := by omega
      change sm a b t j = a j
      exact congrFun (distance_zero zero).symm j
    | true =>
      have le := Nat.find_min' hit (show P (distance a (sm a b t)) from
        ⟨_,_,_,_,ha,r,hx,hz.trans hi,rfl⟩)
      have zero : distance (sm a b t) b = 0 := by omega
      exact congrFun (distance_zero zero) j
  refine ⟨j,decide (b j < a j),?_⟩
  intro s t u v hs ht order
  have cs := clamp s u hs
  have ct := clamp t v ht
  by_cases orient : b j < a j <;> cases hu : u i <;> cases hv : v i <;>
    simp [orient,hu,hv,med] at cs ct ⊢ <;> omega

theorem blocks_of_tape {C I : Type*} [Fintype C] {T : (I → Bool) → Prop}
    (tape : Tape (C := C) T) : Blocks (C := C) T := by
  classical
  obtain ⟨A,B,sa,sb,diag⟩ := tape
  let R := fun s x => A s x ∧ B s x
  have sr : Stable R := fun a b d x y z h1 h2 h3 =>
    ⟨sa _ _ _ _ _ _ h1.1 h2.1 h3.1,sb _ _ _ _ _ _ h1.2 h2.2 h3.2⟩
  have one : ∀ s x y, R s x → R s y → x = y :=
    fun s x y h1 h2 => ((diag x y).mp ⟨s,h1.1,h2.2⟩).2
  have realize (x) (h : T x) : ∃ s, R s x := (diag x x).mpr ⟨h,rfl⟩
  have axes (i : I) : ∃ (ax : Option C) (f : Bool),
      (ax = none → ∀ x y, T x → T y → x i = y i) ∧
      ∀ j, ax = some j → ∀ a b x y, R a x → R b y → a j ≤ b j →
        (xor (x i) f).toNat ≤ (xor (y i) f).toNat := by
    by_cases constant : ∀ x y, T x → T y → x i = y i
    · exact ⟨none,false,fun _ => constant,by simp⟩
    · push_neg at constant
      obtain ⟨x,y,hx,hy,diff⟩ := constant
      obtain ⟨a,ha⟩ := realize x hx
      obtain ⟨b,hb⟩ := realize y hy
      have both : ∃ a b x y, R a x ∧ R b y ∧ x i = false ∧ y i = true := by
        cases xx : x i <;> cases yy : y i <;> simp [xx,yy] at diff
        · exact ⟨a,b,x,y,ha,hb,xx,yy⟩
        · exact ⟨b,a,y,x,hb,ha,yy,xx⟩
      obtain ⟨j,f,h⟩ := separating sr one i both
      exact ⟨some j,f,by simp,fun j' eq => Option.some.inj eq ▸ h⟩
  choose ax f hnone monotone using axes
  refine ⟨ax,f,hnone,?_⟩
  intro j x y hx hy
  obtain ⟨a,ha⟩ := realize x hx
  obtain ⟨b,hb⟩ := realize y hy
  rcases le_total (a j) (b j) with ab | ba
  · exact Or.inl fun i hi => monotone i j hi a b x y ha hb ab
  · exact Or.inr fun i hi => monotone i j hi b a y x hb ha ba

section Ranks

variable {C I : Type*} [Fintype I] (ax : I → Option C) (f : I → Bool)

noncomputable def ones (j : C) (x : I → Bool) : Finset I :=
  univ.filter fun i => ax i = some j ∧ xor (x i) (f i) = true

theorem member (j : C) (x : I → Bool) (i : I) :
    i ∈ ones ax f j x ↔ ax i = some j ∧ xor (x i) (f i) = true := by simp [ones]

theorem ordered_subset {j : C} {x y : I → Bool} (h : Ordered ax f j x y) :
    ones ax f j x ⊆ ones ax f j y := by
  intro i hi
  obtain ⟨pin,bit⟩ := (member ax f j x i).mp hi
  apply (member ax f j y i).mpr
  refine ⟨pin,?_⟩
  have ord := h i pin
  rw [bit] at ord
  cases yy : xor (y i) (f i) <;> simp_all

theorem middle_set {j : C} (x y z : I → Bool) (xy : ones ax f j x ⊆ ones ax f j y)
    (yz : ones ax f j y ⊆ ones ax f j z) :
    ones ax f j (wm x y z) = ones ax f j y := by
  classical
  ext i
  simp only [member]
  by_cases h : ax i = some j
  · have p : xor (x i) (f i) = true → xor (y i) (f i) = true :=
      fun hi => ((member ax f j y i).mp (xy ((member ax f j x i).mpr ⟨h,hi⟩))).2
    have q : xor (y i) (f i) = true → xor (z i) (f i) = true :=
      fun hi => ((member ax f j z i).mp (yz ((member ax f j y i).mpr ⟨h,hi⟩))).2
    simp only [h,true_and,wm,maj]
    cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> cases hf : f i <;> simp_all
  · simp [h]

theorem majority12 {x y z : I → Bool} : wm x y z = wm y x z := by
  funext i
  simp only [wm,maj]
  cases x i <;> cases y i <;> cases z i <;> rfl

theorem majority23 {x y z : I → Bool} : wm x y z = wm x z y := by
  funext i
  simp only [wm,maj]
  cases x i <;> cases y i <;> cases z i <;> rfl

theorem inclusion_of_size {j : C} {x y : I → Bool}
    (cmp : Ordered ax f j x y ∨ Ordered ax f j y x)
    (size : (ones ax f j x).card ≤ (ones ax f j y).card) : ones ax f j x ⊆ ones ax f j y := by
  rcases cmp with h | h
  · exact ordered_subset ax f h
  · exact (Finset.eq_of_subset_of_card_le (ordered_subset ax f h) size).ge

theorem median_size {T : (I → Bool) → Prop}
    (comp : ∀ j x y, T x → T y → Ordered ax f j x y ∨ Ordered ax f j y x)
    (j : C) {x y z : I → Bool} (hx : T x) (hy : T y) (hz : T z) :
    (ones ax f j (wm x y z)).card = med (ones ax f j x).card (ones ax f j y).card (ones ax f j z).card := by
  let r := fun u => (ones ax f j u).card
  have sort (a b t : I → Bool) (ha : T a) (hb : T b) (ht : T t) (eq : wm a b t = wm x y z)
      (ab : r a ≤ r b) (bt : r b ≤ r t) : r (wm x y z) = r b := by
    rw [← eq]
    exact congrArg Finset.card (middle_set ax f a b t
      (inclusion_of_size ax f (comp j a b ha hb) ab) (inclusion_of_size ax f (comp j b t hb ht) bt))
  have h1 := sort x y z hx hy hz rfl
  have h2 := sort x z y hx hz hy majority23
  have h3 := sort y x z hy hx hz majority12
  have h4 := sort y z x hy hz hx (majority23.trans majority12)
  have h5 := sort z x y hz hx hy (majority12.trans majority23)
  have h6 := sort z y x hz hy hx (majority12.trans (majority23.trans majority12))
  change r (wm x y z) = med (r x) (r y) (r z)
  unfold med
  omega

end Ranks

theorem glue {C W : Type*} [Fintype C] {T : W → Prop} (wordMed : W → W → W → W)
    (close : ∀ x y z, T x → T y → T z → T (wordMed x y z))
    (nonempty : ∃ x, T x) (r : W → C → ℕ)
    (rankMed : ∀ x y z, T x → T y → T z → ∀ j, r (wordMed x y z) j = med (r x j) (r y j) (r z j))
    (s : C → ℕ) (unary : ∀ j, ∃ x, T x ∧ r x j = s j)
    (pairs : ∀ i j, ∃ x, T x ∧ r x i = s i ∧ r x j = s j) :
    ∃ x, T x ∧ ∀ j, r x j = s j := by
  classical
  let ok (A : Finset C) (x : W) := T x ∧ ∀ i ∈ A, r x i = s i
  have build (A : Finset C) : (∃ x, ok A x) ∧ ∀ j, ∃ x, ok A x ∧ r x j = s j := by
    induction A using Finset.induction_on with
    | empty =>
      simp only [ok,Finset.notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
      exact ⟨nonempty,unary⟩
    | @insert i A _ ih =>
      obtain ⟨a,ha,ai⟩ := ih.2 i
      have grow (w) (hw : ok A w) (wi : r w i = s i) : ok (insert i A) w := by
        exact ⟨hw.1,fun j hj => (mem_insert.mp hj).elim (fun he => he ▸ wi) (hw.2 j)⟩
      refine ⟨⟨a,grow a ha ai⟩,?_⟩
      intro j
      obtain ⟨b,hb,bj⟩ := ih.2 j
      obtain ⟨t,ht,ti,tj⟩ := pairs i j
      let w := wordMed a b t
      have rm := rankMed a b t ha.1 hb.1 ht
      have ei : r w i = s i := by rw [show r w i = _ from rm i,ai,ti]; unfold med; omega
      have ej : r w j = s j := by rw [show r w j = _ from rm j,bj,tj]; unfold med; omega
      refine ⟨w,grow w ⟨close _ _ _ ha.1 hb.1 ht,?_⟩ ei,ej⟩
      intro q hq
      rw [show r w q = _ from rm q,ha.2 q hq,hb.2 q hq]
      unfold med
      omega
  obtain ⟨w,hw⟩ := (build univ).1
  exact ⟨w,hw.1,fun j => hw.2 j (mem_univ j)⟩

section Encoding

variable {c k : ℕ}

def MedianRank (T : (Fin k → Bool) → Prop) (r : (Fin k → Bool) → Fin c → Fin (k+1)) :=
  ∀ x y z, T x → T y → T z → ∀ j,
    (r (wm x y z) j).val = med (r x j).val (r y j).val (r z j).val

def Decodes (ax : Fin k → Option (Fin c)) (cut : Fin k → ℕ) (base : Fin k → Bool)
    (s : Fin c → Fin (k+1)) (x : Fin k → Bool) :=
  ∀ i, (ax i = none → x i = base i) ∧ ∀ j, ax i = some j →
    x i = (if (s j).val < cut i then base i else !(base i))

theorem unique_decode {ax : Fin k → Option (Fin c)} {cut base s} {x y : Fin k → Bool}
    (hx : Decodes ax cut base s x) (hy : Decodes ax cut base s y) : x = y := by
  funext i
  cases h : ax i with
  | none => exact ((hx i).1 h).trans ((hy i).1 h).symm
  | some j => exact ((hx i).2 j h).trans ((hy i).2 j h).symm

theorem encoding {T : (Fin k → Bool) → Prop} (x0 : Fin k → Bool) (h0 : T x0)
    (ax : Fin k → Option (Fin c)) (f : Fin k → Bool)
    (fixed : ∀ i, ax i = none → ∀ x y, T x → T y → x i = y i)
    (comp : ∀ j x y, T x → T y → Ordered ax f j x y ∨ Ordered ax f j y x) :
    ∃ (r : (Fin k → Bool) → Fin c → Fin (k+1)) (cut : Fin k → ℕ) (base : Fin k → Bool),
      MedianRank T r ∧ ∀ x, T x → Decodes ax cut base (r x) x := by
  classical
  let r (x : Fin k → Bool) (j : Fin c) : Fin (k+1) :=
    ⟨(ones ax f j x).card,Nat.lt_succ_of_le (by simpa using card_le_univ (ones ax f j x))⟩
  let high (i : Fin k) (j : Fin c) (n : ℕ) :=
    ∃ w, T w ∧ xor (w i) (f i) = true ∧ (r w j).val = n
  let threshold (i : Fin k) (j : Fin c) := if h : ∃ n, high i j n then Nat.find h else k+1
  let cut (i : Fin k) := (ax i).elim 0 (threshold i)
  let base (i : Fin k) := if ax i = none then x0 i else f i
  have below (x) (hx : T x) (i j) (pin : ax i = some j) :
      (r x j).val < threshold i j ↔ xor (x i) (f i) = false := by
    by_cases existsHigh : ∃ n, high i j n
    · simp only [threshold,dif_pos existsHigh]
      obtain ⟨w,hw,on,least⟩ := Nat.find_spec existsHigh
      constructor
      · intro short
        cases bit : xor (x i) (f i) with
        | false => rfl
        | true =>
          have le := Nat.find_min' existsHigh (show high i j (r x j).val from ⟨x,hx,bit,rfl⟩)
          omega
      · intro off
        by_contra! le
        have wy := inclusion_of_size ax f (comp j w x hw hx) (least.trans_le le)
        have wx := ((member ax f j x i).mp (wy ((member ax f j w i).mpr ⟨pin,on⟩))).2
        simp [off] at wx
    · simp only [threshold,dif_neg existsHigh,Fin.is_lt,true_iff]
      cases bit : xor (x i) (f i) with
      | false => rfl
      | true => exact (existsHigh ⟨_,x,hx,bit,rfl⟩).elim
  refine ⟨r,cut,base,fun _ _ _ hx hy hz j => median_size ax f comp j hx hy hz,?_⟩
  intro x hx i
  constructor
  · intro h
    simpa [base,h] using fixed i h x x0 hx h0
  · intro j h
    have test := below x hx i j h
    simp only [cut,base,h,Option.elim_some,reduceCtorEq,if_false]
    by_cases under : (r x j).val < threshold i j
    · have b := test.mp under
      cases xx : x i <;> cases ff : f i <;> simp_all
    · have b : xor (x i) (f i) ≠ false := fun h => under (test.mpr h)
      cases xx : x i <;> cases ff : f i <;> simp_all

def Certified (T : (Fin k → Bool) → Prop) :=
  ∃ (rank : (Fin k → Bool) → Fin c → Fin (k+1)) (axis : Fin k → Option (Fin c))
      (cut : Fin k → ℕ) (base : Fin k → Bool), MedianRank T rank ∧
    ∀ x y, (∃ s : Fin c → Fin (k+1),
      (∀ j, ∃ w, T w ∧ rank w j = s j) ∧
      (∀ u v, ∃ w, T w ∧ rank w u = s u ∧ rank w v = s v) ∧
      ∀ i, (axis i = none → x i = base i ∧ y i = base i) ∧
        (∀ j, axis i = some j →
          let b := if (s j).val < cut i then base i else !(base i)
          x i = b ∧ y i = b)) ↔ T x ∧ x = y

theorem from_blocks {T : (Fin k → Bool) → Prop} (existsT : ∃ x, T x)
    (close : ∀ x y z, T x → T y → T z → T (wm x y z)) (blocks : Blocks (C := Fin c) T) :
    Tape (C := Fin c) T ∧ Certified (c := c) T := by
  classical
  obtain ⟨x0,h0⟩ := existsT
  obtain ⟨ax,f,fixed,comp⟩ := blocks
  obtain ⟨r,cut,base,median,decode⟩ := encoding x0 h0 ax f fixed comp
  constructor
  · let R (s : Fin c → ℕ) (x : Fin k → Bool) := T x ∧ ∀ j, s j = (r x j).val
    have stable : Stable R := by
      intro a b d x y z hx hy hz
      refine ⟨close _ _ _ hx.1 hy.1 hz.1,?_⟩
      intro j
      rw [sm,hx.2,hy.2,hz.2,median _ _ _ hx.1 hy.1 hz.1]
    refine ⟨R,R,stable,stable,?_⟩
    intro x y
    constructor
    · rintro ⟨s,hx,hy⟩
      have same : r x = r y := funext fun j => Fin.ext ((hx.2 j).symm.trans (hy.2 j))
      exact ⟨hx.1,unique_decode (same ▸ decode x hx.1) (decode y hy.1)⟩
    · rintro ⟨hx,rfl⟩
      exact ⟨fun j => (r x j).val,⟨hx,fun _ => rfl⟩,⟨hx,fun _ => rfl⟩⟩
  · refine ⟨r,ax,cut,base,median,?_⟩
    intro x y
    constructor
    · rintro ⟨s,unary,pairs,bits⟩
      have one (j) : ∃ w, T w ∧ (r w j).val = (s j).val := by
        obtain ⟨w,hw,h⟩ := unary j
        exact ⟨w,hw,congrArg Fin.val h⟩
      have two (i j) : ∃ w, T w ∧ (r w i).val = (s i).val ∧ (r w j).val = (s j).val := by
        obtain ⟨w,hw,hi,hj⟩ := pairs i j
        exact ⟨w,hw,congrArg Fin.val hi,congrArg Fin.val hj⟩
      obtain ⟨w,hw,all⟩ := glue wm close ⟨x0,h0⟩ (fun u j => (r u j).val) median (fun j => (s j).val) one two
      have eq : r w = s := funext fun j => Fin.ext (all j)
      have dw : Decodes ax cut base s w := eq ▸ decode w hw
      have dx : Decodes ax cut base s x := fun i => ⟨fun h => ((bits i).1 h).1,fun j h => ((bits i).2 j h).1⟩
      have dy : Decodes ax cut base s y := fun i => ⟨fun h => ((bits i).1 h).2,fun j h => ((bits i).2 j h).2⟩
      exact ⟨unique_decode dw dx ▸ hw,unique_decode dx dy⟩
    · rintro ⟨hx,rfl⟩
      refine ⟨r x,fun j => ⟨x,hx,rfl⟩,fun i j => ⟨x,hx,rfl,rfl⟩,?_⟩
      intro i
      have hi := decode x hx i
      exact ⟨fun h => ⟨hi.1 h,hi.1 h⟩,fun j h => ⟨hi.2 j h,hi.2 j h⟩⟩

end Encoding

end PEqualNP.Outside.L_meta_61189_aux

open PEqualNP.Outside.L_meta_61189_aux

theorem PEqualNP.Outside.L_meta_61189 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ c k : Nat, let C := Fin c
  let I := Fin k
  let W := I → Bool
  let S := C → Nat
  let D := Fin (k+1)
  let med := fun a b d : Nat => max (min a b) (min (max a b) d)
  let sm := fun (a b d : S) j => med (a j) (b j) (d j)
  let wm := fun (a b d : W) i => (a i && b i) || (a i && d i) || (b i && d i)
  let stable := fun (H : S → W → Prop) => ∀ a b d x y z,
    H a x → H b y → H d z → H (sm a b d) (wm x y z)
  ∀ T : W → Prop, (∃ x, T x) → (∀ x y z, T x → T y → T z → T (wm x y z)) →
    let accepts := ∃ A B : S → W → Prop, stable A ∧ stable B ∧
      ∀ x y, (∃ s, A s x ∧ B s y) ↔ T x ∧ x = y
    let blocks := ∃ (axis : I → Option C) (flip : I → Bool),
      (∀ i, axis i = none → ∀ x y, T x → T y → x i = y i) ∧
      ∀ j x y, T x → T y →
        let le := fun (u v : W) => ∀ i, axis i = some j →
          (xor (u i) (flip i)).toNat ≤ (xor (v i) (flip i)).toNat
        le x y ∨ le y x
    (accepts ↔ blocks) ∧ (blocks →
      ∃ (rank : W → C → D) (axis : I → Option C) (cut : I → Nat) (base : I → Bool),
        (∀ x y z, T x → T y → T z → ∀ j,
          (rank (wm x y z) j).val = med (rank x j).val (rank y j).val (rank z j).val) ∧
        ∀ x y, (∃ s : C → D,
          (∀ j, ∃ w, T w ∧ rank w j = s j) ∧
          (∀ u v, ∃ w, T w ∧ rank w u = s u ∧ rank w v = s v) ∧
          ∀ i, (axis i = none → x i = base i ∧ y i = base i) ∧
            (∀ j, axis i = some j →
              let b := if (s j).val < cut i then base i else !(base i)
              x i = b ∧ y i = b)) ↔ T x ∧ x = y)) := by
  classical
  intro c k C I W S D median smed wmed stable T nonempty closed accepts blocks
  have fromB := from_blocks (c := c) nonempty closed
  refine ⟨⟨fun a => blocks_of_tape (C := C) a,fun b => (fromB b).1⟩,?_⟩
  intro b
  obtain ⟨r,ax,cut,base,mr,recover⟩ := (fromB b).2
  refine ⟨r,ax,cut,base,mr,?_⟩
  intro x y
  convert recover x y using 1 <;> congr! <;> dsimp only <;> split_ifs <;> simp_all
