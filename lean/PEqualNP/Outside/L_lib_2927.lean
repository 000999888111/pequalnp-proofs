import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2927
namespace Intact

abbrev Pair (k : Nat) := {p : Fin k × Fin k // p.1 < p.2}
abbrev Idx (k r : Nat) := Pair k × (Fin 2 × Fin 2) × Fin (r+1)

theorem idx_card (k r : Nat) : Fintype.card (Idx k r) = 4*(r+1)*k.choose 2 := by
  have hc : Fintype.card (Pair k) = k.choose 2 := by
    simpa [Pair,Fintype.card_subtype] using
      (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin k))))
  simp [Idx,hc]
  ring

def coord (s : Fin 3) (u : Fin 2) : ℚ :=
  if s.val = 2 then -1 else if s.val = u.val then 1 else 0

def area (c d : Fin 3) : ℚ := coord c 0 * coord d 1 - coord c 1 * coord d 0

theorem area_test (a b c : Fin 3) : area a b + area b c - area a c ≠ 0 ↔
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [area,coord,Fin.ext_iff]

theorem area_sum (g h : Fin 3 ≃ Fin 3) (s t : Fin 3) :
    (∑ u : Fin 2, ∑ v : Fin 2, coord s u * coord t v * area (g u.castSucc) (h v.castSucc)) =
      area (g s) (h t) := by
  have ec (p : Fin 3 ≃ Fin 3) (c : Fin 3) (u : Fin 2) :
      (∑ i : Fin 2, coord c i * coord (p i.castSucc) u) = coord (p c) u := by
    have all : ∑ k : Fin 3, coord (p k) u = 0 := by
      rw [p.sum_comp (fun j => coord j u)]
      fin_cases u <;> norm_num [Fin.sum_univ_three,coord]
    rw [Fin.sum_univ_three] at all
    have e0 : coord 0 0 = 1 ∧ coord 0 1 = 0 := by norm_num [coord]
    have e1 : coord 1 0 = 0 ∧ coord 1 1 = 1 := by norm_num [coord]
    have e2 : coord 2 0 = -1 ∧ coord 2 1 = -1 := by norm_num [coord]
    rw [Fin.sum_univ_two]
    change coord c 0 * coord (p 0) u + coord c 1 * coord (p 1) u = coord (p c) u
    rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl
    · rw [e0.1,e0.2]; ring
    · rw [e1.1,e1.2]; ring
    · rw [e2.1,e2.2]; linarith
  unfold area
  rw [← ec g s 0, ← ec g s 1, ← ec h t 0, ← ec h t 1]
  simp only [Fin.sum_univ_two]
  ring

noncomputable def erasePoly {k} (D : Finset (Fin k)) : Polynomial ℚ :=
  ∏ i ∈ D, (Polynomial.X - Polynomial.C (i.val : ℚ))

noncomputable def value {k} (D : Finset (Fin k)) (i : Fin k) : ℚ := (erasePoly D).eval (i.val : ℚ)

theorem value_nonzero {k} (D : Finset (Fin k)) (i : Fin k) : value D i ≠ 0 ↔ i ∉ D := by
  classical
  simp only [value,erasePoly,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
    Finset.prod_ne_zero_iff,sub_ne_zero]
  constructor
  · intro h hi
    exact h i hi rfl
  · intro h j hj eq
    have e : i.val = j.val := by exact_mod_cast eq
    exact h (Fin.ext e ▸ hj)

theorem moment {k r} (D : Finset (Fin k)) (hr : D.card ≤ r) (i : Fin k) :
    (∑ t : Fin (r+1), (erasePoly D).coeff t.val * (i.val : ℚ)^t.val) = value D i := by
  have deg : (erasePoly D).natDegree < r+1 := by
    rw [erasePoly, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]; omega
  rw [value,Polynomial.eval_eq_sum_range' deg]
  exact Fin.sum_univ_eq_sum_range (fun t => (erasePoly D).coeff t * (i.val : ℚ)^t) (r+1)

end Intact

namespace Intact

noncomputable def det {k} (r : Nat) (x : Fin k → Fin 3) (D : Finset (Fin k)) :
    (Idx k r → ℚ) →ₗ[ℚ] ℚ :=
  ∑ e : Pair k, ∑ u : Fin 2, ∑ v : Fin 2, ∑ t : Fin (r+1),
    (value D e.val.1 * value D e.val.2 * (coord (x e.val.1) u * coord (x e.val.2) v) *
      (erasePoly D).coeff t.val) • LinearMap.proj (R:=ℚ) (φ:=fun _ : Idx k r => ℚ) (e,(u,v),t)

def block {k r} (g : Fin k → (Fin 3 ≃ Fin 3)) (e : Pair k) (w : Fin k) :
    Idx k r → ℚ := fun p => if p.1=e then
      area (g e.val.1 p.2.1.1.castSucc) (g e.val.2 p.2.1.2.castSucc) * (w.val : ℚ)^p.2.2.val
    else 0

theorem block_spec {k r} (g : Fin k → (Fin 3 ≃ Fin 3)) (e : Pair k) (w : Fin k)
    (x : Fin k → Fin 3) (D : Finset (Fin k)) (hr : D.card ≤ r) :
    det r x D (block g e w) = value D e.val.1 * value D e.val.2 * value D w *
      area (g e.val.1 (x e.val.1)) (g e.val.2 (x e.val.2)) := by
  classical
  simp only [det, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul, block, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let f (u v : Fin 2) := coord (x e.val.1) u * coord (x e.val.2) v *
      area (g e.val.1 u.castSucc) (g e.val.2 v.castSucc)
  have inner (u v : Fin 2) :
      (∑ t : Fin (r+1), value D e.val.1 * value D e.val.2 *
        (coord (x e.val.1) u * coord (x e.val.2) v) * (erasePoly D).coeff t.val *
        (area (g e.val.1 u.castSucc) (g e.val.2 v.castSucc) * (w.val : ℚ)^t.val)) =
        (value D e.val.1 * value D e.val.2 * value D w) * f u v := by
    rw [← moment D hr w]
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    unfold f
    ring
  simp_rw [inner]
  rw [← area_sum (g e.val.1) (g e.val.2) (x e.val.1) (x e.val.2)]
  simp only [f, Finset.mul_sum]

noncomputable def arrow {k r} (g : Fin k → (Fin 3 ≃ Fin 3)) (i j w : Fin k) : Idx k r → ℚ :=
  if h : i < j then block g ⟨(i,j),h⟩ w
  else if h : j < i then -(block g ⟨(j,i),h⟩ w) else 0

theorem arrow_spec {k r} (g : Fin k → (Fin 3 ≃ Fin 3)) (i j w : Fin k)
    (x : Fin k → Fin 3) (D : Finset (Fin k)) (hr : D.card ≤ r) :
    det r x D (arrow g i j w) = value D i * value D j * value D w * area (g i (x i)) (g j (x j)) := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [arrow,h,block_spec g _ _ _ _ hr]
  · simp [arrow,area,mul_comm]
  · simp [arrow,h,not_lt.mpr h.le,block_spec g _ _ _ _ hr,area]
    ring

abbrev Tri (k : Nat) := Fin k × Fin k × Fin k

noncomputable def row {k r} (N : Finset (Fin k)) (g : Fin k → (Fin 3 ≃ Fin 3))
    (t : Tri k) : Idx k r → ℚ :=
  let (i,j,w) := t
  if i ∈ N ∧ j ∈ N ∧ w ∈ N then arrow g i j w + arrow g j w i - arrow g i w j else 0

theorem row_spec {k r} (N : Finset (Fin k)) (g : Fin k → (Fin 3 ≃ Fin 3)) (x : Fin k → Fin 3)
    (D : Finset (Fin k)) (hr : D.card ≤ r) (i j w : Fin k) :
    det r x D (row N g (i,j,w)) ≠ 0 ↔
      (i∈N ∧ j∈N ∧ w∈N) ∧ (i∉D ∧ j∉D ∧ w∉D) ∧
      (g i (x i) ≠ g j (x j) ∧ g j (x j) ≠ g w (x w) ∧ g i (x i) ≠ g w (x w)) := by
  by_cases h : i∈N ∧ j∈N ∧ w∈N
  · have he : det r x D (row N g (i,j,w)) =
        (value D i * value D j * value D w) *
        (area (g i (x i)) (g j (x j)) + area (g j (x j)) (g w (x w)) -
         area (g i (x i)) (g w (x w))) := by
      simp only [row,ite_eq_left h,map_sub,map_add,arrow_spec g _ _ _ _ _ hr]
      ring
    rw [he]
    simp [h,value_nonzero,area_test,and_assoc]
  · simp [row,h]

end Intact

namespace LinearPool

open Finset Submodule
open scoped Classical

theorem select {J R I Q : Type*} [Fintype I] [DecidableEq J] (V : Finset J)
    (row : J → R → (I → ℚ)) (det : Q → (I → ℚ) →ₗ[ℚ] ℚ) :
    ∃ P ⊆ V, P.card ≤ Fintype.card I ∧ ∀ q,
      (∃ j ∈ V, ∃ t, det q (row j t) ≠ 0) → ∃ j ∈ P, ∃ t, det q (row j t) ≠ 0 := by
  classical
  let xs : Set (I → ℚ) := {x | ∃ j ∈ V, ∃ t, row j t = x}
  obtain ⟨b,sub,sz,basis,_⟩ := exists_finset_span_eq_linearIndepOn ℚ xs
  have rep (z : b) : ∃ j ∈ V, ∃ t, row j t = z := sub z.property
  choose owner inside which realizes using rep
  let P := Finset.univ.image owner
  refine ⟨P, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨z,_,rfl⟩ := mem_image.mp hj
    exact inside z
  · have hcard : P.card ≤ b.card := (card_image_le.trans (by simp))
    have hamb := (span ℚ xs).finrank_le
    rw [sz] at hcard
    exact hcard.trans (by simpa using hamb)
  · rintro q ⟨j,hj,t,nz⟩
    by_contra! no
    have subker : span ℚ (↑b : Set (I → ℚ)) ≤ (det q).ker := by
      apply span_le.mpr
      intro z hz
      let u : b := ⟨z,hz⟩
      have ow : owner u ∈ P := mem_image.mpr ⟨u,mem_univ _,rfl⟩
      have eq := no (owner u) ow (which u)
      rw [realizes u] at eq
      exact eq
    have xmem : row j t ∈ xs := ⟨j,hj,t,rfl⟩
    apply nz
    rw [basis] at subker
    exact subker (subset_span xmem)

end LinearPool

namespace Intact

private theorem rowRainbow {k r : ℕ} (N : Finset (Fin k)) (g : Fin k → (Fin 3 ≃ Fin 3))
    (x : Fin k → Fin 3) (D : Finset (Fin k)) (hr : D.card ≤ r) :
    (∀ c : Fin 3, ∃ i ∈ N, i ∉ D ∧ g i (x i) = c) ↔
      ∃ t : Tri k, det r x D (row N g t) ≠ 0 := by
  constructor
  · intro rainbow
    obtain ⟨i,im,id,ic⟩ := rainbow 0
    obtain ⟨j,jm,jd,jc⟩ := rainbow 1
    obtain ⟨w,wm,wd,wc⟩ := rainbow 2
    refine ⟨(i,j,w), (row_spec N g x D hr i j w).mpr
      ⟨⟨im,jm,wm⟩,⟨id,jd,wd⟩,?_⟩⟩
    rw [ic,jc,wc]
    decide
  · rintro ⟨⟨i,j,w⟩,hn⟩ c
    obtain ⟨⟨im,jm,wm⟩,⟨id,jd,wd⟩,ij,jw,iw⟩ := (row_spec N g x D hr i j w).mp hn
    have tri : ∀ a b e c : Fin 3, a ≠ b → b ≠ e → a ≠ e → a=c ∨ b=c ∨ e=c := by decide
    obtain eq | eq | eq := tri _ _ _ c ij jw iw
    · exact ⟨i,im,id,eq⟩
    · exact ⟨j,jm,jd,eq⟩
    · exact ⟨w,wm,wd,eq⟩

theorem select (k m r : ℕ) (N : Fin m → Finset (Fin k))
    (g : Fin m → Fin k → (Fin 3 ≃ Fin 3)) (P : Finset (Fin m)) :
    ∃ S ⊆ P, S.card ≤ 4*(r+1)*k.choose 2 ∧ ∀ (x : Fin k → Fin 3) (D : Finset (Fin k)),
      D.card ≤ r → (∃ j ∈ P, ∀ c : Fin 3, ∃ i ∈ N j, i ∉ D ∧ g j i (x i)=c) →
        ∃ j ∈ S, ∀ c : Fin 3, ∃ i ∈ N j, i ∉ D ∧ g j i (x i)=c := by
  classical
  let f := fun j (t : Tri k) => row (r:=r) (N j) (g j) t
  let test := fun q : (Fin k → Fin 3) × Finset (Fin k) => det r q.1 q.2
  obtain ⟨S, sp, sc, hit⟩ := LinearPool.select P f test
  refine ⟨S,sp,by rwa [idx_card] at sc,?_⟩
  rintro x D hr ⟨j, jp, rainbow⟩
  obtain ⟨t, nz⟩ := (rowRainbow (N j) (g j) x D hr).mp rainbow
  obtain ⟨j', js, t', nz'⟩ := hit (x,D) ⟨j,jp,t,nz⟩
  exact ⟨j',js,(rowRainbow (N j') (g j') x D hr).mpr ⟨t',nz'⟩⟩

end Intact

namespace Peel

open Finset
open scoped Classical

private theorem witnesses {J Q : Type*} [DecidableEq J] (U : Finset J)
    (bad : Q → J → Prop) (K L : ℕ)
    (hit : ∀ V : Finset J, V ⊆ U → ∃ P ⊆ V, P.card ≤ K ∧
      ∀ q, (∃ j ∈ V, bad q j) → ∃ j ∈ P, bad q j) :
    ∃ S ⊆ U, S.card ≤ L*K ∧
      ∀ q j, j ∈ U → bad q j → j ∉ S → L ≤ (S.filter (bad q)).card := by
  classical
  induction L generalizing U with
  | zero => exact ⟨∅, empty_subset _, by simp, fun _ _ _ _ _ => Nat.zero_le _⟩
  | succ L ih =>
    obtain ⟨P, pu, pc, phit⟩ := hit U (Subset.rfl)
    obtain ⟨S, ssub, sc, sh⟩ := ih (U \ P)
      (fun V hv => hit V (hv.trans sdiff_subset))
    have su : S ⊆ U := ssub.trans sdiff_subset
    refine ⟨P ∪ S, union_subset pu su, ?_, ?_⟩
    · have hle := card_union_le P S
      rw [Nat.succ_mul]
      omega
    · intro q j ju good absent
      obtain ⟨jp,js⟩ := not_or.mp (fun hh => absent (mem_union.mpr hh))
      have more := sh q j (mem_sdiff.mpr ⟨ju, jp⟩) good js
      obtain ⟨z,zp,zgood⟩ := phit q ⟨j,ju,good⟩
      have zpos : 0 < (P.filter (bad q)).card :=
        card_pos.mpr ⟨z, mem_filter.mpr ⟨zp,zgood⟩⟩
      have dis : Disjoint (P.filter (bad q)) (S.filter (bad q)) :=
        disjoint_left.mpr (fun z hP hS => (mem_sdiff.mp (ssub (mem_filter.mp hS).1)).2
          (mem_filter.mp hP).1)
      rw [filter_union, card_union_of_disjoint dis]
      omega

theorem capped {J Q : Type*} [DecidableEq J] (U : Finset J)
    (bad : Q → J → Prop) (K L : ℕ)
    (hit : ∀ V : Finset J, V ⊆ U → ∃ P ⊆ V, P.card ≤ K ∧
      ∀ q, (∃ j ∈ V, bad q j) → ∃ j ∈ P, bad q j) :
    ∃ S ⊆ U, S.card ≤ L*K ∧ ∀ q (E : Finset J),
      min (L-E.card) (((U \ E).filter (bad q)).card) =
        min (L-E.card) (((S \ E).filter (bad q)).card) := by
  classical
  obtain ⟨S,su,sc,sh⟩ := witnesses U bad K L hit
  refine ⟨S,su,sc,?_⟩
  intro q E
  have incl : (S \ E).filter (bad q) ⊆ (U \ E).filter (bad q) := by
    intro j h
    obtain ⟨m,g⟩ := mem_filter.mp h
    obtain ⟨s,e⟩ := mem_sdiff.mp m
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨su s,e⟩,g⟩
  by_cases rev : (U \ E).filter (bad q) ⊆ (S \ E).filter (bad q)
  · rw [Subset.antisymm rev incl]
  · obtain ⟨j,hu,hn⟩ := Finset.not_subset.mp rev
    obtain ⟨hue,g⟩ := mem_filter.mp hu
    obtain ⟨ju,je⟩ := mem_sdiff.mp hue
    have enough := sh q j ju g (fun js => hn (mem_filter.mpr ⟨mem_sdiff.mpr ⟨js,je⟩,g⟩))
    have cover : S.filter (bad q) ⊆ (S \ E).filter (bad q) ∪ E := by
      intro a ha
      obtain ⟨sa,ga⟩ := mem_filter.mp ha
      by_cases h : a ∈ E
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨sa,h⟩,ga⟩)
    have after := (card_le_card cover).trans (card_union_le _ _)
    have larger := card_le_card incl
    omega

end Peel

namespace Support

open scoped Classical

variable {k m : Nat}

abbrev C := Fin 3

def Bad (N : Fin m → Finset (Fin k)) (g : Fin m → Fin k → C ≃ C)
    (hole : Fin m → Fin k → Option C) (x : Fin k → C) (D : Finset (Fin k)) (j : Fin m) : Prop :=
  ∀ c, ∃ i ∈ N j, i ∉ D ∧ hole j i ≠ some (x i) ∧ g j i (x i) = c

def Fits (N : Fin m → Finset (Fin k)) (g : Fin m → Fin k → C ≃ C)
    (hole : Fin m → Fin k → Option C) (j : Fin m) (T : Finset (Fin k)) (z : T → C) : Prop :=
  T ⊆ N j ∧ (∀ i : T, hole j i.val ≠ some (z i)) ∧ Function.Surjective (fun i : T => g j i.val (z i))

theorem witness (N : Fin m → Finset (Fin k)) (g : Fin m → Fin k → C ≃ C)
    (hole : Fin m → Fin k → Option C) (x : Fin k → C) (D : Finset (Fin k)) (j : Fin m)
    (h : Bad N g hole x D j) : ∃ T : Finset (Fin k), T.card = 3 ∧
      (∀ i ∈ T, i ∉ D) ∧ Fits N g hole j T (fun t => x t.val) := by
  classical
  choose f hN hD hh hColor using h
  let T := Finset.univ.image f
  have hinj : Function.Injective f := fun c d he => by rw [← hColor c, ← hColor d, he]
  have hv (c : C) : f c ∈ T := Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩
  have rep {i : Fin k} (hi : i ∈ T) : ∃ c, f c = i := by
    obtain ⟨c,_,hc⟩ := Finset.mem_image.mp hi
    exact ⟨c,hc⟩
  refine ⟨T, by simp [T,Finset.card_image_of_injective _ hinj], ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨c,rfl⟩ := rep hi
    exact hD c
  · intro i hi
    obtain ⟨c,rfl⟩ := rep hi
    exact hN c
  · rintro ⟨i,hi⟩
    obtain ⟨c,rfl⟩ := rep hi
    exact hh c
  · exact fun c => ⟨⟨f c, hv c⟩, hColor c⟩

theorem badOfFits (N : Fin m → Finset (Fin k)) (g : Fin m → Fin k → C ≃ C)
    (hole : Fin m → Fin k → Option C) (x : Fin k → C) (D T : Finset (Fin k)) (j : Fin m)
    (hd : ∀ i ∈ T, i ∉ D) (hf : Fits N g hole j T (fun t => x t.val)) : Bad N g hole x D j := by
  intro c
  obtain ⟨i,hi⟩ := hf.2.2 c
  exact ⟨i, hf.1 i.property, hd i i.property, hf.2.1 i, hi⟩

theorem select (N : Fin m → Finset (Fin k)) (g : Fin m → Fin k → C ≃ C)
    (hole : Fin m → Fin k → Option C) (P : Finset (Fin m)) (R : Finset (Finset (Fin k)))
    (h3 : ∀ T ∈ R, T.card = 3) :
    ∃ H ⊆ P, H.card ≤ 27 * R.card ∧ ∀ T ∈ R, ∀ z : T → C,
      (∃ j ∈ P, Fits N g hole j T z) → ∃ j ∈ H, Fits N g hole j T z := by
  classical
  let Q := (t : ↥R) × (t.val → C)
  let cert (q : Q) := ∃ j ∈ P, Fits N g hole j q.1.val q.2
  let Z : Finset Q := Finset.univ.filter cert
  have good (q : Z) : cert q.val := (Finset.mem_filter.mp q.property).2
  let get (q : Z) : Fin m := (good q).choose
  have sel (q : Z) := (good q).choose_spec
  let H := Z.attach.image get
  have nc : Fintype.card Q = 27 * R.card := by
    change Fintype.card ((t : ↥R) × (t.val → C)) = _
    rw [Fintype.card_sigma]
    have sz (t : ↥R) : Fintype.card (t.val → C) = 27 := by
      simp [C, h3 t t.property]
    simp [sz,Nat.mul_comm]
  refine ⟨H, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hj
    exact (sel q).1
  · calc
      H.card ≤ Z.attach.card := Finset.card_image_le
      _ = Z.card := Finset.card_attach
      _ ≤ Fintype.card Q := Finset.card_le_univ _
      _ = _ := nc
  · intro T hT z hz
    let q : Q := ⟨⟨T,hT⟩,z⟩
    let v : Z := ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩
    exact ⟨get v, Finset.mem_image.mpr ⟨v,Finset.mem_attach _ _,rfl⟩,(sel v).2⟩

end Support

namespace Support
open scoped Classical

abbrev Query (k r : Nat) := (Fin k → C) × { D : Finset (Fin k) // D.card ≤ r }

theorem pool (k m r : Nat) (X : Finset (Fin k)) (N : Fin m → Finset (Fin k))
    (g : Fin m → Fin k → C ≃ C) (hole : Fin m → Fin k → Option C)
    (clear : ∀ j, ∀ i ∈ N j, i ∉ X → hole j i = none)
    (P : Finset (Fin m))
    (intact : ∃ I ⊆ P, I.card ≤ 4*(r+1)*k.choose 2 ∧ ∀ (x : Fin k → C) (D : Finset (Fin k)),
      D.card ≤ r → (∃ j ∈ P, ∀ c, ∃ i ∈ N j \ X, i ∉ D ∧ g j i (x i)=c) →
      ∃ j ∈ I, ∀ c, ∃ i ∈ N j \ X, i ∉ D ∧ g j i (x i)=c) :
    ∃ H ⊆ P, H.card ≤ min (27*k.choose 3) (4*(r+1)*k.choose 2 + 27*(k.choose 3-(k-X.card).choose 3)) ∧
      ∀ q : Query k r, (∃ j ∈ P, Bad N g hole q.1 q.2.val j) → ∃ j ∈ H, Bad N g hole q.1 q.2.val j := by
  classical
  let all := (Finset.univ : Finset (Fin k)).powersetCard 3
  let away := ((Finset.univ : Finset (Fin k)) \ X).powersetCard 3
  have ca : all.card = k.choose 3 := by simp [all,Finset.card_powersetCard]
  have cw : away.card = (k-X.card).choose 3 := by
    simp [away,Finset.card_powersetCard,Finset.card_sdiff_of_subset (Finset.subset_univ X)]
  have incl : away ⊆ all := Finset.powersetCard_mono (Finset.subset_univ _)
  have h3 (T : Finset (Fin k)) (h : T ∈ all) : T.card=3 := (Finset.mem_powersetCard.mp h).2
  by_cases hle : 27*k.choose 3 ≤ 4*(r+1)*k.choose 2+27*(k.choose 3-(k-X.card).choose 3)
  · rw [min_eq_left hle]
    obtain ⟨H,sub,card,keep⟩ := select N g hole P all h3
    refine ⟨H,sub,by simpa only [ca] using card,?_⟩
    rintro ⟨x,D,hr⟩ ⟨j,hj,bad⟩
    obtain ⟨T,sz,hd,hf⟩ := witness N g hole x D j bad
    obtain ⟨j',hj',hf'⟩ := keep T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,sz⟩) _ ⟨j,hj,hf⟩
    exact ⟨j',hj',badOfFits N g hole x D T j' hd hf'⟩
  · rw [min_eq_right (by omega)]
    obtain ⟨I,hi,ci,cover⟩ := intact
    obtain ⟨E,he,ce,keep⟩ := select N g hole P (all \ away) (fun t ht => h3 t (Finset.mem_sdiff.mp ht).1)
    refine ⟨I ∪ E,Finset.union_subset hi he,?_,?_⟩
    · have hce : E.card ≤ 27*(k.choose 3-(k-X.card).choose 3) := by
        simpa only [Finset.card_sdiff_of_subset incl, ca, cw] using ce
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add ci hce)
    · rintro ⟨x,D,hr⟩ ⟨j,hj,bad⟩
      obtain ⟨T,sz,hd,hf⟩ := witness N g hole x D j bad
      have hall : T ∈ all := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,sz⟩
      by_cases ht : T ∈ away
      · have havoid := (Finset.mem_powersetCard.mp ht).1
        have hc (c : C) : ∃ i ∈ N j \ X, i ∉ D ∧ g j i (x i) = c := by
          obtain ⟨i,ic⟩ := hf.2.2 c
          exact ⟨i,Finset.mem_sdiff.mpr ⟨hf.1 i.property,(Finset.mem_sdiff.mp (havoid i.property)).2⟩,
            hd _ i.property,ic⟩
        obtain ⟨j',hj',hs⟩ := cover x D hr ⟨j,hj,hc⟩
        refine ⟨j',Finset.mem_union_left _ hj',fun c => ?_⟩
        obtain ⟨i,hi,hd',hc'⟩ := hs c
        obtain ⟨hn,hx⟩ := Finset.mem_sdiff.mp hi
        exact ⟨i,hn,hd',by simp [clear j' i hn hx],hc'⟩
      · obtain ⟨j',hj',hf'⟩ := keep T (Finset.mem_sdiff.mpr ⟨hall,ht⟩) _ ⟨j,hj,hf⟩
        exact ⟨j',Finset.mem_union_right _ hj',badOfFits N g hole x D T j' hd hf'⟩

end Support

end PEqualNP.Outside.L_lib_2927

open PEqualNP.Outside.L_lib_2927

theorem PEqualNP.Outside.L_lib_2927 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k m r L : Nat),
  let I := Fin k
  let J := Fin m
  let C := Fin 3
  ∀ (X : Finset I) (N : J → Finset I) (g : J → I → (C ≃ C))
    (hole : J → I → Option C),
    (∀ j, ∀ i ∈ N j, i ∉ X → hole j i = none) →
    let bad := fun (x : I → C) (D : Finset I) (j : J) =>
      ∀ c : C, ∃ i ∈ N j, i ∉ D ∧ hole j i ≠ some (x i) ∧ g j i (x i) = c
    let B := Nat.choose k 3
    let A := 4 * (r+1) * Nat.choose k 2 + 27 * (B - Nat.choose (k-X.card) 3)
    ∃ S : Finset J, S.card ≤ L * min (27 * B) A ∧
      ∀ (x : I → C) (D : Finset I) (E : Finset J), D.card ≤ r →
        let h := L - E.card
        min h (((Finset.univ \ E).filter (bad x D)).card) =
          min h (((S \ E).filter (bad x D)).card)) := by
  classical
  intro k m r L I J C X N g hole clear bad B A
  let U := (Finset.univ : Finset (Fin m))
  let qbad (q : Support.Query k r) (j : Fin m) := Support.Bad N g hole q.1 q.2.val j
  have hit (P : Finset (Fin m)) (_ : P ⊆ U) := Support.pool k m r X N g hole clear P
    (Intact.select k m r (fun j => N j \ X) g P)
  obtain ⟨S,_,hs,hc⟩ := Peel.capped U qbad (min (27*B) A) L hit
  refine ⟨S,hs,?_⟩
  intro x D E hd
  convert hc (x,⟨D,hd⟩) E using 2 <;> congr 1 <;> ext j <;>
    simp only [U,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and] <;> rfl
