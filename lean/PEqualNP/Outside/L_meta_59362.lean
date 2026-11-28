import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_59362
open Finset Classical
noncomputable section
variable {J Z : Type} [Fintype J] [Fintype Z] [DecidableEq J] [DecidableEq Z]
abbrev Left (J Z : Type) (D : ℕ) := (J × Fin D) ⊕ (Σ _ : Z, J)
abbrev Right (J : Type) {Z : Type} (b : Z → ℕ) := Σ z, J ⊕ Fin (b z)
def adjacent (e : J → Z → Prop) (b : Z → ℕ) (D : ℕ) : Left J Z D → Right J b → Prop
  | .inl (j,_),⟨z,.inl k⟩ => j=k ∧ e j z
  | .inl _,⟨_,.inr _⟩ => False
  | .inr ⟨z,j⟩,⟨y,.inl k⟩ => z=y ∧ j=k
  | .inr ⟨z,_⟩,⟨y,.inr _⟩ => z=y

theorem matchSlots (e : J → Z → Prop) (b : Z → ℕ) (D : ℕ)
    (hall : ∀ T : Finset J, D*T.card ≤ ∑ z, min (b z) (T.filter (e · z)).card) :
    ∃ f : Left J Z D → Right J b, Function.Injective f ∧ ∀ x, adjacent e b D x (f x) := by
  classical
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective (adjacent e b D)).mp
  intro B
  let T := B.toLeft.image Prod.fst
  let P (z : Z) := univ.filter fun j : J => Sum.inr (Sigma.mk z j) ∈ B
  let A (z : Z) := T.filter (e · z)
  let slots (z : Z) : Finset (Fin (b z)) := if (P z).Nonempty then univ else ∅
  let Q (z : Z) := ((P z) ∪ (A z)).disjSum (slots z)
  have dummy : B.toRight = univ.sigma P := by ext ⟨z,j⟩; simp [P]
  have demand : B.toLeft.card ≤ D*T.card := by
    have sub : B.toLeft ⊆ T ×ˢ (univ : Finset (Fin D)) := by
      intro p hp
      exact mem_product.mpr ⟨mem_image_of_mem _ hp,mem_univ _⟩
    simpa [Nat.mul_comm] using card_le_card sub
  have localBound (z : Z) : min (b z) (A z).card + (P z).card ≤ (Q z).card := by
    by_cases hp : (P z).Nonempty
    · have le := Finset.card_le_card (Finset.subset_union_left (s₂:=A z) (s₁:=P z))
      simp [Q,slots,hp]
      omega
    · have empty := Finset.not_nonempty_iff_eq_empty.mp hp
      simp [Q,slots,empty]
  have cut : D*T.card ≤ ∑ z, min (b z) (A z).card := hall T
  have bound := Finset.sum_le_sum (s:=univ) (fun z _ => localBound z)
  rw [Finset.sum_add_distrib] at bound
  have size : B.card ≤ (univ.sigma Q).card := by
    have eq := @Finset.card_toLeft_add_card_toRight _ _ B
    rw [dummy,card_sigma] at eq
    rw [card_sigma]
    omega
  apply size.trans
  apply card_le_card
  rintro ⟨z,j|k⟩ h
  · have hh : j ∈ P z ∨ j ∈ A z := by simpa [Q] using h
    obtain p|a := hh
    · exact mem_filter.mpr ⟨mem_univ _,Sum.inr ⟨z,j⟩, (mem_filter.mp p).2,by simp [adjacent]⟩
    · obtain ⟨jt,jh⟩ := mem_filter.mp a
      obtain ⟨⟨l,k⟩,hm,rfl⟩ := mem_image.mp jt
      exact mem_filter.mpr ⟨mem_univ _,Sum.inl (l,k),by simpa using hm,by simpa [adjacent] using jh⟩
  · have hh : k ∈ slots z := by simpa [Q] using h
    have p : (P z).Nonempty := by by_contra bad; simp [slots,bad] at hh
    obtain ⟨j,hj⟩ := p
    exact mem_filter.mpr ⟨mem_univ _,Sum.inr ⟨z,j⟩,(mem_filter.mp hj).2,rfl⟩
end
end PEqualNP.Outside.L_meta_59362

namespace PEqualNP.Outside.L_meta_59362
open Finset Classical
noncomputable section
variable {J Z : Type} [Fintype J] [Fintype Z] [DecidableEq J] [DecidableEq Z]

theorem allocate (e : J → Z → Prop) (b : Z → ℕ) (D : ℕ)
    (hall : ∀ T : Finset J, D*T.card ≤ ∑ z, min (b z) (T.filter (e · z)).card) :
    ∃ U : Z → Finset J, (∀ z, (U z).card ≤ b z) ∧
      (∀ z j, j∈U z → e j z) ∧ ∀ j, D ≤ (univ.filter (fun z => j∈U z)).card := by
  classical
  obtain ⟨f,inj,ok⟩ := matchSlots e b D hall
  let dest (j : J) (t : Fin D) := (f (.inl (j,t))).1
  have demand (j : J) (t : Fin D) : f (.inl (j,t)) = ⟨dest j t,.inl j⟩ ∧ e j (dest j t) := by
    have h := ok (.inl (j,t))
    unfold dest
    cases he : f (.inl (j,t)) with
    | mk z v =>
      rw [he] at h
      cases v with
      | inl k => obtain ⟨rfl,yes⟩ := h; exact ⟨rfl,yes⟩
      | inr k => exact False.elim h
  let U (z : Z) := univ.filter fun j : J => ∃ t, dest j t=z
  have slot (z : Z) (j : ↥(U z)) : ∃ k : Fin (b z), f (.inr ⟨z,j.val⟩) = ⟨z,.inr k⟩ := by
    obtain ⟨t,eq⟩ := (mem_filter.mp j.property).2
    have ds := (demand j.val t).1
    rw [eq] at ds
    have h := ok (.inr ⟨z,j.val⟩)
    cases he : f (.inr ⟨z,j.val⟩) with
    | mk y v =>
      rw [he] at h
      cases v with
      | inl k =>
        obtain ⟨rfl,hr⟩ := h
        subst k
        have clash := inj (ds.trans he.symm)
        contradiction
      | inr k =>
        change z=y at h
        subst y
        exact ⟨k,rfl⟩
  refine ⟨U,?_,?_,?_⟩
  · intro z
    choose g eq using slot z
    have hi : Function.Injective g := by
      intro a a' hh
      have same : f (.inr ⟨z,a.val⟩) = f (.inr ⟨z,a'.val⟩) := by rw [eq a,eq a',hh]
      have pairs := Sum.inr.inj (inj same)
      exact Subtype.ext (congrArg (fun p : (Σ _ : Z, J) => p.2) pairs)
    simpa using Fintype.card_le_of_injective g hi
  · intro z j hj
    obtain ⟨t,rfl⟩ := (mem_filter.mp hj).2
    exact (demand j t).2
  · intro j
    have hi : Function.Injective (dest j) := by
      intro s t st
      have e' : f (.inl (j,s)) = f (.inl (j,t)) := by rw [(demand j s).1,(demand j t).1,st]
      exact congrArg Prod.snd (Sum.inl.inj (inj e'))
    have sub : univ.image (dest j) ⊆ univ.filter (fun z => j∈U z) := by
      intro z hz
      obtain ⟨t,_,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,t,rfl⟩⟩
    simpa [Finset.card_image_of_injective _ hi] using card_le_card sub
end
end PEqualNP.Outside.L_meta_59362

namespace PEqualNP.Outside.L_meta_59362
open Finset
variable {n c : ℕ}
def fiber (a : Fin n → Fin c) (j : Fin c) : Finset (Fin n) :=
  univ.filter (fun i => a i = j)

@[simp] theorem mem_fiber {a : Fin n → Fin c} {j i} :
    i ∈ fiber a j ↔ a i = j := by simp [fiber]

def full (a : Fin n → Fin c) (x : Finset (Fin n)) : Finset (Fin c) :=
  univ.filter fun j => fiber a j ⊆ x

@[simp] theorem mem_full {a : Fin n → Fin c} {j x} :
    j ∈ full a x ↔ fiber a j ⊆ x := by simp [full]

def normal (a : Fin n → Fin c) (x : Finset (Fin n)) : Finset (Fin n) :=
  x.filter fun i => ¬ fiber a (a i) ⊆ x

@[simp] theorem mem_normal {a : Fin n → Fin c} {i x} :
    i ∈ normal a x ↔ i ∈ x ∧ ¬ fiber a (a i) ⊆ x := by simp [normal]

theorem full_union {a : Fin n → Fin c} (x : Finset (Fin n)) (j : Fin c) :
    full a (x ∪ fiber a j) = insert j (full a x) := by
  ext k
  simp only [mem_full, mem_insert]
  by_cases hk : k = j
  · subst k
    simp
  · simp only [hk, false_or]
    constructor
    · intro h i hi
      rcases mem_union.mp (h hi) with hh | hh
      · exact hh
      · exact (hk ((mem_fiber.mp hi).symm.trans (mem_fiber.mp hh))).elim
    · exact fun h => h.trans subset_union_left

theorem normal_union {a : Fin n → Fin c} {x : Finset (Fin n)} {j : Fin c}
    (hd : Disjoint x (fiber a j)) : normal a (x ∪ fiber a j) = normal a x := by
  ext i
  simp only [mem_normal, ← mem_full, full_union, mem_insert, mem_union, mem_fiber]
  by_cases hi : a i = j
  · simp [hi, show i ∉ x from fun h => disjoint_left.mp hd h (mem_fiber.mpr hi)]
  · simp [hi]

abbrev Row (n : ℕ) := Finset (Fin n)
abbrev Col (n : ℕ) := Row n → Bool

def val (f : Col n) (x : Row n) : ℤ := (f x).toNat

def changeAt (a : Fin n → Fin c) (f : Col n) (j : Fin c) : ℤ :=
  val f (fiber a j) - val f ∅

def regular (a : Fin n → Fin c) (f : Col n) : Prop :=
  ∀ x, val f x - val f (normal a x) = ∑ j ∈ full a x, changeAt a f j

theorem reg_const (a : Fin n → Fin c) (b : Bool) :
    regular a (fun _ => b) := by
  intro x
  simp [changeAt, val]

theorem reg_two (a : Fin n → Fin c) (i k : Fin n) (h : a k = a i)
    (F : Bool → Bool → Bool) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    regular a (fun x => F (decide (i ∈ x)) (decide (k ∈ x))) := by
  let : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let f : Col n := fun x => F (decide (i ∈ x)) (decide (k ∈ x))
  let d : ℤ := ((F true true).toNat : ℤ) - ((F false false).toNat : ℤ)
  have delta (j) : changeAt a f j = if j = a i then d else 0 := by
    by_cases hj : j = a i
    · subst j
      simp [changeAt, val, f, d, h]
    · simp [changeAt, val, f, h, Ne.symm hj, hj]
  intro x
  change val f x - val f (normal a x) = ∑ j ∈ full a x, changeAt a f j
  simp_rw [delta]
  rw [Finset.sum_ite_eq']
  by_cases hi : fiber a (a i) ⊆ x
  · have hix := hi (mem_fiber.mpr (rfl : a i = a i))
    have hkx := hi (mem_fiber.mpr h)
    simp [val, f, d, h, hix, hkx, hi]
  · simp [val, f, h, hi]

theorem reg_step {a : Fin n → Fin c} (ha : Function.Surjective a)
    {f : Col n} (hr : regular a f) {x j} (hd : Disjoint x (fiber a j)) :
    val f (x ∪ fiber a j) - val f x = changeAt a f j := by
  have hj : j ∉ full a x := by
    obtain ⟨i, hi⟩ := ha j
    have hm := mem_fiber.mpr hi
    exact fun h => disjoint_left.mp hd (mem_full.mp h hm) hm
  have h := hr (x ∪ fiber a j)
  rw [normal_union hd, full_union, sum_insert hj] at h
  have l := hr x
  omega

theorem value_eq_iff {f g : Col n} {x y} :
    val f x = val g y ↔ f x = g y := by
  cases h : f x <;> cases k : g y <;> simp [val, h, k]

theorem transport {a : Fin n → Fin c} {f g : Col n}
    (hf : regular a f) (hg : regular a g) (he : changeAt a f = changeAt a g) (x : Row n) :
    f (normal a x) = g (normal a x) ↔ f x = g x := by
  have h := hf x
  have k := hg x
  simp only [he] at h
  rw [← value_eq_iff, ← value_eq_iff]
  omega

theorem graph_regular (E : Finset (Fin n × Fin n)) (a : Fin n → Fin c)
    (conn : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, a i = a j → (i ∈ Z ↔ j ∈ Z)) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let bit := fun (i : Fin n) (x : Row n) => decide (i ∈ x)
    let neg := fun (i : Fin n) (x : Row n) => !(bit i x)
    let same := fun (e : Fin n × Fin n) (x : Row n) => bit e.1 x == bit e.2 x
    let raw : Finset (Col n) := {fun _ => false,fun _ => true} ∪ univ.image bit ∪
      E.image same ∪ E.image (fun e x => !(same e x))
    let need := univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
      E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
    ∀ f ∈ raw ∪ need, regular a f := by
  classical
  intro bit neg same raw need f hf
  have edge (e) (he : e ∈ E) : a e.2 = a e.1 := by
    have h := (conn (fiber a (a e.1))).mpr (fun i k h => by simp only [mem_fiber]; rw [h])
    exact mem_fiber.mp ((h e he).mp (mem_fiber.mpr rfl))
  simp only [raw, need, mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and] at hf
  rcases hf with (((((rfl | rfl) | ⟨i, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) |
    (((⟨i, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩))
  · exact reg_const a false
  · exact reg_const a true
  · exact reg_two a i i rfl (fun b _ => b)
  · convert reg_two a e.1 e.2 (edge e he) (fun b d => b == d) using 1
    funext x
    dsimp only [same, bit]
    congr!
  · convert reg_two a e.1 e.2 (edge e he) (fun b d => !(b == d)) using 1
    funext x
    dsimp only [same, bit]
    congr!
  · exact reg_two a i i rfl (fun b _ => !b)
  · exact reg_two a e.1 e.2 (edge e he) (fun b d => !b && !d)
  · exact reg_two a e.1 e.2 (edge e he) (fun b d => b && !d)
  · exact reg_two a e.1 e.2 (edge e he) (fun b d => !b && d)


open Classical
noncomputable section
def canon (a : Fin n → Fin c) (w : Row n → ℕ) (z : Row n) :=
  (univ.filter (fun x => normal a x = z)).sum w
def flipMass (a : Fin n → Fin c) (w : Row n → ℕ) (j : Fin c) :=
  ∑ x, if Disjoint x (fiber a j) then min (w x) (w (x ∪ fiber a j)) else 0
def distance (w : Row n → ℕ) (f g : Col n) :=
  (univ.filter (fun x => f x ≠ g x)).sum w
def compared (raw need : Finset (Col n)) (f g : Col n) :=
  f ∈ need ∧ (g ∈ raw ∨ (g ∈ need ∧ f ≠ g))
end
end PEqualNP.Outside.L_meta_59362

namespace PEqualNP.Outside.L_meta_59362
open Finset Classical
noncomputable section
variable {n c : ℕ}

theorem endpointCharge (S L : Finset (Row n)) (F : Row n) (non : F.Nonempty)
    (low : ∀ x∈L, Disjoint x F) (inside : ∀ x∈L, x∈S ∧ x∪F∈S)
    (w bill : Row n → ℕ) (bounds : ∀ x∈L, bill x ≤ w x + w (x∪F)) :
    L.sum bill ≤ S.sum w := by
  let top := fun x : Row n => x∪F
  have inj : Set.InjOn top (L : Set (Row n)) := (disjoint_injOn_union_left F).mono (by intro x hx; exact (low x hx).symm)
  have dis : Disjoint L (L.image top) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx'
    obtain ⟨v,hv⟩ := non
    exact disjoint_left.mp (low _ hx) (mem_union_right _ hv) hv
  have sub : L ∪ L.image top ⊆ S := by
    intro x hx
    rcases mem_union.mp hx with u|v
    · exact (inside _ u).1
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp v; exact (inside _ hz).2
  calc
    _ ≤ ∑ x ∈ L, (w x + w (top x)) := sum_le_sum bounds
    _ = (L ∪ L.image top).sum w := by rw [sum_union dis,sum_image inj,sum_add_distrib]
    _ ≤ _ := sum_le_sum_of_subset sub

theorem distanceTransport (a : Fin n → Fin c) (w : Row n → ℕ) {f g : Col n}
    (rf : regular a f) (rg : regular a g) (same : changeAt a f = changeAt a g) :
    distance (canon a w) f g = distance w f g := by
  let A := univ.filter (fun x => f x ≠ g x)
  change (∑ z∈A, canon a w z) = A.sum w
  have e (z : Row n) : canon a w z = ∑ x, if normal a x=z then w x else 0 := by rw [canon,sum_filter]
  simp_rw [e]
  rw [sum_comm]
  change _ = (univ.filter _).sum w
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases eq : f x = g x
  · have v := (transport rf rg same x).mpr eq
    simp [A,eq,v]
  · have v := mt (transport rf rg same x).mp eq
    simp [A,eq,v]

theorem distanceOfDelta (a : Fin n → Fin c) (onto : Function.Surjective a) (w : Row n → ℕ)
    {f g : Col n} (rf : regular a f) (rg : regular a g) (j : Fin c) (diff : changeAt a f j ≠ changeAt a g j) :
    flipMass a w j ≤ distance w f g := by
  let F := fiber a j
  let L := univ.filter (fun x : Row n => Disjoint x F)
  let bill := fun x : Row n => min (w x) (w (x∪F))
  let paid := fun x : Row n => if f x≠g x then w x else 0
  have non : F.Nonempty := by obtain ⟨i,hi⟩ := onto j; exact ⟨i,mem_fiber.mpr hi⟩
  have h := endpointCharge univ L F non (fun _ hx => (mem_filter.mp hx).2)
    (fun _ _ => ⟨mem_univ _,mem_univ _⟩) paid bill
  have fl : flipMass a w j = L.sum bill := by simp only [flipMass,L,bill,F,sum_filter]
  have ds : distance w f g = univ.sum paid := by simp only [distance,paid,sum_filter]
  rw [fl,ds]
  apply h
  intro x hx
  have hd := (mem_filter.mp hx).2
  by_cases e : f x=g x
  · have top : f (x∪F) ≠ g (x∪F) := by
      intro same
      apply diff
      rw [←reg_step onto rf hd,←reg_step onto rg hd,value_eq_iff.mpr e,value_eq_iff.mpr same]
    simp [paid,bill,e,top]
  · simp [paid,bill,e]
end
end PEqualNP.Outside.L_meta_59362

namespace PEqualNP.Outside.L_meta_59362
open Finset Classical
noncomputable section
variable {n c : ℕ}
def atom (z : Row n) (m : ℕ) (x : Row n) := if x=z then m else 0
private theorem canonAtom (a : Fin n → Fin c) (z y : Row n) (m : ℕ) :
    canon a (atom z m) y = if normal a z=y then m else 0 := by unfold canon atom; simp
private theorem canonSum {I : Type} (s : Finset I) (a : Fin n → Fin c) (w : I → Row n → ℕ) (y : Row n) :
    canon a (fun x => ∑ k∈s, w k x) y = ∑ k∈s, canon a (w k) y := by unfold canon; rw [sum_comm]
private theorem canonAdd (a : Fin n → Fin c) (w v : Row n → ℕ) (y : Row n) :
    canon a (fun x => w x + v x) y = canon a w y + canon a v y := by simp [canon,sum_add_distrib]

theorem construct (a : Fin n → Fin c) (M : Row n → ℕ) (fixed : ∀ z, 0<M z → normal a z=z)
    (D : ℕ) (hall : ∀ T : Finset (Fin c), D*T.card ≤
      ∑ z, min (M z-1) (T.filter (fun j => Disjoint z (fiber a j))).card) :
    ∃ w, canon a w = M ∧ ∀ j, D ≤ flipMass a w j := by
  let e (j : Fin c) (z : Row n) := Disjoint z (fiber a j)
  let capAt (z : Row n) := M z-1
  have H := allocate (J:=Fin c) (Z:=Row n) e capAt D
  obtain ⟨U,cap,allowed,hit⟩ := H (by
    intro T
    convert hall T using 1
    congr!)
  change ∀ z, (U z).card ≤ M z-1 at cap
  change ∀ z j, j∈U z → Disjoint z (fiber a j) at allowed
  let bundle (z x : Row n) :=
    atom z (M z-(U z).card) x + ∑ j∈U z, atom (z∪fiber a j) 1 x
  let w (x : Row n) := ∑ z, bundle z x
  have sumBound (z x : Row n) : bundle z x ≤ w x :=
    single_le_sum (f:=fun z => bundle z x) (fun _ _ => Nat.zero_le _) (mem_univ z)
  have positive (z) (j) (hj : j∈U z) : 0<M z := by
    have h := Finset.card_pos.mpr ⟨j,hj⟩
    have b := cap z
    omega
  refine ⟨w,?_,?_⟩
  · funext y
    have each (z : Row n) : canon a (bundle z) y = if z=y then M z else 0 := by
      dsimp only [bundle]
      rw [canonAdd,canonAtom,canonSum]
      simp_rw [canonAtom]
      by_cases pos : 0<M z
      · have eq := fixed z pos
        rw [eq]
        have term (j) (h : j∈U z) : normal a (z ∪ fiber a j) = z := (normal_union (allowed z j h)).trans eq
        have ss := sum_congr (s₁:=U z) rfl (fun j hj => congrArg (fun u : Row n => if u=y then 1 else 0) (term j hj))
        rw [ss]
        by_cases zy : z=y
        · subst y
          have hh := cap z
          have hle : (U z).card ≤ M z := by omega
          simpa using Nat.sub_add_cancel hle
        · simp [zy]
      · have zero : M z=0 := by omega
        have card := cap z
        rw [zero] at card
        have emp : U z = ∅ := card_eq_zero.mp (by omega)
        simp [zero,emp]
    change canon a (fun x => ∑ z, bundle z x) y = _
    rw [canonSum]
    simp [each]
  · intro j
    apply (hit j).trans
    change (univ.filter _).card ≤ ∑ x, _
    have sz : (univ.filter fun z => j ∈ U z).card = ∑ z, (if j∈U z then 1 else 0) := by simp
    rw [sz]
    apply sum_le_sum
    intro z _
    by_cases hj : j∈U z
    · have pos := positive z j hj
      have cp := cap z
      have base := sumBound z z
      have top := sumBound z (z∪fiber a j)
      have single := single_le_sum (f:=fun k => atom (z∪fiber a k) 1 (z∪fiber a j)) (fun _ _ => Nat.zero_le _) hj
      simp [bundle,atom] at base
      change _ + _ ≤ _ at top
      have sone : 1 ≤ ∑ k∈U z, atom (z∪fiber a k) 1 (z∪fiber a j) := by
        calc
          1 = atom (z∪fiber a j) 1 (z∪fiber a j) := by simp [atom]
          _ ≤ _ := single
      simp [hj,allowed z j hj]
      omega
    · simp [hj]
end
end PEqualNP.Outside.L_meta_59362

namespace PEqualNP.Outside.L_meta_59362
open Finset Classical
noncomputable section
variable {n c : ℕ}

private theorem countDirections {a : Fin n → Fin c} (ha : Function.Surjective a)
    (A : Finset (Row n)) (T : Finset (Fin c)) (hf : ∀ j∈T, ∃ x∈A, Disjoint x (fiber a j) ∧ x∪fiber a j∈A) :
    T.card ≤ A.card-1 := by
  let key (J : Finset (Fin c)) (x : Finset (Fin n)) := (normal a x, full a x \ J)
  have bound (J : Finset (Fin c)) (incl : J⊆T) : J.card + (A.image (key J)).card ≤ A.card := by
    induction J using Finset.induction_on with
    | empty => simpa using (Finset.card_image_le (s := A) (f := key ∅))
    | @insert j J hj ih =>
      let drop (q : Finset (Fin n) × Finset (Fin c)) := (q.1, q.2.erase j)
      have step (x : Finset (Fin n)) : drop (key J x) = key (insert j J) x := by
        refine Prod.ext rfl ?_
        ext k
        simp [key, drop, and_assoc, and_comm, eq_comm]
      have him : (A.image (key J)).image drop = A.image (key (insert j J)) := by
        rw [image_image]
        exact Finset.image_congr fun x _ => step x
      have lt : ((A.image (key J)).image drop).card < (A.image (key J)).card := by
        apply lt_of_le_of_ne card_image_le
        intro he
        have inj := card_image_iff.mp he
        obtain ⟨x, hx, hd, htop⟩ := hf j (incl (mem_insert_self _ _))
        have hlow : j ∉ full a x := by
          obtain ⟨i, hi⟩ := ha j
          have hmem := mem_fiber.mpr hi
          exact fun h => disjoint_left.mp hd (mem_full.mp h hmem) hmem
        have collapse : drop (key J x) = drop (key J (x ∪ fiber a j)) := by
          rw [step, step]
          apply Prod.ext
          · exact (normal_union hd).symm
          · change full a x \ insert j J = full a (x ∪ fiber a j) \ insert j J
            rw [full_union]
            ext k
            simp
        have equal := inj (mem_image_of_mem (key J) hx) (mem_image_of_mem (key J) htop) collapse
        have e := congrArg Prod.snd equal
        change full a x \ J = full a (x ∪ fiber a j) \ J at e
        have hhigh : j ∈ full a (x ∪ fiber a j) \ J := by simp [full_union, hj]
        exact hlow (mem_sdiff.mp (e ▸ hhigh)).1
      have prev := ih fun k hk => incl (mem_insert_of_mem hk)
      rw [him] at lt
      rw [card_insert_of_notMem hj]
      omega
  have h := bound T (fun _ h => h)
  by_cases emp : T=∅
  · simp [emp]
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr emp
  obtain ⟨x,hx,_,_⟩ := hf j hj
  have p := Finset.card_pos.mpr (show (A.image (key T)).Nonempty from ⟨_,mem_image_of_mem _ hx⟩)
  omega

def rowsAt (a : Fin n → Fin c) (z : Row n) := univ.filter (fun x => normal a x=z)
def leftAt (a : Fin n → Fin c) (z : Row n) (j : Fin c) :=
  (rowsAt a z).filter (fun x => Disjoint x (fiber a j))
def portion (a : Fin n → Fin c) (w : Row n → ℕ) (z : Row n) (j : Fin c) :=
  (leftAt a z j).sum (fun x => min (w x) (w (x∪fiber a j)))

private theorem portionsSum (a : Fin n → Fin c) (w : Row n → ℕ) (j : Fin c) :
    ∑ z, portion a w z j = flipMass a w j := by
  let cost (x : Row n) := if Disjoint x (fiber a j) then min (w x) (w (x∪fiber a j)) else 0
  have eq (z) : portion a w z j = (rowsAt a z).sum cost := by simp only [portion,leftAt,cost,sum_filter]
  simp_rw [eq]
  unfold rowsAt
  exact sum_fiberwise_of_maps_to (fun x _ => mem_univ (normal a x)) cost

private theorem smallPortion (a : Fin n → Fin c) (onto : Function.Surjective a) (w : Row n → ℕ)
    (z : Row n) (j : Fin c) (tiny : canon a w z ≤ 3) : portion a w z j ≤ 1 := by
  let S := rowsAt a z
  let L := leftAt a z j
  let F := fiber a j
  let cost (x : Row n) := min (w x) (w (x∪F))
  have non : F.Nonempty := by obtain ⟨i,hi⟩ := onto j; exact ⟨i,mem_fiber.mpr hi⟩
  have le := endpointCharge S L F non (fun _ hx => (mem_filter.mp hx).2) (by
    intro x hx
    obtain ⟨r,hd⟩ := mem_filter.mp hx
    exact ⟨r,mem_filter.mpr ⟨mem_univ _,(normal_union hd).trans (mem_filter.mp r).2⟩⟩)
    w (fun x => cost x + cost x) (by intro x hx; dsimp [cost]; omega)
  rw [sum_add_distrib] at le
  change L.sum cost + L.sum cost ≤ S.sum w at le
  change L.sum cost ≤ 1
  change S.sum w ≤ 3 at tiny
  omega

private theorem portionWitness {a : Fin n → Fin c} {w : Row n → ℕ} {z : Row n} {j : Fin c}
    (h : 0<portion a w z j) : ∃ x, normal a x=z ∧ Disjoint x (fiber a j) ∧ 0<w x ∧ 0<w (x∪fiber a j) := by
  obtain ⟨x,hx,pos⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h
  obtain ⟨hx,hd⟩ := mem_filter.mp hx
  change 0 < min (w x) (w (x∪fiber a j)) at pos
  exact ⟨x,(mem_filter.mp hx).2,hd,(lt_min_iff.mp pos).1,(lt_min_iff.mp pos).2⟩

theorem necessary (a : Fin n → Fin c) (onto : Function.Surjective a) (w : Row n → ℕ)
    (tiny : ∀ z, canon a w z ≤ 3) (D : ℕ) (flips : ∀ j, D ≤ flipMass a w j) (T : Finset (Fin c)) :
    D*T.card ≤ ∑ z, min (canon a w z-1) (T.filter (fun j => Disjoint z (fiber a j))).card := by
  have localBound (z : Row n) : ∑ j∈T, portion a w z j ≤ min (canon a w z-1) (T.filter (fun j => Disjoint z (fiber a j))).card := by
    let pos := T.filter (fun j => 0 < portion a w z j)
    have count : (∑ j∈T, portion a w z j) = pos.card := by
      have e (j : Fin c) : portion a w z j = if 0 < portion a w z j then 1 else 0 := by
        have h := smallPortion a onto w z j (tiny z); split <;> omega
      calc
        _ = ∑ j∈T, (if 0<portion a w z j then 1 else 0) := sum_congr rfl (fun j _ => e j)
        _ = _ := by simp [pos]
    rw [count]
    apply le_min
    · let A := (rowsAt a z).filter (fun x => 0<w x)
      have b := countDirections onto A pos (by
        intro j hj
        obtain ⟨x,hx,hd,p,q⟩ := portionWitness (mem_filter.mp hj).2
        exact ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,p⟩,hd,
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(normal_union hd).trans hx⟩,q⟩⟩)
      have ab : A.card ≤ canon a w z := by
        calc
          A.card = ∑ _ ∈ A, 1 := card_eq_sum_ones _
          _ ≤ ∑ x ∈ A, w x := sum_le_sum (fun x hx => (mem_filter.mp hx).2)
          _ ≤ (rowsAt a z).sum w := sum_le_sum_of_subset (filter_subset _ _)
      omega
    · apply card_le_card
      intro j hj
      obtain ⟨t,p⟩ := mem_filter.mp hj
      obtain ⟨x,hx,hd,_,_⟩ := portionWitness p
      exact mem_filter.mpr ⟨t, hx ▸ hd.mono_left (filter_subset _ _)⟩
  calc
    D*T.card = ∑ _∈T, D := by simp [Nat.mul_comm]
    _ ≤ ∑ j∈T, flipMass a w j := sum_le_sum (fun j _ => flips j)
    _ = ∑ j∈T, ∑ z, portion a w z j := by simp_rw [portionsSum]
    _ = ∑ z, ∑ j∈T, portion a w z j := sum_comm
    _ ≤ _ := sum_le_sum (fun z _ => localBound z)
end
end PEqualNP.Outside.L_meta_59362

namespace PEqualNP.Outside.L_meta_59362
open Finset Classical
noncomputable section
variable {n c : ℕ}

theorem characterize (a : Fin n → Fin c) (onto : Function.Surjective a) (raw need : Finset (Col n))
    (regs : ∀ f∈raw∪need, regular a f) (M : Row n → ℕ) (D : ℕ)
    (mass : ∀ z, M z ≤ 3 ∧ (0 < M z → normal a z=z)) :
    (∃ w, canon a w=M ∧ (∀ j, D ≤ flipMass a w j) ∧
      ∀ f g, compared raw need f g → D ≤ distance w f g) ↔
    (∀ f g, compared raw need f g ∧ changeAt a f=changeAt a g → D ≤ distance M f g) ∧
      ∀ T : Finset (Fin c), D*T.card ≤ ∑ z, min (M z-1) (T.filter (fun j => Disjoint z (fiber a j))).card := by
  have reg {f g} (h : compared raw need f g) : regular a f ∧ regular a g :=
    ⟨regs f (mem_union_right _ h.1), regs g (mem_union.mpr (h.2.imp_right And.left))⟩
  constructor
  · rintro ⟨w,rfl,flips,dist⟩
    refine ⟨?_,necessary a onto w (fun z => (mass z).1) D flips⟩
    rintro f g ⟨comp,same⟩
    rw [distanceTransport a w (reg comp).1 (reg comp).2 same]
    exact dist f g comp
  · rintro ⟨dist,cap⟩
    obtain ⟨w,hw,flips⟩ := construct a M (fun z => (mass z).2) D cap
    refine ⟨w,hw,flips,?_⟩
    intro f g comp
    by_cases same : changeAt a f=changeAt a g
    · rw [←distanceTransport a w (reg comp).1 (reg comp).2 same,hw]
      exact dist f g ⟨comp,same⟩
    · obtain ⟨j,hj⟩ := Function.ne_iff.mp same
      exact (flips j).trans (distanceOfDelta a onto w (reg comp).1 (reg comp).2 j hj)
end
end PEqualNP.Outside.L_meta_59362

namespace PEqualNP.Outside.L_meta_59362
open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

noncomputable section
open Classical
open PEqualNP

variable {n c : Nat}

def postedBit (i : Fin n) (x : Row n) : Bool := decide (i ∈ x)
def postedNeg (i : Fin n) (x : Row n) : Bool := !(postedBit i x)
def postedSame (e : Fin n × Fin n) (x : Row n) : Bool := postedBit e.1 x == postedBit e.2 x

def postedRaw (E : Finset (Fin n × Fin n)) : Finset (Col n) :=
  {fun _ => false, fun _ => true} ∪ univ.image postedBit ∪
    E.image postedSame ∪ E.image (fun e x => !(postedSame e x))

def postedNeed (E : Finset (Fin n × Fin n)) : Finset (Col n) :=
  univ.image postedNeg ∪ E.image (fun e x => postedNeg e.1 x && postedNeg e.2 x) ∪
    E.image (fun e x => postedBit e.1 x && postedNeg e.2 x) ∪
    E.image (fun e x => postedNeg e.1 x && postedBit e.2 x)

def postedBank (E : Finset (Fin n × Fin n)) (S : Row n) : Finset (Col n) :=
  postedRaw E ∪ S.image postedNeg

def postedKeeps (E : Finset (Fin n × Fin n)) (a : Fin n → Fin c) (A : Finset (Row n)) : Prop :=
  ∀ (S : Row n) (p : Nat),
    let L := (postedBank E S).toList
    (∃ C : Circuit,
      Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ postedNeed E, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, a i = j) ∧ n+3*E.card-S.card ≤ p

def postedValid (E : Finset (Fin n × Fin n)) (a : Fin n → Fin c) (D : Nat) (w : Row n → Nat) : Prop :=
  ∀ lost : Row n → Nat, (∑ x, lost x) < D →
    postedKeeps E a (univ.filter (fun x => lost x < w x))

private theorem asWord_injective : Function.Injective (GraphSampleDistance.asWord : GraphInversionSeeds.F n → Col n) := by
  intro f g eq
  funext t
  let x : Row n := univ.filter (fun i => t i = true)
  have xVal : (fun i => decide (i ∈ x)) = t := by
    funext i
    cases h : t i <;> simp [x, h]
  have point := congrFun eq x
  change f (fun i => decide (i ∈ x)) = g (fun i => decide (i ∈ x)) at point
  simpa only [xVal] using point

private theorem needImage (E : Finset (Fin n × Fin n)) :
    (GraphInversionSeeds.target E).image GraphSampleDistance.asWord = postedNeed E := by
  simp only [GraphInversionSeeds.target, postedNeed, image_union, image_image, Function.comp_def]
  rfl

private theorem rawImage (E : Finset (Fin n × Fin n)) :
    (GraphInversionSeeds.raw E).image GraphSampleDistance.asWord = postedRaw E := by
  have cross (e : Fin n × Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.xorBit e) = fun x => !(postedSame e x) := by
    funext x
    by_cases h : e.1 ∈ x <;> by_cases k : e.2 ∈ x <;>
      simp [GraphSampleDistance.asWord, GraphInversionSeeds.xorBit, postedSame, postedBit, h, k]
  simp only [GraphInversionSeeds.raw, postedRaw, image_union, image_insert, image_singleton, image_image,
    Function.comp_def, cross]
  rfl

private theorem bankEq (E : Finset (Fin n × Fin n)) (S : Row n) :
    GraphSeedSamples.bank E S = postedBank E S := by
  simp only [GraphSeedSamples.bank, postedBank, postedRaw]
  rfl

private theorem keepsEq (E : Finset (Fin n × Fin n)) (a : Fin n → Fin c) (A : Finset (Row n)) :
    GraphSampleDistance.keeps A E a ↔ postedKeeps E a A := by
  simp only [GraphSampleDistance.keeps, GraphSampleDistance.fitsAt, GraphSampleDistance.wire, GraphSampleDistance.req, postedKeeps, GraphSeedSamples.cover, bankEq, needImage]

private def support (w : Row n → Nat) : Finset (Row n) := univ.filter (fun x => 0 < w x)

private theorem support_mem {w : Row n → Nat} {x : Row n} :
    x ∈ support w ↔ 0 < w x := by simp [support]

private theorem support_zero {w : Row n → Nat} {x : Row n} (h : x ∉ support w) : w x = 0 := by
  have hn := mt support_mem.mpr h
  omega

private theorem survivors (w lost : Row n → Nat) :
    (support w).filter (fun x => lost x < w x) = univ.filter (fun x => lost x < w x) := by
  ext x
  simp only [mem_filter, mem_univ, true_and, support_mem]
  exact ⟨And.right, fun h => ⟨Nat.zero_lt_of_lt h, h⟩⟩

private theorem losses_iff (w : Row n → Nat) (d : Nat) (P : Finset (Row n) → Prop) :
    (∀ lost : Row n → Nat, (∑ x, lost x) ≤ d → P (univ.filter (fun x => lost x < w x))) ↔
    ∀ lost : Row n → Nat, (support w).sum lost ≤ d → P ((support w).filter (fun x => lost x < w x)) := by
  constructor
  · intro h lost budget
    let trim (x : Row n) := if x ∈ support w then lost x else 0
    have cost : (∑ x, trim x) = (support w).sum lost := by
      change (∑ x ∈ (univ : Finset (Row n)), if x ∈ support w then lost x else 0) = _
      rw [← Finset.sum_filter]
      simp
    have keep : univ.filter (fun x => trim x < w x) =
        (support w).filter (fun x => lost x < w x) := by
      ext x
      by_cases hx : x ∈ support w
      · simp [trim, hx]
      · simp [trim, hx, support_zero hx]
    exact keep ▸ h trim (cost.trans_le budget)
  · intro h lost budget
    rw [← survivors w lost]
    exact h lost ((sum_le_sum_of_subset (subset_univ _)).trans budget)

private theorem marginEq (w : Row n → Nat) (f g : GraphInversionSeeds.F n) :
    GraphSampleDistance.margin (support w) w f g = distance w (GraphSampleDistance.asWord f) (GraphSampleDistance.asWord g) := by
  unfold GraphSampleDistance.margin distance
  apply Finset.sum_subset
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  · intro x hx missed
    exact support_zero (fun h => missed (mem_filter.mpr ⟨h, (mem_filter.mp hx).2⟩))

private theorem flipsEq (a : Fin n → Fin c) (w : Row n → Nat) (j : Fin c) :
    ((support w).filter (fun x => Disjoint x (fiber a j) ∧ x ∪ fiber a j ∈ support w)).sum
      (fun x => min (w x) (w (x ∪ fiber a j))) = flipMass a w j := by
  calc
    _ = (univ.filter (fun x => Disjoint x (fiber a j))).sum
        (fun x => min (w x) (w (x ∪ fiber a j))) := by
      apply Finset.sum_subset
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩
      · intro x hx missed
        by_cases h : x ∈ support w
        · have h' : x ∪ fiber a j ∉ support w :=
            fun y => missed (mem_filter.mpr ⟨h, (mem_filter.mp hx).2, y⟩)
          simp [support_zero h']
        · simp [support_zero h]
    _ = _ := by rw [Finset.sum_filter]; rfl

theorem postedValid_iff_distanceBounds (E : Finset (Fin n × Fin n)) (a : Fin n → Fin c)
    (sorted : ∀ e ∈ E, e.1 < e.2) (onto : Function.Surjective a)
    (conn : ∀ Z : Row n, (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, a i = a j → (i ∈ Z ↔ j ∈ Z))
    (D : Nat) (w : Row n → Nat) :
    postedValid E a D w ↔ (∀ j, D ≤ flipMass a w j) ∧
      ∀ f g, compared (postedRaw E) (postedNeed E) f g → D ≤ distance w f g := by
  cases D with
  | zero => simp [postedValid]
  | succ d =>
    have crit := GraphSampleDistance.criterion n c E a onto sorted conn (support w) w d (fun _ h => support_mem.mp h)
    change (∀ lost : Row n → Nat, (support w).sum lost ≤ d →
        GraphSampleDistance.keeps ((support w).filter (fun x => lost x < w x)) E a) ↔
      (∀ j, d < ((support w).filter (fun x => Disjoint x (fiber a j) ∧
        x ∪ fiber a j ∈ support w)).sum (fun x => min (w x) (w (x ∪ fiber a j)))) ∧
      (∀ f ∈ GraphInversionSeeds.target E, ∀ g ∈ GraphInversionSeeds.target E, f ≠ g → d < GraphSampleDistance.margin (support w) w f g) ∧
      (∀ f ∈ GraphInversionSeeds.target E, ∀ g ∈ GraphInversionSeeds.raw E, d < GraphSampleDistance.margin (support w) w f g) at crit
    simp only [keepsEq, flipsEq, marginEq] at crit
    have loss := losses_iff w d (postedKeeps E a)
    rw [postedValid]
    simp only [Nat.lt_succ_iff]
    rw [loss, crit]
    constructor
    · rintro ⟨flips, targetPairs, rawPairs⟩
      refine ⟨flips, ?_⟩
      intro F G h
      simp only [compared, ← needImage E, ← rawImage E] at h
      obtain ⟨hf, hg | ⟨hg, ne⟩⟩ := h
      · obtain ⟨f, hfBase, rfl⟩ := mem_image.mp hf
        obtain ⟨g, hgBase, rfl⟩ := mem_image.mp hg
        exact rawPairs _ hfBase _ hgBase
      · obtain ⟨f, hfBase, rfl⟩ := mem_image.mp hf
        obtain ⟨g, hgBase, rfl⟩ := mem_image.mp hg
        exact targetPairs _ hfBase _ hgBase (fun eq => ne (congrArg GraphSampleDistance.asWord eq))
    · rintro ⟨flips, pairs⟩
      refine ⟨flips, ?_, ?_⟩
      · intro f hf g hg ne
        apply pairs
        simp only [compared, ← needImage E, ← rawImage E]
        exact ⟨mem_image_of_mem _ hf,
          Or.inr ⟨mem_image_of_mem _ hg, fun eq => ne (asWord_injective eq)⟩⟩
      · intro f hf g hg
        apply pairs
        simp only [compared, ← needImage E, ← rawImage E]
        exact ⟨mem_image_of_mem _ hf, Or.inl (mem_image_of_mem _ hg)⟩

theorem valid_iff_distanceBounds (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (sorted : ∀ e ∈ E, e.1 < e.2) (onto : Function.Surjective color)
    (conn : ∀ Z : Row n, (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    (D : Nat) (w : Row n → Nat) :
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))
  valid D w ↔ (∀ j, D ≤ flipMass color w j) ∧
    ∀ f g, compared raw need f g → D ≤ distance w f g := by
  intro W bit neg same raw need keeps valid
  let : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have hBit : bit = (postedBit : Fin n → Row n → Bool) := by
    funext i x
    by_cases h : i ∈ x <;> simp [bit, postedBit, h]
  have hNeg : neg = (postedNeg : Fin n → Row n → Bool) := by
    funext i x
    simp [neg, hBit, postedNeg]
  have hSame : same = (postedSame : (Fin n × Fin n) → Row n → Bool) := by
    funext e x
    simp [same, hBit, postedSame]
  have hRaw : raw = postedRaw E := by
    ext f
    simp only [raw, postedRaw, mem_union, mem_insert, mem_singleton, mem_image, hBit, hSame]
    rfl
  have hNeed : need = postedNeed E := by
    ext f
    simp only [need, postedNeed, mem_union, mem_image, hBit, hNeg]
    rfl
  have hBank (S : Row n) : raw ∪ S.image neg = postedBank E S := by
    ext f
    simp only [postedBank, mem_union, mem_image, hRaw, hNeg]
  have hKeeps (A : Finset (Row n)) : keeps A ↔ postedKeeps E color A := by
    dsimp only [keeps, postedKeeps]
    apply forall_congr'
    intro S
    rw [hBank S, hNeed]
  have hValid : valid D w ↔ postedValid E color D w := by
    simp only [valid, postedValid, hKeeps]
    apply forall_congr'
    intro lost
    apply imp_congr_right
    intro _
    apply Iff.of_eq
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
  rw [hValid, hRaw, hNeed]
  exact postedValid_iff_distanceBounds E color sorted onto conn D w

end
end PEqualNP.Outside.L_meta_59362

open PEqualNP.Outside.L_meta_59362

theorem PEqualNP.Outside.L_meta_59362 : (∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
  (∀ e ∈ E, e.1 < e.2) → Function.Surjective color →
  (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
    ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))
  let comp := fun j : Fin c => Finset.univ.filter (fun i : Fin n => color i = j)
  let norm := fun x : W => x.filter (fun i => ¬ comp (color i) ⊆ x)
  let delta := fun (f : W → Bool) (j : Fin c) =>
    ((f (comp j)).toNat : Int) - ((f ∅).toNat : Int)
  let canonMass := fun (w : W → Nat) (z : W) =>
    (Finset.univ.filter (fun x : W => norm x = z)).sum w
  let comparable := fun (f g : W → Bool) =>
    f ∈ need ∧ (g ∈ raw ∨ (g ∈ need ∧ f ≠ g)) ∧ delta f = delta g
  let dist := fun (M : W → Nat) (f g : W → Bool) =>
    (Finset.univ.filter (fun z : W => f z ≠ g z)).sum M
  ∀ (M : W → Nat) (D : Nat)
    (_hM : ∀ z, M z ≤ 3 ∧ (0 < M z → norm z = z)),
    (∃ w : W → Nat, canonMass w = M ∧ valid D w) ↔
    (∀ f g, comparable f g → D ≤ dist M f g) ∧
    ∀ T : Finset (Fin c), D * T.card ≤ ∑ z : W,
      min (M z - 1) ((T.filter (fun j => Disjoint z (comp j))).card)) := by
  classical
  intro n c E color sorted onto conn W bit neg same raw need keeps valid comp norm delta canonMass comparable dist M D hM
  have varg (w : W → ℕ) : valid D w ↔ (∀ j, D ≤ flipMass color w j) ∧
      ∀ f g, compared raw need f g → D ≤ distance w f g := by
    exact valid_iff_distanceBounds E color sorted onto conn D w
  have hcomp : comp = fiber color := by funext j; ext i; simp [comp]
  have hnorm : norm = normal color := by funext x; ext i; simp [norm,hcomp]
  have hdelta : delta = changeAt color := by funext f j; simp [delta,hcomp,changeAt,val]
  have hm : canonMass = canon color := by
    funext w z
    dsimp only [canonMass,canon]
    rw [hnorm]
    congr!
  have hc : comparable = fun f g => compared raw need f g ∧ changeAt color f=changeAt color g := by
    funext f g
    simp only [comparable,compared,hdelta,and_assoc]
  have hd : dist = distance := by
    funext w f g
    dsimp only [dist,distance]
    congr!
  have hr : ∀ f ∈ raw ∪ need, regular color f := by
    convert graph_regular E color conn using 1
    congr!
  have hmass : ∀ z, M z ≤ 3 ∧ (0 < M z → normal color z=z) := by simpa only [hnorm] using hM
  simp only [hm,varg,hc,hd,hcomp]
  exact characterize color onto raw need hr M D hmass
