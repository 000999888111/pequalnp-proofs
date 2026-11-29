import Mathlib.Tactic.CongrExclamation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1952
open Classical
open Finset

variable {V I K : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def Detect (w : V → K) (P : I → Finset V) : Prop :=
  ∀ (U : Finset V) (π ρ : Equiv.Perm V),
    (∀ x, w (π x) = w x) → (∀ x, w (ρ x) = w x) →
    let A := U.image (fun x => π x)
    let B := U.image (fun x => ρ x)
    A ≠ B → 2 ≤ (univ.filter (fun j => (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2)).card

def ReadOnce (P : I → Finset V) : Prop :=
  ∀ x, (univ.filter (fun j => x ∈ P j)).card ≤ 1

theorem oneRow {P : I → Finset V} (h : ReadOnce P) {i j : I} {x : V}
    (hi : x ∈ P i) (hj : x ∈ P j) : i = j := by
  have sub : ({i,j} : Finset I) ⊆ univ.filter (fun k => x ∈ P k) := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [hi, hj]
  by_contra ne
  have lower := card_le_card sub
  have upper := h x
  simp [ne] at lower
  omega

theorem swapPreserves {w : V → K} {x y : V} (h : w x = w y) :
    ∀ z, w (Equiv.swap x y z) = w z := by
  intro z
  by_cases a : z = x
  · subst z; simpa using h.symm
  by_cases b : z = y
  · subst z; simpa using h
  rw [Equiv.swap_apply_of_ne_of_ne a b]

theorem pairSeparated {w : V → K} {P : I → Finset V} (ro : ReadOnce P)
    (check : Detect w P) {x y : V} (different : x ≠ y) (mates : w x = w y) :
    (∃ i, x ∈ P i) ∧ (∀ i, x ∈ P i → y ∉ P i) := by
  classical
  let X := univ.filter (fun i => x ∈ P i)
  let Y := univ.filter (fun i => y ∈ P i)
  let D := univ.filter (fun i => (x ∈ P i ∧ y ∉ P i) ∨ (y ∈ P i ∧ x ∉ P i))
  have n := check {x} (Equiv.refl _) (Equiv.swap x y) (by simp) (swapPreserves mates)
  have hxy : ({x} : Finset V) ≠ {y} := by simpa using different
  simp only [image_singleton, Equiv.refl_apply, Equiv.swap_apply_left] at n
  have big : 2 ≤ D.card := by
    convert n hxy using 1
    congr 1
    ext j
    by_cases hx : x ∈ P j <;> by_cases hy : y ∈ P j <;> simp [D, hx, hy]
  constructor
  · by_contra! absent
    have hsub : D ⊆ Y := by intro i hi; simpa [D, Y, absent] using hi
    have h := (card_le_card hsub).trans (ro y)
    omega
  · intro i hx hy
    have hempty : D = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      simp only [D, mem_filter, mem_univ, true_and] at hj
      rcases hj with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact hb ((oneRow ro hx ha) ▸ hy)
      · exact hb ((oneRow ro hy ha) ▸ hx)
    simp [hempty] at big

theorem singletonBudget {m : Nat} {P : Fin (m+1) → Finset (Fin (2*m))}
    (cover : ∀ x, ∃ j, x ∈ P j) (width : ∀ j, (P j).card ≤ 2) :
    (univ.filter (fun j => (P j).card = 1)).card ≤ 2 := by
  classical
  let S := univ.filter (fun j => (P j).card = 1)
  have cv : univ = univ.biUnion P := by ext x; simp [cover x]
  have lo : 2*m ≤ ∑ j, (P j).card := by
    have h := card_biUnion_le (s := (univ : Finset (Fin (m+1)))) (t := P)
    rw [← cv] at h
    simpa using h
  have each (j : Fin (m+1)) : (P j).card + (if j ∈ S then 1 else 0) ≤ 2 := by
    by_cases h : (P j).card = 1 <;> simp [S,h,width]
  have hi := sum_le_sum (s := (univ : Finset (Fin (m+1)))) (fun j _ => each j)
  have count : (∑ j, if j ∈ S then 1 else 0 : Nat) = S.card := by simp
  rw [sum_add_distrib, count] at hi
  simp at hi
  change S.card ≤ 2
  omega

theorem fiberCount [DecidableEq K] (w : V → K) (π : Equiv.Perm V)
    (keep : ∀ x, w (π x) = w x) (U : Finset V) (a : K) :
    ((U.image π).filter (fun x => w x = a)).card = (U.filter (fun x => w x = a)).card := by
  have sets : (U.image π).filter (fun x => w x = a) = (U.filter (fun x => w x = a)).image π := by
    ext x
    constructor
    · intro hx
      obtain ⟨mem,wa⟩ := mem_filter.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp mem
      exact mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, (keep y).symm.trans wa⟩, rfl⟩
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨hy,wa⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_image_of_mem _ hy, (keep y).trans wa⟩
  rw [sets, card_image_of_injective _ π.injective]

theorem mateFlip [DecidableEq K] {w : V → K} {x y : V} (ne : x ≠ y)
    (a : K) (pair : ∀ z, w z = a ↔ z = x ∨ z = y)
    {U : Finset V} {π ρ : Equiv.Perm V}
    (hp : ∀ z, w (π z) = w z) (hr : ∀ z, w (ρ z) = w z) :
    (x ∈ U.image π ↔ x ∈ U.image ρ) ↔ (y ∈ U.image π ↔ y ∈ U.image ρ) := by
  classical
  have form (A : Finset V) :
      A.filter (fun z => w z = a) = (if x ∈ A then {x} else ∅) ∪ (if y ∈ A then {y} else ∅) := by
    ext z
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [pair,hx,hy] <;> aesop
  have eq := (fiberCount w π hp U a).trans (fiberCount w ρ hr U a).symm
  rw [form,form] at eq
  by_cases p : x ∈ U.image π <;> by_cases q : x ∈ U.image ρ <;>
    by_cases r : y ∈ U.image π <;> by_cases s : y ∈ U.image ρ <;> simp [p,q,r,s,ne] at eq ⊢

end PEqualNP.Outside.L_lib_1952

namespace PEqualNP.Outside.L_lib_1952
open Classical Finset
variable {V : Type} [Fintype V] [DecidableEq V] {m : Nat}

def pathRow (l r : Fin m → V) (j : Fin (m+1)) : Finset V :=
  (if h : j.val < m then {l ⟨j.val,h⟩} else ∅) ∪
  (if h : 0 < j.val then {r ⟨j.val-1,by omega⟩} else ∅)

theorem pairCount (A : Finset V) {x y : V} (ne : x ≠ y) :
    (A ∩ {x,y}).card = (if x ∈ A then 1 else 0) + (if y ∈ A then 1 else 0) := by
  have e : A ∩ {x,y} = (if x ∈ A then {x} else ∅) ∪ (if y ∈ A then {y} else ∅) := by
    ext z
    by_cases a : x ∈ A <;> by_cases b : y ∈ A <;> simp [a,b] <;> aesop
  rw [e]
  by_cases a : x ∈ A <;> by_cases b : y ∈ A <;> simp [a,b,ne]

theorem singleChanged {A B : Finset V} {x : V} (h : ¬(x ∈ A ↔ x ∈ B)) :
    (A ∩ {x}).card % 2 ≠ (B ∩ {x}).card % 2 := by
  by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> simp_all

theorem pairChanged {A B : Finset V} {x y : V} (ne : x ≠ y)
    (h : ¬(x ∈ A ↔ x ∈ B)) (same : y ∈ A ↔ y ∈ B) :
    (A ∩ {x,y}).card % 2 ≠ (B ∩ {x,y}).card % 2 := by
  rw [pairCount A ne, pairCount B ne]
  by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : y ∈ A <;> simp_all

theorem pathDetect (l r : Fin m → V) (w : V → Fin m)
    (apart : ∀ i j, l i ≠ r j)
    (fiber : ∀ i x, w x = i ↔ x = l i ∨ x = r i) : Detect w (pathRow l r) := by
  classical
  intro U π ρ hp hr
  let A := U.image π
  let B := U.image ρ
  change A ≠ B → _
  intro ne
  let D := univ.filter (fun i => ¬(l i ∈ A ↔ l i ∈ B))
  have flips (i : Fin m) : (l i ∈ A ↔ l i ∈ B) ↔ (r i ∈ A ↔ r i ∈ B) :=
    mateFlip (apart i i) i (fiber i) hp hr
  have nz : D.Nonempty := by
    by_contra! empty
    apply ne
    ext x
    have all (i : Fin m) : l i ∈ A ↔ l i ∈ B := by
      by_contra h
      have hi : i ∈ D := by simp [D,h]
      simpa [empty] using hi
    rcases (fiber (w x) x).mp rfl with h | h
    · exact h ▸ all (w x)
    · exact h ▸ (flips _).mp (all (w x))
  let a := D.min' nz
  let b := D.max' nz
  have ha : a ∈ D := min'_mem _ _
  have hb : b ∈ D := max'_mem _ _
  have hab : a ≤ b := le_max' _ a ha
  have aDiff : ¬(l a ∈ A ↔ l a ∈ B) := (mem_filter.mp ha).2
  have bDiff : ¬(r b ∈ A ↔ r b ∈ B) := fun h => (mem_filter.mp hb).2 ((flips b).mpr h)
  let lo : Fin (m+1) := ⟨a.val,by omega⟩
  let hi : Fin (m+1) := ⟨b.val+1,by omega⟩
  have left : (A ∩ pathRow l r lo).card % 2 ≠ (B ∩ pathRow l r lo).card % 2 := by
    by_cases h : 0 < a.val
    · let prev : Fin m := ⟨a.val-1,by omega⟩
      have absent : prev ∉ D := by
        intro had
        have hle : a ≤ prev := min'_le _ prev had
        change a.val ≤ a.val-1 at hle
        omega
      have same := (flips prev).mp (by simpa [D] using absent)
      simpa [pathRow, lo, a.isLt, h, prev] using pairChanged (apart a prev) aDiff same
    · simpa [pathRow,lo,a.isLt,h] using singleChanged aDiff
  have right : (A ∩ pathRow l r hi).card % 2 ≠ (B ∩ pathRow l r hi).card % 2 := by
    by_cases h : b.val+1 < m
    · let next : Fin m := ⟨b.val+1,h⟩
      have absent : next ∉ D := by
        intro had
        have hle : next ≤ b := le_max' _ next had
        change b.val+1 ≤ b.val at hle
        omega
      have same : l next ∈ A ↔ l next ∈ B := by simpa [D] using absent
      simpa [pathRow,hi,h,next,Finset.pair_comm] using pairChanged (apart next b).symm bDiff same
    · simpa [pathRow,hi,h] using singleChanged bDiff
  have sub : ({lo,hi} : Finset (Fin (m+1))) ⊆ univ.filter
      (fun j => (A ∩ pathRow l r j).card % 2 ≠ (B ∩ pathRow l r j).card % 2) := by
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact mem_filter.mpr ⟨mem_univ _,left⟩
    · rw [mem_singleton.mp hj]
      exact mem_filter.mpr ⟨mem_univ _,right⟩
  have dis : lo ≠ hi := by
    intro eq
    have val := congrArg Fin.val eq
    change a.val = b.val+1 at val
    change a.val ≤ b.val at hab
    omega
  simpa [dis] using card_le_card sub

end PEqualNP.Outside.L_lib_1952

namespace PEqualNP.Outside.L_lib_1952
open Classical Finset

def pathPosition (n d i : Nat) : Nat :=
  if i < d-2 then i else if i < n-3 then n-1-(i-(d-2)) else d-2+(i-(n-3))

def pathIndex (n d x : Nat) : Nat :=
  if x < d-2 then x else if x < d+1 then n-3+(x-(d-2)) else d-2+(n-1-x)

def pathOrder (n d : Nat) (hd : 5 ≤ d) (he : d+5 ≤ n) : Equiv.Perm (Fin n) where
  toFun i := ⟨pathPosition n d i.val, by have := i.isLt; unfold pathPosition; split_ifs <;> omega⟩
  invFun x := ⟨pathIndex n d x.val, by have := x.isLt; unfold pathIndex; split_ifs <;> omega⟩
  left_inv i := by
    apply Fin.ext; change pathIndex n d (pathPosition n d i.val) = i.val
    have := i.isLt; unfold pathIndex pathPosition; split_ifs <;> omega
  right_inv x := by
    apply Fin.ext; change pathPosition n d (pathIndex n d x.val) = x.val
    have := x.isLt; unfold pathPosition pathIndex; split_ifs <;> omega

variable {m : Nat}

def leftSite (e : Equiv.Perm (Fin (2*m))) (i : Fin m) : Fin (2*m) := e ⟨2*i.val,by omega⟩
def rightSite (e : Equiv.Perm (Fin (2*m))) (i : Fin m) : Fin (2*m) := e ⟨2*i.val+1,by omega⟩
def siteLabel (e : Equiv.Perm (Fin (2*m))) (x : Fin (2*m)) : Fin m :=
  ⟨(e.symm x).val/2,by have := (e.symm x).isLt; omega⟩

theorem sitesApart (e : Equiv.Perm (Fin (2*m))) (i j : Fin m) : leftSite e i ≠ rightSite e j := by
  intro eq
  have h := congrArg Fin.val (e.injective eq)
  change 2*i.val = 2*j.val+1 at h
  omega

theorem labelFiber (e : Equiv.Perm (Fin (2*m))) (i : Fin m) (x : Fin (2*m)) :
    siteLabel e x = i ↔ x = leftSite e i ∨ x = rightSite e i := by
  constructor
  · intro h
    have hi := congrArg Fin.val h
    change (e.symm x).val / 2 = i.val at hi
    have cases : (e.symm x).val = 2*i.val ∨ (e.symm x).val = 2*i.val+1 := by omega
    rcases cases with hl | hr
    · left; apply e.symm.injective; simpa [leftSite] using (Fin.ext hl)
    · right; apply e.symm.injective; simpa [rightSite] using (Fin.ext hr)
  · rintro (rfl | rfl) <;> apply Fin.ext <;> simp [siteLabel,leftSite,rightSite] <;> omega

theorem labelPaired (e : Equiv.Perm (Fin (2*m))) (i : Fin m) :
    (univ.filter (fun x => siteLabel e x = i)).card = 2 := by
  have h : univ.filter (fun x => siteLabel e x = i) = {leftSite e i,rightSite e i} := by
    ext x; simp [labelFiber]
  rw [h]; simp [sitesApart]

theorem left_in_row (e : Equiv.Perm (Fin (2*m))) (i : Fin m) (j : Fin (m+1)) :
    leftSite e i ∈ pathRow (leftSite e) (rightSite e) j ↔ j.val = i.val := by
  have one (a b : Fin m) : leftSite e a = leftSite e b ↔ a.val = b.val := by
    simp only [leftSite,Equiv.apply_eq_iff_eq,Fin.mk.injEq]; omega
  unfold pathRow
  split_ifs <;> simp [one,sitesApart] <;> omega

theorem right_in_row (e : Equiv.Perm (Fin (2*m))) (i : Fin m) (j : Fin (m+1)) :
    rightSite e i ∈ pathRow (leftSite e) (rightSite e) j ↔ j.val = i.val+1 := by
  have one (a b : Fin m) : rightSite e a = rightSite e b ↔ a.val = b.val := by
    simp only [rightSite,Equiv.apply_eq_iff_eq,Fin.mk.injEq]; omega
  have dis (a b : Fin m) : rightSite e a ≠ leftSite e b := (sitesApart e b a).symm
  unfold pathRow
  split_ifs <;> simp [one,dis] <;> omega

theorem pathReadOnce (e : Equiv.Perm (Fin (2*m))) : ReadOnce (pathRow (leftSite e) (rightSite e)) := by
  intro x
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have ma := (mem_filter.mp ha).2
  have mb := (mem_filter.mp hb).2
  rcases (labelFiber e (siteLabel e x) x).mp rfl with eq | eq
  · rw [eq, left_in_row] at ma mb
    exact Fin.ext (ma.trans mb.symm)
  · rw [eq, right_in_row] at ma mb
    exact Fin.ext (ma.trans mb.symm)

theorem explicitPathDetect (e : Equiv.Perm (Fin (2*m))) :
    Detect (siteLabel e) (pathRow (leftSite e) (rightSite e)) :=
  pathDetect _ _ _ (sitesApart e) (labelFiber e)

def indexFlip (i : Fin (2*m)) : Fin (2*m) :=
  ⟨if i.val % 2=0 then i.val+1 else i.val-1,by have := i.isLt; split_ifs <;> omega⟩

def indexSwap (m : Nat) : Equiv.Perm (Fin (2*m)) where
  toFun := indexFlip
  invFun := indexFlip
  left_inv i := by apply Fin.ext; simp only [indexFlip]; split_ifs <;> omega
  right_inv i := by apply Fin.ext; simp only [indexFlip]; split_ifs <;> omega

def swapMates (e : Equiv.Perm (Fin (2*m))) : Equiv.Perm (Fin (2*m)) :=
  e.symm.trans ((indexSwap m).trans e)

theorem swapLeft (e : Equiv.Perm (Fin (2*m))) (i : Fin m) : swapMates e (leftSite e i) = rightSite e i := by
  simp [swapMates,leftSite,rightSite,indexSwap,indexFlip]

theorem swapRight (e : Equiv.Perm (Fin (2*m))) (i : Fin m) : swapMates e (rightSite e i) = leftSite e i := by
  simp [swapMates,leftSite,rightSite,indexSwap,indexFlip,Nat.add_mod]

theorem sameLabel (e : Equiv.Perm (Fin (2*m))) (x : Fin (2*m)) : siteLabel e (swapMates e x) = siteLabel e x := by
  rcases (labelFiber e (siteLabel e x) x).mp rfl with eq | eq
  · rw [eq,swapLeft]
    exact ((labelFiber e _ _).mpr (.inr rfl)).trans ((labelFiber e _ _).mpr (.inl rfl)).symm
  · rw [eq,swapRight]
    exact ((labelFiber e _ _).mpr (.inl rfl)).trans ((labelFiber e _ _).mpr (.inr rfl)).symm

theorem noFixedMate (e : Equiv.Perm (Fin (2*m))) (x : Fin (2*m)) : x ≠ swapMates e x := by
  rcases (labelFiber e (siteLabel e x) x).mp rfl with eq | eq
  · rw [eq,swapLeft]; exact sitesApart e _ _
  · rw [eq,swapRight]; exact (sitesApart e _ _).symm

end PEqualNP.Outside.L_lib_1952

namespace PEqualNP.Outside.L_lib_1952
open Classical Finset
variable {V I K : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def Single (P : I → Finset V) (x : V) : Prop := ∃ j, P j = {x}
def Double (P : I → Finset V) (x y : V) : Prop := ∃ j, P j = {x,y}

theorem onlyNeighbor {P : I → Finset V} {w : V → K} {E : V → V → Prop}
    (shape : ∀ i, (P i).card ≤ 1 ∨ ∃ x y, E x y ∧ P i = {x,y})
    (ro : ReadOnce P) (check : Detect w P) {x mate z : V}
    (diff : x ≠ mate) (same : w x = w mate)
    (around : ∀ y, E x y ∨ E y x → y = mate ∨ y = z) :
    Single P x ∨ Double P x z := by
  have h := pairSeparated ro check diff same
  obtain ⟨i,hi⟩ := h.1
  rcases shape i with one | ⟨a,b,edge,eq⟩
  · left
    refine ⟨i,?_⟩
    ext y
    simp only [mem_singleton]
    exact ⟨fun hy => card_le_one.mp one y hy x hi, fun e => e ▸ hi⟩
  · have hit : x = a ∨ x = b := by simpa [eq] using hi
    rcases hit with rfl | rfl
    · rcases around b (.inl edge) with hm | rfl
      · exact False.elim (h.2 i hi (by simp [eq,← hm]))
      · exact Or.inr ⟨i,eq⟩
    · rcases around a (.inr edge) with hm | rfl
      · exact False.elim (h.2 i hi (by simp [eq,← hm]))
      · exact Or.inr ⟨i,eq.trans (pair_comm ..)⟩

theorem oddTriple {P : I → Finset V} (ro : ReadOnce P) {x y z : V}
    (xy : x ≠ y) (xz : x ≠ z)
    (hx : Single P x ∨ Double P x y) (hz : Single P z ∨ Double P z y) :
    Single P x ∨ Single P z := by
  rcases hx with h | ⟨i,hi⟩
  · exact Or.inl h
  rcases hz with h | ⟨j,hj⟩
  · exact Or.inr h
  have eq : i=j := oneRow ro (x:=y) (by simp [hi]) (by simp [hj])
  have hit : x ∈ P j := eq ▸ (by simp [hi] : x ∈ P i)
  simp [hj,xz,xy] at hit

theorem noThird {P : I → Finset V} (budget : (univ.filter (fun j => (P j).card=1)).card ≤ 2)
    {x y z : V} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : Single P x) (hy : Single P y) : ¬Single P z := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  rintro ⟨k,hk⟩
  have ij : i ≠ j := by rintro rfl; exact xy (singleton_injective (hi.symm.trans hj))
  have ik : i ≠ k := by rintro rfl; exact xz (singleton_injective (hi.symm.trans hk))
  have jk : j ≠ k := by rintro rfl; exact yz (singleton_injective (hj.symm.trans hk))
  have sub : ({i,j,k} : Finset I) ⊆ univ.filter (fun s => (P s).card = 1) := by
    intro s hs
    simp only [mem_insert,mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> simp [hi,hj,hk]
  have count := (card_le_card sub).trans budget
  simp [ij,ik,jk] at count

theorem closedCutImpossible {w : V → K} {P : I → Finset V}
    (check : Detect w P) (mate : Equiv.Perm V) (keep : ∀ x, w (mate x) = w x)
    (A B C : Finset V) (image : A.image mate = B) (distinct : A ≠ B)
    (dis : Disjoint A B) (cover : A ∪ B = C)
    (inside : ∀ j, Disjoint (P j) C ∨ P j ⊆ C ∧ (P j).card = 2) : False := by
  have test := check A (Equiv.refl _) mate (by simp) keep
  simp only [Equiv.refl_apply,image_id',image] at test
  have even (j : I) : (A ∩ P j).card % 2 = (B ∩ P j).card % 2 := by
    rcases inside j with outside | ⟨sub,sz⟩
    · have da : Disjoint A (P j) := outside.symm.mono_left (cover ▸ subset_union_left)
      have db : Disjoint B (P j) := outside.symm.mono_left (cover ▸ subset_union_right)
      simp [disjoint_iff_inter_eq_empty.mp da,disjoint_iff_inter_eq_empty.mp db]
    · have e : (A ∩ P j) ∪ (B ∩ P j) = P j := by rw [← union_inter_distrib_right,cover,inter_eq_right.mpr sub]
      have ds : Disjoint (A ∩ P j) (B ∩ P j) := dis.mono inter_subset_left inter_subset_left
      have cnt := congrArg Finset.card e
      rw [card_union_of_disjoint ds,sz] at cnt
      omega
  have fail := test distinct
  simpa [even] using fail

end PEqualNP.Outside.L_lib_1952

namespace PEqualNP.Outside.L_lib_1952
open Classical Finset
variable {m n : Nat}

def Next (x y : Fin n) : Prop := y.val = (x.val+1)%n

theorem next_cases {x y : Fin n} (h : Next x y) :
    y.val = x.val+1 ∨ (x.val+1=n ∧ y.val=0) := by
  unfold Next at h
  have hx := x.isLt
  by_cases lt : x.val+1<n
  · exact .inl (h.trans (Nat.mod_eq_of_lt lt))
  · have e : x.val+1=n := by omega
    exact .inr ⟨e,by simpa [e] using h⟩

def Good (w : Fin (2*m) → Fin m) (P : Fin (m+1) → Finset (Fin (2*m))) : Prop :=
  (∀ j, (P j).card ≤ 1 ∨ ∃ x y, Next x y ∧ P j = {x,y}) ∧ ReadOnce P ∧ Detect w P

noncomputable def Singles (P : Fin (m+1) → Finset (Fin (2*m))) : Finset (Fin (2*m)) :=
  univ.filter (fun x => Single P x)

theorem pathConsecutive {d : Nat} (hd : 5 ≤ d) (he : d+5 ≤ 2*m) (odd : d%2=1)
    (i j : Fin m) (step : j.val=i.val+1) :
    let e := pathOrder (2*m) d hd he
    Next (rightSite e i) (leftSite e j) ∨ Next (leftSite e j) (rightSite e i) := by
  dsimp only
  have hi := i.isLt
  have hj := j.isLt
  have bound (k : Fin (2*m)) : k.val < 2*m := k.isLt
  let e := pathOrder (2*m) d hd he
  let x := rightSite e i
  let y := leftSite e j
  have adj : y.val = x.val+1 ∨ x.val = y.val+1 := by
    change pathPosition (2*m) d (2*j.val) = pathPosition (2*m) d (2*i.val+1)+1 ∨
      pathPosition (2*m) d (2*i.val+1) = pathPosition (2*m) d (2*j.val)+1
    unfold pathPosition; split_ifs <;> omega
  rcases adj with h | h
  · left; change y.val=(x.val+1)%(2*m); rw [←h,Nat.mod_eq_of_lt y.isLt]
  · right; change x.val=(y.val+1)%(2*m); rw [←h,Nat.mod_eq_of_lt x.isLt]

theorem pathGood {d : Nat} (hd : 5 ≤ d) (he : d+5 ≤ 2*m) (odd : d%2=1) :
    let e := pathOrder (2*m) d hd he
    Good (siteLabel e) (pathRow (leftSite e) (rightSite e)) := by
  let e := pathOrder (2*m) d hd he
  refine ⟨?_,pathReadOnce e,explicitPathDetect e⟩
  intro j
  by_cases a : j.val<m <;> by_cases b : 0<j.val
  · right
    let l : Fin m := ⟨j.val,a⟩
    let r : Fin m := ⟨j.val-1,by omega⟩
    have h : l.val=r.val+1 := by dsimp [l,r]; omega
    have row : pathRow (leftSite e) (rightSite e) j = {leftSite e l,rightSite e r} := by simp [pathRow,a,b,l,r]
    rcases pathConsecutive hd he odd r l h with hdir | hdir
    · exact ⟨_,_,hdir,row.trans (pair_comm ..)⟩
    · exact ⟨_,_,hdir,row⟩
  all_goals left; simp [pathRow,a,b]

theorem pathSingles {d : Nat} (hd : 5 ≤ d) (he : d+5 ≤ 2*m) :
    let e := pathOrder (2*m) d hd he
    Singles (pathRow (leftSite e) (rightSite e)) =
      {⟨0, by omega⟩, (⟨d,by omega⟩ : Fin (2*m))} := by
  let e := pathOrder (2*m) d hd he
  let l := leftSite e
  let r := rightSite e
  have hm : 0<m := by omega
  have start : l ⟨0,hm⟩ = (⟨0,by omega⟩ : Fin (2*m)) := by
    apply Fin.ext; change pathPosition (2*m) d 0=0; unfold pathPosition; split_ifs <;> omega
  have stop : r ⟨m-1,by omega⟩ = (⟨d,by omega⟩ : Fin (2*m)) := by
    apply Fin.ext; change pathPosition (2*m) d (2*(m-1)+1)=d; unfold pathPosition; split_ifs <;> omega
  let a : Fin (2*m) := ⟨0,by omega⟩
  let b : Fin (2*m) := ⟨d,by omega⟩
  change Singles (pathRow l r) = {a,b}
  apply Finset.ext
  intro x
  change x ∈ Finset.filter (fun z => Single (pathRow l r) z) Finset.univ ↔ x ∈ ({a,b} : Finset _)
  rw [Finset.mem_filter]
  simp only [mem_univ,true_and,mem_insert,mem_singleton,Single]
  constructor
  · rintro ⟨j,hj⟩
    by_cases first : j.val=0
    · left
      have s : pathRow l r j = {a} := by simpa [pathRow,first,hm,a,start]
      exact singleton_injective (hj.symm.trans s)
    by_cases last : j.val=m
    · right
      have s : pathRow l r j = {b} := by simpa [pathRow,last,hm,b,stop]
      exact singleton_injective (hj.symm.trans s)
    · have a1 : j.val<m := by have := j.isLt; omega
      have b1 : 0<j.val := by omega
      have nc := congrArg Finset.card hj
      simp [pathRow,a1,b1,l,r,sitesApart] at nc
  · rintro (rfl | rfl)
    · exact ⟨⟨0,by omega⟩,by simp [pathRow,hm,a,start]⟩
    · exact ⟨⟨m,by omega⟩,by simp [pathRow,hm,b,stop]⟩

theorem noClosedLabelCut (e : Equiv.Perm (Fin (2*m))) (P : Fin (m+1) → Finset (Fin (2*m)))
    (check : Detect (siteLabel e) P) (T : Finset (Fin m)) (nz : T.Nonempty)
    (C : Finset (Fin (2*m))) (fiber : ∀ x, x ∈ C ↔ siteLabel e x ∈ T)
    (inside : ∀ j, Disjoint (P j) C ∨ P j ⊆ C ∧ (P j).card=2) : False := by
  let A := T.image (leftSite e)
  let B := T.image (rightSite e)
  have dis : Disjoint A B := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,eq⟩ := mem_image.mp hy
    exact sitesApart e i j eq.symm
  have distinct : A ≠ B := by
    intro eq
    obtain ⟨i,hi⟩ := nz
    have h : leftSite e i ∈ A := mem_image_of_mem _ hi
    exact disjoint_left.mp dis h (eq ▸ h)
  have image : A.image (swapMates e) = B := by
    ext x; simp [A,B,image_image,Function.comp_def,swapLeft]
  have cover : A ∪ B = C := by
    ext x
    rw [fiber]
    constructor
    · intro hx
      rcases mem_union.mp hx with hl | hr
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
        rwa [(labelFiber e i _).mpr (Or.inl rfl)]
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
        rwa [(labelFiber e i _).mpr (Or.inr rfl)]
    · intro hi
      rcases (labelFiber e (siteLabel e x) x).mp rfl with hl | hr
      · exact mem_union_left _ (mem_image.mpr ⟨_,hi,hl.symm⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨_,hi,hr.symm⟩)
  exact closedCutImpossible check (swapMates e) (sameLabel e) A B C image distinct dis cover inside

end PEqualNP.Outside.L_lib_1952

namespace PEqualNP.Outside.L_lib_1952
open Classical Finset
variable {m : Nat} {P : Fin (m+1) → Finset (Fin (2*m))}

theorem forbidsSingle {x y : Fin (2*m)} (h : Single P x) (ne : y ≠ x) (ro : ReadOnce P)
    (j : Fin (m+1)) (hx : x ∈ P j) (hy : y ∈ P j) : False := by
  obtain ⟨i,hi⟩ := h
  have e : i=j := oneRow ro (by simpa [hi] : x ∈ P i) hx
  exact ne (mem_singleton.mp (hi ▸ (e.symm ▸ hy)))

theorem forbidsDouble {a b c : Fin (2*m)} (h : Double P a b) (ca : c ≠ a) (cb : c ≠ b) (ro : ReadOnce P)
    (j : Fin (m+1)) (hb : b ∈ P j) (hc : c ∈ P j) : False := by
  obtain ⟨i,hi⟩ := h
  have e : i=j := oneRow ro (by simp [hi] : b ∈ P i) hb
  have hc' : c ∈ ({a,b} : Finset _) := hi ▸ (e.symm ▸ hc)
  simpa [ca,cb] using hc'

theorem cutRows {w : Fin (2*m) → Fin m} (good : Good w P) (C : Finset (Fin (2*m)))
    (nos : ∀ x ∈ C, ¬ Single P x)
    (barrier : ∀ x ∈ C, ∀ y ∉ C, Next x y ∨ Next y x →
      ∀ j, x ∈ P j → y ∈ P j → False) :
    ∀ j, Disjoint (P j) C ∨ P j ⊆ C ∧ (P j).card=2 := by
  intro j
  by_cases h : Disjoint (P j) C
  · exact .inl h
  right
  obtain ⟨x,hx,xc⟩ := not_disjoint_iff.mp h
  rcases good.1 j with small | ⟨a,b,ab,eq⟩
  · exfalso; apply nos x xc
    refine ⟨j,?_⟩
    ext z; simp only [mem_singleton]
    exact ⟨fun hz => card_le_one.mp small z hz x hx, fun e => e ▸ hx⟩
  · have ax : x=a ∨ x=b := by simpa [eq] using hx
    have ha : a ∈ P j := by simp [eq]
    have hb : b ∈ P j := by simp [eq]
    have ac : a ∈ C := by
      rcases ax with eqx | eqx
      · exact eqx ▸ xc
      · by_contra na; exact barrier b (eqx ▸ xc) a na (.inr ab) j hb ha
    have bc : b ∈ C := by
      by_contra nb; exact barrier a ac b nb (.inl ab) j ha hb
    have ne : a ≠ b := by rintro rfl; exact nos a ac ⟨j,by simpa using eq⟩
    rw [eq]
    constructor
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact ac
      · exact (mem_singleton.mp hz).symm ▸ bc
    · simp [ne]

theorem layoutBudget {e : Equiv.Perm (Fin (2*m))} (good : Good (siteLabel e) P) :
    (univ.filter (fun j => (P j).card=1)).card ≤ 2 := by
  apply singletonBudget
  · intro x; exact (pairSeparated good.2.1 good.2.2 (noFixedMate e x) (sameLabel e x).symm).1
  · intro j
    rcases good.1 j with h | ⟨x,y,_,eq⟩
    · omega
    · rw [eq]; exact card_le_two

def EndpointChoice {m : Nat} (d : Nat) (x z : Fin (2*m)) : Prop :=
  (x.val=0 ∧ z.val=2*m-1) ∨ (x.val=2*m-2 ∧ z.val=2*m-1) ∨
  (x.val=d ∧ z.val=d+1) ∨ (x.val=d+2 ∧ z.val=d+1) ∨ (x.val=d-4 ∧ z.val=d-3)

theorem endpointRow {d : Nat} (hd : 5 ≤ d) (he : d+5 ≤ 2*m) (odd : d%2=1)
    (good : Good (siteLabel (pathOrder (2*m) d hd he)) P) {x z : Fin (2*m)} (pos : EndpointChoice d x z) :
    Single P x ∨ Double P x z := by
  let e := pathOrder (2*m) d hd he
  apply onlyNeighbor good.1 good.2.1 good.2.2 (noFixedMate e x) (sameLabel e x).symm
  intro y adj
  by_cases yz : y=z
  · exact .inr yz
  left
  have nv : y.val ≠ z.val := fun eq => yz (Fin.ext eq)
  have nb : y.val=x.val+1 ∨ x.val=y.val+1 ∨ (x.val=0 ∧ y.val+1=2*m) ∨ (x.val+1=2*m ∧ y.val=0) := by
    rcases adj with h | h <;> rcases next_cases h with h | h <;> omega
  have yx : y ≠ x := by intro h; rw [h] at nb; omega
  have xy : siteLabel e y = siteLabel e x := by
    apply Fin.ext
    change pathIndex (2*m) d y.val / 2 = pathIndex (2*m) d x.val / 2
    have h1 := x.isLt; have h2 := y.isLt
    rcases pos with h | h | h | h | h <;> rcases h with ⟨xv,zv⟩ <;>
      rcases nb with h | h | h | h <;> unfold pathIndex <;> split_ifs <;> omega
  have fx := (labelFiber e (siteLabel e x) x).mp rfl
  have fy := (labelFiber e (siteLabel e x) y).mp xy
  rcases fx with h | h <;> rcases fy with h' | h'
  · exact False.elim (yx (h'.trans h.symm))
  · rw [h,swapLeft]; exact h'
  · rw [h,swapRight]; exact h'
  · exact False.elim (yx (h'.trans h.symm))

end PEqualNP.Outside.L_lib_1952

namespace PEqualNP.Outside.L_lib_1952
open Classical Finset

theorem uniqueAtOrigin {m d : Nat} (hd : 5 ≤ d) (he : d+5 ≤ 2*m) (odd : d%2=1)
    {P : Fin (m+1) → Finset (Fin (2*m))} (good : Good (siteLabel (pathOrder (2*m) d hd he)) P) :
    Singles P = {⟨0,by omega⟩,(⟨d,by omega⟩ : Fin (2*m))} := by
  let e := pathOrder (2*m) d hd he
  let v0 : Fin (2*m) := ⟨0,by omega⟩
  let v1 : Fin (2*m) := ⟨d-4,by omega⟩
  let v2 : Fin (2*m) := ⟨d-3,by omega⟩
  let v5 : Fin (2*m) := ⟨d,by omega⟩
  let v6 : Fin (2*m) := ⟨d+1,by omega⟩
  let v7 : Fin (2*m) := ⟨d+2,by omega⟩
  let v8 : Fin (2*m) := ⟨2*m-2,by omega⟩
  let v9 : Fin (2*m) := ⟨2*m-1,by omega⟩
  have leftEnd : Single P v0 ∨ Single P v8 :=
    oddTriple (y:=v9) good.2.1 (by simp [v0,v9]; omega) (by simp [v0,v8]; omega)
      (endpointRow hd he odd good (.inl ⟨rfl,rfl⟩))
      (endpointRow hd he odd good (.inr (.inl ⟨rfl,rfl⟩)))
  have rightEnd : Single P v5 ∨ Single P v7 :=
    oddTriple (y:=v6) good.2.1 (by simp [v5,v6]) (by simp [v5,v7])
      (endpointRow hd he odd good (.inr (.inr (.inl ⟨rfl,rfl⟩))))
      (endpointRow hd he odd good (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))))
  obtain ⟨L,hl,sl⟩ : ∃ L, (L=v0 ∨ L=v8) ∧ Single P L := by
    rcases leftEnd with h | h
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨_,.inr rfl,h⟩
  obtain ⟨R,hr,sr⟩ : ∃ R, (R=v5 ∨ R=v7) ∧ Single P R := by
    rcases rightEnd with h | h
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨_,.inr rfl,h⟩
  have lv : L.val=0 ∨ L.val=2*m-2 := hl.imp (congrArg Fin.val) (congrArg Fin.val)
  have rv : R.val=d ∨ R.val=d+2 := hr.imp (congrArg Fin.val) (congrArg Fin.val)
  have lr : L ≠ R := fun eq => by have := congrArg Fin.val eq; omega
  have only (x) (sx : Single P x) : x=L ∨ x=R := by
    by_contra! diff
    exact noThird (layoutBudget good) lr (Ne.symm diff.1) (Ne.symm diff.2) sl sr sx
  have ns1 : ¬Single P v1 := by
    intro sx
    rcases (only v1 sx).imp (congrArg Fin.val) (congrArg Fin.val) with h | h <;> dsimp [v1] at h <;> omega
  have domino : Double P v1 v2 :=
    (endpointRow hd he odd good (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))).resolve_left ns1
  have adjacent {x y : Fin (2*m)} (h : Next x y ∨ Next y x) :
      y.val=x.val+1 ∨ x.val=y.val+1 ∨ (x.val=0 ∧ y.val+1=2*m) ∨ (x.val+1=2*m ∧ y.val=0) := by
    rcases h with h | h <;> rcases next_cases h with h | h <;> omega
  have chosenLeft : L=v0 := by
    rcases hl with h | h
    · exact h
    exfalso
    have lv8 : L.val=2*m-2 := congrArg Fin.val h
    let C : Finset (Fin (2*m)) := univ.filter (fun x => x.val ≤ d-3 ∨ x.val=2*m-1)
    let T : Finset (Fin m) := univ.filter (fun i => 2*i.val<d-1)
    have fiber x : x ∈ C ↔ siteLabel e x ∈ T := by
      simp only [C,T,mem_filter,mem_univ,true_and]
      change (_ ∨ _) ↔ 2*(pathIndex (2*m) d x.val / 2)<d-1
      have := x.isLt; unfold pathIndex; split_ifs <;> omega
    apply noClosedLabelCut e P good.2.2 T (by exact ⟨⟨0,by omega⟩,by simp [T]; omega⟩) C fiber
    apply cutRows good
    · intro x xc sx
      simp only [C,mem_filter,mem_univ,true_and] at xc
      rcases (only x sx).imp (congrArg Fin.val) (congrArg Fin.val) with hx | hx <;> omega
    · intro x xc y yc adj j xj yj
      simp only [C,mem_filter,mem_univ,true_and] at xc yc
      have nb := adjacent adj
      have xm := x.isLt; have ym := y.isLt
      have edges : (x.val=2*m-1 ∧ y.val=2*m-2) ∨ (x.val=d-3 ∧ y.val=d-2) := by omega
      rcases edges with ⟨a,b⟩ | ⟨a,b⟩
      · have yL : y=L := Fin.ext (by omega)
        exact forbidsSingle sl (fun eq => by have := congrArg Fin.val eq; omega) good.2.1 j (yL ▸ yj) xj
      · have x2 : x=v2 := Fin.ext a
        exact forbidsDouble domino
          (fun eq => by have h := congrArg Fin.val eq; dsimp [v1] at h; omega)
          (fun eq => by have h := congrArg Fin.val eq; dsimp [v2] at h; omega) good.2.1 j (x2 ▸ xj) yj
  have chosenRight : R=v5 := by
    rcases hr with h | h
    · exact h
    exfalso
    have r7 : R.val=d+2 := congrArg Fin.val h
    let C : Finset (Fin (2*m)) := univ.filter (fun x => d-2 ≤ x.val ∧ x.val ≤ d+1)
    let T : Finset (Fin m) := univ.filter (fun i => 2*m-4 ≤ 2*i.val)
    have fiber x : x ∈ C ↔ siteLabel e x ∈ T := by
      simp only [C,T,mem_filter,mem_univ,true_and]
      change (_ ∧ _) ↔ 2*m-4 ≤ 2*(pathIndex (2*m) d x.val / 2)
      have := x.isLt; unfold pathIndex; split_ifs <;> omega
    apply noClosedLabelCut e P good.2.2 T (by exact ⟨⟨m-1,by omega⟩,by simp [T]; omega⟩) C fiber
    apply cutRows good
    · intro x xc sx
      simp only [C,mem_filter,mem_univ,true_and] at xc
      rcases (only x sx).imp (congrArg Fin.val) (congrArg Fin.val) with hx | hx <;> omega
    · intro x xc y yc adj j xj yj
      simp only [C,mem_filter,mem_univ,true_and] at xc yc
      have nb := adjacent adj
      have xm := x.isLt; have ym := y.isLt
      have edges : (x.val=d+1 ∧ y.val=d+2) ∨ (x.val=d-2 ∧ y.val=d-3) := by omega
      rcases edges with ⟨a,b⟩ | ⟨a,b⟩
      · have yR : y=R := Fin.ext (by omega)
        exact forbidsSingle sr (fun eq => by have := congrArg Fin.val eq; omega) good.2.1 j (yR ▸ yj) xj
      · have y2 : y=v2 := Fin.ext b
        exact forbidsDouble domino
          (fun eq => by have h := congrArg Fin.val eq; dsimp [v1] at h; omega)
          (fun eq => by have h := congrArg Fin.val eq; dsimp [v2] at h; omega) good.2.1 j (y2 ▸ yj) xj
  change Singles P = {v0,v5}
  apply Finset.ext
  intro x
  unfold Singles
  simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  constructor
  · intro sx
    simpa [chosenLeft,chosenRight] using only x sx
  · rintro (rfl | rfl)
    · exact chosenLeft ▸ sl
    · exact chosenRight ▸ sr

end PEqualNP.Outside.L_lib_1952

namespace PEqualNP.Outside.L_lib_1952
open Classical Finset
variable {m n : Nat}

def rotation (a : Fin n) : Equiv.Perm (Fin n) where
  toFun x := ⟨if x.val+a.val<n then x.val+a.val else x.val+a.val-n,
    by have := x.isLt; have := a.isLt; split_ifs <;> omega⟩
  invFun y := ⟨if a.val≤y.val then y.val-a.val else y.val+n-a.val,
    by have := y.isLt; have := a.isLt; split_ifs <;> omega⟩
  left_inv x := by apply Fin.ext; dsimp only; have := x.isLt; have := a.isLt; split_ifs <;> omega
  right_inv y := by apply Fin.ext; dsimp only; have := y.isLt; have := a.isLt; split_ifs <;> omega

theorem next_iff {x y : Fin n} : Next x y ↔ y.val=x.val+1 ∨ (x.val+1=n ∧ y.val=0) := by
  refine ⟨next_cases,?_⟩
  rintro (eq | ⟨eq,z⟩)
  · change y.val=(x.val+1)%n; rw [←eq,Nat.mod_eq_of_lt y.isLt]
  · change y.val=(x.val+1)%n; simp [z,eq]

theorem rotatedNext (a x y : Fin n) : Next (rotation a x) (rotation a y) ↔ Next x y := by
  rw [next_iff,next_iff]
  dsimp [rotation]
  have := a.isLt; have := x.isLt; have := y.isLt
  split_ifs <;> omega

def moveRows (e : Equiv.Perm (Fin (2*m))) (P : Fin (m+1) → Finset (Fin (2*m))) :=
  fun j => (P j).map e.toEmbedding

theorem moveBack (e : Equiv.Perm (Fin (2*m))) (P : Fin (m+1) → Finset (Fin (2*m))) :
    moveRows e.symm (moveRows e P) = P := by
  funext j
  apply Finset.ext; intro x; simp [moveRows,mem_map_equiv]

theorem moveSingles (e : Equiv.Perm (Fin (2*m))) (P : Fin (m+1) → Finset (Fin (2*m))) :
    Singles (moveRows e P) = (Singles P).map e.toEmbedding := by
  apply Finset.ext; intro x
  rw [mem_map_equiv]
  change x ∈ Finset.filter (fun z => Single (moveRows e P) z) Finset.univ ↔
    e.symm x ∈ Finset.filter (fun z => Single P z) Finset.univ
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [mem_univ,true_and,Single,moveRows]
  constructor
  · rintro ⟨j,h⟩
    refine ⟨j,?_⟩
    apply Finset.ext; intro y
    have v := congrArg (fun s : Finset (Fin (2*m)) => e y ∈ s) h
    simpa [mem_map_equiv,Equiv.eq_symm_apply] using (iff_of_eq v)
  · rintro ⟨j,h⟩; exact ⟨j,by simp [h]⟩

theorem moveGood (e : Equiv.Perm (Fin (2*m))) (adj : ∀ x y, Next x y → Next (e x) (e y))
    {w : Fin (2*m) → Fin m} {P : Fin (m+1) → Finset (Fin (2*m))} (h : Good w P) :
    Good (fun x => w (e.symm x)) (moveRows e P) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro j; rcases h.1 j with sz | ⟨x,y,xy,eq⟩
    · left; simpa [moveRows] using sz
    · right; exact ⟨e x,e y,adj x y xy,by simp [moveRows,eq]⟩
  · intro x; simpa only [moveRows,mem_map_equiv] using h.2.1 (e.symm x)
  · intro U π ρ hp hr
    let Q := U.map e.symm.toEmbedding
    let conjugate (p : Equiv.Perm (Fin (2*m))) := e.trans (p.trans e.symm)
    have pres (p : Equiv.Perm (Fin (2*m))) (h0 : ∀ x, w (e.symm (p x)) = w (e.symm x))
        (x : Fin (2*m)) : w (conjugate p x) = w x := by simpa [conjugate] using h0 (e x)
    have img (p : Equiv.Perm (Fin (2*m))) :
        Q.image (conjugate p) = (U.image p).map e.symm.toEmbedding := by
      apply Finset.ext; intro x
      simp only [Q,mem_image,mem_map_equiv,Equiv.symm_symm]
      constructor
      · rintro ⟨y,hy,rfl⟩; exact ⟨e y,hy,by simp [conjugate]⟩
      · rintro ⟨y,hy,eq⟩
        exact ⟨e.symm y,by simpa using hy,by simpa [conjugate,eq]⟩
    have result := h.2.2 Q (conjugate π) (conjugate ρ) (pres π hp) (pres ρ hr)
    dsimp only at result ⊢
    rw [img,img] at result
    intro different
    have neq : (U.image π).map e.symm.toEmbedding ≠ (U.image ρ).map e.symm.toEmbedding := by
      intro same
      apply different
      apply Finset.ext; intro x
      have v := congrArg (fun s : Finset (Fin (2*m)) => e.symm x ∈ s) same
      simpa [mem_map_equiv] using iff_of_eq v
    have size (A : Finset (Fin (2*m))) (j) :
        ((A.map e.symm.toEmbedding) ∩ P j).card = (A ∩ moveRows e P j).card := by
      have sets : (((A.map e.symm.toEmbedding) ∩ P j).map e.toEmbedding) = A ∩ moveRows e P j := by
        apply Finset.ext; intro x; simp [moveRows,mem_map_equiv]
      rw [←sets,card_map]
    simpa only [size] using result neq

theorem rotatePaired (e : Equiv.Perm (Fin (2*m))) (w : Fin (2*m) → Fin m)
    (paired : ∀ i, (univ.filter (fun x => w x=i)).card = 2) (i : Fin m) :
    (univ.filter (fun x => w (e.symm x)=i)).card = 2 := by
  have eq : univ.filter (fun x => w (e.symm x)=i) = (univ.filter (fun x => w x=i)).map e.toEmbedding := by
    apply Finset.ext; intro x; simp [mem_map_equiv]
  rw [eq,card_map,paired]

end PEqualNP.Outside.L_lib_1952

namespace PEqualNP.Outside.L_lib_1952
open Classical Finset

theorem offsetValue {n : Nat} (a b : Fin n) :
    (b.val+n-a.val)%n = ((rotation a).symm b).val := by
  change (b.val+n-a.val)%n = if a.val≤b.val then b.val-a.val else b.val+n-a.val
  have ha:=a.isLt; have hb:=b.isLt
  split_ifs with h
  · rw [show b.val+n-a.val=(b.val-a.val)+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem prescribed (m : Nat) (_hm : 5 ≤ m) (a b : Fin (2*m))
    (parity : a.val % 2 ≠ b.val % 2)
    (forward : 5 ≤ (b.val+2*m-a.val)%(2*m)) (backward : 5 ≤ (a.val+2*m-b.val)%(2*m)) :
    ∃ w : Fin (2*m) → Fin m, (∀ i, (univ.filter (fun x => w x=i)).card=2) ∧
      ∀ S, (∃ P, Good w P ∧ Singles P=S) ↔ S={a,b} := by
  let rot := rotation a
  let d := (rot.symm b).val
  have hd : 5 ≤ d := by simpa only [offsetValue] using forward
  have ha:=a.isLt; have hb:=b.isLt
  rw [offsetValue] at backward
  have he : d+5 ≤ 2*m := by
    change 5 ≤ if b.val≤a.val then a.val-b.val else a.val+2*m-b.val at backward
    change (if a.val≤b.val then b.val-a.val else b.val+2*m-a.val)+5 ≤ 2*m
    split_ifs at * <;> omega
  have odd : d%2=1 := by
    change (if a.val≤b.val then b.val-a.val else b.val+2*m-a.val)%2=1
    split_ifs <;> omega
  let e := pathOrder (2*m) d hd he
  let w := fun x => siteLabel e (rot.symm x)
  let z : Fin (2*m) := ⟨0,by omega⟩
  let t : Fin (2*m) := ⟨d,by omega⟩
  have az : rot z = a := by apply Fin.ext; change (if 0+a.val<2*m then 0+a.val else 0+a.val-2*m)=a.val; simp [ha]
  have bt : rot t = b := rot.apply_symm_apply b
  have fwd (x y : Fin (2*m)) : Next x y → Next (rot x) (rot y) := (rotatedNext a x y).mpr
  have rev (x y : Fin (2*m)) : Next x y → Next (rot.symm x) (rot.symm y) := by
    intro h
    apply (rotatedNext a _ _).mp
    simpa [rot] using h
  have move (Q : Fin (m+1) → Finset (Fin (2*m))) (h : Singles Q={z,t}) :
      Singles (moveRows rot Q)={a,b} := by rw [moveSingles,h]; simp [az,bt]
  refine ⟨w, rotatePaired rot (siteLabel e) (labelPaired e), ?_⟩
  intro S
  constructor
  · rintro ⟨P,g,eq⟩
    let Q := moveRows rot.symm P
    have base : Good (siteLabel e) Q := by simpa [w,Q] using moveGood rot.symm rev g
    have endpoints : Singles Q = {z,t} := uniqueAtOrigin hd he odd base
    have back : moveRows rot Q=P := by simpa [Q] using moveBack rot.symm P
    rw [←eq,←back]; exact move Q endpoints
  · rintro rfl
    let Q := pathRow (leftSite e) (rightSite e)
    have works : Good (siteLabel e) Q := pathGood hd he odd
    exact ⟨moveRows rot Q,moveGood rot fwd works,move Q (pathSingles hd he)⟩

end PEqualNP.Outside.L_lib_1952

theorem PEqualNP.Outside.L_lib_1952 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (m : Nat), 5 ≤ m →
  let n := 2*m
  let Col := Finset (Fin n)
  let ListOfScans := Fin (m+1) → Col
  let paired := fun w : Fin n → Fin m => ∀ a, (Finset.univ.filter (fun i => w i = a)).card = 2
  let next := fun x y : Fin n => y.val = (x.val+1) % n
  let works := fun (w : Fin n → Fin m) (P : ListOfScans) =>
    (∀ j, (P j).card ≤ 1 ∨ ∃ x y, next x y ∧ P j = {x,y}) ∧
    (∀ x : Fin n, (Finset.univ.filter (fun j => x ∈ P j)).card ≤ 1) ∧
    ∀ (U : Col) (π ρ : Equiv.Perm (Fin n)),
      (∀ x, w (π x) = w x) → (∀ x, w (ρ x) = w x) →
      let A := U.image (fun x => π x)
      let B := U.image (fun x => ρ x)
      A ≠ B → 2 ≤ (Finset.univ.filter (fun j =>
        (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2)).card
  let possible := fun (w : Fin n → Fin m) (S : Col) =>
    ∃ P, works w P ∧ (Finset.univ.filter (fun x : Fin n => ∃ j, P j = {x})) = S
  ∀ a b : Fin n, a.val % 2 ≠ b.val % 2 →
    5 ≤ (b.val+n-a.val) % n → 5 ≤ (a.val+n-b.val) % n →
    ∃ w, paired w ∧ ∀ S, possible w S ↔ S = {a,b}) := by
  dsimp only
  intro m hm a b hpar hfor hback
  have claim := PEqualNP.Outside.L_lib_1952.prescribed m hm a b hpar hfor hback
  unfold PEqualNP.Outside.L_lib_1952.Good PEqualNP.Outside.L_lib_1952.Next PEqualNP.Outside.L_lib_1952.Detect PEqualNP.Outside.L_lib_1952.ReadOnce PEqualNP.Outside.L_lib_1952.Singles PEqualNP.Outside.L_lib_1952.Single at claim
  convert! claim using 1 <;> congr! <;> apply Subsingleton.elim
