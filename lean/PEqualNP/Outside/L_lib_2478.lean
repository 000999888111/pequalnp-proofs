import PEqualNP.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

namespace PEqualNP.Outside.L_lib_2478_aux.Base
open Finset
noncomputable section
open Classical
def cube {n : ℕ} (z : Fin n → ℤ) := ∀ i, (z i).natAbs ≤ 1
def plus {n : ℕ} (z : Fin n → ℤ) := univ.filter fun i => z i = 1
end
end PEqualNP.Outside.L_lib_2478_aux.Base

namespace PEqualNP.Outside.L_lib_2478_aux.Base

lemma run_factor {p q j : ℕ} (hj : 1 ≤ j) (hjq : j ≤ q) (hqp : q ≤ p) :
    (q-j)*(2*p-1-j) ≤ (p-j)*(2*q-1-j) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hqp
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hjq
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hj
  have a : 2*((1+u+w)+v)-1-(1+u)=u+2*w+2*v := by omega
  have b : 2*(1+u+w)-1-(1+u)=u+2*w := by omega
  have c : (1+u+w)+v-(1+u)=w+v := by omega
  rw [a,b,c]
  simp only [Nat.add_sub_cancel_left]
  ring_nf
  omega

lemma triple_run {p q : ℕ} (hq : 3 ≤ q) (hqp : q ≤ p) :
    q.descFactorial 3 * (2*p-1).descFactorial 3 ≤ p.descFactorial 3 * (2*q-1).descFactorial 3 := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hqp
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hq
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,mul_one]
  have a : 2*(3+u+v)-1=5+2*u+2*v := by omega
  have b : 2*(3+u)-1=5+2*u := by omega
  rw [a,b]
  simp only [show 5+2*u+2*v-2=3+2*u+2*v by omega,
    show 5+2*u+2*v-1=4+2*u+2*v by omega,show 5+2*u-2=3+2*u by omega,
    show 5+2*u-1=4+2*u by omega,show 3+u+v-2=1+u+v by omega,
    show 3+u+v-1=2+u+v by omega,show 3+u-2=1+u by omega,show 3+u-1=2+u by omega]
  ring_nf
  omega

lemma run_ratio {p q s : ℕ} (hs : 3 ≤ s) (hsq : s ≤ q) (hqp : q ≤ p) :
    q.descFactorial s * (2*p-1).descFactorial s ≤ p.descFactorial s * (2*q-1).descFactorial s := by
  induction s,hs using Nat.le_induction with
  | base => exact triple_run hsq hqp
  | succ s hs ih =>
    have a := run_factor (j := s) (by omega) (by omega : s ≤ q) hqp
    have b := ih (by omega)
    simp only [Nat.descFactorial_succ]
    calc
      _ = ((q-s)*(2*p-1-s)) * (q.descFactorial s * (2*p-1).descFactorial s) := by ring
      _ ≤ ((p-s)*(2*q-1-s)) * (p.descFactorial s * (2*q-1).descFactorial s) := Nat.mul_le_mul a b
      _ = _ := by ring
end PEqualNP.Outside.L_lib_2478_aux.Base

namespace PEqualNP.Outside.L_lib_2478_aux.Base
open Finset
open scoped Fin.CommRing
noncomputable section
open Classical
variable {L : ℕ} [NeZero L]
def block (s : ℕ) (x : Fin L) := (range s).image (fun k : ℕ => x+(k:Fin L))
def hits (s : ℕ) (S : Finset (Fin L)) (x : Fin L) := x-1 ∉ S ∧ block s x ⊆ S
def marked (s : ℕ) (S : Finset (Fin L)) := univ.filter (hits s S)

lemma block_card {s : ℕ} (hs : s≤L) (x : Fin L) : (block s x).card=s := by
  apply Eq.trans (card_image_of_injOn (f := fun k : ℕ => x+(k:Fin L)) ?_) (card_range _)
  intro a ha b hb he
  have e : (a:Fin L) = (b:Fin L) := add_left_cancel he
  have h := congrArg Fin.val e
  simpa [Fin.val_natCast,Nat.mod_eq_of_lt ((mem_range.mp ha).trans_le hs),
    Nat.mod_eq_of_lt ((mem_range.mp hb).trans_le hs)] using h

lemma marker_out {s : ℕ} (hs : s<L) (x : Fin L) : x-1 ∉ block s x := by
  intro hm
  obtain ⟨k,hk,he⟩ := mem_image.mp hm
  have hk' := mem_range.mp hk
  have e : x+(k:Fin L)+1=x := by rw [he,sub_add_cancel]
  have ee : (↑(k+1):Fin L)=0 := by
    apply add_left_cancel (a := x)
    push_cast
    simpa [← add_assoc] using e
  have := congrArg Fin.val ee
  change (k+1)%L = 0 at this
  rw [Nat.mod_eq_of_lt (show k+1<L by omega)] at this
  omega

lemma marker_of_overlap {s i j : ℕ} {x y : Fin L} (hij : i<j) (hj : j<s)
    (e : x+(i:Fin L)=y+(j:Fin L)) : x-1 ∈ block s y := by
  let d := j-i-1
  have hd : i+d+1=j := by dsimp [d]; omega
  refine mem_image.mpr ⟨d,mem_range.mpr (by dsimp [d]; omega),?_⟩
  apply eq_sub_iff_add_eq.mpr
  apply add_left_cancel (a := (i:Fin L))
  calc
    _ = y+((i+d+1:ℕ):Fin L) := by push_cast; abel
    _ = x+(i:Fin L) := by rw [hd,e]
    _ = _ := add_comm _ _

lemma blocks_disjoint {s : ℕ} {S : Finset (Fin L)} {x y : Fin L}
    (hx : hits s S x) (hy : hits s S y) (ne : x ≠ y) : Disjoint (block s x) (block s y) := by
  apply disjoint_left.mpr
  intro k hk hl
  obtain ⟨i,hi,ei⟩ := mem_image.mp hk
  obtain ⟨j,hj,ej⟩ := mem_image.mp hl
  have e := ei.trans ej.symm
  rcases lt_trichotomy i j with hij|hij|hij
  · exact hx.1 (hy.2 (marker_of_overlap hij (mem_range.mp hj) e))
  · subst j
    exact ne (add_right_cancel e)
  · exact hy.1 (hx.2 (marker_of_overlap hij (mem_range.mp hi) e.symm))

lemma marks_per_word {s : ℕ} (hs : s≤L) (S : Finset (Fin L)) : (marked s S).card*s ≤ S.card := by
  have hd : ((marked s S : Finset _) : Set (Fin L)).PairwiseDisjoint (block s) :=
    fun _ hx _ hy hne => blocks_disjoint (mem_filter.mp hx).2 (mem_filter.mp hy).2 hne
  have sub : (marked s S).biUnion (block s) ⊆ S := by
    intro a ha
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp ha
    exact ((mem_filter.mp hj).2).2 h
  have hc := card_le_card sub
  rwa [card_biUnion hd,show (fun j : Fin L => (block s j).card) = (fun _ => s) from funext (block_card hs),sum_const,nsmul_eq_mul] at hc

def words (p : ℕ) (L : ℕ) := (univ : Finset (Fin L)).powersetCard p
lemma words_per_mark {s p : ℕ} (hs : s<L) (hp : s≤p) (x : Fin L) :
    ((words p L).filter fun S => hits s S x).card=(L-s-1).choose (p-s) := by
  let B := block s x
  let O : Finset (Fin L) := (insert (x-1) B)ᶜ
  have hc : B.card=s := block_card hs.le x
  have hO : O.card=L-s-1 := by
    dsimp only [O]
    rw [card_compl,card_insert_of_notMem (marker_out hs x),hc,Fintype.card_fin]
    omega
  rw [← hO,← card_powersetCard]
  apply card_bij (fun S _ => S \ B)
  · intro S hS
    obtain ⟨hw,hm⟩ := mem_filter.mp hS
    apply mem_powersetCard.mpr
    constructor
    · intro a ha
      obtain ⟨ha,hb⟩ := mem_sdiff.mp ha
      apply mem_compl.mpr
      intro mem
      rcases mem_insert.mp mem with e|e
      · exact hm.1 (e ▸ ha)
      · exact hb e
    · rw [card_sdiff_of_subset hm.2,(mem_powersetCard.mp hw).2,hc]
  · intro a ha b hb eq
    have hA := (mem_filter.mp ha).2.2
    have hB := (mem_filter.mp hb).2.2
    calc a = a \ B ∪ B := (sdiff_union_of_subset hA).symm
         _ = b \ B ∪ B := by rw [eq]
         _ = b := sdiff_union_of_subset hB
  · intro T hT
    obtain ⟨ht,ct⟩ := mem_powersetCard.mp hT
    have dis : Disjoint B T := by
      apply disjoint_left.mpr
      intro a ha hb
      exact (mem_compl.mp (ht hb)) (mem_insert_of_mem ha)
    refine ⟨B ∪ T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_,subset_union_left⟩,?_⟩
    · rw [card_union_of_disjoint dis,hc,ct]; omega
    · intro h
      rcases mem_union.mp h with h|h
      · exact marker_out hs x h
      · exact (mem_compl.mp (ht h)) (mem_insert_self _ _)
    · ext a
      simp only [mem_sdiff,mem_union]
      constructor
      · rintro ⟨h,nb⟩; exact h.resolve_left nb
      · exact fun ha => ⟨Or.inr ha,fun hb => disjoint_left.mp dis hb ha⟩

def detected (s p L : ℕ) [NeZero L] := (words p L).filter fun S => (marked s S).Nonempty

lemma total_marks {s p : ℕ} (hs : s<L) (hp : s≤p) :
    L*((L-s-1).choose (p-s))*s ≤ (detected s p L).card*p := by
  have swap : (∑ S ∈ words p L, (marked s S).card) = L*((L-s-1).choose (p-s)) := by
    calc _ = ∑ x : Fin L, ((words p L).filter fun S => hits s S x).card := by
            simp only [marked,card_filter]
            rw [sum_comm]
         _ = _ := by simp [words_per_mark hs hp]
  rw [← swap]
  have ha : (∑ S ∈ detected s p L, (marked s S).card) = ∑ S ∈ words p L, (marked s S).card := by
    apply sum_subset (filter_subset _ _)
    intro S hw hS
    by_contra h
    exact hS (mem_filter.mpr ⟨hw,card_pos.mp (Nat.pos_of_ne_zero h)⟩)
  rw [← ha,Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ detected s p L, p := by
      apply sum_le_sum
      intro S hS
      rw [← (mem_powersetCard.mp (mem_filter.mp hS).1).2]
      exact marks_per_word hs.le _
    _ = _ := by simp
end
end PEqualNP.Outside.L_lib_2478_aux.Base

namespace PEqualNP.Outside.L_lib_2478_aux.Base

lemma doubled_binomial {p : ℕ} (hp : 0<p) :
    (2*p).choose p = 2*((2*p-1).choose p) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [show 2*(k+1)=(2*k+1)+1 by omega, Nat.choose_succ_succ']
  have e : (2*k+1).choose k = (2*k+1).choose (k+1) := Nat.choose_symm_of_eq_add (by omega)
  simp only [e,Nat.add_sub_cancel]
  exact (two_mul _).symm
end PEqualNP.Outside.L_lib_2478_aux.Base

namespace PEqualNP.Outside.L_lib_2478_aux.Base
open Finset
open scoped Fin.CommRing
noncomputable section
open Classical
variable {L : ℕ} [NeZero L]
def wins (s p L : ℕ) [NeZero L] := (words p L).filter fun S => ∃ x, block s x ⊆ S

lemma has_two {S : Finset (Fin L)} {x : Fin L} (hx : x∈S) (hy : x+1∈S) : block 2 x ⊆ S := by
  intro a h
  obtain ⟨k,hk,rfl⟩ := mem_image.mp h
  have := mem_range.mp hk
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> simpa

lemma alternate {p : ℕ} (hn : L=2*p) {S : Finset (Fin L)} (hc : S.card=p) (hnone : ¬∃ x, block 2 x ⊆ S)
    (x : Fin L) : x+1 ∈ S ↔ x ∉ S := by
  let T := S.image (fun a => a+1)
  have hd : Disjoint S T := by
    apply disjoint_left.mpr
    intro a ha hT
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hT
    exact hnone ⟨b,has_two hb ha⟩
  have he : S ∪ T = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint hd,show T.card = S.card from card_image_of_injective _ (fun _ _ e => add_right_cancel e),hc,Fintype.card_fin,hn]
    omega
  constructor
  · exact fun hy hx => hnone ⟨x,has_two hx hy⟩
  · intro hx
    have hy : x+1 ∈ S ∪ T := he ▸ mem_univ _
    rcases mem_union.mp hy with h|h
    · exact h
    · obtain ⟨a,ha,eq⟩ := mem_image.mp h
      exact False.elim (hx (add_right_cancel eq ▸ ha))

lemma two_exceptions (p : ℕ) (hn : L=2*p) :
    ((words p L).filter fun S => ¬∃ x, block 2 x ⊆ S).card ≤ 2 := by
  let bad := (words p L).filter fun S => ¬∃ x, block 2 x ⊆ S
  let f (S : Finset (Fin L)) := decide ((0:Fin L) ∈ S)
  have inj : Set.InjOn f (bad : Set _) := by
    intro S hS T hT eq
    have sAlt := alternate hn (mem_powersetCard.mp (mem_filter.mp hS).1).2 (mem_filter.mp hS).2
    have tAlt := alternate hn (mem_powersetCard.mp (mem_filter.mp hT).1).2 (mem_filter.mp hT).2
    have base : (0:Fin L)∈S ↔ (0:Fin L)∈T := by
      by_cases hs : (0:Fin L)∈S <;> by_cases ht : (0:Fin L)∈T <;> simp_all [f]
    have all (j : ℕ) : (j:Fin L)∈S ↔ (j:Fin L)∈T := by
      induction j with
      | zero => simpa using base
      | succ j ih => simpa only [Nat.cast_succ,sAlt,tAlt] using not_congr ih
    ext i
    have eqi : (↑i.val : Fin L)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simpa only [eqi] using all i.val
  have hsub := card_le_card (subset_univ (bad.image f))
  rw [card_image_of_injOn inj] at hsub
  change bad.card ≤ 2
  simpa only [card_univ,Fintype.card_bool] using hsub
end
end PEqualNP.Outside.L_lib_2478_aux.Base

namespace PEqualNP.Outside.L_lib_2478_aux.Base
open Finset
open scoped Fin.CommRing
noncomputable section
open Classical

variable {n : ℕ}
def indices (n k : ℕ) := univ.filter fun i : Fin n => i.val<k
def pref (a : Fin n → ℤ) (k : ℕ) := ∑ i ∈ indices n k, a i
lemma pref_zero (a : Fin n → ℤ) : pref a 0=0 := by simp [pref,indices]
lemma pref_end (a : Fin n → ℤ) : pref a n=∑ i,a i := by simp [pref,indices]
lemma pref_step (a : Fin n → ℤ) (i : Fin n) : pref a (i.val+1) = pref a i.val + a i := by
  have eq : indices n (i.val+1) = insert i (indices n i.val) := by
    ext j
    simp only [indices,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
    omega
  have notmem : i ∉ indices n i.val := by simp [indices]
  simp only [pref,eq,sum_insert notmem,add_comm]

variable [NeZero n]
def walk (s : ℕ) (a : Fin n → ℤ) := cube a ∧ ∃ H : Fin n → ℤ,
  (∀ u v, H v-H u ≤ (s:ℤ)-1) ∧ ∀ i, H (i+1)-H i=a i

lemma next_val (i : Fin n) : (i+1 : Fin n).val = (i.val+1)%n := by
  change (i.val+(1%n))%n = _
  exact Nat.add_mod_mod ..

lemma pref_cycle (a : Fin n → ℤ) (ha : (∑ i,a i)=0) (i : Fin n) :
    pref a (i+1 : Fin n).val - pref a i.val = a i := by
  have step := pref_step a i
  by_cases h : i.val+1<n
  · have v : (i+1 : Fin n).val=i.val+1 := by
      rw [next_val,Nat.mod_eq_of_lt h]
    rw [v]; omega
  · have e : i.val+1=n := by omega
    have v : (i+1 : Fin n).val=0 := by rw [next_val,e,Nat.mod_self]
    rw [e,pref_end,ha] at step
    rw [v,pref_zero]; omega

lemma walk_total {s : ℕ} {a : Fin n → ℤ} (hh : walk s a) : (∑ i,a i)=0 := by
  obtain ⟨_,H,_,h⟩ := hh
  have he : (∑ i : Fin n, H (i+1))=∑ i,H i := Equiv.sum_comp (Equiv.addRight (1:Fin n)) H
  simp_rw [← h, sum_sub_distrib, he, sub_self]

lemma walk_pref {s : ℕ} {a : Fin n → ℤ} (hh : walk s a) (u v : Fin n) :
    pref a v.val - pref a u.val ≤ (s:ℤ)-1 := by
  obtain ⟨_,H,hbound,hs⟩ := hh
  have eqNat (k : ℕ) (hk : k<n) : H ⟨k,hk⟩ = H 0 + pref a k := by
    induction k with
    | zero => simp [pref_zero]
    | succ k ih =>
      let i : Fin n := ⟨k,by omega⟩
      have en : i+1 = ⟨k+1,hk⟩ := Fin.ext ((next_val i).trans (Nat.mod_eq_of_lt hk))
      have e := hs i
      rw [en] at e
      have h0 := ih (show k<n by omega)
      have h1 := pref_step a i
      change H ⟨k+1,hk⟩ - H ⟨k,_⟩ = a i at e
      change pref a (k+1) = pref a k + a i at h1
      omega
  have eq (i : Fin n) := eqNat i.val i.isLt
  have := hbound u v
  rw [eq u,eq v] at this
  omega

lemma walk_of_pref {s : ℕ} {a : Fin n → ℤ} (hc : cube a) (ht : (∑ i,a i)=0)
    (hh : ∀ u v : Fin n, pref a v.val-pref a u.val ≤ (s:ℤ)-1) : walk s a :=
  ⟨hc,fun i => pref a i.val,hh,pref_cycle a ht⟩

end
end PEqualNP.Outside.L_lib_2478_aux.Base

namespace PEqualNP.Outside.L_lib_2478_aux.Base
open Finset
open scoped Fin.CommRing
noncomputable section
open Classical
variable {n : ℕ} [NeZero n]
abbrev Orders (n : ℕ) := Equiv.Perm (Fin n)
def countOn {α : Type*} [Fintype α] (P : α → Prop) := (univ.filter P).card
lemma equiv_count {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (P : β → Prop) :
    countOn (fun a => P (e a)) = countOn P := by
  simp only [countOn,card_filter]
  exact Equiv.sum_comp e (fun b => if P b then 1 else 0)
end
end PEqualNP.Outside.L_lib_2478_aux.Base

namespace PEqualNP.Outside.L_lib_2478_aux.Base
open Finset
open scoped Fin.CommRing
noncomputable section
open Classical

lemma total_comp {n} (z : Fin n→ℤ) (e : Equiv.Perm (Fin n)) : (∑ i, (z ∘ e) i) = ∑ i,z i := Equiv.sum_comp e z
lemma sum_along {n k} (a : Fin n→ℤ) (e : Fin k ↪o Fin n)
    (support : ∀j, a j≠0 → ∃i, e i=j) (U : Finset (Fin k)) (V : Finset (Fin n))
    (matchv : ∀i,i ∈ U ↔ e i ∈ V) :
    (∑ i ∈ U,a (e i)) = ∑ j ∈ V,a j := by
  have sub : U.image e ⊆ V := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (matchv i).mp hi
  trans ∑ j ∈ U.image e, a j
  · exact (sum_image (fun i _ j _ h => e.injective h)).symm
  apply sum_subset sub
  intro j hj notmem
  by_contra nz
  obtain ⟨i,rfl⟩ := support j nz
  exact notmem (mem_image.mpr ⟨i,(matchv i).mpr hj,rfl⟩)

lemma compression {n k s} [NeZero n] [NeZero k] {a : Fin n→ℤ} (h : walk s a)
    (e : Fin k ↪o Fin n) (support : ∀j, a j≠0 → ∃i,e i=j) : walk s (a ∘ e) := by
  apply walk_of_pref (fun i => h.1 _)
  · exact (sum_along a e support univ univ (fun _ => by simp)).trans (walk_total h)
  · have ep (r : Fin k) : pref (a ∘ e) r.val = pref a (e r).val := by
      apply sum_along a e support
      intro i
      simp only [indices,mem_filter,mem_univ,true_and]
      exact (e.lt_iff_lt).symm
    intro u v
    change pref (a ∘ e) v.val - pref (a ∘ e) u.val ≤ _
    rw [ep,ep]
    exact walk_pref h _ _

lemma run_refutes {L s} [NeZero L] {a : Fin L→ℤ} {x : Fin L}
    (ones : ∀ j ∈ block s x, a j=1) : ¬ walk s a := by
  rintro ⟨_,H,spread,edges⟩
  have run (k : ℕ) (hk : k≤s) : H (x+(k:Fin L))-H x = (k:ℤ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hmem : x+(k:Fin L) ∈ block s x := mem_image.mpr ⟨k,mem_range.mpr (by omega),rfl⟩
      have h1 := edges (x+(k:Fin L))
      rw [ones _ hmem] at h1
      have h2 := ih (by omega)
      push_cast
      rw [← add_assoc]
      omega
  have := spread x (x+(s:Fin L))
  have := run s (le_refl s)
  omega

end
end PEqualNP.Outside.L_lib_2478_aux.Base

namespace PEqualNP.Outside.L_lib_2478_aux.Base
open Finset
open scoped Fin.CommRing
noncomputable section
open Classical
variable {n p k : ℕ}

def suppZ (z : Fin n → ℤ) := univ.filter fun i => z i ≠ 0
def minus (z : Fin n → ℤ) := univ.filter fun i => z i = -1
lemma size_support (z : Fin n → ℤ) (hc : cube z) (hz : (∑ i,z i)=0) :
    (suppZ z).card = 2*(plus z).card := by
  have e : suppZ z = plus z ∪ minus z := by
    ext i
    have := hc i
    simp only [suppZ,plus,minus,mem_filter,mem_univ,true_and,mem_union]
    omega
  have hd : Disjoint (plus z) (minus z) := by
    apply disjoint_left.mpr
    intro i h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2
    omega
  have eq (i) : z i = (if i ∈ plus z then (1:ℤ) else 0)-(if i ∈ minus z then 1 else 0) := by
    have := hc i
    simp only [plus,minus,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  simp_rw [eq,Finset.sum_sub_distrib,Finset.sum_boole] at hz
  have filt (A : Finset (Fin n)) : univ.filter (fun i => i∈A) = A := by ext i; simp
  simp only [filt] at hz
  rw [e,card_union_of_disjoint hd]
  omega

def recolor (T : Finset (Fin n)) (g : Fin k ≃ T) (S : Finset (Fin k)) (i : Fin n) : ℤ :=
  if h : i∈T then if g.symm ⟨i,h⟩ ∈ S then 1 else -1 else 0
def onSupp (T : Finset (Fin n)) (g : Fin k ≃ T) (σ : Equiv.Perm (Fin k)) (i : Fin n) :=
  if h : i∈T then (g (σ (g.symm ⟨i,h⟩))).val else i
lemma shuffle_inv (T : Finset (Fin n)) (g : Fin k ≃ T) (σ : Equiv.Perm (Fin k)) (i : Fin n) :
    onSupp T g σ.symm (onSupp T g σ i) = i := by
  by_cases h : i∈T
  · simp only [onSupp,dif_pos h,dif_pos (g _).property,Subtype.coe_eta,Equiv.symm_apply_apply,
      Equiv.apply_symm_apply]
  · simp [onSupp,h]
def shuffle (T : Finset (Fin n)) (g : Fin k ≃ T) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin n) :=
  ⟨onSupp T g σ,onSupp T g σ.symm,shuffle_inv T g σ,shuffle_inv T g σ.symm⟩

lemma exists_perm_map_set {k : ℕ} {S1 S2 : Finset (Fin (2 * k))}
    (h1 : S1.card = k) (h2 : S2.card = k) :
    ∃ σ : Fin (2 * k) ≃ Fin (2 * k), S1.map σ.toEmbedding = S2 := by
  classical
  have hc1 : Fintype.card {x : Fin (2 * k) // x ∈ S1} = Fintype.card {x : Fin (2 * k) // x ∈ S2} := by
    simp [h1, h2]
  have hc2 : Fintype.card {x : Fin (2 * k) // x ∉ S1} = Fintype.card {x : Fin (2 * k) // x ∉ S2} := by
    have ha : Fintype.card {x : Fin (2 * k) // x ∉ S1} = (Finset.univ \ S1).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    have hb : Fintype.card {x : Fin (2 * k) // x ∉ S2} = (Finset.univ \ S2).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    rw [ha, hb, Finset.card_sdiff, Finset.card_sdiff]
    simp [Finset.inter_eq_left.mpr (Finset.subset_univ _), h1, h2]
  let e1 : {x : Fin (2 * k) // x ∈ S1} ≃ {x : Fin (2 * k) // x ∈ S2} := Fintype.equivOfCardEq hc1
  let e2 : {x : Fin (2 * k) // x ∉ S1} ≃ {x : Fin (2 * k) // x ∉ S2} := Fintype.equivOfCardEq hc2
  let σ : Fin (2 * k) ≃ Fin (2 * k) :=
    { toFun := fun x => if hx : x ∈ S1 then (e1 ⟨x, hx⟩).val else (e2 ⟨x, hx⟩).val
      invFun := fun y => if hy : y ∈ S2 then (e1.symm ⟨y, hy⟩).val else (e2.symm ⟨y, hy⟩).val
      left_inv := fun x => by
        dsimp only
        by_cases hx : x ∈ S1
        · rw [dif_pos hx, dif_pos (e1 ⟨x, hx⟩).property]
          simp
        · rw [dif_neg hx, dif_neg (e2 ⟨x, hx⟩).property]
          simp
      right_inv := fun y => by
        dsimp only
        by_cases hy : y ∈ S2
        · rw [dif_pos hy, dif_pos (e1.symm ⟨y, hy⟩).property]
          simp
        · rw [dif_neg hy, dif_neg (e2.symm ⟨y, hy⟩).property]
          simp }
  refine ⟨σ, ?_⟩
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp [σ, hx]
  · intro hy
    refine ⟨(e1.symm ⟨y, hy⟩).val, (e1.symm ⟨y, hy⟩).property, ?_⟩
    simp [σ]

lemma recolor_perm {z : Fin n → ℤ} (hc : cube z) (g : Fin (2*p) ≃ (suppZ z)) (hp : (plus z).card=p)
    {S : Finset (Fin (2*p))} (hS : S.card=p) : ∃ e : Equiv.Perm (Fin n), recolor (suppZ z) g S = z ∘ e := by
  let base := univ.filter fun i : Fin (2*p) => z (g i)=1
  have hbase : base.card=p := by
    apply Eq.trans ?_ hp
    apply card_bij (fun i _ => (g i).val)
    · intro i hi; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · intro i _ j _ he; exact g.injective (Subtype.ext he)
    · intro j hj
      have h1 := (mem_filter.mp hj).2
      have nz : j ∈ suppZ z := mem_filter.mpr ⟨mem_univ _,by omega⟩
      exact ⟨g.symm ⟨j,nz⟩,mem_filter.mpr ⟨mem_univ _,by simpa using h1⟩,by simp⟩
  obtain ⟨τ,eτ⟩ := exists_perm_map_set hS hbase
  refine ⟨shuffle (suppZ z) g τ,?_⟩
  funext i
  by_cases hi : i∈suppZ z
  · let a := g.symm ⟨i,hi⟩
    have hmem : τ a∈base ↔ a∈S := by rw [← eτ]; simp
    change (if _ : i∈suppZ z then _ else _) = z (onSupp (suppZ z) g τ i)
    simp only [recolor,onSupp,dif_pos hi]
    change (if a∈S then (1:ℤ) else -1) = z (g (τ a))
    have h1 := hc (g (τ a))
    have h2 := (mem_filter.mp (g (τ a)).property).2
    by_cases ha : a∈S
    · exact (if_pos ha).trans ((mem_filter.mp (hmem.mpr ha)).2).symm
    · rw [if_neg ha]
      have h3 : z (g (τ a)) ≠ 1 := fun e => ha (hmem.mp (mem_filter.mpr ⟨mem_univ _,e⟩))
      omega
  · have hz : z i=0 := by by_contra hn; exact hi (mem_filter.mpr ⟨mem_univ _,hn⟩)
    simp [recolor,shuffle,onSupp,hi,hz,Function.comp_def]

lemma many_recolor {n p s : ℕ} [NeZero n] [NeZero (2*p)] (T : Finset (Fin n))
    (g : Fin (2*p) ≃ T) (o : Equiv.Perm (Fin n)) :
    (wins s p (2*p)).card ≤ ((words p (2*p)).filter fun S => ¬ walk s (recolor T g S ∘ o)).card := by
  let T' := T.map o.symm.toEmbedding
  have ht (i : Fin n) : i∈T' ↔ o i ∈T := by simp [T']
  have cT : T'.card=2*p := by
    rw [show T'.card=T.card from card_map ..]
    have h := Fintype.card_congr g
    simpa using h.symm
  let emb := T'.orderEmbOfFin cT
  let eT : T' ≃ T := o.subtypeEquiv (fun i => ht i)
  let u : Equiv.Perm (Fin (2*p)) := ((T'.orderIsoOfFin cT).toEquiv.trans eT).trans g.symm
  have eval (j) : (g (u j)).val = o (emb j) := by simp [u,eT,emb]
  apply card_le_card_of_injOn (fun X : Finset (Fin (2*p)) => X.map u.toEmbedding)
  · intro X hX
    obtain ⟨hw,idx,hidx⟩ := mem_filter.mp hX
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map]; exact (mem_powersetCard.mp hw).2⟩,?_⟩
    intro h
    have hc : walk s ((recolor T g (X.map u.toEmbedding) ∘ o) ∘ emb) := by
      apply compression h emb
      intro j nz
      have hj : j ∈ T' := by
        apply (ht j).mpr
        by_contra nope
        exact nz (by simp [recolor,Function.comp_def,nope])
      exact ⟨(T'.orderIsoOfFin cT).symm ⟨j,hj⟩,by
        change ((T'.orderIsoOfFin cT) ((T'.orderIsoOfFin cT).symm ⟨j,hj⟩)).val = j
        simp⟩
    apply run_refutes (x := idx) _ hc
    intro j hj
    have hx := hidx hj
    change recolor T g (X.map u.toEmbedding) (o (emb j)) = 1
    rw [← eval]
    simp [recolor,(g (u j)).property,hx]
  · intro A hA B hB he
    exact (map_injective u.toEmbedding) he
end
end PEqualNP.Outside.L_lib_2478_aux.Base

namespace PEqualNP.Outside.L_lib_2478_aux.Base
open Finset
open scoped Fin.CommRing
noncomputable section
open Classical
variable {n : ℕ} [NeZero n]

def badOrders (s : ℕ) (z : Fin n→ℤ) := countOn (fun e : Orders n => ¬walk s (z ∘ e))
lemma relabel_bad (s : ℕ) (z : Fin n→ℤ) (u : Orders n) : badOrders s (z ∘ u)=badOrders s z := by
  exact equiv_count (Equiv.mulLeft u) (fun e : Orders n => ¬walk s (z ∘ e))
end
end PEqualNP.Outside.L_lib_2478_aux.Base

namespace PEqualNP.Outside.L_lib_2478_aux
open Finset
open PEqualNP.Outside.L_lib_2478_aux.Base
noncomputable section
open Classical
variable {n s q B : ℕ}
def balanced (z : Fin n→ℤ) := cube z ∧ (∑ i,z i)=0
def mass (z : Fin n→ℤ) := (univ.filter fun i => 0<z i).card
def detect (s : ℕ) (o : Orders n) (z : Fin n→ℤ) :=
  ∃ a b : Fin n, s ≤ (pref (z ∘ o) a.val-pref (z ∘ o) b.val).natAbs
def hits (s : ℕ) (seed : Fin q→Orders n) (z : Fin n→ℤ) := (univ.filter fun j => detect s (seed j) z).card
def score (s : ℕ) (seed : Fin q→Orders n) (r : Orders n) (z : Fin n→ℤ) :=
  hits s (fun j => (seed j).trans r) z
lemma hits_after (seed : Fin q→Orders n) (r : Orders n) (z : Fin n→ℤ) : score s seed r z=hits s seed (z ∘ r) := rfl
lemma balanced_perm {z : Fin n→ℤ} (h : balanced z) (r : Orders n) : balanced (z ∘ r) :=
  ⟨fun i => h.1 _, (total_comp _ _).trans h.2⟩
lemma mass_perm (z : Fin n→ℤ) (r : Orders n) : mass (z ∘ r)=mass z := by
  have h : univ.filter (fun i => 0<(z ∘ r) i) = (univ.filter (fun i => 0<z i)).map r.symm.toEmbedding := by
    ext i; simp
  simp only [mass,h,card_map]
lemma mass_eq {z : Fin n→ℤ} (h : cube z) : mass z=(plus z).card := by
  unfold mass plus
  congr 1
  apply filter_congr
  intro i _
  have := h i
  omega

lemma exact_minimal (seed : Fin q→Orders n) (M : ℕ)
    (cal : ∀ z, balanced z → mass z=s → M*hits s seed z=2*s*q)
    (r : Fin B→Orders n) {z} (hb : balanced z) (hm : mass z=s) :
    M*(∑ i,score s seed (r i) z)=2*s*q*B := by
  rw [mul_sum]
  have eq (i : Fin B) : M*score s seed (r i) z=2*s*q := by
    rw [hits_after]
    exact cal _ (balanced_perm hb _) ((mass_perm z _).trans hm)
  rw [sum_congr rfl (fun i _ => eq i)]
  simp [Nat.mul_comm]

lemma detect_iff {n s : ℕ} [NeZero n] (o : Orders n) (z : Fin n→ℤ) (h : balanced z) :
    detect s o z ↔ ¬walk s (z ∘ o) := by
  constructor
  · rintro ⟨a,b,hd⟩ hw
    have lo := walk_pref hw a b
    have hi := walk_pref hw b a
    omega
  · intro hw
    by_contra none
    apply hw
    apply walk_of_pref (fun i => h.1 _) ((total_comp _ _).trans h.2)
    intro a b
    have hh : ¬ s ≤ (pref (z ∘ o) b.val-pref (z ∘ o) a.val).natAbs :=
      fun hn => none ⟨b,a,hn⟩
    change pref (z ∘ o) b.val - pref (z ∘ o) a.val ≤ (s:ℤ)-1
    omega
end
end PEqualNP.Outside.L_lib_2478_aux

namespace PEqualNP.Outside.L_lib_2478_aux
open Finset PEqualNP.Outside.L_lib_2478_aux.Base
noncomputable section
open Classical
lemma transfer {n s : ℕ} [NeZero n] {z : Fin n→ℤ} (hc : cube z) (hz : (∑ i,z i)=0)
    (hp : 0<(plus z).card) [NeZero (2*(plus z).card)] :
    Fintype.card (Orders n)*(wins s (plus z).card (2*(plus z).card)).card ≤
      (2*(plus z).card).choose (plus z).card * badOrders s z := by
  let p := (plus z).card
  have hp' : 0<p := hp

  let g : Fin (2*p) ≃ (suppZ z) := ((suppZ z).orderIsoOfFin (size_support z hc hz)).toEquiv
  let Q := words p (2*p)
  let R := fun S (o : Orders n) => ¬walk s (recolor (suppZ z) g S ∘ o)
  let V := (wins s p (2*p)).card
  let B := badOrders s z
  let N := Fintype.card (Orders n)

  have qs : Q.card=(2*p).choose p := by simp [Q,words]
  have row (S) (hS : S∈Q) : (univ.filter (R S)).card=B := by
    obtain ⟨u,eq⟩ := recolor_perm hc g rfl (mem_powersetCard.mp hS).2
    calc
      _ = countOn (fun e : Orders n => ¬walk s (recolor (suppZ z) g S ∘ e)) := by unfold countOn; congr!
      _ = B := by rw [eq]; exact relabel_bad _ _ _
  have col (o : Orders n) : V ≤ (Q.filter (fun S => R S o)).card := many_recolor _ _ _
  have aggregate : N*V ≤ Q.card*B := by
    calc
      _ = ∑ _ : Orders n, V := by simp [N]
      _ ≤ ∑ o : Orders n, (Q.filter (fun S => R S o)).card := sum_le_sum (fun o _ => col o)
      _ = ∑ S ∈ Q, (univ.filter (R S)).card := by simp only [card_filter]; rw [sum_comm]
      _ = _ := by rw [sum_congr rfl row,sum_const, nsmul_eq_mul]; rfl
  rwa [qs] at aggregate
end
end PEqualNP.Outside.L_lib_2478_aux

namespace PEqualNP.Outside.L_lib_2478_aux
open Finset PEqualNP.Outside.L_lib_2478_aux.Base
noncomputable section
open Classical

lemma choose_ratio {s q p : ℕ} (hs : 3≤s) (ht : s≤q) (hp : q≤p) :
    (2*p).choose p * (2*q-s-1).choose (q-s) ≤ (2*q).choose q * (2*p-s-1).choose (p-s) := by
  let X (r : ℕ) := r.choose s
  let A (r : ℕ) := (2*r-1).choose s
  let C (r : ℕ) := (2*r-1-s).choose (r-s)
  let L (r : ℕ) := (2*r-1).choose r
  have iden (r : ℕ) (h : s≤r) : L r * X r = A r * C r := Nat.choose_mul h
  have hr := run_ratio hs ht hp
  simp only [Nat.descFactorial_eq_factorial_mul_choose] at hr
  have ratio : X q * A p ≤ X p * A q := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.factorial_pos s) (Nat.factorial_pos s))
    calc _ = (s.factorial*X q)*(s.factorial*A p) := by ring
         _ ≤ (s.factorial*X p)*(s.factorial*A q) := hr
         _ = _ := by ring
  have h : L p * C q ≤ L q * C p := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.choose_pos ht) (Nat.choose_pos (ht.trans hp)))
    calc _ = (L p*X p)*X q*C q := by ring
         _ = (X q*A p)*(C p*C q) := by rw [iden p (ht.trans hp)]; ring
         _ ≤ (X p*A q)*(C p*C q) := Nat.mul_le_mul_right _ ratio
         _ = (A q*C q)*X p*C p := by ring
         _ = _ := by rw [←iden q ht]; ring
  rw [doubled_binomial (by omega : 0<p),doubled_binomial (by omega : 0<q),
    show 2*p-s-1=2*p-1-s by omega,show 2*q-s-1=2*q-1-s by omega]
  simpa [Nat.mul_assoc,L,C] using Nat.mul_le_mul_left 2 h

lemma next_ratio {s : ℕ} (hs : 3≤s) :
    8*(2*(s+1)).choose (s+1) ≤ 7*(2*s).choose s*(s+1) := by
  have one := Nat.add_one_mul_choose_eq (2*s) s
  rw [doubled_binomial (by omega : 0<s+1),show 2*(s+1)-1=2*s+1 by omega]
  have pol : 16*(2*s+1) ≤ 7*(s+1)*(s+1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
    ring_nf
    omega
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<s+1)
  calc _ = (8*2)*((2*s+1).choose (s+1)*(s+1)) := by ring
       _ = 16*(2*s+1)*(2*s).choose s := by rw [←one]; ring
       _ ≤ (7*(s+1)*(s+1))*(2*s).choose s := Nat.mul_le_mul_right _ pol
       _ = _ := by ring

lemma strict_wins {s p : ℕ} (hs : 2≤s) (hp : s<p) [NeZero (2*p)] :
    8*(2*s)*(2*p).choose p ≤ 7*(wins s p (2*p)).card*(2*s).choose s := by
  by_cases h2 : s=2
  · subst s
    let Z := words p (2*p)
    let A := wins 2 p (2*p)
    let B := Z.filter fun S => ¬∃ x,block 2 x ⊆ S
    have hc : Z.card = (2*p).choose p := by simp [Z,words]
    have part : A.card+B.card=Z.card := card_filter_add_card_filter_not ..
    have hb : B.card≤2 := two_exceptions _ rfl
    have mid := Nat.choose_le_middle 3 (2*p)
    rw [show 2*p/2=p by omega] at mid
    have h20 : 20 ≤ (2*p).choose p := (Nat.choose_le_choose 3 (show 6≤2*p by omega)).trans mid
    change 32*((2*p).choose p) ≤ 7*A.card*6
    omega
  · have h3 : 3≤s := by omega
    let C := (2*p-s-1).choose (p-s)
    let M := (2*s).choose s
    let Z := (2*p).choose p
    have rat := choose_ratio (p:=p) (q:=s+1) h3 (by omega) (by omega)
    simp only [show 2*(s+1)-s-1=s+1 by omega,show s+1-s=1 by omega,Nat.choose_one_right] at rat
    have bound : 8*Z ≤ 7*M*C := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0<s+1)
      calc _ = 8*(Z*(s+1)) := by ring
           _ ≤ 8*((2*(s+1)).choose (s+1)*C) := Nat.mul_le_mul_left _ rat
           _ = (8*(2*(s+1)).choose (s+1))*C := by ring
           _ ≤ (7*M*(s+1))*C := Nat.mul_le_mul_right _ (next_ratio h3)
           _ = _ := by ring
    have many := total_marks (L:=2*p) (s:=s) (p:=p) (by omega) hp.le
    have sub : detected s p (2*p) ⊆ wins s p (2*p) := by
      intro S hS
      obtain ⟨hw,x,hx⟩ := mem_filter.mp hS
      exact mem_filter.mpr ⟨hw,x,(mem_filter.mp hx).2.2⟩
    have count : 2*s*C ≤ (wins s p (2*p)).card := by
      refine Nat.le_of_mul_le_mul_left (calc
        p*(2*s*C) = (2*p)*C*s := by ring
        _ ≤ (detected s p (2*p)).card*p := many
        _ ≤ p*(wins s p (2*p)).card := by rw [Nat.mul_comm p]; exact Nat.mul_le_mul_right _ (card_le_card sub)) (by omega)
    calc _ = (2*s)*(8*Z) := by ring
         _ ≤ (2*s)*(7*M*C) := Nat.mul_le_mul_left _ bound
         _ = (7*M)*(2*s*C) := by ring
         _ ≤ (7*M)*(wins s p (2*p)).card := Nat.mul_le_mul_left _ count
         _ = _ := by ring
end
end PEqualNP.Outside.L_lib_2478_aux

namespace PEqualNP.Outside.L_lib_2478_aux
open Finset PEqualNP.Outside.L_lib_2478_aux.Base
open scoped Fin.CommRing
noncomputable section
open Classical

lemma block_misses {L s p k t : ℕ} [NeZero L] (hs : 0<s) (len : L=k*s+t) :
    ((words p L).filter fun S => ¬∃ x,block s x ⊆ S).card ≤ (2^s-1)^k*2^t := by
  let Bad := (words p L).filter fun S => ¬∃ x,block s x ⊆ S
  let F := {f : Fin s→Bool // f≠fun _ => true}
  let u (i : Fin k) (j : Fin s) : Fin L := ⟨i.val*s+j.val, by
    have h := Nat.mul_le_mul_right s i.isLt
    rw [Nat.succ_mul] at h
    have hj := j.isLt
    omega⟩
  let v (j : Fin t) : Fin L := ⟨k*s+j.val,by have := j.isLt; omega⟩
  let segment (A : Bad) (i : Fin k) : F := ⟨fun j => decide (u i j ∈ A.val),by
    intro all
    apply (mem_filter.mp A.property).2
    let x : Fin L := u i ⟨0,hs⟩
    refine ⟨x,?_⟩
    intro b hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    let j' : Fin s := ⟨j,mem_range.mp hj⟩
    have e : x+(j:Fin L)=u i j' := by
      apply Fin.ext
      have hu := (u i j').isLt
      change i.val*s+j<L at hu
      change ((i.val*s+0)+(j%L))%L=i.val*s+j
      rw [Nat.mod_eq_of_lt (by omega : j<L),Nat.mod_eq_of_lt (by omega)]
      omega
    rw [e]
    have := congrFun all j'
    simpa using this⟩
  let enc (A : Bad) : (Fin k→F) × (Fin t→Bool) :=
    (segment A,fun j => decide (v j ∈ A.val))
  have inject : Function.Injective enc := by
    intro A B eq
    apply Subtype.ext
    ext x
    by_cases h : x.val<k*s
    · let i : Fin k := ⟨x.val/s,(Nat.div_lt_iff_lt_mul hs).mpr h⟩
      let j : Fin s := ⟨x.val % s,Nat.mod_lt _ hs⟩
      have e : u i j=x := by
        apply Fin.ext
        exact (Nat.div_add_mod' x.val s)
      have same := congrArg (fun y : (Fin k→F) × (Fin t→Bool) => (y.1 i).val j) eq
      simpa only [enc,segment,e,decide_eq_decide] using same
    · let j : Fin t := ⟨x.val-k*s,by have := x.isLt; omega⟩
      have e : v j=x := by apply Fin.ext; dsimp [v,j]; omega
      have same := congrArg (fun y : (Fin k→F) × (Fin t→Bool) => y.2 j) eq
      simpa only [enc,e,decide_eq_decide] using same
  have cf : Fintype.card F=2^s-1 := by
    change Fintype.card {f : Fin s→Bool // ¬ f=fun _ => true} = _
    rw [Fintype.card_subtype_compl]
    simp
  have h := Fintype.card_le_of_injective enc inject
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,cf,Bad] using h

lemma middle_bound (r : ℕ) : 2^(2*r) ≤ (2*r+1)*(2*r).choose r := by
  calc _ = ∑ j ∈ range (2*r+1),(2*r).choose j := (Nat.sum_range_choose _).symm
       _ ≤ ∑ _ ∈ range (2*r+1),(2*r).choose r := by
         apply sum_le_sum
         intro j _
         simpa only [show 2*r/2=r by omega] using Nat.choose_le_middle j (2*r)
       _ = _ := by simp
end
end PEqualNP.Outside.L_lib_2478_aux

namespace PEqualNP.Outside.L_lib_2478_aux
open Finset Real
noncomputable section
open Classical
variable {Ω : Type*} [Fintype Ω]

lemma chord_exp (l y : ℝ) (lo : 0≤y) (hi : y≤1) :
    Real.exp (-l*y) ≤ (1-y)+y*Real.exp (-l) := by
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-l)) (sub_nonneg.mpr hi) lo (by ring : (1-y)+y=1)
  simpa only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one,mul_comm y (-l)] using h

lemma moment (Y : Ω→ℝ) (lo : ∀ x, 0≤Y x) (hi : ∀ x,Y x≤1) (p l : ℝ) :
    (∑ x, Real.exp (l*(p-Y x))) ≤ Real.exp (l*p)*
      ((Fintype.card Ω:ℝ) - (1-Real.exp (-l))*(∑ x,Y x)) := by
  calc
    _ = Real.exp (l*p)*(∑ x,Real.exp (-l*Y x)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      rw [←Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (l*p)*(∑ x, ((1-Y x)+Y x*Real.exp (-l))) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => chord_exp l _ (lo x) (hi x)) (Real.exp_pos _).le
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib,←sum_mul]; simp; ring

lemma small_moment (Y : Ω→ℝ) (lo : ∀ x, 0≤Y x) (hi : ∀ x,Y x≤1) {p : ℝ}
    (hp : 0≤p) (mu : 8*p*(Fintype.card Ω:ℝ) ≤ 7*(∑ x,Y x)) :
    (∑ x,Real.exp ((1/16)*(p-Y x))) ≤ (Fintype.card Ω:ℝ)*Real.exp (-p/256) := by
  let N : ℝ := Fintype.card Ω
  let S := ∑ x,Y x
  have hn : 0≤N := Nat.cast_nonneg _
  have hS : 0≤S := sum_nonneg fun x _ => lo x
  have h0 := Real.add_one_le_exp (1/16)
  have h1 : Real.exp (-(1/16)) ≤ 16/17 := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num at *
    linarith
  have hm := moment Y lo hi p (1/16)
  change _ ≤ Real.exp ((1/16)*p)*(N-(1-Real.exp (-(1/16)))*S) at hm
  change 8*p*N ≤ 7*S at mu
  have lin : N-(1-Real.exp (-(1/16)))*S ≤ N*((-(1/16)*p-p/256)+1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) hS, mul_nonneg hp hn]
  calc _ ≤ _ := hm
       _ ≤ Real.exp ((1/16)*p)*(N*Real.exp (-(1/16)*p-p/256)) :=
         mul_le_mul_of_nonneg_left (lin.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hn)) (Real.exp_pos _).le
       _ = _ := by rw [mul_left_comm,←Real.exp_add]; congr 2 <;> ring

lemma large_moment (Y : Ω→ℝ) (lo : ∀ x, 0≤Y x) (hi : ∀ x,Y x≤1) {p l : ℝ}
    (hp : p≤2/3) (hl : 6≤l)
    (miss : (Fintype.card Ω:ℝ)-(∑ x,Y x) ≤ (Fintype.card Ω:ℝ)*Real.exp (-l)) :
    (∑ x,Real.exp (l*(p-Y x))) ≤ (Fintype.card Ω:ℝ)*Real.exp (-l/6) := by
  let N : ℝ := Fintype.card Ω
  let S := ∑ x,Y x
  have hn : 0≤N := Nat.cast_nonneg _
  have hS : S≤N := by
    calc _ ≤ ∑ _ : Ω,(1:ℝ) := sum_le_sum fun x _ => hi x
         _ = _ := by simp [N]
  have hm := moment Y lo hi p l
  change _ ≤ Real.exp (l*p)*(N-(1-Real.exp (-l))*S) at hm
  change N-S ≤ N*Real.exp (-l) at miss
  have lin : N-(1-Real.exp (-l))*S ≤ (N*2)*Real.exp (-l) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hS) (Real.exp_pos (-l)).le]
  have h2 : 2 ≤ Real.exp (l/6) := by linarith [Real.add_one_le_exp (l/6)]
  calc _ ≤ _ := hm
       _ ≤ Real.exp (l*p)*((N*2)*Real.exp (-l)) := mul_le_mul_of_nonneg_left lin (Real.exp_pos _).le
       _ = N*(2*Real.exp (l*p-l)) := by rw [sub_eq_add_neg,Real.exp_add]; ring
       _ ≤ N*(Real.exp (l/6)*Real.exp (l*p-l)) :=
         mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) hn
       _ ≤ _ := by
         rw [←Real.exp_add]
         apply mul_le_mul_of_nonneg_left _ hn
         apply Real.exp_le_exp.mpr
         nlinarith [mul_nonneg (by linarith : 0≤l) (sub_nonneg.mpr hp)]

lemma finite_tail (B : ℕ) (Y : Ω→ℝ) {p l v : ℝ} (hl : 0≤l)
    (mgf : (∑ x,Real.exp (l*(p-Y x))) ≤ (Fintype.card Ω:ℝ)*Real.exp (-v)) :
    (((univ : Finset (Fin B→Ω)).filter fun u => (∑ i,Y (u i)) < (B:ℝ)*p).card:ℝ)
      ≤ (Fintype.card Ω:ℝ)^B*Real.exp (-((B:ℝ)*v)) := by
  let f (x : Ω) := Real.exp (l*(p-Y x))
  let A := (univ : Finset (Fin B→Ω)).filter fun u => (∑ i,Y (u i)) < (B:ℝ)*p
  have step (u : Fin B→Ω) (hu : u∈A) : 1 ≤ ∏ i,f (u i) := by
    rw [show (∏ i, f (u i))=Real.exp (∑ i,l*(p-Y (u i))) from (Real.exp_sum _ _).symm]
    apply Real.one_le_exp
    rw [←mul_sum,sum_sub_distrib]
    apply mul_nonneg hl
    have hh := (mem_filter.mp hu).2.le
    simpa using sub_nonneg.mpr hh
  calc (A.card:ℝ) = ∑ _ ∈ A,(1:ℝ) := by simp
       _ ≤ ∑ u ∈ A,∏ i,f (u i) := sum_le_sum step
       _ ≤ ∑ u : Fin B→Ω,∏ i,f (u i) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => prod_nonneg fun _ _ => (Real.exp_pos _).le)
       _ = (∑ x,f x)^B := (Fintype.sum_pow f B).symm
       _ ≤ ((Fintype.card Ω:ℝ)*Real.exp (-v))^B := pow_le_pow_left₀ (sum_nonneg fun _ _ => (Real.exp_pos _).le) mgf B
       _ = _ := by rw [mul_pow,←Real.exp_nat_mul]; simp
end
end PEqualNP.Outside.L_lib_2478_aux

namespace PEqualNP.Outside.L_lib_2478_aux
open Finset PEqualNP.Outside.L_lib_2478_aux.Base
noncomputable section
open Classical
variable {n s q : ℕ} [NeZero n]
def Y (s : ℕ) (seed : Fin q→Orders n) (z : Fin n→ℤ) (o : Orders n) : ℝ := (score s seed o z:ℝ)/q
lemma Y_lo (seed : Fin q→Orders n) (z : Fin n→ℤ) (o : Orders n) : 0≤Y s seed z o := by unfold Y; positivity
lemma Y_hi (seed : Fin q→Orders n) (z : Fin n→ℤ) (o : Orders n) (hq : 0<q) : Y s seed z o≤1 := by
  apply (div_le_iff₀ (by exact_mod_cast hq : (0:ℝ)<q)).mpr
  rw [one_mul]
  have h : score s seed o z≤Fintype.card (Fin q) := by
    unfold score L_lib_2478_aux.hits
    apply Finset.card_le_univ
  simp only [card_univ,Fintype.card_fin] at h
  exact_mod_cast h
lemma scores_sum (seed : Fin q→Orders n) {z : Fin n→ℤ} (hb : balanced z) :
    (∑ r,score s seed r z)=q*badOrders s z := by
  have h (j : Fin q) : (univ.filter fun r : Orders n => detect s ((seed j).trans r) z).card = badOrders s z := by
    change countOn (fun r : Orders n => detect s ((seed j).trans r) z) = _
    have eq := equiv_count (Equiv.mulRight (seed j)) (fun r : Orders n => detect s r z)
    calc _ = countOn (fun r : Orders n => detect s r z) := eq
         _ = _ := by
           have eqp : (fun r : Orders n => detect s r z) = (fun r : Orders n => ¬walk s (z ∘ r)) := funext (fun r => propext (detect_iff r z hb))
           rw [eqp]; rfl
  calc _ = ∑ j : Fin q,(univ.filter fun r : Orders n => detect s ((seed j).trans r) z).card := by
         simp only [score,L_lib_2478_aux.hits,card_filter]; rw [sum_comm]
       _ = _ := by simp [h]
lemma Y_sum (seed : Fin q→Orders n) {z : Fin n→ℤ} (hb : balanced z) (hq : 0<q) :
    (∑ r,Y s seed z r)=(badOrders s z:ℝ) := by
  simp only [Y,←sum_div,←Nat.cast_sum,scores_sum seed hb,Nat.cast_mul]
  field_simp

lemma strict_mean {z : Fin n→ℤ} (hb : balanced z) (hs : 2≤s) (hp : s<mass z) :
    8*(2*s)*Fintype.card (Orders n) ≤ 7*badOrders s z*(2*s).choose s := by
  rw [mass_eq hb.1] at hp
  let p := (plus z).card
  have hp' : s<p := hp
  haveI : NeZero (2*p) := ⟨by omega⟩
  let N := Fintype.card (Orders n)
  let V := (wins s p (2*p)).card
  let C := (2*p).choose p
  let M := (2*s).choose s
  let A := badOrders s z
  have ht : N*V ≤ C*A := transfer hb.1 hb.2 (by omega)
  have hw : 8*(2*s)*C ≤ 7*V*M := strict_wins hs hp'
  have pos : 0<C := Nat.choose_pos (by omega)
  apply Nat.le_of_mul_le_mul_left _ pos
  calc _ = N*(8*(2*s)*C) := by ring
       _ ≤ N*(7*V*M) := Nat.mul_le_mul_left _ hw
       _ = (N*V)*(7*M) := by ring
       _ ≤ (C*A)*(7*M) := Nat.mul_le_mul_right _ ht
       _ = _ := by ring
end
end PEqualNP.Outside.L_lib_2478_aux

namespace PEqualNP.Outside.L_lib_2478_aux
open Finset Real PEqualNP.Outside.L_lib_2478_aux.Base
noncomputable section
open Classical

lemma misses_product {n s : ℕ} [NeZero n] {z : Fin n→ℤ} (hb : balanced z) (hs : 0<s)
    (hr : 0<mass z) :
    let r := mass z
    let k := 2*r/s
    let N := Fintype.card (Orders n)
    (N-badOrders s z)*2^(2*r) ≤ N*(2*r+1)*((2^s-1)^k*2^(2*r%s)) := by
  rw [mass_eq hb.1] at hr ⊢
  dsimp only
  let r := (plus z).card
  have hr' : 0<r := hr
  haveI : NeZero (2*r) := ⟨by omega⟩
  let N := Fintype.card (Orders n)
  let V := (wins s r (2*r)).card
  let C := (2*r).choose r
  let A := badOrders s z
  let W := ((words r (2*r)).filter fun S => ¬∃ x,block s x ⊆ S).card
  have hA : A≤N := Finset.card_le_univ _
  have part : V+W=C := by
    have h : V+W=(words r (2*r)).card := card_filter_add_card_filter_not ..
    simpa [words,C] using h
  have tr : N*V≤C*A := transfer hb.1 hb.2 hr
  have diff : (N-A)*C ≤ N*W := by
    have hd := Nat.sub_add_cancel hA
    nlinarith only [hd,congrArg (fun x => x*C) hd,congrArg (fun x => N*x) part,tr]
  have split : 2*r=(2*r/s)*s+(2*r%s) := (Nat.div_add_mod' _ _).symm
  have wc := block_misses (p:=r) hs split
  calc _ ≤ (N-A)*((2*r+1)*C) := Nat.mul_le_mul_left _ (middle_bound r)
       _ = ((N-A)*C)*(2*r+1) := by ring
       _ ≤ (N*W)*(2*r+1) := Nat.mul_le_mul_right _ diff
       _ ≤ _ := by
         rw [mul_right_comm N W]; exact Nat.mul_le_mul_left _ wc

lemma miss_scaled {n s : ℕ} [NeZero n] {z : Fin n→ℤ} (hb : balanced z) (hs : 0<s)
    (hr : 0<mass z) :
    let r := mass z
    let k := 2*r/s
    let N : ℝ := Fintype.card (Orders n)
    N-(badOrders s z:ℝ) ≤ N*(2*(r:ℝ)+1)*(1-(1:ℝ)/2^s)^k := by
  let r := mass z
  let k := 2*r/s
  let t := 2*r%s
  let N : ℝ := Fintype.card (Orders n)
  let T : ℝ := 2^s
  have len : 2*r=k*s+t := (Nat.div_add_mod' _ _).symm
  have hA : badOrders s z ≤ Fintype.card (Orders n) := Finset.card_le_univ _
  have hT : (1:ℕ)≤2^s := Nat.one_le_two_pow
  have ht : 0<T := by dsimp [T]; positivity
  have raw := misses_product hb hs hr
  dsimp only at raw
  have num : (N-(badOrders s z:ℝ))*2^(2*r) ≤ N*(2*(r:ℝ)+1)*((T-1)^k*2^t) := by
    have hcast := (Nat.cast_le (α := ℝ)).mpr raw
    push_cast [Nat.cast_sub hA,Nat.cast_sub hT] at hcast
    exact hcast
  have powid : (2:ℝ)^(2*r)=T^k*2^t := by rw [len,pow_add,Nat.mul_comm k s,pow_mul]
  have inv : 1-1/T=(T-1)/T := by field_simp
  change N-_≤N*(2*(r:ℝ)+1)*(1-1/T)^k
  rw [inv,div_pow,mul_div_assoc']
  apply (le_div_iff₀ (pow_pos ht k)).mpr
  apply le_of_mul_le_mul_right (a:= (2:ℝ)^t) _ (by positivity)
  rw [powid] at num
  convert num using 1 <;> ring

lemma soft_decay (r T A : ℝ) (k : ℕ) (ht : 1≤T) (ha : 1≤A)
    (hk : r*T≤(k:ℝ)*A) (hr : 32*A*A≤r) :
    (2*r+1)*(1-1/T)^k ≤ Real.exp (-(r/(2*A))) := by
  have at0 : 0<A := by linarith
  have tt0 : 0<T := by linarith
  let l := r/(2*A)
  have el : l*(2*A)=r := div_mul_cancel₀ _ (by positivity)
  have hl : 16*A≤l := by apply (le_div_iff₀ (by positivity : 0<2*A)).mpr; nlinarith
  have hl0 : 0≤l := by linarith
  have hr0 : 0≤r := by nlinarith [mul_nonneg hl0 at0.le]
  have poly : 2*r+1 ≤ Real.exp l := by
    apply le_trans _ (Real.quadratic_le_exp_of_nonneg hl0)
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) hl0]
  have ky : r/A ≤ (k:ℝ)/T := (div_le_div_iff₀ at0 tt0).mpr hk
  have hdec : (1-1/T)^k ≤ Real.exp (-(2*l)) := by
    have base : 1-1/T ≤ Real.exp (-(1/T)) := by linarith [Real.add_one_le_exp (-(1/T))]
    have nonneg : 0≤1-1/T := sub_nonneg.mpr ((div_le_one tt0).mpr ht)
    calc _ ≤ (Real.exp (-(1/T)))^k := pow_le_pow_left₀ nonneg base k
         _ = Real.exp (-((k:ℝ)/T)) := by rw [←Real.exp_nat_mul]; congr 1; ring
         _ ≤ _ := by
           apply Real.exp_le_exp.mpr
           have e : 2*l=r/A := by dsimp [l]; ring
           rw [e]; linarith
  have h := mul_le_mul poly hdec (pow_nonneg (sub_nonneg.mpr ((div_le_one tt0).mpr ht)) _) (Real.exp_pos _).le
  calc _ ≤ _ := h
       _ = _ := by rw [←Real.exp_add]; change Real.exp (l+ - (2*l))=Real.exp (-l); congr 1; ring
end
end PEqualNP.Outside.L_lib_2478_aux

namespace PEqualNP.Outside.L_lib_2478_aux
noncomputable section
def P (s : ℕ) : ℝ := (2*(s:ℝ))/(Nat.choose (2*s) s)
def capacity (s d : ℕ) := 2^(16*s)*(d+1)
lemma P_nonneg (s : ℕ) : 0≤P s := by unfold P; positivity
lemma P_hi {s : ℕ} (hs : 2≤s) : P s≤2/3 := by
  have mid := Nat.choose_le_middle 2 (2*s)
  rw [show 2*s/2=s by omega] at mid
  have pair := Nat.choose_succ_right_eq (2*s) 1
  simp only [Nat.choose_one_right] at pair
  norm_num at pair
  have three : 3*s≤(2*s).choose s := by
    have h0 : 3≤2*s-1 := by omega
    have h1 := Nat.mul_le_mul_left (2*s) h0
    omega
  have hm : 0<(2*s).choose s := Nat.choose_pos (by omega)
  unfold P
  apply (div_le_iff₀ (by exact_mod_cast hm : (0:ℝ)<_)).mpr
  have hh : 3*(s:ℝ)≤(2*s).choose s := by exact_mod_cast three
  linarith
lemma pow_mono {u v : ℕ} (h : u≤v) : (2:ℝ)^u≤2^v := pow_le_pow_right₀ (by norm_num) h

lemma small_rate {s r d : ℕ} (hs : 2≤s) (hr : r≤2^(7*s)) :
    4*((d:ℝ)+1)*r ≤ (capacity s d:ℝ)*(P s/256) := by
  let M : ℝ := (2*s).choose s
  have hm : 0<M := by dsimp [M]; exact_mod_cast Nat.choose_pos (show s≤2*s by omega)
  have hM : M≤(2:ℝ)^(2*s) := by dsimp [M]; exact_mod_cast Nat.choose_le_two_pow (2*s) s
  have hr' : (r:ℝ)≤(2:ℝ)^(7*s) := by exact_mod_cast hr
  have cap : 1024*(2:ℝ)^(7*s)*2^(2*s)≤2^(16*s) := by
    rw [show (1024:ℝ)=2^10 by norm_num,←pow_add,←pow_add]
    exact pow_mono (by omega)
  have h : (4*(r:ℝ))*256*M ≤ (2:ℝ)^(16*s)*(2*s) := by
    calc _ = 1024*(r:ℝ)*M := by ring
         _ ≤ 1024*2^(7*s)*2^(2*s) :=
           mul_le_mul (mul_le_mul_of_nonneg_left hr' (by norm_num)) hM hm.le (by positivity)
         _ ≤ 2^(16*s) := cap
         _ ≤ _ := le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1≤2*s by omega))
  have div : 4*(r:ℝ) ≤ (2:ℝ)^(16*s)*(P s/256) := by
    unfold P
    change _ ≤ _*((2*(s:ℝ))/M/256)
    field_simp [hm.ne']
    nlinarith only [h]
  have hh := mul_le_mul_of_nonneg_left div (by positivity : 0≤(d:ℝ)+1)
  push_cast [capacity]
  nlinarith only [hh]

lemma high_params {s r : ℕ} (hs : 2≤s) (hr : 2^(7*s)≤r) :
    let A := (2:ℝ)^(2*s)
    let T := (2:ℝ)^s
    32*A*A≤r ∧ (r:ℝ)*T ≤ ((2*r/s:ℕ):ℝ)*A ∧ 6≤(r:ℝ)/(2*A) := by
  dsimp only
  have raw : (32:ℕ)*2^(2*s)*2^(2*s) ≤ r := by
    rw [show (32:ℕ)=2^5 by decide,←pow_add,←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (show 5+2*s+2*s≤7*s by omega)).trans hr
  have h32 : (32:ℝ)*2^(2*s)*2^(2*s) ≤ r := by exact_mod_cast raw
  have aone : (1:ℝ)≤2^(2*s) := one_le_pow₀ (by norm_num)
  have hs' : s≤2^s := (Nat.lt_two_pow_self).le
  have hr' : s≤r := hs'.trans ((Nat.pow_le_pow_right (by decide) (show s≤7*s by omega)).trans hr)
  have rem := Nat.mod_lt (2*r) (show 0<s by omega)
  have idn := Nat.div_add_mod' (2*r) s
  have len : r≤(2*r/s)*s := by omega
  have hnat : r*2^s ≤ (2*r/s)*2^(2*s) := by
    calc _ ≤ ((2*r/s)*s)*2^s := Nat.mul_le_mul_right _ len
         _ ≤ ((2*r/s)*2^s)*2^s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs')
         _ = _ := by rw [Nat.mul_assoc,←pow_add,show s+s=2*s by omega]
  refine ⟨h32,by exact_mod_cast hnat,?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr aone) (by positivity : (0:ℝ)≤2^(2*s))]
lemma large_rate {s r d : ℕ} (hs : 2≤s) :
    4*((d:ℝ)+1)*r ≤ (capacity s d:ℝ)*((r:ℝ)/(2*2^(2*s))/6) := by
  have cap : 48*(2:ℝ)^(2*s)≤2^(16*s) := by
    calc 48*(2:ℝ)^(2*s) ≤ 2^6*2^(2*s) := mul_le_mul_of_nonneg_right (by norm_num : (48:ℝ)≤2^6) (by positivity)
         _ = 2^(6+2*s) := (pow_add ..).symm
         _ ≤ _ := pow_mono (by omega)
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cap (show 0≤(d:ℝ)+1 by positivity)) (show 0≤(r:ℝ) by positivity)
  push_cast [capacity]
  field_simp
  nlinarith only [h]
end
end PEqualNP.Outside.L_lib_2478_aux

namespace PEqualNP.Outside.L_lib_2478_aux
open Finset PEqualNP.Outside.L_lib_2478_aux.Base
noncomputable section
open Classical
abbrev Code (n r : ℕ) := (Fin r→Fin n) × (Fin r→Fin n)
def decode {n r : ℕ} (c : Code n r) (i : Fin n) : ℤ :=
  (if ∃ j,c.1 j=i then 1 else 0) - (if ∃ j,c.2 j=i then 1 else 0)
lemma encodes {n : ℕ} {z : Fin n→ℤ} (hb : balanced z) : ∃ c : Code n (mass z), decode c=z := by
  let A := plus z
  let D := minus z
  have eq (i) : z i = (if i∈A then (1:ℤ) else 0)-(if i∈D then 1 else 0) := by
    have := hb.1 i
    simp only [A,D,plus,minus,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  have eA : A.card=mass z := (mass_eq hb.1).symm
  have eD : D.card=mass z := by
    have hz := hb.2
    simp_rw [eq,Finset.sum_sub_distrib,Finset.sum_boole] at hz
    have filt (S : Finset (Fin n)) : univ.filter (fun i => i∈S)=S := by ext; simp
    simp only [filt] at hz
    omega
  let a := (A.orderIsoOfFin eA).toEquiv
  let b := (D.orderIsoOfFin eD).toEquiv
  refine ⟨(fun j => (a j).val, fun j => (b j).val),?_⟩
  funext i
  have fir : (∃ j,(a j).val=i) ↔ i∈A := by
    constructor
    · rintro ⟨j,rfl⟩; exact (a j).property
    · intro hi; exact ⟨a.symm ⟨i,hi⟩,by simp⟩
  have sec : (∃ j,(b j).val=i) ↔ i∈D := by
    constructor
    · rintro ⟨j,rfl⟩; exact (b j).property
    · intro hi; exact ⟨b.symm ⟨i,hi⟩,by simp⟩
  simpa only [decode,fir,sec] using (eq i).symm
lemma code_card (n r : ℕ) : Fintype.card (Code n r)=n^r*n^r := by simp [Code,Fintype.card_fun]
end
end PEqualNP.Outside.L_lib_2478_aux

namespace PEqualNP.Outside.L_lib_2478_aux
open Finset PEqualNP.Outside.L_lib_2478_aux.Base
noncomputable section
open Classical
variable {n s d q : ℕ} [NeZero n]
def shortfall (s d : ℕ) (seed : Fin q→Orders n) (z : Fin n→ℤ) :=
  (univ : Finset (Fin (capacity s d) → Orders n)).filter
    fun u => (∑ i,Y s seed z (u i)) < (capacity s d:ℝ)*P s

lemma tail {z : Fin n→ℤ} (hs : 2≤s) (hq : 0<q) (hb : balanced z) (hr : s<mass z)
    (seed : Fin q→Orders n) :
    ((shortfall s d seed z).card:ℝ) ≤ (Fintype.card (Orders n):ℝ)^(capacity s d)*
      Real.exp (-(4*((d:ℝ)+1)*(mass z))) := by
  let N : ℝ := Fintype.card (Orders n)
  let B := capacity s d
  let r := mass z
  let y := Y s seed z
  have h0 := Y_lo (s:=s) seed z
  have h1 := fun o => Y_hi (s:=s) seed z o hq
  have sm : (∑ o,y o)=(badOrders s z:ℝ) := Y_sum seed hb hq
  have enlarge {l v : ℝ} (hl : 0≤l) (rate : 4*((d:ℝ)+1)*r≤(B:ℝ)*v)
      (mom : (∑ o,Real.exp (l*(P s-y o))) ≤ N*Real.exp (-v)) :
      ((shortfall s d seed z).card:ℝ) ≤ N^B*Real.exp (-(4*((d:ℝ)+1)*r)) := by
    exact (finite_tail B y hl mom).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg rate)) (by positivity))
  by_cases small : r≤2^(7*s)
  · apply enlarge (l:=1/16) (by norm_num) (small_rate hs small)
    rw [←neg_div]
    apply small_moment y h0 h1 (P_nonneg s)
    rw [sm]
    have Mpos : (0:ℝ)<(2*s).choose s := by exact_mod_cast Nat.choose_pos (show s≤2*s by omega)
    have hn : 8*(2*(s:ℝ))*(Fintype.card (Orders n):ℝ) ≤ 7*(badOrders s z:ℝ)*((2*s).choose s:ℝ) := by
      exact_mod_cast strict_mean hb hs hr
    unfold P
    field_simp
    nlinarith only [hn]
  · let A := (2:ℝ)^(2*s)
    let T := (2:ℝ)^s
    let l := (r:ℝ)/(2*A)
    have lar : 2^(7*s)≤r := by omega
    obtain ⟨h32,hk,h6⟩ := high_params hs lar
    apply enlarge (l:=l) (by dsimp [l,A]; positivity) (large_rate hs)
    rw [←neg_div]
    apply large_moment y h0 h1 (P_hi hs) h6
    rw [sm]
    have hmiss := miss_scaled hb (by omega : 0<s) (by omega : 0<mass z)
    have hsoft := soft_decay (r:ℝ) T A (2*r/s)
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) hk h32
    calc _ ≤ N*(2*(r:ℝ)+1)*(1-1/T)^(2*r/s) := hmiss
         _ = N*((2*(r:ℝ)+1)*(1-1/T)^(2*r/s)) := by ring
         _ ≤ N*Real.exp (-l) := mul_le_mul_of_nonneg_left hsoft (Nat.cast_nonneg _)

lemma score_threshold (hs : 2≤s) (hq : 0<q) (seed : Fin q→Orders n) (z : Fin n→ℤ)
    (u : Fin (capacity s d)→Orders n) (ok : u∉shortfall s d seed z) :
    2*s*q*(capacity s d) ≤ (2*s).choose s * ∑ i,score s seed (u i) z := by
  have h : (capacity s d:ℝ)*P s ≤ ∑ i,Y s seed z (u i) := by
    by_contra! bad
    exact ok (mem_filter.mpr ⟨mem_univ _,bad⟩)
  simp only [Y,←sum_div,←Nat.cast_sum,P] at h
  have Mpos : (0:ℝ)<(2*s).choose s := by exact_mod_cast Nat.choose_pos (show s≤2*s by omega)
  have qpos : (0:ℝ)<q := by exact_mod_cast hq
  field_simp at h
  exact_mod_cast (show 2*(s:ℝ)*q*capacity s d≤((2*s).choose s:ℝ)*↑(∑ i,score s seed (u i) z) by nlinarith only [h])
end
end PEqualNP.Outside.L_lib_2478_aux

namespace PEqualNP.Outside.L_lib_2478_aux
open Finset
noncomputable section
open Classical
lemma entropy {n d r : ℕ} (hn : n≤2^d) (hr : 1≤r) :
    ((Fintype.card (Code n r)):ℝ)*Real.exp (-(4*((d:ℝ)+1)*r)) ≤ 1/(2*((n:ℝ)+1)) := by
  have h2 : 2≤Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have dpos : 0≤(d:ℝ) := Nat.cast_nonneg _
  have nd : (n:ℝ)≤Real.exp d := by
    calc _ ≤ (2:ℝ)^d := by exact_mod_cast hn
         _ ≤ (Real.exp 1)^d := pow_le_pow_left₀ (by norm_num) h2 d
         _ = _ := by rw [←Real.exp_nat_mul,mul_one]
  have npow : (n:ℝ)^r≤Real.exp ((r:ℝ)*d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) nd r
  have hN : (n:ℝ)+1≤2*Real.exp d := by linarith [Real.one_le_exp dpos]
  have cp : ((Fintype.card (Code n r)):ℝ) ≤ Real.exp ((r:ℝ)*d)*Real.exp ((r:ℝ)*d) := by
    rw [code_card]; push_cast
    exact mul_le_mul npow npow (by positivity) (Real.exp_pos _).le
  have four : 4≤Real.exp (2:ℝ) := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [sq_nonneg (Real.exp 1-2)]
  have h : 2*((n:ℝ)+1)*((Fintype.card (Code n r)):ℝ) ≤ Real.exp (4*((d:ℝ)+1)*r) := by
    calc _ ≤ (2*(2*Real.exp d))*(Real.exp ((r:ℝ)*d)*Real.exp ((r:ℝ)*d)) :=
           mul_le_mul (mul_le_mul_of_nonneg_left hN (by norm_num)) cp (by positivity) (by positivity)
         _ = 4*(Real.exp d*(Real.exp ((r:ℝ)*d)*Real.exp ((r:ℝ)*d))) := by ring
         _ ≤ Real.exp 2*(Real.exp d*(Real.exp ((r:ℝ)*d)*Real.exp ((r:ℝ)*d))) :=
           mul_le_mul_of_nonneg_right four (by positivity)
         _ ≤ _ := by
           simp only [←Real.exp_add,Real.exp_le_exp]
           have hr' : 1≤(r:ℝ) := by exact_mod_cast hr
           nlinarith [mul_nonneg (sub_nonneg.mpr hr') dpos]
  rw [Real.exp_neg,←div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr
  nlinarith only [h]

lemma avoid_all {n d : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω] (hn : n≤2^d)
    (bad : (r : ℕ) → Code n r → Finset Ω)
    (hz : ∀ c,bad 0 c=∅)
    (ht : ∀ r, 1≤r → ∀ c, ((bad r c).card:ℝ) ≤ (Fintype.card Ω:ℝ)*Real.exp (-(4*((d:ℝ)+1)*r))) :
    ∃ u : Ω, ∀ r, r≤n → ∀ c,u∉bad r c := by
  let N : ℝ := Fintype.card Ω
  let level (r : ℕ) := univ.biUnion (bad r)
  let all := (range (n+1)).biUnion level
  have hnpos : 0<N := by dsimp [N]; exact_mod_cast (Fintype.card_pos (α:=Ω))
  have one (r : ℕ) : ((level r).card:ℝ)≤N*(1/(2*((n:ℝ)+1))) := by
    rcases Nat.eq_zero_or_pos r with rfl|hr
    · have e : level 0=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨c,_,hc⟩ := mem_biUnion.mp hx
        rw [hz] at hc
        exact notMem_empty _ hc
      rw [e,card_empty,Nat.cast_zero]
      positivity
    have sumle : ((level r).card:ℝ) ≤ ∑ c : Code n r,((bad r c).card:ℝ) := by
      exact_mod_cast (card_biUnion_le : (univ.biUnion (bad r)).card ≤ _)
    calc _ ≤ _ := sumle
         _ ≤ ∑ _ : Code n r,N*Real.exp (-(4*((d:ℝ)+1)*r)) := sum_le_sum fun c _ => ht r hr c
         _ = N*(((Fintype.card (Code n r)):ℝ)*Real.exp (-(4*((d:ℝ)+1)*r))) := by simp; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (entropy hn hr) hnpos.le
  have fewer : (all.card:ℝ)<N := by
    calc _ ≤ ∑ r ∈ range (n+1),((level r).card:ℝ) := by
           exact_mod_cast (card_biUnion_le : ((range (n+1)).biUnion level).card ≤ _)
         _ ≤ ∑ _ ∈ range (n+1),N*(1/(2*((n:ℝ)+1))) := sum_le_sum fun r _ => one r
         _ = N/2 := by simp; field_simp
         _ < _ := by linarith
  have hne : all≠univ := by intro eq; rw [eq,card_univ] at fewer; exact lt_irrefl _ fewer
  have ex : ∃ u,u∉all := by by_contra! hh; exact hne (eq_univ_of_forall hh)
  obtain ⟨u,hu⟩ := ex
  refine ⟨u,fun r hr c hc => hu ?_⟩
  exact mem_biUnion.mpr ⟨r,mem_range.mpr (by omega),mem_biUnion.mpr ⟨c,mem_univ _,hc⟩⟩
end
end PEqualNP.Outside.L_lib_2478_aux

namespace PEqualNP.Outside.L_lib_2478_aux
open Finset PEqualNP.Outside.L_lib_2478_aux.Base
noncomputable section
open Classical

theorem simultaneous {n s q d : ℕ} (hs : 2≤s) (hn : 2*s≤n) (hd : n≤2^d) (hq : 0<q)
    (seed : Fin q→Orders n)
    (cal : ∀ z, balanced z → mass z=s → (2*s).choose s*L_lib_2478_aux.hits s seed z=2*s*q) :
    ∃ u : Fin (capacity s d)→Orders n, ∀ z, balanced z → s≤mass z →
      2*s*q*capacity s d ≤ (2*s).choose s*(∑ i,score s seed (u i) z) ∧
        (mass z=s → (2*s).choose s*(∑ i,score s seed (u i) z)=2*s*q*capacity s d) := by
  haveI : NeZero n := ⟨by omega⟩
  let Ω := Fin (capacity s d)→Orders n
  let bad (r : ℕ) (c : Code n r) : Finset Ω :=
    if balanced (decode c) ∧ mass (decode c)=r ∧ s<r then shortfall s d seed (decode c) else ∅
  have hz (c : Code n 0) : bad 0 c=∅ := by dsimp [bad]; simp
  have ht (r : ℕ) (hr : 1≤r) (c : Code n r) :
      ((bad r c).card:ℝ) ≤ (Fintype.card Ω:ℝ)*Real.exp (-(4*((d:ℝ)+1)*r)) := by
    dsimp only [bad]
    split_ifs with h
    · obtain ⟨hb,eq,large⟩ := h
      have hh := tail (d:=d) hs hq hb (eq.symm ▸ large) seed
      rw [eq] at hh
      simpa only [Ω,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using hh
    · simp; positivity
  obtain ⟨u,hu⟩ := avoid_all hd bad hz ht
  refine ⟨u,fun z hb hm => ?_⟩
  have eqm := fun eq => exact_minimal seed ((2*s).choose s) cal u hb eq
  refine ⟨?_,eqm⟩
  by_cases eq : mass z=s
  · exact (eqm eq).ge
  · have hr : s<mass z := by omega
    have bound : mass z≤n := by
      have hh : mass z≤Fintype.card (Fin n) := by unfold mass; apply card_le_univ
      simpa using hh
    obtain ⟨c,hc⟩ := encodes hb
    have h := hu (mass z) bound c
    have gr : balanced (decode c) ∧ mass (decode c)=mass z ∧ s<mass z := by rw [hc]; exact ⟨hb,rfl,hr⟩
    simp only [bad,if_pos gr,hc] at h
    exact score_threshold hs hq seed z u h

end
end PEqualNP.Outside.L_lib_2478_aux

open PEqualNP.Outside.L_lib_2478_aux in
theorem PEqualNP.Outside.L_lib_2478 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n s d q : ℕ, 2 ≤ s → 2*s ≤ n → n ≤ 2^d → 0 < q →
  let I := Fin n
  let O := I ≃ I
  let W := I → ℤ
  let balanced := fun (z : W) => (∀ label, (z label).natAbs ≤ 1) ∧ (∑ label, z label) = 0
  let mass := fun (z : W) => (Finset.univ.filter (fun label => 0 < z label)).card
  let pref := fun (o : O) (z : W) (a : I) => ∑ label : I, if label < a then z (o label) else 0
  let detects := fun (o : O) (z : W) =>
    ∃ a b : I, s ≤ (pref o z a - pref o z b).natAbs
  let M := Nat.choose (2*s) s
  let B := 2^(16*s)*(d+1)
  ∀ seed : Fin q → O,
    (∀ z : W, balanced z → mass z = s →
      M*(Finset.univ.filter (fun j => detects (seed j) z)).card = 2*s*q) →
    ∃ relabel : Fin B → O, ∀ z : W, balanced z → s ≤ mass z →
      let H := ∑ i : Fin B, (Finset.univ.filter (fun j : Fin q =>
        detects ((seed j).trans (relabel i)) z)).card
      2*s*q*B ≤ M*H ∧ (mass z = s → M*H = 2*s*q*B)) := by
  intro n s d q hs hn hd hq
  dsimp only
  intro seed
  have proof := simultaneous hs hn hd hq seed
  simp only [score, hits, detect, PEqualNP.Outside.L_lib_2478_aux.Base.pref, PEqualNP.Outside.L_lib_2478_aux.Base.indices, Finset.sum_filter, mass, balanced, PEqualNP.Outside.L_lib_2478_aux.Base.cube, capacity, Function.comp_apply, Fin.lt_def] at proof ⊢
  convert! proof using 0 <;> congr! 12
