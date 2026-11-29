import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_706_aux
namespace Repair706
open Finset
def L (m : ℕ) := 4*m+1
def st (m : ℕ) := 2*m+L m
def pad (m h : ℕ) := st m+4*h*L m
def S (m h : ℕ) := 200*(pad m h+1)
abbrev V (m h : ℕ) := Fin 4 × Fin (S m h)
def tag {m h : ℕ} (v : V m h) := (v.2.val-st m)/(h*L m)
def idx {m h : ℕ} (v : V m h) := ((v.2.val-st m)/L m)%h
def test {m h : ℕ} (v : V m h) := st m ≤ v.2.val ∧ v.2.val < pad m h ∧ tag v ≠ v.1.val
def skipEdge {m h : ℕ} (A : ℕ → Finset ℕ) (u v : V m h) := pad m h ≤ v.2.val ∧
  (u.2.val < 2*m ∨ (test u ∧ v.2.val-pad m h < 2*(A (idx u)).card-2))
def cross {m h : ℕ} (A : ℕ → Finset ℕ) (u v : V m h) := test u ∧ v.2.val < 2*m ∧
  tag u = v.1.val ∧ v.2.val/2 ∈ A (idx u)
def edge {m h : ℕ} (A : ℕ → Finset ℕ) (u v : V m h) := (u.1.val = v.1.val ∧ u ≠ v ∧
  ¬ skipEdge A u v ∧ ¬ skipEdge A v u) ∨ cross A u v ∨ cross A v u
noncomputable def good {m h : ℕ} (A : ℕ → Finset ℕ) (X : Finset (V m h)) (f : V m h → Bool) := by
  classical
  exact ∀ v ∈ univ \ X, 4*((univ \ X).filter (fun j => decide (edge A v j) ≠ decide (f v ≠ f j))).card ≤ (univ \ X).card
def fiber {m h : ℕ} (X : Finset (V m h)) (b : Fin 4) := X.filter fun v => v.1 = b
def kept {m h : ℕ} (X : Finset (V m h)) := univ \ X
def covered {m h : ℕ} (X : Finset (V m h)) (b : Fin 4) :=
  ((fiber X b).filter fun v => v.2.val < 2*m).image fun v => v.2.val/2
end Repair706

namespace Repair706
open Finset
variable {m h : ℕ}
theorem pad_bounds : 2*m + L m ≤ pad m h ∧ 4*m < S m h ∧ pad m h < S m h := by
  unfold S pad st L
  omega
def strip (b : Fin 4) (a n : ℕ) (le : a+n ≤ S m h) : Finset (V m h) :=
  univ.image (fun i : Fin n => (b, ⟨a+i.val,by omega⟩))
@[simp] theorem strip_mem {b : Fin 4} {a n : ℕ} {le : a+n ≤ S m h} {v : V m h} :
    v ∈ strip b a n le ↔ v.1 = b ∧ a ≤ v.2.val ∧ v.2.val < a+n := by
  simp only [strip,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨rfl,by dsimp; omega,by dsimp; omega⟩
  · rintro ⟨hb,hl,hu⟩
    exact ⟨⟨v.2.val-a,by omega⟩,Prod.ext hb.symm (Fin.ext (by dsimp; omega))⟩
@[simp] theorem strip_size (b : Fin 4) (a n : ℕ) (le : a+n ≤ S m h) :
    (strip b a n le).card = n := by
  unfold strip
  rw [card_image_of_injective]
  · simp
  · intro i j hij
    apply Fin.ext
    have he := congrArg (fun v : V m h => v.2.val) hij
    dsimp at he; omega
def row (b : Fin 4) : Finset (V m h) := strip b 0 (S m h) (by omega)
@[simp] theorem row_mem {b : Fin 4} {v : V m h} : v ∈ row b ↔ v.1 = b := by simp [row,v.2.isLt]
@[simp] theorem row_size (b : Fin 4) : (row (m:=m) (h:=h) b).card = S m h := by simp [row]
theorem fiber_inter (X : Finset (V m h)) (b : Fin 4) : row b ∩ X = fiber X b := by ext; simp [fiber,and_comm]
theorem row_remain (X : Finset (V m h)) (b : Fin 4) :
    (row b \ X).card + (fiber X b).card = S m h := by
  rw [← fiber_inter, card_sdiff_add_card_inter, row_size]
theorem total_kept (X : Finset (V m h)) : (kept X).card + X.card = 4*S m h := by
  simpa [kept] using card_sdiff_add_card_eq_card (subset_univ X)
noncomputable def err (A : ℕ → Finset ℕ) (X : Finset (V m h)) (f : V m h → Bool) (u : V m h) :
    Finset (V m h) := by classical exact (kept X).filter (fun j => decide (edge A u j) ≠ decide (f u ≠ f j))
theorem err_bound {A : ℕ → Finset ℕ} {X : Finset (V m h)} {f : V m h → Bool} (hg : good A X f)
    {u : V m h} (hu : u ∈ kept X) : 4*(err A X f u).card ≤ (kept X).card := hg u hu
theorem edge_remote {A : ℕ → Finset ℕ} {u v : V m h} (hn : u.1 ≠ v.1) (hp : pad m h ≤ v.2.val) : ¬ edge A u v := by
  have hh := (pad_bounds (m:=m) (h:=h)).1
  simp only [edge, cross, test]
  rintro (⟨e,_⟩|⟨_,p,_⟩|⟨⟨_,p,_⟩,_⟩)
  · exact hn (Fin.ext e)
  · omega
  · omega
theorem row_constant {A : ℕ → Finset ℕ} {X : Finset (V m h)} {f : V m h → Bool} (hx : X.card ≤ 4*m)
    (hg : good A X f) {u v : V m h} (hu : u ∈ kept X) (hv : v ∈ kept X) (hb : u.1 = v.1) : f u = f v := by
  classical
  by_contra ne
  let small := (univ : Finset (Fin 4)).biUnion fun b => strip (m:=m) (h:=h) b 0 (pad m h) (by have := (pad_bounds (m:=m) (h:=h)).2.2; omega)
  have smem {j : V m h} (hj : j.2.val < pad m h) : j ∈ small := by
    apply mem_biUnion.mpr; exact ⟨j.1,mem_univ _,strip_mem.mpr ⟨rfl,by omega,by omega⟩⟩
  have sc : small.card ≤ 4*pad m h := by
    simpa [small] using card_biUnion_le (s := (univ : Finset (Fin 4))) (t := fun b => strip (m:=m) (h:=h) b 0 (pad m h) (by have := (pad_bounds (m:=m) (h:=h)).2.2; omega))
  have sub : kept X ⊆ ((err A X f u ∪ err A X f v) ∪ row u.1) ∪ small := by
    intro j hj
    by_cases hr : j.1 = u.1
    · exact mem_union_left _ (mem_union_right _ (row_mem.mpr hr))
    by_cases hs : j.2.val < pad m h
    · exact mem_union_right _ (smem hs)
    have eu := edge_remote (A:=A) (u:=u) (v:=j) (Ne.symm hr) (by omega)
    have ev := edge_remote (A:=A) (u:=v) (v:=j) (by rw [← hb]; exact Ne.symm hr) (by omega)
    apply mem_union_left; apply mem_union_left
    simp only [mem_union,err,mem_filter,hj,true_and,eu,ev,decide_false]
    cases h₁ : f u <;> cases h₂ : f v <;> cases f j <;> simp_all
  have c₁ := card_le_card sub
  have c₂ := card_union_le ((err A X f u ∪ err A X f v) ∪ row u.1) small
  have c₃ := card_union_le (err A X f u ∪ err A X f v) (row (m:=m) (h:=h) u.1)
  have c₄ := card_union_le (err A X f u) (err A X f v)
  rw [row_size] at c₃
  have eu := err_bound hg hu
  have ev := err_bound hg hv
  have total := total_kept X
  have bp := (pad_bounds (m:=m) (h:=h)).1
  unfold S at *
  omega
end Repair706

namespace Repair706
open Finset
variable {m h : ℕ}
def guard (v : V m h) := 2*m ≤ v.2.val ∧ v.2.val < st m
theorem exists_guard (X : Finset (V m h)) (hx : X.card ≤ 4*m) (b : Fin 4) :
    ∃ g ∈ kept X, g.1 = b ∧ guard g := by
  have p := (pad_bounds (m:=m) (h:=h))
  let z := strip (m:=m) (h:=h) b (2*m) (L m) (by omega)
  have hn : ¬ z ⊆ X := by intro hh; have := card_le_card hh; simp [z,L] at this; omega
  obtain ⟨g,hg,hxg⟩ := not_subset.mp hn
  obtain ⟨hb,hlo,hhi⟩ := strip_mem.mp hg
  exact ⟨g,mem_sdiff.mpr ⟨mem_univ _,hxg⟩,hb,hlo,hhi⟩
theorem guard_edge {A : ℕ → Finset ℕ} {g j : V m h} (gg : guard g) :
    edge A g j ↔ g.1 = j.1 ∧ g ≠ j := by
  obtain ⟨hl,hu⟩ := gg
  have hp : st m ≤ pad m h := by unfold pad; omega
  have ht : ¬test g := fun H => (Nat.not_le_of_lt hu) H.1
  simp [edge,skipEdge,cross,ht,show ¬g.2.val < 2*m by omega,show ¬pad m h ≤ g.2.val by omega,Fin.ext_iff]
theorem guard_loss {A : ℕ → Finset ℕ} {X : Finset (V m h)} {f : V m h → Bool}
    {g : V m h} (gg : guard g) (flat : ∀ j ∈ kept X, j.1 = g.1 → f j = f g) :
    (row g.1 \ X).card ≤ (err A X f g).card + 1 := by
  classical
  have ss : row g.1 \ X ⊆ insert g (err A X f g) := by
    intro j hj
    obtain ⟨hr,hx⟩ := mem_sdiff.mp hj
    have hk : j ∈ kept X := mem_sdiff.mpr ⟨mem_univ _,hx⟩
    have hb := row_mem.mp hr
    by_cases e : j = g
    · simp [e]
    · have he := (guard_edge (A:=A) gg).mpr ⟨hb.symm,Ne.symm e⟩
      have hf := flat j hk hb
      exact mem_insert_of_mem (mem_filter.mpr ⟨hk,by simp [he,hf]⟩)
  exact (card_le_card ss).trans (card_insert_le _ _)
theorem all_constant {A : ℕ → Finset ℕ} {X : Finset (V m h)} {f : V m h → Bool} (hx : X.card ≤ 4*m)
    (hg : good A X f) : ∃ b, ∀ j ∈ kept X, f j = b := by
  classical
  obtain ⟨g,hgk,_,gg⟩ := exists_guard X hx 0
  refine ⟨f g, ?_⟩
  intro j hj
  by_contra diff
  have ne : g.1 ≠ j.1 := fun e => diff (row_constant hx hg hj hgk e.symm)
  have own (v : V m h) (hv : v ∈ kept X) (hb : v.1 = g.1) : f v = f g := row_constant hx hg hv hgk hb
  have other (v : V m h) (hv : v ∈ kept X) (hb : v.1 = j.1) : f v = f j := row_constant hx hg hv hj hb
  let U := row g.1 \ X
  let W := row j.1 \ X
  have ds : Disjoint U W := by
    apply disjoint_left.mpr
    intro v hv hw
    exact ne ((row_mem.mp (mem_sdiff.mp hv).1).symm.trans (row_mem.mp (mem_sdiff.mp hw).1))
  have ss : U ∪ W ⊆ insert g (err A X f g) := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · obtain ⟨hr,hn⟩ := mem_sdiff.mp h
      have hk : v ∈ kept X := mem_sdiff.mpr ⟨mem_univ _,hn⟩
      have hb := row_mem.mp hr
      by_cases e : v = g
      · simp [e]
      · have he := (guard_edge (A:=A) gg).mpr ⟨hb.symm,Ne.symm e⟩
        have hf := own v hk hb
        exact mem_insert_of_mem (mem_filter.mpr ⟨hk,by simp [he,hf]⟩)
    · obtain ⟨hr,hn⟩ := mem_sdiff.mp h
      have hk : v ∈ kept X := mem_sdiff.mpr ⟨mem_univ _,hn⟩
      have hb := row_mem.mp hr
      have he : ¬edge A g v := fun H => ne (((guard_edge gg).mp H).1.trans hb)
      have hf : f v ≠ f g := (other v hk hb) ▸ diff
      exact mem_insert_of_mem (mem_filter.mpr ⟨hk,by simp [he,Ne.symm hf]⟩)
  have hh := (card_le_card ss).trans (card_insert_le _ _)
  rw [card_union_of_disjoint ds] at hh
  have h₁ := row_remain X g.1
  have h₂ := row_remain X j.1
  have c₁ : (fiber X g.1).card ≤ X.card := card_filter_le ..
  have c₂ : (fiber X j.1).card ≤ X.card := card_filter_le ..
  have he := err_bound hg hgk
  have ht := total_kept X
  dsimp only [U,W] at hh
  have p := (pad_bounds (m:=m) (h:=h)).1
  unfold S L at *
  omega
end Repair706

namespace Repair706
open Finset
variable {m h : ℕ}
theorem exists_test (X : Finset (V m h)) (hx : X.card ≤ 4*m) {a b : Fin 4} (ne : a ≠ b)
    {i : ℕ} (hi : i < h) :
    ∃ t ∈ kept X, t.1 = b ∧ test t ∧ tag t = a.val ∧ idx t = i := by
  have hh : 0<h := by omega
  have hl : 0<L m := by simp [L]
  have bound : a.val*h+i+1 ≤ 4*h := by nlinarith only [a.isLt,hi,Nat.mul_le_mul_right h (show a.val+1 ≤ 4 by omega)]
  have bound' := Nat.mul_le_mul_right (L m) bound
  let start := st m+(a.val*h+i)*L m
  have he : start+L m ≤ pad m h := by simpa [start,pad,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc] using Nat.add_le_add_left bound' (st m)
  let B := strip (m:=m) (h:=h) b start (L m) (by have := (pad_bounds (m:=m) (h:=h)).2.2; omega)
  have hn : ¬B ⊆ X := by intro H; have := card_le_card H; simp [B,L] at this; omega
  obtain ⟨t,ht,nx⟩ := not_subset.mp hn
  obtain ⟨htb,hlo,hhi⟩ := strip_mem.mp ht
  let r := t.2.val-start
  have hrt : r < L m := by dsimp [r]; omega
  have hr : t.2.val-st m = r + L m*(a.val*h+i) := by dsimp [r,start] at *; rw [Nat.mul_comm (L m)]; omega
  have div : (t.2.val-st m)/L m = a.val*h+i := by rw [hr,Nat.add_mul_div_left _ _ hl,Nat.div_eq_of_lt hrt]; simp
  have tag' : tag t = a.val := by
    unfold tag
    rw [Nat.mul_comm h, ← Nat.div_div_eq_div_mul, div, Nat.add_comm, Nat.mul_comm a.val, Nat.add_mul_div_left _ _ hh, Nat.div_eq_of_lt hi]; simp
  have idx' : idx t = i := by unfold idx; rw [div,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]
  refine ⟨t,mem_sdiff.mpr ⟨mem_univ _,nx⟩,htb,⟨?_,by omega,?_⟩,tag',idx'⟩
  · dsimp [start] at hlo; omega
  · rw [tag',htb]; exact fun e => ne (Fin.ext e)
def twins (b : Fin 4) (C : Finset ℕ) (hc : C ⊆ range m) : Finset (V m h) :=
  (C.attach ×ˢ (univ : Finset (Fin 2))).image fun q =>
    (b,⟨2*q.1.val+q.2.val,by
      have hi := mem_range.mp (hc q.1.property)
      have ht := q.2.isLt
      have hs := (pad_bounds (m:=m) (h:=h)).2.1
      omega⟩)
theorem twin_size (b : Fin 4) (C : Finset ℕ) (hc : C ⊆ range m) :
    (twins (h:=h) b C hc).card = 2*C.card := by
  unfold twins
  rw [card_image_of_injective]
  · simp [Nat.mul_comm]
  · intro p q he
    have eq := congrArg (fun v : V m h => v.2.val) he
    dsimp at eq
    apply Prod.ext
    · apply Subtype.ext; have := p.2.isLt; have := q.2.isLt; omega
    · apply Fin.ext; have := p.2.isLt; have := q.2.isLt; omega
theorem twin_mem {C : Finset ℕ} {hc : C ⊆ range m} {b : Fin 4} {v : V m h}
    (hv : v ∈ twins b C hc) : v.1 = b ∧ v.2.val < 2*m ∧ v.2.val/2 ∈ C := by
  obtain ⟨⟨j,e⟩,_,rfl⟩ := mem_image.mp hv
  have hj := mem_range.mp (hc j.property)
  refine ⟨rfl,by dsimp; have := e.isLt; omega,?_⟩
  change (2*j.val+e.val)/2 ∈ C
  have he := e.isLt
  rw [show (2*j.val+e.val)/2 = j.val by omega]; exact j.property
end Repair706

namespace Repair706
open Finset
variable {m h : ℕ}
theorem test_loss {A : ℕ → Finset ℕ} (ha : ∀ i < h, (A i).Nonempty ∧ A i ⊆ range m)
    {X : Finset (V m h)} {a : Fin 4} {i : ℕ} (hi : i < h) (miss : ∀ j ∈ covered X a, j ∉ A i)
    {t : V m h} (tt : test t) (ht : tag t = a.val) (hit : idx t = i)
    {f : V m h → Bool} (flat : ∀ j ∈ kept X, f j = f t) :
    (row t.1 \ X).card + 1 ≤ (err A X f t).card := by
  classical
  have cardA : (A i).card ≤ m := by simpa using card_le_card (ha i hi).2
  have nonzero := card_pos.mpr (ha i hi).1
  have hg : t.1 ≠ a := fun e => tt.2.2 (ht.trans (congrArg Fin.val e).symm)
  let K := 2*(A i).card-2
  have ps := (pad_bounds (m:=m) (h:=h)).1
  have bl : pad m h+K ≤ S m h := by dsimp [S,K]; omega
  let bad := insert t (strip t.1 (pad m h) K bl)
  let U := (row t.1 \ X) \ bad
  let W := twins (h:=h) a (A i) (ha i hi).2
  have bs : bad.card ≤ K+1 := by simpa [bad] using card_insert_le t (strip t.1 (pad m h) K bl)
  have us : (row t.1 \ X).card ≤ U.card + bad.card := by
    have he := card_sdiff_add_card_inter (row t.1 \ X) bad
    have hh := card_le_card (inter_subset_right (s₁:=row t.1 \ X) (s₂:=bad))
    dsimp [U]; omega
  have unionSub : U ∪ W ⊆ err A X f t := by
    intro v hv
    have toErr (hk : v ∈ kept X) (he : edge A t v) : v ∈ err A X f t :=
      mem_filter.mpr ⟨hk,by simp [he,flat v hk]⟩
    rcases mem_union.mp hv with huv | hwv
    · obtain ⟨hr,nb⟩ := mem_sdiff.mp huv
      obtain ⟨hvrow,nx⟩ := mem_sdiff.mp hr
      have hb := row_mem.mp hvrow
      have nt : v ≠ t := fun e => nb (e ▸ mem_insert_self _ _)
      have ns : v ∉ strip t.1 (pad m h) K bl := fun e => nb (mem_insert_of_mem e)
      have hiPos : st m ≤ t.2.val := tt.1
      have hiPad : t.2.val < pad m h := tt.2.1
      apply toErr (mem_sdiff.mpr ⟨mem_univ _,nx⟩)
      left; refine ⟨congrArg Fin.val hb.symm, Ne.symm nt,?_,?_⟩
      · rintro ⟨p,q⟩; rcases q with p'|⟨_,p'⟩
        · unfold st at hiPos; omega
        · apply ns; apply strip_mem.mpr; rw [hit] at p'; exact ⟨hb,p,by dsimp [K]; omega⟩
      · exact fun e => (Nat.not_le_of_lt hiPad) e.1
    · obtain ⟨hb,hr,hA⟩ := twin_mem hwv
      have nx : v ∉ X := by
        intro del
        apply miss (v.2.val/2) _ hA
        apply mem_image.mpr
        exact ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨del,hb⟩,hr⟩,rfl⟩
      apply toErr (mem_sdiff.mpr ⟨mem_univ _,nx⟩)
      right;left; exact ⟨tt,hr,ht.trans (congrArg Fin.val hb).symm,hit ▸ hA⟩
  have dj : Disjoint U W := by
    apply disjoint_left.mpr
    intro v hu hw
    have hb := row_mem.mp (mem_sdiff.mp (mem_sdiff.mp hu).1).1
    exact hg (hb.symm.trans (twin_mem hw).1)
  have hu := card_le_card unionSub
  rw [card_union_of_disjoint dj] at hu
  have ws : W.card = 2*(A i).card := twin_size ..
  dsimp only [K] at bs
  omega
theorem fiber_sum (X : Finset (V m h)) : ∑ b, (fiber X b).card = X.card := by
  classical
  simpa [fiber] using sum_card_fiberwise_eq_card_filter (s:=X) (t:=(univ : Finset (Fin 4))) (g:=Prod.fst)
theorem all_cover {A : ℕ → Finset ℕ} (ha : ∀ i < h, (A i).Nonempty ∧ A i ⊆ range m)
    {X : Finset (V m h)} {f : V m h → Bool} (hx : X.card ≤ 4*m) (hg : good A X f)
    (a : Fin 4) {i : ℕ} (hi : i < h) : ∃ j ∈ covered X a, j ∈ A i := by
  classical
  by_contra neg
  push Not at neg
  obtain ⟨b,flat⟩ := all_constant hx hg
  have base (c : Fin 4) : X.card ≤ 4*(fiber X c).card + 4 := by
    obtain ⟨g,hgk,hb,gg⟩ := exists_guard X hx c
    have gl := guard_loss (A:=A) gg (fun j hj _ => (flat j hj).trans (flat g hgk).symm)
    have he := err_bound hg hgk
    have hl := row_remain X c
    rw [hb] at gl; have ht := total_kept X; omega
  have stricter (c : Fin 4) (nc : a ≠ c) : X.card+4 ≤ 4*(fiber X c).card := by
    obtain ⟨t,tk,hb,test,tag,idx⟩ := exists_test X hx nc hi
    have gl := test_loss ha hi neg test tag idx (fun j hj => (flat j hj).trans (flat t tk).symm)
    have he := err_bound hg tk
    have hl := row_remain X c
    rw [hb] at gl; have ht := total_kept X; omega
  have total := fiber_sum X
  simp only [Fin.sum_univ_four] at total
  fin_cases a <;> first
    | have := base 0; have := stricter 1 (by decide); have := stricter 2 (by decide); have := stricter 3 (by decide); omega
    | have := base 1; have := stricter 0 (by decide); have := stricter 2 (by decide); have := stricter 3 (by decide); omega
    | have := base 2; have := stricter 0 (by decide); have := stricter 1 (by decide); have := stricter 3 (by decide); omega
    | have := base 3; have := stricter 0 (by decide); have := stricter 1 (by decide); have := stricter 2 (by decide); omega
end Repair706

namespace Repair706
open Finset
variable {m h : ℕ}
noncomputable def Covers (m h : ℕ) (A : ℕ → Finset ℕ) := by
  classical
  exact (range m).powerset.filter fun C => ∀ i<h, ∃ j∈C, j∈A i
theorem covered_in_range (X : Finset (V m h)) (b : Fin 4) : covered X b ⊆ range m := by
  intro j hj
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
  have ht := (mem_filter.mp hv).2
  exact mem_range.mpr (by omega)
theorem cover_mem {A : ℕ → Finset ℕ} (ha : ∀ i < h, (A i).Nonempty ∧ A i ⊆ range m)
    {X : Finset (V m h)} {f : V m h → Bool} (hx : X.card ≤ 4*m) (hg : good A X f) (b : Fin 4) :
    covered X b ∈ Covers m h A := by
  classical
  exact mem_filter.mpr ⟨mem_powerset.mpr (covered_in_range X b),fun _ hi => all_cover ha hx hg b hi⟩
theorem covered_le (X : Finset (V m h)) (b : Fin 4) : (covered X b).card ≤ (fiber X b).card :=
  card_image_le.trans (card_filter_le ..)
theorem shape {A : ℕ → Finset ℕ} (ha : ∀ i < h, (A i).Nonempty ∧ A i ⊆ range m)
    {X : Finset (V m h)} {f : V m h → Bool} (hx : X.card ≤ 4*m) (hg : good A X f)
    {k : ℕ} (km : ∀ C ∈ Covers m h A, k ≤ C.card) (exactX : X.card = 4*k) :
    (∀ b, (fiber X b).card = k) ∧ (∀ v∈X,v.2.val < 2*m) ∧
    ∀ b, covered X b ∈ Covers m h A ∧ (covered X b).card = k := by
  classical
  have lc (b : Fin 4) := km _ (cover_mem ha hx hg b)
  have lf (b : Fin 4) := (lc b).trans (covered_le X b)
  have eq (b : Fin 4) : (fiber X b).card = k := by
    have sum := fiber_sum X
    rw [Fin.sum_univ_four] at sum
    have l₀ := lf 0; have l₁ := lf 1; have l₂ := lf 2; have l₃ := lf 3
    fin_cases b <;> first | change (fiber X 0).card = k; omega | change (fiber X 1).card = k; omega | change (fiber X 2).card = k; omega | change (fiber X 3).card = k; omega
  refine ⟨eq,?_,fun b => ⟨cover_mem ha hx hg b,by have := covered_le X b; have := lc b; have := eq b; omega⟩⟩
  intro v hv
  let F := fiber X v.1
  let Z := F.filter (fun w => w.2.val < 2*m)
  have lz : (covered X v.1).card ≤ Z.card := card_image_le
  have hzf : Z = F := eq_of_subset_of_card_le (filter_subset ..) (by have := eq v.1; have := lc v.1; dsimp [F]; omega)
  have hmem : v ∈ F := mem_filter.mpr ⟨hv,rfl⟩
  have hz : v ∈ Z := hzf.symm ▸ hmem
  exact (mem_filter.mp hz).2
theorem lower {A : ℕ → Finset ℕ} (ha : ∀ i < h, (A i).Nonempty ∧ A i ⊆ range m)
    {X : Finset (V m h)} {f : V m h → Bool} (hg : good A X f)
    {k : ℕ} (km : ∀ C ∈ Covers m h A, k ≤ C.card) (ku : k ≤ m) : 4*k ≤ X.card := by
  by_cases hx : X.card ≤ 4*m
  · have lf (b : Fin 4) := (km _ (cover_mem ha hx hg b)).trans (covered_le X b)
    have q := sum_le_sum (s:=(univ : Finset (Fin 4))) (fun b _ => lf b)
    simpa [fiber_sum,Nat.mul_comm] using q
  · omega
def unpack (X : Finset (V m h)) (b : Fin 4) := (univ : Finset (Fin (S m h))).filter fun v => (b,v) ∈ X
def pack (z : Fin 4 → Finset (Fin (S m h))) : Finset (V m h) := univ.filter fun v => v.2 ∈ z v.1
@[simp] theorem mem_unpack {X : Finset (V m h)} {b v} : v ∈ unpack X b ↔ (b,v) ∈ X := by simp [unpack]
@[simp] theorem mem_pack {z : Fin 4 → Finset (Fin (S m h))} {v} : v ∈ pack z ↔ v.2 ∈ z v.1 := by simp [pack]
@[simp] theorem unpack_pack (z : Fin 4 → Finset (Fin (S m h))) : unpack (pack z) = z := by
  funext b; ext i; simp
@[simp] theorem pack_unpack (X : Finset (V m h)) : pack (unpack X) = X := by ext v; simp
theorem unpack_card (X : Finset (V m h)) (b : Fin 4) : (unpack X b).card = (fiber X b).card := by
  let e : Fin (S m h) ↪ V m h := ⟨fun i => (b,i),fun _ _ H => congrArg Prod.snd H⟩
  have he : (unpack X b).map e = fiber X b := by
    ext ⟨c,v⟩
    constructor
    · intro hv; obtain ⟨i,hi,hh⟩ := mem_map.mp hv
      change (b,i) = (c,v) at hh
      cases hh; exact mem_filter.mpr ⟨mem_unpack.mp hi,rfl⟩
    · intro hv; obtain ⟨hi,hc⟩ := mem_filter.mp hv
      change c = b at hc; subst c
      exact mem_map.mpr ⟨v,mem_unpack.mpr hi,rfl⟩
  rw [←he,card_map]
theorem unpack_proj {X : Finset (V m h)} (early : ∀ v∈X,v.2.val < 2*m) (b : Fin 4) :
    (unpack X b).image (fun v => v.val/2) = covered X b := by
  ext j
  constructor
  · intro hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    let p : V m h := (b,v)
    have hp : p ∈ X := mem_unpack.mp hv
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨hp,rfl⟩,early p hp⟩,rfl⟩
  · intro hj
    obtain ⟨⟨c,v⟩,hp,rfl⟩ := mem_image.mp hj
    obtain ⟨hh,_⟩ := mem_filter.mp hp
    obtain ⟨hx,hc⟩ := mem_filter.mp hh
    change c = b at hc; subst c
    exact mem_image.mpr ⟨v,mem_unpack.mpr hx,rfl⟩
end Repair706

namespace ScoutCount706
open Finset
open scoped BigOperators

def project {N : ℕ} (X : Finset (Fin N)) : Finset ℕ :=
  X.image (fun j => j.val/2)

noncomputable def blockSets (N m k : ℕ) (covers : Finset (Finset ℕ)) :
    Finset (Finset (Fin N)) := by
  classical
  exact univ.powerset.filter (fun X => (∀ j ∈ X, j.val < 2*m) ∧
    X.card = k ∧ project X ∈ covers ∧ (project X).card = k)

def place {N m : ℕ} (fit : 2*m ≤ N) {C : Finset ℕ} (support : C ⊆ range m)
    (b : C → Fin 2) : C ↪ Fin N where
  toFun j := ⟨2*j.val+(b j).val, by
    have hj := mem_range.mp (support j.property)
    have hb := (b j).isLt
    omega⟩
  inj' := by
    intro j l e
    have hh := congrArg Fin.val e
    change 2*j.val+(b j).val=2*l.val+(b l).val at hh
    have hb := (b j).isLt
    have hd := (b l).isLt
    exact Subtype.ext (by omega)

def picked {N m : ℕ} (fit : 2*m ≤ N) {C : Finset ℕ} (support : C ⊆ range m)
    (b : C → Fin 2) : Finset (Fin N) :=
  C.attach.map (place fit support b)

lemma picked_card {N m : ℕ} (fit : 2*m ≤ N) {C : Finset ℕ} (support : C ⊆ range m)
    (b : C → Fin 2) : (picked fit support b).card = C.card := by
  simp [picked]

lemma place_project {N m : ℕ} (fit : 2*m ≤ N) {C : Finset ℕ} (support : C ⊆ range m)
    (b : C → Fin 2) (j : C) : ((place fit support b) j).val / 2 = j.val := by
  change (2*j.val+(b j).val)/2=j.val
  have hc := (b j).isLt
  omega

lemma picked_project {N m : ℕ} (fit : 2*m ≤ N) {C : Finset ℕ} (support : C ⊆ range m)
    (b : C → Fin 2) : project (picked fit support b) = C := by
  ext l
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,rfl⟩ := mem_map.mp hv
    simpa only [place_project] using j.property
  · intro hl
    exact mem_image.mpr ⟨_,mem_map.mpr ⟨⟨l,hl⟩,by simp,rfl⟩,place_project fit support b ⟨l,hl⟩⟩

lemma picked_injective {N m : ℕ} (fit : 2*m ≤ N) {C : Finset ℕ} (support : C ⊆ range m) :
    Function.Injective (picked fit support) := by
  intro a b hab
  funext j
  have hm : (place fit support a) j ∈ picked fit support a :=
    mem_map.mpr ⟨j,by simp,rfl⟩
  rw [hab] at hm
  obtain ⟨l,_,he⟩ := mem_map.mp hm
  have eqj : l = j := by
    apply Subtype.ext
    have ee := congrArg (fun t : Fin N => t.val/2) he
    simpa only [place_project] using ee
  subst l
  have hh := congrArg Fin.val he
  change 2*j.val+(b j).val=2*j.val+(a j).val at hh
  exact Fin.ext (by omega)

theorem fixed_count {N m : ℕ} (fit : 2*m ≤ N)
    (C : Finset ℕ) (support : C ⊆ range m) :
    (((univ : Finset (Fin N)).powerset).filter
      (fun X => X.card = C.card ∧ project X = C)).card = 2^C.card := by
  classical
  let T := ((univ : Finset (Fin N)).powerset).filter
    (fun X => X.card = C.card ∧ project X = C)
  change T.card = _
  calc
    T.card = (univ : Finset (C → Fin 2)).card := by
      symm
      apply card_bij (i := fun b _ => picked fit support b)
      · intro b _
        refine mem_filter.mpr ⟨?_,picked_card fit support b,picked_project fit support b⟩
        exact mem_powerset.mpr (subset_univ _)
      · intro a _ b _ hb
        exact picked_injective fit support hb
      · intro X hX
        obtain ⟨_,hsize,hproj⟩ := mem_filter.mp hX
        have hit (j : C) : ∃ v ∈ X, v.val/2 = j.val :=
          mem_image.mp (hproj.symm ▸ j.property)
        let choose (j : C) : Fin N := Classical.choose (hit j)
        have chosen (j : C) : choose j ∈ X ∧ (choose j).val/2 = j.val :=
          Classical.choose_spec (hit j)
        let b (j : C) : Fin 2 := ⟨(choose j).val % 2, Nat.mod_lt _ (by decide)⟩
        refine ⟨b,mem_univ _,eq_of_subset_of_card_le ?_ ?_⟩
        · intro v hv
          obtain ⟨j,_,rfl⟩ := mem_map.mp hv
          have hlocal : (place fit support b) j = choose j := by
            apply Fin.ext
            change 2*j.val+(choose j).val % 2=(choose j).val
            have hh := (chosen j).2
            omega
          rw [hlocal]
          exact (chosen j).1
        · rw [picked_card,hsize]
    _ = 2^C.card := by simp

theorem one_block {N m : ℕ} (fit : 2*m ≤ N) (k : ℕ)
    (covers : Finset (Finset ℕ)) (support : ∀ C ∈ covers, C ⊆ range m) :
    (blockSets N m k covers).card = 2^k * (covers.filter (fun C => C.card=k)).card := by
  classical
  let T := blockSets N m k covers
  let K := covers.filter (fun C => C.card=k)
  have hmaps : (T : Set (Finset (Fin N))).MapsTo project K := by
    intro X hX
    have hs := (mem_filter.mp hX).2
    exact mem_filter.mpr ⟨hs.2.2.1,hs.2.2.2⟩
  have fiberC (C : Finset ℕ) (hc : C ∈ K) :
      (T.filter (fun X => project X = C)).card = 2^k := by
    obtain ⟨hC,hk⟩ := mem_filter.mp hc
    have eq : T.filter (fun X => project X = C) =
        (univ : Finset (Fin N)).powerset.filter (fun X => X.card=C.card ∧ project X=C) := by
      ext X
      simp only [T,blockSets,mem_filter]
      constructor
      · rintro ⟨⟨hx,_,hsize,_,_⟩,hproj⟩
        exact ⟨hx,hsize.trans hk.symm,hproj⟩
      · rintro ⟨hx,hsize,hproj⟩
        have hsmall (j : Fin N) (hj : j ∈ X) : j.val < 2*m := by
          have hjc : j.val/2 ∈ C := hproj ▸ mem_image_of_mem _ hj
          have hlt := mem_range.mp (support C hC hjc)
          omega
        exact ⟨⟨hx,hsmall,hsize.trans hk,hproj.symm ▸ hC,by rwa [hproj]⟩,hproj⟩
    rw [eq,fixed_count fit C (support _ hC),hk]
  change T.card = 2^k*K.card
  rw [card_eq_sum_card_fiberwise (f := project) hmaps]
  calc
    _ = ∑ _C ∈ K, 2^k := sum_congr rfl fiberC
    _ = _ := by simp [Nat.mul_comm]
end ScoutCount706

namespace Scout706
open Repair706 Finset
variable {m h : ℕ}
open scoped BigOperators

def spanEmb (b : Fin 4) (start len : ℕ) (fit : start + len ≤ S m h) : Fin len ↪ V m h where
  toFun i := (b, ⟨start + i.val, by have := i.isLt; omega⟩)
  inj' := by
    intro i j he
    apply Fin.ext
    have hh := congrArg (fun z : V m h => z.2.val) he
    change start + i.val = start + j.val at hh
    omega

def span (b : Fin 4) (start len : ℕ) (fit : start + len ≤ S m h) : Finset (V m h) :=
  univ.map (spanEmb b start len fit)

lemma mem_span {b : Fin 4} {start len : ℕ} {fit : start + len ≤ S m h} {v : V m h} :
    v ∈ span b start len fit ↔ v.1 = b ∧ start ≤ v.2.val ∧ v.2.val < start+len := by
  constructor
  · intro hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    change b = b ∧ start ≤ start+i.val ∧ start+i.val < start+len
    have := i.isLt
    omega
  · rintro ⟨hb, hl, hr⟩
    refine mem_map.mpr ⟨⟨v.2.val-start, by omega⟩, mem_univ _, ?_⟩
    apply Prod.ext hb.symm
    apply Fin.ext
    change start+(v.2.val-start)=v.2.val
    omega

@[simp] lemma card_span (b : Fin 4) (st len : ℕ) (fit : st+len ≤ S m h) :
    (span b st len fit).card = len := by simp [span]

def whole (b : Fin 4) : Finset (V m h) := span b 0 (S m h) (by omega)

@[simp] lemma mem_whole {b : Fin 4} {v : V m h} :
    v ∈ whole b ↔ v.1 = b := by
  simp [whole, mem_span, v.2.isLt]

lemma surviving_fiber (X : Finset (V m h)) (b : Fin 4) :
    fiber (kept X) b = whole b \ fiber X b := by
  classical
  ext v
  simp only [fiber, kept, mem_filter, mem_sdiff, mem_univ, true_and, mem_whole]
  tauto

lemma card_surv_fiber (X : Finset (V m h)) (b : Fin 4) (k : ℕ)
    (hk : (fiber X b).card = k) :
    (fiber (kept X) b).card = S m h-k := by
  rw [surviving_fiber, card_sdiff_of_subset, hk, whole, card_span]
  intro v hv
  exact mem_whole.mpr ((mem_filter.mp hv).2)

lemma card_surv (X : Finset (V m h)) (k : ℕ)
    (hk : ∀ b, (fiber X b).card = k) : (kept X).card = 4*(S m h-k) := by
  classical
  rw [card_eq_sum_card_fiberwise (t := (univ : Finset (Fin 4))) (f := Prod.fst) (fun _ _ => mem_univ _)]
  change (∑ b : Fin 4, (fiber (kept X) b).card) = _
  simp [card_surv_fiber X _ k (hk _)]

lemma bound_by_non_edges {R I O M : Finset (V m h)} (hi : I ⊆ R) (hm : M ⊆ R)
    (hd : Disjoint I M) (ho : O.card ≤ M.card) : I.card + O.card ≤ R.card := by
  have hsub : I ∪ M ⊆ R := union_subset hi hm
  have hl := card_le_card hsub
  rw [card_union_of_disjoint hd] at hl
  omega

lemma pad_le_S : pad m h ≤ S m h := by unfold S; omega
lemma early_lt_pad {v : V m h} (hv : v.2.val < 2*m) : v.2.val < pad m h := by
  unfold pad st L
  omega
lemma pad_room : pad m h + 4*pad m h ≤ S m h := by unfold S; omega

lemma tag_lt {v : V m h} (hv : test v) : tag v < 4 := by
  obtain ⟨hl, hp, _⟩ := hv
  have hp' : v.2.val - st m < 4*(h*L m) := by
    unfold pad at hp
    rw [← Nat.mul_assoc]
    omega
  exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hp'

lemma idx_lt {v : V m h} (hv : test v) : idx v < h := by
  have hv' := hv.2.1
  have hv'' := hv.1
  have hh : 0 < h := by
    by_contra hf
    have he : h = 0 := by omega
    simp [he,pad] at hv'
    omega
  exact Nat.mod_lt _ hh

def doubledEmb (b : Fin 4) (C : Finset ℕ) (hc : C ⊆ range m) :
    ({j // j ∈ C} × Fin 2) ↪ V m h where
  toFun j := (b, ⟨2*j.1.val+j.2.val, by
    have hx := mem_range.mp (hc j.1.property)
    have hy := j.2.isLt
    have hp : 2*m ≤ pad m h := by unfold pad st L; omega
    have hs := pad_le_S (m:=m) (h:=h)
    omega⟩)
  inj' := by
    intro a b hab
    have hh := congrArg (fun z : V m h => z.2.val) hab
    change 2*a.1.val+a.2.val=2*b.1.val+b.2.val at hh
    have ha := a.2.isLt
    have hb := b.2.isLt
    exact Prod.ext (Subtype.ext (by omega)) (Fin.ext (by omega))

def doubled (b : Fin 4) (C : Finset ℕ) (hc : C ⊆ range m) : Finset (V m h) :=
  (C.attach ×ˢ (univ : Finset (Fin 2))).map (doubledEmb b C hc)

@[simp] lemma card_doubled (b : Fin 4) (C : Finset ℕ) (hc : C ⊆ range m) :
    (doubled (h:=h) b C hc).card = 2*C.card := by simp [doubled, Nat.mul_comm]

lemma mem_doubled {b : Fin 4} {C : Finset ℕ} (hc : C ⊆ range m) {v : V m h} :
    v ∈ doubled b C hc ↔ v.1 = b ∧ v.2.val/2 ∈ C := by
  constructor
  · intro hv
    obtain ⟨⟨j,i⟩,_,rfl⟩ := mem_map.mp hv
    change b = b ∧ (2*j.val+i.val)/2 ∈ C
    have hp : (2*j.val+i.val)/2 = j.val := by have := i.isLt; omega
    exact ⟨rfl,by simpa only [hp] using j.property⟩
  · rintro ⟨hb,hv⟩
    refine mem_map.mpr ⟨(⟨v.2.val/2,hv⟩,⟨v.2.val % 2, Nat.mod_lt _ (by decide)⟩), ?_, ?_⟩
    · simp
    · apply Prod.ext hb.symm
      apply Fin.ext
      change 2*(v.2.val/2)+v.2.val % 2=v.2.val
      omega


lemma cross_diff {A : ℕ → Finset ℕ} {u v : V m h} (hc : cross A u v) : u.1 ≠ v.1 := by
  intro h
  exact hc.1.2.2 (hc.2.2.1.trans (congrArg Fin.val h.symm))

lemma edge_not_self {A : ℕ → Finset ℕ} (v : V m h) : ¬ edge A v v := by
  rintro (⟨_, hh, _⟩ | hc | hc)
  · exact hh rfl
  · exact cross_diff hc rfl
  · exact cross_diff hc rfl

lemma blocked {A : ℕ → Finset ℕ} {u v : V m h} (hb : u.1 = v.1)
    (ho : skipEdge A u v) : ¬ edge A u v := by
  rintro (⟨_, _, no, _⟩ | hc | hc)
  · exact no ho
  · exact cross_diff hc hb
  · exact cross_diff hc hb.symm

lemma cross_of_other {A : ℕ → Finset ℕ} {u v : V m h} (hb : u.1 ≠ v.1)
    (he : edge A u v) : cross A u v ∨ cross A v u := by
  rcases he with ⟨h, _⟩ | hc | hc
  · exact (hb (Fin.ext h)).elim
  · exact Or.inl hc
  · exact Or.inr hc

lemma not_test_early {v : V m h} (hv : v.2.val < 2*m) : ¬ test v := by
  intro ht
  have hh := ht.1
  unfold st L at hh
  omega

theorem allFalse_good (A : ℕ → Finset ℕ)
    (ha : ∀ i < h, (A i).Nonempty ∧ A i ⊆ range m)
    (X : Finset (V m h)) (k : ℕ)
    (hk : ∀ b, (fiber X b).card = k)
    (hearly : ∀ v ∈ X, v.2.val < 2*m)
    (hhit : ∀ (b : Fin 4) i, i < h → ∃ j ∈ covered X b, j ∈ A i) :
    good A X (fun _ => false) := by
  classical
  unfold good
  intro v hv
  have hf : ((univ \ X).filter (fun j => decide (edge A v j) ≠ decide (false ≠ false))) =
      (kept X).filter (edge A v) := by
    ext j
    simp [kept]
  rw [hf]
  change 4 * ((kept X).filter (edge A v)).card ≤ (kept X).card
  change v ∈ kept X at hv
  rw [card_surv X k hk]
  apply Nat.mul_le_mul_left
  let K := kept X
  let R := fiber K v.1
  let N := K.filter (edge A v)
  let I := N.filter (fun w => w.1 = v.1)
  let O := N.filter (fun w => ¬ w.1 = v.1)
  change N.card ≤ S m h-k
  have hR : R.card = S m h-k := card_surv_fiber X _ k (hk _)
  have hsplit : I.card + O.card = N.card := card_filter_add_card_filter_not _
  have hi : I ⊆ R := by
    intro w hw
    have hin := mem_filter.mp hw
    exact mem_filter.mpr ⟨(mem_filter.mp hin.1).1,hin.2⟩
  have other (w : V m h) (ho : w ∈ O) : cross A v w ∨ cross A w v := by
    have hm := mem_filter.mp ho
    exact cross_of_other (Ne.symm hm.2) (mem_filter.mp hm.1).2
  have stay (w : V m h) (hwb : w.1 = v.1) (hp : pad m h ≤ w.2.val) : w ∈ R := by
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩, hwb⟩
    intro hw
    have he := early_lt_pad (hearly w hw)
    omega
  rw [← hR,← hsplit]
  by_cases he : v.2.val < 2*m
  · let M := span v.1 (pad m h) (4*pad m h) (pad_room (m:=m) (h:=h))
    let All := (univ : Finset (Fin 4)).biUnion
      (fun b => span b 0 (pad m h) (by simpa only [Nat.zero_add] using (pad_le_S (m:=m) (h:=h))))
    have cout : O.card ≤ M.card := by
      rw [card_span]
      have hs : O ⊆ All := by
        intro w hw
        have hc : cross A w v := (other w hw).resolve_left (fun e => not_test_early he e.1)
        exact mem_biUnion.mpr ⟨w.1,mem_univ _,mem_span.mpr ⟨rfl,Nat.zero_le _,by simpa using hc.1.2.1⟩⟩
      have hle := card_le_card hs
      have hAll : All.card ≤ 4*pad m h := by
        unfold All
        exact card_biUnion_le.trans (by simp)
      exact hle.trans hAll
    apply bound_by_non_edges hi _ _ cout
    · intro w hw
      have hm := mem_span.mp hw
      exact stay w hm.1 hm.2.1
    · rw [disjoint_left]
      intro w hwi hwm
      have hm := mem_span.mp hwm
      exact blocked hm.1.symm ⟨hm.2.1,Or.inl he⟩ (mem_filter.mp (mem_filter.mp hwi).1).2
  · by_cases ht : test v
    · let b : Fin 4 := ⟨tag v, tag_lt ht⟩
      let C := A (idx v)
      have hc : C ⊆ range m := (ha _ (idx_lt ht)).2
      have hn : 0 < C.card := card_pos.mpr (ha _ (idx_lt ht)).1
      have hcm : C.card ≤ m := (card_le_card hc).trans (by simp)
      let r := 2*C.card-2
      have rlim : r ≤ 2*m := by dsimp [r]; omega
      let P := span (m:=m) (h:=h) v.1 (pad m h) r (by
        have hr : 2*m ≤ pad m h := by unfold pad st L; omega
        have hf := pad_room (m:=m) (h:=h)
        omega)
      let M := insert v P
      have hvP : v ∉ P := fun hvp => (Nat.not_le_of_gt ht.2.1) (mem_span.mp hvp).2.1
      have cout : O.card ≤ M.card := by
        let D := doubled (h:=h) b C hc
        have hs : O ⊆ D \ X := by
          intro w hw
          have hw0 := (mem_filter.mp (mem_filter.mp hw).1).1
          have hcw : cross A v w := (other w hw).resolve_right (fun e => he e.2.1)
          exact mem_sdiff.mpr ⟨mem_doubled hc |>.mpr ⟨Fin.ext hcw.2.2.1.symm,hcw.2.2.2⟩,
            (mem_sdiff.mp hw0).2⟩
        obtain ⟨j,hj,hAj⟩ := hhit b (idx v) (idx_lt ht)
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
        have hwR := mem_filter.mp (mem_filter.mp hw).1
        have hwD : w ∈ D := (mem_doubled hc).mpr ⟨hwR.2,hAj⟩
        have hx : D \ X ⊆ D.erase w := by
          intro z hz
          have hh := mem_sdiff.mp hz
          apply mem_erase.mpr
          exact ⟨fun e => hh.2 (e.symm ▸ hwR.1),hh.1⟩
        have less := card_le_card (hs.trans hx)
        rw [card_erase_of_mem hwD,card_doubled] at less
        change O.card ≤ (insert v P).card
        rw [card_insert_of_notMem hvP,card_span]
        dsimp [r]
        omega
      apply bound_by_non_edges hi _ _ cout
      · intro w hw
        rcases mem_insert.mp hw with rfl|hp
        · exact mem_filter.mpr ⟨hv,rfl⟩
        · have hm := mem_span.mp hp
          exact stay w hm.1 hm.2.1
      · rw [disjoint_left]
        intro w hwi hwm
        have hed := (mem_filter.mp (mem_filter.mp hwi).1).2
        rcases mem_insert.mp hwm with rfl|hp
        · exact edge_not_self _ hed
        · have hm := mem_span.mp hp
          have hmod : w.2.val-pad m h < r := by omega
          exact blocked hm.1.symm ⟨hm.2.1,Or.inr ⟨ht,hmod⟩⟩ hed
    · have hz : O = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        rcases other w hw with hc|hc
        · exact ht hc.1
        · exact he hc.2.1
      rw [hz,card_empty, Nat.add_zero]
      exact card_le_card hi
end Scout706

namespace Repair706
open Finset
variable {m h : ℕ}
open scoped Classical
set_option maxHeartbeats 2400000 in
theorem finish706 (A : ℕ → Finset ℕ) (ha : ∀ i<h,(A i).Nonempty ∧ A i ⊆ range m) {k : ℕ}
    (existsK : ∃ C ∈ Covers m h A,C.card=k) (km : ∀ C∈Covers m h A,k ≤ C.card) :
    (∀ X : Finset (V m h), (∃ f, good A X f) → 4*k ≤ X.card) ∧
    ((univ : Finset (V m h)).powerset.filter (fun (X : Finset (V m h)) => X.card=4*k ∧ ∃ f, good A X f)).card =
     (2^k * ((Covers m h A).filter (fun C => C.card = k)).card)^4 := by
  classical
  have supp (C) (hc : C ∈ Covers m h A) : C ⊆ range m := mem_powerset.mp (mem_filter.mp hc).1
  obtain ⟨c,hc,cc⟩ := existsK
  have ku : k ≤ m := by simpa [cc] using card_le_card (supp c hc)
  refine ⟨fun X ⟨_,hg⟩ => lower ha hg km ku,?_⟩
  let P := ScoutCount706.blockSets (S m h) m k (Covers m h A)
  let F := Fintype.piFinset (fun _ : Fin 4 => P)
  let Q := (univ : Finset (V m h)).powerset.filter (fun (X : Finset (V m h)) => X.card=4*k ∧ ∃ f,good A X f)
  have inP {Y : Finset (Fin (S m h))} : Y ∈ P ↔
      (∀ v∈Y,v.val < 2*m) ∧ Y.card=k ∧ ScoutCount706.project Y ∈ Covers m h A ∧ (ScoutCount706.project Y).card=k := by
    simp [P,ScoutCount706.blockSets]
  have fw {X : Finset (V m h)} (hq : X ∈ Q) : unpack X ∈ F := by
    obtain ⟨_,sz,_,hg⟩ := mem_filter.mp hq
    obtain ⟨hb,early,cv⟩ := shape ha (by omega) hg km sz
    apply Fintype.mem_piFinset.mpr
    intro b
    rw [inP]
    refine ⟨fun v hv => early (b,v) (mem_unpack.mp hv),(unpack_card X b).trans (hb b),?_⟩
    have pr : ScoutCount706.project (unpack X b) = covered X b := unpack_proj early b
    rw [pr]
    exact cv b
  have bw {z : Fin 4 → Finset (Fin (S m h))} (hz : z ∈ F) : pack z ∈ Q := by
    have hZ b := inP.mp (Fintype.mem_piFinset.mp hz b)
    have hb b : (fiber (pack z) b).card = k := by rw [←unpack_card,unpack_pack]; exact (hZ b).2.1
    have sz : (pack z).card = 4*k := by rw [←fiber_sum]; simp [hb,Nat.mul_comm]
    have early (v) (hv : v ∈ pack z) : v.2.val < 2*m := (hZ v.1).1 _ (mem_pack.mp hv)
    have hits (b : Fin 4) (i : ℕ) (hi : i<h) : ∃ j ∈ covered (pack z) b, j ∈ A i := by
      have pr := unpack_proj early b
      rw [unpack_pack] at pr
      rw [←pr]
      have hc : ScoutCount706.project (z b) ∈ Covers m h A := (hZ b).2.2.1
      exact (mem_filter.mp (show ScoutCount706.project (z b) ∈ (range m).powerset.filter (fun C => ∀ i<h, ∃ j∈C,j∈A i) from hc)).2 i hi
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),sz,(fun _ => false),Scout706.allFalse_good A ha _ k hb early hits⟩
  have img : F.image pack = Q := by
    ext X
    constructor
    · intro t; obtain ⟨z,hz,rfl⟩ := mem_image.mp t; exact bw hz
    · intro hq; exact mem_image.mpr ⟨unpack X,fw hq,pack_unpack X⟩
  have inj : Function.Injective (pack (m:=m) (h:=h)) := by
    intro x y he; simpa using congrArg (unpack (m:=m) (h:=h)) he
  have fit : 2*m ≤ S m h := by have := (pad_bounds (m:=m) (h:=h)).2.1; omega
  change Q.card = _
  rw [←img,card_image_of_injective _ inj]
  have pc : P.card = _ := ScoutCount706.one_block fit k (Covers m h A) supp
  simp [F,Fintype.card_piFinset,pc]
end Repair706

namespace Repair706
variable {α : Type}
theorem sameDiff (d e : DecidableEq α) (a b : Finset α) :
    (letI := d; a \ b) = (letI := e; a \ b) := by rw [Subsingleton.elim d e]
theorem sameFilter {s t : Finset α} {p q : α → Prop} {d : DecidablePred p} {e : DecidablePred q}
    (h : s=t) (f : ∀ i, p i ↔ q i) : @Finset.filter _ p d s = @Finset.filter _ q e t := by
  subst t
  have pq : p = q := funext fun i => propext (f i)
  subst q; rw [Subsingleton.elim d e]
theorem sameVote {p q r z : Prop} {d : Decidable p} {e : Decidable q} {u : Decidable r} {v : Decidable z}
    (h : p ↔ r) (h' : q ↔ z) : (@decide p d ≠ @decide q e) ↔ (@decide r u ≠ @decide z v) := by
  obtain rfl := propext h; obtain rfl := propext h'
  rw [Subsingleton.elim d u,Subsingleton.elim e v]
theorem diffMember {j : α} {a b : Finset α} {d e : DecidableEq α}
    (hm : j ∈ (letI := d; a \ b)) : j ∈ (letI := e; a \ b) := by
  rw [←sameDiff d e]; exact hm
end Repair706

open Repair706
open Finset
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
theorem exact_statement : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m h : ℕ, ∀ A : ℕ → Finset ℕ,
  (∀ i < h, (A i).Nonempty ∧ A i ⊆ Finset.range m) →
  let L := 4*m+1
  let st := 2*m+L
  let pad := st+4*h*L
  let S := 200*(pad+1)
  let T := Fin 4 × Fin S
  let V : Finset T := Finset.univ
  let pos := fun (v : T) => v.2.val
  let block := fun (v : T) => v.1.val
  let tag := fun (v : T) => (pos v-st)/(h*L)
  let idx := fun (v : T) => ((pos v-st)/L)%h
  let test := fun (u : T) => st ≤ pos u ∧ pos u < pad ∧ tag u ≠ block u
  let omittedEdge := fun (u v : T) => pad ≤ pos v ∧
    (pos u < 2*m ∨ (test u ∧ pos v-pad < 2*(A (idx u)).card-2))
  let cross := fun (u v : T) => test u ∧ pos v < 2*m ∧
    tag u = block v ∧ pos v / 2 ∈ A (idx u)
  let edge := fun (u v : T) =>
    (block u = block v ∧ u ≠ v ∧ ¬ omittedEdge u v ∧ ¬ omittedEdge v u) ∨ cross u v ∨ cross v u
  let good := fun (X : Finset T) (f : T → Bool) =>
    ∀ v ∈ V \ X, 4*((V \ X).filter (fun j => decide (edge v j) ≠ decide (f v ≠ f j))).card
      ≤ (V \ X).card
  let covers := (Finset.range m).powerset.filter (fun C => ∀ i < h, ∃ j ∈ C, j ∈ A i)
  (∀ X : Finset T, X.card ≤ 4*m → ∀ f, good X f →
    ∃ b : Bool, ∀ v ∈ V \ X, f v = b) ∧
  ∀ k : ℕ, (∃ C ∈ covers, C.card = k) → (∀ C ∈ covers, k ≤ C.card) →
    (∀ X : Finset T, (∃ f, good X f) → 4*k ≤ X.card) ∧
    (V.powerset.filter (fun X => X.card = 4*k ∧ ∃ f, good X f)).card =
      (2^k * (covers.filter (fun C => C.card = k)).card)^4) := by
  intro m h A ha numL numSt numP numS typ vertices pos block tg ix tst omit0 cross0 ed gd cv
  have gdEq (X : Finset (Repair706.V m h)) (f : Repair706.V m h → Bool) : gd X f ↔ good A X f := by
    dsimp only [gd,good]
    apply forall_congr'; intro v
    apply imp_congr
    · apply Iff.of_eq; apply congrArg (fun s : Finset typ => v ∈ s); apply sameDiff
    · apply Iff.of_eq
      apply congrArg₂ (fun a b : ℕ => 4*a ≤ b)
      · apply congrArg Finset.card; apply sameFilter
        · apply sameDiff
        · intro j; apply sameVote <;> rfl
      · apply congrArg Finset.card; apply sameDiff
  have cvEq : cv = Covers m h A := by apply sameFilter <;> intros <;> rfl
  have gfun : gd = good A := by funext X f; exact propext (gdEq X f)
  rw [gfun,cvEq]
  constructor
  · intro X hx f hf
    obtain ⟨b,hb⟩ := all_constant hx hf
    refine ⟨b,fun j hj => hb j ?_⟩
    exact diffMember hj
  · intro k hk hm
    obtain ⟨low,count⟩ := finish706 A ha hk hm
    refine ⟨low,?_⟩
    convert count using 1
    · apply congrArg Finset.card; apply sameFilter <;> intros <;> rfl
    · congr! 
end PEqualNP.Outside.L_pcx_706_aux
theorem PEqualNP.Outside.L_pcx_706 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m h : ℕ, ∀ A : ℕ → Finset ℕ,
  (∀ i < h, (A i).Nonempty ∧ A i ⊆ Finset.range m) →
  let L := 4*m+1
  let st := 2*m+L
  let pad := st+4*h*L
  let S := 200*(pad+1)
  let T := Fin 4 × Fin S
  let V : Finset T := Finset.univ
  let pos := fun (v : T) => v.2.val
  let block := fun (v : T) => v.1.val
  let tag := fun (v : T) => (pos v-st)/(h*L)
  let idx := fun (v : T) => ((pos v-st)/L)%h
  let test := fun (u : T) => st ≤ pos u ∧ pos u < pad ∧ tag u ≠ block u
  let omittedEdge := fun (u v : T) => pad ≤ pos v ∧
    (pos u < 2*m ∨ (test u ∧ pos v-pad < 2*(A (idx u)).card-2))
  let cross := fun (u v : T) => test u ∧ pos v < 2*m ∧
    tag u = block v ∧ pos v / 2 ∈ A (idx u)
  let edge := fun (u v : T) =>
    (block u = block v ∧ u ≠ v ∧ ¬ omittedEdge u v ∧ ¬ omittedEdge v u) ∨ cross u v ∨ cross v u
  let good := fun (X : Finset T) (f : T → Bool) =>
    ∀ v ∈ V \ X, 4*((V \ X).filter (fun j => decide (edge v j) ≠ decide (f v ≠ f j))).card
      ≤ (V \ X).card
  let covers := (Finset.range m).powerset.filter (fun C => ∀ i < h, ∃ j ∈ C, j ∈ A i)
  (∀ X : Finset T, X.card ≤ 4*m → ∀ f, good X f →
    ∃ b : Bool, ∀ v ∈ V \ X, f v = b) ∧
  ∀ k : ℕ, (∃ C ∈ covers, C.card = k) → (∀ C ∈ covers, k ≤ C.card) →
    (∀ X : Finset T, (∃ f, good X f) → 4*k ≤ X.card) ∧
    (V.powerset.filter (fun X => X.card = 4*k ∧ ∃ f, good X f)).card =
      (2^k * (covers.filter (fun C => C.card = k)).card)^4) := PEqualNP.Outside.L_pcx_706_aux.exact_statement
