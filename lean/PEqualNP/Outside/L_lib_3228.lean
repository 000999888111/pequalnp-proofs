import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3228_aux
abbrev I := Fin 6
abbrev C := Fin 3
abbrev P := Equiv.Perm C
abbrev Board := C → C → Bool
def codeCell : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 0
  | 4 => 2
  | 5 => 1
  | 6 => 1
  | 7 => 0
  | 8 => 2
  | 9 => 1
  | 10 => 2
  | 11 => 0
  | 12 => 2
  | 13 => 0
  | 14 => 1
  | 15 => 2
  | 16 => 1
  | 17 => 0
  | _ => 0

def overlap : ℕ → ℕ
  | 0 => 273
  | 1 => 161
  | 2 => 266
  | 3 => 140
  | 4 => 98
  | 5 => 84
  | 6 => 161
  | 7 => 273
  | 8 => 98
  | 9 => 84
  | 10 => 266
  | 11 => 140
  | 12 => 266
  | 13 => 140
  | 14 => 273
  | 15 => 161
  | 16 => 84
  | 17 => 98
  | 18 => 98
  | 19 => 84
  | 20 => 161
  | 21 => 273
  | 22 => 140
  | 23 => 266
  | 24 => 140
  | 25 => 266
  | 26 => 84
  | 27 => 98
  | 28 => 273
  | 29 => 161
  | 30 => 84
  | 31 => 98
  | 32 => 140
  | 33 => 266
  | 34 => 161
  | 35 => 273
  | _ => 0

def masks : ℕ → I → ℕ
  | 0 => ![238, 0, 238, 0, 0, 7]
  | 1 => ![238, 0, 238, 0, 0, 38]
  | 2 => ![238, 0, 238, 0, 0, 22]
  | 3 => ![238, 0, 238, 0, 0, 6]
  | 4 => ![238, 0, 238, 0, 0, 37]
  | 5 => ![238, 0, 238, 0, 0, 36]
  | 6 => ![238, 0, 238, 0, 0, 84]
  | 7 => ![238, 0, 238, 0, 0, 68]
  | 8 => ![238, 0, 238, 0, 0, 19]
  | 9 => ![238, 0, 238, 0, 0, 98]
  | 10 => ![238, 0, 238, 0, 0, 18]
  | 11 => ![238, 0, 238, 0, 0, 66]
  | 12 => ![238, 0, 238, 0, 0, 48]
  | 13 => ![238, 0, 238, 0, 0, 96]
  | 14 => ![238, 0, 238, 0, 0, 80]
  | 15 => ![238, 0, 238, 0, 0, 64]
  | 16 => ![238, 0, 238, 0, 0, 13]
  | 17 => ![238, 0, 238, 0, 0, 140]
  | 18 => ![238, 0, 238, 0, 0, 24]
  | 19 => ![238, 0, 238, 0, 0, 12]
  | 20 => ![238, 0, 238, 0, 0, 5]
  | 21 => ![238, 0, 238, 0, 0, 132]
  | 22 => ![238, 0, 238, 0, 0, 20]
  | 23 => ![238, 0, 238, 0, 0, 4]
  | 24 => ![238, 0, 238, 0, 0, 273]
  | 25 => ![98, 98, 140, 140, 64, 0]
  | 26 => ![238, 0, 238, 0, 0, 272]
  | 27 => ![98, 136, 132, 273, 2, 0]
  | 28 => ![238, 0, 238, 0, 0, 17]
  | 29 => ![98, 272, 132, 98, 2, 0]
  | 30 => ![238, 0, 238, 0, 0, 16]
  | 31 => ![98, 272, 132, 98, 64, 0]
  | 32 => ![238, 0, 238, 0, 0, 11]
  | 33 => ![238, 0, 238, 0, 0, 40]
  | 34 => ![238, 0, 238, 0, 0, 266]
  | 35 => ![238, 0, 238, 0, 0, 10]
  | 36 => ![238, 0, 238, 0, 0, 161]
  | 37 => ![238, 0, 238, 0, 0, 160]
  | 38 => ![98, 84, 140, 266, 64, 0]
  | 39 => ![98, 264, 132, 161, 2, 0]
  | 40 => ![238, 0, 238, 0, 0, 3]
  | 41 => ![238, 0, 238, 0, 0, 34]
  | 42 => ![238, 0, 238, 0, 0, 258]
  | 43 => ![238, 0, 238, 0, 0, 2]
  | 44 => ![238, 0, 238, 0, 0, 33]
  | 45 => ![238, 0, 238, 0, 0, 32]
  | 46 => ![98, 160, 132, 84, 2, 0]
  | 47 => ![98, 160, 132, 84, 64, 0]
  | 48 => ![238, 0, 238, 0, 0, 9]
  | 49 => ![238, 0, 238, 0, 0, 136]
  | 50 => ![238, 0, 238, 0, 0, 264]
  | 51 => ![238, 0, 238, 0, 0, 8]
  | 52 => ![238, 0, 238, 0, 0, 129]
  | 53 => ![238, 0, 238, 0, 0, 128]
  | 54 => ![98, 80, 132, 266, 2, 0]
  | 55 => ![98, 264, 132, 161, 64, 0]
  | 56 => ![238, 0, 238, 0, 0, 257]
  | 57 => ![98, 96, 132, 140, 2, 0]
  | 58 => ![238, 0, 238, 0, 0, 256]
  | 59 => ![98, 136, 132, 273, 64, 0]
  | 60 => ![238, 0, 238, 0, 0, 1]
  | 61 => ![98, 96, 132, 140, 64, 0]
  | 62 => ![98, 80, 132, 266, 64, 0]
  | 63 => ![238, 0, 238, 0, 0, 0]
  | _ => fun _ => 0
end PEqualNP.Outside.L_lib_3228_aux

namespace PEqualNP.Outside.L_lib_3228_aux
open Finset
theorem cell_bound : ∀ j : I,∀ i : C,codeCell (3*j.val+i.val) < 3 := by decide +kernel
def cell (j : I) (i : C) : C := ⟨codeCell (3*j.val+i.val),cell_bound j i⟩
theorem cell_inj : ∀ j : I, Function.Injective (cell j) := by unfold Function.Injective;decide +kernel
noncomputable def perm (j : I) : P := Equiv.ofBijective (cell j) (cell_inj j).bijective_of_finite
theorem list_inj : Function.Injective perm := by
  have h : ∀ a b : I,(∀ i : C,cell a i=cell b i) → a=b := by decide +kernel
  intro a b eq
  exact h a b (fun i => congrArg (fun e : P => e i) eq)
noncomputable def enum : I ≃ P := Equiv.ofBijective perm ((Fintype.bijective_iff_injective_and_card _).mpr ⟨list_inj,by simp [Fintype.card_perm,Nat.factorial]⟩)
theorem first : enum 0=Equiv.refl C := by apply Equiv.ext;exact (by decide +kernel : ∀ i : C,cell 0 i=i)
def ov (x y : I) := overlap (6*x.val+y.val)
theorem bit_ov : ∀ x y : I,∀ i j : C,(ov x y).testBit (3*i.val+j.val)=decide (cell x i=cell y j) := by decide +kernel
theorem ov_bound : ∀ x y : I,ov x y < 512 := by decide +kernel
def board (m : ℕ) (i j : C) := m.testBit (3*i.val+j.val)
def link (B : Board) (x y : P) := ∀ i j,B i j=true → x i≠y j
def valid (B : I → Board) (x y u v : P) := link (B 0) x u ∧ link (B 1) u y ∧ link (B 2) x v ∧
  link (B 3) v y ∧ link (B 4) u v ∧ link (B 5) x y
theorem bit_link (m : ℕ) (x y : I) : link (board m) (enum x) (enum y) ↔ m &&& ov x y=0 := by
  constructor
  · intro keep
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_land]
    by_cases low : k < 9
    · let i : C := ⟨k/3,by omega⟩
      let j : C := ⟨k%3,by omega⟩
      have pos : 3*i.val+j.val=k := by dsimp [i,j];omega
      rw [←pos,bit_ov]
      cases b : m.testBit (3*i.val+j.val) with
      | false => simp
      | true =>
        have ne : cell x i≠cell y j := keep i j b
        simp [ne]
    · have hi := Nat.testBit_eq_false_of_lt ((ov_bound x y).trans_le (show 2^9 ≤ 2^k from Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hi]
  · intro zero i j mask eq
    have test := congrArg (fun m : ℕ => m.testBit (3*i.val+j.val)) zero
    have row : cell x i=cell y j := eq
    change m.testBit (3*i.val+j.val)=true at mask
    simp [Nat.testBit_land,mask,bit_ov,row] at test
def ok (s : Fin 64) (j u v : I) : Bool :=
  (masks s 0 &&& ov 0 u == 0) && (masks s 1 &&& ov u j == 0) &&
  (masks s 2 &&& ov 0 v == 0) && (masks s 3 &&& ov v j == 0) &&
  (masks s 4 &&& ov u v == 0) && (masks s 5 &&& ov 0 j == 0)
theorem valid_ok (s : Fin 64) (j u v : I) :
    valid (fun k => board (masks s k)) (enum 0) (enum j) (enum u) (enum v) ↔ ok s j u v=true := by
  simp only [valid,bit_link,ok,Bool.and_eq_true,beq_iff_eq];tauto
end PEqualNP.Outside.L_lib_3228_aux

namespace PEqualNP.Outside.L_lib_3228_aux
open Finset
def accepts (s : Fin 64) (j : I) := s.val.testBit j.val
def pairs (s : Fin 64) (j : I) : Finset (I × I) := univ.filter (fun p => ok s j p.1 p.2=true)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem certificate : ∀ (s : Fin 64) (j : I),(pairs s j).card = if accepts s j then 1 else 0 := by decide +kernel
set_option maxHeartbeats 0 in
theorem single_cross : ∀ s : Fin 64,(univ.filter (fun e : C × C => board (masks s 4) e.1 e.2=true)).card ≤ 1 := by decide +kernel
end PEqualNP.Outside.L_lib_3228_aux

namespace PEqualNP.Outside.L_lib_3228_aux
open Finset
open scoped Classical
theorem mask_inj : Function.Injective accepts := by
  have h : ∀ a b : Fin 64,(∀ j : I, accepts a j=accepts b j) → a=b := by decide +kernel
  exact fun _ _ eq => h _ _ (congrFun eq)
noncomputable def flags : Fin 64 ≃ (I → Bool) := Equiv.ofBijective accepts
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨mask_inj,by simp⟩)
noncomputable def idx (S : Finset P) : Fin 64 := flags.symm (fun j => decide ((enum j).symm∈S))
theorem idx_test (S : Finset P) (j : I) : accepts (idx S) j=true ↔ (enum j).symm∈S := by
  have eq := congrFun (flags.apply_symm_apply (fun k => decide ((enum k).symm∈S))) j
  change accepts (idx S) j=decide ((enum j).symm∈S) at eq
  simp [eq]
noncomputable def design (S : Finset P) (i : I) := board (masks (idx S) i)
def relabel (e : P) : P ≃ P where
  toFun x := x.trans e
  invFun x := x.trans e.symm
  left_inv x := Equiv.ext (fun i => e.symm_apply_apply _)
  right_inv x := Equiv.ext (fun i => e.apply_symm_apply _)
theorem link_relabel (B : Board) (x y e : P) : link B (x.trans e) (y.trans e) ↔ link B x y :=
  ⟨fun h i j edge same => h i j edge (congrArg e same),fun h i j edge same => h i j edge (e.injective same)⟩
theorem valid_relabel (B : I → Board) (x y u v e : P) :
    valid B (x.trans e) (y.trans e) (u.trans e) (v.trans e) ↔ valid B x y u v := by simp only [valid,link_relabel]
noncomputable def choices (S : Finset P) (x y : P) : Finset (P × P) := univ.filter fun d => valid (design S) x y d.1 d.2
theorem choices_card (S : Finset P) (x y : P) :
    (choices S x y).card=if x.trans y.symm ∈S then 1 else 0 := by
  classical
  let E := enum.trans (relabel x)
  obtain ⟨j,rfl⟩ := E.surjective y
  have back : x.trans (E j).symm=(enum j).symm := by
    apply Equiv.ext
    intro k
    change (enum j).symm (x.symm (x k))=(enum j).symm k
    rw [x.symm_apply_apply]
  let D := Equiv.prodCongr E E
  have eq : choices S x (E j)=(pairs (idx S) j).map D.toEmbedding := by
    ext d
    obtain ⟨⟨u,v⟩,rfl⟩ := D.surjective d
    simp only [Equiv.toEmbedding_apply,Finset.mem_map_equiv,Equiv.symm_apply_apply,choices,pairs,mem_filter,mem_univ,true_and]
    change valid (design S) x ((enum j).trans x) ((enum u).trans x) ((enum v).trans x) ↔ ok (idx S) j u v=true
    have eq0 : (enum 0).trans x=x := by rw [first];rfl
    have result := (valid_relabel (design S) (enum 0) (enum j) (enum u) (enum v) x).trans (valid_ok (idx S) j u v)
    rwa [eq0] at result
  rw [eq,card_map,certificate,back]
  have hi := idx_test S j
  by_cases h : (enum j).symm∈S
  · simp [h,hi.mpr h]
  · have no : accepts (idx S) j=false := Bool.eq_false_iff.mpr (fun ht => h (hi.mp ht))
    simp [h,no]
theorem global {n m : ℕ} (s t : Fin m → Fin n) (S : Fin m → Finset P) (c : Fin n → P) :
    (univ.filter (fun d : Fin m → P × P => ∀ i,valid (design (S i)) (c (s i)) (c (t i)) (d i).1 (d i).2)).card=
    if ∀ i,(c (s i)).trans (c (t i)).symm∈S i then 1 else 0 := by
  classical
  let fiber (i : Fin m) := choices (S i) (c (s i)) (c (t i))
  have eq : univ.filter (fun d : Fin m → P × P => ∀ i,valid (design (S i)) (c (s i)) (c (t i)) (d i).1 (d i).2)=Fintype.piFinset fiber := by
    ext d
    simp [fiber,choices,Fintype.mem_piFinset]
  rw [eq,Fintype.card_piFinset]
  simp only [fiber,choices_card]
  by_cases h : ∀ i,(c (s i)).trans (c (t i)).symm∈S i
  · simp [h]
  · rw [if_neg h]
    obtain ⟨j,bad⟩ := Classical.not_forall.mp h
    exact prod_eq_zero (mem_univ j) (if_neg bad)
end PEqualNP.Outside.L_lib_3228_aux


namespace PEqualNP.Outside.L_lib_3228_aux
theorem equal_filter_card {A : Type} {P Q : A → Prop} {u v : Fintype A}
    {p : DecidablePred P} {q : DecidablePred Q} (same : ∀ a,P a ↔ Q a) :
    (@Finset.filter A P p (@Finset.univ A u)).card=(@Finset.filter A Q q (@Finset.univ A v)).card := by
  have eq : P=Q := funext fun a => propext (same a)
  subst Q
  cases Subsingleton.elim u v
  cases Subsingleton.elim p q
  rfl
end PEqualNP.Outside.L_lib_3228_aux
open PEqualNP.Outside.L_lib_3228_aux
set_option maxHeartbeats 600000 in
theorem PEqualNP.Outside.L_lib_3228 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let P := Equiv.Perm (Fin 3)
let Board := Fin 3 → Fin 3 → Bool
let link := fun (B : Board) (x y : P) =>
  ∀ i j : Fin 3, B i j = true → x i ≠ y j
let valid := fun (B : Fin 6 → Board) (x y u v : P) =>
  link (B 0) x u ∧ link (B 1) u y ∧ link (B 2) x v ∧
  link (B 3) v y ∧ link (B 4) u v ∧ link (B 5) x y
∃ design : Finset P → Fin 6 → Board,
  (∀ S, ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
    (fun e => design S 4 e.1 e.2 = true)).card ≤ 1) ∧
  ∀ (n m : Nat) (s t : Fin m → Fin n) (allowed : Fin m → Finset P)
    (c : Fin n → P),
    ((Finset.univ : Finset (Fin m → P × P)).filter (fun d =>
      ∀ i, valid (design (allowed i)) (c (s i)) (c (t i)) (d i).1 (d i).2)).card =
    if ∀ i, (c (s i)).trans (c (t i)).symm ∈ allowed i then 1 else 0) := by
  classical
  refine ⟨design,?_,?_⟩
  · intro S
    exact (equal_filter_card (fun _ => Iff.rfl)).le.trans (single_cross (idx S))
  · intro n m s t S c
    have g := global s t S c
    by_cases h : ∀ i,(c (s i)).trans (c (t i)).symm∈S i
    · rw [if_pos h] at g ⊢
      exact (equal_filter_card (fun _ => Iff.rfl)).trans g
    · rw [if_neg h] at g ⊢
      exact (equal_filter_card (fun _ => Iff.rfl)).trans g

