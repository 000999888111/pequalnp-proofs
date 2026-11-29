import PEqualNP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
namespace PEqualNP.Outside.L_lib_2546_aux
open Finset
variable {t : Nat} [NeZero t]
def row (a : Fin 8) (j : Fin t) : Fin (8*t) := finProdFinEquiv (a,j)
lemma row_eq (a b : Fin 8) (u v : Fin t) : row a u = row b v ↔ a=b ∧ u=v := by simp [row,Prod.ext_iff]
lemma row_surj (z : Fin (8*t)) : ∃ a j, z = row a j := by
  obtain ⟨⟨a,j⟩,eq⟩ := finProdFinEquiv.surjective z
  exact ⟨a,j,eq.symm⟩
def tag (a : Fin 6) (j : Fin t) := (finProdFinEquiv (a,j)).val
lemma tag_eq (a b : Fin 6) (u v : Fin t) : tag a u = tag b v ↔ a=b ∧ u=v := by
  unfold tag; rw [← Fin.ext_iff]; simp [Prod.ext_iff]
lemma tag_val (a : Fin 6) (j : Fin t) : tag a j = j.val + t*a.val := rfl

def col (i : Fin 3) : Fin 8 → Fin 6 := if i=0 then ![3,3,3,0,1,2,4,5] else ![3,4,5,3,4,5,0,1]
def entry (z : Fin (8*t)) (i : Fin 3) : Fin (3*t+3*t) :=
  let p := finProdFinEquiv.symm z
  let j := if i=2 ∧ p.1=0 then p.2-1 else p.2
  Fin.cast (by omega : 6*t = 3*t+3*t) (finProdFinEquiv (col i p.1,j))
lemma entry_row (a : Fin 8) (j : Fin t) (i : Fin 3) : (entry (row a j) i).val = tag (col i a) (if i=2 ∧ a=0 then j-1 else j) := by simp [entry,row,tag]
lemma inj_entry : Function.Injective (entry (t:=t)) := by
  intro z w eq
  obtain ⟨a,j,rfl⟩ := row_surj z
  obtain ⟨b,k,rfl⟩ := row_surj w
  have h0 := congrArg Fin.val (congrFun eq 0)
  have h1 := congrArg Fin.val (congrFun eq 1)
  simp only [entry_row, tag_eq] at h0 h1
  have ab : a=b := by
    have H : ∀ a b : Fin 8, col 0 a=col 0 b → col 1 a=col 1 b → a=b := by decide
    exact H a b h0.1 h1.1
  exact (row_eq ..).2 ⟨ab,by simpa using h0.2⟩
def fiber (i : Fin 3) (v : Nat) := (univ : Finset (Fin (8*t))).filter (fun r => (entry r i).val=v)
def fspec (i : Fin 3) (a : Fin 6) (j : Fin t) : Finset (Fin (8*t)) :=
  if i=0 then ![{row 3 j},{row 4 j},{row 5 j},{row 0 j,row 1 j,row 2 j},{row 6 j},{row 7 j}] a
  else ![{row 6 j},{row 7 j},∅,{row 0 (if i=2 then j+1 else j),row 3 j},{row 1 j,row 4 j},{row 2 j,row 5 j}] a
lemma fs (i : Fin 3) (a : Fin 6) (j : Fin t) : fiber (t:=t) i (tag a j) = fspec i a j := by
  ext z; obtain ⟨b,k,rfl⟩ := row_surj z
  simp only [fiber,mem_filter,mem_univ,true_and,entry_row,tag_eq]
  fin_cases i <;> fin_cases a <;> fin_cases b <;> norm_num [fspec,col,row_eq,sub_eq_iff_eq_add]

def lab (a : Fin 3) (j : Fin t) : Fin (3*t) := finProdFinEquiv (a,j)
lemma lab_surj (z : Fin (3*t)) : ∃ a j, z = lab a j := by
  obtain ⟨⟨a,j⟩,eq⟩ := finProdFinEquiv.surjective z
  exact ⟨a,j,eq.symm⟩
lemma lab_eq (a b : Fin 3) (u v : Fin t) : lab a u = lab b v ↔ a=b ∧ u=v := by simp [lab,Prod.ext_iff]
lemma lab_val (a : Fin 3) (j : Fin t) : (lab a j).val = j.val + t*a.val := rfl
lemma lab_small (a : Fin 3) (j : Fin t) : (lab a j).val < t ↔ a = 0 := by
  have := j.isLt; fin_cases a <;> simp [lab_val] <;> omega

def pf (i a : Fin 3) (j : Fin t) := fspec i (![3,4,5] a) j
lemma privf (i a : Fin 3) (j : Fin t) : fiber (t:=t) i (3*t+(lab a j).val) = pf i a j := by
  unfold pf; rw [←fs]; congr 1; fin_cases a <;> simp [lab_val,tag_val] <;> omega
lemma visible (i : Fin 3) (v : Nat) (hv : v < 3*t) : (fiber (t:=t) i v).card ≤ 1 := by
  obtain ⟨a,j,h⟩ := lab_surj (⟨v,hv⟩ : Fin (3*t))
  have he := congrArg Fin.val h
  change v = (lab a j).val at he
  have k : v = tag (![0,1,2] a) j := by rw [he]; fin_cases a <;> simp [tag_val,lab_val]
  rw [k,fs]; fin_cases i <;> fin_cases a <;> norm_num [fspec]
lemma privcard (i a : Fin 3) (j : Fin t) : (pf i a j).card = if i=0 then (if a=0 then 3 else 1) else 2 := by
  fin_cases i <;> fin_cases a <;> norm_num [pf,fspec,row_eq]

def cubic (t : Nat) [NeZero t] := (univ : Finset (Fin 3 × Fin (3*t))).filter (fun p => (fiber (t:=t) p.1 (3*t+p.2.val)).card = 3)
def idx (j : Fin t) : Fin 3 × Fin (3*t) := (0,lab 0 j)
lemma idx_inj : Function.Injective (idx (t:=t)) := by intro i j h; exact ((lab_eq ..).mp (congrArg Prod.snd h)).2
lemma cub_eq : cubic t = univ.image (idx (t:=t)) := by
  ext ⟨i,z⟩; obtain ⟨a,j,rfl⟩ := lab_surj z
  fin_cases i <;> fin_cases a <;> norm_num [cubic,privf,privcard,idx,lab_eq,Prod.ext_iff]

def hits (D : Finset (Fin (8*t))) := ∀ p ∈ cubic t, ∃ r ∈ D, r ∈ fiber (t:=t) p.1 (3*t+p.2.val)
lemma hit_iff (D : Finset (Fin (8*t))) : hits D ↔ ∀ j : Fin t, ∃ r ∈ D, r ∈ pf 0 0 j := by
  simp [hits,cub_eq,idx,privf]
lemma hit_bound (D : Finset (Fin (8*t))) (h : hits D) : t ≤ D.card := by
  choose f mem part using (hit_iff D).mp h
  have inj : Function.Injective f := by
    intro j k eq
    have H (l : Fin t) : (entry (f l) 0).val = 3*t+(lab 0 l).val := by
      have := part l; rw [← privf] at this; exact (mem_filter.mp this).2
    have val := H j; rw [eq,H k] at val
    simp [lab_val] at val; exact Fin.ext val.symm
  calc t = (univ.image f).card := by simp [card_image_of_injective _ inj]
       _ ≤ D.card := card_le_card (Finset.image_subset_iff.mpr (fun j _ => mem j))
lemma hit_ex : ∃ D : Finset (Fin (8*t)), D.card = t ∧ hits D := by
  let f := row (t:=t) 0
  have inj : Function.Injective f := fun a b eq => ((row_eq ..).mp eq).2
  refine ⟨univ.image f,by simp [card_image_of_injective _ inj],(hit_iff _).mpr ?_⟩
  intro j; exact ⟨f j,mem_image.mpr ⟨j,mem_univ _,rfl⟩,by simp [f,pf,fspec]⟩

lemma cycleInd (P : Fin t → Prop) (zero : P 0) (step : ∀ j, P j → P (j+1)) : ∀ j, P j := by
  have aux (n : Nat) : ∀ hn : n < t, P ⟨n,hn⟩ := by
    induction n with
    | zero => intro hn; exact zero
    | succ n ih =>
      intro hn; let j : Fin t := ⟨n,by omega⟩
      have eq : j+1 = (⟨n+1,hn⟩ : Fin t) := Fin.ext (Fin.val_add_one_of_lt' hn)
      rw [← eq]; exact step j (ih j.isLt)
  exact fun j => aux j.val j.isLt

def adj (u w : Fin (8*t)) := u ≠ w ∧ ∃ (i : Fin 3) (z : Fin (3*t)), (fiber (t:=t) i (3*t+z.val)).card=2 ∧ u ∈ fiber (t:=t) i (3*t+z.val) ∧ w ∈ fiber (t:=t) i (3*t+z.val)
lemma reach : ∃ r : Fin (8*t), ∀ p ∈ cubic t, ∃ u ∈ fiber (t:=t) p.1 (3*t+p.2.val), Relation.ReflTransGen adj r u := by
  refine ⟨row 0 0,?_⟩
  rw [cub_eq]; simp only [forall_mem_image,mem_univ,true_implies]; intro j
  refine ⟨row 0 j,?_,?_⟩
  · simp [idx,privf,pf,fspec]
  apply cycleInd (t:=t) (fun j : Fin t => Relation.ReflTransGen adj (row 0 0) (row 0 j)) .refl _ j
  intro k hk
  have h1 : adj (row 0 k) (row 3 k) := ⟨by simp [row_eq],1,lab 0 k,by norm_num [privf,pf,fspec,row_eq]⟩
  have h2 : adj (row 3 k) (row 0 (k+1)) := ⟨by simp [row_eq],2,lab 0 k,by norm_num [privf,pf,fspec,row_eq]⟩
  exact (hk.tail h1).tail h2


def one3 (A B C : Prop) := (A ∧ ¬B ∧ ¬C) ∨ (¬A ∧ B ∧ ¬C) ∨ (¬A ∧ ¬B ∧ C)
lemma inter1 {α} [DecidableEq α] (S : Finset α) (a : α) : (S ∩ {a}).card = 1 ↔ a ∈ S := by
  by_cases h : a ∈ S <;> simp [h,inter_insert_of_mem,inter_insert_of_notMem]
lemma inter2 {α} [DecidableEq α] (S : Finset α) (a b : α) (ab : a ≠ b) : (S ∩ {a,b}).card = 1 ↔ (b ∈ S ↔ a ∉ S) := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha,hb,ab,inter_insert_of_mem,inter_insert_of_notMem]
lemma inter3 {α} [DecidableEq α] (S : Finset α) (a b c : α) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : (S ∩ {a,b,c}).card = 1 ↔ one3 (a ∈ S) (b ∈ S) (c ∈ S) := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;> simp [one3,ha,hb,hc,ab,ac,bc,inter_insert_of_mem,inter_insert_of_notMem]

def good (S : Finset (Fin (8*t))) := ∀ i (z : Fin (3*t)), (S ∩ fiber (t:=t) i (3*t+z.val)).card = 1
def rules (S : Finset (Fin (8*t))) (j : Fin t) :=
  one3 (row 0 j ∈ S) (row 1 j ∈ S) (row 2 j ∈ S) ∧ row 6 j ∈ S ∧ row 7 j ∈ S ∧
  (row 3 j ∈ S ↔ row 0 j ∉ S) ∧ (row 4 j ∈ S ↔ row 1 j ∉ S) ∧ (row 5 j ∈ S ↔ row 2 j ∉ S) ∧ (row 3 j ∈ S ↔ row 0 (j+1) ∉ S)
lemma rules_iff (S : Finset (Fin (8*t))) : good S ↔ ∀ j, rules S j := by
  have grid : good S ↔ ∀ j (i a : Fin 3), (S ∩ pf i a j).card=1 := by
    constructor
    · intro h j i a; rw [←privf]; exact h i _
    · intro h i z; obtain ⟨a,j,rfl⟩ := lab_surj z; rw [privf]; exact h _ _ _
  rw [grid]; apply forall_congr'; intro j
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first | simpa [pf,fspec,inter1,inter2,inter3,row_eq] using h 0 0 | simpa [pf,fspec,inter1] using h 0 1 | simpa [pf,fspec,inter1] using h 0 2 | simpa [pf,fspec,inter2,row_eq] using h 1 0 | simpa [pf,fspec,inter2,row_eq] using h 1 1 | simpa [pf,fspec,inter2,row_eq] using h 1 2 | simpa [pf,fspec,inter2,row_eq] using h 2 0
  · rintro ⟨ha,hb,hc,h0,h1,h2,hs⟩ i a
    fin_cases i <;> fin_cases a <;> simpa [pf,fspec,inter1,inter2,inter3,row_eq] using (by first | exact ha | exact hb | exact hc | exact h0 | exact h1 | exact h2 | exact hs : _)

def pat : Option (Fin t → Bool) → Fin 8 → Fin t → Bool
  | none,a,_ => ![true,false,false,false,true,true,true,true] a
  | some f,a,j => ![false,f j,!(f j),true,!(f j),f j,true,true] a

def enc (v : Option (Fin t → Bool)) := (univ : Finset (Fin (8*t))).filter (fun z => pat v (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2)
lemma mem_enc (v : Option (Fin t → Bool)) (a : Fin 8) (j : Fin t) : row a j ∈ enc v ↔ pat v a j = true := by unfold enc row; rw [mem_filter]; simp only [Equiv.symm_apply_apply,mem_univ,true_and]
lemma enc_good (v : Option (Fin t → Bool)) : good (enc v) := by
  apply (rules_iff _).mpr; intro j
  cases v with
  | none => simp [rules,one3,mem_enc,pat]
  | some f => cases hv : f j <;> simp [rules,one3,mem_enc,pat,hv]
lemma enc_inj : Function.Injective (enc (t:=t)) := by
  intro v w eq
  have same (a : Fin 8) (j : Fin t) : pat v a j = pat w a j := by
    rw [Bool.eq_iff_iff,←mem_enc,←mem_enc,eq]
  cases v <;> cases w
  · rfl
  · simpa [pat] using same 0 0
  · simpa [pat] using same 0 0
  · congr 1; funext j; exact same 1 j
lemma good_enc (S : Finset (Fin (8*t))) (h : good S) : ∃ v, S = enc v := by
  have H := (rules_iff S).mp h
  have fixed (j : Fin t) : row 0 j ∈ S ↔ row 0 0 ∈ S := by
    apply cycleInd (t:=t) (fun j : Fin t => row 0 j ∈ S ↔ row 0 0 ∈ S) Iff.rfl _ j
    intro k ih; obtain ⟨_,_,_,ha,_,_,hb⟩ := H k; tauto
  by_cases hz : row 0 (0 : Fin t) ∈ S
  · refine ⟨none,?_⟩; ext z; obtain ⟨a,j,rfl⟩ := row_surj z
    have on := (fixed j).mpr hz
    obtain ⟨hh,h6,h7,h3,h4,h5,_⟩ := H j
    unfold one3 at hh
    fin_cases a <;> simp [mem_enc,pat] <;> tauto
  · refine ⟨some (fun j => decide (row 1 j ∈ S)),?_⟩; ext z; obtain ⟨a,j,rfl⟩ := row_surj z
    have off : row 0 j ∉ S := fun h => hz ((fixed j).mp h)
    obtain ⟨hh,h6,h7,h3,h4,h5,_⟩ := H j
    unfold one3 at hh
    fin_cases a <;> simp [mem_enc,pat] <;> tauto
open Classical
lemma count_good : ((univ : Finset (Fin (8*t))).powerset.filter good).card = 1 + 2^t := by
  have eq : ((univ : Finset (Fin (8*t))).powerset.filter good) = univ.image enc := by
    ext S; simp only [mem_filter,mem_powerset,subset_univ,true_and,mem_image,mem_univ]
    constructor
    · intro h; obtain ⟨v,rfl⟩ := good_enc S h; exact ⟨v,rfl⟩
    · rintro ⟨v,rfl⟩; exact enc_good v
  rw [eq,card_image_of_injective _ enc_inj]; simp [Nat.add_comm]

end PEqualNP.Outside.L_lib_2546_aux

open PEqualNP.Outside.L_lib_2546_aux in
theorem PEqualNP.Outside.L_lib_2546 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ t : Nat, 0 < t →
  let n := 3*t
  let m := 8*t
  ∃ E : Fin m → Fin 3 → Fin (n+n), Function.Injective E ∧
    let fiber := fun (i : Fin 3) (j : Nat) => Finset.univ.filter (fun r : Fin m => (E r i).val = j)
    let cubic := Finset.univ.filter (fun p : Fin 3 × Fin n => (fiber p.1 (n+p.2.val)).card = 3)
    let adj := fun (u w : Fin m) => u ≠ w ∧ ∃ (i : Fin 3) (j : Fin n),
      (fiber i (n+j.val)).card = 2 ∧ u ∈ fiber i (n+j.val) ∧ w ∈ fiber i (n+j.val)
    let hits := fun (D : Finset (Fin m)) => ∀ p ∈ cubic, ∃ r ∈ D, r ∈ fiber p.1 (n+p.2.val)
    (∀ i j, j < n → (fiber i j).card ≤ 1) ∧
    (∀ (i : Fin 3) (j : Fin n), (fiber i (n+j.val)).card =
      if i = 0 then (if j.val < t then 3 else 1) else 2) ∧
    cubic.card = t ∧
    (∀ D : Finset (Fin m), hits D → t ≤ D.card) ∧
    (∃ D : Finset (Fin m), D.card = t ∧ hits D) ∧
    (∃ r : Fin m, ∀ p ∈ cubic, ∃ u ∈ fiber p.1 (n+p.2.val), Relation.ReflTransGen adj r u) ∧
    ((Finset.univ : Finset (Fin m)).powerset.filter (fun S => ∀ (i : Fin 3) (j : Fin n),
      (S ∩ fiber i (n+j.val)).card = 1)).card = 1+2^t) := by
  intro t ht
  letI : NeZero t := ⟨by omega⟩
  refine ⟨entry,inj_entry,?_,?_,?_,?_,?_,?_,?_⟩
  · convert visible (t:=t) using 0 <;> unfold fiber <;> congr!
  · intro i z; obtain ⟨a,j,rfl⟩ := lab_surj z
    have H := privcard i a j
    rw [← privf] at H
    simp only [lab_small]
    convert H using 0 <;> unfold fiber <;> congr!
  · have H : (cubic t).card = t := by rw [cub_eq,Finset.card_image_of_injective _ idx_inj]; simp
    unfold cubic fiber at H; convert H using 0 <;> congr!
  · have H := @hit_bound t _
    unfold hits cubic fiber at H; convert H using 0 <;> congr!
  · have H := hit_ex (t:=t)
    unfold hits cubic fiber at H; convert H using 0 <;> congr!
  · have H := reach (t:=t)
    unfold adj cubic fiber at H; convert H using 0 <;> congr!
  · have H := count_good (t:=t)
    unfold good fiber at H; convert H using 0 <;> congr!
