import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.SetTheory.Cardinal.Finite
namespace PEqualNP.Outside.L_lib_3121
open Finset Matrix
open scoped Matrix

theorem rank_sum_products {K X Y P : Type*} [Field K] [Fintype X] [Fintype Y] [Fintype P]
    (A : P → X → K) (B : P → Y → K) (ha : LinearIndependent K A) (hb : LinearIndependent K B) :
    Matrix.rank (fun x y => ∑ p,A p x * B p y) = Fintype.card P := by
  classical
  let U : Matrix X P K := fun x p => A p x
  let V : Matrix P Y K := B
  change (U*V).rank=_
  have surj : Function.Surjective V.mulVecLin := LinearIndependent.mulVec_surjective (M:=V) hb
  have eq : (U*V).rank=U.rank := by
    rw [Matrix.rank,Matrix.rank,Matrix.mulVecLin_mul,LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr surj)]
  exact eq.trans ((Matrix.rank_transpose U).symm.trans (LinearIndependent.rank_matrix (M:=U.transpose) ha))

theorem independent_pi_products {K I : Type*} [Field K] [Fintype I]
    (E X : I → Type*) [∀ i,Fintype (E i)] [∀ i,Fintype (X i)]
    (f : ∀ i,E i → X i → K) (h : ∀ i,LinearIndependent K (f i)) :
    LinearIndependent K (fun (e : ∀ i,E i) (x : ∀ i,X i) => ∏ i,f i (e i) (x i)) := by
  classical
  let A : Matrix (∀ i,E i) (∀ i,X i) K := fun e x => ∏ i,f i (e i) (x i)
  change LinearIndependent K A.row
  have localDual (i : I) (u : E i) : ∃ v : X i → K, ∀ j : E i,
      ∑ x, f i j x*v x = if j=u then 1 else 0 := by
    obtain ⟨v,hv⟩ := LinearIndependent.mulVec_surjective (M:=(f i : Matrix (E i) (X i) K)) (h i)
      (fun j => if j=u then 1 else 0)
    exact ⟨v,congrFun hv⟩
  choose v hv using localDual
  let B : Matrix (∀ i,X i) (∀ i,E i) K := fun x e => ∏ i,v i (e i) (x i)
  have inv : A*B=1 := by
    ext e e'
    change (∑ x : ∀ i, X i,(∏ i, f i (e i) (x i))*(∏ i,v i (e' i) (x i)))=_
    simp_rw [←Finset.prod_mul_distrib]
    rw [←Fintype.prod_sum (fun (i : I) (x : X i) => f i (e i) x*v i (e' i) x)]
    simp_rw [hv]
    by_cases eq : e=e'
    · subst e'; simp
    · obtain ⟨i,ne⟩ : ∃ i,e i≠e' i := by
        by_contra! contra
        exact eq (funext contra)
      rw [Finset.prod_eq_zero (mem_univ i) (if_neg ne)]
      simp [Matrix.one_apply,eq]
  apply Matrix.vecMul_injective_iff.mp
  intro u w eq
  have h' := congrArg (fun z => z ᵥ* B) eq
  simpa only [Matrix.vecMul_vecMul,inv,Matrix.vecMul_one] using h'
end PEqualNP.Outside.L_lib_3121
namespace PEqualNP.Outside.L_lib_3121
open scoped BigOperators
variable {K : Type} [Field K]

abbrev Name (d : Nat) := Fin (d+1)
abbrev Label (a b : Nat) := Option (Name a × Fin b)

def flag {α : Type} [DecidableEq α] (x y : α) : K := if x=y then 1 else 0

def mass {a : Nat} (u : Name a) (v : Name a) : K :=
  if u=0 then 1 else flag v u

def localEntry {a b : Nat} : Label a b → (Name a→Name b)→K
  | none,_ => 1
  | some (i,j),f => flag (f i) j.succ - if i=0 then 0 else flag (f 0) j.succ

def readValue (b : Bool) : K := if b then 1 else 0

def finalEntry {a : Nat} (u : Name a) (h : Name a→Bool) : K :=
  if u=0 then readValue (h 0) else readValue (h u)-readValue (h 0)

def validPair {a b : Nat} (u : Name a) (v : Name b) : Prop := v=0 → u=0

def labelOf {a b : Nat} (u : Name a) (v : Name b) : Label a b :=
  Fin.cases none (fun j=>some (u,j)) v

def transition {a b : Nat} (u : Name a) (v : Name b) (f : Name a→Name b) : K :=
  if v=0 ∧ u≠0 then 0 else localEntry (labelOf u v) f

theorem sum_mass {a : Nat} (z : Name a) (h : Name a → K) :
    ∑ u, mass u z * h u = h 0 + (if z=0 then 0 else h z) := by
  rw [Fin.sum_univ_succ]
  simp only [mass,ite_true,one_mul,Fin.succ_ne_zero,ite_false,flag,ite_mul,zero_mul]
  cases z using Fin.cases with
  | zero => simp [fun j : Fin a=>Ne.symm (Fin.succ_ne_zero j)]
  | succ z => simp [eq_comm]

theorem transition_sum {a b : Nat} (f : Name a→Name b) (z : Name a) (v : Name b) :
    ∑ u, mass u z * transition u v f = mass v (f z) (K:=K) := by
  rw [sum_mass]
  cases v using Fin.cases with
  | zero =>
    by_cases h : z=0 <;> simp [h,transition,mass,labelOf,localEntry]
  | succ v =>
    by_cases h : z=0 <;> simp [h,transition,mass,localEntry,labelOf]

theorem final_sum {a : Nat} (h : Name a→Bool) (z : Name a) :
    ∑ u, mass u z * finalEntry u h = readValue (h z) (K:=K) := by
  rw [sum_mass]
  by_cases e : z=0 <;> simp [finalEntry,e]

private theorem independent_of_tests {I X : Type} [Fintype I] (f : I→X→K)
    (test : ∀ c : I→K, (∀ x, ∑ i, c i * f i x=0) → ∀ i, c i=0) : LinearIndependent K f := by
  rw [Fintype.linearIndependent_iff]
  intro c h
  apply test c
  intro x
  simpa [Finset.sum_apply] using congrFun h x

theorem mass_independent (a : Nat) : LinearIndependent K (mass (a:=a) (K:=K)) := by
  apply independent_of_tests
  intro c z
  have eval (u : Name a) : c 0 + (if u=0 then 0 else c u)=0 := by
    rw [←sum_mass u c]
    simpa [mul_comm] using z u
  have zero : c 0=0 := by simpa using eval 0
  intro u
  by_cases hu : u=0
  · simpa [hu] using zero
  · simpa [hu,zero] using eval u

theorem final_independent (a : Nat) : LinearIndependent K (finalEntry (a:=a) (K:=K)) := by
  apply independent_of_tests
  intro c z
  have zero : c 0=0 := by
    have h := z (fun _=>true)
    rw [Fin.sum_univ_succ] at h
    simpa [finalEntry,readValue] using h
  intro u
  by_cases hz : u=0
  · simpa [hz] using zero
  have h := z (fun i=>decide (i=u))
  have val (j : Name a) : finalEntry j (fun i=>decide (i=u))=(if j=u then (1:K) else 0) := by
    by_cases z : j=0 <;> simp [finalEntry,readValue,z,hz,Ne.symm hz]
  simpa [val,mul_ite] using h

private def spike {a b : Nat} (u : Name a) (v : Fin b) (i : Name a) : Name b :=
  if i=u then v.succ else 0

theorem entry_independent (a b : Nat) : LinearIndependent K (localEntry (a:=a) (b:=b) (K:=K)) := by
  apply independent_of_tests
  intro c z
  have expansion (f : Name a→Name b) :
      c none + ∑ u : Name a, ∑ v : Fin b, c (some (u,v)) * localEntry (some (u,v)) f=0 := by
    simpa only [Fintype.sum_option,Fintype.sum_prod_type,localEntry,mul_one] using z f
  have zero : c none=0 := by
    simpa [localEntry,flag,fun j : Fin b=>Ne.symm (Fin.succ_ne_zero j)] using expansion (fun _=>0)
  have other (u : Name a) (v : Fin b) (hu : u≠0) : c (some (u,v))=0 := by
    have h := expansion (spike u v)
    have val (i : Name a) (j : Fin b) : localEntry (some (i,j)) (spike u v)=
        (if i=u then if j=v then (1:K) else 0 else 0) := by
      by_cases hi : i=u <;> by_cases hj : j=v <;> simp [localEntry,flag,spike,hi,hj,Ne.symm hu,fun j : Fin b=>Ne.symm (Fin.succ_ne_zero j)] <;> tauto
    simpa [val,mul_ite,zero] using h
  intro p
  cases p with
  | none => exact zero
  | some p =>
    obtain ⟨u,v⟩ := p
    by_cases h : u=0
    · subst u
      have r := expansion (spike 0 v)
      rw [Fin.sum_univ_succ] at r
      simpa [other,localEntry,flag,spike,mul_ite,zero,eq_comm] using r
    · exact other u v h

end PEqualNP.Outside.L_lib_3121
namespace PEqualNP.Outside.L_lib_3121
open scoped BigOperators
variable {K : Type} [Field K]

abbrev Path (d : Nat→Nat) (k : Nat) := (i : Fin k)→Name (d i.val)
abbrev Maps (d : Nat→Nat) := (i : Nat)→Name (d i)→Name (d (i+1))

def splitLast (d : Nat→Nat) (k : Nat) : Path d (k+1) ≃ Path d k × Name (d k) where
  toFun q := (Fin.init q,q (Fin.last k))
  invFun p := Fin.snoc p.1 p.2
  left_inv := fun q=>Fin.snoc_init_self q
  right_inv := by rintro ⟨q,v⟩;simp

theorem sum_last {d k} (h : Path d (k+1)→K) :
    ∑ q, h q = ∑ p : Path d k, ∑ v : Name (d k), h (Fin.snoc p v) := by
  rw [←Fintype.sum_prod_type']
  exact ((splitLast d k).symm.sum_comp h).symm

def simulate {d : Nat→Nat} (f : Maps d) (z : Name (d 0)) : (k : Nat)→Name (d k)
  | 0 => z
  | k+1 => f k (simulate f z k)

def first (k : Nat) : Fin (k+1) := ⟨0,Nat.zero_lt_succ _⟩

def weight {d : Nat→Nat} (f : Maps d) (z : Name (d 0)) (k : Nat) (p : Path d (k+1)) : K :=
  mass (p (first k)) z * ∏ i : Fin k, transition (p i.castSucc) (p i.succ) (f i.val)

theorem weight_snoc {d : Nat→Nat} (f : Maps d) (z : Name (d 0)) (k : Nat)
    (p : Path d (k+1)) (v : Name (d (k+1))) :
    weight f z (k+1) (Fin.snoc p v) =
      weight f z k p * transition (p (Fin.last k)) v (f k) (K:=K) := by
  unfold weight
  rw [Fin.prod_univ_castSucc]
  have at0 : Fin.snoc (α:=fun i : Fin (k+2)=>Name (d i.val)) p v (first (k+1))=p (first k) :=
    Fin.snoc_castSucc (α:=fun i : Fin (k+2)=>Name (d i.val)) v p (first k)
  simp only [at0,Fin.snoc_castSucc,←Fin.castSucc_succ,Fin.succ_last,Fin.snoc_last,Fin.val_castSucc,Fin.val_last]
  exact (mul_assoc ..).symm

theorem contraction {d : Nat→Nat} (f : Maps d) (z : Name (d 0)) (k : Nat) (h : Name (d k)→K) :
    ∑ p : Path d (k+1), weight f z k p * h (p (Fin.last k)) =
      ∑ u, mass u (simulate f z k) * h u := by
  classical
  induction k with
  | zero =>
    rw [sum_last]
    simp only [weight,Finset.univ_eq_empty,Finset.prod_empty,mul_one,simulate,Finset.univ_unique,Finset.sum_singleton]
    apply Finset.sum_congr rfl
    intro x _
    change mass (Fin.snoc (α:=fun i : Fin 1=>Name (d i.val)) default x (Fin.last 0)) z *
      h (Fin.snoc (α:=fun i : Fin 1=>Name (d i.val)) default x (Fin.last 0))=_
    simp only [Fin.snoc_last]
  | succ k ih =>
    rw [sum_last]
    simp only [weight_snoc,Fin.snoc_last,mul_assoc]
    simp_rw [←Finset.mul_sum]
    rw [ih (fun u=>∑ v,transition u v (f k) * h v)]
    simp_rw [Finset.mul_sum,←mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul,transition_sum]
    rfl

theorem matrix_path {d : Nat→Nat} (f : Maps d) (z : Name (d 0)) (k : Nat) (read : Name (d k)→Bool) :
    readValue (read (simulate f z k)) =
       ∑ p : Path d (k+1), weight f z k p * finalEntry (p (Fin.last k)) read (K:=K) := by
  rw [contraction f z k (fun u=>finalEntry u read),final_sum]

def Up {d : Nat→Nat} {k : Nat} (p : Path d k) :=
  ∀ i j : Fin k, i≤j → p j=0 → p i=0

theorem adj_up {d : Nat→Nat} {k : Nat} (p : Path d (k+1)) :
    Up p ↔ ∀ i : Fin k, validPair (p i.castSucc) (p i.succ) := by
  constructor
  · intro h i
    exact h _ _ (show i.val ≤ i.val+1 from Nat.le_succ _)
  · intro adj i j ij
    obtain ⟨a,ha⟩ := i
    obtain ⟨b,hb⟩ := j
    change a≤b at ij
    induction b,ij using Nat.le_induction with
    | base => exact id
    | succ b le ih =>
      intro zero
      apply ih (by omega)
      exact adj ⟨b,by omega⟩ zero

theorem weight_zero {d : Nat→Nat} (f : Maps d) (z : Name (d 0)) (k : Nat)
    (p : Path d (k+1)) (bad : ¬Up p) : weight f z k p=(0:K) := by
  classical
  have h : ¬∀ i : Fin k,validPair (p i.castSucc) (p i.succ) := fun q=>bad ((adj_up p).mpr q)
  obtain ⟨i,j⟩ := not_forall.mp h
  have b : p i.succ=0 ∧ p i.castSucc≠0 := by simpa [validPair,not_imp] using j
  unfold weight
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (show transition (p i.castSucc) (p i.succ) (f i.val)=(0:K) by
    simp [transition,b])]
  simp

end PEqualNP.Outside.L_lib_3121
namespace PEqualNP.Outside.L_lib_3121
open scoped BigOperators
variable {K : Type} [Field K]

abbrev Alice (d : Nat→Nat) (s : Nat) := (i : Fin (s+1))→Name (d (2*i.val))→Name (d (2*i.val+1))
abbrev Gaps (d : Nat→Nat) (s : Nat) := (i : Fin s)→Name (d (2*i.val+1))→Name (d (2*(i.val+1)))
abbrev Bob (d : Nat→Nat) (s : Nat) := Name (d 0) × Gaps d s × (Name (d (2*s+1))→Bool)

private theorem heq_apply {A : Type} {B : A→Type} (f : ∀ i,B i) {i j : A} (e : i=j) : HEq (f i) (f j) := by
  cases e
  rfl

def alternatingMaps {d s} (x : Alice d s) (g : Gaps d s) (j : Nat) : Name (d j)→Name (d (j+1)) :=
  if h : j % 2=0 ∧ j/2<s+1 then
    cast (congrArg (fun k=>Name (d k)→Name (d (k+1))) (show 2*(j/2)=j by omega)) (x ⟨j/2,h.2⟩)
  else if t : j % 2=1 ∧ j/2<s then
    cast (congrArg (fun k=>Name (d k)→Name (d (k+1))) (show 2*(j/2)+1=j by omega)) (g ⟨j/2,t.2⟩)
  else fun _=>0

theorem even_map {d s} (x : Alice d s) (g : Gaps d s) (i : Fin (s+1)) :
    alternatingMaps x g (2*i.val)=x i := by
  have div : 2*i.val/2=i.val := by omega
  have rem : 2*i.val % 2=0 := by omega
  simp [alternatingMaps,rem,div,i.isLt]
  exact eq_of_heq ((cast_heq _ _).trans (heq_apply x (Fin.ext div)))

theorem odd_map {d s} (x : Alice d s) (g : Gaps d s) (i : Fin s) :
    alternatingMaps x g (2*i.val+1)=g i := by
  have div : (2*i.val+1)/2=i.val := by omega
  have rem : (2*i.val+1) % 2=1 := by omega
  simp [alternatingMaps,rem,div,i.isLt]
  exact eq_of_heq ((cast_heq _ _).trans (heq_apply g (Fin.ext div)))

def readStep {d s} (x : Alice d s) (g : Gaps d s) (a : Nat) (i : Fin s) : Nat :=
  (g i (x i.castSucc (Fin.ofNat _ a))).val

theorem fold_state {d s} (x : Alice d s) (g : Gaps d s) (z : Name (d 0)) (k : Nat) (hk : k≤s) :
    (List.finRange k).foldl (fun a (i : Fin k)=>readStep x g a ⟨i.val,by omega⟩) z.val =
      (simulate (alternatingMaps x g) z (2*k)).val := by
  induction k with
  | zero => simp [simulate]
  | succ k ih =>
    rw [List.finRange_succ_last,List.foldl_append,List.foldl_map]
    let j : Fin s := ⟨k,by omega⟩
    change readStep x g ((List.finRange k).foldl (fun a i=>readStep x g a ⟨i.val,by omega⟩) z.val) j=_
    rw [ih (by omega)]
    change (g j (x j.castSucc (Fin.ofNat _ _))).val=
      (alternatingMaps x g (2*k+1) (alternatingMaps x g (2*k) (simulate (alternatingMaps x g) z (2*k)))).val
    rw [show alternatingMaps x g (2*k+1)=g j from odd_map x g j,
      show alternatingMaps x g (2*k)=x j.castSucc from even_map x g j.castSucc]
    have back (v : Name (d (2*k))) : Fin.ofNat _ v.val=v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
    change (g j (x j.castSucc (Fin.ofNat (d (2*k)+1) (simulate (alternatingMaps x g) z (2*k)).val))).val=_
    rw [back]

theorem terminal_eq {d s} (x : Alice d s) (y : Bob d s) :
    simulate (alternatingMaps x y.2.1) y.1 (2*s+1)=
      x (Fin.last s) (Fin.ofNat _ ((List.finRange s).foldl (readStep x y.2.1) y.1.val)) := by
  change alternatingMaps _ _ (2*s) _=_
  rw [show alternatingMaps x y.2.1 (2*s)=x (Fin.last s) from even_map x y.2.1 (Fin.last s)]
  congr 1
  apply Fin.ext
  have eq : (List.finRange s).foldl (readStep x y.2.1) y.1.val=(simulate (alternatingMaps x y.2.1) y.1 (2*s)).val :=
    fold_state x y.2.1 y.1 s le_rfl
  rw [eq]
  exact (Nat.mod_eq_of_lt (Fin.isLt _)).symm

def evenPos {s : Nat} (i : Fin (s+1)) : Fin (2*s+2) := ⟨2*i.val,by have := i.isLt;omega⟩
def oddPos {s : Nat} (i : Fin (s+1)) : Fin (2*s+2) := ⟨2*i.val+1,by have := i.isLt;omega⟩
def evenGate {s : Nat} (i : Fin (s+1)) : Fin (2*s+1) := ⟨2*i.val,by have := i.isLt;omega⟩
def oddGate {s : Nat} (i : Fin s) : Fin (2*s+1) := ⟨2*i.val+1,by have := i.isLt;omega⟩

theorem positions {s} (j : Fin (2*s+2)) : ∃ i : Fin (s+1), j=evenPos i ∨ j=oddPos i := by
  refine ⟨⟨j.val/2,by have := j.isLt;omega⟩,?_⟩
  by_cases h : j.val % 2=0
  · exact Or.inl (Fin.ext (by dsimp [evenPos];omega))
  · exact Or.inr (Fin.ext (by dsimp [oddPos];omega))

private def gateEquiv (s : Nat) : Fin (s+1) ⊕ Fin s ≃ Fin (2*s+1) where
  toFun := Sum.elim evenGate oddGate
  invFun j := if h : j.val % 2=0 then .inl ⟨j.val/2,by have := j.isLt;omega⟩
    else .inr ⟨j.val/2,by have := j.isLt;omega⟩
  left_inv := by
    rintro (i|i)
    · simp [evenGate,show 2*i.val % 2=0 by omega,show 2*i.val/2=i.val by omega]
    · simp [oddGate,show (2*i.val+1) % 2=1 by omega,show (2*i.val+1)/2=i.val by omega]
  right_inv := by
    intro j
    dsimp only
    split <;> apply Fin.ext <;> dsimp [evenGate,oddGate] <;> omega

theorem gate_product {s : Nat} (h : Fin (2*s+1)→K) :
    ∏ j,h j = (∏ i : Fin (s+1),h (evenGate i)) * ∏ i : Fin s,h (oddGate i) := by
  rw [←(gateEquiv s).prod_comp h,Fintype.prod_sum_type]
  rfl

end PEqualNP.Outside.L_lib_3121
namespace PEqualNP.Outside.L_lib_3121
open scoped BigOperators
variable {K : Type} [Field K]

abbrev Admissible (d : Nat→Nat) (s : Nat) := {p : Path d (2*s+2) // Up p}
abbrev XLabels (d : Nat→Nat) (s : Nat) := (i : Fin (s+1))→Label (d (2*i.val)) (d (2*i.val+1))
abbrev GLabels (d : Nat→Nat) (s : Nat) := (i : Fin s)→Label (d (2*i.val+1)) (d (2*(i.val+1)))
abbrev YLabels (d : Nat→Nat) (s : Nat) := Name (d 0) × GLabels d s × Name (d (2*s+1))

def leftCodes {d s} (p : Admissible d s) : XLabels d s :=
  fun i=>labelOf (p.val (evenPos i)) (p.val (oddPos i))

def middleCodes {d s} (p : Admissible d s) : GLabels d s :=
  fun i=>labelOf (p.val (oddPos i.castSucc)) (p.val (evenPos i.succ))

def rightCodes {d s} (p : Admissible d s) : YLabels d s :=
  (p.val 0,middleCodes p,p.val (Fin.last (2*s+1)))

theorem label_inj {a b} {u u' : Name a} {v v' : Name b} (h : validPair u v) (h' : validPair u' v')
    (eq : labelOf u v=labelOf u' v') : u=u' ∧ v=v' := by
  cases v using Fin.cases with
  | zero =>
    cases v' using Fin.cases with
    | zero => exact ⟨(h rfl).trans (h' rfl).symm,rfl⟩
    | succ j => simp [labelOf] at eq
  | succ i =>
    cases v' using Fin.cases with
    | zero => simp [labelOf] at eq
    | succ j => simpa [labelOf] using eq

theorem left_inj (d s) : Function.Injective (leftCodes (d:=d) (s:=s)) := by
  intro p q h
  apply Subtype.ext
  funext j
  have pair (i : Fin (s+1)) := label_inj
    (p.property (evenPos i) (oddPos i) (show 2*i.val≤2*i.val+1 by omega))
    (q.property (evenPos i) (oddPos i) (show 2*i.val≤2*i.val+1 by omega)) (congrFun h i)
  obtain ⟨i,rfl|rfl⟩ := positions j
  · exact (pair i).1
  · exact (pair i).2

theorem right_inj (d s) : Function.Injective (rightCodes (d:=d) (s:=s)) := by
  intro p q h
  have start := congrArg Prod.fst h
  have mid := congrArg (fun w : YLabels d s=>w.2.1) h
  have finish := congrArg (fun w : YLabels d s=>w.2.2) h
  have pair (i : Fin s) := label_inj
    (p.property (oddPos i.castSucc) (evenPos i.succ) (show 2*i.val+1≤2*(i.val+1) by omega))
    (q.property (oddPos i.castSucc) (evenPos i.succ) (show 2*i.val+1≤2*(i.val+1) by omega)) (congrFun mid i)
  apply Subtype.ext
  funext j
  obtain ⟨i,rfl|rfl⟩ := positions j
  · cases i using Fin.cases with
    | zero => exact start
    | succ i => exact (pair i).2
  · exact Fin.lastCases finish (fun k=>(pair k).1) i

theorem pair_products {I J X Y : Type} [Fintype I] [Fintype J]
    (f : I→X→K) (g : J→Y→K) (hf : LinearIndependent K f) (hg : LinearIndependent K g) :
    LinearIndependent K (fun (t : I×J) (u : X×Y)=>f t.1 u.1*g t.2 u.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c zero
  have part (y : Y) (i : I) : ∑ j,c (i,j)*g j y=0 := by
    apply Fintype.linearIndependent_iff.mp hf (fun i=>∑ j,c (i,j)*g j y) _ i
    funext x
    have atXY := congrFun zero (x,y)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Fintype.sum_prod_type] at atXY ⊢
    simp_rw [Finset.sum_mul]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using atXY
  intro t
  apply Fintype.linearIndependent_iff.mp hg (fun j=>c (t.1,j)) _ t.2
  funext y
  simpa [Finset.sum_apply] using part y t.1

def rowFn {d s} (p : Admissible d s) (x : Alice d s) : K :=
  ∏ i,localEntry (leftCodes p i) (x i)
def colFn {d s} (p : Admissible d s) (y : Bob d s) : K :=
  mass (rightCodes p).1 y.1 *
    ((∏ i,localEntry (middleCodes p i) (y.2.1 i)) * finalEntry (rightCodes p).2.2 y.2.2)

theorem row_independent (d s) : LinearIndependent K (rowFn (K:=K) (d:=d) (s:=s)) := by
  have all := independent_pi_products
    (fun i : Fin (s+1)=>Label (d (2*i.val)) (d (2*i.val+1)))
    (fun i : Fin (s+1)=>Name (d (2*i.val))→Name (d (2*i.val+1)))
    (fun _=>localEntry (K:=K)) (fun _=>entry_independent _ _)
  exact all.comp leftCodes (left_inj d s)

theorem col_independent (d s) : LinearIndependent K (colFn (K:=K) (d:=d) (s:=s)) := by
  have gap := independent_pi_products
    (fun i : Fin s=>Label (d (2*i.val+1)) (d (2*(i.val+1))))
    (fun i : Fin s=>Name (d (2*i.val+1))→Name (d (2*(i.val+1))))
    (fun _=>localEntry (K:=K)) (fun _=>entry_independent _ _)
  have all := pair_products _ _ (mass_independent (K:=K) (d 0))
    (pair_products _ _ gap (final_independent (K:=K) (d (2*s+1))))
  exact all.comp rightCodes (right_inj d s)
end PEqualNP.Outside.L_lib_3121
namespace PEqualNP.Outside.L_lib_3121
open scoped BigOperators
variable {K : Type} [Field K]

theorem factor_weight {d s} (p : Admissible d s) (x : Alice d s) (y : Bob d s) :
    weight (alternatingMaps x y.2.1) y.1 (2*s+1) p.val * finalEntry (p.val (Fin.last (2*s+1))) y.2.2 =
      rowFn p x * colFn p y (K:=K) := by
  let gate (j : Fin (2*s+1)) : K := transition (p.val j.castSucc) (p.val j.succ) (alternatingMaps x y.2.1 j.val)
  have ev (i : Fin (s+1)) : gate (evenGate i)=localEntry (leftCodes p i) (x i) := by
    change transition (p.val (evenPos i)) (p.val (oddPos i)) (alternatingMaps x y.2.1 (2*i.val))=_
    rw [even_map]
    have ok := p.property (evenPos i) (oddPos i) (show 2*i.val≤2*i.val+1 by omega)
    exact if_neg (fun h=>h.2 (ok h.1))
  have od (i : Fin s) : gate (oddGate i)=localEntry (middleCodes p i) (y.2.1 i) := by
    change transition (p.val (oddPos i.castSucc)) (p.val (evenPos i.succ)) (alternatingMaps x y.2.1 (2*i.val+1))=_
    rw [odd_map]
    have ok := p.property (oddPos i.castSucc) (evenPos i.succ) (show 2*i.val+1≤2*(i.val+1) by omega)
    exact if_neg (fun h=>h.2 (ok h.1))
  have split := gate_product gate
  simp_rw [ev,od] at split
  change mass (p.val 0) y.1*(∏ j,gate j)*finalEntry (p.val (Fin.last (2*s+1))) y.2.2=_
  rw [split]
  dsimp only [rowFn,colFn,rightCodes]
  have commute (a b c e : K) : a*(b*c)*e=b*(a*(c*e)) := by ring
  exact commute .. 

private theorem restrict_paths {d : Nat→Nat} {k : Nat} (f : Path d k→K) [Fintype {p : Path d k // Up p}]
    (z : ∀ p,¬Up p → f p=0) :
    ∑ p,f p=∑ p : {p : Path d k // Up p}, f p.val := by
  classical
  let S := Finset.univ.filter (fun p : Path d k=>Up p)
  calc
    ∑ p,f p=∑ p ∈ S,f p := (Finset.sum_subset (Finset.subset_univ S) (by
      intro p _ h;exact z p (fun good=>h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,good⟩)))).symm
    _ = _ := Finset.sum_subtype S (by simp [S]) f

def posted {d s} (x : Alice d s) (y : Bob d s) : K :=
  readValue (y.2.2 (x (Fin.last s) (Fin.ofNat _ ((List.finRange s).foldl (readStep x y.2.1) y.1.val))))

theorem factor_posted {d s} [Fintype (Admissible d s)] (x : Alice d s) (y : Bob d s) :
    posted x y = ∑ p : Admissible d s,rowFn p x*colFn p y (K:=K) := by
  unfold posted
  rw [←terminal_eq x y,matrix_path (alternatingMaps x y.2.1) y.1 (2*s+1) y.2.2]
  let val (p : Path d (2*s+2)) : K := weight (alternatingMaps x y.2.1) y.1 (2*s+1) p * finalEntry (p (Fin.last _)) y.2.2
  change (∑ p,val p)=_
  rw [restrict_paths val (by intro p bad;simp [val,weight_zero _ _ _ p bad])]
  exact Finset.sum_congr rfl (fun p _=>factor_weight p x y)

end PEqualNP.Outside.L_lib_3121
namespace PEqualNP.Outside.L_lib_3121
open Finset
private theorem snoc_zero_ok {d k} (p : Path d k) :
    Up (Fin.snoc p (0 : Name (d k))) ↔ p = fun _ => 0 := by
  constructor
  · intro h
    funext i
    have f := h i.castSucc (Fin.last _) (Fin.le_last _) (Fin.snoc_last ..)
    simpa using f
  · rintro rfl i j _ _
    refine Fin.lastCases ?_ (fun u => ?_) i
    · simp
    · simp

private theorem snoc_pos_ok {d k} (p : Path d k) (v : Fin (d k)) :
    Up (Fin.snoc p v.succ) ↔ Up p := by
  constructor
  · intro h i j hle hz
    have q := h i.castSucc j.castSucc (by exact hle) (by simpa using hz)
    simpa using q
  · intro h i j
    induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simpa using h i j

private noncomputable def admissible (d : Nat → Nat) (k : Nat) := Nat.card {p : Path d k // Up p}
private theorem count_sum (d : Nat→Nat) (k : Nat) :
    admissible d k = ∑ p : Path d k, @ite Nat (Up p) (Classical.propDecidable _) 1 0 := by
  classical
  unfold admissible
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [Finset.sum_boole]
private theorem count_step (d : Nat→Nat) (k : Nat) :
    admissible d (k+1)=1+admissible d k*d k := by
  classical
  rw [count_sum]
  let h (p : Path d (k+1)) : Nat := if Up p then 1 else 0
  change (∑ p : Path d (k+1),h p)=_
  rw [←(splitLast d k).symm.sum_comp h,Fintype.sum_prod_type]
  change (∑ p : Path d k,∑ v : Name (d k), if Up (Fin.snoc p v) then 1 else 0)=_
  simp_rw [Fin.sum_univ_succ,snoc_zero_ok,snoc_pos_ok]
  rw [Finset.sum_add_distrib]
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  rw [←Finset.mul_sum,←count_sum]
  simp [Nat.mul_comm]
theorem path_count (d : Nat→Nat) (k : Nat) :
    Nat.card {p : Path d k // Up p} = ∑ t ∈ Finset.range (k+1), ∏ j ∈ Finset.Ico t k, d j := by
  classical
  change admissible d k=_
  induction k with
  | zero =>
    rw [count_sum]
    have h (p : Path d 0) : Up p := by intro i; exact i.elim0
    simp only [h,ite_true,sum_const,card_univ,nsmul_eq_mul,mul_one]
    simp [Path,Name]
  | succ k ih =>
    rw [count_step,ih,Finset.sum_mul,sum_range_succ (n:=k+1)]
    have hp (t : Nat) (ht : t∈range (k+1)) : (∏ j∈Ico t (k+1),d j)=(∏ j∈Ico t k,d j)*d k :=
      Finset.prod_Ico_succ_top (by simpa using ht) _
    rw [sum_congr rfl hp]
    simp [Nat.add_comm]
end PEqualNP.Outside.L_lib_3121
open PEqualNP.Outside.L_lib_3121 in
theorem PEqualNP.Outside.L_lib_3121 :
∀ (K : Type) [Field K] (s : Nat) (d : Nat → Nat),
  let width := fun j => d j + 1
  let X := (i : Fin (s+1)) → Fin (width (2*i.val)) → Fin (width (2*i.val+1))
  let G := (i : Fin s) → Fin (width (2*i.val+1)) → Fin (width (2*(i.val+1)))
  let Y := Fin (width 0) × G × (Fin (width (2*s+1)) → Bool)
  let M : Matrix X Y K := fun x y =>
    let state := (List.finRange s).foldl (fun (a : Nat) i =>
      (y.2.1 i (x i.castSucc (Fin.ofNat _ a))).val) y.1.val
    if y.2.2 (x (Fin.last s) (Fin.ofNat _ state)) then 1 else 0
  Matrix.rank M =
    ∑ t ∈ Finset.range (2*(s+1)+1), ∏ j ∈ Finset.Ico t (2*(s+1)), d j := by
  intro K inst s d
  classical
  dsimp only
  change Matrix.rank (posted (K:=K) (d:=d) (s:=s))=_
  letI : Fintype (Admissible d s) := Fintype.ofFinite _
  have mat : (posted (K:=K) (d:=d) (s:=s))=(fun x y=>∑ p : Admissible d s,rowFn p x*colFn p y) :=
    funext (fun x=>funext (fun y=>factor_posted x y))
  rw [mat,rank_sum_products _ _ (row_independent d s) (col_independent d s),←Nat.card_eq_fintype_card]
  exact path_count d (2*(s+1))
