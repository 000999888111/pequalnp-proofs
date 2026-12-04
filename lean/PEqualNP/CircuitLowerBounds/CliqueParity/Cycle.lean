import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import PEqualNP.CircuitLowerBounds.CliqueWindow.GraphDefinitions

namespace PEqualNP.CircuitLowerBounds.CliqueParity

namespace ParityPairs
open Finset
open scoped Classical
abbrev Vertex (n : Nat) := Fin (n+1) × Bool

def parity (x : Nat → Bool) : Nat → Bool
  | 0 => false
  | i+1 => parity x i ^^ x i

def step (n : Nat) (x : Nat → Bool) (p q : Vertex n) : Prop :=
  (q.1.val=p.1.val+1 → q.2=(p.2 ^^ x p.1.val)) ∧
  (p.1.val=n → q.1.val=0 → q.2=(p.2 ^^ x n))

def adj (n : Nat) (x : Nat → Bool) (p q : Vertex n) : Prop :=
  p.1≠q.1 ∧ step n x p q ∧ step n x q p

theorem symmetric (n x) (p q : Vertex n) : adj n x p q → adj n x q p :=
  fun h => ⟨h.1.symm,h.2.2,h.2.1⟩

def hasClique (n : Nat) (x : Nat → Bool) := ∃ K : Finset (Vertex n),
  K.card=n+1 ∧ ∀ p∈K, ∀ q∈K, p≠q → adj n x p q

theorem transversal (n : Nat) (nz : 0<n) (x : Nat → Bool) : hasClique n x ↔ ∃ s : Fin (n+1) → Bool,
    (∀ i : Fin n, s i.succ = (s i.castSucc ^^ x i.val)) ∧
    s 0 = (s (Fin.last n) ^^ x n) := by
  classical
  constructor
  · rintro ⟨K,sz,edges⟩
    have inj : Set.InjOn Prod.fst (K : Set (Vertex n)) := by
      intro p hp q hq eq
      by_contra ne
      exact (edges p hp q hq ne).1 eq
    have full : K.image Prod.fst = univ := by
      apply eq_univ_of_card
      rw [card_image_of_injOn inj,sz,Fintype.card_fin]
    have has (i : Fin (n+1)) : ∃ b : Bool, (i,b)∈K := by
      have h : i∈K.image Prod.fst := full ▸ mem_univ i
      obtain ⟨⟨j,b⟩,mem,eq⟩ := mem_image.mp h
      exact ⟨b,eq ▸ mem⟩
    let s (i : Fin (n+1)) := Classical.choose (has i)
    have mem (i) : (i,s i)∈K := Classical.choose_spec (has i)
    refine ⟨s,?_,?_⟩
    · intro i
      have ne : (i.castSucc,s i.castSucc) ≠ (i.succ,s i.succ) := by
        intro e
        have := congrArg (fun p : Vertex n => p.1.val) e
        simp at this
      exact (edges _ (mem _) _ (mem _) ne).2.1.1 rfl
    · have ne : (Fin.last n,s (Fin.last n)) ≠ (0,s 0) := by
        intro e
        have eq := congrArg (fun p : Vertex n => p.1.val) e
        exact (Nat.ne_of_gt nz) eq
      exact (edges _ (mem _) _ (mem _) ne).2.1.2 rfl rfl
  · rintro ⟨s,follow,close⟩
    let f (i : Fin (n+1)) : Vertex n := (i,s i)
    have inj : Function.Injective f := fun _ _ eq => congrArg Prod.fst eq
    refine ⟨univ.image f,by simp [card_image_of_injective _ inj],?_⟩
    intro p hp q hq ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    have stepOk (i j : Fin (n+1)) : step n x (f i) (f j) := by
      constructor
      · intro next
        change j.val=i.val+1 at next
        let t : Fin n := ⟨i.val,by omega⟩
        have ii : t.castSucc=i := Fin.ext rfl
        have jj : t.succ=j := Fin.ext next.symm
        change s j = (s i ^^ x i.val)
        calc s j = s t.succ := congrArg s jj.symm
             _ = (s t.castSucc ^^ x t.val) := follow t
             _ = _ := by rw [ii]
      · intro last start
        have ii : i=Fin.last n := Fin.ext last
        have jj : j=0 := Fin.ext start
        simpa [f,ii,jj] using close
    exact ⟨fun eq => ne (congrArg f eq),stepOk i j,stepOk j i⟩

theorem detects (n : Nat) (nz : 0<n) (x : Nat → Bool) :
    hasClique n x ↔ parity x (n+1)=false := by
  rw [transversal n nz x]
  constructor
  · rintro ⟨s,follow,close⟩
    have law (i : Nat) (hi : i≤n) : s ⟨i,by omega⟩ = (s 0 ^^ parity x i) := by
      induction i with
      | zero => simp [parity]
      | succ i ih =>
        let t : Fin n := ⟨i,by omega⟩
        have a := follow t
        change s ⟨i+1,_⟩ = (s ⟨i,_⟩ ^^ x i) at a
        rw [a,ih (by omega),parity,Bool.xor_assoc]
    have e : s (Fin.last n) = _ := law n (le_refl n)
    rw [e] at close
    change (parity x n ^^ x n)=false
    have cancel : ∀ a b c : Bool, a = ((a ^^ b) ^^ c) → (b ^^ c) = false := by decide
    exact cancel _ _ _ close
  · intro even
    let s (i : Fin (n+1)) := parity x i.val
    refine ⟨s,fun i => rfl,?_⟩
    exact even.symm

end ParityPairs

namespace ParityEdges
open Finset ParityPairs
open scoped Classical
abbrev Col (n : Nat) := {p : Fin (n+1) × Fin (n+1) // p.1<p.2}
abbrev Wire (n : Nat) := Col n × (Bool × Bool)

def labels {n} (c : Col n) (bits : Bool × Bool) : Vertex n × Vertex n :=
  ((c.val.1,bits.1),(c.val.2,bits.2))

def pairSet {n} (w : Wire n) : Finset (Vertex n) :=
  {(labels w.1 w.2).1,(labels w.1 w.2).2}

private theorem ordered {n} (w : Wire n) : (labels w.1 w.2).1.1 < (labels w.1 w.2).2.1 :=
  w.1.property

private theorem recover {V : Type} [DecidableEq V] {p q r s : V} (key : V → Nat)
    (lt₁ : key p<key q) (lt₂ : key r<key s) (eq : ({p,q} : Finset V)={r,s}) :
    p=r ∧ q=s := by
  have hp : p∈({r,s}:Finset V) := eq ▸ (by simp)
  have hq : q∈({r,s}:Finset V) := eq ▸ (by simp)
  rcases (show p=r ∨ p=s by simpa using hp) with h|h <;>
    rcases (show q=r ∨ q=s by simpa using hq) with j|j <;> subst_vars <;> simp_all; omega

theorem embed {n} : Function.Injective (@pairSet n) := by
  rintro ⟨⟨⟨i,j⟩,ij⟩,⟨a,b⟩⟩ ⟨⟨⟨i',j'⟩,ij'⟩,⟨a',b'⟩⟩ eq
  obtain ⟨h,t⟩ := recover (fun p : Vertex n => p.1.val) ij ij' eq
  change (i,a)=(i',a') at h
  change (j,b)=(j',b') at t
  cases h; cases t; rfl

def cyclePair {n} (c : Col n) := c.val.2.val=c.val.1.val+1 ∨ (c.val.1.val=0 ∧ c.val.2.val=n)
instance {n} (c : Col n) : Decidable (cyclePair c) := by unfold cyclePair; infer_instance

def index {n} (c : Col n) := if c.val.2.val=c.val.1.val+1 then c.val.1.val else n

def choices {n} (x : Nat → Bool) (c : Col n) : Finset (Bool × Bool) :=
  if cyclePair c then univ.image (fun a => (a,a ^^ x (index c))) else univ

theorem number {n} (x : Nat → Bool) (c : Col n) :
    (choices x c).card = if cyclePair c then 2 else 4 := by
  by_cases h : cyclePair c
  · have inject : Function.Injective (fun a : Bool => (a,a ^^ x (index c))) := fun _ _ eq => congrArg Prod.fst eq
    simp [choices,h]
  · simp [choices,h,Fintype.card_prod]

private theorem matchNext : ∀ a b v : Bool,
    (a=true ∧ b=(!v) ∨ a=false ∧ b=v) ↔ b=(a ^^ v) := by decide
private theorem matchBack : ∀ a b v : Bool,
    (a=true ∧ b=(!v) ∨ a=false ∧ b=v) ↔ a=(b ^^ v) := by decide

theorem valid {n} (big : 2≤n) (x : Nat → Bool) (c : Col n) (t : Bool × Bool) :
    t ∈ choices x c ↔ adj n x (labels c t).1 (labels c t).2 := by
  rcases c with ⟨⟨i,j⟩,lt⟩
  rcases t with ⟨a,b⟩
  obtain ⟨iv,hi⟩ := i; obtain ⟨jv,hj⟩ := j
  change iv<jv at lt
  have diff : (⟨iv,hi⟩ : Fin (n+1)) ≠ ⟨jv,hj⟩ := fun eq => (Nat.ne_of_lt lt) (congrArg Fin.val eq)
  have ii : iv≠n := by omega
  have notBack : iv≠jv+1 := by omega
  by_cases succ : jv=iv+1 <;> by_cases first : iv=0 <;> by_cases last : jv=n <;>
    simp_all [choices,cyclePair,index,adj,step,labels] <;> first | omega | exact matchNext .. | exact matchBack ..
  
def wires (n : Nat) (x : Nat → Bool) : Finset (Wire n) :=
  univ.biUnion (fun c => (choices x c).image (Prod.mk c))

def graph (n : Nat) (x : Nat → Bool) := (wires n x).image pairSet

theorem wireSize (n : Nat) (x : Nat → Bool) : (graph n x).card =
    ∑ c : Col n, if cyclePair c then 2 else 4 := by
  classical
  have dis : ((univ : Finset (Col n)) : Set (Col n)).PairwiseDisjoint
      (fun c => (choices x c).image (Prod.mk c)) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro z hz kz
    obtain ⟨s,_,eq⟩ := mem_image.mp hz
    obtain ⟨t,_,eq'⟩ := mem_image.mp kz
    exact ne (congrArg Prod.fst (eq.trans eq'.symm))
  rw [graph,card_image_of_injective _ embed,wires,card_biUnion dis]
  apply sum_congr rfl
  intro c _
  rw [card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq),number]

theorem wireMem {n} (x : Nat → Bool) (w : Wire n) : w∈wires n x ↔ w.2∈choices x w.1 := by
  rcases w with ⟨c,t⟩
  simp [wires]

theorem graphLegal {n} (x : Nat → Bool) :
    graph n x ⊆ (univ : Finset (Vertex n)).powersetCard 2 := by
  intro e he
  obtain ⟨w,_,rfl⟩ := mem_image.mp he
  have ne : (labels w.1 w.2).1 ≠ (labels w.1 w.2).2 := by
    intro eq
    exact (ne_of_lt (ordered w)) (congrArg Prod.fst eq)
  exact mem_powersetCard.mpr ⟨subset_univ _,Finset.card_pair ne⟩

theorem undirected {n} (big : 2≤n) (x : Nat → Bool) (p q : Vertex n) (dif : p≠q) :
    ({p,q}:Finset (Vertex n)) ∈ graph n x ↔ adj n x p q := by
  constructor
  · intro hit
    obtain ⟨w,mem,eq⟩ := mem_image.mp hit
    have good := (valid big x w.1 w.2).mp ((wireMem x w).mp mem)
    let r := (labels w.1 w.2).1
    let s := (labels w.1 w.2).2
    change ({r,s}:Finset (Vertex n))={p,q} at eq
    have ep : p∈({r,s}:Finset _) := eq.symm ▸ (by simp)
    have eq' : q∈({r,s}:Finset _) := eq.symm ▸ (by simp)
    rcases (show p=r ∨ p=s by simpa using ep) with a|a <;>
      rcases (show q=r ∨ q=s by simpa using eq') with b|b
    · exact False.elim (dif (a.trans b.symm))
    · simpa only [a,b,r,s] using good
    · simpa only [a,b,r,s] using symmetric n x _ _ good
    · exact False.elim (dif (a.trans b.symm))
  · have add (r s : Vertex n) (rs : r.1<s.1) (h : adj n x r s) : ({r,s}:Finset _)∈graph n x := by
      let w : Wire n := (⟨(r.1,s.1),rs⟩,r.2,s.2)
      exact mem_image.mpr ⟨w,(wireMem x w).mpr ((valid big x w.1 w.2).mpr h),rfl⟩
    intro h
    rcases lt_or_gt_of_ne h.1 with lt|gt
    · exact add p q lt h
    · simpa only [pair_comm] using add q p gt (symmetric n x p q h)

theorem cliqueParity {n} (big : 2≤n) (x : Nat → Bool) :
    PEqualNP.CircuitLowerBounds.CliqueWindow.UniformCliqueLayer.clan (graph n x) (n+1)
      ↔ parity x (n+1)=false := by
  rw [← detects n (by omega) x]
  constructor
  · rintro ⟨K,hK,cl⟩
    refine ⟨K,(mem_powersetCard.mp hK).2,?_⟩
    intro p hp q hq dif
    apply (undirected big x p q dif).mp
    exact cl (mem_powersetCard.mpr ⟨insert_subset hp (singleton_subset_iff.mpr hq),card_pair dif⟩)
  · rintro ⟨K,sz,cl⟩
    refine ⟨K,mem_powersetCard.mpr ⟨subset_univ _,sz⟩,?_⟩
    intro e he
    obtain ⟨es,two⟩ := mem_powersetCard.mp he
    obtain ⟨p,q,dif,rfl⟩ := card_eq_two.mp two
    exact (undirected big x p q dif).mpr (cl p (es (by simp)) q (es (by simp)) dif)

end ParityEdges

end PEqualNP.CircuitLowerBounds.CliqueParity
