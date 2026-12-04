import PEqualNP.CircuitLowerBounds.RegularClique.Walk
import PEqualNP.CircuitLowerBounds.RegularClique.Padding

namespace PEqualNP.CircuitLowerBounds.RegularClique.Reduction
open Finset PEqualNP.CircuitLowerBounds.RegularClique.Transition PEqualNP.CircuitLowerBounds.RegularClique.Cycle
open scoped Classical

noncomputable def degree {V : Type} [Fintype V] (R : V → V → Prop) (u : V) : ℤ :=
  ∑ v, if R u v then 1 else 0

theorem nextBij {L : Nat} : Function.Bijective (next (L:=L)) := by
  apply Finite.injective_iff_bijective.mp
  intro i j eq
  apply Fin.ext
  have h := congrArg Fin.val eq
  unfold next at h
  split at h <;> split at h <;> dsimp at h <;> omega

theorem nextNe {L : Nat} (hL : 1<L) (i : Fin L) : next i ≠ i := by
  intro eq
  have h := congrArg Fin.val eq
  unfold next at h
  split at h <;> dsimp at h <;> omega

theorem perm {L : Nat} (x y : Nat → Bool) (i : Fin L) : Function.Bijective (advance x y i) := by
  have injStep : Function.Injective (step x y i) := by
    unfold step
    split
    · exact (show Function.Involutive (a (x (i.val/4))) from fun s => (perms _ s).1).injective
    · exact (show Function.Involutive (b (y (i.val/4))) from fun s => (perms _ s).2.1).injective
  apply Finite.injective_iff_bijective.mp
  intro s t eq
  unfold advance at eq
  split at eq
  · exact injStep eq
  · exact injStep ((show Function.Involutive twist from fun z => (perms false z).2.2).injective eq)

theorem degreeCore {L : Nat} (hL : 2<L) (x y : Nat → Bool) (u : Fin L × State) :
    degree (rel x y) u=4*(L:ℤ)-10 := by
  classical
  obtain ⟨p,hp⟩ := nextBij.2 u.1
  have hpne : p≠u.1 := fun e => nextNe (by omega) p (hp.trans e.symm)
  have hnne := nextNe (by omega) u.1
  have hnp : next u.1≠p := noTwoCycle hL p u.1 hp
  let c := fun j : Fin L => ∑ s : State, if rel x y u (j,s) then (1:ℤ) else 0
  change (∑ v : Fin L × State, if rel x y u v then (1:ℤ) else 0)=_
  rw [Fintype.sum_prod_type]
  change (∑ j, c j)=_
  suffices (∑ j, c j)=4*(Fintype.card (Fin L):ℤ)-10 by simpa only [Fintype.card_fin] using this
  apply PEqualNP.CircuitLowerBounds.RegularClique.BlockDesign.coreSum u.1 p (next u.1)
  intro j
  have pred (j : Fin L) : next j=u.1 ↔ p=j :=
    ⟨fun h => nextBij.1 (hp.trans h.symm),fun e => e ▸ hp⟩
  have single (a : State) : (univ.filter (fun v : State => v=a)).card=1 := by
    have e : univ.filter (fun v : State => v=a)={a} := by ext; simp
    rw [e,card_singleton]
  by_cases self : u.1=j
  · subst j
    simp [c,rel,hpne,hnne]
  by_cases forward : next u.1=j
  · have back : p≠j := by intro eq; exact hnp (forward.trans eq.symm)
    simp [c,rel,self,forward,pred,back,single]
  by_cases back : p=j
  · obtain ⟨s,hs⟩ := (perm x y j).2 u.2
    have unique (t : State) : u.2=advance x y j t ↔ t=s :=
      ⟨fun e => (perm x y j).1 (e.symm.trans hs.symm),fun e => e.symm ▸ hs.symm⟩
    simp [c,rel,self,forward,pred,back,unique,single]
  · simp [c,rel,self,forward,pred,back,State]

#print axioms degreeCore
end PEqualNP.CircuitLowerBounds.RegularClique.Reduction

namespace PEqualNP.CircuitLowerBounds.RegularClique.Reduction
open Finset PEqualNP.CircuitLowerBounds.RegularClique.Padding
open scoped Classical

theorem crossIn {m} (v : Block m) :
    (∑ u : Block m, if cross u (some v) then (1:ℤ) else 0)=10 := by
  rcases v with ⟨i,j⟩
  rw [Fintype.sum_prod_type]
  have inner (c : Fin m) :
      (∑ a : Fin 16, if cross (c,a) (some (i,j)) then (1:ℤ) else 0) = if i=c then 10 else 0 := by
    by_cases h : i=c
    · simp [cross,h,(localCounts j).2.1]
    · simp [cross,h]
  simp_rw [inner]
  simp

theorem ordinaryOut {m} (v : Block m) :
    (∑ w : Outside m, if outEdge (some v) w then (1:ℤ) else 0)=16*(m:ℤ)-10 := by
  rcases v with ⟨i,a⟩
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  have inner (j : Fin m) :
      (∑ b : Fin 16, if outEdge (some (i,a)) (some (j,b)) then (1:ℤ) else 0) =
        16 - (if i=j then 11 else 0) := by
    by_cases h : i=j
    · simp [outEdge,h,(localCounts a).2.2]
    · simp [outEdge,h]
  simp_rw [inner]
  simp [outEdge,sum_sub_distrib]; ring

theorem degreeFull {m : ℕ} (R : Block m → Block m → Prop)
    (reg : ∀ a, degree R a=16*(m:ℤ)-10) :
    ∀ v, degree (full R) v=16*(m:ℤ) := by
  intro v
  unfold degree
  rw [Fintype.sum_sum_type]
  rcases v with a|(_|a)
  · change degree R a + (∑ w : Outside m, if cross a w then (1:ℤ) else 0)=_
    rw [reg,sum_boole,crossRight]
    ring
  · have none (v : Block m) : ¬cross v none := by rcases v with ⟨i,j⟩; simp [cross]
    change (∑ v : Block m, if cross v Option.none then (1:ℤ) else 0) + (∑ w : Outside m, if outEdge Option.none w then (1:ℤ) else 0)=_
    rw [Fintype.sum_option]
    simp [none,outEdge,Block,mul_comm]
  · change (∑ u : Block m, if cross u (some a) then (1:ℤ) else 0) + _=_
    rw [crossIn]
    change 10 + (∑ w : Outside m, if outEdge (some a) w then (1:ℤ) else 0)=_
    rw [ordinaryOut]; ring
#print axioms degreeFull
end PEqualNP.CircuitLowerBounds.RegularClique.Reduction

namespace PEqualNP.CircuitLowerBounds.RegularClique.Reduction
open Finset PEqualNP.CircuitLowerBounds EdgeBalance97
open CliqueWindow.UniformCliqueLayer CliqueParity.ParityBlocks
open scoped Classical

theorem incidence {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (sym : ∀ a b, R a b → R b a) (irr : ∀ a, ¬R a a) (a : V) :
    (((PEqualNP.CircuitLowerBounds.CliqueInnerProduct.make R).filter (fun e => a∈e)).card : ℤ)=degree R a := by
  classical
  let neighbors := univ.filter (R a)
  have mapEq : (PEqualNP.CircuitLowerBounds.CliqueInnerProduct.make R).filter (fun e => a∈e) = neighbors.image (fun b => {a,b}) := by
    ext e
    constructor
    · intro h
      obtain ⟨mem,ha⟩ := mem_filter.mp h
      have htwo := (mem_powersetCard.mp (mem_filter.mp mem).1).2
      obtain ⟨b,c,ne,rfl⟩ := card_eq_two.mp htwo
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact mem_image.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,(PEqualNP.CircuitLowerBounds.CliqueInnerProduct.pair sym _ _ ne).mp mem⟩,rfl⟩
      · exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,sym _ _ ((PEqualNP.CircuitLowerBounds.CliqueInnerProduct.pair sym _ _ ne).mp mem)⟩,pair_comm _ _⟩
    · intro h
      obtain ⟨b,mem,rfl⟩ := mem_image.mp h
      have on := (mem_filter.mp mem).2
      have ne : a≠b := fun e => irr a (e ▸ on)
      exact mem_filter.mpr ⟨(PEqualNP.CircuitLowerBounds.CliqueInnerProduct.pair sym _ _ ne).mpr on,by simp⟩
  have inj : Set.InjOn (fun b : V => ({a,b}:Finset V)) neighbors := by
    intro b hb c hc eq
    change ({a,b}:Finset V)={a,c} at eq
    have mem : b∈({a,c}:Finset V) := by rw [←eq]; simp
    rcases mem_insert.mp mem with hx|hx
    · subst b; exact (irr a (mem_filter.mp hb).2).elim
    · exact mem_singleton.mp hx
  rw [mapEq,card_image_of_injOn inj]
  simp [degree,neighbors]

theorem handshake {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (sym : ∀ a b, R a b → R b a) (irr : ∀ a, ¬R a a) (d : ℤ)
    (reg : ∀ a, degree R a=d) :
    2*((PEqualNP.CircuitLowerBounds.CliqueInnerProduct.make R).card:ℤ)=(Fintype.card V:ℤ)*d := by
  classical
  let G := PEqualNP.CircuitLowerBounds.CliqueInnerProduct.make R
  have inc : ∀ v : V, (∑ e ∈ G, if v∈e then (1:ℤ) else 0)=d := by
    intro v
    rw [sum_boole,incidence _ sym irr,reg]
  have two (e : Finset V) (he : e∈G) :
      (∑ v : V, if v∈e then (1:ℤ) else 0)=2 := by
    rw [sum_boole]
    have eq : univ.filter (fun v => v∈e)=e := by ext; simp
    rw [eq,(mem_powersetCard.mp (mem_filter.mp he).1).2]
    rfl
  have both : (∑ v : V, ∑ e ∈ G, if v∈e then (1:ℤ) else 0)=Fintype.card V*d := by simp_rw [inc]; simp
  rw [sum_comm] at both
  rw [sum_congr rfl two] at both
  simpa [G,mul_comm] using both

theorem completeMake {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop)
    (sym : ∀ a b, R a b → R b a) (k : Nat) :
    clan (PEqualNP.CircuitLowerBounds.CliqueInnerProduct.make R) k ↔ ∃ S : Finset V, S.card=k ∧ PEqualNP.CircuitLowerBounds.RegularClique.Mixed.completeOn R S := by
  rw [pairClique]
  constructor
  · rintro ⟨S,sz,h⟩
    exact ⟨S,sz,fun a ha b hb ne => (PEqualNP.CircuitLowerBounds.CliqueInnerProduct.pair sym a b ne).mp (h a ha b hb ne)⟩
  · rintro ⟨S,sz,h⟩
    exact ⟨S,sz,fun a ha b hb ne => (PEqualNP.CircuitLowerBounds.CliqueInnerProduct.pair sym a b ne).mpr (h a ha b hb ne)⟩

theorem renameComplete {V W : Type} [DecidableEq V] [DecidableEq W]
    (f : V ≃ W) (R : W → W → Prop) (k : Nat) :
    (∃ S : Finset V, S.card=k ∧ PEqualNP.CircuitLowerBounds.RegularClique.Mixed.completeOn (fun a b => R (f a) (f b)) S) ↔
      ∃ S : Finset W, S.card=k ∧ PEqualNP.CircuitLowerBounds.RegularClique.Mixed.completeOn R S := by
  constructor
  · rintro ⟨S,sz,h⟩
    refine ⟨S.map f.toEmbedding,by simpa using sz,?_⟩
    intro a ha b hb ne
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    exact h i hi j hj (fun eq => ne (congrArg f eq))
  · rintro ⟨S,sz,h⟩
    refine ⟨S.map f.symm.toEmbedding,by simpa using sz,?_⟩
    intro a ha b hb ne
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    simpa using h i hi j hj (fun eq => ne (congrArg f.symm eq))

#print axioms handshake
end PEqualNP.CircuitLowerBounds.RegularClique.Reduction
