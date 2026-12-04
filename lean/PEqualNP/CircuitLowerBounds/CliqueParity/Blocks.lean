import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import PEqualNP.CircuitLowerBounds.CliqueWindow.Exponential
import PEqualNP.CircuitLowerBounds.CliqueWindow.GraphDefinitions

namespace PEqualNP.CircuitLowerBounds.CliqueParity

namespace ParityBlocks
open Finset
open PEqualNP.CircuitLowerBounds.CliqueWindow.UniformCliqueLayer
open scoped Classical
abbrev E (V : Type) := Finset (Finset V)
variable {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]

def lift {V W : Type} (f : V ↪ W) (G : E V) := G.map (mapEmbedding f).toEmbedding
def join (G : E A) (H : E B) : E (A ⊕ B) := lift .inl G ∪ lift .inr H

theorem memLift {V W : Type} (f : V ↪ W) (g : E V) (e : Finset V) :
    e.map f ∈ lift f g ↔ e∈g := by
  exact mem_map' (mapEmbedding f).toEmbedding

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] in
private theorem leftOnly (s : Finset (A⊕B)) (G : E A) (h : s ∈ lift .inl G) :
    ∀ b : B, Sum.inr b ∉ s := by
  obtain ⟨e,_,rfl⟩ := mem_map.mp h
  intro b; change Sum.inr b ∉ e.map .inl
  simp
omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] in
private theorem rightOnly (s : Finset (A⊕B)) (H : E B) (h : s ∈ lift .inr H) :
    ∀ a : A, Sum.inl a ∉ s := by
  obtain ⟨e,_,rfl⟩ := mem_map.mp h
  intro a; change Sum.inl a ∉ e.map .inr
  simp

omit [Fintype A] [Fintype B] in
theorem leftEdge (g : E A) (h : E B) (a b : A) :
    ({Sum.inl a,Sum.inl b}:Finset (A⊕B))∈join g h ↔ {a,b}∈g := by
  have eq : ({a,b}:Finset A).map (.inl : A ↪ A⊕B) = {Sum.inl a,Sum.inl b} := by simp
  rw [join,mem_union,←eq,(memLift _ _ _)]
  exact or_iff_left (fun v => rightOnly _ h v a (by simp))
omit [Fintype A] [Fintype B] in
theorem rightEdge (g : E A) (h : E B) (a b : B) :
    ({Sum.inr a,Sum.inr b}:Finset (A⊕B))∈join g h ↔ {a,b}∈h := by
  have eq : ({a,b}:Finset B).map (.inr : B ↪ A⊕B) = {Sum.inr a,Sum.inr b} := by simp
  rw [join,mem_union,←eq,(memLift _ _ _)]
  exact or_iff_right (fun v => leftOnly _ g v a (by simp))
omit [Fintype A] [Fintype B] in
theorem cross (g : E A) (h : E B) (a : A) (b : B) :
    ({Sum.inl a,Sum.inr b}:Finset (A⊕B))∉join g h := by
  intro e
  rcases mem_union.mp e with l|r
  · exact leftOnly _ g l b (by simp)
  · exact rightOnly _ h r a (by simp)

theorem pairClique {V : Type} [DecidableEq V] [Fintype V] (g : E V) (k : Nat) :
    clan g k ↔ ∃ S : Finset V, S.card=k ∧ ∀ a∈S, ∀ b∈S, a≠b → {a,b}∈g := by
  constructor
  · rintro ⟨S,s,cl⟩
    refine ⟨S,(mem_powersetCard.mp s).2,fun a ha b hb ne => ?_⟩
    exact cl (mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr hb),card_pair ne⟩)
  · rintro ⟨S,sz,cl⟩
    refine ⟨S,mem_powersetCard.mpr ⟨subset_univ _,sz⟩,?_⟩
    intro e he
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp he
    obtain ⟨p,q,dif,rfl⟩ := card_eq_two.mp sz
    exact cl p (sub (by simp)) q (sub (by simp)) dif

theorem joinClique (g : E A) (h : E B) (k : Nat) :
    clan (join g h) k ↔ clan g k ∨ clan h k := by
  simp only [pairClique]
  constructor
  · rintro ⟨S,size,cl⟩
    have card := card_toLeft_add_card_toRight (u:=S)
    by_cases empty : S.toLeft=∅
    · right
      refine ⟨S.toRight,by simp_all,?_⟩
      intro p hp q hq dif
      exact (rightEdge g h p q).mp (cl _ (mem_toRight.mp hp) _ (mem_toRight.mp hq) (by simpa using dif))
    · obtain ⟨a,al⟩ := nonempty_iff_ne_empty.mpr empty
      have none : S.toRight=∅ := eq_empty_iff_forall_notMem.mpr (fun b br =>
        cross g h a b (cl _ (mem_toLeft.mp al) _ (mem_toRight.mp br) (by simp)))
      left
      refine ⟨S.toLeft,by simp_all,?_⟩
      intro p hp q hq dif
      exact (leftEdge g h p q).mp (cl _ (mem_toLeft.mp hp) _ (mem_toLeft.mp hq) (by simpa using dif))
  · rintro (⟨S,sz,cl⟩|⟨S,sz,cl⟩)
    · refine ⟨S.map .inl,by simpa,?_⟩
      rintro _ hp _ hq dif
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hp
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hq
      exact (leftEdge g h a b).mpr (cl a ha b hb (fun e => dif (congrArg Sum.inl e)))
    · refine ⟨S.map .inr,by simpa,?_⟩
      rintro _ hp _ hq dif
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hp
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hq
      exact (rightEdge g h a b).mpr (cl a ha b hb (fun e => dif (congrArg Sum.inr e)))

theorem liftLegal {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) (g : E V) (legal : g⊆edgeSet V) : lift f g ⊆ edgeSet W := by
  intro e he
  obtain ⟨s,hs,rfl⟩ := mem_map.mp he
  exact mem_powersetCard.mpr ⟨subset_univ _,(card_map f).trans (mem_powersetCard.mp (legal hs)).2⟩

theorem joinLegal (g : E A) (h : E B) (ga : g⊆edgeSet A) (hb : h⊆edgeSet B) :
    join g h⊆edgeSet (A⊕B) := union_subset (liftLegal _ _ ga) (liftLegal _ _ hb)

omit [Fintype B] in
theorem joinSize (g : E A) (h : E B) (ga : g⊆edgeSet A) : (join g h).card=g.card+h.card := by
  have dis : Disjoint (lift (.inl : A ↪ A⊕B) g) (lift .inr h) := by
    apply disjoint_left.mpr
    intro e ea eb
    obtain ⟨s,hs,rfl⟩ := mem_map.mp ea
    have two := (mem_powersetCard.mp (ga hs)).2
    obtain ⟨a,ha⟩ := card_pos.mp (show 0<s.card by omega)
    exact rightOnly _ h eb a (mem_map.mpr ⟨a,ha,rfl⟩)
  rw [join,card_union_of_disjoint dis]
  simp [lift]

end ParityBlocks

namespace ParityReservoir
open Finset ParityBlocks
open PEqualNP.CircuitLowerBounds.CliqueWindow.UniformCliqueLayer
open PEqualNP.CircuitLowerBounds.CliqueWindow.WindowParameters
open scoped Classical
abbrev Board (r : Nat) := Fin 16 × Fin r
def colorClass (r : Nat) (i : Fin 16) : Finset (Board r) := univ.image (Prod.mk i)
def reservoir (r : Nat) := edgeSet (Board r) \ univ.biUnion (fun i : Fin 16 => (colorClass r i).powersetCard 2)

theorem cap (r : Nat) : 120*(r*r)≤(reservoir r).card := by
  classical
  have rc (i : Fin 16) : (colorClass r i).card=r := by
    have inj : Function.Injective (fun t : Fin r => (i,t)) := fun _ _ eq => congrArg Prod.snd eq
    simp [colorClass,card_image_of_injective _ inj]
  have removed : (univ.biUnion (fun i : Fin 16 => (colorClass r i).powersetCard 2)).card≤16*r.choose 2 := calc
    _ ≤ ∑ i : Fin 16, ((colorClass r i).powersetCard 2).card := card_biUnion_le
    _ = _ := by simp [card_powersetCard,rc]
  have total : (edgeSet (Board r)).card=(16*r).choose 2 := by simp [edgeSet,card_powersetCard,Fintype.card_prod]
  have cnt := le_card_sdiff (univ.biUnion (fun i : Fin 16 => (colorClass r i).powersetCard 2)) (edgeSet (Board r))
  rw [total] at cnt
  have twice (s : Nat) : 2*s.choose 2=s*(s-1) := by
    cases s with
    | zero => decide
    | succ t => simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq t 1).symm
  have a := twice (16*r)
  have b := twice r
  have eq : (16*r).choose 2=120*(r*r)+16*r.choose 2 := by
    cases r with
    | zero => decide
    | succ z =>
      rw [show 16*(z+1)-1=16*z+15 by omega] at a
      simp only [Nat.add_one_sub_one] at b
      nlinarith
  unfold reservoir
  omega

theorem noClan (r k : Nat) (large : 16<k) {h : E (Board r)} (sub : h⊆reservoir r) : ¬clan h k := by
  classical
  rintro ⟨S,hS,cl⟩
  have size := (mem_powersetCard.mp hS).2
  have inj : Set.InjOn Prod.fst (S : Set (Board r)) := by
    intro a ha b hb eq
    by_contra ne
    have pair := sub (cl (mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr hb),card_pair ne⟩))
    apply (mem_sdiff.mp pair).2
    apply mem_biUnion.mpr
    refine ⟨a.1,mem_univ _,mem_powersetCard.mpr ⟨insert_subset ?_ (singleton_subset_iff.mpr ?_),card_pair ne⟩⟩
    · exact mem_image.mpr ⟨a.2,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨b.2,mem_univ _,by rw [eq]⟩
  have bound := card_le_univ (S.image Prod.fst)
  rw [card_image_of_injOn inj,Fintype.card_fin,size] at bound
  omega

def width (u : Nat) := 2^(u+4)*(3*k u-2)

theorem roomForFiller (u : Nat) :
    2*k u+(k u)^2+16*width u=4*(k u)^2 ∧
    (4*(k u)^2).choose 2/2 ≤ 120*(width u*width u) ∧
    (2*k u).choose 2 + ((k u)^2).choose 2 ≤ (4*(k u)^2).choose 2/2 := by
  let K := k u
  let D := K^2
  let R := width u
  have large : 256≤K := kbig u
  have fact : K = 16*2^(u+4) := by
    dsimp [K,k]
    rw [show u+8=4+(u+4) by omega,Nat.pow_add]
  have a : 16*R+2*K=3*D := by
    calc 16*R+2*K = K*(3*K-2)+2*K := by unfold R width; rw [←Nat.mul_assoc,←fact]
         _ = K*((3*K-2)+2) := by ring
         _ = 3*D := by rw [Nat.sub_add_cancel (show 2≤3*K by omega)]; dsimp [D]; ring
  have lower : 32*K≤D := by dsimp [D]; nlinarith
  have ratio : 11*D≤60*R := by omega
  have sq := Nat.mul_self_le_mul_self ratio
  have size : (4*D).choose 2/2 = D*(4*D-1) := by
    rw [Nat.choose_two_right,Nat.div_div_eq_div_mul]
    have e : 4*D*(4*D-1)=(D*(4*D-1))*4 := by ring
    rw [e,Nat.mul_div_cancel _ (by decide : 0<2*2)]
  have up := Nat.mul_le_mul_left D (Nat.sub_le (4*D) 1)
  have lo := Nat.mul_le_mul_left D (show 3*D≤4*D-1 by omega)
  have ea := Nat.choose_le_pow (2*K) 2
  have eb := Nat.choose_le_pow D 2
  change 2*K+D+16*R=4*D ∧ _≤120*(R*R) ∧ _≤_
  change 2*K+D+16*R=4*D ∧ (4*D).choose 2/2≤120*(R*R) ∧ (2*K).choose 2+D.choose 2≤(4*D).choose 2/2
  rw [size]
  have ds : (2*K)^2=4*D := by dsimp [D]; ring
  rw [ds] at ea
  refine ⟨by omega,by nlinarith,?_⟩
  have dpos : 2≤D := by omega
  nlinarith [Nat.mul_le_mul_left D dpos]

end ParityReservoir

end PEqualNP.CircuitLowerBounds.CliqueParity
