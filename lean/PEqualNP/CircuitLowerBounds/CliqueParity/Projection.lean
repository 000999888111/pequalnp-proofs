import PEqualNP.CircuitLowerBounds.CliqueParity.Blocks
import PEqualNP.CircuitLowerBounds.CliqueParity.Cycle
import PEqualNP.CircuitLowerBounds.CliqueParity.Guard

namespace PEqualNP.CircuitLowerBounds.CliqueParity

namespace ParityWindow
open Finset ParityBlocks ParityReservoir
open PEqualNP.CircuitLowerBounds.CliqueWindow.WindowParameters
open PEqualNP.CircuitLowerBounds.CliqueWindow.UniformCliqueLayer
open scoped Classical
abbrev Site (u : Nat) := (ParityPairs.Vertex (k u-1) ⊕ Fin ((k u)^2)) ⊕ Board (width u)

theorem siteCount (u : Nat) : Fintype.card (Site u)=4*(k u)^2 := by
  have big := kbig u
  obtain ⟨count,_,_⟩ := roomForFiller u
  simpa [Site,ParityPairs.Vertex,Board,Fintype.card_sum,Fintype.card_prod,Nat.sub_add_cancel (show 1≤k u by omega),Nat.mul_comm 2 (k u)] using count

theorem projection (u : Nat) :
    ∃ guard : E (Fin ((k u)^2)), ∃ filler : E (Board (width u)), ∀ x : Nat → Bool,
      let G := join (join (ParityEdges.graph (k u-1) x) guard) filler
      G∈(edgeSet (Site u)).powersetCard ((4*(k u)^2).choose 2/2) ∧
      ¬ PEqualNP.CircuitLowerBounds.CliqueWindow.ComplementTheta.low (rel G) (k u) ∧
      (clan G (k u) ↔ ParityPairs.parity x (k u)=false) := by
  classical
  let K := k u
  let n := K-1
  let R := width u
  let m := (4*K^2).choose 2/2
  have big : 256≤K := kbig u
  have succ : n+1=K := Nat.sub_add_cancel (by omega)
  have activeCard : Fintype.card (ParityPairs.Vertex n)=2*K := by
    simp [ParityPairs.Vertex,Fintype.card_prod,succ,Nat.mul_comm]
  obtain ⟨guard,gh,high,free⟩ := ParityGuard.existsGuard u
  have guardLegal := (mem_powersetCard.mp gh).1
  let base := ParityEdges.graph n (fun _ => false)
  let c := base.card
  have cost : c≤(2*K).choose 2 := by
    have le := card_le_card (ParityEdges.graphLegal (n:=n) (fun _ => false))
    simpa [c,base,edgeSet,card_powersetCard,activeCard] using le
  have guardCost : guard.card≤(K^2).choose 2 := by
    simpa [edgeSet,card_powersetCard] using card_le_card guardLegal
  obtain ⟨_,cap,low⟩ := roomForFiller u
  change m≤120*(R*R) at cap
  change (2*K).choose 2+(K^2).choose 2≤m at low
  have fits : m-(c+guard.card)≤(reservoir R).card := (Nat.sub_le _ _).trans (cap.trans (ParityReservoir.cap R))
  obtain ⟨filler,sub,fs⟩ := exists_subset_card_eq fits
  refine ⟨guard,filler,?_⟩
  intro x
  let g := ParityEdges.graph n x
  let combo := join (join g guard) filler
  have fl : filler⊆edgeSet (Board R) := sub.trans sdiff_subset
  have gl := ParityEdges.graphLegal (n:=n) x
  have legal := joinLegal _ _ (joinLegal _ _ gl guardLegal) fl
  have sizeG : g.card=c :=
    (ParityEdges.wireSize n x).trans (ParityEdges.wireSize n (fun _ => false)).symm
  have sz : combo.card=m := by
    dsimp only [combo]
    rw [joinSize _ _ (joinLegal _ _ gl guardLegal),joinSize _ _ gl,fs,sizeG]
    omega
  change combo∈(edgeSet (Site u)).powersetCard m ∧ _ ∧ _
  constructor
  · have can : combo ⊆ edgeSet (Site u) := by with_reducible_and_instances exact legal
    have gen {V : Type} [Fintype V] [DecidableEq V] (F : E V) (m : Nat) (h : F⊆edgeSet V) (sz : F.card=m) : F∈(edgeSet V).powersetCard m := mem_powersetCard.mpr ⟨h,sz⟩
    with_reducible_and_instances exact gen combo m can sz
  constructor
  · let f : Fin (K^2) ↪ Site u := ⟨fun i => Sum.inl (Sum.inr i),fun _ _ e => Sum.inr.inj (Sum.inl.inj e)⟩
    apply PEqualNP.CircuitLowerBounds.CliqueWindow.ThetaReserve.liftBlock f (rel combo) (rel guard) (K:ℝ) _ high
    intro a b h
    refine ⟨fun e => h.1 (f.injective e),?_⟩
    exact (leftEdge _ _ _ _).mpr ((rightEdge _ _ _ _).mpr h.2)
  · change clan combo K ↔ _
    unfold combo
    rw [joinClique,joinClique,or_iff_left (noClan R K (by omega) sub),or_iff_left free]
    have dec := ParityEdges.cliqueParity (n:=n) (by dsimp [n]; omega) x
    exact Eq.mp (congrArg (fun z => clan g z ↔ ParityPairs.parity x z=false) succ) dec

end ParityWindow

end PEqualNP.CircuitLowerBounds.CliqueParity
