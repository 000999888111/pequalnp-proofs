import PEqualNP.CircuitLowerBounds.CliqueInnerProduct.Walk
import PEqualNP.CircuitLowerBounds.CliqueInnerProduct.Ports

namespace PEqualNP.CircuitLowerBounds.CliqueInnerProduct
open EdgeBalance97 CliqueBank97 FullCliqueProjection97 PEqualNP.CircuitLowerBounds
open CliqueWindow.UniformCliqueLayer CliqueWindow.WindowParameters
open CliqueParity.ParityBlocks CliqueParity.ParityWindow
open scoped Classical

theorem project (W : Type) [Fintype W] [DecidableEq W] (k t : Nat)
    (room : 4*(t+2)≤k) (wc : Fintype.card W=2*k) :
    ∃ A : Finset (Input t) → Finset (Edge (V:=W)), (∀ e,signed (fun X => e∈A X)) ∧
       ∀ X, clan (graph (A X)) k ↔ (hits X).card%2=1 := by
  have count : Fintype.card (Vertex t)≤k := by
    simpa [Vertex,Slot,State,Fintype.card_prod,Nat.mul_comm,Nat.add_assoc] using room
  obtain ⟨A,sg,ok⟩ := expand (W:=W) k (t+2) (by omega) (by omega) count wc graphOf legalGraph (graphSigns t)
  exact ⟨A,sg,fun X => (ok X).trans (walk X)⟩

theorem high {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (k t edges : Nat) (wc : Fintype.card W=2*k) (room : 4*(t+2)≤k)
    (good : E V → Prop) (G : Finset (Edge (V:=W)) → E V) (sg : signedEdges G)
    (red : ∀ A, G A∈(edgeSet V).powersetCard edges ∧ good (G A) ∧ (clan (G A) k ↔ clan (graph A) k)) :
    ∃ F : Finset (Input t) → E V, signedEdges F ∧
      ∀ X, F X∈(edgeSet V).powersetCard edges ∧ good (F X) ∧ (clan (F X) k ↔ (hits X).card%2=1) := by
  obtain ⟨A,signedA,clique⟩ := project W k t room wc
  exact ⟨fun X => G (A X),fun e => chain A signedA (sg e),fun X =>
    ⟨(red _).1,(red _).2.1,(red _).2.2.trans (clique X)⟩⟩

#print axioms high
end PEqualNP.CircuitLowerBounds.CliqueInnerProduct
