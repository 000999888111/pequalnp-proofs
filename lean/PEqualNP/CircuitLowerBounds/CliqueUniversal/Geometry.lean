import PEqualNP.CircuitLowerBounds.CliqueParity.Literals

namespace EdgeBalance97
open Finset PEqualNP.CircuitLowerBounds.CliqueParity.ParityBlocks
open PEqualNP.CircuitLowerBounds.CliqueWindow.UniformCliqueLayer
open scoped Classical

def signed {I : Type} (p : Finset I → Prop) :=
  (∀ X, p X) ∨ (∀ X, ¬p X) ∨ (∃ i, ∀ X, p X ↔ i∈X) ∨ (∃ i, ∀ X, p X ↔ i∉X)

theorem signedCongr {I : Type} {p q : Finset I → Prop} (eq : ∀ X, p X ↔ q X)
    (a : signed p) : signed q := by
  have same : p=q := funext fun x => propext (eq x)
  exact same ▸ a

def signedEdges {I V : Type} (F : Finset I → E V) := ∀ e, signed (fun X => e∈F X)

theorem constEdges {I V : Type} (g : E V) : signedEdges (fun _ : Finset I => g) := by
  classical
  intro e
  by_cases h : e∈g
  · exact Or.inl (fun _ => h)
  · exact Or.inr (Or.inl (fun _ => h))

private theorem marked {I W : Type} [DecidableEq W] (f : I ↪ W) (X : Finset I) (i : I) :
    f i∈X.image f ↔ i∈X := by
  constructor
  · intro hit
    obtain ⟨j,hj,eq⟩ := mem_image.mp hit
    exact f.injective eq ▸ hj
  · exact mem_image_of_mem f

theorem imageSigned {I W : Type} [DecidableEq W] (f : I ↪ W) (e : W) :
    signed (fun X : Finset I => e∈X.image f) := by
  classical
  by_cases h : ∃ i, f i=e
  · obtain ⟨i,rfl⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨i,fun X => marked f X i⟩))
  · exact Or.inr (Or.inl (fun X hit => by obtain ⟨i,_,eq⟩ := mem_image.mp hit; exact h ⟨i,eq⟩))

theorem liftSigned {I V W : Type} (f : V ↪ W) {F : Finset I → E V} (h : signedEdges F) :
    signedEdges (fun X => lift f (F X)) := by
  classical
  intro e
  by_cases pre : ∃ s : Finset V, s.map f=e
  · obtain ⟨s,rfl⟩ := pre
    exact signedCongr (fun X => (memLift f (F X) s).symm) (h s)
  · exact Or.inr (Or.inl (fun X hit => by obtain ⟨s,_,eq⟩ := mem_map.mp hit; exact pre ⟨s,eq⟩))

theorem joinSigned {I A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B]
    (g : Finset I → E A) (h : Finset I → E B) (sg : signedEdges g) (sh : signedEdges h)
    (lg : ∀ X, g X⊆edgeSet A) : signedEdges (fun X => join (g X) (h X)) := by
  classical
  intro e
  by_cases used : ∃ X, e ∈ lift (.inl : A ↪ A⊕B) (g X)
  · obtain ⟨X,hX⟩ := used
    obtain ⟨s,hs,rfl⟩ := mem_map.mp hX
    have sc := (mem_powersetCard.mp (lg X hs)).2
    obtain ⟨a,ha⟩ := card_pos.mp (show 0<s.card by omega)
    have off (Y) : s.map (.inl : A ↪ A⊕B)∉lift .inr (h Y) := by
      rintro hit
      obtain ⟨t,_,eq⟩ := mem_map.mp hit
      change t.map (.inr : B ↪ A⊕B)=s.map .inl at eq
      have al : Sum.inl a∈s.map (.inl : A ↪ A⊕B) := mem_map.mpr ⟨a,ha,rfl⟩
      rw [←eq] at al
      simp at al
    exact signedCongr (fun Y => (mem_union.trans (or_iff_left (off Y))).symm)
      ((liftSigned (.inl : A ↪ A⊕B) sg) _)
  · have no (X) : e∉lift (.inl : A ↪ A⊕B) (g X) := fun he => used ⟨X,he⟩
    exact signedCongr (fun X => (mem_union.trans (or_iff_right (no X))).symm)
      ((liftSigned (.inr : B ↪ A⊕B) sh) e)

theorem bank {I W : Type} [Fintype I] [DecidableEq W] (H : Finset W)
    (room : Fintype.card I≤H.card) :
    ∃ pad : Finset I → Finset W,
      (∀ X, pad X⊆H ∧ (pad X).card+X.card=H.card) ∧
      ∀ e, signed (fun X => e∈pad X) := by
  classical
  obtain ⟨f⟩ : Nonempty (I ↪ ↥H) := Function.Embedding.nonempty_of_card_le (by simpa using room)
  let tag : I ↪ W := f.trans (Function.Embedding.subtype _)
  have inside (i : I) : tag i∈H := (f i).2
  refine ⟨fun X => H \ X.image tag,?_,?_⟩
  · intro X
    have sub : X.image tag ⊆ H := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact inside i
    exact ⟨sdiff_subset,by rw [card_sdiff_of_subset sub,card_image_of_injective _ tag.injective]; have := card_le_card sub; rw [card_image_of_injective _ tag.injective] at this; omega⟩
  · intro e
    by_cases pre : ∃ i, tag i=e
    · obtain ⟨i,rfl⟩ := pre
      refine Or.inr (Or.inr (Or.inr ⟨i,fun X => ?_⟩))
      simp only [mem_sdiff,inside i,marked tag X i,true_and]
    · have off (X : Finset I) : e∉X.image tag := fun he => by
        obtain ⟨i,_,eq⟩ := mem_image.mp he
        exact pre ⟨i,eq⟩
      by_cases he : e∈H
      · exact Or.inl (fun X => mem_sdiff.mpr ⟨he,off X⟩)
      · exact Or.inr (Or.inl (fun X h => he (mem_sdiff.mp h).1))
#print axioms bank
#print axioms joinSigned
end EdgeBalance97

namespace CliqueBank97
open EdgeBalance97 Finset PEqualNP.CircuitLowerBounds
open CliqueWindow.UniformCliqueLayer CliqueParity.ParityBlocks
open scoped Classical

abbrev Edge {V : Type} [Fintype V] [DecidableEq V] := ↥(edgeSet V)
def graph {V : Type} [Fintype V] [DecidableEq V] (X : Finset (Edge (V:=V))) : E V :=
  X.image Subtype.val

private theorem graphLegal {V : Type} [Fintype V] [DecidableEq V] (X : Finset (Edge (V:=V))) :
    graph X⊆edgeSet V := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact i.2

private theorem graphSigned (V : Type) [Fintype V] [DecidableEq V] :
    signedEdges (graph (V:=V)) :=
  fun e => imageSigned (Function.Embedding.subtype _) e

/-- A reserved graph with enough separate edges compensates every source graph, edge by edge. -/
theorem build (V W B : Type) [Fintype V] [Fintype W] [Fintype B]
    [DecidableEq V] [DecidableEq W] [DecidableEq B]
    (k m : Nat) (guard : E W) (reserve : E B) (legalG : guard⊆edgeSet W)
    (legalR : reserve⊆edgeSet B) (noG : ¬clan guard k)
    (noR : ∀ H⊆reserve, ¬clan H k) (high : ¬CliqueWindow.ComplementTheta.low (rel guard) k)
    (enough : (edgeSet V).card+guard.card≤m) (room : m-guard.card≤reserve.card) :
    ∃ F : Finset (Edge (V:=V)) → E ((V⊕W)⊕B), signedEdges F ∧
    ∀ X, F X∈(edgeSet ((V⊕W)⊕B)).powersetCard m ∧
      ¬CliqueWindow.ComplementTheta.low (rel (F X)) k ∧ (clan (F X) k ↔ clan (graph X) k) := by
  classical
  obtain ⟨H,sub,sz⟩ := exists_subset_card_eq room
  have capacity : Fintype.card (Edge (V:=V))≤H.card := by
    rw [Fintype.card_coe,sz]
    omega
  obtain ⟨pad,padSize,signs⟩ := bank (I:=Edge (V:=V)) H capacity
  let F (X : Finset (Edge (V:=V))) := join (join (graph X) guard) (pad X)
  have firstLegal (X : Finset (Edge (V:=V))) := joinLegal _ _ (graphLegal X) legalG
  have firstSigned := joinSigned (graph (V:=V)) (fun _ => guard) (graphSigned V) (constEdges guard) graphLegal
  refine ⟨F,joinSigned _ _ firstSigned signs firstLegal,?_⟩
  intro X
  have bankLegal := (padSize X).1.trans (sub.trans legalR)
  have equal : (graph X).card=X.card := card_image_of_injective _ Subtype.val_injective
  have total : (F X).card=m := by
    dsimp only [F]
    rw [joinSize _ _ (firstLegal X),joinSize _ _ (graphLegal X),equal]
    have count := (padSize X).2
    omega
  refine ⟨mem_powersetCard.mpr ⟨joinLegal _ _ (firstLegal X) bankLegal,total⟩,?_,?_⟩
  · let f : W ↪ ((V⊕W)⊕B) := ⟨fun i => Sum.inl (Sum.inr i),fun _ _ e => Sum.inr.inj (Sum.inl.inj e)⟩
    apply CliqueWindow.ThetaReserve.liftBlock f (rel (F X)) (rel guard) (k:ℝ) _ high
    intro a b hab
    refine ⟨fun e => hab.1 (f.injective e),?_⟩
    exact (leftEdge _ _ _ _).mpr ((rightEdge _ _ _ _).mpr hab.2)
  · simp only [F,joinClique,or_iff_left (noR _ ((padSize X).1.trans sub)),or_iff_left noG]
#print axioms build
end CliqueBank97

namespace FullCliqueProjection97
open Finset CliqueBank97 EdgeBalance97 PEqualNP.CircuitLowerBounds
open CliqueWindow.UniformCliqueLayer CliqueWindow.WindowParameters
open CliqueParity.ParityBlocks CliqueParity.ParityReservoir CliqueParity.ParityWindow
open scoped Classical

abbrev Active (u : Nat) := CliqueParity.ParityPairs.Vertex (k u-1)

theorem activeCard (u : Nat) : Fintype.card (Active u)=2*k u := by
  have pos := kbig u
  simp [Active,CliqueParity.ParityPairs.Vertex,Fintype.card_prod,
    Nat.sub_add_cancel (show 1≤k u by omega),Nat.mul_comm]

/-- All edge subsets of the source occur, while every target has exactly half of its edges. -/
theorem universal (u : Nat) :
    ∃ F : Finset (Edge (V:=Active u)) → E (Site u), signedEdges F ∧
      ∀ X, F X∈(edgeSet (Site u)).powersetCard ((4*(k u)^2).choose 2/2) ∧
        ¬CliqueWindow.ComplementTheta.low (rel (F X)) (k u) ∧
        (clan (F X) (k u) ↔ clan (graph X) (k u)) := by
  obtain ⟨guard,gh,high,free⟩ := CliqueParity.ParityGuard.existsGuard u
  have gl := (mem_powersetCard.mp gh).1
  have guardCost : guard.card≤((k u)^2).choose 2 := by
    simpa [edgeSet,card_powersetCard] using card_le_card gl
  have size : (edgeSet (Active u)).card=(2*k u).choose 2 := by
    simp [edgeSet,card_powersetCard,activeCard u]
  obtain ⟨_,room,need⟩ := roomForFiller u
  let m := (4*(k u)^2).choose 2/2
  have g : (edgeSet (Active u)).card+guard.card≤m := by
    rw [size]
    exact (Nat.add_le_add_left guardCost _).trans need
  have h : m-guard.card≤(reservoir (width u)).card :=
    (Nat.sub_le _ _).trans (room.trans (cap (width u)))
  have big := kbig u
  with_reducible_and_instances exact (build (Active u) (Fin ((k u)^2)) (Board (width u))
    (k u) m guard (reservoir (width u)) gl sdiff_subset free
    (fun H sub => noClan _ _ (by omega) sub) high g h)

#print axioms activeCard
#print axioms universal
end FullCliqueProjection97
