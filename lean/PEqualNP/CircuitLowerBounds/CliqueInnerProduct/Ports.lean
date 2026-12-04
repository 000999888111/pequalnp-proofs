import PEqualNP.CircuitLowerBounds.CliqueInnerProduct.Slots

namespace PEqualNP.CircuitLowerBounds.CliqueInnerProduct
open Finset PEqualNP.CircuitLowerBounds EdgeBalance97 CliqueBank97
open CliqueWindow.UniformCliqueLayer CliqueParity.ParityBlocks
open scoped Classical

theorem rename {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : V ≃ W) (G : E V) (k : Nat) : clan (lift f.toEmbedding G) k ↔ clan G k := by
  rw [pairClique,pairClique]
  constructor
  · rintro ⟨S,size,cl⟩
    refine ⟨S.map f.symm.toEmbedding,by simpa using size,?_⟩
    intro a ha b hb ne
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    apply (memLift f.toEmbedding G _).mp
    simpa using cl i hi j hj (fun eq => ne (congrArg f.symm eq))
  · rintro ⟨S,size,cl⟩
    refine ⟨S.map f.toEmbedding,by simpa using size,?_⟩
    intro a ha b hb ne
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    simpa using (memLift f.toEmbedding G _).mpr (cl i hi j hj (fun h => ne (congrArg f h)))

theorem transport {V W Z : Type} [Fintype V] [Fintype W] [Fintype Z]
    [DecidableEq V] [DecidableEq W] [DecidableEq Z] (k h : Nat) (f : W ≃ Z)
    (pad : E V → E W) (ok : ∀ G, pad G⊆edgeSet W ∧ (clan (pad G) h ↔ clan G k))
    (lit : ∀ e, (∀ G, e∈pad G) ∨ (∀ G, e∉pad G) ∨ (∃ z, ∀ G, e∈pad G ↔ z∈G)) :
    ∃ F : E V → E Z, (∀ G, F G⊆edgeSet Z ∧ (clan (F G) h ↔ clan G k)) ∧
      ∀ e, (∀ G, e∈F G) ∨ (∀ G, e∉F G) ∨ (∃ z, ∀ G, e∈F G ↔ z∈G) := by
  refine ⟨fun G => lift f.toEmbedding (pad G),?_,?_⟩
  · intro G
    exact ⟨liftLegal _ _ (ok G).1,(rename f (pad G) h).trans (ok G).2⟩
  · intro e
    let z := e.map f.symm.toEmbedding
    have image : z.map f.toEmbedding=e := by ext i; simp [z]
    have eq (G) : e∈lift f.toEmbedding (pad G) ↔ z∈pad G := image ▸ memLift f.toEmbedding (pad G) z
    rcases lit z with yes|no|⟨a,wire⟩
    · exact Or.inl (fun G => (eq G).2 (yes G))
    · exact Or.inr (Or.inl (fun G he => no G ((eq G).1 he)))
    · exact Or.inr (Or.inr ⟨a,fun G => (eq G).trans (wire G)⟩)

theorem negate {I : Type} {p : Finset I → Prop} (hp : signed p) : signed (fun X => ¬p X) := by
  classical
  rcases hp with yes|no|⟨a,q⟩|⟨a,q⟩
  · exact Or.inr (Or.inl (fun X h => h (yes X)))
  · exact Or.inl no
  · exact Or.inr (Or.inr (Or.inr ⟨a,fun X => not_congr (q X)⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨a,fun X => by simpa using not_congr (q X)⟩))

theorem chain {I A : Type} {p : Finset A → Prop} (F : Finset I → Finset A)
    (raw : ∀ a,signed (fun X => a∈F X)) (sg : signed p) : signed (fun X => p (F X)) := by
  rcases sg with yes|no|⟨a,q⟩|⟨a,q⟩
  · exact Or.inl (fun X => yes (F X))
  · exact Or.inr (Or.inl (fun X => no (F X)))
  · exact signedCongr (fun X => (q (F X)).symm) (raw a)
  · exact signedCongr (fun X => (q (F X)).symm) (negate (raw a))

noncomputable def ports {W : Type} [Fintype W] [DecidableEq W] (G : E W) :=
  (univ : Finset (Edge (V:=W))).filter (fun e => e.val∈G)
theorem readPorts {W : Type} [Fintype W] [DecidableEq W] (G : E W) (e : Edge (V:=W)) :
    e∈ports G ↔ e.val∈G := by simp [ports]
theorem asGraph {W : Type} [Fintype W] [DecidableEq W] (G : E W) (legal : G⊆edgeSet W) : graph (ports G)=G := by
  ext e
  constructor
  · intro he
    obtain ⟨j,h,rfl⟩ := mem_image.mp he
    exact (readPorts G j).mp h
  · intro h
    exact mem_image.mpr ⟨⟨e,legal h⟩,(readPorts _ _).mpr h,rfl⟩

theorem expand {I V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (k q : Nat) (small : q≤k) (two : 2≤q) (room : Fintype.card V≤k) (wc : Fintype.card W=2*k)
    (G : Finset I → E V) (legal : ∀ X,G X⊆edgeSet V) (sg : signedEdges G) :
    ∃ A : Finset I → Finset (Edge (V:=W)), (∀ e,signed (fun X => e∈A X)) ∧
      ∀ X, clan (graph (A X)) k ↔ clan (G X) q := by
  let B := Fin (k-Fintype.card V)
  let Z := V⊕B
  let H (X : Finset I) := join (G X) (∅ : E B)
  have zh : Fintype.card Z=k := by simp [Z,B]; omega
  have hs : signedEdges H := joinSigned G (fun _ => ∅) sg (constEdges (∅ : E B)) legal
  have hc (X) : clan (H X) q ↔ clan (G X) q := by
    exact (joinClique (G X) (∅ : E B) q).trans (or_iff_left (HalfCliquePadding97.emptyFree two))
  let P := (Z⊕Fin (k-q))⊕Fin q
  let eqP : DecidableEq P := inferInstanceAs (DecidableEq ((Z⊕Fin (k-q))⊕Fin q))
  obtain ⟨pad,size,ok,lit⟩ := HalfCliquePadding97.pad k q small (two.trans small) zh
  let f : P ≃ W := Fintype.equivOfCardEq (size.trans wc.symm)
  obtain ⟨T,good,wires⟩ := @transport Z P W _ _ _ _ eqP _ q k f pad ok lit
  refine ⟨fun X => ports (T (H X)),?_,?_⟩
  · intro e
    refine signedCongr (fun X => (readPorts (T (H X)) e).symm) ?_
    rcases wires e.val with yes|no|⟨z,h⟩
    · exact Or.inl (fun X => yes (H X))
    · exact Or.inr (Or.inl (fun X => no (H X)))
    · exact signedCongr (fun X => (h (H X)).symm) (hs z)
  · intro X
    rw [asGraph _ (good _).1]
    exact (good (H X)).2.trans (hc X)

#print axioms expand
end PEqualNP.CircuitLowerBounds.CliqueInnerProduct
