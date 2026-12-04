import PEqualNP.CircuitLowerBounds.CliqueUniversal.Geometry

namespace HalfCliquePadding97
open EdgeBalance97 Finset PEqualNP.CircuitLowerBounds
open CliqueWindow.UniformCliqueLayer CliqueParity.ParityBlocks
open scoped Classical

def boost {V : Type} [Fintype V] [DecidableEq V] (b : Nat) (G : E V) : E (V⊕Fin b) :=
  (edgeSet (V⊕Fin b)).filter (fun e => e.toLeft.card<2 ∨ e.toLeft∈G)

private theorem leftPair {V : Type} [Fintype V] [DecidableEq V] (b : Nat) (G : E V)
    (a c : V) (ne : a≠c) :
    ({Sum.inl a,Sum.inl c}:Finset (V⊕Fin b))∈boost b G ↔ {a,c}∈G := by
  have left : ({Sum.inl a,Sum.inl c}:Finset (V⊕Fin b)).toLeft={a,c} := by ext j; simp
  have dif : (Sum.inl a : V⊕Fin b)≠Sum.inl c := fun h => ne (Sum.inl.inj h)
  simp [boost,edgeSet,left,card_pair ne,card_pair dif]

private theorem rightMember {V : Type} [Fintype V] [DecidableEq V] (b : Nat) (G : E V)
    (a : V⊕Fin b) (c : Fin b) (ne : a≠Sum.inr c) :
    ({a,Sum.inr c}:Finset (V⊕Fin b))∈boost b G := by
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair ne⟩,Or.inl ?_⟩
  cases a with
  | inl a =>
    have h : ({Sum.inl a,Sum.inr c}:Finset (V⊕Fin b)).toLeft={a} := by ext j; simp
    simp [h]
  | inr a =>
    have h : ({Sum.inr a,Sum.inr c}:Finset (V⊕Fin b)).toLeft=∅ := by ext j; simp
    simp [h]

theorem boostCorrect {V : Type} [Fintype V] [DecidableEq V] (k b : Nat) (G : E V) :
    clan (boost b G) (k+b) ↔ clan G k := by
  rw [pairClique,pairClique]
  constructor
  · rintro ⟨S,sz,cl⟩
    have both := card_toLeft_add_card_toRight (u:=S)
    have atMost : S.toRight.card≤b := by simpa using card_le_univ S.toRight
    obtain ⟨T,sub,t⟩ := exists_subset_card_eq (show k≤S.toLeft.card by omega)
    refine ⟨T,t,?_⟩
    intro a ha c hc ne
    apply (leftPair b G a c ne).mp
    exact cl _ (mem_toLeft.mp (sub ha)) _ (mem_toLeft.mp (sub hc)) (fun h => ne (Sum.inl.inj h))
  · rintro ⟨S,sz,cl⟩
    refine ⟨S.disjSum univ,by simp [sz],?_⟩
    intro a ha c hc ne
    cases c with
    | inr c => exact rightMember b G a c ne
    | inl c =>
      cases a with
      | inr a =>
        rw [pair_comm]
        exact rightMember b G (.inl c) a ne.symm
      | inl a =>
        have dif : a≠c := fun h => ne (congrArg Sum.inl h)
        exact (leftPair b G a c dif).mpr (cl a (inl_mem_disjSum.mp ha) c (inl_mem_disjSum.mp hc) dif)

theorem emptyFree {V : Type} [Fintype V] [DecidableEq V] {k : Nat} (hk : 2≤k) : ¬clan (∅ : E V) k := by
  rintro ⟨S,s,cl⟩
  have n := (mem_powersetCard.mp s).2
  obtain ⟨T,sub,t⟩ := exists_subset_card_eq (show 2≤S.card by omega)
  exact notMem_empty _ (cl (mem_powersetCard.mpr ⟨sub,t⟩))

theorem pad {V : Type} [Fintype V] [DecidableEq V] (h k : Nat) (hk : k≤h) (pos : 2≤h)
    (n : Fintype.card V=h) :
    ∃ F : E V → E ((V⊕Fin (h-k))⊕Fin k), Fintype.card ((V⊕Fin (h-k))⊕Fin k)=2*h ∧
      (∀ G, F G⊆edgeSet ((V⊕Fin (h-k))⊕Fin k) ∧ (clan (F G) h ↔ clan G k)) ∧
      ∀ e : Finset ((V⊕Fin (h-k))⊕Fin k), (∀ G, e∈F G) ∨ (∀ G, e∉F G) ∨ (∃ z, ∀ G, e∈F G ↔ z∈G) := by
  classical
  let b : Nat := h-k
  let F (G : E V) := join (boost b G) (∅ : E (Fin k))
  have plus : k+b=h := by dsimp [b]; omega
  refine ⟨F,by simp only [Fintype.card_sum,Fintype.card_fin,n]; omega,?_,?_⟩
  · intro G
    refine ⟨joinLegal _ _ (filter_subset _ _) (empty_subset _),?_⟩
    change clan (join (boost b G) (∅ : E (Fin k))) h ↔ _
    rw [joinClique,or_iff_left (emptyFree pos),←plus]
    exact boostCorrect k b G
  · intro e
    by_cases pre : ∃ s : Finset (V⊕Fin b), s.map (.inl : (V⊕Fin b) ↪ (V⊕Fin b)⊕Fin k)=e
    · obtain ⟨s,rfl⟩ := pre
      have eq (G : E V) : s.map (.inl : (V⊕Fin b) ↪ (V⊕Fin b)⊕Fin k)∈F G ↔
          s∈edgeSet (V⊕Fin b) ∧ (s.toLeft.card<2 ∨ s.toLeft∈G) := by
        simp [F,join,lift,boost]
      by_cases valid : s∈edgeSet (V⊕Fin b)
      · by_cases short : s.toLeft.card<2
        · exact Or.inl (fun G => (eq G).2 ⟨valid,Or.inl short⟩)
        · exact Or.inr (Or.inr ⟨s.toLeft,fun G => by simpa [valid,short] using eq G⟩)
      · exact Or.inr (Or.inl (fun G hit => valid ((eq G).1 hit).1))
    · right; left
      intro G hit
      have inside : e ∈ lift (.inl : (V⊕Fin b) ↪ (V⊕Fin b)⊕Fin k) (boost b G) := by
        simpa [F,join,lift] using hit
      obtain ⟨s,_,eq⟩ := mem_map.mp inside
      exact pre ⟨s,eq⟩

#print axioms pad
end HalfCliquePadding97

namespace CliqueEquivalence97
open Finset PEqualNP.CircuitLowerBounds CliqueBank97 FullCliqueProjection97
open CliqueWindow.UniformCliqueLayer CliqueWindow.WindowParameters
open CliqueParity.ParityBlocks CliqueParity.ParityWindow
open scoped Classical

theorem everyGraph {V : Type} [Fintype V] [DecidableEq V] (G : E V) (legal : G⊆edgeSet V) :
    ∃ X : Finset (Edge (V:=V)), graph X=G := by
  classical
  refine ⟨univ.filter (fun i : Edge (V:=V) => i.val∈G),?_⟩
  ext e
  constructor
  · intro hit
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hit
    exact (mem_filter.mp hi).2
  · intro hit
    exact mem_image.mpr ⟨⟨e,legal hit⟩,mem_filter.mpr ⟨mem_univ _,hit⟩,rfl⟩

theorem jump (u : Nat) : k (2*u+10)=4*(k u)^2 := by
  unfold k
  rw [show 2*u+10+8=2+(u+8)*2 by omega,Nat.pow_add,Nat.pow_mul]

private theorem rename {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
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

private theorem transport {V W Z : Type} [Fintype V] [Fintype W] [Fintype Z]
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

/-- The reverse projection uses constants and positive input wires alone. -/
theorem reverse (u : Nat) :
    let h := k (2*u+10)
    ∃ F : E (Site u) → E (Active (2*u+10)),
      (∀ G, F G⊆edgeSet (Active (2*u+10)) ∧ (clan (F G) h ↔ clan G (k u))) ∧
      ∀ e, (∀ G, e∈F G) ∨ (∀ G, e∉F G) ∨ (∃ z, ∀ G, e∈F G ↔ z∈G) := by
  let h : Nat := k (2*u+10)
  change ∃ F : E (Site u) → E (Active (2*u+10)), _ ∧ _
  have card : Fintype.card (Site u) = h := (siteCount u).trans (jump u).symm
  have small : k u≤h := by
    dsimp [h]
    rw [jump]
    have big := kbig u
    nlinarith [Nat.mul_self_le_mul_self (show 1≤k u by omega)]
  have pos : 2≤h := (by decide : 2≤256).trans (kbig _)
  let W := ((Site u ⊕ Fin (h-k u)) ⊕ Fin (k u))
  let Z := Active (2*u+10)
  let eqW : DecidableEq W := inferInstanceAs (DecidableEq ((Site u ⊕ Fin (h-k u)) ⊕ Fin (k u)))
  obtain ⟨pad,padSize,ok,lit⟩ := HalfCliquePadding97.pad h (k u) small pos card
  let f : W ≃ Z := Fintype.equivOfCardEq (padSize.trans (activeCard _).symm)
  exact @transport (Site u) W Z _ _ _ _ eqW _ (k u) h f pad ok lit

#print axioms everyGraph
#print axioms reverse
end CliqueEquivalence97
