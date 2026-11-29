import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_702_aux

private abbrev Site (h : Nat) := Fin 4 × Fin h

private def link (i j : Fin 7) : Prop :=
  j.val = i.val+1 ∨ j.val = i.val+2 ∨ (i.val = 0 ∧ j.val = 6)

private instance : DecidableRel link := fun i j => by
  unfold link
  infer_instance

private def pattern {h : Nat} (E : Site h → Site h → Bool) (w : Fin 7 → Site h) : Prop :=
  ∀ i j, link i j → E (w i) (w j) = true

private noncomputable def filtered {α : Type} (S : Finset α) (P : α → Prop) : Finset α :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  S.filter P

private theorem filtered_mem {α : Type} {S : Finset α} {P : α → Prop} {a : α} :
    a ∈ filtered S P ↔ a ∈ S ∧ P a := by
  classical
  simp [filtered]

private noncomputable def removed {h : Nat} (X : Finset (Site h)) (j : Fin 4) :
    Finset (Fin h) :=
  filtered Finset.univ (fun a => (j,a) ∈ X)

private noncomputable def hits {h : Nat} (E : Site h → Site h → Bool) (j : Fin 4) (v : Site h) :
    Finset (Fin h) :=
  filtered Finset.univ (fun a => E v (j,a) = true)

private noncomputable def misses {h : Nat} (E : Site h → Site h → Bool) (j : Fin 4) (v : Site h) :
    Finset (Fin h) :=
  filtered Finset.univ (fun a => E v (j,a) = false)

private noncomputable def pick {h m : Nat} (S : Finset (Fin h)) (lo : m ≤ S.card) :
    Fin m ↪ Fin h where
  toFun i := S.orderEmbOfFin rfl (Fin.castLE lo i)
  inj' := fun _ _ e => Fin.castLE_injective _ ((S.orderEmbOfFin rfl).injective e)

private theorem pick_in {h m : Nat} (S : Finset (Fin h)) (lo : m ≤ S.card) (i : Fin m) :
    pick S lo i ∈ S := S.orderEmbOfFin_mem rfl _

private theorem diff_lower {α : Type} [DecidableEq α] (A B : Finset α) :
    A.card ≤ (A \ B).card + B.card := by
  have h : (A \ B) ∪ B = A ∪ B := Finset.sdiff_union_self_eq_union
  exact (Finset.card_le_card Finset.subset_union_left).trans (h ▸ Finset.card_union_le (A \ B) B)

private noncomputable def keep0 {h : Nat} (X : Finset (Site h)) (j : Fin 4) : Finset (Fin h) :=
  Finset.univ \ removed X j

private noncomputable def keep1 {h : Nat} (E : Site h → Site h → Bool) (X : Finset (Site h))
    (j : Fin 4) (u : Site h) : Finset (Fin h) :=
  hits E j u \ removed X j

private noncomputable def keep2 {h : Nat} (E : Site h → Site h → Bool) (X : Finset (Site h))
    (j : Fin 4) (u v : Site h) : Finset (Fin h) :=
  keep1 E X j u \ misses E j v

private noncomputable def keep3 {h : Nat} (E : Site h → Site h → Bool) (X : Finset (Site h))
    (j : Fin 4) (u v w : Site h) : Finset (Fin h) :=
  keep2 E X j u v \ misses E j w

private theorem keep0_card {h r : Nat} (X : Finset (Site h)) (j : Fin 4)
    (less : (removed X j).card ≤ r) : h-r ≤ (keep0 X j).card := by
  have ha := diff_lower Finset.univ (removed X j)
  simp only [Finset.card_univ, Fintype.card_fin] at ha
  unfold keep0
  omega

private theorem keep1_card {h k r : Nat} (E : Site h → Site h → Bool) (X : Finset (Site h))
    (j : Fin 4) (u : Site h) (good : k ≤ (hits E j u).card) (less : (removed X j).card ≤ r) :
    k-r ≤ (keep1 E X j u).card := by
  have ha := diff_lower (hits E j u) (removed X j)
  unfold keep1
  omega

private theorem keep2_card {h k r q : Nat} (E : Site h → Site h → Bool) (X : Finset (Site h))
    (j : Fin 4) (u v : Site h) (good : k ≤ (hits E j u).card)
    (less : (removed X j).card ≤ r) (degs : (misses E j v).card ≤ q) :
    (k-r)-q ≤ (keep2 E X j u v).card := by
  have ha := diff_lower (keep1 E X j u) (misses E j v)
  have hb := keep1_card E X j u good less
  unfold keep2
  omega

private theorem keep3_card {h k r q : Nat} (E : Site h → Site h → Bool) (X : Finset (Site h))
    (j : Fin 4) (u v w : Site h) (good : k ≤ (hits E j u).card)
    (less : (removed X j).card ≤ r) (first : (misses E j v).card ≤ q)
    (second : (misses E j w).card ≤ q) :
    (k-r)-2*q ≤ (keep3 E X j u v w).card := by
  have ha := diff_lower (keep2 E X j u v) (misses E j w)
  have hb := keep2_card E X j u v good less first
  unfold keep3
  omega

private theorem keep0_good {h : Nat} {X : Finset (Site h)} {j : Fin 4} {i : Fin h}
    (hi : i ∈ keep0 X j) : (j,i) ∉ X := by
  simpa [keep0, removed, filtered_mem] using hi

private theorem keep1_good {h : Nat} {E : Site h → Site h → Bool} {X : Finset (Site h)}
    {j : Fin 4} {u : Site h} {i : Fin h} (hi : i ∈ keep1 E X j u) :
    (j,i) ∉ X ∧ E u (j,i) = true := by
  have : E u (j,i) = true ∧ (j,i) ∉ X := by
    simpa [keep1,hits,removed,filtered_mem] using hi
  exact this.symm

private theorem keep2_good {h : Nat} {E : Site h → Site h → Bool} {X : Finset (Site h)}
    {j : Fin 4} {u v : Site h} {i : Fin h} (hi : i ∈ keep2 E X j u v) :
    ((j,i) ∉ X ∧ E u (j,i) = true) ∧ E v (j,i) = true := by
  have parts := Finset.mem_sdiff.mp hi
  exact ⟨keep1_good parts.1, by simpa [misses,filtered_mem] using parts.2⟩

private theorem keep3_good {h : Nat} {E : Site h → Site h → Bool} {X : Finset (Site h)}
    {j : Fin 4} {u v w : Site h} {i : Fin h} (hi : i ∈ keep3 E X j u v w) :
    (((j,i) ∉ X ∧ E u (j,i) = true) ∧ E v (j,i) = true) ∧ E w (j,i) = true := by
  have parts := Finset.mem_sdiff.mp hi
  exact ⟨keep2_good parts.1, by simpa [misses,filtered_mem] using parts.2⟩

private abbrev Choices (h k r q : Nat) :=
  Fin (h-r) × Fin (k-r) × Fin ((k-r)-q) × Fin ((k-r)-q) ×
    Fin ((k-r)-q) × Fin ((k-r)-q) × Fin ((k-r)-2*q)

private abbrev Bounds1 {h : Nat} (E : Site h → Site h → Bool) (k : Nat) :=
  ∀ (u : Site h) (j : Fin 4), j.val = (u.1.val+1)%4 → k ≤ (hits E j u).card

private abbrev Bounds2 {h : Nat} (E : Site h → Site h → Bool) (q : Nat) :=
  ∀ (u : Site h) (j : Fin 4), j.val = (u.1.val+2)%4 → (misses E j u).card ≤ q

private abbrev DeleteBound {h : Nat} (X : Finset (Site h)) (r : Nat) :=
  ∀ j : Fin 4, (removed X j).card ≤ r

private noncomputable def sampleWord {h k r q : Nat} (E : Site h → Site h → Bool)
    (X : Finset (Site h)) (positive : Bounds1 E k) (opposite : Bounds2 E q)
    (deleted : DeleteBound X r) (c : Choices h k r q) : Fin 7 → Site h :=
  let w0 : Site h := (0,pick (keep0 X 0) (keep0_card X 0 (deleted 0)) c.1)
  let w1 : Site h := (1,pick (keep1 E X 1 w0)
    (keep1_card E X 1 w0 (positive w0 1 rfl) (deleted 1)) c.2.1)
  let w2 : Site h := (2,pick (keep2 E X 2 w1 w0)
    (keep2_card E X 2 w1 w0 (positive w1 2 rfl) (deleted 2) (opposite w0 2 rfl)) c.2.2.1)
  let w3 : Site h := (3,pick (keep2 E X 3 w2 w1)
    (keep2_card E X 3 w2 w1 (positive w2 3 rfl) (deleted 3) (opposite w1 3 rfl)) c.2.2.2.1)
  let w4 : Site h := (0,pick (keep2 E X 0 w3 w2)
    (keep2_card E X 0 w3 w2 (positive w3 0 (by change (0 : Nat) = 4 % 4; decide)) (deleted 0) (opposite w2 0 (by change (0 : Nat) = 4 % 4; decide))) c.2.2.2.2.1)
  let w5 : Site h := (1,pick (keep2 E X 1 w4 w3)
    (keep2_card E X 1 w4 w3 (positive w4 1 rfl) (deleted 1) (opposite w3 1 (by change (1 : Nat) = 5 % 4; decide))) c.2.2.2.2.2.1)
  let w6 : Site h := (2,pick (keep3 E X 2 w5 w4 w0)
    (keep3_card E X 2 w5 w4 w0 (positive w5 2 rfl) (deleted 2)
      (opposite w4 2 rfl) (opposite w0 2 rfl)) c.2.2.2.2.2.2)
  ![w0,w1,w2,w3,w4,w5,w6]

end PEqualNP.Outside.L_pcx_702_aux

namespace PEqualNP.Outside.L_pcx_702_aux

private theorem sampleWord_good {h k r q : Nat} (E : Site h → Site h → Bool)
    (X : Finset (Site h)) (positive : Bounds1 E k) (opposite : Bounds2 E q)
    (deleted : DeleteBound X r) (c : Choices h k r q) :
    let w := sampleWord E X positive opposite deleted c
    (∀ i, w i ∉ X ∧ (w i).1.val = i.val % 4) ∧ pattern E w := by
  let w := sampleWord E X positive opposite deleted c
  change (∀ i, w i ∉ X ∧ (w i).1.val = i.val % 4) ∧ pattern E w
  have g0 : w 0 ∉ X := keep0_good (pick_in _ _ _)
  have g1 : w 1 ∉ X ∧ E (w 0) (w 1) = true :=
    keep1_good (pick_in _ _ _)
  have g2 : (w 2 ∉ X ∧ E (w 1) (w 2) = true) ∧ E (w 0) (w 2) = true :=
    keep2_good (pick_in _ _ _)
  have g3 : (w 3 ∉ X ∧ E (w 2) (w 3) = true) ∧ E (w 1) (w 3) = true :=
    keep2_good (pick_in _ _ _)
  have g4 : (w 4 ∉ X ∧ E (w 3) (w 4) = true) ∧ E (w 2) (w 4) = true :=
    keep2_good (pick_in _ _ _)
  have g5 : (w 5 ∉ X ∧ E (w 4) (w 5) = true) ∧ E (w 3) (w 5) = true :=
    keep2_good (pick_in _ _ _)
  have g6 : ((w 6 ∉ X ∧ E (w 5) (w 6) = true) ∧ E (w 4) (w 6) = true) ∧ E (w 0) (w 6) = true :=
    keep3_good (pick_in _ _ _)
  constructor
  · intro i
    have classes : (w i).1.val = i.val % 4 := by
      fin_cases i <;> rfl
    refine ⟨?_, classes⟩
    fin_cases i
    · exact g0
    · exact g1.1
    · exact g2.1.1
    · exact g3.1.1
    · exact g4.1.1
    · exact g5.1.1
    · exact g6.1.1.1
  · intro i j href
    fin_cases i <;> fin_cases j <;> norm_num [link] at href
    all_goals first
      | exact g1.2
      | exact g2.1.2
      | exact g2.2
      | exact g3.1.2
      | exact g3.2
      | exact g4.1.2
      | exact g4.2
      | exact g5.1.2
      | exact g5.2
      | exact g6.1.1.2
      | exact g6.1.2
      | exact g6.2

private theorem sampleWord_injective {h k r q : Nat} (E : Site h → Site h → Bool)
    (X : Finset (Site h)) (positive : Bounds1 E k) (opposite : Bounds2 E q)
    (deleted : DeleteBound X r) :
    Function.Injective (sampleWord E X positive opposite deleted) := by
  rintro ⟨a0,a1,a2,a3,a4,a5,a6⟩ ⟨b0,b1,b2,b3,b4,b5,b6⟩ h
  have equal (i : Fin 7) := congrArg (fun w : Fin 7 → Site _ => (w i).2) h
  have q0 : a0=b0 := (pick _ _).injective (equal 0)
  subst b0
  have q1 : a1=b1 := (pick _ _).injective (equal 1)
  subst b1
  have q2 : a2=b2 := (pick _ _).injective (equal 2)
  subst b2
  have q3 : a3=b3 := (pick _ _).injective (equal 3)
  subst b3
  have q4 : a4=b4 := (pick _ _).injective (equal 4)
  subst b4
  have q5 : a5=b5 := (pick _ _).injective (equal 5)
  subst b5
  have q6 : a6=b6 := (pick _ _).injective (equal 6)
  subst b6
  rfl

private theorem words_lower {h k r q : Nat} (E : Site h → Site h → Bool)
    (X : Finset (Site h)) (positive : Bounds1 E k) (opposite : Bounds2 E q)
    (deleted : DeleteBound X r) :
    (h-r)*(k-r)*((k-r)-q)^4*((k-r)-2*q) ≤
      (filtered Finset.univ (fun w : Fin 7 → Site h =>
        (∀ i, w i ∉ X ∧ (w i).1.val = i.val % 4) ∧ pattern E w)).card := by
  have bound := Finset.card_le_card_of_injOn (sampleWord E X positive opposite deleted)
    (s := (Finset.univ : Finset (Choices h k r q)))
    (t := filtered Finset.univ (fun w : Fin 7 → Site h =>
        (∀ i, w i ∉ X ∧ (w i).1.val = i.val % 4) ∧ pattern E w))
    (fun a _ => filtered_mem.mpr ⟨Finset.mem_univ _, sampleWord_good E X positive opposite deleted a⟩)
    (sampleWord_injective E X positive opposite deleted).injOn
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at bound
  convert bound using 1; ring

end PEqualNP.Outside.L_pcx_702_aux

namespace PEqualNP.Outside.L_pcx_702_aux

private def FourClique {h : Nat} (E : Site h → Site h → Bool) (X : Finset (Site h)) : Prop :=
  ∃ u : Fin 4 → Site h, Function.Injective u ∧ (∀ i, u i ∉ X) ∧
    ∀ i j, i ≠ j → E (u i) (u j) = true

private def PatternOnDistinct {h : Nat} (E : Site h → Site h → Bool) (X : Finset (Site h)) : Prop :=
  ∃ w : Fin 7 → Site h, Function.Injective w ∧ (∀ i, w i ∉ X) ∧ pattern E w

private theorem four_clique {h : Nat} {E : Site h → Site h → Bool} {X : Finset (Site h)}
    (diag : ∀ u, E u u = false) (sym : ∀ u v, E u v = E v u)
    (p0 p1 p2 p3 : Site h) (n0 : p0 ∉ X) (n1 : p1 ∉ X) (n2 : p2 ∉ X) (n3 : p3 ∉ X)
    (e01 : E p0 p1 = true) (e02 : E p0 p2 = true) (e03 : E p0 p3 = true)
    (e12 : E p1 p2 = true) (e13 : E p1 p3 = true) (e23 : E p2 p3 = true) :
    FourClique E X := by
  let u : Fin 4 → Site h := ![p0,p1,p2,p3]
  have complete : ∀ i j, i ≠ j → E (u i) (u j) = true := by
    intro i j ne
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (ne rfl).elim
      | exact e01
      | exact e02
      | exact e03
      | exact e12
      | exact e13
      | exact e23
      | exact (sym _ _).trans e01
      | exact (sym _ _).trans e02
      | exact (sym _ _).trans e03
      | exact (sym _ _).trans e12
      | exact (sym _ _).trans e13
      | exact (sym _ _).trans e23
  refine ⟨u, ?_, ?_, complete⟩
  · intro i j same
    by_contra neq
    have yes := complete i j neq
    rw [same,diag] at yes
    exact Bool.false_ne_true yes
  · intro i
    fin_cases i
    · exact n0
    · exact n1
    · exact n2
    · exact n3

private theorem repeat_positions :
    ∀ i j : Fin 7, i.val % 4 = j.val % 4 → i ≠ j →
      (i=0 ∧ j=4) ∨ (i=4 ∧ j=0) ∨ (i=1 ∧ j=5) ∨ (i=5 ∧ j=1) ∨
        (i=2 ∧ j=6) ∨ (i=6 ∧ j=2) := by
  decide +kernel

private theorem obstruction_of_word {h : Nat} {E : Site h → Site h → Bool} {X : Finset (Site h)}
    (diag : ∀ u, E u u = false) (sym : ∀ u v, E u v = E v u)
    (w : Fin 7 → Site h) (place : ∀ i, w i ∉ X ∧ (w i).1.val = i.val % 4)
    (fit : pattern E w) : FourClique E X ∨ PatternOnDistinct E X := by
  by_cases inj : Function.Injective w
  · exact Or.inr ⟨w,inj,fun i => (place i).1,fit⟩
  · left
    unfold Function.Injective at inj
    push Not at inj
    obtain ⟨i,j,same,ne⟩ := inj
    have idCell : i.val % 4 = j.val % 4 := by
      rw [← (place i).2,← (place j).2,same]
    have repeated : w 0=w 4 ∨ w 1=w 5 ∨ w 2=w 6 := by
      rcases repeat_positions i j idCell ne with
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inl same
      · exact Or.inl same.symm
      · exact Or.inr (Or.inl same)
      · exact Or.inr (Or.inl same.symm)
      · exact Or.inr (Or.inr same)
      · exact Or.inr (Or.inr same.symm)
    rcases repeated with yes | yes | yes
    · have missing : E (w 0) (w 3) = true := by
        rw [yes]
        exact (sym _ _).trans (fit 3 4 (by decide))
      exact four_clique diag sym (w 0) (w 1) (w 2) (w 3)
        (place 0).1 (place 1).1 (place 2).1 (place 3).1
        (fit 0 1 (by decide)) (fit 0 2 (by decide)) missing (fit 1 2 (by decide))
        (fit 1 3 (by decide)) (fit 2 3 (by decide))
    · have missing : E (w 1) (w 4) = true := by
        rw [yes]
        exact (sym _ _).trans (fit 4 5 (by decide))
      exact four_clique diag sym (w 1) (w 2) (w 3) (w 4)
        (place 1).1 (place 2).1 (place 3).1 (place 4).1
        (fit 1 2 (by decide)) (fit 1 3 (by decide)) missing (fit 2 3 (by decide))
        (fit 2 4 (by decide)) (fit 3 4 (by decide))
    · have missing : E (w 2) (w 5) = true := by
        rw [yes]
        exact (sym _ _).trans (fit 5 6 (by decide))
      exact four_clique diag sym (w 2) (w 3) (w 4) (w 5)
        (place 2).1 (place 3).1 (place 4).1 (place 5).1
        (fit 2 3 (by decide)) (fit 2 4 (by decide)) missing (fit 3 4 (by decide))
        (fit 3 5 (by decide)) (fit 4 5 (by decide))

private theorem obstruction {h k q r : Nat} (hp : 0 < h) (gap : r+2*q < k)
    {E : Site h → Site h → Bool} (diag : ∀ u, E u u = false) (sym : ∀ u v, E u v = E v u)
    (base : Bounds1 E k) (opposite : Bounds2 E q) {X : Finset (Site h)} (deleted : DeleteBound X r) :
    FourClique E X ∨ PatternOnDistinct E X := by
  have enough : k ≤ h := by
    have degree := base (0,⟨0,hp⟩) 1 rfl
    have mx := Finset.card_le_univ (hits E 1 (0,⟨0,hp⟩))
    simpa using degree.trans mx
  let index : Choices h k r q :=
    ⟨⟨0,by omega⟩,⟨0,by omega⟩,⟨0,by omega⟩,⟨0,by omega⟩,
      ⟨0,by omega⟩,⟨0,by omega⟩,⟨0,by omega⟩⟩
  have pair := sampleWord_good E X base opposite deleted index
  exact obstruction_of_word diag sym _ pair.1 pair.2

end PEqualNP.Outside.L_pcx_702_aux

namespace PEqualNP.Outside.L_pcx_702_aux

private def adjacentCell (u v : Fin 8) : Prop :=
  (v.val+8-u.val)%8 ∈ ({1,2,6,7} : Finset Nat)

private instance : DecidableRel adjacentCell := fun i j => by
  unfold adjacentCell
  infer_instance

private def colouringCodes : Array Nat := #[0, 5292, 5292, 5274, 5166, 5166, 4680, 1764, 5292, 0, 5292, 5274, 5166, 5274, 4788, 1764, 5292, 5292, 0, 5268, 5160, 5268, 4782, 1758, 5274, 5274, 5268, 0, 5124, 5124, 4638, 1722, 5166, 5166, 5160, 5124, 0, 5124, 4638, 1722, 5166, 5274, 5268, 5124, 5124, 0, 4476, 1560, 4680, 4788, 4782, 4638, 4638, 4476, 0, 588, 1764, 1764, 1758, 1722, 1722, 1560, 588, 0]

private def painted (i j v : Fin 8) : Fin 3 :=
  ⟨(colouringCodes.getD (8*i.val+j.val) 0 / 3^v.val)%3, Nat.mod_lt _ (by decide)⟩

private theorem painted_ok :
    ∀ i j u v : Fin 8, i ≠ j → u ≠ i → u ≠ j → v ≠ i → v ≠ j →
      adjacentCell u v → painted i j u ≠ painted i j v := by
  decide +kernel

private def CellColourable {b : Nat} (S : Finset (Fin 8 × Fin b)) : Prop :=
  ∃ c : Fin 8 × Fin b → Fin 3,
    ∀ u ∈ S, ∀ v ∈ S, adjacentCell u.1 v.1 → c u ≠ c v

private theorem six_colours {b : Nat} (S : Finset (Fin 8 × Fin b)) (small : S.card ≤ 6) :
    CellColourable S := by
  classical
  let used : Finset (Fin 8) := S.image Prod.fst
  let absent := Finset.univ \ used
  have ucard : used.card ≤ 6 := Finset.card_image_le.trans small
  have ac : absent.card = 8-used.card := by
    change (Finset.univ \ used).card = _
    rw [Finset.card_sdiff]
    simp
  let holes := pick absent (m:=2) (by omega)
  have absent0 : holes 0 ∈ absent := pick_in _ _ _
  have absent1 : holes 1 ∈ absent := pick_in _ _ _
  have ne : holes 0 ≠ holes 1 := fun eq => (by decide : (0 : Fin 2) ≠ 1) (holes.injective eq)
  have unavailable (v : Fin 8 × Fin b) (hv : v ∈ S) (a : Fin 8) (ha : a ∈ absent) :
      v.1 ≠ a := by
    intro e
    have non := (Finset.mem_sdiff.mp ha).2
    exact non (Finset.mem_image.mpr ⟨v,hv,e⟩)
  refine ⟨fun v => painted (holes 0) (holes 1) v.1, ?_⟩
  intro u hu v hv hvu
  exact painted_ok _ _ _ _ ne (unavailable u hu _ absent0) (unavailable u hu _ absent1)
    (unavailable v hv _ absent0) (unavailable v hv _ absent1) hvu

private theorem third_colour (a b c d : Fin 3) :
    a ≠ b → a ≠ c → b ≠ c → d ≠ b → d ≠ c → d = a := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private theorem seven_obstruction {b : Nat} (positive : 0 < b) :
    ∃ S : Finset (Fin 8 × Fin b), S.card=7 ∧ ¬CellColourable S := by
  classical
  let f (i : Fin 7) : Fin 8 × Fin b := (Fin.castLE (by decide) i, ⟨0,positive⟩)
  let S := (Finset.univ : Finset (Fin 7)).image f
  have inj : Function.Injective f := by
    intro a b same
    exact Fin.castLE_injective (by decide : 7 ≤ 8) (congrArg Prod.fst same)
  refine ⟨S, ?_, ?_⟩
  · simp [S, Finset.card_image_of_injective _ inj]
  · rintro ⟨colour, proper⟩
    have on (i j : Fin 7) (adjacent : adjacentCell (f i).1 (f j).1) :
        colour (f i) ≠ colour (f j) :=
      proper _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
        _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩) adjacent
    have three : colour (f 3) = colour (f 0) := third_colour _ _ _ _
      (on 0 1 (by change adjacentCell 0 1; decide)) (on 0 2 (by change adjacentCell 0 2; decide)) (on 1 2 (by change adjacentCell 1 2; decide))
      (on 3 1 (by change adjacentCell 3 1; decide)) (on 3 2 (by change adjacentCell 3 2; decide))
    have six : colour (f 6) = colour (f 3) := third_colour _ _ _ _
      (on 3 4 (by change adjacentCell 3 4; decide)) (on 3 5 (by change adjacentCell 3 5; decide)) (on 4 5 (by change adjacentCell 4 5; decide))
      (on 6 4 (by change adjacentCell 6 4; decide)) (on 6 5 (by change adjacentCell 6 5; decide))
    exact on 0 6 (by change adjacentCell 0 6; decide) (three.symm.trans six.symm)

end PEqualNP.Outside.L_pcx_702_aux

set_option maxHeartbeats 4000000 in
open PEqualNP.Outside.L_pcx_702_aux in
theorem PEqualNP.Outside.L_pcx_702 : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
(∀ h k q r : ℕ, 0 < h → r+2*q < k →
  let V := Fin 4 × Fin h
  let I : Finset (Fin h) := Finset.univ
  ∀ E : V → V → Bool, (∀ v, E v v = false) → (∀ u v, E u v = E v u) →
    (∀ (v : V) (j : Fin 4), j.val = (v.1.val+1) % 4 →
      k ≤ (I.filter (fun a => E v (j,a) = true)).card) →
    (∀ (v : V) (j : Fin 4), j.val = (v.1.val+2) % 4 →
      (I.filter (fun a => E v (j,a) = false)).card ≤ q) →
    ∀ X : Finset V, (∀ j : Fin 4, (I.filter (fun a => (j,a) ∈ X)).card ≤ r) →
      let edge := fun (i j : Fin 7) =>
        j.val = i.val+1 ∨ j.val = i.val+2 ∨ (i.val = 0 ∧ j.val = 6)
      let pattern := fun (w : Fin 7 → V) => ∀ i j, edge i j → E (w i) (w j) = true
      let walks : Finset (Fin 7 → V) := Finset.univ
      let a := k-r
      (h-r)*a*(a-q)^4*(a-2*q) ≤
        (walks.filter (fun w => (∀ i, w i ∉ X ∧ (w i).1.val = i.val % 4) ∧ pattern w)).card ∧
      ((∃ u : Fin 4 → V, Function.Injective u ∧ (∀ i, u i ∉ X) ∧
          ∀ i j, i ≠ j → E (u i) (u j) = true) ∨
        ∃ w : Fin 7 → V, Function.Injective w ∧ (∀ i, w i ∉ X) ∧ pattern w)) ∧
∀ b : ℕ, 0 < b →
  let V := Fin 8 × Fin b
  let adj := fun (u v : V) => ((v.1.val+8-u.1.val) % 8) ∈ ({1,2,6,7} : Finset ℕ)
  let colourable := fun (S : Finset V) => ∃ c : V → Fin 3,
    ∀ u ∈ S, ∀ v ∈ S, adj u v → c u ≠ c v
  (∀ S : Finset V, S.card ≤ 6 → colourable S) ∧
    ∃ S : Finset V, S.card = 7 ∧ ¬colourable S) := by
  refine ⟨?_, ?_⟩
  · intro h k q r hp gap V I E diag sym positive opposite X deleted edge0 pattern0 walks a
    have next : Bounds1 E k := by
      intro v j step
      refine (positive v j step).trans (le_of_eq (congrArg Finset.card ?_))
      ext x
      simp [hits, filtered_mem, I]
    have across : Bounds2 E q := by
      intro v j step
      refine (le_of_eq (congrArg Finset.card ?_)).trans (opposite v j step)
      ext x
      simp [misses, filtered_mem, I]
    have few : DeleteBound X r := by
      intro j
      refine (le_of_eq (congrArg Finset.card ?_)).trans (deleted j)
      ext x
      simp [removed, filtered_mem, I]
    constructor
    · refine (words_lower E X next across few).trans (le_of_eq (congrArg Finset.card ?_))
      ext w
      simp [filtered_mem, walks, pattern0, edge0, pattern, link]
    · simpa only [FourClique, PatternOnDistinct, pattern, link, pattern0, edge0] using
        obstruction hp gap diag sym next across few
  · intro b positive V adj colourable
    have equiv (S : Finset V) : colourable S ↔ CellColourable S := by
      dsimp only [colourable, adj]
      unfold CellColourable adjacentCell
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rfl
    constructor
    · intro S small
      exact (equiv S).mpr (six_colours S small)
    · obtain ⟨S,size,fail⟩ := seven_obstruction positive
      exact ⟨S,size,fun h => fail ((equiv S).mp h)⟩
