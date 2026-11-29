import Mathlib.Data.Fintype.EquivFin
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61385_aux

abbrev Table := Set (Fin 5 × Fin 5)
abbrev Gate := Table × Table × Bool

def IsRow (t : Table) : Prop := ∃ a : Set (Fin 5), t = {p | p.1 ∈ a}
def IsCol (t : Table) : Prop := ∃ a : Set (Fin 5), t = {p | p.2 ∈ a}
def Free : Set Table := {t | IsRow t ∨ IsCol t}

def Stable (P : Table → Prop) : Prop :=
  ∀ a b, P a → P b → P (a ∩ b) ∧ P (a ∪ b)

def result (g : Gate) : Table := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1

def step (A : Set Table) (g : Gate) : Set Table :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = result g}

def Entails (U T : Finset Table) : Prop :=
  ∀ P : Table → Prop, Stable P → (∀ t ∈ U, P t) → ∀ t ∈ T, P t

private theorem rollback (A : Set Table) (g : Gate) (T : Finset Table)
    (hT : ∀ t ∈ T, t ∈ step A g) :
    ∃ U : Finset Table, (∀ t ∈ U, t ∈ A) ∧ U.card ≤ T.card + 1 ∧ Entails U T := by
  classical
  by_cases hA : ∀ t ∈ T, t ∈ A
  · exact ⟨T, hA, Nat.le_succ _, fun _ _ h => h⟩
  push Not at hA
  obtain ⟨v,hv,hvA⟩ := hA
  have gv : g.1 ∈ A ∧ g.2.1 ∈ A ∧ v = result g := (hT v hv).resolve_left hvA
  let U := insert g.1 (insert g.2.1 (T.erase v))
  have hcard : U.card ≤ T.card + 1 := by
    have hi := Finset.card_insert_le g.1 (insert g.2.1 (T.erase v))
    have hj := Finset.card_insert_le g.2.1 (T.erase v)
    have hk := Finset.card_erase_of_mem hv
    have hpos := Finset.card_pos.mpr (⟨v,hv⟩ : T.Nonempty)
    change (insert g.1 (insert g.2.1 (T.erase v))).card ≤ _
    omega
  refine ⟨U, ?_, hcard, ?_⟩
  · intro t ht
    change t ∈ insert g.1 (insert g.2.1 (T.erase v)) at ht
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_erase] at ht
    rcases ht with rfl | rfl | ⟨hne,hm⟩
    · exact gv.1
    · exact gv.2.1
    · rcases hT t hm with ha | ⟨_,_,he⟩
      · exact ha
      · exact (hne (he.trans gv.2.2.symm)).elim
  · intro P hP hU t ht
    have p1 : P g.1 := hU _ (Finset.mem_insert_self _ _)
    have p2 : P g.2.1 := hU _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    by_cases he : t = v
    · rw [he, gv.2.2]
      unfold result
      split
      · exact (hP _ _ p1 p2).1
      · exact (hP _ _ p1 p2).2
    · exact hU _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,ht⟩)))

theorem frontier (gs : List Gate) (A : Set Table) (T : Finset Table)
    (hT : ∀ t ∈ T, t ∈ gs.foldl step A) :
    ∃ U : Finset Table, (∀ t ∈ U, t ∈ A) ∧ U.card ≤ T.card + gs.length ∧ Entails U T := by
  induction gs using List.reverseRecOn generalizing T with
  | nil => exact ⟨T,hT,by simp,fun _ _ h => h⟩
  | append_singleton gs g ih =>
    rw [List.foldl_append] at hT
    obtain ⟨V,hV,hvc,ht⟩ := rollback (gs.foldl step A) g T hT
    obtain ⟨U,hU,huc,hu⟩ := ih V hV
    refine ⟨U,hU,?_,fun P hp h => ht P hp (hu P hp h)⟩
    simp only [List.length_append, List.length_singleton]
    omega

theorem target_frontier (gs : List Gate) (t : Table) (ht : t ∈ gs.foldl step Free) :
    ∃ U : Finset Table, (∀ u ∈ U, IsRow u ∨ IsCol u) ∧ U.card ≤ gs.length + 1 ∧
      ∀ P : Table → Prop, Stable P → (∀ u ∈ U, P u) → P t := by
  classical
  obtain ⟨U,hU,hc,h⟩ := frontier gs Free {t} (by simpa using ht)
  exact ⟨U,hU,by simpa [Nat.add_comm] using hc,fun P hp hu => h P hp hu t (Finset.mem_singleton_self _)⟩

lemma profiles61385 (V : Finset (Set (Fin 5 × Fin 5))) (point : Fin 5 → Fin 5 × Fin 5) :
    ∃ f : Fin 5 → Finset (Fin V.card),
      ∀ i j, f i ⊆ f j → ∀ z ∈ V, point i ∈ z → point j ∈ z := by
  classical
  let e := V.equivFin
  let f : Fin 5 → Finset (Fin V.card) :=
    fun i => Finset.univ.filter (fun k => point i ∈ (e.symm k : Set (Fin 5 × Fin 5)))
  refine ⟨f, ?_⟩
  intro i j hij z hz hi
  let a : V := ⟨z, hz⟩
  have hmem : e a ∈ f i := by simpa [f, a] using hi
  have hj : e a ∈ f j := hij hmem
  simpa [f, a] using hj

lemma axisProfiles61385 (T : Set (Fin 5 × Fin 5)) (S : Finset (Set (Fin 5 × Fin 5)))
    (hSize : S.card ≤ 7)
    (hFree : ∀ z ∈ S, (∃ a : Set (Fin 5), z = {p | p.1 ∈ a}) ∨
      (∃ a : Set (Fin 5), z = {p | p.2 ∈ a}))
    (hEnt : ∀ p q : Fin 5 × Fin 5, (∀ z ∈ S, p ∈ z → q ∈ z) → p ∈ T → q ∈ T) :
    (∃ m : ℕ, m ≤ 3 ∧ ∃ f : Fin 5 → Finset (Fin m),
      ∀ i j, f i ⊆ f j → ∀ t, (i,t) ∈ T → (j,t) ∈ T) ∨
    (∃ m : ℕ, m ≤ 3 ∧ ∃ f : Fin 5 → Finset (Fin m),
      ∀ i j, f i ⊆ f j → ∀ t, (t,i) ∈ T → (t,j) ∈ T) := by
  classical
  let IsR : Set (Fin 5 × Fin 5) → Prop := fun z => ∃ a : Set (Fin 5), z = {p | p.1 ∈ a}
  let R := S.filter IsR
  let C := S.filter (fun z => ¬ IsR z)
  have hc : R.card + C.card = S.card := Finset.card_filter_add_card_filter_not IsR
  by_cases hR : R.card ≤ 3
  · obtain ⟨f, hf⟩ := profiles61385 R (fun i => (i,0))
    refine Or.inl ⟨R.card, hR, f, ?_⟩
    intro i j hij t ht
    refine hEnt (i,t) (j,t) ?_ ht
    intro z hz hi
    by_cases hr : IsR z
    · have hzR : z ∈ R := Finset.mem_filter.mpr ⟨hz, hr⟩
      obtain ⟨a, rfl⟩ := hr
      exact hf i j hij _ hzR hi
    · obtain hd | ⟨a, rfl⟩ := hFree z hz
      · exact (hr hd).elim
      · exact hi
  · have hC : C.card ≤ 3 := by omega
    obtain ⟨f, hf⟩ := profiles61385 C (fun i => (0,i))
    refine Or.inr ⟨C.card, hC, f, ?_⟩
    intro i j hij t ht
    refine hEnt (t,i) (t,j) ?_ ht
    intro z hz hi
    by_cases hr : IsR z
    · obtain ⟨a, rfl⟩ := hr
      exact hi
    · have hzC : z ∈ C := Finset.mem_filter.mpr ⟨hz, hr⟩
      obtain hd | ⟨a, rfl⟩ := hFree z hz
      · exact (hr hd).elim
      · exact hf i j hij _ hzC hi

private def comparablePairs61385 {α : Type} [DecidableEq α] (S : Finset α)
    (r : α → α → Prop) [∀ i j, Decidable (r i j)] : Finset (α × α) :=
  (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ r p.1 p.2)

private theorem memComparablePairs61385 {α : Type} [DecidableEq α] {S : Finset α}
    {r : α → α → Prop} [∀ i j, Decidable (r i j)] {p : α × α} :
    p ∈ comparablePairs61385 S r ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ r p.1 p.2 := by
  simp [comparablePairs61385, and_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem cubePairs61385 : ∀ S : Finset (Finset (Fin 3)), S.card = 5 →
    4 ≤ (comparablePairs61385 S (· ⊆ ·)).card := by
  decide

private def profileLe61385 (col : Bool) (i j : Fin 5) : Prop :=
  ∀ k : Fin 5,
    Nat.testBit 32255139 (if col then 5*k.val+i.val else 5*i.val+k.val) = true →
    Nat.testBit 32255139 (if col then 5*k.val+j.val else 5*j.val+k.val) = true

private def profileLeDec61385 (col : Bool) (i j : Fin 5) :
    Decidable (profileLe61385 col i j) :=
  inferInstanceAs (Decidable (∀ k : Fin 5,
    Nat.testBit 32255139 (if col then 5*k.val+i.val else 5*i.val+k.val) = true →
    Nat.testBit 32255139 (if col then 5*k.val+j.val else 5*j.val+k.val) = true))

private theorem profileDistinct61385 : ∀ (col : Bool) (i j : Fin 5),
    profileLe61385 col i j → profileLe61385 col j i → i = j := by
  unfold profileLe61385
  decide

private theorem profilePairCount61385 (col : Bool) :
    (@comparablePairs61385 (Fin 5) inferInstance Finset.univ (profileLe61385 col)
      (profileLeDec61385 col)).card ≤ 2 := by
  cases col <;> decide

private theorem profileObstruction61385 {m : Nat} (hm : m ≤ 3) (col : Bool)
    (f : Fin 5 → Finset (Fin m))
    (h : ∀ i j : Fin 5, f i ⊆ f j → ∀ k : Fin 5,
      Nat.testBit 32255139 (if col then 5*k.val+i.val else 5*i.val+k.val) = true →
      Nat.testBit 32255139 (if col then 5*k.val+j.val else 5*j.val+k.val) = true) : False := by
  letI : ∀ i j, Decidable (profileLe61385 col i j) := profileLeDec61385 col
  let pad : Fin m ↪ Fin 3 := ⟨Fin.castLE hm, Fin.castLE_injective hm⟩
  let g : Fin 5 → Finset (Fin 3) := fun i => (f i).map pad
  have hgSub {i j} (hij : g i ⊆ g j) : profileLe61385 col i j :=
    h i j (Finset.map_subset_map.mp hij)
  have g_inj : Function.Injective g := by
    intro i j e
    exact profileDistinct61385 col i j (hgSub e.le) (hgSub e.ge)
  let S : Finset (Finset (Fin 3)) := Finset.univ.map ⟨g, g_inj⟩
  have hS : S.card = 5 := by simp [S]
  have leS (p : Finset (Fin 3)) (hp : p ∈ S) : g (Function.invFun g p) = p := by
    apply Function.invFun_eq
    simpa [S] using hp
  have h_count : (comparablePairs61385 S (· ⊆ ·)).card ≤
      (comparablePairs61385 Finset.univ (profileLe61385 col)).card := by
    let u : Finset (Fin 3) × Finset (Fin 3) → Fin 5 × Fin 5 :=
      fun p => (Function.invFun g p.1, Function.invFun g p.2)
    apply Finset.card_le_card_of_injOn u
    · intro p hp
      have ⟨h1, h2, hne, hle⟩ := memComparablePairs61385.mp hp
      apply memComparablePairs61385.mpr
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_, hgSub ?_⟩
      · intro e
        exact hne ((leS p.1 h1).symm.trans (congrArg g e |>.trans (leS p.2 h2)))
      · show g (Function.invFun g p.1) ⊆ g (Function.invFun g p.2)
        rwa [leS p.1 h1, leS p.2 h2]
    · intro p hp q hq e
      have ⟨hp1, hp2, _, _⟩ := memComparablePairs61385.mp hp
      have ⟨hq1, hq2, _, _⟩ := memComparablePairs61385.mp hq
      apply Prod.ext
      · exact (leS p.1 hp1).symm.trans
          ((congrArg g (congrArg Prod.fst e)).trans (leS q.1 hq1))
      · exact (leS p.2 hp2).symm.trans
          ((congrArg g (congrArg Prod.snd e)).trans (leS q.2 hq2))
  have hb := cubePairs61385 S hS
  have h2 := profilePairCount61385 col
  omega

theorem solve (gs : List Gate) (hsize : gs.length ≤ 6)
    (hfit : {p : Fin 5 × Fin 5 | Nat.testBit 32255139 (5 * p.1.val + p.2.val) = true} ∈
      gs.foldl step Free) : False := by
  let T : Table := {p | Nat.testBit 32255139 (5 * p.1.val + p.2.val) = true}
  obtain ⟨S,hfree,hcard,hclosure⟩ := target_frontier gs T hfit
  have hEnt : ∀ p q : Fin 5 × Fin 5, (∀ z ∈ S, p ∈ z → q ∈ z) → p ∈ T → q ∈ T := by
    intro p q h
    refine hclosure (fun z => p ∈ z → q ∈ z) ?_ h
    intro a b ha hb
    exact ⟨fun hx => ⟨ha hx.1, hb hx.2⟩, fun hx => hx.imp ha hb⟩
  rcases axisProfiles61385 T S (by omega) hfree hEnt with ⟨m,hm,f,hf⟩ | ⟨m,hm,f,hf⟩
  · exact profileObstruction61385 hm false f hf
  · exact profileObstruction61385 hm true f hf

end PEqualNP.Outside.L_meta_61385_aux

theorem PEqualNP.Outside.L_meta_61385 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 32255139 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  rintro ⟨gs,hsize,hfit⟩
  exact PEqualNP.Outside.L_meta_61385_aux.solve gs hsize hfit
