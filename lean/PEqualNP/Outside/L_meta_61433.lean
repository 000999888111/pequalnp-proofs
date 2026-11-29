import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61433_aux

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

def Forest (U T : Finset Table) (P : Finset Table → Table → Prop) : Prop :=
  ∃ f : Table → Finset Table, (T : Set Table).PairwiseDisjoint f ∧
    (∀ t ∈ T, f t ⊆ U) ∧ ∀ t ∈ T, P (f t) t

def TreeClosed (P : Finset Table → Table → Prop) : Prop :=
  (∀ t, P {t} t) ∧
  ∀ U V a b, Disjoint U V → P U a → P V b →
    P (U ∪ V) (a ∩ b) ∧ P (U ∪ V) (a ∪ b)

private theorem rollback_strict (A : Set Table) (g : Gate) (T : Finset Table)
    (hT : ∀ t ∈ T, t ∈ step A g) :
    ∃ U : Finset Table, (∀ t ∈ U, t ∈ A) ∧ U.card ≤ T.card + 1 ∧ Entails U T ∧
      ∀ P B, TreeClosed P → Forest B U P → U.card = T.card + 1 → Forest B T P := by
  classical
  by_cases hA : ∀ t ∈ T, t ∈ A
  · exact ⟨T, hA, Nat.le_succ _, fun _ _ h => h, fun _ _ _ _ h => (by omega : False).elim⟩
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
  refine ⟨U, ?_, hcard, ?_, ?_⟩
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
  · intro P B hP ⟨f,hdis,hsub,hfit⟩ hsz
    have hk := Finset.card_erase_of_mem hv
    have hpos := Finset.card_pos.mpr (⟨v,hv⟩ : T.Nonempty)
    have fresh1 : g.1 ∉ insert g.2.1 (T.erase v) := by
      intro hh
      have hh' : U = insert g.2.1 (T.erase v) := Finset.insert_eq_of_mem hh
      have h := Finset.card_insert_le g.2.1 (T.erase v)
      rw [hh'] at hsz
      omega
    have fresh2 : g.2.1 ∉ T.erase v := by
      intro hh
      have hh' : U = insert g.1 (T.erase v) := by dsimp only [U]; rw [Finset.insert_eq_of_mem hh]
      have h := Finset.card_insert_le g.1 (T.erase v)
      rw [hh'] at hsz
      omega
    have h12 : g.1 ≠ g.2.1 := fun h => fresh1 (h.symm ▸ Finset.mem_insert_self _ _)
    have g1U : g.1 ∈ U := Finset.mem_insert_self _ _
    have g2U : g.2.1 ∈ U := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    let L := f g.1 ∪ f g.2.1
    let F (t : Table) := if t = v then L else f t
    have remU {t : Table} (ht : t ∈ T) (hne : t ≠ v) : t ∈ U :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne,ht⟩))
    have leftDis {t : Table} (ht : t ∈ T) (hne : t ≠ v) : Disjoint L (f t) := by
      have e1 : g.1 ≠ t := fun e => fresh1 (e.symm ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne,ht⟩))
      have e2 : g.2.1 ≠ t := fun e => fresh2 (e.symm ▸ Finset.mem_erase.mpr ⟨hne,ht⟩)
      exact Finset.disjoint_union_left.mpr ⟨hdis g1U (remU ht hne) e1, hdis g2U (remU ht hne) e2⟩
    refine ⟨F,?_,?_,?_⟩
    · intro t ht w hw hne
      change Disjoint (F t) (F w)
      by_cases et : t = v
      · have ew : w ≠ v := fun h => hne (et.trans h.symm)
        simpa [F,et,ew] using leftDis hw ew
      · by_cases ew : w = v
        · simpa [F,et,ew] using (leftDis ht et).symm
        · simpa [F,et,ew] using hdis (remU ht et) (remU hw ew) hne
    · intro t ht
      by_cases et : t = v
      · simpa [F, et, L] using Finset.union_subset (hsub _ g1U) (hsub _ g2U)
      · simpa [F, et] using hsub t (remU ht et)
    · intro t ht
      by_cases et : t = v
      · dsimp only [F]
        rw [if_pos et,et,gv.2.2]
        have c := hP.2 _ _ _ _ (hdis g1U g2U h12) (hfit _ g1U) (hfit _ g2U)
        unfold result
        split
        · exact c.1
        · exact c.2
      · simpa [F, et] using hfit t (remU ht et)

theorem frontier_strict (gs : List Gate) (A : Set Table) (T : Finset Table)
    (hT : ∀ t ∈ T, t ∈ gs.foldl step A) :
    ∃ U : Finset Table, (∀ t ∈ U, t ∈ A) ∧ U.card ≤ T.card + gs.length ∧ Entails U T ∧
      ∀ P, TreeClosed P → U.card = T.card + gs.length → Forest U T P := by
  classical
  induction gs using List.reverseRecOn generalizing T with
  | nil =>
    refine ⟨T,hT,by simp,fun _ _ h => h,?_⟩
    intro P hP _
    refine ⟨fun t => {t}, ?_, ?_, fun t _ => hP.1 t⟩
    · intro a ha b hb hne
      change Disjoint ({a} : Finset Table) {b}
      simpa using hne
    · intro t ht
      simpa using ht
  | append_singleton gs g ih =>
    rw [List.foldl_append] at hT
    obtain ⟨V,hV,hvc,ht,hstep⟩ := rollback_strict (gs.foldl step A) g T hT
    obtain ⟨U,hU,huc,hu,htree⟩ := ih V hV
    refine ⟨U,hU,?_,fun P hp h => ht P hp (hu P hp h),?_⟩
    · simp only [List.length_append, List.length_singleton]
      omega
    · intro P hp hsat
      simp only [List.length_append, List.length_singleton] at hsat
      exact hstep P U hp (htree P hp (by omega)) (by omega)

lemma profiles61433 (V : Finset (Set (Fin 5 × Fin 5))) (point : Fin 5 → Fin 5 × Fin 5) :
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

lemma axisProfiles61433 (T : Set (Fin 5 × Fin 5)) (S : Finset (Set (Fin 5 × Fin 5)))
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
  · obtain ⟨f, hf⟩ := profiles61433 R (fun i => (i,0))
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
    obtain ⟨f, hf⟩ := profiles61433 C (fun i => (0,i))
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

private def comparablePairs61433 {α : Type} [DecidableEq α] (S : Finset α)
    (r : α → α → Prop) [∀ i j, Decidable (r i j)] : Finset (α × α) :=
  (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ r p.1 p.2)

private theorem memComparablePairs61433 {α : Type} [DecidableEq α] {S : Finset α}
    {r : α → α → Prop} [∀ i j, Decidable (r i j)] {p : α × α} :
    p ∈ comparablePairs61433 S r ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ r p.1 p.2 := by
  simp [comparablePairs61433, and_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem cubePairs61433 : ∀ S : Finset (Finset (Fin 3)), S.card = 5 →
    4 ≤ (comparablePairs61433 S (· ⊆ ·)).card := by
  decide

private def profileLe61433 (col : Bool) (i j : Fin 5) : Prop :=
  ∀ k : Fin 5,
    Nat.testBit 26882113 (if col then 5*k.val+i.val else 5*i.val+k.val) = true →
    Nat.testBit 26882113 (if col then 5*k.val+j.val else 5*j.val+k.val) = true

private def profileLeDec61433 (col : Bool) (i j : Fin 5) :
    Decidable (profileLe61433 col i j) :=
  inferInstanceAs (Decidable (∀ k : Fin 5,
    Nat.testBit 26882113 (if col then 5*k.val+i.val else 5*i.val+k.val) = true →
    Nat.testBit 26882113 (if col then 5*k.val+j.val else 5*j.val+k.val) = true))

private theorem profileDistinct61433 : ∀ (col : Bool) (i j : Fin 5),
    profileLe61433 col i j → profileLe61433 col j i → i = j := by
  unfold profileLe61433
  decide

private theorem profilePairCount61433 (col : Bool) :
    (@comparablePairs61433 (Fin 5) inferInstance Finset.univ (profileLe61433 col)
      (profileLeDec61433 col)).card ≤ 2 := by
  cases col <;> decide

private theorem profileObstruction61433 {m : Nat} (hm : m ≤ 3) (col : Bool)
    (f : Fin 5 → Finset (Fin m))
    (h : ∀ i j : Fin 5, f i ⊆ f j → ∀ k : Fin 5,
      Nat.testBit 26882113 (if col then 5*k.val+i.val else 5*i.val+k.val) = true →
      Nat.testBit 26882113 (if col then 5*k.val+j.val else 5*j.val+k.val) = true) : False := by
  letI : ∀ i j, Decidable (profileLe61433 col i j) := profileLeDec61433 col
  let pad : Fin m ↪ Fin 3 := ⟨Fin.castLE hm, Fin.castLE_injective hm⟩
  let g : Fin 5 → Finset (Fin 3) := fun i => (f i).map pad
  have hgSub {i j} (hij : g i ⊆ g j) : profileLe61433 col i j :=
    h i j (Finset.map_subset_map.mp hij)
  have g_inj : Function.Injective g := by
    intro i j e
    exact profileDistinct61433 col i j (hgSub e.le) (hgSub e.ge)
  let S : Finset (Finset (Fin 3)) := Finset.univ.map ⟨g, g_inj⟩
  have hS : S.card = 5 := by simp [S]
  have leS (p : Finset (Fin 3)) (hp : p ∈ S) : g (Function.invFun g p) = p := by
    apply Function.invFun_eq
    simpa [S] using hp
  have h_count : (comparablePairs61433 S (· ⊆ ·)).card ≤
      (comparablePairs61433 Finset.univ (profileLe61433 col)).card := by
    let u : Finset (Fin 3) × Finset (Fin 3) → Fin 5 × Fin 5 :=
      fun p => (Function.invFun g p.1, Function.invFun g p.2)
    apply Finset.card_le_card_of_injOn u
    · intro p hp
      have ⟨h1, h2, hne, hle⟩ := memComparablePairs61433.mp hp
      apply memComparablePairs61433.mpr
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_, hgSub ?_⟩
      · intro e
        exact hne ((leS p.1 h1).symm.trans (congrArg g e |>.trans (leS p.2 h2)))
      · show g (Function.invFun g p.1) ⊆ g (Function.invFun g p.2)
        rwa [leS p.1 h1, leS p.2 h2]
    · intro p hp q hq e
      have ⟨hp1, hp2, _, _⟩ := memComparablePairs61433.mp hp
      have ⟨hq1, hq2, _, _⟩ := memComparablePairs61433.mp hq
      apply Prod.ext
      · exact (leS p.1 hp1).symm.trans
          ((congrArg g (congrArg Prod.fst e)).trans (leS q.1 hq1))
      · exact (leS p.2 hp2).symm.trans
          ((congrArg g (congrArg Prod.snd e)).trans (leS q.2 hq2))
  have hb := cubePairs61433 S hS
  have h2 := profilePairCount61433 col
  omega

def target : Table := {p | Nat.testBit 26882113 (5 * p.1.val + p.2.val) = true}

theorem tight_realization (gs : List Gate) (hg : gs.length ≤ 7)
    (ht : target ∈ gs.foldl step Free) (P : Finset Table → Table → Prop)
    (hc : TreeClosed P) : ∃ V : Finset Table, V.card ≤ 8 ∧
      (∀ t ∈ V, IsRow t ∨ IsCol t) ∧ P V target := by
  classical
  obtain ⟨U,hUF,hUcard,hEnt,hForest⟩ := frontier_strict gs Free {target} (by simpa using ht)
  have hp : ∀ p q : Fin 5 × Fin 5,
      (∀ z ∈ U, p ∈ z → q ∈ z) → p ∈ target → q ∈ target := by
    intro p q h
    refine hEnt (fun z => p ∈ z → q ∈ z) ?_ h target (Finset.mem_singleton_self _)
    intro a b ha hb
    exact ⟨fun hx => ⟨ha hx.1, hb hx.2⟩, fun hx => hx.imp ha hb⟩
  have h8 : U.card = 8 := by
    rw [Finset.card_singleton] at hUcard
    by_contra h
    rcases axisProfiles61433 target U (by omega) hUF hp with ⟨m,hm,f,hf⟩ | ⟨m,hm,f,hf⟩
    · exact profileObstruction61433 hm false f hf
    · exact profileObstruction61433 hm true f hf
  have hsat : U.card = ({target} : Finset Table).card + gs.length := by
    rw [Finset.card_singleton] at hUcard ⊢
    omega
  obtain ⟨f,_,hs,hp⟩ := hForest P hc hsat
  have hsub := hs target (Finset.mem_singleton_self _)
  refine ⟨f target, le_trans (Finset.card_le_card hsub) h8.le, ?_, hp target (Finset.mem_singleton_self _)⟩
  intro t ht
  exact hUF t (hsub ht)

def stripe (col : Bool) (m : Fin 32) : Table :=
  {p | m.val.testBit (if col then p.2.val else p.1.val) = true}

def pack (v : Fin 5 → Bool) : Fin 32 :=
  ⟨(if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0) +
    (if v 3 then 8 else 0) + (if v 4 then 16 else 0), by split <;> split <;> split <;> split <;> split <;> decide⟩

private theorem pack_bit : ∀ (v : Fin 5 → Bool) (i : Fin 5),
    (pack v).val.testBit i.val = v i := by decide

private theorem row_mask (t : Table) (h : IsRow t) : ∃ m, stripe false m = t := by
  classical
  obtain ⟨a,rfl⟩ := h
  refine ⟨pack (fun i => decide (i ∈ a)), ?_⟩
  ext p
  change (pack (fun i : Fin 5 => decide (i ∈ a))).val.testBit p.1.val = true ↔ p.1 ∈ a
  simp only [pack_bit, decide_eq_true_eq]

private theorem col_mask (t : Table) (h : IsCol t) : ∃ m, stripe true m = t := by
  classical
  obtain ⟨a,rfl⟩ := h
  refine ⟨pack (fun i => decide (i ∈ a)), ?_⟩
  ext p
  change (pack (fun i : Fin 5 => decide (i ∈ a))).val.testBit p.2.val = true ↔ p.2 ∈ a
  simp only [pack_bit, decide_eq_true_eq]

private theorem enumerate_masks (col : Bool) (V : Finset Table)
    (h : ∀ t ∈ V, ∃ m, stripe col m = t) :
    ∃ M : Finset (Fin 32), M.card = V.card ∧ M.image (stripe col) = V := by
  classical
  let f (t : Table) : Fin 32 := if ht : t ∈ V then Classical.choose (h t ht) else 0
  have hf (t : Table) (ht : t ∈ V) : stripe col (f t) = t := by
    dsimp only [f]
    rw [dif_pos ht]
    exact Classical.choose_spec (h t ht)
  let M := V.image f
  have hei : M.image (stripe col) = V := by
    ext t
    constructor
    · intro ht
      obtain ⟨m,hm,he⟩ := Finset.mem_image.mp ht
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hm
      rw [hf u hu] at he
      exact he ▸ hu
    · intro ht
      exact Finset.mem_image.mpr ⟨f t, Finset.mem_image_of_mem f ht, hf t ht⟩
  refine ⟨M,le_antisymm Finset.card_image_le ?_,hei⟩
  rw [← hei]
  exact Finset.card_image_le

def PointOrder (U : Finset Table) (t : Table) : Prop :=
  ∀ p q : Fin 5 × Fin 5, (∀ z ∈ U, p ∈ z → q ∈ z) → p ∈ t → q ∈ t

theorem pointOrder_closed : TreeClosed PointOrder := by
  classical
  refine ⟨?_,?_⟩
  · intro t p q h
    exact h _ (Finset.mem_singleton_self t)
  · intro U V a b _ ha hb
    constructor <;> intro p q h hp
    · exact ⟨ha p q (fun z hz => h z (Finset.mem_union_left _ hz)) hp.1,
        hb p q (fun z hz => h z (Finset.mem_union_right _ hz)) hp.2⟩
    · exact hp.imp (ha p q (fun z hz => h z (Finset.mem_union_left _ hz)))
        (hb p q (fun z hz => h z (Finset.mem_union_right _ hz)))

def SideFit (col : Bool) (M : Finset (Fin 32)) : Prop :=
  ∀ i j : Fin 5,
    (∀ m ∈ M, m.val.testBit i.val = true → m.val.testBit j.val = true) →
    ∀ k : Fin 5, Nat.testBit 26882113 (if col then 5*k.val+i.val else 5*i.val+k.val) = true →
      Nat.testBit 26882113 (if col then 5*k.val+j.val else 5*j.val+k.val) = true

theorem canonical_mask_sets (S : Finset Table) (hSize : S.card ≤ 8)
    (hFree : ∀ z ∈ S, IsRow z ∨ IsCol z) (hEnt : PointOrder S target) :
    ∃ R C : Finset (Fin 32), R.card = 4 ∧ C.card = 4 ∧
      R.image (stripe false) ∪ C.image (stripe true) = S ∧ SideFit false R ∧ SideFit true C := by
  classical
  let RS := S.filter IsRow
  let CS := S.filter (fun z => ¬ IsRow z)
  have hcards : RS.card + CS.card = S.card := Finset.card_filter_add_card_filter_not IsRow
  have hparts : RS ∪ CS = S := by
    ext t
    by_cases hh : IsRow t <;> simp [RS,CS,hh]
  obtain ⟨R,rCard,rEq⟩ := enumerate_masks false RS (fun z hz => row_mask z (Finset.mem_filter.mp hz).2)
  obtain ⟨C,cCard,cEq⟩ := enumerate_masks true CS (fun z hz => by
    have hp := Finset.mem_filter.mp hz
    exact col_mask z ((hFree z hp.1).resolve_left hp.2))
  have hsplit : R.image (stripe false) ∪ C.image (stripe true) = S := by rw [rEq,cEq,hparts]
  have hfr : SideFit false R := by
    intro i j h k hk
    refine hEnt (i,k) (j,k) ?_ hk
    intro z hz hi
    rw [← hsplit, Finset.mem_union] at hz
    rcases hz with hz | hz
    · obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hz
      exact h m hm hi
    · obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hz
      exact hi
  have hfc : SideFit true C := by
    intro i j h k hk
    refine hEnt (k,i) (k,j) ?_ hk
    intro z hz hi
    rw [← hsplit, Finset.mem_union] at hz
    rcases hz with hz | hz
    · obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hz
      exact hi
    · obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hz
      exact h m hm hi
  have four (col : Bool) (M : Finset (Fin 32)) (hFit : SideFit col M) : 4 ≤ M.card := by
    by_contra! h
    let e := M.equivFin
    let f (i : Fin 5) : Finset (Fin M.card) := Finset.univ.filter
      (fun k => (e.symm k).val.val.testBit i.val = true)
    apply profileObstruction61433 (by omega : M.card ≤ 3) col f
    intro i j hij
    apply hFit i j
    intro m hm hi
    have hm' : e ⟨m,hm⟩ ∈ f i := by simpa [f] using hi
    have hc' := hij hm'
    simpa [f] using hc'
  have hr := four false R hfr
  have hc := four true C hfc
  exact ⟨R,C,by omega,by omega,hsplit,hfr,hfc⟩

theorem sort_stripes (R C : Finset (Fin 32)) :
    (((R.sort).map (stripe false) ++ (C.sort).map (stripe true)).toFinset : Finset Table) =
      R.image (stripe false) ∪ C.image (stripe true) := by
  classical
  ext t
  simp only [List.mem_toFinset, List.mem_append, List.mem_map, Finset.mem_sort,
    Finset.mem_union, Finset.mem_image]

theorem side_separates (col : Bool) (M : Finset (Fin 32)) (hFit : SideFit col M) (i j k : Fin 5)
    (hp : Nat.testBit 26882113 (if col then 5*k.val+i.val else 5*i.val+k.val) = true)
    (hn : Nat.testBit 26882113 (if col then 5*k.val+j.val else 5*j.val+k.val) = false) :
    ∃ m ∈ M, m.val.testBit i.val = true ∧ m.val.testBit j.val = false := by
  classical
  by_contra h
  have hm (m : Fin 32) (hM : m ∈ M) (hi : m.val.testBit i.val = true) : m.val.testBit j.val = true := by
    cases e : m.val.testBit j.val
    · exact (h ⟨m,hM,hi,e⟩).elim
    · rfl
  have ht := hFit i j hm k hp
  rw [hn] at ht
  contradiction

def axisChoices (col : Bool) : List (List (Fin 32)) :=
  if col then [
    [3, 12, 21, 26],
    [3, 12, 22, 25],
    [3, 13, 20, 26],
    [3, 13, 22, 24],
    [3, 14, 20, 25],
    [3, 14, 21, 24],
    [5, 10, 19, 28],
    [5, 10, 22, 25],
    [5, 11, 18, 28],
    [5, 11, 22, 24],
    [5, 14, 18, 25],
    [5, 14, 19, 24],
    [6, 9, 19, 28],
    [6, 9, 21, 26],
    [6, 11, 17, 28],
    [6, 11, 21, 24],
    [6, 13, 17, 26],
    [6, 13, 19, 24],
    [7, 9, 18, 28],
    [7, 9, 20, 26],
    [7, 10, 17, 28],
    [7, 10, 20, 25],
    [7, 12, 17, 26],
    [7, 12, 18, 25],
    [9, 14, 18, 21],
    [9, 14, 19, 20],
    [10, 13, 17, 22],
    [10, 13, 19, 20],
    [11, 12, 17, 22],
    [11, 12, 18, 21]
  ] else [
    [3, 12, 21, 26],
    [3, 12, 22, 25],
    [3, 13, 20, 26],
    [3, 13, 22, 24],
    [3, 14, 20, 25],
    [3, 14, 21, 24],
    [5, 10, 19, 28],
    [5, 10, 22, 25],
    [5, 11, 18, 28],
    [5, 11, 22, 24],
    [5, 14, 18, 25],
    [5, 14, 19, 24],
    [6, 9, 19, 28],
    [6, 9, 21, 26],
    [6, 10, 17, 28],
    [6, 11, 17, 28],
    [6, 11, 21, 24],
    [6, 12, 17, 26],
    [6, 13, 17, 26],
    [6, 13, 19, 24],
    [7, 9, 18, 28],
    [7, 9, 20, 26],
    [7, 10, 17, 28],
    [7, 10, 20, 25],
    [7, 12, 17, 26],
    [7, 12, 18, 25],
    [9, 14, 18, 21],
    [9, 14, 19, 20],
    [10, 12, 17, 22],
    [10, 13, 17, 22],
    [10, 13, 19, 20],
    [11, 12, 17, 22],
    [11, 12, 18, 21],
    [14, 18, 21, 25],
    [14, 19, 20, 25],
    [14, 19, 21, 24]
  ]

def separates (x : Fin 32) (i j : Fin 5) : Prop :=
  x.val.testBit i.val = true ∧ x.val.testBit j.val = false

def tbit (col : Bool) (i k : Fin 5) : Bool :=
  Nat.testBit 26882113 (if col then 5*k.val+i.val else 5*i.val+k.val)

def cover (x : Fin 32) : Nat := ((#[0,30,928,924,27648,26650,26400,25368,753664,720918,688800,656020,642048,608274,575008,541200,15728640,14680078,13631904,12583308,11545600,10496010,9446688,8397064,7569408,6488070,5406880,4325508,3247104,2164738,1082400,0] : Array Nat)[x.val]!)
def needed (col : Bool) : Nat := if col then 16510910 else 16510894

def combined (xs : List (Fin 32)) : Nat :=
  xs.foldr (fun x m => cover x ||| m) 0

def axisFits (col : Bool) (xs : List (Fin 32)) : Bool :=
  let n := needed col
  (combined xs &&& n) == n

def above (a : Fin 32) : List (Fin 32) :=
  (List.finRange 32).filter (fun z => decide (a < z))

def axisCandidates (a : Fin 32) : List (List (Fin 32)) :=
  ((above a).sublistsLen 3).map (a :: ·)

def axisClassified (col : Bool) (a : Fin 32) : Bool :=
  (axisCandidates a).all (fun xs => !axisFits col xs || (axisChoices col).contains xs)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem axisClassified_true (col : Bool) (a : Fin 32) : axisClassified col a = true := by
  cases col <;> fin_cases a <;> decide

private theorem cover_sound : ∀ (x : Fin 32) (i j : Fin 5),
    (cover x).testBit (5*i.val+j.val) = true ↔ separates x i j := by
  unfold separates
  decide

private theorem need_sound : ∀ (col : Bool) (i j : Fin 5),
    (needed col).testBit (5*i.val+j.val) = true →
    ∃ k : Fin 5, tbit col i k = true ∧ tbit col j k = false := by
  decide

private theorem need_bound (col : Bool) : needed col < 2^25 := by
  cases col <;> decide

private theorem combined_bit {xs : List (Fin 32)} {x : Fin 32} {b : Nat}
    (hx : x ∈ xs) (hb : (cover x).testBit b = true) : (combined xs).testBit b = true := by
  induction xs with
  | nil => simp at hx
  | cons a as ih =>
    simp only [combined, List.foldr_cons, Nat.testBit_lor, Bool.or_eq_true]
    rcases List.mem_cons.mp hx with rfl | h
    · exact Or.inl hb
    · exact Or.inr (ih h)

theorem axisFits_of_separates (col : Bool) (xs : List (Fin 32))
    (h : ∀ i j k : Fin 5, tbit col i k = true → tbit col j k = false →
      ∃ x ∈ xs, separates x i j) : axisFits col xs = true := by
  unfold axisFits
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_land]
  cases hb : (needed col).testBit b with
  | false => simp
  | true =>
    have hlt : b < 25 := by
      by_contra! hge
      have hpow : 2^25 ≤ 2^b := Nat.pow_le_pow_right (by decide) hge
      exact Bool.noConfusion (hb.symm.trans (Nat.testBit_lt_two_pow ((need_bound col).trans_le hpow)))
    let i : Fin 5 := ⟨b/5, by omega⟩
    let j : Fin 5 := ⟨b%5, by omega⟩
    have he : 5*i.val+j.val = b := by dsimp [i,j]; omega
    obtain ⟨k,hk,hk'⟩ := need_sound col i j (he ▸ hb)
    obtain ⟨x,hx,hsep⟩ := h i j k hk hk'
    rw [combined_bit hx (he ▸ (cover_sound x i j).mpr hsep)]
    rfl

theorem axisChoices_complete_list (col : Bool) (xs : List (Fin 32))
    (hLen : xs.length = 4) (hSorted : xs.SortedLT)
    (h : ∀ i j k : Fin 5, tbit col i k = true → tbit col j k = false →
      ∃ x ∈ xs, separates x i j) : xs ∈ axisChoices col := by
  cases xs with
  | nil => simp at hLen
  | cons a xs =>
    have hs := List.pairwise_cons.mp hSorted.pairwise
    have hAbove : xs ⊆ above a := fun x hx =>
      List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (hs.1 x hx)⟩
    have hAboveSorted : (above a).Pairwise (· < ·) :=
      (List.sortedLT_finRange 32).pairwise.sublist List.filter_sublist
    have hsubl : List.Sublist xs (above a) :=
      List.sublist_of_subperm_of_pairwise (List.subperm_of_subset hs.2.nodup hAbove) hs.2 hAboveSorted
    have hc : a :: xs ∈ axisCandidates a := by
      apply List.mem_map.mpr
      exact ⟨xs, List.mem_sublistsLen.mpr ⟨hsubl, by simpa using hLen⟩, rfl⟩
    have hm := List.all_eq_true.mp (axisClassified_true col a) _ hc
    rw [axisFits_of_separates col (a::xs) h] at hm
    exact List.contains_iff_mem.mp (by simpa using hm)

theorem axisChoices_complete (col : Bool) (A : Finset (Fin 32)) (hc : A.card = 4)
    (h : ∀ i j k : Fin 5, tbit col i k = true → tbit col j k = false →
      ∃ x ∈ A, x.val.testBit i.val = true ∧ x.val.testBit j.val = false) :
    A.sort ∈ axisChoices col := by
  refine axisChoices_complete_list col A.sort (by simpa using hc) (Finset.sortedLT_sort A) ?_
  simpa [separates] using h

abbrev Pt := Fin 5 × Fin 5
abbrev Mask := Fin 32
abbrev Split := List Mask × List Mask

def gate (b : Bool) (A B : Table) : Table := if b then A ∩ B else A ∪ B

def RO0 (U : Finset Table) (t : Table) : Prop :=
  (∀ p q, (∀ u ∈ U, p ∈ u → q ∈ u) → p ∈ t → q ∈ t) ∧
  (∀ p, (∀ u ∈ U, p ∉ u) → p ∉ t) ∧ U.Nonempty

def Decomp (P : Finset Table → Table → Prop) (U : Finset Table) (t : Table) : Prop :=
  U = {t} ∨ ∃ (V W : Finset Table) (s z : Table) (b : Bool),
    V ∪ W = U ∧ Disjoint V W ∧ t = gate b s z ∧ P V s ∧ P W z

def RO1 (U : Finset Table) (t : Table) : Prop := RO0 U t ∧ Decomp RO0 U t
def RO2 (U : Finset Table) (t : Table) : Prop := RO1 U t ∧ Decomp RO1 U t

theorem ro2_leaf (t : Table) : RO2 {t} t := by
  refine ⟨⟨⟨?_, ?_, Finset.singleton_nonempty _⟩, Or.inl rfl⟩, Or.inl rfl⟩
  · exact fun p q h => h t (Finset.mem_singleton_self _)
  · exact fun p h => h t (Finset.mem_singleton_self _)

theorem ro0_gate {V W : Finset Table} {s z : Table} (hs : RO0 V s) (hz : RO0 W z) (b : Bool) :
    RO0 (V ∪ W) (gate b s z) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro p q h
    have h1 := hs.1 p q (fun u hu => h u (Finset.mem_union_left _ hu))
    have h2 := hz.1 p q (fun u hu => h u (Finset.mem_union_right _ hu))
    cases b <;> simp only [gate, Bool.false_eq_true, if_false, if_true, Set.mem_union, Set.mem_inter_iff]
    · exact fun h => h.imp h1 h2
    · exact fun h => ⟨h1 h.1, h2 h.2⟩
  · intro p h
    have h1 := hs.2.1 p (fun u hu => h u (Finset.mem_union_left _ hu))
    have h2 := hz.2.1 p (fun u hu => h u (Finset.mem_union_right _ hu))
    cases b <;> simp only [gate, Bool.false_eq_true, if_false, if_true, Set.mem_union, Set.mem_inter_iff]
    · exact fun h => h.elim h1 h2
    · exact fun h => h1 h.1
  · exact hs.2.2.mono (Finset.subset_union_left)

theorem ro2_gate {V W : Finset Table} {s z : Table} (hs : RO2 V s) (hz : RO2 W z)
    (hd : Disjoint V W) (b : Bool) : RO2 (V ∪ W) (gate b s z) :=
  ⟨⟨ro0_gate hs.1.1 hz.1.1 b, Or.inr ⟨V,W,s,z,b,rfl,hd,rfl,hs.1.1,hz.1.1⟩⟩,
    Or.inr ⟨V,W,s,z,b,rfl,hd,rfl,hs.1,hz.1⟩⟩

noncomputable def leaves (R C : List Mask) : Finset Table := by
  classical exact (R.map (stripe false) ++ C.map (stripe true)).toFinset

theorem mem_leaves {t : Table} {R C : List Mask} : t ∈ leaves R C ↔
    (∃ m ∈ R, stripe false m = t) ∨ (∃ m ∈ C, stripe true m = t) := by
  classical simp [leaves]

def splits : List Mask → List Split
  | [] => [([], [])]
  | x :: xs => (splits xs).map (fun a => (x :: a.1, a.2)) ++
                   (splits xs).map (fun a => (a.1, x :: a.2))

theorem filter_split (f : Mask → Bool) (xs : List Mask) :
    (xs.filter f, xs.filter (fun m => !f m)) ∈ splits xs := by
  induction xs with
  | nil => simp [splits]
  | cons x xs ih =>
    cases h : f x
    · simpa [splits, h] using Or.inr (a := (xs.filter f, x :: xs.filter (fun m => !f m)) ∈
          (splits xs).map (fun a => (x :: a.1, a.2))) (List.mem_map.mpr ⟨_,ih,rfl⟩ :
          (xs.filter f, x :: xs.filter (fun m => !f m)) ∈ (splits xs).map (fun a => (a.1, x :: a.2)))
    · simpa [splits, h] using Or.inl (b := (x :: xs.filter f, xs.filter (fun m => !f m)) ∈
          (splits xs).map (fun a => (a.1, x :: a.2))) (List.mem_map.mpr ⟨_,ih,rfl⟩ :
          (x :: xs.filter f, xs.filter (fun m => !f m)) ∈ (splits xs).map (fun a => (x :: a.1, a.2)))

theorem decomp_leaves {V W : Finset Table} {R C : List Mask}
    (hu : V ∪ W = leaves R C) (hd : Disjoint V W) :
    ∃ r ∈ splits R, ∃ c ∈ splits C, V = leaves r.1 c.1 ∧ W = leaves r.2 c.2 := by
  classical
  let fr := fun m => decide (stripe false m ∈ V)
  let fc := fun m => decide (stripe true m ∈ V)
  refine ⟨_, filter_split fr R, _, filter_split fc C, ?_, ?_⟩
  · ext t
    have hU : t ∈ V → t ∈ leaves R C := fun ht => hu ▸ Finset.mem_union_left W ht
    have hV : t ∈ V → (∃ m ∈ R, stripe false m = t) ∨ (∃ m ∈ C, stripe true m = t) :=
      fun ht => mem_leaves.mp (hU ht)
    simp only [mem_leaves, List.mem_filter, fr, fc, decide_eq_true_eq]
    constructor
    · intro ht
      rcases hV ht with ⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩
      · exact Or.inl ⟨m, ⟨hm, ht⟩, rfl⟩
      · exact Or.inr ⟨m, ⟨hm, ht⟩, rfl⟩
    · rintro (⟨m, ⟨_, hm⟩, rfl⟩ | ⟨m, ⟨_, hm⟩, rfl⟩) <;> exact hm
  · ext t
    have hU : t ∈ W → t ∈ leaves R C := fun ht => hu ▸ Finset.mem_union_right V ht
    have hW : t ∈ W → (∃ m ∈ R, stripe false m = t) ∨ (∃ m ∈ C, stripe true m = t) :=
      fun ht => mem_leaves.mp (hU ht)
    simp only [mem_leaves, List.mem_filter, fr, fc, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · intro ht
      have hnv : t ∉ V := fun hv => Finset.disjoint_left.mp hd hv ht
      rcases hW ht with ⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩
      · exact Or.inl ⟨m, ⟨hm, hnv⟩, rfl⟩
      · exact Or.inr ⟨m, ⟨hm, hnv⟩, rfl⟩
    · rintro (⟨m, ⟨hm,hv⟩, rfl⟩ | ⟨m, ⟨hm,hv⟩, rfl⟩)
      · have h := (mem_leaves (R := R) (C := C)).mpr (Or.inl ⟨m,hm,rfl⟩)
        rw [← hu, Finset.mem_union] at h; exact h.resolve_left hv
      · have h := (mem_leaves (R := R) (C := C)).mpr (Or.inr ⟨m,hm,rfl⟩)
        rw [← hu, Finset.mem_union] at h; exact h.resolve_left hv

theorem ro2_closed : TreeClosed RO2 := by
  refine ⟨ro2_leaf, ?_⟩
  intro U V a b hd ha hb
  exact ⟨ro2_gate ha hb hd true, ro2_gate ha hb hd false⟩

theorem reduce_to_canonical (gs : List Gate) (hg : gs.length ≤ 7)
    (ht : target ∈ gs.foldl step Free) :
    ∃ R C : List (Fin 32), R ∈ axisChoices false ∧ C ∈ axisChoices true ∧
      RO2 (leaves R C) target := by
  classical
  obtain ⟨U, hSize, hFree, hRO⟩ := tight_realization gs hg ht RO2 ro2_closed
  obtain ⟨R,C,hr,hc,hLeaf,hR,hC⟩ := canonical_mask_sets U hSize hFree hRO.1.1.1
  refine ⟨R.sort,C.sort,axisChoices_complete false R hr (side_separates false R hR),
    axisChoices_complete true C hc (side_separates true C hC), ?_⟩
  change RO2 (((R.sort).map (stripe false) ++ (C.sort).map (stripe true)).toFinset) target
  rw [sort_stripes,hLeaf]
  exact hRO

def pts : List Pt := (List.finRange 5).flatMap fun i => (List.finRange 5).map fun j => (i,j)
theorem mem_pts (p : Pt) : p ∈ pts := by
  rcases p with ⟨i,j⟩
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩

def idx (p : Pt) := p.1.val * 5 + p.2.val
theorem idx_inj : Function.Injective idx := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  unfold idx at h
  norm_num at h
  have hi : i.val = k.val := by omega
  have hj : j.val = l.val := by omega
  exact Prod.ext (Fin.ext hi) (Fin.ext hj)

def posBit (p : Pt) : Bool := (26882113 : Nat).testBit (idx p)
def stripBit (col : Bool) (m : Mask) (p : Pt) : Bool := m.val.testBit (if col then p.2.val else p.1.val)
def bigBit (p : Pt) : Bool := stripBit false 28 p || stripBit true 3 p

def pos : List Pt := pts.filter posBit
def neg (second : Bool) : List Pt := pts.filter fun p => !posBit p && (!second || bigBit p)
def side (b col : Bool) (P N : List Pt) (xs : List Mask) (p : Pt) : Bool :=
  (if b then P else N).all fun q =>
    !(if col then q.1 == p.1 else q.2 == p.2) ||
      let (a,z) := if b then (q,p) else (p,q)
      xs.any (fun m => stripBit col m a && !stripBit col m z)

def bits : List Pt → Nat
  | [] => 0
  | p :: ps => (2 ^ idx p) ||| bits ps

theorem bit_any (ps : List Pt) (k : Nat) : (bits ps).testBit k = true ↔ ∃ p ∈ ps, idx p = k := by
  induction ps with
  | nil => simp [bits]
  | cons q qs ih =>
    rw [bits, Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨p,hp,hk⟩)
      · exact ⟨q,Or.inl rfl,h⟩
      · exact ⟨p,Or.inr hp,hk⟩
    · rintro ⟨p,(rfl | hp),hk⟩
      · exact Or.inl hk
      · exact Or.inr ⟨p,hp,hk⟩

theorem bit_bits (ps : List Pt) (p : Pt) : (bits ps).testBit (idx p) = true ↔ p ∈ ps := by
  rw [bit_any]
  exact ⟨fun ⟨q,hq,h⟩ => idx_inj h ▸ hq, fun hp => ⟨p,hp,rfl⟩⟩

def sig (b second col : Bool) (xs : List Mask) : Nat :=
  let N := neg second
  bits ((if b then N else pos).filter (side b col pos N xs))

def want (b second : Bool) : Nat := bits (if b then neg second else pos)

def admissible (b second : Bool) (r c : Split) : Bool :=
  !(r.1.isEmpty && c.1.isEmpty) && !(r.2.isEmpty && c.2.isEmpty) &&
  ((sig b second false r.1 &&& sig b second true c.1) |||
   (sig b second false r.2 &&& sig b second true c.2)) == want b second

theorem sep_leaf {R C : List Mask} {t : Table} (h : RO0 (leaves R C) t) {p q : Pt}
    (hp : p ∈ t) (hq : q ∉ t) : ∃ u ∈ leaves R C, p ∈ u ∧ q ∉ u := by
  classical
  by_contra! hn
  exact hq (h.1 p q hn hp)

theorem good {R C : List Mask} {t : Table} (h : RO0 (leaves R C) t)
    (b second col : Bool) (p : Pt)
    (hp : if b then p ∉ t else p ∈ t)
    (hq : ∀ q ∈ (if b then pos else neg second), if b then q ∈ t else q ∉ t) :
    side b col pos (neg second) (if col then C else R) p = true := by
  unfold side
  apply List.all_eq_true.mpr
  intro q hqmem
  have hqt := hq q hqmem
  apply (Bool.or_eq_true _ _).mpr
  cases hc : col <;> cases hb : b <;> simp [hc, hb] at hp hqt ⊢
  · by_cases he : q.2 = p.2
    · right
      obtain ⟨u,hu,hpu,hqu⟩ := sep_leaf h hp hqt
      rcases mem_leaves.mp hu with ⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩
      · exact ⟨m,hm,hpu, by simpa [stripe, stripBit] using hqu⟩
      · exact False.elim (hqu (by simpa [stripe, he] using hpu))
    · exact Or.inl he
  · by_cases he : q.2 = p.2
    · right
      obtain ⟨u,hu,hqu,hpu⟩ := sep_leaf h hqt hp
      rcases mem_leaves.mp hu with ⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩
      · exact ⟨m,hm,hqu, by simpa [stripe, stripBit] using hpu⟩
      · exact False.elim (hpu (by simpa [stripe, he] using hqu))
    · exact Or.inl he
  · by_cases he : q.1 = p.1
    · right
      obtain ⟨u,hu,hpu,hqu⟩ := sep_leaf h hp hqt
      rcases mem_leaves.mp hu with ⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩
      · exact False.elim (hqu (by simpa [stripe, he] using hpu))
      · exact ⟨m,hm,hpu, by simpa [stripe, stripBit] using hqu⟩
    · exact Or.inl he
  · by_cases he : q.1 = p.1
    · right
      obtain ⟨u,hu,hqu,hpu⟩ := sep_leaf h hqt hp
      rcases mem_leaves.mp hu with ⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩
      · exact False.elim (hpu (by simpa [stripe, he] using hqu))
      · exact ⟨m,hm,hqu, by simpa [stripe, stripBit] using hpu⟩
    · exact Or.inl he

theorem paired_sig {R C : List Mask} {t : Table} (h : RO0 (leaves R C) t)
    (b second : Bool) (p : Pt) (hm : p ∈ (if b then neg second else pos))
    (hp : if b then p ∉ t else p ∈ t)
    (hq : ∀ q ∈ (if b then pos else neg second), if b then q ∈ t else q ∉ t) :
    ((sig b second false R &&& sig b second true C).testBit (idx p)) = true := by
  rw [Nat.testBit_land, Bool.and_eq_true]
  exact ⟨(bit_bits _ _).mpr (List.mem_filter.mpr ⟨hm, good h b second false p hp hq⟩),
    (bit_bits _ _).mpr (List.mem_filter.mpr ⟨hm, good h b second true p hp hq⟩)⟩

theorem admissible_of {r c : Split} {s z : Table} (b second : Bool)
    (hs : RO0 (leaves r.1 c.1) s) (hz : RO0 (leaves r.2 c.2) z)
    (hpos : ∀ p ∈ pos, p ∈ gate b s z) (hneg : ∀ q ∈ neg second, q ∉ gate b s z) :
    admissible b second r c = true := by
  unfold admissible
  have hne {R C : List Mask} (h : (leaves R C).Nonempty) : (!(R.isEmpty && C.isEmpty)) = true := by
    cases R <;> cases C <;> simp_all [leaves]
  rw [hne hs.2.2, hne hz.2.2]
  simp only [Bool.true_and, beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_lor, Nat.testBit_land]
  suffices he : (((sig b second false r.1).testBit k && (sig b second true c.1).testBit k) ||
      ((sig b second false r.2).testBit k && (sig b second true c.2).testBit k)) = true ↔
      (want b second).testBit k = true by cases h1 : (want b second).testBit k <;> simp_all
  constructor
  · intro hh
    rcases (Bool.or_eq_true _ _).mp hh with h | h
    all_goals
      have hx := (Bool.and_eq_true _ _).mp h |>.1
      obtain ⟨p,hp,hk⟩ := (bit_any _ _).mp hx
      exact (bit_any _ _).mpr ⟨p, (List.mem_filter.mp hp).1, hk⟩
  · intro hw
    obtain ⟨p,hp,rfl⟩ := (bit_any _ _).mp hw
    apply (Bool.or_eq_true _ _).mpr
    cases b
    · have ht := hpos p hp
      have hq (q : Pt) (hqmem : q ∈ neg second) : q ∉ s ∧ q ∉ z := by
        simpa [gate] using hneg q hqmem
      rcases ht with h | h
      · exact Or.inl (by simpa only [Nat.testBit_land] using paired_sig hs false second p hp h (fun q hqmem => (hq q hqmem).1))
      · exact Or.inr (by simpa only [Nat.testBit_land] using paired_sig hz false second p hp h (fun q hqmem => (hq q hqmem).2))
    · have ht : p ∉ s ∨ p ∉ z := by
        classical
        by_cases hps : p ∈ s
        · exact Or.inr (fun hpz => hneg p hp ⟨hps,hpz⟩)
        · exact Or.inl hps
      have hq (q : Pt) (hqmem : q ∈ pos) : q ∈ s ∧ q ∈ z := hpos q hqmem
      rcases ht with h | h
      · exact Or.inl (by simpa only [Nat.testBit_land] using paired_sig hs true second p hp h (fun q hqmem => (hq q hqmem).1))
      · exact Or.inr (by simpa only [Nat.testBit_land] using paired_sig hz true second p hp h (fun q hqmem => (hq q hqmem).2))

def ax (col : Bool) (p : Pt) : Fin 5 := if col then p.2 else p.1
def aligns (col : Bool) (p q : Pt) : Bool := if col then q.1 == p.1 else q.2 == p.2
def pairIdx (b col : Bool) (p q : Pt) : Nat := if b then 5*(ax col q).val+(ax col p).val else 5*(ax col p).val+(ax col q).val

def reqAxis (b second col : Bool) (p : Pt) : Nat :=
  let L := ((if b then pos else neg second).filter (aligns col p))
  L.foldr (fun q z => (2^pairIdx b col p q) ||| z) 0

def reqFast (b second col : Bool) (p : Pt) : Nat :=
  let A : Array Nat := match b, second, col with
    | false, false, false => #[14, 29, 19, 11, 7, 448, 928, 608, 352, 224, 14336, 29696, 19456, 11264, 7168, 458752, 950272, 622592, 360448, 229376, 14680064, 30408704, 19922944, 11534336, 7340032]
    | false, false, true => #[30, 960, 30720, 983040, 31457280, 29, 928, 29696, 950272, 30408704, 19, 608, 19456, 622592, 19922944, 11, 352, 11264, 360448, 11534336, 6, 192, 6144, 196608, 6291456]
    | false, true, false => #[14, 29, 16, 8, 4, 448, 928, 512, 256, 128, 14336, 29696, 16384, 8192, 4096, 458752, 950272, 524288, 262144, 131072, 14680064, 30408704, 16777216, 8388608, 4194304]
    | false, true, true => #[2, 64, 2048, 65536, 2097152, 1, 32, 1024, 32768, 1048576, 19, 608, 19456, 622592, 19922944, 11, 352, 11264, 360448, 11534336, 6, 192, 6144, 196608, 6291456]
    | true, false, false => #[1048577, 32, 33792, 1049600, 1081344, 2097154, 64, 67584, 2099200, 2162688, 4194308, 128, 135168, 4198400, 4325376, 8388616, 256, 270336, 8396800, 8650752, 16777232, 512, 540672, 16793600, 17301504]
    | true, false, true => #[1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 33792, 67584, 135168, 270336, 540672, 1049600, 2099200, 4198400, 8396800, 16793600, 1081345, 2162690, 4325380, 8650760, 17301520]
    | true, true, false => #[1048577, 32, 33792, 1049600, 1081344, 2097154, 64, 67584, 2099200, 2162688, 4194308, 128, 135168, 4198400, 4325376, 8388616, 256, 270336, 8396800, 8650752, 16777232, 512, 540672, 16793600, 17301504]
    | true, true, true => #[1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 33792, 67584, 135168, 270336, 540672, 1049600, 2099200, 4198400, 8396800, 16793600, 1081345, 2162690, 4325380, 8650760, 17301520]
  A[(idx p)]!

set_option maxRecDepth 4096 in
private theorem reqFast_eq : ∀ (b second col : Bool) (p : Pt), reqFast b second col p = reqAxis b second col p := by
  decide

private theorem bit_reqAxis (b second col : Bool) (p : Pt) (k : Nat) :
    (reqAxis b second col p).testBit k = true ↔
      ∃ q ∈ (if b then pos else neg second), aligns col p q = true ∧ pairIdx b col p q = k := by
  unfold reqAxis
  generalize (if b then pos else neg second) = xs
  induction xs with
  | nil => simp
  | cons q qs ih =>
    by_cases h : aligns col p q = true <;> simp [List.filter_cons, h, Nat.testBit_lor, Nat.testBit_two_pow, ih, List.mem_cons]

private theorem bit_combined (xs : List Mask) (k : Nat) :
    (combined xs).testBit k = true ↔ ∃ m ∈ xs, (cover m).testBit k = true := by
  induction xs with
  | nil => simp [combined]
  | cons a as ih =>
    simp only [combined, List.foldr_cons, Nat.testBit_lor, Bool.or_eq_true]
    change _ ∨ (combined as).testBit k = true ↔ _
    rw [ih]
    constructor
    · rintro (ha | ⟨m,hm,hk⟩)
      · exact ⟨a,List.mem_cons_self,ha⟩
      · exact ⟨m,List.mem_cons_of_mem _ hm,hk⟩
    · rintro ⟨m,hm,hk⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact Or.inl hk
      · exact Or.inr ⟨m,hm,hk⟩

private theorem bit_cover (m : Mask) (i j : Fin 5) :
    (cover m).testBit (5*i.val+j.val) = true ↔ m.val.testBit i.val = true ∧ m.val.testBit j.val = false := by
  exact cover_sound m i j

private theorem side_eq (b second col : Bool) (xs : List Mask) (p : Pt) :
    side b col pos (neg second) xs p = ((combined xs &&& reqFast b second col p) == reqFast b second col p) := by
  rw [reqFast_eq]
  suffices h : side b col pos (neg second) xs p = true ↔
      ((combined xs &&& reqAxis b second col p) == reqAxis b second col p) = true by
    exact Bool.eq_iff_iff.mpr h
  rw [beq_iff_eq]
  have hand : combined xs &&& reqAxis b second col p = reqAxis b second col p ↔
      ∀ k, (reqAxis b second col p).testBit k = true → (combined xs).testBit k = true := by
    constructor
    · intro h k hk
      have h := congrArg (fun x : Nat => x.testBit k) h
      simpa [Nat.testBit_land,hk] using h
    · intro h
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_land]
      cases hk : (reqAxis b second col p).testBit k <;> simp [hk, h k]
  rw [hand]
  unfold side
  simp only [List.all_eq_true]
  have ht (q : Pt) : (combined xs).testBit (pairIdx b col p q) = true ↔
      (let (a,z) := if b then (q,p) else (p,q); xs.any (fun m => stripBit col m a && !stripBit col m z)) = true := by
    cases col <;> cases b <;> simp only [pairIdx, Bool.false_eq_true, ite_false, ite_true, bit_combined, List.any_eq_true,
      bit_cover, stripBit, ax, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · intro h k hk
    obtain ⟨q,hq,ha,rfl⟩ := (bit_reqAxis b second col p k).mp hk
    have h' := h q hq
    change (!aligns col p q || _) = true at h'
    rw [ha] at h'
    exact (ht q).mpr h'
  · intro h q hq
    change (!aligns col p q || _) = true
    by_cases ha : aligns col p q = true
    · rw [ha]
      exact (ht q).mp (h _ ((bit_reqAxis b second col p _).mpr ⟨q,hq,ha,rfl⟩))
    · have ha' : aligns col p q = false := Bool.eq_false_iff.mpr ha
      simp [ha']

def fastSig (b second col : Bool) (xs : List Mask) : Nat :=
  let cm := combined xs
  bits ((if b then neg second else pos).filter fun p =>
    let m := reqFast b second col p
    (cm &&& m) == m)

theorem fastSig_eq (b second col : Bool) (xs : List Mask) : fastSig b second col xs = sig b second col xs := by
  simp only [fastSig, sig]
  congr 1
  congr 1
  funext p
  exact (side_eq b second col xs p).symm

abbrev Key := Nat × Nat × Bool × Bool × Bool × Bool

def key (b second col : Bool) (a : Split) : Key :=
  let m : Mask := if col then 3 else 28
  (fastSig b second col a.1, fastSig b second col a.2, a.1.isEmpty, a.2.isEmpty, a.1 == [m], a.2 == [m])

def kFit (b second : Bool) (r c : Key) : Bool :=
  !(r.2.2.1 && c.2.2.1) && !(r.2.2.2.1 && c.2.2.2.1) &&
    (((r.1 &&& c.1) ||| (r.2.1 &&& c.2.1)) == want b second)

def kExc (r c : Key) : Bool :=
  (r.2.2.2.2.1 && c.2.2.2.2.1) || (r.2.2.2.2.2 && c.2.2.2.2.2)

def kGood (b second : Bool) (k : Key) : Bool := (k.1 ||| k.2.1) == want b second

def keys (b second col : Bool) : List Key :=
  match b, second, col with
  | false, false, false => [(0, 26882113, true, false, false, false),
      (26882113, 0, false, true, false, false)]
  | false, false, true => [(0, 26882113, true, false, false, false),
      (26882113, 0, false, true, false, false)]
  | false, true, false => [(0, 26882113, true, false, false, false),
      (667712, 26214401, false, false, false, false),
      (26214401, 667712, false, false, false, false),
      (26882113, 0, false, true, false, false)]
  | false, true, true => [(0, 26882113, true, false, false, false),
      (26882113, 0, false, true, false, false)]
  | true, false, false => [(0, 6672318, true, false, false, false),
      (924, 6671394, false, false, true, false),
      (924, 6671398, false, false, true, false),
      (101376, 6571966, false, false, false, false),
      (101376, 6603710, false, false, false, false),
      (313248, 6359070, false, false, false, false),
      (6359070, 313248, false, false, false, false),
      (6571966, 101376, false, false, false, false),
      (6603710, 101376, false, false, false, false),
      (6671394, 924, false, false, false, true),
      (6671398, 924, false, false, false, true),
      (6672318, 0, false, true, false, false)]
  | true, false, true => [(0, 6672318, true, false, false, false),
      (924, 6671654, false, false, true, false),
      (924, 6671910, false, false, true, false),
      (17952, 6654366, false, false, false, false),
      (17952, 6654878, false, false, false, false),
      (18364, 6653958, false, false, false, false),
      (295200, 6377118, false, false, false, false),
      (295200, 6377374, false, false, false, false),
      (295868, 6376454, false, false, false, false),
      (6376454, 295868, false, false, false, false),
      (6377118, 295200, false, false, false, false),
      (6377374, 295200, false, false, false, false),
      (6653958, 18364, false, false, false, false),
      (6654366, 17952, false, false, false, false),
      (6654878, 17952, false, false, false, false),
      (6671654, 924, false, false, false, true),
      (6671910, 924, false, false, false, true),
      (6672318, 0, false, true, false, false)]
  | true, true, false => [(0, 6671394, true, false, false, false),
      (6671394, 0, false, true, false, false)]
  | true, true, true => [(0, 6671394, true, false, false, false),
      (17440, 6653954, false, false, false, false),
      (294944, 6376450, false, false, false, false),
      (6376450, 294944, false, false, false, false),
      (6653954, 17440, false, false, false, false),
      (6671394, 0, false, true, false, false)]

def smallMask (col : Bool) : Mask := if col then 3 else 28

def reduced (col : Bool) : List (List Mask) :=
  ((axisChoices col).filter (fun xs => xs.contains (smallMask col))).map (fun xs => xs.filter (· != smallMask col))

def codeList (second col : Bool) : List (List Mask) := if second then reduced col else axisChoices col

def axisCheck (b second col : Bool) (R : List Mask) : Bool :=
  (splits R).all fun r => let k := key b second col r; !kGood b second k || (keys b second col).contains k

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem axisCheckAll (b second col : Bool) :
    ((codeList second col).all (axisCheck b second col)) = true := by
  cases b <;> cases second <;> cases col <;> rfl

private theorem keys_complete {b second col : Bool} {R : List Mask} {r : Split}
    (hR : R ∈ codeList second col) (hr : r ∈ splits R)
    (hg : kGood b second (key b second col r) = true) : key b second col r ∈ keys b second col := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (axisCheckAll b second col) R hR) r hr
  change (!kGood b second _ || _) = true at h
  rw [hg] at h
  exact List.contains_iff_mem.mp h

private theorem key_compare (b second : Bool) :
    ((keys b second false).all fun r => (keys b second true).all fun c =>
      !kFit b second r c || (!second && (b && kExc r c))) = true := by
  cases b <;> cases second <;> rfl

private theorem bit_key_le (b second col : Bool) (r : Split) (k : Nat) :
    ((key b second col r).1.testBit k || (key b second col r).2.1.testBit k) = true →
     (want b second).testBit k = true := by
  simp only [key, fastSig_eq, Bool.or_eq_true]
  rintro (h | h) <;>
    obtain ⟨p,hp,hk⟩ := (bit_any _ _).mp h <;>
    exact (bit_any _ _).mpr ⟨p,(List.mem_filter.mp hp).1,hk⟩

private theorem both_good {b second : Bool} {r c : Split} (hFit : admissible b second r c = true) :
    kGood b second (key b second false r) = true ∧ kGood b second (key b second true c) = true := by
  unfold admissible at hFit
  simp only [Bool.and_eq_true, beq_iff_eq] at hFit
  have hb (i : Nat) := congrArg (fun x : Nat => x.testBit i) hFit.2
  simp only [Nat.testBit_lor, Nat.testBit_land] at hb
  constructor <;> apply beq_iff_eq.mpr <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    rw [Nat.testBit_lor]
  · by_cases hi : (want b second).testBit i = true
    · rw [hi]
      obtain (h | h) := (Bool.or_eq_true _ _).mp ((hb i).trans hi)
      · exact (Bool.or_eq_true _ _).mpr (Or.inl (by simpa [key,fastSig_eq] using ((Bool.and_eq_true _ _).mp h).1))
      · exact (Bool.or_eq_true _ _).mpr (Or.inr (by simpa [key,fastSig_eq] using ((Bool.and_eq_true _ _).mp h).1))
    · have hn := Bool.eq_false_iff.mpr hi
      rw [hn]
      exact Bool.eq_false_iff.mpr (fun hh => hi (bit_key_le b second false r i hh))
  · by_cases hi : (want b second).testBit i = true
    · rw [hi]
      obtain (h | h) := (Bool.or_eq_true _ _).mp ((hb i).trans hi)
      · exact (Bool.or_eq_true _ _).mpr (Or.inl (by simpa [key,fastSig_eq] using ((Bool.and_eq_true _ _).mp h).2))
      · exact (Bool.or_eq_true _ _).mpr (Or.inr (by simpa [key,fastSig_eq] using ((Bool.and_eq_true _ _).mp h).2))
    · have hn := Bool.eq_false_iff.mpr hi
      rw [hn]
      exact Bool.eq_false_iff.mpr (fun hh => hi (bit_key_le b second true c i hh))

private theorem screen {b second : Bool} {R C : List Mask} {r c : Split}
    (hR : R ∈ codeList second false) (hC : C ∈ codeList second true)
    (hr : r ∈ splits R) (hc : c ∈ splits C) (hf : admissible b second r c = true) :
    (!second && (b && kExc (key b second false r) (key b second true c))) = true := by
  have ⟨hgR,hgC⟩ := both_good hf
  have mr := keys_complete hR hr hgR
  have mc := keys_complete hC hc hgC
  have hall := List.all_eq_true.mp (List.all_eq_true.mp (key_compare b second) _ mr) _ mc
  have hfit : kFit b second (key b second false r) (key b second true c) = true := by
    simpa [kFit,key,fastSig_eq,admissible] using hf
  simpa only [hfit, Bool.not_true, Bool.false_or] using hall

private theorem axis_residual (col : Bool) :
    ((axisChoices col).all fun xs => (splits xs).all fun r =>
      (!(r.1 == [smallMask col]) || (reduced col).contains r.2) &&
      (!(r.2 == [smallMask col]) || (reduced col).contains r.1)) = true := by
  cases col <;> rfl

private theorem residual_of {col : Bool} {R : List Mask} {r : Split}
    (hR : R ∈ axisChoices col) (hr : r ∈ splits R) :
    (r.1 = [smallMask col] → r.2 ∈ reduced col) ∧ (r.2 = [smallMask col] → r.1 ∈ reduced col) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (axis_residual col) R hR) r hr
  rw [Bool.and_eq_true] at h
  exact ⟨fun hp => List.contains_iff_mem.mp (by simpa [hp] using h.1),
    fun hp => List.contains_iff_mem.mp (by simpa [hp] using h.2)⟩

theorem pos_iff (p : Pt) : p ∈ pos ↔ p ∈ target := by
  simp [pos,mem_pts,posBit,idx,target,Nat.mul_comm]

theorem neg_iff (second : Bool) (p : Pt) : p ∈ neg second ↔ p ∉ target ∧ (second = true → bigBit p = true) := by
  cases second <;> simp [neg,mem_pts,posBit,idx,target,Nat.mul_comm]

private theorem stripe_inj (col : Bool) : Function.Injective (stripe col) := by
  intro a b h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 5
  · let t : Fin 5 := ⟨k,hk⟩
    let p : Pt := if col then (0,t) else (t,0)
    have hh := Set.ext_iff.mp h p
    change (a.val.testBit (if col then p.2.val else p.1.val) = true ↔
      b.val.testBit (if col then p.2.val else p.1.val) = true) at hh
    cases col <;> simpa [p,t] using Bool.eq_iff_iff.mpr hh
  · have ha := Nat.testBit_lt_two_pow (a.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 5 ≤ k by omega)))
    have hb := Nat.testBit_lt_two_pow (b.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 5 ≤ k by omega)))
    exact ha.trans hb.symm

def two (R : List Mask) : Bool := match R with | a :: b :: _ => a != b | _ => false

private theorem has_two (second : Bool) : ((codeList second false).all two) = true := by
  cases second <;> rfl

private theorem not_singleton {R : List Mask} (second : Bool) (hR : R ∈ codeList second false) (C : List Mask) (z : Table) :
    leaves R C ≠ {z} := by
  classical
  obtain h := List.all_eq_true.mp (has_two second) R hR
  cases R with
  | nil => simp [two] at h
  | cons a as =>
    cases as with
    | nil => simp [two] at h
    | cons b bs =>
      have hn : a ≠ b := by simpa [two] using h
      intro e
      have ha : stripe false a ∈ leaves (a::b::bs) C := mem_leaves.mpr (Or.inl ⟨a,by simp,rfl⟩)
      have hb : stripe false b ∈ leaves (a::b::bs) C := mem_leaves.mpr (Or.inl ⟨b,by simp,rfl⟩)
      rw [e, Finset.mem_singleton] at ha hb
      exact hn (stripe_inj false (ha.trans hb.symm))

private theorem little {a z : Table} (h : RO0 (leaves [28] [3]) a) (ht : target = a ∩ z) :
    ∀ p : Pt, p ∈ a ↔ bigBit p = true := by
  have h0 : (0,0) ∈ a := (ht ▸ (show (0,0) ∈ target by rfl)).1
  have h1 : (2,3) ∈ a := (ht ▸ (show (2,3) ∈ target by rfl)).1
  intro p
  constructor
  · intro ha
    by_contra hn
    apply h.2.1 p _ ha
    intro u hu hp
    rcases mem_leaves.mp hu with ⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩
    · have hm' : m = 28 := by simpa using hm
      subst m
      exact hn ((Bool.or_eq_true _ _).mpr (Or.inl hp))
    · have hm' : m = 3 := by simpa using hm
      subst m
      exact hn ((Bool.or_eq_true _ _).mpr (Or.inr hp))
  · intro hp
    rcases (Bool.or_eq_true _ _).mp hp with hrs | hcs
    · refine h.1 (2,3) p ?_ h1
      intro u hu hpu
      rcases mem_leaves.mp hu with ⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩
      · have hm' : m = 28 := by simpa using hm
        subst m
        exact hrs
      · have hm' : m = 3 := by simpa using hm
        subst m
        exact False.elim ((show (2,3) ∉ stripe true 3 by intro hh; exact Bool.noConfusion hh) hpu)
    · refine h.1 (0,0) p ?_ h0
      intro u hu hpu
      rcases mem_leaves.mp hu with ⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩
      · have hm' : m = 28 := by simpa using hm
        subst m
        exact False.elim ((show (0,0) ∉ stripe false 28 by intro hh; exact Bool.noConfusion hh) hpu)
      · have hm' : m = 3 := by simpa using hm
        subst m
        exact hcs

private theorem finish_small {R C : List Mask} {a z : Table}
    (hR : R ∈ reduced false) (hC : C ∈ reduced true)
    (ha : RO0 (leaves [28] [3]) a) (hz : RO1 (leaves R C) z) (ht : target = a ∩ z) : False := by
  classical
  have hspos (p : Pt) (hp : p ∈ pos) : p ∈ z := ((ht ▸ (pos_iff p).mp hp) : p ∈ a ∩ z).2
  have hsneg (p : Pt) (hp : p ∈ neg true) : p ∉ z := by
    have ⟨hn,hb⟩ := (neg_iff true p).mp hp
    intro hm
    exact hn (ht.symm ▸ ⟨(little ha ht p).mpr (hb rfl),hm⟩)
  rcases hz.2 with he | ⟨V,W,v,w,b,hu,hd,hz,hv,hw⟩
  · exact not_singleton true hR C z he
  · obtain ⟨r,hr,c,hc,rfl,rfl⟩ := decomp_leaves hu hd
    have hFit := admissible_of b true hv hw (hz ▸ hspos) (hz ▸ hsneg)
    have hh := screen (b := b) (second := true) hR hC hr hc hFit
    simp at hh

theorem splitObstruction (R C : List Mask) (hR : R ∈ axisChoices false) (hC : C ∈ axisChoices true)
    (h : RO2 (leaves R C) target) : False := by
  classical
  rcases h.2 with he | ⟨V,W,a,z,b,hu,hd,ht,ha,hz⟩
  · exact not_singleton false hR C target he
  · obtain ⟨r,hr,c,hc,rfl,rfl⟩ := decomp_leaves hu hd
    have hFit := admissible_of b false ha.1 hz.1
      (ht ▸ fun p hp => (pos_iff p).mp hp) (ht ▸ fun p hp => ((neg_iff false p).mp hp).1)
    have hh := screen (b := b) (second := false) hR hC hr hc hFit
    simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true] at hh
    obtain ⟨rfl,hEx⟩ := hh
    have hex : (r.1 = [28] ∧ c.1 = [3]) ∨ (r.2 = [28] ∧ c.2 = [3]) := by
      simpa [kExc,key] using hEx
    have hrr := residual_of hR hr
    have hcc := residual_of hC hc
    rcases hex with ⟨hr',hc'⟩ | ⟨hr',hc'⟩
    · exact finish_small (hrr.1 hr') (hcc.1 hc') (by simpa [hr',hc'] using ha.1) hz ht
    · exact finish_small (hrr.2 hr') (hcc.2 hc') (by simpa [hr',hc'] using hz.1) ha (ht.trans (Set.inter_comm ..))

theorem solve (gs : List Gate) (hg : gs.length ≤ 7)
    (ht : target ∈ gs.foldl step Free) : False := by
  obtain ⟨R,C,hR,hC,h⟩ := reduce_to_canonical gs hg ht
  exact splitObstruction R C hR hC h
end PEqualNP.Outside.L_meta_61433_aux

theorem PEqualNP.Outside.L_meta_61433 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 7 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 26882113 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  rintro ⟨gs, hsize, hfit⟩
  exact PEqualNP.Outside.L_meta_61433_aux.solve gs hsize hfit
