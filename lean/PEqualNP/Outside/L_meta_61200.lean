import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61200_aux.Chunks

open scoped BigOperators

variable {α γ : Type*} [DecidableEq α] [Fintype α]

def Separated (P : Finset (Finset α)) : Prop :=
  ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B

def Closed (key : α → γ) (A : Finset α) : Prop :=
  ∀ u v, key u = key v → u ∈ A → v ∈ A

private theorem close_union (key : α → γ) {A B : Finset α}
    (hA : Closed key A) (hB : Closed key B) : Closed key (A ∪ B) := by
  intro u v eq hu
  rcases Finset.mem_union.mp hu with inA | inB
  · exact Finset.mem_union_left _ (hA u v eq inA)
  · exact Finset.mem_union_right _ (hB u v eq inB)

private theorem apart_insert {C : Finset (Finset α)} {B : Finset α}
    (old : Separated C) (fresh : ∀ A ∈ C, Disjoint B A) : Separated (insert B C) := by
  intro U hU V hV different
  by_cases hUB : U = B
  · subst U
    exact fresh V ((Finset.mem_insert.mp hV).resolve_left (Ne.symm different))
  · have hUC : U ∈ C := (Finset.mem_insert.mp hU).resolve_left hUB
    by_cases hVB : V = B
    · subst V
      exact (fresh U hUC).symm
    · exact old U hUC V ((Finset.mem_insert.mp hV).resolve_left hVB) different

private theorem fresh_insert {C : Finset (Finset α)} {B : Finset α}
    (has : B.Nonempty) (fresh : ∀ A ∈ C, Disjoint B A) : B ∉ C := by
  intro member
  obtain ⟨u,hu⟩ := has
  exact Finset.disjoint_left.mp (fresh B member) hu hu

private theorem bundle (key : α → γ) (P : Finset (Finset α))
    (parts : ∀ A ∈ P, 1 ≤ A.card ∧ A.card ≤ 2 ∧ Closed key A)
    (apart : Separated P) :
    ∃ C : Finset (Finset α), ∃ T : Finset α,
      (∀ U ∈ C, U.card = 2 ∧ Closed key U) ∧ Separated C ∧
      (∀ U ∈ C, Disjoint U T) ∧ T.card ≤ 1 ∧ Closed key T ∧
      (C.biUnion id ∪ T = P.biUnion id) ∧
      2 * C.card + T.card = ∑ U ∈ P, U.card := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨∅, ∅, ?_, ?_, ?_, by simp, ?_, by simp, by simp⟩
    · simp
    · simp [Separated]
    · simp
    · simp [Closed]
  | @insert A P notOld ih =>
    have input := parts A (Finset.mem_insert_self _ _)
    have small U (hU : U ∈ P) := parts U (Finset.mem_insert_of_mem hU)
    have oldApart : Separated P := fun U hU V hV ne =>
      apart U (Finset.mem_insert_of_mem hU) V (Finset.mem_insert_of_mem hV) ne
    obtain ⟨C,T, valid, separated, tailApart, tailSmall, tailClosed, cover, total⟩ := ih small oldApart
    have inputApart : Disjoint A (P.biUnion id) := by
      apply Finset.disjoint_left.mpr
      intro u hu hv
      obtain ⟨U,hU,huU⟩ := Finset.mem_biUnion.mp hv
      exact Finset.disjoint_left.mp
        (apart A (Finset.mem_insert_self _ _) U (Finset.mem_insert_of_mem hU)
          (fun eq => notOld (eq ▸ hU))) hu huU
    rw [← cover, Finset.disjoint_union_right] at inputApart
    have newApart (U : Finset α) (hU : U ∈ C) : Disjoint A U :=
      inputApart.1.mono_right (fun _ hu => Finset.mem_biUnion.mpr ⟨U,hU,hu⟩)
    have covered : (insert A P).biUnion id = A ∪ (C.biUnion id ∪ T) := by
      simp [Finset.biUnion_insert, ← cover]
    rcases (show A.card = 2 ∨ A.card = 1 by omega) with size | size
    · have new : A ∉ C := fresh_insert (Finset.card_pos.mp (by omega)) newApart
      refine ⟨insert A C, T, ?_, apart_insert separated newApart, ?_, tailSmall,
        tailClosed, ?_, ?_⟩
      · intro U hU
        rcases Finset.mem_insert.mp hU with rfl | hU
        · exact ⟨size, input.2.2⟩
        · exact valid U hU
      · intro U hU
        rcases Finset.mem_insert.mp hU with rfl | hU
        · exact inputApart.2
        · exact tailApart U hU
      · simp [covered, Finset.biUnion_insert, Finset.union_assoc]
      · rw [Finset.card_insert_of_notMem new, Finset.sum_insert notOld]
        omega
    · by_cases emptyTail : T.card = 0
      · have eqEmpty := Finset.card_eq_zero.mp emptyTail
        refine ⟨C,A,valid,separated,fun U hU => (newApart U hU).symm,by omega,input.2.2,?_,?_⟩
        · simp [covered, eqEmpty, Finset.union_comm]
        · rw [Finset.sum_insert notOld]
          omega
      · let B := A ∪ T
        have sizeB : B.card = 2 := by
          rw [Finset.card_union_of_disjoint inputApart.2]
          omega
        have fresh (U : Finset α) (hU : U ∈ C) : Disjoint B U :=
          Finset.disjoint_union_left.mpr ⟨newApart U hU, (tailApart U hU).symm⟩
        have new : B ∉ C := fresh_insert (Finset.card_pos.mp (by omega)) fresh
        refine ⟨insert B C, ∅, ?_, apart_insert separated fresh, by simp, by simp,
          by simp [Closed], ?_, ?_⟩
        · intro U hU
          rcases Finset.mem_insert.mp hU with rfl | hU
          · exact ⟨sizeB, close_union key input.2.2 tailClosed⟩
          · exact valid U hU
        · simp [covered, Finset.biUnion_insert, B, Finset.union_left_comm, Finset.union_assoc,
            Finset.union_comm]
        · rw [Finset.card_insert_of_notMem new, Finset.sum_insert notOld]
          simp only [Finset.card_empty, add_zero]
          omega

theorem from_fibers [DecidableEq γ] (key : α → γ)
    (small : ∀ u, (Finset.univ.filter (fun v => key v = key u)).card ≤ 2) :
    ∃ C : Finset (Finset α), ∃ T : Finset α,
      (∀ U ∈ C, U.card = 2 ∧ Closed key U) ∧ Separated C ∧
      (∀ U ∈ C, Disjoint U T) ∧ Closed key T ∧
      C.card = Fintype.card α / 2 ∧ T.card = Fintype.card α % 2 := by
  classical
  let fiber (u : α) := Finset.univ.filter (fun v => key v = key u)
  let P := Finset.univ.image fiber
  have all (u : α) : u ∈ fiber u := by simp [fiber]
  have parts (A : Finset α) (hA : A ∈ P) : 1 ≤ A.card ∧ A.card ≤ 2 ∧ Closed key A := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hA
    refine ⟨Finset.card_pos.mpr ⟨u,all u⟩,small u,?_⟩
    intro v w eq hv
    have old : key v = key u := (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm.trans old⟩
  have sep : Separated P := by
    intro A hA B hB ne
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hB
    apply Finset.disjoint_left.mpr
    intro w hu hv
    have h : key u = key v := ((Finset.mem_filter.mp hu).2).symm.trans (Finset.mem_filter.mp hv).2
    exact ne (by simp [fiber,h])
  have cover : P.biUnion id = Finset.univ := by
    ext u
    simp only [Finset.mem_univ, iff_true]
    exact Finset.mem_biUnion.mpr ⟨fiber u,Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩,all u⟩
  have cardEq : Fintype.card α = ∑ U ∈ P, U.card := by
    rw [← Finset.card_univ, ← cover, Finset.card_biUnion]
    · rfl
    · intro U hu V hv ne
      exact sep U hu V hv ne
  obtain ⟨C,T,good,separated,tailApart,smallTail,tailClosed,_,total⟩ := bundle key P parts sep
  refine ⟨C,T,good,separated,tailApart,tailClosed,?_,?_⟩ <;> omega

theorem selected_card {C W : Finset (Finset α)} {T : Finset α} (hW : W ⊆ C)
    (good : ∀ U ∈ C, U.card = 2) (sep : Separated C)
    (tailApart : ∀ U ∈ C, Disjoint U T) :
    (W.biUnion id ∪ T).card = 2 * W.card + T.card := by
  classical
  have apart : Disjoint (W.biUnion id) T := by
    apply Finset.disjoint_left.mpr
    intro p hp ht
    obtain ⟨U,hU,hp⟩ := Finset.mem_biUnion.mp hp
    exact Finset.disjoint_left.mp (tailApart U (hW hU)) hp ht
  rw [Finset.card_union_of_disjoint apart, Finset.card_biUnion]
  · have count : (∑ U ∈ W, U.card) = ∑ _U ∈ W, 2 :=
      Finset.sum_congr rfl fun U hU => good U (hW hU)
    simp [count, Nat.mul_comm]
  · exact fun _ ha _ hb ne => sep _ (hW ha) _ (hW hb) ne

theorem selected_closed {key : α → γ} {C W : Finset (Finset α)} {T : Finset α}
    (hW : W ⊆ C) (hC : ∀ U ∈ C, Closed key U) (hT : Closed key T) :
    Closed key (W.biUnion id ∪ T) := by
  apply close_union key _ hT
  intro u v eq hu
  obtain ⟨U,hU,hu⟩ := Finset.mem_biUnion.mp hu
  exact Finset.mem_biUnion.mpr ⟨U,hU,hC U (hW hU) u v eq hu⟩

theorem recover_members {C W Z : Finset (Finset α)} {T : Finset α}
    (subW : W ⊆ C) (subZ : Z ⊆ C) (good : ∀ U ∈ C, 0 < U.card)
    (sep : Separated C) (tailApart : ∀ U ∈ C, Disjoint U T)
    (eq : W.biUnion id ∪ T = Z.biUnion id ∪ T) : W = Z := by
  have included (M N : Finset (Finset α)) (hm : M ⊆ C) (hn : N ⊆ C)
      (cover : M.biUnion id ∪ T = N.biUnion id ∪ T) : M ⊆ N := by
    intro U hU
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (good U (hm hU))
    have active : u ∈ M.biUnion id ∪ T := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨U,hU,hu⟩)
    rw [cover] at active
    have out : u ∉ T := fun ht => Finset.disjoint_left.mp (tailApart U (hm hU)) hu ht
    obtain ⟨V,hV,hv⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp active).resolve_right out)
    have same : U = V := by
      by_contra different
      exact Finset.disjoint_left.mp (sep U (hm hU) V (hn hV) different) hu hv
    exact same ▸ hV
  exact Finset.Subset.antisymm (included W Z subW subZ eq) (included Z W subZ subW eq.symm)

end PEqualNP.Outside.L_meta_61200_aux.Chunks

namespace PEqualNP.Outside.L_meta_61200_aux.Count

open scoped BigOperators

theorem filter_classical {α : Type*} (s : Finset α) (p : α → Prop) (h : DecidablePred p) :
    @Finset.filter α p h s = @Finset.filter α p (fun a => Classical.propDecidable (p a)) s :=
  @Finset.filter_congr_decidable α s p h (fun a => Classical.propDecidable (p a))

theorem ite_classical {α : Type*} (p : Prop) (h : Decidable p) (a b : α) :
    @ite α p h a b = @ite α p (Classical.propDecidable p) a b := by
  by_cases hp : p <;> simp [hp]

theorem sum_ones {α : Type*} (s : Finset α) : (∑ _ ∈ s, (1 : ℕ)) = s.card := by
  simp

def Legal {c m q : ℕ} (view : Fin m → Finset (Fin c)) (f : Fin c → Fin q) : Prop :=
  ∀ j, Set.InjOn f (↑(view j) : Set (Fin c))

def Uses {c k q : ℕ} (port : Fin k → Fin c) (a b : Fin q) (f : Fin c → Fin q) : Prop :=
  ∀ u, f (port u) = a ∨ f (port u) = b

def wanted {k q : ℕ} (a b : Fin q) (g : Fin k → Bool) (u : Fin k) : Fin q :=
  if g u then a else b

noncomputable def changed {c k q : ℕ} (port : Fin k → Fin c) (a b : Fin q)
    (g : Fin k → Bool) (f : Fin c → Fin q) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun u => f (port u) ≠ wanted a b g u

noncomputable def assignments {c m k q : ℕ} (view : Fin m → Finset (Fin c))
    (port : Fin k → Fin c) (a b : Fin q) (g : Fin k → Bool) (d : ℕ) : Finset (Fin c → Fin q) := by
  classical
  exact Finset.univ.filter fun f => Legal view f ∧ Uses port a b f ∧
    (changed port a b g f).card = d

noncomputable def weight {c q : ℕ} (w : Fin c → Fin q → ℕ) (f : Fin c → Fin q) : ℕ :=
  ∏ p, w p (f p)

def coefficient (k d : ℕ) : ℕ :=
  if d % 2 ≤ k % 2 then (k / 2).choose (d / 2) else 0

noncomputable def postedShell {c m k q : ℕ} (view : Fin m → Finset (Fin c))
    (port : Fin k → Fin c) (w : Fin c → Fin q → ℕ) (a b : Fin q)
    (g : Fin k → Bool) (d : ℕ) : ℕ :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let wanted := fun u : Fin k => if g u then a else b
  let assignments := Finset.univ.filter (fun f : Fin c → Fin q =>
    (∀ j, Set.InjOn f (↑(view j) : Set (Fin c))) ∧
    (∀ u, f (port u) = a ∨ f (port u) = b) ∧
    (Finset.univ.filter (fun u : Fin k => f (port u) ≠ wanted u)).card = d)
  ∑ f ∈ assignments, ∏ p : Fin c, w p (f p)

theorem postedShell_eq {c m k q : ℕ} (view : Fin m → Finset (Fin c))
    (port : Fin k → Fin c) (w : Fin c → Fin q → ℕ) (a b : Fin q)
    (g : Fin k → Bool) (d : ℕ) :
    postedShell view port w a b g d =
      ∑ f ∈ assignments view port a b g d, weight w f := by
  unfold postedShell
  apply Finset.sum_congr
  · ext f
    simp only [assignments, changed, Legal, Uses, wanted, Finset.mem_filter,
      Finset.mem_univ, true_and, filter_classical, ite_classical]
  · intro f _
    rfl

noncomputable def postedCoefficient (k d : ℕ) : ℕ :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  if d % 2 ≤ k % 2 then (k / 2).choose (d / 2) else 0

theorem postedCoefficient_eq (k d : ℕ) : postedCoefficient k d = coefficient k d := by
  simp only [postedCoefficient, coefficient, ite_classical]

theorem mem_assignments {c m k q : ℕ} {view : Fin m → Finset (Fin c)}
    {port : Fin k → Fin c} {a b : Fin q} {g : Fin k → Bool} {d : ℕ} {f : Fin c → Fin q} :
    f ∈ assignments view port a b g d ↔
      Legal view f ∧ Uses port a b f ∧ (changed port a b g f).card = d := by
  classical
  simp [assignments]

theorem base_eq {c m k q : ℕ} {view : Fin m → Finset (Fin c)}
    {port : Fin k → Fin c} {a b : Fin q} {g : Fin k → Bool} {f : Fin c → Fin q}
    (hf : f ∈ assignments view port a b g 0) (u : Fin k) :
    f (port u) = wanted a b g u := by
  have h := Finset.card_eq_zero.mp (mem_assignments.mp hf).2.2
  by_contra ne
  have member : u ∈ changed port a b g f := by
    classical
    simp [changed,ne]
  rw [h] at member
  exact Finset.notMem_empty _ member

theorem weight_preserved {c q : ℕ} (w : Fin c → Fin q → ℕ) {f f' : Fin c → Fin q}
    (h : ∀ p, w p (f' p) = w p (f p)) : weight w f' = weight w f := by
  exact Finset.prod_congr rfl fun p _ => h p

theorem from_map {α : Type*} [DecidableEq α] {S T : Finset α} {n : ℕ}
    (w : α → ℕ) (encode : α × Fin n → α)
    (into : Set.MapsTo encode ↑(S ×ˢ (Finset.univ : Finset (Fin n))) ↑T)
    (inj : Set.InjOn encode ↑(S ×ˢ (Finset.univ : Finset (Fin n))))
    (same : ∀ x ∈ S ×ˢ (Finset.univ : Finset (Fin n)), w (encode x) = w x.1) :
    (∑ a ∈ S, w a) * n ≤ ∑ a ∈ T, w a := by
  classical
  let P := S ×ˢ (Finset.univ : Finset (Fin n))
  have contained : P.image encode ⊆ T := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact into hx
  calc
    _ = ∑ x ∈ P, w x.1 := by
      change (∑ a ∈ S, w a) * n = ∑ x ∈ S ×ˢ (Finset.univ : Finset (Fin n)), w x.1
      rw [Finset.sum_product, Finset.sum_mul]
      simp [nsmul_eq_mul, Nat.mul_comm]
    _ = ∑ x ∈ P, w (encode x) := (Finset.sum_congr rfl same).symm
    _ = ∑ y ∈ P.image encode, w y := (Finset.sum_image inj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg contained fun _ _ _ => Nat.zero_le _

end PEqualNP.Outside.L_meta_61200_aux.Count

namespace PEqualNP.Outside.L_meta_61200_aux.Flip

open scoped BigOperators Classical

abbrev Legal {c m q : ℕ} (view : Fin m → Finset (Fin c)) (f : Fin c → Fin q) :=
  ∀ j, Set.InjOn f (↑(view j) : Set (Fin c))

def Two {q : ℕ} (a b x : Fin q) : Prop := x = a ∨ x = b

def graph {c m q : ℕ} (view : Fin m → Finset (Fin c)) (a b : Fin q)
    (f : Fin c → Fin q) : SimpleGraph (Fin c) where
  Adj x y := x ≠ y ∧ Two a b (f x) ∧ Two a b (f y) ∧
    ∃ j, x ∈ view j ∧ y ∈ view j
  symm := ⟨by
    rintro x y ⟨xy,hx,hy,j,vx,vy⟩
    exact ⟨xy.symm,hy,hx,j,vy,vx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def component {c m q : ℕ} (view : Fin m → Finset (Fin c)) (a b : Fin q)
    (f : Fin c → Fin q) (p : Fin c) : Finset (Fin c) :=
  ((graph view a b f).connectedComponentMk p).supp.toFinset

theorem component_of_adj {c m q : ℕ} {view : Fin m → Finset (Fin c)} {a b : Fin q}
    {f : Fin c → Fin q} {x y : Fin c} (h : (graph view a b f).Adj x y) :
    component view a b f x = component view a b f y := by
  exact congrArg (fun C : (graph view a b f).ConnectedComponent => C.supp.toFinset)
    (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h)

noncomputable def flip {c m q : ℕ} (view : Fin m → Finset (Fin c)) (a b : Fin q)
    (f : Fin c → Fin q) (pick : Finset (Fin c) → Bool) (p : Fin c) : Fin q :=
  if pick (component view a b f p) then Equiv.swap a b (f p) else f p

private theorem swap_two {q : ℕ} (a b x : Fin q) :
    Two a b (Equiv.swap a b x) ↔ Two a b x := by
  by_cases ha : x = a
  · simp [ha,Two]
  by_cases hb : x = b
  · simp [hb,Two]
  · rw [Equiv.swap_apply_of_ne_of_ne ha hb]

theorem flip_two {c m q : ℕ} (view : Fin m → Finset (Fin c)) (a b : Fin q)
    (f : Fin c → Fin q) (pick : Finset (Fin c) → Bool) (p : Fin c) :
    Two a b (flip view a b f pick p) ↔ Two a b (f p) := by
  unfold flip
  split
  · exact swap_two _ _ _
  · rfl

theorem graph_flip {c m q : ℕ} (view : Fin m → Finset (Fin c)) (a b : Fin q)
    (f : Fin c → Fin q) (pick : Finset (Fin c) → Bool) :
    graph view a b (flip view a b f pick) = graph view a b f := by
  ext x y
  simp only [graph, flip_two]

theorem component_flip {c m q : ℕ} (view : Fin m → Finset (Fin c)) (a b : Fin q)
    (f : Fin c → Fin q) (pick : Finset (Fin c) → Bool) (p : Fin c) :
    component view a b (flip view a b f pick) p = component view a b f p := by
  unfold component
  rw [graph_flip]

theorem flip_involutive {c m q : ℕ} (view : Fin m → Finset (Fin c)) (a b : Fin q)
    (f : Fin c → Fin q) (pick : Finset (Fin c) → Bool) :
    flip view a b (flip view a b f pick) pick = f := by
  funext p
  change (if pick (component view a b (flip view a b f pick) p)
    then Equiv.swap a b (flip view a b f pick p) else flip view a b f pick p) = f p
  rw [component_flip]
  by_cases h : pick (component view a b f p) = true <;> simp [flip,h]

theorem flip_legal {c m q : ℕ} (view : Fin m → Finset (Fin c)) (a b : Fin q)
    (f : Fin c → Fin q) (pick : Finset (Fin c) → Bool) (leg : Legal view f) :
    Legal view (flip view a b f pick) := by
  intro j x hx y hy same
  by_contra ne
  by_cases ax : Two a b (f x)
  · have ay : Two a b (f y) := (flip_two view a b f pick y).mp
      (same ▸ (flip_two view a b f pick x).mpr ax)
    have agree := component_of_adj (show (graph view a b f).Adj x y from ⟨ne,ax,ay,j,hx,hy⟩)
    by_cases h : pick (component view a b f y) = true
    · simp only [flip,agree,if_pos h] at same
      exact ne (leg j hx hy ((Equiv.swap a b).injective same))
    · simp only [flip,agree,if_neg h] at same
      exact ne (leg j hx hy same)
  · have ay : ¬ Two a b (f y) := fun z => ax ((flip_two view a b f pick x).mp
      (same.symm ▸ (flip_two view a b f pick y).mpr z))
    have fixed (p : Fin c) (outside : ¬ Two a b (f p)) : flip view a b f pick p = f p := by
      simp [flip, Equiv.swap_apply_of_ne_of_ne (fun h => outside (Or.inl h)) (fun h => outside (Or.inr h))]
    exact ne (leg j hx hy ((fixed _ ax).symm.trans (same.trans (fixed _ ay))))

theorem flip_weight {c m q : ℕ} (view : Fin m → Finset (Fin c)) (a b : Fin q)
    (f : Fin c → Fin q) (pick : Finset (Fin c) → Bool) (w : Fin c → Fin q → ℕ)
    (balance : ∀ p, w p a = w p b) (p : Fin c) :
    w p (flip view a b f pick p) = w p (f p) := by
  by_cases ha : f p = a
  · by_cases h : pick (component view a b f p) = true <;> simp [flip,h,ha,balance p]
  by_cases hb : f p = b
  · by_cases h : pick (component view a b f p) = true <;> simp [flip,h,hb,balance p]
  · simp [flip,Equiv.swap_apply_of_ne_of_ne ha hb]

private theorem other_unique {q : ℕ} {a b x y z : Fin q}
    (hx : Two a b x) (hy : Two a b y) (hz : Two a b z)
    (xy : x ≠ y) (xz : x ≠ z) : y = z := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;> grind

private theorem component_degree {c m q : ℕ} (view : Fin m → Finset (Fin c))
    (a b : Fin q) (f : Fin c → Fin q) (leg : Legal view f)
    (D : (graph view a b f).ConnectedComponent) (x : D) :
    D.toSimpleGraph.degree x ≤ (Finset.univ.filter (fun j => x.val ∈ view j)).card := by
  classical
  let N := D.toSimpleGraph.neighborFinset x
  let V := Finset.univ.filter (fun j => x.val ∈ view j)
  have edge (y : ↥N) : (graph view a b f).Adj x.val y.val.val :=
    (D.toSimpleGraph.mem_neighborFinset x y.val).mp y.property
  have witness (y : ↥N) : ∃ j, x.val ∈ view j ∧ y.val.val ∈ view j := (edge y).2.2.2
  choose ticket hx hy using witness
  have diff (y : ↥N) : f x.val ≠ f y.val.val :=
    fun eq => (edge y).1 (leg (ticket y) (hx y) (hy y) eq)
  let place (y : ↥N) : ↥V := ⟨ticket y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx y⟩⟩
  change N.card ≤ V.card
  apply Finset.card_le_card_of_injective (f := place)
  intro y z eq
  have ticket_eq : ticket y = ticket z := congrArg Subtype.val eq
  have colors : f y.val.val = f z.val.val := other_unique
    (edge y).2.1 (edge y).2.2.1 (edge z).2.2.1 (diff y) (diff z)
  have hz : z.val.val ∈ view (ticket y) := by
    rw [ticket_eq]
    exact hy z
  exact Subtype.ext (Subtype.ext (leg (ticket y) (hy y) (Finset.mem_coe.mpr hz) colors))

private theorem max_two_ends {X : Type*} [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj]
    (connected : H.Connected) (ends : Finset X)
    (cap : ∀ x, H.degree x ≤ 2) (endCap : ∀ x ∈ ends, H.degree x ≤ 1) : ends.card ≤ 2 := by
  classical
  have point (x : X) : H.degree x + (if x ∈ ends then 1 else 0) ≤ 2 := by
    by_cases h : x ∈ ends
    · simpa [h] using (Nat.add_le_add_right (endCap x h) 1)
    · simpa [h] using cap x
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset X)) (fun x _ => point x)
  have indicator : (∑ x : X, if x ∈ ends then 1 else 0) = ends.card := by
    rw [← Finset.sum_filter]
    simp
  rw [Finset.sum_add_distrib, H.sum_degrees_eq_twice_card_edges, indicator] at total
  have capTotal : 2 * H.edgeFinset.card + ends.card ≤ Fintype.card X * 2 := by
    simpa [nsmul_eq_mul] using total
  have lower : Fintype.card X ≤ H.edgeFinset.card + 1 := by
    simpa only [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card] using
      connected.card_vert_le_card_edgeSet_add_one
  omega

theorem self_mem_component {c m q : ℕ} (view : Fin m → Finset (Fin c)) (a b : Fin q)
    (f : Fin c → Fin q) (x : Fin c) : x ∈ component view a b f x := by
  apply Set.mem_toFinset.mpr
  exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl

theorem component_ports_le_two {c m q k : ℕ} (view : Fin m → Finset (Fin c))
    (port : Fin k → Fin c) (a b : Fin q) (f : Fin c → Fin q) (leg : Legal view f)
    (inj : Function.Injective port)
    (cap : ∀ x, (Finset.univ.filter (fun j => x ∈ view j)).card ≤ 2)
    (endCap : ∀ u, (Finset.univ.filter (fun j => port u ∈ view j)).card ≤ 1)
    (C : Finset (Fin c)) :
    (Finset.univ.filter (fun u => component view a b f (port u) = C)).card ≤ 2 := by
  classical
  let U := Finset.univ.filter (fun u => component view a b f (port u) = C)
  change U.card ≤ 2
  by_cases present : U.Nonempty
  · obtain ⟨u,hu⟩ := present
    let D := (graph view a b f).connectedComponentMk (port u)
    have key (v : Fin k) (hv : v ∈ U) : component view a b f (port v) = C :=
      (Finset.mem_filter.mp hv).2
    have existsPin (v : ↥U) : port v.val ∈ D.supp := by
      apply Set.mem_toFinset.mp
      change port v.val ∈ component view a b f (port u)
      rw [key u hu, ← key v.val v.property]
      exact self_mem_component view a b f (port v.val)
    let embed : ↥U ↪ D := ⟨fun v => ⟨port v.val,existsPin v⟩,
      fun _ _ eq => Subtype.ext (inj (congrArg Subtype.val eq))⟩
    let ends := (Finset.univ : Finset ↥U).map embed
    have low (x : D) : D.toSimpleGraph.degree x ≤ 2 :=
      (component_degree view a b f leg D x).trans (cap x.val)
    have lower (x : D) (hx : x ∈ ends) : D.toSimpleGraph.degree x ≤ 1 := by
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hx
      exact (component_degree view a b f leg D (embed v)).trans (endCap v.val)
    have h := max_two_ends D.toSimpleGraph D.connected_toSimpleGraph ends low lower
    simpa [ends] using h
  · simp [Finset.not_nonempty_iff_eq_empty.mp present]

end PEqualNP.Outside.L_meta_61200_aux.Flip

namespace PEqualNP.Outside.L_meta_61200_aux.Windows

def width (q : Nat) := q + 1

def len (q k : Nat) := ((k + 1) / 2) * (q + 1)

def base (q j : Nat) := (j / 2) * (q + 1)

def start (q : Nat) {k : Nat} (j : Fin k) := base q j.val + j.val % 2

def view (q k : Nat) (j : Fin k) : Finset (Fin (len q k)) :=
  Finset.univ.filter (fun p => start q j ≤ p.val ∧ p.val < start q j + q)

private theorem block_end {q k : Nat} (j : Fin k) :
    base q j.val + (q + 1) ≤ len q k := by
  have hj := j.isLt
  have h : j.val / 2 + 1 ≤ (k + 1) / 2 := by omega
  simpa [base, len, Nat.add_mul] using Nat.mul_le_mul_right (q + 1) h

private theorem parity (n : Nat) : n % 2 = 0 ∨ n % 2 = 1 := by omega

private def cell (q k : Nat) (j : Fin k) (r : Nat) (hr : r ≤ q) : Fin (len q k) :=
  ⟨base q j.val + r, by have h := block_end (q := q) j; omega⟩

def port (q k : Nat) (j : Fin k) : Fin (len q k) :=
  cell q k j (q * (j.val % 2)) (by rcases parity j.val with h | h <;> simp [h])

private theorem mem_view {q k : Nat} {j : Fin k} {p : Fin (len q k)} :
    p ∈ view q k j ↔ start q j ≤ p.val ∧ p.val < start q j + q := by
  simp [view]

theorem intervals {q k : Nat} (_hq : 2 ≤ q) :
    ∀ i : Fin k, ∃ l : Nat, l + q ≤ len q k ∧ view q k i =
      Finset.univ.filter (fun p : Fin (len q k) => l ≤ p.val ∧ p.val < l + q) := by
  intro i
  refine ⟨start q i, ?_, rfl⟩
  have h := block_end (q := q) i
  dsimp [start]
  omega

private theorem block_cell {q k : Nat} (j : Fin k) (r : Nat) (hr : r ≤ q) :
    (cell q k j r hr).val / (q + 1) = j.val / 2 := by
  apply Nat.div_eq_of_lt_le
  · change j.val / 2 * (q + 1) ≤ j.val / 2 * (q + 1) + r
    omega
  · change j.val / 2 * (q + 1) + r < (j.val / 2 + 1) * (q + 1)
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem block_port {q k : Nat} (j : Fin k) :
    (port q k j).val / (q + 1) = j.val / 2 := block_cell j _ _

theorem block_of_mem {q k : Nat} {j : Fin k} {p : Fin (len q k)}
    (hp : p ∈ view q k j) : p.val / (q + 1) = j.val / 2 := by
  obtain ⟨hl, hu⟩ := mem_view.mp hp
  dsimp [start, base] at hl hu
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem port_owner {q k : Nat} (hq : 2 ≤ q) {i j : Fin k}
    (hm : port q k i ∈ view q k j) : i = j := by
  have hb := (block_port (q := q) i).symm.trans (block_of_mem hm)
  have he : base q i.val = base q j.val := by simp only [base, hb]
  obtain ⟨hl, hu⟩ := mem_view.mp hm
  change base q j.val + j.val % 2 ≤ base q i.val + q * (i.val % 2) at hl
  change base q i.val + q * (i.val % 2) < base q j.val + j.val % 2 + q at hu
  rw [he] at hl hu
  apply Fin.ext
  rcases parity i.val with ei | ei <;> rcases parity j.val with ej | ej <;>
    simp only [ei, ej, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at hl hu <;> omega

private theorem port_mem {q k : Nat} (hq : 2 ≤ q) (i : Fin k) :
    port q k i ∈ view q k i := by
  apply mem_view.mpr
  change base q i.val + i.val % 2 ≤ base q i.val + q * (i.val % 2) ∧
    base q i.val + q * (i.val % 2) < base q i.val + i.val % 2 + q
  rcases parity i.val with h | h <;> simp only [h, Nat.mul_zero, Nat.mul_one, Nat.add_zero] <;> omega

theorem shape {q k : Nat} (hq : 2 ≤ q) :
    Function.Injective (port q k) ∧
    (∀ p : Fin (len q k), (Finset.univ.filter (fun j : Fin k => p ∈ view q k j)).card ≤ 2) ∧
    ∀ u : Fin k, (Finset.univ.filter (fun j : Fin k => port q k u ∈ view q k j)).card ≤ 1 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    apply port_owner hq
    rw [h]
    exact port_mem hq j
  · intro p
    let A := Finset.univ.filter (fun j : Fin k => p ∈ view q k j)
    let tag : ↥A → Fin 2 := fun j => ⟨j.val.val % 2, by omega⟩
    have hi : Function.Injective tag := by
      intro i j h
      have h1 : p ∈ view q k i.val := (Finset.mem_filter.mp i.property).2
      have h2 : p ∈ view q k j.val := (Finset.mem_filter.mp j.property).2
      have hb := (block_of_mem h1).symm.trans (block_of_mem h2)
      have ht := congrArg Fin.val h
      change i.val.val % 2 = j.val.val % 2 at ht
      apply Subtype.ext
      apply Fin.ext
      omega
    change A.card ≤ 2
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective tag hi
  · intro u
    have incl : Finset.univ.filter (fun j : Fin k => port q k u ∈ view q k j) ⊆ {u} := by
      intro j hj
      exact Finset.mem_singleton.mpr (port_owner hq (Finset.mem_filter.mp hj).2).symm
    simpa using Finset.card_le_card incl

private theorem paired_oriented {q k : Nat} (hq : 2 ≤ q)
    (f : Fin (len q k) → Fin q) (legal : ∀ j, Set.InjOn f (↑(view q k j) : Set _))
    (i j : Fin k) (hb : i.val / 2 = j.val / 2) (ei : i.val % 2 = 0) (ej : j.val % 2 = 1) :
    f (port q k i) = f (port q k j) := by
  let v : Fin q → Fin (len q k) := fun t => cell q k i t.val (Nat.le_of_lt t.isLt)
  have in_left (t : Fin q) : v t ∈ view q k i := by
    apply mem_view.mpr
    change base q i.val + i.val % 2 ≤ base q i.val + t.val ∧
      base q i.val + t.val < base q i.val + i.val % 2 + q
    rw [ei]
    have h := t.isLt
    omega
  have inj : Function.Injective (fun t : Fin q => f (v t)) := by
    intro t z h
    have ht := congrArg Fin.val (legal i (in_left t) (in_left z) h)
    change base q i.val + t.val = base q i.val + z.val at ht
    exact Fin.ext (by omega)
  obtain ⟨t, ht⟩ := Finite.surjective_of_injective inj (f (port q k j))
  have eqbase : base q i.val = base q j.val := by simp only [base, hb]
  have tzero : t.val = 0 := by
    by_contra hn
    have in_right : v t ∈ view q k j := by
      apply mem_view.mpr
      change base q j.val + j.val % 2 ≤ base q i.val + t.val ∧
        base q i.val + t.val < base q j.val + j.val % 2 + q
      rw [eqbase,ej]
      have h := t.isLt
      omega
    have e := congrArg Fin.val (legal j in_right (port_mem hq j) ht)
    change base q i.val + t.val = base q j.val + q * (j.val % 2) at e
    rw [eqbase, ej, Nat.mul_one] at e
    have h := t.isLt
    omega
  have ep : port q k i = v t := by
    apply Fin.ext
    change base q i.val + q * (i.val % 2) = base q i.val + t.val
    simp [ei, tzero]
  rw [ep]
  exact ht

theorem paired {q k : Nat} (hq : 2 ≤ q) (f : Fin (len q k) → Fin q)
    (legal : ∀ j, Set.InjOn f (↑(view q k j) : Set _)) (i j : Fin k)
    (hb : i.val / 2 = j.val / 2) : f (port q k i) = f (port q k j) := by
  rcases parity i.val with ei | ei <;> rcases parity j.val with ej | ej
  · have h : i = j := Fin.ext (by omega)
    rw [h]
  · exact paired_oriented hq f legal i j hb ei ej
  · exact (paired_oriented hq f legal j i hb.symm ej ei).symm
  · have h : i = j := Fin.ext (by omega)
    rw [h]

private theorem decompose {q k : Nat} {p : Fin (len q k)} {j : Fin k} (hp : p ∈ view q k j) :
    p.val = base q j.val + p.val % (q + 1) := by
  have h := Nat.div_add_mod p.val (q + 1)
  rw [block_of_mem hp] at h
  simpa only [base, Nat.mul_comm (q + 1)] using h.symm

private theorem coord_inj (q a b e : Nat) (hq : 2 ≤ q) (he : e = 0 ∨ e = 1)
    (ha : e ≤ a ∧ a < e + q) (hb : e ≤ b ∧ b < e + q)
    (h : a % q = b % q) : a = b := by
  by_cases ap : a < q
  · rw [Nat.mod_eq_of_lt ap] at h
    by_cases bp : b < q
    · rwa [Nat.mod_eq_of_lt bp] at h
    · have eq : b = q := by rcases he with rfl | rfl <;> omega
      rw [eq, Nat.mod_self] at h
      rcases he with rfl | rfl <;> omega
  · have eq : a = q := by rcases he with rfl | rfl <;> omega
    rw [eq, Nat.mod_self] at h
    by_cases bp : b < q
    · rw [Nat.mod_eq_of_lt bp] at h
      rcases he with rfl | rfl <;> omega
    · rcases he with rfl | rfl <;> omega

theorem all_true {q k : Nat} (hq : 2 ≤ q) (a : Fin q) :
    ∃ f : Fin (len q k) → Fin q,
      (∀ j, Set.InjOn f (↑(view q k j) : Set _)) ∧ ∀ j, f (port q k j) = a := by
  classical
  let z : Fin q := ⟨0, by omega⟩
  let color : Fin (len q k) → Fin q := fun p => ⟨(p.val % (q + 1)) % q, Nat.mod_lt _ (by omega)⟩
  refine ⟨fun p => Equiv.swap z a (color p), ?_, ?_⟩
  · intro j u hu v hv eq
    have h := congrArg Fin.val ((Equiv.swap z a).injective eq)
    change (u.val % (q + 1)) % q = (v.val % (q + 1)) % q at h
    have du := decompose hu
    have dv := decompose hv
    obtain ⟨ul, uh⟩ := mem_view.mp hu
    obtain ⟨vl, vh⟩ := mem_view.mp hv
    dsimp [start] at ul uh vl vh
    have bu : j.val % 2 ≤ u.val % (q + 1) ∧ u.val % (q + 1) < j.val % 2 + q := by omega
    have bv : j.val % 2 ≤ v.val % (q + 1) ∧ v.val % (q + 1) < j.val % 2 + q := by omega
    have e := coord_inj q _ _ _ hq (parity j.val) bu bv h
    apply Fin.ext
    omega
  · intro j
    have h := decompose (port_mem hq j)
    change base q j.val + q * (j.val % 2) = base q j.val + (port q k j).val % (q + 1) at h
    have eq : color (port q k j) = z := by
      apply Fin.ext
      change ((port q k j).val % (q + 1)) % q = 0
      have he : (port q k j).val % (q + 1) = q * (j.val % 2) := by omega
      rw [he]
      rcases parity j.val with e | e <;> simp [e]
    change (Equiv.swap z a) (color (port q k j)) = a
    rw [eq]
    exact Equiv.swap_apply_left z a

end PEqualNP.Outside.L_meta_61200_aux.Windows

namespace PEqualNP.Outside.L_meta_61200_aux.Lower

open scoped BigOperators
open PEqualNP.Outside.L_meta_61200_aux.Chunks PEqualNP.Outside.L_meta_61200_aux.Count PEqualNP.Outside.L_meta_61200_aux.Flip

variable {c m k q : ℕ}

private noncomputable def chooseComponents (view : Fin m → Finset (Fin c))
    (port : Fin k → Fin c) (a b : Fin q) (f : Fin c → Fin q) (M : Finset (Fin k))
    (C : Finset (Fin c)) : Bool := by
  classical
  exact decide (∃ u ∈ M, component view a b f (port u) = C)

private noncomputable def restore (view : Fin m → Finset (Fin c)) (port : Fin k → Fin c)
    (a b : Fin q) (g : Fin k → Bool) (f : Fin c → Fin q) : Fin c → Fin q :=
  flip view a b f (chooseComponents view port a b f (changed port a b g f))

private theorem changed_after (view : Fin m → Finset (Fin c)) (port : Fin k → Fin c)
    {a b : Fin q} (hne : a ≠ b) (g : Fin k → Bool) (f : Fin c → Fin q)
    (base : f ∈ assignments view port a b g 0) (M : Finset (Fin k))
    (stable : Closed (fun u => component view a b f (port u)) M) :
    changed port a b g (flip view a b f (chooseComponents view port a b f M)) = M := by
  classical
  ext u
  simp only [changed, Finset.mem_filter, Finset.mem_univ, true_and]
  have col := base_eq base u
  by_cases hu : u ∈ M
  · have yes : chooseComponents view port a b f M (component view a b f (port u)) = true := by
      change decide (∃ v ∈ M, component view a b f (port v) = component view a b f (port u)) = true
      exact decide_eq_true ⟨u,hu,rfl⟩
    cases h : g u <;> simp [PEqualNP.Outside.L_meta_61200_aux.Flip.flip,yes,col,wanted,h,hne,Ne.symm hne,hu]
  · have no : chooseComponents view port a b f M (component view a b f (port u)) = false := by
      change decide (∃ v ∈ M, component view a b f (port v) = component view a b f (port u)) = false
      exact decide_eq_false fun ⟨v,hv,eq⟩ => hu (stable v u eq hv)
    simp [PEqualNP.Outside.L_meta_61200_aux.Flip.flip,no,col,hu]

private theorem restored (view : Fin m → Finset (Fin c)) (port : Fin k → Fin c)
    {a b : Fin q} (hne : a ≠ b) (g : Fin k → Bool) (f : Fin c → Fin q)
    (base : f ∈ assignments view port a b g 0) (M : Finset (Fin k))
    (stable : Closed (fun u => component view a b f (port u)) M) :
    restore view port a b g (flip view a b f (chooseComponents view port a b f M)) = f := by
  classical
  let pick := chooseComponents view port a b f M
  have delta := changed_after view port hne g f base M stable
  have pickEq : chooseComponents view port a b (flip view a b f pick) M = pick := by
    funext C
    simp only [pick, chooseComponents, component_flip]
  unfold restore
  change flip view a b (flip view a b f pick) (chooseComponents view port a b (flip view a b f pick)
    (changed port a b g (flip view a b f pick))) = f
  rw [show changed port a b g (flip view a b f pick) = M from delta, pickEq]
  exact flip_involutive view a b f pick

private theorem masks (key : Fin k → Finset (Fin c)) (d : ℕ) (parity : d % 2 ≤ k % 2)
    (small : ∀ u, (Finset.univ.filter (fun v => key v = key u)).card ≤ 2) :
    ∃ mask : Fin (coefficient k d) → Finset (Fin k), Function.Injective mask ∧
      ∀ i, (mask i).card = d ∧ Closed key (mask i) := by
  classical
  obtain ⟨C,T,valid,sep,apart,closedTail,cardC,cardT⟩ := from_fibers key small
  let U := if d % 2 = 0 then (∅ : Finset (Fin k)) else T
  have tailCard : U.card = d % 2 := by
    by_cases zero : d % 2 = 0
    · simp [U,zero]
    · have ct : T.card = k % 2 := by simpa using cardT
      simp only [U,zero,if_false]
      omega
  have tailSub : U ⊆ T := by
    by_cases zero : d % 2 = 0 <;> simp [U,zero]
  have tailClosed : Closed key U := by
    by_cases zero : d % 2 = 0
    · simp [U,zero,Closed]
    · simpa [U,zero] using closedTail
  have tailApart (A : Finset (Fin k)) (ha : A ∈ C) : Disjoint A U :=
    (apart A ha).mono_right tailSub
  let P := C.powersetCard (d / 2)
  have size : P.card = coefficient k d := by
    have cc : C.card = k / 2 := by simpa using cardC
    simp [P,coefficient,parity,Finset.card_powersetCard,cc]
  let enumerate : Fin (coefficient k d) ≃ ↥P := (Finset.equivFinOfCardEq size).symm
  let picked (i : Fin (coefficient k d)) : Finset (Finset (Fin k)) := (enumerate i).val
  let mask (i : Fin (coefficient k d)) := (picked i).biUnion id ∪ U
  have subset (i : Fin (coefficient k d)) : picked i ⊆ C :=
    (Finset.mem_powersetCard.mp (enumerate i).property).1
  refine ⟨mask, ?_, ?_⟩
  · intro i j eq
    apply enumerate.injective
    apply Subtype.ext
    exact recover_members (subset i) (subset j) (fun A hA => by rw [(valid A hA).1]; decide)
      sep tailApart eq
  · intro i
    refine ⟨?_,selected_closed (subset i) (fun A hA => (valid A hA).2) tailClosed⟩
    have ct := (Finset.mem_powersetCard.mp (enumerate i).property).2
    change (picked i).card = d / 2 at ct
    change ((picked i).biUnion id ∪ U).card = d
    rw [selected_card (subset i) (fun A hA => (valid A hA).1) sep tailApart,ct,tailCard]
    omega

set_option maxHeartbeats 800000 in
theorem lower (view : Fin m → Finset (Fin c)) (port : Fin k → Fin c)
    (injPort : Function.Injective port)
    (cap : ∀ p, (Finset.univ.filter (fun j : Fin m => p ∈ view j)).card ≤ 2)
    (capPort : ∀ u, (Finset.univ.filter (fun j : Fin m => port u ∈ view j)).card ≤ 1)
    (w : Fin c → Fin q → ℕ) {a b : Fin q} (ab : a ≠ b) (balanced : ∀ p, w p a = w p b)
    (g : Fin k → Bool) (d : ℕ) :
    (∑ f ∈ assignments view port a b g 0, weight w f) * coefficient k d ≤
      ∑ f ∈ assignments view port a b g d, weight w f := by
  classical
  by_cases parity : d % 2 ≤ k % 2
  · let S := assignments view port a b g 0
    let D := assignments view port a b g d
    let n := coefficient k d
    have construction (f : Fin c → Fin q) (hf : f ∈ S) :
        ∃ fn : Fin n → (Fin c → Fin q), Function.Injective fn ∧
          ∀ i, fn i ∈ D ∧ weight w (fn i) = weight w f ∧ restore view port a b g (fn i) = f := by
      have legal : PEqualNP.Outside.L_meta_61200_aux.Count.Legal view f := (mem_assignments.mp hf).1
      let key (u : Fin k) := component view a b f (port u)
      have small (u : Fin k) : (Finset.univ.filter (fun v => key v = key u)).card ≤ 2 :=
        component_ports_le_two view port a b f legal injPort cap capPort (key u)
      obtain ⟨mask,maskInj,valid⟩ := masks key d parity small
      let fn (i : Fin n) := flip view a b f (chooseComponents view port a b f (mask i))
      have delta (i : Fin n) : changed port a b g (fn i) = mask i :=
        changed_after view port ab g f hf _ (valid i).2
      refine ⟨fn, ?_, ?_⟩
      · intro i j eq
        apply maskInj
        rw [← delta i, ← delta j, eq]
      · intro i
        let pick := chooseComponents view port a b f (mask i)
        refine ⟨mem_assignments.mpr ⟨flip_legal view a b f pick legal,?_,?_⟩,
          weight_preserved w (flip_weight view a b f pick w balanced),
          restored view port ab g f hf _ (valid i).2⟩
        · intro u
          exact (flip_two view a b f pick (port u)).mpr ((mem_assignments.mp hf).2.1 u)
        · rw [delta i, (valid i).1]
    choose fn inj properties using construction
    let encode (x : (Fin c → Fin q) × Fin n) := if hx : x.1 ∈ S then fn x.1 hx x.2 else x.1
    refine from_map (weight w) encode ?_ ?_ ?_
    · intro x hx
      have hS := (Finset.mem_product.mp (show x ∈ S ×ˢ Finset.univ from hx)).1
      simpa [encode,hS] using (properties x.1 hS x.2).1
    · intro x hx y hy eq
      have xS := (Finset.mem_product.mp (show x ∈ S ×ˢ Finset.univ from hx)).1
      have yS := (Finset.mem_product.mp (show y ∈ S ×ˢ Finset.univ from hy)).1
      have hxy : fn x.1 xS x.2 = fn y.1 yS y.2 := by simpa [encode,xS,yS] using eq
      have fst : x.1 = y.1 := (properties x.1 xS x.2).2.2.symm.trans
        ((congrArg (restore view port a b g) hxy).trans (properties y.1 yS y.2).2.2)
      obtain ⟨x,ix⟩ := x
      obtain ⟨y,iy⟩ := y
      change x = y at fst
      subst y
      exact Prod.ext rfl (inj x xS hxy)
    · intro x hx
      have hS : x.1 ∈ S := (Finset.mem_product.mp hx).1
      have atX : encode x = fn x.1 hS x.2 := dif_pos hS
      rw [atX]
      exact (properties x.1 hS x.2).2.1
  · simp [coefficient,parity]

end PEqualNP.Outside.L_meta_61200_aux.Lower

namespace PEqualNP.Outside.L_meta_61200_aux.Equality

open PEqualNP.Outside.L_meta_61200_aux.Windows PEqualNP.Outside.L_meta_61200_aux.Count
open scoped BigOperators Classical

noncomputable section

private def evenPort (k : ℕ) : Fin (k / 2) ↪ Fin k where
  toFun i := ⟨2 * i.val, by have h := i.isLt; omega⟩
  inj' := by
    intro i j h
    have he := congrArg Fin.val h
    change 2*i.val = 2*j.val at he
    exact Fin.ext (by omega)

private def oddPort (k : ℕ) : Fin (k / 2) ↪ Fin k where
  toFun i := ⟨2 * i.val + 1, by have h := i.isLt; omega⟩
  inj' := by
    intro i j h
    have he := congrArg Fin.val h
    change 2*i.val+1 = 2*j.val+1 at he
    exact Fin.ext (by omega)

private def Closed {k : ℕ} (s : Finset (Fin k)) : Prop :=
  ∀ i j : Fin k, i.val / 2 = j.val / 2 → (i ∈ s ↔ j ∈ s)

private def pick {k : ℕ} (s : Finset (Fin k)) : Finset (Fin (k / 2)) :=
  Finset.univ.filter fun i => evenPort k i ∈ s

private def tailPart {k : ℕ} (s : Finset (Fin k)) : Finset (Fin k) :=
  s.filter fun i => k / 2 ≤ i.val / 2

private theorem tail_index {k : ℕ} {s : Finset (Fin k)} {i : Fin k}
    (h : i ∈ tailPart s) : i.val = 2*(k/2) ∧ k%2 = 1 := by
  have h1 := (Finset.mem_filter.mp h).2
  have h2 := i.isLt
  omega

private theorem tail_price {k : ℕ} (s : Finset (Fin k)) : (tailPart s).card ≤ k % 2 := by
  have one : (tailPart s).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact Fin.ext ((tail_index hi).1.trans (tail_index hj).1.symm)
  by_cases h : k % 2 = 1
  · simpa only [h] using one
  · have empty : tailPart s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact h (tail_index hi).2
    simp [empty]

private theorem partition {k : ℕ} {s : Finset (Fin k)} (hs : Closed s) :
    s = ((pick s).map (evenPort k) ∪ (pick s).map (oddPort k)) ∪ tailPart s := by
  ext u
  constructor
  · intro hu
    by_cases h : u.val / 2 < k / 2
    · let i : Fin (k/2) := ⟨u.val / 2,h⟩
      have hdiv : (evenPort k i).val / 2 = u.val / 2 := by
        change (2 * (u.val / 2)) / 2 = u.val / 2
        omega
      have hi : i ∈ pick s := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, (hs _ _ hdiv).mpr hu⟩
      apply Finset.mem_union_left
      by_cases he : u.val % 2 = 0
      · apply Finset.mem_union_left
        refine Finset.mem_map.mpr ⟨i,hi,Fin.ext ?_⟩
        change 2*(u.val/2)=u.val
        omega
      · apply Finset.mem_union_right
        refine Finset.mem_map.mpr ⟨i,hi,Fin.ext ?_⟩
        change 2*(u.val/2)+1=u.val
        omega
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, by omega⟩)
  · intro h
    rcases Finset.mem_union.mp h with huv | ht
    · rcases Finset.mem_union.mp huv with he | ho
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp he
        exact (Finset.mem_filter.mp hi).2
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ho
        apply (hs (evenPort k i) (oddPort k i) ?_).mp (Finset.mem_filter.mp hi).2
        change (2*i.val)/2 = (2*i.val+1)/2
        omega
    · exact (Finset.mem_filter.mp ht).1

private theorem price {k : ℕ} {s : Finset (Fin k)} (hs : Closed s) :
    s.card = 2*(pick s).card + (tailPart s).card := by
  have dis1 : Disjoint ((pick s).map (evenPort k)) ((pick s).map (oddPort k)) := by
    apply Finset.disjoint_left.mpr
    intro u he ho
    obtain ⟨i,_,ei⟩ := Finset.mem_map.mp he
    obtain ⟨j,_,ej⟩ := Finset.mem_map.mp ho
    have eq := congrArg Fin.val (ei.trans ej.symm)
    change 2*i.val = 2*j.val+1 at eq
    omega
  have dis2 : Disjoint ((pick s).map (evenPort k) ∪ (pick s).map (oddPort k)) (tailPart s) := by
    apply Finset.disjoint_left.mpr
    intro u hu ht
    have h := (tail_index ht).1
    rcases Finset.mem_union.mp hu with he | ho
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
      have hi := i.isLt
      change 2*i.val = 2*(k/2) at h
      omega
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ho
      change 2*i.val+1 = 2*(k/2) at h
      omega
  calc
    s.card = (((pick s).map (evenPort k) ∪ (pick s).map (oddPort k)) ∪ tailPart s).card :=
      congrArg Finset.card (partition hs)
    _ = 2*(pick s).card + (tailPart s).card := by
      rw [Finset.card_union_of_disjoint dis2, Finset.card_union_of_disjoint dis1]
      simp only [Finset.card_map]
      omega

private theorem recover {k : ℕ} {s t : Finset (Fin k)} (hs : Closed s) (ht : Closed t)
    (same : pick s = pick t) (count : s.card = t.card) : s = t := by
  have tcount : (tailPart s).card = (tailPart t).card := by
    have h1 := price hs
    have h2 := price ht
    rw [same] at h1
    omega
  have eqtail : tailPart s = tailPart t := by
    by_cases ne : (tailPart s).Nonempty
    · obtain ⟨i,hi⟩ := ne
      have pos := Finset.card_pos.mpr (show (tailPart s).Nonempty from ⟨i,hi⟩)
      have tpos : 0 < (tailPart t).card := by rwa [← tcount]
      obtain ⟨j,hj⟩ := Finset.card_pos.mp tpos
      ext u
      constructor
      · intro hu
        have eq : u = j := Fin.ext ((tail_index hu).1.trans (tail_index hj).1.symm)
        simpa only [eq] using hj
      · intro hu
        have eq : u = i := Fin.ext ((tail_index hu).1.trans (tail_index hi).1.symm)
        simpa only [eq] using hi
    · have e1 := Finset.not_nonempty_iff_eq_empty.mp ne
      have e2 : (tailPart t).card = 0 := by rw [← tcount,e1]; rfl
      exact e1.trans (Finset.card_eq_zero.mp e2).symm
  exact (partition hs).trans (by rw [same,eqtail]; exact (partition ht).symm)

private noncomputable def reflect {q k : ℕ} (a b : Fin q) (s : Finset (Fin k))
    (f : Fin (len q k) → Fin q) (p : Fin (len q k)) : Fin q :=
  if ∃ u ∈ s, u.val / 2 = p.val / (q + 1) then Equiv.swap a b (f p) else f p

private theorem twice {q k : ℕ} (a b : Fin q) (s : Finset (Fin k))
    (f : Fin (len q k) → Fin q) : reflect a b s (reflect a b s f) = f := by
  funext p
  by_cases h : ∃ u ∈ s, u.val / 2 = p.val / (q + 1) <;> simp [reflect,h]

private theorem reflect_legal {q k : ℕ} (a b : Fin q) (s : Finset (Fin k))
    {f : Fin (len q k) → Fin q} (hf : Legal (view q k) f) : Legal (view q k) (reflect a b s f) := by
  intro j x hx y hy eq
  by_cases h : ∃ u ∈ s, u.val / 2 = j.val / 2
  · simp only [reflect,block_of_mem hx,block_of_mem hy,if_pos h] at eq
    exact hf j hx hy ((Equiv.swap a b).injective eq)
  · simp only [reflect,block_of_mem hx,block_of_mem hy,if_neg h] at eq
    exact hf j hx hy eq

private theorem reflect_at {q k : ℕ} (a b : Fin q) (s : Finset (Fin k)) (hs : Closed s)
    (f : Fin (len q k) → Fin q) (u : Fin k) :
    reflect a b s f (port q k u) = if u ∈ s then Equiv.swap a b (f (port q k u)) else f (port q k u) := by
  have flag : (∃ i ∈ s, i.val / 2 = u.val / 2) ↔ u ∈ s := by
    constructor
    · rintro ⟨i,hi,h⟩
      exact (hs i u h).mp hi
    · exact fun hu => ⟨u,hu,rfl⟩
  simp only [reflect,block_port, flag]

private theorem closed_changed {q k : ℕ} (hq : 2 ≤ q) {a b : Fin q} {g : Fin k → Bool}
    {z f : Fin (len q k) → Fin q}
    (hz : z ∈ assignments (view q k) (port q k) a b g 0)
    (hf : Legal (view q k) f) : Closed (changed (port q k) a b g f) := by
  intro i j h
  have eqWant : wanted a b g i = wanted a b g j :=
    (base_eq hz i).symm.trans ((paired hq z (mem_assignments.mp hz).1 i j h).trans (base_eq hz j))
  have eqF := paired hq f hf i j h
  simp only [changed,Finset.mem_filter,Finset.mem_univ,true_and,eqWant,eqF]

private theorem recolor {q k d : ℕ} {a b : Fin q} {g : Fin k → Bool}
    {f : Fin (len q k) → Fin q} (hf : f ∈ assignments (view q k) (port q k) a b g d)
    (hs : Closed (changed (port q k) a b g f)) :
    reflect a b (changed (port q k) a b g f) f ∈ assignments (view q k) (port q k) a b g 0 := by
  let s := changed (port q k) a b g f
  have ports (u : Fin k) : reflect a b s f (port q k u) = wanted a b g u := by
    rw [reflect_at a b s hs]
    by_cases hu : u ∈ s
    · rw [if_pos hu]
      have ne : f (port q k u) ≠ wanted a b g u := (Finset.mem_filter.mp hu).2
      have tw : wanted a b g u = a ∨ wanted a b g u = b := by
        cases e : g u <;> simp [wanted,e]
      rcases (mem_assignments.mp hf).2.1 u with e | e <;> rcases tw with w | w
      · exact (ne (e.trans w.symm)).elim
      · rw [e,w,Equiv.swap_apply_left]
      · rw [e,w,Equiv.swap_apply_right]
      · exact (ne (e.trans w.symm)).elim
    · rw [if_neg hu]
      by_contra h
      exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  refine mem_assignments.mpr ⟨reflect_legal a b s (mem_assignments.mp hf).1,?_,?_⟩
  · intro u
    rw [ports]
    cases h : g u <;> simp [wanted,h]
  · have hz : changed (port q k) a b g (reflect a b s f) = ∅ := by
      ext u
      simp [changed,ports u]
    exact Finset.card_eq_zero.mpr hz

theorem exact_count (q k : ℕ) (hq : 2 ≤ q) (a b : Fin q) (hab : a ≠ b) (g : Fin k → Bool)
    (positive : 0 < (assignments (view q k) (port q k) a b g 0).card) (d : ℕ) :
    (assignments (view q k) (port q k) a b g d).card =
      (assignments (view q k) (port q k) a b g 0).card * coefficient k d := by
  classical
  let S := assignments (view q k) (port q k) a b g 0
  let D := assignments (view q k) (port q k) a b g d
  obtain ⟨z,hz⟩ := Finset.card_pos.mp positive
  have closedFor (f : Fin (len q k) → Fin q) (hf : f ∈ D) :
      Closed (changed (port q k) a b g f) :=
    closed_changed hq hz (mem_assignments.mp hf).1
  have sizeFor (f : Fin (len q k) → Fin q) (hf : f ∈ D) :
      (pick (changed (port q k) a b g f)).card = d/2 ∧ d%2 ≤ k%2 := by
    have h := price (closedFor f hf)
    have ht := tail_price (changed (port q k) a b g f)
    have hc := (mem_assignments.mp hf).2.2
    omega
  apply Nat.le_antisymm
  · by_cases parity : d%2 ≤ k%2
    · let M := (Finset.univ : Finset (Fin (k/2))).powersetCard (d/2)
      let encode : ↥D → ↥S × ↥M := fun f =>
        let s := changed (port q k) a b g f.val
        (⟨reflect a b s f.val,recolor f.property (closedFor f.val f.property)⟩,
         ⟨pick s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (sizeFor f.val f.property).1⟩⟩)
      have inj : Function.Injective encode := by
        intro f h eq
        let sf := changed (port q k) a b g f.val
        let sh := changed (port q k) a b g h.val
        have first := congrArg (fun p : ↥S × ↥M => p.1.val) eq
        have second := congrArg (fun p : ↥S × ↥M => p.2.val) eq
        change reflect a b sf f.val = reflect a b sh h.val at first
        change pick sf = pick sh at second
        have meq : sf=sh := recover (closedFor _ f.property) (closedFor _ h.property) second
          ((mem_assignments.mp f.property).2.2.trans (mem_assignments.mp h.property).2.2.symm)
        rw [←meq] at first
        apply Subtype.ext
        have valEq := congrArg (reflect a b sf) first
        simpa only [twice] using valEq
      have bound := Fintype.card_le_of_injective encode inj
      have bound' : D.card ≤ S.card * M.card := by
        simpa only [Fintype.card_prod, Fintype.card_coe] using bound
      have hm : M.card = (k/2).choose (d/2) := by
        simp only [M, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      change D.card ≤ S.card * coefficient k d
      simpa only [hm, coefficient, if_pos parity] using bound'
    · have empty : D = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro f hf
        exact parity (sizeFor f hf).2
      change D.card ≤ S.card * coefficient k d
      simp [empty]
  · obtain ⟨hp,hv,hu⟩ := shape (k := k) hq
    have h := PEqualNP.Outside.L_meta_61200_aux.Lower.lower (view q k) (port q k) hp hv hu
      (fun _ _ => 1) hab (fun _ => rfl) g d
    simpa [weight] using h

end

end PEqualNP.Outside.L_meta_61200_aux.Equality

theorem PEqualNP.Outside.L_meta_61200 :
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ q k : Nat, 2 ≤ q →
    let N := Fin q
    let K := Fin k
    let shape := fun (c m : Nat) (view : Fin m → Finset (Fin c)) (port : K → Fin c) =>
      Function.Injective port ∧
      (∀ p : Fin c, (Finset.univ.filter (fun j : Fin m => p ∈ view j)).card ≤ 2) ∧
      ∀ u, (Finset.univ.filter (fun j : Fin m => port u ∈ view j)).card ≤ 1
    let shell := fun (c m : Nat) (view : Fin m → Finset (Fin c)) (port : K → Fin c)
      (w : Fin c → N → Nat) (a b : N) (g : K → Bool) (d : Nat) =>
      let wanted := fun u : K => if g u then a else b
      let assignments := Finset.univ.filter (fun f : Fin c → N =>
        (∀ j, Set.InjOn f (↑(view j) : Set (Fin c))) ∧
        (∀ u, f (port u) = a ∨ f (port u) = b) ∧
        (Finset.univ.filter (fun u : K => f (port u) ≠ wanted u)).card = d)
      ∑ f ∈ assignments, ∏ p : Fin c, w p (f p)
    let coef := fun d : Nat => if d % 2 ≤ k % 2 then (k / 2).choose (d / 2) else 0
    (∀ (c m : Nat) (view : Fin m → Finset (Fin c)) (port : K → Fin c),
      shape c m view port → ∀ (w : Fin c → N → Nat) (a b : N), a ≠ b →
      (∀ p, w p a = w p b) → ∀ g d, let F := shell c m view port w a b g
        F 0 * coef d ≤ F d) ∧
    ∃ (c m : Nat) (view : Fin m → Finset (Fin c)) (port : K → Fin c),
      shape c m view port ∧
      (∀ i, ∃ l : Nat, l + q ≤ c ∧ view i =
        Finset.univ.filter (fun p : Fin c => l ≤ p.val ∧ p.val < l + q)) ∧
      ∀ (a b : N), a ≠ b → let F := shell c m view port (fun _ _ => 1) a b
        0 < F (fun _ => true) 0 ∧
        ∀ g, 0 < F g 0 → ∀ d, F g d = F g 0 * coef d := by
  classical
  intro q k hq
  constructor
  · intro c m view port shape w a b ab balanced g d
    have result := PEqualNP.Outside.L_meta_61200_aux.Lower.lower view port shape.1
      (by intro p; simpa only [PEqualNP.Outside.L_meta_61200_aux.Count.filter_classical] using shape.2.1 p)
      (by intro u; simpa only [PEqualNP.Outside.L_meta_61200_aux.Count.filter_classical] using shape.2.2 u)
      w ab balanced g d
    change PEqualNP.Outside.L_meta_61200_aux.Count.postedShell view port w a b g 0 * PEqualNP.Outside.L_meta_61200_aux.Count.postedCoefficient k d ≤
      PEqualNP.Outside.L_meta_61200_aux.Count.postedShell view port w a b g d
    simpa only [PEqualNP.Outside.L_meta_61200_aux.Count.postedShell_eq,PEqualNP.Outside.L_meta_61200_aux.Count.postedCoefficient_eq] using result
  · let view := PEqualNP.Outside.L_meta_61200_aux.Windows.view q k
    let port := PEqualNP.Outside.L_meta_61200_aux.Windows.port q k
    refine ⟨PEqualNP.Outside.L_meta_61200_aux.Windows.len q k,k,view,port,?_,?_,?_⟩
    · obtain ⟨inj,cap,capPort⟩ := PEqualNP.Outside.L_meta_61200_aux.Windows.shape (k := k) hq
      refine ⟨inj,?_,?_⟩
      · intro p
        simpa only [view, PEqualNP.Outside.L_meta_61200_aux.Count.filter_classical] using cap p
      · intro u
        simpa only [view, port, PEqualNP.Outside.L_meta_61200_aux.Count.filter_classical] using capPort u
    · intro i
      obtain ⟨l,bound,eq⟩ := PEqualNP.Outside.L_meta_61200_aux.Windows.intervals (k := k) hq i
      exact ⟨l,bound,by simpa only [view, PEqualNP.Outside.L_meta_61200_aux.Count.filter_classical] using eq⟩
    · intro a b ab
      have positive : 0 < (PEqualNP.Outside.L_meta_61200_aux.Count.assignments view port a b (fun _ => true) 0).card := by
        obtain ⟨f, legal, color⟩ := PEqualNP.Outside.L_meta_61200_aux.Windows.all_true (k := k) hq a
        apply Finset.card_pos.mpr
        refine ⟨f, PEqualNP.Outside.L_meta_61200_aux.Count.mem_assignments.mpr ⟨legal,fun u => Or.inl (color u),?_⟩⟩
        have empty : PEqualNP.Outside.L_meta_61200_aux.Count.changed port a b (fun _ => true) f = ∅ := by
          ext u
          simp [PEqualNP.Outside.L_meta_61200_aux.Count.changed,PEqualNP.Outside.L_meta_61200_aux.Count.wanted,port,color]
        simp [empty]
      let W := PEqualNP.Outside.L_meta_61200_aux.Count.postedShell view port (fun _ _ => 1) a b
      change 0 < W (fun _ => true) 0 ∧ ∀ g, 0 < W g 0 → ∀ d,
        W g d = W g 0 * PEqualNP.Outside.L_meta_61200_aux.Count.postedCoefficient k d
      simp only [W, PEqualNP.Outside.L_meta_61200_aux.Count.postedShell_eq, PEqualNP.Outside.L_meta_61200_aux.Count.postedCoefficient_eq,
        PEqualNP.Outside.L_meta_61200_aux.Count.weight, Finset.prod_const_one, PEqualNP.Outside.L_meta_61200_aux.Count.sum_ones]
      exact ⟨positive, fun g pos d => PEqualNP.Outside.L_meta_61200_aux.Equality.exact_count q k hq a b ab g pos d⟩
