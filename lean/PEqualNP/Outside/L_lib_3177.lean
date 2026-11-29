import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_3177

open scoped BigOperators

def Proper {V : Type*} (G : SimpleGraph V) (y : V → Bool) : Prop :=
  ∀ u v, G.Adj u v → y u ≠ y v

def Accepts {V A : Type*} (G : SimpleGraph V) (J : SimpleGraph (V ⊕ A)) : Prop :=
  ∃ f, Proper J f ∧ Proper G (fun u => f (Sum.inl u))

def TwoParts {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c s : V → Bool, (∀ i j : Bool, ∃ v, c v = i ∧ s v = j) ∧
    ∀ u v, G.Adj u v ↔ c u = c v ∧ s u ≠ s v

def star {V : Type*} (P : Finset V) : SimpleGraph (V ⊕ Fin 1) where
  Adj u v := (∃ x ∈ P, u = Sum.inl x ∧ v = Sum.inr 0) ∨
    (∃ x ∈ P, v = Sum.inl x ∧ u = Sum.inr 0)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := by
    constructor
    rintro u (⟨x, _, h, k⟩ | ⟨x, _, h, k⟩) <;> rw [h] at k <;> contradiction

theorem star_accepts {V : Type*} (G : SimpleGraph V) (y : V → Bool)
    (hy : Proper G y) (P : Finset V) (b : Bool) (hb : ∀ x ∈ P, y x = b) :
    Accepts G (star P) := by
  refine ⟨Sum.elim y (fun _ => !b), ?_, hy⟩
  rintro u v (⟨x, hx, rfl, rfl⟩ | ⟨x, hx, rfl, rfl⟩)
  · change y x ≠ !b
    rw [hb x hx]
    cases b <;> decide
  · change (!b) ≠ y x
    rw [hb x hx]
    cases b <;> decide

theorem upper (n : Nat) [∀ p : Prop, Decidable p] :
    ∃ (ask : Fin (n.choose 2) → SimpleGraph (Fin n ⊕ Fin 1))
      (read : (Fin (n.choose 2) → Bool) → Fin n → Bool),
      ∀ G : SimpleGraph (Fin n), (∃ y, Proper G y) →
        Proper G (read (fun j => decide (Accepts G (ask j)))) := by
  classical
  let P := (Finset.univ : Finset (Fin n)).powersetCard 2
  have hp : Fintype.card ↥P = n.choose 2 := by
    rw [Fintype.card_coe]
    simp only [P, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let e : Fin (n.choose 2) ≃ ↥P := (Fintype.equivFinOfCardEq hp).symm
  let ask := fun j => star (e j).val
  let valid := fun (q : Fin (n.choose 2) → Bool) (y : Fin n → Bool) =>
    ∀ j, q j = false → ∀ u ∈ (e j).val, ∀ v ∈ (e j).val, u ≠ v → y u ≠ y v
  let read := fun q => if h : ∃ y, valid q y then Classical.choose h else fun _ => false
  refine ⟨ask, read, ?_⟩
  rintro G ⟨y, hy⟩
  let q := fun j => decide (Accepts G (ask j))
  change Proper G (read q)
  have hex : ∃ y, valid q y := by
    refine ⟨y, ?_⟩
    intro j hj u hu v hv huv he
    have hcard : (e j).val.card = 2 := (Finset.mem_powersetCard.mp (e j).property).2
    have heq : ({u, v} : Finset (Fin n)) = (e j).val := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hu
        · exact hv
      · simp [hcard, huv]
    have hyes : Accepts G (ask j) := by
      apply star_accepts G y hy _ (y u)
      intro x hx
      rw [← heq] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · rfl
      · exact he.symm
    have htrue : q j = true := by simp [q, hyes]
    rw [htrue] at hj
    contradiction
  have hvalid : valid q (read q) := by
    simpa only [read, dif_pos hex] using Classical.choose_spec hex
  intro u v huv
  have hne := G.ne_of_adj huv
  have hmem : ({u, v} : Finset (Fin n)) ∈ P := by simp [P, hne]
  let j := e.symm ⟨{u, v}, hmem⟩
  have hj : (e j).val = {u, v} := by simp [j]
  have hn : ¬ Accepts G (ask j) := by
    rintro ⟨f, hf, hg⟩
    have h₁ := hf (Sum.inl u) (Sum.inr 0) (Or.inl ⟨u, by simp [hj], rfl, rfl⟩)
    have h₂ := hf (Sum.inl v) (Sum.inr 0) (Or.inl ⟨v, by simp [hj], rfl, rfl⟩)
    have h₃ := hg u v huv
    change f (Sum.inl u) ≠ f (Sum.inl v) at h₃
    generalize f (Sum.inl u) = a at *
    generalize f (Sum.inl v) = b at *
    generalize f (Sum.inr 0) = c at *
    cases a <;> cases b <;> cases c <;> simp_all
  exact hvalid j (by simp [q, hn]) u (by simp [hj]) v (by simp [hj]) hne

def twist (a b : Bool) : Bool := a ^^ b

theorem twist_twist (a b : Bool) : twist (twist a b) b = a := by
  cases a <;> cases b <;> rfl

theorem twist_match (a b : Bool) : twist a (twist b a) = b := by
  cases a <;> cases b <;> rfl

theorem twist_ne {a b : Bool} (h : a ≠ b) (c : Bool) : twist a c ≠ twist b c := by
  intro he
  exact h (by simpa only [twist_twist] using congrArg (fun x => twist x c) he)

theorem twist_eq {a b c d : Bool} (h : a ≠ b) (k : c ≠ d) :
    twist a c = twist b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [twist]

theorem walk_twist {X : Type*} {J : SimpleGraph X} {f g : X → Bool}
    (hf : Proper J f) (hg : Proper J g) {u v : X} (w : J.Walk u v) :
    twist (f u) (g u) = twist (f v) (g v) := by
  induction w with
  | nil => rfl
  | cons h _ ih => exact (twist_eq (hf _ _ h) (hg _ _ h)).trans ih

def related {V A : Type*} (J : SimpleGraph (V ⊕ A)) (u v : V) : Prop :=
  J.Reachable (Sum.inl u) (Sum.inl v)

def active {V A : Type*} (J : SimpleGraph (V ⊕ A)) (u : V) : Prop :=
  ∃ v, v ≠ u ∧ related J u v

theorem extend {V A : Type*} (J : SimpleGraph (V ⊕ A))
    (f : V ⊕ A → Bool) (hf : Proper J f) (y : V → Bool)
    (hy : ∀ v, active J v → y v = f (Sum.inl v)) :
    ∃ g, Proper J g ∧ ∀ v, g (Sum.inl v) = y v := by
  classical
  let d := fun x => decide (∃ v, J.Reachable x (Sum.inl v) ∧ y v ≠ f (Sum.inl v))
  refine ⟨fun x => twist (f x) (d x), ?_, ?_⟩
  · intro x x' h
    have hd : d x = d x' := by
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨v, hv, hne⟩
        exact ⟨v, h.symm.reachable.trans hv, hne⟩
      · rintro ⟨v, hv, hne⟩
        exact ⟨v, h.reachable.trans hv, hne⟩
    change twist (f x) (d x) ≠ twist (f x') (d x')
    rw [hd]
    exact twist_ne (hf _ _ h) _
  · intro v
    have hd : d (Sum.inl v) = decide (y v ≠ f (Sum.inl v)) := by
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨w, hw, hn⟩
        by_cases he : w = v
        · simpa [he] using hn
        · exact False.elim (hn (hy w ⟨v, Ne.symm he, hw.symm⟩))
      · exact fun h => ⟨v, SimpleGraph.Reachable.refl _, h⟩
    change twist (f (Sum.inl v)) (d (Sum.inl v)) = y v
    rw [hd]
    generalize y v = a
    generalize f (Sum.inl v) = b
    cases a <;> cases b <;> decide

def Away {V : Type*} (a b : V) := {v : V // v ≠ a ∧ v ≠ b}

noncomputable instance {V : Type*} [Fintype V] (a b : V) : Fintype (Away a b) :=
  by classical exact Subtype.fintype _

theorem card_away {V : Type*} [Fintype V] {a b : V} (h : a ≠ b) :
    Fintype.card (Away a b) = Fintype.card V - 2 := by
  classical
  let P : Finset V := {a, b}
  have he : Away a b ≃ {v : V // v ∉ P} :=
    Equiv.subtypeEquivRight (by intro v; simp [P, not_or])
  rw [Fintype.card_congr he, Fintype.card_subtype_compl]
  have hp : Fintype.card {v : V // v ∈ P} = P.card := Fintype.card_coe P
  rw [hp]
  simp [P, h]

def name {V : Type*} {a b : V} (t : Fin 3 ↪ Away a b) (i : Fin 3) : V := (t i).val

theorem name_injective {V : Type*} {a b : V} (t : Fin 3 ↪ Away a b) :
    Function.Injective (name t) :=
  fun _ _ h => t.injective (Subtype.ext h)

noncomputable def plant {V : Type*} {a b : V} (t : Fin 3 ↪ Away a b) : Finset V :=
  by classical exact Finset.univ.image (name t)

theorem mem_plant {V : Type*} {a b : V} (t : Fin 3 ↪ Away a b) (u : V) :
    u ∈ plant t ↔ ∃ i, name t i = u := by classical simp [plant]

theorem name_mem {V : Type*} {a b : V} (t : Fin 3 ↪ Away a b) (i : Fin 3) :
    name t i ∈ plant t := (mem_plant t _).2 ⟨i, rfl⟩

theorem a_out {V : Type*} {a b : V} (t : Fin 3 ↪ Away a b) : a ∉ plant t := by
  intro h
  obtain ⟨i, hi⟩ := (mem_plant t a).1 h
  exact (t i).property.1 hi

theorem b_out {V : Type*} {a b : V} (t : Fin 3 ↪ Away a b) : b ∉ plant t := by
  intro h
  obtain ⟨i, hi⟩ := (mem_plant t b).1 h
  exact (t i).property.2 hi

noncomputable def bg {V : Type*} (a b : V) (bits : V → Bool) (u : V) : Bool :=
  by classical exact if u = b then !bits a else bits u

noncomputable def side {V : Type*} {a b : V} (t : Fin 3 ↪ Away a b)
    (bits : V → Bool) (i : Fin 3) (u : V) : Bool :=
  by classical exact if u ∈ plant t then decide (u = name t i) else bg a b bits u

noncomputable def hidden {V : Type*} {a b : V} (t : Fin 3 ↪ Away a b)
    (bits : V → Bool) (i : Fin 3) : SimpleGraph V where
  Adj u v := (u ∈ plant t ↔ v ∈ plant t) ∧ side t bits i u ≠ side t bits i v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

theorem side_on {V : Type*} {a b : V} (t : Fin 3 ↪ Away a b)
    (bits : V → Bool) (i k : Fin 3) :
    side t bits i (name t k) = (by classical exact decide (k = i)) := by
  classical
  rw [side, if_pos (name_mem t k)]
  exact decide_eq_decide.mpr ⟨fun h => name_injective t h, congrArg (name t)⟩

theorem side_off {V : Type*} {a b : V} (t : Fin 3 ↪ Away a b)
    (bits : V → Bool) (i : Fin 3) (u : V) (hu : u ∉ plant t) :
    side t bits i u = bg a b bits u := by
  classical exact if_neg hu

theorem hidden_parts {V : Type*} {a b : V} (hab : a ≠ b)
    (t : Fin 3 ↪ Away a b) (bits : V → Bool) (i : Fin 3) :
    TwoParts (hidden t bits i) := by
  classical
  let c := fun u => decide (u ∈ plant t)
  refine ⟨c, side t bits i, ?_, ?_⟩
  · intro j k
    cases j
    · have ha : side t bits i a = bits a := by rw [side_off t bits i a (a_out t), bg, if_neg hab]
      have hb : side t bits i b = !bits a := by rw [side_off t bits i b (b_out t), bg, if_pos rfl]
      by_cases h : bits a = k
      · exact ⟨a, by simp [c, a_out t], ha.trans h⟩
      · refine ⟨b, by simp [c, b_out t], ?_⟩
        rw [hb]
        cases k <;> cases hba : bits a <;> simp_all
    · cases k
      · refine ⟨name t (i+1), by simp [c, name_mem], ?_⟩
        rw [side_on]
        have hn : ∀ i : Fin 3, i+1 ≠ i := by decide
        simp [hn i]
      · exact ⟨name t i, by simp [c, name_mem], by simp [side_on]⟩
  · intro u v
    change ((u ∈ plant t ↔ v ∈ plant t) ∧ _) ↔ (c u = c v ∧ _)
    rw [decide_eq_decide]

theorem incompatible {V : Type*} {a b : V} (t : Fin 3 ↪ Away a b) (bits : V → Bool)
    (y : V → Bool) (h0 : Proper (hidden t bits 0) y) (h1 : Proper (hidden t bits 1) y) :
    False := by
  have edge (i j k : Fin 3) (h : (decide (j = i)) ≠ (decide (k = i))) :
      (hidden t bits i).Adj (name t j) (name t k) := by
    refine ⟨⟨fun _ => name_mem t k, fun _ => name_mem t j⟩, ?_⟩
    simpa only [side_on] using h
  have h01 := h0 _ _ (edge 0 0 1 (by decide))
  have h02 := h0 _ _ (edge 0 0 2 (by decide))
  have h12 := h1 _ _ (edge 1 1 2 (by decide))
  generalize y (name t 0) = x at *
  generalize y (name t 1) = y' at *
  generalize y (name t 2) = z at *
  cases x <;> cases y' <;> cases z <;> simp_all

theorem transfer {V A : Type*} {a b : V} (t : Fin 3 ↪ Away a b) (bits : V → Bool)
    (J : SimpleGraph (V ⊕ A)) (i k : Fin 3)
    (hs : ∀ p q : Fin 3, active J (name t p) → active J (name t q) → p = q)
    (hi : Accepts (hidden t bits i) J) : Accepts (hidden t bits k) J := by
  classical
  obtain ⟨f, hf, hG⟩ := hi
  let d := if h : ∃ p, active J (name t p) then
    twist (f (Sum.inl (name t (Classical.choose h)))) (side t bits k (name t (Classical.choose h)))
    else false
  let y := fun u => if u ∈ plant t then twist (side t bits k u) d else f (Sum.inl u)
  have hy : ∀ u, active J u → y u = f (Sum.inl u) := by
    intro u hu
    by_cases hp : u ∈ plant t
    · obtain ⟨p, rfl⟩ := (mem_plant t u).1 hp
      have he : ∃ p, active J (name t p) := ⟨p, hu⟩
      have hpc := hs p (Classical.choose he) hu (Classical.choose_spec he)
      simp only [y, if_pos hp, d, dif_pos he]
      rw [hpc, twist_match]
    · exact if_neg hp
  obtain ⟨g, hg, he⟩ := extend J f hf y hy
  refine ⟨g, hg, ?_⟩
  intro u v huv
  change g (Sum.inl u) ≠ g (Sum.inl v)
  rw [he u, he v]
  by_cases hu : u ∈ plant t
  · exact fun h => twist_ne huv.2 d (by simpa only [y, if_pos hu, if_pos (huv.1.mp hu)] using h)
  · have hv : v ∉ plant t := fun hv => hu (huv.1.mpr hv)
    simp only [y, if_neg hu, if_neg hv]
    apply hG u v
    refine ⟨huv.1, ?_⟩
    simpa only [side_off t bits i u hu, side_off t bits i v hv,
      side_off t bits k u hu, side_off t bits k v hv] using huv.2

theorem background_twist {V : Type*} {a b : V} (hab : a ≠ b)
    (t : Fin 3 ↪ Away a b) (bits : V → Bool) (i : Fin 3)
    (y : V → Bool) (hy : Proper (hidden t bits i) y) (u : V) (hu : u ∉ plant t) :
    twist (y u) (bg a b bits u) = twist (y a) (bg a b bits a) := by
  classical
  have hba : bg a b bits b ≠ bg a b bits a := by
    rw [bg, if_pos rfl, bg, if_neg hab]
    generalize bits a = p
    cases p <;> decide
  have step (v w : V) (hv : v ∉ plant t) (hw : w ∉ plant t)
      (h : bg a b bits v ≠ bg a b bits w) :
      twist (y v) (bg a b bits v) = twist (y w) (bg a b bits w) := by
    apply twist_eq _ h
    apply hy v w
    exact ⟨⟨fun hv' => (hv hv').elim, fun hw' => (hw hw').elim⟩, by
      simpa only [side_off t bits i v hv, side_off t bits i w hw] using h⟩
  by_cases h : bg a b bits u = bg a b bits a
  · exact (step u b hu (b_out t) (h ▸ hba.symm)).trans (step b a (b_out t) (a_out t) hba)
  · exact step u a hu (a_out t) h

noncomputable def bucket {X : Type*} [Fintype X] (P : X → Prop) : Finset X :=
  @Finset.filter X P (fun x => Classical.propDecidable (P x)) Finset.univ

noncomputable def count {X : Type*} [Fintype X] (P : X → Prop) : Nat :=
  (bucket P).card

theorem mem_bucket {X : Type*} [Fintype X] (P : X → Prop) (x : X) :
    x ∈ bucket P ↔ P x := by
  simp only [bucket, Finset.mem_filter, Finset.mem_univ, true_and]

theorem count_zero {X : Type*} [Fintype X] {P : X → Prop}
    (h : ∀ x, ¬ P x) : count P = 0 := by
  classical
  change (bucket P).card = 0
  rw [Finset.card_eq_zero]
  ext x
  simp [mem_bucket, h]

theorem count_inj {X Y : Type*} [Fintype X] [Fintype Y] (P : X → Prop)
    (f : {x // P x} → Y) (hf : Function.Injective f) : count P ≤ Fintype.card Y := by
  classical
  simpa only [count, bucket, Fintype.card_subtype] using Fintype.card_le_of_injective f hf

theorem count_fibers {X Y : Type*} [Fintype X] [Fintype Y] (P : X → Y → Prop) :
    count (fun p : X × Y => P p.1 p.2) = ∑ x, count (P x) := by
  classical
  simp only [count, bucket, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]

theorem count_swap {X Y : Type*} [Fintype X] [Fintype Y] (P : X → Y → Prop) :
    (∑ x, count (P x)) = ∑ y, count (fun x => P x y) := by
  classical
  simp only [count, bucket, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]

theorem count_union {X I : Type*} [Fintype X] [Fintype I] (P : I → X → Prop) :
    count (fun x => ∃ i, P i x) ≤ ∑ i, count (P i) := by
  classical
  let F := fun i => bucket (P i)
  have h : bucket (fun x => ∃ i, P i x) = Finset.univ.biUnion F := by
    ext x
    simp [F, mem_bucket]
  unfold count
  rw [h]
  exact Finset.card_biUnion_le

noncomputable def support {V A : Type*} [Fintype V] (J : SimpleGraph (V ⊕ A)) : Finset V :=
  by classical exact Finset.univ.filter (active J)

theorem mem_support {V A : Type*} [Fintype V] (J : SimpleGraph (V ⊕ A)) (u : V) :
    u ∈ support J ↔ active J u := by classical simp [support]

theorem restriction {V A : Type*} [Fintype V] (a : V) (J : SimpleGraph (V ⊕ A))
    (D : Finset V) :
    ∃ E : Finset V, (support J).card ≤ 2 * D.card + 2 * E.card ∧
      ∀ u ∈ E, ∃ v, v ∉ E ∧ u ∉ D ∧ v ∉ D ∧ related J u v := by
  classical
  let S := support J
  let R := S \ D
  let c := fun u : V => J.connectedComponentMk (Sum.inl u)
  let r := fun C => if h : ∃ u ∈ R, c u = C then Classical.choose h else a
  have hr (u : V) (hu : u ∈ R) : r (c u) ∈ R ∧ c (r (c u)) = c u := by
    have h : ∃ v ∈ R, c v = c u := ⟨u, hu, rfl⟩
    simpa only [r, dif_pos h] using Classical.choose_spec h
  let P := R.filter (fun u => r (c u) = u)
  let E := R \ P
  have hPR : P ⊆ R := Finset.filter_subset _ _
  have hrP (u : V) (hu : u ∈ R) : r (c u) ∈ P := by
    have hh := hr u hu
    exact Finset.mem_filter.mpr ⟨hh.1, by rw [hh.2]⟩
  have hrinj {u v : V} (hu : u ∈ P) (hv : v ∈ P) (h : c u = c v) : u = v := by
    rw [← (Finset.mem_filter.mp hu).2, h, (Finset.mem_filter.mp hv).2]
  let w := fun u => if h : active J u then Classical.choose h else u
  have hw (u : V) (hu : u ∈ P) : w u ≠ u ∧ related J u (w u) := by
    have h := (mem_support J _).1 (Finset.mem_sdiff.mp (hPR hu)).1
    simpa only [w, dif_pos h] using Classical.choose_spec h
  have hwc (u : V) (hu : u ∈ P) : c u = c (w u) :=
    SimpleGraph.ConnectedComponent.sound (hw u hu).2
  have hP : P.card ≤ (E ∪ D).card := by
    apply Finset.card_le_card_of_injOn w
    · intro u hu
      apply Finset.mem_union.mpr
      by_cases h : w u ∈ D
      · exact Or.inr h
      · apply Or.inl
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_sdiff.mpr ⟨(mem_support J _).2
          ⟨u, Ne.symm (hw u hu).1, (hw u hu).2.symm⟩, h⟩, ?_⟩
        intro hp
        exact (hw u hu).1 (hrinj hu hp (hwc u hu)).symm
    · intro u hu v hv he
      exact hrinj hu hv ((hwc u hu).trans (he ▸ (hwc v hv).symm))
  have hE : E.card + P.card = R.card := Finset.card_sdiff_add_card_eq_card hPR
  have hR : S.card ≤ R.card + D.card := Finset.card_le_card_sdiff_add_card
  have hU := Finset.card_union_le E D
  refine ⟨E, by change S.card ≤ _; omega, ?_⟩
  intro u hu
  have hur := (Finset.mem_sdiff.mp hu).1
  have hv := hrP u hur
  refine ⟨r (c u), fun he => (Finset.mem_sdiff.mp he).2 hv,
    (Finset.mem_sdiff.mp hur).2, (Finset.mem_sdiff.mp (hPR hv)).2, ?_⟩
  exact SimpleGraph.ConnectedComponent.exact (hr u hur).2.symm

theorem twist_combine {u v p q r s : Bool} (h : twist u p = twist v q)
    (k : twist u r = twist v s) : twist p r = twist q s := by
  cases u <;> cases v <;> cases p <;> cases q <;> cases r <;> cases s <;> simp_all [twist]

noncomputable def answer {V A : Type*} (G : SimpleGraph V) (J : SimpleGraph (V ⊕ A)) : Bool :=
  by classical exact decide (Accepts G J)

def diff {V A : Type*} {a b : V} (J : SimpleGraph (V ⊕ A))
    (t : Fin 3 ↪ Away a b) (bits : V → Bool) : Prop :=
  answer (hidden t bits 0) J ≠ answer (hidden t bits 1) J

theorem diff_active {V A : Type*} {a b : V} (J : SimpleGraph (V ⊕ A))
    (t : Fin 3 ↪ Away a b) (bits : V → Bool) (h : diff J t bits) :
    ∃ i : Fin 3, active J (name t i) ∧ active J (name t (i+1)) := by
  classical
  have cyc : ∀ i j : Fin 3, i ≠ j → j = i+1 ∨ i = j+1 := by decide
  by_contra hn
  have hs : ∀ p q : Fin 3, active J (name t p) → active J (name t q) → p = q := by
    intro p q hp hq
    by_contra he
    rcases cyc p q he with h' | h'
    · exact hn ⟨p, hp, h' ▸ hq⟩
    · exact hn ⟨q, hq, h' ▸ hp⟩
  apply h
  unfold answer
  exact decide_eq_decide.mpr ⟨transfer t bits J 0 1 hs, transfer t bits J 1 0 hs⟩

theorem diff_accepts {V A : Type*} {a b : V} (J : SimpleGraph (V ⊕ A))
    (t : Fin 3 ↪ Away a b) (bits : V → Bool) (h : diff J t bits) :
    ∃ i : Fin 3, Accepts (hidden t bits i) J := by
  classical
  by_contra hn
  have h0 : ¬ Accepts (hidden t bits 0) J := fun hx => hn ⟨0, hx⟩
  have h1 : ¬ Accepts (hidden t bits 1) J := fun hx => hn ⟨1, hx⟩
  exact h (by simp [answer, h0, h1])

theorem card_plant {V : Type*} {a b : V} (t : Fin 3 ↪ Away a b) :
    (plant t).card = 3 := by
  classical
  unfold plant
  rw [Finset.card_image_of_injective _ (name_injective t)]
  simp

theorem diff_bits {V A : Type*} [Fintype V] [DecidableEq V] {a b : V} (hab : a ≠ b)
    (J : SimpleGraph (V ⊕ A)) (t : Fin 3 ↪ Away a b) (k : Nat)
    (hsmall : k ≤ (support J).card / 2 - 4)
    {g : V ⊕ A → Bool} (hg : Proper J g) :
    count (diff J t) ≤ 2^(Fintype.card V-k) := by
  classical
  let D := insert b (plant t)
  have hD : D.card ≤ 4 := by simp [D, Finset.card_insert_of_notMem (b_out t), card_plant]
  obtain ⟨E, hE, he⟩ := restriction a J D
  have hke : k ≤ E.card := by omega
  let F := {u : V // u ∉ E}
  have hF : Fintype.card F = Fintype.card V - E.card := by
    change Fintype.card {u : V // ¬ u ∈ E} = _
    rw [Fintype.card_subtype_compl]
    rw [Fintype.card_coe E]
  have compat (bits : V → Bool) (hd : diff J t bits) (u v : V)
      (hu : u ∉ D) (hv : v ∉ D) (hr : related J u v) :
      twist (bits u) (g (Sum.inl u)) = twist (bits v) (g (Sum.inl v)) := by
    have out (w : V) (hw : w ∉ D) : w ≠ b ∧ w ∉ plant t := by
      simpa [D] using hw
    obtain ⟨i, f, hf, hG⟩ := diff_accepts J t bits hd
    obtain ⟨w⟩ := hr
    have ht := twist_combine
      ((background_twist hab t bits i (fun x => f (Sum.inl x)) hG u (out u hu).2).trans
        (background_twist hab t bits i (fun x => f (Sum.inl x)) hG v (out v hv).2).symm)
      (walk_twist hf hg w)
    simpa only [bg, if_neg (out u hu).1, if_neg (out v hv).1] using ht
  let f := fun (bits : {bits // diff J t bits}) (u : F) => bits.val u.val
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext u
    by_cases hu : u ∈ E
    · obtain ⟨v, hv, huD, hvD, hr⟩ := he u hu
      have hv' : x.val v = y.val v := congrFun h ⟨v, hv⟩
      have hh := (compat x.val x.property u v huD hvD hr).trans
        ((congrArg (fun bit => twist bit (g (Sum.inl v))) hv').trans
          (compat y.val y.property u v huD hvD hr).symm)
      simpa only [twist_twist] using congrArg (fun bit => twist bit (g (Sum.inl u))) hh
    · exact congrFun h ⟨u, hu⟩
  calc
    count (diff J t) ≤ Fintype.card (F → Bool) := count_inj _ f hi
    _ = 2^(Fintype.card V-E.card) := by rw [Fintype.card_fun, hF]; simp
    _ ≤ 2^(Fintype.card V-k) := Nat.pow_le_pow_right (by decide) (by omega)

theorem cycle_names (i : Fin 3) :
    i ≠ i+1 ∧ i+2 ≠ i ∧ i+2 ≠ i+1 ∧ ∀ j : Fin 3, j = i ∨ j = i+1 ∨ j = i+2 := by
  revert i
  decide

theorem active_pairs {V A : Type*} [Fintype V] {a b : V} (J : SimpleGraph (V ⊕ A))
    (i : Fin 3) :
    count (fun t : Fin 3 ↪ Away a b => active J (name t i) ∧ active J (name t (i+1))) ≤
      (support J).card * (support J).card * (Fintype.card (Away a b)-2) := by
  classical
  let W := Away a b
  let S := support J
  let P := {p : W × W // active J p.1.val ∧ active J p.2.val ∧ p.1 ≠ p.2}
  have hP : Fintype.card P ≤ S.card * S.card := by
    let f : P → ↥S × ↥S := fun p => (⟨p.val.1.val, (mem_support J _).mpr p.property.1⟩,
      ⟨p.val.2.val, (mem_support J _).mpr p.property.2.1⟩)
    have hf : Function.Injective f := by
      intro p q h
      apply Subtype.ext
      apply Prod.ext <;> apply Subtype.ext
      · exact congrArg (fun v : ↥S × ↥S => v.1.val) h
      · exact congrArg (fun v : ↥S × ↥S => v.2.val) h
    simpa using Fintype.card_le_of_injective f hf
  let Q := fun p : P => Away p.val.1 p.val.2
  let U := fun t : Fin 3 ↪ W => active J (name t i) ∧ active J (name t (i+1))
  let f : {t // U t} → (Σ p : P, Q p) := fun t =>
    ⟨⟨(t.val i, t.val (i+1)), t.property.1, t.property.2,
        fun h => (cycle_names i).1 (t.val.injective h)⟩,
      ⟨t.val (i+2), fun h => (cycle_names i).2.1 (t.val.injective h),
        fun h => (cycle_names i).2.2.1 (t.val.injective h)⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    ext j
    rcases (cycle_names i).2.2.2 j with rfl | rfl | rfl
    · exact congrArg (fun v : (Σ p : P, Q p) => v.1.val.1) h
    · exact congrArg (fun v : (Σ p : P, Q p) => v.1.val.2) h
    · exact congrArg (fun v : (Σ p : P, Q p) => v.2.val) h
  calc
    count U ≤ Fintype.card (Σ p : P, Q p) := count_inj U f hf
    _ = Fintype.card P * (Fintype.card W-2) := by
      have hq (p : P) : Fintype.card (Q p) = Fintype.card W - 2 :=
        card_away p.property.2.2
      rw [Fintype.card_sigma]
      simp [hq]
    _ ≤ S.card * S.card * (Fintype.card W-2) := Nat.mul_le_mul_right _ hP

theorem square_bound (k : Nat) : 3*(9+2*k)*(9+2*k) ≤ 270*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    calc
      3*(9+2*(k+1))*(9+2*(k+1)) ≤ 2*(3*(9+2*k)*(9+2*k)) := by
        have he : 2*(3*(9+2*k)*(9+2*k)) =
            3*(9+2*(k+1))*(9+2*(k+1)) + (12*k*k+84*k+123) := by ring
        omega
      _ ≤ 2*(270*2^k) := Nat.mul_le_mul_left _ ih
      _ = 270*2^(k+1) := by rw [pow_succ]; ring

theorem num_triples (W : Type*) [Fintype W] :
    Fintype.card (Fin 3 ↪ W) = Fintype.card W * (Fintype.card W-1) * (Fintype.card W-2) := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin]
  simp only [show 3 = 2+1 from rfl, Nat.descFactorial_succ]
  simp [Nat.descFactorial_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem query_bound {V A : Type*} [Fintype V] [DecidableEq V] {a b : V} (hab : a ≠ b)
    (J : SimpleGraph (V ⊕ A)) :
    let W := Away a b
    let N := Fintype.card W
    let Ex := (Fin 3 ↪ W) × (V → Bool)
    N*(N-1) * count (fun p : Ex => diff J p.1 p.2) ≤ 270 * Fintype.card Ex := by
  classical
  dsimp only
  let W := Away a b
  let N := Fintype.card W
  let Ex := (Fin 3 ↪ W) × (V → Bool)
  change N*(N-1) * count (fun p : Ex => diff J p.1 p.2) ≤ 270 * Fintype.card Ex
  by_cases hg : ∃ g, Proper J g
  swap
  · have hz : count (fun p : Ex => diff J p.1 p.2) = 0 := by
      apply count_zero
      intro p hp
      obtain ⟨_, f, hf, _⟩ := diff_accepts J p.1 p.2 hp
      exact hg ⟨f, hf⟩
    simp [hz]
  obtain ⟨g, hg⟩ := hg
  let s := (support J).card
  let k := s/2-4
  let B := 2^(Fintype.card V-k)
  let P := fun t : Fin 3 ↪ W => ∃ i : Fin 3, active J (name t i) ∧ active J (name t (i+1))
  have hs : s ≤ 9+2*k := by dsimp [k]; omega
  have hcard : s ≤ Fintype.card V := Finset.card_le_univ _
  have hk : k ≤ Fintype.card V := by dsimp [k]; omega
  have hpow : 2^k * B = 2^(Fintype.card V) := by
    change 2^k * 2^(Fintype.card V-k) = _
    rw [← pow_add, Nat.add_sub_of_le hk]
  have hpoly : 3*s*s ≤ 270*2^k :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hs).trans (square_bound k)
  have hP : count P ≤ 3*s*s*(N-2) := by
    calc
      count P ≤ ∑ i : Fin 3, count (fun t : Fin 3 ↪ W =>
          active J (name t i) ∧ active J (name t (i+1))) := count_union _
      _ ≤ ∑ _i : Fin 3, s*s*(N-2) := Finset.sum_le_sum fun i _ => active_pairs J i
      _ = 3*s*s*(N-2) := by simp; ring
  have hD : count (fun p : Ex => diff J p.1 p.2) ≤ (3*s*s*(N-2))*B := by
    calc
      count (fun p : Ex => diff J p.1 p.2) = ∑ t : Fin 3 ↪ W, count (diff J t) :=
        count_fibers _
      _ ≤ ∑ t : Fin 3 ↪ W, if P t then B else 0 := by
        apply Finset.sum_le_sum
        intro t _
        by_cases ht : P t
        · rw [if_pos ht]
          exact diff_bits hab J t k (Nat.le_refl _) hg
        · rw [if_neg ht]
          have he : count (diff J t) = 0 :=
            count_zero fun bits hd => ht (diff_active J t bits hd)
          rw [he]
      _ = count P * B := by
        simp only [count, bucket, Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : P t <;> simp [ht]
      _ ≤ (3*s*s*(N-2))*B := Nat.mul_le_mul_right _ hP
  have hEx : Fintype.card Ex = (N*(N-1)*(N-2))*2^(Fintype.card V) := by
    simp only [Ex, N, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, num_triples]
  calc
    N*(N-1) * count (fun p : Ex => diff J p.1 p.2) ≤
        N*(N-1) * ((3*s*s*(N-2))*B) := Nat.mul_le_mul_left _ hD
    _ = (N*(N-1)*(N-2))*(3*s*s)*B := by ring
    _ ≤ (N*(N-1)*(N-2))*(270*2^k)*B :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpoly)
    _ = 270 * Fintype.card Ex := by
      rw [hEx, ← hpow]
      ring

theorem lower {V : Type*} [Fintype V] [DecidableEq V] {a b : V} (hab : a ≠ b)
    (hn : 3 ≤ Fintype.card (Away a b))
    (m K h : Nat) (hK : 0 < K)
    (ask : Fin K → Fin m → SimpleGraph (V ⊕ Fin h))
    (read : Fin K → (Fin m → Bool) → V → Bool)
    (success : ∀ G : SimpleGraph V, TwoParts G →
      2*K ≤ 3*count (fun z => Proper G (read z (fun j => answer G (ask z j))))) :
    Fintype.card (Away a b) * (Fintype.card (Away a b)-1) ≤ 810*m := by
  classical
  let W := Away a b
  let N := Fintype.card W
  let Ex := (Fin 3 ↪ W) × (V → Bool)
  let Q := fun (z : Fin K) (j : Fin m) (p : Ex) => diff (ask z j) p.1 p.2
  let D := fun (z : Fin K) (p : Ex) => ∃ j, Q z j p
  let T := Fintype.card Ex
  let L := N*(N-1)
  change L ≤ 810*m
  have hT : 0 < T := by
    have hN : 3 ≤ N := hn
    have hn0 : 0 < N := by omega
    have hn1 : 0 < N-1 := by omega
    have hn2 : 0 < N-2 := by omega
    have hp : 0 < 2^Fintype.card V := Nat.two_pow_pos _
    have : T = N*(N-1)*(N-2)*2^Fintype.card V := by
      simp only [T, Ex, N, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, num_triples]
    rw [this]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hn0 hn1) hn2) hp
  have trial (p : Ex) : K ≤ 3*count (fun z => D z p) := by
    let good := fun (i : Fin 3) (z : Fin K) =>
      let G := hidden p.1 p.2 i
      Proper G (read z (fun j => answer G (ask z j)))
    let A := bucket (good 0)
    let B := bucket (good 1)
    have hA : 2*K ≤ 3*A.card := success _ (hidden_parts hab p.1 p.2 0)
    have hB : 2*K ≤ 3*B.card := success _ (hidden_parts hab p.1 p.2 1)
    have hAB : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
      Finset.card_union_add_card_inter A B
    have hU : (A ∪ B).card ≤ K := by simpa using Finset.card_le_univ (A ∪ B)
    have hI : (A ∩ B).card ≤ count (fun z => D z p) := by
      apply Finset.card_le_card
      intro z hz
      apply (mem_bucket (fun z => D z p) z).mpr
      by_contra hD
      have h0 : good 0 z := (mem_bucket (good 0) z).mp (Finset.mem_inter.mp hz).1
      have h1 : good 1 z := (mem_bucket (good 1) z).mp (Finset.mem_inter.mp hz).2
      have he : (fun j => answer (hidden p.1 p.2 0) (ask z j)) =
          (fun j => answer (hidden p.1 p.2 1) (ask z j)) := by
        funext j
        by_contra hn
        exact hD ⟨j, hn⟩
      dsimp only [good] at h0 h1
      rw [he] at h0
      exact incompatible p.1 p.2 _ h0 h1
    omega
  let R := ∑ z : Fin K, ∑ j : Fin m, count (Q z j)
  have hR : K*T ≤ 3*R := by
    calc
      K*T = ∑ _p : Ex, K := by simp [T, Nat.mul_comm]
      _ ≤ ∑ p : Ex, 3*count (fun z => D z p) := Finset.sum_le_sum fun p _ => trial p
      _ = 3*(∑ z : Fin K, count (D z)) := by
        rw [← Finset.mul_sum, count_swap (fun p z => D z p)]
      _ ≤ 3*R := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun z _ => count_union (Q z))
  have hb : L*R ≤ K*m*(270*T) := by
    calc
      L*R = ∑ z : Fin K, ∑ j : Fin m, L*count (Q z j) := by simp [R, Finset.mul_sum]
      _ ≤ ∑ _z : Fin K, ∑ _j : Fin m, 270*T :=
        Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun j _ => query_bound hab (ask z j)
      _ = K*m*(270*T) := by simp; ring
  have hmul : L*(K*T) ≤ (810*m)*(K*T) := by
    calc
      L*(K*T) ≤ L*(3*R) := Nat.mul_le_mul_left _ hR
      _ = 3*(L*R) := by ring
      _ ≤ 3*(K*m*(270*T)) := Nat.mul_le_mul_left _ hb
      _ = (810*m)*(K*T) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos hK hT)

end PEqualNP.Outside.L_lib_3177

theorem PEqualNP.Outside.L_lib_3177 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n : Nat, 5 ≤ n →
  let V := Fin n
  let proper := fun (G : SimpleGraph V) (y : V → Bool) =>
    ∀ u v, G.Adj u v → y u ≠ y v
  let accepts := fun {h : Nat} (G : SimpleGraph V) (J : SimpleGraph (V ⊕ Fin h)) =>
    ∃ f : (V ⊕ Fin h) → Bool,
      (∀ u v, J.Adj u v → f u ≠ f v) ∧
      ∀ u v, G.Adj u v → f (Sum.inl u) ≠ f (Sum.inl v)
  let twoParts := fun (G : SimpleGraph V) =>
    ∃ c s : V → Bool, (∀ i j : Bool, ∃ v, c v = i ∧ s v = j) ∧
      ∀ u v, G.Adj u v ↔ c u = c v ∧ s u ≠ s v
  (∃ (ask : Fin (n.choose 2) → SimpleGraph (V ⊕ Fin 1))
     (read : (Fin (n.choose 2) → Bool) → V → Bool),
    ∀ G : SimpleGraph V, (∃ y, proper G y) →
      proper G (read (fun j => decide (accepts G (ask j))))) ∧
  (∀ m K h : Nat, 0 < K →
    ∀ (ask : Fin K → Fin m → SimpleGraph (V ⊕ Fin h))
      (read : Fin K → (Fin m → Bool) → V → Bool),
      (∀ G : SimpleGraph V, twoParts G →
        2*K ≤ 3*(Finset.univ.filter (fun z =>
          proper G (read z (fun j => decide (accepts G (ask z j)))))).card) →
      (n-2)*(n-3) ≤ 810*m) := by
  classical
  intro n hn
  constructor
  · exact PEqualNP.Outside.L_lib_3177.upper n
  · intro m K h hK ask read success
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : a ≠ b := by
      intro he
      have ht := congrArg Fin.val he
      change 0 = 1 at ht
      exact Nat.zero_ne_one ht
    have hc : Fintype.card (PEqualNP.Outside.L_lib_3177.Away a b) = n-2 := by
      rw [PEqualNP.Outside.L_lib_3177.card_away hab, Fintype.card_fin]
    have hSize : 3 ≤ Fintype.card (PEqualNP.Outside.L_lib_3177.Away a b) := by rw [hc]; omega
    have hLower := PEqualNP.Outside.L_lib_3177.lower hab hSize m K h hK ask read success
    have he : n-2-1 = n-3 := by omega
    rwa [hc, he] at hLower
