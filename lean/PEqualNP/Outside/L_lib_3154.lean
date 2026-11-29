import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3154.Graph

open Finset

noncomputable def labelGraph {α : Type} {n : ℕ} (u v : Fin n → α) :
    SimpleGraph α := SimpleGraph.fromRel (fun a b => ∃ e, a = u e ∧ b = v e)

theorem labelGraph_reachable {α : Type} {n : ℕ} (u v : Fin n → α) (a b : α) :
    (labelGraph u v).Reachable a b ↔
      Relation.EqvGen (fun x y => ∃ e, x = u e ∧ y = v e) a b := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact .refl _
    | @cons a b c h w ih =>
        apply Relation.EqvGen.trans _ _ _ _ ih
        change a ≠ b ∧ ((∃ e, a = u e ∧ b = v e) ∨ (∃ e, b = u e ∧ a = v e)) at h
        rcases h.2 with h | h
        · exact .rel _ _ h
        · exact .symm _ _ (.rel _ _ h)
  · intro h
    induction h with
    | rel a b h =>
      by_cases hab : a = b
      · subst b; exact .rfl
      · exact SimpleGraph.Adj.reachable ⟨hab, Or.inl h⟩
    | refl => exact .rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

noncomputable def componentParts {α : Type} [Fintype α] {n : ℕ} (u v : Fin n → α) :
    Finset (Finset α) := by
  classical
  exact univ.image (fun a => univ.filter (fun b =>
    Relation.EqvGen (fun x y => ∃ e, x = u e ∧ y = v e) a b))

theorem componentParts_card {α : Type} [Fintype α] {n : ℕ} (u v : Fin n → α) :
    (componentParts u v).card = Nat.card (labelGraph u v).ConnectedComponent := by
  classical
  let G := labelGraph u v
  let := Fintype.ofFinite G.ConnectedComponent
  have rep (c : G.ConnectedComponent) : ∃ a, G.connectedComponentMk a = c :=
    SimpleGraph.ConnectedComponent.ind (fun a => ⟨a, rfl⟩) c
  let f (c : G.ConnectedComponent) : Finset α := univ.filter (fun b =>
    G.connectedComponentMk b = c)
  have hf : Function.Injective f := by
    intro c d he
    obtain ⟨a, rfl⟩ := rep c
    have ha : a ∈ f (G.connectedComponentMk a) := by simp [f]
    rw [he] at ha
    simpa [f] using ha
  have hparts : componentParts u v = univ.image f := by
    ext s
    constructor
    · intro hs
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
      apply mem_image.mpr
      refine ⟨G.connectedComponentMk a, mem_univ _, ?_⟩
      ext b
      simp only [mem_filter, mem_univ, true_and, f, SimpleGraph.ConnectedComponent.eq]
      exact ⟨fun h => (labelGraph_reachable u v a b).mp h.symm,
        fun h => ((labelGraph_reachable u v a b).mpr h).symm⟩
    · intro hs
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨a, rfl⟩ := rep c
      apply mem_image.mpr
      refine ⟨a, mem_univ _, ?_⟩
      ext b
      simp only [mem_filter, mem_univ, true_and, f, SimpleGraph.ConnectedComponent.eq]
      exact ⟨fun h => ((labelGraph_reachable u v a b).mpr h).symm,
        fun h => (labelGraph_reachable u v a b).mp h.symm⟩
  rw [hparts, Finset.card_image_of_injective _ hf, Finset.card_univ, Nat.card_eq_fintype_card]

theorem labeledBicolor {α : Type} [Fintype α] {n : ℕ} (u v : Fin n → α) :
    ∃ f : α → Bool, (univ.filter (fun e => f (u e) = f (v e))).card ≤
      n + (componentParts u v).card - Fintype.card α := by
  classical
  let G := labelGraph u v
  obtain ⟨F, hFG, hF, hReach⟩ := G.exists_isAcyclic_reachable_eq_le
  have hCount : Nat.card F.ConnectedComponent = Nat.card G.ConnectedComponent :=
    congrArg (fun r : α → α → Prop => Nat.card (Quot r)) hReach
  have hForest := hF.ncard_edgeSet_add_card_connectedComponent
  have hcc := componentParts_card u v
  change (componentParts u v).card = Nat.card G.ConnectedComponent at hcc
  rw [hCount, ← hcc, show Nat.card α = Fintype.card α from Nat.card_eq_fintype_card] at hForest
  obtain ⟨c⟩ := hF.colorable_two
  let f (a : α) : Bool := finTwoEquiv (c a)
  refine ⟨f, ?_⟩
  let good : Finset (Fin n) := univ.filter (fun e => f (u e) ≠ f (v e))
  have hSubset : F.edgeFinset ⊆ good.image (fun e => s(u e, v e)) := by
    intro z hz
    induction z using Sym2.inductionOn with
    | hf a b =>
      have h : F.Adj a b := by simpa using hz
      have ha : G.Adj a b := hFG h
      change a ≠ b ∧ ((∃ e, a = u e ∧ b = v e) ∨ (∃ e, b = u e ∧ a = v e)) at ha
      have hcolor : f a ≠ f b := fun eq => c.valid h (finTwoEquiv.injective eq)
      apply mem_image.mpr
      rcases ha.2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      · exact ⟨e, mem_filter.mpr ⟨mem_univ _, hcolor⟩, rfl⟩
      · exact ⟨e, mem_filter.mpr ⟨mem_univ _, Ne.symm hcolor⟩, Sym2.eq_swap⟩
  have hgood : F.edgeSet.ncard ≤ good.card := by
    rw [Set.ncard_eq_toFinset_card']
    exact (Finset.card_le_card hSubset).trans Finset.card_image_le
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n))) (fun e => f (u e) = f (v e))
  change (univ.filter (fun e => f (u e) = f (v e))).card + good.card = _ at hsum
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  omega

end PEqualNP.Outside.L_lib_3154.Graph

namespace PEqualNP.Outside.L_lib_3154_aux

abbrev CQ {α : Type} (s : α → α → Prop) := Quotient (Relation.EqvGen.setoid s)
abbrev cmk {α : Type} (s : α → α → Prop) (a : α) : CQ s := Quotient.mk _ a

theorem cmk_eq {α : Type} {s : α → α → Prop} {a b : α} :
    cmk s a = cmk s b ↔ Relation.EqvGen s a b := Quotient.eq

theorem extendEq {α β : Type} {s : α → α → Prop} {f : α → β}
    (h : ∀ a b, s a b → f a = f b) {a b} (H : Relation.EqvGen s a b) : f a = f b := by
  induction H with
  | rel a b hab => exact h a b hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

theorem classCard {α : Type} [Fintype α] (s : α → α → Prop)
    [DecidableRel (Relation.EqvGen s)] [DecidableEq α] :
    (Finset.univ.image (fun i : α => Finset.univ.filter (Relation.EqvGen s i))).card =
      Nat.card (CQ s) := by
  classical
  let f : CQ s → Finset α := Quotient.lift
    (fun i => Finset.univ.filter (Relation.EqvGen s i)) (by
      intro i j hij
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => .trans j i x (.symm i j hij) h, fun h => .trans i j x hij h⟩)
  have hf : Function.Injective f := by
    intro a b
    induction a using Quotient.inductionOn with | h a =>
      induction b using Quotient.inductionOn with | h b =>
        intro he
        have ha : b ∈ f (cmk s b) := by change b ∈ Finset.univ.filter _; simp [Relation.EqvGen.refl]
        rw [← he] at ha
        exact cmk_eq.mpr ((Finset.mem_filter.mp ha).2)
  let := Fintype.ofFinite (CQ s)
  have hi : Finset.univ.image (fun i : α => Finset.univ.filter (Relation.EqvGen s i)) =
      Finset.univ.image f := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a,rfl⟩; exact ⟨cmk s a,rfl⟩
    · rintro ⟨a,rfl⟩; induction a using Quotient.inductionOn with | h a => exact ⟨a,rfl⟩
  rw [hi, Finset.card_image_of_injective _ hf, Finset.card_univ, Nat.card_eq_fintype_card]

abbrev edgeR {I V : Type} (u v : I → V) : V → V → Prop := fun a b => ∃ e, a = u e ∧ b = v e
abbrev pRel {I V : Type} (u v : I → V) (l h : I → Bool) (x : I → Bool) :
    V × Bool → V × Bool → Prop :=
  fun a b => ∃ e, x e = false ∧ a = (u e,l e) ∧ b = (v e,h e)

def portMap {I V : Type} (u v : I → V) (l h : I → Bool) (b : Bool) (i : V) :
    CQ (pRel u v l h (fun _ => false)) := cmk _ (i,b)

theorem doubleQuot {I V : Type} (u v : I → V) (l h : I → Bool) :
    Nat.card (CQ (edgeR (portMap u v l h false) (portMap u v l h true))) =
      Nat.card (CQ (edgeR u v)) := by
  let full := pRel u v l h (fun _ => false)
  let ne := edgeR (portMap u v l h false) (portMap u v l h true)
  let f : CQ full → CQ (edgeR u v) := Quotient.lift (fun a => cmk (edgeR u v) a.1)
    (fun _ _ hab => extendEq (s := full) (f := fun a => cmk (edgeR u v) a.1) (fun a b H => by
      rcases H with ⟨e,_,rfl,rfl⟩
      exact cmk_eq.mpr (.rel _ _ ⟨e,rfl,rfl⟩)) hab)
  let f₂ : CQ ne → CQ (edgeR u v) := Quotient.lift f (fun _ _ hab =>
    extendEq (s := ne) (f := f) (fun a b H => by rcases H with ⟨i,rfl,rfl⟩; rfl) hab)
  have hp (i : V) (b : Bool) : cmk ne (cmk full (i,false)) = cmk ne (cmk full (i,b)) := by
    cases b with
    | false => rfl
    | true => exact cmk_eq.mpr (.rel _ _ ⟨i,rfl,rfl⟩)
  let g : CQ (edgeR u v) → CQ ne := Quotient.lift (fun i => cmk ne (cmk full (i,false)))
    (fun _ _ hab => extendEq (s := edgeR u v) (f := fun i => cmk ne (cmk full (i,false))) (fun a b H => by
      rcases H with ⟨e,rfl,rfl⟩
      have hh : cmk full (u e,l e) = cmk full (v e,h e) :=
        cmk_eq.mpr (.rel _ _ ⟨e,rfl,rfl,rfl⟩)
      exact (hp _ _).trans ((congrArg (cmk ne) hh).trans (hp _ _).symm)) hab)
  apply Nat.card_congr
  refine ⟨f₂,g,?_,?_⟩
  · intro a; induction a using Quotient.inductionOn with | h a =>
      induction a using Quotient.inductionOn with | h a => exact hp a.1 a.2
  · intro a; induction a using Quotient.inductionOn with | h a => rfl

end PEqualNP.Outside.L_lib_3154_aux

namespace PEqualNP.Outside.L_lib_3154

abbrev portColor (d : Bool) : ZMod 3 := if d then 1 else 0

theorem portLink {V : Type*} (f : V → Equiv.Perm (ZMod 3)) (i j : V)
    (p r : ZMod 3) :
    (∀ q : ZMod 3, q ≠ r → f i p ≠ f j q) ↔ f i p = f j r := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := (f j).surjective (f i p)
    by_cases h0 : q = r
    · simpa [h0] using hq.symm
    · exact (h q h0 hq.symm).elim
  · intro h q hq hq'
    exact hq ((f j).injective (hq'.symm.trans h))

theorem extendPorts (a b : ZMod 3) (h : a ≠ b) :
    ∃ f : Equiv.Perm (ZMod 3), f 0 = a ∧ f 1 = b := by
  exact (show ∀ a b : ZMod 3, a ≠ b →
    ∃ f : Equiv.Perm (ZMod 3), f 0 = a ∧ f 1 = b by decide +kernel) a b h

theorem feasible_iff_colors {V I : Type*} (u v : I → V) (l h : I → Bool) (x : I → Bool) :
    (∃ f : V → Equiv.Perm (ZMod 3),
      ∀ e : I, x e = false → ∀ j : ZMod 3, j ≠ portColor (h e) →
        f (u e) (portColor (l e)) ≠ f (v e) j) ↔
    ∃ color : (V × Bool) → ZMod 3,
      (∀ i : V, color (i,false) ≠ color (i,true)) ∧
      ∀ p q : V × Bool,
        Relation.EqvGen (fun p q : V × Bool =>
          ∃ e : I, x e = false ∧ p = (u e,l e) ∧ q = (v e,h e)) p q →
        color p = color q := by
  constructor
  · rintro ⟨f, hf⟩
    let color (p : V × Bool) : ZMod 3 := f p.1 (portColor p.2)
    refine ⟨color, ?_, ?_⟩
    · intro i eq
      have bad : (0 : ZMod 3) = 1 := (f i).injective eq
      exact (by decide : (0 : ZMod 3) ≠ 1) bad
    · intro p q hpq
      induction hpq with
      | rel a b hab =>
        obtain ⟨e, he, rfl, rfl⟩ := hab
        exact (portLink f (u e) (v e) (portColor (l e)) (portColor (h e))).mp (hf e he)
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rintro ⟨color, hd, hc⟩
    choose f h0 h1 using fun i => extendPorts (color (i,false)) (color (i,true)) (hd i)
    have eq (i : V) (d : Bool) : f i (portColor d) = color (i,d) := by
      cases d
      · exact h0 i
      · exact h1 i
    refine ⟨f, fun e he => (portLink f (u e) (v e) _ _).mpr ?_⟩
    rw [eq, eq]
    exact hc _ _ (.rel _ _ ⟨e, he, rfl, rfl⟩)

end PEqualNP.Outside.L_lib_3154

namespace PEqualNP.Outside.L_lib_3154

theorem encodeMap {X Y : Type*} {r : X → X → Prop} {s : Y → Y → Prop} (f : X → Y)
    (h : ∀ i j, r i j → s (f i) (f j)) {i j : X} (hij : Relation.EqvGen r i j) :
    Relation.EqvGen s (f i) (f j) := by
  induction hij with
  | rel i j hij => exact .rel _ _ (h i j hij)
  | refl i => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem encoding : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ N M : Nat,
      let A := Fin N
      let E := Fin M
      let V := Option A
      let P := V × Bool
      let T := (Finset.univ : Finset P)
      ∀ (s t : A) (a b : E → A),
        let reach := fun (x : E → Bool) (i j : A) => Relation.EqvGen
          (fun z w : A => ∃ e : E, x e = false ∧ z = a e ∧ w = b e) i j
        (∀ i j : A, reach (fun _ => false) i j) →
        let edge := fun (z w : P) =>
          (∃ e : E, z = (some (a e), false) ∧ w = (some (b e), false)) ∨
          (z = (none, false) ∧ w = (some s, false)) ∨
          (z = (none, true) ∧ w = (some t, false))
        let k := (T.image (fun i => T.filter (fun j => Relation.EqvGen edge i j))).card
        (∀ i j : V, Relation.EqvGen (fun z w : V =>
          ∃ l h : Bool, edge (z,l) (w,h)) i j) ∧ k = N + 1) := by
  classical
  intro N M A E V P T s t a b reach hconn edge k
  let cls : P → V := fun p => if p.2 then p.1 else none
  let rep : V → P := fun i => match i with
    | none => (some s, false)
    | some v => (some v, true)
  have repped (i : V) : cls (rep i) = i := by cases i <;> rfl
  have lift (i j : A) : Relation.EqvGen edge (some i, false) (some j, false) := by
    apply encodeMap (fun i : A => (some i, false)) ?_ (hconn i j)
    intro x y h
    obtain ⟨e, _, rfl, rfl⟩ := h
    exact Or.inl ⟨e, rfl, rfl⟩
  have fromRoot (p : P) : Relation.EqvGen edge p (rep (cls p)) := by
    obtain ⟨i, d⟩ := p
    cases i with
    | none =>
      cases d
      · exact .rel _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact .trans _ _ _ (.rel _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩))) (lift t s)
    | some i =>
      cases d
      · exact lift i s
      · exact .refl _
  have forwards {p q : P} (h : Relation.EqvGen edge p q) : cls p = cls q := by
    have heq : ∀ x y : P, edge x y → cls x = cls y := by
      intro x y he
      rcases he with ⟨e, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    induction h with
    | rel i j hij => exact heq _ _ hij
    | refl i => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have characterize (p q : P) : Relation.EqvGen edge p q ↔ cls p = cls q := by
    refine ⟨forwards, fun h => ?_⟩
    have hq : Relation.EqvGen edge q (rep (cls p)) := h ▸ fromRoot q
    exact .trans _ _ _ (fromRoot p) (.symm _ _ hq)
  constructor
  · let base (i : V) : P := (i,false)
    have path (i j : V) : Relation.EqvGen edge (base i) (base j) :=
      (characterize _ _).mpr rfl
    intro i j
    exact encodeMap Prod.fst (fun x y h => ⟨x.2, y.2, h⟩) (path i j)
  · let family (r : V) := T.filter (fun j => Relation.EqvGen edge (rep r) j)
    have families (p : P) : T.filter (fun j => Relation.EqvGen edge p j) = family (cls p) := by
      ext q
      simp [family, characterize, repped]
    letI : DecidableEq (Finset P) := fun a b => Classical.propDecidable (a = b)
    have matchImage :
        T.image (fun i => T.filter (fun j => Relation.EqvGen edge i j)) =
          Finset.univ.image family := by
      ext g
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨p, _, rfl⟩
        exact ⟨cls p, Finset.mem_univ _, (families p).symm⟩
      · rintro ⟨r, _, rfl⟩
        exact ⟨rep r, Finset.mem_univ _, rfl⟩
    have inj : Function.Injective family := by
      intro i j h
      have hm : rep j ∈ family j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl _⟩
      rw [← h] at hm
      exact (repped i).symm.trans (forwards (Finset.mem_filter.mp hm).2) |>.trans (repped j)
    dsimp only [k]
    rw [matchImage, Finset.card_image_of_injective _ inj]
    simp [V, A]

end PEqualNP.Outside.L_lib_3154

namespace PEqualNP.Outside.L_lib_3154_aux

def mark (b : Bool) : ZMod 3 := if b then 1 else 0

theorem recolor {α E : Type} [Fintype E] (a b : E → α) (f : α → Bool)
    (diff : ∀ i, a i ≠ b i)
    (count : (Finset.univ.filter (fun i => f (a i) = f (b i))).card ≤ 1) :
    ∃ g : α → ZMod 3, ∀ i, g (a i) ≠ g (b i) := by
  classical
  have h₂ : ∀ t, mark t ≠ 2 := by decide
  have hm : Function.Injective mark := by decide
  let D := Finset.univ.filter fun i => f (a i) = f (b i)
  have hD : D.card ≤ 1 := count
  by_cases hn : D.Nonempty
  · obtain ⟨j,hj⟩ := hn
    refine ⟨fun t => if t = a j then 2 else mark (f t), ?_⟩
    intro i
    by_cases ha : a i = a j
    · have hb : b i ≠ a j := fun hb => diff i (ha.trans hb.symm)
      simp only [ha, ite_true, hb, ite_false]
      exact Ne.symm (h₂ _)
    · by_cases hb : b i = a j
      · simpa [ha,hb] using h₂ (f (a i))
      · simp only [ha,hb,ite_false]
        intro he
        have hi : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm he⟩
        exact ha (congrArg a (Finset.card_le_one_iff.mp hD hi hj))
  · refine ⟨fun t => mark (f t), fun i he => ?_⟩
    exact hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm he⟩⟩

end PEqualNP.Outside.L_lib_3154_aux

namespace PEqualNP.Outside.L_lib_3154_aux
open PEqualNP.Outside.L_lib_3154

theorem firstPart : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n m : Nat,
  let V := Fin n
  let E := Fin m
  let Q := ZMod 3
  let P := V × Bool
  let U := (Finset.univ : Finset V)
  let T := (Finset.univ : Finset P)
  let port := fun (j : Bool) => if j then (1 : Q) else 0
  ∀ (u v : E → V) (l h : E → Bool),
    let joined := fun (x : E → Bool) (i j : P) =>
      Relation.EqvGen (fun a b : P => ∃ e : E, x e = false ∧
        a = (u e, l e) ∧ b = (v e, h e)) i j
    let k := (T.image (fun i => T.filter (joined (fun _ => false) i))).card
    let c := (U.image (fun i => U.filter (fun j =>
      Relation.EqvGen (fun a b : V => ∃ e : E, a = u e ∧ b = v e) i j))).card
    let r := n + c - k
    let feasible := fun (x : E → Bool) => ∃ f : V → Equiv.Perm Q,
      ∀ e : E, x e = false → ∀ j : Q, j ≠ port (h e) →
        f (u e) (port (l e)) ≠ f (v e) j
    r ≤ 1 →
      let loops := U.filter (fun i => joined (fun _ => false) (i, false) (i, true))
      loops.card ≤ r ∧ (∀ x : E → Bool, feasible x ↔
        ∀ i ∈ loops, ¬ joined x (i, false) (i, true))) := by
  classical
  intro n m V E Q P U T port u v l h joined k c r feasible hr loops
  let full := pRel u v l h (fun _ => false)
  let A := CQ full
  let : Fintype A := Fintype.ofFinite _
  let a := portMap u v l h false
  let b := portMap u v l h true
  have hk : k = Fintype.card A  := by
    rw [← Nat.card_eq_fintype_card]
    trans (Finset.univ.image (fun i : P => Finset.univ.filter (Relation.EqvGen full i))).card
    · apply congrArg Finset.card
      ext z
      simp only [T,joined,Finset.mem_image,Finset.mem_univ,true_and]
      congr! 4
      have er : full = (fun (p q : P) => ∃ e, p = (u e,l e) ∧ q = (v e,h e)) := by
        funext p q
        apply propext
        change (∃ e, false = false ∧ p = (u e,l e) ∧ q = (v e,h e)) ↔ _
        simp
      rw [er]
    · exact classCard full
  have hc : (Graph.componentParts a b).card = c := by
    calc
      (Graph.componentParts a b).card = Nat.card (CQ (edgeR a b))  := by
        convert! classCard (edgeR a b) using 1
        apply congrArg Finset.card
        ext z
        simp only [Graph.componentParts, Finset.mem_image, Finset.mem_univ,true_and]
        congr! 4
      _ = Nat.card (CQ (edgeR u v)) := doubleQuot u v l h
      _ = c  := by
        rw [← classCard (edgeR u v)]
        apply congrArg Finset.card
        ext z
        simp only [U,Finset.mem_image,Finset.mem_univ,true_and]
  obtain ⟨f, hf⟩ := Graph.labeledBicolor a b
  have hbr : (Finset.univ.filter (fun i => f (a i) = f (b i))).card ≤ r := by
    change _ ≤ n + c - k
    rw [hk, ← hc]
    exact hf
  constructor
  · apply le_trans (Finset.card_le_card ?_) hbr
    intro i hi
    have hj : Relation.EqvGen full (i,false) (i,true) := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg f (cmk_eq.mpr hj)⟩
  · intro x
    have portEq : port = portColor := by funext d; cases d <;> simp [port,portColor]
    dsimp only [feasible]
    rw [portEq, feasible_iff_colors]
    constructor
    · rintro ⟨col,hne,hcol⟩ i _ heq
      exact hne i (hcol _ _ heq)
    · intro noLoop
      let cur := pRel u v l h x
      let AX := CQ cur
      let ax (i : V) := cmk cur (i,false)
      let bx (i : V) := cmk cur (i,true)
      have projectEq {p q : P} (H : Relation.EqvGen cur p q) : cmk full p = cmk full q := by
        apply extendEq (f := cmk full) (s := cur) _ H
        rintro ap bp ⟨e,_,rfl,rfl⟩
        exact cmk_eq.mpr (.rel _ _ ⟨e,rfl,rfl,rfl⟩)
      let proj : AX → A := Quotient.lift (cmk full) (fun _ _ hab => projectEq hab)
      have diff (i : V) : ax i ≠ bx i := by
        intro H
        have joinX := cmk_eq.mp H
        have joinF := cmk_eq.mp (projectEq joinX)
        exact noLoop i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,joinF⟩) joinX
      have hc₁ : (Finset.univ.filter (fun i => (f ∘ proj) (ax i) = (f ∘ proj) (bx i))).card ≤ 1 :=
        hbr.trans hr
      obtain ⟨g,hg⟩ := recolor ax bx (f ∘ proj) diff hc₁
      exact ⟨fun p => g (cmk cur p), hg, fun p q hj => congrArg g (cmk_eq.mpr hj)⟩

end PEqualNP.Outside.L_lib_3154_aux

namespace PEqualNP.Outside.L_lib_3154.Count

abbrev Q := ZMod 3

def perm (a : Q) (b : Bool) : Equiv.Perm Q :=
  if b then
    { toFun := fun x => a - x
      invFun := fun x => a - x
      left_inv := by intro x; ring
      right_inv := by intro x; ring }
  else
    { toFun := fun x => a + x
      invFun := fun x => x - a
      left_inv := by intro x; ring
      right_inv := by intro x; ring }

theorem perm_apply_zero (a : Q) (b : Bool) : perm a b 0 = a := by cases b <;> simp [perm]

def direction (p : Equiv.Perm Q) : Bool := decide (p 1 = p 0 - 1)

theorem perm_direction (a : Q) (b : Bool) : direction (perm a b) = b := by
  exact (by decide +kernel : ∀ a b, direction (perm a b) = b) a b

theorem perm_rebuild (p : Equiv.Perm Q) : perm (p 0) (direction p) = p := by
  apply Equiv.ext
  have check : ∀ g : Q → Q, Function.Injective g →
      ∀ j, perm (g 0) (decide (g 1 = g 0 - 1)) j = g j := by decide +kernel
  exact check p p.injective

def twoPort (a b : Q) (_h : a ≠ b) : Equiv.Perm Q :=
  perm a (decide (b = a - 1))

theorem twoPort_zero (a b : Q) (h : a ≠ b) : twoPort a b h 0 = a := perm_apply_zero _ _

theorem twoPort_one (a b : Q) (h : a ≠ b) : twoPort a b h 1 = b := by
  exact (by decide +kernel : ∀ (a b : Q) (h : a ≠ b), twoPort a b h 1 = b) a b h

theorem twoPort_rebuild (p : Equiv.Perm Q) (h : p 0 ≠ p 1) : twoPort (p 0) (p 1) h = p :=
  perm_rebuild p

theorem chosenLink {V : Type} (f : V → Equiv.Perm Q) (i j : V) (p : Q) :
    (∀ q : Q, q ≠ 0 → f i p ≠ f j q) ↔ f i p = f j 0 := by
  constructor
  · intro no
    obtain ⟨q, hq⟩ := (f j).surjective (f i p)
    have eq : q = 0 := by by_contra bad; exact no q bad hq.symm
    simpa [eq] using hq.symm
  · intro eq q bad h
    exact bad ((f j).injective (h.symm.trans eq))

section Classes

variable {A : Type} [Fintype A] [eqA : DecidableEq A]

noncomputable def group (R : A → A → Prop) (i : A) : Finset A := by
  classical
  exact Finset.univ.filter (fun j => Relation.EqvGen R i j)

noncomputable def groups (R : A → A → Prop) : Finset (Finset A) := by
  classical
  exact Finset.univ.image (group R)

abbrev Group (R : A → A → Prop) := ↥(groups R)

noncomputable def groupOf (R : A → A → Prop) (i : A) : Group R := by
  classical
  exact ⟨group R i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

theorem groupOf_surj (R : A → A → Prop) : Function.Surjective (groupOf R) := by
  classical
  intro J
  have h : J.val ∈ Finset.univ.image (group R) := J.property
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
  exact ⟨i, Subtype.ext hi⟩

theorem group_iff (R : A → A → Prop) (i j : A) :
    groupOf R i = groupOf R j ↔ Relation.EqvGen R i j := by
  classical
  constructor
  · intro h
    have he : group R i = group R j := congrArg Subtype.val h
    have hj : j ∈ group R j := by simp [group, Relation.EqvGen.refl]
    rw [← he] at hj
    simpa [group] using hj
  · intro h
    apply Subtype.ext
    change group R i = group R j
    ext v
    simp only [group, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hv => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hv,
      fun hv => Relation.EqvGen.trans _ _ _ h hv⟩

noncomputable def paramColors {C : Type} [Fintype C] [DecidableEq C] (s t : C) (ne : s ≠ t) :
    {g : C → Q // g s ≠ g t} ≃
      (↥((Finset.univ.erase s).erase t) → Q) × {ab : Q × Q // ab.1 ≠ ab.2} where
  toFun g := (fun i => g.val i, ⟨(g.val s,g.val t),g.property⟩)
  invFun p := by
    let g (c : C) : Q :=
      if hs : c = s then p.2.val.1 else if ht : c = t then p.2.val.2 else
        p.1 ⟨c, by simp [hs, ht]⟩
    exact ⟨g, by simpa [g, ne.symm] using p.2.property⟩
  left_inv g := by
    apply Subtype.ext
    funext c
    by_cases hs : c=s
    · subst c; simp
    · by_cases ht : c=t
      · subst c; simp [ne.symm]
      · simp [hs,ht]
  right_inv p := by
    apply Prod.ext
    · funext c
      have hs : c.val ≠ s := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase c.property)
      have ht : c.val ≠ t := Finset.ne_of_mem_erase c.property
      simp [hs,ht]
    · apply Subtype.ext
      simp [ne.symm]

theorem distinct_color_count {C : Type} [Fintype C] [DecidableEq C] (s t : C) (ne : s ≠ t) :
    Fintype.card {g : C → Q // g s ≠ g t} = 2 * 3 ^ (Fintype.card C - 1) := by
  classical
  have hcolor : Fintype.card Q = 3 := by decide
  have hpair : Fintype.card {ab : Q × Q // ab.1 ≠ ab.2} = 6 := by decide +kernel
  have hrem : Fintype.card ↥((Finset.univ.erase s).erase t) = Fintype.card C - 2 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (by simp [ne.symm]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  have enough : 2 ≤ Fintype.card C := by
    have size : ({s,t} : Finset C).card = 2 := by simp [ne]
    exact size ▸ Finset.card_le_univ ({s,t} : Finset C)
  rw [Fintype.card_congr (paramColors s t ne), Fintype.card_prod, Fintype.card_fun, hcolor, hrem, hpair]
  rw [show Fintype.card C - 1 = Fintype.card C - 2 + 1 by omega, pow_succ]
  ring


noncomputable def rep (R : A → A → Prop) (J : Group R) : A :=
  Classical.choose (groupOf_surj R J)

theorem rep_group (R : A → A → Prop) (J : Group R) : groupOf R (rep R J) = J :=
  Classical.choose_spec (groupOf_surj R J)

def admissible (R : A → A → Prop) (s t : A) (f : Option A → Equiv.Perm Q) : Prop :=
  f none 0 = f (some s) 0 ∧ f none 1 = f (some t) 0 ∧
    ∀ i j, Relation.EqvGen R i j → f (some i) 0 = f (some j) 0

noncomputable def colors (R : A → A → Prop) (f : Option A → Equiv.Perm Q) (J : Group R) : Q :=
  f (some (rep R J)) 0

theorem colors_of (R : A → A → Prop) {s t : A} {f : Option A → Equiv.Perm Q}
    (hf : admissible R s t f) (i : A) :
    colors R f (groupOf R i) = f (some i) 0 :=
  hf.2.2 _ _ ((group_iff R _ _).mp (rep_group R (groupOf R i)))

noncomputable def assemble (R : A → A → Prop) (s t : A)
    (g : {g : Group R → Q // g (groupOf R s) ≠ g (groupOf R t)}) (b : A → Bool) :
    Option A → Equiv.Perm Q
  | none => twoPort (g.val (groupOf R s)) (g.val (groupOf R t)) g.property
  | some i => perm (g.val (groupOf R i)) (b i)

theorem assemble_ok (R : A → A → Prop) (s t : A)
    (g : {g : Group R → Q // g (groupOf R s) ≠ g (groupOf R t)}) (b : A → Bool) :
    admissible R s t (assemble R s t g b) := by
  refine ⟨?_, ?_, fun i j h => ?_⟩
  · simp only [assemble, twoPort_zero, perm_apply_zero]
  · simp only [assemble, twoPort_one, perm_apply_zero]
  · simp only [assemble, perm_apply_zero, (group_iff R i j).mpr h]

noncomputable def coloringEquiv (R : A → A → Prop) (s t : A) :
    {f : Option A → Equiv.Perm Q // admissible R s t f} ≃
      {g : Group R → Q // g (groupOf R s) ≠ g (groupOf R t)} × (A → Bool) where
  toFun f := (⟨colors R f.val, by
    rw [colors_of R f.property, colors_of R f.property, ← f.property.1, ← f.property.2.1]
    exact (f.val none).injective.ne (by decide)⟩, fun i => direction (f.val (some i)))
  invFun p := ⟨assemble R s t p.1 p.2, assemble_ok R s t p.1 p.2⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    cases i with
    | none =>
      change perm (colors R f.val (groupOf R s))
        (decide (colors R f.val (groupOf R t) = colors R f.val (groupOf R s) - 1)) = f.val none
      rw [colors_of R f.property, colors_of R f.property, ← f.property.1, ← f.property.2.1]
      exact perm_rebuild _
    | some i =>
      change perm (colors R f.val (groupOf R i)) (direction (f.val (some i))) = f.val (some i)
      rw [colors_of R f.property]
      exact perm_rebuild _
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      funext J
      change colors R (assemble R s t p.1 p.2) J = p.1.val J
      simp only [colors, assemble, perm_apply_zero, rep_group]
    · funext i
      change direction (assemble R s t p.1 p.2 (some i)) = p.2 i
      exact perm_direction _ _

set_option maxHeartbeats 400000 in
theorem general_count (R : A → A → Prop) (s t : A) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ((Finset.univ : Finset (Option A → Equiv.Perm Q)).filter (admissible R s t)).card =
      if Relation.EqvGen R s t then 0 else 2 ^ (Fintype.card A + 1) * 3 ^ ((@groups A _ eqA R).card - 1) := by
  classical
  by_cases h : Relation.EqvGen R s t
  · rw [ite_eq_left h]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    have good : admissible R s t f := (Finset.mem_filter.mp hf).2
    have eq : f none 0 = f none 1 := good.1.trans (good.2.2 _ _ h |>.trans good.2.1.symm)
    exact (by decide : (0 : Q) ≠ 1) ((f none).injective eq)
  · rw [ite_eq_right h]
    have neq : groupOf R s ≠ groupOf R t := fun eq => h ((group_iff R s t).mp eq)
    let D := (Finset.univ : Finset (Option A → Equiv.Perm Q)).filter (admissible R s t)
    let e : ↥D ≃ {f : Option A → Equiv.Perm Q // admissible R s t f} :=
      ⟨fun f => ⟨f.val, (Finset.mem_filter.mp f.property).2⟩,
       fun f => ⟨f.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.property⟩⟩,
       fun _ => rfl, fun _ => rfl⟩
    let target := {g : Group R → Q // g (groupOf R s) ≠ g (groupOf R t)} × (A → Bool)
    have same : Fintype.card ↥D = Fintype.card target :=
      Fintype.card_congr (e.trans (coloringEquiv R s t))
    have hcomp : Fintype.card (Group R) = (groups R).card := Fintype.card_coe _
    have hcol := distinct_color_count (groupOf R s) (groupOf R t) neq
    have haux : Fintype.card target = (2 * 3 ^ ((groups R).card - 1)) * 2 ^ (Fintype.card A) := by
      dsimp only [target]
      rw [Fintype.card_prod, hcol, hcomp, Fintype.card_fun, Fintype.card_bool]
    have hfinal : Fintype.card ↥D = 2 ^ (Fintype.card A + 1) * 3 ^ ((groups R).card - 1) := by
      rw [same, haux, pow_succ]
      ring
    trans D.card
    · apply congrArg Finset.card
      ext f
      simp [D]
    · exact (Fintype.card_coe D).symm.trans hfinal

theorem count {E : Type} (a b : E → A) (x : E → Bool) (s t : A) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    let reach := fun i j : A => Relation.EqvGen
      (fun z w : A => ∃ e : E, x e = false ∧ z = a e ∧ w = b e) i j
    let d := ((Finset.univ : Finset A).image (fun i => Finset.univ.filter (reach i))).card
    let link := fun (f : Option A → Equiv.Perm Q) (i j : Option A) (p : Q) =>
      ∀ q : Q, q ≠ 0 → f i p ≠ f j q
    ((Finset.univ : Finset (Option A → Equiv.Perm Q)).filter (fun f =>
      link f none (some s) 0 ∧ link f none (some t) 1 ∧
      ∀ e : E, x e = false → link f (some (a e)) (some (b e)) 0)).card =
    if reach s t then 0 else 2 ^ (Fintype.card A + 1) * 3 ^ (d - 1) := by
  classical
  dsimp only
  let R (z w : A) := ∃ e : E, x e = false ∧ z = a e ∧ w = b e
  convert general_count R s t using 1
  · apply congrArg Finset.card
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, chosenLink, admissible]
    constructor
    · rintro ⟨h0,h1,hh⟩
      refine ⟨h0,h1,?_⟩
      intro i j hij
      induction hij with
      | rel z w hz =>
        obtain ⟨e, he, rfl, rfl⟩ := hz
        exact hh e he
      | refl => rfl
      | symm _ _ _ hi => exact hi.symm
      | trans _ _ _ _ _ hi hj => exact hi.trans hj
    · rintro ⟨h0,h1,hh⟩
      exact ⟨h0,h1,fun e he => hh _ _ (Relation.EqvGen.rel _ _ ⟨e,he,rfl,rfl⟩)⟩
  · have groupsEq : (groups R).card = ((Finset.univ : Finset A).image
        (fun i => Finset.univ.filter (Relation.EqvGen R i))).card := by
      apply congrArg Finset.card
      ext J
      simp [groups, group]
    by_cases h : Relation.EqvGen R s t
    · simp [h,R] at *
    · simp [R] at h groupsEq ⊢
      simp [h]
      apply congrArg (fun S : Finset (Finset A) => S.card - 1)
      ext J
      simp [groups, group]

end Classes
end PEqualNP.Outside.L_lib_3154.Count

theorem PEqualNP.Outside.L_lib_3154 : ((letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n m : Nat,
  let V := Fin n
  let E := Fin m
  let Q := ZMod 3
  let P := V × Bool
  let U := (Finset.univ : Finset V)
  let T := (Finset.univ : Finset P)
  let port := fun (j : Bool) => if j then (1 : Q) else 0
  ∀ (u v : E → V) (l h : E → Bool),
    let joined := fun (x : E → Bool) (i j : P) =>
      Relation.EqvGen (fun a b : P => ∃ e : E, x e = false ∧
        a = (u e, l e) ∧ b = (v e, h e)) i j
    let k := (T.image (fun i => T.filter (joined (fun _ => false) i))).card
    let c := (U.image (fun i => U.filter (fun j =>
      Relation.EqvGen (fun a b : V => ∃ e : E, a = u e ∧ b = v e) i j))).card
    let r := n + c - k
    let feasible := fun (x : E → Bool) => ∃ f : V → Equiv.Perm Q,
      ∀ e : E, x e = false → ∀ j : Q, j ≠ port (h e) →
        f (u e) (port (l e)) ≠ f (v e) j
    r ≤ 1 →
      let loops := U.filter (fun i => joined (fun _ => false) (i, false) (i, true))
      loops.card ≤ r ∧ (∀ x : E → Bool, feasible x ↔
        ∀ i ∈ loops, ¬ joined x (i, false) (i, true))) ∧
(letI : ∀ P : Prop, Decidable P := Classical.propDecidable
 ∀ N M : Nat,
   let A := Fin N
   let E := Fin M
   let V := Option A
   let Q := ZMod 3
   let P := V × Bool
   let T := (Finset.univ : Finset P)
   let U := (Finset.univ : Finset A)
   ∀ (s t : A) (a b : E → A), s ≠ t →
     let reach := fun (x : E → Bool) (i j : A) => Relation.EqvGen
       (fun z w : A => ∃ e : E, x e = false ∧ z = a e ∧ w = b e) i j
     (∀ i j : A, reach (fun _ => false) i j) →
     let edge := fun (z w : P) =>
       (∃ e : E, z = (some (a e), false) ∧ w = (some (b e), false)) ∨
       (z = (none, false) ∧ w = (some s, false)) ∨
       (z = (none, true) ∧ w = (some t, false))
     let k := (T.image (fun i => T.filter (fun j => Relation.EqvGen edge i j))).card
     let link := fun (f : V → Equiv.Perm Q) (i j : V) (p : Q) =>
       ∀ q : Q, q ≠ 0 → f i p ≠ f j q
     (∀ i j : V, Relation.EqvGen (fun z w : V =>
       ∃ l h : Bool, edge (z,l) (w,h)) i j) ∧ k = N + 1 ∧
     ∀ x : E → Bool,
       let d := (U.image (fun i => U.filter (reach x i))).card
       ((Finset.univ : Finset (V → Equiv.Perm Q)).filter (fun f =>
         link f none (some s) 0 ∧ link f none (some t) 1 ∧
         ∀ e : E, x e = false → link f (some (a e)) (some (b e)) 0)).card =
       if reach x s t then 0 else 2 ^ (N + 1) * 3 ^ (d - 1))) := by
  classical
  refine ⟨PEqualNP.Outside.L_lib_3154_aux.firstPart, ?_⟩
  intro N M A E V Q P T U s t a b hst reach connected edge k link
  obtain ⟨hc,hk⟩ := PEqualNP.Outside.L_lib_3154.encoding N M s t a b connected
  refine ⟨hc,hk,?_⟩
  intro x
  simpa only [A,U,reach,link,Fintype.card_fin] using
    PEqualNP.Outside.L_lib_3154.Count.count (A := Fin N) a b x s t
