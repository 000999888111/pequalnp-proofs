import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace PEqualNP.Outside.L_lib_3098_aux

def proper {V : Type} (G : SimpleGraph V) {q : Nat} (f : V → Fin q) : Prop :=
  ∀ x y, G.Adj x y → f x ≠ f y

def shatter (V : Type) (q : Nat) (H : SimpleGraph V) : Prop :=
  ∀ S : SimpleGraph V, S ≤ H → ∃ G : SimpleGraph V,
    (∃ f : V → Fin q, proper G f) ∧ ∀ x y, H.Adj x y →
      ((∃ f : V → Fin q, proper G f ∧ f x = f y) ↔ ¬ S.Adj x y)

def essential (V : Type) (q : Nat) (H : SimpleGraph V) : Prop :=
  (∃ f : V → Fin q, proper H f) ∧ ∀ x y, H.Adj x y →
    ∃ f : V → Fin q, f x = f y ∧ ∀ u v, H.Adj u v →
      ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) → f u ≠ f v

end PEqualNP.Outside.L_lib_3098_aux

namespace PEqualNP.Outside.L_lib_3098_aux

theorem shatter_iff_essential (V : Type) (q : Nat) (H : SimpleGraph V) :
    shatter V q H ↔ essential V q H := by
  classical
  unfold shatter essential
  constructor
  · intro hs
    obtain ⟨G, ⟨f, hf⟩, hquery⟩ := hs H le_rfl
    refine ⟨⟨f, ?_⟩, ?_⟩
    · intro x y hxy hEq
      exact (hquery x y hxy).mp ⟨f, hf, hEq⟩ hxy
    · intro x y hxy
      let S : SimpleGraph V :=
        { Adj := fun u v =>
            H.Adj u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))
          symm.symm := by
            intro u v h
            refine ⟨H.adj_symm h.1, ?_⟩
            rintro (⟨hv, hu⟩ | ⟨hv, hu⟩)
            · exact h.2 (Or.inr ⟨hu, hv⟩)
            · exact h.2 (Or.inl ⟨hu, hv⟩)
          loopless.irrefl := by
            intro u h
            exact H.irrefl h.1 }
      have hS : S ≤ H := by
        intro u v huv
        exact huv.1
      have hnot : ¬ S.Adj x y := by
        intro h
        exact h.2 (Or.inl ⟨rfl, rfl⟩)
      obtain ⟨G', _, hquery'⟩ := hs S hS
      obtain ⟨g, hg, hEq⟩ := (hquery' x y hxy).mpr hnot
      refine ⟨g, hEq, ?_⟩
      intro u v huv hother hEq'
      exact (hquery' u v huv).mp ⟨g, hg, hEq'⟩ ⟨huv, hother⟩
  · rintro ⟨⟨f, hf⟩, hcollapse⟩ S hS
    refine ⟨S, ⟨f, ?_⟩, ?_⟩
    · intro x y hxy
      exact hf x y (hS hxy)
    · intro x y hxy
      constructor
      · rintro ⟨g, hg, hEq⟩ hxyS
        exact hg x y hxyS hEq
      · intro hxyS
        obtain ⟨g, hEq, hg⟩ := hcollapse x y hxy
        refine ⟨g, ?_, hEq⟩
        intro u v huv
        apply hg u v (hS huv)
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hxyS huv
        · exact hxyS (S.adj_symm huv)

end PEqualNP.Outside.L_lib_3098_aux

namespace PEqualNP.Outside.L_lib_3098_aux

theorem neigh_of_essential {V : Type} {q : Nat} {H : SimpleGraph V}
    (hq : 2 ≤ q) (he : essential V q H) (x : V) :
    essential (↥(H.neighborSet x)) (q - 1) (H.induce (H.neighborSet x)) := by
  classical
  cases q with
  | zero => omega
  | succ n =>
    let N := ↥(H.neighborSet x)
    change essential N n (H.induce (H.neighborSet x))
    have restrict (f : V → Fin (n + 1)) (avoid : ∀ u : N, f u.val ≠ f x) :
        ∃ g : N → Fin n, ∀ u v, (g u = g v ↔ f u.val = f v.val) := by
      have preimages (u : N) : ∃ i : Fin n, (f x).succAbove i = f u.val :=
        Fin.exists_succAbove_eq (avoid u)
      choose g hg using preimages
      refine ⟨g, fun u v => ⟨?_, ?_⟩⟩
      · intro h
        calc
          f u.val = (f x).succAbove (g u) := (hg u).symm
          _ = (f x).succAbove (g v) := congrArg (f x).succAbove h
          _ = f v.val := hg v
      · intro h
        apply Fin.succAbove_right_injective
        exact (hg u).trans (h.trans (hg v).symm)
    unfold essential at he ⊢
    rcases he with ⟨⟨f, hf⟩, collapse⟩
    constructor
    · unfold proper at hf ⊢
      obtain ⟨g, hg⟩ := restrict f (fun u => hf u.val x (H.adj_symm u.property))
      exact ⟨g, fun u v huv h => hf u.val v.val huv ((hg u v).mp h)⟩
    · intro a b hab
      obtain ⟨f, hfab, hf⟩ := collapse a.val b.val hab
      have avoid (u : N) : f u.val ≠ f x := by
        apply hf u.val x (H.adj_symm u.property)
        rintro (⟨_, hxb⟩ | ⟨_, hxa⟩)
        · exact (H.ne_of_adj b.property) hxb
        · exact (H.ne_of_adj a.property) hxa
      obtain ⟨g, hg⟩ := restrict f avoid
      refine ⟨g, (hg a b).mpr hfab, ?_⟩
      intro u v huv hother h
      have hother' :
          ¬ ((u.val = a.val ∧ v.val = b.val) ∨ (u.val = b.val ∧ v.val = a.val)) := by
        rintro (⟨hua, hvb⟩ | ⟨hub, hva⟩)
        · exact hother (Or.inl ⟨Subtype.ext hua, Subtype.ext hvb⟩)
        · exact hother (Or.inr ⟨Subtype.ext hub, Subtype.ext hva⟩)
      exact hf u.val v.val huv hother' ((hg u v).mp h)

end PEqualNP.Outside.L_lib_3098_aux

namespace PEqualNP.Outside.L_lib_3098_aux

private theorem forest_rev_eq_of_ne (a b : Fin 2) (hne : a ≠ b) : a.rev = b := by
  fin_cases a <;> fin_cases b <;> first | exact (hne rfl).elim | decide

theorem essential_of_forest {V : Type} {H : SimpleGraph V} (h : H.IsAcyclic) :
    essential V 2 H := by
  classical
  let c := h.coloringTwo
  unfold essential
  refine ⟨⟨fun v => c v, fun _ _ huv => c.valid huv⟩, ?_⟩
  intro x y hxy
  let K := H.deleteEdges {s(x, y)}
  have hbridge : H.IsBridge s(x, y) :=
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp h) hxy
  have hxyK : ¬ K.Reachable x y := SimpleGraph.isBridge_iff.mp hbridge
  have hxxK : K.Reachable x x := SimpleGraph.Reachable.refl x
  let f (v : V) : Fin 2 := if K.Reachable x v then (c v).rev else c v
  refine ⟨f, ?_, ?_⟩
  · simpa only [f, if_pos hxxK, if_neg hxyK] using
      (forest_rev_eq_of_ne (c x) (c y) (c.valid hxy))
  · intro u v huv hother
    have huvK : K.Adj u v := by
      apply SimpleGraph.deleteEdges_adj.mpr
      refine ⟨huv, fun hm => hother ?_⟩
      exact Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm)
    have hreach : K.Reachable u v := huvK.reachable
    by_cases hu : K.Reachable x u
    · have hv : K.Reachable x v := hu.trans hreach
      simp only [f, if_pos hu, if_pos hv]
      exact fun heq => c.valid huv (Fin.rev_injective heq)
    · have hv : ¬ K.Reachable x v := fun hv => hu (hv.trans hreach.symm)
      simpa only [f, if_neg hu, if_neg hv] using (c.valid huv)

end PEqualNP.Outside.L_lib_3098_aux

namespace PEqualNP.Outside.L_lib_3098_aux

private theorem p3098_eq_iff_ne_of_ne (a b c : Fin 2) :
    a ≠ b → (a = c ↔ b ≠ c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private theorem p3098_walk_color_eq_iff {V : Type} {G : SimpleGraph V}
    {f g : V → Fin 2} (hf : proper G f) (hg : proper G g)
    {u v : V} (p : G.Walk u v) : f u = f v ↔ g u = g v := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    calc
      f a = f c ↔ f b ≠ f c := p3098_eq_iff_ne_of_ne _ _ _ (hf a b hab)
      _ ↔ g b ≠ g c := not_congr ih
      _ ↔ g a = g c := (p3098_eq_iff_ne_of_ne _ _ _ (hg a b hab)).symm

theorem forest_of_essential {V : Type} {H : SimpleGraph V} (h : essential V 2 H) :
    H.IsAcyclic := by
  obtain ⟨⟨f, hf⟩, hedge⟩ := h
  refine SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr ?_
  intro u v huv
  obtain ⟨g, hguv, hg⟩ := hedge u v huv
  refine SimpleGraph.isBridge_iff.mpr ?_
  rintro ⟨p⟩
  have hf' : proper (H.deleteEdges {s(u, v)}) f := by
    intro a b hab
    exact hf a b (SimpleGraph.deleteEdges_adj.mp hab).1
  have hg' : proper (H.deleteEdges {s(u, v)}) g := by
    intro a b hab
    obtain ⟨habH, habne⟩ := SimpleGraph.deleteEdges_adj.mp hab
    exact hg a b habH (fun he => habne (Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr he)))
  exact hf u v huv ((p3098_walk_color_eq_iff hf' hg' p).mpr hguv)

end PEqualNP.Outside.L_lib_3098_aux

open PEqualNP.Outside.L_lib_3098_aux in
theorem PEqualNP.Outside.L_lib_3098 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let proper := fun {V : Type} (G : SimpleGraph V) {q : Nat} (f : V → Fin q) =>
  ∀ x y, G.Adj x y → f x ≠ f y
let shatter := fun (V : Type) (q : Nat) (H : SimpleGraph V) =>
  ∀ S : SimpleGraph V, S ≤ H → ∃ G : SimpleGraph V,
    (∃ f : V → Fin q, proper G f) ∧ ∀ x y, H.Adj x y →
      ((∃ f : V → Fin q, proper G f ∧ f x = f y) ↔ ¬ S.Adj x y)
let essential := fun (V : Type) (q : Nat) (H : SimpleGraph V) =>
  (∃ f : V → Fin q, proper H f) ∧ ∀ x y, H.Adj x y →
    ∃ f : V → Fin q, f x = f y ∧ ∀ u v, H.Adj u v →
      ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) → f u ≠ f v
∀ (n q : Nat) (H : SimpleGraph (Fin n)), 2 ≤ q →
  (shatter (Fin n) q H ↔ essential (Fin n) q H) ∧
  (shatter (Fin n) q H → ∀ x : Fin n,
    shatter (↥(H.neighborSet x)) (q-1) (H.induce (H.neighborSet x))) ∧
  (q = 2 → (shatter (Fin n) q H ↔ H.IsAcyclic))) := by
  change ∀ (n q : Nat) (H : SimpleGraph (Fin n)), 2 ≤ q →
    (shatter (Fin n) q H ↔ essential (Fin n) q H) ∧
    (shatter (Fin n) q H → ∀ x : Fin n,
      shatter (↥(H.neighborSet x)) (q-1) (H.induce (H.neighborSet x))) ∧
    (q = 2 → (shatter (Fin n) q H ↔ H.IsAcyclic))
  intro n q H hq
  have hcore := shatter_iff_essential (Fin n) q H
  refine ⟨hcore, ?_, ?_⟩
  · intro hs x
    exact (shatter_iff_essential _ _ _).mpr (neigh_of_essential hq (hcore.mp hs) x)
  · intro hq2
    subst q
    exact hcore.trans ⟨forest_of_essential, essential_of_forest⟩
