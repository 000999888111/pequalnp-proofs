import Mathlib
import PEqualNP.Defs
import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Fin

/- Reuses the graph compiler, tree gluing, bounded-predicate CNF compiler and combinadic rank circuit from JohanKRS, L-pcx-511, merged PR 64314, Apache 2.0. -/
namespace PEqualNP.Outside.L_pcx_728.Library

section
namespace Pcx511.Channel

def Proper {V : Type*} (G : SimpleGraph V) (c : V → Fin 3) : Prop :=
  ∀ u v, G.Adj u v → c u ≠ c v

private def pairs : List (Fin 7 × Fin 7) :=
  [(0,2), (0,3), (1,2), (1,3), (2,3),
   (0,5), (0,6), (4,5), (4,6), (5,6)]

def edge (u v : Fin 7) : Prop := (u,v) ∈ pairs ∨ (v,u) ∈ pairs
instance (u v : Fin 7) : Decidable (edge u v) := inferInstanceAs (Decidable (_ ∨ _))

def gadget : SimpleGraph (Fin 7) where
  Adj := edge
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by decide +kernel⟩

instance (u v : Fin 7) : Decidable (gadget.Adj u v) := inferInstanceAs (Decidable (edge u v))
instance (c : Fin 7 → Fin 3) : Decidable (Proper gadget c) :=
  inferInstanceAs (Decidable (∀ u v, gadget.Adj u v → c u ≠ c v))

private theorem sameRemaining : ∀ a b t z : Fin 3,
    a ≠ b → t ≠ a → t ≠ b → z ≠ a → z ≠ b → t = z := by decide +kernel

theorem terminals {c : Fin 7 → Fin 3} (h : Proper gadget c) :
    c 1 = c 0 ∧ c 4 = c 0 := by
  constructor
  · exact sameRemaining _ _ _ _ (h 2 3 (by decide)) (h 1 2 (by decide)) (h 1 3 (by decide))
      (h 0 2 (by decide)) (h 0 3 (by decide))
  · exact sameRemaining _ _ _ _ (h 5 6 (by decide)) (h 4 5 (by decide)) (h 4 6 (by decide))
      (h 0 5 (by decide)) (h 0 6 (by decide))

def colored (t : Fin 3) : Fin 7 → Fin 3 := ![t, t, t+1, t+2, t, t+1, t+2]

theorem colored_proper : ∀ t : Fin 3, Proper gadget (colored t) := by decide +kernel

theorem extension (left right trit : Fin 3) :
    (∃ c : Fin 7 → Fin 3, Proper gadget c ∧ c 1 = left ∧ c 4 = right ∧ c 0 = trit) ↔
      left = trit ∧ right = trit := by
  constructor
  · rintro ⟨c,h,hl,hr,ht⟩
    obtain ⟨a,b⟩ := terminals h
    exact ⟨hl.symm.trans (a.trans ht),hr.symm.trans (b.trans ht)⟩
  · rintro ⟨hl,hr⟩
    exact ⟨colored trit,colored_proper trit,hl.symm,hr.symm,rfl⟩

def degree (v : Fin 7) : Nat := (Finset.univ.filter (fun w => edge v w)).card

theorem degrees : ∀ v : Fin 7, degree v = ![4,2,3,3,2,3,3] v := by decide +kernel

inductive Zone | separator | child | parent deriving DecidableEq

def zone : Fin 7 → Zone := ![.separator, .child, .child, .child, .parent, .parent, .parent]

def At {J : Type*} (par : J → J) (u : J) : Zone → J ⊕ J
  | .separator => .inr u
  | .child => .inl u
  | .parent => .inl (par u)

def Near {J : Type*} (par : J → J) (a b : J ⊕ J) : Prop :=
  (∃ u, a = .inl u ∧ b = .inl u) ∨ ∃ u v, (u = v ∨ u = par v) ∧
    ((a = .inl u ∧ b = .inr v) ∨ (b = .inl u ∧ a = .inr v))

private theorem edge_shape : ∀ u v : Fin 7, edge u v →
    (zone u = .child ∧ zone v = .child) ∨ (zone u = .parent ∧ zone v = .parent) ∨
    (zone u = .separator ∧ zone v = .child) ∨ (zone u = .child ∧ zone v = .separator) ∨
    (zone u = .separator ∧ zone v = .parent) ∨ (zone u = .parent ∧ zone v = .separator) :=
  by decide +kernel

theorem edges_near {J : Type*} (par : J → J) (u : J) (i j : Fin 7) (h : gadget.Adj i j) :
    Near par (At par u (zone i)) (At par u (zone j)) := by
  rcases edge_shape i j h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  · exact .inl ⟨u,rfl,rfl⟩
  · exact .inl ⟨par u,rfl,rfl⟩
  · exact .inr ⟨u,u,.inl rfl,.inr ⟨rfl,rfl⟩⟩
  · exact .inr ⟨u,u,.inl rfl,.inl ⟨rfl,rfl⟩⟩
  · exact .inr ⟨par u,u,.inr rfl,.inr ⟨rfl,rfl⟩⟩
  · exact .inr ⟨par u,u,.inr rfl,.inl ⟨rfl,rfl⟩⟩

abbrev Host (L I : Type*) := L ⊕ (I × Fin 5)

def embed {L I : Type*} (left right : I → L) (i : I) : Fin 7 → Host L I :=
  ![.inr (i,0), .inl (left i), .inr (i,1), .inr (i,2),
    .inl (right i), .inr (i,3), .inr (i,4)]

def Wired {L I : Type*} (G : SimpleGraph L) (left right : I → L) (c : Host L I → Fin 3) : Prop :=
  Proper G (fun v => c (.inl v)) ∧ ∀ i, Proper gadget (fun v => c (embed left right i v))

private def fill {L I : Type*} (b : L → Fin 3) (t : I → Fin 3) : Host L I → Fin 3 :=
  Sum.elim b (fun z => (![t z.1,t z.1+1,t z.1+2,t z.1+1,t z.1+2] : Fin 5 → Fin 3) z.2)

theorem simultaneous {L I : Type*} (G : SimpleGraph L) (left right : I → L)
    (b : L → Fin 3) (t : I → Fin 3) :
    (∃ c : Host L I → Fin 3, Wired G left right c ∧
      (∀ v, c (.inl v) = b v) ∧ ∀ i, c (.inr (i,0)) = t i) ↔
    Proper G b ∧ ∀ i, b (left i) = t i ∧ b (right i) = t i := by
  constructor
  · rintro ⟨c,⟨hG,h⟩,hb,ht⟩
    refine ⟨?_,fun i => ?_⟩
    · intro v w adj
      simpa only [hb] using hG v w adj
    · obtain ⟨hl,hr⟩ := terminals (h i)
      change c (.inl (left i)) = c (.inr (i,0)) at hl
      change c (.inl (right i)) = c (.inr (i,0)) at hr
      simpa only [hb,ht] using And.intro hl hr
  · rintro ⟨hg,ok⟩
    refine ⟨fill b t,⟨hg,fun i => ?_⟩,fun _ => rfl,fun _ => rfl⟩
    have eq : (fun v => fill b t (embed left right i v)) = colored (t i) := by
      funext v
      fin_cases v <;> first | rfl | exact (ok i).1 | exact (ok i).2
    rw [eq]
    exact colored_proper _

theorem host_card {L I : Type*} [Fintype L] [Fintype I] :
    Fintype.card (Host L I) = Fintype.card L + 5 * Fintype.card I := by
  simp [Host,Nat.mul_comm]

theorem release (x z : Bool) :
    (∃ port view : Fin 3, port ≠ view ∧ view ≠ 2 ∧ (x = false → port = 1) ∧
      view = (if z then 1 else 0)) ↔ (z = true → x = true) := by
  cases x <;> cases z <;> decide +kernel

end Pcx511.Channel
end

section
namespace Pcx511.Channel

private def tag {L I : Type*} : Host L I → Fin 6 :=
  Sum.elim (fun _ => 0) (fun p => p.2.succ)

private def point : Fin 7 → Fin 6 := ![1,0,2,3,0,4,5]

private theorem tag_embed {L I : Type*} (left right : I → L) (i : I) (a : Fin 7) :
    tag (embed left right i a) = point a := by fin_cases a <;> rfl

private theorem separated : ∀ a b : Fin 7, edge a b → point a ≠ point b := by decide +kernel

private theorem embed_adj_ne {L I : Type*} (left right : I → L) (i : I) {a b : Fin 7}
    (h : edge a b) : embed left right i a ≠ embed left right i b := by
  intro he
  exact separated a b h ((tag_embed left right i a).symm.trans
    ((congrArg tag he).trans (tag_embed left right i b)))

def joined {L I : Type*} (G : SimpleGraph L) (left right : I → L) (x y : Host L I) : Prop :=
  (∃ a b, x = .inl a ∧ y = .inl b ∧ G.Adj a b) ∨
    ∃ i a b, x = embed left right i a ∧ y = embed left right i b ∧ edge a b

def glued {L I : Type*} (G : SimpleGraph L) (left right : I → L) : SimpleGraph (Host L I) where
  Adj := joined G left right
  symm := ⟨by
    intro x y h
    rcases h with ⟨a,b,hx,hy,hab⟩ | ⟨i,a,b,hx,hy,hab⟩
    · exact .inl ⟨b,a,hy,hx,hab.symm⟩
    · exact .inr ⟨i,b,a,hy,hx,Or.symm hab⟩⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨a,b,hx,hy,hab⟩ | ⟨i,a,b,hx,hy,hab⟩
    · exact hab.ne (Sum.inl.inj (hx.symm.trans hy))
    · exact embed_adj_ne left right i hab (hx.symm.trans hy)⟩

theorem proper_glued {L I : Type*} (G : SimpleGraph L) (left right : I → L)
    (c : Host L I → Fin 3) : Proper (glued G left right) c ↔ Wired G left right c := by
  constructor
  · intro h
    exact ⟨fun a b ha => h _ _ (.inl ⟨a,b,rfl,rfl,ha⟩),
      fun i a b ha => h _ _ (.inr ⟨i,a,b,rfl,rfl,ha⟩)⟩
  · rintro ⟨h,hc⟩ x y (⟨a,b,rfl,rfl,ha⟩|⟨i,a,b,rfl,rfl,ha⟩)
    · exact h a b ha
    · exact hc i a b ha

theorem glued_extension {L I : Type*} (G : SimpleGraph L) (left right : I → L)
    (b : L → Fin 3) (t : I → Fin 3) :
    (∃ c : Host L I → Fin 3, Proper (glued G left right) c ∧
      (∀ v, c (.inl v) = b v) ∧ ∀ i, c (.inr (i,0)) = t i) ↔
    Proper G b ∧ ∀ i, b (left i) = t i ∧ b (right i) = t i := by
  simp only [proper_glued]
  exact simultaneous G left right b t

def placement {L I J : Type*} (locality : L → J) (source : I → J) (par : J → J) :
    Host L I → J ⊕ J :=
  Sum.elim (fun v => .inl (locality v))
    (fun p => (![.inr (source p.1), .inl (source p.1), .inl (source p.1),
      .inl (par (source p.1)), .inl (par (source p.1))] : Fin 5 → J ⊕ J) p.2)

private theorem placed_embed {L I J : Type*} {locality : L → J} {source : I → J} {par : J → J}
    {left right : I → L} (l : ∀ i, locality (left i) = source i)
    (r : ∀ i, locality (right i) = par (source i)) (i : I) (a : Fin 7) :
    placement locality source par (embed left right i a) = At par (source i) (zone a) := by
  fin_cases a <;> first | rfl | exact congrArg Sum.inl (l i) | exact congrArg Sum.inl (r i)

theorem glued_near {L I J : Type*} (G : SimpleGraph L) (locality : L → J)
    (source : I → J) (par : J → J) (left right : I → L)
    (same : ∀ a b, G.Adj a b → locality a = locality b)
    (l : ∀ i, locality (left i) = source i) (r : ∀ i, locality (right i) = par (source i))
    (x y : Host L I) (h : (glued G left right).Adj x y) :
    Near par (placement locality source par x) (placement locality source par y) := by
  rcases h with ⟨a,b,rfl,rfl,ha⟩|⟨i,a,b,rfl,rfl,ha⟩
  · exact .inl ⟨locality a, rfl, congrArg Sum.inl (same a b ha).symm⟩
  · rw [placed_embed l r,placed_embed l r]
    exact edges_near par (source i) a b ha

private def center {L I : Type*} (i : I) : Host L I := .inr (i,0)

private theorem center_injective {L I : Type*} : Function.Injective (center (L := L) (I := I)) := by
  intro i j h
  exact congrArg Prod.fst (Sum.inr.inj h)

private theorem at_separator {L I J : Type*} (locality : L → J) (source : I → J) (par : J → J)
    (v : Host L I) (u : J) :
    placement locality source par v = .inr u ↔ ∃ i, source i = u ∧ center i = v := by
  cases v with
  | inl a => simp [placement,center]
  | inr p =>
    rcases p with ⟨i,k⟩
    fin_cases k <;> simp [placement,center]

theorem separator_card {L I J : Type*} [Fintype L] [Fintype I] [DecidableEq L] [DecidableEq I]
    [DecidableEq J] (locality : L → J) (source : I → J) (par : J → J) (u : J) :
    (Finset.univ.filter (fun v => placement locality source par v = .inr u)).card =
      (Finset.univ.filter (fun i => source i = u)).card := by
  have eq : Finset.univ.filter (fun v => placement locality source par v = .inr u) =
      (Finset.univ.filter (fun i => source i = u)).image (center (L := L)) := by
    ext v
    simp [at_separator]
  rw [eq,Finset.card_image_of_injective _ center_injective]

private def primitive : Fin 5 → Fin 7 := ![0,2,3,5,6]

private theorem raw_eq_embed {L I : Type*} (left right : I → L) (i j : I) (k : Fin 5) (a : Fin 7) :
    (Sum.inr (i,k) : Host L I) = embed left right j a ↔ i = j ∧ a = primitive k := by
  fin_cases k <;> fin_cases a <;> simp [embed,primitive]

private theorem adj_raw {L I : Type*} (G : SimpleGraph L) (left right : I → L) (i : I) (k : Fin 5)
    (w : Host L I) : (glued G left right).Adj (.inr (i,k)) w ↔
    ∃ a, edge (primitive k) a ∧ w = embed left right i a := by
  constructor
  · rintro (⟨a,b,ha,_,_⟩ | ⟨j,a,b,he,hw,hab⟩)
    · cases ha
    · rcases (raw_eq_embed left right i j k a).mp he with ⟨rfl,rfl⟩
      exact ⟨b,hab,hw⟩
  · rintro ⟨b,h,rfl⟩
    exact .inr ⟨i,primitive k,b,(raw_eq_embed ..).mpr ⟨rfl,rfl⟩,rfl,h⟩

private theorem inj_neighbors : ∀ (k : Fin 5) (a b : Fin 7),
    edge (primitive k) a → edge (primitive k) b → point a = point b → a = b := by decide +kernel

noncomputable def degreeOf {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Nat := by
  classical exact (Finset.univ.filter (G.Adj v)).card

theorem raw_degree {L I : Type*} [Fintype L] [Fintype I] (G : SimpleGraph L)
    (left right : I → L) (i : I) (k : Fin 5) :
    degreeOf (glued G left right) (.inr (i,k)) = ![4,3,3,3,3] k := by
  classical
  let ns := Finset.univ.filter (fun a => edge (primitive k) a)
  have eq : Finset.univ.filter ((glued G left right).Adj (.inr (i,k))) = ns.image (embed left right i) := by
    ext w
    simp [ns,adj_raw,eq_comm]
  have inj : Set.InjOn (embed left right i) ns := by
    intro a ha b hb h
    apply inj_neighbors k a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    exact (tag_embed left right i a).symm.trans ((congrArg tag h).trans (tag_embed left right i b))
  rw [degreeOf,eq,Finset.card_image_of_injOn inj]
  change degree (primitive k) = _
  fin_cases k <;> decide +kernel

theorem fiber_width {J : Type*} [Fintype J] [DecidableEq J] (width : J → Nat) (u : J) :
    (Finset.univ.filter (fun i : Σ v, Fin (width v) => i.1 = u)).card = width u := by
  let ins : Fin (width u) → Σ v, Fin (width v) := fun k => ⟨u,k⟩
  have eq : Finset.univ.filter (fun i : Σ v, Fin (width v) => i.1 = u) =
      (Finset.univ : Finset (Fin (width u))).image ins := by
    ext ⟨v,k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro rfl
      exact ⟨k,rfl⟩
    · rintro ⟨s,hs⟩
      exact (congrArg Sigma.fst hs).symm
  have hinj : Function.Injective ins := by
    intro a b h
    simpa [ins] using h
  rw [eq,Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]

theorem exact_width {L J : Type*} [Fintype L] [Fintype J] [DecidableEq L] [DecidableEq J]
    (locality : L → J) (par : J → J) (width : J → Nat) (u : J) :
    (Finset.univ.filter (fun v : Host L (Σ j, Fin (width j)) =>
      placement locality Sigma.fst par v = .inr u)).card = width u := by
  rw [separator_card, fiber_width]

end Pcx511.Channel
end

section
namespace Pcx511.Splitter
open Pcx511.Channel

inductive Role | junction | tap | a | b deriving DecidableEq
open Role
instance : Fintype Role := ⟨{junction,tap,a,b}, by intro e; cases e <;> decide⟩
abbrev Host (I : Type*) := Role × I

def adj {I : Type*} (G : SimpleGraph I) (s : Equiv.Perm I) : Host I → Host I → Prop
 | (.junction,i), (.a,j) | (.junction,i), (.b,j) => i = j ∨ i = s j
 | (.a,i), (.junction,j) | (.b,i), (.junction,j) => j = i ∨ j = s i
 | (.tap,i), (.a,j) | (.tap,i), (.b,j) | (.a,i), (.tap,j) | (.b,i), (.tap,j)
 | (.a,i), (.b,j) | (.b,i), (.a,j) => i = j
 | (.tap,i), (.tap,j) => G.Adj i j
 | _, _ => False

def graph {I : Type*} (G : SimpleGraph I) (s : Equiv.Perm I) : SimpleGraph (Host I) where
  Adj := adj G s
  symm := ⟨by
    rintro ⟨ra,i⟩ ⟨rb,j⟩ h
    cases ra <;> cases rb <;> first | exact h | exact Eq.symm h | exact (show G.Adj i j from h).symm⟩
  loopless := ⟨by rintro ⟨r,i⟩ h; cases r <;> first | exact h | exact (show G.Adj i i from h).ne rfl⟩

private theorem remaining : ∀ (a b p q : Fin 3),
    a ≠ b → p ≠ a → p ≠ b → q ≠ a → q ≠ b → p = q := by decide +kernel

theorem same {I : Type*} (G : SimpleGraph I) (s : Equiv.Perm I) (c : Host I → Fin 3)
    (h : Proper (graph G s) c) (i : I) :
    c (junction,i) = c (tap,i) ∧ c (junction,s i) = c (tap,i) := by
  have ab := h (a,i) (b,i) rfl
  have ta := h (tap,i) (a,i) rfl
  have tb := h (tap,i) (b,i) rfl
  exact ⟨remaining _ _ _ _ ab (h _ (a,i) (Or.inl rfl)) (h _ (b,i) (Or.inl rfl)) ta tb,
    remaining _ _ _ _ ab (h _ (a,i) (Or.inr rfl)) (h _ (b,i) (Or.inr rfl)) ta tb⟩

private def fill {I : Type*} (d : I → Fin 3) : Host I → Fin 3
 | (.junction,i) | (.tap,i) => d i
 | (.a,i) => d i+1
 | (.b,i) => d i+2

private theorem distinct : ∀ t : Fin 3, t ≠ t+1 ∧ t ≠ t+2 ∧ t+1 ≠ t+2 := by decide +kernel

theorem extension {I : Type*} (G : SimpleGraph I) (s : Equiv.Perm I) (d : I → Fin 3) :
    (∃ c : Host I → Fin 3, Proper (graph G s) c ∧ ∀ i, c (tap,i) = d i) ↔
      Proper G d ∧ ∀ i, d (s i) = d i := by
  constructor
  · rintro ⟨c,h,ht⟩
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · simpa only [ht] using h (tap,i) (tap,j) hij
    · exact (ht _).symm.trans (((same G s c h _).1.symm).trans ((same G s c h i).2.trans (ht i)))
  · rintro ⟨hg,hs⟩
    refine ⟨fill d, ?_,fun _ => rfl⟩
    rintro ⟨r,i⟩ ⟨q,j⟩ h
    have hd := distinct (d i)
    have he := distinct (d j)
    have hi := hs i
    have hj := hs j
    cases r <;> cases q <;> simp only [graph,adj,fill] at * <;>
      first | exact hg i j h | grind

theorem host_card {I : Type*} [Fintype I] : Fintype.card (Host I) = 4 * Fintype.card I := by
  rw [Fintype.card_prod]
  rfl

private theorem bounded {V : Type*} [Fintype V] (G : SimpleGraph V) (v p q h k : V)
    (hc : ∀ w, G.Adj v w → w = p ∨ w = q ∨ w = h ∨ w = k) : degreeOf G v ≤ 4 := by
  classical
  have sub : Finset.univ.filter (G.Adj v) ⊆ {p,q,h,k} := by
    intro w hw
    simpa using hc w (Finset.mem_filter.mp hw).2
  exact (Finset.card_le_card sub).trans Finset.card_le_four

theorem degree_le_four {I : Type*} [Fintype I] (G : SimpleGraph I) (s : Equiv.Perm I)
    (hg : ∀ i, degreeOf G i ≤ 2) (v : Host I) : degreeOf (graph G s) v ≤ 4 := by
  classical
  rcases v with ⟨r,i⟩
  cases r with
  | junction =>
    apply bounded _ _ (a,i) (b,i) (a,s.symm i) (b,s.symm i)
    rintro ⟨u,j⟩ h
    have pre (he : i = s j) : j = s.symm i := by simp [he]
    cases u <;> simp [graph,adj] at h ⊢ <;> grind
  | a =>
    apply bounded _ _ (junction,i) (junction,s i) (tap,i) (b,i)
    rintro ⟨u,j⟩ h
    cases u <;> simp [graph,adj] at h ⊢ <;> grind
  | b =>
    apply bounded _ _ (junction,i) (junction,s i) (tap,i) (a,i)
    rintro ⟨u,j⟩ h
    cases u <;> simp [graph,adj] at h ⊢ <;> grind
  | tap =>
    let neighbors := Finset.univ.filter (G.Adj i)
    let oldTaps := neighbors.image (fun j => (tap,j))
    have sub : Finset.univ.filter ((graph G s).Adj (tap,i)) ⊆ oldTaps ∪ {(a,i),(b,i)} := by
      rintro ⟨u,j⟩ hw
      have ha := (Finset.mem_filter.mp hw).2
      cases u with
      | junction => exact False.elim ha
      | tap =>
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩
      | a => apply Finset.mem_union_right; simp [show i = j from ha]
      | b => apply Finset.mem_union_right; simp [show i = j from ha]
    have hOld : oldTaps.card ≤ 2 := Finset.card_image_le.trans (hg i)
    have hPair : ({(a,i),(b,i)} : Finset (Host I)).card ≤ 2 := Finset.card_le_two
    exact ((Finset.card_le_card sub).trans (Finset.card_union_le _ _)).trans (Nat.add_le_add hOld hPair)

end Pcx511.Splitter
end

section
namespace Pcx511.Compiler
open Equiv

variable {I S : Type} [Fintype I]
noncomputable section
open Classical in
private def cycle (A : Type) [Fintype A] : Equiv.Perm A :=
  (Finset.exists_cycleOn (Finset.univ : Finset A)).choose

private theorem constant_on_cycle {A : Type} [Fintype A] (d : A → Fin 3)
    (h : ∀ a, d (cycle A a) = d a) (a b : A) : d a = d b := by
  classical
  have hc := (Finset.exists_cycleOn (Finset.univ : Finset A)).choose_spec.1
  obtain ⟨k,_,hk⟩ := hc.exists_pow_eq (Finset.mem_univ a) (Finset.mem_univ b)
  have ih (j : ℕ) : d ((cycle A ^ j) a) = d a := by
    induction j with
    | zero => rfl
    | succ j ih => simpa [pow_succ', Equiv.Perm.mul_apply, h] using ih
  exact (ih k).symm.trans (congrArg d hk)

open Classical in
def rotate (name : I → S) : Equiv.Perm I :=
  let e := Equiv.sigmaFiberEquiv name
  (e.symm.trans (Equiv.sigmaCongrRight fun s => cycle {i : I // name i = s})).trans e

theorem rotate_name (name : I → S) (i : I) : name (rotate name i) = name i := by
  classical
  exact (cycle {a : I // name a = name i} ⟨i,rfl⟩).property

theorem descends (name : I → S) (base : S → I) (hb : ∀ s, name (base s) = s)
    (d : I → Fin 3) (h : ∀ i, d (rotate name i) = d i) (i : I) : d i = d (base (name i)) := by
  classical
  let A := {j : I // name j = name i}
  apply constant_on_cycle (A := A) (fun j => d j.val) _ ⟨i,rfl⟩ ⟨base (name i),hb _⟩
  have aux (s : S) (j : I) (hj : name j = s) :
      d (cycle {k : I // name k = s} ⟨j,hj⟩).val = d j := by
    subst s
    exact h j
  exact fun j => aux _ _ j.property
end
end Pcx511.Compiler
end

section
namespace Pcx511.Leaves
open Pcx511.Channel

abbrev Host (L E : Type*) := L ⊕ (E × Bool)
def adjacent {L E : Type*} (G : SimpleGraph L) (v : E → L) : Host L E → Host L E → Prop
  | .inl a, .inl b => G.Adj a b
  | .inl a, .inr eb => a = v eb.1
  | .inr ea, .inl b => b = v ea.1
  | .inr _, .inr _ => False

def graph {L E : Type*} (G : SimpleGraph L) (v : E → L) : SimpleGraph (Host L E) where
  Adj := adjacent G v
  symm := ⟨by rintro (x|x) (y|y) h <;> first | exact (show G.Adj x y from h).symm | exact h⟩
  loopless := ⟨by rintro (x|x) h <;> first | exact (show G.Adj x x from h).ne rfl | exact h⟩

def port {L E : Type*} : E ↪ Host L E where
  toFun e := .inr (e,false)
  inj' _ _ h := congrArg Prod.fst (Sum.inr.inj h)

def view {L E : Type*} (v : E ↪ L) : E ↪ Host L E := v.trans Function.Embedding.inl

def fixed {L E : Type*} (f : L → Option (Fin 3)) : Host L E → Option (Fin 3)
  | .inl a => f a
  | .inr (_,b) => if b then some 2 else none

def pins {V : Type*} (f : V → Option (Fin 3)) (c : V → Fin 3) :=
  ∀ v a, f v = some a → c v = a

theorem separate {L E : Type*} (v : E ↪ L) (e d : E) : port e ≠ view v d := by
  simp [port,view]

@[simp] theorem port_free {L E : Type*} (f : L → Option (Fin 3)) (e : E) :
    fixed f (port e) = none := rfl

private def oneColor (b : Bool) : Fin 3 := if b then 1 else 0
private theorem admissible (x z : Bool) (h : z = true → x = true) :
    oneColor z ≠ (if x then (2 : Fin 3) else 1) := by
  cases x <;> cases z <;> simp_all [oneColor]

private theorem gated (x z : Bool) (q : Fin 3) (h : oneColor z ≠ q)
    (hp : x = false → q = 1) : z = true → x = true := by
  cases x <;> cases z <;> simp_all [oneColor]

theorem extension {L E : Type*} (G : SimpleGraph L) (v : E ↪ L) (f : L → Option (Fin 3))
    (x z : E → Bool) (b : L → Fin 3) :
    (∃ c : Host L E → Fin 3, Proper (graph G v) c ∧ pins (fixed f) c ∧
      (∀ a, c (.inl a) = b a) ∧ (∀ e, x e = false → c (port e) = 1) ∧
      ∀ e, c (view v e) = (if z e then 1 else 0)) ↔
    Proper G b ∧ pins f b ∧ (∀ e, b (v e) = (if z e then 1 else 0)) ∧
      ∀ e, z e = true → x e = true := by
  constructor
  · rintro ⟨c,hg,fp,hb,hx,hz⟩
    refine ⟨fun a d h => ?_, fun a d h => ?_, fun e => ?_, fun e => ?_⟩
    · simpa only [hb] using hg (.inl a) (.inl d) h
    · simpa only [hb] using fp (.inl a) d h
    · exact (hb (v e)).symm.trans (hz e)
    · apply gated (x e) (z e) (c (port e)) _ (hx e)
      rw [← show c (view v e) = oneColor (z e) from hz e]
      exact hg (view v e) (port e) rfl
  · rintro ⟨bg,bf,bz,zx⟩
    let c : Host L E → Fin 3 := Sum.elim b (fun p => if p.2 || x p.1 then 2 else 1)
    have neq (e : E) (d : Bool) : b (v e) ≠ c (.inr (e,d)) := by
      rw [bz e]
      cases d
      · exact admissible _ _ (zx e)
      · cases z e <;> change ( _ : Fin 3) ≠ 2 <;> decide
    refine ⟨c, ?_, ?_, fun _ => rfl, ?_, bz⟩
    · rintro (a|⟨e,d⟩) (y|⟨k,t⟩) h
      · exact bg _ _ h
      · change a = v k at h
        exact h.symm ▸ neq k t
      · change y = v e at h
        exact h.symm ▸ (neq e d).symm
      · exact False.elim h
    · rintro (a|⟨e,d⟩) t h
      · exact bf _ _ h
      · cases d <;> simp_all [fixed,c]
    · intro e he
      change (if false || x e then (2 : Fin 3) else 1) = 1
      rw [he]
      rfl

theorem boolean_view {L E : Type*} (G : SimpleGraph L) (v : E ↪ L) (f : L → Option (Fin 3))
    (c : Host L E → Fin 3) (h : Proper (graph G v) c) (p : pins (fixed f) c) (e : E) :
    c (view v e) ≠ 2 := by
  have he := h (view v e) (.inr (e,true)) rfl
  rw [p (.inr (e,true)) 2 rfl] at he
  exact he

theorem leaf_degree {L E : Type*} [Fintype L] [Fintype E] (G : SimpleGraph L) (v : E → L)
    (e : E) (d : Bool) : degreeOf (graph G v) (.inr (e,d)) = 1 := by
  classical
  have eq : Finset.univ.filter ((graph G v).Adj (.inr (e,d))) = {Sum.inl (v e)} := by
    ext w
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    cases w <;> simp [graph,adjacent]
  rw [degreeOf,eq,Finset.card_singleton]

def place {L E J : Type*} (old : L → J ⊕ J) (v : E → L) : Host L E → J ⊕ J :=
  Sum.elim old (fun p => old (v p.1))

theorem local_edges {L E J : Type*} (G : SimpleGraph L) (v : E → L)
    (par : J → J) (old : L → J ⊕ J) (bag : E → J) (hv : ∀ e, old (v e) = .inl (bag e))
    (hg : ∀ a b, G.Adj a b → Near par (old a) (old b)) (a b : Host L E) :
    (graph G v).Adj a b → Near par (place old v a) (place old v b) := by
  rintro h
  cases a with
  | inl a =>
    cases b with
    | inl b => exact hg _ _ h
    | inr eb =>
      change a = v eb.1 at h
      exact .inl ⟨bag eb.1, h.symm ▸ hv _, hv _⟩
  | inr ea =>
    cases b with
    | inl b =>
      change b = v ea.1 at h
      exact .inl ⟨bag ea.1, hv _, h.symm ▸ hv _⟩
    | inr eb => exact False.elim h

theorem host_card {L E : Type*} [Fintype L] [Fintype E] :
    Fintype.card (Host L E) = Fintype.card L + 2 * Fintype.card E := by simp [Host,Nat.mul_comm]

theorem old_degree {L E : Type*} [Fintype L] [Fintype E] (G : SimpleGraph L) (v : E ↪ L) (w : L) :
    degreeOf (graph G v) (.inl w) = degreeOf G w +
      (by classical exact if w ∈ Set.range v then 2 else 0) := by
  classical
  let extra := Finset.univ.filter (fun p : E × Bool => w = v p.1)
  have eq : Finset.univ.filter ((graph G v).Adj (.inl w)) =
      (Finset.univ.filter (G.Adj w)).disjSum extra := by
    ext z
    cases z <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.inl_mem_disjSum,Finset.inr_mem_disjSum,extra] <;> rfl
  rw [degreeOf,eq,Finset.card_disjSum]
  congr 1
  by_cases hr : w ∈ Set.range v
  · obtain ⟨e,rfl⟩ := hr
    rw [ite_eq_left (Set.mem_range_self e)]
    have h : extra = (Finset.univ : Finset Bool).image (fun t => (e,t)) := by
      ext ⟨k,t⟩
      cases t <;> simp [extra, v.injective.eq_iff,eq_comm]
    rw [h,Finset.card_image_of_injective _ (fun i j h => congrArg Prod.snd h), Finset.card_univ]
    rfl
  · rw [ite_eq_right hr]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact hr ⟨p.1, (Finset.mem_filter.mp hp).2.symm⟩

end Pcx511.Leaves
end

section
namespace Pcx511.Compiler
open Pcx511.Channel Pcx511.Splitter.Role
noncomputable section
variable {S E V : Type}
abbrev Occ (S E V : Type) := S ⊕ ((E × Bool) ⊕ V)
def label (ends : E → Bool → S) (read : V → S) : Occ S E V → S :=
  Sum.elim id (Sum.elim (fun p => ends p.1 p.2) read)
def adjacent : Occ S E V → Occ S E V → Prop
  | .inr (.inl (e,i)), .inr (.inl (f,j)) => e = f ∧ i ≠ j
  | _,_ => False
def pairs (S E V : Type) : SimpleGraph (Occ S E V) where
  Adj := adjacent
  symm := ⟨by rintro (_|⟨e,i⟩|_) (_|⟨f,j⟩|_) h <;> first | exact False.elim h | exact ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨by rintro (_|⟨e,i⟩|_) h <;> first | exact False.elim h | exact h.2 rfl⟩

variable [Fintype S] [Fintype E] [Fintype V]
abbrev Core (S E V : Type) := Splitter.Host (Occ S E V)
def net (ends : E → Bool → S) (read : V → S) : SimpleGraph (Core S E V) :=
  Splitter.graph (pairs S E V) (rotate (label ends read))
def tapView (S E V : Type) : V ↪ Core S E V where
  toFun v := (tap,.inr (.inr v))
  inj' _ _ h := Sum.inr.inj (Sum.inr.inj (congrArg Prod.snd h))

theorem core_extension (ends : E → Bool → S) (read : V → S) (vcol : V → Fin 3) :
    (∃ c, Proper (net ends read) c ∧ ∀ v, c (tapView S E V v) = vcol v) ↔
      ∃ d : S → Fin 3, (∀ e, d (ends e false) ≠ d (ends e true)) ∧ ∀ v, d (read v) = vcol v := by
  classical
  let name := label ends read
  let G := pairs S E V
  constructor
  · rintro ⟨c,hc,hv⟩
    let d (i : Occ S E V) := c (tap,i)
    obtain ⟨hd,hs⟩ := (Splitter.extension G (rotate name) d).mp ⟨c,hc,fun _ => rfl⟩
    have descend := descends name Sum.inl (fun _ => rfl) d hs
    refine ⟨fun s => d (.inl s),fun e => ?_,fun v => ?_⟩
    · have q := hd (.inr (.inl (e,false))) (.inr (.inl (e,true))) ⟨rfl,by decide⟩
      rw [descend (.inr (.inl (e,false))),descend (.inr (.inl (e,true)))] at q
      exact q
    · exact (descend (.inr (.inr v))).symm.trans (hv v)
  · rintro ⟨d,hd,hv⟩
    obtain ⟨c,hc,ht⟩ := (Splitter.extension G (rotate name) (d ∘ name)).mpr (by
      refine ⟨?_,fun i => congrArg d (rotate_name name i)⟩
      rintro (_|⟨e,i⟩|_) (_|⟨f,j⟩|_) h <;> try exact False.elim h
      obtain ⟨rfl,hij⟩ := (show e = f ∧ i ≠ j from h)
      cases i <;> cases j <;> first | exact False.elim (hij rfl) | exact hd _ | exact (hd _).symm)
    exact ⟨c,hc,fun v => (ht (.inr (.inr v))).trans (hv v)⟩

theorem pair_degree (i : Occ S E V) : degreeOf (pairs S E V) i ≤ 2 := by
  classical
  let mate : Occ S E V → Occ S E V
    | .inr (.inl (e,bit)) => .inr (.inl (e,!bit))
    | i => i
  have sub : Finset.univ.filter ((pairs S E V).Adj i) ⊆ {mate i} := by
    intro j hj
    obtain h := (Finset.mem_filter.mp hj).2
    rcases i with _|⟨e,b⟩|_ <;> rcases j with _|⟨f,t⟩|_ <;> try exact False.elim h
    obtain ⟨rfl,hbt⟩ := (show e = f ∧ b ≠ t from h)
    cases b <;> cases t <;> first | exact False.elim (hbt rfl) | exact Finset.mem_singleton_self _
  exact (Finset.card_le_card sub).trans (by simp)
theorem net_degree (ends : E → Bool → S) (read : V → S) (w : Core S E V) :
    degreeOf (net ends read) w ≤ 4 :=
  Splitter.degree_le_four _ _ pair_degree _
theorem tap_degree (ends : E → Bool → S) (read : V → S) (v : V) :
    degreeOf (net ends read) (tapView S E V v) ≤ 2 := by
  classical
  let i : Occ S E V := .inr (.inr v)
  have sub : Finset.univ.filter ((net ends read).Adj (tap,i)) ⊆ {(a,i),(b,i)} := by
    rintro ⟨r,j⟩ hj
    obtain h := (Finset.mem_filter.mp hj).2
    cases r with
    | junction => exact False.elim h
    | tap => cases j with
      | inl j => exact False.elim h
      | inr j => cases j <;> exact False.elim h
    | a => simp [show i = j from h]
    | b => simp [show i = j from h]
  exact (Finset.card_le_card sub).trans Finset.card_le_two
end
end Pcx511.Compiler
end

section
namespace Pcx511.Compiler
open Pcx511.Channel
noncomputable section
variable {S E V P : Type}
abbrev Total (S E V P : Type) := Leaves.Host (Core S E (V ⊕ P)) (V ⊕ P)
abbrev midpoint (S E V P : Type) := tapView S E (V ⊕ P)
variable [Fintype S] [Fintype E] [Fintype V] [Fintype P]
def outputGraph (ends : E → Bool → S) (read : V → S) (pin : P → S) : SimpleGraph (Total S E V P) :=
  Leaves.graph (net ends (Sum.elim read pin)) (midpoint S E V P)
def outputPort (S E V P : Type) : V ↪ Total S E V P :=
  Function.Embedding.inl.trans Leaves.port
def outputView (S E V P : Type) : V ↪ Total S E V P :=
  Function.Embedding.inl.trans (Leaves.view (midpoint S E V P))
def fixed (tint : P → Fin 3) : Total S E V P → Option (Fin 3)
  | .inr (.inl _,true) => some 2
  | .inr (.inr p,true) => some (tint p)
  | _ => none
def col (b : Bool) : Fin 3 := if b then 1 else 0
abbrev Realizes (ends : E → Bool → S) (read : V → S) (pin : P → S) (tint : P → Fin 3)
    (x z : V → Bool) :=
  ∃ c, Proper (outputGraph ends read pin) c ∧ Leaves.pins (fixed tint) c ∧
    (∀ v, x v = false → c (outputPort S E V P v) = 1) ∧
    ∀ v, c (outputView S E V P v) = col (z v)

theorem realizes_iff (ends : E → Bool → S) (read : V → S) (pin : P → S) (tint : P → Fin 3)
    (x z : V → Bool) : Realizes ends read pin tint x z ↔
    (∀ v, z v = true → x v = true) ∧ ∃ d : S → Fin 3, (∀ e, d (ends e false) ≠ d (ends e true)) ∧
    (∀ p, d (pin p) ≠ tint p) ∧ ∀ v, d (read v) = col (z v) := by
  classical
  let all := Sum.elim read pin
  let tap := midpoint S E V P
  constructor
  · rintro ⟨c,hc,hp,hx,hz⟩
    have ok : Proper (net ends all) (fun w => c (.inl w)) := fun _ _ h => hc _ _ h
    obtain ⟨d,hd,ht⟩ := (core_extension ends all (fun v => c (.inl (tap v)))).mp
      ⟨_,ok,fun _ => rfl⟩
    refine ⟨fun v vz => ?_, d,hd,fun p => ?_,fun v => (ht (.inl v)).trans (hz v)⟩
    · cases hv : x v with
      | true => rfl
      | false =>
        have ne := hc (outputView S E V P v) (outputPort S E V P v) rfl
        simp only [hz v,vz,col,↓reduceIte,hx v hv] at ne
        exact False.elim (ne rfl)
    · have he := hc (.inl (tap (.inr p))) (.inr (.inr p,true)) rfl
      rw [hp (.inr (.inr p,true)) (tint p) rfl] at he
      exact fun h => he ((ht (.inr p)).symm.trans h)
  · rintro ⟨hzx,d,hd,hp,hv⟩
    obtain ⟨b,hb,ht⟩ := (core_extension ends all (fun v => d (all v))).mpr ⟨d,hd,fun _ => rfl⟩
    let leaf : (V ⊕ P) × Bool → Fin 3
      | (.inl v,f) => if f || x v then 2 else 1
      | (.inr p,_) => tint p
    let c : Total S E V P → Fin 3 := Sum.elim b leaf
    have sep (v : V ⊕ P) (f : Bool) : b (tap v) ≠ leaf (v,f) := by
      rw [ht v]
      cases v with
      | inr p => exact hp p
      | inl v =>
        change d (read v) ≠ _
        rw [hv v]
        have hz := hzx v
        cases f <;> cases hx : x v <;> cases he : z v <;> simp_all [col,leaf]
    refine ⟨c,?_,?_,?_,fun v => (ht (.inl v)).trans (hv v)⟩
    · rintro (a|⟨v,f⟩) (w|⟨j,k⟩) h
      · exact hb _ _ h
      · exact (show a = tap j from h).symm ▸ sep j k
      · exact (show w = tap v from h).symm ▸ (sep v f).symm
      · exact False.elim h
    · rintro (w|⟨v,f⟩) t h
      · exact False.elim (by simpa [fixed] using h)
      · cases v <;> cases f <;> simp_all [fixed,c,leaf]
    · intro v h
      change (if false || x v then (2 : Fin 3) else 1) = 1
      rw [h]
      rfl

theorem host_degree (ends : E → Bool → S) (read : V → S) (pin : P → S) (v : Total S E V P) :
    degreeOf (outputGraph ends read pin) v ≤ 4 := by
  classical
  rcases v with w|⟨j,f⟩
  · rw [outputGraph,Leaves.old_degree]
    split_ifs with h
    · obtain ⟨k,rfl⟩ := h
      have h := tap_degree ends (Sum.elim read pin) k
      exact Nat.add_le_add_right h 2
    · simpa using net_degree ends (Sum.elim read pin) w
  · rw [outputGraph,Leaves.leaf_degree]
    decide
theorem host_size :
    Fintype.card (Total S E V P) = 4*Fintype.card S + 8*Fintype.card E +
      6*Fintype.card V + 6*Fintype.card P := by
  rw [Leaves.host_card,Splitter.host_card]
  simp [Occ,Fintype.card_sum,Fintype.card_prod]
  omega
theorem fixed_leaf (ends : E → Bool → S) (read : V → S) (pin : P → S) (tint : P → Fin 3)
    (nt : ∀ p, tint p ≠ 0) (v : Total S E V P) (a : Fin 3) (h : fixed tint v = some a) :
    degreeOf (outputGraph ends read pin) v = 1 ∧ a ≠ 0 := by
  rcases v with w|⟨v,f⟩
  · contradiction
  · refine ⟨Leaves.leaf_degree _ _ _ _,?_⟩
    cases v with
    | inl _ =>
      cases f <;> simp [fixed] at h
      all_goals subst a
      all_goals first | decide | exact nt _
    | inr p =>
      cases f <;> simp [fixed] at h
      all_goals subst a
      all_goals first | decide | exact nt _
theorem view_boolean (ends : E → Bool → S) (read : V → S) (pin : P → S) (tint : P → Fin 3)
    (c : Total S E V P → Fin 3) (hc : Proper (outputGraph ends read pin) c)
    (hp : Leaves.pins (fixed tint) c) (v : V) : c (outputView S E V P v) ≠ 2 := by
  have h := hc (outputView S E V P v) (.inr (.inl v,true)) rfl
  rw [hp (.inr (.inl v,true)) 2 rfl] at h
  exact h
theorem port_degree (ends : E → Bool → S) (read : V → S) (pin : P → S) (v : V) :
    degreeOf (outputGraph ends read pin) (outputPort S E V P v) = 1 :=
  Leaves.leaf_degree _ _ _ _
theorem disjoint (v w : V) : outputPort S E V P v ≠ outputView S E V P w := fun h => Sum.inr_ne_inl h
theorem port_free (tint : P → Fin 3) (v : V) : @fixed S E V P tint (outputPort S E V P v) = none := rfl
end
end Pcx511.Compiler
end

section
namespace Pcx511.Compiler
open Pcx511.Channel Pcx511.Splitter.Role
noncomputable section
variable {S E V P : Type}
def signalTap (S E V : Type) : S ↪ Core S E V where
  toFun s := (tap,.inl s)
  inj' _ _ h := Sum.inl.inj (congrArg Prod.snd h)
def terminal (S E V P : Type) : S ↪ Total S E V P :=
  (signalTap S E (V ⊕ P)).trans Function.Embedding.inl

variable [Fintype S] [Fintype E] [Fintype V] [Fintype P]

theorem tracks (ends : E → Bool → S) (read : V → S) (c : Core S E V → Fin 3)
    (h : Proper (net ends read) c) (i : Occ S E V) :
    c (tap,i) = c (signalTap S E V (label ends read i)) := by
  let name := label ends read
  let d (j : Occ S E V) := c (tap,j)
  have h' := (Splitter.extension (pairs S E V) (rotate name) d).mp ⟨c,h,fun _ => rfl⟩
  exact descends name Sum.inl (fun _ => rfl) d h'.2 i

theorem track_extension (ends : E → Bool → S) (read : V → S) (d : S → Fin 3) :
    (∃ c, Proper (net ends read) c ∧ (∀ s, c (signalTap S E V s) = d s) ∧
      ∀ v, c (tapView S E V v) = d (read v)) ↔ ∀ e, d (ends e false) ≠ d (ends e true) := by
  let name := label ends read
  constructor
  · rintro ⟨c,h,ht,_⟩ e
    have he := h (tap,.inr (.inl (e,false))) (tap,.inr (.inl (e,true)))
      (show (pairs S E V).Adj (.inr (.inl (e,false))) (.inr (.inl (e,true))) from ⟨rfl,by decide⟩)
    rw [tracks ends read c h (.inr (.inl (e,false))),tracks ends read c h (.inr (.inl (e,true))),ht,ht] at he
    exact he
  · intro h
    obtain ⟨c,hc,ht⟩ := (Splitter.extension (pairs S E V) (rotate name) (d ∘ name)).mpr (by
      refine ⟨?_,fun i => congrArg d (rotate_name name i)⟩
      rintro (_|⟨e,i⟩|_) (_|⟨f,j⟩|_) ha <;> try exact False.elim ha
      obtain ⟨rfl,hij⟩ := (show e = f ∧ i ≠ j from ha)
      cases i <;> cases j <;> first | exact False.elim (hij rfl) | exact h _ | exact (h _).symm)
    exact ⟨c,hc,fun s => ht (.inl s),fun v => ht (.inr (.inr v))⟩

theorem signal_degree (ends : E → Bool → S) (read : V → S) (s : S) :
    degreeOf (net ends read) (signalTap S E V s) = 2 := by
  classical
  let i : Occ S E V := .inl s
  have eq : Finset.univ.filter ((net ends read).Adj (tap,i)) = {(a,i),(b,i)} := by
    ext ⟨r,j⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    cases r <;> cases j with
      | inl _ => simp [net,Splitter.graph,Splitter.adj,pairs,adjacent,i,eq_comm]
      | inr _ => simp [net,Splitter.graph,Splitter.adj,pairs,adjacent,i,eq_comm]
  change (Finset.univ.filter ((net ends read).Adj (tap,i))).card = 2
  rw [eq,Finset.card_pair]
  simp
theorem terminal_degree (ends : E → Bool → S) (read : V → S) (pin : P → S) (s : S) :
    degreeOf (outputGraph ends read pin) (terminal S E V P s) = 2 := by
  classical
  change degreeOf (outputGraph ends read pin) (Sum.inl (signalTap S E (V ⊕ P) s)) = 2
  have absent : signalTap S E (V ⊕ P) s ∉ Set.range (midpoint S E V P) := by
    rintro ⟨j,h⟩
    exact Sum.inr_ne_inl (congrArg Prod.snd h)
  rw [outputGraph,Leaves.old_degree,signal_degree,ite_eq_right absent]

end
end Pcx511.Compiler
end

section
namespace Pcx511.Channel
variable {L I : Type}
def side (left right : I → L) (p : I × Bool) : L := if p.2 then right p.1 else left p.1
private def portZone (lr : Bool) : Fin 7 := if lr then 4 else 1
private def localInner (lr ab : Bool) : Fin 5 := if lr then (if ab then 4 else 3) else (if ab then 2 else 1)
private def slot (lr ab : Bool) : Fin 7 := if lr then (if ab then 6 else 5) else (if ab then 3 else 2)
private theorem which (left right : I → L) (i : I) (v : L) (a : Fin 7) :
    Sum.inl v = embed left right i a ↔ ∃ lr : Bool, a = portZone lr ∧ v = side left right (i,lr) := by
  fin_cases a <;> simp [embed,portZone,side,Bool.exists_bool]
private theorem neighbor : ∀ (lr : Bool) (a : Fin 7), edge (portZone lr) a ↔ ∃ ab : Bool, a = slot lr ab := by
  decide +kernel
private theorem embed_inner (left right : I → L) (i : I) (lr ab : Bool) :
    embed left right i (slot lr ab) = .inr (i,localInner lr ab) := by
  cases lr <;> cases ab <;> rfl
private theorem adj_local (G : SimpleGraph L) (left right : I → L) (v : L) (w : Host L I) :
    (glued G left right).Adj (.inl v) w ↔ (∃ x, w = .inl x ∧ G.Adj v x) ∨
      ∃ p : I × Bool, v = side left right p ∧ ∃ ab, w = .inr (p.1, localInner p.2 ab) := by
  constructor
  · rintro (⟨x,y,hv,hw,h⟩|⟨i,a,b,hv,hw,h⟩)
    · cases hv
      exact .inl ⟨y,hw,h⟩
    · obtain ⟨lr,rfl,hs⟩ := (which ..).mp hv
      obtain ⟨ab,rfl⟩ := (neighbor ..).mp h
      exact .inr ⟨(i,lr),hs,ab,hw.trans (embed_inner ..)⟩
  · rintro (⟨x,rfl,h⟩|⟨⟨i,lr⟩,hv,ab,rfl⟩)
    · exact .inl ⟨_,_,rfl,rfl,h⟩
    · exact .inr ⟨i,portZone lr,slot lr ab,(which ..).mpr ⟨lr,rfl,hv⟩,(embed_inner ..).symm,
        (neighbor ..).mpr ⟨ab,rfl⟩⟩

private def locate (p : (I × Bool) × Bool) : I × Fin 5 := (p.1.1,localInner p.1.2 p.2)
private theorem inner_injective : ∀ a b c d : Bool, localInner a b = localInner c d → a = c ∧ b = d := by
  decide +kernel
private theorem locate_injective : Function.Injective (@locate I) := by
  rintro ⟨⟨i,lr⟩,ab⟩ ⟨⟨j,l'⟩,a'⟩ h
  obtain rfl := (show i = j from congrArg Prod.fst h)
  obtain ⟨rfl,rfl⟩ := inner_injective _ _ _ _ (congrArg Prod.snd h)
  rfl

open Classical in
theorem old_degree [Fintype L] [Fintype I] (G : SimpleGraph L) (left right : I → L) (v : L) :
    degreeOf (glued G left right) (.inl v) = degreeOf G v +
      2 * (Finset.univ.filter (fun p : I × Bool => v = side left right p)).card := by
  let hits := Finset.univ.filter (fun p : I × Bool => v = side left right p)
  let ns := Finset.univ.filter (G.Adj v)
  let raw := (hits ×ˢ (Finset.univ : Finset Bool)).image locate
  have eq : Finset.univ.filter ((glued G left right).Adj (.inl v)) = ns.disjSum raw := by
    ext w
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,adj_local]
    cases w with
    | inl v' =>
      simp [ns]
    | inr w =>
      simp only [Finset.inr_mem_disjSum,Sum.inr_ne_inl,false_and,exists_false,false_or,Sum.inr.injEq]
      constructor
      · rintro ⟨p,hv,ab,h⟩
        exact Finset.mem_image.mpr ⟨(p,ab),Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,Finset.mem_univ _⟩,h.symm⟩
      · rintro hw
        obtain ⟨⟨p,ab⟩,hh,h⟩ := Finset.mem_image.mp hw
        exact ⟨p,(Finset.mem_filter.mp (Finset.mem_product.mp hh).1).2,ab,h.symm⟩
  change (Finset.univ.filter _).card = ns.card + 2 * hits.card
  rw [eq,Finset.card_disjSum,show raw.card = hits.card * 2 by
    rw [show raw = _ from rfl,Finset.card_image_of_injective _ locate_injective,Finset.card_product]
    rfl,Nat.mul_comm]

open Classical in
theorem old_degree_unique [Fintype L] [Fintype I] (G : SimpleGraph L) (left right : I → L)
    (good : Function.Injective (side left right)) (v : L) :
    degreeOf (glued G left right) (.inl v) = degreeOf G v +
      (if v ∈ Set.range (side left right) then 2 else 0) := by
  rw [old_degree]
  by_cases h : v ∈ Set.range (side left right)
  · obtain ⟨k,rfl⟩ := h
    have single : (Finset.univ.filter (fun p : I × Bool => side left right k = side left right p)) = {k} := by
      ext x
      simp [good.eq_iff,eq_comm]
    rw [single, Finset.card_singleton, ite_eq_left (Set.mem_range_self k)]
  · have none : ∀ i, v ≠ side left right i := fun i e => h ⟨i,e.symm⟩
    simp [h,none]
end Pcx511.Channel
end

section
namespace Pcx511.Compiler
open Pcx511.Channel
noncomputable section
variable {S E V P : Type} [Fintype S] [Fintype E] [Fintype V] [Fintype P]
theorem traced_iff (ends : E → Bool → S) (read : V → S) (pin : P → S) (tint : P → Fin 3)
    (x z : V → Bool) (d : S → Fin 3) :
    (∃ c, Proper (outputGraph ends read pin) c ∧ Leaves.pins (fixed tint) c ∧
      (∀ v, x v = false → c (outputPort S E V P v) = 1) ∧
      (∀ v, c (outputView S E V P v) = col (z v)) ∧ ∀ s, c (terminal S E V P s) = d s) ↔
    (∀ v, z v = true → x v = true) ∧ (∀ e, d (ends e false) ≠ d (ends e true)) ∧
    (∀ p, d (pin p) ≠ tint p) ∧ ∀ v, d (read v) = col (z v) := by
  classical
  let all := Sum.elim read pin
  let tap := midpoint S E V P
  constructor
  · rintro ⟨c,hc,hp,hx,hz,ht⟩
    let b (w) := c (Sum.inl w)
    have hb : Proper (net ends all) b := fun _ _ h => hc _ _ h
    have hv (v : V ⊕ P) : b (tap v) = d (all v) :=
      (tracks ends all b hb (.inr (.inr v))).trans (ht (all v))
    have hd := (track_extension ends all d).mp ⟨b,hb,ht,hv⟩
    have hzx := ((realizes_iff ends read pin tint x z).mp ⟨c,hc,hp,hx,hz⟩).1
    refine ⟨hzx,hd,fun p => ?_,fun v => (hv (.inl v)).symm.trans (hz v)⟩
    have h := hc (.inl (tap (.inr p))) (.inr (.inr p,true)) rfl
    rw [hp (.inr (.inr p,true)) (tint p) rfl] at h
    exact fun he => h ((hv (.inr p)).trans he)
  · rintro ⟨hzx,hd,hp,hv⟩
    obtain ⟨b,hb,hs,ht⟩ := (track_extension ends all d).mpr hd
    let leaf : (V ⊕ P) × Bool → Fin 3
      | (.inl v,f) => if f || x v then 2 else 1
      | (.inr p,_) => tint p
    let c : Total S E V P → Fin 3 := Sum.elim b leaf
    have sep (v : V ⊕ P) (f : Bool) : b (tap v) ≠ leaf (v,f) := by
      rw [ht v]
      cases v with
      | inr p => exact hp p
      | inl v =>
        change d (read v) ≠ _
        rw [hv v]
        have hz := hzx v
        cases f <;> cases hx : x v <;> cases he : z v <;> simp_all [col,leaf]
    refine ⟨c,?_,?_,?_,fun v => (ht (.inl v)).trans (hv v),hs⟩
    · rintro (a|⟨v,f⟩) (w|⟨j,k⟩) h
      · exact hb _ _ h
      · exact (show a = tap j from h).symm ▸ sep j k
      · exact (show w = tap v from h).symm ▸ (sep v f).symm
      · exact False.elim h
    · rintro (w|⟨v,f⟩) t h
      · exact False.elim (by simpa [fixed] using h)
      · cases v <;> cases f <;> simp_all [fixed,c,leaf]
    · intro v h
      change (if false || x v then (2 : Fin 3) else 1) = 1
      rw [h]
      rfl

end
end Pcx511.Compiler
end

section
namespace RowTree511.Clauses

abbrev Col := Fin 3
def color (bit : Bool) : Col := if bit then 1 else 0
def varied (v : Fin 3 → Col) : Prop := ∃ i j, v i ≠ v j
def good (G : SimpleGraph α) (c : α → Col) : Prop := ∀ a b, G.Adj a b → c a ≠ c b

theorem triangle : ∀ v : Fin 3 → Col,
    (∃ p : Fin 3 → Col, (∀ i j, i ≠ j → p i ≠ p j) ∧ ∀ i, p i ≠ v i) ↔ varied v := by
  unfold varied
  decide +kernel

def adjacent (G : SimpleGraph L) (read : E → Fin 3 → L) :
    (L ⊕ (E × Fin 3)) → (L ⊕ (E × Fin 3)) → Prop
  | .inl a,.inl b => G.Adj a b
  | .inl a,.inr (e,i) => a = read e i
  | .inr (e,i),.inl a => a = read e i
  | .inr (e,i),.inr (f,j) => e = f ∧ i ≠ j

def graph (G : SimpleGraph L) (read : E → Fin 3 → L) : SimpleGraph (L ⊕ (E × Fin 3)) where
  Adj := adjacent G read
  symm := ⟨by
    rintro (a|⟨e,i⟩) (b|⟨f,j⟩) h
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (a|⟨e,i⟩) h
                  · exact G.loopless.irrefl a h
                  · exact h.2 rfl⟩

theorem extension (G : SimpleGraph L) (read : E → Fin 3 → L) (old : L → Col) :
    (∃ c, good (graph G read) c ∧ ∀ a, c (.inl a) = old a) ↔
        good G old ∧ ∀ e, varied (fun i => old (read e i)) := by
  constructor
  · rintro ⟨c,h,hc⟩
    refine ⟨fun a b hab => ?_,fun e => (triangle _).mp ?_⟩
    · simpa only [← hc] using h (.inl a) (.inl b) hab
    · refine ⟨fun i => c (.inr (e,i)),fun i j hij => h _ _ ⟨rfl,hij⟩,fun i => ?_⟩
      rw [← hc]
      exact h (.inr (e,i)) (.inl (read e i)) rfl
  · rintro ⟨oldGood,ok⟩
    choose cols proper avoid using fun e => (triangle _).mpr (ok e)
    refine ⟨Sum.elim old (fun v => cols v.1 v.2),?_,fun _ => rfl⟩
    rintro (a|⟨e,i⟩) (b|⟨f,j⟩) h
    · exact oldGood a b h
    · change a = read f j at h
      subst a
      exact (avoid f j).symm
    · change b = read e i at h
      subst b
      exact avoid e i
    · change e = f ∧ i ≠ j at h
      obtain ⟨rfl,hij⟩ := h
      exact proper _ i j hij

def triple (a b c : Bool) : Fin 3 → Col := ![color a,color b,color c]
theorem threeClause : ∀ a b c : Bool, a || b || c = true ↔
    ∃ t : Bool, varied (triple a b t) ∧ varied (triple (!t) c false) := by
  unfold varied
  decide +kernel

end RowTree511.Clauses
end

section
namespace Pcx511.CNF
open Pcx511.Compiler RowTree511.Clauses

abbrev Atom (X C : Type) := X ⊕ C
abbrev Signal (X C : Type) := Fin 3 ⊕ (Atom X C × Bool) ⊕ (C × Bool × Fin 3)
abbrev Group (X C : Type) := Unit ⊕ Atom X C ⊕ (C × Bool)
abbrev Edge (X C : Type) := (Group X C × Fin 3) ⊕ (C × Bool × Fin 3)
variable {X C V : Type}

def pal (i : Fin 3) : Signal X C := .inl i
def atom (a : Atom X C) (neg : Bool) : Signal X C := .inr (.inl (a,neg))
def aux (c : C) (part : Bool) (i : Fin 3) : Signal X C := .inr (.inr (c,part,i))
def members : Group X C → Fin 3 → Signal X C
 | .inl _ => pal
 | .inr (.inl a) => ![atom a false,atom a true,pal 2]
 | .inr (.inr (c,part)) => aux c part
def sign (v : X → Bool) (l : X × Bool) := if l.2 then !(v l.1) else v l.1
def signed (v : X × Bool) : Signal X C := atom (.inl v.1) v.2
def slots (lit : C → Fin 3 → X × Bool) (c : C) : Bool → Fin 3 → Signal X C
 | false => ![signed (lit c 0),signed (lit c 1),atom (.inr c) false]
 | true => ![atom (.inr c) true,signed (lit c 2),pal 0]
def ends (lit : C → Fin 3 → X × Bool) : Edge X C → Bool → Signal X C
 | .inl (g,i),bit => members g (if bit then i+1 else i)
 | .inr (c,k,i),bit => if bit then slots lit c k i else aux c k i
def pin : Fin 3 → Signal X C := ![pal 0,pal 0,pal 1]
def tint : Fin 3 → Fin 3 := ![1,2,2]
theorem tint_ne : ∀ p, tint p ≠ 0 := by decide +kernel

private theorem inj_iff : ∀ f : Fin 3 → Fin 3, (∀ i, f i ≠ f (i+1)) ↔ Function.Injective f := by
  unfold Function.Injective
  decide +kernel
private theorem palette_unique : ∀ f : Fin 3 → Fin 3, Function.Injective f →
    f 0 ≠ 1 → f 0 ≠ 2 → f 1 ≠ 2 → ∀ i, f i = i := by
  unfold Function.Injective
  decide +kernel
private theorem bool_values : ∀ u v : Fin 3, Function.Injective (![u,v,2] : Fin 3 → Fin 3) →
    ∃ b : Bool, u = color b ∧ v = color (!b) := by
  unfold Function.Injective
  decide +kernel
private theorem bool_inj : ∀ b : Bool, Function.Injective (![color b,color (!b),2] : Fin 3 → Fin 3) := by
  unfold Function.Injective
  decide +kernel
private theorem or_iff : ∀ v : Fin 3 → Bool, (∃ i, v i = true) ↔ v 0 || v 1 || v 2 = true := by
  decide +kernel

private theorem edges_iff (lit : C → Fin 3 → X × Bool) (d : Signal X C → Fin 3) :
    (∀ e, d (ends lit e false) ≠ d (ends lit e true)) ↔
      (∀ g, Function.Injective (fun i => d (members g i))) ∧
      (∀ c k i, d (aux c k i) ≠ d (slots lit c k i)) := by
  constructor
  · intro h
    refine ⟨fun g => (inj_iff _).mp (fun i => h (.inl (g,i))), fun c k i => h (.inr (c,k,i))⟩
  · rintro ⟨hg,h⟩ (⟨g,i⟩|⟨c,k,i⟩)
    · exact (inj_iff _).mpr (hg g) i
    · exact h c k i

private def bit (u : Atom X C → Bool) (a : Atom X C) (neg : Bool) := if neg then !(u a) else u a
private def want (u : Atom X C → Bool) (lit : C → Fin 3 → X × Bool) (c : C) :
    Bool → Fin 3 → Fin 3
  | false => triple (sign (fun x => u (.inl x)) (lit c 0)) (sign (fun x => u (.inl x)) (lit c 1)) (u (.inr c))
  | true => triple (!(u (.inr c))) (sign (fun x => u (.inl x)) (lit c 2)) false

private theorem slot_eval (lit : C → Fin 3 → X × Bool) (d : Signal X C → Fin 3)
    (u : Atom X C → Bool) (p0 : d (pal 0) = 0)
    (hb : ∀ a b, d (atom a b) = color (bit u a b)) (c : C) (k : Bool) :
    (fun i => d (slots lit c k i)) = want u lit c k := by
  funext i
  cases k <;> fin_cases i <;> simp [slots,want,triple,signed,bit,sign,color,hb,p0]

def Sat (lit : C → Fin 3 → X × Bool) (u : X → Bool) := ∀ c, ∃ i, sign u (lit c i) = true
def observes (read : V → X) (v : V) : Signal X C := atom (.inl (read v)) false

theorem logic (lit : C → Fin 3 → X × Bool) (read : V → X) (z : V → Bool) :
    (∃ d : Signal X C → Fin 3, (∀ e, d (ends lit e false) ≠ d (ends lit e true)) ∧
      (∀ p, d (pin p) ≠ tint p) ∧ ∀ v, d (observes read v) = col (z v)) ↔
    ∃ u : X → Bool, (∀ v, u (read v) = z v) ∧ Sat lit u := by
  classical
  constructor
  · rintro ⟨d,hd,hp,hview⟩
    obtain ⟨hg,hattach⟩ := (edges_iff _ _).mp hd
    have palOk := palette_unique (fun i => d (pal i)) (hg (.inl ())) (hp 0) (hp 1) (hp 2)
    have hb (a : Atom X C) : ∃ b : Bool, d (atom a false) = color b ∧ d (atom a true) = color (!b) := by
      apply bool_values
      have eq : (fun i => d (members (.inr (.inl a)) i)) =
          (![d (atom a false),d (atom a true),2] : Fin 3 → Fin 3) := by
        funext i
        fin_cases i <;> simp [members,palOk]
      rw [← eq]
      exact hg _
    choose u hu hn using hb
    have hu' (a : Atom X C) (b : Bool) : d (atom a b) = color (bit u a b) := by
      cases b
      · exact hu _
      · exact hn _
    refine ⟨fun x => u (.inl x),fun v => ?_,fun c => ?_⟩
    · have hh := (hu (.inl (read v))).symm.trans (hview v)
      cases h1 : u (.inl (read v)) <;> cases h2 : z v <;> simp_all [color,col]
    · have var (k : Bool) : varied (want u lit c k) := by
        rw [← slot_eval lit d u (palOk 0) hu' c k]
        apply (triangle _).mp
        exact ⟨fun i => d (aux c k i), fun i j h => fun he => h (hg (.inr (.inr (c,k))) he),hattach c k⟩
      apply (or_iff _).mpr
      exact (threeClause ..).mpr ⟨u (.inr c),var false,var true⟩
  · rintro ⟨u,hview,hsat⟩
    have clauses (c : C) := (threeClause ..).mp ((or_iff _).mp (hsat c))
    choose tmp ht using clauses
    let full : Atom X C → Bool := Sum.elim u tmp
    have variedK (c : C) (k : Bool) : varied (want full lit c k) := by
      cases k
      · exact (ht c).1
      · exact (ht c).2
    choose paint hp havoid using fun c k => (triangle _).mpr (variedK c k)
    let d : Signal X C → Fin 3 := Sum.elim id (Sum.elim (fun a => color (bit full a.1 a.2))
      (fun p => paint p.1 p.2.1 p.2.2))
    refine ⟨d,(edges_iff _ _).mpr ⟨?_,?_⟩,?_,fun v => ?_⟩
    · rintro (_|a|⟨c,k⟩)
      · exact Function.injective_id
      · have eq : (fun i => d (members (.inr (.inl a)) i)) =
            (![color (full a),color (!(full a)),2] : Fin 3 → Fin 3) := by
          funext i
          fin_cases i <;> rfl
        rw [eq]
        exact bool_inj _
      · intro i j h
        exact by_contra (fun ne => hp c k i j ne h)
    · intro c k i
      exact fun h => havoid c k i (h.trans (congrFun (slot_eval lit d full rfl (fun _ _ => rfl) c k) i))
    · intro p
      fin_cases p <;> first | exact (by decide : (0 : Fin 3) ≠ 1) | exact (by decide : (0 : Fin 3) ≠ 2) | exact (by decide : (1 : Fin 3) ≠ 2)
    · change color (u (read v)) = col (z v)
      rw [hview v]
      rfl

theorem cnf_iff [Fintype X] [Fintype C] [Fintype V] (lit : C → Fin 3 → X × Bool) (read : V → X) (x z : V → Bool) :
    Realizes (ends lit) (observes read) pin tint x z ↔
    (∀ v, z v = true → x v = true) ∧ ∃ u : X → Bool, (∀ v, u (read v) = z v) ∧ Sat lit u := by
  rw [realizes_iff,logic]

theorem size [Fintype X] [Fintype C] [Fintype V] :
    Fintype.card (Total (Signal X C) (Edge X C) V (Fin 3)) =
      32 * Fintype.card X + 152 * Fintype.card C + 6 * Fintype.card V + 54 := by
  rw [host_size]
  simp [Signal,Edge,Atom,Group,Fintype.card_prod,Fintype.card_sum]
  omega
end Pcx511.CNF

namespace Pcx511.CNF
open Pcx511.Compiler RowTree511.Clauses
theorem palette_and_bits (lit : C → Fin 3 → X × Bool) (d : Signal X C → Fin 3)
    (hd : ∀ e, d (ends lit e false) ≠ d (ends lit e true)) (hp : ∀ p, d (pin p) ≠ tint p) :
    (∀ i, d (pal i) = i) ∧ ∃ b : X → Bool, ∀ x, d (atom (.inl x) false) = color (b x) := by
  classical
  obtain ⟨hg,_⟩ := (edges_iff lit d).mp hd
  have hpal := palette_unique (fun i => d (pal i)) (hg (.inl ())) (hp 0) (hp 1) (hp 2)
  refine ⟨hpal, fun x => decide (d (atom (.inl x) false) = 1), fun x => ?_⟩
  have ne : d (atom (.inl x) false) ≠ 2 := by
    rw [←hpal 2]
    exact fun h => (by decide : (0 : Fin 3) ≠ 2) (hg (.inr (.inl (.inl x))) (show d (members _ 0) = d (members _ 2) from h))
  generalize he : d (atom (.inl x) false) = v at *
  fin_cases v <;> simp_all [color]
end Pcx511.CNF
end

section
namespace Pcx511.TritReads
open RowTree511.Clauses
abbrev Col := Fin 3

private def rotated (b : Bool) (j : Col) : Col := if b then j+1 else j

private theorem rotator : ∀ (b : Bool) (z : Col → Col),
    (z 0 = color b ∧ (∀ j, z j ≠ z (j+1)) ∧ (∀ j, z j ≠ j+2)) ↔ z = rotated b := by
  decide +kernel

private def select (i j : Col) := if i = j then j else j+2
def literals (trit i : Col) (z : Col → Col) (j : Col) : Fin 3 → Col :=
  ![trit,z (select i j),j]
private theorem reads : ∀ (trit i : Col) (b : Bool),
    (∀ j, varied (literals trit i (rotated b) j)) ↔ b = decide (trit = i) := by
  unfold varied
  decide +kernel

def wires (trit i : Col) (bit : Bool) (z : Col → Col) (p : Col → Col → Col) : Prop :=
  z 0 = color bit ∧ (∀ j, z j ≠ z (j+1)) ∧ (∀ j, z j ≠ j+2) ∧
    (∀ j k, p j k ≠ p j (k+1)) ∧ ∀ j k, p j k ≠ literals trit i z j k
private theorem injects : ∀ f : Col → Col, (∀ j, f j ≠ f (j+1)) ↔ ∀ i j, i ≠ j → f i ≠ f j := by
  decide +kernel
theorem extension (trit i : Col) (bit : Bool) :
    (∃ z p, wires trit i bit z p) ↔ bit = decide (trit = i) := by
  constructor
  · rintro ⟨z,p,hz,hr,hl,ht,hp⟩
    obtain rfl := (rotator bit z).mp ⟨hz,hr,hl⟩
    exact (reads trit i bit).mp fun j =>
      (triangle _).mp ⟨p j,(injects _).mp (ht j),hp j⟩
  · intro h
    choose p ht hp using fun j => (triangle _).mpr ((reads trit i bit).mpr h j)
    obtain ⟨hz,hr,hl⟩ := (rotator bit (rotated bit)).mpr rfl
    exact ⟨_,p,hz,hr,hl,fun j => (injects _).mpr (ht j),hp⟩
end Pcx511.TritReads

namespace Pcx511.TritReads
open RowTree511.Clauses

abbrev Inputs := Fin 3 ⊕ Bool
abbrev Extra := Fin 2 ⊕ (Fin 3 × Fin 3)
abbrev Ref := Inputs ⊕ Extra
abbrev EdgeIndex := Fin 3 ⊕ Fin 3 ⊕ (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)
private def r : Fin 3 → Ref := ![.inl (.inr true), .inr (.inl 0),.inr (.inl 1)]
private def inner (j k : Fin 3) : Ref := .inr (.inr (j,k))
private def attach (i j : Fin 3) : Fin 3 → Ref := ![.inl (.inr false),r (select i j),.inl (.inl j)]
def edgeEnds (i : Fin 3) : EdgeIndex → Bool → Ref
  | .inl j,t => r (if t then j+1 else j)
  | .inr (.inl j),t => if t then .inl (.inl (j+2)) else r j
  | .inr (.inr (.inl (j,k))),t => inner j (if t then k+1 else k)
  | .inr (.inr (.inr (j,k))),t => if t then attach i j k else inner j k

def inputs (t : Col) (b : Bool) : Inputs → Col
  | .inl j => j
  | .inr false => t
  | .inr true => color b

private theorem attachment (t i : Col) (b : Bool) (extra : Extra → Col) (j k : Col) :
    Sum.elim (inputs t b) extra (attach i j k) =
      literals t i (fun a => Sum.elim (inputs t b) extra (r a)) j k := by
  fin_cases k <;> rfl

theorem edge_extension (trit i : Col) (b : Bool) :
    (∃ extra : Extra → Col, let d := Sum.elim (inputs trit b) extra
      ∀ e, d (edgeEnds i e false) ≠ d (edgeEnds i e true)) ↔ b = decide (trit = i) := by
  constructor
  · rintro ⟨extra,h⟩
    let d := Sum.elim (inputs trit b) extra
    refine (extension trit i b).mp ⟨d ∘ r,fun j k => d (inner j k),rfl,
      fun j => h (.inl j),fun j => h (.inr (.inl j)),fun j k => h (.inr (.inr (.inl (j,k)))),?_⟩
    intro j k
    exact fun he => h (.inr (.inr (.inr (j,k)))) (he.trans (attachment trit i b extra j k).symm)
  · intro hb
    obtain ⟨z,p,h0,hr,hl,hp,ha⟩ := (extension trit i b).mpr hb
    let extra : Extra → Col := Sum.elim (fun j => z j.succ) (fun u => p u.1 u.2)
    let d := Sum.elim (inputs trit b) extra
    have hz (j : Col) : d (r j) = z j := by
      fin_cases j <;> first | exact h0.symm | rfl
    refine ⟨extra,?_⟩
    change ∀ e : EdgeIndex, d (edgeEnds i e false) ≠ d (edgeEnds i e true)
    rintro (j|j|⟨j,k⟩|⟨j,k⟩)
    · change d (r j) ≠ d (r (j+1))
      simpa only [hz] using hr j
    · change d (r j) ≠ j+2
      rw [hz]
      exact hl j
    · exact hp j k
    · change p j k ≠ d (attach i j k)
      have eq := attachment trit i b extra j k
      change d (attach i j k) = literals trit i (fun a => d (r a)) j k at eq
      simp only [hz] at eq
      rw [eq]
      exact ha j k
theorem counts : Fintype.card Extra = 11 ∧ Fintype.card EdgeIndex = 24 := by decide +kernel
end Pcx511.TritReads
end

section
namespace Pcx511.Hybrid
open Pcx511.Compiler RowTree511.Clauses
variable {X C V T Q : Type}
abbrev Signal (X C T Q : Type) := CNF.Signal X C ⊕ T ⊕ (Q × TritReads.Extra)
abbrev Edge (X C Q : Type) := CNF.Edge X C ⊕ (Q × TritReads.EdgeIndex)
structure Test (X T : Type) where
  variableName : X
  trit : T
  digit : Fin 3

def terminalName (t : T) : Signal X C T Q := .inr (.inl t)
def ref (q : Q) (a : Test X T) : TritReads.Ref → Signal X C T Q
  | .inl (.inl j) => .inl (CNF.pal j)
  | .inl (.inr false) => terminalName a.trit
  | .inl (.inr true) => .inl (CNF.atom (.inl a.variableName) false)
  | .inr e => .inr (.inr (q,e))
def ends (lit : C → Fin 3 → X × Bool) (test : Q → Test X T) : Edge X C Q → Bool → Signal X C T Q
  | .inl e,bit => .inl (CNF.ends lit e bit)
  | .inr (q,e),bit => ref q (test q) (TritReads.edgeEnds (test q).digit e bit)
def read (observe : V → X) (v : V) : Signal X C T Q := .inl (CNF.observes observe v)
def pin (p : Fin 3) : Signal X C T Q := .inl (CNF.pin p)

private theorem ref_color (d : Signal X C T Q → Fin 3) (tc : T → Fin 3) (u : X → Bool)
    (hp : ∀ i, d (.inl (CNF.pal i)) = i)
    (hb : ∀ x, d (.inl (CNF.atom (.inl x) false)) = color (u x))
    (ht : ∀ t, d (terminalName t) = tc t) (q : Q) (a : Test X T) (i : TritReads.Ref) :
    d (ref q a i) = Sum.elim (TritReads.inputs (tc a.trit) (u a.variableName))
      (fun e => d (.inr (.inr (q,e)))) i := by
  rcases i with i|e
  · rcases i with i|bit
    · exact hp _
    · cases bit <;> first | exact hb _ | exact ht _
  · rfl

private theorem color_injective : Function.Injective color := by decide +kernel

theorem logic (lit : C → Fin 3 → X × Bool) (test : Q → Test X T) (observe : V → X) (tc : T → Fin 3) (z : V → Bool) :
    (∃ d : Signal X C T Q → Fin 3, (∀ e, d (ends lit test e false) ≠ d (ends lit test e true)) ∧
      (∀ p, d (pin p) ≠ CNF.tint p) ∧ (∀ v, d (read observe v) = col (z v)) ∧
      ∀ t, d (terminalName t) = tc t) ↔
    ∃ u : X → Bool, (∀ v, u (observe v) = z v) ∧ CNF.Sat lit u ∧
      ∀ q, u (test q).variableName = decide (tc (test q).trit = (test q).digit) := by
  classical
  constructor
  · rintro ⟨d,hed,hp,hv,ht⟩
    let base : CNF.Signal X C → Fin 3 := fun s => d (.inl s)
    have he (e) := hed (.inl e)
    obtain ⟨hpal,u,hu⟩ := CNF.palette_and_bits lit base he hp
    obtain ⟨w,hw,hs⟩ := (CNF.logic lit id u).mp ⟨base,he,hp,hu⟩
    have weq : w = u := funext hw
    subst w
    refine ⟨u,fun v => color_injective ((hu _).symm.trans (hv v)),hs,fun q => ?_⟩
    apply (TritReads.edge_extension _ _ _).mp
    refine ⟨fun e => d (.inr (.inr (q,e))),?_⟩
    dsimp only
    intro e
    have h := hed (.inr (q,e))
    change d (ref q _ _) ≠ d (ref q _ _) at h
    rw [ref_color d tc u hpal hu ht,ref_color d tc u hpal hu ht] at h
    exact h
  · rintro ⟨u,hu,hs,hq⟩
    obtain ⟨base,he,hp,hv⟩ := (CNF.logic lit id u).mpr ⟨u,fun _ => rfl,hs⟩
    have hpal := (CNF.palette_and_bits lit base he hp).1
    choose extra hx using fun q => (TritReads.edge_extension _ _ _).mpr (hq q)
    let d : Signal X C T Q → Fin 3 := Sum.elim base (Sum.elim tc fun p => extra p.1 p.2)
    refine ⟨d,?_,hp,fun v => (hv _).trans (congrArg col (hu v)),fun _ => rfl⟩
    rintro (e|⟨q,e⟩)
    · exact he e
    · change d (ref q _ _) ≠ d (ref q _ _)
      rw [ref_color d tc u hpal hv (fun _ => rfl),ref_color d tc u hpal hv (fun _ => rfl)]
      exact hx q e

variable [Fintype X] [Fintype C] [Fintype V] [Fintype T] [Fintype Q]
theorem size : Fintype.card (Total (Signal X C T Q) (Edge X C Q) V (Fin 3)) =
    32*Fintype.card X + 152*Fintype.card C + 6*Fintype.card V + 54 + 4*Fintype.card T + 236*Fintype.card Q := by
  rw [host_size]
  simp [Signal,Edge,CNF.Signal,CNF.Edge,CNF.Atom,CNF.Group,Fintype.card_prod,Fintype.card_sum,
    TritReads.counts.1,TritReads.counts.2]
  omega

theorem graph_extension (lit : C → Fin 3 → X × Bool) (test : Q → Test X T) (observe : V → X)
    (tc : T → Fin 3) (x z : V → Bool) :
    (∃ c, Channel.Proper (outputGraph (ends lit test) (read observe) pin) c ∧
      Leaves.pins (Compiler.fixed CNF.tint) c ∧ (∀ v, x v = false → c (outputPort _ _ _ _ v) = 1) ∧
      (∀ v, c (outputView _ _ _ _ v) = col (z v)) ∧
      ∀ t, c (terminal _ _ _ _ (terminalName t)) = tc t) ↔
    (∀ v, z v = true → x v = true) ∧ ∃ u : X → Bool, (∀ v, u (observe v) = z v) ∧ CNF.Sat lit u ∧
      ∀ q, u (test q).variableName = decide (tc (test q).trit = (test q).digit) := by
  constructor
  · rintro ⟨c,hc,hp,hx,hz,ht⟩
    let d (s : Signal X C T Q) := c (terminal _ _ _ _ s)
    obtain ⟨h,hd,hn,hv⟩ := (traced_iff (ends lit test) (read observe) pin CNF.tint x z d).mp
      ⟨c,hc,hp,hx,hz,fun _ => rfl⟩
    exact ⟨h,(logic lit test observe tc z).mp ⟨d,hd,hn,hv,ht⟩⟩
  · rintro ⟨h,hh⟩
    obtain ⟨d,hd,hn,hv,ht⟩ := (logic lit test observe tc z).mpr hh
    obtain ⟨c,hc,hp,hx,hz,htr⟩ := (traced_iff (ends lit test) (read observe) pin CNF.tint x z d).mpr ⟨h,hd,hn,hv⟩
    exact ⟨c,hc,hp,hx,hz,fun t => (htr _).trans (ht t)⟩
end Pcx511.Hybrid
end

section
namespace Pcx511.Gates

structure Gate (X : Type) where
  left : X
  right : X
  out : X
  op : Bool → Bool → Bool
abbrev Clause (G A : Type) := (G × Bool × Bool) ⊕ A
variable {X G A V T Q : Type}
def lit (gate : G → Gate X) (requirement : A → X × Bool) : Clause G A → Fin 3 → X × Bool
  | .inl (g,a,b) => ![((gate g).left,a),((gate g).right,b),((gate g).out, !((gate g).op a b))]
  | .inr a => fun _ => ((requirement a).1,!(requirement a).2)
private theorem truth (op : Bool → Bool → Bool) (u v w : Bool) :
    (∀ a b, (if a then !u else u) = true ∨ (if b then !v else v) = true ∨
      (if !(op a b) then !w else w) = true) ↔ w = op u v := by
  revert op u v w
  decide +kernel
theorem sat (gate : G → Gate X) (requirement : A → X × Bool) (u : X → Bool) :
    CNF.Sat (lit gate requirement) u ↔
      (∀ g, u (gate g).out = (gate g).op (u (gate g).left) (u (gate g).right)) ∧
      ∀ a, u (requirement a).1 = (requirement a).2 := by
  constructor
  · intro hs
    refine ⟨fun g => (truth _ _ _ _).mp (fun a b => ?_),fun a => ?_⟩
    · have h := hs (.inl (g,a,b))
      cases a <;> cases b <;> simpa [Fin.exists_fin_succ,lit,CNF.sign] using h
    · obtain ⟨_,h⟩ := hs (.inr a)
      cases e : (requirement a).2 <;> cases v : u (requirement a).1 <;> simp_all [lit,CNF.sign]
  · rintro ⟨hs,hr⟩ (⟨g,a,b⟩|a)
    · have h := (truth _ _ _ _).mpr (hs g) a b
      cases a <;> cases b <;> simpa [Fin.exists_fin_succ,lit,CNF.sign] using h
    · refine ⟨0,?_⟩
      cases e : (requirement a).2 <;> simp [lit,CNF.sign,hr,e]

theorem graph_extension [Fintype X] [Fintype G] [Fintype A] [Fintype T] [Fintype Q] [Fintype V]
    (gate : G → Gate X) (demand : A → X × Bool) (test : Q → Hybrid.Test X T)
    (observe : V → X) (tc : T → Fin 3) (x z : V → Bool) :
    (∃ c, Channel.Proper (Compiler.outputGraph (Hybrid.ends (lit gate demand) test) (Hybrid.read observe) Hybrid.pin) c ∧
      Leaves.pins (Compiler.fixed CNF.tint) c ∧ (∀ v, x v = false → c (Compiler.outputPort _ _ _ _ v) = 1) ∧
      (∀ v, c (Compiler.outputView _ _ _ _ v) = Compiler.col (z v)) ∧
      ∀ t, c (Compiler.terminal _ _ _ _ (Hybrid.terminalName t)) = tc t) ↔
    (∀ v, z v = true → x v = true) ∧ ∃ u : X → Bool, (∀ v, u (observe v) = z v) ∧
      ((∀ g, u (gate g).out = (gate g).op (u (gate g).left) (u (gate g).right)) ∧
       ∀ a, u (demand a).1 = (demand a).2) ∧
      ∀ q, u (test q).variableName = decide (tc (test q).trit = (test q).digit) := by
  rw [Hybrid.graph_extension]
  simp only [sat]
theorem size [Fintype X] [Fintype G] [Fintype A] [Fintype V] [Fintype T] [Fintype Q] :
    Fintype.card (Compiler.Total (Hybrid.Signal X (Clause G A) T Q) (Hybrid.Edge X (Clause G A) Q) V (Fin 3)) =
      32*Fintype.card X + 608*Fintype.card G + 152*Fintype.card A + 6*Fintype.card V + 54 +
      4*Fintype.card T + 236*Fintype.card Q := by
  rw [Hybrid.size]
  simp [Clause,Fintype.card_sum,Fintype.card_prod]
  omega
end Pcx511.Gates
end

section
namespace Pcx511.Tree
open Channel
variable {J E : Type} {V : J → Type}
abbrev Key {J : Type} (width : J → Nat) := Σ u : J, Fin (width u)
def endBag {width : J → Nat} (par : J → J) (p : Key width × Bool) := if p.2 then par p.1.1 else p.1.1
abbrev Trit (par : J → J) (width : J → Nat) (u : J) := {p : Key width × Bool // endBag par p = u}
abbrev EntryAt (home : E → J) (u : J) := {e : E // home e = u}

def base (gs : ∀ u, SimpleGraph (V u)) : SimpleGraph (Σ u, V u) where
  Adj p q := ∃ u a b, p = ⟨u,a⟩ ∧ q = ⟨u,b⟩ ∧ (gs u).Adj a b
  symm := ⟨by rintro p q ⟨u,a,b,hp,hq,h⟩; exact ⟨u,b,a,hq,hp,h.symm⟩⟩
  loopless := ⟨by rintro p ⟨u,a,b,rfl,h,he⟩; exact he.ne (sigma_mk_injective h)⟩

theorem base_same (gs : ∀ u, SimpleGraph (V u)) {v w} :
    (base gs).Adj v w → v.1 = w.1 := by
  rintro ⟨u,a,b,rfl,rfl,_⟩
  rfl
theorem base_here (gs : ∀ u, SimpleGraph (V u)) (u : J) (a b : V u) :
    (base gs).Adj ⟨u,a⟩ ⟨u,b⟩ ↔ (gs u).Adj a b := by
  constructor
  · rintro ⟨i,p,q,ha,hb,hab⟩
    have hu := congrArg Sigma.fst ha
    cases hu
    obtain rfl := sigma_mk_injective ha
    obtain rfl := sigma_mk_injective hb
    exact hab
  · exact fun h => ⟨u,a,b,rfl,rfl,h⟩
theorem base_proper (gs : ∀ u, SimpleGraph (V u)) (c : (Σ u, V u) → Fin 3) :
    Proper (base gs) c ↔ ∀ u, Proper (gs u) (fun a => c ⟨u,a⟩) := by
  constructor
  · exact fun h u a b e => h _ _ ((base_here ..).mpr e)
  · rintro h _ _ ⟨u,a,b,rfl,rfl,hab⟩
    exact h u a b hab
theorem base_degree [Fintype J] [∀ u, Fintype (V u)] (gs : ∀ u, SimpleGraph (V u)) (u : J) (a : V u) :
    degreeOf (base gs) ⟨u,a⟩ = degreeOf (gs u) a := by
  classical
  have eq : Finset.univ.filter ((base gs).Adj ⟨u,a⟩) =
      (Finset.univ.filter ((gs u).Adj a)).image (Sigma.mk u) := by
    ext ⟨w,b⟩
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h
      obtain rfl := base_same gs h
      exact ⟨b,(base_here ..).mp h,rfl⟩
    · rintro ⟨x,hx,he⟩
      cases he
      exact (base_here ..).mpr hx
  rw [degreeOf,eq,Finset.card_image_of_injective _ (fun _ _ h => sigma_mk_injective h)]
  rfl

structure Bag (W A F : Type) [Fintype W] where
  graph : SimpleGraph W
  fixed : W → Option (Fin 3)
  port : A ↪ W
  view : A ↪ W
  terminal : F ↪ W
  maxDeg : ∀ w, degreeOf graph w ≤ 4
  terminalDeg : ∀ t, degreeOf graph (terminal t) = 2
  separate : ∀ a b, port a ≠ view b
  portDeg : ∀ a, degreeOf graph (port a) = 1
  portFree : ∀ a, fixed (port a) = none
  pinLeaf : ∀ w c, fixed w = some c → degreeOf graph w = 1 ∧ c ≠ 0
  boolView : ∀ c, Proper graph c → Leaves.pins fixed c → ∀ a, c (view a) ≠ 2

def LocalOK {W A F : Type} [Fintype W] (B : Bag W A F)
    (x z : A → Bool) (tc : F → Fin 3) : Prop :=
  ∃ c : W → Fin 3, Proper B.graph c ∧ Leaves.pins B.fixed c ∧
    (∀ e, x e = false → c (B.port e) = 1) ∧ (∀ e, c (B.view e) = Compiler.col (z e)) ∧
    ∀ f, c (B.terminal f) = tc f

noncomputable section
variable {par : J → J} {width : J → Nat} {home : E → J} [∀ u, Fintype (V u)]
abbrev Family (V : J → Type) [∀ u, Fintype (V u)] (par : J → J) (width : J → Nat) (home : E → J) :=
  ∀ u, Bag (V u) (EntryAt home u) (Trit par width u)
variable (B : Family V par width home)
abbrev LocalV (V : J → Type) := Σ u, V u
abbrev Full (V : J → Type) (width : J → Nat) := Channel.Host (LocalV V) (Key width)
def tip (p : Key width × Bool) : LocalV V := ⟨endBag par p,(B _).terminal ⟨p,rfl⟩⟩
def left (i : Key width) : LocalV V := tip B (i,false)
def right (i : Key width) : LocalV V := tip B (i,true)
theorem tip_inj : Function.Injective (tip B) := by
  intro p q h
  let forget : (Σ j, Trit par width j) → Key width × Bool := fun w => w.2.1
  have lift : Function.Injective (fun w : Σ j, Trit par width j => (⟨w.1,(B _).terminal w.2⟩ : LocalV V)) := by
    rintro ⟨u,a⟩ ⟨v,b⟩ he
    obtain rfl := congrArg Sigma.fst he
    obtain rfl := (B u).terminal.injective (sigma_mk_injective he)
    rfl
  exact congrArg forget (lift (a₁:=⟨_,⟨p,rfl⟩⟩) (a₂:=⟨_,⟨q,rfl⟩⟩) h)
theorem sides (p : Key width × Bool) : side (left B) (right B) p = tip B p := by
  rcases p with ⟨i,b⟩
  cases b <;> rfl
theorem sides_inj : Function.Injective (side (left B) (right B)) := by simpa only [funext (sides B)] using tip_inj B

def graph : SimpleGraph (Full V width) := glued (base fun u => (B u).graph) (left B) (right B)
def place (v : Full V width) : J ⊕ J := placement Sigma.fst Sigma.fst par v
def fixed : Full V width → Option (Fin 3) := Sum.elim (fun w => (B w.1).fixed w.2) (fun _ => none)
def index (m : ∀ u, EntryAt home u ↪ V u) : E ↪ Full V width where
  toFun e := .inl ⟨home e,m _ ⟨e,rfl⟩⟩
  inj' e f h := by
    have h' := Sum.inl.inj h
    let into : (Σ j, EntryAt home j) → LocalV V := fun p => ⟨p.1,m p.1 p.2⟩
    have inj : Function.Injective into := by
      rintro ⟨u,a⟩ ⟨v,b⟩ eq
      obtain rfl := congrArg Sigma.fst eq
      obtain rfl := (m u).injective (sigma_mk_injective eq)
      rfl
    exact congrArg (fun t : Σ j, EntryAt home j => t.2.1) (inj (a₁:=⟨_,⟨e,rfl⟩⟩) (a₂:=⟨_,⟨f,rfl⟩⟩) h')
def port : E ↪ Full V width := index fun u => (B u).port
def view : E ↪ Full V width := index fun u => (B u).view
end
end Pcx511.Tree
end

section
namespace RowTree511.Prefix

def anyBefore (b : Fin s → Bool) (k : Nat) : Bool := decide (∃ t : Fin s, t.val < k ∧ b t = true)

theorem first (b : Fin s → Bool) : anyBefore b 0 = false := by simp [anyBefore]

theorem step (b : Fin s → Bool) (t : Fin s) : anyBefore b (t.val+1) = (anyBefore b t.val || b t) := by
  apply Bool.eq_iff_iff.mpr
  simp only [anyBefore,decide_eq_true_eq,Bool.or_eq_true]
  constructor
  · rintro ⟨k,hk,hb⟩
    by_cases h : k.val < t.val
    · exact Or.inl ⟨k,h,hb⟩
    · have e : k = t := Fin.ext (by omega)
      exact Or.inr (e ▸ hb)
  · rintro (⟨k,hk,hb⟩|hb)
    · exact ⟨k, by omega, hb⟩
    · exact ⟨t,by omega,hb⟩

def Chain (b : Fin s → Bool) (p : Fin (s+1) → Bool) : Prop :=
    p 0 = false ∧ ∀ i : Fin s, p i.succ = (p i.castSucc || b i)

theorem canonical (b : Fin s → Bool) : Chain b (fun k => anyBefore b k.val) := ⟨first b,step b⟩

theorem unique {b : Fin s → Bool} {p : Fin (s+1) → Bool} (h : Chain b p) (k : Fin (s+1)) :
    p k = anyBefore b k.val := by
  induction k using Fin.induction with
  | zero => exact h.1.trans (first b).symm
  | succ i ih => exact (h.2 i).trans (by rw [ih]; exact (step b i).symm)

theorem last {b : Fin s → Bool} {p : Fin (s+1) → Bool} (h : Chain b p) : p (Fin.last s) = true ↔ ∃ i, b i = true := by
  rw [unique h]
  simp [anyBefore]
end RowTree511.Prefix
end

section
namespace RowTree511.BagLocal
open RowTree511.Prefix
abbrev Variable (R D : Type) (n s : Nat) := ((R ⊕ D) × Fin n) ⊕ (R × Fin (n+1)) ⊕ (Fin n × Fin (s+1))
abbrev Clause (R : Type) (n s : Nat) := (R × (Bool ⊕ (Fin n × Fin 3) ⊕ Fin n × Fin n)) ⊕ Fin n × (Unit ⊕ Fin s × Fin 3)
variable {R D : Type} {n s : Nat}
abbrev X := Variable R D n s

def on (i : R ⊕ D) (j : Fin n) : Variable R D n s := .inl (i,j)
def rp (i : R) (t : Fin (n+1)) : Variable R D n s := .inr (.inl (i,t))
def up (j : Fin n) (t : Fin (s+1)) : Variable R D n s := .inr (.inr (j,t))

def either (a b c : V) (q : Fin 3) : Fin 3 → V × Bool :=
  ![![(a,true),(c,false),(c,false)],![(b,true),(c,false),(c,false)],![(a,false),(b,false),(c,true)]] q

def exclusive (a b : V) (same : Bool) : Fin 3 → V × Bool :=
  if same then ![(a,true),(a,false),(a,false)] else ![(a,true),(b,true),(b,true)]
def sign (v : V → Bool) (l : V × Bool) := if l.2 then !(v l.1) else v l.1

theorem either_iff (v : V → Bool) (a b c : V) :
    (∀ q : Fin 3, ∃ t : Fin 3, sign v (either a b c q t) = true) ↔ v c = (v a || v b) := by
  cases ha : v a <;> cases hb : v b <;> cases hc : v c <;>
    simp [Fin.forall_fin_succ,Fin.exists_fin_succ,sign,either,ha,hb,hc]

theorem exclusive_iff (v : V → Bool) (a b : V) (q : Bool) :
    (∃ t, sign v (exclusive a b q t) = true) ↔ (v a = true → v b = true → q = true) := by
  cases q <;> cases ha : v a <;> cases hb : v b <;> simp [Fin.exists_fin_succ,sign,exclusive,ha,hb]

def lit (e : (R ⊕ D) ≃ Fin s) : Clause R n s → Fin 3 → Variable R D n s × Bool
  | .inl (i, .inl false) => fun _ => (rp i 0,true)
  | .inl (i, .inl true) => fun _ => (rp i (Fin.last n),false)
  | .inl (i, .inr (.inl (j,q))) => either (rp i j.castSucc) (on (.inl i) j) (rp i j.succ) q
  | .inl (i, .inr (.inr (j,k))) => exclusive (on (.inl i) j) (on (.inl i) k) (j==k)
  | .inr (j,.inl ()) => fun _ => (up j 0,true)
  | .inr (j,.inr (t,q)) => either (up j t.castSucc) (on (e.symm t) j) (up j t.succ) q

def Sat (e : (R ⊕ D) ≃ Fin s) (v : Variable R D n s → Bool) := ∀ c, ∃ t, sign v (lit e c t) = true

def Links (e : (R ⊕ D) ≃ Fin s) (v : Variable R D n s → Bool) :=
  (∀ i, Chain (fun j => v (on (.inl i) j)) (fun t => v (rp i t)) ∧ v (rp i (Fin.last n)) = true ∧
    ∀ j k, v (on (.inl i) j) = true → v (on (.inl i) k) = true → j = k) ∧
  ∀ j, Chain (fun t => v (on (e.symm t) j)) (fun t => v (up j t))

theorem clause_semantics (e : (R ⊕ D) ≃ Fin s) (v : Variable R D n s → Bool) : Sat e v ↔ Links e v := by
  constructor
  · intro h
    constructor
    · intro i
      obtain ⟨_,h0⟩ := h (.inl (i,.inl false))
      obtain ⟨_,hn⟩ := h (.inl (i,.inl true))
      refine ⟨⟨by simpa [sign,lit] using h0,fun j => (either_iff v _ _ _).mp (fun q => h (.inl (i,.inr (.inl (j,q)))))⟩,hn,?_⟩
      intro j k h1 h2
      exact beq_iff_eq.mp ((exclusive_iff v _ _ _).mp (h (.inl (i,.inr (.inr (j,k))))) h1 h2)
    · intro j
      obtain ⟨_,h0⟩ := h (.inr (j,.inl ()))
      exact ⟨by simpa [lit,sign] using h0,fun t => (either_iff v _ _ _).mp (fun q => h (.inr (j,.inr (t,q))))⟩
  · rintro ⟨hr,hu⟩ (⟨i,(_|_)|⟨j,q⟩|⟨j,k⟩⟩|⟨j,(_|⟨t,q⟩)⟩)
    · exact ⟨0,by simp [lit,sign,(hr i).1.1]⟩
    · exact ⟨0,(hr i).2.1⟩
    · exact (either_iff v (rp i j.castSucc) (on (.inl i) j) (rp i j.succ)).mpr ((hr i).1.2 j) q
    · exact (exclusive_iff v _ _ _).mpr fun a b => beq_iff_eq.mpr ((hr i).2.2 j k a b)
    · exact ⟨0,by simp [lit,sign,(hu j).1]⟩
    · exact (either_iff v (up j t.castSucc) (on (e.symm t) j) (up j t.succ)).mpr ((hu j).2 t) q

end RowTree511.BagLocal
end

section
namespace RowTree511.BagLocal
open RowTree511.Prefix
variable {R D : Type} {n s : Nat}

def Ext (e : (R ⊕ D) ≃ Fin s) (b : R ⊕ D → Fin n → Bool) : Variable R D n s → Bool
  | .inl (i,j) => b i j
  | .inr (.inl (i,t)) => anyBefore (b (.inl i)) t.val
  | .inr (.inr (j,t)) => anyBefore (fun a => b (e.symm a) j) t.val

def Semantics (b : R ⊕ D → Fin n → Bool) (out : Fin n → Bool) :=
  (∀ i : R, ∃! j : Fin n, b (.inl i) j = true) ∧ ∀ j, out j = true ↔ ∃ t, b t j = true

theorem exact (e : (R ⊕ D) ≃ Fin s) (b : R ⊕ D → Fin n → Bool) (out : Fin n → Bool) :
    (∃ v : Variable R D n s → Bool, (∀ t j, v (on t j) = b t j) ∧ (∀ j, v (up j (Fin.last s)) = out j) ∧ Sat e v) ↔ Semantics b out := by
  constructor
  · rintro ⟨v,bi,bo,satv⟩
    obtain ⟨r,u⟩ := (clause_semantics e v).mp satv
    constructor
    · intro i
      obtain ⟨j,hj⟩ := (last (r i).1).mp (r i).2.1
      refine ⟨j,(bi _ _).symm.trans hj,?_⟩
      intro k hk
      exact (r i).2.2 k j ((bi _ _).trans hk) hj
    · intro j
      rw [←bo j,last (u j)]
      constructor
      · rintro ⟨t,ht⟩; exact ⟨e.symm t,(bi _ _).symm.trans ht⟩
      · rintro ⟨i,hi⟩; exact ⟨e i,by simpa using (bi i j).trans hi⟩
  · rintro ⟨rowH,unionH⟩
    refine ⟨Ext e b,fun _ _ => rfl,?_,(clause_semantics ..).mpr ⟨?_,?_⟩⟩
    · intro j
      apply Bool.eq_iff_iff.mpr
      rw [unionH j]
      change anyBefore (fun a => b (e.symm a) j) (Fin.last s).val = true ↔ _
      rw [last (canonical (fun a => b (e.symm a) j))]
      exact ⟨fun ⟨t,h⟩ => ⟨e.symm t,h⟩,fun ⟨t,h⟩ => ⟨e t,by simpa using h⟩⟩
    · intro i
      obtain ⟨j,hj,huniq⟩ := rowH i
      exact ⟨canonical _,(last (canonical (b (.inl i)))).mpr ⟨j,hj⟩,fun a c ha hc => (huniq a ha).trans (huniq c hc).symm⟩
    · intro j; exact canonical _

theorem costs (R D : Type) [Fintype R] [Fintype D] (n s : Nat) :
    Fintype.card (Variable R D n s) = (Fintype.card R+Fintype.card D)*n + Fintype.card R*(n+1) + n*(s+1) ∧
    Fintype.card (Clause R n s) = Fintype.card R*(2+3*n+n*n)+n*(1+3*s) := by
  simp [Variable,Clause,Fintype.card_sum,Fintype.card_prod]; constructor <;> ring
end RowTree511.BagLocal
end

section
namespace RowTree511.Incidence
open Pcx511.Tree
abbrev J (m : Nat) := Fin (m+1)
abbrev RowAt (home : Fin n → J m) (u : J m) := {i : Fin n // home i = u}
abbrev Child (par : J m → J m) (u : J m) := {v : J m // v ≠ 0 ∧ par v = u}
abbrev Own (u : J m) := {_tag : Unit // u ≠ 0}
abbrev Side (par : J m → J m) (u : J m) := Own u ⊕ Child par u
variable {par : J m → J m} {home : Fin n → J m} {u : J m}

def key : Side par u → J m := Sum.elim (fun _ => u) Subtype.val

def terminal (width : J m → Nat) : (h : Side par u) → Fin (width (key h)) → Trit par width u
  | .inl _,j => ⟨(⟨u,j⟩,false),rfl⟩
  | .inr v,j => ⟨(⟨v.val,j⟩,true),v.property.2⟩

theorem terminal_key (width : J m → Nat) (tc : Key width → Fin 3) (h : Side par u) (j : Fin (width (key h))) :
    tc (terminal width h j).1.1 = tc ⟨key h,j⟩ := by cases h <;> rfl

abbrev Source (home : Fin n → J m) (par : J m → J m) (u : J m) := RowAt home u ⊕ Child par u
noncomputable def length (home : Fin n → J m) (par : J m → J m) (u : J m) := Fintype.card (Source home par u)
noncomputable def order (home : Fin n → J m) (par : J m → J m) (u : J m) : Source home par u ≃ Fin (length home par u) := Fintype.equivFin _

def sideBits (b : Source home par u → Fin n → Bool) (out : Fin n → Bool) : Side par u → Fin n → Bool := Sum.elim (fun _ => out) (fun v => b (.inr v))

def sideVar {s : Nat} (h : Side par u) (j : Fin n) : BagLocal.Variable (RowAt home u) (Child par u) n s :=
  match h with
  | .inl _ => BagLocal.up j (Fin.last s)
  | .inr v => BagLocal.on (.inr v) j
end RowTree511.Incidence
end

section
namespace RowTree511.Merge
open Pcx511.CNF
variable {X C I P A : Type} {Y F : I → Type}
abbrev Vars (X I : Type) (Y : I → Type) := X ⊕ (Σ i, Y i)
abbrev Clauses (C I : Type) (F : I → Type) (P A : Type) := C ⊕ (Σ i, F i) ⊕ (P × Bool) ⊕ A

def liftLit (f : V → W) (v : V × Bool) : W × Bool := (f v.1,v.2)
def implication (a b : V) : Fin 3 → V × Bool := ![(a,true),(b,false),(b,false)]

def lit (base : C → Fin 3 → X × Bool) (sub : ∀ i, F i → Fin 3 → Y i × Bool)
    (left : P → X) (right : P → (Σ i, Y i)) (req : A → X) :
    Clauses C I F P A → Fin 3 → Vars X I Y × Bool
  | .inl c,t => liftLit Sum.inl (base c t)
  | .inr (.inl ⟨i,c⟩),t => liftLit (fun y => .inr ⟨i,y⟩) (sub i c t)
  | .inr (.inr (.inl (p,false))),t => implication (.inl (left p)) (.inr (right p)) t
  | .inr (.inr (.inl (p,true))),t => implication (.inr (right p)) (.inl (left p)) t
  | .inr (.inr (.inr a)),_ => (.inl (req a),false)

private theorem implication_iff (v : V → Bool) (a b : V) :
    (∃ t, sign v (implication a b t) = true) ↔ (v a = true → v b = true) := by
  cases ha : v a <;> cases hb : v b <;> simp [Fin.exists_fin_succ,sign,implication,ha,hb]

private theorem lifted (v : W → Bool) (f : V → W) (l : V × Bool) : sign v (liftLit f l) = sign (v ∘ f) l := rfl

theorem sat (base : C → Fin 3 → X × Bool) (sub : ∀ i, F i → Fin 3 → Y i × Bool)
    (left : P → X) (right : P → (Σ i, Y i)) (req : A → X) (v : Vars X I Y → Bool) :
    Sat (lit base sub left right req) v ↔
      Sat base (v ∘ Sum.inl) ∧ (∀ i, Sat (sub i) (fun y => v (.inr ⟨i,y⟩))) ∧
      (∀ p, v (.inl (left p)) = v (.inr (right p))) ∧ (∀ a, v (.inl (req a)) = true) := by
  constructor
  · intro h
    refine ⟨fun c => h (.inl c),fun i c => h (.inr (.inl ⟨i,c⟩)),?_,?_⟩
    · intro p
      apply Bool.eq_iff_iff.mpr
      exact ⟨(implication_iff ..).mp (h (.inr (.inr (.inl (p,false))))), (implication_iff ..).mp (h (.inr (.inr (.inl (p,true)))))⟩
    · intro a
      obtain ⟨_,h⟩ := h (.inr (.inr (.inr a)))
      exact h
  · rintro ⟨hb,hs,heq,hr⟩ (c|⟨i,c⟩|⟨p,(_|_)⟩|a)
    · exact hb c
    · exact hs i c
    · exact (implication_iff ..).mpr (heq p ▸ id)
    · exact (implication_iff ..).mpr ((heq p).symm ▸ id)
    · exact ⟨0,hr a⟩

end RowTree511.Merge
end

section
namespace RowTree511.Combinadic

def weight : List Bool → Nat
  | [] => 0
  | false :: a => weight a
  | true :: a => weight a + 1

def rank : List Bool → Nat
  | [] => 0
  | false :: a => rank a
  | true :: a => a.length.choose (weight a + 1) + rank a

theorem rank_lt (a : List Bool) : rank a < a.length.choose (weight a) := by
  induction a with
  | nil => decide
  | cons b a ih =>
    cases b with
    | false => exact lt_of_lt_of_le ih (Nat.choose_le_succ _ _)
    | true =>
      change a.length.choose (weight a + 1) + rank a < (a.length+1).choose (weight a+1)
      rw [Nat.choose_succ_succ]
      change a.length.choose (weight a + 1) + rank a < a.length.choose (weight a) + a.length.choose (weight a + 1)
      omega

theorem injective (a b : List Bool) (hl : a.length = b.length)
    (hw : weight a = weight b) (hr : rank a = rank b) : a = b := by
  induction a generalizing b with
  | nil => simpa using hl.symm
  | cons x a ih =>
    cases b with
    | nil => simp at hl
    | cons y b =>
      have hlen : a.length = b.length := by simpa using hl
      cases x <;> cases y
      · exact congrArg (false :: ·) (ih b hlen hw hr)
      · change weight a = weight b + 1 at hw
        change rank a = b.length.choose (weight b + 1) + rank b at hr
        have H := rank_lt a
        rw [hlen,hw] at H
        omega
      · change weight a + 1 = weight b at hw
        change a.length.choose (weight a + 1) + rank a = rank b at hr
        have H := rank_lt b
        rw [← hlen,← hw] at H
        omega
      · change weight a + 1 = weight b + 1 at hw
        have H : weight a = weight b := by omega
        change a.length.choose (weight a + 1) + rank a = b.length.choose (weight b+1) + rank b at hr
        rw [hlen,H] at hr
        exact congrArg (true :: ·) (ih b hlen H (Nat.add_left_cancel hr))

def unrank : Nat → Nat → Nat → List Bool
  | 0, _, _ => []
  | n+1, k, r => if r < n.choose k then false :: unrank n k r
    else true :: unrank n (k-1) (r - n.choose k)

theorem roundtrip (a : List Bool) : unrank a.length (weight a) (rank a) = a := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    cases x with
    | false => simpa only [List.length_cons, weight, rank, unrank, ite_eq_left (rank_lt a)] using congrArg (false :: ·) ih
    | true =>
      have h : ¬ a.length.choose (weight a+1) + rank a < a.length.choose (weight a+1) := by omega
      simp only [List.length_cons, weight, rank, unrank, ite_eq_right h, Nat.add_sub_cancel_left, Nat.add_sub_cancel, ih]

def trits : Nat → Nat → List (Fin 3)
  | 0, _ => []
  | w+1, r => ⟨r%3, Nat.mod_lt _ (by decide)⟩ :: trits w (r/3)

def value : List (Fin 3) → Nat
  | [] => 0
  | d :: ds => d.val + 3 * value ds

theorem trits_length (w r : Nat) : (trits w r).length = w := by
  induction w generalizing r with
  | zero => rfl
  | succ w ih => simp [trits, ih]

theorem trits_value (w r : Nat) (h : r < 3^w) : value (trits w r) = r := by
  induction w generalizing r with
  | zero => simp at h; simp [trits,value,h]
  | succ w ih =>
    have hq : r/3 < 3^w := (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr (by simpa only [pow_succ] using h)
    simpa only [trits, value, ih _ hq] using Nat.mod_add_div r 3

theorem decode_trits (a : List Bool) (w : Nat) (h : a.length.choose (weight a) ≤ 3^w) :
    unrank a.length (weight a) (value (trits w (rank a))) = a := by
  rw [trits_value _ _ (lt_of_lt_of_le (rank_lt a) h),roundtrip]

theorem optimal_roundtrip (a : List Bool) :
    let w := Nat.clog 3 (a.length.choose (weight a))
    (trits w (rank a)).length = w ∧ unrank a.length (weight a) (value (trits w (rank a))) = a := by
  dsimp only
  exact ⟨trits_length _ _,decode_trits _ _ ((Nat.clog_le_iff_le_pow (by decide : 1 < 3)).mp le_rfl)⟩

end RowTree511.Combinadic
end

section
namespace RowTree511.RankCircuit
open RowTree511.Combinadic

def packBit (lo hi : Bool) : Nat := lo.toNat + 2 * hi.toNat
def low (d : Nat) := decide (d = 1)
def high (d : Nat) := decide (d = 2)
theorem unpack {d : Nat} (h : d < 3) : packBit (low d) (high d) = d := by interval_cases d <;> decide

def digit (r j : Nat) : Nat := r / 3^j % 3
theorem digit_lt (r j : Nat) : digit r j < 3 := Nat.mod_lt _ (by decide)

def number : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | j+1, f => number j f + 3^j * f j

theorem number_digits (k r : Nat) : number k (digit r) = r % 3^k := by
  induction k with
  | zero => simp [number,Nat.mod_one]
  | succ k ih => simpa only [number,ih,pow_succ,digit] using (Nat.mod_mul (x:=r) (a:=3^k) (b:=3)).symm

theorem number_lt {k : Nat} {f : Nat → Nat} (h : ∀ j < k, f j < 3) : number k f < 3^k := by
  induction k with
  | zero => simp [number]
  | succ k ih =>
    have old := ih (fun j hj => h j (by omega))
    have top := h k (by omega)
    rw [number,pow_succ]
    have le : 3^k*f k ≤ 3^k*2 := Nat.mul_le_mul_left _ (by omega)
    omega

theorem telescope {k : Nat} {a b s c : Nat → Nat}
    (step : ∀ j < k, a j + b j + c j = s j + 3*c (j+1)) :
    number k a + number k b + c 0 = number k s + 3^k*c k := by
  induction k with
  | zero => simp [number]
  | succ k ih =>
    have old := ih (fun j h => step j (by omega))
    have hh := congrArg (fun t => 3^k*t) (step k (by omega))
    simp only [number,pow_succ]
    nlinarith only [old,hh]

theorem ripple_mod {k z : Nat} {a s c : Nat → Nat} (h0 : c 0 = 0)
    (step : ∀ j < k, a j + digit z j + c j = s j + 3*c (j+1))
    (valid : ∀ j < k, s j < 3) : number k s = (number k a + z) % 3^k := by
  have h := telescope step
  rw [h0,Nat.add_zero,number_digits] at h
  calc
    number k s = (number k s + 3^k * c k) % 3^k := by simp [Nat.mod_eq_of_lt (number_lt valid)]
    _ = (number k a + z % 3^k) % 3^k := by rw [h]
    _ = _ := Nat.add_mod_mod _ _ _

def car (a b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => (a j+b j+car a b j)/3

def out (a b : Nat → Nat) (j : Nat) := (a j+b j+car a b j)%3

theorem car_le {a b : Nat → Nat} (ha : ∀ j, a j < 3) (hb : ∀ j, b j < 3) (j : Nat) :
    car a b j ≤ 1 := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have := ha j
    have := hb j
    rw [car]
    omega

theorem sum_eq (a b : Nat → Nat) (j : Nat) :
    a j+b j+car a b j = out a b j + 3*car a b (j+1) := (Nat.mod_add_div _ _).symm

def readStage (x : Nat → Bool) : Nat → List Bool
  | 0 => []
  | i+1 => x i :: readStage x i

theorem readStage_len (x : Nat → Bool) (i : Nat) : (readStage x i).length = i := by
  induction i <;> simp_all [readStage]

theorem wt_le (x : Nat → Bool) (i : Nat) : weight (readStage x i) ≤ i := by
  induction i with
  | zero => rfl
  | succ i ih => cases h : x i <;> simp [readStage,h,weight] <;> omega

def increment (i k : Nat) (b : Bool) := if b then i.choose (k+1) else 0

theorem rank_step (x : Nat → Bool) (i : Nat) : rank (readStage x (i+1)) =
    rank (readStage x i) + increment i (weight (readStage x i)) (x i) := by
  cases h : x i <;> simp [readStage,h,rank,increment,readStage_len,Nat.add_comm]

def numeric (x : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | i+1, j => out (numeric x i) (digit (increment i (weight (readStage x i)) (x i))) j

theorem numeric_lt (x : Nat → Bool) (i j : Nat) : numeric x i j < 3 := by
  cases i with
  | zero => exact (by decide : 0 < 3)
  | succ i => exact Nat.mod_lt _ (by decide : 0 < 3)

theorem numeric_rank (x : Nat → Bool) (n w : Nat) :
    number w (numeric x n) = rank (readStage x n) % 3^w := by
  induction n with
  | zero =>
    have h (j : Nat) : number j (numeric x 0) = 0 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [number,ih]; simp [numeric]
    simp [h,readStage,rank]
  | succ i ih =>
    let z := increment i (weight (readStage x i)) (x i)
    have h := @ripple_mod w z (numeric x i) (numeric x (i+1)) (car (numeric x i) (digit z))
      rfl (fun j _ => sum_eq _ _ _) (fun j _ => numeric_lt _ _ _)
    rw [h,ih,rank_step,Nat.mod_add_mod]

end RowTree511.RankCircuit
end

section
namespace RowTree511.RankCircuit
open RowTree511.Combinadic

structure Trace where
  bit : Nat → Bool
  cnt : Nat → Nat → Bool
  lo : Nat → Nat → Bool
  hi : Nat → Nat → Bool
  carry : Nat → Nat → Bool

def Trace.dig (s : Trace) (i j : Nat) := packBit (s.lo i j) (s.hi i j)

def before (a : Nat → Bool) (k : Nat) : Bool := if k = 0 then false else a (k-1)

structure Holds (n w k : Nat) (s : Trace) : Prop where
  startCnt : ∀ j ≤ n, s.cnt 0 j = decide (j = 0)
  startDig : ∀ j < w, s.dig 0 j = 0
  stepCnt : ∀ i < n, ∀ j ≤ n, s.cnt (i+1) j = (if s.bit i then before (s.cnt i) j else s.cnt i j)
  startCarry : ∀ i < n, s.carry i 0 = false
  stepDig : ∀ i < n, ∀ v ≤ n, ∀ j < w, s.cnt i v = true →
    s.dig (i+1) j < 3 ∧
    s.dig i j + digit (increment i v (s.bit i)) j + (s.carry i j).toNat =
      s.dig (i+1) j + 3 * (s.carry i (j+1)).toNat
  finalCnt : s.cnt n k = true

private theorem weight_transition (x : Nat → Bool) (i j : Nat) :
    decide (j = weight (readStage x (i+1))) =
    (if x i then before (fun q => decide (q = weight (readStage x i))) j
      else decide (j = weight (readStage x i))) := by
  cases h : x i <;> cases j <;> simp [h,readStage,weight,before]

theorem count_ok {n w k : Nat} {s : Trace} (h : Holds n w k s) {i : Nat} (hi : i ≤ n) (j : Nat) (hj : j ≤ n) :
    s.cnt i j = decide (j = weight (readStage s.bit i)) := by
  induction i generalizing j with
  | zero => exact h.startCnt j hj
  | succ i ih =>
    rw [h.stepCnt i (by omega) j hj,weight_transition]
    cases hb : s.bit i <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact ih (by omega) _ hj
    · cases j with
      | zero => rfl
      | succ j => exact ih (by omega) j (by omega)

theorem final_weight {n w k : Nat} {s : Trace} (hk : k ≤ n) (h : Holds n w k s) :
    weight (readStage s.bit n) = k := by
  have eq := count_ok h (i:=n) le_rfl k hk
  rw [h.finalCnt] at eq
  exact (of_decide_eq_true eq.symm).symm

theorem val_ok {n w k : Nat} {s : Trace} (h : Holds n w k s) {i : Nat} (hi : i ≤ n) :
    number w (s.dig i) = rank (readStage s.bit i) % 3^w := by
  induction i with
  | zero =>
    have hz (j : Nat) (hj : j ≤ w) : number j (s.dig 0) = 0 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [number,ih (by omega),h.startDig _ (by omega)]; simp
    simp [hz _ le_rfl,readStage,rank]
  | succ i ih =>
    let v := weight (readStage s.bit i)
    have hv : v ≤ n := (wt_le ..).trans (by omega)
    have selected : s.cnt i v = true := (count_ok h (by omega) v hv).trans (by simp [v])
    have step := fun j hj => h.stepDig i (by omega) v hv j hj selected
    have eq := @ripple_mod w (increment i v (s.bit i)) (s.dig i) (s.dig (i+1)) (fun j => (s.carry i j).toNat)
      (by simp [h.startCarry i (by omega)]) (fun j hj => (step j hj).2) (fun j hj => (step j hj).1)
    rw [eq,ih (by omega),rank_step,Nat.mod_add_mod]

private def bitOf (n : Nat) := decide (n = 1)
private theorem bitOf_ok {n : Nat} (h : n ≤ 1) : (bitOf n).toNat = n := by interval_cases n <;> decide

def build (x : Nat → Bool) : Trace where
  bit := x
  cnt i k := decide (k = weight (readStage x i))
  lo i j := low (numeric x i j)
  hi i j := high (numeric x i j)
  carry i j := bitOf (car (numeric x i) (digit (increment i (weight (readStage x i)) (x i))) j)

theorem build_digit (x : Nat → Bool) (i j : Nat) : (build x).dig i j = numeric x i j :=
  unpack (numeric_lt ..)

theorem build_ok (x : Nat → Bool) (n w k : Nat) (hk : weight (readStage x n) = k) : Holds n w k (build x) where
  startCnt _ _ := rfl
  startDig j _ := build_digit x 0 j
  stepCnt i _ j _ := weight_transition x i j
  startCarry _ _ := rfl
  stepDig := by
    intro i _ v _ j _ hv
    have hv' : v = weight (readStage x i) := of_decide_eq_true hv
    subst v
    let z := increment i (weight (readStage x i)) (x i)
    have hc (q : Nat) : ((build x).carry i q).toNat = car (numeric x i) (digit z) q :=
      bitOf_ok (car_le (numeric_lt x i) (digit_lt z) q)
    rw [build_digit,build_digit,hc,hc]
    exact ⟨numeric_lt ..,sum_eq _ _ _⟩
  finalCnt := decide_eq_true hk.symm

end RowTree511.RankCircuit
end

section
namespace RowTree511.LocalCNF

abbrev Wire (X : Type*) := Bool ⊕ X
def read (u : X → Bool) (w : Wire X) : Bool := w.elim id u

structure Blocks (X C : Type*) (k : Nat) where
  port : C → Fin k → Wire X
  test : C → (Fin k → Bool) → Bool

def Holds (s : Blocks X C k) (u : X → Bool) := ∀ c, s.test c (fun i => read u (s.port c i)) = true
abbrev Pat (k : Nat) := Fin k → Bool
abbrev Var (X C : Type*) (k : Nat) := X ⊕ Unit ⊕ (C × Pat k × Fin (k+1))
abbrev Index (C : Type*) (k : Nat) := Unit ⊕ (C × Pat k × (Unit ⊕ Unit ⊕ Fin k × Fin 3))
abbrev Lit (Y : Type*) := Y × Bool
def sign (u : Y → Bool) (l : Lit Y) : Bool := if l.2 then !(u l.1) else u l.1
def flip (l : Lit Y) : Lit Y := (l.1,!l.2)
private def z : Var X C k := .inr (.inl ())
private def acc (c : C) (p : Pat k) (i : Fin (k+1)) : Var X C k := .inr (.inr (c,p,i))
private def mismatch (w : Wire X) (p : Bool) : Lit (Var X C k) :=
  match w with
  | .inl b => (z,b != p)
  | .inr x => (.inl x,p)
private def orClause (i : Fin 3) (a b v : Lit Y) : Fin 3 → Lit Y :=
  ![![flip a,v,v],![flip b,v,v],![a,b,flip v]] i

def lit (s : Blocks X C k) : Index C k → Fin 3 → Lit (Var X C k)
  | .inl _ => fun _ => (z,true)
  | .inr (c,p,.inl _) => fun _ => (acc c p 0,true)
  | .inr (c,p,.inr (.inl _)) => if s.test c p then (fun _ => (z,true))
      else (fun _ => (acc c p (Fin.last k),false))
  | .inr (c,p,.inr (.inr (i,t))) => orClause t (acc c p i.castSucc,false) (mismatch (s.port c i) (p i)) (acc c p i.succ,false)

def Sat (s : Blocks X C k) (u : Var X C k → Bool) :=
  ∀ c : Index C k, ∃ j : Fin 3, sign u (lit s c j) = true

private theorem or_check (u : Y → Bool) (a b z : Lit Y) :
    (∀ t : Fin 3, ∃ j : Fin 3, sign u (orClause t a b z j) = true) ↔
    sign u z = (sign u a || sign u b) := by
  have neg (l : Lit Y) : sign u (flip l) = !(sign u l) := by rcases l with ⟨v,t⟩; cases t <;> simp [sign,flip]
  simp only [Fin.forall_fin_succ,Fin.exists_fin_succ,orClause,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Matrix.cons_val_fin_one,neg]
  cases sign u a <;> cases sign u b <;> cases sign u z <;> decide

private theorem mis (u : Var X C k → Bool) (h : u z = false) (w : Wire X) (p : Bool) :
    sign u (mismatch w p) = (read (fun x => u (.inl x)) w != p) := by
  cases w with
  | inl y => cases y <;> cases p <;> simp [sign,mismatch,read,h]
  | inr x => cases h' : u (.inl x) <;> cases p <;> simp [sign,mismatch,read,h']

private def anyBefore (f : Fin k → Bool) (t : Nat) : Bool := decide (∃ i, i.val < t ∧ f i = true)
private theorem any_step (f : Fin k → Bool) (i : Fin k) :
    anyBefore f (i.val+1) = (anyBefore f i.val || f i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [anyBefore,decide_eq_true_eq,Bool.or_eq_true]
  constructor
  · rintro ⟨j,hj,hf⟩
    by_cases h : j.val < i.val
    · exact .inl ⟨j,h,hf⟩
    · have e : j = i := Fin.ext (by omega)
      exact .inr (e ▸ hf)
  · rintro (⟨j,hj,hf⟩|hf)
    · exact ⟨j,by omega,hf⟩
    · exact ⟨i,by omega,hf⟩

private theorem fits (a b : Fin k → Bool) : anyBefore (fun i => a i != b i) k = false ↔ a = b := by
  constructor
  · intro h
    funext i
    by_contra hn
    have yes : anyBefore (fun i => a i != b i) k = true := decide_eq_true ⟨i,i.isLt,by simpa using hn⟩
    rw [h] at yes
    contradiction
  · rintro rfl
    simp [anyBefore]

theorem exact (s : Blocks X C k) (u : X → Bool) : Holds s u ↔
    ∃ v : Var X C k → Bool, (∀ x, v (.inl x) = u x) ∧ Sat s v := by
  constructor
  · intro hu
    let actual (c : C) (i : Fin k) := read u (s.port c i)
    let v : Var X C k → Bool := Sum.elim u (Sum.elim (fun _ => false)
      (fun ⟨c,p,i⟩ => anyBefore (fun j => actual c j != p j) i.val))
    refine ⟨v,fun _ => rfl,?_⟩
    rintro (_|⟨c,p,(_|_|⟨i,t⟩)⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨0,by simp [lit,sign,acc,v,anyBefore]⟩
    · cases ht : s.test c p with
      | true => exact ⟨0,by simp [lit,ht,sign,v,z]⟩
      | false =>
        refine ⟨0,?_⟩
        simp only [lit,ht,Bool.false_eq_true,ite_false,sign,Bool.false_eq_true,acc]
        change anyBefore (fun j => actual c j != p j) k = true
        cases h : anyBefore (fun j => actual c j != p j) k
        · have he := (fits (actual c) p).mp h
          have hy : s.test c (actual c) = true := hu c
          rw [he,ht] at hy
          contradiction
        · rfl
    · apply (or_check v _ _ _).mpr _ t
      rw [mis v (by rfl)]
      exact any_step _ _
  · rintro ⟨v,hv,hs⟩ c
    let p := fun i => read u (s.port c i)
    have hz : v z = false := by
      obtain ⟨j,h⟩ := hs (.inl ())
      simpa [lit,sign] using h
    have hinit : v (acc c p 0) = false := by
      obtain ⟨j,h⟩ := hs (.inr (c,p,.inl ()))
      simpa [lit,sign] using h
    have heq : (fun x => v (.inl x)) = u := funext hv
    have step (i : Fin k) : v (acc c p i.succ) = v (acc c p i.castSucc) := by
      have h := (or_check v _ _ _).mp (fun t => hs (.inr (c,p,.inr (.inr (i,t)))))
      rw [mis v hz,heq] at h
      simpa [sign,p] using h
    have asleep (j : Nat) (hj : j ≤ k) : v (acc c p ⟨j,by omega⟩) = false := by
      induction j with
      | zero => exact hinit
      | succ j ih => exact (step ⟨j,by omega⟩).trans (ih (by omega))
    obtain ⟨j,h⟩ := hs (.inr (c,p,.inr (.inl ())))
    change s.test c p = true
    cases ht : s.test c p
    · have neg : v (acc c p (Fin.last k)) = false := asleep k le_rfl
      simp [lit,ht,sign,neg] at h
    · rfl

theorem counts (X C : Type*) [Fintype X] [Fintype C] (k : Nat) :
    Fintype.card (Var X C k) = Fintype.card X + 1 + Fintype.card C * 2^k * (k+1) ∧
    Fintype.card (Index C k) = 1 + Fintype.card C * 2^k * (2+3*k) := by
  simp [Var,Index,Pat,Fintype.card_sum,Fintype.card_prod]
  constructor <;> ring
end RowTree511.LocalCNF
end

section
namespace RowTree511.RankCircuit
open RowTree511.LocalCNF

abbrev X (n w : Nat) := Fin n ⊕ (Fin (n+1) × Fin (n+1)) ⊕ (Fin (n+1) × Fin w × Bool) ⊕ Fin n × Fin (w+1)
abbrev Eqn (n w : Nat) := Fin (n+1) ⊕ Fin w ⊕ (Fin n × Fin (n+1)) ⊕ Fin n ⊕ (Fin n × Fin (n+1) × Fin w) ⊕ Unit
abbrev Ref (n w : Nat) := Wire (X n w)

def bitR {n w : Nat} (i : Nat) : Ref n w :=
  if hi : i < n then .inr (.inl ⟨i,hi⟩) else .inl false

def cntR {n w : Nat} (i k : Nat) : Ref n w :=
  if h : i ≤ n ∧ k ≤ n then .inr (.inr (.inl (⟨i,by omega⟩,⟨k,by omega⟩))) else .inl false

def digitR {n w : Nat} (i j : Nat) (b : Bool) : Ref n w :=
  if h : i ≤ n ∧ j < w then .inr (.inr (.inr (.inl (⟨i,by omega⟩,⟨j,h.2⟩,b)))) else .inl false

def carR {n w : Nat} (i j : Nat) : Ref n w :=
  if h : i < n ∧ j ≤ w then .inr (.inr (.inr (.inr (⟨i,h.1⟩,⟨j,by omega⟩)))) else .inl false

def prevR {n w : Nat} (i k : Nat) : Ref n w := if k = 0 then .inl false else cntR i (k-1)
def interp {n w : Nat} (u : X n w → Bool) : Trace where
  bit i := LocalCNF.read u (bitR i)
  cnt i k := LocalCNF.read u (cntR i k)
  lo i j := LocalCNF.read u (digitR i j false)
  hi i j := LocalCNF.read u (digitR i j true)
  carry i j := LocalCNF.read u (carR i j)

def encode {n w : Nat} (s : Trace) : X n w → Bool
  | .inl i => s.bit i.val
  | .inr (.inl (i,k)) => s.cnt i.val k.val
  | .inr (.inr (.inl (i,j,b))) => if b then s.hi i.val j.val else s.lo i.val j.val
  | .inr (.inr (.inr (i,j))) => s.carry i.val j.val

private theorem prev_eq (u : X n w → Bool) (i j : Nat) :
    LocalCNF.read u (prevR i j) = before ((interp u).cnt i) j := by
  by_cases h : j = 0 <;> simp [prevR,before,h,interp,LocalCNF.read]

def cell (n w k : Nat) : Eqn n w → (Fin 8 → Ref n w) × ((Fin 8 → Bool) → Prop)
  | .inl v => (fun _ => cntR 0 v,fun b => b 0 = decide (v.val = 0))
  | .inr (.inl j) => (![digitR 0 j false,digitR 0 j true, .inl false,.inl false,.inl false,.inl false,.inl false,.inl false],
      fun b => packBit (b 0) (b 1) = 0)
  | .inr (.inr (.inl (i,v))) =>
    (![bitR i,cntR i v,prevR i v,cntR (i.val+1) v,.inl false,.inl false,.inl false,.inl false],
      fun b => b 3 = (if b 0 then b 2 else b 1))
  | .inr (.inr (.inr (.inl i))) => (fun _ => carR i 0, fun b => b 0 = false)
  | .inr (.inr (.inr (.inr (.inl (i,v,j))))) =>
    (![cntR i v,bitR i,digitR i j false,digitR i j true,carR i j,digitR (i.val+1) j false,
       digitR (i.val+1) j true,carR i (j.val+1)],
      fun b => b 0 = true → packBit (b 5) (b 6) < 3 ∧
        packBit (b 2) (b 3) + digit (increment i v (b 1)) j + (b 4).toNat =
        packBit (b 5) (b 6) + 3*(b 7).toNat)
  | .inr (.inr (.inr (.inr (.inr _)))) => (fun _ => cntR n k,fun b => b 0 = true)

private instance decCell (n w k : Nat) (c : Eqn n w) (b : Fin 8 → Bool) : Decidable ((cell n w k c).2 b) := by
  rcases c with v | j | ⟨i,v⟩ | i | ⟨i,v,j⟩ | u <;> dsimp only [cell] <;> infer_instance

def blocks (n w k : Nat) : Blocks (X n w) (Eqn n w) 8 :=
  ⟨fun c => (cell n w k c).1,fun c b => decide ((cell n w k c).2 b)⟩

theorem block_iff (u : X n w → Bool) (k : Nat) :
    LocalCNF.Holds (blocks n w k) u ↔ Holds n w k (interp u) := by
  classical
  change (∀ e, decide ((cell n w k e).2 (fun j => LocalCNF.read u ((cell n w k e).1 j))) = true) ↔ _
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun v hv => h (.inl ⟨v,by omega⟩),fun j hj => h (.inr (.inl ⟨j,hj⟩)),?_,
      fun i hi => h (.inr (.inr (.inr (.inl ⟨i,hi⟩)))),?_,h (.inr (.inr (.inr (.inr (.inr ())))))⟩
    · intro i hi v hv
      have eq := h (.inr (.inr (.inl (⟨i,hi⟩,⟨v,by omega⟩))))
      change (interp u).cnt (i+1) v = (if (interp u).bit i then LocalCNF.read u (prevR i v) else (interp u).cnt i v) at eq
      simpa only [prev_eq] using eq
    · intro i hi v hv j hj
      exact h (.inr (.inr (.inr (.inr (.inl (⟨i,hi⟩,⟨v,by omega⟩,⟨j,hj⟩))))))
  · intro h e
    rcases e with v | j | ⟨i,v⟩ | i | ⟨i,v,j⟩ | _
    · exact h.startCnt v (by omega)
    · exact h.startDig j j.isLt
    · change (interp u).cnt (i.val+1) v = (if (interp u).bit i then LocalCNF.read u (prevR i v) else (interp u).cnt i v)
      rw [prev_eq]
      exact h.stepCnt i i.isLt v (by omega)
    · exact h.startCarry i i.isLt
    · exact h.stepDig i i.isLt v (by omega) j j.isLt
    · exact h.finalCnt

@[simp] theorem ebit (s : Trace) {i : Nat} (h : i < n) :
    (interp (encode (w:=w) (n:=n) s)).bit i = s.bit i := by simp [interp,encode,bitR,h,LocalCNF.read]
@[simp] theorem ecnt (s : Trace) {i j : Nat} (h : i ≤ n) (k : j ≤ n) :
    (interp (encode (w:=w) (n:=n) s)).cnt i j = s.cnt i j := by simp [interp,encode,cntR,h,k,LocalCNF.read]
@[simp] theorem elo (s : Trace) {i j : Nat} (h : i ≤ n) (k : j < w) :
    (interp (encode (w:=w) (n:=n) s)).lo i j = s.lo i j := by simp [interp,encode,digitR,h,k,LocalCNF.read]
@[simp] theorem ehi (s : Trace) {i j : Nat} (h : i ≤ n) (k : j < w) :
    (interp (encode (w:=w) (n:=n) s)).hi i j = s.hi i j := by simp [interp,encode,digitR,h,k,LocalCNF.read]
@[simp] theorem ecar (s : Trace) {i j : Nat} (h : i < n) (k : j ≤ w) :
    (interp (encode (w:=w) (n:=n) s)).carry i j = s.carry i j := by simp [interp,encode,carR,h,k,LocalCNF.read]
@[simp] theorem edig (s : Trace) {i j : Nat} (h : i ≤ n) (k : j < w) :
    (interp (encode (w:=w) (n:=n) s)).dig i j = s.dig i j := by simp [Trace.dig,h,k]

theorem encode_holds (s : Trace) (h : Holds n w k s) (hk : k ≤ n) :
    LocalCNF.Holds (blocks n w k) (encode s) := by
  apply (block_iff ..).mpr
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro j hj; simpa [hj] using h.startCnt j hj
  · intro j hj; simpa [hj] using h.startDig j hj
  · intro i hi j hj
    have prev : before ((interp (encode (n:=n) (w:=w) s)).cnt i) j = before (s.cnt i) j := by
      by_cases he : j = 0 <;> simp [before,he,show i ≤ n by omega,show j-1 ≤ n by omega]
    simpa only [ebit s hi,ecnt s (show i+1 ≤ n by omega) hj,ecnt s (show i ≤ n by omega) hj,prev] using h.stepCnt i hi j hj
  · intro i hi; simpa [hi] using h.startCarry i hi
  · intro i hi v hv j hj
    simpa only [ecnt s (show i ≤ n by omega) hv,ebit s hi,edig s (show i+1 ≤ n by omega) hj,
      edig s (show i ≤ n by omega) hj,ecar s hi (show j ≤ w by omega),ecar s hi (show j+1 ≤ w by omega)] using h.stepDig i hi v hv j hj
  · simpa [hk] using h.finalCnt

theorem counts (n w : Nat) :
    Fintype.card (X n w) = n + (n+1)^2 + 2*(n+1)*w + n*(w+1) ∧
    Fintype.card (Eqn n w) = (n+1) + w + n*(n+1) + n + n*(n+1)*w + 1 := by
  simp [X,Eqn,Fintype.card_sum,Fintype.card_prod]
  constructor <;> ring

end RowTree511.RankCircuit
end

section
namespace RowTree511.RankCircuit
open RowTree511.Combinadic RowTree511.LocalCNF

theorem number_congr {f g : Nat → Nat} (h : ∀ j < w, f j = g j) : number w f = number w g := by
  induction w with
  | zero => rfl
  | succ w ih => rw [number,number,ih (fun j hj => h j (by omega)),h w (by omega)]

theorem number_inj {f g : Nat → Nat} (hf : ∀ i < w, f i < 3) (hg : ∀ i < w, g i < 3)
    (eq : number w f = number w g) : ∀ i < w, f i = g i := by
  induction w with
  | zero => omega
  | succ w ih =>
    have hf' (j : Nat) (hj : j < w) := hf j (by omega)
    have hg' (j : Nat) (hj : j < w) := hg j (by omega)
    have m := congrArg (· % 3^w) eq
    simp only [number,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (number_lt hf'),Nat.mod_eq_of_lt (number_lt hg')] at m
    intro i hi
    by_cases ht : i = w
    · subst i
      change number w f + 3^w * f w = number w g + 3^w * g w at eq
      rw [m] at eq
      exact Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel eq)
    · exact ih hf' hg' m i (by omega)

theorem append_digit (ds : List (Fin 3)) (d : Fin 3) :
    value (ds ++ [d]) = value ds + 3^ds.length * d.val := by
  induction ds with
  | nil => simp [value]
  | cons a ds ih => simp only [List.cons_append,value,ih,List.length_cons,pow_succ]; ring

def entries (t : Fin w → Fin 3) (j : Nat) : Nat := if hj : j < w then (t ⟨j,hj⟩).val else 0
theorem entries_lt (t : Fin w → Fin 3) (j : Nat) : entries t j < 3 := by
  by_cases h : j < w
  · simp [entries,h]
  · simp [entries,h]

theorem code_value (t : Fin w → Fin 3) : number w (entries t) = value (List.ofFn t) := by
  induction w with
  | zero => simp [number,value]
  | succ w ih =>
    rw [List.ofFn_succ',List.concat_eq_append,append_digit,List.length_ofFn,number,← ih (fun i => t i.castSucc)]
    have eq := @number_congr w (entries t) (entries (fun i : Fin w => t i.castSucc)) (by
      intro j hj
      simp [entries,hj,show j < w+1 by omega,Fin.castSucc])
    rw [eq]
    simp [entries,Fin.last]

theorem stage_congr (f g : Nat → Bool) (n : Nat) (h : ∀ i < n, f i = g i) :
    readStage f n = readStage g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [readStage,readStage,h n (by omega),ih (fun i hi => h i (by omega))]

theorem stage_order (x : Nat → Bool) (n : Nat) :
    readStage x n = (List.ofFn (fun i : Fin n => x i.val)).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readStage,ih,List.ofFn_succ',List.concat_eq_append,List.reverse_append]
    rfl

def inputStream (a : List Bool) (i : Nat) : Bool := a.reverse[i]?.getD false
theorem input_ok (a : List Bool) : readStage (inputStream a) a.length = a := by
  rw [stage_order]
  have eq : List.ofFn (fun i : Fin a.length => inputStream a i.val) = a.reverse := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp [inputStream]
  simp [eq]

def Matches {a : List Bool} (u : X a.length w → Bool) (t : Fin w → Fin 3) :=
  (∀ i : Fin a.length, (interp u).bit i = inputStream a i) ∧
  (∀ j : Fin w, (interp u).dig a.length j = (t j).val)

theorem accepts (a : List Bool) (t : Fin w → Fin 3) (k : Nat) (hk : k ≤ a.length) (hw : a.length.choose k ≤ 3^w) :
    (∃ u, LocalCNF.Holds (blocks a.length w k) u ∧ Matches (a:=a) u t) ↔
    weight a = k ∧ rank a = value (List.ofFn t) := by
  constructor
  · rintro ⟨u,hu,hi,ho⟩
    have h := (block_iff u k).mp hu
    have he : readStage (interp u).bit a.length = a := (stage_congr _ _ _ fun i h => hi ⟨i,h⟩).trans (input_ok a)
    have wk := final_weight hk h
    rw [he] at wk
    have r := val_ok h (i:=a.length) le_rfl
    rw [he,Nat.mod_eq_of_lt ((rank_lt a).trans_le (wk ▸ hw))] at r
    refine ⟨wk,r.symm.trans (Eq.trans (number_congr ?_) (code_value t))⟩
    intro i hi
    simpa [entries,hi] using ho ⟨i,hi⟩
  · rintro ⟨wt,hr⟩
    let x := inputStream a
    have he : readStage x a.length = a := input_ok a
    have model := build_ok x a.length w k (by rw [he]; exact wt)
    refine ⟨encode (build x),encode_holds _ model hk,?_,?_⟩
    · intro i
      exact ebit _ i.isLt
    · intro j
      rw [edig _ le_rfl j.isLt,build_digit]
      have hn := numeric_rank x a.length w
      rw [he,Nat.mod_eq_of_lt ((rank_lt a).trans_le (wt ▸ hw)),hr,← code_value] at hn
      simpa [entries,j.isLt] using number_inj (fun i _ => numeric_lt ..) (fun i _ => entries_lt t i) hn j j.isLt

theorem cnf_accepts (a : List Bool) (t : Fin w → Fin 3) (k : Nat) (hk : k ≤ a.length) (hw : a.length.choose k ≤ 3^w) :
    (∃ v, Sat (blocks a.length w k) v ∧ Matches (a:=a) (fun i => v (.inl i)) t) ↔
    weight a = k ∧ rank a = value (List.ofFn t) := by
  rw [← accepts a t k hk hw]
  constructor
  · rintro ⟨v,hs,hm⟩
    exact ⟨_,(LocalCNF.exact _ _).mpr ⟨v,fun _ => rfl,hs⟩,hm⟩
  · rintro ⟨u,hu,hm⟩
    obtain ⟨v,hv,hs⟩ := (LocalCNF.exact _ _).mp hu
    exact ⟨v,hs,funext hv ▸ hm⟩

theorem width_le (n k : Nat) : Nat.clog 3 (n.choose k) ≤ n :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 3)).mpr ((Nat.choose_le_two_pow n k).trans (Nat.pow_le_pow_left (by decide) n))

theorem cubic (n w : Nat) (hw : w ≤ n) :
    Fintype.card (X n w) ≤ 8*(n+1)^3 ∧ Fintype.card (Eqn n w) ≤ 8*(n+1)^3 := by
  rw [(counts n w).1,(counts n w).2]
  constructor
  · calc
      _ ≤ n + (n+1)^2 + 2*(n+1)*n + n*(n+1) := by gcongr
      _ ≤ _ := by ring_nf; omega
  · calc
      _ ≤ (n+1) + n + n*(n+1) + n + n*(n+1)*n + 1 := by gcongr
      _ ≤ _ := by ring_nf; omega

theorem cnf_cubic (n w : Nat) (hw : w ≤ n) :
    Fintype.card (Var (X n w) (Eqn n w) 8) ≤ 60000*(n+1)^3 ∧
    Fintype.card (Index (Eqn n w) 8) ≤ 60000*(n+1)^3 := by
  obtain ⟨x,c⟩ := cubic n w hw
  obtain ⟨vx,cx⟩ := LocalCNF.counts (X n w) (Eqn n w) 8
  rw [vx,cx]
  change Fintype.card (X n w) + 1 + Fintype.card (Eqn n w)*256*9 ≤ 60000*(n+1)^3 ∧ 1 + Fintype.card (Eqn n w)*256*26 ≤ 60000*(n+1)^3
  have h : 0 < (n+1)^3 := by positivity
  constructor <;> omega

end RowTree511.RankCircuit
end

section
namespace RowTree511.RankCircuit
open RowTree511.Combinadic RowTree511.LocalCNF

abbrev CNFVar (n w : Nat) := Var (X n w) (Eqn n w) 8
abbrev CNFClause (n w : Nat) := Index (Eqn n w) 8
def clauses (n w k : Nat) := LocalCNF.lit (blocks n w k)

def viewPin {n w : Nat} (i : Fin n) : CNFVar n w := .inl (.inl i.rev)

def testPin {n w : Nat} (q : Fin w × Bool) : CNFVar n w :=
  .inl (.inr (.inr (.inl (Fin.last n,q.1,q.2))))
def testedDigit (b : Bool) : Fin 3 := if b then 2 else 1

private theorem bitPin (v : CNFVar n w → Bool) (i : Fin n) :
    (interp (fun p => v (.inl p))).bit i = v (viewPin i.rev) := by
  simp [interp,bitR,i.isLt,LocalCNF.read,viewPin]

private theorem outPin (v : CNFVar n w → Bool) (j : Fin w) :
    (interp (fun p => v (.inl p))).dig n j = packBit (v (testPin (j,false))) (v (testPin (j,true))) := by
  simp [Trace.dig,interp,digitR,j.isLt,LocalCNF.read,testPin,Fin.last]

private theorem inputPin (a : List Bool) (i : Fin a.length) : inputStream a i = a[i.rev.val] := by
  have h : i.val < a.reverse.length := by simp
  simp only [inputStream,List.getElem?_eq_getElem h,Option.getD_some,List.getElem_reverse,Fin.rev]
  congr 1; omega

private theorem valid_pair (l h : Bool) (d : Fin 3) :
    packBit l h = d.val ↔ l = decide (d = testedDigit false) ∧ h = decide (d = testedDigit true) := by
  revert l h d
  decide +kernel

def Fixed (a : List Bool) (t : Fin w → Fin 3) (v : CNFVar a.length w → Bool) :=
  (∀ i : Fin a.length, v (viewPin i) = a[i.val]) ∧
  ∀ q : Fin w × Bool, v (testPin q) = decide (t q.1 = testedDigit q.2)

theorem fixed_iff (a : List Bool) (t : Fin w → Fin 3) (v : CNFVar a.length w → Bool) :
    Fixed a t v ↔ Matches (a:=a) (fun p => v (.inl p)) t := by
  constructor
  · rintro ⟨hb,hd⟩
    refine ⟨fun i => ?_,fun j => ?_⟩
    · rw [bitPin,inputPin]
      exact hb _
    · rw [outPin,valid_pair]
      exact ⟨hd (j,false),hd (j,true)⟩
  · rintro ⟨hb,hd⟩
    refine ⟨fun i => ?_,?_⟩
    · have eq := hb i.rev
      simpa only [bitPin,inputPin,Fin.rev_rev] using eq
    · rintro ⟨j,b⟩
      have eq := hd j
      rw [outPin,valid_pair] at eq
      cases b
      · exact eq.1
      · exact eq.2

theorem checked_pins (a : List Bool) (t : Fin w → Fin 3) (k : Nat) (hk : k ≤ a.length) (hw : a.length.choose k ≤ 3^w) :
    (∃ v, (∀ c : CNFClause a.length w, ∃ i : Fin 3, LocalCNF.sign v (clauses a.length w k c i) = true) ∧
      Fixed a t v) ↔ weight a = k ∧ rank a = value (List.ofFn t) := by
  simpa only [fixed_iff,clauses,LocalCNF.Sat] using cnf_accepts a t k hk hw

theorem decoded (a : List Bool) (k : Nat) (hk : k ≤ a.length)
    (t : Fin (Nat.clog 3 (a.length.choose k)) → Fin 3)
    (h : ∃ v, Sat (blocks a.length _ k) v ∧ Fixed a t v) :
    unrank a.length k (value (List.ofFn t)) = a := by
  obtain ⟨wt,hr⟩ := (checked_pins a t k hk ((Nat.clog_le_iff_le_pow (by decide : 1 < 3)).mp le_rfl)).mp h
  rw [← hr,← wt,roundtrip]

theorem optimal_size (n k : Nat) :
    let w := Nat.clog 3 (n.choose k)
    Fintype.card (CNFVar n w) ≤ 60000*(n+1)^3 ∧ Fintype.card (CNFClause n w) ≤ 60000*(n+1)^3 :=
  cnf_cubic n _ (width_le n k)

end RowTree511.RankCircuit
end

section
namespace RowTree511.RankCircuit
open RowTree511.Combinadic Pcx511 Pcx511.Compiler

def hybridTest {n w : Nat} (q : Fin w × Bool) : Hybrid.Test (CNFVar n w) (Fin w) :=
  ⟨testPin q,q.1,testedDigit q.2⟩

theorem hybrid_pins (a : List Bool) (t : Fin w → Fin 3) (k : Nat) (hk : k ≤ a.length) (hw : a.length.choose k ≤ 3^w) :
    (∃ v, (∀ i : Fin a.length, v (viewPin i) = a[i.val]) ∧ CNF.Sat (clauses a.length w k) v ∧
      ∀ q : Fin w × Bool, v (hybridTest (n:=a.length) q).variableName = decide (t (hybridTest (n:=a.length) q).trit = (hybridTest (n:=a.length) q).digit)) ↔
    weight a = k ∧ rank a = value (List.ofFn t) := by
  rw [← checked_pins a t k hk hw]
  constructor
  · rintro ⟨v,hi,hs,ht⟩
    exact ⟨v,hs,hi,ht⟩
  · rintro ⟨v,hs,hi,ht⟩
    exact ⟨v,hi,hs,ht⟩

theorem vector_hybrid (z : Fin n → Bool) (t : Fin w → Fin 3) (k : Nat) (hk : k ≤ n) (hw : n.choose k ≤ 3^w) :
    (∃ v, (∀ i : Fin n, v (viewPin i) = z i) ∧ CNF.Sat (clauses n w k) v ∧
      ∀ q : Fin w × Bool, v (hybridTest (n:=n) q).variableName = decide (t (hybridTest (n:=n) q).trit = (hybridTest (n:=n) q).digit)) ↔
    weight (List.ofFn z) = k ∧ rank (List.ofFn z) = value (List.ofFn t) := by
  generalize he : List.ofFn z = a
  have hlen : a.length = n := by rw [← he,List.length_ofFn]
  subst n
  have entry (i : Fin a.length) : a[i.val] = z i := by
    have h := congrArg (fun b : List Bool => b[i.val]?) he
    simpa [List.getElem?_eq_getElem i.isLt] using h.symm
  simpa only [entry] using hybrid_pins a t k hk hw

theorem dimensions (n w : Nat) :
    let d := n+(n+1)^2+2*(n+1)*w+n*(w+1)
    let e := n+1+w+n*(n+1)+n+n*(n+1)*w+1
    Fintype.card (CNFVar n w) = d+1+2304*e ∧
    Fintype.card (CNFClause n w) = 1+6656*e ∧
    Fintype.card (Fin w × Bool) = 2*w := by
  obtain ⟨v,c⟩ := LocalCNF.counts (X n w) (Eqn n w) 8
  rw [(counts n w).1,(counts n w).2] at v
  rw [(counts n w).2] at c
  dsimp only
  refine ⟨v.trans ?_,c.trans ?_,?_⟩
  · ring
  · ring
  · simp [Nat.mul_comm]

set_option synthInstance.maxSize 10000 in
theorem local_coloring (a : List Bool) (t : Fin w → Fin 3) (k : Nat) (hk : k ≤ a.length) (hw : a.length.choose k ≤ 3^w)
    (x : Fin a.length → Bool) :
    let ends := Hybrid.ends (clauses a.length w k) hybridTest
    let rd := Hybrid.read (viewPin (n:=a.length) (w:=w))
    (∃ c, Channel.Proper (outputGraph ends rd Hybrid.pin) c ∧
      Leaves.pins (Compiler.fixed CNF.tint) c ∧ (∀ i, x i = false → c (outputPort _ _ _ _ i) = 1) ∧
      (∀ i : Fin a.length, c (outputView _ _ _ _ i) = col a[i.val]) ∧
      ∀ j : Fin w, c (terminal _ _ _ _ (Hybrid.terminalName j)) = t j) ↔
    (∀ i : Fin a.length, a[i.val] = true → x i = true) ∧ weight a = k ∧ rank a = value (List.ofFn t) := by
  dsimp only
  rw [Hybrid.graph_extension]
  exact and_congr_right (fun _ => hybrid_pins a t k hk hw)

end RowTree511.RankCircuit
end

section
namespace Pcx511.Tree
open Channel
noncomputable section
variable {J E : Type} {V : J → Type} {par : J → J} {width : J → Nat} {home : E → J}
variable [Fintype J] [∀ u, Fintype (V u)] (B : Family V par width home)
theorem near {a b} (h : (graph B).Adj a b) : Near par (place (par := par) a) (place (par := par) b) := by
  exact glued_near (base (fun u => (B u).graph)) Sigma.fst Sigma.fst par (left B) (right B) (fun _ _ => base_same _) (fun _ => rfl) (fun _ => rfl) _ _ h
open Classical in
theorem separator_count (u : J) :
    (Finset.univ.filter (fun v : Full V width => place (par := par) v = .inr u)).card = width u :=
  exact_width Sigma.fst par width u
theorem separator_degree (v : Full V width) (u : J) (h : place (par := par) v = .inr u) :
    degreeOf (graph B) v = 4 := by
  rcases v with w|⟨i,k⟩
  · contradiction
  · fin_cases k <;> first | exact raw_degree _ _ _ _ 0 | contradiction
theorem size : Fintype.card (Full V width) = ∑ u, Fintype.card (V u) + 5 * ∑ u, width u := by
  rw [host_card]
  simp [LocalV,Key,Fintype.card_sigma]
theorem tip_degree (p : Key width × Bool) :
    degreeOf (base (fun u => (B u).graph)) (side (left B) (right B) p) = 2 := by
  rw [sides]
  exact (base_degree _ _ _).trans ((B _).terminalDeg _)
theorem graph_degree (w : Full V width) : degreeOf (graph B) w ≤ 4 := by
  classical
  rcases w with ⟨u,w⟩|⟨i,k⟩
  · rw [graph,old_degree_unique _ _ _ (sides_inj B)]
    split_ifs with h
    · obtain ⟨p,hp⟩ := h
      rw [← hp,tip_degree]
    · simpa [base_degree] using (B u).maxDeg w
  · rw [graph, raw_degree]
    fin_cases k <;> decide
theorem degree_unchanged (u : J) (w : V u) (h : degreeOf (B u).graph w ≠ 2) :
    degreeOf (graph B) (.inl ⟨u,w⟩) = degreeOf (B u).graph w := by
  classical
  have absent : (⟨u,w⟩ : LocalV V) ∉ Set.range (side (left B) (right B)) := by
    rintro ⟨p,hp⟩
    have ht := tip_degree B p
    rw [hp,base_degree] at ht
    exact h ht
  rw [graph,old_degree_unique _ _ _ (sides_inj B),ite_eq_right absent,base_degree,Nat.add_zero]
theorem port_info (e : E) : degreeOf (graph B) (port B e) = 1 ∧ fixed B (port B e) = none := by
  have hp := (B (home e)).portDeg ⟨e,rfl⟩
  exact ⟨(degree_unchanged B (home e) ((B _).port ⟨e,rfl⟩) (hp ▸ by decide)).trans hp,(B _).portFree _⟩
theorem pin_info (w : Full V width) (a : Fin 3) (h : fixed B w = some a) :
    degreeOf (graph B) w = 1 ∧ a ≠ 0 := by
  rcases w with ⟨u,w⟩|_
  · obtain ⟨hd,ha⟩ := (B u).pinLeaf w a h
    exact ⟨(degree_unchanged B _ _ (by omega)).trans hd,ha⟩
  · contradiction
theorem separation (e f : E) : port B e ≠ view B f := by
  intro h
  have hs := Sum.inl.inj h
  have hp : (home e) = (home f) := congrArg Sigma.fst hs
  let u := home e
  have aux (u : J) (e f : EntryAt home u) :
      (⟨u,(B u).port e⟩ : LocalV V) ≠ ⟨u,(B u).view f⟩ := fun h => (B u).separate e f (sigma_mk_injective h)
  have eq1 (v : J) (fe : home f = v) :
      (Sigma.mk (home f) ((B _).view ⟨f,rfl⟩) : LocalV V) = ⟨v,(B v).view ⟨f,fe⟩⟩ := by subst v; rfl
  exact aux _ ⟨e,rfl⟩ ⟨f,hp.symm⟩ (hs.trans (eq1 _ hp.symm))
theorem place_port (e : E) : place (par := par) (port B e) = .inl (home e) := rfl
theorem place_view (e : E) : place (par := par) (view B e) = .inl (home e) := rfl

theorem bool_view (c : Full V width → Fin 3) (hc : Proper (graph B) c) (hp : Leaves.pins (fixed B) c)
    (e : E) : c (view B e) ≠ 2 := by
  have hg := ((proper_glued ..).mp hc).1
  have hu := (base_proper _ _).mp hg (home e)
  exact (B _).boolView _ hu (fun w a h => hp (.inl ⟨home e,w⟩) a h) ⟨e,rfl⟩
end
end Pcx511.Tree
end

section
namespace Pcx511.Tree
open Channel
noncomputable section
variable {J E : Type} {V : J → Type} {par : J → J} {width : J → Nat} {home : E → J}
variable [∀ u, Fintype (V u)] (B : Family V par width home)
abbrev Colors (x z : E → Bool) (c : Full V width → Fin 3) :=
  Proper (graph B) c ∧ Leaves.pins (fixed B) c ∧ (∀ e, x e = false → c (port B e) = 1) ∧
    ∀ e, c (view B e) = Compiler.col (z e)
def restrictions (x : E → Bool) (u : J) (a : EntryAt home u) := x a.1
def trits (tc : Key width → Fin 3) (u : J) (a : Trit par width u) := tc a.1.1

private theorem at_index (m : ∀ u, EntryAt home u ↪ V u) (u : J) (e : EntryAt home u) :
    index (width := width) m e.1 = .inl ⟨u,m u e⟩ := by rcases e with ⟨e,rfl⟩; rfl

theorem specified (x z : E → Bool) (tc : Key width → Fin 3) :
    (∃ c, Colors B x z c ∧ ∀ i, c (.inr (i,0)) = tc i) ↔
    ∀ u, LocalOK (B u) (restrictions x u) (restrictions z u) (trits tc u) := by
  constructor
  · rintro ⟨c,⟨hc,hp,hx,hz⟩,ht⟩
    obtain ⟨hg,hw⟩ := (glued_extension _ _ _ (fun w => c (.inl w)) tc).mp ⟨c,hc,fun _ => rfl,ht⟩
    intro u
    refine ⟨fun w => c (.inl ⟨u,w⟩),(base_proper _ _).mp hg u,
      fun w a h => hp (.inl ⟨u,w⟩) a h,fun e eh => ?_,fun e => ?_,?_⟩
    · simpa only [port,at_index (width := width) (fun j => (B j).port) u e] using hx e.1 eh
    · simpa only [restrictions,view,at_index (width := width) (fun j => (B j).view) u e] using hz e.1
    · rintro ⟨⟨i,lr⟩,rfl⟩
      cases lr
      · exact (hw i).1
      · exact (hw i).2
  · intro hh
    choose localC hg hp hx hz ht using hh
    let merged (p : LocalV V) := localC p.1 p.2
    have hmerge : Proper (base (fun u => (B u).graph)) merged := (base_proper _ _).mpr hg
    obtain ⟨c,hc,hs,htc⟩ := (glued_extension _ (left B) (right B) merged tc).mpr
      ⟨hmerge,fun i => ⟨ht _ ⟨(i,false),rfl⟩,ht _ ⟨(i,true),rfl⟩⟩⟩
    refine ⟨c,⟨hc,?_,fun e he => (hs _).trans (hx _ ⟨e,rfl⟩ he),fun e => (hs _).trans (hz _ ⟨e,rfl⟩)⟩,htc⟩
    rintro (⟨u,w⟩|_) a h
    · exact (hs _).trans (hp u w a h)
    · contradiction

theorem extension (x z : E → Bool) :
    (∃ c, Colors B x z c) ↔ ∃ tc : Key width → Fin 3,
      ∀ u, LocalOK (B u) (restrictions x u) (restrictions z u) (trits tc u) := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨fun i => c (.inr (i,0)),(specified B ..).mp ⟨c,h,fun _ => rfl⟩⟩
  · rintro ⟨tc,h⟩
    obtain ⟨c,hc,_⟩ := (specified B x z tc).mpr h
    exact ⟨c,hc⟩
end
end Pcx511.Tree
end

section
namespace Pcx511.Tree
open Pcx511.Compiler
noncomputable section
variable {X C T Q A : Type} [Fintype X] [Fintype C] [Fintype T] [Fintype Q] [Fintype A]
set_option synthInstance.maxSize 4000 in
abbrev HybridV (X C T Q A : Type) := Total (Hybrid.Signal X C T Q) (Hybrid.Edge X C Q) A (Fin 3)

set_option synthInstance.maxSize 4000 in
def hybridBag (lit : C → Fin 3 → X × Bool) (test : Q → Hybrid.Test X T) (obs : A → X) :
    Bag (HybridV X C T Q A) A T where
  graph := outputGraph (Hybrid.ends lit test) (Hybrid.read obs) Hybrid.pin
  fixed := Compiler.fixed CNF.tint
  port := outputPort _ _ _ _
  view := outputView _ _ _ _
  terminal := (⟨Hybrid.terminalName,fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩ : T ↪ Hybrid.Signal X C T Q).trans (Compiler.terminal _ _ _ _)
  maxDeg := host_degree _ _ _
  terminalDeg t := terminal_degree _ _ _ (Hybrid.terminalName t)
  separate := disjoint
  portDeg := port_degree _ _ _
  portFree := port_free _
  pinLeaf := fixed_leaf _ _ _ _ CNF.tint_ne
  boolView := view_boolean _ _ _ _

set_option synthInstance.maxSize 4000 in
theorem hybrid_ok (lit : C → Fin 3 → X × Bool) (test : Q → Hybrid.Test X T) (obs : A → X) (x z : A → Bool) (tc : T → Fin 3) :
    LocalOK (hybridBag lit test obs) x z tc ↔ (∀ a, z a = true → x a = true) ∧ ∃ u : X → Bool,
      (∀ a, u (obs a) = z a) ∧ CNF.Sat lit u ∧ ∀ q, u (test q).variableName = decide (tc (test q).trit = (test q).digit) :=
  Hybrid.graph_extension lit test obs tc x z

variable {J E : Type} [Fintype J] [DecidableEq J] [Fintype E]
variable (par : J → J) (width : J → Nat) (home : E → J)
variable (X C Q : J → Type) [∀ u, Fintype (X u)] [∀ u, Fintype (C u)] [∀ u, Fintype (Q u)]
set_option synthInstance.maxSize 4000 in
abbrev BagV (u : J) := HybridV (X u) (C u) (Trit par width u) (Q u) (EntryAt home u)
set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxSize 4000 in
instance bagFinite (u : J) : Fintype (BagV par width home X C Q u) := by unfold BagV; infer_instance

variable {par width home X C Q}
set_option synthInstance.maxSize 4000 in
def hybridFamily (lit : ∀ u, C u → Fin 3 → X u × Bool)
    (test : ∀ u, Q u → Hybrid.Test (X u) (Trit par width u)) (obs : ∀ u, EntryAt home u → X u) :
    Family (BagV par width home X C Q) par width home := fun u => hybridBag (lit u) (test u) (obs u)

set_option synthInstance.maxSize 4000 in
theorem hybrid_tree (lit : ∀ u, C u → Fin 3 → X u × Bool)
    (test : ∀ u, Q u → Hybrid.Test (X u) (Trit par width u)) (obs : ∀ u, EntryAt home u → X u)
    (x z : E → Bool) :
    (∃ col, Colors (hybridFamily lit test obs) x z col) ↔ (∀ e, z e = true → x e = true) ∧
      ∃ tc : Key width → Fin 3, ∀ u, ∃ b : X u → Bool,
      (∀ a : EntryAt home u, b (obs u a) = z a.1) ∧ CNF.Sat (lit u) b ∧
      ∀ q, b (test u q).variableName = decide (tc (test u q).trit.1.1 = (test u q).digit) := by
  rw [extension]
  constructor
  · rintro ⟨tc,h⟩
    have hh (u) := (hybrid_ok (lit u) (test u) (obs u) ..).mp (h u)
    exact ⟨fun e he => (hh (home e)).1 ⟨e,rfl⟩ he,tc,fun u => (hh u).2⟩
  · rintro ⟨hx,tc,h⟩
    exact ⟨tc,fun u => (hybrid_ok (lit u) (test u) (obs u) ..).mpr ⟨fun a => hx a.1,h u⟩⟩

set_option synthInstance.maxSize 4000 in
theorem hybrid_bag_size (u : J) : Fintype.card (BagV par width home X C Q u) =
    32*Fintype.card (X u) + 152*Fintype.card (C u) + 6*Fintype.card (EntryAt home u) + 54 +
    4*Fintype.card (Trit par width u) + 236*Fintype.card (Q u) :=
  Hybrid.size

end
end Pcx511.Tree
end

section
namespace Pcx511.Tree
noncomputable section
variable {J E : Type} [Fintype J] [DecidableEq J] [Fintype E]
theorem allEntries (home : E → J) : ∑ u, Fintype.card (EntryAt home u) = Fintype.card E := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv home)
theorem allTrits (par : J → J) (width : J → Nat) : ∑ u, Fintype.card (Trit par width u) = 2 * ∑ u, width u := by
  rw [← Fintype.card_sigma,Fintype.card_congr (Equiv.sigmaFiberEquiv (endBag (width := width) par))]
  simp [Key,Fintype.card_prod,Fintype.card_sigma,Nat.mul_comm]

set_option synthInstance.maxSize 4000 in
theorem hybrid_size (par : J → J) (width : J → Nat) (home : E → J) (X C Q : J → Type)
    [∀ u, Fintype (X u)] [∀ u, Fintype (C u)] [∀ u, Fintype (Q u)] :
    Fintype.card (Full (BagV par width home X C Q) width) =
      32*(∑ u, Fintype.card (X u)) + 152*(∑ u, Fintype.card (C u)) + 6*Fintype.card E + 54*Fintype.card J +
      13*(∑ u, width u) + 236*(∑ u, Fintype.card (Q u)) := by
  rw [size]
  simp only [hybrid_bag_size,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,allTrits,allEntries,Nat.cast_id]
  ring
end
end Pcx511.Tree
end


end PEqualNP.Outside.L_pcx_728.Library

/- The combinadic rank, one-hot weight counter, ripple recurrence and local checks
are adapted from JohanKRS's L-pcx-511 (PR 64314, Apache 2.0). The prescribed
scale and arbitrary incoming accumulator implement multiplication by a fixed radix. -/
namespace PEqualNP.Outside.L_pcx_728.Mixed.Scaled
open Library.RowTree511 Library.RowTree511.RankCircuit Library.RowTree511.Combinadic

def num (scale seed : Nat) (x : Nat → Bool) : Nat → Nat → Nat
  | 0, j => digit seed j
  | i+1, j => out (num scale seed x i) (digit (scale * increment i (weight (readStage x i)) (x i))) j

theorem num_lt (scale seed : Nat) (x : Nat → Bool) (i j : Nat) : num scale seed x i j < 3 := by
  cases i with
  | zero => exact digit_lt _ _
  | succ i => exact Nat.mod_lt _ (by decide)

theorem num_val (scale seed : Nat) (x : Nat → Bool) (i w : Nat) :
    number w (num scale seed x i) = (seed + scale * rank (readStage x i)) % 3^w := by
  induction i with
  | zero => simpa [num,readStage,rank] using number_digits w seed
  | succ i ih =>
    let z := scale * increment i (weight (readStage x i)) (x i)
    have h := @ripple_mod w z (num scale seed x i) (num scale seed x (i+1)) (car (num scale seed x i) (digit z))
      rfl (fun j _ => sum_eq _ _ _) (fun j _ => num_lt ..)
    rw [h,ih,rank_step,Nat.mul_add,←Nat.add_assoc,Nat.mod_add_mod]

structure Good (n w k scale : Nat) (s : Trace) : Prop where
  startCnt : ∀ j ≤ n, s.cnt 0 j = decide (j = 0)
  startDig : ∀ j < w, s.dig 0 j < 3
  stepCnt : ∀ i < n, ∀ j ≤ n, s.cnt (i+1) j = (if s.bit i then before (s.cnt i) j else s.cnt i j)
  startCarry : ∀ i < n, s.carry i 0 = false
  stepDig : ∀ i < n, ∀ v ≤ n, ∀ j < w, s.cnt i v = true →
    s.dig (i+1) j < 3 ∧
    s.dig i j + digit (scale * increment i v (s.bit i)) j + (s.carry i j).toNat =
      s.dig (i+1) j + 3 * (s.carry i (j+1)).toNat
  finalCnt : s.cnt n k = true

private theorem weight_tr (x : Nat → Bool) (i j : Nat) :
    decide (j = weight (readStage x (i+1))) =
    (if x i then before (fun q => decide (q = weight (readStage x i))) j
      else decide (j = weight (readStage x i))) := by
  cases h : x i <;> cases j <;> simp [h,readStage,weight,before]

theorem counters {n w k : Nat} {s : Trace} (h : Good n w k scale s) {i : Nat} (hi : i ≤ n) (j : Nat) (hj : j ≤ n) :
    s.cnt i j = decide (j = weight (readStage s.bit i)) := by
  induction i generalizing j with
  | zero => exact h.startCnt j hj
  | succ i ih =>
    rw [h.stepCnt i (by omega) j hj,weight_tr]
    cases hb : s.bit i <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact ih (by omega) _ hj
    · cases j with
      | zero => rfl
      | succ j => exact ih (by omega) j (by omega)

theorem last_weight {n w k : Nat} {s : Trace} (hk : k ≤ n) (h : Good n w k scale s) :
    weight (readStage s.bit n) = k := by
  have eq := counters h (i:=n) le_rfl k hk
  rw [h.finalCnt] at eq
  exact (of_decide_eq_true eq.symm).symm


theorem sum_ok {n w k scale : Nat} {s : Trace} (h : Good n w k scale s) {i : Nat} (hi : i ≤ n) :
    number w (s.dig i) = (number w (s.dig 0) + scale * rank (readStage s.bit i)) % 3^w := by
  induction i with
  | zero => simp [readStage,rank,Nat.mod_eq_of_lt (number_lt h.startDig)]
  | succ i ih =>
    let v := weight (readStage s.bit i)
    have hv : v ≤ n := (wt_le ..).trans (by omega)
    have chosen : s.cnt i v = true := (counters h (by omega) v hv).trans (by simp [v])
    have step := fun j hj => h.stepDig i (by omega) v hv j hj chosen
    have eq := @ripple_mod w (scale * increment i v (s.bit i)) (s.dig i) (s.dig (i+1)) (fun j => (s.carry i j).toNat)
      (by simp [h.startCarry i (by omega)]) (fun j hj => (step j hj).2) (fun j hj => (step j hj).1)
    rw [eq,ih (by omega),rank_step,Nat.mul_add,←Nat.add_assoc,Nat.mod_add_mod]

private def bit1 (n : Nat) := decide (n=1)
private theorem bit1_ok {n : Nat} (h : n ≤ 1) : (bit1 n).toNat=n := by interval_cases n <;> decide
def model (scale seed : Nat) (x : Nat → Bool) : Trace where
  bit := x
  cnt i k := decide (k = weight (readStage x i))
  lo i j := low (num scale seed x i j)
  hi i j := high (num scale seed x i j)
  carry i j := bit1 (car (num scale seed x i) (digit (scale*increment i (weight (readStage x i)) (x i))) j)

theorem model_digit (scale seed : Nat) (x : Nat → Bool) (i j : Nat) :
    (model scale seed x).dig i j = num scale seed x i j := unpack (num_lt ..)

theorem model_ok (scale seed : Nat) (x : Nat → Bool) (n w k : Nat) (hk : weight (readStage x n) = k) :
    Good n w k scale (model scale seed x) where
  startCnt _ _ := rfl
  startDig j _ := (model_digit scale seed x 0 j) ▸ digit_lt _ _
  stepCnt i _ j _ := weight_tr x i j
  startCarry _ _ := rfl
  stepDig := by
    intro i _ v _ j _ hv
    have hv' : v = weight (readStage x i) := of_decide_eq_true hv
    subst v
    let z := scale*increment i (weight (readStage x i)) (x i)
    have hc (q : Nat) : ((model scale seed x).carry i q).toNat = car (num scale seed x i) (digit z) q :=
      bit1_ok (car_le (num_lt scale seed x i) (digit_lt z) q)
    rw [model_digit,model_digit,hc,hc]
    exact ⟨num_lt ..,sum_eq _ _ _⟩
  finalCnt := decide_eq_true hk.symm

end PEqualNP.Outside.L_pcx_728.Mixed.Scaled

/- Bounded-arity constraints adapted from JohanKRS, L-pcx-511 (PR 64314). -/
namespace PEqualNP.Outside.L_pcx_728.Mixed.Scaled
open Library.RowTree511 Library.RowTree511.RankCircuit Library.RowTree511.LocalCNF
private theorem prev_ok (u : X n w → Bool) (i j : Nat) :
    LocalCNF.read u (prevR i j) = before ((interp u).cnt i) j := by
  by_cases h : j = 0 <;> simp [prevR,before,h,interp,LocalCNF.read]

def testCell (n w k scale : Nat) : Eqn n w → (Fin 8 → Ref n w) × ((Fin 8 → Bool) → Prop)
  | .inl v => (fun _ => cntR 0 v,fun b => b 0 = decide (v.val = 0))
  | .inr (.inl j) => (![digitR 0 j false,digitR 0 j true, .inl false,.inl false,.inl false,.inl false,.inl false,.inl false],
      fun b => packBit (b 0) (b 1) < 3)
  | .inr (.inr (.inl (i,v))) =>
    (![bitR i,cntR i v,prevR i v,cntR (i.val+1) v,.inl false,.inl false,.inl false,.inl false],
      fun b => b 3 = (if b 0 then b 2 else b 1))
  | .inr (.inr (.inr (.inl i))) => (fun _ => carR i 0, fun b => b 0 = false)
  | .inr (.inr (.inr (.inr (.inl (i,v,j))))) =>
    (![cntR i v,bitR i,digitR i j false,digitR i j true,carR i j,digitR (i.val+1) j false,
       digitR (i.val+1) j true,carR i (j.val+1)],
      fun b => b 0 = true → packBit (b 5) (b 6) < 3 ∧
        packBit (b 2) (b 3) + digit (scale * increment i v (b 1)) j + (b 4).toNat =
        packBit (b 5) (b 6) + 3*(b 7).toNat)
  | .inr (.inr (.inr (.inr (.inr _)))) => (fun _ => cntR n k,fun b => b 0 = true)

private instance decTest (n w k scale : Nat) (c : Eqn n w) (b : Fin 8 → Bool) : Decidable ((testCell n w k scale c).2 b) := by
  rcases c with v | j | ⟨i,v⟩ | i | ⟨i,v,j⟩ | u <;> dsimp only [testCell] <;> infer_instance

def constraints (n w k scale : Nat) : Blocks (X n w) (Eqn n w) 8 :=
  ⟨fun c => (testCell n w k scale c).1,fun c b => decide ((testCell n w k scale c).2 b)⟩

theorem constraints_iff (u : X n w → Bool) (k scale : Nat) :
    LocalCNF.Holds (constraints n w k scale) u ↔ Good n w k scale (interp u) := by
  classical
  change (∀ e, decide ((testCell n w k scale e).2 (fun j => LocalCNF.read u ((testCell n w k scale e).1 j))) = true) ↔ _
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun v hv => h (.inl ⟨v,by omega⟩),fun j hj => h (.inr (.inl ⟨j,hj⟩)),?_,
      fun i hi => h (.inr (.inr (.inr (.inl ⟨i,hi⟩)))),?_,h (.inr (.inr (.inr (.inr (.inr ())))))⟩
    · intro i hi v hv
      have eq := h (.inr (.inr (.inl (⟨i,hi⟩,⟨v,by omega⟩))))
      change (interp u).cnt (i+1) v = (if (interp u).bit i then LocalCNF.read u (prevR i v) else (interp u).cnt i v) at eq
      simpa only [prev_ok] using eq
    · intro i hi v hv j hj
      exact h (.inr (.inr (.inr (.inr (.inl (⟨i,hi⟩,⟨v,by omega⟩,⟨j,hj⟩))))))
  · intro h e
    rcases e with v | j | ⟨i,v⟩ | i | ⟨i,v,j⟩ | _
    · exact h.startCnt v (by omega)
    · exact h.startDig j j.isLt
    · change (interp u).cnt (i.val+1) v = (if (interp u).bit i then LocalCNF.read u (prevR i v) else (interp u).cnt i v)
      rw [prev_ok]
      exact h.stepCnt i i.isLt v (by omega)
    · exact h.startCarry i i.isLt
    · exact h.stepDig i i.isLt v (by omega) j j.isLt
    · exact h.finalCnt

theorem model_blocks (s : Trace) (h : Good n w k scale s) (hk : k ≤ n) :
    LocalCNF.Holds (constraints n w k scale) (encode s) := by
  apply (constraints_iff ..).mpr
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro j hj; simpa [hj] using h.startCnt j hj
  · intro j hj; simpa [hj] using h.startDig j hj
  · intro i hi j hj
    have prev : before ((interp (encode (n:=n) (w:=w) s)).cnt i) j = before (s.cnt i) j := by
      by_cases he : j = 0 <;> simp [before,he,show i ≤ n by omega,show j-1 ≤ n by omega]
    simpa only [ebit s hi,ecnt s (show i+1 ≤ n by omega) hj,ecnt s (show i ≤ n by omega) hj,prev] using h.stepCnt i hi j hj
  · intro i hi; simpa [hi] using h.startCarry i hi
  · intro i hi v hv j hj
    simpa only [ecnt s (show i ≤ n by omega) hv,ebit s hi,edig s (show i+1 ≤ n by omega) hj,
      edig s (show i ≤ n by omega) hj,ecar s hi (show j ≤ w by omega),ecar s hi (show j+1 ≤ w by omega)] using h.stepDig i hi v hv j hj
  · simpa [hk] using h.finalCnt


end PEqualNP.Outside.L_pcx_728.Mixed.Scaled

namespace PEqualNP.Outside.L_pcx_728.Mixed
open Library.RowTree511.Combinadic
open scoped BigOperators
abbrev Words {h : Nat} (b : Fin h → Nat) := (l : Fin h) → Fin (b l) → Bool
def radix {h : Nat} (b k : Fin h → Nat) (l : Fin h) := (b l).choose (k l)
def ranks {h : Nat} {b : Fin h → Nat} (x : Words b) (l : Fin h) := rank (List.ofFn (x l))
def ext {h : Nat} (f : Fin h → Nat) (d i : Nat) := if hi : i<h then f ⟨i,hi⟩ else d
@[simp] theorem ext_fin {h : Nat} (f : Fin h → Nat) (d : Nat) (i : Fin h) : ext f d i.val = f i := by simp [ext]
def scale {h : Nat} (b k : Fin h → Nat) (i : Nat) := ∏ j ∈ Finset.range i, ext (radix b k) 1 j
def accumulated {h : Nat} (b k : Fin h → Nat) (x : Words b) (i : Nat) :=
  ∑ j ∈ Finset.range i, scale b k j * ext (ranks x) 0 j
def code {h : Nat} (b k : Fin h → Nat) (x : Words b) := accumulated b k x h
def width {h : Nat} (b k : Fin h → Nat) := Nat.clog 3 (∏ l, radix b k l)

@[simp] theorem scale_zero {h : Nat} (b k : Fin h → Nat) : scale b k 0 = 1 := by simp [scale]
@[simp] theorem accumulated_zero {h : Nat} (b k : Fin h → Nat) (x : Words b) : accumulated b k x 0 = 0 := by simp [accumulated]
theorem scale_step {h : Nat} (b k : Fin h → Nat) (i : Fin h) : scale b k (i.val+1) = scale b k i.val * radix b k i := by simp [scale,Finset.prod_range_succ]
theorem acc_step {h : Nat} (b k : Fin h → Nat) (x : Words b) (i : Fin h) :
    accumulated b k x (i.val+1) = accumulated b k x i.val + scale b k i.val * ranks x i := by simp [accumulated,Finset.sum_range_succ]
theorem scale_all {h : Nat} (b k : Fin h → Nat) : scale b k h = ∏ i, radix b k i := by
  have eq := Fin.prod_univ_eq_prod_range (fun i => ext (radix b k) 1 i) h
  simpa [scale] using eq.symm

theorem acc_lt {h : Nat} {b k : Fin h → Nat} {x : Words b}
    (good : ∀ l, weight (List.ofFn (x l))=k l) {i : Nat} (hi : i≤h) :
    accumulated b k x i < scale b k i := by
  induction i with
  | zero => simp
  | succ i ih =>
    let l : Fin h := ⟨i,by omega⟩
    have rankok : ranks x l < radix b k l := by simpa [ranks,radix,good] using rank_lt (List.ofFn (x l))
    have old := ih (by omega)
    rw [acc_step b k x l,scale_step b k l]
    calc
      _ < scale b k l.val + scale b k l.val * ranks x l := Nat.add_lt_add_right old _
      _ = scale b k l.val * (ranks x l + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ rankok

theorem code_lt {h : Nat} {b k : Fin h → Nat} {x : Words b}
    (good : ∀ l, weight (List.ofFn (x l))=k l) : code b k x < ∏ l, radix b k l := by
  simpa [code,scale_all] using acc_lt good (i:=h) le_rfl
theorem power_width {h : Nat} (b k : Fin h → Nat) : (∏ l, radix b k l) ≤ 3^(width b k) :=
  (Nat.clog_le_iff_le_pow (by decide : 1<3)).mp le_rfl
theorem width_bound {h : Nat} (b k : Fin h → Nat) : width b k ≤ ∑ l, b l := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1<3)).mpr
  calc
    (∏ l, radix b k l) ≤ ∏ l, 3^(b l) := Finset.prod_le_prod (fun i _ => (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_left (by decide) _))
    _ = 3^(∑ l, b l) := by rw [Finset.prod_pow_eq_pow_sum]

theorem code_inj {h : Nat} {b k : Fin h → Nat} {x y : Words b}
    (hx : ∀ l, weight (List.ofFn (x l))=k l) (hy : ∀ l, weight (List.ofFn (y l))=k l)
    (same : code b k x=code b k y) : x=y := by
  have step {i : Nat} (le : i≤h) (eq : accumulated b k x i = accumulated b k y i) :
      ∀ l : Fin h, l.val < i → x l = y l := by
    induction i with
    | zero => omega
    | succ i ih =>
      let a : Fin h := ⟨i,by omega⟩
      rw [acc_step b k x a,acc_step b k y a] at eq
      have lx := acc_lt hx (i:=i) (by omega)
      have ly := acc_lt hy (i:=i) (by omega)
      have modEq := congrArg (· % scale b k i) eq
      change (accumulated b k x i + scale b k i * ranks x a) % _ = (accumulated b k y i + scale b k i * ranks y a) % _ at modEq
      simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lx,Nat.mod_eq_of_lt ly] at modEq
      intro l hl
      by_cases last : l.val=i
      · have e : l=a := Fin.ext last
        subst l
        rw [modEq] at eq
        have rankEq := Nat.eq_of_mul_eq_mul_left (show 0 < scale b k i by omega) (Nat.add_left_cancel eq)
        have wordEq := Library.RowTree511.Combinadic.injective (List.ofFn (x a)) (List.ofFn (y a)) (by simp) ((hx a).trans (hy a).symm) rankEq
        exact List.ofFn_injective wordEq
      · exact ih (by omega) modEq l (by omega)
  funext l;exact step (i:=h) le_rfl same l l.isLt
end PEqualNP.Outside.L_pcx_728.Mixed

namespace PEqualNP.Outside.L_pcx_728.Mixed
open Library.RowTree511 Library.RowTree511.RankCircuit Library.Pcx511
abbrev Raw {h : Nat} (b : Fin h → Nat) (w : Nat) :=
  (Σ l, X (b l) w) ⊕ (Fin (h+1) × Fin w × Bool)
abbrev Eq {h : Nat} (b : Fin h → Nat) (w : Nat) :=
  (Σ l, Eqn (b l) w) ⊕ (Fin h × Bool × Fin w × Bool) ⊕ (Fin w × Bool)
abbrev Var {h : Nat} (b : Fin h → Nat) (w : Nat) := LocalCNF.Var (Raw b w) (Eq b w) 8
abbrev Clause {h : Nat} (b : Fin h → Nat) (w : Nat) := LocalCNF.Index (Eq b w) 8
abbrev group {h w : Nat} {b : Fin h → Nat} (u : Raw b w → Bool) (l : Fin h) :=
  fun v : X (b l) w => u (.inl ⟨l,v⟩)
abbrev bound {h w : Nat} {b : Fin h → Nat} (u : Raw b w → Bool) (i : Fin (h+1)) (j : Fin w) (s : Bool) :=
  u (.inr (i,j,s))
def endpoint {h : Nat} (l : Fin h) (last : Bool) : Fin (h+1) :=
  if last then l.succ else l.castSucc
def digitVar {n w : Nat} (last : Bool) (j : Fin w) (s : Bool) : X n w :=
  .inr (.inr (.inl (if last then Fin.last n else 0,j,s)))
private def liftW {h w : Nat} {b : Fin h → Nat} (l : Fin h) : LocalCNF.Wire (X (b l) w) → LocalCNF.Wire (Raw b w)
  | .inl a => .inl a
  | .inr v => .inr (.inl ⟨l,v⟩)
private theorem lift_read {h w : Nat} {b : Fin h → Nat} (l : Fin h) (x : LocalCNF.Wire (X (b l) w)) (u : Raw b w → Bool) :
    LocalCNF.read u (liftW l x) = LocalCNF.read (group u l) x := by cases x <;> rfl
private def rawPort {h w : Nat} (b k : Fin h → Nat) : Eq b w → Fin 8 → LocalCNF.Wire (Raw b w)
  | .inl ⟨l,e⟩, j => liftW l ((Scaled.constraints (b l) w (k l) (scale b k l.val)).port e j)
  | .inr (.inl (l,t,j,s)), z =>
    if z=0 then .inr (.inr (endpoint l t,j,s)) else .inr (.inl ⟨l,digitVar t j s⟩)
  | .inr (.inr (j,s)), _ => .inr (.inr (0,j,s))
private def rawTest {h w : Nat} (b k : Fin h → Nat) : Eq b w → (Fin 8 → Bool) → Bool
  | .inl ⟨l,e⟩, row => (Scaled.constraints (b l) w (k l) (scale b k l.val)).test e row
  | .inr (.inl _), row => row 0 == row 1
  | .inr (.inr _), row => !(row 0)
def rawBlocks {h : Nat} (b k : Fin h → Nat) (w : Nat) : LocalCNF.Blocks (Raw b w) (Eq b w) 8 :=
  ⟨rawPort b k,rawTest b k⟩

def lit {h : Nat} (b k : Fin h → Nat) (w : Nat) := LocalCNF.lit (rawBlocks b k w)
def viewPin {h w : Nat} {b : Fin h → Nat} (l : Fin h) (i : Fin (b l)) : Var b w :=
  .inl (.inl ⟨l,.inl i.rev⟩)
def hybridTest {h w : Nat} {b : Fin h → Nat} (q : Fin w × Bool) : Hybrid.Test (Var b w) (Fin w) :=
  ⟨.inl (.inr (Fin.last h,q.1,q.2)),q.1,testedDigit q.2⟩

structure HoldsRaw {h w : Nat} (b k : Fin h → Nat) (u : Raw b w → Bool) : Prop where
  holds : ∀ l, LocalCNF.Holds (Scaled.constraints (b l) w (k l) (scale b k l.val)) (group u l)
  glue : ∀ l t j s, bound u (endpoint l t) j s = group u l (digitVar t j s)
  zero : ∀ j s, bound u 0 j s = false

theorem holds_iff {h w : Nat} (b k : Fin h → Nat) (u : Raw b w → Bool) :
    LocalCNF.Holds (rawBlocks b k w) u ↔ HoldsRaw b k u := by
  constructor
  · intro hs
    constructor
    · intro l e
      simpa only [rawBlocks,rawTest,rawPort,lift_read] using hs (.inl ⟨l,e⟩)
    · intro l t j s
      have e := hs (.inr (.inl (l,t,j,s)))
      change (bound u (endpoint l t) j s == group u l (digitVar t j s)) = true at e
      exact beq_iff_eq.mp e
    · intro j s
      have e := hs (.inr (.inr (j,s)))
      change (!bound u 0 j s) = true at e
      simpa using e
  · intro hs e
    rcases e with ⟨l,j⟩ | ⟨l,t,j,s⟩ | ⟨j,s⟩
    · simpa only [rawBlocks,rawTest,rawPort,lift_read] using hs.holds l j
    · change (bound u (endpoint l t) j s == group u l (digitVar t j s)) = true
      exact beq_iff_eq.mpr (hs.glue l t j s)
    · change (!bound u 0 j s) = true
      simp [hs.zero]

end PEqualNP.Outside.L_pcx_728.Mixed

namespace PEqualNP.Outside.L_pcx_728.Mixed
open Library.RowTree511 Library.RowTree511.RankCircuit Library.RowTree511.Combinadic

def portBits {h w : Nat} {b : Fin h → Nat} (u : Raw b w → Bool) (x : Words b) :=
  ∀ l (i : Fin (b l)), group u l (.inl i.rev) = x l i
def portTrits {h w : Nat} {b : Fin h → Nat} (u : Raw b w → Bool) (t : Fin w → Fin 3) :=
  ∀ (j : Fin w) (s : Bool), bound u (Fin.last h) j s = decide (t j = testedDigit s)

theorem input_reverse (z : Fin n → Bool) (i : Fin n) :
    inputStream (List.ofFn z) i.val = z i.rev := by
  have h : i.val < (List.ofFn z).reverse.length := by simp
  simp [inputStream,List.getElem_reverse,Fin.rev]
  congr 1; apply Fin.ext; simp; omega

theorem input_word {h w : Nat} {b : Fin h → Nat} {u : Raw b w → Bool} {x : Words b}
    (hi : portBits u x) (l : Fin h) : readStage (interp (group u l)).bit (b l) = List.ofFn (x l) := by
  have r : readStage (inputStream (List.ofFn (x l))) (b l) = List.ofFn (x l) := by simpa using input_ok (List.ofFn (x l))
  apply Eq.trans _ r
  apply stage_congr;intro i ih
  let j : Fin (b l) := ⟨i,ih⟩
  change LocalCNF.read (group u l) (bitR i) = _
  rw [input_reverse (x l) j]
  simpa [bitR,ih,LocalCNF.read,j] using hi l j.rev

def boundDig {h w : Nat} {b : Fin h → Nat} (u : Raw b w → Bool) (l : Fin (h+1)) (j : Nat) :=
  if hj : j < w then packBit (bound u l ⟨j,hj⟩ false) (bound u l ⟨j,hj⟩ true) else 0

private theorem read_link {h w : Nat} {b k : Fin h → Nat} {u : Raw b w → Bool}
    (hu : HoldsRaw b k u) (l : Fin h) (s : Bool) (j : Fin w) :
    boundDig u (endpoint l s) j.val = (interp (group u l)).dig (if s then b l else 0) j.val := by
  rw [boundDig,dif_pos j.isLt,hu.glue,hu.glue]
  cases s <;> simp [digitVar,Trace.dig,interp,digitR,j.isLt,LocalCNF.read,Fin.last]

theorem trit_pair (a b : Bool) (t : Fin 3) :
    packBit a b = t.val ↔ a=decide (t=testedDigit false) ∧ b=decide (t=testedDigit true) := by revert a b t;decide +kernel

theorem raw_sound {h w : Nat} {b k : Fin h → Nat} (hk : ∀ l,k l ≤ b l)
    (hw : (∏ l, radix b k l) ≤ 3^w) {x : Words b} {t : Fin w → Fin 3} {u : Raw b w → Bool}
    (hu : HoldsRaw b k u) (hi : portBits u x) (ho : portTrits u t) :
    (∀ l, weight (List.ofFn (x l))=k l) ∧ code b k x = value (List.ofFn t) := by
  have models (l : Fin h) := (Scaled.constraints_iff _ _ _).mp (hu.holds l)
  have good (l : Fin h) : weight (List.ofFn (x l)) = k l := by
    rw [←input_word hi];exact Scaled.last_weight (hk l) (models l)
  let numAt (i : Fin (h+1)) := number w (boundDig u i)
  have beginAt : numAt 0 = 0 := by
    have zero := @number_congr w (boundDig u 0) (digit 0) (by
      intro j hj;simp [boundDig,hj,hu.zero,packBit,digit])
    simpa [numAt,number_digits] using zero
  have step (l : Fin h) : numAt l.succ = (numAt l.castSucc + scale b k l.val * ranks x l) % 3^w := by
    have first : numAt l.castSucc = number w ((interp (group u l)).dig 0) :=
      number_congr (fun j hj => read_link hu l false ⟨j,hj⟩)
    have last : numAt l.succ = number w ((interp (group u l)).dig (b l)) :=
      number_congr (fun j hj => read_link hu l true ⟨j,hj⟩)
    rw [last,first,Scaled.sum_ok (models l) (i:=b l) le_rfl,input_word hi];rfl
  have folded (i : Nat) (le : i≤h) : numAt ⟨i,by omega⟩ = accumulated b k x i % 3^w := by
    induction i with
    | zero => simpa using beginAt
    | succ i ih =>
      let l : Fin h := ⟨i,by omega⟩
      change numAt l.succ = _
      rw [step,acc_step b k x l]
      have old : numAt l.castSucc = accumulated b k x i % 3^w := ih (by omega)
      rw [old,Nat.mod_add_mod]
  have last : numAt (Fin.last h) = code b k x := by
    have res := folded h le_rfl
    change numAt (Fin.last h) = code b k x % 3^w at res
    rwa [Nat.mod_eq_of_lt ((code_lt good).trans_le hw)] at res
  refine ⟨good,last.symm.trans ?_⟩
  rw [←code_value]
  apply number_congr
  intro j hj
  let v : Fin w := ⟨j,hj⟩
  change boundDig u (Fin.last h) j = entries t j
  rw [boundDig,dif_pos hj,entries,dif_pos hj]
  exact (trit_pair _ _ (t v)).2 ⟨ho v false,ho v true⟩

end PEqualNP.Outside.L_pcx_728.Mixed

namespace PEqualNP.Outside.L_pcx_728.Mixed
open Library.RowTree511 Library.RowTree511.RankCircuit
private theorem per_group (n w R : Nat) (nR : n+1≤R) (wR : w≤R) :
    Fintype.card (X n w) ≤ 10*((n+1)*R^2) ∧
    Fintype.card (Eqn n w) ≤ 10*((n+1)*R^2) := by
  have hn : n ≤ n+1 := by omega
  have h0 : 1≤R := by omega
  have hR : R≤R^2 := by exact Nat.le_self_pow (by decide) _
  have a : n+1 ≤ (n+1)*R^2 := by simpa using Nat.mul_le_mul_left (n+1) (h0.trans hR)
  have b : (n+1)*R ≤ (n+1)*R^2 := Nat.mul_le_mul_left _ hR
  have c : n*(n+1)*w ≤ (n+1)*R^2 := by rw [pow_two,←Nat.mul_assoc];gcongr
  have d : (n+1)^2 ≤ (n+1)*R := by rw [pow_two];gcongr
  have e : n*(w+1) ≤ (n+1)*R+(n+1) := by rw [←Nat.mul_add_one];gcongr
  have f : (n+1)*w ≤ (n+1)*R := Nat.mul_le_mul_left _ wR
  have g : w ≤ (n+1)*R := by simpa using Nat.mul_le_mul (show 1≤n+1 by omega) wR
  have hh : n*(n+1) ≤ (n+1)*R := Nat.mul_le_mul hn nR
  rw [(counts n w).1,(counts n w).2]
  rw [Nat.mul_assoc 2 (n+1) w]
  constructor <;> omega

theorem raw_counts {h : Nat} (b : Fin h → Nat) (w : Nat) (hw : w ≤ ∑ l, b l) :
    let R := (∑ l, b l)+h+1
    Fintype.card (Raw b w) ≤ 20*R^3 ∧ Fintype.card (Eq b w) ≤ 20*R^3 := by
  let R := (∑ l, b l)+h+1
  have pos : 1≤R := by dsimp [R];omega
  have hR : h+1≤R := by dsimp [R];omega
  have wR : w≤R := by dsimp [R];omega
  have bn (l : Fin h) : b l + 1 ≤ R := by
    have le := Finset.single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    dsimp [R];omega
  have sums : (∑ l,10*((b l+1)*R^2)) ≤ 10*R^3 := by
    calc
      _ = 10 * ((∑ l, (b l+1))*R^2) := by rw [←Finset.mul_sum,←Finset.sum_mul]
      _ ≤ 10*(R*R^2) := by
        have z : (∑ l,(b l+1)) ≤ R := by simp [Finset.sum_add_distrib,R]
        gcongr
      _ = _ := by ring
  have xx : (∑ l, Fintype.card (X (b l) w)) ≤ 10*R^3 := (Finset.sum_le_sum (fun l _ => (per_group (b l) w R (bn l) wR).1)).trans sums
  have ee : (∑ l, Fintype.card (Eqn (b l) w)) ≤ 10*R^3 := (Finset.sum_le_sum (fun l _ => (per_group (b l) w R (bn l) wR).2)).trans sums
  have RR : R*R ≤ R^3 := by calc
    R*R ≤ R*R*R := Nat.le_mul_of_pos_right _ pos
    _ = _ := by ring
  have ih : (h+1)*w ≤ R^3 := (Nat.mul_le_mul hR wR).trans RR
  have iw : h*w ≤ R^3 := (Nat.mul_le_mul (by omega : h≤R) wR).trans RR
  have jw : w≤R^3 := wR.trans (Nat.le_self_pow (by decide) _)
  change Fintype.card (Raw b w) ≤ 20*R^3 ∧ Fintype.card (Eq b w) ≤ 20*R^3
  have rf : Fintype.card (Raw b w) = (∑ l, Fintype.card (X (b l) w)) + (h+1)*(w*2) := by
    simp only [Raw,Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,Fintype.card_bool]
  have cf : Fintype.card (Eq b w) = (∑ l, Fintype.card (Eqn (b l) w)) + (h*(2*(w*2)) + w*2) := by
    simp only [Eq,Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,Fintype.card_bool]
  rw [rf,cf]
  constructor <;> nlinarith only [xx,ee,ih,iw,jw]

theorem cubic {h : Nat} (b k : Fin h → Nat) :
    let w := width b k
    let R := (∑ l,b l)+h+1
    Fintype.card (Var b w) ≤ 200000*R^3 ∧ Fintype.card (Clause b w) ≤ 200000*R^3 ∧
    Fintype.card (Fin w × Bool) ≤ 2*R := by
  let w := width b k
  let R := (∑ l,b l)+h+1
  have hw := width_bound b k
  obtain ⟨x,e⟩ := raw_counts b w hw
  obtain ⟨v,c⟩ := LocalCNF.counts (Raw b w) (Eq b w) 8
  change Fintype.card (LocalCNF.Var (Raw b w) (Eq b w) 8) ≤ 200000*R^3 ∧
    Fintype.card (LocalCNF.Index (Eq b w) 8) ≤ 200000*R^3 ∧ Fintype.card (Fin w × Bool) ≤ 2*R
  have Rp : 0<R := by dsimp [R];omega
  have pos : 0<R^3 := pow_pos Rp _
  change Fintype.card (Raw b w) ≤ 20*R^3 at x
  change Fintype.card (Eq b w) ≤ 20*R^3 at e
  have le : w≤R := by dsimp [w,R];omega
  constructor
  · rw [v];norm_num only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul];omega
  constructor
  · rw [c];norm_num only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul];omega
  · simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm w 2] using Nat.mul_le_mul_left 2 le
end PEqualNP.Outside.L_pcx_728.Mixed

namespace PEqualNP.Outside.L_pcx_728.Mixed
open Library.RowTree511 Library.RowTree511.RankCircuit Library.RowTree511.Combinadic Library.Pcx511
private def chooseBit (d : Nat) (s : Bool) := if s then high d else low d
private theorem test_value (t : Fin w → Fin 3) (j : Fin w) :
    digit (value (List.ofFn t)) j.val = (t j).val := by
  have ht : value (List.ofFn t) < 3^w := by rw [←code_value];exact number_lt (fun i _ => entries_lt t i)
  have n : number w (digit (value (List.ofFn t))) = number w (entries t) := by rw [number_digits,code_value,Nat.mod_eq_of_lt ht]
  simpa [entries,j.isLt] using number_inj (fun i _ => digit_lt _ _) (fun i _ => entries_lt t i) n j.val j.isLt
private theorem choose_test (t : Fin 3) (s : Bool) : chooseBit t.val s = decide (t=testedDigit s) := by revert t s;decide +kernel

theorem raw_complete {h w : Nat} {b k : Fin h → Nat} (hk : ∀ l,k l≤b l)
    {x : Words b} {t : Fin w → Fin 3} (weightOk : ∀ l, weight (List.ofFn (x l))=k l)
    (hex : code b k x = value (List.ofFn t)) :
    ∃ u : Raw b w → Bool, HoldsRaw b k u ∧ portBits u x ∧ portTrits u t := by
  let words (l : Fin h) := List.ofFn (x l)
  let stream (l : Fin h) := inputStream (words l)
  let seed (l : Fin h) := accumulated b k x l.val
  let trace (l : Fin h) := Scaled.model (scale b k l.val) (seed l) (stream l)
  let u : Raw b w → Bool := Sum.elim (fun p => encode (trace p.1) p.2)
    (fun ⟨i,j,s⟩ => chooseBit (digit (accumulated b k x i.val) j.val) s)
  have ordered (l : Fin h) : readStage (stream l) (b l) = words l := by simpa [stream,words] using input_ok (words l)
  have finish (l : Fin h) (j : Fin w) : Scaled.num (scale b k l.val) (seed l) (stream l) (b l) j.val =
      digit (accumulated b k x (l.val+1)) j.val := by
    have hval := Scaled.num_val (scale b k l.val) (seed l) (stream l) (b l) w
    rw [ordered] at hval
    have both : number w (Scaled.num (scale b k l.val) (seed l) (stream l) (b l)) = number w (digit (accumulated b k x (l.val+1))) := by
      rw [number_digits,acc_step];exact hval
    exact number_inj (fun i _ => Scaled.num_lt ..) (fun i _ => digit_lt _ _) both j.val j.isLt
  refine ⟨u,?_,?_,?_⟩
  · constructor
    · intro l
      exact Scaled.model_blocks (trace l) (Scaled.model_ok _ _ _ _ _ _ (by rw [ordered];exact weightOk l)) (hk l)
    · intro l side j s
      cases side <;> cases s
      · rfl
      · rfl
      · change low (digit (accumulated b k x (l.val+1)) j.val) = low (Scaled.num _ _ _ _ _)
        exact congrArg low (finish l j).symm
      · change high (digit (accumulated b k x (l.val+1)) j.val) = high (Scaled.num _ _ _ _ _)
        exact congrArg high (finish l j).symm
    · intro j s;cases s <;> simp [bound,u,chooseBit,low,high,digit]
  · intro l i
    change inputStream (List.ofFn (x l)) i.rev.val = x l i
    simpa only [Fin.rev_rev] using input_reverse (x l) i.rev
  · intro j s
    change chooseBit (digit (code b k x) j.val) s = _
    rw [hex,test_value,choose_test]

theorem vector_hybrid {h w : Nat} (b k : Fin h → Nat) (hk : ∀ l, k l≤b l)
    (hw : (∏ l, radix b k l) ≤ 3^w) (x : Words b) (t : Fin w → Fin 3) :
    (∃ v : Var b w → Bool, (∀ l (i : Fin (b l)), v (viewPin l i) = x l i) ∧ CNF.Sat (lit b k w) v ∧
      ∀ q : Fin w × Bool, v (hybridTest (b:=b) q).variableName = decide (t (hybridTest (b:=b) q).trit = (hybridTest (b:=b) q).digit)) ↔
    (∀ l, weight (List.ofFn (x l)) = k l) ∧ code b k x = value (List.ofFn t) := by
  constructor
  · rintro ⟨v,hi,hs,ho⟩
    let u : Raw b w → Bool := fun a => v (.inl a)
    have raw := (LocalCNF.exact (rawBlocks b k w) u).mpr ⟨v,fun _ => rfl,hs⟩
    exact raw_sound hk hw ((holds_iff b k u).mp raw) hi (fun j s => ho (j,s))
  · rintro ⟨hf,he⟩
    obtain ⟨u,hu,hi,ho⟩ := raw_complete hk hf he
    obtain ⟨v,hv,hs⟩ := (LocalCNF.exact (rawBlocks b k w) u).mp ((holds_iff b k u).mpr hu)
    refine ⟨v,?_,hs,?_⟩
    · intro l i;exact (hv _).trans (hi l i)
    · rintro ⟨j,s⟩;exact (hv _).trans (ho j s)


/-- Canonical little-endian ternary boundary word. -/
def codeTrits {h : Nat} (b k : Fin h → Nat) (x : Words b) (j : Fin (width b k)) : Fin 3 :=
  ⟨digit (code b k x) j.val,digit_lt ..⟩

theorem codeTrits_value {h : Nat} {b k : Fin h → Nat} {x : Words b}
    (weightOk : ∀ l, weight (List.ofFn (x l)) = k l) :
    value (List.ofFn (codeTrits b k x)) = code b k x := by
  rw [←code_value]
  have both := @number_congr (width b k) (entries (codeTrits b k x)) (digit (code b k x)) (by
    intro j hj;simp [entries,hj,codeTrits])
  rw [both,number_digits,Nat.mod_eq_of_lt ((code_lt weightOk).trans_le (power_width b k))]

theorem codeTrits_inj {h : Nat} {b k : Fin h → Nat} {x y : Words b}
    (hx : ∀ l, weight (List.ofFn (x l))=k l) (hy : ∀ l, weight (List.ofFn (y l))=k l)
    (same : codeTrits b k x=codeTrits b k y) : x=y := by
  apply code_inj hx hy
  rw [←codeTrits_value hx,←codeTrits_value hy,same]

end PEqualNP.Outside.L_pcx_728.Mixed

/- The local graph compiler and size formula are JohanKRS's L-pcx-511, PR #64314.
This interface preserves every prescribed separator digit through graph assembly. -/
namespace PEqualNP.Outside.L_pcx_728.Transport
open Library.Pcx511 Library.Pcx511.Tree Library.Pcx511.Channel
open scoped Classical BigOperators
noncomputable section

abbrev Nodes (m : Nat) := Fin (m+1)
abbrev Cells (n : Nat) := Fin n × Fin n
abbrev Trace (n : Nat) := Finset (Fin n) × Finset (Fin n)
abbrev Digits {J : Type} (width : J → Nat) := (u : J) → Fin (width u) → Fin 3

structure BagData {n m : Nat} (par : Nodes m → Nodes m) (width : Nodes m → Nat)
    (home : Cells n → Nodes m) where
  X : Nodes m → Type
  C : Nodes m → Type
  Q : Nodes m → Type
  [finiteX : ∀ u, Fintype (X u)]
  [finiteC : ∀ u, Fintype (C u)]
  [finiteQ : ∀ u, Fintype (Q u)]
  lit : ∀ u, C u → Fin 3 → X u × Bool
  test : ∀ u, Q u → Hybrid.Test (X u) (Trit par width u)
  obs : ∀ u, EntryAt home u → X u

instance {n m : Nat} {par : Nodes m → Nodes m} {width : Nodes m → Nat} {home : Cells n → Nodes m}
    (D : BagData par width home) (u : Nodes m) : Fintype (D.X u) := D.finiteX u
instance {n m : Nat} {par : Nodes m → Nodes m} {width : Nodes m → Nat} {home : Cells n → Nodes m}
    (D : BagData par width home) (u : Nodes m) : Fintype (D.C u) := D.finiteC u
instance {n m : Nat} {par : Nodes m → Nodes m} {width : Nodes m → Nat} {home : Cells n → Nodes m}
    (D : BagData par width home) (u : Nodes m) : Fintype (D.Q u) := D.finiteQ u

namespace BagData
variable {n m : Nat} {par : Nodes m → Nodes m} {width : Nodes m → Nat}
    {home : Cells n → Nodes m} (D : BagData par width home)

def Holds (z : Finset (Cells n)) (digits : Digits width) : Prop :=
  ∀ u, ∃ b : D.X u → Bool,
    (∀ a : EntryAt home u, b (D.obs u a) = decide (a.1 ∈ z)) ∧
    CNF.Sat (D.lit u) b ∧ ∀ q, b (D.test u q).variableName =
      decide (digits (D.test u q).trit.1.1.1 (D.test u q).trit.1.1.2 = (D.test u q).digit)

abbrev Vertex (u : Nodes m) := BagV par width home D.X D.C D.Q u
abbrev family : Family D.Vertex par width home := hybridFamily D.lit D.test D.obs
abbrev Host := Full D.Vertex width

def cost := 32*(∑ u, Fintype.card (D.X u)) + 152*(∑ u, Fintype.card (D.C u)) +
  6*(n*n) + 54*(m+1) + 13*(∑ u, width u) + 236*(∑ u, Fintype.card (D.Q u))

theorem size_eq_cost : Fintype.card D.Host = D.cost := by
  simpa only [Host,Vertex,cost,Cells,Nodes,Fintype.card_prod,Fintype.card_fin] using
    hybrid_size par width home D.X D.C D.Q

theorem specified_colors (x z : Finset (Cells n)) (dt : Digits width) :
    (∃ c, Colors D.family (fun e => decide (e ∈ x)) (fun e => decide (e ∈ z)) c ∧
      ∀ i : Key width, c (.inr (i,0)) = dt i.1 i.2) ↔ z ⊆ x ∧ D.Holds z dt := by
  rw [specified D.family _ _ (fun i => dt i.1 i.2)]
  constructor
  · intro h
    have hh (u) := (hybrid_ok (D.lit u) (D.test u) (D.obs u) ..).mp (h u)
    refine ⟨?_,fun u => (hh u).2⟩
    intro e he
    exact of_decide_eq_true ((hh (home e)).1 ⟨e,rfl⟩ (decide_eq_true he))
  · rintro ⟨hz, h⟩ u
    apply (hybrid_ok (D.lit u) (D.test u) (D.obs u) ..).mpr
    exact ⟨fun a ha => decide_eq_true (hz (of_decide_eq_true ha)),h u⟩

end BagData
end
end PEqualNP.Outside.L_pcx_728.Transport

/- Degree transport follows JohanKRS's L-pcx-511, PR #64314. The fiber equivalence
also keeps the ordering of each separator's physical vertices. -/
namespace PEqualNP.Outside.L_pcx_728.Transport
open Library.Pcx511 Library.Pcx511.Tree Library.Pcx511.Channel
open scoped Classical BigOperators
noncomputable section

theorem degree_equiv {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (G : SimpleGraph A) (b : B) :
    degreeOf (G.comap e.symm) b = degreeOf G (e.symm b) := by
  classical
  have H : Finset.univ.filter ((G.comap e.symm).Adj b) = (Finset.univ.filter (G.Adj (e.symm b))).map e.toEmbedding := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,Equiv.coe_toEmbedding]
    change G.Adj (e.symm b) (e.symm y) ↔ ∃ a, G.Adj (e.symm b) a ∧ e a = y
    constructor
    · exact fun h => ⟨e.symm y,h,e.apply_symm_apply _⟩
    · rintro ⟨a,ha,rfl⟩
      simpa using ha
  exact (congrArg Finset.card H).trans (Finset.card_map _)

def fiberEquiv {A B : Type} (e : A ≃ B) (P : A → Prop) : {a // P a} ≃ {b // P (e.symm b)} where
  toFun a := ⟨e a, by simpa only [Equiv.symm_apply_apply] using a.2⟩
  invFun b := ⟨e.symm b,b.2⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)

variable {J E : Type} {V : J → Type} {width : J → Nat} {par : J → J} {home : E → J}


def separatorPositions (u : J) : Fin (width u) ≃ {v : Full V width // place (par := par) v = .inr u} := by
  let f : Fin (width u) → {v : Full V width // place (par := par) v = .inr u} :=
    fun i => ⟨.inr (⟨u,i⟩,0),rfl⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j eq
    apply sigma_mk_injective (β := fun u => Fin (width u))
    exact congrArg Prod.fst (Sum.inr.inj (congrArg Subtype.val eq))
  · rintro ⟨(p|⟨⟨v,j⟩,k⟩),h⟩
    · contradiction
    · fin_cases k <;> try contradiction
      change Sum.inr v = Sum.inr u at h
      cases Sum.inr.inj h
      exact ⟨j,rfl⟩

variable {A : Type} (e : Full V width ≃ A)
abbrev Sep (u : J) := {v : A // place (par := par) (e.symm v) = .inr u}
def positions (u : J) : Fin (width u) ≃ Sep (par := par) e u :=
  (separatorPositions (V := V) (par := par) u).trans (fiberEquiv e _)

@[simp] theorem position_val (u : J) (i : Fin (width u)) :
    ((positions (par := par) e u i).val) = e (.inr (⟨u,i⟩,0)) := rfl

def encodeAt {S : Type} (enc : (u : J) → S → Fin (width u) → Fin 3)
    (u : J) (s : S) (v : Sep (par := par) e u) : Fin 3 :=
  enc u s ((positions e u).symm v)

theorem encodeAt_eq {S : Type} (enc : (u : J) → S → Fin (width u) → Fin 3)
    (u : J) (s t : S) : encodeAt (par := par) e enc u s = encodeAt e enc u t ↔ enc u s = enc u t := by
  constructor
  · intro eq
    funext i
    simpa only [encodeAt,Equiv.symm_apply_apply] using congrFun eq (positions e u i)
  · intro eq
    funext v
    exact congrFun eq _

theorem word_eq {S : Type} (enc : (u : J) → S → Fin (width u) → Fin 3)
    (word : (u : J) → Sep (par := par) e u → Fin 3) (u : J) (s : S) :
    (fun i => word u (positions e u i)) = enc u s ↔ word u = encodeAt e enc u s := by
  constructor
  · intro eq
    funext v
    simpa only [Equiv.apply_symm_apply,encodeAt] using congrFun eq ((positions e u).symm v)
  · intro eq
    funext i
    simpa only [encodeAt,Equiv.symm_apply_apply] using congrFun eq (positions e u i)

theorem proper_back {G : SimpleGraph (Full V width)} {c : A → Fin 3}
    (hc : Proper (G.comap e.symm) c) : Proper G (c ∘ e) := by
  intro v w adj
  apply hc (e v) (e w)
  change G.Adj (e.symm (e v)) (e.symm (e w))
  simpa using adj

theorem pins_back {fix : Full V width → Option (Fin 3)} {c : A → Fin 3}
    (hc : Leaves.pins (fix ∘ e.symm) c) : Leaves.pins fix (c ∘ e) := by
  intro v a hv
  exact hc (e v) a (by simpa using hv)

namespace BagData
variable {n m : Nat} {par : Nodes m → Nodes m} {width : Nodes m → Nat} {home : Cells n → Nodes m}
    (D : BagData par width home) {A : Type} (e : D.Host ≃ A)

def Ok (x : Finset (Cells n)) (c : A → Fin 3) : Prop :=
  Proper ((graph D.family).comap e.symm) c ∧ Leaves.pins (fixed D.family ∘ e.symm) c ∧
    ∀ a, a ∉ x → c (e (port D.family a)) = 1

theorem specified_fin (x z : Finset (Cells n)) (word : (u : Nodes m) → Sep (par := par) e u → Fin 3) :
    (∃ c, D.Ok e x c ∧ (∀ a, c (e (view D.family a)) = if a ∈ z then 1 else 0) ∧
      ∀ u (v : Sep (par := par) e u), c v.val = word u v) ↔
      z ⊆ x ∧ D.Holds z (fun u i => word u (positions e u i)) := by
  rw [← D.specified_colors]
  constructor
  · rintro ⟨c,⟨hg,hp,hx⟩,hz,hw⟩
    refine ⟨c ∘ e,⟨proper_back e hg,pins_back e hp,?_,?_⟩,?_⟩
    · intro a ha
      exact hx a (of_decide_eq_false ha)
    · intro a
      by_cases ha : a ∈ z <;> simpa [Compiler.col,ha] using hz a
    · rintro ⟨u,i⟩
      exact hw u (positions e u i)
  · rintro ⟨c,⟨hg,hp,hx,hz⟩,hw⟩
    refine ⟨c ∘ e.symm,⟨fun a b => hg (e.symm a) (e.symm b),fun a => hp (e.symm a),?_⟩,?_,?_⟩
    · intro a ha
      simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hx a (decide_eq_false ha)
    · intro a
      simpa only [Compiler.col,decide_eq_true_eq,Function.comp_apply,Equiv.symm_apply_apply] using hz a
    · intro u v
      obtain ⟨i,rfl⟩ := (positions e u).surjective v
      simpa only [Function.comp_apply,position_val,Equiv.symm_apply_apply] using hw ⟨u,i⟩

end BagData
end
end PEqualNP.Outside.L_pcx_728.Transport

namespace PEqualNP.Outside.L_pcx_728.Transport.BagData
open scoped BigOperators
variable {n m : Nat} {par : Nodes m → Nodes m} {width : Nodes m → Nat} {home : Cells n → Nodes m}
    (D : BagData par width home)

theorem cost_bound (a c q d : Nat)
    (ha : (∑ u, Fintype.card (D.X u)) ≤ a*((m+1)*(n+1)^3))
    (hc : (∑ u, Fintype.card (D.C u)) ≤ c*((m+1)*(n+1)^3))
    (hq : (∑ u, Fintype.card (D.Q u)) ≤ q*((m+1)*(n+1)^3))
    (hd : (∑ u, width u) ≤ d*((m+1)*(n+1)^3)) :
    D.cost ≤ (32*a + 152*c + 6 + 54 + 13*d + 236*q)*(m+1)*(n+1)^3 := by
  let S := (m+1)*(n+1)^3
  have hn : n*n ≤ S := by
    dsimp [S]
    nlinarith only [Nat.zero_le n,Nat.zero_le m, Nat.zero_le (m*n),
      Nat.zero_le (m*n^2),Nat.zero_le (m*n^3),Nat.zero_le (n^3)]
  have hm : m+1 ≤ S := by
    dsimp [S]
    nlinarith only [Nat.zero_le n,Nat.zero_le (n^2),Nat.zero_le (n^3),
      Nat.zero_le (m*n),Nat.zero_le (m*n^2),Nat.zero_le (m*n^3)]
  calc
    D.cost ≤ 32*(a*S) + 152*(c*S) + 6*S + 54*S + 13*(d*S) + 236*(q*S) := by
      unfold cost
      gcongr
    _ = _ := by unfold S; ring
end PEqualNP.Outside.L_pcx_728.Transport.BagData

namespace PEqualNP.Outside.L_pcx_728.Transport
open Library.Pcx511 Library.Pcx511.Tree Library.Pcx511.Channel
open scoped Classical BigOperators
noncomputable section
variable {n m : Nat}

def HostStatement (K : Nat) (par : Nodes m → Nodes m) (width : Nodes m → Nat)
    (home : Cells n → Nodes m) (B : Finset (Cells n))
    (supp : Equiv.Perm (Fin n) → Finset (Cells n)) (sig : Nodes m → Equiv.Perm (Fin n) → Trace n) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let T := Nodes m
  let E := Cells n
  ∃ (N : Nat) (G : SimpleGraph (Fin N)) (place : Fin N → T ⊕ T)
    (port view : E ↪ Fin N) (fixed : Fin N → Option (Fin 3)),
    let deg := fun v : Fin N => (Finset.univ.filter (fun w => G.Adj v w)).card
    let proper := fun c : Fin N → Fin 3 => ∀ v w, G.Adj v w → c v ≠ c w
    let ok := fun (x : Finset E) (c : Fin N → Fin 3) => proper c ∧
      (∀ v a, fixed v = some a → c v = a) ∧ (∀ e, e ∉ x → c (port e) = 1)
    let near := fun (a b : T ⊕ T) => (∃ u, a = Sum.inl u ∧ b = a) ∨
      ∃ u v, (u = v ∨ u = par v) ∧
        ((a = Sum.inl u ∧ b = Sum.inr v) ∨ (b = Sum.inl u ∧ a = Sum.inr v))
    let S := fun u : T => {v : Fin N // place v = Sum.inr u}
    ∃ code : (u : T) → (Finset (Fin n) × Finset (Fin n)) → S u → Fin 3,
      N ≤ K*(m+1)*(n+1)^3 ∧ (∀ v, deg v ≤ 4) ∧ (∃ c, proper c) ∧
      (∀ v w, G.Adj v w → near (place v) (place w)) ∧
      (∀ u, (Finset.univ.filter (fun v => place v = Sum.inr u)).card = width u) ∧
      (∀ u v, place v = Sum.inr u → deg v = 4) ∧ (∀ e f, port e ≠ view f) ∧
      (∀ e, place (port e) = Sum.inl (home e) ∧ place (view e) = Sum.inl (home e) ∧
        deg (port e) = 1 ∧ fixed (port e) = none) ∧
      (∀ v a, fixed v = some a → a ≠ 0 ∧ deg v = 1) ∧
      (∀ x c, ok x c → ∀ e, c (view e) ≠ 2) ∧
      (∀ u π σ, supp π ⊆ B → supp σ ⊆ B →
        (code u (sig u π) = code u (sig u σ) ↔ sig u π = sig u σ)) ∧
      ∀ (x z : Finset E) (word : (u : T) → S u → Fin 3),
        (∃ c, ok x c ∧ (∀ e, c (view e) = if e ∈ z then 1 else 0) ∧
          ∀ u (v : S u), c v.val = word u v) ↔
        ∃ π, supp π ⊆ B ∩ x ∧ z = supp π ∧ ∀ u, word u = code u (sig u π)

theorem assemble {par : Nodes m → Nodes m} {width : Nodes m → Nat} {home : Cells n → Nodes m}
    (K : Nat) (D : BagData par width home) (B : Finset (Cells n))
    (supp : Equiv.Perm (Fin n) → Finset (Cells n)) (sig : Nodes m → Equiv.Perm (Fin n) → Trace n)
    (enc : (u : Nodes m) → Trace n → Fin (width u) → Fin 3)
    (budget : D.cost ≤ K*(m+1)*(n+1)^3)
    (nonempty : ∃ π, supp π ⊆ B)
    (faithful : ∀ u π σ, supp π ⊆ B → supp σ ⊆ B →
      (enc u (sig u π) = enc u (sig u σ) ↔ sig u π = sig u σ))
    (accepts : ∀ (z : Finset (Cells n)) (digits : Digits width), D.Holds z digits ↔
      ∃ π, supp π ⊆ B ∧ z = supp π ∧ ∀ u, digits u = enc u (sig u π)) :
    HostStatement K par width home B supp sig := by
  classical
  let N := Fintype.card D.Host
  let e : D.Host ≃ Fin N := Fintype.equivFin _
  let H := D.family
  let S (u : Nodes m) := Sep (par := par) e u
  let code := encodeAt (par := par) e enc
  have goodColor : ∃ c, Proper (graph H) c := by
    obtain ⟨π,hπ⟩ := nonempty
    let digits : Digits width := fun u => enc u (sig u π)
    have hh := (accepts (supp π) digits).mpr ⟨π,hπ,rfl,fun _ => rfl⟩
    obtain ⟨c,hc,_⟩ := (D.specified_colors Finset.univ (supp π) digits).mpr ⟨Finset.subset_univ _,hh⟩
    exact ⟨c,hc.1⟩
  refine ⟨N,(graph H).comap e.symm,(fun b => place (par := par) (e.symm b)),
    (port H).trans e.toEmbedding,(view H).trans e.toEmbedding,fixed H ∘ e.symm,
    code,D.size_eq_cost.le.trans budget,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro v
    exact (degree_equiv e (graph H) v).le.trans (graph_degree H _)
  · obtain ⟨c,hc⟩ := goodColor
    exact ⟨c ∘ e.symm,fun v w => hc (e.symm v) (e.symm w)⟩
  · intro v w h
    rcases near H h with ⟨u,ha,hb⟩ | h
    · exact Or.inl ⟨u,ha,hb.trans ha.symm⟩
    · exact Or.inr h
  · intro u
    have hc := Fintype.card_congr (positions (par := par) e u).symm
    rw [Fintype.card_fin] at hc
    calc
      _ = (Finset.univ.filter (fun v : Fin N => place (par := par) (e.symm v) = Sum.inr u)).card := by congr
      _ = Fintype.card (S u) := (Fintype.card_subtype _).symm
      _ = width u := hc
  · intro u v h
    exact (degree_equiv e (graph H) v).trans (separator_degree H _ _ h)
  · intro a b h
    exact separation H a b (e.injective h)
  · intro a
    have hp := port_info H a
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.symm_apply_apply] using place_port H a
    · simpa only [Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.symm_apply_apply] using place_view H a
    · exact (degree_equiv e (graph H) (e (port H a))).trans (by simpa only [Equiv.symm_apply_apply] using hp.1)
    · simpa only [Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Function.comp_apply,Equiv.symm_apply_apply] using hp.2
  · intro v a h
    have hh := pin_info H (e.symm v) a h
    exact ⟨hh.2,(degree_equiv e (graph H) v).trans hh.1⟩
  · rintro x c ⟨hg,hp,_⟩ a
    exact bool_view H _ (proper_back e hg) (pins_back e hp) a
  · intro u π σ hπ hσ
    exact (encodeAt_eq e enc u (sig u π) (sig u σ)).trans (faithful u π σ hπ hσ)
  · intro x z word
    apply Iff.trans ?_ ((D.specified_fin e x z word).trans ?_)
    · constructor <;> rintro ⟨c,hc,hz,hw⟩ <;> refine ⟨c,hc,?_,hw⟩ <;>
        intro a <;> by_cases ha : a ∈ z <;> simpa [ha] using hz a
    rw [accepts]
    letI : DecidableEq (Cells n) := fun a b => Classical.propDecidable (a = b)
    constructor
    · rintro ⟨hz,π,hB,hzπ,hw⟩
      refine ⟨π,Finset.subset_inter hB (hzπ ▸ hz),hzπ,fun u => (word_eq e enc word u _).mp (hw u)⟩
    · rintro ⟨π,hπ,rfl,hw⟩
      refine ⟨hπ.trans Finset.inter_subset_right,π,hπ.trans Finset.inter_subset_left,rfl,
        fun u => (word_eq e enc word u _).mpr (hw u)⟩

end
end PEqualNP.Outside.L_pcx_728.Transport

namespace PEqualNP.Outside.L_pcx_728.Library
/- The hierarchy lemmas are reused from JohanKRS, L-pcx-511 (PR 64314). -/
section
namespace RowTree511.Hierarchy

abbrev J (m : Nat) := Fin (m+1)
def under {m : Nat} (p : J m → J m) (row u : J m) : Prop := ∃ d : Nat, p^[d] row = u

theorem down_le {p : J m → J m} (h0 : p 0 = 0) (hd : ∀ u, u ≠ 0 → p u < u) (v : J m) : p v ≤ v := by
  by_cases h : v = 0
  · simp [h,h0]
  · exact (hd _ h).le

theorem path_le {p : J m → J m} (h0 : p 0 = 0) (hd : ∀ u, u ≠ 0 → p u < u) (v : J m) (d : Nat) : p^[d] v ≤ v := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply']; exact (down_le h0 hd _).trans ih

theorem local_or_child {p : J m → J m} (row u : J m) :
    under p row u ↔ row = u ∨ ∃ v, v ≠ u ∧ p v = u ∧ under p row v := by
  classical
  constructor
  · intro h
    let d := Nat.find h
    have H : p^[d] row = u := Nat.find_spec h
    cases eqn : d with
    | zero => exact Or.inl (by simpa [eqn] using H)
    | succ k =>
      apply Or.inr
      refine ⟨p^[k] row,?_,?_,⟨k,rfl⟩⟩
      · intro hu
        have hk : d ≤ k := Nat.find_min' h hu
        omega
      · rw [eqn,Function.iterate_succ_apply'] at H
        exact H
  · rintro (rfl | ⟨v,_,hv,d,e⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨d+1,by rw [Function.iterate_succ_apply',e,hv]⟩

theorem child_not_local {p : J m → J m} (h0 : p 0 = 0) (hd : ∀ u, u ≠ 0 → p u < u)
    {v u : J m} (ne : v ≠ u) (hp : p v = u) : ¬ under p u v := by
  rintro ⟨k,h⟩
  have vn : v ≠ 0 := by rintro rfl; exact ne (h0.symm.trans hp)
  exact (hd v vn).not_ge (by simpa only [h,hp] using path_le h0 hd u k)

theorem children_unique {p : J m → J m} (h0 : p 0 = 0) (hd : ∀ u, u ≠ 0 → p u < u)
    {a u v w : J m} (nv : v ≠ u) (nw : w ≠ u) (hv : p v = u) (hw : p w = u)
    (av : under p a v) (aw : under p a w) : v = w := by
  obtain ⟨i,hi⟩ := av
  obtain ⟨j,hj⟩ := aw
  have ordered {a u b c : J m} {i j : Nat} (hlt : i < j) (hi : p^[i] a = b) (hj : p^[j] a = c)
      (hb : p b = u) (hc : p c = u) (nc : c ≠ u) : False := by
    obtain ⟨k,hk⟩ : ∃ k, j = k + (i+1) := ⟨j-(i+1),by omega⟩
    rw [hk,Function.iterate_add_apply,Function.iterate_succ_apply',hi,hb] at hj
    exact child_not_local h0 hd nc hc ⟨k,hj⟩
  rcases lt_trichotomy i j with lt|eq|gt
  · exact False.elim (ordered lt hi hj hv hw nw)
  · rw [eq,hj] at hi; exact hi.symm
  · exact False.elim (ordered gt hj hi hw hv nv)

end RowTree511.Hierarchy
end

section
namespace RowTree511
open scoped Classical

theorem reaches_root {m : ℕ} (par : Fin (m+1) → Fin (m+1))
    (down : ∀ u, u ≠ 0 → par u < u) (u : Fin (m+1)) :
    ∃ d ≤ u.val, par^[d] u = 0 := by
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    by_cases h : u = 0
    · exact ⟨0,Nat.zero_le _,by simpa using h⟩
    · have dec := down u h
      obtain ⟨d,hd,hr⟩ := ih (par u) dec
      refine ⟨d+1, ?_, ?_⟩
      · change (par u).val < u.val at dec
        omega
      · simpa only [Function.iterate_succ_apply] using hr

end RowTree511
end

end PEqualNP.Outside.L_pcx_728.Library

namespace PEqualNP.Outside.L_pcx_728
open Finset
open scoped BigOperators
variable {A B L : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq L]

structure Cut (A B L : Type*) where
  rows : Finset A
  cols : Finset B
  outRows : Finset A
  outCols : Finset B
  rowLabel : A → L
  colLabel : B → L

abbrev Trace (A B : Type*) := Finset A × Finset B

def Cut.R (c : Cut A B L) (l : L) := c.rows.filter (fun i => c.rowLabel i=l)
def Cut.C (c : Cut A B L) (l : L) := c.cols.filter (fun j => c.colLabel j=l)
def Cut.choices (c : Cut A B L) (l : L) :=
  ((c.R l)∩c.outRows).disjSum ((c.C l)∩c.outCols)
def Cut.weight (c : Cut A B L) (l : L) :=
  (c.C l).card-((c.R l)\c.outRows).card
def Cut.classSize (c : Cut A B L) (l : L) :=
  (((c.R l)∩c.outRows).card+((c.C l)∩c.outCols).card).choose (c.weight l)
def Cut.word (c : Cut A B L) (v : Trace A B) (l : L) :=
  (((c.R l)∩c.outRows)∩v.1).disjSum (((c.C l)∩c.outCols)\v.2)
def Cut.fits (c : Cut A B L) (v : Trace A B) :=
  v.1⊆c.rows ∧ v.2⊆c.cols ∧ c.rows\c.outRows⊆v.1 ∧ c.cols\c.outCols⊆v.2 ∧
  ∀ l,((c.R l)∩v.1).card=((c.C l)∩v.2).card

theorem Cut.word_choices (c : Cut A B L) (v : Trace A B) (l : L) : c.word v l⊆c.choices l := by
  intro x hx
  rcases x with i|j
  · exact inl_mem_disjSum.mpr ((mem_inter.mp (inl_mem_disjSum.mp hx)).1)
  · exact inr_mem_disjSum.mpr ((mem_sdiff.mp (inr_mem_disjSum.mp hx)).1)

theorem counts {T : Type*} [DecidableEq T] (U V Y : Finset T) (required : U\V⊆Y) :
    (U∩Y).card=((U∩V)∩Y).card+(U\V).card := by
  have eq : (U∩Y)\V=U\V := by
    ext i
    constructor
    · intro h; exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩
    · intro h;exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_sdiff.mp h).1,required h⟩,(mem_sdiff.mp h).2⟩
  have swap : (U∩Y)∩V=(U∩V)∩Y := by ext;simp [and_assoc,and_left_comm,and_comm]
  have h := card_sdiff_add_card_inter (U∩Y) V
  rw [eq,swap] at h;omega

theorem Cut.word_size (c : Cut A B L) {v : Trace A B} (ok : c.fits v) (l : L) :
    (c.word v l).card=c.weight l := by
  have rr : (c.R l)\c.outRows⊆v.1 := by
    intro i h; exact ok.2.2.1 (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩)
  have cc : (c.C l)\c.outCols⊆v.2 := by
    intro i h; exact ok.2.2.2.1 (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩)
  have ra := counts (c.R l) c.outRows v.1 rr
  have ca := counts (c.C l) c.outCols v.2 cc
  have split1 := card_sdiff_add_card_inter (c.C l) c.outCols
  have split2 := card_sdiff_add_card_inter ((c.C l)∩c.outCols) v.2
  have matchCount := ok.2.2.2.2 l
  rw [Cut.word,card_disjSum,Cut.weight];omega

theorem Cut.word_inj (c : Cut A B L) {v w : Trace A B} (hv : c.fits v) (hw : c.fits w)
    (same : c.word v=c.word w) : v=w := by
  have inc {v w : Trace A B} (h : c.fits v) (g : c.fits w) (s : c.word v=c.word w) :
      v.1⊆w.1 ∧ v.2⊆w.2 := by
    constructor
    · intro i vi
      have ri := h.1 vi
      by_cases out : i∈c.outRows
      · have mem : Sum.inl i∈c.word v (c.rowLabel i) := inl_mem_disjSum.mpr (by simp [Cut.R,ri,out,vi])
        rw [s] at mem;exact (mem_inter.mp (inl_mem_disjSum.mp mem)).2
      · exact g.2.2.1 (mem_sdiff.mpr ⟨ri,out⟩)
    · intro j vj
      have cj := h.2.1 vj
      by_cases out : j∈c.outCols
      · by_contra no
        have mem : Sum.inr j∈c.word w (c.colLabel j) := inr_mem_disjSum.mpr (by simp [Cut.C,cj,out,no])
        rw [←s] at mem;exact (mem_sdiff.mp (inr_mem_disjSum.mp mem)).2 vj
      · exact g.2.2.2.1 (mem_sdiff.mpr ⟨cj,out⟩)
  have a := inc hv hw same;have b := inc hw hv same.symm
  exact Prod.ext (Subset.antisymm a.1 b.1) (Subset.antisymm a.2 b.2)

theorem Cut.capacity [Fintype A] [Fintype B] [Fintype L] (c : Cut A B L) :
    letI := Classical.decPred c.fits
    Fintype.card {v : Trace A B // c.fits v} ≤ ∏ l,c.classSize l := by
  classical
  let Z (l : L) := (c.choices l).powersetCard (c.weight l)
  let f (v : {v : Trace A B // c.fits v}) (l : L) : Z l :=
    ⟨c.word v.val l,mem_powersetCard.mpr ⟨c.word_choices _ _,c.word_size v.property _⟩⟩
  have inj : Function.Injective f := by
    intro x y h;apply Subtype.ext;apply c.word_inj x.property y.property
    funext l;exact congrArg Subtype.val (congrFun h l)
  calc
    _ ≤ Fintype.card ((l : L) → Z l) := Fintype.card_le_of_injective f inj
    _ = ∏ l,Fintype.card (Z l) := Fintype.card_pi
    _ = _ := by
      apply prod_congr rfl;intro l _
      rw [Fintype.card_coe]
      rw [show Z l=(c.choices l).powersetCard (c.weight l) by rfl,card_powersetCard]
      simp only [Cut.choices,Cut.classSize,card_disjSum]
end PEqualNP.Outside.L_pcx_728

namespace PEqualNP.Outside.L_pcx_728
open Finset
open scoped BigOperators
variable {A B L : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq L]
def Cut.shape (c : Cut A B L) (v : Trace A B) :=
  v.1⊆c.rows ∧ v.2⊆c.cols ∧ c.rows\c.outRows⊆v.1 ∧ c.cols\c.outCols⊆v.2

theorem Cut.nonneg (c : Cut A B L) {v : Trace A B} (fits : c.fits v) (l : L) :
    ((c.R l)\c.outRows).card≤(c.C l).card := by
  have sub : (c.R l)\c.outRows⊆c.R l∩v.1 := by
    intro x h
    obtain ⟨hx,ho⟩ := mem_sdiff.mp h
    exact mem_inter.mpr ⟨hx,fits.2.2.1 (mem_sdiff.mpr ⟨(mem_filter.mp hx).1,ho⟩)⟩
  calc
    _ ≤ _ := card_le_card sub
    _ = _ := fits.2.2.2.2 l
    _ ≤ _ := card_le_card inter_subset_left

theorem Cut.fits_of_weights (c : Cut A B L) {v : Trace A B} (shape : c.shape v)
    (pos : ∀ l,((c.R l)\c.outRows).card≤(c.C l).card) (sizes : ∀ l,(c.word v l).card=c.weight l) :
    c.fits v := by
  refine ⟨shape.1,shape.2.1,shape.2.2.1,shape.2.2.2,?_⟩
  intro l
  have rr : (c.R l)\c.outRows⊆v.1 := by
    intro i h;exact shape.2.2.1 (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩)
  have cc : (c.C l)\c.outCols⊆v.2 := by
    intro i h;exact shape.2.2.2 (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩)
  have ra := counts (c.R l) c.outRows v.1 rr
  have ca := counts (c.C l) c.outCols v.2 cc
  have s1 := card_sdiff_add_card_inter (c.C l) c.outCols
  have s2 := card_sdiff_add_card_inter ((c.C l)∩c.outCols) v.2
  have h := sizes l;have p := pos l
  rw [Cut.word,card_disjSum,Cut.weight] at h;omega

def Cut.decode (c : Cut A B L) (word : L → Finset (A ⊕ B)) : Trace A B :=
  (c.rows.filter (fun i => i∉c.outRows ∨ Sum.inl i∈word (c.rowLabel i)),
   c.cols.filter (fun j => j∉c.outCols ∨ Sum.inr j∉word (c.colLabel j)))

theorem Cut.decode_shape (c : Cut A B L) (w : L → Finset (A⊕B)) : c.shape (c.decode w) := by
  refine ⟨filter_subset _ _,filter_subset _ _,?_,?_⟩ <;> intro z hz <;>
    exact mem_filter.mpr ⟨(mem_sdiff.mp hz).1,Or.inl (mem_sdiff.mp hz).2⟩

theorem Cut.decode_word (c : Cut A B L) (w : L → Finset (A⊕B)) (valid : ∀ l,w l⊆c.choices l) :
    c.word (c.decode w)=w := by
  funext l;ext x;cases x with
  | inl i =>
    constructor
    · intro hx
      obtain ⟨hr,hv⟩ := mem_inter.mp (inl_mem_disjSum.mp hx)
      obtain ⟨_,eq⟩ := mem_filter.mp (mem_inter.mp hr).1
      have yes := (mem_filter.mp hv).2.resolve_left (not_not.mpr (mem_inter.mp hr).2)
      simpa only [eq] using yes
    · intro h
      have hr := inl_mem_disjSum.mp (valid l h)
      obtain ⟨hi,eq⟩ := mem_filter.mp (mem_inter.mp hr).1
      exact inl_mem_disjSum.mpr (mem_inter.mpr ⟨hr,mem_filter.mpr ⟨hi,Or.inr (eq ▸ h)⟩⟩)
  | inr j =>
    constructor
    · intro hx
      obtain ⟨hr,abs⟩ := mem_sdiff.mp (inr_mem_disjSum.mp hx)
      obtain ⟨hj,eq⟩ := mem_filter.mp (mem_inter.mp hr).1
      by_contra no
      exact abs (mem_filter.mpr ⟨hj,Or.inr (eq ▸ no)⟩)
    · intro h
      have hr := inr_mem_disjSum.mp (valid l h)
      obtain ⟨_,eq⟩ := mem_filter.mp (mem_inter.mp hr).1
      refine inr_mem_disjSum.mpr (mem_sdiff.mpr ⟨hr,?_⟩)
      intro hv
      have absent := (mem_filter.mp hv).2.resolve_left (not_not.mpr (mem_inter.mp hr).2)
      exact (eq ▸ absent) h

theorem Cut.total_choices [Fintype A] [Fintype B] [Fintype L] (c : Cut A B L) :
    ∑ l,(c.choices l).card≤Fintype.card A+Fintype.card B := by
  classical
  let T := (l : L) × {x // x∈c.choices l}
  let f (a : T) := a.2.val
  have label (l : L) (x : A⊕B) (mem : x∈c.choices l) : Sum.elim c.rowLabel c.colLabel x=l := by
    cases x with
    | inl i => exact (mem_filter.mp (mem_inter.mp (inl_mem_disjSum.mp mem)).1).2
    | inr j => exact (mem_filter.mp (mem_inter.mp (inr_mem_disjSum.mp mem)).1).2
  have inj : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ eq
    have v : x.val=y.val := eq
    have l : a=b := (label a x.val x.property).symm.trans ((congrArg (Sum.elim c.rowLabel c.colLabel) v).trans (label b y.val y.property))
    subst b;exact congrArg (Sigma.mk a) (Subtype.ext v)
  simpa only [T,Fintype.card_sigma,Fintype.card_coe,Fintype.card_sum] using Fintype.card_le_of_injective f inj

end PEqualNP.Outside.L_pcx_728

namespace PEqualNP.Outside.L_pcx_728
open Finset
open scoped BigOperators
variable {n : ℕ}
abbrev E (n : ℕ) := Fin n × Fin n
def supp (p : Equiv.Perm (Fin n)) : Finset (E n) := univ.image (fun i => (i,p i))
def marks (H : Finset (E n)) : Trace (Fin n) (Fin n) := (H.image Prod.fst,H.image Prod.snd)
def traceOf (p : Equiv.Perm (Fin n)) (H : Finset (E n)) := marks (supp p∩H)
theorem mem_supp (p : Equiv.Perm (Fin n)) (e : E n) : e∈supp p ↔ e.2=p e.1 := by
  rcases e with ⟨i,j⟩;simp [supp,eq_comm]
theorem first_trace (p : Equiv.Perm (Fin n)) (H : Finset (E n)) (i : Fin n) :
    i∈(traceOf p H).1 ↔ (i,p i)∈H := by
  constructor
  · intro hi;obtain ⟨⟨k,j⟩,he,rfl⟩ := mem_image.mp hi
    obtain ⟨hp,h⟩ := mem_inter.mp he;obtain rfl : j=p k := (mem_supp p _).mp hp;exact h
  · intro hi;exact mem_image.mpr ⟨(i,p i),mem_inter.mpr ⟨(mem_supp p _).mpr rfl,hi⟩,rfl⟩
theorem second_trace (p : Equiv.Perm (Fin n)) (H : Finset (E n)) (j : Fin n) :
    j∈(traceOf p H).2 ↔ (p.symm j,j)∈H := by
  constructor
  · intro hj;obtain ⟨⟨i,k⟩,he,rfl⟩ := mem_image.mp hj
    obtain ⟨hp,h⟩ := mem_inter.mp he;obtain rfl : k=p i := (mem_supp p _).mp hp;simpa using h
  · intro hj;exact mem_image.mpr ⟨(p.symm j,j),mem_inter.mpr ⟨(mem_supp p _).mpr (p.apply_symm_apply _).symm,hj⟩,rfl⟩

def cutOf {L : Type*} (H K : Finset (E n)) (lr lc : Fin n → L) : Cut (Fin n) (Fin n) L :=
  ⟨H.image Prod.fst,H.image Prod.snd,K.image Prod.fst,K.image Prod.snd,lr,lc⟩

theorem balanced_marks {L : Type*} [DecidableEq L] (H K : Finset (E n)) (lr lc : Fin n → L)
    (p : Equiv.Perm (Fin n)) (hl : ∀ e∈H,lr e.1=lc e.2) (l : L) :
    (((cutOf H K lr lc).R l)∩(traceOf p H).1).card=(((cutOf H K lr lc).C l)∩(traceOf p H).2).card := by
  let T := (supp p∩H).filter (fun e => lr e.1=l)
  have rr : T.image Prod.fst=((cutOf H K lr lc).R l)∩(traceOf p H).1 := by
    ext i
    constructor
    · rintro hi;obtain ⟨e,he,rfl⟩ := mem_image.mp hi
      obtain ⟨hin,eq⟩ := mem_filter.mp he
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hin).2,eq⟩,mem_image_of_mem _ hin⟩
    · intro hi;obtain ⟨hr,hp⟩ := mem_inter.mp hi
      obtain ⟨e,he,rfl⟩ := mem_image.mp hp
      exact mem_image_of_mem _ (mem_filter.mpr ⟨he,(mem_filter.mp hr).2⟩)
  have cc : T.image Prod.snd=((cutOf H K lr lc).C l)∩(traceOf p H).2 := by
    ext j
    constructor
    · rintro hj;obtain ⟨e,he,rfl⟩ := mem_image.mp hj
      obtain ⟨hin,eq⟩ := mem_filter.mp he
      have h := (mem_inter.mp hin).2
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ h,(hl _ h).symm.trans eq⟩,mem_image_of_mem _ hin⟩
    · intro hj;obtain ⟨hc,hp⟩ := mem_inter.mp hj
      obtain ⟨e,he,rfl⟩ := mem_image.mp hp
      exact mem_image_of_mem _ (mem_filter.mpr ⟨he,(hl _ (mem_inter.mp he).2).trans (mem_filter.mp hc).2⟩)
  have spec {e : E n} (h : e∈T) : e.2=p e.1 := (mem_supp p _).mp (mem_inter.mp (mem_filter.mp h).1).1
  rw [←rr,←cc,card_image_iff.mpr (show Set.InjOn Prod.fst (T : Set (E n)) by
    intro e he f hf eq;exact Prod.ext eq ((spec he).trans ((congrArg p eq).trans (spec hf).symm)))]
  symm;apply card_image_iff.mpr;intro e he f hf eq
  exact Prod.ext (p.injective ((spec he).symm.trans (eq.trans (spec hf)))) eq

theorem matching_fits {L : Type*} [DecidableEq L] (H K : Finset (E n)) (lr lc : Fin n → L)
    (p : Equiv.Perm (Fin n)) (host : supp p⊆H∪K) (hl : ∀ e∈H,lr e.1=lc e.2) :
    (cutOf H K lr lc).fits (traceOf p H) := by
  refine ⟨image_subset_image inter_subset_right,image_subset_image inter_subset_right,?_,?_,balanced_marks H K lr lc p hl⟩
  · intro i hi;apply (first_trace p H i).mpr
    have h := mem_union.mp (host ((mem_supp p (i,p i)).mpr rfl))
    exact h.resolve_right (fun y => (mem_sdiff.mp hi).2 (mem_image_of_mem Prod.fst y))
  · intro j hj;apply (second_trace p H j).mpr
    have h := mem_union.mp (host ((mem_supp p (p.symm j,j)).mpr (p.apply_symm_apply _).symm))
    exact h.resolve_right (fun y => (mem_sdiff.mp hj).2 (mem_image_of_mem Prod.snd y))

def toggle (b : Bool) (v : Trace (Fin n) (Fin n)) : Trace (Fin n) (Fin n) :=
  if b then (univ\v.1,univ\v.2) else v

theorem toggle_twice (b : Bool) (v : Trace (Fin n) (Fin n)) : toggle b (toggle b v)=v := by
  cases b <;> simp [toggle]
theorem trace_complement (p : Equiv.Perm (Fin n)) (B H : Finset (E n)) (host : supp p⊆B) :
    traceOf p (B\H)=toggle true (traceOf p H) := by
  apply Prod.ext
  · ext i;rw [first_trace];simp only [toggle,Bool.true_eq,ite_true,mem_sdiff,mem_univ,true_and,first_trace]
    simp [host ((mem_supp p (i,p i)).mpr rfl)]
  · ext j;rw [second_trace];simp only [toggle,Bool.true_eq,ite_true,mem_sdiff,mem_univ,true_and,second_trace]
    simp [host ((mem_supp p (p.symm j,j)).mpr (p.apply_symm_apply _).symm)]

end PEqualNP.Outside.L_pcx_728

namespace PEqualNP.Outside.L_pcx_728
open Finset
open scoped Classical BigOperators
open Library.RowTree511.Hierarchy (under)
abbrev J (m : ℕ) := Fin (m+1)
abbrev Kids {m : ℕ} (par : J m → J m) := Library.RowTree511.Incidence.Child par
abbrev Sides {m : ℕ} (par : J m → J m) := Library.RowTree511.Incidence.Side par
abbrev Mark (n : ℕ) := Fin n ⊕ Fin n

def atCell {n : ℕ} : Mark n → Fin n → E n
  | .inl i,j => (i,j)
  | .inr j,i => (i,j)
def occupied {n : ℕ} (v : Trace (Fin n) (Fin n)) : Mark n → Bool :=
  Sum.elim (fun i => decide (i∈v.1)) (fun j => decide (j∈v.2))
def template {n : ℕ} (v : Mark n → Bool) : Trace (Fin n) (Fin n) :=
  (univ.filter (fun i => v (.inl i)=true),univ.filter (fun j => v (.inr j)=true))

theorem read_template {n : ℕ} (v : Mark n → Bool) (a : Mark n) : occupied (template v) a=v a := by
  cases a with
  | inl i => simp [occupied,template]
  | inr j => simp [occupied,template]
theorem template_read {n : ℕ} (v : Trace (Fin n) (Fin n)) : template (occupied v)=v := by
  apply Prod.ext <;> ext i <;> simp [template,occupied]
theorem here_sum {m : ℕ} (par : J m → J m) (h0 : par 0=0) (hd : ∀ u,u≠0 → par u<u) (i u : J m) :
    (if under par i u then 1 else 0 : ℕ) =
    (if i=u then 1 else 0)+(∑ v : Kids par u,if under par i v.val then 1 else 0) := by
  classical
  have ne (v : Kids par u) : v.val≠u := by have lt := hd v.val v.property.1;rw [v.property.2] at lt;exact lt.ne'
  have uniq (v w : Kids par u) (hv : under par i v.val) (hw : under par i w.val) : v=w :=
    Subtype.ext (Library.RowTree511.Hierarchy.children_unique h0 hd (ne v) (ne w) v.property.2 w.property.2 hv hw)
  by_cases eq : i=u
  · subst i
    have here : under par u u := ⟨0,rfl⟩
    have no (v : Kids par u) : ¬under par u v.val := Library.RowTree511.Hierarchy.child_not_local h0 hd (ne v) v.property.2
    simp [here,no]
  by_cases h : under par i u
  · obtain ⟨v,vu,pv,has⟩ := ((Library.RowTree511.Hierarchy.local_or_child i u).mp h).resolve_left eq
    have vz : v≠0 := by rintro rfl;exact vu (h0.symm.trans pv)
    let w : Kids par u := ⟨v,vz,pv⟩
    have index (j : Kids par u) : under par i j.val ↔ j=w := ⟨fun hj => uniq j w hj has,fun e => e ▸ has⟩
    simp [h,eq,index]
  · have no (v : Kids par u) : ¬under par i v.val := fun hv =>
      h ((Library.RowTree511.Hierarchy.local_or_child i u).mpr (Or.inr ⟨v.val,ne v,v.property.2,hv⟩))
    simp [h,eq,no]

noncomputable def totalAt {n m : ℕ} (par : J m → J m) (home : E n → J m) (z : E n → Bool) (u : J m) (a : Mark n) :=
  ∑ j : Fin n,if z (atCell a j)=true ∧ under par (home (atCell a j)) u then 1 else 0
def localAt {n m : ℕ} (home : E n → J m) (z : E n → Bool) (u : J m) (a : Mark n) :=
  ∑ j : Fin n,if z (atCell a j)=true ∧ home (atCell a j)=u then 1 else 0

theorem total_split {n m : ℕ} (par : J m → J m) (h0 : par 0=0) (hd : ∀ u,u≠0 → par u<u)
    (home : E n → J m) (z : E n → Bool) (u : J m) (a : Mark n) :
    totalAt par home z u a=localAt home z u a+∑ v : Kids par u,totalAt par home z v.val a := by
  unfold totalAt localAt
  rw [sum_comm (s := univ) (t := (univ : Finset (Fin n))) (f := fun (v : Kids par u) j => _),←sum_add_distrib]
  apply sum_congr rfl;intro j _
  by_cases h : z (atCell a j)=true
  · simpa only [h,true_and] using here_sum par h0 hd (home (atCell a j)) u
  · simp [h]

theorem totals_unique {n m : ℕ} (par : J m → J m) (h0 : par 0=0) (hd : ∀ u,u≠0 → par u<u)
    (home : E n → J m) (z : E n → Bool) (raw : J m → Mark n → Bool)
    (balance : ∀ u a,(raw u a).toNat=localAt home z u a+∑ v : Kids par u,(raw v.val a).toNat) :
    ∀ u a,(raw u a).toNat=totalAt par home z u a := by
  suffices H : ∀ (k : ℕ) (u : J m),m-u.val=k → ∀ a,(raw u a).toNat=totalAt par home z u a by
    exact fun u => H _ u rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u eq a
    rw [balance,total_split par h0 hd]
    congr 1;apply sum_congr rfl;intro v _
    have lt := hd v.val v.property.1;rw [v.property.2] at lt
    apply ih (m-v.val.val) _ v.val rfl
    have hv := v.val.isLt
    change u.val<v.val.val at lt
    omega

end PEqualNP.Outside.L_pcx_728

namespace PEqualNP.Outside.L_pcx_728
open Finset
open scoped Classical BigOperators
open Library.RowTree511.Hierarchy (under)
variable {n m : ℕ}

theorem root_under (par : J m → J m) (hd : ∀ u,u≠0 → par u<u) (a : J m) :
    under par a 0 := by obtain ⟨k,_,h⟩ := Library.RowTree511.reaches_root par hd a;exact ⟨k,h⟩

theorem full_root (par : J m → J m) (hd : ∀ u,u≠0 → par u<u) (home : E n → J m)
    (z : E n → Bool) (ones : ∀ a,totalAt par home z 0 a=1) :
    ∃ p : Equiv.Perm (Fin n),∀ e,z e=true ↔ e∈supp p := by
  classical
  have unique (a : Mark n) : ∃! j,z (atCell a j)=true := by
    have h := ones a
    change (∑ j : Fin n, if z (atCell a j)=true ∧ under par (home (atCell a j)) 0 then 1 else 0)=1 at h
    simp only [root_under par hd,and_true,Finset.sum_boole] at h
    simpa only [mem_filter,mem_univ,true_and] using card_eq_one_iff_existsUnique.mp h
  have rows (i : Fin n) : ∃! j,z (i,j)=true := unique (.inl i)
  let f (i : Fin n) := (rows i).choose
  have own (i : Fin n) : z (i,f i)=true := (rows i).choose_spec.1
  have only (i j : Fin n) (h : z (i,j)=true) : j=f i := (rows i).choose_spec.2 _ h
  have onto : Function.Surjective f := by
    intro j
    obtain ⟨i,hi,_⟩ := unique (.inr j)
    exact ⟨i,(only i j hi).symm⟩
  let p := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp onto)
  refine ⟨p,?_⟩
  rintro ⟨i,j⟩;rw [mem_supp]
  change z (i,j)=true ↔ j=f i
  exact ⟨only i j,fun eq => eq.symm ▸ own i⟩

def mate (p : Equiv.Perm (Fin n)) : Mark n → Fin n := Sum.elim p p.symm
theorem mate_spec (p : Equiv.Perm (Fin n)) (a : Mark n) (j : Fin n) :
    atCell a j∈supp p ↔ j=mate p a := by
  cases a with
  | inl i => exact mem_supp p _
  | inr i => rw [mem_supp];change i=p j ↔ j=p.symm i;constructor
             · rintro rfl;simp
             · rintro rfl;simp

noncomputable def canonical (par : J m → J m) (home : E n → J m) (p : Equiv.Perm (Fin n)) (u : J m) (a : Mark n) :=
  decide (under par (home (atCell a (mate p a))) u)

theorem canonical_count (par : J m → J m) (home : E n → J m) (z : E n → Bool) (p : Equiv.Perm (Fin n))
    (spec : ∀ e,z e=true ↔ e∈supp p) (u : J m) (a : Mark n) :
    (canonical par home p u a).toNat=totalAt par home z u a := by
  classical
  unfold totalAt
  simp_rw [spec,mate_spec]
  let H (j : Fin n) := under par (home (atCell a j)) u
  have eq (j : Fin n) : (j=mate p a ∧ H j) ↔ j=mate p a ∧ H (mate p a) := by
    constructor <;> rintro ⟨rfl,h⟩ <;> exact ⟨rfl,h⟩
  change _=∑ j : Fin n,if j=mate p a ∧ H j then 1 else 0
  simp_rw [eq]
  by_cases h : H (mate p a)
  · simp [h,canonical,show under par (home (atCell a (mate p a))) u from h]
  · simp [h,canonical,show ¬under par (home (atCell a (mate p a))) u from h]

noncomputable def inside (par : J m → J m) (home : E n → J m) (B : Finset (E n)) (u : J m) :=
  B.filter (fun e => under par (home e) u)
theorem canonical_trace (par : J m → J m) (home : E n → J m) (B : Finset (E n)) (p : Equiv.Perm (Fin n)) (hb : supp p⊆B)
    (u : J m) : template (canonical par home p u)=traceOf p (inside par home B u) := by
  apply Prod.ext
  · ext i;rw [first_trace];change (_ ∈ Finset.filter _ _) ↔ _;rw [Finset.mem_filter];simp [inside,canonical,atCell,mate,hb ((mem_supp p (i,p i)).mpr rfl)];exact decide_eq_true_iff
  · ext j;rw [second_trace];change (_ ∈ Finset.filter _ _) ↔ _;rw [Finset.mem_filter];simp [inside,canonical,atCell,mate,hb ((mem_supp p (p.symm j,j)).mpr (p.apply_symm_apply _).symm)];exact decide_eq_true_iff

theorem canonical_root (par : J m → J m) (hd : ∀ u,u≠0 → par u<u) (home : E n → J m) (p : Equiv.Perm (Fin n)) (a : Mark n) :
    canonical par home p 0 a=true := decide_eq_true (root_under par hd _)

end PEqualNP.Outside.L_pcx_728

namespace PEqualNP.Outside.L_pcx_728
open Finset
open scoped Classical BigOperators
abbrev Label (n : ℕ) := Fin (2*n+1)
structure Board (n m : ℕ) where
  par : J m → J m
  home : E n → J m
  B : Finset (E n)
  flip : J m → Bool
  lr : J m → Fin n → Label n
  lc : J m → Fin n → Label n
namespace Board
variable {n m : ℕ} (D : Board n m)
noncomputable def inner (u : J m) := inside D.par D.home D.B u
noncomputable def shore (u : J m) := if D.flip u then D.B \ D.inner u else D.inner u
noncomputable def cut (u : J m) := cutOf (D.shore u) (D.B \ D.shore u) (D.lr u) (D.lc u)
noncomputable def b (u : J m) (l : Label n) := ((D.cut u).choices l).card
noncomputable def k (u : J m) := (D.cut u).weight
noncomputable def width (u : J m) := if u=0 then 0 else Mixed.width (D.b u) (D.k u)
structure Good : Prop where
  root : D.par 0=0
  dec : ∀ u,u≠0 → D.par u < u
  base : ∃ p : Equiv.Perm (Fin n),supp p⊆D.B
  label : ∀ u e,e∈D.shore u → D.lr u e.1=D.lc u e.2
theorem sum_b (u : J m) : ∑ l,D.b u l ≤ 2*n := by
  simpa only [b,Fintype.card_fin,two_mul] using (D.cut u).total_choices
theorem width_bound (u : J m) : D.width u ≤ 2*n := by
  unfold width;split
  · omega
  · exact (Mixed.width_bound ..).trans (D.sum_b u)
theorem canonical_shore (p : Equiv.Perm (Fin n)) (hp : supp p⊆D.B) (u : J m) :
    toggle (D.flip u) (template (canonical D.par D.home p u))=traceOf p (D.shore u) := by
  rw [canonical_trace D.par D.home D.B p hp]
  cases h : D.flip u
  · simp [shore,h,toggle,inner]
  · simpa [shore,h,inner] using (trace_complement p D.B (D.inner u) hp).symm
theorem feasible (g : D.Good) (p : Equiv.Perm (Fin n)) (hp : supp p⊆D.B) (u : J m) :
    (D.cut u).fits (traceOf p (D.shore u)) := by
  apply matching_fits _ _ _ _ p _ (g.label u)
  intro e he
  by_cases h : e∈D.shore u
  · exact mem_union_left _ h
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hp he,h⟩)
theorem k_le (g : D.Good) (u : J m) (l : Label n) : D.k u l ≤ D.b u l := by
  obtain ⟨p,hp⟩ := g.base
  rw [k,←(D.cut u).word_size (D.feasible g p hp u) l]
  exact card_le_card ((D.cut u).word_choices _ l)
theorem nonneg (g : D.Good) (u : J m) (l : Label n) :
    (((D.cut u).R l)\(D.cut u).outRows).card ≤ ((D.cut u).C l).card := by
  obtain ⟨p,hp⟩ := g.base;exact (D.cut u).nonneg (D.feasible g p hp u) l
theorem radix_eq (u : J m) (l : Label n) : Mixed.radix (D.b u) (D.k u) l=(D.cut u).classSize l := by
  simp only [Mixed.radix,b,k,Cut.choices,card_disjSum,Cut.classSize]
theorem key_ne (u : J m) (h : Sides D.par u) : Library.RowTree511.Incidence.key h ≠ 0 := by
  cases h with
  | inl o => exact o.property
  | inr v => exact v.property.1
theorem width_key (u : J m) (h : Sides D.par u) :
    D.width (Library.RowTree511.Incidence.key h)=Mixed.width (D.b (Library.RowTree511.Incidence.key h)) (D.k (Library.RowTree511.Incidence.key h)) :=
  if_neg (D.key_ne u h)
end Board
end PEqualNP.Outside.L_pcx_728

namespace PEqualNP.Outside.L_pcx_728
open Finset
open scoped BigOperators Classical
open Library.RowTree511.Combinadic (weight)
variable {n h : ℕ}
namespace Cut
variable (c : Cut (Fin n) (Fin n) (Fin h))
noncomputable def member (l : Fin h) : Fin (c.choices l).card ≃ {a // a∈c.choices l} :=
  (finCongr (Fintype.card_coe _).symm).trans (Fintype.equivFin _).symm
noncomputable def bits (v : Trace (Fin n) (Fin n)) : Mixed.Words (fun l => (c.choices l).card) :=
  fun l i => decide ((c.member l i).val∈c.word v l)
theorem weight_ofFn {t : ℕ} (f : Fin t → Bool) : Library.RowTree511.Combinadic.weight (List.ofFn f)=∑ i,(f i).toNat := by
  induction t with
  | zero => simp [Library.RowTree511.Combinadic.weight]
  | succ t ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ]
    cases eq : f 0 <;> simp [Library.RowTree511.Combinadic.weight,ih,Nat.add_comm]
theorem bits_weight (v : Trace (Fin n) (Fin n)) (l : Fin h) :
    Library.RowTree511.Combinadic.weight (List.ofFn (c.bits v l))=(c.word v l).card := by
  rw [weight_ofFn]
  let p (a : Mark n) := if a∈c.word v l then 1 else 0
  have each (i : Fin (c.choices l).card) : (c.bits v l i).toNat=p (c.member l i).val := by
    by_cases e : (c.member l i).val∈c.word v l <;> simp [bits,p,e]
  simp_rw [each]
  change (∑ i,(fun a : {a // a∈c.choices l} => p a.val) (c.member l i))=_
  rw [(c.member l).sum_comp (fun a => p a.val),Finset.sum_coe_sort]
  exact (Finset.card_eq_sum_ite (c.word_choices v l)).symm
theorem bits_inj {v w : Trace (Fin n) (Fin n)} (hv : c.fits v) (hw : c.fits w)
    (eq : c.bits v=c.bits w) : v=w := by
  apply c.word_inj hv hw;funext l;ext a
  by_cases h : a∈c.choices l
  · let i := (c.member l).symm ⟨a,h⟩
    have idx : (c.member l i).val=a := congrArg Subtype.val ((c.member l).apply_symm_apply _)
    have same := congrFun (congrFun eq l) i
    simpa only [bits,idx,decide_eq_decide] using same
  · exact ⟨fun ha => False.elim (h (c.word_choices v l ha)),fun ha => False.elim (h (c.word_choices w l ha))⟩
end Cut
def switch (b x : Bool) := if b then !x else x
def markedBit (b : Bool) (a : Mark n) (x : Bool) := match a with
  | .inl _ => switch b x
  | .inr _ => !(switch b x)
theorem occupied_toggle (b : Bool) (v : Trace (Fin n) (Fin n)) (a : Mark n) :
    occupied (toggle b v) a=switch b (occupied v a) := by
  cases b <;> cases a <;> simp [switch,occupied,toggle]
theorem Cut.bit_read (c : Cut (Fin n) (Fin n) (Fin h)) (b : Bool) (raw : Mark n → Bool)
    (l : Fin h) (i : Fin (c.choices l).card) :
    c.bits (toggle b (template raw)) l i=markedBit b (c.member l i).val (raw (c.member l i).val) := by
  let v := toggle b (template raw)
  have occ (a : Mark n) : occupied v a=switch b (raw a) := (occupied_toggle b _ a).trans (congrArg _ (read_template raw a))
  generalize eq : (c.member l i).val=a
  have ha : a∈c.choices l := eq ▸ (c.member l i).property
  unfold Cut.bits;rw [eq]
  cases a with
  | inl j =>
    have shared := inl_mem_disjSum.mp ha
    change decide (Sum.inl j∈c.word v l)=switch b (raw (.inl j))
    rw [←occ (.inl j)];simp only [Cut.word,inl_mem_disjSum,mem_inter,shared,true_and,occupied,Sum.elim_inl]
  | inr j =>
    have shared := inr_mem_disjSum.mp ha
    change decide (Sum.inr j∈c.word v l)=!(switch b (raw (.inr j)))
    rw [←occ (.inr j)];simp only [Cut.word,inr_mem_disjSum,mem_sdiff,shared,true_and,occupied,Sum.elim_inr,decide_not]
end PEqualNP.Outside.L_pcx_728

namespace PEqualNP.Outside.L_pcx_728
open scoped BigOperators Classical
open Library.RowTree511.Combinadic (value weight)
open Library.RowTree511.RankCircuit (digit digit_lt entries entries_lt number number_lt number_inj number_digits code_value)
namespace Board
variable {n m : ℕ} (D : Board n m)
noncomputable def word (u : J m) (v : Trace (Fin n) (Fin n)) := (D.cut u).bits (toggle (D.flip u) v)
noncomputable def enc (u : J m) (v : Trace (Fin n) (Fin n)) (j : Fin (D.width u)) : Fin 3 :=
  ⟨digit (Mixed.code (D.b u) (D.k u) (D.word u v)) j.val,digit_lt ..⟩
theorem enc_eval (u : J m) (hu : u≠0) (v : Trace (Fin n) (Fin n))
    (hv : (D.cut u).fits (toggle (D.flip u) v)) :
    value (List.ofFn (D.enc u v))=Mixed.code (D.b u) (D.k u) (D.word u v) := by
  have ok (l : Label n) : weight (List.ofFn (D.word u v l))=D.k u l :=
    ((D.cut u).bits_weight _ l).trans ((D.cut u).word_size hv l)
  have cap : Mixed.code (D.b u) (D.k u) (D.word u v) < 3^(D.width u) := by
    rw [width,if_neg hu];exact (Mixed.code_lt ok).trans_le (Mixed.power_width ..)
  rw [←code_value]
  have eq := @Library.RowTree511.RankCircuit.number_congr (D.width u) (entries (D.enc u v)) (digit (Mixed.code (D.b u) (D.k u) (D.word u v))) (by
    intro j hj;simp [entries,hj,enc])
  rw [eq,number_digits,Nat.mod_eq_of_lt cap]
theorem digit_word_unique {w : ℕ} {x y : Fin w → Fin 3} (same : value (List.ofFn x)=value (List.ofFn y)) : x=y := by
  rw [←code_value,←code_value] at same
  funext j;apply Fin.ext
  simpa [entries,j.isLt] using number_inj (fun i _ => entries_lt x i) (fun i _ => entries_lt y i) same j.val j.isLt
theorem read_iff (u : J m) (hu : u≠0) (v : Trace (Fin n) (Fin n)) (hv : (D.cut u).fits (toggle (D.flip u) v))
    (t : Fin (D.width u) → Fin 3) : Mixed.code (D.b u) (D.k u) (D.word u v)=value (List.ofFn t) ↔ t=D.enc u v := by
  rw [←D.enc_eval u hu v hv];exact ⟨fun eq => digit_word_unique eq.symm,fun eq => eq ▸ rfl⟩
theorem enc_inj (u : J m) (hu : u≠0) {v w : Trace (Fin n) (Fin n)} (hv : (D.cut u).fits (toggle (D.flip u) v))
    (hw : (D.cut u).fits (toggle (D.flip u) w)) (same : D.enc u v=D.enc u w) : v=w := by
  have eq := (D.enc_eval u hu v hv).symm.trans ((congrArg (fun f => value (List.ofFn f)) same).trans (D.enc_eval u hu w hw))
  have good (a : Trace (Fin n) (Fin n)) (ha : (D.cut u).fits (toggle (D.flip u) a)) (l : Label n) :
      weight (List.ofFn (D.word u a l))=D.k u l := ((D.cut u).bits_weight _ l).trans ((D.cut u).word_size ha l)
  have pair := (D.cut u).bits_inj hv hw (Mixed.code_inj (good v hv) (good w hw) eq)
  simpa only [toggle_twice] using congrArg (toggle (D.flip u)) pair
theorem canonical_fit (g : D.Good) (u : J m) (p : Equiv.Perm (Fin n)) (hp : supp p⊆D.B) :
    (D.cut u).fits (toggle (D.flip u) (template (canonical D.par D.home p u))) := by
  rw [D.canonical_shore p hp u];exact D.feasible g p hp u
theorem sig_inj (g : D.Good) (u : J m) (p q : Equiv.Perm (Fin n)) (hp : supp p⊆D.B) (hq : supp q⊆D.B) :
    D.enc u (traceOf p (D.inner u))=D.enc u (traceOf q (D.inner u)) ↔ traceOf p (D.inner u)=traceOf q (D.inner u) := by
  rw [show traceOf p (D.inner u)=_ from (canonical_trace D.par D.home D.B p hp u).symm,
      show traceOf q (D.inner u)=_ from (canonical_trace D.par D.home D.B q hq u).symm]
  refine ⟨fun eq => ?_,congrArg _⟩
  by_cases hu : u=0
  · subst u;congr 1;funext a;rw [canonical_root _ g.dec,canonical_root _ g.dec]
  · exact D.enc_inj u hu (D.canonical_fit g u p hp) (D.canonical_fit g u q hq) eq
end Board
end PEqualNP.Outside.L_pcx_728

namespace PEqualNP.Outside.L_pcx_728
open Finset
theorem package {K : ℕ} (ready : ∀ (n m : ℕ) (D : Board n m),D.Good →
    Transport.HostStatement K D.par D.width D.home D.B supp (fun u p => traceOf p (D.inner u))) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ K : Nat, ∀ (n m : Nat),
  let T := Fin (m+1)
  let E := Fin n × Fin n
  let L := Fin (2*n+1)
  ∀ (par : T → T) (home : E → T) (B : Finset E) (flip : T → Bool)
    (rlabel clabel : T → Fin n → L),
    let supp := fun π : Equiv.Perm (Fin n) => Finset.univ.image (fun i => (i, π i))
    let inside := fun u : T => B.filter (fun e => ∃ d : Nat, (par^[d]) (home e) = u)
    let shore := fun u : T => if flip u then B \ inside u else inside u
    let sig := fun (u : T) (π : Equiv.Perm (Fin n)) =>
      let hits := supp π ∩ inside u
      (hits.image Prod.fst, hits.image Prod.snd)
    let width := fun u : T =>
      let H := shore u
      let F := B \ H
      let r := H.image Prod.fst
      let c := H.image Prod.snd
      let ro := F.image Prod.fst
      let co := F.image Prod.snd
      let rad := fun l : L =>
        let R := r.filter (fun i => rlabel u i = l)
        let C := c.filter (fun j => clabel u j = l)
        ((R ∩ ro).card + (C ∩ co).card).choose (C.card - (R \ ro).card)
      if u = 0 then 0 else Nat.clog 3 (Finset.univ.prod rad)
    par 0 = 0 → (∀ u, u ≠ 0 → par u < u) → (∃ π, supp π ⊆ B) →
    (∀ u e, e ∈ shore u → rlabel u e.1 = clabel u e.2) →
    ∃ (N : Nat) (G : SimpleGraph (Fin N)) (place : Fin N → T ⊕ T)
      (port view : E ↪ Fin N) (fixed : Fin N → Option (Fin 3)),
      let deg := fun v : Fin N => (Finset.univ.filter (fun w => G.Adj v w)).card
      let proper := fun c : Fin N → Fin 3 => ∀ v w, G.Adj v w → c v ≠ c w
      let ok := fun (x : Finset E) (c : Fin N → Fin 3) => proper c ∧
        (∀ v a, fixed v = some a → c v = a) ∧ (∀ e, e ∉ x → c (port e) = 1)
      let near := fun (a b : T ⊕ T) => (∃ u, a = Sum.inl u ∧ b = a) ∨
        ∃ u v, (u = v ∨ u = par v) ∧
          ((a = Sum.inl u ∧ b = Sum.inr v) ∨ (b = Sum.inl u ∧ a = Sum.inr v))
      let S := fun u : T => {v : Fin N // place v = Sum.inr u}
      ∃ code : (u : T) → (Finset (Fin n) × Finset (Fin n)) → S u → Fin 3,
        N ≤ K*(m+1)*(n+1)^3 ∧ (∀ v, deg v ≤ 4) ∧ (∃ c, proper c) ∧
        (∀ v w, G.Adj v w → near (place v) (place w)) ∧
        (∀ u, (Finset.univ.filter (fun v => place v = Sum.inr u)).card = width u) ∧
        (∀ u v, place v = Sum.inr u → deg v = 4) ∧ (∀ e f, port e ≠ view f) ∧
        (∀ e, place (port e) = Sum.inl (home e) ∧ place (view e) = Sum.inl (home e) ∧
          deg (port e) = 1 ∧ fixed (port e) = none) ∧
        (∀ v a, fixed v = some a → a ≠ 0 ∧ deg v = 1) ∧
        (∀ x c, ok x c → ∀ e, c (view e) ≠ 2) ∧
        (∀ u π σ, supp π ⊆ B → supp σ ⊆ B →
          (code u (sig u π) = code u (sig u σ) ↔ sig u π = sig u σ)) ∧
        ∀ (x z : Finset E) (word : (u : T) → S u → Fin 3),
          (∃ c, ok x c ∧ (∀ e, c (view e) = if e ∈ z then 1 else 0) ∧
            ∀ u (v : S u), c v.val = word u v) ↔
          ∃ π, supp π ⊆ B ∩ x ∧ z = supp π ∧ ∀ u, word u = code u (sig u π) := by
  classical
  refine ⟨K,?_⟩
  intro n m T EE L par home B flip lr lc sp inn sh sig wid hroot hdec base labels
  let D : Board n m := ⟨par,home,B,flip,lr,lc⟩
  have hi : D.inner=inn := by
    funext u;dsimp only [D,Board.inner,inside,inn,Library.RowTree511.Hierarchy.under];congr!
  have hsh : D.shore=sh := by funext u;dsimp only [Board.shore,sh];rw [hi];congr!
  have hs : sp=supp := by funext p;dsimp only [sp,supp];congr!
  have hsig : (fun u p => traceOf p (D.inner u))=sig := by
    funext u p;rw [hi];dsimp only [sig,traceOf,marks];rw [hs];congr!
  have hw : D.width=wid := by
    funext u
    dsimp only [Board.width,Mixed.width,Board.b,Mixed.radix,Board.k,Cut.choices,Board.cut,cutOf,Cut.R,Cut.C,Cut.weight,wid]
    simp only [Finset.card_disjSum,hsh];congr!
  have good : D.Good := ⟨hroot,hdec,hs ▸ base,fun u e he => labels u e (hsh ▸ he)⟩
  have h := ready n m D good
  rw [hw,hsig,←hs] at h
  exact h
end PEqualNP.Outside.L_pcx_728

namespace PEqualNP.Outside.L_pcx_728
open Finset
open scoped BigOperators
variable {t : ℕ}

def before (input : Fin t → Bool) (k : ℕ) := ∑ i : Fin t,if i.val<k then (input i).toNat else 0
theorem before_step (input : Fin t → Bool) (i : Fin t) :
    before input (i.val+1)=before input i.val+(input i).toNat := by
  have h (j : Fin t) :
      (if j.val < i.val+1 then (input j).toNat else 0) =
      (if j.val < i.val then (input j).toNat else 0)+(if j=i then (input i).toNat else 0) := by
    by_cases eq : j=i
    · subst j;simp
    have ne : j.val≠i.val := fun a => eq (Fin.ext a)
    by_cases lt : j.val < i.val <;> simp [lt,eq,show (j.val < i.val+1) ↔ j.val < i.val by omega]
  unfold before
  simp_rw [h,sum_add_distrib]
  simp

theorem before_last (input : Fin t → Bool) : before input t=∑ i,(input i).toNat := by simp [before]
theorem before_le (input : Fin t → Bool) (k : ℕ) : before input k≤∑ i,(input i).toNat := by
  apply sum_le_sum;intro i _;split_ifs <;> omega

def scanOK (input : Fin t → Bool) (run : Fin (t+1) → Bool) :=
  run 0=false ∧ ∀ i : Fin t,(run i.succ).toNat=(run i.castSucc).toNat+(input i).toNat

theorem scan_final (input : Fin t → Bool) (run : Fin (t+1) → Bool) (ok : scanOK input run) :
    (run (Fin.last t)).toNat=∑ i,(input i).toNat := by
  have h (k : Fin (t+1)) : (run k).toNat=before input k.val := by
    induction k using Fin.induction with
    | zero => simp [ok.1,before]
    | succ i ih => rw [ok.2 i,ih];exact (before_step _ _).symm
  exact (h (Fin.last t)).trans (before_last _)

theorem scan_exists (input : Fin t → Bool) (out : Bool) (fits : out.toNat=∑ i,(input i).toNat) :
    ∃ run,scanOK input run ∧ run (Fin.last t)=out := by
  have small : (∑ i,(input i).toNat)≤1 := by rw [←fits];cases out <;> decide
  let run (k : Fin (t+1)) := decide (before input k.val=1)
  have val (k : Fin (t+1)) : (run k).toNat=before input k.val := by
    have h := (before_le input k.val).trans small
    have cases : before input k.val=0 ∨ before input k.val=1 := by omega
    rcases cases with eq|eq <;> simp [run,eq]
  refine ⟨run,⟨by simp [run,before],?_⟩,?_⟩
  · intro i;rw [val,val];exact before_step input i
  · have h : (run (Fin.last t)).toNat=out.toNat := (val _).trans ((before_last input).trans fits.symm)
    cases e : run (Fin.last t) <;> cases out <;> simp_all <;> omega

end PEqualNP.Outside.L_pcx_728

namespace PEqualNP.Outside.L_pcx_728
open Finset
open scoped Classical BigOperators
open Library.RowTree511
open Library.RowTree511.Incidence (key)
namespace Core
variable {n m : ℕ}
abbrev Src (D : Board n m) (u : J m) := Fin n ⊕ Kids D.par u
noncomputable def count (D : Board n m) (u : J m) := Fintype.card (Src D u)
noncomputable def order (D : Board n m) (u : J m) : Src D u ≃ Fin (count D u) := Fintype.equivFin _
abbrev V (D : Board n m) (u : J m) := E n ⊕ (Kids D.par u × Mark n) ⊕
  (Mark n × Fin (count D u+1)) ⊕ (Sides D.par u × Mark n)
abbrev Test (D : Board n m) (u : J m) := E n ⊕ Mark n ⊕ (Mark n × Fin (count D u)) ⊕ Mark n ⊕ (Sides D.par u × Mark n)
variable {D : Board n m} {u : J m}
def cell (e : E n) : V D u := .inl e
def down (v : Kids D.par u) (a : Mark n) : V D u := .inr (.inl (v,a))
def state (a : Mark n) (j : Fin (count D u+1)) : V D u := .inr (.inr (.inl (a,j)))
def adjusted (h : Sides D.par u) (a : Mark n) : V D u := .inr (.inr (.inr (h,a)))
noncomputable def out (a : Mark n) : V D u := state a (Fin.last _)
noncomputable def rawVar (h : Sides D.par u) (a : Mark n) : V D u := h.elim (fun _ => out a) (fun v => down v a)
def srcVar (a : Mark n) (s : Src D u) : V D u := s.elim (fun j => cell (atCell a j)) (fun v => down v a)
def edgeOK (D : Board n m) (u : J m) (e : E n) (b : Bool) := b=true → e∈D.B ∧ D.home e=u
def sideOK (c : Cut (Fin n) (Fin n) (Label n)) (a : Mark n) (x : Bool) : Prop :=
  match a with
  | .inl i => (x=true → i∈c.rows) ∧ (i∈c.rows\c.outRows → x=true)
  | .inr j => (x=true → j∈c.cols) ∧ (j∈c.cols\c.outCols → x=true)
theorem shape_iff (c : Cut (Fin n) (Fin n) (Label n)) (v : Trace (Fin n) (Fin n)) :
    c.shape v ↔ ∀ a,sideOK c a (occupied v a) := by
  constructor
  · rintro ⟨r,s,t,w⟩ (i|j)
    · exact ⟨fun h => r (of_decide_eq_true h),fun h => decide_eq_true (t h)⟩
    · exact ⟨fun h => s (of_decide_eq_true h),fun h => decide_eq_true (w h)⟩
  · intro h
    exact ⟨fun i hi => (h (.inl i)).1 (decide_eq_true hi), fun j hj => (h (.inr j)).1 (decide_eq_true hj),
      fun i hi => of_decide_eq_true ((h (.inl i)).2 hi), fun j hj => of_decide_eq_true ((h (.inr j)).2 hj)⟩
noncomputable def blocks (D : Board n m) (u : J m) : LocalCNF.Blocks (V D u) (Test D u) 3 where
  port
    | .inl e => ![.inr (cell e),.inl false,.inl false]
    | .inr (.inl a) => ![.inr (state a 0),.inl false,.inl false]
    | .inr (.inr (.inl (a,j))) => ![.inr (state a j.succ),.inr (state a j.castSucc),.inr (srcVar a ((order D u).symm j))]
    | .inr (.inr (.inr (.inl a))) => ![.inr (out a),.inl false,.inl false]
    | .inr (.inr (.inr (.inr (h,a)))) => ![.inr (rawVar h a),.inr (adjusted h a),.inl false]
  test
    | .inl e,y => decide (edgeOK D u e (y 0))
    | .inr (.inl _),y => decide (y 0=false)
    | .inr (.inr (.inl _)),y => decide ((y 0).toNat=(y 1).toNat+(y 2).toNat)
    | .inr (.inr (.inr (.inl _))),y => decide (u=0 → y 0=true)
    | .inr (.inr (.inr (.inr (h,a)))),y => decide (sideOK (D.cut (key h)) a (switch (D.flip (key h)) (y 0)) ∧
        y 1=markedBit (D.flip (key h)) a (y 0))
structure Conditions (D : Board n m) (u : J m) (v : V D u → Bool) : Prop where
  edge : ∀ e,edgeOK D u e (v (cell e))
  scan : ∀ a,scanOK (fun j => v (srcVar a ((order D u).symm j))) (fun j => v (state a j))
  root : u=0 → ∀ a,v (out a)=true
  shape : ∀ h,(D.cut (key h)).shape (toggle (D.flip (key h)) (template (fun a => v (rawVar h a))))
  bit : ∀ h a,v (adjusted h a)=markedBit (D.flip (key h)) a (v (rawVar h a))
theorem holds (D : Board n m) (u : J m) (v : V D u → Bool) :
    LocalCNF.Holds (blocks D u) v ↔ Conditions D u v := by
  have occ (h : Sides D.par u) (a : Mark n) :
      occupied (toggle (D.flip (key h)) (template (fun a => v (rawVar h a)))) a=switch (D.flip (key h)) (v (rawVar h a)) := by
    rw [occupied_toggle,read_template]
  constructor
  · intro H
    have side (h : Sides D.par u) (a : Mark n) := of_decide_eq_true (H (.inr (.inr (.inr (.inr (h,a))))))
    refine ⟨fun e => of_decide_eq_true (H (.inl e)),fun a => ⟨of_decide_eq_true (H (.inr (.inl a))),fun j => of_decide_eq_true (H (.inr (.inr (.inl (a,j)))))⟩,
      fun eq a => of_decide_eq_true (H (.inr (.inr (.inr (.inl a))))) eq,fun h => (shape_iff ..).mpr (fun a => ?_),fun h a => (side h a).2⟩
    rw [occ];exact (side h a).1
  · rintro H (e|a|⟨a,j⟩|a|⟨h,a⟩)
    · exact decide_eq_true (H.edge e)
    · exact decide_eq_true (H.scan a).1
    · exact decide_eq_true ((H.scan a).2 j)
    · exact decide_eq_true (fun hu => H.root hu a)
    · have hs := (shape_iff ..).mp (H.shape h) a
      rw [occ] at hs
      exact decide_eq_true (And.intro hs (H.bit h a))
end Core
end PEqualNP.Outside.L_pcx_728

namespace PEqualNP.Outside.L_pcx_728
open Finset
open scoped BigOperators Classical
open Library.RowTree511 Library.Pcx511 Library.Pcx511.Tree
open Library.RowTree511.Incidence (key terminal)
namespace Bags
noncomputable section
variable {n m : ℕ} (D : Board n m) (u : J m)
abbrev H := Sides D.par u
abbrev BV := LocalCNF.Var (Core.V D u) (Core.Test D u) 3
abbrev BC := LocalCNF.Index (Core.Test D u) 3
abbrev subV (h : H D u) := Mixed.Var (D.b (key h)) (D.width (key h))
abbrev subC (h : H D u) := Mixed.Clause (D.b (key h)) (D.width (key h))
abbrev P := (h : H D u) × (l : Label n) × Fin (D.b (key h) l)
abbrev X := Merge.Vars (BV D u) (H D u) (subV D u)
abbrev C := Merge.Clauses (BC D u) (H D u) (subC D u) (P D u) Empty
abbrev Q := (h : H D u) × (Fin (D.width (key h)) × Bool)
def base := LocalCNF.lit (Core.blocks D u)
def sub (h : H D u) := Mixed.lit (D.b (key h)) (D.k (key h)) (D.width (key h))
def left (p : P D u) : BV D u := .inl (Core.adjusted p.1 (((D.cut (key p.1)).member p.2.1 p.2.2).val))
def right (p : P D u) : (h : H D u) × subV D u h := ⟨p.1,Mixed.viewPin p.2.1 p.2.2⟩
def lit := Merge.lit (base D u) (sub D u) (left D u) (right D u) (fun e : Empty => nomatch e)
def obs (e : EntryAt D.home u) : X D u := .inl (.inl (Core.cell e.val))
def test (q : Q D u) : Hybrid.Test (X D u) (Trit D.par D.width u) :=
  let t := Mixed.hybridTest (b:=D.b (key q.1)) q.2
  ⟨.inr ⟨q.1,t.variableName⟩,terminal D.width q.1 t.trit,t.digit⟩
set_option synthInstance.maxSize 4000 in
def data : Transport.BagData D.par D.width D.home where
  X := X D
  C := C D
  Q := Q D
  lit := lit D
  test := test D
  obs := obs D
theorem read_test (d : Transport.Digits D.width) (w : X D u → Bool) (h : H D u) (q : Fin (D.width (key h)) × Bool) :
    let p := test D u ⟨h,q⟩
    let v := Mixed.hybridTest (b:=D.b (key h)) q
    (w p.variableName=decide (d p.trit.1.1.1 p.trit.1.1.2=p.digit)) ↔
    w (.inr ⟨h,v.variableName⟩)=decide (d (key h) v.trit=v.digit) := by cases h <;> rfl
end
end Bags
end PEqualNP.Outside.L_pcx_728

namespace PEqualNP.Outside.L_pcx_728
open Finset
open scoped BigOperators Classical
open Library.RowTree511.Incidence (key)
variable {n m : ℕ}
structure Signals (D : Board n m) (u : J m) where
  own : Mark n → Bool
  child : Kids D.par u → Mark n → Bool
namespace Signals
variable {D : Board n m} {u : J m}
def side (s : Signals D u) (h : Sides D.par u) : Mark n → Bool := h.elim (fun _ => s.own) s.child
def select (D : Board n m) (z : Finset (E n)) (u : J m) (e : E n) := decide (e∈z ∧ D.home e=u)
noncomputable def ordered (z : Finset (E n)) (s : Signals D u) (a : Mark n) (i : Fin (Core.count D u)) :=
  ((Core.order D u).symm i).elim (fun j => select D z u (atCell a j)) (fun v => s.child v a)
theorem ordered_sum (z : Finset (E n)) (s : Signals D u) (a : Mark n) :
    (∑ i,(ordered z s a i).toNat)=localAt D.home (fun e => decide (e∈z)) u a + ∑ v,(s.child v a).toNat := by
  let f : Core.Src D u → Bool := Sum.elim (fun j => select D z u (atCell a j)) (fun v => s.child v a)
  change (∑ i,(fun j => (f j).toNat) ((Core.order D u).symm i))=_
  rw [(Core.order D u).symm.sum_comp (fun j => (f j).toNat),Fintype.sum_sum_type]
  congr 1
  apply sum_congr rfl;intro j _
  by_cases h : atCell a j∈z <;> by_cases t : D.home (atCell a j)=u <;> simp [f,select,h,t]
noncomputable def fromVars (v : Core.V D u → Bool) : Signals D u := ⟨fun a => v (Core.out a),fun k a => v (Core.down k a)⟩
theorem fromVars_side (v : Core.V D u → Bool) (h : Sides D.par u) (a : Mark n) :
    (fromVars v).side h a=v (Core.rawVar h a) := by cases h <;> rfl

structure Local (D : Board n m) (u : J m) (z : Finset (E n)) (t : (v : J m) → Fin (D.width v) → Fin 3) (s : Signals D u) : Prop where
  board : ∀ e,e∈z → D.home e=u → e∈D.B
  balance : ∀ a,(s.own a).toNat=localAt D.home (fun e => decide (e∈z)) u a + ∑ v,(s.child v a).toNat
  root : u=0 → ∀ a,s.own a=true
  fit : ∀ h,(D.cut (key h)).fits (toggle (D.flip (key h)) (template (s.side h)))
  digits : ∀ h,t (key h)=D.enc (key h) (template (s.side h))
theorem cell_value {v : Core.V D u → Bool} {z : Finset (E n)} (H : Core.Conditions D u v)
    (obs : ∀ e,D.home e=u → v (Core.cell e)=decide (e∈z)) (e : E n) :
    v (Core.cell e)=select D z u e := by
  by_cases he : D.home e=u
  · simp [select,he,obs e he]
  · have no : v (Core.cell e)=false := Bool.eq_false_iff.mpr (fun h => he (H.edge e h).2)
    simp [select,he,no]
theorem source_value {v : Core.V D u → Bool} {z : Finset (E n)} (H : Core.Conditions D u v)
    (obs : ∀ e,D.home e=u → v (Core.cell e)=decide (e∈z)) (a : Mark n) (i : Fin (Core.count D u)) :
    v (Core.srcVar a ((Core.order D u).symm i))=ordered z (fromVars v) a i := by
  unfold ordered
  cases (Core.order D u).symm i with
  | inl j => exact cell_value H obs _
  | inr w => rfl
theorem read_balance {v : Core.V D u → Bool} {z : Finset (E n)} (H : Core.Conditions D u v)
    (obs : ∀ e,D.home e=u → v (Core.cell e)=decide (e∈z)) (a : Mark n) :
    ((fromVars v).own a).toNat=localAt D.home (fun e => decide (e∈z)) u a + ∑ w,((fromVars v).child w a).toNat := by
  rw [←ordered_sum]
  exact (scan_final _ _ (H.scan a)).trans (sum_congr rfl (fun i _ => congrArg Bool.toNat (source_value H obs a i)))
theorem realize {z : Finset (E n)} {t : (v : J m) → Fin (D.width v) → Fin 3} {s : Signals D u}
    (H : Local D u z t s) : ∃ v : Core.V D u → Bool,Core.Conditions D u v ∧
    (∀ e,D.home e=u → v (Core.cell e)=decide (e∈z)) ∧ fromVars v=s := by
  have runEx (a : Mark n) := scan_exists (ordered z s a) (s.own a) ((H.balance a).trans (ordered_sum z s a).symm)
  choose run hr hf using runEx
  let v : Core.V D u → Bool := Sum.elim (select D z u) (Sum.elim (fun p => s.child p.1 p.2)
    (Sum.elim (fun p => run p.1 p.2) (fun p => markedBit (D.flip (key p.1)) p.2 (s.side p.1 p.2))))
  have endv (a : Mark n) : v (Core.out a)=s.own a := hf a
  have raw (h : Sides D.par u) (a : Mark n) : v (Core.rawVar h a)=s.side h a := by
    cases h with
    | inl _ => exact endv a
    | inr _ => rfl
  have src (a : Mark n) (i : Fin (Core.count D u)) :
      v (Core.srcVar a ((Core.order D u).symm i))=ordered z s a i := by
    unfold ordered;cases (Core.order D u).symm i <;> rfl
  refine ⟨v,⟨?_,?_,fun hz a => (endv a).trans (H.root hz a),?_,?_⟩,?_,?_⟩
  · intro e hh;obtain ⟨he,hu⟩ : e∈z ∧ D.home e=u := of_decide_eq_true hh;exact ⟨H.board e he hu,hu⟩
  · intro a;simp_rw [src];exact hr a
  · intro h;simp_rw [raw];exact ⟨(H.fit h).1,(H.fit h).2.1,(H.fit h).2.2.1,(H.fit h).2.2.2.1⟩
  · intro h a;rw [raw];rfl
  · intro e he;change select D z u e=_;simp [select,he]
  · cases s with
    | mk own child => change Signals.mk _ _=Signals.mk own child;congr 1;exact funext endv
end Signals
end PEqualNP.Outside.L_pcx_728

namespace PEqualNP.Outside.L_pcx_728
open Finset
open scoped BigOperators Classical
open Library.RowTree511 Library.Pcx511 Library.Pcx511.Tree
open Library.RowTree511.Incidence (key)
open Library.RowTree511.Combinadic (weight value)
namespace Bags
noncomputable section
variable {n m : ℕ} (D : Board n m) (g : D.Good) (u : J m)
def packed (u : J m) (v : Core.V D u → Bool) (h : H D u) : Mixed.Words (D.b (key h)) :=
  fun l i => v (Core.adjusted h (((D.cut (key h)).member l i).val))
theorem packed_eq (v : Core.V D u → Bool) (hv : Core.Conditions D u v) (h : H D u) :
    packed D u v h=D.word (key h) (template ((Signals.fromVars v).side h)) := by
  funext l i
  rw [show D.word (key h) (template ((Signals.fromVars v).side h)) l i=_ from
      (D.cut (key h)).bit_read (D.flip (key h)) ((Signals.fromVars v).side h) l i,Signals.fromVars_side]
  exact hv.bit h _
include g in
theorem sub_iff (h : H D u) (a : Mixed.Words (D.b (key h))) (t : Transport.Digits D.width) :
    (∃ v : subV D u h → Bool,(∀ l (i : Fin (D.b (key h) l)),v (Mixed.viewPin l i)=a l i) ∧ CNF.Sat (sub D u h) v ∧
      ∀ q : Fin (D.width (key h)) × Bool,v (Mixed.hybridTest (b:=D.b (key h)) q).variableName =
      decide (t (key h) (Mixed.hybridTest (b:=D.b (key h)) q).trit=(Mixed.hybridTest (b:=D.b (key h)) q).digit)) ↔
    (∀ l,weight (List.ofFn (a l))=D.k (key h) l) ∧ Mixed.code (D.b (key h)) (D.k (key h)) a=value (List.ofFn (t (key h))) := by
  apply Mixed.vector_hybrid _ _ (D.k_le g _)
  rw [D.width_key u h];exact Mixed.power_width _ _
include g in
theorem node (z : Finset (E n)) (t : Transport.Digits D.width) :
    (∃ w : X D u → Bool,(∀ e : EntryAt D.home u,w (obs D u e)=decide (e.val∈z)) ∧ CNF.Sat (lit D u) w ∧
      ∀ q : Q D u,let test := test D u q
        w test.variableName=decide (t test.trit.1.1.1 test.trit.1.1.2=test.digit)) ↔
    ∃ s : Signals D u,Signals.Local D u z t s := by
  constructor
  · rintro ⟨w,ho,hw,ht⟩
    let v : Core.V D u → Bool := fun x => w (.inl (.inl x))
    obtain ⟨baseSat,subSat,tied,_⟩ := (Merge.sat ..).mp hw
    have hv := (Core.holds D u v).mp ((LocalCNF.exact (Core.blocks D u) v).mpr ⟨_,fun _ => rfl,baseSat⟩)
    have observe : ∀ e,D.home e=u → v (Core.cell e)=decide (e∈z) := fun e he => ho ⟨e,he⟩
    let s := Signals.fromVars v
    have parts (h : H D u) := (sub_iff D g u h (packed D u v h) t).mp
      ⟨fun y => w (.inr ⟨h,y⟩),fun l i => (tied ⟨h,l,i⟩).symm,subSat h,fun q => (read_test D u t w h q).mp (ht ⟨h,q⟩)⟩
    have parts' (h : H D u) := packed_eq D u v hv h ▸ parts h
    have fits (h : H D u) : (D.cut (key h)).fits (toggle (D.flip (key h)) (template (s.side h))) := by
      refine (D.cut (key h)).fits_of_weights ?_ (D.nonneg g _) ?_
      · rw [show s.side h=(fun a => v (Core.rawVar h a)) from funext (Signals.fromVars_side v h)];exact hv.shape h
      · intro l;exact ((D.cut (key h)).bits_weight _ l).symm.trans ((parts' h).1 l)
    refine ⟨s,⟨?_,Signals.read_balance hv observe,hv.root,fits,fun h => (D.read_iff _ (D.key_ne u h) _ (fits h) _).mp (parts' h).2⟩⟩
    intro e he hu;exact (hv.edge e ((observe e hu).trans (decide_eq_true he))).1
  · rintro ⟨s,hs⟩
    obtain ⟨v,hv,hobs,rfl⟩ := Signals.realize hs
    obtain ⟨baseV,basePin,baseSat⟩ := (LocalCNF.exact (Core.blocks D u) v).mp ((Core.holds D u v).mpr hv)
    have submodels (h : H D u) := (sub_iff D g u h (packed D u v h) t).mpr (by
      rw [packed_eq D u v hv h]
      exact ⟨fun l => ((D.cut (key h)).bits_weight _ l).trans ((D.cut (key h)).word_size (hs.fit h) l),
        (D.read_iff _ (D.key_ne u h) _ (hs.fit h) _).mpr (hs.digits h)⟩)
    choose subV pin sat read using submodels
    let w : X D u → Bool := Sum.elim baseV (fun p => subV p.1 p.2)
    refine ⟨w,fun e => (basePin _).trans (hobs e.val e.property),?_,?_⟩
    · apply (Merge.sat ..).mpr
      exact ⟨baseSat,sat,fun p => (basePin _).trans (pin p.1 p.2.1 p.2.2).symm,fun a => nomatch a⟩
    · rintro ⟨h,q⟩;exact (read_test D u t w h q).mpr (read h q)
include g in
theorem global (z : Finset (E n)) (t : Transport.Digits D.width) :
    (data D).Holds z t ↔ ∀ u,∃ s : Signals D u,Signals.Local D u z t s :=
  forall_congr' (fun u => node D g u z t)
end
end Bags
end PEqualNP.Outside.L_pcx_728

namespace PEqualNP.Outside.L_pcx_728
open Finset
open scoped BigOperators Classical
open Library.RowTree511.Incidence (key)
namespace Board
variable {n m : ℕ} (D : Board n m)
theorem local_model (g : D.Good) (z : Finset (E n)) (t : (u : J m) → Fin (D.width u) → Fin 3) :
    (∀ u,∃ s : Signals D u,Signals.Local D u z t s) ↔
    ∃ p : Equiv.Perm (Fin n), supp p⊆D.B ∧ z=supp p ∧ ∀ u,t u=D.enc u (traceOf p (D.inner u)) := by
  constructor
  · intro H;choose s hs using H
    have child (u : J m) (v : Kids D.par u) : (s u).child v=(s v.val).own := by
      let j : Sides D.par u := .inr v
      let i : Sides D.par v.val := .inl ⟨(),v.property.1⟩
      have equal := ((hs u).digits j).symm.trans ((hs v.val).digits i)
      have same := D.enc_inj v.val v.property.1 ((hs u).fit j) ((hs v.val).fit i) equal
      funext a;have h := congrArg (fun v => occupied v a) same
      change occupied (template ((s u).child v)) a=occupied (template ((s v.val).own)) a at h
      simpa only [read_template] using h
    have bal (u : J m) (a : Mark n) : ((s u).own a).toNat=localAt D.home (fun e => decide (e∈z)) u a +
        ∑ v : Kids D.par u,((s v.val).own a).toNat := by
      rw [(hs u).balance];congr 1;apply sum_congr rfl;intro v _;rw [child]
    have counted := totals_unique D.par g.root g.dec D.home (fun e => decide (e∈z)) (fun u => (s u).own) bal
    have ones (a : Mark n) : totalAt D.par D.home (fun e => decide (e∈z)) 0 a=1 := by
      rw [←counted,(hs 0).root rfl];rfl
    obtain ⟨p,hp⟩ := full_root D.par g.dec D.home _ ones
    have ze : z=supp p := by ext e;exact decide_eq_true_iff.symm.trans (hp e)
    have host : supp p⊆D.B := by intro e he;exact (hs (D.home e)).board e (ze ▸ he) rfl
    have own (u : J m) : (s u).own=canonical D.par D.home p u := by
      funext a
      have h := (counted u a).trans (canonical_count D.par D.home _ p hp u a).symm
      exact (show ∀ x y : Bool,x.toNat=y.toNat → x=y by decide) _ _ h
    refine ⟨p,host,ze,fun u => ?_⟩
    by_cases hu : u=0
    · subst u;funext j;exact Fin.elim0 (Fin.cast (by simp [width]) j)
    · let i : Sides D.par u := .inl ⟨(),hu⟩
      have H := (hs u).digits i
      change t u=D.enc u (template (s u).own) at H
      rwa [own,canonical_trace D.par D.home D.B p host] at H
  · rintro ⟨p,hp,rfl,ht⟩
    let c := canonical D.par D.home p
    let s (u : J m) : Signals D u := ⟨c u,fun v => c v.val⟩
    have side (u : J m) (h : Sides D.par u) : (s u).side h=c (key h) := by cases h <;> rfl
    have canon (u : J m) (a : Mark n) : (c u a).toNat=totalAt D.par D.home (fun e => decide (e∈supp p)) u a :=
      canonical_count _ _ _ _ (fun _ => decide_eq_true_iff) u a
    intro u;refine ⟨s u,⟨fun e he _ => hp he,?_,fun eq a => eq.symm ▸ canonical_root _ g.dec _ p a,?_,?_⟩⟩
    · intro a;change (c u a).toNat=_+∑ v : Kids D.par u,(c v.val a).toNat
      simp_rw [canon];exact total_split D.par g.root g.dec D.home _ u a
    · intro h;rw [side];exact D.canonical_fit g _ p hp
    · intro h;rw [side,ht,canonical_trace D.par D.home D.B p hp];rfl
end Board
end PEqualNP.Outside.L_pcx_728

/- The count of child incidences is adapted from JohanKRS's L-pcx-511, PR #64314.
Each mixed-radix block is charged once for each incident side. -/
namespace PEqualNP.Outside.L_pcx_728.Bags
open Library.RowTree511
open Library.RowTree511.Incidence (key Child Side Own)
open Finset
open scoped BigOperators Classical
noncomputable section
variable {n m : Nat} (D : Board n m) (u : J m)

def span := (Fintype.card (Kids D.par u)+1)*(n+1)^3

private theorem side_count : Fintype.card (H D u) ≤ Fintype.card (Kids D.par u)+1 := by
  have h := Fintype.card_subtype_le (fun _ : Unit => u ≠ 0)
  rw [Fintype.card_unit] at h
  rw [Fintype.card_sum]
  unfold Own Kids
  omega

private theorem span_sum : (∑ u,span D u)=(2*m+1)*(n+1)^3 := by
  let children (u : J m) := (Finset.univ.erase 0).filter (fun v => D.par v = u)
  have h (u) : Fintype.card (Kids D.par u)=(children u).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext v
    simp [children]
  have total : (∑ u,(children u).card)=m := by
    simpa [children,J] using (Finset.sum_card_fiberwise_eq_card_filter ((Finset.univ : Finset (J m)).erase 0) Finset.univ D.par)
  simp only [span,h,←Finset.sum_mul,Finset.sum_add_distrib,total]
  simp [J]
  ring

private theorem sum_uniform {A : Type} [Fintype A] (f : A → Nat) (k : Nat)
    (H : ∀ a, f a ≤ k) : (∑ a,f a) ≤ Fintype.card A*k := by
  exact (Finset.sum_le_sum (fun a _ => H a)).trans_eq (by simp)

private theorem small_core :
    Fintype.card (Core.V D u) ≤ 12*span D u ∧ Fintype.card (Core.Test D u) ≤ 12*span D u := by
  let d := Fintype.card (Kids D.par u)
  let s := Fintype.card (H D u)
  have hs : s≤d+1 := side_count D u
  have v : Fintype.card (Core.V D u) =
      n*n + (d*(n+n) + ((n+n)*(n+d+1) + s*(n+n))) := by
    simp only [Core.V,Core.count,Core.Src,E,Mark,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,d,s]
  have t : Fintype.card (Core.Test D u) =
      n*n + ((n+n) + ((n+n)*(n+d) + ((n+n) + s*(n+n)))) := by
    simp only [Core.Test,Core.count,Core.Src,E,Mark,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,d,s]
  have hs' : s*(n+n)≤(d+1)*(n+n) := Nat.mul_le_mul_right _ hs
  change _ ≤ 12*((d+1)*(n+1)^3) ∧ _ ≤ 12*((d+1)*(n+1)^3)
  rw [v,t]
  ring_nf at hs' ⊢
  omega

private theorem small_base :
    Fintype.card (BV D u) ≤ 400*span D u ∧ Fintype.card (BC D u) ≤ 1060*span D u := by
  obtain ⟨ha,hb⟩ := small_core D u
  have h : 0<span D u := by unfold span; positivity
  obtain ⟨v,c⟩ := LocalCNF.counts (Core.V D u) (Core.Test D u) 3
  change Fintype.card (LocalCNF.Var _ _ _) ≤ _ ∧ Fintype.card (LocalCNF.Index _ _) ≤ _
  rw [v,c]
  norm_num only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul]
  omega

private theorem mixed_counts (h : H D u) :
    Fintype.card (subV D u h) ≤ 12800000*(n+1)^3 ∧
    Fintype.card (subC D u h) ≤ 12800000*(n+1)^3 := by
  let j := key h
  obtain ⟨v,c,_⟩ := Mixed.cubic (D.b j) (D.k j)
  have b := D.sum_b j
  have r : (∑ l,D.b j l)+(2*n+1)+1 ≤ 4*(n+1) := by omega
  have grow : 200000*((∑ l,D.b j l)+(2*n+1)+1)^3 ≤ 12800000*(n+1)^3 := by
    calc
      _ ≤ 200000*(4*(n+1))^3 := by gcongr
      _ = _ := by ring
  dsimp only [subV,subC]
  rw [D.width_key u h]
  exact ⟨v.trans grow,c.trans grow⟩

private theorem p_count : Fintype.card (P D u) ≤ Fintype.card (H D u)*(2*n) := by
  simp only [P,Fintype.card_sigma,Fintype.card_fin]
  apply sum_uniform
  intro h
  exact D.sum_b (key h)

private theorem q_count : Fintype.card (Q D u) ≤ Fintype.card (H D u)*(4*n) := by
  simp only [Q,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  apply sum_uniform
  intro h
  have := D.width_bound (key h)
  omega

private theorem merged_counts {A B I P : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype P]
    (V C : I → Type) [∀ i,Fintype (V i)] [∀ i,Fintype (C i)] :
    Fintype.card (Merge.Vars A I V) = Fintype.card A + ∑ i,Fintype.card (V i) ∧
    Fintype.card (Merge.Clauses B I C P Empty) = Fintype.card B + ((∑ i,Fintype.card (C i))+Fintype.card P*2) := by
  simp only [Merge.Vars,Merge.Clauses,Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_empty,Nat.add_zero,and_self]

set_option synthInstance.maxSize 4000 in
theorem local_counts :
    Fintype.card (X D u) ≤ 13000000*span D u ∧
    Fintype.card (C D u) ≤ 13000000*span D u ∧ Fintype.card (Q D u) ≤ 4*span D u := by
  have hS := side_count D u
  have nS : n≤(n+1)^3 := (show n≤n+1 by omega).trans (Nat.le_self_pow (by decide) _)
  have hN : Fintype.card (H D u)*n ≤ span D u := Nat.mul_le_mul hS nS
  have hX := (sum_uniform (fun h : H D u => Fintype.card (subV D u h)) _ (fun h => (mixed_counts D u h).1))
  have hC := (sum_uniform (fun h : H D u => Fintype.card (subC D u h)) _ (fun h => (mixed_counts D u h).2))
  have major : Fintype.card (H D u)*(12800000*(n+1)^3) ≤ 12800000*span D u := by
    unfold span
    rw [Nat.mul_left_comm]
    gcongr
  have hv := hX.trans major
  have hc := hC.trans major
  obtain ⟨vb,cb⟩ := small_base D u
  have hp := p_count D u
  have hq := q_count D u
  rw [←Nat.mul_left_comm] at hp hq
  obtain ⟨vx,cx⟩ := merged_counts (A := BV D u) (B := BC D u) (P := P D u) (subV D u) (subC D u)
  change Fintype.card (Merge.Vars _ _ _) ≤ _ ∧ Fintype.card (Merge.Clauses _ _ _ _ _) ≤ _ ∧ _
  rw [vx,cx]
  omega

set_option synthInstance.maxSize 4000 in
theorem cost_bound : (data D).cost ≤ 4784002000*(m+1)*(n+1)^3 := by
  let S := (m+1)*(n+1)^3
  have bounds (f : J m → Nat) (k : Nat) (h : ∀ u, f u ≤ k*span D u) :
      (∑ u,f u)≤(2*k)*S := by
    calc
      _ ≤ ∑ u,k*span D u := Finset.sum_le_sum (fun u _ => h u)
      _ = k*((2*m+1)*(n+1)^3) := by rw [←Finset.mul_sum,span_sum]
      _ ≤ _ := by dsimp [S];ring_nf;omega
  have hv := bounds (fun u => Fintype.card (X D u)) _ (fun u => (local_counts D u).1)
  have hc := bounds (fun u => Fintype.card (C D u)) _ (fun u => (local_counts D u).2.1)
  have hq := bounds (fun u => Fintype.card (Q D u)) _ (fun u => (local_counts D u).2.2)
  have hw := bounds D.width 2 (fun u => by
    have hn := D.width_bound u
    have le : n ≤ span D u := by
      unfold span
      exact (show n≤(n+1)^3 from (show n≤n+1 by omega).trans (Nat.le_self_pow (by decide) _)).trans
        (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))
    omega)
  exact (Transport.BagData.cost_bound (data D) 26000000 26000000 8 4 hv hc hq hw).trans (by gcongr)

end
end PEqualNP.Outside.L_pcx_728.Bags

open PEqualNP.Outside.L_pcx_728 in
theorem PEqualNP.Outside.L_pcx_728 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ K : Nat, ∀ (n m : Nat),
  let T := Fin (m+1)
  let E := Fin n × Fin n
  let L := Fin (2*n+1)
  ∀ (par : T → T) (home : E → T) (B : Finset E) (flip : T → Bool)
    (rlabel clabel : T → Fin n → L),
    let supp := fun π : Equiv.Perm (Fin n) => Finset.univ.image (fun i => (i, π i))
    let inside := fun u : T => B.filter (fun e => ∃ d : Nat, (par^[d]) (home e) = u)
    let shore := fun u : T => if flip u then B \ inside u else inside u
    let sig := fun (u : T) (π : Equiv.Perm (Fin n)) =>
      let hits := supp π ∩ inside u
      (hits.image Prod.fst, hits.image Prod.snd)
    let width := fun u : T =>
      let H := shore u
      let F := B \ H
      let r := H.image Prod.fst
      let c := H.image Prod.snd
      let ro := F.image Prod.fst
      let co := F.image Prod.snd
      let rad := fun l : L =>
        let R := r.filter (fun i => rlabel u i = l)
        let C := c.filter (fun j => clabel u j = l)
        ((R ∩ ro).card + (C ∩ co).card).choose (C.card - (R \ ro).card)
      if u = 0 then 0 else Nat.clog 3 (Finset.univ.prod rad)
    par 0 = 0 → (∀ u, u ≠ 0 → par u < u) → (∃ π, supp π ⊆ B) →
    (∀ u e, e ∈ shore u → rlabel u e.1 = clabel u e.2) →
    ∃ (N : Nat) (G : SimpleGraph (Fin N)) (place : Fin N → T ⊕ T)
      (port view : E ↪ Fin N) (fixed : Fin N → Option (Fin 3)),
      let deg := fun v : Fin N => (Finset.univ.filter (fun w => G.Adj v w)).card
      let proper := fun c : Fin N → Fin 3 => ∀ v w, G.Adj v w → c v ≠ c w
      let ok := fun (x : Finset E) (c : Fin N → Fin 3) => proper c ∧
        (∀ v a, fixed v = some a → c v = a) ∧ (∀ e, e ∉ x → c (port e) = 1)
      let near := fun (a b : T ⊕ T) => (∃ u, a = Sum.inl u ∧ b = a) ∨
        ∃ u v, (u = v ∨ u = par v) ∧
          ((a = Sum.inl u ∧ b = Sum.inr v) ∨ (b = Sum.inl u ∧ a = Sum.inr v))
      let S := fun u : T => {v : Fin N // place v = Sum.inr u}
      ∃ code : (u : T) → (Finset (Fin n) × Finset (Fin n)) → S u → Fin 3,
        N ≤ K*(m+1)*(n+1)^3 ∧ (∀ v, deg v ≤ 4) ∧ (∃ c, proper c) ∧
        (∀ v w, G.Adj v w → near (place v) (place w)) ∧
        (∀ u, (Finset.univ.filter (fun v => place v = Sum.inr u)).card = width u) ∧
        (∀ u v, place v = Sum.inr u → deg v = 4) ∧ (∀ e f, port e ≠ view f) ∧
        (∀ e, place (port e) = Sum.inl (home e) ∧ place (view e) = Sum.inl (home e) ∧
          deg (port e) = 1 ∧ fixed (port e) = none) ∧
        (∀ v a, fixed v = some a → a ≠ 0 ∧ deg v = 1) ∧
        (∀ x c, ok x c → ∀ e, c (view e) ≠ 2) ∧
        (∀ u π σ, supp π ⊆ B → supp σ ⊆ B →
          (code u (sig u π) = code u (sig u σ) ↔ sig u π = sig u σ)) ∧
        ∀ (x z : Finset E) (word : (u : T) → S u → Fin 3),
          (∃ c, ok x c ∧ (∀ e, c (view e) = if e ∈ z then 1 else 0) ∧
            ∀ u (v : S u), c v.val = word u v) ↔
          ∃ π, supp π ⊆ B ∩ x ∧ z = supp π ∧ ∀ u, word u = code u (sig u π) := by
  apply package (K:=4784002000)
  intro n m D g
  exact Transport.assemble _ (Bags.data D) D.B supp (fun u p => traceOf p (D.inner u)) D.enc
    (Bags.cost_bound D) g.base (D.sig_inj g)
    (fun z t => (Bags.global D g z t).trans (D.local_model g z t))
