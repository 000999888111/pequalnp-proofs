import Mathlib.Data.List.Chain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import PEqualNP.Defs


namespace PEqualNP.Outside.L_meta_61146

abbrev Row (m k : ℕ) := (Fin 3 × Fin m) ⊕ Fin k
abbrev Tag (m k : ℕ) := (Row m k × Bool) ⊕ Fin m

abbrev Mask (n : ℕ) := Fin 3 → Finset (Fin n)
abbrev Triple := Fin 3 → ℕ

def rowBank {m k : ℕ} (innerBank : Fin k → Fin 3) : Row m k → Fin 3 :=
  Sum.elim Prod.fst innerBank

def rowLabel {n m k : ℕ} (E : Fin m → Fin 3 → Fin n) (innerLabel : Fin k → Fin n) :
    Row m k → Fin n :=
  Sum.elim (fun p => E p.2 p.1) innerLabel

structure Routing (n m h k : ℕ) (E : Fin m → Fin 3 → Fin n) where
  innerBank : Fin k → Fin 3
  innerLabel : Fin k → Fin n
  parent : Row m k → Fin n ⊕ Fin k
  depth : Row m k → ℕ
  rootLabel : ∀ t j, parent t = .inl j → rowLabel E innerLabel t = j
  rootDepth : ∀ t j, parent t = .inl j → depth t = 0
  childBank : ∀ t u, parent t = .inr u → rowBank innerBank t = innerBank u
  childLabel : ∀ t u, parent t = .inr u → rowLabel E innerLabel t = innerLabel u
  childDepth : ∀ t u, parent t = .inr u → depth t = depth (.inr u)+1
  leafDepth : ∀ i r, depth (.inl (i,r)) ≤ h
  rootCard : ∀ i j, (Finset.univ.filter (fun t => rowBank innerBank t = i ∧ parent t = .inl j)).card ≤ 1
  childCard : ∀ u, (Finset.univ.filter (fun t => parent t = .inr u)).card ≤ 2

variable {n m h k : ℕ} {E : Fin m → Fin 3 → Fin n}

def Routing.bank (C : Routing n m h k E) : Row m k → Fin 3 := rowBank C.innerBank

def Routing.label (C : Routing n m h k E) : Row m k → Fin n := rowLabel E C.innerLabel

def rootRows (C : Routing n m h k E) (V : Finset (Row m k)) (i : Fin 3) (j : Fin n) :
    Finset (Row m k) :=
  V.filter (fun t => C.bank t = i ∧ C.parent t = .inl j)

def childRows (C : Routing n m h k E) (V : Finset (Row m k)) (u : Fin k) :
    Finset (Row m k) :=
  V.filter (fun t => C.parent t = .inr u)

def Old (E : Fin m → Fin 3 → Fin n) (x : Mask n) (S : Finset (Fin m)) : Prop :=
  ∀ i j, (S.filter (fun r => E r i = j)).card = if j ∈ x i then 1 else 0

def Flips (C : Routing n m h k E) (x : Mask n) (S : Finset (Fin m))
    (V : Finset (Row m k)) : Prop :=
  (∀ i r, Sum.inl (i,r) ∈ V ↔ r ∈ S) ∧
  (∀ u, (childRows C V u).card = if Sum.inr u ∈ V then 1 else 0) ∧
  (∀ i j, (rootRows C V i j).card = if j ∈ x i then 1 else 0)

end PEqualNP.Outside.L_meta_61146


namespace PEqualNP.Outside.L_meta_61146.Trie

private theorem prefix_le {x y z : List Bool} (hx : x <+: z) (hy : y <+: z)
    (hle : x.length ≤ y.length) : x <+: y := by
  have e : x = y.take x.length := by
    calc
      x = z.take x.length := List.prefix_iff_eq_take.mp hx
      _ = (z.take y.length).take x.length := by rw [List.take_take,min_eq_left hle]
      _ = y.take x.length := congrArg _ (List.prefix_iff_eq_take.mp hy).symm
  rw [List.prefix_iff_eq_take]
  exact e

private theorem clash {p z : List Bool} (f : p ++ [false] <+: z) (t : p ++ [true] <+: z) :
    False := by
  have lengthEq : (p ++ [false]).length = (p ++ [true]).length := by simp
  have pfx := prefix_le f t lengthEq.le
  have equality := pfx.eq_of_length lengthEq
  have q := List.append_cancel_left equality
  simp at q

private theorem separate {x y : List Bool} (hx : ¬ x <+: y) (hy : ¬ y <+: x) :
    ∃ p bit, p ++ [bit] <+: x ∧ p ++ [!bit] <+: y := by
  induction x generalizing y with
  | nil => simp at hx
  | cons x X ih =>
    cases y with
    | nil => simp at hy
    | cons y Y =>
      by_cases eq : x = y
      · subst y
        obtain ⟨p,t,hp,hq⟩ := ih (by simpa using hx) (by simpa using hy)
        exact ⟨x::p,t,by simpa using hp,by simpa using hq⟩
      · have neg : (!x) = y := by cases x <;> cases y <;> simp_all
        exact ⟨[],x,by simp,by simp [neg]⟩

private theorem shared_le {x y p z : List Bool} {bit : Bool}
    (hx : p ++ [bit] <+: x) (hy : p ++ [!bit] <+: y)
    (hx' : z <+: x) (hy' : z <+: y) : z.length ≤ p.length := by
  by_contra! lt
  have len : (p ++ [bit]).length ≤ z.length := by simp; omega
  have len' : (p ++ [!bit]).length ≤ z.length := by simp; omega
  have lp := prefix_le hx hx' len
  have rp := prefix_le hy hy' len'
  cases bit
  · exact clash lp rp
  · exact clash rp lp

private theorem next_bit {x y : List Bool} (pre : x <+: y) (short : x.length < y.length) :
    ∃ bit : Bool, x ++ [bit] <+: y := by
  obtain ⟨xs,e⟩ := pre
  cases xs with
  | nil => simp [← e] at short
  | cons b xs =>
    refine ⟨b,⟨xs,?_⟩⟩
    simpa [List.append_assoc] using e

structure Code (m b : ℕ) where
  head : Fin m → Fin b
  word : Fin m → List Bool
  free : ∀ i j, head i = head j → word i <+: word j → i = j

variable {m b : ℕ} (C : Code m b)

abbrev Mark (b : ℕ) := Fin b × List Bool

def Pre (p q : Mark b) : Prop := p.1 = q.1 ∧ p.2 <+: q.2

def Short (p q : Mark b) : Prop := Pre p q ∧ p.2.length < q.2.length

theorem pre_trans {p q r : Mark b} (h : Pre p q) (s : Pre q r) : Pre p r :=
  ⟨h.1.trans s.1,h.2.trans s.2⟩

theorem pre_le {p q r : Mark b} (h : Pre p r) (s : Pre q r)
    (le : p.2.length ≤ q.2.length) : Pre p q :=
  ⟨h.1.trans s.1.symm,prefix_le h.2 s.2 le⟩

theorem pre_eq {p q : Mark b} (h : Pre p q) (le : q.2.length ≤ p.2.length) : p = q :=
  Prod.ext h.1 (h.2.eq_of_length_le le)

namespace Code

def leaf (i : Fin m) : Mark b := (C.head i,C.word i)

def forks (p : Mark b) : Prop :=
  (∃ i, Pre (p.1,p.2 ++ [false]) (C.leaf i)) ∧
  (∃ i, Pre (p.1,p.2 ++ [true]) (C.leaf i))

noncomputable def branches : Finset (Mark b) := by
  classical
  exact ((Finset.univ : Finset (Fin m)).biUnion fun i =>
    (Finset.range ((C.word i).length+1)).image fun n => (C.head i,(C.word i).take n)).filter C.forks

theorem mem_branches (p : Mark b) : p ∈ C.branches ↔ C.forks p := by
  classical
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro hf
    obtain ⟨i,hpre⟩ := hf.1
    have below : Pre p (C.leaf i) := ⟨hpre.1,(List.prefix_append _ _).trans hpre.2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
      Finset.mem_image.mpr ⟨p.2.length,Finset.mem_range.mpr (Nat.lt_succ_of_le below.2.length_le),?_⟩⟩,hf⟩
    exact Prod.ext below.1.symm (List.prefix_iff_eq_take.mp below.2).symm

abbrev Branch := {p : Mark b // p ∈ C.branches}
abbrev Node := C.Branch ⊕ Fin m

def mark : C.Node → Mark b
  | .inl p => p.val
  | .inr i => C.leaf i

theorem extends_leaf (x : C.Node) : ∃ i, Pre (C.mark x) (C.leaf i) := by
  cases x with
  | inr i => exact ⟨i,rfl,List.prefix_rfl⟩
  | inl p =>
    obtain ⟨i,h⟩ := ((C.mem_branches p).mp p.property).1
    exact ⟨i,h.1,(List.prefix_append _ _).trans h.2⟩

theorem not_short_leaf (i : Fin m) (x : C.Node) : ¬ Short (C.leaf i) (C.mark x) := by
  intro h
  obtain ⟨j,t⟩ := C.extends_leaf x
  have ij := pre_trans h.1 t
  have eq := C.free i j ij.1 ij.2
  subst j
  exact (Nat.not_le_of_gt h.2) t.2.length_le

theorem mark_injective : Function.Injective C.mark := by
  intro x y e
  cases x with
  | inl p =>
    cases y with
    | inl q => exact congrArg Sum.inl (Subtype.ext e)
    | inr j =>
      exfalso
      obtain ⟨i,h⟩ := ((C.mem_branches p).mp p.property).1
      apply C.not_short_leaf j (.inr i)
      change Short (C.leaf j) (C.leaf i)
      change p.val = C.leaf j at e
      rw [← e]
      exact ⟨⟨h.1,(List.prefix_append _ _).trans h.2⟩,by
        have le := h.2.length_le
        simpa using le⟩
  | inr i =>
    cases y with
    | inl q =>
      exfalso
      obtain ⟨j,h⟩ := ((C.mem_branches q).mp q.property).1
      apply C.not_short_leaf i (.inr j)
      change Short (C.leaf i) (C.leaf j)
      change C.leaf i = q.val at e
      rw [e]
      exact ⟨⟨h.1,(List.prefix_append _ _).trans h.2⟩,by
        have le := h.2.length_le
        simpa using le⟩
    | inr j =>
      change C.leaf i = C.leaf j at e
      have e' : Pre (C.leaf i) (C.leaf j) := e ▸ ⟨rfl,List.prefix_rfl⟩
      exact congrArg Sum.inr (C.free i j e'.1 e'.2)

theorem common {x y : C.Node} (head : (C.mark x).1 = (C.mark y).1)
    (nx : ¬ Pre (C.mark x) (C.mark y)) (ny : ¬ Pre (C.mark y) (C.mark x)) :
    ∃ p : C.Branch, Short p.val (C.mark x) ∧ Short p.val (C.mark y) ∧
      ∀ z : Mark b, Pre z (C.mark x) → Pre z (C.mark y) → z.2.length ≤ p.val.2.length := by
  obtain ⟨p,e,hx,hy⟩ := separate (fun h => nx ⟨head,h⟩) (fun h => ny ⟨head.symm,h⟩)
  obtain ⟨i,hi⟩ := C.extends_leaf x
  obtain ⟨j,hj⟩ := C.extends_leaf y
  let root : Mark b := ((C.mark x).1,p)
  have fork : C.forks root := by
    cases e
    · exact ⟨⟨i,hi.1,hx.trans hi.2⟩,⟨j,head.trans hj.1,hy.trans hj.2⟩⟩
    · exact ⟨⟨j,head.trans hj.1,hy.trans hj.2⟩,⟨i,hi.1,hx.trans hi.2⟩⟩
  refine ⟨⟨root,(C.mem_branches _).2 fork⟩,
    ⟨⟨rfl,(List.prefix_append _ _).trans hx⟩,?_⟩,
    ⟨⟨head,(List.prefix_append _ _).trans hy⟩,?_⟩,?_⟩
  · have le := hx.length_le
    simpa [root] using le
  · have le := hy.length_le
    simpa [root] using le
  · intro z hzx hzy
    exact shared_le hx hy hzx.2 hzy.2

theorem branch_middle {x y : C.Node} (h : Pre (C.mark x) (C.mark y)) (ne : x ≠ y) :
    ∃ p : C.Branch, x = .inl p ∧ Short p.val (C.mark y) := by
  have lt : (C.mark x).2.length < (C.mark y).2.length := by
    by_contra! le
    exact ne (C.mark_injective (pre_eq h le))
  cases x with
  | inl p => exact ⟨p,rfl,h,lt⟩
  | inr i => exact False.elim (C.not_short_leaf i y ⟨h,lt⟩)

noncomputable def ancestors (x : C.Node) : Finset C.Branch :=
  open scoped Classical in
  Finset.univ.filter fun p => Short p.val (C.mark x)

theorem mem_anc {x : C.Node} {p : C.Branch} :
    p ∈ C.ancestors x ↔ Short p.val (C.mark x) := by
  classical
  simp [ancestors]

theorem same_ancestor {x : C.Node} {p q : C.Branch}
    (hp : p ∈ C.ancestors x) (hq : q ∈ C.ancestors x) (eq : p.val.2.length=q.val.2.length) :
    p = q := by
  apply Subtype.ext
  apply pre_eq (pre_le (C.mem_anc.mp hp).1 (C.mem_anc.mp hq).1 eq.le) eq.ge

noncomputable def parent (x : C.Node) : Option C.Branch := by
  classical
  exact if h : (C.ancestors x).Nonempty then
    some (Classical.choose (Finset.exists_max_image (C.ancestors x) (fun p => p.val.2.length) h))
  else none

theorem parent_none {x : C.Node} : C.parent x = none ↔ C.ancestors x = ∅ := by
  classical
  by_cases h : (C.ancestors x).Nonempty
  · simp [parent,h,h.ne_empty]
  · simp [parent,Finset.not_nonempty_iff_eq_empty.mp h]

theorem parent_some {x : C.Node} {p : C.Branch} :
    C.parent x = some p ↔ p ∈ C.ancestors x ∧ ∀ q ∈ C.ancestors x, q.val.2.length ≤ p.val.2.length := by
  classical
  by_cases h : (C.ancestors x).Nonempty
  · let q := Classical.choose (Finset.exists_max_image (C.ancestors x) (fun p => p.val.2.length) h)
    have hq := Classical.choose_spec (Finset.exists_max_image (C.ancestors x) (fun p => p.val.2.length) h)
    change q ∈ C.ancestors x ∧ ∀ s ∈ C.ancestors x, s.val.2.length ≤ q.val.2.length at hq
    have par : C.parent x = some q := by simp [parent,h,q]
    rw [par,Option.some.injEq]
    refine ⟨fun e => e ▸ hq,fun hp => ?_⟩
    exact C.same_ancestor hq.1 hp.1 (Nat.le_antisymm (hp.2 q hq.1) (hq.2 p hp.1))
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp h
    simp [parent,hempty]

theorem ancestor_eq {x : C.Node} {p : C.Branch} (h : C.parent x = some p) :
    C.ancestors x = insert p (C.ancestors (.inl p)) := by
  classical
  obtain ⟨hp,maximal⟩ := C.parent_some.mp h
  have lead := C.mem_anc.mp hp
  ext q
  rw [Finset.mem_insert]
  constructor
  · intro hq
    have le := maximal q hq
    by_cases eq : q.val.2.length = p.val.2.length
    · exact Or.inl (C.same_ancestor hq hp eq)
    · exact Or.inr (C.mem_anc.mpr ⟨pre_le (C.mem_anc.mp hq).1 lead.1 le,
        Nat.lt_of_le_of_ne le eq⟩)
  · rintro (rfl | hq)
    · exact hp
    · have step := C.mem_anc.mp hq
      exact C.mem_anc.mpr ⟨pre_trans step.1 lead.1,step.2.trans lead.2⟩

noncomputable def depth (x : C.Node) : ℕ := (C.ancestors x).card

theorem depth_root {x : C.Node} (e : C.parent x = none) : C.depth x = 0 := by
  simp [depth,C.parent_none.mp e]

theorem depth_child {x : C.Node} {p : C.Branch} (e : C.parent x = some p) :
    C.depth x = C.depth (.inl p) + 1 := by
  classical
  have abs : p ∉ C.ancestors (.inl p) :=
    fun h => (Nat.lt_irrefl _) (C.mem_anc.mp h).2
  rw [depth,C.ancestor_eq e,Finset.card_insert_of_notMem abs]
  rfl

theorem depth_le (x : C.Node) : C.depth x ≤ (C.mark x).2.length := by
  classical
  unfold depth
  rw [← Finset.card_range (C.mark x).2.length]
  apply Finset.card_le_card_of_injOn (fun (p : C.Branch) => p.val.2.length)
  · exact fun _ h => Finset.mem_range.mpr (C.mem_anc.mp h).2
  · exact fun _ hp _ hq eq => C.same_ancestor hp hq eq

noncomputable def children (p : Option C.Branch) : Finset C.Node :=
  open scoped Classical in
  Finset.univ.filter fun x => C.parent x = p

theorem mem_children {x : C.Node} {p : Option C.Branch} :
    x ∈ C.children p ↔ C.parent x = p := by
  classical
  simp [children]

theorem siblings_incomparable {x y : C.Node} (samePar : C.parent x = C.parent y)
    (ne : x ≠ y) : ¬ Pre (C.mark x) (C.mark y) := by
  intro pr
  obtain ⟨p,e,pr⟩ := C.branch_middle pr ne
  have hp := C.mem_anc.mpr pr
  cases hx : C.parent x with
  | none =>
    rw [hx] at samePar
    simp [C.parent_none.mp samePar.symm] at hp
  | some q =>
    rw [hx] at samePar
    have hQ := C.parent_some.mp hx
    have mx := (C.parent_some.mp samePar.symm).2 p hp
    rw [e] at hQ
    exact (Nat.not_lt_of_ge mx) (C.mem_anc.mp hQ.1).2

theorem root_count : (C.children none).card ≤ b := by
  classical
  have bCard : (Finset.univ : Finset (Fin b)).card = b := by simp
  calc
    (C.children none).card ≤ (Finset.univ : Finset (Fin b)).card := ?_
    _ = b := bCard
  apply Finset.card_le_card_of_injOn (fun x => (C.mark x).1)
  · intro x _
    exact Finset.mem_univ _
  · intro x hx y hy e
    have ha := C.mem_children.mp hx
    have hb := C.mem_children.mp hy
    by_contra ne
    have same := ha.trans hb.symm
    obtain ⟨p,pr,_,_⟩ :=
      C.common e (C.siblings_incomparable same ne) (C.siblings_incomparable same.symm (fun e => ne e.symm))
    have hh := C.mem_anc.mpr pr
    simp [C.parent_none.mp ha] at hh

private def extend (p : Mark b) (bit : Bool) : Mark b := (p.1,p.2 ++ [bit])

noncomputable def direction (p : C.Branch) (x : C.Node) : Bool := by
  classical
  exact if h : Short p.val (C.mark x) then Classical.choose (next_bit h.1.2 h.2) else false

theorem direction_pre {p : C.Branch} {x : C.Node} (h : x ∈ C.children (some p)) :
    Pre (extend p.val (C.direction p x)) (C.mark x) := by
  classical
  have s := C.mem_anc.mp (C.parent_some.mp (C.mem_children.mp h)).1
  refine ⟨s.1.1,?_⟩
  simpa [direction,s,extend] using Classical.choose_spec (next_bit s.1.2 s.2)

theorem branch_count_le (p : C.Branch) : (C.children (some p)).card ≤ 2 := by
  classical
  have bound : (C.children (some p)).card ≤ (Finset.univ : Finset Bool).card := by
    apply Finset.card_le_card_of_injOn (C.direction p)
    · intro x _
      exact Finset.mem_univ _
    · intro x hx y hy e
      have hx' := C.direction_pre hx
      have hy' := C.direction_pre hy
      rw [← e] at hy'
      have h1 := C.mem_children.mp hx
      have h2 := C.mem_children.mp hy
      have same := h1.trans h2.symm
      by_contra ne
      obtain ⟨q,hq,_,maxLen⟩ := C.common (hx'.1.symm.trans hy'.1)
        (C.siblings_incomparable same ne) (C.siblings_incomparable same.symm (fun e => ne e.symm))
      have too := maxLen _ hx' hy'
      change (p.val.2 ++ [C.direction p x]).length ≤ q.val.2.length at too
      have max := (C.parent_some.mp h1).2 q (C.mem_anc.mpr hq)
      simp at too
      omega
  simpa using bound

theorem branch_child (p : C.Branch) (bit : Bool) :
    ∃ x ∈ C.children (some p), Pre (extend p.val bit) (C.mark x) := by
  classical
  let side := Finset.univ.filter fun x : C.Node => Pre (extend p.val bit) (C.mark x)
  have nonempty : side.Nonempty := by
    have fork := (C.mem_branches p).mp p.property
    obtain ⟨i,hi⟩ : ∃ i, Pre (extend p.val bit) (C.leaf i) := by
      cases bit
      · exact fork.1
      · exact fork.2
    exact ⟨.inr i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨x,hx,shortest⟩ := Finset.exists_min_image side (fun x => (C.mark x).2.length) nonempty
  have hpre := (Finset.mem_filter.mp hx).2
  refine ⟨x,C.mem_children.mpr (C.parent_some.mpr ⟨?_,?_⟩),hpre⟩
  · have le := hpre.2.length_le
    exact C.mem_anc.mpr ⟨⟨hpre.1,(List.prefix_append _ _).trans hpre.2⟩,by simpa [extend] using le⟩
  · intro q hq
    by_contra! le
    have pre_q := pre_le hpre (C.mem_anc.mp hq).1 (by
      change (p.val.2 ++ [bit]).length ≤ q.val.2.length
      simp
      omega)
    have hq' : Sum.inl q ∈ side := Finset.mem_filter.mpr ⟨Finset.mem_univ _,pre_q⟩
    exact (Nat.not_le_of_gt (C.mem_anc.mp hq).2) (shortest _ hq')

theorem branch_count (p : C.Branch) : (C.children (some p)).card = 2 := by
  classical
  obtain ⟨x,hx,pf⟩ := C.branch_child p false
  obtain ⟨y,hy,pt⟩ := C.branch_child p true
  have ps : ({x,y} : Finset C.Node) ⊆ C.children (some p) := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have ne : x ≠ y := by
    rintro rfl
    exact clash pf.2 pt.2
  have lb := Finset.card_le_card ps
  simp [ne] at lb
  exact Nat.le_antisymm (C.branch_count_le p) lb

theorem total_branches : Fintype.card C.Branch ≤ m := by
  classical
  have cardinal := Finset.card_eq_sum_card_fiberwise (f := C.parent)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  change Fintype.card C.Node = ∑ p : Option C.Branch, (C.children p).card at cardinal
  rw [Fintype.sum_option] at cardinal
  simp only [Fintype.card_sum,Fintype.card_fin,C.branch_count,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ] at cardinal
  change Fintype.card C.Branch + m = (C.children none).card + Fintype.card C.Branch * 2 at cardinal
  omega

end Code

end PEqualNP.Outside.L_meta_61146.Trie


namespace PEqualNP.Outside.L_meta_61146

open PEqualNP.Outside.L_meta_61146

variable {n m h : ℕ} (E : Fin m → Fin 3 → Fin n)

private def incidences (i : Fin 3) (j : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun r => E r i = j)

private noncomputable def rank (i : Fin 3) (j : Fin n) (r : ↥(incidences E i j)) : ℕ :=
  ((Fintype.equivFin ↥(incidences E i j)) r).val

private theorem rank_lt (i : Fin 3) (j : Fin n) (r : ↥(incidences E i j)) :
    rank E i j r < (incidences E i j).card := by
  simpa [rank] using ((Fintype.equivFin ↥(incidences E i j)) r).isLt

private theorem rank_inj (i : Fin 3) (j : Fin n) : Function.Injective (rank E i j) :=
  fun _ _ e => (Fintype.equivFin ↥(incidences E i j)).injective (Fin.ext e)

private theorem incidence (i : Fin 3) (r : Fin m) :
    r ∈ incidences E i (E r i) := by simp [incidences]

private noncomputable def rankAt (i : Fin 3) (r : Fin m) : ℕ :=
  rank E i (E r i) ⟨r,incidence E i r⟩

private theorem rankAt_at (i : Fin 3) (r : Fin m) {j : Fin n} (e : E r i = j) :
    rankAt E i r = rank E i j ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩⟩ := by
  subst j
  rfl

private noncomputable def code (h : ℕ)
    (cap : ∀ i j, (incidences E i j).card ≤ 2^h) (i : Fin 3) : Trie.Code m n := by
  let digits : Fin (2^h) ≃ (Fin h → Bool) := by
    have num : Fintype.card (Fin h → Bool) = 2^h := by simp
    exact (finCongr num.symm).trans (Fintype.equivFin _).symm
  let raw (r : Fin m) : Fin (2^h) :=
    ⟨rankAt E i r, (rank_lt E i (E r i) _).trans_le (cap i _)⟩
  let word := fun r => List.ofFn (digits (raw r))
  refine ⟨fun r => E r i,word,?_⟩
  intro r s e sub
  have ew : word r = word s := sub.eq_of_length (by simp [word])
  have er : rankAt E i r = rankAt E i s :=
    congrArg Fin.val (digits.injective (List.ofFn_injective ew))
  rw [rankAt_at E i r e, rankAt_at E i s rfl] at er
  exact congrArg Subtype.val (rank_inj E i (E s i) er)

private theorem code_len (h : ℕ) (cap : ∀ i j, (incidences E i j).card ≤ 2^h)
    (i : Fin 3) (r : Fin m) : ((code E h cap i).word r).length = h := by
  unfold code
  simp

private theorem unique_root {a b : ℕ} (C : Trie.Code a b) {x y : C.Node}
    (hx : C.parent x = none) (hy : C.parent y = none) (eq : (C.mark x).1=(C.mark y).1) :
    x = y := by
  by_contra different
  have same := hx.trans hy.symm
  obtain ⟨p,below,_,_⟩ := C.common eq (C.siblings_incomparable same different)
    (C.siblings_incomparable same.symm (fun e => different e.symm))
  have h := C.mem_anc.mpr below
  simp [C.parent_none.mp hx] at h

theorem routing_exists
    (cap : ∀ i j, (Finset.univ.filter (fun r => E r i = j)).card ≤ 2^h) :
    ∃ k ≤ 3*m, Nonempty (Routing n m h k E) := by
  classical
  let C := code E h cap
  let I := Σ i : Fin 3, (C i).Branch
  let N := Σ i : Fin 3, (C i).Node
  let k := Fintype.card I
  let key : I ≃ Fin k := Fintype.equivFin I
  have kbd : k ≤ 3*m := by
    change Fintype.card I ≤ 3*m
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : Fin 3, m := Finset.sum_le_sum fun i _ => (C i).total_branches
      _ = _ := by simp
  let innerBank (u : Fin k) := (key.symm u).1
  let innerLabel (u : Fin k) := (key.symm u).2.val.1
  let forInner (u : I) : N := ⟨u.1,.inl u.2⟩
  let unpack : Row m k → N :=
    Sum.elim (fun p => ⟨p.1,.inr p.2⟩) (fun u => forInner (key.symm u))
  let lift (i : Fin 3) : (C i).Node → Row m k :=
    Sum.elim (fun p => .inr (key ⟨i,p⟩)) (fun r => .inl (i,r))
  have unpackL (i : Fin 3) (x : (C i).Node) : unpack (lift i x) = ⟨i,x⟩ := by
    cases x with
    | inl p =>
      change forInner (key.symm (key ⟨i,p⟩)) = ⟨i,.inl p⟩
      rw [key.symm_apply_apply]
    | inr r => rfl
  have lift_inj (i : Fin 3) : Function.Injective (lift i) := by
    intro x y e
    have q : (⟨i,x⟩ : N) = ⟨i,y⟩ := by rw [← unpackL,← unpackL,e]
    exact eq_of_heq (Sigma.mk.inj q).2
  have covers (t : Row m k) : ∃ i x, lift i x = t := by
    cases t with
    | inl p => exact ⟨p.1,.inr p.2,rfl⟩
    | inr j => exact ⟨(key.symm j).1,.inl (key.symm j).2,congrArg Sum.inr (key.apply_symm_apply _)⟩
  let transfer (t : N) : Fin n ⊕ Fin k :=
    ((C t.1).parent t.2).elim (.inl ((C t.1).mark t.2).1)
      (fun p => .inr (key ⟨t.1,p⟩))
  let parent (t : Row m k) := transfer (unpack t)
  let depth (t : Row m k) := (C (unpack t).1).depth (unpack t).2
  have pt (i : Fin 3) (x : (C i).Node) :
      parent (lift i x) =
        ((C i).parent x).elim (.inl ((C i).mark x).1) (fun p => .inr (key ⟨i,p⟩)) := by
    change transfer (unpack (lift i x)) = _
    rw [unpackL]
  have dt (i : Fin 3) (x : (C i).Node) : depth (lift i x)=(C i).depth x := by
    change (C (unpack (lift i x)).1).depth (unpack (lift i x)).2 = _
    rw [unpackL]
  have bt (i : Fin 3) (x : (C i).Node) : rowBank innerBank (lift i x)=i := by
    cases x with
    | inl z =>
      change (key.symm (key ⟨i,z⟩)).1=i
      rw [key.symm_apply_apply]
    | inr r => rfl
  have lt (i : Fin 3) (x : (C i).Node) : rowLabel E innerLabel (lift i x)=((C i).mark x).1 := by
    cases x with
    | inl z =>
      change (key.symm (key ⟨i,z⟩)).2.val.1=z.val.1
      rw [key.symm_apply_apply]
    | inr r => rfl
  have toRoot {i : Fin 3} {x : (C i).Node} {j : Fin n} :
      parent (lift i x) = .inl j ↔ (C i).parent x = none ∧ ((C i).mark x).1 = j := by
    rw [pt]
    cases (C i).parent x <;> simp
  have select {i : Fin 3} {x : (C i).Node} {u : Fin k} (ht : parent (lift i x) = .inr u) :
      ∃ p, (C i).parent x = some p ∧ key ⟨i,p⟩ = u := by
    rw [pt] at ht
    cases e : (C i).parent x with
    | none => simp [e] at ht
    | some p => exact ⟨p,rfl,by simpa [e] using ht⟩
  have keyBank (i) (p : (C i).Branch) : innerBank (key ⟨i,p⟩) = i := by
    simp [innerBank]
  have keyLabel (i) (p : (C i).Branch) : innerLabel (key ⟨i,p⟩) = p.val.1 := by
    change (key.symm (key ⟨i,p⟩)).2.val.1 = p.val.1
    rw [key.symm_apply_apply]
  refine ⟨k,kbd,⟨{
    innerBank := innerBank
    innerLabel := innerLabel
    parent := parent
    depth := depth
    rootLabel := ?_
    rootDepth := ?_
    childBank := ?_
    childLabel := ?_
    childDepth := ?_
    leafDepth := ?_
    rootCard := ?_
    childCard := ?_ }⟩⟩
  · intro t j ht
    obtain ⟨i,x,rfl⟩ := covers t
    rw [lt]
    exact (toRoot.mp ht).2
  · intro t j ht
    obtain ⟨i,x,rfl⟩ := covers t
    rw [dt]
    exact (C i).depth_root (toRoot.mp ht).1
  · intro t u ht
    obtain ⟨i,x,rfl⟩ := covers t
    obtain ⟨p,hp,rfl⟩ := select ht
    rw [bt,keyBank]
  · intro t u ht
    obtain ⟨i,x,rfl⟩ := covers t
    obtain ⟨p,hp,rfl⟩ := select ht
    rw [lt,keyLabel]
    exact ((C i).mem_anc.mp ((C i).parent_some.mp hp).1).1.1.symm
  · intro t u ht
    obtain ⟨i,x,rfl⟩ := covers t
    obtain ⟨p,hp,rfl⟩ := select ht
    change depth (lift i x) = depth (lift i (.inl p))+1
    rw [dt,dt]
    exact (C i).depth_child hp
  · intro i r
    change depth (lift i (.inr r)) ≤ h
    rw [dt]
    exact ((C i).depth_le (.inr r)).trans (code_len E h cap i r).le
  · intro i j
    apply Finset.card_le_one.mpr
    intro v hv w hw
    obtain ⟨a,x,rfl⟩ := covers v
    obtain ⟨b,y,rfl⟩ := covers w
    have ev : a = i ∧ parent (lift a x) = .inl j := by
      simpa only [bt] using (Finset.mem_filter.mp hv).2
    have ew : b = i ∧ parent (lift b y) = .inl j := by
      simpa only [bt] using (Finset.mem_filter.mp hw).2
    obtain ⟨ea,ha⟩ := ev
    obtain ⟨eb,hb⟩ := ew
    subst a
    subst b
    have e := unique_root (C i) (toRoot.mp ha).1 (toRoot.mp hb).1
      ((toRoot.mp ha).2.trans (toRoot.mp hb).2.symm)
    rw [e]
  · intro u
    obtain ⟨⟨i,p⟩,rfl⟩ := key.surjective u
    let f : (C i).Node ↪ Row m k := ⟨lift i,lift_inj i⟩
    have sub : (Finset.univ.filter (fun t => parent t = .inr (key ⟨i,p⟩))) ⊆
        ((C i).children (some p)).map f := by
      intro t ht
      obtain ⟨j,x,rfl⟩ := covers t
      obtain ⟨r,hr,eq⟩ := select (Finset.mem_filter.mp ht).2
      have same : (⟨j,r⟩ : I) = ⟨i,p⟩ := key.injective eq
      obtain ⟨ej,er⟩ := Sigma.mk.inj same
      subst j
      have er' : r = p := eq_of_heq er
      subst r
      exact Finset.mem_map.mpr ⟨x,(C i).mem_children.mpr hr,rfl⟩
    exact (Finset.card_le_card sub).trans (by rw [Finset.card_map]; exact (C i).branch_count_le p)

end PEqualNP.Outside.L_meta_61146


namespace PEqualNP.Outside.L_meta_61146

open scoped BigOperators

variable {n m h k : ℕ} {E : Fin m → Fin 3 → Fin n}
variable (C : Routing n m h k E)

private structure PathInfo (x : Row m k) (V : Finset (Row m k)) : Prop where
  contains : x ∈ V
  height : ∀ y ∈ V, C.depth y ≤ C.depth x
  scope : ∀ y ∈ V, C.bank y = C.bank x ∧ C.label y = C.label x
  size : V.card = C.depth x+1
  roots : ∀ i j, (rootRows C V i j).card = (if C.bank x = i ∧ C.label x = j then 1 else 0)
  children : ∀ u, (childRows C V u).card =
    (if Sum.inr u ∈ V ∧ Sum.inr u ≠ x then 1 else 0)
  leaves : ∀ (i : Fin 3) (r : Fin m), Sum.inl (i,r) ∈ V ↔ Sum.inl (i,r) = x

private theorem filter_single_card {α : Type*} [DecidableEq α] (x : α) (p : α → Prop)
    [DecidablePred p] : (({x} : Finset α).filter p).card = if p x then 1 else 0 := by
  by_cases hp : p x
  · have e : ({x} : Finset α).filter p = {x} := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_singleton]
      exact ⟨And.left,fun h => ⟨h,h.symm ▸ hp⟩⟩
    simp [hp,e]
  · have e : ({x} : Finset α).filter p = ∅ := Finset.filter_eq_empty_iff.2 (by
      intro y hy
      rw [Finset.mem_singleton.1 hy]
      exact hp)
    simp [hp,e]

private theorem pathExists (x : Row m k) : ∃ V, PathInfo C x V := by
  have go (d : ℕ) : ∀ x : Row m k, C.depth x = d → ∃ V, PathInfo C x V := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro x hd
      cases par : C.parent x with
      | inl j₀ =>
        refine ⟨{x},⟨by simp,?_,?_,?_,?_,?_,?_⟩⟩
        · intro y why; rw [Finset.mem_singleton.1 why]
        · intro y why; rw [Finset.mem_singleton.1 why]; exact ⟨rfl,rfl⟩
        · simp [C.rootDepth x j₀ par]
        · intro i j
          rw [rootRows,filter_single_card]
          have lbl : C.label x = j₀ := C.rootLabel x j₀ par
          simp only [par,lbl,Sum.inl.injEq]
        · intro u
          simp only [childRows,filter_single_card,par,Sum.inl_ne_inr,ite_false,
            Finset.mem_singleton,and_not_self]
        · simp
      | inr u =>
        have dh := C.childDepth x u par
        have bk : C.bank x = C.bank (.inr u) := C.childBank x u par
        have lb : C.label x = C.label (.inr u) := C.childLabel x u par
        obtain ⟨V,old⟩ := ih (C.depth (.inr u)) (by omega) (.inr u) rfl
        have fresh : x ∉ V := by
          intro mem
          have small := old.height x mem
          omega
        refine ⟨insert x V,⟨Finset.mem_insert_self _ _,?_,?_,?_,?_,?_,?_⟩⟩
        · intro y why
          rcases Finset.mem_insert.1 why with e | mem
          · rw [e]
          · have w := old.height y mem; omega
        · intro y why
          rcases Finset.mem_insert.1 why with rfl | mem
          · exact ⟨rfl,rfl⟩
          · rw [bk,lb]; exact old.scope y mem
        · rw [Finset.card_insert_of_notMem fresh,old.size,dh]
        · intro i j
          have e : rootRows C (insert x V) i j = rootRows C V i j := by
            simp [rootRows,Finset.filter_insert,par]
          rw [e,old.roots,bk,lb]
        · intro q
          by_cases eq : q = u
          · subst q
            have oldCount : (childRows C V u).card = 0 := by simpa using old.children u
            have haveU : Sum.inr u ∈ insert x V := Finset.mem_insert_of_mem old.contains
            have neX : Sum.inr u ≠ x := fun e => fresh (e ▸ old.contains)
            have adding : childRows C (insert x V) u = insert x (childRows C V u) := by
              simp [childRows,Finset.filter_insert,par]
            have notChild : x ∉ childRows C V u := fun e => fresh (Finset.mem_filter.1 e).1
            rw [adding,Finset.card_insert_of_notMem notChild,oldCount]
            simp [haveU,neX]
          · have same : childRows C (insert x V) q = childRows C V q := by
              simp [childRows,Finset.filter_insert,par,Ne.symm eq]
            rw [same,old.children]
            have hEq : (Sum.inr q ∈ V ∧ Sum.inr q ≠ (Sum.inr u : Row m k)) ↔
                (Sum.inr q ∈ insert x V ∧ Sum.inr q ≠ x) := by
              constructor
              · rintro ⟨hq,_⟩
                exact ⟨Finset.mem_insert_of_mem hq,fun e => fresh (e ▸ hq)⟩
              · rintro ⟨hq,neq⟩
                exact ⟨(Finset.mem_insert.1 hq).resolve_left neq,fun e => eq (Sum.inr.inj e)⟩
            by_cases key : Sum.inr q ∈ V ∧ Sum.inr q ≠ (Sum.inr u : Row m k)
            · rw [ite_eq_left key,ite_eq_left (hEq.1 key)]
            · rw [ite_eq_right key,ite_eq_right (fun h => key (hEq.2 h))]
        · intro i r
          simp only [Finset.mem_insert,old.leaves,Sum.inl_ne_inr,or_false]
  exact go _ x rfl

private noncomputable def leafPath (i : Fin 3) (r : Fin m) : Finset (Row m k) :=
  Classical.choose (pathExists C (.inl (i,r)))

private theorem leafPathInfo (i : Fin 3) (r : Fin m) : PathInfo C (.inl (i,r)) (leafPath C i r) :=
  Classical.choose_spec (pathExists C (.inl (i,r)))

noncomputable def flipSet (S : Finset (Fin m)) : Finset (Row m k) :=
  ((Finset.univ : Finset (Fin 3)) ×ˢ S).biUnion (fun p => leafPath C p.1 p.2)

private theorem memFlip {S : Finset (Fin m)} {x : Row m k} :
    x ∈ flipSet C S ↔ ∃ i r, r ∈ S ∧ x ∈ leafPath C i r := by
  simp only [flipSet,Finset.mem_biUnion,Finset.mem_product,Finset.mem_univ,true_and,Prod.exists]

private def groupRows (V : Finset (Row m k)) (i : Fin 3) (j : Fin n) :=
  V.filter (fun t => C.bank t = i ∧ C.label t = j)

private theorem oldUnique {x : Mask n} {S : Finset (Fin m)} (ho : Old E x S) {i : Fin 3}
    {r s : Fin m} (hr : r ∈ S) (hs : s ∈ S) (he : E r i = E s i) : r = s := by
  have upper : (S.filter (fun v => E v i = E r i)).card ≤ 1 := by
    rw [ho i (E r i)]
    split <;> decide
  exact Finset.card_le_one.1 upper r (Finset.mem_filter.2 ⟨hr,rfl⟩)
    s (Finset.mem_filter.2 ⟨hs,he.symm⟩)

private theorem groupPath {x : Mask n} {S : Finset (Fin m)} (ho : Old E x S)
    (i : Fin 3) (r : Fin m) (hr : r ∈ S) :
    groupRows C (flipSet C S) i (E r i) = leafPath C i r := by
  ext t
  simp only [groupRows,Finset.mem_filter,memFlip]
  constructor
  · rintro ⟨⟨j,s,hs,mem⟩,bk,lb⟩
    have key := (leafPathInfo C j s).scope t mem
    have eqBank : j = i := key.1.symm.trans bk
    subst j
    have eqLabel : E s i = E r i := key.2.symm.trans lb
    have eq := oldUnique ho hs hr eqLabel
    exact eq ▸ mem
  · intro mem
    exact ⟨⟨i,r,hr,mem⟩,(leafPathInfo C i r).scope t mem⟩

private theorem groupEmpty {S : Finset (Fin m)} (i : Fin 3) (j : Fin n)
    (no : ¬ ∃ r ∈ S, E r i = j) : groupRows C (flipSet C S) i j = ∅ := by
  apply Finset.filter_eq_empty_iff.2
  intro t h key
  obtain ⟨i',r,hr,mem⟩ := (memFlip C).1 h
  have e := (leafPathInfo C i' r).scope t mem
  have eq : i' = i := e.1.symm.trans key.1
  subst i'
  exact no ⟨r,hr,e.2.symm.trans key.2⟩

private theorem childGroup (V : Finset (Row m k)) (u : Fin k) :
    childRows C (groupRows C V (C.innerBank u) (C.innerLabel u)) u = childRows C V u := by
  ext t
  simp only [childRows,groupRows,Finset.mem_filter]
  exact ⟨fun ⟨⟨hx,_⟩,hp⟩ => ⟨hx,hp⟩,
    fun ⟨hx,hp⟩ => ⟨⟨hx,C.childBank t u hp,C.childLabel t u hp⟩,hp⟩⟩

private theorem childGroupSelf (V : Finset (Row m k)) (u : Fin k) :
    Sum.inr u ∈ groupRows C V (C.innerBank u) (C.innerLabel u) ↔ Sum.inr u ∈ V := by
  simp only [groupRows,Finset.mem_filter]
  exact ⟨And.left,fun h => ⟨h,rfl,rfl⟩⟩

private theorem rootGroup (V : Finset (Row m k)) (i : Fin 3) (j : Fin n) :
    rootRows C (groupRows C V i j) i j = rootRows C V i j := by
  ext t
  simp only [rootRows,groupRows,Finset.mem_filter]
  exact ⟨fun ⟨⟨hx,_⟩,hi,hp⟩ => ⟨hx,hi,hp⟩,
    fun ⟨hx,hi,hp⟩ => ⟨⟨hx,hi,C.rootLabel t j hp⟩,hi,hp⟩⟩

theorem oldFlips {x : Mask n} {S : Finset (Fin m)} (ho : Old E x S) :
    Flips C x S (flipSet C S) := by
  refine ⟨?_,?_,?_⟩
  · intro i r
    rw [memFlip]
    constructor
    · rintro ⟨j,s,hs,hm⟩
      have ep := (leafPathInfo C j s).leaves i r |>.1 hm
      have er : r = s := congrArg Prod.snd (Sum.inl.inj ep)
      exact er.symm ▸ hs
    · intro h
      exact ⟨i,r,h,(leafPathInfo C i r).contains⟩
  · intro u
    let i := C.innerBank u
    let j := C.innerLabel u
    rw [← childGroup C (flipSet C S) u]
    simp only [← childGroupSelf C (flipSet C S) u]
    by_cases has : ∃ r ∈ S, E r i = j
    · obtain ⟨r,hr,his⟩ := has
      change (childRows C (groupRows C (flipSet C S) i j) u).card =
        (if Sum.inr u ∈ groupRows C (flipSet C S) i j then 1 else 0)
      rw [← his,groupPath C ho i r hr]
      simpa using (leafPathInfo C i r).children u
    · rw [groupEmpty C i j has]
      simp [childRows]
  · intro i j
    have pos : (∃ r ∈ S, E r i = j) ↔ j ∈ x i := by
      have e : (∃ r ∈ S, E r i = j) ↔ 0 < (S.filter (fun r => E r i = j)).card := by
        rw [Finset.card_pos]
        simp only [Finset.Nonempty,Finset.mem_filter]
      rw [e,ho i j]
      split <;> simp_all
    rw [← rootGroup C (flipSet C S) i j]
    by_cases has : ∃ r ∈ S, E r i = j
    · have jmem := pos.1 has
      obtain ⟨r,hr,hj⟩ := has
      have gp : groupRows C (flipSet C S) i j = leafPath C i r := by
        rw [← hj]; exact groupPath C ho i r hr
      rw [gp,ite_eq_left jmem,(leafPathInfo C i r).roots i j]
      simp [Routing.bank,Routing.label,rowBank,rowLabel,hj]
    · rw [groupEmpty C i j has,ite_eq_right (fun e => has (pos.2 e))]
      simp [rootRows]

private theorem flow_by_parent (V : Finset (Row m k)) (i : Fin 3) (j : Fin n) :
    (groupRows C V i j).card =
      (rootRows C V i j).card +
        ∑ u : Fin k, if C.innerBank u = i ∧ C.innerLabel u = j then (childRows C V u).card else 0 := by
  let Q := groupRows C V i j
  have rootTerm (j' : Fin n) :
      (Q.filter (fun t => C.parent t = .inl j')).card =
        if j' = j then (rootRows C V i j).card else 0 := by
    by_cases e : j' = j
    · subst j'
      rw [ite_eq_left rfl]
      have ent : Q.filter (fun t => C.parent t = .inl j) = rootRows C V i j := by
        ext t
        simp only [Q,groupRows,rootRows,Finset.mem_filter]
        exact ⟨fun ⟨⟨h,b,_⟩,p⟩ => ⟨h,b,p⟩,
          fun ⟨h,b,p⟩ => ⟨⟨h,b,C.rootLabel t j p⟩,p⟩⟩
      rw [ent]
    · rw [ite_eq_right e]
      have out : Q.filter (fun t => C.parent t = .inl j') = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        intro t ht hz
        have key := (Finset.mem_filter.1 ht).2.2
        exact e ((C.rootLabel t j' hz).symm.trans key)
      rw [out,Finset.card_empty]
  have childTerm (u : Fin k) :
      (Q.filter (fun t => C.parent t = .inr u)).card =
        if C.innerBank u = i ∧ C.innerLabel u = j then (childRows C V u).card else 0 := by
    by_cases test : C.innerBank u = i ∧ C.innerLabel u = j
    · rw [ite_eq_left test]
      exact congrArg Finset.card (show childRows C Q u = childRows C V u by
        change childRows C (groupRows C V i j) u = _
        rw [← test.1,← test.2]
        exact childGroup C V u)
    · rw [ite_eq_right test]
      have out : Q.filter (fun t => C.parent t = .inr u) = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        intro t ht hz
        have key := (Finset.mem_filter.1 ht).2
        exact test ⟨(C.childBank t u hz).symm.trans key.1,(C.childLabel t u hz).symm.trans key.2⟩
      rw [out,Finset.card_empty]
  change Q.card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := C.parent) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
    Fintype.sum_sum_type]
  simp only [rootTerm,childTerm,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

private theorem flow_by_row {x : Mask n} {S : Finset (Fin m)} {V : Finset (Row m k)}
    (hf : Flips C x S V) (i : Fin 3) (j : Fin n) :
    (groupRows C V i j).card =
      (S.filter (fun r => E r i = j)).card +
        ∑ u : Fin k, if C.innerBank u = i ∧ C.innerLabel u = j then
          (if Sum.inr u ∈ V then 1 else 0) else 0 := by
  let Q := groupRows C V i j
  have row (u : Fin k) : (if Sum.inr u ∈ Q then 1 else 0) =
      if C.innerBank u = i ∧ C.innerLabel u = j then
          (if Sum.inr u ∈ V then 1 else 0) else 0 := by
    have enter : Sum.inr u ∈ Q ↔ Sum.inr u ∈ V ∧ (C.innerBank u = i ∧ C.innerLabel u = j) :=
      Finset.mem_filter
    by_cases hu : Sum.inr u ∈ V <;> by_cases key : C.innerBank u = i ∧ C.innerLabel u = j <;>
      simp [enter,hu,key]
  have leaf (p : Fin 3 × Fin m) :
      (if Sum.inl p ∈ Q then 1 else 0) =
        if p.1 = i then (if p.2 ∈ S ∧ E p.2 i = j then 1 else 0) else 0 := by
    have enter : Sum.inl p ∈ Q ↔ Sum.inl p ∈ V ∧ (p.1 = i ∧ E p.2 p.1 = j) := Finset.mem_filter
    by_cases hx : p.1 = i
    · simp [enter,hx,hf.1 p.1 p.2]
    · simp [enter,hx]
  have fromLeaves :
      (∑ p : Fin 3 × Fin m, if Sum.inl p ∈ Q then 1 else 0) =
        (S.filter (fun r => E r i = j)).card := by
    simp only [leaf, Fintype.sum_prod_type]
    have each (c : Fin 3) :
        (∑ r : Fin m, if c = i then (if r ∈ S ∧ E r i = j then 1 else 0) else 0) =
          if c = i then (S.filter (fun r => E r i = j)).card else 0 := by
      by_cases e : c = i
      · simp only [e,ite_true]
        have fs : ((Finset.univ : Finset (Fin m)).filter (fun r => r ∈ S ∧ E r i = j)) =
            S.filter (fun r => E r i = j) := by ext r; simp
        simp only [Finset.sum_boole,fs,Nat.cast_id]
      · simp [e]
    simp only [each,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change Q.card = _
  calc
    _ = ∑ t : Row m k, if t ∈ Q then 1 else 0 := by simp
    _ = _ := by rw [Fintype.sum_sum_type,fromLeaves]; simp only [row]

theorem flipsOld {x : Mask n} {S : Finset (Fin m)} {V : Finset (Row m k)}
    (hf : Flips C x S V) : Old E x S := by
  intro i j
  have after := flow_by_parent C V i j
  have before := flow_by_row C hf i j
  simp only [hf.2.2 i j, fun u => hf.2.1 u] at after
  omega

theorem flipsUnique {x y : Mask n} {S : Finset (Fin m)} {V W : Finset (Row m k)}
    (hV : Flips C x S V) (hW : Flips C y S W) : V = W := by
  let upper := (Finset.univ : Finset (Row m k)).sup C.depth
  have leTop (t : Row m k) : C.depth t ≤ upper := Finset.le_sup (Finset.mem_univ t)
  have agree (d : ℕ) : ∀ t : Row m k, upper-C.depth t = d → (t ∈ V ↔ t ∈ W) := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      rintro (w | u) hd
      · exact (hV.1 w.1 w.2).trans (hW.1 w.1 w.2).symm
      · have eq : childRows C V u = childRows C W u := by
          ext t
          simp only [childRows, Finset.mem_filter]
          by_cases par : C.parent t = .inr u
          · simp only [par,and_true]
            have deep := C.childDepth t u par
            exact ih _ (by have top := leTop t; omega) t rfl
          · simp [par]
        have one := hV.2.1 u
        rw [eq,hW.2.1 u] at one
        by_cases v : Sum.inr u ∈ V <;> by_cases w : Sum.inr u ∈ W <;> simp_all
  exact Finset.ext fun t => agree _ t rfl

theorem flipsCanonical {x : Mask n} {S : Finset (Fin m)} {V : Finset (Row m k)}
    (hf : Flips C x S V) : V = flipSet C S :=
  flipsUnique C hf (oldFlips C (flipsOld C hf))

def symSize {α : Type*} [DecidableEq α] (S Z : Finset α) : ℕ :=
  (S \ Z).card + (Z \ S).card

private theorem flipSize (S : Finset (Fin m)) :
    (flipSet C S).card ≤ 3*(h+1)*S.card := by
  unfold flipSet
  apply Finset.card_biUnion_le.trans
  calc
    (∑ p ∈ (Finset.univ : Finset (Fin 3)) ×ˢ S, (leafPath C p.1 p.2).card) ≤
        ∑ _p ∈ (Finset.univ : Finset (Fin 3)) ×ˢ S, (h+1) := by
      apply Finset.sum_le_sum
      intro p _
      rw [(leafPathInfo C p.1 p.2).size]
      exact Nat.succ_le_succ (C.leafDepth p.1 p.2)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_product,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
      ring

private theorem flipDiff (S Z : Finset (Fin m)) :
    flipSet C S \ flipSet C Z ⊆ flipSet C (S \ Z) := by
  intro t h
  obtain ⟨hs,hz⟩ := Finset.mem_sdiff.1 h
  obtain ⟨i,r,hr,htr⟩ := (memFlip C).1 hs
  have rZ : r ∉ Z := fun hm => hz ((memFlip C).2 ⟨i,r,hm,htr⟩)
  exact (memFlip C).2 ⟨i,r,Finset.mem_sdiff.2 ⟨hr,rZ⟩,htr⟩

theorem flipDistance (S Z : Finset (Fin m)) :
    symSize (flipSet C S) (flipSet C Z) ≤ 3*(h+1)*symSize S Z := by
  unfold symSize
  rw [Nat.mul_add]
  exact Nat.add_le_add
    ((Finset.card_le_card (flipDiff C S Z)).trans (flipSize C (S \ Z)))
    ((Finset.card_le_card (flipDiff C Z S)).trans (flipSize C (Z \ S)))

end PEqualNP.Outside.L_meta_61146



namespace PEqualNP.Outside.L_meta_61146

variable {n m h k : ℕ} {E : Fin m → Fin 3 → Fin n}

def rowTag (V : Finset (Row m k)) : Row m k ↪ Tag m k :=
  ⟨fun t => .inl (t, decide (t ∈ V)), fun _ _ eq => congrArg Prod.fst (Sum.inl.inj eq)⟩

def diagTag (m k : ℕ) : Fin m ↪ Tag m k := ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩

def tagLift (S : Finset (Fin m)) (V : Finset (Row m k)) : Finset (Tag m k) :=
  Finset.univ.map (rowTag V) ∪ S.map (diagTag m k)

private theorem row_diag_disjoint (A : Finset (Row m k)) (Z : Finset (Fin m)) (V : Finset (Row m k)) :
    Disjoint (A.map (rowTag V)) (Z.map (diagTag m k)) := by
  apply Finset.disjoint_left.2
  intro tag hr hz
  obtain ⟨r,_,er⟩ := Finset.mem_map.1 hr
  obtain ⟨z,_,ez⟩ := Finset.mem_map.1 hz
  exact Sum.inl_ne_inr (er.trans ez.symm)

private theorem memRowTags (A V : Finset (Row m k)) (t : Row m k) (c : Bool) :
    Sum.inl (t,c) ∈ A.map (rowTag V) ↔ t ∈ A ∧ c = decide (t ∈ V) := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := Finset.mem_map.1 h
    have eq : (y,decide (y ∈ V)) = (t,c) := Sum.inl.inj he
    have e : y = t := congrArg Prod.fst eq
    subst y
    exact ⟨hy,(congrArg Prod.snd eq).symm⟩
  · rintro ⟨ht,rfl⟩
    exact Finset.mem_map.2 ⟨t,ht,rfl⟩

@[simp] theorem mem_tag_row (S : Finset (Fin m)) (V : Finset (Row m k))
    (t : Row m k) (c : Bool) :
    Sum.inl (t,c) ∈ tagLift S V ↔ c = decide (t ∈ V) := by
  rw [tagLift,Finset.mem_union,memRowTags]
  simp only [Finset.mem_univ,true_and]
  have e : Sum.inl (t,c) ∉ S.map (diagTag m k) := by
    intro hx
    obtain ⟨r,_,er⟩ := Finset.mem_map.1 hx
    exact Sum.inl_ne_inr er.symm
  simp [e]

@[simp] theorem mem_tag_diag (S : Finset (Fin m)) (V : Finset (Row m k)) (r : Fin m) :
    Sum.inr r ∈ tagLift S V ↔ r ∈ S := by
  have e : Sum.inr r ∉ (Finset.univ : Finset (Row m k)).map (rowTag V) := by
    intro hx
    obtain ⟨t,_,er⟩ := Finset.mem_map.1 hx
    exact Sum.inl_ne_inr er
  rw [tagLift,Finset.mem_union]
  simp only [e,false_or]
  constructor
  · intro hx
    obtain ⟨s,hs,eq⟩ := Finset.mem_map.1 hx
    exact (Sum.inr.inj eq : s = r) ▸ hs
  · intro hr
    exact Finset.mem_map.2 ⟨r,hr,rfl⟩

theorem tagLift_card (S : Finset (Fin m)) (V : Finset (Row m k)) :
    (tagLift S V).card = 3*m+k+S.card := by
  rw [tagLift,Finset.card_union_of_disjoint (row_diag_disjoint _ _ _),
    Finset.card_map,Finset.card_map,Finset.card_univ,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]

theorem tagCard (m k : ℕ) :
    (Finset.univ : Finset (Tag m k)).card = 2*(3*m+k)+m := by
  simp only [Finset.card_univ,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

theorem tagSplit (A : Finset (Tag m k))
    (hr : ∀ t : Row m k, ∃! c : Bool, Sum.inl (t,c) ∈ A) :
    ∃ S V, A = tagLift S V := by
  let S : Finset (Fin m) := Finset.univ.filter (fun r => Sum.inr r ∈ A)
  let V : Finset (Row m k) := Finset.univ.filter (fun t => Sum.inl (t,true) ∈ A)
  refine ⟨S,V,?_⟩
  ext a
  rcases a with ⟨t,c⟩ | r
  · rw [mem_tag_row]
    obtain ⟨q,hq,unique⟩ := hr t
    have true_case : t ∈ V ↔ Sum.inl (t,true) ∈ A := by simp [V]
    have flag : decide (t ∈ V) = q := by
      cases q
      · have absent : t ∉ V := fun ht => by simpa using (unique true (true_case.1 ht))
        simp [absent]
      · simp [true_case.2 hq]
    rw [flag]
    exact ⟨unique c, fun e => e.symm ▸ hq⟩
  · rw [mem_tag_diag]
    simp [S]

theorem tagPreimage (emb : Tag m k ↪ Triple) {W : Finset Triple}
    (hw : W ⊆ Finset.univ.map emb) : ∃ A : Finset (Tag m k), W = A.map emb := by
  refine ⟨Finset.univ.filter (fun t => emb t ∈ W),?_⟩
  ext t
  constructor
  · intro h
    obtain ⟨tag,_,rfl⟩ := Finset.mem_map.1 (hw h)
    exact Finset.mem_map.2 ⟨tag,Finset.mem_filter.2 ⟨Finset.mem_univ _,h⟩,rfl⟩
  · intro h
    obtain ⟨tag,hm,rfl⟩ := Finset.mem_map.1 h
    exact (Finset.mem_filter.1 hm).2

private def changedRows (V W : Finset (Row m k)) : Finset (Row m k) := (V \ W) ∪ (W \ V)

private theorem changedRowsCard (V W : Finset (Row m k)) :
    (changedRows V W).card = symSize V W := by
  have e : Disjoint (V \ W) (W \ V) := Finset.disjoint_left.2 fun _ hx hy =>
    (Finset.mem_sdiff.1 hx).2 (Finset.mem_sdiff.1 hy).1
  rw [changedRows,symSize,Finset.card_union_of_disjoint e]

private theorem tagDiff (S Z : Finset (Fin m)) (V W : Finset (Row m k)) :
    tagLift S V \ tagLift Z W =
      (changedRows V W).map (rowTag V) ∪ (S \ Z).map (diagTag m k) := by
  ext a
  rcases a with ⟨t,c⟩ | r
  · have dia : Sum.inl (t,c) ∉ (S \ Z).map (diagTag m k) := by
      intro hx
      obtain ⟨r,_,er⟩ := Finset.mem_map.1 hx
      exact Sum.inl_ne_inr er.symm
    simp only [Finset.mem_sdiff,mem_tag_row,Finset.mem_union,memRowTags,dia,or_false,changedRows]
    by_cases hV : t ∈ V <;> by_cases hW : t ∈ W <;> cases c <;> simp [hV,hW]
  · have rw : Sum.inr r ∉ (changedRows V W).map (rowTag V) := by
      intro hx
      obtain ⟨t,_,er⟩ := Finset.mem_map.1 hx
      exact Sum.inl_ne_inr er
    simp only [Finset.mem_sdiff,mem_tag_diag,Finset.mem_union,rw,false_or]
    rw [Finset.mem_map]
    constructor
    · intro h
      exact ⟨r,Finset.mem_sdiff.2 h,rfl⟩
    · rintro ⟨s,hs,e⟩
      have eq : s = r := Sum.inr.inj e
      exact eq ▸ Finset.mem_sdiff.1 hs

private theorem tagDiffCard (S Z : Finset (Fin m)) (V W : Finset (Row m k)) :
    (tagLift S V \ tagLift Z W).card = symSize V W + (S \ Z).card := by
  rw [tagDiff,Finset.card_union_of_disjoint (row_diag_disjoint _ _ _),
    Finset.card_map,Finset.card_map,changedRowsCard]

theorem tagDistance (S Z : Finset (Fin m)) (V W : Finset (Row m k)) :
    symSize (tagLift S V) (tagLift Z W) = symSize S Z + 2*symSize V W := by
  unfold symSize
  rw [tagDiffCard,tagDiffCard]
  unfold symSize
  omega

theorem mapDistance {α β : Type*} [DecidableEq α] [DecidableEq β] (emb : α ↪ β)
    (D F : Finset α) : symSize (D.map emb) (F.map emb) = symSize D F := by
  unfold symSize
  rw [← Finset.map_sdiff,← Finset.map_sdiff,Finset.card_map,Finset.card_map]

noncomputable def liftVia (C : Routing n m h k E) (emb : Tag m k ↪ Triple) (S : Finset (Fin m)) :=
  (tagLift S (flipSet C S)).map emb

theorem liftDiag (C : Routing n m h k E) (emb : Tag m k ↪ Triple) (S : Finset (Fin m)) (r : Fin m) :
    emb (Sum.inr r) ∈ liftVia C emb S ↔ r ∈ S := by
  simp [liftVia]

theorem liftDistance (C : Routing n m h k E) (emb : Tag m k ↪ Triple) (S Z : Finset (Fin m)) :
    symSize S Z ≤ symSize (liftVia C emb S) (liftVia C emb Z) ∧
    symSize (liftVia C emb S) (liftVia C emb Z) ≤ (1+6*(h+1))*symSize S Z := by
  unfold liftVia
  rw [mapDistance,tagDistance]
  refine ⟨Nat.le_add_right _ _,?_⟩
  calc
    _ ≤ symSize S Z + 2*(3*(h+1)*symSize S Z) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left 2 (flipDistance C S Z)) _
    _ = _ := by ring

end PEqualNP.Outside.L_meta_61146



namespace PEqualNP.Outside.L_meta_61146

variable {n m h k : ℕ} {E : Fin m → Fin 3 → Fin n}

inductive NewSite (m k : ℕ) where
  | lock (t : Row m k)
  | occurrence (i : Fin 3) (r : Fin m)
  | inner (u : Fin k)

def oldPattern (C : Routing n m h k E) (i : Fin 3) (j : Fin n) (z : Tag m k) : Prop :=
  ∃ t, (C.bank t = i ∧ C.parent t = .inl j) ∧ z = .inl (t,true)

def newPattern (C : Routing n m h k E) : NewSite m k → Tag m k → Prop
  | .lock t, z => ∃ c : Bool, z = .inl (t,c)
  | .occurrence i r, z => z = .inl (.inl (i,r),false) ∨ z = .inr r
  | .inner u, z => z = .inl (.inr u,false) ∨ ∃ t, C.parent t = .inr u ∧ z = .inl (t,true)

structure SlotModel (C : Routing n m h k E) (emb : Tag m k ↪ Triple) : Prop where
  oldSite : ∀ i (j : Fin n) z, emb z i = j.val ↔ oldPattern C i j z
  lockSite : ∀ t : Row m k, ∃ (i : Fin 3) (j : ℕ), n ≤ j ∧ j < n+(3*m+k) ∧
    ∀ z, emb z i = j ↔ newPattern C (.lock t) z
  occurrenceSite : ∀ i r z, emb z i = n+r.val ↔ newPattern C (.occurrence i r) z
  innerSite : ∀ u z, emb z (C.innerBank u) = n+3*m+u.val ↔ newPattern C (.inner u) z
  complete : ∀ (i : Fin 3) (j : ℕ), n ≤ j → j < n+(3*m+k) →
    ∃ kind : NewSite m k, ∀ z, emb z i = j ↔ newPattern C kind z
  bounded : ∀ z i, emb z i < n+(3*m+k)

def Active (q : ℕ) (x : Mask n) (i : Fin 3) (j : ℕ) : Prop :=
  (∃ a ∈ x i, a.val = j) ∨ (n ≤ j ∧ j < n+q)

instance (q : ℕ) (x : Mask n) (i : Fin 3) (j : ℕ) :
    Decidable (Active q x i j) := by unfold Active; infer_instance

def NewValid (q : ℕ) (x : Mask n) (W : Finset Triple) : Prop :=
  ∀ i j, (W.filter (fun t => t i = j)).card = if Active q x i j then 1 else 0

private noncomputable def hits {α : Type*} (A : Finset α) (p : α → Prop) :=
  by classical exact A.filter (fun a => p a)

private theorem memHits {α : Type*} {A : Finset α} {p : α → Prop} {a : α} :
    a ∈ hits A p ↔ a ∈ A ∧ p a := by
  classical
  exact Finset.mem_filter

private theorem hits_congr {α : Type*} (A : Finset α) {p q : α → Prop}
    (e : ∀ t, p t ↔ q t) : hits A p = hits A q := by
  ext t
  simp only [memHits,e t]

private theorem hits_single {α : Type*} [DecidableEq α] (A : Finset α) (x : α) :
    (hits A (· = x)).card = if x ∈ A then 1 else 0 := by
  by_cases hx : x ∈ A
  · have hs : hits A (· = x) = {x} := by
      ext t
      simp only [memHits,Finset.mem_singleton]
      exact ⟨And.right,fun e => ⟨e.symm ▸ hx,e⟩⟩
    simp [hs,hx]
  · have hs : hits A (· = x) = ∅ := by
      ext t
      simp only [memHits,Finset.notMem_empty,iff_false]
      exact fun ⟨ht,e⟩ => hx (e ▸ ht)
    simp [hs,hx]

private theorem hits_disj {α : Type*} [DecidableEq α] (A : Finset α) {p q : α → Prop}
    (exclusive : ∀ t, p t → q t → False) :
    (hits A (fun t => p t ∨ q t)).card = (hits A p).card + (hits A q).card := by
  have e : hits A (fun t => p t ∨ q t) = hits A p ∪ hits A q := by
    ext t
    simp only [memHits,Finset.mem_union]
    tauto
  rw [e,Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.2 fun t h1 h2 => exclusive t ((memHits.1 h1).2) ((memHits.1 h2).2)

private theorem degree_through_tags (emb : Tag m k ↪ Triple) (A : Finset (Tag m k))
    (i : Fin 3) (j : ℕ) :
    ((A.map emb).filter (fun t => t i = j)).card =
      (hits A (fun z => emb z i = j)).card := by
  rw [Finset.filter_map,Finset.card_map]
  apply congrArg Finset.card
  ext t
  simp only [Finset.mem_filter,memHits,Function.comp_apply]

private def upward (m k : ℕ) : Row m k ↪ Tag m k :=
  ⟨fun t => .inl (t,true), fun _ _ h => congrArg Prod.fst (Sum.inl.inj h)⟩

private theorem hits_upward (S : Finset (Fin m)) (V : Finset (Row m k)) (p : Row m k → Prop) :
    (hits (tagLift S V) (fun z => ∃ t, p t ∧ z = .inl (t,true))).card = (hits V p).card := by
  have e : hits (tagLift S V) (fun z => ∃ t, p t ∧ z = .inl (t,true)) =
      (hits V p).map (upward m k) := by
    ext z
    simp only [memHits,Finset.mem_map]
    constructor
    · rintro ⟨hm,t,hp,rfl⟩
      refine ⟨t,⟨?_,hp⟩,rfl⟩
      simpa only [mem_tag_row,true_eq_decide_iff] using hm
    · rintro ⟨t,⟨ht,hp⟩,rfl⟩
      refine ⟨?_,t,hp,rfl⟩
      change Sum.inl (t,true) ∈ tagLift S V
      simpa only [mem_tag_row,true_eq_decide_iff] using ht
  rw [e,Finset.card_map]

private theorem hits_old (C : Routing n m h k E) (S : Finset (Fin m)) (V : Finset (Row m k))
    (i : Fin 3) (j : Fin n) :
    (hits (tagLift S V) (oldPattern C i j)).card = (rootRows C V i j).card := by
  change (hits (tagLift S V) (fun z => ∃ t, (C.bank t = i ∧ C.parent t = .inl j) ∧
    z = .inl (t,true))).card = _
  rw [hits_upward]
  exact congrArg Finset.card (by ext t; simp only [memHits,rootRows,Finset.mem_filter])

private theorem hits_occurrence (C : Routing n m h k E) (S : Finset (Fin m)) (V : Finset (Row m k))
    (i : Fin 3) (r : Fin m) :
    (hits (tagLift S V) (newPattern C (.occurrence i r))).card =
      (if Sum.inl (i,r) ∈ V then 0 else 1) + (if r ∈ S then 1 else 0) := by
  change (hits (tagLift S V) (fun z : Tag m k => z = .inl (.inl (i,r),false) ∨ z = .inr r)).card = _
  rw [hits_disj _ (fun z h₁ h₂ => Sum.inl_ne_inr (h₁.symm.trans h₂)),
    hits_single,hits_single]
  simp only [mem_tag_row,mem_tag_diag]
  by_cases hv : Sum.inl (i,r) ∈ V <;> simp [hv]

private theorem hits_inner (C : Routing n m h k E) (S : Finset (Fin m)) (V : Finset (Row m k))
    (u : Fin k) :
    (hits (tagLift S V) (newPattern C (.inner u))).card =
      (if Sum.inr u ∈ V then 0 else 1) + (childRows C V u).card := by
  have exclusive (z : Tag m k) (h₁ : z = .inl (.inr u,false))
      (h₂ : ∃ t, C.parent t = .inr u ∧ z = .inl (t,true)) : False := by
    obtain ⟨t,_,hz⟩ := h₂
    have e : ((Sum.inr u : Row m k),false) = (t,true) := Sum.inl.inj (h₁.symm.trans hz)
    exact Bool.false_ne_true (congrArg Prod.snd e)
  change (hits (tagLift S V) (fun z : Tag m k => z = .inl (.inr u,false) ∨
    ∃ t, C.parent t = .inr u ∧ z = .inl (t,true))).card = _
  rw [hits_disj _ exclusive,hits_single,hits_upward]
  simp only [mem_tag_row]
  have cs : hits V (fun t => C.parent t = .inr u) = childRows C V u := by
    ext t; simp only [memHits,childRows,Finset.mem_filter]
  rw [cs]
  by_cases hv : Sum.inr u ∈ V <;> simp [hv]

private theorem lock_unique (C : Routing n m h k E) (A : Finset (Tag m k)) (t : Row m k)
    (h : (hits A (newPattern C (.lock t))).card = 1) :
    ∃! c : Bool, Sum.inl (t,c) ∈ A := by
  obtain ⟨z,ez⟩ := Finset.card_eq_one.1 h
  have mem : z ∈ hits A (newPattern C (.lock t)) := by simp [ez]
  obtain ⟨hz,⟨flag,rfl⟩⟩ := memHits.1 mem
  refine ⟨flag,hz,?_⟩
  intro c hc
  have stay : Sum.inl (t,c) ∈ hits A (newPattern C (.lock t)) := memHits.2 ⟨hc,⟨c,rfl⟩⟩
  rw [ez] at stay
  exact congrArg Prod.snd (Sum.inl.inj (Finset.mem_singleton.1 stay))

private theorem lock_count (C : Routing n m h k E) (S : Finset (Fin m)) (V : Finset (Row m k))
    (t : Row m k) : (hits (tagLift S V) (newPattern C (.lock t))).card = 1 := by
  apply Finset.card_eq_one.2
  refine ⟨Sum.inl (t,decide (t ∈ V)),?_⟩
  ext z
  simp only [memHits,Finset.mem_singleton]
  constructor
  · rintro ⟨hm,c,rfl⟩
    exact congrArg (fun flag => Sum.inl (t,flag)) ((mem_tag_row S V t c).1 hm)
  · rintro rfl
    exact ⟨(mem_tag_row S V t _).2 rfl,⟨_,rfl⟩⟩

private theorem active_internal (x : Mask n) (i : Fin 3) {j : ℕ}
    (hj₁ : n ≤ j) (hj₂ : j < n+(3*m+k)) : Active (3*m+k) x i j :=
  Or.inr ⟨hj₁,hj₂⟩

private theorem active_old (x : Mask n) (i : Fin 3) (j : Fin n) :
    Active (3*m+k) x i j.val ↔ j ∈ x i := by
  have low : ¬ n ≤ j.val := Nat.not_le_of_gt j.isLt
  simp only [Active,low,false_and,or_false]
  constructor
  · rintro ⟨r,hr,eq⟩
    exact (Fin.ext eq : r = j) ▸ hr
  · intro hj
    exact ⟨j,hj,rfl⟩

private theorem active_out (x : Mask n) (i : Fin 3) {j : ℕ} (hj : n+(3*m+k) ≤ j) :
    ¬ Active (3*m+k) x i j := by
  intro e
  rcases e with ⟨r,_,eq⟩ | ⟨_,upper⟩
  · have low := r.isLt
    omega
  · omega

private theorem mapped_degree_occ (C : Routing n m h k E) (emb : Tag m k ↪ Triple)
    (M : SlotModel C emb) (S : Finset (Fin m)) (V : Finset (Row m k)) (i : Fin 3) (r : Fin m) :
    (((tagLift S V).map emb).filter (fun t => t i = n+r.val)).card =
      (if Sum.inl (i,r) ∈ V then 0 else 1) + (if r ∈ S then 1 else 0) := by
  rw [degree_through_tags,hits_congr _ (M.occurrenceSite i r),hits_occurrence]

theorem fromValidTags (C : Routing n m h k E) (emb : Tag m k ↪ Triple)
    (M : SlotModel C emb) (x : Mask n) (A : Finset (Tag m k))
    (H : NewValid (3*m+k) x (A.map emb)) :
    ∃ S V, A = tagLift S V ∧ Flips C x S V := by
  have legal (t : Row m k) : ∃! c : Bool, Sum.inl (t,c) ∈ A := by
    obtain ⟨i,j,hlo,hhi,sound⟩ := M.lockSite t
    have h := H i j
    rw [ite_eq_left (active_internal x i hlo hhi),degree_through_tags,hits_congr _ sound] at h
    exact lock_unique C A t h
  obtain ⟨S,V,rfl⟩ := tagSplit A legal
  refine ⟨S,V,rfl,?_⟩
  refine ⟨?_,?_,?_⟩
  · intro i r
    have h := H i (n+r.val)
    have hr := r.isLt
    rw [ite_eq_left (active_internal x i (by omega) (by omega)),
      mapped_degree_occ C emb M] at h
    by_cases a : Sum.inl (i,r) ∈ V <;> by_cases s : r ∈ S <;> simp_all
  · intro u
    have h := H (C.innerBank u) (n+3*m+u.val)
    have hu := u.isLt
    rw [ite_eq_left (active_internal x _ (by omega) (by omega)),degree_through_tags,
      hits_congr _ (M.innerSite u),hits_inner] at h
    by_cases a : Sum.inr u ∈ V <;> simp_all
  · intro i j
    have h := H i j.val
    simp only [active_old x i j] at h
    rw [degree_through_tags,hits_congr _ (M.oldSite i j),hits_old] at h
    exact h

theorem toValidTags (C : Routing n m h k E) (emb : Tag m k ↪ Triple)
    (M : SlotModel C emb) (x : Mask n) (S : Finset (Fin m)) (V : Finset (Row m k))
    (H : Flips C x S V) : NewValid (3*m+k) x ((tagLift S V).map emb) := by
  intro i j
  rw [degree_through_tags]
  by_cases first : j < n
  · let p : Fin n := ⟨j,first⟩
    change (hits (tagLift S V) (fun z => emb z i = p.val)).card =
      if Active (3*m+k) x i p.val then 1 else 0
    rw [hits_congr _ (M.oldSite i p),hits_old]
    simpa only [active_old x i p] using H.2.2 i p
  · by_cases second : j < n+(3*m+k)
    · have lower : n ≤ j := by omega
      obtain ⟨site,relation⟩ := M.complete i j lower second
      rw [ite_eq_left (active_internal x i lower second),hits_congr _ relation]
      rcases site with ⟨t⟩ | ⟨i',r⟩ | ⟨u⟩
      · exact lock_count C S V t
      · rw [hits_occurrence]
        have facts := H.1 i' r
        by_cases a : Sum.inl (i',r) ∈ V <;> by_cases b : r ∈ S <;> simp_all
      · rw [hits_inner,H.2.1 u]
        by_cases a : Sum.inr u ∈ V <;> simp [a]
    · rw [ite_eq_right (active_out x i (by omega))]
      have empty : hits (tagLift S V) (fun z => emb z i = j) = ∅ := by
        ext t
        simp only [memHits,Finset.notMem_empty,iff_false]
        rintro ⟨_,he⟩
        have high := M.bounded t i
        omega
      rw [empty,Finset.card_empty]

private theorem hits_upward_pool (p : Row m k → Prop) :
    (hits (Finset.univ : Finset (Tag m k)) (fun z => ∃ t, p t ∧ z = .inl (t,true))).card =
      (hits (Finset.univ : Finset (Row m k)) p).card := by
  have e : hits (Finset.univ : Finset (Tag m k)) (fun z => ∃ t, p t ∧ z = .inl (t,true)) =
      (hits (Finset.univ : Finset (Row m k)) p).map (upward m k) := by
    ext z
    simp only [memHits,Finset.mem_map,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,ht,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,ht,rfl⟩
  rw [e,Finset.card_map]

private theorem hits_new_pool (C : Routing n m h k E) (site : NewSite m k) :
    (hits (Finset.univ : Finset (Tag m k)) (newPattern C site)).card ≤ 3 := by
  cases site with
  | lock t =>
    let line : Bool ↪ Tag m k :=
      ⟨fun c => .inl (t,c),fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)⟩
    have e : hits (Finset.univ : Finset (Tag m k)) (newPattern C (.lock t)) =
        Finset.univ.map line := by
      ext z
      simp only [memHits,Finset.mem_univ,true_and,Finset.mem_map,newPattern]
      exact ⟨fun ⟨c,h⟩ => ⟨c,h.symm⟩,fun ⟨c,h⟩ => ⟨c,h.symm⟩⟩
    rw [e,Finset.card_map,Finset.card_univ,Fintype.card_bool]
    decide
  | occurrence i r =>
    change (hits (Finset.univ : Finset (Tag m k)) (fun z => z = .inl (.inl (i,r),false) ∨
      z = .inr r)).card ≤ 3
    rw [hits_disj _ (fun z h₁ h₂ => Sum.inl_ne_inr (h₁.symm.trans h₂)),
      hits_single,hits_single]
    simp
  | inner u =>
    have exclusive (z : Tag m k) (h₁ : z = .inl (.inr u,false))
        (h₂ : ∃ t, C.parent t = .inr u ∧ z = .inl (t,true)) : False := by
      obtain ⟨t,_,hz⟩ := h₂
      exact Bool.false_ne_true (congrArg Prod.snd (Sum.inl.inj (h₁.symm.trans hz)))
    change (hits (Finset.univ : Finset (Tag m k)) (fun z => z = .inl (.inr u,false) ∨
      ∃ t, C.parent t = .inr u ∧ z = .inl (t,true))).card ≤ 3
    rw [hits_disj _ exclusive,hits_single,hits_upward_pool]
    have e : hits (Finset.univ : Finset (Row m k)) (fun t => C.parent t = .inr u) =
        childRows C Finset.univ u := by
      ext t; simp only [memHits,childRows,Finset.mem_filter]
    rw [e]
    have cap : (childRows C Finset.univ u).card ≤ 2 := C.childCard u
    simp only [Finset.mem_univ,ite_true]
    omega

private theorem modelSparse (C : Routing n m h k E) (emb : Tag m k ↪ Triple)
    (M : SlotModel C emb) :
    ∀ i j, (((Finset.univ : Finset (Tag m k)).map emb).filter (fun t => t i = j)).card ≤
      if j < n then 1 else 3 := by
  intro i j
  rw [degree_through_tags]
  by_cases low : j < n
  · rw [ite_eq_left low]
    let old : Fin n := ⟨j,low⟩
    change (hits (Finset.univ : Finset (Tag m k)) (fun z => emb z i = old.val)).card ≤ 1
    rw [hits_congr _ (M.oldSite i old)]
    change (hits (Finset.univ : Finset (Tag m k)) (fun z =>
      ∃ t, (C.bank t = i ∧ C.parent t = .inl old) ∧ z = .inl (t,true))).card ≤ 1
    rw [hits_upward_pool]
    have e : hits (Finset.univ : Finset (Row m k)) (fun t => C.bank t = i ∧ C.parent t = .inl old) =
        rootRows C Finset.univ i old := by
      ext t; simp only [memHits,rootRows,Finset.mem_filter]
    rw [e]
    exact C.rootCard i old
  · rw [ite_eq_right low]
    by_cases high : j < n+(3*m+k)
    · obtain ⟨site,rel⟩ := M.complete i j (by omega) high
      rw [hits_congr _ rel]
      exact hits_new_pool C site
    · have e : hits (Finset.univ : Finset (Tag m k)) (fun z => emb z i = j) = ∅ := by
        ext t
        simp only [memHits,Finset.notMem_empty,iff_false]
        rintro ⟨_,eq⟩
        have cap := M.bounded t i
        omega
      rw [e,Finset.card_empty]
      decide

def diagOf (n : ℕ) (r : Fin m) : Triple := fun _ => n+r.val

theorem solutionOfModel (C : Routing n m h k E) (hk : k ≤ 3*m) (emb : Tag m k ↪ Triple)
    (M : SlotModel C emb) (dia : ∀ r, emb (.inr r) = diagOf n r) :
    ∃ (q : ℕ) (B : Finset Triple) (lift : Finset (Fin m) → Finset Triple),
      q ≤ 6*m ∧ B.card = 2*q+m ∧ (∀ t ∈ B, ∀ i, t i < n+q) ∧
      (∀ i j, (B.filter (fun t => t i = j)).card ≤ if j < n then 1 else 3) ∧
      (∀ r : Fin m, diagOf n r ∈ B) ∧
      (∀ x S, Old E x S → lift S ⊆ B ∧ NewValid q x (lift S) ∧ (lift S).card = q+S.card ∧
        ∀ r, diagOf n r ∈ lift S ↔ r ∈ S) ∧
      (∀ x W, W ⊆ B → NewValid q x W → ∃! S, Old E x S ∧ lift S = W) ∧
      ∀ (_x _y : Mask n) S Z, Old E _x S → Old E _y Z →
        symSize S Z ≤ symSize (lift S) (lift Z) ∧
        symSize (lift S) (lift Z) ≤ (1+6*(h+1))*symSize S Z := by
  let B := (Finset.univ : Finset (Tag m k)).map emb
  let lift := liftVia C emb
  refine ⟨3*m+k,B,lift,by omega,?_,?_,modelSparse C emb M,?_,?_,?_,?_⟩
  · rw [show B = Finset.univ.map emb from rfl,Finset.card_map,tagCard]
  · intro t ht i
    obtain ⟨tag,_,rfl⟩ := Finset.mem_map.1 ht
    exact M.bounded tag i
  · intro r
    exact Finset.mem_map.2 ⟨.inr r,Finset.mem_univ _,dia r⟩
  · intro x S ho
    refine ⟨Finset.map_subset_map.2 (Finset.subset_univ _),toValidTags C emb M x S _
      (oldFlips C ho),?_,?_⟩
    · simp only [lift,liftVia,Finset.card_map,tagLift_card]
    · intro r
      rw [← dia r]
      exact liftDiag C emb S r
  · intro x W sub correct
    obtain ⟨A,he⟩ := tagPreimage emb sub
    obtain ⟨S,V,eq,hf⟩ := fromValidTags C emb M x A (he ▸ correct)
    have old := flipsOld C hf
    have flips := flipsCanonical C hf
    have resulting : lift S = W := by
      change ((tagLift S (flipSet C S)).map emb) = W
      rw [he,eq,flips]
    refine ⟨S,⟨old,resulting⟩,fun T hT => ?_⟩
    apply Finset.ext
    intro r
    rw [← liftDiag C emb T r,← liftDiag C emb S r]
    change emb (.inr r) ∈ lift T ↔ emb (.inr r) ∈ lift S
    rw [hT.2,resulting]
  · intro x y S Z _ _
    exact liftDistance C emb S Z

end PEqualNP.Outside.L_meta_61146



namespace PEqualNP.Outside.L_meta_61146

variable {n m h k : ℕ} {E : Fin m → Fin 3 → Fin n}

def leafSlot (own bank : Fin 3) : Fin 3 := bank-own

@[simp] theorem leafSlot_own (i : Fin 3) : leafSlot i i = 0 := by simp [leafSlot]

@[simp] theorem leafSlot_next (i : Fin 3) : leafSlot i (i+1) = 1 := by simp [leafSlot]

@[simp] theorem leafSlot_last (i : Fin 3) : leafSlot i (i+2) = 2 := by simp [leafSlot]

@[simp] theorem leafSlot_inverse (a v : Fin 3) : leafSlot (a-v) a = v := by simp [leafSlot]

@[simp] theorem leafSlot_eq_zero {i a : Fin 3} : leafSlot i a = 0 ↔ a=i := by
  revert i a
  decide

theorem leafSlot_injective (a : Fin 3) : Function.Injective (fun i => leafSlot i a) := by
  intro i j eq
  simpa [leafSlot] using congrArg (fun z : Fin 3 => a-z) eq

def leafCode (n : ℕ) (i : Fin 3) (r : Fin m) (a : Fin 3) : ℕ :=
  n + (leafSlot i a).val*m + r.val

@[simp] theorem leafCode_own (n : ℕ) (i : Fin 3) (r : Fin m) :
    leafCode n i r i = n+r.val := by simp [leafCode]

@[simp] theorem leafCode_next (n : ℕ) (i : Fin 3) (r : Fin m) :
    leafCode n i r (i+1) = n+m+r.val := by simp [leafCode]

@[simp] theorem leafCode_last (n : ℕ) (i : Fin 3) (r : Fin m) :
    leafCode n i r (i+2) = n+2*m+r.val := by simp [leafCode]

@[simp] theorem leafCode_at_slot (n : ℕ) (a v : Fin 3) (r : Fin m) :
    leafCode n (a-v) r a = n+v.val*m+r.val := by simp [leafCode]

theorem leafCode_ranges (n : ℕ) (i : Fin 3) (r : Fin m) (a : Fin 3) :
    n ≤ leafCode n i r a ∧ leafCode n i r a < n+3*m := by
  have b : (leafSlot i a).val ≤ 2 := by have := (leafSlot i a).isLt; omega
  have mul := Nat.mul_le_mul_right m b
  have rm := r.isLt
  unfold leafCode
  omega

theorem leafCode_off_lower (n : ℕ) {i a : Fin 3} (r : Fin m) (ha : a≠i) :
    n+m ≤ leafCode n i r a := by
  have hpos : 1 ≤ (leafSlot i a).val := by
    by_contra he
    have hz : (leafSlot i a).val = 0 := by omega
    exact ha (leafSlot_eq_zero.mp (Fin.ext hz))
  have mul := Nat.mul_le_mul_right m hpos
  unfold leafCode
  omega

theorem leafCode_injective_at (n : ℕ) (a : Fin 3) {i j : Fin 3} {r s : Fin m}
    (eq : leafCode n i r a = leafCode n j s a) : i=j ∧ r=s := by
  have smaller (a b : ℕ) (rs st : Fin m) (ab : a<b) :
      a*m+rs.val < b*m+st.val := calc
    _ < a*m+m := Nat.add_lt_add_left rs.isLt _
    _ = (a+1)*m := by rw [Nat.add_mul,one_mul]
    _ ≤ b*m := Nat.mul_le_mul_right _ ab
    _ ≤ _ := Nat.le_add_right _ _
  have hslots : (leafSlot i a).val = (leafSlot j a).val := by
    rcases lt_trichotomy (leafSlot i a).val (leafSlot j a).val with lt | he | gt
    · have h := smaller _ _ r s lt
      unfold leafCode at eq
      omega
    · exact he
    · have h := smaller _ _ s r gt
      unfold leafCode at eq
      omega
  have hij : i=j := leafSlot_injective a (Fin.ext hslots)
  subst j
  exact ⟨rfl,Fin.ext (by unfold leafCode at eq; omega)⟩

def innerCode (n m : ℕ) (u : Fin k) : ℕ := n+3*m+u.val

def parentCode (C : Routing n m h k E) (t : Row m k) : ℕ :=
  (C.parent t).elim Fin.val (innerCode n m)

@[simp] theorem parentCode_root (C : Routing n m h k E) {t : Row m k} {j : Fin n}
    (ht : C.parent t = Sum.inl j) : parentCode C t = j.val := by simp [parentCode,ht]

@[simp] theorem parentCode_child (C : Routing n m h k E) {t : Row m k} {u : Fin k}
    (ht : C.parent t = Sum.inr u) : parentCode C t = innerCode n m u := by simp [parentCode,ht]

theorem parentCode_old_iff (C : Routing n m h k E) (t : Row m k) (j : Fin n) :
    parentCode C t = j.val ↔ C.parent t = Sum.inl j := by
  cases ht : C.parent t with
  | inl j' => simp [parentCode,ht,Fin.ext_iff]
  | inr u =>
    have hlt := j.isLt
    have ne : innerCode n m u ≠ j.val := by unfold innerCode; omega
    simp [parentCode,ht,ne]

theorem parentCode_child_iff (C : Routing n m h k E) (t : Row m k) (u : Fin k) :
    parentCode C t = innerCode n m u ↔ C.parent t = Sum.inr u := by
  cases ht : C.parent t with
  | inl j =>
    have hlt := j.isLt
    have ne : j.val ≠ innerCode n m u := by unfold innerCode; omega
    simp [parentCode,ht,ne]
  | inr u' => simp [parentCode,ht,innerCode,Fin.ext_iff]

def defaultCode (_C : Routing n m h k E) : Row m k → Triple
  | Sum.inl (i,r) => leafCode n i r
  | Sum.inr u => fun _ => innerCode n m u

@[simp] theorem defaultCode_leaf (C : Routing n m h k E) (i : Fin 3) (r : Fin m) (a : Fin 3) :
    defaultCode C (.inl (i,r)) a = leafCode n i r a := rfl

@[simp] theorem defaultCode_inner (C : Routing n m h k E) (u : Fin k) (a : Fin 3) :
    defaultCode C (.inr u) a = innerCode n m u := rfl

def rowCode (C : Routing n m h k E) (t : Row m k) (flip : Bool) (a : Fin 3) : ℕ :=
  if flip = true ∧ a = C.bank t then parentCode C t else defaultCode C t a

def diagCode (n : ℕ) (r : Fin m) : Triple := fun _ => n+r.val

private def tagCode (C : Routing n m h k E) : Tag m k → Triple
  | Sum.inl (t,b) => rowCode C t b
  | Sum.inr r => diagCode n r

theorem rowCode_off (C : Routing n m h k E) (t : Row m k) (b : Bool) {a : Fin 3}
    (ha : a≠C.bank t) : rowCode C t b a = defaultCode C t a := by simp [rowCode,ha]

@[simp] theorem rowCode_false (C : Routing n m h k E) (t : Row m k) (a : Fin 3) :
    rowCode C t false a = defaultCode C t a := by simp [rowCode]

@[simp] theorem rowCode_true_own (C : Routing n m h k E) (t : Row m k) :
    rowCode C t true (C.bank t) = parentCode C t := by simp [rowCode]

theorem row_change (C : Routing n m h k E) (t : Row m k) :
    rowCode C t false (C.bank t) ≠ rowCode C t true (C.bank t) := by
  rw [rowCode_false,rowCode_true_own]
  rcases t with ⟨i,r⟩ | u
  · change leafCode n i r i ≠ parentCode C (.inl (i,r))
    rw [leafCode_own]
    cases hp : C.parent (.inl (i,r)) with
    | inl j =>
      rw [parentCode_root C hp]
      have := j.isLt
      omega
    | inr u =>
      rw [parentCode_child C hp]
      have := r.isLt
      unfold innerCode
      omega
  · change innerCode n m u ≠ parentCode C (.inr u)
    cases hp : C.parent (.inr u) with
    | inl j =>
      rw [parentCode_root C hp]
      have := j.isLt
      unfold innerCode
      omega
    | inr v =>
      rw [parentCode_child C hp]
      intro he
      have uv : u=v := Fin.ext (by unfold innerCode at he; omega)
      subst v
      have dh := C.childDepth (.inr u) u hp
      omega

theorem avoid_banks : ∀ i j : Fin 3, ∃ a : Fin 3, a≠i ∧ a≠j := by decide

theorem defaultCode_inj (C : Routing n m h k E) (a : Fin 3) :
    Function.Injective (fun t => defaultCode C t a) := by
  intro t u he
  rcases t with ⟨i,r⟩ | i <;> rcases u with ⟨j,s⟩ | j
  · obtain ⟨rfl,rfl⟩ := leafCode_injective_at n a (show leafCode n i r a = leafCode n j s a from he)
    rfl
  · have hlt := (leafCode_ranges n i r a).2
    change leafCode n i r a = innerCode n m j at he
    unfold innerCode at he
    omega
  · have hlt := (leafCode_ranges n j s a).2
    change innerCode n m i = leafCode n j s a at he
    unfold innerCode at he
    omega
  · change innerCode n m i = innerCode n m j at he
    exact congrArg Sum.inr (Fin.ext (by unfold innerCode at he; omega))

theorem default_off_lower (C : Routing n m h k E) (t : Row m k) (a : Fin 3)
    (ha : a≠C.bank t) : n+m ≤ defaultCode C t a := by
  rcases t with ⟨i,r⟩ | u
  · exact leafCode_off_lower n r ha
  · change n+m ≤ innerCode n m u
    unfold innerCode
    omega

private theorem tagCode_injective (C : Routing n m h k E) : Function.Injective (tagCode C) := by
  rintro (⟨t,b⟩ | r) (⟨u,c⟩ | s) he
  · obtain ⟨a,ha,hb⟩ := avoid_banks (C.bank t) (C.bank u)
    have atA : rowCode C t b a = rowCode C u c a := congrFun he a
    rw [rowCode_off C t b ha,rowCode_off C u c hb] at atA
    have ht : t=u := defaultCode_inj C a atA
    subst u
    have flags : b=c := by
      have own : rowCode C t b (C.bank t) = rowCode C t c (C.bank t) :=
        congrFun he (C.bank t)
      cases b <;> cases c
      · rfl
      · exact (row_change C t own).elim
      · exact (row_change C t own.symm).elim
      · rfl
    subst c
    rfl
  · obtain ⟨a,ha,_⟩ := avoid_banks (C.bank t) (C.bank t)
    have atA : rowCode C t b a = n+s.val := congrFun he a
    rw [rowCode_off C t b ha] at atA
    have lo := default_off_lower C t a ha
    have sl := s.isLt
    omega
  · obtain ⟨a,ha,_⟩ := avoid_banks (C.bank u) (C.bank u)
    have atA : n+r.val = rowCode C u c a := congrFun he a
    rw [rowCode_off C u c ha] at atA
    have lo := default_off_lower C u a ha
    have rl := r.isLt
    omega
  · have eq : n+r.val = n+s.val := congrFun he 0
    exact congrArg Sum.inr (Fin.ext (by omega))

def element (C : Routing n m h k E) : Tag m k ↪ Triple :=
  ⟨tagCode C,tagCode_injective C⟩

theorem element_row (C : Routing n m h k E) (t : Row m k) (b : Bool) (a : Fin 3) :
    element C (.inl (t,b)) a = rowCode C t b a := rfl

@[simp] theorem element_diag (C : Routing n m h k E) (r : Fin m) (a : Fin 3) :
    element C (.inr r) a = n+r.val := rfl

theorem element_row_off (C : Routing n m h k E) (t : Row m k) (b : Bool) {a : Fin 3}
    (ha : a≠C.bank t) : element C (.inl (t,b)) a = defaultCode C t a :=
  rowCode_off C t b ha

@[simp] theorem element_row_false (C : Routing n m h k E) (t : Row m k) (a : Fin 3) :
    element C (.inl (t,false)) a = defaultCode C t a := rowCode_false C t a

@[simp] theorem element_row_true_own (C : Routing n m h k E) (t : Row m k) :
    element C (.inl (t,true)) (C.bank t) = parentCode C t := rowCode_true_own C t

theorem code_bound (C : Routing n m h k E) (tag : Tag m k) (a : Fin 3) :
    element C tag a < n+(3*m+k) := by
  rcases tag with ⟨t,b⟩ | r
  · rw [element_row,rowCode]
    split
    · cases ht : C.parent t with
      | inl j =>
        rw [parentCode_root C ht]
        have := j.isLt
        omega
      | inr u =>
        rw [parentCode_child C ht]
        have := u.isLt
        unfold innerCode
        omega
    · rcases t with ⟨i,r⟩ | u
      · exact (leafCode_ranges n i r a).2.trans_le (by omega)
      · change innerCode n m u < n+(3*m+k)
        have := u.isLt
        unfold innerCode
        omega
  · rw [element_diag]
    have := r.isLt
    omega

end PEqualNP.Outside.L_meta_61146



namespace PEqualNP.Outside.L_meta_61146

variable {n m h k : ℕ} {E : Fin m → Fin 3 → Fin n}
variable (C : Routing n m h k E)

private theorem default_ge (t : Row m k) (a : Fin 3) : n ≤ defaultCode C t a := by
  rcases t with ⟨i,r⟩ | u
  · exact (leafCode_ranges n i r a).1
  · change n ≤ innerCode n m u
    unfold innerCode
    omega

private theorem parent_ne_leaf (t : Row m k) {j : ℕ}
    (lo : n ≤ j) (hi : j < n+3*m) : parentCode C t ≠ j := by
  cases hp : C.parent t with
  | inl z =>
    rw [parentCode_root C hp]
    have := z.isLt
    omega
  | inr u =>
    rw [parentCode_child C hp]
    unfold innerCode
    omega

private theorem concrete_old (i : Fin 3) (j : Fin n) (z : Tag m k) :
    element C z i = j.val ↔ oldPattern C i j z := by
  rcases z with ⟨t,b⟩ | r
  · have rhs : oldPattern C i j (.inl (t,b)) ↔
        b=true ∧ i=C.bank t ∧ C.parent t = Sum.inl j := by
      constructor
      · rintro ⟨q,⟨hb,hp⟩,eq⟩
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj eq)
        exact ⟨rfl,hb.symm,hp⟩
      · rintro ⟨rfl,hb,hp⟩
        exact ⟨t,⟨hb.symm,hp⟩,rfl⟩
    rw [rhs,element_row,rowCode]
    by_cases up : b=true ∧ i=C.bank t
    · simp [up,parentCode_old_iff]
    · have ne : defaultCode C t i ≠ j.val := by
        have := default_ge C t i
        have := j.isLt
        omega
      rw [ite_eq_right up]
      exact ⟨fun h => (ne h).elim,fun h => (up ⟨h.1,h.2.1⟩).elim⟩
  · have h := j.isLt
    have ne : n+r.val ≠ j.val := by omega
    simp [oldPattern,ne]

private theorem concrete_lock_at (t : Row m k) (i : Fin 3) (away : i≠C.bank t) (z : Tag m k) :
    element C z i = defaultCode C t i ↔ newPattern C (.lock t) z := by
  rcases z with ⟨u,b⟩ | r
  · have rhs : newPattern C (.lock t) (.inl (u,b)) ↔ u=t :=
      ⟨fun ⟨_,h⟩ => congrArg Prod.fst (Sum.inl.inj h),fun h => ⟨b,by cases h; rfl⟩⟩
    rw [rhs,element_row,rowCode]
    by_cases up : b=true ∧ i=C.bank u
    · rw [ite_eq_left up]
      have ut : u≠t := fun h => away (h ▸ up.2)
      have ne : parentCode C u ≠ defaultCode C t i := by
        rcases t with ⟨j,s⟩ | v
        · exact parent_ne_leaf C u (leafCode_ranges n j s i).1 (leafCode_ranges n j s i).2
        · intro eq
          have child := (parentCode_child_iff C u v).mp eq
          exact away (up.2.trans (C.childBank u v child))
      simp [ne,ut]
    · rw [ite_eq_right up]
      exact ⟨fun h => defaultCode_inj C i h,fun h => congrArg (fun q => defaultCode C q i) h⟩
  · have low := default_off_lower C t i away
    have rlt := r.isLt
    have ne : n+r.val ≠ defaultCode C t i := by omega
    simp [newPattern,ne]

private theorem concrete_occurrence (i : Fin 3) (r : Fin m) (z : Tag m k) :
    element C z i = n+r.val ↔ newPattern C (.occurrence i r) z := by
  rcases z with ⟨t,b⟩ | s
  · have eq : n+r.val = defaultCode C (.inl (i,r)) i := by simp
    simp only [element_row,rowCode,newPattern,Sum.inl.injEq,Prod.mk.injEq,Sum.inl_ne_inr,or_false]
    by_cases up : b=true ∧ i=C.bank t
    · have ne := parent_ne_leaf C t (j := n+r.val) (by omega) (by have := r.isLt; omega)
      simp [up,ne]
    · rw [ite_eq_right up,eq]
      constructor
      · intro hh
        have ht := defaultCode_inj C i hh
        subst t
        exact ⟨rfl,Bool.eq_false_of_not_eq_true (fun h => up ⟨h,rfl⟩)⟩
      · rintro ⟨rfl,_⟩
        rfl
  · simp [newPattern,Fin.ext_iff]

private theorem concrete_inner (u : Fin k) (z : Tag m k) :
    element C z (C.innerBank u) = innerCode n m u ↔ newPattern C (.inner u) z := by
  rcases z with ⟨t,b⟩ | r
  · have rhs : newPattern C (.inner u) (.inl (t,b)) ↔
        (t=Sum.inr u ∧ b=false) ∨ (b=true ∧ C.parent t = Sum.inr u) := by
      constructor
      · intro hz
        rcases hz with eq | ⟨v,hp,eq⟩
        · exact Or.inl (Prod.mk.inj (Sum.inl.inj eq))
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj eq)
          exact Or.inr ⟨rfl,hp⟩
      · rintro (⟨rfl,rfl⟩ | ⟨rfl,hp⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨t,hp,rfl⟩
    rw [rhs,element_row,rowCode]
    by_cases up : b=true ∧ C.innerBank u=C.bank t
    · rw [ite_eq_left up,parentCode_child_iff]
      simp [up.1]
    · rw [ite_eq_right up]
      constructor
      · intro eq
        have eq' : defaultCode C t (C.innerBank u) =
            defaultCode C (.inr u) (C.innerBank u) := eq
        have ht := defaultCode_inj C _ eq'
        subst t
        exact Or.inl ⟨rfl,Bool.eq_false_of_not_eq_true (fun h => up ⟨h,rfl⟩)⟩
      · rintro (⟨rfl,_⟩ | ⟨hb,hp⟩)
        · rfl
        · exact (up ⟨hb,(C.childBank t u hp).symm⟩).elim
  · have ne : n+r.val ≠ innerCode n m u := by
      have := r.isLt
      unfold innerCode
      omega
    simp [newPattern,ne]

private theorem shifted_off : ∀ i : Fin 3, i ≠ i-1 ∧ i ≠ i-2 := by decide

private theorem concrete_complete (i : Fin 3) (j : ℕ) (lo : n ≤ j) (hi : j < n+(3*m+k)) :
    ∃ kind : NewSite m k, ∀ z, element C z i = j ↔ newPattern C kind z := by
  by_cases c₀ : j < n+m
  · let r : Fin m := ⟨j-n,by omega⟩
    have eq : j=n+r.val := by dsimp [r]; omega
    exact ⟨.occurrence i r,fun z => eq ▸ concrete_occurrence C i r z⟩
  by_cases c₁ : j < n+2*m
  · let r : Fin m := ⟨j-(n+m),by omega⟩
    have eq : j=defaultCode C (.inl (i-1,r)) i := by
      rw [defaultCode_leaf,leafCode_at_slot]
      change j=n+1*m+(j-(n+m))
      omega
    refine ⟨.lock (.inl (i-1,r)),fun z => ?_⟩
    rw [eq]
    exact concrete_lock_at C (.inl (i-1,r)) i (shifted_off i).1 z
  by_cases c₂ : j < n+3*m
  · let r : Fin m := ⟨j-(n+2*m),by omega⟩
    have eq : j=defaultCode C (.inl (i-2,r)) i := by
      rw [defaultCode_leaf,leafCode_at_slot]
      change j=n+2*m+(j-(n+2*m))
      omega
    refine ⟨.lock (.inl (i-2,r)),fun z => ?_⟩
    rw [eq]
    exact concrete_lock_at C (.inl (i-2,r)) i (shifted_off i).2 z
  let u : Fin k := ⟨j-(n+3*m),by omega⟩
  have eq : j=innerCode n m u := by unfold innerCode; dsimp [u]; omega
  by_cases own : i=C.innerBank u
  · subst i
    refine ⟨.inner u,fun z => ?_⟩
    rw [eq]
    exact concrete_inner C u z
  · refine ⟨.lock (.inr u),fun z => ?_⟩
    rw [eq]
    exact concrete_lock_at C (.inr u) i own z

theorem slotModel : SlotModel C (element C) where
  oldSite := concrete_old C
  lockSite := by
    intro t
    obtain ⟨i,away,_⟩ := avoid_banks (C.bank t) (C.bank t)
    have h := code_bound C (.inl (t,false)) i
    rw [element_row_false] at h
    exact ⟨i,defaultCode C t i,default_ge C t i,h,concrete_lock_at C t i away⟩
  occurrenceSite := concrete_occurrence C
  innerSite := concrete_inner C
  complete := concrete_complete C
  bounded := code_bound C

end PEqualNP.Outside.L_meta_61146

theorem PEqualNP.Outside.L_meta_61146 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n m h : Nat) (E : Fin m → Fin 3 → Fin n), Function.Injective E →
  (∀ i j, (Finset.univ.filter (fun r => E r i = j)).card ≤ 2^h) →
  let T := Fin 3 → Nat
  let M := Fin 3 → Finset (Fin n)
  let old := fun (x : M) (S : Finset (Fin m)) => ∀ i j,
    (S.filter (fun r => E r i = j)).card = if j ∈ x i then 1 else 0
  let diag := fun (r : Fin m) (_ : Fin 3) => n+r.val
  ∃ (q : Nat) (B : Finset T) (lift : Finset (Fin m) → Finset T),
    let valid := fun (x : M) (W : Finset T) => ∀ i j,
      (W.filter (fun t => t i = j)).card =
        if (∃ a ∈ x i, a.val = j) ∨ (n ≤ j ∧ j < n+q) then 1 else 0
    q ≤ 6*m ∧ B.card = 2*q+m ∧ (∀ t ∈ B, ∀ i, t i < n+q) ∧
      (∀ i j, (B.filter (fun t => t i = j)).card ≤ if j < n then 1 else 3) ∧
      (∀ r, diag r ∈ B) ∧
      (∀ x S, old x S → lift S ⊆ B ∧ valid x (lift S) ∧ (lift S).card = q+S.card ∧
        ∀ r, diag r ∈ lift S ↔ r ∈ S) ∧
      (∀ x W, W ⊆ B → valid x W → ∃! S, old x S ∧ lift S = W) ∧
      ∀ x y S Z, old x S → old y Z →
        let d := (S \ Z).card + (Z \ S).card
        let D := (lift S \ lift Z).card + (lift Z \ lift S).card
        d ≤ D ∧ D ≤ (1+6*(h+1))*d) := by
  open PEqualNP.Outside.L_meta_61146 in
  intro n m h E _ cap
  obtain ⟨k,hk,⟨C⟩⟩ := routing_exists (h := h) E (by
    intro i j
    convert cap i j using 1
    congr!)
  convert solutionOfModel C hk (element C) (slotModel C) (fun _ => rfl) using 0
  simp only [Old, NewValid, Active, symSize]
  congr!
