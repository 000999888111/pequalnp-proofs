import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PEqualNP.Outside.L_meta_61231

abbrev C := Fin 3
abbrev T (n h : Nat) := Option ((Fin n × Bool) ⊕ Fin h)
abbrev V (n h : Nat) := T n h × C
abbrev B := {a : C // a ≠ 0}
abbrev P := C × C

def tag {n h : Nat} (i : Fin n) (b : Bool) : T n h := some (.inl (i,b))
def aux {n h : Nat} (j : Fin h) : T n h := some (.inr j)
def atArm (p : P) (b : Bool) : C := if b then p.2 else p.1
def valid (p : P) : Prop := p.1 ≠ 0 ∧ p.1 ≠ p.2

def base {n h : Nat} (G : SimpleGraph (V n h)) : Prop :=
  (∀ (s : T n h) (a b : C), a ≠ b → G.Adj (s,a) (s,b)) ∧
  (∀ i a, G.Adj (none,a) (tag i false,a) ∧ G.Adj (tag i false,a) (tag i true,a)) ∧
  (∀ j a, G.Adj (none,a) (aux j,a))

def color {n h : Nat} (G : SimpleGraph (V n h)) (c : V n h → C) : Prop :=
  (∀ a, c (none,a) = a) ∧ ∀ x y, G.Adj x y → c x ≠ c y

def onto {n h : Nat} (G : SimpleGraph (V n h)) : Prop :=
  ∀ z : Fin n → C, ∃ c : V n h → C, color G c ∧ ∀ i, c (tag i true,0) = z i

def fits {n h : Nat} (G : SimpleGraph (V n h)) (s t : T n h) (p q : C) : Prop :=
  ∀ a b, G.Adj (s,a) (t,b) → a + p ≠ b + q

lemma fits_symm {n h : Nat} (G : SimpleGraph (V n h)) {s t p q}
    (H : fits G s t p q) : fits G t s q p :=
  fun a b e => Ne.symm (H b a (G.symm.symm _ _ e))

lemma add_ne : ∀ a b p : C, a ≠ b → a + p ≠ b + p := by decide
lemma add_ne_left : ∀ a p q : C, p ≠ q → a + p ≠ a + q := by decide

lemma fits_self {n h : Nat} (G : SimpleGraph (V n h)) (s : T n h) (p : C) :
    fits G s s p p := by
  intro a b e
  exact add_ne a b p (fun eq => G.loopless.irrefl _ (eq ▸ e))

def triple (x y z : C) (a : C) : C := if a = 0 then x else if a = 1 then y else z

lemma triple_eq (g : C → C) (a : C) : triple (g 0) (g 1) (g 2) a = g a := by
  have hlt : a.val < 3 := a.isLt
  have hv : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by
    rcases hv with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases ha with rfl | rfl | rfl <;> simp [triple]

lemma adjacent_table :
    ∀ p x y z : C, (∀ a b, a ≠ b → triple x y z a ≠ triple x y z b) →
      (∀ a, a + p ≠ triple x y z a) →
      ∀ a, triple x y z a = a + triple x y z 0 := by decide +kernel

lemma adjacent_shift :
    ∀ f g : C → C, (∀ a b, a ≠ b → f a ≠ f b) →
      (∀ a b, a ≠ b → g a ≠ g b) → (∀ a, f a ≠ g a) →
      (∀ a, f a = a + f 0) → ∀ a, g a = a + g 0 := by
  intro f g _ hg hd hf a
  simpa only [triple_eq] using adjacent_table (f 0) (g 0) (g 1) (g 2)
    (by simpa only [triple_eq] using hg)
    (fun b => by simpa only [triple_eq, ← hf b] using hd b) a

lemma coloring_shift {n h : Nat} {G : SimpleGraph (V n h)} (H : base G)
    {c : V n h → C} (hc : color G c) : ∀ s a, c (s,a) = a + c (s,0) := by
  have inj (s : T n h) (a b : C) (e : a ≠ b) : c (s,a) ≠ c (s,b) :=
    hc.2 _ _ (H.1 s a b e)
  have root (a : C) : c (none,a) = a + c (none,0) := by rw [hc.1 a, hc.1 0, add_zero]
  have mid (i : Fin n) := adjacent_shift _ _ (inj none) (inj (tag i false))
    (fun a => hc.2 _ _ (H.2.1 i a).1) root
  intro s a
  rcases s with _ | (⟨i,b⟩ | j)
  · exact root a
  · cases b
    · exact mid i a
    · exact adjacent_shift _ _ (inj (tag i false)) (inj (tag i true))
        (fun d => hc.2 _ _ (H.2.1 i d).2) (mid i) a
  · exact adjacent_shift _ _ (inj none) (inj (aux j)) (fun d => hc.2 _ _ (H.2.2 j d)) root a

def force (p : C) : C := if p = 1 then 2 else 1

lemma forced : ∀ p q : C, p ≠ 0 → q ≠ 0 → q ≠ force p → q = p := by decide
lemma turn :
    ∀ p q : C, p ≠ 0 → p ≠ q → ∃ r : C, r ≠ 0 ∧
      ∀ a b : C, a + r ≠ b + force r → a + p ≠ b + q := by decide

lemma same_arm {n h : Nat} {G : SimpleGraph (V n h)} (H : base G) (S : onto G)
    (i : Fin n) (p : P) (hp : valid p) (b d : Bool) :
    fits G (tag i b) (tag i d) (atArm p b) (atArm p d) := by
  have directed : fits G (tag i false) (tag i true) p.1 p.2 := by
    obtain ⟨r,hr,hrule⟩ := turn p.1 p.2 hp.1 hp.2
    obtain ⟨c,hc,hz⟩ := S (fun _ => force r)
    have hs := coloring_shift H hc
    have hm := forced r (c (tag i false,0)) hr
      (by simpa only [hc.1 0, ne_comm] using hc.2 _ _ (H.2.1 i 0).1)
      (by simpa only [hz i] using hc.2 _ _ (H.2.1 i 0).2)
    intro a b e
    apply hrule a b
    simpa only [hs (tag i false) a, hs (tag i true) b, hm, hz i] using hc.2 _ _ e
  cases b <;> cases d
  · exact fits_self G _ _
  · exact directed
  · exact fits_symm G directed
  · exact fits_self G _ _

def pin (p : P) (b : Bool) : C := if b then p.2 else force p.1

lemma pin_forces {n h : Nat} {G : SimpleGraph (V n h)} (H : base G) {c}
    (hc : color G c) {i : Fin n} {p : P} (hp : valid p) {b : Bool}
    (e : c (tag i true,0) = pin p b) : c (tag i b,0) = atArm p b := by
  cases b
  · exact forced p.1 _ hp.1
      (by simpa only [hc.1 0, ne_comm] using hc.2 _ _ (H.2.1 i 0).1)
      (by simpa only [e, pin, Bool.false_eq_true, if_false] using hc.2 _ _ (H.2.1 i 0).2)
  · exact e

lemma distinct_arms {n h : Nat} {G : SimpleGraph (V n h)} (H : base G) (S : onto G)
    {i j : Fin n} (e : i ≠ j) (b d : Bool) (p q : P) (hp : valid p) (hq : valid q) :
    fits G (tag i b) (tag j d) (atArm p b) (atArm q d) := by
  classical
  obtain ⟨c,hc,hz⟩ := S (fun k => if k = i then pin p b else pin q d)
  have pi := pin_forces H hc hp (b := b) (by simpa using hz i)
  have pj := pin_forces H hc hq (b := d) (by simpa only [if_neg (Ne.symm e)] using hz j)
  have hs := coloring_shift H hc
  intro a v edge
  simpa only [hs (tag i b) a, hs (tag j d) v, pi, pj] using hc.2 _ _ edge

def shift {n h : Nat} (w : Fin h → B) (p : Fin n → P) : T n h → C
  | none => 0
  | some (.inl (i,b)) => atArm (p i) b
  | some (.inr j) => (w j).val

def paint {n h : Nat} (w : Fin h → B) (p : Fin n → P) (v : V n h) : C :=
  v.2 + shift w p v.1

def helpers {n h : Nat} (G : SimpleGraph (V n h)) (w : Fin h → B) : Prop :=
  (∀ j, fits G none (aux j) 0 (w j).val) ∧
    ∀ j k, fits G (aux j) (aux k) (w j).val (w k).val

def lists {n h : Nat} (G : SimpleGraph (V n h)) (w : Fin h → B) (i : Fin n)
    (b : Bool) (v : C) : Prop :=
  fits G none (tag i b) 0 v ∧ ∀ j, fits G (aux j) (tag i b) (w j).val v

def arm {n h : Nat} (G : SimpleGraph (V n h)) (w : Fin h → B) (i : Fin n)
    (p : P) : Prop := valid p ∧ lists G w i false p.1 ∧ lists G w i true p.2

lemma paint_iff {n h : Nat} {G : SimpleGraph (V n h)} (H : base G) (S : onto G)
    (w : Fin h → B) (p : Fin n → P) :
    color G (paint w p) ↔ helpers G w ∧ ∀ i, arm G w i (p i) := by
  constructor
  · intro hc
    have f (s t : T n h) : fits G s t (shift w p s) (shift w p t) :=
      fun a b e => hc.2 _ _ e
    refine ⟨⟨fun j => f none (aux j), fun j k => f (aux j) (aux k)⟩, fun i => ?_⟩
    refine ⟨⟨?_,?_⟩, ⟨f none (tag i false), fun j => f (aux j) (tag i false)⟩,
      ⟨f none (tag i true), fun j => f (aux j) (tag i true)⟩⟩
    · simpa only [paint, shift, tag, atArm, Bool.false_eq_true, if_false, zero_add, ne_comm]
        using hc.2 _ _ (H.2.1 i 0).1
    · simpa only [paint, shift, tag, atArm, Bool.false_eq_true, if_false, if_true, zero_add]
        using hc.2 _ _ (H.2.1 i 0).2
  · rintro ⟨hw,hp⟩
    refine ⟨fun a => add_zero a, ?_⟩
    have all (s t : T n h) : fits G s t (shift w p s) (shift w p t) := by
      have l (i : Fin n) (b : Bool) : lists G w i b (atArm (p i) b) := by
        cases b
        · exact (hp i).2.1
        · exact (hp i).2.2
      rcases s with _ | (⟨i,b⟩ | j) <;> rcases t with _ | (⟨k,d⟩ | m)
      · exact fits_self G _ _
      · exact (l k d).1
      · exact hw.1 m
      · exact fits_symm G (l i b).1
      · by_cases e : i = k
        · subst k
          exact same_arm H S i (p i) (hp i).1 b d
        · exact distinct_arms H S e b d (p i) (p k) (hp i).1 (hp k).1
      · exact fits_symm G ((l i b).2 m)
      · exact fits_symm G (hw.1 j)
      · exact (l k d).2 j
      · exact hw.2 j m
    rintro ⟨s,a⟩ ⟨t,b⟩ e
    exact all s t a b e

def readHelpers {n h : Nat} {G : SimpleGraph (V n h)} (H : base G) {c}
    (hc : color G c) (j : Fin h) : B :=
  ⟨c (aux j,0), fun e => hc.2 _ _ (H.2.2 j 0) ((hc.1 0).trans e.symm)⟩

def readArms {n h : Nat} (c : V n h → C) (i : Fin n) : P :=
  (c (tag i false,0), c (tag i true,0))

lemma paint_read {n h : Nat} {G : SimpleGraph (V n h)} (H : base G) {c}
    (hc : color G c) : paint (readHelpers H hc) (readArms c) = c := by
  funext v
  obtain ⟨s,a⟩ := v
  rw [coloring_shift H hc s a]
  rcases s with _ | (⟨i,b⟩ | j)
  · simp [paint, shift, hc.1 0]
  · cases b <;> rfl
  · rfl

@[simp] lemma paint_tip {n h : Nat} (w : Fin h → B) (p : Fin n → P) (i : Fin n) :
    paint w p (tag i true,0) = (p i).2 := zero_add _

lemma paint_inj {n h : Nat} {w w' : Fin h → B} {p p' : Fin n → P}
    (e : paint w p = paint w' p') : w = w' ∧ p = p' := by
  have at0 (s : T n h) := congrFun e (s,0)
  constructor
  · funext j
    apply Subtype.ext
    simpa [paint, shift, aux] using at0 (aux j)
  · funext i
    apply Prod.ext
    · simpa [paint, shift, tag, atArm] using at0 (tag i false)
    · simpa only [paint_tip] using at0 (tag i true)

noncomputable def select {α : Type*} [Fintype α] (Q : α → Prop) : Finset α := by
  classical
  exact Finset.univ.filter Q

@[simp] lemma mem_select {α : Type*} [Fintype α] {Q : α → Prop} {x : α} :
    x ∈ select Q ↔ Q x := by
  classical
  simp [select]

lemma select_congr {α : Type*} [Fintype α] {Q R : α → Prop}
    (e : ∀ x, Q x ↔ R x) : select Q = select R := by
  ext x
  simpa only [mem_select] using e x

lemma select_pi {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (Q : ι → α → Prop) :
    (select (fun f : ι → α => ∀ i, Q i (f i))).card = ∏ i, (select (Q i)).card := by
  classical
  have e : select (fun f : ι → α => ∀ i, Q i (f i)) =
      Fintype.piFinset (fun i => select (Q i)) := by
    ext f
    simp [Fintype.mem_piFinset]
  rw [e, Fintype.card_piFinset]

noncomputable def mass {n h : Nat} (G : SimpleGraph (V n h))
    (u : Fin n → Finset C) : Nat :=
  (select (fun c => color G c ∧ ∀ i, c (tag i true,0) ∈ u i)).card

noncomputable def localCount {n h : Nat} (G : SimpleGraph (V n h)) (w : Fin h → B)
    (i : Fin n) (u : Finset C) : Nat :=
  (select (fun p : P => arm G w i p ∧ p.2 ∈ u)).card

noncomputable def weight {n h : Nat} (G : SimpleGraph (V n h))
    (w : Fin h → B) (u : Fin n → Finset C) : Nat := by
  classical
  exact if helpers G w then ∏ i, localCount G w i (u i) else 0

lemma mass_sum {n h : Nat} {G : SimpleGraph (V n h)} (H : base G)
    (S : onto G) (u : Fin n → Finset C) : mass G u = ∑ w, weight G w u := by
  classical
  let bag (w : Fin h → B) := select (fun p : Fin n → P =>
    helpers G w ∧ ∀ i, arm G w i (p i) ∧ (p i).2 ∈ u i)
  have bcard (w : Fin h → B) : (bag w).card = weight G w u := by
    by_cases hw : helpers G w
    · have e : bag w = select (fun p : Fin n → P => ∀ i, arm G w i (p i) ∧ (p i).2 ∈ u i) :=
        select_congr (fun p => and_iff_right hw)
      rw [e, select_pi (fun i p => arm G w i p ∧ p.2 ∈ u i), weight, if_pos hw]
      rfl
    · have e : bag w = ∅ := by ext p; simp [bag, hw]
      simp [e, weight, hw]
  have good (w : Fin h → B) (p : Fin n → P) :
      p ∈ bag w ↔ color G (paint w p) ∧ ∀ i, paint w p (tag i true,0) ∈ u i := by
    simp only [bag, mem_select, paint_iff H S, paint_tip]
    exact ⟨fun ⟨hw,hp⟩ => ⟨⟨hw,fun i => (hp i).1⟩,fun i => (hp i).2⟩,
      fun ⟨⟨hw,hp⟩,hu⟩ => ⟨hw,fun i => ⟨hp i,hu i⟩⟩⟩
  unfold mass
  calc
    _ = (Finset.univ.sigma bag).card := by
      symm
      apply Finset.card_bij (fun x _ => paint x.1 x.2)
      · intro x hx
        exact mem_select.mpr ((good x.1 x.2).mp (Finset.mem_sigma.mp hx).2)
      · rintro ⟨w,p⟩ _ ⟨v,q⟩ _ he
        obtain ⟨rfl,rfl⟩ := paint_inj he
        rfl
      · intro c hc
        obtain ⟨hc,hu⟩ := mem_select.mp hc
        let w := readHelpers H hc
        let p := readArms c
        have he : paint w p = c := paint_read H hc
        refine ⟨⟨w,p⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (good w p).mpr ?_⟩, he⟩
        rw [he]
        exact ⟨hc,hu⟩
    _ = _ := by rw [Finset.card_sigma]; exact Finset.sum_congr rfl (fun w _ => bcard w)

def pinTests : Finset (Finset C) := Finset.univ.filter (fun u => ¬ 2 ∣ u.card)

lemma pinTests_card : pinTests.card = 4 := by decide
lemma helper_card : Fintype.card B = 2 := by decide

def table (A D u : Finset C) : Finset P :=
  Finset.univ.filter (fun p : P => p.1 ≠ 0 ∧ p.1 ≠ p.2 ∧ p.1 ∈ A ∧ p.2 ∈ D ∧ p.2 ∈ u)

def oddPins (A D : Finset C) : Finset (Finset C) :=
  pinTests.filter (fun u => ¬ 2 ∣ (table A D u).card)

set_option maxHeartbeats 1800000 in
lemma oddPins_card : ∀ A D : Finset C, (oddPins A D).card ≤ 2 := by decide +kernel

lemma localCount_table {n h : Nat} (G : SimpleGraph (V n h)) (w : Fin h → B)
    (i : Fin n) (u : Finset C) :
    localCount G w i u = (table (select (lists G w i false)) (select (lists G w i true)) u).card := by
  unfold localCount
  congr 1
  ext p
  simp only [mem_select, table, Finset.mem_filter, Finset.mem_univ, true_and, arm, valid]
  tauto

noncomputable def failing {n h : Nat} (G : SimpleGraph (V n h)) (k : Nat) :
    Finset (Fin n → Finset C) :=
  select (fun u => (∀ i, u i ∈ pinTests) ∧ ¬ 2^k ∣ mass G u)

lemma pow_dvd_prod {ι : Type*} [Fintype ι] (f : ι → Nat) (s : Finset ι)
    (hs : ∀ i ∈ s, 2 ∣ f i) : 2^s.card ∣ ∏ i, f i := by
  classical
  have hd := Finset.prod_dvd_prod_of_dvd (s := s) (fun _ => (2 : Nat)) f hs
  rw [Finset.prod_const] at hd
  exact hd.trans (Finset.prod_dvd_prod_of_subset s Finset.univ f (Finset.subset_univ _))

lemma mask_count (n k : Nat) :
    (select (fun s : Finset (Fin n) => s.card < k)).card ≤
      ∑ j ∈ Finset.range k, Nat.choose n j := by
  classical
  let family (j : Nat) := Finset.powersetCard j (Finset.univ : Finset (Fin n))
  have e : select (fun s : Finset (Fin n) => s.card < k) = (Finset.range k).biUnion family := by
    ext s
    simp only [mem_select, Finset.mem_biUnion, Finset.mem_range, family,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun hs => ⟨s.card,hs,rfl⟩, fun ⟨j,hj,e⟩ => e ▸ hj⟩
  rw [e]
  calc
    _ ≤ ∑ j ∈ Finset.range k, (family j).card := Finset.card_biUnion_le
    _ = _ := by simp [family, Finset.card_powersetCard]

lemma weight_bound {n h : Nat} (G : SimpleGraph (V n h)) (w : Fin h → B) (k : Nat) :
    (select (fun u : Fin n → Finset C => (∀ i, u i ∈ pinTests) ∧ ¬ 2^k ∣ weight G w u)).card
      ≤ 2^n * ∑ j ∈ Finset.range k, Nat.choose n j := by
  classical
  let O (i : Fin n) := oddPins (select (lists G w i false)) (select (lists G w i true))
  have ex (i : Fin n) : ∃ l : Finset (Finset C), O i ⊆ l ∧ l ⊆ pinTests ∧ l.card = 2 :=
    Finset.exists_subsuperset_card_eq (Finset.filter_subset _ _) (oddPins_card _ _)
      (by rw [pinTests_card]; decide)
  choose L hOL hL hcard using ex
  let mask := select (fun s : Finset (Fin n) => s.card < k)
  let block (s : Finset (Fin n)) := Fintype.piFinset
    (fun i => if i ∈ s then pinTests \ L i else L i)
  have bcard (s : Finset (Fin n)) : (block s).card = 2^n := by
    dsimp only [block]
    rw [Fintype.card_piFinset]
    have e (i : Fin n) : (if i ∈ s then pinTests \ L i else L i).card = 2 := by
      by_cases hi : i ∈ s
      · rw [if_pos hi, Finset.card_sdiff_of_subset (hL i), pinTests_card, hcard i]
      · rw [if_neg hi, hcard i]
    simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have sub : select (fun u : Fin n → Finset C => (∀ i, u i ∈ pinTests) ∧
      ¬ 2^k ∣ weight G w u) ⊆ mask.biUnion block := by
    intro u hu
    obtain ⟨hu, hd⟩ := mem_select.mp hu
    let s := select (fun i : Fin n => u i ∉ L i)
    have hw : helpers G w := by
      by_contra hw
      exact hd (by simp [weight, hw])
    have hsmall : s.card < k := by
      by_contra hs
      apply hd
      rw [weight, if_pos hw]
      apply (pow_dvd_pow 2 (Nat.le_of_not_gt hs)).trans
      apply pow_dvd_prod
      intro i hi
      by_contra he
      apply mem_select.mp hi
      apply hOL i
      apply Finset.mem_filter.mpr
      exact ⟨hu i, by rwa [← localCount_table G w i]⟩
    refine Finset.mem_biUnion.mpr ⟨s, mem_select.mpr hsmall, Fintype.mem_piFinset.mpr ?_⟩
    intro i
    by_cases hi : u i ∈ L i
    · rw [if_neg (show i ∉ s from fun e => mem_select.mp e hi)]
      exact hi
    · rw [if_pos (show i ∈ s from mem_select.mpr hi)]
      exact Finset.mem_sdiff.mpr ⟨hu i,hi⟩
  calc
    _ ≤ (mask.biUnion block).card := Finset.card_le_card sub
    _ ≤ ∑ s ∈ mask, (block s).card := Finset.card_biUnion_le
    _ = 2^n * mask.card := by simp [bcard, Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (mask_count n k)

lemma upper_tail {n h : Nat} {G : SimpleGraph (V n h)} (H : base G) (S : onto G) (k : Nat) :
    (failing G k).card ≤ 2^(n+h) * ∑ j ∈ Finset.range k, Nat.choose n j := by
  classical
  let bad (w : Fin h → B) := select (fun u : Fin n → Finset C =>
    (∀ i, u i ∈ pinTests) ∧ ¬ 2^k ∣ weight G w u)
  have sub : failing G k ⊆ Finset.univ.biUnion bad := by
    intro u hu
    obtain ⟨hu,hd⟩ := mem_select.mp hu
    have ex : ∃ w : Fin h → B, ¬ 2^k ∣ weight G w u := by
      by_contra! he
      apply hd
      rw [mass_sum H S]
      exact Finset.dvd_sum (fun w _ => he w)
    obtain ⟨w,hw⟩ := ex
    exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_univ _,mem_select.mpr ⟨hu,hw⟩⟩
  calc
    _ ≤ (Finset.univ.biUnion bad).card := Finset.card_le_card sub
    _ ≤ ∑ w, (bad w).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin h → B, (2^n * ∑ j ∈ Finset.range k, Nat.choose n j) :=
      Finset.sum_le_sum (fun w _ => weight_bound G w k)
    _ = _ := by
      simp [Fintype.card_fun, helper_card, pow_add, Nat.mul_left_comm, Nat.mul_assoc]

lemma upper_one {n h : Nat} {G : SimpleGraph (V n h)} (H : base G) (S : onto G) :
    (failing G 1).card ≤ 2^(n + min n h) := by
  classical
  by_cases e : h ≤ n
  · simpa [Nat.min_eq_right e, Finset.range_one] using upper_tail H S 1
  · have e' : n ≤ h := by omega
    have sub : failing G 1 ⊆ Fintype.piFinset (fun _ : Fin n => pinTests) :=
      fun u hu => Fintype.mem_piFinset.mpr (mem_select.mp hu).1
    calc
      _ ≤ (Fintype.piFinset (fun _ : Fin n => pinTests)).card := Finset.card_le_card sub
      _ = _ := by
        rw [Fintype.card_piFinset_const, pinTests_card, Nat.min_eq_left e', pow_add, ← mul_pow]
        rfl

inductive Edge (n h : Nat) : V n h → V n h → Prop
  | triangle (s : T n h) (a b : C) : a ≠ b → Edge n h (s,a) (s,b)
  | rootMid (i : Fin n) (a : C) : Edge n h (none,a) (tag i false,a)
  | midTip (i : Fin n) (a : C) : Edge n h (tag i false,a) (tag i true,a)
  | rootAux (j : Fin h) (a : C) : Edge n h (none,a) (aux j,a)
  | fixAux (j : Fin h) : n ≤ j.val → Edge n h (none,1) (aux j,0)
  | pairMid (i : Fin n) (j : Fin h) : i.val = j.val → Edge n h (tag i false,0) (aux j,0)
  | pairTip (i : Fin n) (j : Fin h) : i.val = j.val → Edge n h (tag i true,1) (aux j,0)

lemma edge_ne {n h : Nat} {x y : V n h} (e : Edge n h x y) : x ≠ y := by
  cases e <;> simp_all [tag, aux]

def graph (n h : Nat) : SimpleGraph (V n h) where
  Adj x y := Edge n h x y ∨ Edge n h y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ e => e.elim (fun he => edge_ne he rfl) (fun he => edge_ne he rfl)⟩

lemma graph_base (n h : Nat) : base (graph n h) :=
  ⟨fun s a b e => Or.inl (.triangle s a b e),
    fun i a => ⟨Or.inl (.rootMid i a), Or.inl (.midTip i a)⟩,
    fun j a => Or.inl (.rootAux j a)⟩

@[simp] lemma paint_root {n h : Nat} (w : Fin h → B) (p : Fin n → P) (a : C) :
    paint w p (none,a) = a := add_zero a

@[simp] lemma paint_mid {n h : Nat} (w : Fin h → B) (p : Fin n → P) (i : Fin n) (a : C) :
    paint w p (tag i false,a) = a + (p i).1 := rfl

@[simp] lemma paint_top {n h : Nat} (w : Fin h → B) (p : Fin n → P) (i : Fin n) (a : C) :
    paint w p (tag i true,a) = a + (p i).2 := rfl

@[simp] lemma paint_aux {n h : Nat} (w : Fin h → B) (p : Fin n → P) (j : Fin h) (a : C) :
    paint w p (aux j,a) = a + (w j).val := rfl

def repairHelp (z : C) : C := if z = 1 then 1 else 2

lemma repair_nonzero : ∀ z : C, repairHelp z ≠ 0 := by decide
lemma repair_valid : ∀ z : C, valid (force z,z) := by unfold valid; decide
lemma spare_rule : ∀ t : C, t ≠ 0 → (1 ≠ t ↔ t = 2) := by decide
lemma repair_rule : ∀ y z t : C, y ≠ 0 → y ≠ z → t ≠ 0 →
    (y ≠ t ∧ 1 + z ≠ t ↔ y = force z ∧ t = repairHelp z) := by decide

def repairW {n h : Nat} (p : Fin n → P) (j : Fin h) : B :=
  if hj : j.val < n then ⟨repairHelp (p ⟨j.val,hj⟩).2, repair_nonzero _⟩ else ⟨2,by decide⟩

def goodState {n : Nat} (h : Nat) (i : Fin n) (p : P) : Prop :=
  valid p ∧ (i.val < h → p.1 = force p.2)

lemma graph_paint {n h : Nat} (w : Fin h → B) (p : Fin n → P) :
    color (graph n h) (paint w p) ↔ (∀ i, goodState h i (p i)) ∧ w = repairW p := by
  constructor
  · intro hc
    have hv (i : Fin n) : valid (p i) := by
      have a := hc.2 _ _ (Or.inl (Edge.rootMid i 0))
      have b := hc.2 _ _ (Or.inl (Edge.midTip i 0))
      exact ⟨by simpa [ne_comm] using a, by simpa using b⟩
    have pair (i : Fin n) (j : Fin h) (e : i.val = j.val) :
        (p i).1 = force (p i).2 ∧ (w j).val = repairHelp (p i).2 := by
      apply (repair_rule _ _ _ (hv i).1 (hv i).2 (w j).2).mp
      exact ⟨by simpa using hc.2 _ _ (Or.inl (Edge.pairMid i j e)),
        by simpa using hc.2 _ _ (Or.inl (Edge.pairTip i j e))⟩
    refine ⟨fun i => ⟨hv i,fun hi => (pair i ⟨i.val,hi⟩ rfl).1⟩, ?_⟩
    funext j
    apply Subtype.ext
    by_cases hj : j.val < n
    · simpa only [repairW, dif_pos hj] using (pair ⟨j.val,hj⟩ j rfl).2
    · simp only [repairW, dif_neg hj]
      apply (spare_rule _ (w j).2).mp
      simpa using hc.2 _ _ (Or.inl (Edge.fixAux j (Nat.le_of_not_gt hj)))
  · rintro ⟨hp,rfl⟩
    have pair (i : Fin n) (j : Fin h) (e : i.val = j.val) :
        (p i).1 ≠ (repairW p j).val ∧ 1 + (p i).2 ≠ (repairW p j).val := by
      have hj : j.val < n := e ▸ i.isLt
      have hi : i.val < h := e.symm ▸ j.isLt
      have ei : (⟨j.val,hj⟩ : Fin n) = i := Fin.ext e.symm
      apply (repair_rule _ _ _ (hp i).1.1 (hp i).1.2 (repairW p j).2).mpr
      exact ⟨(hp i).2 hi, by simp [repairW,hj,ei]⟩
    have dir (x y : V n h) (e : Edge n h x y) : paint (repairW p) p x ≠ paint (repairW p) p y := by
      cases e with
      | triangle s a b e => exact add_ne _ _ _ e
      | rootMid i a =>
        simpa only [paint_root, paint_mid, add_zero] using add_ne_left a 0 (p i).1 (Ne.symm (hp i).1.1)
      | midTip i a => simpa only [paint_mid, paint_top] using add_ne_left a _ _ (hp i).1.2
      | rootAux j a =>
        simpa only [paint_root, paint_aux, add_zero] using add_ne_left a 0 _ (Ne.symm (repairW p j).2)
      | fixAux j e =>
        simpa only [paint_root, paint_aux, zero_add, repairW, dif_neg (Nat.not_lt_of_ge e)]
          using (show (1 : C) ≠ 2 by decide)
      | pairMid i j e => simpa only [paint_mid, paint_aux, zero_add] using (pair i j e).1
      | pairTip i j e => simpa only [paint_top, paint_aux, zero_add] using (pair i j e).2
    exact ⟨paint_root _ _, fun x y e => e.elim (dir x y) (fun he => Ne.symm (dir y x he))⟩

lemma graph_onto (n h : Nat) : onto (graph n h) := by
  intro z
  let p (i : Fin n) : P := (force (z i), z i)
  exact ⟨paint (repairW (h := h) p) p,
    (graph_paint _ _).mpr ⟨fun i => ⟨repair_valid _,fun _ => rfl⟩,rfl⟩,
    fun i => paint_tip _ _ i⟩

lemma graph_mass {n h : Nat} (u : Fin n → Finset C) :
    mass (graph n h) u = ∏ i, (select (fun p : P => goodState h i p ∧ p.2 ∈ u i)).card := by
  classical
  rw [← select_pi (fun i p => goodState h i p ∧ p.2 ∈ u i)]
  unfold mass
  symm
  apply Finset.card_bij (fun p _ => paint (repairW p) p)
  · intro p hp
    have hh := mem_select.mp hp
    exact mem_select.mpr ⟨(graph_paint _ _).mpr ⟨fun i => (hh i).1,rfl⟩,
      fun i => by simpa only [paint_tip] using (hh i).2⟩
  · intro p _ q _ e
    exact (paint_inj e).2
  · intro c hc
    obtain ⟨hc,hu⟩ := mem_select.mp hc
    let p := readArms c
    let w := readHelpers (graph_base n h) hc
    have he : paint w p = c := paint_read (graph_base n h) hc
    have hh := (graph_paint w p).mp (he ▸ hc)
    refine ⟨p,mem_select.mpr (fun i => ⟨hh.1 i,hu i⟩),?_⟩
    simpa only [← hh.2] using he

def repairTable (matched : Bool) (u : Finset C) : Finset P :=
  Finset.univ.filter (fun p : P =>
    p.1 ≠ 0 ∧ p.1 ≠ p.2 ∧ (matched = true → p.1 = force p.2) ∧ p.2 ∈ u)

def repairPins (matched : Bool) : Finset (Finset C) :=
  pinTests.filter (fun u => ¬ 2 ∣ (repairTable matched u).card)

lemma repairPins_true : (repairPins true).card = 4 := by decide
lemma repairPins_false : (repairPins false).card = 2 := by decide

lemma graph_local {n : Nat} (h : Nat) (i : Fin n) (u : Finset C) :
    select (fun p : P => goodState h i p ∧ p.2 ∈ u) = repairTable (decide (i.val < h)) u := by
  ext p
  simp only [mem_select, repairTable, Finset.mem_filter, Finset.mem_univ, true_and,
    goodState, valid, decide_eq_true_eq]
  tauto

lemma two_not_dvd_prod {ι : Type*} (s : Finset ι) (f : ι → Nat) :
    (¬ 2 ∣ ∏ i ∈ s, f i) ↔ ∀ i ∈ s, ¬ 2 ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.prime_two.dvd_mul, not_or, ih]
    simp

lemma matched_count (n h : Nat) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => i.val < h)).card = min n h := by
  rw [← Fintype.card_fin (min n h), ← Finset.card_univ]
  symm
  apply Finset.card_bij (fun i _ => (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)⟩ : Fin n))
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)⟩
  · intro a _ b _ e
    exact Fin.ext (congrArg (fun x : Fin n => x.val) e)
  · intro i hi
    refine ⟨⟨i.val, Nat.lt_min.mpr ⟨i.isLt,(Finset.mem_filter.mp hi).2⟩⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext rfl

lemma graph_failures (n h : Nat) : (failing (graph n h) 1).card = 2^(n + min n h) := by
  classical
  have e : failing (graph n h) 1 = Fintype.piFinset
      (fun i : Fin n => repairPins (decide (i.val < h))) := by
    ext u
    simp only [failing, mem_select, graph_mass, pow_one, two_not_dvd_prod,
      Finset.mem_univ, true_implies, graph_local, Fintype.mem_piFinset, repairPins, Finset.mem_filter]
    exact ⟨fun ⟨a,b⟩ i => ⟨a i,b i⟩, fun q => ⟨fun i => (q i).1,fun i => (q i).2⟩⟩
  rw [e, Fintype.card_piFinset, pow_add]
  have factor (i : Fin n) : (repairPins (decide (i.val < h))).card =
      2 * (if i.val < h then 2 else 1) := by
    by_cases hi : i.val < h <;> simp [hi, repairPins_true, repairPins_false]
  simp only [factor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.prod_filter, Finset.prod_const, matched_count]

noncomputable def exactMass {n h : Nat} (G : SimpleGraph (V n h)) (u : Fin n → Finset C) :
    Nat := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  exact ((Finset.univ : Finset (V n h → C)).filter
    (fun c => color G c ∧ ∀ i, c (tag i true,0) ∈ u i)).card

lemma exactMass_eq {n h : Nat} (G : SimpleGraph (V n h)) (u : Fin n → Finset C) :
    exactMass G u = mass G u := by
  unfold exactMass mass
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_select]

noncomputable def exactFailures {n h : Nat} (G : SimpleGraph (V n h)) (k : Nat) : Nat := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  exact (((Finset.univ : Finset (Fin n → Finset C)).filter (fun u => ∀ i, Odd (u i).card)).filter
    (fun u => ¬ 2^k ∣ exactMass G u)).card

lemma exactFailures_eq {n h : Nat} (G : SimpleGraph (V n h)) (k : Nat) :
    exactFailures G k = (failing G k).card := by
  unfold exactFailures failing
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_select, pinTests,
    ← even_iff_two_dvd, Nat.not_even_iff_odd, exactMass_eq]

theorem finish (n h : Nat) :
    (∀ G : SimpleGraph (V n h), base G → onto G →
      exactFailures G 1 ≤ 2^(n + min n h) ∧ ∀ k : Nat,
        exactFailures G k ≤ 2^(n+h) * ∑ j ∈ Finset.range k, Nat.choose n j) ∧
    ∃ G : SimpleGraph (V n h), base G ∧ onto G ∧ exactFailures G 1 = 2^(n + min n h) := by
  simp only [exactFailures_eq]
  exact ⟨fun G H S => ⟨upper_one H S, upper_tail H S⟩,
    ⟨graph n h,graph_base n h,graph_onto n h,graph_failures n h⟩⟩

end PEqualNP.Outside.L_meta_61231


set_option maxHeartbeats 450000 in
theorem PEqualNP.Outside.L_meta_61231 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n h : Nat),
  let T := Option ((Fin n × Bool) ⊕ Fin h)
  let V := T × Fin 3
  let mid := fun (i : Fin n) => (some (Sum.inl (i,false)) : T)
  let tip := fun (i : Fin n) => (some (Sum.inl (i,true)) : T)
  let aux := fun (j : Fin h) => (some (Sum.inr j) : T)
  let base := fun (G : SimpleGraph V) =>
    (∀ (s : T) (a b : Fin 3), a ≠ b → G.Adj (s,a) (s,b)) ∧
    (∀ i a, G.Adj (none,a) (mid i,a) ∧ G.Adj (mid i,a) (tip i,a)) ∧
    (∀ j a, G.Adj (none,a) (aux j,a))
  let color := fun (G : SimpleGraph V) (c : V → Fin 3) =>
    (∀ a, c (none,a) = a) ∧ ∀ x y, G.Adj x y → c x ≠ c y
  let onto := fun (G : SimpleGraph V) => ∀ z : Fin n → Fin 3,
    ∃ c : V → Fin 3, color G c ∧ ∀ i, c (tip i,0) = z i
  let tests := (Finset.univ : Finset (Fin n → Finset (Fin 3))).filter
    (fun u => ∀ i, Odd (u i).card)
  let mass := fun (G : SimpleGraph V) (u : Fin n → Finset (Fin 3)) =>
    ((Finset.univ : Finset (V → Fin 3)).filter (fun c =>
      color G c ∧ ∀ i, c (tip i,0) ∈ u i)).card
  let failures := fun (G : SimpleGraph V) (k : Nat) =>
    (tests.filter (fun u => ¬ 2^k ∣ mass G u)).card
  (∀ G : SimpleGraph V, base G → onto G →
    failures G 1 ≤ 2^(n + min n h) ∧ ∀ k : Nat,
      failures G k ≤ 2^(n+h) * ((Finset.range k).sum (fun j => Nat.choose n j))) ∧
  ∃ G : SimpleGraph V, base G ∧ onto G ∧ failures G 1 = 2^(n + min n h) := by
  intro n h
  exact PEqualNP.Outside.L_meta_61231.finish n h
