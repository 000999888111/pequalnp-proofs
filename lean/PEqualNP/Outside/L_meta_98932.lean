import Mathlib
import PEqualNP.Defs.ReadOnceFormula
import PEqualNP.Defs.MetaComplexityLgpMono

namespace PEqualNP.Outside.L_meta_98932

open scoped List BigOperators
open PEqualNP.ReadOnceFormula PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private theorem triple_sublist (a b : ℕ) (p t : List ℕ) (h : a ∈ t) :
    [a,b,a] <+ p ++ (a :: b :: t) := by
  exact ((List.singleton_sublist.mpr h).cons_cons b |>.cons_cons a).trans
    (List.sublist_append_right _ _)

private theorem alternating_trim (color : ℕ → Bool) (p r : List ℕ) (a : ℕ)
    (hc : (p ++ a :: r).IsChain fun b c => color b ≠ color c) :
    ∃ s : List ℕ, s <+ p ++ (a :: r) ∧ s <+ p ++ r ∧
      (s.IsChain fun b c => color b ≠ color c) ∧ (p ++ a :: r).length ≤ s.length + 2 := by
  cases r with
  | nil =>
    exact ⟨p, List.sublist_append_left _ _, by simp, hc.left_of_append, by simp⟩
  | cons b r =>
    refine ⟨p ++ r, List.Sublist.append (List.Sublist.refl p) ?_,
      List.Sublist.append (List.Sublist.refl p) (List.sublist_cons_self _ _), ?_, by simp; omega⟩
    · exact (List.sublist_cons_self _ _).cons _
    obtain ⟨hp, habr, hcross⟩ := List.isChain_append.mp hc
    obtain ⟨hab, hbr⟩ := List.isChain_cons_cons.mp habr
    apply hp.append hbr.tail
    intro i hi j hj
    have hia := hcross i hi a (by simp)
    have hbj := (List.isChain_cons.mp hbr).1 j hj
    cases hi' : color i <;> cases ha' : color a <;> cases hb' : color b <;>
      cases hj' : color j <;> simp_all

private def GroupSeparation (color : ℕ → Bool) (l : List ℕ) : Prop :=
  ∀ a b, color a ≠ color b → [a,b,a] <+ l → b < a

private theorem min_not_repeat (color : ℕ → Bool) (l p r : List ℕ) (m : ℕ)
    (he : l = p ++ m :: r) (hmin : ∀ b ∈ l, m ≤ b)
    (hc : l.IsChain fun b c => color b ≠ color c) (hs : GroupSeparation color l) :
    m ∉ p ++ r := by
  have noLater : ∀ q t, l = q ++ m :: t → m ∉ t := by
    intro q t hqt hm
    cases t with
    | nil => simp at hm
    | cons b t =>
      have hc' : (m :: b :: t).IsChain (fun b c => color b ≠ color c) :=
        (hqt ▸ hc).right_of_append
      have hmb := hc'.rel
      have hmt : m ∈ t := (List.mem_cons.mp hm).resolve_left (fun h => hmb (congrArg color h))
      have hsub : [m,b,m] <+ l := hqt.symm ▸ triple_sublist m b q t hmt
      have hbl : b ∈ l := by simp [hqt]
      exact (Nat.not_lt_of_ge (hmin b hbl)) (hs m b hmb hsub)
  intro hm
  rcases List.mem_append.mp hm with hp | hr
  · obtain ⟨q, t, rfl⟩ := List.mem_iff_append.mp hp
    exact noLater q (t ++ m :: r) (by simp [he, List.append_assoc]) (by simp)
  · exact noLater p r he hr

private theorem alternating_group_bound (color : ℕ → Bool) (S : Finset ℕ) (l : List ℕ)
    (hmem : ∀ b ∈ l, b ∈ S) (hc : l.IsChain fun b c => color b ≠ color c)
    (hs : GroupSeparation color l) (hl : l ≠ []) : l.length + 1 ≤ 2 * S.card := by
  induction S using Finset.strongInductionOn generalizing l
  · rename_i S ih
    let T := l.toFinset
    have hT : T.Nonempty := by
      cases l with
      | nil => contradiction
      | cons a l => exact ⟨a, by simp [T]⟩
    let m := T.min' hT
    have hm : m ∈ l := List.mem_toFinset.mp (Finset.min'_mem T hT)
    have hmin : ∀ b ∈ l, m ≤ b := fun b hb => Finset.min'_le T b (List.mem_toFinset.mpr hb)
    obtain ⟨p, r, he⟩ := List.mem_iff_append.mp hm
    have hnr := min_not_repeat color l p r m he hmin hc hs
    obtain ⟨s, hsub, hsub', hc', hlen⟩ := alternating_trim color p r m (he ▸ hc)
    have hsub : s <+ l := he.symm ▸ hsub
    have hmS := hmem m hm
    have hmem' : ∀ b ∈ s, b ∈ S.erase m := by
      intro b hb
      exact Finset.mem_erase.mpr ⟨fun h => hnr (h ▸ hsub'.subset hb), hmem b (hsub.subset hb)⟩
    have hcard := Finset.card_erase_of_mem hmS
    have hlen : l.length ≤ s.length + 2 := he.symm ▸ hlen
    by_cases hsn : s = []
    · have hS : 0 < S.card := Finset.card_pos.mpr ⟨m, hmS⟩
      simp [hsn] at hlen
      cases hn : p ++ r with
      | nil =>
        have hzero : p.length + r.length = 0 := by
          simpa using congrArg List.length hn
        have hone : l.length = 1 := by simp [he]; omega
        omega
      | cons v t =>
        have hv : v ∈ p ++ r := by simp [hn]
        have hvne : v ≠ m := fun h => hnr (h ▸ hv)
        have hvS : v ∈ S := hmem v (by
          rw [he]
          simp only [List.mem_append, List.mem_cons] at hv ⊢
          exact hv.elim Or.inl (fun h => Or.inr (Or.inr h)))
        have ht : 0 < (S.erase m).card := Finset.card_pos.mpr
          ⟨v, Finset.mem_erase.mpr ⟨hvne, hvS⟩⟩
        omega
    · have hrec := ih (S.erase m) (Finset.erase_ssubset hmS) s hmem' hc'
        (fun a b hab h => hs a b hab (h.trans hsub)) hsn
      omega

private def sideFlip {ι : Type*} [DecidableEq ι] (p : ι → Bool) (i : ι) (y : ι → Bool) :=
  Function.update y i (!p i)

private theorem sideFlip_only {ι : Type*} [DecidableEq ι] (p y : ι → Bool) (i : ι) :
    ∀ j, j ≠ i → y j = sideFlip p i y j := by
  intro j hj
  simp [sideFlip, Function.update_of_ne hj]

private theorem sideFlip_swap {ι : Type*} [DecidableEq ι] (p y : ι → Bool) {i j : ι}
    (h : i ≠ j) : sideFlip p i (sideFlip p j y) = sideFlip p j (sideFlip p i y) := by
  exact (Function.update_comm h _ _ _).symm

private theorem flipped_order {ι : Type*} [DecidableEq ι] (p y : ι → Bool) (i : ι)
    (c : Bool) (hi : p i = c) :
    if c then sideFlip p i y ≤ y else y ≤ sideFlip p i y := by
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> intro j
  all_goals
    by_cases h : j = i
    · subst j; simp [sideFlip, hi]
    · simp [sideFlip, Function.update_of_ne h]

private theorem side_group_color {ι : Type*} [DecidableEq ι] (p : ι → Bool) (i : ι)
    (v out : (ι → Bool) → Bool) (hv : Monotone v)
    (hfactor : ∀ y z, (∀ j, j ≠ i → y j = z j) → v y = v z → out y = out z)
    (hflip : out p ≠ out (sideFlip p i p)) :
    v p = p i ∧ v (sideFlip p i p) = !p i := by
  have hdiff : v p ≠ v (sideFlip p i p) := fun h => hflip (hfactor _ _ (sideFlip_only p p i) h)
  have hord := flipped_order p p i (p i) rfl
  cases he : p i
  · have hle := hv (by simpa [he] using hord : p ≤ sideFlip p i p)
    cases hvp : v p <;> cases hvf : v (sideFlip p i p) <;> simp_all
    exact (by decide : ¬ (true ≤ false)) hle
  · have hle := hv (by simpa [he] using hord : sideFlip p i p ≤ p)
    cases hvp : v p <;> cases hvf : v (sideFlip p i p) <;> simp_all
    exact (by decide : ¬ (true ≤ false)) hle

private theorem side_group_separation {ι : Type*} [DecidableEq ι]
    (p : ι → Bool) (i j k : ι) (v out : (ι → Bool) → Bool) (hv : Monotone v)
    (hi : ∀ y z, (∀ a, a ≠ i → y a = z a) → v y = v z → out y = out z)
    (hk : ∀ y z, (∀ a, a ≠ k → y a = z a) → v y = v z → out y = out z)
    (hik : p i = p k) (hij : p i ≠ p j) (hkj : k ≠ j)
    (hofi : out p ≠ out (sideFlip p i p)) (hofk : out p ≠ out (sideFlip p k p))
    (hmix : out (sideFlip p j (sideFlip p i p)) ≠ out (sideFlip p j (sideFlip p k p))) :
    ∃ y : ι → Bool, v y ≠ v (sideFlip p j y) := by
  classical
  by_contra h'
  have h : ∀ u, v u = v (sideFlip p j u) := fun u =>
    Classical.byContradiction fun hu => h' ⟨u, hu⟩
  have hv1 := (side_group_color p i v out hv hi hofi).2
  have hv2 := (side_group_color p k v out hv hk hofk).2
  let y := sideFlip p j (sideFlip p i p)
  let z := sideFlip p j (sideFlip p k p)
  have hy : v y = !p i := (h (sideFlip p i p)).symm.trans hv1
  have hz : v z = !p i := (h (sideFlip p k p)).symm.trans (by simpa [hik] using hv2)
  let w := sideFlip p k y
  have hj' : i ≠ j := fun h => hij (congrArg p h)
  have hky : w = sideFlip p i z := by
    have hki : k ≠ i := by
      intro eq
      subst k
      exact hmix rfl
    calc
      w = sideFlip p j (sideFlip p k (sideFlip p i p)) := sideFlip_swap p _ hkj
      _ = sideFlip p j (sideFlip p i (sideFlip p k p)) := congrArg _ (sideFlip_swap p _ hki)
      _ = sideFlip p i z := sideFlip_swap p _ hj'.symm
  have hw : v w = !p i := by
    have hord := flipped_order p y k (p i) hik.symm
    change (if p i then w ≤ y else y ≤ w) at hord
    cases he : p i
    · have hle := hv (by simpa [he] using hord : y ≤ w)
      simp only [he, Bool.not_false] at hy ⊢
      cases hw : v w
      · rw [hy, hw] at hle
        exact ((by decide : ¬ (true ≤ false)) hle).elim
      · rfl
    · have hle := hv (by simpa [he] using hord : w ≤ y)
      simp only [he, Bool.not_true] at hy ⊢
      cases hw : v w
      · rfl
      · rw [hw, hy] at hle
        exact ((by decide : ¬ (true ≤ false)) hle).elim
  have hyw := hk y w (sideFlip_only p y k) (hy.trans hw.symm)
  have hzw := hi z w (by rw [hky]; exact sideFlip_only p z i) (hz.trans hw.symm)
  exact hmix (hyw.trans hzw.symm)

private theorem grouped_side_bound {ι : Type*} [DecidableEq ι]
    (r : List ι) (p : ι → Bool) (g : ι → ℕ) (S : Finset ℕ)
    (v : ℕ → (ι → Bool) → Bool) (out : Bool → (ι → Bool) → Bool)
    (hr : r ≠ []) (hchain : r.IsChain fun i j => p i ≠ p j)
    (hmem : ∀ i ∈ r, g i ∈ S) (hv : ∀ a, Monotone (v a))
    (hfact : ∀ i ∈ r, ∀ c y z, (∀ k, k ≠ i → y k = z k) →
      v (g i) y = v (g i) z → out c y = out c z)
    (hfirst : ∀ j ∈ r, ∀ a ∈ S, (∃ y, v a y ≠ v a (sideFlip p j y)) → g j ≤ a)
    (hsingle : ∀ i ∈ r, out (p i) p ≠ out (p i) (sideFlip p i p))
    (hmixed : ∀ i j k, [i, j, k] <+ r → p i = p k → p i ≠ p j →
      out (p i) (sideFlip p j (sideFlip p i p)) ≠ out (p i) (sideFlip p j (sideFlip p k p))) :
    r.length + 1 ≤ 2 * S.card := by
  let color := fun a => v a p
  have hcolor : ∀ i ∈ r, color (g i) = p i := fun i hi =>
    (side_group_color p i (v (g i)) (out (p i)) (hv _) (hfact i hi _) (hsingle i hi)).1
  have hmap : (r.map g).IsChain (fun a b => color a ≠ color b) := by
    apply (List.isChain_map g).mpr
    exact hchain.imp_of_mem_imp (fun i j hi hj h => by rwa [hcolor i hi, hcolor j hj])
  have hsep : GroupSeparation color (r.map g) := by
    intro a b hab hsub
    obtain ⟨s, hs, he⟩ := List.sublist_map_iff.mp hsub
    rcases s with _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | ⟨e, t⟩⟩⟩⟩ <;> simp at he
    obtain ⟨hi', hj', hk'⟩ := he
    have hi := hi'.symm
    have hj := hj'.symm
    have hk := hk'.symm
    have hir := hs.subset (by simp : i ∈ [i,j,k])
    have hjr := hs.subset (by simp : j ∈ [i,j,k])
    have hkr := hs.subset (by simp : k ∈ [i,j,k])
    have hci := hcolor i hir
    have hcj := hcolor j hjr
    have hck := hcolor k hkr
    rw [hi] at hci
    rw [hj] at hcj
    rw [hk] at hck
    have hik := hci.symm.trans hck
    have hij : p i ≠ p j := by simpa [hci, hcj] using hab
    have hkj : k ≠ j := by
      intro h
      subst k
      exact hij hik
    have hfki : out (p i) p ≠ out (p i) (sideFlip p k p) := by
      rw [hik]
      exact hsingle k hkr
    have hx := side_group_separation p i j k (v a) (out (p i)) (hv a)
      (by simpa only [hi] using hfact i hir (p i))
      (by simpa only [hk] using hfact k hkr (p i))
      hik hij hkj (hsingle i hir) hfki (hmixed i j k hs hik hij)
    have hma : a ∈ S := hi ▸ hmem i hir
    have hle := hfirst j hjr a hma hx
    rw [hj] at hle
    exact lt_of_le_of_ne hle (fun h => hab (congrArg color h.symm))
  have hm : ∀ a ∈ r.map g, a ∈ S := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact hmem i hi
  simpa using alternating_group_bound color S (r.map g) hm hmap hsep (by simpa using hr)

/-- Increasing wire edges; the two labels give distinct terminal arcs even if they read
    the same wire. -/
structure SplitGraph (n m : ℕ) where
  terminal : Bool → ℕ
  parents : ℕ → Finset ℕ
  parent_lt : ∀ {u v}, u ∈ parents v → u < v
  parent_gate : ∀ {u v}, u ∈ parents v → n ≤ v

inductive WirePath (E : ℕ → ℕ → Prop) : ℕ → ℕ → Prop
  | refl (u) : WirePath E u u
  | cons {u v w} : E u v → WirePath E v w → WirePath E u w

namespace WirePath

variable {E F : ℕ → ℕ → Prop} {u v w : ℕ}

theorem mono (h : WirePath E u v) (hef : ∀ {a b}, E a b → F a b) : WirePath F u v := by
  induction h with
  | refl u => exact .refl u
  | cons he _ ih => exact .cons (hef he) ih

theorem trans (h : WirePath E u v) : ∀ t : ℕ, WirePath E v t → WirePath E u t := by
  induction h with
  | refl _ => exact fun _ h' => h'
  | cons he _ ih => exact fun w h' => .cons he (ih w h')

theorem snoc (h : WirePath E u v) (he : E v w) : WirePath E u w :=
  h.trans w (.cons he (.refl w))

theorem le (h : WirePath E u v) (he : ∀ {a b}, E a b → a < b) : u ≤ v := by
  induction h with
  | refl u => exact Nat.le_refl u
  | cons hab _ ih => exact (Nat.le_of_lt (he hab)).trans ih

theorem first (h : WirePath E u v) : u = v ∨ ∃ a, E u a ∧ WirePath E a v := by
  cases h with
  | refl u => exact Or.inl rfl
  | cons he ht => exact Or.inr ⟨_, he, ht⟩

end WirePath

namespace SplitGraph

variable {n m : ℕ} (G : SplitGraph n m)

abbrev Reach (u v : ℕ) : Prop := WirePath (fun a b => a ∈ G.parents b) u v

noncomputable def active : Finset ℕ := by
  classical
  exact (Finset.range (n + m)).filter fun u => ∃ b : Bool, G.Reach u (G.terminal b)

theorem mem_active {u : ℕ} : u ∈ G.active ↔
    u < n + m ∧ ∃ b : Bool, G.Reach u (G.terminal b) := by
  classical
  simp [active]

noncomputable def outgoing (u : ℕ) : Finset ℕ := G.active.filter fun v => u ∈ G.parents v

theorem mem_outgoing {u v : ℕ} : v ∈ G.outgoing u ↔ v ∈ G.active ∧ u ∈ G.parents v := by
  simp [outgoing]

noncomputable def degree (u : ℕ) : ℕ := (G.outgoing u).card + (if u = G.terminal false then 1 else 0) +
  (if u = G.terminal true then 1 else 0)

noncomputable def splits : Finset ℕ := G.active.filter fun u => 2 ≤ G.degree u

theorem mem_splits {u : ℕ} : u ∈ G.splits ↔ u ∈ G.active ∧ 2 ≤ G.degree u := by
  simp [splits]

private theorem active_parent {u v : ℕ} (hv : v ∈ G.active) (he : u ∈ G.parents v) :
    u ∈ G.active := by
  obtain ⟨hv', b, hp⟩ := G.mem_active.mp hv
  exact G.mem_active.mpr ⟨(G.parent_lt he).trans hv', b, .cons he hp⟩

private theorem outgoing_of_reach {u v : ℕ} {b : Bool} (he : u ∈ G.parents v)
    (hpath : G.Reach v (G.terminal b)) (hb : G.terminal b < n + m) : v ∈ G.outgoing u :=
  G.mem_outgoing.mpr ⟨G.mem_active.mpr ⟨(hpath.le G.parent_lt).trans_lt hb, b, hpath⟩, he⟩

private theorem degree_pos (hterm : ∀ b, G.terminal b < n + m) {u : ℕ}
    (hu : u ∈ G.active) : 0 < G.degree u := by
  obtain ⟨_, b, hp⟩ := G.mem_active.mp hu
  rcases hp.first with heq | ⟨v, he, htail⟩
  · cases b
    · rw [degree, ite_eq_left heq]
      omega
    · rw [degree, ite_eq_left heq]
      omega
  · have hcard := Finset.card_pos.mpr ⟨v, G.outgoing_of_reach he htail (hterm b)⟩
    unfold degree
    omega

/-- Cardinality is the sum of the membership indicators on the containing set. -/
private theorem filter_card_sum (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ a ∈ s, if p a then 1 else 0 := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem sum_outgoing : (∑ u ∈ G.active, (G.outgoing u).card) =
    ∑ v ∈ G.active, (G.parents v).card := by
  simp only [outgoing, filter_card_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  rw [← filter_card_sum G.active (fun u => u ∈ G.parents v)]
  congr 1
  ext u
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨G.active_parent hv h, h⟩⟩

private theorem sum_terminal_le (b : Bool) :
    (∑ u ∈ G.active, if u = G.terminal b then 1 else 0) ≤ 1 := by
  rw [← filter_card_sum G.active (fun u => u = G.terminal b)]
  apply Finset.card_le_one.mpr
  intro a ha c hc
  exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hc).2.symm

private theorem active_gates_bound : (G.active.filter fun u => n ≤ u).card ≤ m := by
  calc
    (G.active.filter fun u => n ≤ u).card ≤ (Finset.Ico n (n+m)).card := by
      apply Finset.card_le_card
      intro u hu
      obtain ⟨ha, hn⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_Ico.mpr ⟨hn, (G.mem_active.mp ha).1⟩
    _ = m := by simp

/-- The active wires consume one outgoing arc each, and split wires consume one more.
    Every retained gate can supply at most two such arcs to its parents. -/
theorem split_card_le (hterm : ∀ b, G.terminal b < n + m)
    (hinputs : ∀ i < n, i ∈ G.active)
    (hfanin : ∀ u ∈ G.active, (G.parents u).card ≤ 2) : n + G.splits.card ≤ m + 2 := by
  classical
  let gates := G.active.filter fun u => n ≤ u
  have hgates : gates.card ≤ m := G.active_gates_bound
  have hparts : n + gates.card = G.active.card := by
    have he : (G.active.filter fun u => ¬ n ≤ u) = Finset.range n := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_range, Nat.not_le]
      exact ⟨And.right, fun hu => ⟨hinputs u hu, hu⟩⟩
    have hh := Finset.card_filter_add_card_filter_not (s := G.active) (fun u => n ≤ u)
    rw [he, Finset.card_range] at hh
    simpa [gates, Nat.add_comm] using hh
  have hlower : G.active.card + G.splits.card ≤ ∑ u ∈ G.active, G.degree u := by
    rw [splits, filter_card_sum G.active (fun u => 2 ≤ G.degree u),
      Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u hu
    have hpos := G.degree_pos hterm hu
    split <;> omega
  have hparents : (∑ u ∈ G.active, (G.parents u).card) ≤ 2 * gates.card := by
    calc
      _ ≤ ∑ u ∈ G.active, if n ≤ u then 2 else 0 := by
        apply Finset.sum_le_sum
        intro u hu
        by_cases hnu : n ≤ u
        · simpa [hnu] using hfanin u hu
        · have he : G.parents u = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            exact fun a ha => hnu (G.parent_gate ha)
          simp [hnu, he]
      _ = _ := by rw [← Finset.sum_filter]; simp [gates, Nat.mul_comm]
  have hupper : (∑ u ∈ G.active, G.degree u) ≤ 2 * gates.card + 2 := by
    simp only [degree, Finset.sum_add_distrib, G.sum_outgoing]
    have h0 := G.sum_terminal_le false
    have h1 := G.sum_terminal_le true
    omega
  omega

/-- A path prior to its first split; every pre-split wire has a unique outgoing arc. -/
inductive Trunk : ℕ → ℕ → Prop
  | stop (u) : Trunk u u
  | next {u v w} : v ∈ G.outgoing u → G.degree u < 2 → Trunk v w → Trunk u w

private theorem outgoing_unique {u v z : ℕ} (hv : v ∈ G.outgoing u)
    (hz : z ∈ G.outgoing u) (hs : G.degree u < 2) : z = v := by
  have hcard : (G.outgoing u).card ≤ 1 := by
    unfold degree at hs
    omega
  exact Finset.card_le_one.mp hcard z hz v hv

private theorem ne_terminal_of_outgoing {u v : ℕ} (hv : v ∈ G.outgoing u)
    (hs : G.degree u < 2) (b : Bool) : u ≠ G.terminal b := by
  intro heq
  have hpos := Finset.card_pos.mpr ⟨v, hv⟩
  cases b
  · rw [degree, ite_eq_left heq] at hs
    omega
  · rw [degree, ite_eq_left heq] at hs
    omega

private theorem reach_after_unique {u v : ℕ} {b : Bool} (hv : v ∈ G.outgoing u)
    (hs : G.degree u < 2) (hb : G.terminal b < n + m)
    (hp : G.Reach u (G.terminal b)) : G.Reach v (G.terminal b) := by
  rcases hp.first with heq | ⟨w, he, ht⟩
  · exact (G.ne_terminal_of_outgoing hv hs b heq).elim
  · have hw := G.outgoing_of_reach he ht hb
    rwa [G.outgoing_unique hv hw hs] at ht

theorem exists_trunk {i : ℕ} (hterm : ∀ b, G.terminal b < n + m)
    (hmain : G.Reach i (G.terminal false)) (htap : G.Reach i (G.terminal true)) :
    ∃ w ∈ G.splits, G.Trunk i w := by
  have go : ∀ k i, n + m - i = k → G.Reach i (G.terminal false) →
      G.Reach i (G.terminal true) → ∃ w ∈ G.splits, G.Trunk i w := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hk hm ht
      have hi : i ∈ G.active := G.mem_active.mpr ⟨(hm.le G.parent_lt).trans_lt (hterm false), false, hm⟩
      by_cases hs : i ∈ G.splits
      · exact ⟨i, hs, .stop i⟩
      have hsmall : G.degree i < 2 := by
        by_contra! hn
        exact hs (G.mem_splits.mpr ⟨hi, hn⟩)
      have hnext : ∃ v, v ∈ G.outgoing i := by
        rcases hm.first with heq | ⟨v, he, hp⟩
        · rcases ht.first with heq' | ⟨v, he, hp⟩
          · rw [degree, ite_eq_left heq, ite_eq_left heq'] at hsmall
            omega
          · exact ⟨v, G.outgoing_of_reach he hp (hterm true)⟩
        · exact ⟨v, G.outgoing_of_reach he hp (hterm false)⟩
      obtain ⟨v, hv⟩ := hnext
      obtain ⟨hva, hve⟩ := G.mem_outgoing.mp hv
      have hi' := G.parent_lt hve
      have hv' := (G.mem_active.mp hva).1
      obtain ⟨w, hw, htail⟩ := ih (n + m - v) (by omega) v rfl
        (G.reach_after_unique hv hsmall (hterm false) hm)
        (G.reach_after_unique hv hsmall (hterm true) ht)
      exact ⟨w, hw, .next hv hsmall htail⟩
  exact go _ i rfl hmain htap

theorem Trunk.le_split {i w : ℕ} (ht : G.Trunk i w) :
    ∀ {u : ℕ}, G.Reach i u → u ∈ G.splits → w ≤ u := by
  induction ht with
  | stop i =>
    intro u hp hu
    exact hp.le G.parent_lt
  | @next i j w hj hs ht ih =>
    intro u hp hu
    rcases hp.first with heq | ⟨v, he, hp'⟩
    · subst u
      exact (Nat.not_lt_of_ge (G.mem_splits.mp hu).2 hs).elim
    · obtain ⟨hua, b, hb⟩ := G.mem_active.mp (G.mem_splits.mp hu).1
      have ha : v ∈ G.active := G.mem_active.mpr
        ⟨(hp'.le G.parent_lt).trans_lt hua, b, hp'.trans _ hb⟩
      have hev : v = j := G.outgoing_unique hj (G.mem_outgoing.mpr ⟨ha, he⟩) hs
      subst v
      exact ih hp' hu

theorem Trunk.through_terminal {i w : ℕ} {b : Bool} {P : ℕ → Prop}
    (ht : G.Trunk i w) (hb : G.terminal b < n + m)
    (hp : WirePath (fun u v => u ∈ G.parents v ∧ P u) i (G.terminal b))
    (hend : P (G.terminal b)) : P w := by
  revert hp
  induction ht with
  | stop i =>
    intro hp
    rcases hp.first with heq | ⟨v, he, _⟩
    · exact heq.symm ▸ hend
    · exact he.2
  | @next i j w hj hs ht ih =>
    intro hp
    rcases hp.first with heq | ⟨v, he, hp'⟩
    · exact (G.ne_terminal_of_outgoing hj hs b heq).elim
    · have hr : G.Reach v (G.terminal b) := hp'.mono (fun h => h.1)
      have hev : v = j := G.outgoing_unique hj (G.outgoing_of_reach he.1 hr hb) hs
      subst v
      exact ih hp'

end SplitGraph

private def splitGate (C : Circuit) (n v : ℕ) : Option Gate :=
  if n ≤ v then C.gates[v - n]? else none

/-- A gate reads only earlier wires; repetitions of one wire are one arc. -/
def circuitSplitGraph (C : Circuit) (n tap : ℕ) : SplitGraph n C.size where
  terminal b := if b then tap else C.output
  parents v := match splitGate C n v with
    | none => ∅
    | some g => (g.inputs.filter fun u => u < v).toFinset
  parent_lt := by
    intro u v h
    change u ∈ (match splitGate C n v with
      | none => ∅
      | some g => (g.inputs.filter fun a => a < v).toFinset) at h
    split at h
    · simp at h
    · exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp h)).2
  parent_gate := by
    intro u v h
    by_contra hn
    change u ∈ (match splitGate C n v with
      | none => ∅
      | some g => (g.inputs.filter fun a => a < v).toFinset) at h
    simp [splitGate, hn] at h

def splitWire (C : Circuit) {n : ℕ} (y : Fin n → Bool) (u : ℕ) : Bool :=
  (C.wires (List.ofFn y)).getD u false

def ChangesOnly {n : ℕ} (i : Fin n) (y z : Fin n → Bool) : Prop :=
  ∀ j, j ≠ i → y j = z j

def SplitEssential (C : Circuit) {n : ℕ} (i : Fin n) (u : ℕ) : Prop :=
  ∃ y z : Fin n → Bool, ChangesOnly i y z ∧ splitWire C y u ≠ splitWire C z u

private def splitStep (l : List Bool) (g : Gate) : List Bool :=
  l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]

private def splitRun (gs : List Gate) (l : List Bool) : List Bool := gs.foldl splitStep l

private theorem splitStep_length (l : List Bool) (g : Gate) :
    (splitStep l g).length = l.length + 1 := by simp [splitStep]

private theorem splitRun_length (gs : List Gate) (l : List Bool) :
    (splitRun gs l).length = l.length + gs.length := by
  induction gs generalizing l with
  | nil => simp [splitRun]
  | cons g gs ih =>
    change (splitRun gs (splitStep l g)).length = l.length + (g :: gs).length
    rw [ih, splitStep_length, List.length_cons]
    omega

private theorem splitRun_old (gs : List Gate) (l : List Bool) (i : ℕ) (hi : i < l.length) :
    (splitRun gs l).getD i false = l.getD i false := by
  induction gs generalizing l with
  | nil => rfl
  | cons g gs ih =>
    change (splitRun gs (splitStep l g)).getD i false = _
    rw [ih (splitStep l g) (by rw [splitStep_length]; omega)]
    exact List.getD_append _ _ _ _ hi

private theorem splitRun_gate (gs : List Gate) (l : List Bool) (j : ℕ) (g : Gate)
    (hj : gs[j]? = some g) :
    (splitRun gs l).getD (l.length + j) false =
    g.op.eval (g.inputs.map fun i => if i < l.length + j then (splitRun gs l).getD i false else false) := by
  induction gs generalizing l j with
  | nil => simp at hj
  | cons a gs ih =>
    cases j with
    | zero =>
      have hga : a = g := by simpa using hj
      subst a
      simp only [Nat.add_zero]
      change (splitRun gs (splitStep l g)).getD l.length false = _
      rw [splitRun_old _ _ _ (by rw [splitStep_length]; omega)]
      change (l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]).getD l.length false = _
      rw [List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self, List.getD_cons_zero]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < l.length
      · rw [ite_eq_left hi]
        exact (splitRun_old (g :: gs) l i hi).symm
      · rw [ite_eq_right hi]
        exact List.getD_eq_default _ _ (Nat.le_of_not_gt hi)
    | succ j =>
      have hj' : gs[j]? = some g := by simpa using hj
      have he : (splitStep l a).length + j = l.length + j.succ := by
        rw [splitStep_length]; omega
      simpa only [he, splitRun, List.foldl_cons] using ih (splitStep l a) j hj'

theorem splitWire_oob {C : Circuit} {n u : ℕ} (y : Fin n → Bool)
    (hu : n + C.size ≤ u) : splitWire C y u = false := by
  change (splitRun C.gates (List.ofFn y)).getD u false = false
  exact List.getD_eq_default _ _ (by simpa [splitRun_length, Circuit.size] using hu)

theorem splitWire_lt {C : Circuit} {n u : ℕ} {y z : Fin n → Bool}
    (h : splitWire C y u ≠ splitWire C z u) : u < n + C.size := by
  by_contra! hu
  exact h ((splitWire_oob y hu).trans (splitWire_oob z hu).symm)

theorem splitWire_input (C : Circuit) {n : ℕ} (y : Fin n → Bool) (i : Fin n) :
    splitWire C y i = y i := by
  have hi : i.val < (List.ofFn y).length := by simpa using i.isLt
  change (splitRun C.gates (List.ofFn y)).getD i false = y i
  rw [splitRun_old _ _ _ hi, List.getD_eq_getElem _ _ hi]
  simp

theorem splitWire_gate {C : Circuit} {n u : ℕ} {y : Fin n → Bool} {g : Gate}
    (hnu : n ≤ u) (hg : C.gates[u - n]? = some g) :
    splitWire C y u = g.op.eval (g.inputs.map fun i => if i < u then splitWire C y i else false) := by
  have he : (List.ofFn y).length + (u - n) = u := by
    simp only [List.length_ofFn]
    omega
  change (splitRun C.gates (List.ofFn y)).getD u false =
    g.op.eval (g.inputs.map fun i =>
      if i < u then (splitRun C.gates (List.ofFn y)).getD i false else false)
  simpa only [he] using splitRun_gate C.gates (List.ofFn y) (u - n) g hg

theorem splitGate_valid {C : Circuit} {n u : ℕ} (hnu : n ≤ u) (hu : u < n + C.size) :
    ∃ g ∈ C.gates, C.gates[u - n]? = some g := by
  have hidx : u - n < C.gates.length := by unfold Circuit.size at hu; omega
  exact ⟨C.gates[u - n], List.getElem_mem _, List.getElem?_eq_getElem hidx⟩

private theorem circuit_parents_some {C : Circuit} {n tap u : ℕ} {g : Gate}
    (hnu : n ≤ u) (hg : C.gates[u - n]? = some g) :
    (circuitSplitGraph C n tap).parents u = (g.inputs.filter fun i => i < u).toFinset := by
  simp [circuitSplitGraph, splitGate, hnu, hg]

private theorem circuit_fanin {C : Circuit} {n tap u : ℕ} (hC : Monotone2 C)
    (hu : u < n + C.size) : ((circuitSplitGraph C n tap).parents u).card ≤ 2 := by
  by_cases hnu : n ≤ u
  · obtain ⟨g, hmem, hg⟩ := splitGate_valid hnu hu
    rw [circuit_parents_some hnu hg]
    calc
      _ ≤ (g.inputs.filter fun i => i < u).length := List.toFinset_card_le _
      _ ≤ g.inputs.length := List.length_filter_le _ _
      _ ≤ 2 := (hC g hmem).2
  · simp [circuitSplitGraph, splitGate, hnu]

private theorem circuit_gate_congr {C : Circuit} {n tap u : ℕ} {y z : Fin n → Bool}
    (hnu : n ≤ u) (hu : u < n + C.size)
    (h : ∀ a ∈ (circuitSplitGraph C n tap).parents u, splitWire C y a = splitWire C z a) :
    splitWire C y u = splitWire C z u := by
  obtain ⟨g, _, hg⟩ := splitGate_valid hnu hu
  rw [splitWire_gate (y := y) hnu hg, splitWire_gate (y := z) hnu hg]
  congr 1
  apply List.map_congr_left
  intro a ha
  by_cases hlt : a < u
  · simp only [ite_eq_left hlt]
    apply h a
    rw [circuit_parents_some hnu hg]
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ha, decide_eq_true hlt⟩)
  · simp [hlt]

private theorem circuit_change_path (C : Circuit) {n : ℕ} (tap : ℕ) {i : Fin n}
    {y z : Fin n → Bool} (honly : ChangesOnly i y z) (u : ℕ)
    (hchange : splitWire C y u ≠ splitWire C z u) :
    WirePath (fun a b => a ∈ (circuitSplitGraph C n tap).parents b ∧
      splitWire C y a ≠ splitWire C z a) i u := by
  revert hchange
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hchange
    by_cases hi : u < n
    · let j : Fin n := ⟨u, hi⟩
      have hj : j = i := by
        by_contra hne
        apply hchange
        change splitWire C y j = splitWire C z j
        rw [splitWire_input, splitWire_input]
        exact honly j hne
      have he : u = i.val := congrArg Fin.val hj
      subst u
      exact .refl _
    · classical
      have hh : ∃ a ∈ (circuitSplitGraph C n tap).parents u,
          splitWire C y a ≠ splitWire C z a := by
        by_contra! hc
        exact hchange (circuit_gate_congr (Nat.le_of_not_gt hi) (splitWire_lt hchange) hc)
      obtain ⟨a, hpar, hneq⟩ := hh
      exact (ih a ((circuitSplitGraph C n tap).parent_lt hpar) hneq).snoc ⟨hpar, hneq⟩

private theorem circuit_essential_reach {C : Circuit} {n tap : ℕ} {i : Fin n} {u : ℕ}
    (h : SplitEssential C i u) : u < n + C.size ∧ (circuitSplitGraph C n tap).Reach i u := by
  obtain ⟨y, z, honly, hdiff⟩ := h
  exact ⟨splitWire_lt hdiff, (circuit_change_path C tap honly u hdiff).mono (fun e => e.1)⟩

/-- A concrete bound using global essentiality for the main output. -/
theorem circuit_split_card_le {C : Circuit} {n tap : ℕ} (hC : Monotone2 C) (hn : 0 < n)
    (htap : tap < n + C.size) (hm : ∀ i : Fin n, SplitEssential C i C.output) :
    n + (circuitSplitGraph C n tap).splits.card ≤ C.size + 2 := by
  let G := circuitSplitGraph C n tap
  apply G.split_card_le
  · intro b
    cases b
    · exact (circuit_essential_reach (tap := tap) (hm ⟨0, hn⟩)).1
    · exact htap
  · intro i hi
    have hr : G.Reach i (G.terminal false) :=
      (circuit_essential_reach (tap := tap) (hm ⟨i, hi⟩)).2
    exact G.mem_active.mpr ⟨by omega, false, hr⟩
  · intro u hu
    exact circuit_fanin hC (G.mem_active.mp hu).1

/-- A variable essential at both terminals has a split group. Every changed terminal
    factors through that group's changed value, and any changed split is no earlier. -/
theorem circuit_first_split {C : Circuit} {n tap : ℕ} (i : Fin n)
    (hm : SplitEssential C i C.output) (ht : SplitEssential C i tap) :
    ∃ w ∈ (circuitSplitGraph C n tap).splits,
      (∀ y z, ChangesOnly i y z → ∀ b : Bool,
        splitWire C y ((circuitSplitGraph C n tap).terminal b) ≠
          splitWire C z ((circuitSplitGraph C n tap).terminal b) →
        splitWire C y w ≠ splitWire C z w) ∧
      (∀ u ∈ (circuitSplitGraph C n tap).splits, SplitEssential C i u → w ≤ u) := by
  let G := circuitSplitGraph C n tap
  obtain ⟨hmain, hmainPath⟩ := circuit_essential_reach (tap := tap) hm
  obtain ⟨htap, htapPath⟩ := circuit_essential_reach (tap := tap) ht
  have hterm (b : Bool) : G.terminal b < n + C.size := by
    cases b
    · exact hmain
    · exact htap
  obtain ⟨w, hw, htr⟩ := G.exists_trunk hterm hmainPath htapPath
  refine ⟨w, hw, ?_, ?_⟩
  · intro y z honly b hdiff
    exact SplitGraph.Trunk.through_terminal G htr (hterm b)
      (circuit_change_path C tap honly _ hdiff) hdiff
  · intro u hu hdiff
    exact SplitGraph.Trunk.le_split G htr (circuit_essential_reach (tap := tap) hdiff).2 hu

section FormulaTestConstruction

variable {n : ℕ}

/-- Neutral side input of a formula operation. Its complement is the canalizing input. -/
def testNeutral : Op → Bool
  | .and => true
  | .or => false

def testOp : Op → Bool → Bool → Bool
  | .and, a, b => a && b
  | .or, a, b => a || b

private theorem testOp_right (o : Op) (a b : Bool) :
    testOp o a b = if b = testNeutral o then a else !testNeutral o := by
  cases o <;> cases a <;> cases b <;> decide

private theorem testOp_comm (o : Op) (a b : Bool) : testOp o a b = testOp o b a := by
  cases o <;> cases a <;> cases b <;> rfl

private theorem testEval_node (o : Op) (l r : Formula n) (z : Fin n → Bool) :
    (Formula.node o l r).eval z = testOp o (l.eval z) (r.eval z) := by
  cases o <;> rfl

private theorem testEval_agree (φ : Formula n) (y z : Fin n → Bool)
    (h : ∀ i ∈ φ.leaves, y i = z i) : φ.eval y = φ.eval z := by
  induction φ with
  | leaf i => exact h i (by simp [Formula.leaves])
  | node o l r ihl ihr =>
    simp only [testEval_node]
    rw [ihl (fun i hi => h i (List.mem_append_left _ hi)),
      ihr (fun i hi => h i (List.mem_append_right _ hi))]

private theorem testLeaves_ne_nil (φ : Formula n) : φ.leaves ≠ [] := by
  induction φ with
  | leaf => simp [Formula.leaves]
  | node o l r ihl ihr => simp [Formula.leaves, ihl]

private theorem testEval_const (φ : Formula n) (b : Bool) : φ.eval (fun _ => b) = b := by
  induction φ with
  | leaf => rfl
  | node o l r ihl ihr =>
    rw [testEval_node, ihl, ihr]
    cases o <;> cases b <;> rfl

private def blendTests (s : List (Fin n)) (a b : Fin n → Bool) : Fin n → Bool :=
  fun i => if i ∈ s then a i else b i

private theorem isolate_join {l r : Formula n} {x : Fin n} (o : Op)
    (hd : l.leaves.Disjoint r.leaves) (hx : x ∈ l.leaves)
    (a : Fin n → Bool)
    (ha : ∀ z : Fin n → Bool, (∀ i ∈ l.leaves, i ≠ x → z i = a i) → l.eval z = z x) :
    ∃ b : Fin n → Bool, ∀ z : Fin n → Bool,
      (∀ i, (i ∈ l.leaves ∨ i ∈ r.leaves) → i ≠ x → z i = b i) →
      testOp o (l.eval z) (r.eval z) = z x := by
  refine ⟨blendTests l.leaves a (fun _ => testNeutral o), ?_⟩
  intro z hz
  have hl : l.eval z = z x := ha z (fun i hi hix => by
    simpa [blendTests, hi] using hz i (Or.inl hi) hix)
  have hr : r.eval z = testNeutral o := by
    rw [← testEval_const r (testNeutral o)]
    apply testEval_agree
    intro i hi
    have hil : i ∉ l.leaves := fun hh => List.disjoint_left.mp hd hh hi
    have hix : i ≠ x := by
      intro e
      subst i
      exact hil hx
    simpa [blendTests, hil] using hz i (Or.inr hi) hix
  rw [hl, hr, testOp_right, if_pos rfl]

/-- Fix all leaves except `x` so that the formula becomes exactly `x`. -/
theorem formula_isolate (φ : Formula n) (x : Fin n) (hn : φ.leaves.Nodup)
    (hx : x ∈ φ.leaves) :
    ∃ a : Fin n → Bool, ∀ z : Fin n → Bool,
      (∀ i ∈ φ.leaves, i ≠ x → z i = a i) → φ.eval z = z x := by
  induction φ with
  | leaf i =>
    have he : x = i := by simpa [Formula.leaves] using hx
    subst i
    exact ⟨fun _ => false, fun _ _ => rfl⟩
  | node o l r ihl ihr =>
    simp only [Formula.leaves, List.mem_append] at hx
    have hs := List.nodup_append'.mp hn
    rcases hx with hxl | hxr
    · obtain ⟨a, ha⟩ := ihl hs.1 hxl
      obtain ⟨b, hb⟩ := isolate_join o hs.2.2 hxl a ha
      refine ⟨b, fun z hz => ?_⟩
      rw [testEval_node]
      exact hb z (fun i hi => hz i (List.mem_append.mpr hi))
    · obtain ⟨a, ha⟩ := ihr hs.2.1 hxr
      obtain ⟨b, hb⟩ := isolate_join o hs.2.2.symm hxr a ha
      refine ⟨b, fun z hz => ?_⟩
      rw [testEval_node, testOp_comm]
      exact hb z (fun i hi => hz i (List.mem_append.mpr hi.symm))

private theorem formula_readOnce_nodup {φ : Formula n} (hr : ReadOnce φ) : φ.leaves.Nodup :=
  List.nodup_iff_count_le_one.mpr (fun i => (hr i).le)

/-- Every input in the ambient `Fin n` is essential, not just the representatives. -/
theorem formula_depends_of_readOnce (φ : Formula n) (hr : ReadOnce φ) (x : Fin n) :
    Depends φ x := by
  have hx : x ∈ φ.leaves := List.count_pos_iff.mp (by rw [hr x]; decide)
  obtain ⟨a, ha⟩ := formula_isolate φ x (formula_readOnce_nodup hr) hx
  refine ⟨a, ?_⟩
  have h (b : Bool) : φ.eval (Function.update a x b) = b := by
    rw [ha _ (fun i _ hi => Function.update_of_ne hi _ _), Function.update_self]
  rw [h false, h true]
  decide

def runFormulaSteps (steps : List (Op × Fin n)) (z : Fin n → Bool) (b : Bool) : Bool :=
  steps.foldl (fun v s => testOp s.1 v (z s.2)) b

/-- One independently controllable representative per unmerged path entry, bottom first. -/
structure RawFormulaTests (φ : Formula n) (x : Fin n) where
  point : Fin n → Bool
  steps : List (Op × Fin n)
  path_eq : steps.map Prod.fst = φ.path x
  supported : ∀ s ∈ steps, s.2 ∈ φ.leaves
  separated : (x :: steps.map Prod.snd).Nodup
  neutral : ∀ s ∈ steps, point s.2 = testNeutral s.1
  eval_eq : ∀ z : Fin n → Bool,
    (∀ i ∈ φ.leaves, i ≠ x → i ∉ steps.map Prod.snd → z i = point i) →
    φ.eval z = runFormulaSteps steps z (z x)

private theorem formulaTests_join {φ l r : Formula n} {x : Fin n} (o : Op)
    (hx : x ∈ l.leaves) (hd : l.leaves.Disjoint r.leaves) (hr : r.leaves.Nodup)
    (hm : ∀ i, i ∈ φ.leaves ↔ i ∈ l.leaves ∨ i ∈ r.leaves)
    (hp : φ.path x = l.path x ++ [o])
    (he : ∀ z, φ.eval z = testOp o (l.eval z) (r.eval z))
    (s : RawFormulaTests l x) : Nonempty (RawFormulaTests φ x) := by
  have hn : r.leaves ≠ [] := testLeaves_ne_nil r
  obtain ⟨j, hj⟩ : ∃ j, j ∈ r.leaves := by
    cases h : r.leaves with
    | nil => exact (hn h).elim
    | cons j t => exact ⟨j, by simp [h]⟩
  obtain ⟨a, ha⟩ := formula_isolate r j hr hj
  let q := blendTests l.leaves s.point (Function.update a j (testNeutral o))
  have hjl : j ∉ l.leaves := fun h => List.disjoint_left.mp hd h hj
  have hxl : x ∉ r.leaves := List.disjoint_left.mp hd hx
  have hside : ∀ i ∈ r.leaves, i ∉ s.steps.map Prod.snd := by
    intro i hi him
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp him
    exact List.disjoint_left.mp hd (s.supported t ht) hi
  refine ⟨⟨q, s.steps ++ [(o, j)], ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [s.path_eq, hp]
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact (hm _).2 (Or.inl (s.supported t ht))
    · have h : t = (o, j) := List.mem_singleton.mp ht
      subst t
      exact (hm _).2 (Or.inr hj)
  · simp only [List.map_append, List.map_cons, List.map_nil, Prod.snd]
    rw [← List.cons_append, List.nodup_append']
    refine ⟨s.separated, by simp, ?_⟩
    apply List.disjoint_left.mpr
    intro i hi hji
    have e := List.mem_singleton.mp hji
    subst i
    rcases List.mem_cons.mp hi with h | h
    · exact hjl (h.symm ▸ hx)
    · exact hside j hj h
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · simpa [q, blendTests, s.supported t ht] using s.neutral t ht
    · have h : t = (o, j) := List.mem_singleton.mp ht
      subst t
      simp [q, blendTests, hjl]
  · intro z hz
    have hl : l.eval z = runFormulaSteps s.steps z (z x) := by
      apply s.eval_eq
      intro i hi hix his
      have hij : i ≠ j := by
        intro e
        subst i
        exact hjl hi
      simpa [q, blendTests, hi] using hz i ((hm _).2 (Or.inl hi)) hix
        (by simpa [his, hij])
    have hv : r.eval z = z j := by
      apply ha
      intro i hi hij
      have hil : i ∉ l.leaves := fun hh => List.disjoint_left.mp hd hh hi
      have hix : i ≠ x := by
        intro e
        subst i
        exact hxl hi
      simpa [q, blendTests, hil, Function.update_of_ne hij] using
        hz i ((hm _).2 (Or.inr hi)) hix (by simpa [hside i hi, hij])
    rw [he, hl, hv]
    simp [runFormulaSteps, List.foldl_append]

/-- The path side subtrees can all be neutralized or toggled independently. -/
theorem rawFormulaTests (φ : Formula n) (x : Fin n) (hn : φ.leaves.Nodup)
    (hx : x ∈ φ.leaves) : Nonempty (RawFormulaTests φ x) := by
  induction φ with
  | leaf i =>
    have he : x = i := by simpa [Formula.leaves] using hx
    subst i
    exact ⟨⟨fun _ => false, [], rfl, by simp, by simp, by simp, fun _ _ => rfl⟩⟩
  | node o l r ihl ihr =>
    have hs := List.nodup_append'.mp hn
    by_cases hxl : x ∈ l.leaves
    · obtain ⟨s⟩ := ihl hs.1 hxl
      exact formulaTests_join o hxl hs.2.2 hs.2.1
        (fun _ => List.mem_append) (by simp [Formula.path, hxl])
        (testEval_node o l r) s
    · have hxr : x ∈ r.leaves := (List.mem_append.mp hx).resolve_left hxl
      obtain ⟨s⟩ := ihr hs.2.1 hxr
      exact formulaTests_join o hxr hs.2.2.symm hs.1
        (fun _ => List.mem_append.trans or_comm) (by simp [Formula.path, hxl, hxr])
        (fun z => (testEval_node o l r z).trans (testOp_comm o _ _)) s


private def mergeFormulaSteps : List (Op × Fin n) → List (Op × Fin n)
  | [] => []
  | [a] => [a]
  | a :: b :: t =>
      if a.1 = b.1 then mergeFormulaSteps (b :: t) else a :: mergeFormulaSteps (b :: t)

private theorem mergeFormulaSteps_map : ∀ p : List (Op × Fin n),
    (mergeFormulaSteps p).map Prod.fst = merge (p.map Prod.fst)
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    by_cases h : a.1 = b.1 <;>
      simp [mergeFormulaSteps, merge, h, mergeFormulaSteps_map (b :: t)]

private theorem mergeFormulaSteps_sublist : ∀ p : List (Op × Fin n), mergeFormulaSteps p <+ p
  | [] => .refl _
  | [_] => .refl _
  | a :: b :: t => by
    by_cases h : a.1 = b.1
    · simpa [mergeFormulaSteps, h] using (mergeFormulaSteps_sublist (b :: t)).cons a
    · simpa [mergeFormulaSteps, h] using (mergeFormulaSteps_sublist (b :: t)).cons_cons a

private theorem mergeFormulaSteps_first : ∀ (a : Op × Fin n) (p : List (Op × Fin n)),
    ((mergeFormulaSteps (a :: p)).map Prod.fst).head? = some a.1
  | _, [] => rfl
  | a, b :: t => by
    by_cases h : a.1 = b.1
    · simpa [mergeFormulaSteps, h] using mergeFormulaSteps_first b t
    · simp [mergeFormulaSteps, h]

private theorem mergeFormulaSteps_chain : ∀ p : List (Op × Fin n),
    ((mergeFormulaSteps p).map Prod.fst).IsChain (· ≠ ·)
  | [] => .nil
  | [_] => .singleton _
  | a :: b :: t => by
    by_cases h : a.1 = b.1
    · simpa [mergeFormulaSteps, h] using mergeFormulaSteps_chain (b :: t)
    · simp only [mergeFormulaSteps, if_neg h, List.map_cons, List.isChain_cons]
      refine ⟨?_, mergeFormulaSteps_chain (b :: t)⟩
      intro o ho
      rw [mergeFormulaSteps_first] at ho
      have hbo : b.1 = o := by simpa using ho
      exact fun e => h (e.trans hbo.symm)

private theorem mergeFormulaSteps_mem (o : Op) : ∀ p : List (Op × Fin n),
    o ∈ (mergeFormulaSteps p).map Prod.fst ↔ o ∈ p.map Prod.fst
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | a :: b :: t => by
    by_cases h : a.1 = b.1
    · rw [mergeFormulaSteps, if_pos h, mergeFormulaSteps_mem o (b :: t)]
      simp only [List.map_cons, List.mem_cons, h] <;> tauto
    · simp only [mergeFormulaSteps, if_neg h, List.map_cons, List.mem_cons,
        mergeFormulaSteps_mem o (b :: t)]

private def clipFormulaSteps : List (Op × Fin n) → List (Op × Fin n)
  | (.and, _) :: t => t
  | p => p

private theorem clipFormulaSteps_sublist (p : List (Op × Fin n)) : clipFormulaSteps p <+ p := by
  cases p with
  | nil => exact .refl _
  | cons a t =>
    rcases a with ⟨o, j⟩
    cases o
    · exact List.sublist_cons_self _ _
    · exact .refl _

private theorem clipFormulaSteps_chain (p : List (Op × Fin n))
    (h : (p.map Prod.fst).IsChain (· ≠ ·)) :
    ((clipFormulaSteps p).map Prod.fst).IsChain (· ≠ ·) := by
  cases p with
  | nil => exact .nil
  | cons a t =>
    rcases a with ⟨o, j⟩
    cases o
    · exact h.tail
    · exact h

private theorem clipFormulaSteps_count (p : List (Op × Fin n)) :
    ((clipFormulaSteps p).map Prod.fst).count Op.and =
      ((p.map Prod.fst).drop 1).count Op.and := by
  cases p with
  | nil => rfl
  | cons a t =>
    rcases a with ⟨o, j⟩
    cases o <;> simp [clipFormulaSteps]

private theorem clipFormulaSteps_first (p : List (Op × Fin n))
    (h : (p.map Prod.fst).IsChain (· ≠ ·)) (ho : Op.or ∈ p.map Prod.fst) :
    ∃ j t, clipFormulaSteps p = (Op.or, j) :: t := by
  cases p with
  | nil => simp at ho
  | cons a p =>
    rcases a with ⟨o, j⟩
    cases o with
    | or => exact ⟨j, p, rfl⟩
    | and =>
      cases p with
      | nil => simp at ho
      | cons a t =>
        rcases a with ⟨o, k⟩
        cases o with
        | or => exact ⟨k, t, rfl⟩
        | and =>
          have hs : Op.and ≠ Op.and := (List.isChain_cons_cons.mp h).1
          exact (hs rfl).elim

private theorem testEval_false_path (φ : Formula n) (x : Fin n) (z : Fin n → Bool)
    (hx : x ∈ φ.leaves) (hz : z x = false) (ho : Op.or ∉ φ.path x) :
    φ.eval z = false := by
  induction φ with
  | leaf i =>
    have he : x = i := by simpa [Formula.leaves] using hx
    subst i
    exact hz
  | node o l r ihl ihr =>
    by_cases hl : x ∈ l.leaves
    · have hs : Op.or ∉ l.path x ∧ Op.or ≠ o := by simpa [Formula.path, hl] using ho
      have he := ihl hl hs.1
      cases o
      · simp [Formula.eval, he]
      · exact (hs.2 rfl).elim
    · have hr : x ∈ r.leaves := (List.mem_append.mp hx).resolve_left hl
      have hs : Op.or ∉ r.path x ∧ Op.or ≠ o := by simpa [Formula.path, hl, hr] using ho
      have he := ihr hr hs.1
      cases o
      · simp [Formula.eval, he]
      · exact (hs.2 rfl).elim

private theorem testPath_has_or (φ : Formula n) (x : Fin n) (hx : x ∈ φ.leaves)
    (h : LowNonconst φ x) : Op.or ∈ φ.path x := by
  by_contra ho
  obtain ⟨y, z, hyz⟩ := h
  apply hyz
  rw [testEval_false_path φ x _ hx (Function.update_self _ _ _) ho,
    testEval_false_path φ x _ hx (Function.update_self _ _ _) ho]

/-- Declare the pivot value and complement the neutral defaults on precisely the marked inputs. -/
def formulaTestPoint (point : Fin n → Bool) (x : Fin n) (b : Bool)
    (marks : Finset (Fin n)) : Fin n → Bool :=
  Function.update (fun i => if i ∈ marks then !(point i) else point i) x b

/-- Evaluate a bottom-first path by replacing the accumulator at each marked level. -/
def runMarkedFormulaSteps : List (Op × Fin n) → Finset (Fin n) → Bool → Bool
  | [], _, b => b
  | s :: p, marks, b =>
      runMarkedFormulaSteps p marks (if s.2 ∈ marks then !testNeutral s.1 else b)

private theorem runFormulaSteps_marked (z point : Fin n → Bool) (marks : Finset (Fin n))
    (p : List (Op × Fin n)) (b : Bool)
    (hz : ∀ s ∈ p, z s.2 = if s.2 ∈ marks then !(point s.2) else point s.2)
    (hn : ∀ s ∈ p, point s.2 = testNeutral s.1) :
    runFormulaSteps p z b = runMarkedFormulaSteps p marks b := by
  induction p generalizing b with
  | nil => rfl
  | cons a p ih =>
    simp only [runFormulaSteps, List.foldl_cons, runMarkedFormulaSteps]
    rw [hz a (by simp), hn a (by simp)]
    have hstep : testOp a.1 b (if a.2 ∈ marks then !testNeutral a.1 else testNeutral a.1) =
        if a.2 ∈ marks then !testNeutral a.1 else b := by
      by_cases h : a.2 ∈ marks
      · cases a.1 <;> simp [testNeutral, testOp, h]
      · cases a.1 <;> simp [testNeutral, testOp, h]
    rw [hstep]
    exact ih _ (fun s hs => hz s (by simp [hs])) (fun s hs => hn s (by simp [hs]))

private theorem runMarkedFormulaSteps_sublist {p q : List (Op × Fin n)} (h : p <+ q)
    (marks : Finset (Fin n)) (b : Bool) (hn : (q.map Prod.snd).Nodup)
    (hm : ∀ s ∈ q, s.2 ∈ marks → s ∈ p) :
    runMarkedFormulaSteps q marks b = runMarkedFormulaSteps p marks b := by
  induction h generalizing b with
  | slnil => rfl
  | @cons p q a h ih =>
    have hd := List.nodup_cons.mp (show (a.2 :: q.map Prod.snd).Nodup from hn)
    have ha : a.2 ∉ marks := by
      intro ha
      have hap : a ∈ p := hm a (by simp) ha
      exact hd.1 (List.mem_map.mpr ⟨a, h.subset hap, rfl⟩)
    simp only [runMarkedFormulaSteps, if_neg ha]
    exact ih b hd.2 (fun s hs hsm => hm s (by simp [hs]) hsm)
  | @cons_cons p q a h ih =>
    have hd := List.nodup_cons.mp (show (a.2 :: q.map Prod.snd).Nodup from hn)
    simp only [runMarkedFormulaSteps]
    apply ih _ hd.2
    intro s hs hsm
    rcases List.mem_cons.mp (hm s (by simp [hs]) hsm) with hsa | hp
    · subst s
      exact (hd.1 (List.mem_map.mpr ⟨a, hs, rfl⟩)).elim
    · exact hp

/-- A common bank of assignments for the alternating side levels above the first OR. -/
structure FormulaTests (φ : Formula n) (x : Fin n) where
  point : Fin n → Bool
  reps : List (Op × Fin n)
  separated : (x :: reps.map Prod.snd).Nodup
  alternating : (reps.map Prod.fst).IsChain (· ≠ ·)
  starts_or : ∃ j t, reps = (Op.or, j) :: t
  and_count : (reps.map Prod.fst).count Op.and = andAbove φ x
  neutral : ∀ s ∈ reps, point s.2 = testNeutral s.1
  eval_eq : ∀ (b : Bool) (marks : Finset (Fin n)), (∀ i ∈ marks, i ∈ reps.map Prod.snd) →
    φ.eval (formulaTestPoint point x b marks) = runMarkedFormulaSteps reps marks b

/-- Bare read-once and low-nonconstant hypotheses suffice to construct the test points. -/
theorem makeFormulaTests (φ : Formula n) (x : Fin n) (hr : ReadOnce φ) (hlo : LowNonconst φ x) :
    Nonempty (FormulaTests φ x) := by
  have hx : x ∈ φ.leaves := List.count_pos_iff.mp (by rw [hr x]; decide)
  obtain ⟨raw⟩ := rawFormulaTests φ x (formula_readOnce_nodup hr) hx
  let p := mergeFormulaSteps raw.steps
  let q := clipFormulaSteps p
  have hs : q <+ raw.steps :=
    (clipFormulaSteps_sublist p).trans (mergeFormulaSteps_sublist raw.steps)
  have hc : (p.map Prod.fst).IsChain (· ≠ ·) := mergeFormulaSteps_chain raw.steps
  have ho : Op.or ∈ p.map Prod.fst := by
    apply (mergeFormulaSteps_mem Op.or raw.steps).2
    rw [raw.path_eq]
    exact testPath_has_or φ x hx hlo
  refine ⟨⟨raw.point, q, ((hs.map Prod.snd).cons_cons x).nodup raw.separated,
    clipFormulaSteps_chain p hc, clipFormulaSteps_first p hc ho, ?_, ?_, ?_⟩⟩
  · change (List.map Prod.fst (clipFormulaSteps p)).count Op.and = andAbove φ x
    rw [clipFormulaSteps_count]
    simp only [p, mergeFormulaSteps_map, raw.path_eq, andAbove, levels]
  · exact fun s h => raw.neutral s (hs.subset h)
  · intro b marks hm
    let z := formulaTestPoint raw.point x b marks
    have hz : z x = b := by simp [z, formulaTestPoint]
    have hfor (i : Fin n) (hi : i ≠ x) :
        z i = if i ∈ marks then !(raw.point i) else raw.point i :=
      Function.update_of_ne hi _ _
    have he : φ.eval z = runFormulaSteps raw.steps z (z x) := by
      apply raw.eval_eq
      intro i hi hix hraw
      have hnot : i ∉ marks := fun h => hraw ((hs.map Prod.snd).subset (hm i h))
      rw [hfor i hix, if_neg hnot]
    change φ.eval z = runMarkedFormulaSteps q marks b
    rw [he, hz]
    have hd := List.nodup_cons.mp raw.separated
    have hrep : ∀ s ∈ raw.steps,
        z s.2 = if s.2 ∈ marks then !(raw.point s.2) else raw.point s.2 := by
      intro s hs'
      apply hfor
      intro e
      exact hd.1 (List.mem_map.mpr ⟨s, hs', e⟩)
    rw [runFormulaSteps_marked z raw.point marks raw.steps b hrep raw.neutral]
    apply runMarkedFormulaSteps_sublist hs marks b hd.2
    intro s h hsm
    obtain ⟨t, ht, heq⟩ := List.mem_map.mp (hm s.2 hsm)
    have hst := List.inj_on_of_nodup_map hd.2 (hs.subset ht) h heq
    simpa only [hst] using ht

private theorem runMarkedFormulaSteps_no_marks (p : List (Op × Fin n)) (marks : Finset (Fin n))
    (b : Bool) (hm : ∀ s ∈ p, s.2 ∉ marks) : runMarkedFormulaSteps p marks b = b := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [runMarkedFormulaSteps, if_neg (hm a (by simp))]
    exact ih (fun s hs => hm s (by simp [hs]))

private theorem runMarkedFormulaSteps_last (p : List (Op × Fin n)) (marks : Finset (Fin n))
    (b : Bool) (j : ℕ) (hj : j < p.length) (hm : p[j].2 ∈ marks)
    (hl : ∀ k : ℕ, j < k → ∀ hk : k < p.length, p[k].2 ∉ marks) :
    runMarkedFormulaSteps p marks b = !testNeutral p[j].1 := by
  induction p generalizing j b with
  | nil => simp at hj
  | cons a p ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hm ⊢
      rw [runMarkedFormulaSteps, if_pos hm]
      apply runMarkedFormulaSteps_no_marks
      intro s hs
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
      exact hl (k + 1) (by omega) (by simpa only [List.length_cons] using Nat.succ_lt_succ hk)
    | succ j =>
      simp only [runMarkedFormulaSteps, List.getElem_cons_succ]
      apply ih (j := j) (hj := by simpa only [List.length_cons] using Nat.lt_of_succ_lt_succ hj)
      · exact hm
      · intro k hjk hk
        have hk' : k + 1 < (a :: p).length := Nat.succ_lt_succ hk
        exact hl (k + 1) (Nat.succ_lt_succ hjk) hk'

namespace FormulaTests

variable {φ : Formula n} {x : Fin n} (s : FormulaTests φ x)

def rep (i : Fin s.reps.length) : Fin n := s.reps[i.val].2

def op (i : Fin s.reps.length) : Op := s.reps[i.val].1

def color (i : Fin s.reps.length) : Bool := !testNeutral (s.op i)

def full (marks : Finset (Fin n)) : Fin n → Bool := formulaTestPoint s.point x true marks

def low (marks : Finset (Fin n)) : Fin n → Bool := formulaTestPoint s.point x false marks

theorem low_eq (marks : Finset (Fin n)) : s.low marks = Function.update (s.full marks) x false := by
  simp [low, full, formulaTestPoint]

theorem full_pivot (marks : Finset (Fin n)) : s.full marks x = true := by
  simp [full, formulaTestPoint]

theorem low_pivot (marks : Finset (Fin n)) : s.low marks x = false := by
  simp [low, formulaTestPoint]

theorem rep_mem (i : Fin s.reps.length) : s.rep i ∈ s.reps.map Prod.snd :=
  List.mem_map.mpr ⟨s.reps[i.val], List.getElem_mem _, rfl⟩

theorem rep_ne_pivot (i : Fin s.reps.length) : s.rep i ≠ x := by
  intro h
  have hm := s.rep_mem i
  rw [h] at hm
  exact (List.nodup_cons.mp s.separated).1 hm

theorem rep_injective : Function.Injective s.rep := by
  intro i j h
  have hi : i.val < (s.reps.map Prod.snd).length := by
    simpa only [List.length_map] using i.isLt
  have hj : j.val < (s.reps.map Prod.snd).length := by
    simpa only [List.length_map] using j.isLt
  apply Fin.ext
  exact ((List.nodup_cons.mp s.separated).2.getElem_inj_iff (hi := hi) (hj := hj)).1
    (by simpa only [List.getElem_map, rep] using h)

theorem adjacent (i : ℕ) (hi : i + 1 < s.reps.length) :
    s.op ⟨i, by omega⟩ ≠ s.op ⟨i + 1, hi⟩ := by
  have h := List.isChain_iff_getElem.mp s.alternating i
    (by simpa only [List.length_map] using hi)
  simpa only [op, List.getElem_map] using h

theorem color_adjacent (i : ℕ) (hi : i + 1 < s.reps.length) :
    s.color ⟨i, by omega⟩ ≠ s.color ⟨i + 1, hi⟩ := by
  have h := s.adjacent i hi
  cases h₁ : s.op ⟨i, by omega⟩ <;> cases h₂ : s.op ⟨i + 1, hi⟩ <;>
    simp [h₁, h₂] at h <;> simp [color, h₁, h₂, testNeutral]

theorem full_empty : φ.eval (s.full ∅) = true := by
  rw [full, s.eval_eq true ∅ (by simp)]
  exact runMarkedFormulaSteps_no_marks _ _ _ (by simp)

theorem low_empty : φ.eval (s.low ∅) = false := by
  rw [low, s.eval_eq false ∅ (by simp)]
  exact runMarkedFormulaSteps_no_marks _ _ _ (by simp)

theorem eval_last (b : Bool) (marks : Finset (Fin n)) (j : Fin s.reps.length)
    (hs : ∀ k ∈ marks, k ∈ s.reps.map Prod.snd) (hm : s.rep j ∈ marks)
    (hl : ∀ k : Fin s.reps.length, j < k → s.rep k ∉ marks) :
    φ.eval (formulaTestPoint s.point x b marks) = s.color j := by
  rw [s.eval_eq b marks hs]
  exact runMarkedFormulaSteps_last s.reps marks b j.val j.isLt hm
    (fun k hjk hk => hl ⟨k, hk⟩ hjk)

theorem eval_single (i : Fin s.reps.length) (b : Bool) :
    φ.eval (formulaTestPoint s.point x b {s.rep i}) = s.color i := by
  have hs : ∀ k ∈ ({s.rep i} : Finset (Fin n)), k ∈ s.reps.map Prod.snd := by
    intro k hk
    rw [Finset.mem_singleton.mp hk]
    exact s.rep_mem i
  rw [s.eval_eq b {s.rep i} hs]
  apply runMarkedFormulaSteps_last s.reps _ b i.val i.isLt
  · change s.rep i ∈ ({s.rep i} : Finset (Fin n))
    simp
  · intro j hij hj
    have hne : s.rep ⟨j, hj⟩ ≠ s.rep i := fun e =>
      (ne_of_gt hij) (congrArg Fin.val (s.rep_injective e))
    exact fun hm => hne (Finset.mem_singleton.mp hm)

theorem eval_pair (i j : Fin s.reps.length) (hij : i < j) (b : Bool) :
    φ.eval (formulaTestPoint s.point x b {s.rep i, s.rep j}) = s.color j := by
  rw [s.eval_eq b _]
  · apply runMarkedFormulaSteps_last s.reps _ b j.val j.isLt
    · change s.rep j ∈ ({s.rep i, s.rep j} : Finset (Fin n))
      simp
    · intro k hjk hk
      have hne (l : Fin s.reps.length) (hl : l.val < k) : s.rep ⟨k, hk⟩ ≠ s.rep l := fun e =>
        (ne_of_gt hl) (congrArg Fin.val (s.rep_injective e))
      change s.rep ⟨k, hk⟩ ∉ ({s.rep i, s.rep j} : Finset (Fin n))
      simp [hne _ hjk, hne _ (Nat.lt_trans hij hjk)]
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact s.rep_mem i
    · exact s.rep_mem j

theorem full_single (i : Fin s.reps.length) : φ.eval (s.full {s.rep i}) = s.color i :=
  s.eval_single i true

theorem low_single (i : Fin s.reps.length) : φ.eval (s.low {s.rep i}) = s.color i :=
  s.eval_single i false

theorem full_pair (i j : Fin s.reps.length) (hij : i < j) :
    φ.eval (s.full {s.rep i, s.rep j}) = s.color j :=
  s.eval_pair i j hij true

theorem low_pair (i j : Fin s.reps.length) (hij : i < j) :
    φ.eval (s.low {s.rep i, s.rep j}) = s.color j :=
  s.eval_pair i j hij false

theorem rep_default (i : Fin s.reps.length) : s.point (s.rep i) = testNeutral (s.op i) :=
  s.neutral _ (List.getElem_mem i.isLt)

theorem point_rep (b : Bool) (marks : Finset (Fin n)) (i : Fin s.reps.length) :
    formulaTestPoint s.point x b marks (s.rep i) =
      if s.rep i ∈ marks then s.color i else testNeutral (s.op i) := by
  rw [formulaTestPoint, Function.update_of_ne (s.rep_ne_pivot i), s.rep_default i] <;> rfl

theorem point_mark (b : Bool) (marks : Finset (Fin n)) (i : Fin s.reps.length) :
    formulaTestPoint s.point x b (insert (s.rep i) marks) =
      Function.update (formulaTestPoint s.point x b marks) (s.rep i) (s.color i) := by
  funext k
  by_cases hr : k = s.rep i
  · subst k
    rw [s.point_rep, Function.update_self]
    simp
  · rw [Function.update_of_ne hr]
    by_cases hx : k = x
    · subst k
      simp [formulaTestPoint]
    · rw [formulaTestPoint, Function.update_of_ne hx, formulaTestPoint, Function.update_of_ne hx]
      simp [Finset.mem_insert, hr]

theorem full_mark (marks : Finset (Fin n)) (i : Fin s.reps.length) :
    s.full (insert (s.rep i) marks) = Function.update (s.full marks) (s.rep i) (s.color i) :=
  s.point_mark true marks i

theorem low_mark (marks : Finset (Fin n)) (i : Fin s.reps.length) :
    s.low (insert (s.rep i) marks) = Function.update (s.low marks) (s.rep i) (s.color i) :=
  s.point_mark false marks i

/-- A retained AND side is essential for the low output: turn on the first OR, then test it. -/
theorem low_depends (i : Fin s.reps.length) (hi : s.op i = Op.and) :
    ∃ y : Fin n → Bool,
      φ.eval (Function.update (Function.update y (s.rep i) false) x false) ≠
      φ.eval (Function.update (Function.update y (s.rep i) true) x false) := by
  obtain ⟨r, t, hrt⟩ := s.starts_or
  have h0 : 0 < s.reps.length := by simp [hrt]
  let j : Fin s.reps.length := ⟨0, h0⟩
  have hj : s.op j = Op.or := by simp [op, j, hrt]
  have hji : j < i := by
    change 0 < i.val
    by_contra! h
    have e : i = j := Fin.ext (by change i.val = 0; omega)
    simp [e, hj] at hi
  have hci : s.color i = false := by simp [color, hi, testNeutral]
  have hcj : s.color j = true := by simp [color, hj, testNeutral]
  let y := s.low {s.rep j}
  refine ⟨y, ?_⟩
  have hyi : y (s.rep i) = true := by
    have hne : s.rep i ≠ s.rep j := fun e => (ne_of_gt hji) (s.rep_injective e)
    simpa [y, low, Finset.mem_singleton, hne, hi, testNeutral] using
      s.point_rep false {s.rep j} i
  have ht : Function.update y (s.rep i) true = y := by
    funext k
    by_cases hk : k = s.rep i
    · subst k
      rw [Function.update_self, hyi]
    · exact Function.update_of_ne hk _ _
  have hf : Function.update y (s.rep i) false = s.low {s.rep j, s.rep i} := by
    rw [Finset.pair_comm, s.low_mark, hci]
  have update_low (marks : Finset (Fin n)) :
      Function.update (s.low marks) x false = s.low marks := by
    simp [low, formulaTestPoint]
  rw [hf, ht, show y = s.low {s.rep j} from rfl, update_low, update_low,
    s.low_pair j i hji, s.low_single j, hci, hcj]
  decide

private theorem chain_or_count : ∀ p : List Op, (Op.or :: p).IsChain (· ≠ ·) →
    2 * ((Op.or :: p).count Op.and) ≤ (Op.or :: p).length
  | [] => fun _ => by decide
  | [Op.and] => fun _ => by decide
  | Op.or :: t => fun h => ((List.isChain_cons_cons.mp h).1 rfl).elim
  | Op.and :: Op.and :: t => fun h => ((List.isChain_cons_cons.mp h.tail).1 rfl).elim
  | Op.and :: Op.or :: t => fun h => by
    have hb := chain_or_count t h.tail.tail
    simp only [List.count_cons_of_ne (show Op.or ≠ Op.and by decide),
      List.count_cons_self, List.length_cons] at hb ⊢
    omega

theorem length_lower : 2 * andAbove φ x ≤ s.reps.length := by
  obtain ⟨r, t, hrt⟩ := s.starts_or
  have hc : (Op.or :: t.map Prod.fst).IsChain (· ≠ ·) := by
    simpa [hrt] using s.alternating
  simpa only [← s.and_count, hrt, List.map_cons, Prod.fst, List.length_cons, List.length_map]
    using chain_or_count _ hc

end FormulaTests

end FormulaTestConstruction

-- Adapted gate monotonicity from 62f31abdac661d9d90e3f95095d74fa567a54991,
-- lean/PEqualNP/Outside/L_meta_11869.lean (SparseBranchBound.gateOp_mono).
private theorem split_eval_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or)
    (f₁ f₂ : ℕ → Bool) (h : ∀ i ∈ g.inputs, f₁ i ≤ f₂ i) :
    g.op.eval (g.inputs.map f₁) ≤ g.op.eval (g.inputs.map f₂) := by
  change (g.op.eval (g.inputs.map f₁) = true → g.op.eval (g.inputs.map f₂) = true)
  rcases hg with hg | hg
  · simp only [hg, GateOp.eval, List.all_eq_true]
    intro ht b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact h i hi (ht _ (List.mem_map_of_mem hi))
  · simp only [hg, GateOp.eval, List.any_eq_true]
    rintro ⟨b, hb, ht⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact ⟨f₂ i, List.mem_map_of_mem hi, h i hi ht⟩

private theorem split_wire_monotone {n : ℕ} (C : Circuit) (hC : Monotone2 C)
    (a : ℕ) : Monotone (fun y : Fin n → Bool => splitWire C y a) := by
  intro y z hyz
  change splitWire C y a ≤ splitWire C z a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases han : a < n
    · let i : Fin n := ⟨a, han⟩
      change splitWire C y i ≤ splitWire C z i
      simpa only [splitWire_input] using hyz i
    by_cases hv : a < n + C.size
    · have hna := Nat.le_of_not_gt han
      obtain ⟨g, hg, hidx⟩ := splitGate_valid (C := C) hna hv
      rw [splitWire_gate hna hidx, splitWire_gate hna hidx]
      apply split_eval_mono g (by simpa using (hC g hg).1)
      intro i _
      by_cases hi : i < a
      · simpa only [if_pos hi] using ih i hi
      · simp [hi]
    · have he : splitWire C y a = splitWire C z a :=
        Classical.byContradiction (fun h => hv (splitWire_lt h))
      rw [he]

private theorem split_price_from_tests {n L : ℕ} (C : Circuit) (tap : ℕ)
    (hC : Monotone2 C) (hn : 0 < n) (htap : tap < n + C.size)
    (p : Fin n → Bool) (r : List (Fin n))
    (hr : r ≠ []) (hchain : r.IsChain fun i j => p i ≠ p j) (hL : 2 * L ≤ r.length)
    (hm : ∀ i : Fin n, SplitEssential C i C.output)
    (ht : ∀ i ∈ r, SplitEssential C i tap)
    (hsingle : ∀ i ∈ r,
      splitWire C p (if p i then C.output else tap) ≠
      splitWire C (sideFlip p i p) (if p i then C.output else tap))
    (hmixed : ∀ i j k, [i,j,k] <+ r → p i = p k → p i ≠ p j →
      splitWire C (sideFlip p j (sideFlip p i p)) (if p i then C.output else tap) ≠
      splitWire C (sideFlip p j (sideFlip p k p)) (if p i then C.output else tap)) :
    n - 1 + L ≤ C.size := by
  classical
  let G := circuitSplitGraph C n tap
  let S := G.splits
  have hex : ∀ i : {i // i ∈ r}, ∃ w ∈ S,
      (∀ y z, ChangesOnly i.val y z → ∀ b : Bool,
        splitWire C y (G.terminal b) ≠ splitWire C z (G.terminal b) →
        splitWire C y w ≠ splitWire C z w) ∧
      (∀ u ∈ S, SplitEssential C i.val u → w ≤ u) :=
    fun i => circuit_first_split i.val (hm _) (ht _ i.property)
  choose g₀ hg₀ using hex
  let g : Fin n → ℕ := fun i => if hi : i ∈ r then g₀ ⟨i, hi⟩ else 0
  let v : ℕ → (Fin n → Bool) → Bool := fun a y => splitWire C y a
  let out : Bool → (Fin n → Bool) → Bool := fun b y => splitWire C y (if b then C.output else tap)
  have hmem : ∀ i ∈ r, g i ∈ S := by
    intro i hi
    simpa only [g, dif_pos hi] using (hg₀ ⟨i, hi⟩).1
  have hfact : ∀ i ∈ r, ∀ c y z, (∀ k, k ≠ i → y k = z k) → v (g i) y = v (g i) z →
      out c y = out c z := by
    intro i hi c y z only heq
    by_contra hne
    have hterm : G.terminal (!c) = (if c then C.output else tap) := by cases c <;> rfl
    change splitWire C y (if c then C.output else tap) ≠
      splitWire C z (if c then C.output else tap) at hne
    have h := (hg₀ ⟨i, hi⟩).2.1 y z only (!c) (hterm.symm ▸ hne)
    exact h (by simpa only [v, g, dif_pos hi] using heq)
  have hfirst : ∀ j ∈ r, ∀ a ∈ S, (∃ y, v a y ≠ v a (sideFlip p j y)) → g j ≤ a := by
    intro j hj a ha h
    obtain ⟨y, hy⟩ := h
    have hx : SplitEssential C j a := ⟨y, sideFlip p j y, sideFlip_only p y j, hy⟩
    simpa only [g, dif_pos hj] using (hg₀ ⟨j, hj⟩).2.2 a ha hx
  have hc := grouped_side_bound r p g S v out hr hchain hmem (split_wire_monotone C hC)
    hfact hfirst hsingle hmixed
  have hb : n + S.card ≤ C.size + 2 := circuit_split_card_le hC hn htap hm
  omega

private theorem formula_circuit_price {n : ℕ} (φ : Formula n) (x : Fin n)
    (hr : ReadOnce φ) (hl : LowNonconst φ x) (C : Circuit) (tap : ℕ)
    (hC : Monotone2 C) (hF : ∀ y : Fin n → Bool, C.eval (List.ofFn y) = φ.eval y)
    (htap : tap < n + C.size)
    (hT : ∀ y : Fin n → Bool, (C.wires (List.ofFn y)).getD tap false =
      φ.eval (Function.update y x false)) : n - 1 + andAbove φ x ≤ C.size := by
  classical
  obtain ⟨s⟩ := makeFormulaTests φ x hr hl
  let r := s.reps.map Prod.snd
  let p := s.full ∅
  have hlen : r.length = s.reps.length := List.length_map _
  have hdef (i : Fin s.reps.length) : p (s.rep i) = testNeutral (s.op i) := by
    simpa [p, FormulaTests.full] using s.point_rep true ∅ i
  have hcol (i : Fin s.reps.length) : s.color i = !p (s.rep i) := by
    simp only [FormulaTests.color, hdef]
  have hflip (m : Finset (Fin n)) (i : Fin s.reps.length) :
      sideFlip p (s.rep i) (s.full m) = s.full (insert (s.rep i) m) := by
    rw [s.full_mark, sideFlip, hcol]
  have hsingle (i : Fin s.reps.length) : sideFlip p (s.rep i) p = s.full {s.rep i} := by
    simpa [p] using hflip ∅ i
  have hpair (i j : Fin s.reps.length) :
      sideFlip p (s.rep j) (sideFlip p (s.rep i) p) = s.full {s.rep i, s.rep j} := by
    rw [hsingle, hflip, Finset.pair_comm]
  have hfull (m : Finset (Fin n)) : splitWire C (s.full m) C.output = φ.eval (s.full m) := hF _
  have hlow (m : Finset (Fin n)) : splitWire C (s.full m) tap = φ.eval (s.low m) := by
    rw [s.low_eq]
    exact hT _
  have hsel (b : Bool) (m : Finset (Fin n)) :
      splitWire C (s.full m) (if b then C.output else tap) =
        if b then φ.eval (s.full m) else φ.eval (s.low m) := by
    cases b
    · exact hlow m
    · exact hfull m
  have hrep (i : Fin r.length) : r.get i = s.rep (Fin.cast hlen i) := by
    simp [r, FormulaTests.rep, List.get_eq_getElem]
  have hidx (i : Fin n) (hi : i ∈ r) : ∃ a, i = s.rep a := by
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hi
    exact ⟨Fin.cast hlen ⟨j,hj⟩, he.symm.trans (hrep ⟨j,hj⟩)⟩
  have hrn : r ≠ [] := by
    obtain ⟨j, t, h⟩ := s.starts_or
    simp [r, h]
  have hchain : r.IsChain (fun i j => p i ≠ p j) := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    have hi' : i + 1 < s.reps.length := by omega
    have ha := s.adjacent i hi'
    have he0 : p r[i] = testNeutral (s.op ⟨i, by omega⟩) := by
      exact (congrArg p (hrep ⟨i, by omega⟩)).trans (hdef _)
    have he1 : p r[i+1] = testNeutral (s.op ⟨i+1, hi'⟩) := by
      exact (congrArg p (hrep ⟨i+1, hi⟩)).trans (hdef _)
    rw [he0, he1]
    revert ha
    cases s.op ⟨i, by omega⟩ <;> cases s.op ⟨i+1, hi'⟩ <;> simp [testNeutral]
  have honly (i : Fin n) (y : Fin n → Bool) :
      ChangesOnly i (Function.update y i false) (Function.update y i true) := by
    intro j hj
    rw [Function.update_of_ne hj, Function.update_of_ne hj]
  apply split_price_from_tests C tap hC (Nat.zero_lt_of_lt x.isLt) htap p r hrn hchain
    (by simpa only [hlen] using s.length_lower)
  · intro i
    obtain ⟨y, hy⟩ := formula_depends_of_readOnce φ hr i
    refine ⟨_, _, honly i y, ?_⟩
    change C.eval (List.ofFn (Function.update y i false)) ≠ C.eval (List.ofFn (Function.update y i true))
    simpa only [hF] using hy
  · intro i hi
    obtain ⟨a, rfl⟩ := hidx i hi
    cases hop : s.op a
    · obtain ⟨y, hy⟩ := s.low_depends a hop
      refine ⟨_, _, honly _ y, ?_⟩
      simpa only [splitWire, hT] using hy
    · refine ⟨p, sideFlip p (s.rep a) p, sideFlip_only p p _, ?_⟩
      rw [hsingle, show p = s.full ∅ from rfl, hlow, hlow, s.low_empty, s.low_single]
      simp [FormulaTests.color, hop, testNeutral]
  · intro i hi
    obtain ⟨a, rfl⟩ := hidx i hi
    rw [hsingle, show p = s.full ∅ from rfl, hsel, hsel,
      s.full_empty, s.low_empty, s.full_single, s.low_single, hcol]
    change (if p (s.rep a) then true else false) ≠
      (if p (s.rep a) then !p (s.rep a) else !p (s.rep a))
    cases p (s.rep a) <;> decide
  · intro i j k hs hsame hij
    obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hs
    let i₀ : Fin [i,j,k].length := ⟨0, by simp⟩
    let j₀ : Fin [i,j,k].length := ⟨1, by simp⟩
    let k₀ : Fin [i,j,k].length := ⟨2, by simp⟩
    let a := Fin.cast hlen (e i₀)
    let b := Fin.cast hlen (e j₀)
    let c := Fin.cast hlen (e k₀)
    have hai : i = s.rep a := (he i₀).trans (hrep _)
    have hbj : j = s.rep b := (he j₀).trans (hrep _)
    have hck : k = s.rep c := (he k₀).trans (hrep _)
    have hab : a < b := e.strictMono (show i₀ < j₀ by
      change (0 : ℕ) < 1
      exact Nat.zero_lt_succ 0)
    have hbc : b < c := e.strictMono (show j₀ < k₀ by
      change (1 : ℕ) < 2
      exact Nat.lt_succ_self 1)
    rw [hai, hbj, hck, hpair, hpair, hsel, hsel, s.full_pair a b hab, s.low_pair a b hab,
      show ({s.rep c, s.rep b} : Finset (Fin n)) = {s.rep b, s.rep c} from Finset.pair_comm _ _,
      s.full_pair b c hbc, s.low_pair b c hbc]
    simp only [ite_self, hcol]
    intro heq
    apply hij
    rw [hai, hbj]
    rw [hai, hck] at hsame
    exact hsame.trans (Bool.not_inj heq).symm

end PEqualNP.Outside.L_meta_98932

theorem PEqualNP.Outside.L_meta_98932 :
    ∀ (n : ℕ) (φ : PEqualNP.ReadOnceFormula.Formula n) (x : Fin n), PEqualNP.ReadOnceFormula.ReadOnce φ → PEqualNP.ReadOnceFormula.Depends φ x → PEqualNP.ReadOnceFormula.LowNonconst φ x → ∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C → (∀ y : Fin n → Bool, C.eval (List.ofFn y) = φ.eval y) → o < n + C.size → (∀ y : Fin n → Bool, (C.wires (List.ofFn y)).getD o false = φ.eval (Function.update y x false)) → n - 1 + PEqualNP.ReadOnceFormula.andAbove φ x ≤ C.size := by
  intro n φ x hr _ hl C o hC hF ho hT
  exact PEqualNP.Outside.L_meta_98932.formula_circuit_price φ x hr hl C o hC hF ho hT
