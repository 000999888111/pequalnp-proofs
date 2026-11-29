import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61148_aux

theorem balance {T : Type*} [DecidableEq T] (P Q : Finset T) (label : T → ℕ) (p d : ℕ)
    (hP : ∀ j < p + d,
      (P.filter (fun t => label t = j)).card = if j < p then 1 else 0)
    (hQ : ∀ j < p + d,
      (Q.filter (fun t => label t = j)).card = if j < p then 0 else 1)
    (hPrivate : ∀ j, p + d ≤ j →
      (P.filter (fun t => label t = j)).card = (Q.filter (fun t => label t = j)).card) :
    p ≤ P.card ∧ d ≤ Q.card ∧ P.card - p = Q.card - d := by
  let S := ((P ∪ Q).image label) ∪ Finset.range (p + d)
  let R := Finset.range (p + d)
  let I := S \ R
  have sub : R ⊆ S := Finset.subset_union_right
  have hcP : P.card = ∑ j ∈ S, (P.filter (fun t => label t = j)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro t ht
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem label (Finset.mem_union_left _ ht))
  have hcQ : Q.card = ∑ j ∈ S, (Q.filter (fun t => label t = j)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro t ht
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem label (Finset.mem_union_right _ ht))
  have hsP : (∑ j ∈ R, (P.filter (fun t => label t = j)).card) = p := by
    calc
      _ = ∑ j ∈ R, if j < p then (1 : ℕ) else 0 :=
        Finset.sum_congr rfl fun j hj => hP j (Finset.mem_range.mp hj)
      _ = ((R.filter (fun j => j < p))).card := by rw [← Finset.sum_filter]; simp
      _ = p := by
        have h : R.filter (fun j => j < p) = Finset.range p := by
          ext j
          simp only [R, Finset.mem_filter, Finset.mem_range]
          omega
        simp [h]
  have hsQ : (∑ j ∈ R, (Q.filter (fun t => label t = j)).card) = d := by
    calc
      _ = ∑ j ∈ R, if j < p then (0 : ℕ) else 1 :=
        Finset.sum_congr rfl fun j hj => hQ j (Finset.mem_range.mp hj)
      _ = ((R.filter (fun j => ¬ j < p))).card := by
        have h (j : ℕ) : (if j < p then (0 : ℕ) else 1) =
            (if ¬ j < p then 1 else 0) := by
          by_cases hj : j < p <;> simp [hj]
        simp_rw [h, ← Finset.sum_filter]
        simp
      _ = d := by
        have h : R.filter (fun j => ¬ j < p) = Finset.Ico p (p + d) := by
          ext j
          simp only [R, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          omega
        rw [h, Nat.card_Ico]
        omega
  have hp := Finset.sum_sdiff (f := fun j => (P.filter (fun t => label t = j)).card) sub
  have hq := Finset.sum_sdiff (f := fun j => (Q.filter (fun t => label t = j)).card) sub
  have hi : (∑ j ∈ I, (P.filter (fun t => label t = j)).card) =
      ∑ j ∈ I, (Q.filter (fun t => label t = j)).card := by
    apply Finset.sum_congr rfl
    intro j hj
    exact hPrivate j (Nat.le_of_not_lt (fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_range.mpr h)))
  change (∑ j ∈ I, (P.filter (fun t => label t = j)).card) + _ = _ at hp
  change (∑ j ∈ I, (Q.filter (fun t => label t = j)).card) + _ = _ at hq
  rw [← hcP, hsP, hi] at hp
  rw [← hcQ, hsQ] at hq
  omega

theorem coverBalance {T : Type*} [DecidableEq T] (B P Q : Finset T) (label : T → ℕ)
    (p d : ℕ) (hPB : P ⊆ B) (hQB : Q ⊆ B)
    (hP : ∀ j < p + d,
      (P.filter (fun t => label t = j)).card = if j < p then 1 else 0)
    (hQ : ∀ j < p + d,
      (Q.filter (fun t => label t = j)).card = if j < p then 0 else 1)
    (privateP : ∀ j, p + d ≤ j → 0 < (B.filter (fun t => label t = j)).card →
      (P.filter (fun t => label t = j)).card = 1)
    (privateQ : ∀ j, p + d ≤ j → 0 < (B.filter (fun t => label t = j)).card →
      (Q.filter (fun t => label t = j)).card = 1) :
    p ≤ P.card ∧ d ≤ Q.card ∧ P.card - p = Q.card - d := by
  refine balance P Q label p d hP hQ ?_
  intro j hj
  by_cases pos : 0 < (B.filter (fun t => label t = j)).card
  · rw [privateP j hj pos, privateQ j hj pos]
  · have left := Finset.card_le_card (Finset.filter_subset_filter (fun t => label t = j) hPB)
    have right := Finset.card_le_card (Finset.filter_subset_filter (fun t => label t = j) hQB)
    omega

theorem privateLabelCount {T : Type*} [DecidableEq T] (P : Finset T) (label : T → ℕ)
    (p cutoff : ℕ) (hle : p ≤ cutoff)
    (visible : ∀ j < cutoff,
      (P.filter (fun t => label t = j)).card = if j < p then 1 else 0)
    (privateUnique : ∀ j, cutoff ≤ j → (P.filter (fun t => label t = j)).card ≤ 1) :
    ((P.image label).filter (fun j => cutoff ≤ j)).card = P.card-p := by
  classical
  let low := P.filter (fun t => label t < cutoff)
  let high := P.filter (fun t => cutoff ≤ label t)
  have hcount : low.card = p := by
    calc
      _ = ∑ j ∈ Finset.range cutoff, (low.filter (fun t => label t = j)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)
      _ = ∑ j ∈ Finset.range cutoff, if j < p then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        have less := Finset.mem_range.mp hj
        have same : low.filter (fun t => label t = j) = P.filter (fun t => label t = j) := by
          ext t
          simp only [low, Finset.mem_filter]
          exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.symm ▸ less⟩,h.2⟩⟩
        rw [same, visible j less]
      _ = ((Finset.range cutoff).filter (fun j => j < p)).card := by rw [← Finset.sum_filter]; simp
      _ = p := by
        have eq : (Finset.range cutoff).filter (fun j => j < p) = Finset.range p := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        simp [eq]
  have hhigh : high = P \ low := by
    ext t
    simp only [high, low, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ⟨h, order⟩ => ⟨h, fun h' => (Nat.not_lt_of_ge order) h'.2⟩,
      fun ⟨h, order⟩ => ⟨h, Nat.le_of_not_lt (fun ht => order ⟨h,ht⟩)⟩⟩
  have hinj : Set.InjOn label (high : Set T) := by
    intro a ha b hb eq
    have aa := Finset.mem_filter.mp ha
    have bb := Finset.mem_filter.mp hb
    exact Finset.card_le_one_iff.mp (privateUnique (label a) aa.2)
      (Finset.mem_filter.mpr ⟨aa.1,rfl⟩) (Finset.mem_filter.mpr ⟨bb.1,eq.symm⟩)
  have imageHigh : (P.image label).filter (fun j => cutoff ≤ j) = high.image label := by
    ext x
    simp only [high, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hx⟩
      exact ⟨a, ⟨ha,hx⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hx⟩, rfl⟩
      exact ⟨⟨a,ha,rfl⟩, hx⟩
  rw [imageHigh, Finset.card_image_of_injOn hinj, hhigh,
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hcount]

end PEqualNP.Outside.L_meta_61148_aux

namespace PEqualNP.Outside.L_meta_61148_aux

abbrev Bonds := Fin 3 → Finset (ℕ × ℕ)

def orderedVertex (l r : ℕ) : ℕ ⊕ ℕ → Prop
  | .inl a => a < l
  | .inr b => b < r

def bondAdj (M : Bonds) : (ℕ ⊕ ℕ) → (ℕ ⊕ ℕ) → Prop
  | .inl a, .inr b => ∃ i, (a,b) ∈ M i
  | .inr b, .inl a => ∃ i, (a,b) ∈ M i
  | _, _ => False

def bondsConnect (l r : ℕ) (M : Bonds) : Prop :=
  ∀ x y, orderedVertex l r x → orderedVertex l r y →
    Relation.ReflTransGen (bondAdj M) x y

theorem bondSymm (M : Bonds) {a b} (h : bondAdj M a b) : bondAdj M b a := by
  cases a <;> cases b <;> exact h

theorem addLeaf (l r : ℕ) (M : Bonds) (c : Fin 3) (n : ℕ) (hn : n < r)
    (old : bondsConnect l r M) :
    bondsConnect (l + 1) r (fun i => if i = c then insert (l,n) (M i) else M i) := by
  classical
  let N : Bonds := fun i => if i = c then insert (l,n) (M i) else M i
  have inc : ∀ a b, bondAdj M a b → bondAdj N a b := by
    intro a b hab
    have included (i : Fin 3) : M i ⊆ N i := by
      by_cases hi : i = c
      · simp only [N, hi, ite_eq_left rfl]
        exact Finset.subset_insert _ _
      · simp [N, hi]
    cases a <;> cases b <;> simp only [bondAdj] at hab ⊢ <;>
      exact hab.imp (fun i hi => included i hi)
  have adjacent : bondAdj N (.inl l) (.inr n) := by
    exact ⟨c, by simp [N]⟩
  have compare : ∀ x y, orderedVertex (l+1) r x → orderedVertex l r y →
      Relation.ReflTransGen (bondAdj N) x y := by
    intro x y hx hy
    by_cases there : orderedVertex l r x
    · exact Relation.ReflTransGen.mono inc x y (old x y there hy)
    · have eq : x = Sum.inl l := by
        cases x with
        | inl a =>
          change a < l+1 at hx
          change ¬ a < l at there
          congr 1
          omega
        | inr a => exact (there hx).elim
      subst x
      exact Relation.ReflTransGen.head adjacent
        (Relation.ReflTransGen.mono inc (.inr n) y (old (.inr n) y hn hy))
  intro x y hx hy
  by_cases there : orderedVertex l r y
  · exact compare x y hx there
  · have eq : y = Sum.inl l := by
      cases y with
      | inl a =>
        change a < l+1 at hy
        change ¬ a < l at there
        congr 1
        omega
      | inr a => exact (there hy).elim
    subst y
    exact (compare x (.inr n) hx hn).tail (bondSymm N adjacent)

def bondsFit (l r : ℕ) (sizes : Fin 3 → ℕ) (M : Bonds) : Prop :=
  ∀ i, (M i).card = sizes i ∧ (∀ t ∈ M i, t.1 < l ∧ t.2 < r) ∧
    Set.InjOn Prod.fst (M i : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (M i : Set (ℕ × ℕ))

theorem growTreeOnLeft (l r : ℕ) (sizes : Fin 3 → ℕ) (M : Bonds) (c : Fin 3)
    (room : sizes c < r) (fit : bondsFit l r sizes M) (conn : bondsConnect l r M) :
    ∃ N, bondsFit (l+1) r (fun i => sizes i + if i = c then 1 else 0) N ∧
      bondsConnect (l+1) r N := by
  classical
  have hc : ((M c).image Prod.snd).card < (Finset.range r).card := by
    rw [Finset.card_image_of_injOn (fit c).2.2.2, (fit c).1, Finset.card_range]
    exact room
  obtain ⟨b, hb, unused⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  have hb' : b < r := Finset.mem_range.mp hb
  let N : Bonds := fun i => if i = c then insert (l,b) (M i) else M i
  refine ⟨N, ?_, addLeaf l r M c b hb' conn⟩
  intro i
  by_cases h : i = c
  · subst i
    have freshLeft : ∀ t ∈ M c, t.1 ≠ l := fun t ht => (fit c).2.1 t ht |>.1.ne
    have freshRight : ∀ t ∈ M c, t.2 ≠ b := by
      intro t ht eq
      apply unused
      rw [← eq]
      exact Finset.mem_image_of_mem Prod.snd ht
    have fresh : (l,b) ∉ M c := fun h => freshLeft (l,b) h rfl
    simp only [N, ite_eq_left rfl, ite_true]
    refine ⟨by rw [Finset.card_insert_of_notMem fresh, (fit c).1], ?_, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ⟨Nat.lt_succ_self l, hb'⟩
      · exact ⟨Nat.lt_succ_of_lt ((fit c).2.1 t ht).1, ((fit c).2.1 t ht).2⟩
    · intro x hx y hy eq
      rcases Finset.mem_insert.mp hx with rfl | hx <;> rcases Finset.mem_insert.mp hy with rfl | hy
      · rfl
      · exact (freshLeft y hy eq.symm).elim
      · exact (freshLeft x hx eq).elim
      · exact (fit c).2.2.1 hx hy eq
    · intro x hx y hy eq
      rcases Finset.mem_insert.mp hx with rfl | hx <;> rcases Finset.mem_insert.mp hy with rfl | hy
      · rfl
      · exact (freshRight y hy eq.symm).elim
      · exact (freshRight x hx eq).elim
      · exact (fit c).2.2.2 hx hy eq
  · simp only [N, ite_eq_right h, Nat.add_zero]
    refine ⟨(fit i).1, ?_, (fit i).2.2⟩
    intro t ht
    exact ⟨Nat.lt_succ_of_lt ((fit i).2.1 t ht).1, ((fit i).2.1 t ht).2⟩

theorem swapBonds (l r : ℕ) (sizes : Fin 3 → ℕ) (M : Bonds)
    (fit : bondsFit l r sizes M) (conn : bondsConnect l r M) :
    ∃ N, bondsFit r l sizes N ∧ bondsConnect r l N := by
  let swap : (ℕ × ℕ) ↪ (ℕ × ℕ) := (Equiv.prodComm ℕ ℕ).toEmbedding
  let N : Bonds := fun i => (M i).map swap
  refine ⟨N, ?_, ?_⟩
  · intro i
    refine ⟨by simpa [N] using (fit i).1, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp ht
      exact ⟨((fit i).2.1 p hp).2, ((fit i).2.1 p hp).1⟩
    · intro a ha b hb eq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hb
      exact congrArg swap ((fit i).2.2.2 hp hq eq)
    · intro a ha b hb eq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hb
      exact congrArg swap ((fit i).2.2.1 hp hq eq)
  · intro x y hx hy
    have vertices {z} (hz : orderedVertex r l z) : orderedVertex l r z.swap := by
      cases z <;> exact hz
    have edgeLift a b (hab : bondAdj M a b) : bondAdj N a.swap b.swap := by
      cases a <;> cases b <;> simp only [bondAdj, Sum.swap] at hab ⊢ <;>
        exact hab.imp (fun i hi => Finset.mem_map.mpr ⟨_, hi, rfl⟩)
    have path := Relation.ReflTransGen.lift Sum.swap edgeLift x.swap y.swap
      (conn x.swap y.swap (vertices hx) (vertices hy))
    simpa [Function.onFun] using path

theorem realizeTree
    (choose : ∀ l r : ℕ, ∀ e : Fin 3 → ℕ, r ≤ l → 1 < l+r →
      (∀ i, e i ≤ l ∧ e i ≤ r) → (∑ i, e i) + 1 = l+r →
      ∃ c : Fin 3, 0 < e c ∧ ∀ i, e i - (if i = c then 1 else 0) ≤ l-1)
    (l r : ℕ) (sizes : Fin 3 → ℕ) (nonempty : 0 < l+r)
    (cap : ∀ i, sizes i ≤ l ∧ sizes i ≤ r) (count : (∑ i, sizes i) + 1 = l+r) :
    ∃ M, bondsFit l r sizes M ∧ bondsConnect l r M := by
  classical
  have main (n : ℕ) : ∀ l r : ℕ, ∀ e : Fin 3 → ℕ, l+r < n → 0 < l+r →
      (∀ i, e i ≤ l ∧ e i ≤ r) → (∑ i, e i) + 1 = l+r →
      ∃ M, bondsFit l r e M ∧ bondsConnect l r M := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro l r e hn hp caps total
      by_cases one : l+r = 1
      · have countsZero (i : Fin 3) : e i = 0 := by
          have g := caps i
          omega
        refine ⟨fun _ => ∅, ?_, ?_⟩
        · intro i
          simp [countsZero]
        · intro x y hx hy
          have equal : x = y := by
            cases x <;> cases y <;> simp [orderedVertex] at hx hy ⊢ <;> omega
          subst y
          exact Relation.ReflTransGen.refl
      have step (a b : ℕ) (same : a+b = l+r) (ordered : b ≤ a)
          (fit : ∀ i, e i ≤ a ∧ e i ≤ b) : ∃ M, bondsFit a b e M ∧ bondsConnect a b M := by
        obtain ⟨c, hc, reduced⟩ := choose a b e ordered (by omega) fit (by omega)
        let sub (i : Fin 3) := e i - (if i = c then 1 else 0)
        have inc (i : Fin 3) : sub i + (if i = c then 1 else 0) = e i := by
          by_cases h : i = c <;> simp [sub, h] <;> omega
        have countEq : (∑ i, sub i) + 1 = ∑ i, e i := by
          calc
            _ = ∑ i, (sub i + if i = c then 1 else 0) := by simp [Finset.sum_add_distrib]
            _ = _ := Finset.sum_congr rfl (fun i _ => inc i)
        obtain ⟨M, hM, conn⟩ := ih (a-1) b sub (by omega) (by omega)
          (fun i => ⟨reduced i, (Nat.sub_le ..).trans (fit i).2⟩) (by omega)
        have need : sub c < b := by
          have capB := (fit c).2
          simp [sub]
          omega
        obtain ⟨N, hN, connected⟩ := growTreeOnLeft (a-1) b sub M c need hM conn
        have aEq : a-1+1 = a := by omega
        have eEq : (fun i => sub i + if i = c then 1 else 0) = e := funext inc
        exact ⟨N, by simpa only [aEq, eEq] using hN, by simpa only [aEq] using connected⟩
      by_cases lr : r ≤ l
      · exact step l r rfl lr caps
      · obtain ⟨M, hM, conn⟩ := step r l (Nat.add_comm _ _) (by omega)
          (fun i => And.comm.mp (caps i))
        exact swapBonds r l e M hM conn
  exact main (l+r+1) l r sizes (by omega) nonempty cap count

end PEqualNP.Outside.L_meta_61148_aux

namespace PEqualNP.Outside.L_meta_61148_aux

theorem trimCounts (e : Fin 3 → ℕ) (k : ℕ) (h : k ≤ ∑ i, e i) :
    ∃ a : Fin 3 → ℕ, (∀ i, a i ≤ e i) ∧ (∑ i, a i) = k := by
  rw [Fin.sum_univ_three] at h
  let x := min (e 0) k
  let y := min (e 1) (k - x)
  let z := k - x - y
  let a : Fin 3 → ℕ := ![x, y, z]
  refine ⟨a, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [a, x, y, z] <;> omega
  · rw [Fin.sum_univ_three]
    simp [a, x, y, z] <;> omega

theorem chooseLeafColor (l r : ℕ) (e : Fin 3 → ℕ)
    (ordered : r ≤ l) (nontrivial : 1 < l + r)
    (cap : ∀ i, e i ≤ l ∧ e i ≤ r)
    (total : (∑ i, e i) + 1 = l + r) :
    ∃ c : Fin 3, 0 < e c ∧
      ∀ i : Fin 3, e i - (if i = c then 1 else 0) ≤ l - 1 := by
  rw [Fin.sum_univ_three] at total
  have h0 := (cap 0).1
  have h1 := (cap 1).1
  have h2 := (cap 2).1
  have g0 := (cap 0).2
  have g1 := (cap 1).2
  have g2 := (cap 2).2
  by_cases s0 : e 0 = l
  · refine ⟨0, by omega, ?_⟩
    intro i
    fin_cases i <;> simp <;> omega
  by_cases s1 : e 1 = l
  · refine ⟨1, by omega, ?_⟩
    intro i
    fin_cases i <;> simp <;> omega
  by_cases s2 : e 2 = l
  · refine ⟨2, by omega, ?_⟩
    intro i
    fin_cases i <;> simp <;> omega
  have small (i : Fin 3) : e i ≤ l - 1 := by
    fin_cases i <;> simp <;> omega
  have positive : ∃ i : Fin 3, 0 < e i := by
    by_contra! h
    have q0 := h 0
    have q1 := h 1
    have q2 := h 2
    omega
  obtain ⟨i, hi⟩ := positive
  exact ⟨i, hi, fun j => (Nat.sub_le ..).trans (small j)⟩

end PEqualNP.Outside.L_meta_61148_aux

namespace PEqualNP.Outside.L_meta_61148_aux

theorem connectedChoices {V : Type*} (edge : V → V → Prop)
    (connected : ∀ x y, Relation.ReflTransGen edge x y)
    (start : V) (left chosen : V → Prop)
    (hl : ∀ {a b}, edge a b → (left a ↔ ¬ left b))
    (hc : ∀ {a b}, edge a b → (chosen a ↔ ¬ chosen b)) :
    (∀ a, chosen a ↔ left a) ∨ (∀ a, chosen a ↔ ¬ left a) := by
  classical
  have same {v} (path : Relation.ReflTransGen edge start v) :
      (chosen start ↔ left start) → (chosen v ↔ left v) := by
    induction path with
    | refl => exact id
    | tail _ ab ih =>
      intro h
      have mid := ih h
      have ha := hl ab
      have hb := hc ab
      tauto
  have opposite {v} (path : Relation.ReflTransGen edge start v) :
      (chosen start ↔ ¬ left start) → (chosen v ↔ ¬ left v) := by
    induction path with
    | refl => exact id
    | tail _ ab ih =>
      intro h
      have mid := ih h
      have ha := hl ab
      have hb := hc ab
      tauto
  by_cases h : chosen start ↔ left start
  · exact Or.inl (fun v => same (connected start v) h)
  · exact Or.inr (fun v => opposite (connected start v) (by tauto))

theorem connectedChoicesOn {V : Type*} (edge : V → V → Prop) (valid : V → Prop)
    (start : V) (connected : ∀ y, valid y → Relation.ReflTransGen edge start y)
    (left chosen : V → Prop)
    (hl : ∀ {a b}, edge a b → (left a ↔ ¬ left b))
    (hc : ∀ {a b}, edge a b → (chosen a ↔ ¬ chosen b)) :
    (∀ a, valid a → (chosen a ↔ left a)) ∨ (∀ a, valid a → (chosen a ↔ ¬ left a)) := by
  classical
  have same {v} (path : Relation.ReflTransGen edge start v) :
      (chosen start ↔ left start) → (chosen v ↔ left v) := by
    induction path with
    | refl => exact id
    | tail _ ab ih =>
      intro h
      have mid := ih h
      have ha := hl ab
      have hb := hc ab
      tauto
  have opposite {v} (path : Relation.ReflTransGen edge start v) :
      (chosen start ↔ ¬ left start) → (chosen v ↔ ¬ left v) := by
    induction path with
    | refl => exact id
    | tail _ ab ih =>
      intro h
      have mid := ih h
      have ha := hl ab
      have hb := hc ab
      tauto
  by_cases h : chosen start ↔ left start
  · exact Or.inl (fun v hv => same (connected v hv) h)
  · exact Or.inr (fun v hv => opposite (connected v hv) (by tauto))

theorem connectivityOfChoices {V : Type*} (edge : V → V → Prop)
    (symmetric : ∀ {a b}, edge a b → edge b a) (left : V → Prop)
    (hl : ∀ {a b}, edge a b → (left a ↔ ¬ left b))
    (unique : ∀ chosen : V → Prop,
      (∀ {a b}, edge a b → (chosen a ↔ ¬ chosen b)) →
      (∀ a, chosen a ↔ left a) ∨ (∀ a, chosen a ↔ ¬ left a)) :
    ∀ x y, Relation.ReflTransGen edge x y := by
  classical
  intro x y
  by_contra unreachable
  let seen := Relation.ReflTransGen edge x
  let chosen (a : V) : Prop := if seen a then left a else ¬ left a
  have alternates {a b} (ab : edge a b) : chosen a ↔ ¬ chosen b := by
    have hab : seen a ↔ seen b := ⟨fun h => h.tail ab, fun h => h.tail (symmetric ab)⟩
    have sides := hl ab
    by_cases ha : seen a
    · simpa [chosen, ha, hab.mp ha] using sides
    · have hb : ¬ seen b := fun h => ha (hab.mpr h)
      simp only [chosen, ite_eq_right ha, ite_eq_right hb]
      tauto
  rcases unique chosen alternates with eq | neq
  · have hy := eq y
    have hy' : ¬ seen y := unreachable
    simp only [chosen, ite_eq_right hy'] at hy
    tauto
  · have hx := neq x
    have root : seen x := Relation.ReflTransGen.refl
    simp only [chosen, ite_eq_left root] at hx
    tauto

theorem enclosedPair {V : Type*} (edge : V → V → Prop) (x y : V)
    (atX : ∀ z, edge x z → z = y) (atY : ∀ z, edge y z → z = x)
    {z : V} (path : Relation.ReflTransGen edge x z) : z = x ∨ z = y := by
  induction path with
  | refl => exact Or.inl rfl
  | tail _ edgeStep prior =>
    rcases prior with rfl | rfl
    · exact Or.inr (atX _ edgeStep)
    · exact Or.inl (atY _ edgeStep)

end PEqualNP.Outside.L_meta_61148_aux

namespace PEqualNP.Outside.L_meta_61148_aux

theorem connectedEdgeCount {V : Type*} [Fintype V] [Nonempty V]
    {J : Type*} (labels : Finset J) (ends : J → Sym2 V)
    (connected : ∀ a b, Relation.ReflTransGen
      (fun x y => (∃ j ∈ labels, ends j = s(x,y)) ∧ x ≠ y) a b) :
    Fintype.card V ≤ labels.card + 1 := by
  classical
  let keys := labels.image ends
  let G : SimpleGraph V := SimpleGraph.fromEdgeSet (keys : Set (Sym2 V))
  have same : (fun x y => (∃ j ∈ labels, ends j = s(x,y)) ∧ x ≠ y) ≤ G.Adj := by
    intro a b h
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨Finset.mem_image.mpr h.1, h.2⟩
  have connG : G.Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨?_, inferInstance⟩
    intro a b
    exact (SimpleGraph.reachable_iff_reflTransGen a b).mpr
      (Relation.ReflTransGen.mono same a b (connected a b))
  have el : G.edgeFinset ⊆ keys := by
    intro e he
    have hu : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
    change e ∈ (SimpleGraph.fromEdgeSet (keys : Set (Sym2 V))).edgeSet at hu
    rw [SimpleGraph.edgeSet_fromEdgeSet] at hu
    exact hu.1
  have edges : G.edgeFinset.card ≤ labels.card :=
    (Finset.card_le_card el).trans Finset.card_image_le
  have bound := connG.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at bound
  omega

end PEqualNP.Outside.L_meta_61148_aux

namespace PEqualNP.Outside.L_meta_61148_aux

theorem growMatching {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) (left : Set.InjOn Prod.fst (E : Set (L × R)))
    (right : Set.InjOn Prod.snd (E : Set (L × R)))
    (roomL : E.card < Fintype.card L) (roomR : E.card < Fintype.card R) :
    ∃ F : Finset (L × R), E ⊆ F ∧ F.card = E.card + 1 ∧
      Set.InjOn Prod.fst (F : Set (L × R)) ∧ Set.InjOn Prod.snd (F : Set (L × R)) := by
  have hL : (E.image Prod.fst).card < (Finset.univ : Finset L).card := by
    simpa [Finset.card_image_of_injOn left] using roomL
  have hR : (E.image Prod.snd).card < (Finset.univ : Finset R).card := by
    simpa [Finset.card_image_of_injOn right] using roomR
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hL
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hR
  let e : L × R := (a,b)
  have he : e ∉ E := fun h => ha (Finset.mem_image_of_mem Prod.fst h)
  refine ⟨insert e E, Finset.subset_insert _ _, Finset.card_insert_of_notMem he, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · rfl
      · apply (ha ?_).elim
        change a = y.1 at hxy
        rw [hxy]
        exact Finset.mem_image_of_mem Prod.fst hy
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · apply (ha ?_).elim
        change x.1 = a at hxy
        rw [← hxy]
        exact Finset.mem_image_of_mem Prod.fst hx
      · exact left hx hy hxy
  · intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · rfl
      · apply (hb ?_).elim
        change b = y.2 at hxy
        rw [hxy]
        exact Finset.mem_image_of_mem Prod.snd hy
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · apply (hb ?_).elim
        change x.2 = b at hxy
        rw [← hxy]
        exact Finset.mem_image_of_mem Prod.snd hx
      · exact right hx hy hxy

theorem extendMatching {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) (left : Set.InjOn Prod.fst (E : Set (L × R)))
    (right : Set.InjOn Prod.snd (E : Set (L × R))) (k : ℕ)
    (start : E.card ≤ k) (capL : k ≤ Fintype.card L) (capR : k ≤ Fintype.card R) :
    ∃ F : Finset (L × R), E ⊆ F ∧ F.card = k ∧
      Set.InjOn Prod.fst (F : Set (L × R)) ∧ Set.InjOn Prod.snd (F : Set (L × R)) := by
  induction k, start using Nat.le_induction with
  | base => exact ⟨E, fun _ h => h, rfl, left, right⟩
  | succ k lower ih =>
    obtain ⟨F, hEF, hk, hFL, hFR⟩ := ih (by omega) (by omega)
    obtain ⟨G, hFG, hg, hGL, hGR⟩ := growMatching F hFL hFR (by omega) (by omega)
    exact ⟨G, hEF.trans hFG, by omega, hGL, hGR⟩

theorem extendNumbered (l r k : ℕ) (E : Finset (ℕ × ℕ))
    (bounds : ∀ t ∈ E, t.1 < l ∧ t.2 < r)
    (left : Set.InjOn Prod.fst (E : Set (ℕ × ℕ)))
    (right : Set.InjOn Prod.snd (E : Set (ℕ × ℕ)))
    (start : E.card ≤ k) (capL : k ≤ l) (capR : k ≤ r) :
    ∃ F : Finset (ℕ × ℕ), E ⊆ F ∧ F.card = k ∧
      (∀ t ∈ F, t.1 < l ∧ t.2 < r) ∧
      Set.InjOn Prod.fst (F : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (F : Set (ℕ × ℕ)) := by
  let forget : (Fin l × Fin r) ↪ (ℕ × ℕ) :=
    ⟨fun z => (z.1.val,z.2.val), by
      intro a b h
      exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))⟩
  let lift : E → Fin l × Fin r := fun z =>
    (⟨z.val.1,(bounds z.val z.property).1⟩, ⟨z.val.2,(bounds z.val z.property).2⟩)
  have hlift : Function.Injective lift := by
    intro a b h
    apply Subtype.ext
    exact congrArg forget h
  let startSet := E.attach.map (⟨lift,hlift⟩ : E ↪ Fin l × Fin r)
  have start_card : startSet.card = E.card := by simp [startSet]
  have start_mem {t} (h : t ∈ startSet) : forget t ∈ E := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp h
    exact p.property
  have hL : Set.InjOn Prod.fst (startSet : Set (Fin l × Fin r)) := by
    intro a ha b hb eq
    exact forget.injective (left (start_mem ha) (start_mem hb) (congrArg Fin.val eq))
  have hR : Set.InjOn Prod.snd (startSet : Set (Fin l × Fin r)) := by
    intro a ha b hb eq
    exact forget.injective (right (start_mem ha) (start_mem hb) (congrArg Fin.val eq))
  obtain ⟨J, above, cardJ, jl, jr⟩ := extendMatching startSet hL hR k
    (start_card ▸ start) (by simpa using capL) (by simpa using capR)
  refine ⟨J.map forget, ?_, by simpa using cardJ, ?_, ?_, ?_⟩
  · intro z hz
    exact Finset.mem_map.mpr ⟨lift ⟨z,hz⟩,
      above (Finset.mem_map.mpr ⟨⟨z,hz⟩, Finset.mem_attach _ _, rfl⟩), rfl⟩
  · intro z hz
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hz
    exact ⟨t.1.isLt,t.2.isLt⟩
  · intro a ha b hb eq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    exact congrArg forget (jl hx hy (Fin.ext eq))
  · intro a ha b hb eq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    exact congrArg forget (jr hx hy (Fin.ext eq))

end PEqualNP.Outside.L_meta_61148_aux

namespace PEqualNP.Outside.L_meta_61148_aux

abbrev Triple := Fin 3 → ℕ

def degree (W : Finset Triple) (i : Fin 3) (j : ℕ) : ℕ :=
  (W.filter (fun t => t i = j)).card

def PrivateCover (p d : Fin 3 → ℕ) (B W : Finset Triple) : Prop :=
  ∀ i j, p i+d i ≤ j → 0 < degree B i j → degree W i j = 1

def PhysicalSwitch (p d : Fin 3 → ℕ) (v : ℕ) : Prop :=
  ∃ B P Q : Finset Triple, B.card ≤ v ∧ P ∪ Q = B ∧ Disjoint P Q ∧ P ≠ Q ∧
    (∀ i j, j < p i+d i →
      degree P i j = (if j < p i then 1 else 0) ∧ degree Q i j = (if j < p i then 0 else 1)) ∧
    (∀ i j, p i+d i ≤ j → degree B i j = 0 ∨ degree B i j = 2) ∧
    ∀ W : Finset Triple, W ⊆ B → (PrivateCover p d B W ↔ W = P ∨ W = Q)

def PrivateLabels (p d : Fin 3 → ℕ) (B : Finset Triple) : Finset (Fin 3 × ℕ) :=
  (Finset.univ : Finset (Fin 3)).biUnion (fun i =>
    ((B.image (fun t => t i)).filter (fun j => p i+d i ≤ j)).map
      ⟨Prod.mk i, by intro a b h; exact congrArg Prod.snd h⟩)

theorem memPrivateLabels (p d : Fin 3 → ℕ) (B : Finset Triple) (i : Fin 3) (j : ℕ) :
    (i,j) ∈ PrivateLabels p d B ↔ p i+d i ≤ j ∧ 0 < degree B i j := by
  classical
  simp only [PrivateLabels, Finset.mem_biUnion, Finset.mem_univ, true_and, degree]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨a, ha, eq⟩ := Finset.mem_map.mp hk
    have hki := congrArg Prod.fst eq
    have haj := congrArg Prod.snd eq
    change k = i at hki
    change a = j at haj
    subst k
    subst a
    obtain ⟨member, hsmall⟩ := Finset.mem_filter.mp ha
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp member
    exact ⟨hsmall, Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht,he⟩⟩⟩
  · rintro ⟨hsmall, hpos⟩
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    have ⟨hin, heq⟩ := Finset.mem_filter.mp ht
    exact ⟨i, Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨t,hin,heq⟩,hsmall⟩, rfl⟩⟩

theorem cardPrivateLabels (p d : Fin 3 → ℕ) (B : Finset Triple) :
    (PrivateLabels p d B).card = ∑ i, ((B.image (fun t => t i)).filter (fun j => p i+d i ≤ j)).card := by
  classical
  unfold PrivateLabels
  rw [Finset.card_biUnion]
  · simp
  · intro i hi j hj ne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht hs
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp ht
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hs
    exact ne (congrArg Prod.fst (ha.trans hb.symm))

end PEqualNP.Outside.L_meta_61148_aux

namespace PEqualNP.Outside.L_meta_61148_aux

theorem assignShore {V : Type*} [Fintype V] [DecidableEq V] (p k : ℕ)
    (privateOrder : Fin k ↪ V) (cardV : Fintype.card V = p+k) :
    ∃ label : V ≃ (Fin p ⊕ Fin k), ∀ i, label (privateOrder i) = Sum.inr i := by
  let privateSet : Finset V := (Finset.univ : Finset (Fin k)).map privateOrder
  let visibleSet : Finset V := Finset.univ \ privateSet
  have visibleCount : visibleSet.card = p := by
    have hs : privateSet ⊆ (Finset.univ : Finset V) := Finset.subset_univ _
    have cardK : privateSet.card = k := by simp [privateSet]
    rw [show visibleSet = Finset.univ \ privateSet from rfl, Finset.card_sdiff_of_subset hs,
      Finset.card_univ, cardV, cardK]
    omega
  let visibleOrder := visibleSet.equivFinOfCardEq visibleCount
  let toVertex : Fin p ⊕ Fin k → V :=
    Sum.elim (fun i => (visibleOrder.symm i).val) privateOrder
  have inVisible (i : Fin p) : (visibleOrder.symm i).val ∈ visibleSet :=
    (visibleOrder.symm i).property
  have inPrivate (i : Fin k) : privateOrder i ∈ privateSet :=
    Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have inj : Function.Injective toVertex := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        exact congrArg Sum.inl (visibleOrder.symm.injective (Subtype.ext h))
      | inr b =>
        change (visibleOrder.symm a).val = privateOrder b at h
        exact ((Finset.mem_sdiff.mp (inVisible a)).2
          (show (visibleOrder.symm a).val ∈ privateSet from h.symm ▸ inPrivate b)).elim
    | inr a =>
      cases b with
      | inl b =>
        change privateOrder a = (visibleOrder.symm b).val at h
        exact ((Finset.mem_sdiff.mp (inVisible b)).2
          (show (visibleOrder.symm b).val ∈ privateSet from h ▸ inPrivate a)).elim
      | inr b => exact congrArg Sum.inr (privateOrder.injective h)
  have surj : Function.Surjective toVertex := by
    intro a
    by_cases ha : a ∈ privateSet
    · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp ha
      exact ⟨Sum.inr i, hi⟩
    · have hv : a ∈ visibleSet := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩
      exact ⟨Sum.inl (visibleOrder ⟨a,hv⟩), congrArg Subtype.val (visibleOrder.symm_apply_apply ⟨a,hv⟩)⟩
  let e := Equiv.ofBijective toVertex ⟨inj,surj⟩
  exact ⟨e.symm, fun i => e.symm_apply_apply (.inr i)⟩

def slotNumber {p k : ℕ} (visibleStart privateStart : ℕ) : Fin p ⊕ Fin k → ℕ
  | .inl i => visibleStart + i.val
  | .inr i => privateStart + i.val

theorem slotNumberInj {p k : ℕ} (v d : ℕ) (separate : v+p ≤ d) :
    Function.Injective (slotNumber (p := p) (k := k) v d) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      exact congrArg Sum.inl (Fin.ext (by simp [slotNumber] at h; omega))
    | inr b =>
      have av := a.isLt
      simp [slotNumber] at h
      omega
  | inr a =>
    cases b with
    | inl b =>
      have bv := b.isLt
      simp [slotNumber] at h
      omega
    | inr b =>
      exact congrArg Sum.inr (Fin.ext (by simp [slotNumber] at h; omega))

theorem numberBank (l r p d : ℕ) (M : Finset (ℕ × ℕ))
    (leftTotal : l = p + M.card) (rightTotal : r = d + M.card)
    (within : ∀ t ∈ M, t.1 < l ∧ t.2 < r)
    (injl : Set.InjOn Prod.fst (M : Set (ℕ × ℕ)))
    (injr : Set.InjOn Prod.snd (M : Set (ℕ × ℕ))) :
    ∃ (A : Fin l → ℕ) (B : Fin r → ℕ),
      Function.Injective A ∧ Function.Injective B ∧
      (∀ j < p+d, (∃ a, A a = j) ↔ j < p) ∧
      (∀ j < p+d, (∃ b, B b = j) ↔ p ≤ j) ∧
      (∀ a b, (p+d ≤ A a ∧ A a = B b) ↔ (a.val,b.val) ∈ M) ∧
      (∀ a, p+d ≤ A a → ∃ b, A a = B b) ∧
      (∀ b, p+d ≤ B b → ∃ a, A a = B b) := by
  let E := M.equivFin.symm
  let L : Fin M.card ↪ Fin l := ⟨fun i => ⟨(E i).val.1, (within _ (E i).property).1⟩, by
    intro i j h
    exact E.injective (Subtype.ext (injl (E i).property (E j).property (congrArg Fin.val h)))⟩
  let R : Fin M.card ↪ Fin r := ⟨fun i => ⟨(E i).val.2, (within _ (E i).property).2⟩, by
    intro i j h
    exact E.injective (Subtype.ext (injr (E i).property (E j).property (congrArg Fin.val h)))⟩
  obtain ⟨f, hf⟩ := assignShore p M.card L (by simpa using leftTotal)
  obtain ⟨g, hg⟩ := assignShore d M.card R (by simpa using rightTotal)
  let A := fun a => slotNumber 0 (p+d) (f a)
  let B := fun b => slotNumber p (p+d) (g b)
  have hwL {a : Fin l} (h : p+d ≤ A a) : ∃ i, a = L i := by
    cases he : f a with
    | inl i =>
      have hi := i.isLt
      simp [A, he, slotNumber] at h
      omega
    | inr i => exact ⟨i, f.injective (he.trans (hf i).symm)⟩
  have hwR {b : Fin r} (h : p+d ≤ B b) : ∃ i, b = R i := by
    cases he : g b with
    | inl i =>
      have hi := i.isLt
      simp [B, he, slotNumber] at h
      omega
    | inr i => exact ⟨i, g.injective (he.trans (hg i).symm)⟩
  have left (i) : A (L i) = p+d+i.val := by simp [A, hf, slotNumber]
  have right (i) : B (R i) = p+d+i.val := by simp [B, hg, slotNumber]
  refine ⟨A, B, (slotNumberInj _ _ (by omega)).comp f.injective,
    (slotNumberInj _ _ (by omega)).comp g.injective, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    constructor
    · rintro ⟨a, h⟩
      unfold A at h
      cases he : f a with
      | inl i =>
        have hi := i.isLt
        simp [he, slotNumber] at h
        omega
      | inr i => simp [he, slotNumber] at h; omega
    · intro h
      exact ⟨f.symm (.inl ⟨j,h⟩), by simp [A, slotNumber]⟩
  · intro j hj
    constructor
    · rintro ⟨b, h⟩
      cases he : g b <;> simp [B, he, slotNumber] at h <;> omega
    · intro h
      have hd : j-p < d := by omega
      refine ⟨g.symm (.inl ⟨j-p,hd⟩), ?_⟩
      simp [B, slotNumber]
      omega
  · intro a b
    constructor
    · rintro ⟨h, eq⟩
      obtain ⟨i, rfl⟩ := hwL h
      obtain ⟨j, rfl⟩ := hwR (eq ▸ h)
      rw [left, right] at eq
      have same : i = j := Fin.ext (by omega)
      subst j
      exact (E i).property
    · intro h
      let i := M.equivFin ⟨(a.val,b.val),h⟩
      have hi : E i = ⟨(a.val,b.val),h⟩ := M.equivFin.symm_apply_apply _
      have ha : L i = a := Fin.ext (congrArg (fun z : M => z.val.1) hi)
      have hb : R i = b := Fin.ext (congrArg (fun z : M => z.val.2) hi)
      rw [← ha, ← hb, left, right]
      omega
  · intro a h
    obtain ⟨i, rfl⟩ := hwL h
    exact ⟨R i, (left i).trans (right i).symm⟩
  · intro b h
    obtain ⟨i, rfl⟩ := hwR h
    exact ⟨L i, (left i).trans (right i).symm⟩

theorem injectiveFiber {V L : Type*} [DecidableEq V] [DecidableEq L]
    (S : Finset V) (f : V → L) (injective : Set.InjOn f (S : Set V)) (x : L) :
    (S.filter (fun v => f v = x)).card = if ∃ v ∈ S, f v = x then 1 else 0 := by
  classical
  split
  next present =>
    obtain ⟨a, ha, eq⟩ := present
    have single : S.filter (fun v => f v = x) = {a} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => injective h.1 ha (h.2.trans eq.symm), fun h => h.symm ▸ ⟨ha,eq⟩⟩
    rw [single, Finset.card_singleton]
  next absent =>
    have empty : S.filter (fun v => f v = x) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact absent ⟨v,(Finset.mem_filter.mp hv).1,(Finset.mem_filter.mp hv).2⟩
    simp [empty]

theorem twoFiber {V L : Type*} [DecidableEq V] [DecidableEq L]
    (S W : Finset V) (f : V → L) (x : L) (a b : V) (distinct : a ≠ b)
    (sub : W ⊆ S) (whole : S.filter (fun v => f v = x) = {a,b}) :
    (W.filter (fun v => f v = x)).card = 1 ↔ (a ∈ W ↔ b ∉ W) := by
  classical
  have parts : W.filter (fun v => f v = x) = ({a,b} : Finset V).filter (fun v => v ∈ W) := by
    ext v
    simp only [Finset.mem_filter]
    rw [← whole, Finset.mem_filter]
    exact ⟨fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩
  rw [parts, Finset.filter_insert, Finset.filter_singleton]
  by_cases ha : a ∈ W <;> by_cases hb : b ∈ W <;> simp [ha, hb, distinct]

end PEqualNP.Outside.L_meta_61148_aux

namespace PEqualNP.Outside.L_meta_61148_aux

theorem realizeConnected (l r : ℕ) (sizes : Fin 3 → ℕ) (nonempty : 0 < l+r)
    (cap : ∀ i, sizes i ≤ l ∧ sizes i ≤ r)
    (enough : l+r ≤ 1 + ∑ i, sizes i) :
    ∃ M, bondsFit l r sizes M ∧ bondsConnect l r M := by
  obtain ⟨counts, below, total⟩ := trimCounts sizes (l+r-1) (by omega)
  obtain ⟨small, hsmall, conn⟩ := realizeTree chooseLeafColor l r counts nonempty
    (fun i => ⟨(below i).trans (cap i).1, (below i).trans (cap i).2⟩) (by omega)
  have extension (i : Fin 3) := extendNumbered l r (sizes i) (small i) (hsmall i).2.1
    (hsmall i).2.2.1 (hsmall i).2.2.2 (by rw [(hsmall i).1]; exact below i) (cap i).1 (cap i).2
  choose M included number valid injectL injectR using extension
  refine ⟨M, fun i => ⟨number i, valid i, injectL i, injectR i⟩, ?_⟩
  have addEdges : ∀ a b, bondAdj small a b → bondAdj M a b := by
    intro a b hab
    cases a <;> cases b <;> simp only [bondAdj] at hab ⊢ <;>
      exact hab.imp (fun i hi => included i hi)
  exact fun x y hx hy => Relation.ReflTransGen.mono addEdges x y (conn x y hx hy)

end PEqualNP.Outside.L_meta_61148_aux

namespace PEqualNP.Outside.L_meta_61148_aux

theorem tripleLabelsInjective (l r : ℕ) (p d : Fin 3 → ℕ) (M : Bonds)
    (sizes : Fin 3 → ℕ) (fit : bondsFit l r sizes M) (conn : bondsConnect l r M)
    (A : Fin 3 → Fin l → ℕ) (B : Fin 3 → Fin r → ℕ)
    (leftInj : ∀ i, Function.Injective (A i)) (rightInj : ∀ i, Function.Injective (B i))
    (portsL : ∀ i j, j < p i+d i → ((∃ a, A i a = j) ↔ j < p i))
    (portsR : ∀ i j, j < p i+d i → ((∃ b, B i b = j) ↔ p i ≤ j))
    (pairs : ∀ i a b, (p i+d i ≤ A i a ∧ A i a = B i b) ↔ (a.val,b.val) ∈ M i)
    (visible : 0 < ∑ i, (p i + d i)) :
    Function.Injective (fun (v : Fin l ⊕ Fin r) (i : Fin 3) => v.elim (A i) (B i)) := by
  have across (a : Fin l) (b : Fin r) (same : ∀ i, A i a = B i b) : False := by
    have both (i : Fin 3) : p i+d i ≤ A i a := by
      by_contra! low
      have hL := (portsL i (A i a) low).mp ⟨a,rfl⟩
      have hR := (portsR i (A i a) low).mp ⟨b,(same i).symm⟩
      omega
    have paired (i : Fin 3) : (a.val,b.val) ∈ M i := (pairs i a b).mp ⟨both i,same i⟩
    have onlyL (z : ℕ ⊕ ℕ) (e : bondAdj M (.inl a.val) z) : z = .inr b.val := by
      cases z with
      | inl n => cases e
      | inr n =>
        obtain ⟨i, h⟩ := e
        exact congrArg Sum.inr (congrArg Prod.snd ((fit i).2.2.1 h (paired i) rfl))
    have onlyR (z : ℕ ⊕ ℕ) (e : bondAdj M (.inr b.val) z) : z = .inl a.val := by
      cases z with
      | inl n =>
        obtain ⟨i, h⟩ := e
        exact congrArg Sum.inl (congrArg Prod.fst ((fit i).2.2.2 h (paired i) rfl))
      | inr n => cases e
    have oneL (x : Fin l) : x = a := by
      rcases enclosedPair _ _ _ onlyL onlyR (conn (.inl a.val) (.inl x.val) a.isLt x.isLt) with h | h
      · exact Fin.ext (Sum.inl.inj h)
      · cases h
    have oneR (x : Fin r) : x = b := by
      rcases enclosedPair _ _ _ onlyL onlyR (conn (.inl a.val) (.inr x.val) a.isLt x.isLt) with h | h
      · cases h
      · exact Fin.ext (Sum.inr.inj h)
    have zeroL (i : Fin 3) : p i = 0 := by
      by_contra hp
      have lt : 0 < p i := Nat.pos_of_ne_zero hp
      obtain ⟨v, hv⟩ := (portsL i 0 (by omega)).mpr lt
      rw [oneL v] at hv
      have bound := both i
      omega
    have zeroR (i : Fin 3) : d i = 0 := by
      by_contra hd
      have lt : 0 < d i := Nat.pos_of_ne_zero hd
      obtain ⟨v, hv⟩ := (portsR i (p i) (by omega)).mpr (Nat.le_refl _)
      rw [oneR v, ← same i] at hv
      have bound := both i
      omega
    simp [zeroL, zeroR] at visible
  intro x y h
  cases x with
  | inl a =>
    cases y with
    | inl b => exact congrArg Sum.inl (leftInj 0 (congrFun h 0))
    | inr b => exact (across a b (congrFun h)).elim
  | inr a =>
    cases y with
    | inl b => exact (across b a (congrFun h.symm)).elim
    | inr b => exact congrArg Sum.inr (rightInj 0 (congrFun h 0))

end PEqualNP.Outside.L_meta_61148_aux

namespace PEqualNP.Outside.L_meta_61148_aux

theorem necessaryCounts (p d : Fin 3 → ℕ) (v : ℕ) (physical : PhysicalSwitch p d v) :
    ∃ l r : ℕ, l+r ≤ v ∧
      (∀ i, p i ≤ l ∧ d i ≤ r ∧ l-p i = r-d i) ∧
      l+r ≤ 1 + (∑ i : Fin 3, (l-p i)) := by
  classical
  obtain ⟨B,P,Q, size, full, disj, different, ports, degrees, unique⟩ := physical
  have hP : P ⊆ B := full ▸ Finset.subset_union_left
  have hQ : Q ⊆ B := full ▸ Finset.subset_union_right
  have pCover := (unique P hP).mpr (Or.inl rfl)
  have qCover := (unique Q hQ).mpr (Or.inr rfl)
  have sizeB : B.card = P.card+Q.card := full ▸ Finset.card_union_of_disjoint disj
  have balanced (i : Fin 3) :=
    coverBalance B P Q (fun t => t i) (p i) (d i) hP hQ
      (fun j hj => (ports i j hj).1) (fun j hj => (ports i j hj).2) (pCover i) (qCover i)
  refine ⟨P.card,Q.card, by omega, balanced, ?_⟩
  have ne : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact different ((Finset.subset_empty.mp (h ▸ hP)).trans (Finset.subset_empty.mp (h ▸ hQ)).symm)
  letI : Nonempty (B : Type) := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  let K := PrivateLabels p d B
  have pair (k : K) : ∃ a ∈ P, ∃ b ∈ Q, a k.val.1 = k.val.2 ∧ b k.val.1 = k.val.2 := by
    have h := (memPrivateLabels p d B _ _).mp k.property
    have h1 := pCover k.val.1 k.val.2 h.1 h.2
    have h2 := qCover k.val.1 k.val.2 h.1 h.2
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < degree P k.val.1 k.val.2 by omega)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < degree Q k.val.1 k.val.2 by omega)
    exact ⟨a, (Finset.mem_filter.mp ha).1, b, (Finset.mem_filter.mp hb).1,
      (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
  choose a ha b hb eqA eqB using pair
  let A (k : K) : B := ⟨a k,hP (ha k)⟩
  let C (k : K) : B := ⟨b k,hQ (hb k)⟩
  have abNe (k : K) : A k ≠ C k := by
    intro eq
    have heq : a k = b k := congrArg Subtype.val eq
    exact Finset.disjoint_left.mp disj (ha k) (heq.symm ▸ hb k)
  have fiber (k : K) : B.filter (fun t => t k.val.1 = k.val.2) = {a k,b k} := by
    have key := (memPrivateLabels p d B _ _).mp k.property
    have two : degree B k.val.1 k.val.2 = 2 := (degrees _ _ key.1).resolve_left (by omega)
    have subset : {a k,b k} ⊆ B.filter (fun t => t k.val.1 = k.val.2) := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact Finset.mem_filter.mpr ⟨hP (ha k),eqA k⟩
      · obtain rfl := Finset.mem_singleton.mp ht
        exact Finset.mem_filter.mpr ⟨hQ (hb k),eqB k⟩
    have ne' : a k ≠ b k := fun h => abNe k (Subtype.ext h)
    exact (Finset.eq_of_subset_of_card_le subset (by simpa [degree,ne'] using two.le)).symm
  let adj (x y : B) := ∃ k : K, (x = A k ∧ y = C k) ∨ (x = C k ∧ y = A k)
  have symmetric : ∀ {x y}, adj x y → adj y x := by
    rintro x y ⟨k, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ⟨k,Or.inr ⟨rfl,rfl⟩⟩
    · exact ⟨k,Or.inl ⟨rfl,rfl⟩⟩
  have leftAlt {x y} (h : adj x y) : (x.val ∈ P) ↔ ¬ (y.val ∈ P) := by
    obtain ⟨k, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
    all_goals
      have one := ha k
      have zero : b k ∉ P := fun h => Finset.disjoint_left.mp disj h (hb k)
      simp [A,C,one,zero]
  have connected : ∀ x y, Relation.ReflTransGen adj x y := by
    apply connectivityOfChoices adj symmetric (fun x : B => x.val ∈ P) leftAlt
    intro chosen alternates
    let W := (B.attach.filter chosen).image Subtype.val
    have inW (x : B) : x.val ∈ W ↔ chosen x := by
      simp only [W, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
      exact ⟨fun ⟨x', hx, eq⟩ => Subtype.ext eq ▸ hx, fun h => ⟨x,h,rfl⟩⟩
    have sub : W ⊆ B := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact y.property
    have cov : PrivateCover p d B W := by
      intro i j hj hpos
      let k : K := ⟨(i,j),(memPrivateLabels p d B i j).mpr ⟨hj,hpos⟩⟩
      have alt := alternates (show adj (A k) (C k) from ⟨k,Or.inl ⟨rfl,rfl⟩⟩)
      have different : a k ≠ b k := fun h => abNe k (Subtype.ext h)
      exact (twoFiber B W (fun t => t i) j (a k) (b k) different sub (fiber k)).mpr
        (by simpa only [← inW (A k), ← inW (C k), A, C] using alt)
    rcases (unique W sub).mp cov with eq | eq
    · exact Or.inl fun x => by rw [← inW, eq]
    · refine Or.inr fun x => ?_
      rw [← inW, eq]
      have whole : (x : Triple) ∈ P ∪ Q := full.symm ▸ x.property
      rw [Finset.mem_union] at whole
      have notBoth (hp : x.val ∈ P) (hq : x.val ∈ Q) : False :=
        (Finset.disjoint_left.mp disj) hp hq
      tauto
  let ends : K → Sym2 B := fun k => s(A k,C k)
  have adjList : adj ≤ fun x y => (∃ j ∈ (Finset.univ : Finset K), ends j = s(x,y)) ∧ x ≠ y := by
    rintro x y ⟨k, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ⟨⟨k,Finset.mem_univ _,rfl⟩,abNe k⟩
    · exact ⟨⟨k,Finset.mem_univ _,Sym2.eq_swap⟩,(abNe k).symm⟩
  have graphBound := connectedEdgeCount (Finset.univ : Finset K) ends
    (fun x y => Relation.ReflTransGen.mono adjList x y (connected x y))
  have bankCount (i : Fin 3) :
      ((B.image (fun t => t i)).filter (fun j => p i+d i ≤ j)).card = P.card-p i := by
    have same : (B.image (fun t => t i)).filter (fun j => p i+d i ≤ j) =
        (P.image (fun t => t i)).filter (fun j => p i+d i ≤ j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨t,ht,heq⟩, hj⟩
        have seen : 0 < degree B i j := Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,heq⟩⟩
        have one := pCover i j hj seen
        obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < degree P i j by omega)
        exact ⟨⟨x,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩,hj⟩
      · rintro ⟨⟨t,ht,heq⟩, hj⟩
        exact ⟨⟨t,hP ht,heq⟩,hj⟩
    rw [same]
    refine privateLabelCount P (fun t => t i) (p i) (p i+d i) (by omega)
      (fun j h => (ports i j h).1) ?_
    intro j hj
    change degree P i j ≤ 1
    by_cases present : 0 < degree B i j
    · rw [pCover i j hj present]
    · have le : degree P i j ≤ degree B i j :=
        Finset.card_le_card (Finset.filter_subset_filter _ hP)
      omega
  have hK : K.card = ∑ i : Fin 3, (P.card-p i) := by
    rw [cardPrivateLabels]
    exact Finset.sum_congr rfl fun i _ => bankCount i
  have hbound : B.card ≤ K.card + 1 := by simpa using graphBound
  simpa only [sizeB, hK, Nat.add_comm 1] using hbound

end PEqualNP.Outside.L_meta_61148_aux

namespace PEqualNP.Outside.L_meta_61148_aux

theorem sufficientCounts (p d : Fin 3 → ℕ) (v l r : ℕ)
    (visible : 0 < ∑ i, (p i+d i)) (bound : l+r ≤ v)
    (bounds : ∀ i, p i ≤ l ∧ d i ≤ r ∧ l-p i = r-d i)
    (enough : l+r ≤ 1 + (∑ i : Fin 3, (l-p i))) : PhysicalSwitch p d v := by
  classical
  let sizes := fun i => l-p i
  have nonempty : 0 < l+r := by
    by_contra! h
    have p0 (i) : p i = 0 := by have h' := (bounds i).1; omega
    have d0 (i) : d i = 0 := by have h' := (bounds i).2.1; omega
    simp [p0,d0] at visible
  have cap (i : Fin 3) : sizes i ≤ l ∧ sizes i ≤ r := by
    dsimp [sizes]
    exact ⟨Nat.sub_le .., (bounds i).2.2.trans_le (Nat.sub_le ..)⟩
  obtain ⟨M, fit, conn⟩ := realizeConnected l r sizes nonempty cap enough
  have labels (i : Fin 3) :=
    numberBank l r (p i) (d i) (M i)
      (by have h := (bounds i).1; rw [(fit i).1]; unfold sizes; omega)
      (by have h := (bounds i).2; rw [(fit i).1]; unfold sizes; omega)
      (fit i).2.1 (fit i).2.2.1 (fit i).2.2.2
  choose A C li ri portL portR pairs matL matR using labels
  let lab : Fin l ⊕ Fin r → Triple := fun z i => z.elim (A i) (C i)
  have inject : Function.Injective lab :=
    tripleLabelsInjective l r p d M sizes fit conn A C li ri portL portR pairs visible
  let P : Finset Triple := (Finset.univ : Finset (Fin l)).image (fun a => lab (.inl a))
  let Q : Finset Triple := (Finset.univ : Finset (Fin r)).image (fun b => lab (.inr b))
  let B := P ∪ Q
  have pl {t} : t ∈ P ↔ ∃ a : Fin l, lab (.inl a) = t := by simp [P]
  have qr {t} : t ∈ Q ↔ ∃ b : Fin r, lab (.inr b) = t := by simp [Q]
  have hP : P ⊆ B := Finset.subset_union_left
  have hQ : Q ⊆ B := Finset.subset_union_right
  have disj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨a, rfl⟩ := pl.mp h1
    obtain ⟨b, he⟩ := qr.mp h2
    cases inject he
  have hSize : B.card = l+r := by
    rw [Finset.card_union_of_disjoint disj]
    dsimp only [P,Q]
    rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (inject h)),
        Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (inject h))]
    simp
  have diff : P ≠ Q := by
    intro eq
    have empty := Finset.disjoint_left.mp disj
    have hb : B = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have hp : t ∈ P := by simpa [B,← eq] using ht
      exact empty hp (eq ▸ hp)
    simp [hb] at hSize
    omega
  have fiberL (i j) : degree P i j = if ∃ a, A i a = j then 1 else 0 := by
    have injL : Set.InjOn (fun t : Triple => t i) (P : Set Triple) := by
      intro x hx y hy eq
      obtain ⟨a, rfl⟩ := pl.mp hx
      obtain ⟨b, rfl⟩ := pl.mp hy
      rw [li i eq]
    rw [degree, injectiveFiber P _ injL]
    congr 1
    exact propext ⟨fun ⟨t, ht, h⟩ => by obtain ⟨a,rfl⟩ := pl.mp ht; exact ⟨a,h⟩,
      fun ⟨a,ha⟩ => ⟨lab (.inl a), pl.mpr ⟨a,rfl⟩,ha⟩⟩
  have fiberR (i j) : degree Q i j = if ∃ b, C i b = j then 1 else 0 := by
    have injR : Set.InjOn (fun t : Triple => t i) (Q : Set Triple) := by
      intro x hx y hy eq
      obtain ⟨a, rfl⟩ := qr.mp hx
      obtain ⟨b, rfl⟩ := qr.mp hy
      rw [ri i eq]
    rw [degree, injectiveFiber Q _ injR]
    congr 1
    exact propext ⟨fun ⟨t, ht, h⟩ => by obtain ⟨b,rfl⟩ := qr.mp ht; exact ⟨b,h⟩,
      fun ⟨b,hb⟩ => ⟨lab (.inr b), qr.mpr ⟨b,rfl⟩,hb⟩⟩
  have degreeSum (i j) : degree B i j = degree P i j+degree Q i j := by
    simp only [degree,B, Finset.filter_union]
    exact Finset.card_union_of_disjoint
      ((disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)))
  have matchPresence (i j) (isPrivate : p i+d i ≤ j) :
      (∃ a, A i a = j) ↔ (∃ b, C i b = j) := by
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨b, eq⟩ := matL i a isPrivate
      exact ⟨b,eq.symm⟩
    · rintro ⟨b, rfl⟩
      exact matR i b isPrivate
  have uniqueFiber (i : Fin 3) (a : Fin l) (b : Fin r) (edge : (a.val,b.val) ∈ M i) :
      B.filter (fun t => t i = A i a) = {lab (.inl a),lab (.inr b)} := by
    have he := (pairs i a b).mpr edge
    ext t
    simp only [Finset.mem_filter, B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ht | ht, eq⟩
      · obtain ⟨x, rfl⟩ := pl.mp ht
        exact Or.inl (congrArg (fun z => lab (.inl z)) (li i eq))
      · obtain ⟨y, rfl⟩ := qr.mp ht
        exact Or.inr (congrArg (fun z => lab (.inr z)) (ri i (eq.trans he.2)))
    · rintro (rfl | rfl)
      · exact ⟨Or.inl (pl.mpr ⟨a,rfl⟩),rfl⟩
      · exact ⟨Or.inr (qr.mpr ⟨b,rfl⟩),he.2.symm⟩
  refine ⟨B,P,Q, hSize ▸ bound, rfl, disj,diff, ?_, ?_, ?_⟩
  · intro i j h
    rw [fiberL, fiberR]
    simp only [portL i j h, portR i j h]
    by_cases h' : j < p i <;> simp [h', Nat.le_of_not_lt]
  · intro i j h
    rw [degreeSum,fiberL,fiberR]
    by_cases present : ∃ a, A i a = j
    · simp [present, (matchPresence i j h).mp present]
    · have other : ¬ ∃ b, C i b = j := fun found => present ((matchPresence i j h).mpr found)
      simp [present, other]
  · intro W sub
    constructor
    · intro hc
      let decode : ℕ ⊕ ℕ → Triple
        | .inl a => if h : a < l then lab (.inl ⟨a,h⟩) else fun _ => 0
        | .inr b => if h : b < r then lab (.inr ⟨b,h⟩) else fun _ => 0
      let lhs : ℕ ⊕ ℕ → Prop := Sum.elim (fun _ => True) (fun _ => False)
      let chosen := fun x => decode x ∈ W
      have alt {x y} (he : bondAdj M x y) : chosen x ↔ ¬ chosen y := by
        have flip {a b : ℕ} (he : ∃ i, (a,b) ∈ M i) :
            chosen (.inl a) ↔ ¬ chosen (.inr b) := by
          obtain ⟨i, h⟩ := he
          obtain ⟨ha,hb⟩ := (fit i).2.1 _ h
          let x : Fin l := ⟨a,ha⟩
          let y : Fin r := ⟨b,hb⟩
          have distinct : lab (.inl x) ≠ lab (.inr y) := fun h => Sum.inl_ne_inr (inject h)
          have hi := (pairs i x y).mpr h
          have present : 0 < degree B i (A i x) := Finset.card_pos.mpr
            ⟨lab (.inl x),Finset.mem_filter.mpr ⟨hP (pl.mpr ⟨x,rfl⟩),rfl⟩⟩
          have picked := (twoFiber B W (fun t => t i) (A i x) _ _ distinct sub
            (uniqueFiber i x y h)).mp (hc i _ hi.1 present)
          simpa [chosen,decode,ha,hb,x,y] using picked
        cases x <;> cases y
        · cases he
        · exact flip he
        · have h := flip he
          tauto
        · cases he
      have startExists : ∃ x, orderedVertex l r x := by
        by_cases h : 0 < l
        · exact ⟨.inl 0,h⟩
        · exact ⟨.inr 0,by change 0 < r; omega⟩
      obtain ⟨start,hstart⟩ := startExists
      have lhsAlt {x y} (h : bondAdj M x y) : lhs x ↔ ¬ lhs y := by
        cases x <;> cases y <;> simp_all [bondAdj,lhs]
      rcases connectedChoicesOn _ _ start (fun y hy => conn start y hstart hy)
        lhs chosen lhsAlt alt with allL | allR
      · apply Or.inl
        ext t
        constructor
        · intro ht
          rcases Finset.mem_union.mp (sub ht) with hp | hq
          · exact hp
          · obtain ⟨b,rfl⟩ := qr.mp hq
            have h := allL (.inr b.val) b.isLt
            simp [chosen,decode,b.isLt,lhs] at h
            exact (h ht).elim
        · intro ht
          obtain ⟨a,rfl⟩ := pl.mp ht
          have h := allL (.inl a.val) a.isLt
          simpa [chosen,decode,a.isLt,lhs] using h
      · apply Or.inr
        ext t
        constructor
        · intro ht
          rcases Finset.mem_union.mp (sub ht) with hp | hq
          · obtain ⟨a,rfl⟩ := pl.mp hp
            have h := allR (.inl a.val) a.isLt
            simp [chosen,decode,a.isLt,lhs] at h
            exact (h ht).elim
          · exact hq
        · intro ht
          obtain ⟨b,rfl⟩ := qr.mp ht
          have h := allR (.inr b.val) b.isLt
          simpa [chosen,decode,b.isLt,lhs] using h
    · rintro (rfl | rfl) i j hj pos
      all_goals
        rw [degreeSum,fiberL,fiberR] at pos
        have present : ∃ a, A i a = j := by
          by_contra absent
          have other : ¬ ∃ b, C i b = j := fun h => absent ((matchPresence i j hj).mpr h)
          simp [absent, other] at pos
      · rw [fiberL,if_pos present]
      · rw [fiberR,if_pos ((matchPresence i j hj).mp present)]

end PEqualNP.Outside.L_meta_61148_aux

theorem PEqualNP.Outside.L_meta_61148 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p d : Fin 3 → Nat) (v : Nat), 0 < Finset.univ.sum (fun i => p i+d i) →
  let T := Fin 3 → Nat
  let deg := fun (W : Finset T) (i : Fin 3) (j : Nat) => (W.filter (fun t => t i = j)).card
  let physical := ∃ B P Q : Finset T, B.card ≤ v ∧ P ∪ Q = B ∧ Disjoint P Q ∧ P ≠ Q ∧
    (∀ (i : Fin 3) (j : Nat), j < p i+d i →
      deg P i j = (if j < p i then 1 else 0) ∧ deg Q i j = (if j < p i then 0 else 1)) ∧
    (∀ i j, p i+d i ≤ j → deg B i j = 0 ∨ deg B i j = 2) ∧
    ∀ W : Finset T, W ⊆ B →
      ((∀ i j, p i+d i ≤ j → 0 < deg B i j → deg W i j = 1) ↔ W = P ∨ W = Q)
  physical ↔ ∃ l r : Nat, l+r ≤ v ∧
    (∀ i, p i ≤ l ∧ d i ≤ r ∧ l-p i = r-d i) ∧
    l+r ≤ 1 + Finset.univ.sum (fun i => l-p i)) := by
  intro p d v visible
  dsimp only
  have proof : PEqualNP.Outside.L_meta_61148_aux.PhysicalSwitch p d v ↔ ∃ l r : ℕ, l+r ≤ v ∧
      (∀ i, p i ≤ l ∧ d i ≤ r ∧ l-p i = r-d i) ∧
      l+r ≤ 1 + (∑ i : Fin 3, (l-p i)) := by
    constructor
    · exact PEqualNP.Outside.L_meta_61148_aux.necessaryCounts p d v
    · rintro ⟨l, r, bound, counts, enough⟩
      exact PEqualNP.Outside.L_meta_61148_aux.sufficientCounts p d v l r visible bound counts enough
  convert proof using 1
  unfold PEqualNP.Outside.L_meta_61148_aux.PhysicalSwitch PEqualNP.Outside.L_meta_61148_aux.PrivateCover PEqualNP.Outside.L_meta_61148_aux.degree
  congr! <;> apply Subsingleton.elim
