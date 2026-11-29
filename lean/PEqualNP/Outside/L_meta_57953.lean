import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_57953_aux

section ReductionSection
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.GraphSeedSamples
open PEqualNP.FiniteGateBank
open scoped Classical

abbrev W (n : Nat) := Finset (Fin n)
noncomputable def Lbank (S : W n) := (bank ∅ S).toList

def Has (A : Finset (W n)) (S : W n) (p : Nat) : Prop :=
  ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack (Lbank S).length C ∧
    C.output < (Lbank S).length + C.size ∧ C.size ≤ p ∧
    ∀ i : Fin n, ∃ j < (Lbank S).length + C.size,
      ∀ x ∈ A, (C.wires ((Lbank S).map (fun g => g x))).getD j false = inv i x

private theorem everyList {X J : Type} {w : Nat} {r : X → List Bool}
    (width : ∀ x, (r x).length = w) (p : Net w) (one : p.has r (fun _ => true))
    (l : List J) (f : J → X → Bool) (live : ∀ i ∈ l, p.has r (f i)) :
    ∃ q, Grow r p q l.length 0 ∧ q.has r (fun x => l.all (fun j => f j x)) := by
  induction l with
  | nil => exact ⟨p, start _ _, one⟩
  | cons i l ih =>
    obtain ⟨q, g, old⟩ := ih (fun j hj => live j (by simp [hj]))
    obtain ⟨s, k, out⟩ := binary width q _ _ (g.1 _ (live i (by simp))) old true
    exact ⟨s, chain g k, by simpa [List.all_cons] using out⟩

private theorem interpolation (A : Finset (W n)) (L : List (Test n)) (T : Finset (Test n))
    (zero : (fun _ => false) ∈ L) (one : (fun _ => true) ∈ L) :
    fits A L T ↔ ∀ x ∈ A, ∀ y ∈ A, ordered L x y → ∀ f ∈ T, f x = true → f y = true := by
  constructor
  · rintro ⟨C, mono, _, _, get⟩ x hx y hy ord f hf fv
    obtain ⟨j, _, val⟩ := get f hf
    have le : LowMergeProof.LeL (GraphSeedSamples.row L x) (GraphSeedSamples.row L y) := by
      intro i
      by_cases h : i < L.length
      · rw [List.getD_eq_getElem _ _ (by simpa [GraphSeedSamples.row] using h :
            i < (GraphSeedSamples.row L x).length),
          List.getD_eq_getElem _ _ (by simpa [GraphSeedSamples.row] using h :
            i < (GraphSeedSamples.row L y).length)]
        simpa [GraphSeedSamples.row] using ord L[i] (List.getElem_mem h)
      · simp [GraphSeedSamples.row, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (Nat.le_of_not_gt h)]
    have imp := LowMergeProof.wires_mono C (fun g hg => (mono g hg).1) _ _
      (by simp [GraphSeedSamples.row]) le j
    rw [val x hx, val y hy] at imp
    exact imp fv
  · intro mono
    let r := fun x : A => GraphSeedSamples.row L x.val
    have width (x : A) : (r x).length = L.length := by simp [r, GraphSeedSamples.row]
    let p := empty L.length
    have inp (f : Test n) (hf : f ∈ L) : p.has r (fun x => f x.val) := by
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hf
      refine ⟨i, by simpa [p, empty] using hi, ?_⟩
      intro x
      change (GraphSeedSamples.row L x.val).getD i false = f x.val
      rw [List.getD_eq_getElem _ _ (by simpa [GraphSeedSamples.row] using hi)]
      simpa [GraphSeedSamples.row] using congrFun he x.val
    let U := A.toList
    let term := fun (x : W n) (y : A) => (L.filter (fun f => f x)).all (fun f => f y.val)
    have termIff (x : W n) (y : A) : term x y = true ↔ ordered L x y := by
      simp only [term, ordered, List.all_eq_true, List.mem_filter, and_imp]
    obtain ⟨q, cq, allTerms⟩ := batch (raw := r) p U term L.length 0 (by
      intro x _ net keep
      obtain ⟨s, gs, out⟩ := everyList width net (keep _ (inp _ one)) (L.filter (fun f => f x))
        (fun f y => f y.val) (fun f hf => keep _ (inp f (List.mem_filter.mp hf).1))
      exact ⟨s, allowance gs (List.length_filter_le ..), out⟩)
    obtain ⟨s, cs, allOut⟩ := batch (raw := r) q T.toList (fun f (x : A) => f x.val) U.length 0 (by
      intro f hf net keep
      obtain ⟨v, gv, out⟩ := anyList width net (keep _ (cq.1 _ (inp _ zero))) (U.filter f) term
        (fun x hx => keep _ (allTerms x (List.mem_filter.mp hx).1))
      refine ⟨v, allowance gv (List.length_filter_le ..), ?_⟩
      have eq : (fun y : A => (U.filter f).any (fun x => term x y)) = fun y => f y.val := by
        funext y
        apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true]
        constructor
        · rintro ⟨x, hx, holds⟩
          obtain ⟨a, b⟩ := List.mem_filter.mp hx
          exact mono x (by simpa [U] using a) y.val y.property ((termIff x y).mp holds) f
            (by simpa using hf) b
        · intro b
          exact ⟨y.val, List.mem_filter.mpr ⟨by simpa [U] using y.property, b⟩,
            (termIff _ _).mpr (fun _ _ => id)⟩
      exact eq ▸ out)
    let C : Circuit := ⟨s.gates, 0⟩
    have cost : s.cost = 0 := by rw [cs.2.2, cq.2.2]; simp [p, empty, Net.cost, NotBracket.notCount]
    have no : (C.gates.filter (fun g => decide (g.op = GateOp.not))) = [] := by
      apply List.length_eq_zero_iff.mp
      simpa [C, Net.cost, NotBracket.notCount] using cost
    refine ⟨C, ?_, s.readsBack, by have := List.length_pos_of_mem zero; change 0 < L.length + _; omega, ?_⟩
    · intro g hg
      have ops := s.fan g hg
      have notGate : g.op ≠ GateOp.not := by
        intro h
        have m : g ∈ C.gates.filter (fun t => decide (t.op = GateOp.not)) := by simp [hg, h]
        rw [no] at m
        simp at m
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff, notGate] using ops
    · intro f hf
      obtain ⟨j, hj, h⟩ := allOut f (by simpa using hf)
      exact ⟨j, hj, fun x hx => h ⟨x, hx⟩⟩

private theorem budgetless (A : Finset (W n)) (S : W n) :
    (∃ p, Has A S p) ↔ fits A (Lbank S) (Finset.univ.image inv) := by
  constructor
  · rintro ⟨p, C, mo, rb, out, _, reads⟩
    refine ⟨C, mo, rb, out, ?_⟩
    intro f hf; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf; exact reads i
  · rintro ⟨C, mo, rb, out, reads⟩
    exact ⟨C.size, C, mo, rb, out, le_rfl, fun i => reads _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

private theorem emptyCircuit (A : Finset (W n)) (p : Nat) : Has A Finset.univ p := by
  let S : W n := Finset.univ
  have zero : (fun _ : W n => false) ∈ Lbank S := by simp [Lbank, bank]
  refine ⟨⟨[], 0⟩, by simp [Monotone2], by simp [NestedCover.ReadsBack], ?_, Nat.zero_le _, ?_⟩
  · change 0 < (Lbank S).length + 0
    have := List.length_pos_of_mem zero; omega
  · intro i
    have hi : inv i ∈ Lbank S := Finset.mem_toList.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hi
    refine ⟨j, by simpa [Circuit.size, Lbank, S] using hj, ?_⟩
    intro x _
    change ((Lbank S).map (fun f => f x)).getD j false = inv i x
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hj, eq]

private theorem orderIff0 (S x y : W n) :
    ordered (Lbank S) x y ↔ x ⊆ y ∧ Disjoint (y \ x) S := by
  constructor
  · intro ord
    have raw (f) (hf : f ∈ bank ∅ S) := ord f (by simpa [Lbank] using hf)
    have sub : x ⊆ y := by
      intro i hi
      exact of_decide_eq_true (raw (bit i) (by simp [bank]) (by simpa [bit] using hi))
    refine ⟨sub, Finset.disjoint_left.mpr ?_⟩
    intro i hi hs
    have a := raw (inv i) (by simp only [bank, Finset.mem_union]; exact Or.inr (Finset.mem_image_of_mem _ hs))
    have p := Finset.mem_sdiff.mp hi
    simpa [inv, p.1, p.2] using a
  · rintro ⟨sub, d⟩ f hf
    have h : f ∈ bank ∅ S := by simpa [Lbank] using hf
    simp only [bank, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.image_empty, Finset.notMem_empty, or_false, Finset.mem_univ, true_and] at h
    rcases h with (((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, hi, rfl⟩)
    · exact id
    · exact id
    · simpa [bit] using @sub i
    · simp only [inv, decide_eq_true_eq]
      intro hx hy
      exact Finset.disjoint_left.mp d (Finset.mem_sdiff.mpr ⟨hy, hx⟩) hi

private theorem fitIff0 (A : Finset (W n)) (S : W n) :
    fits A (Lbank S) (Finset.univ.image inv) ↔
      ∀ x ∈ A, ∀ y ∈ A, x ⊆ y → Disjoint (y \ x) S → y = x := by
  rw [interpolation A _ _ (by simp [Lbank, bank]) (by simp [Lbank, bank])]
  constructor
  · intro can x hx y hy sub d
    have ord := (orderIff0 S x y).mpr ⟨sub, d⟩
    apply Finset.Subset.antisymm _ sub
    intro i hi
    by_contra h
    have v := can x hx y hy ord (inv i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (by simp [inv, h])
    simpa [inv, hi] using v
  · intro det x hx y hy ord f _ fx
    obtain ⟨sub, d⟩ := (orderIff0 S x y).mp ord
    rw [det x hx y hy sub d]
    exact fx

private theorem hasAllP (A : Finset (W n)) (S : W n) :
    (∀ p, Has A S p ↔ S = Finset.univ) ↔
      ((∀ x ∈ A, ∀ y ∈ A, x ⊆ y → Disjoint (y \ x) S → y = x) → S = Finset.univ) := by
  constructor
  · intro h det
    obtain ⟨p, hp⟩ := (budgetless A S).mpr ((fitIff0 A S).mpr det)
    exact (h p).mp hp
  · intro h p
    constructor
    · intro hp
      exact h ((fitIff0 A S).mp ((budgetless A S).mp ⟨p, hp⟩))
    · rintro rfl
      exact emptyCircuit A p

def lows (i : Fin n) : Finset (W n) := Finset.univ.filter (fun x : W n => i ∉ x)
theorem lowMem (i : Fin n) (x : W n) : x ∈ lows i ↔ i ∉ x := by simp [lows]
def pairs (w : W n → Nat) (i : Fin n) : Nat := (lows i).sum (fun x => min (w x) (w (insert i x)))
def freq (row : Fin m → W n) (x : W n) : Nat := (Finset.univ.filter (fun j => row j = x)).card
def kept (row : Fin m → W n) (lost : Finset (Fin m)) : Finset (W n) := (Finset.univ \ lost).image row
def flipPair (A : Finset (W n)) (i : Fin n) : Prop := ∃ x ∈ lows i, x ∈ A ∧ insert i x ∈ A
def demand (a b i : Fin n) : Nat := if i = a ∨ i = b then 2 else 3

theorem allRows (row : Fin m → W n) : ∑ x, freq row x = m := by
  have h := Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ row
  simpa [freq] using h

theorem realize (w : W n → Nat) (total : ∑ x, w x = m) : ∃ row : Fin m → W n, ∀ x, freq row x = w x := by
  let K := (x : W n) × Fin (w x)
  let e : K ≃ Fin m := Fintype.equivFinOfCardEq (by simpa [K, Fintype.card_sigma] using total)
  let row (j : Fin m) := (e.symm j).1
  refine ⟨row, fun x => ?_⟩
  let slot : Fin (w x) ↪ Fin m := ⟨fun b => e ⟨x, b⟩, fun a b h => Fin.ext (congrArg (fun z : K => z.2.val) (e.injective h))⟩
  have eq : Finset.univ.filter (fun j => row j = x) = Finset.univ.map slot := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro h; obtain ⟨⟨z, b⟩, rfl⟩ := e.surjective j
      change (e.symm (e ⟨z, b⟩)).1 = x at h; simp only [Equiv.symm_apply_apply] at h; subst z; exact ⟨b, rfl⟩
    · rintro ⟨b, rfl⟩; change (e.symm (e ⟨x, b⟩)).1 = x; simp
  unfold freq; rw [eq]; simp

private theorem detects_flip_all (A : Finset (W n)) :
    (∀ S, (∀ x ∈ A, ∀ y ∈ A, x ⊆ y → Disjoint (y \ x) S → y = x) → S = Finset.univ) ↔
      ∀ i : Fin n, flipPair A i := by
  constructor
  · intro h i
    by_contra no
    have e := h (Finset.univ.erase i) (fun x hx y hy sub dis => by
      by_contra ne
      have nne : (y \ x).Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun he =>
        ne (Finset.Subset.antisymm (fun z hz => by_contra fun hz' => by
          have m := Finset.mem_sdiff.mpr ⟨hz, hz'⟩; rw [he] at m; exact Finset.notMem_empty _ m) sub))
      obtain ⟨j, hj⟩ := nne
      have ji : j = i := by
        by_contra hji
        exact Finset.disjoint_left.mp dis hj (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
      have eq : y = insert i x := by
        ext k
        by_cases hk : k = i
        · subst k; simp [Finset.mem_sdiff.mp (ji ▸ hj)]
        · constructor
          · intro hky
            by_contra hkx
            have hk' : k ∈ y \ x := Finset.mem_sdiff.mpr ⟨hky, fun h => hkx (Finset.mem_insert_of_mem h)⟩
            exact Finset.disjoint_left.mp dis hk' (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)
          · intro hkx; exact sub (Finset.mem_of_mem_insert_of_ne hkx hk)
      exact no ⟨x, (lowMem i x).mpr (by simpa [ji] using (Finset.mem_sdiff.mp hj).2), hx, eq ▸ hy⟩)
    have hi : i ∈ Finset.univ.erase i := e.symm ▸ Finset.mem_univ i
    exact (Finset.mem_erase.mp hi).1 rfl
  · intro h S det
    ext i
    simp only [Finset.mem_univ, iff_true]
    by_contra hi
    obtain ⟨x, hnx, hx, hix⟩ := h i
    have dis : Disjoint (insert i x \ x) S := Finset.disjoint_left.mpr (fun j hj hjs => by
      have ji : j = i := by
        have := Finset.mem_sdiff.mp hj
        exact (Finset.mem_insert.mp this.1).resolve_right this.2
      exact hi (ji ▸ hjs))
    have eq := det x hx (insert i x) hix (Finset.subset_insert _ _) dis
    exact (lowMem i x).mp hnx (eq ▸ Finset.mem_insert_self i x)

private theorem detects_flip_ab (a b : Fin n) (A : Finset (W n)) :
    (∀ S, a ∈ S → b ∈ S → (∀ x ∈ A, ∀ y ∈ A, x ⊆ y → Disjoint (y \ x) S → y = x) → S = Finset.univ) ↔
      ∀ i : Fin n, i ≠ a → i ≠ b → flipPair A i := by
  constructor
  · intro h i hia hib
    by_contra no
    have ha : a ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hia.symm, Finset.mem_univ _⟩
    have hb : b ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hib.symm, Finset.mem_univ _⟩
    have e := h (Finset.univ.erase i) ha hb (fun x hx y hy sub dis => by
      by_contra ne
      have nne : (y \ x).Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun he =>
        ne (Finset.Subset.antisymm (fun z hz => by_contra fun hz' => by
          have m := Finset.mem_sdiff.mpr ⟨hz, hz'⟩; rw [he] at m; exact Finset.notMem_empty _ m) sub))
      obtain ⟨j, hj⟩ := nne
      have ji : j = i := by
        by_contra hji
        exact Finset.disjoint_left.mp dis hj (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
      have eq : y = insert i x := by
        ext k
        by_cases hk : k = i
        · subst k; simp [Finset.mem_sdiff.mp (ji ▸ hj)]
        · constructor
          · intro hky
            by_contra hkx
            have hk' : k ∈ y \ x := Finset.mem_sdiff.mpr ⟨hky, fun h => hkx (Finset.mem_insert_of_mem h)⟩
            exact Finset.disjoint_left.mp dis hk' (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)
          · intro hkx; exact sub (Finset.mem_of_mem_insert_of_ne hkx hk)
      exact no ⟨x, (lowMem i x).mpr (by simpa [ji] using (Finset.mem_sdiff.mp hj).2), hx, eq ▸ hy⟩)
    have hi : i ∈ Finset.univ.erase i := e.symm ▸ Finset.mem_univ i
    exact (Finset.mem_erase.mp hi).1 rfl
  · intro h S ha hb det
    ext i
    simp only [Finset.mem_univ, iff_true]
    by_contra hi
    have hia : i ≠ a := fun e => hi (e ▸ ha)
    have hib : i ≠ b := fun e => hi (e ▸ hb)
    obtain ⟨x, hnx, hx, hix⟩ := h i hia hib
    have dis : Disjoint (insert i x \ x) S := Finset.disjoint_left.mpr (fun j hj hjs => by
      have ji : j = i := by
        have := Finset.mem_sdiff.mp hj
        exact (Finset.mem_insert.mp this.1).resolve_right this.2
      exact hi (ji ▸ hjs))
    have eq := det x hx (insert i x) hix (Finset.subset_insert _ _) dis
    exact (lowMem i x).mp hnx (eq ▸ Finset.mem_insert_self i x)

theorem eraseIff (row : Fin m → W n) (d : Nat) (i : Fin n) :
    (∀ lost : Finset (Fin m), lost.card ≤ d → flipPair (kept row lost) i) ↔ d + 1 ≤ pairs (freq row) i := by
  let fibre (x : W n) := Finset.univ.filter (fun j => row j = x)
  let pick (s : W n → Prop) (x : W n) := if s x then x else insert i x
  let cut (s : W n → Prop) := Finset.univ.filter (fun j => row j ∈ (lows i).image (pick s))
  have inj (s) {x y : W n} (hx : x ∈ lows i) (hy : y ∈ lows i) (e : pick s x = pick s y) : x = y := by
    have h (z) (hz : z ∈ lows i) : (pick s z).erase i = z := by
      have no := (lowMem ..).mp hz
      by_cases p : s z <;> simp [pick, p, Finset.erase_eq_of_notMem no, Finset.erase_insert no]
    exact (h x hx).symm.trans ((congrArg (fun z : W n => z.erase i) e).trans (h y hy))
  have cost s : (cut s).card = (lows i).sum (fun x => freq row (pick s x)) := by
    unfold cut
    rw [← Finset.sum_card_fiberwise_eq_card_filter, Finset.sum_image (fun a ha b hb e => inj s ha hb e)]
    rfl
  have survives (lost) (x : W n) : x ∈ kept row lost ↔ ¬ fibre x ⊆ lost := by
    simp only [kept, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, live, rfl⟩ sub; exact live (sub (by simp [fibre]))
    · intro fail; obtain ⟨j, inF, no⟩ := Finset.not_subset.mp fail; exact ⟨j, no, (Finset.mem_filter.mp inF).2⟩
  constructor
  · intro robust; by_contra! low
    let s (x : W n) := freq row x ≤ freq row (insert i x)
    have budget : (cut s).card ≤ d := by
      rw [cost]; have h x : freq row (pick s x) = min (freq row x) (freq row (insert i x)) := by
        by_cases p : s x <;> simp only [pick, p, ite_true, ite_false]
        · exact (min_eq_left p).symm
        · exact (min_eq_right (Nat.le_of_not_ge p)).symm
      simpa only [h, pairs] using Nat.le_of_lt_succ low
    obtain ⟨x, hx, l, r⟩ := robust _ budget
    have dead : fibre (pick s x) ⊆ cut s := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2 ▸ Finset.mem_image_of_mem _ hx⟩
    by_cases p : s x
    · exact (survives _ _).mp l (by simpa [pick, p] using dead)
    · exact (survives _ _).mp r (by simpa [pick, p] using dead)
  · intro large lost budget; by_contra fail
    let s (x : W n) := fibre x ⊆ lost
    have dead (x) (hx : x ∈ lows i) : fibre (pick s x) ⊆ lost := by
      by_cases p : s x
      · simp only [pick, if_pos p]; exact p
      · simp only [pick, p, ite_false]; by_contra ok
        exact fail ⟨_, hx, (survives _ _).mpr p, (survives _ _).mpr ok⟩
    have sub : cut s ⊆ lost := fun j hj => by
      obtain ⟨x, hx, eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).2
      exact dead x hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq.symm⟩)
    have lb : pairs (freq row) i ≤ (cut s).card := by
      rw [cost]; apply Finset.sum_le_sum; intro x _
      by_cases p : s x <;> simp [pick, p]
    exact (Nat.not_lt_of_ge ((Finset.card_le_card sub).trans budget)) (large.trans lb)

def keepsPred (a b : Fin n) (m : Nat) (row : Fin m → W n) : Prop :=
  ∀ (lost : Finset (Fin m)) (S : W n),
    (lost.card ≤ 1 ∨ (lost.card ≤ 2 ∧ a ∈ S ∧ b ∈ S)) → ∀ p : Nat,
    Has (kept row lost) S p ↔ S = Finset.univ

theorem keeps_iff_demand (a b : Fin n) (m : Nat) (row : Fin m → W n) :
    keepsPred a b m row ↔ ∀ i : Fin n, demand a b i ≤ pairs (freq row) i := by
  have h1 : (∀ lost : Finset (Fin m), lost.card ≤ 1 → ∀ S p, Has (kept row lost) S p ↔ S = Finset.univ) ↔
      ∀ i : Fin n, 2 ≤ pairs (freq row) i := by
    constructor
    · intro h i
      refine (eraseIff row 1 i).mp (fun lost hl => ?_)
      have hf := (detects_flip_all (kept row lost)).mp (fun S det =>
        (hasAllP (kept row lost) S).mp (h lost hl S) det)
      exact hf i
    · intro h lost hl S
      refine (hasAllP (kept row lost) S).mpr ((detects_flip_all (kept row lost)).mpr (fun i =>
        (eraseIff row 1 i).mpr (h i) lost hl) S)
  have h2 : (∀ lost : Finset (Fin m), lost.card ≤ 2 → ∀ S, a ∈ S → b ∈ S → ∀ p, Has (kept row lost) S p ↔ S = Finset.univ) ↔
      ∀ i : Fin n, i ≠ a → i ≠ b → 3 ≤ pairs (freq row) i := by
    constructor
    · intro h i hia hib
      refine (eraseIff row 2 i).mp (fun lost hl => ?_)
      have hf := (detects_flip_ab a b (kept row lost)).mp (fun S ha hb det =>
        (hasAllP (kept row lost) S).mp (h lost hl S ha hb) det)
      exact hf i hia hib
    · intro h lost hl S ha hb
      refine (hasAllP (kept row lost) S).mpr ((detects_flip_ab a b (kept row lost)).mpr (fun i hia hib =>
        (eraseIff row 2 i).mpr (h i hia hib) lost hl) S ha hb)
  have h0 : keepsPred a b m row ↔
      (∀ lost : Finset (Fin m), lost.card ≤ 1 → ∀ S p, Has (kept row lost) S p ↔ S = Finset.univ) ∧
      (∀ lost : Finset (Fin m), lost.card ≤ 2 → ∀ S, a ∈ S → b ∈ S → ∀ p, Has (kept row lost) S p ↔ S = Finset.univ) := by
    constructor
    · intro h
      exact ⟨fun lost hl S => h lost S (Or.inl hl), fun lost hl S ha hb => h lost S (Or.inr ⟨hl, ha, hb⟩)⟩
    · rintro ⟨ha, hb⟩ lost S (hl | ⟨hl, has, hbs⟩)
      · exact ha lost hl S
      · exact hb lost hl S has hbs
  rw [h0, h1, h2]
  constructor
  · rintro ⟨ha, hb⟩ i
    by_cases h : i = a ∨ i = b
    · simp only [demand, if_pos h]; exact ha i
    · push Not at h; simp only [demand, if_neg (not_or.mpr h)]; exact hb i h.1 h.2
  · intro h
    refine ⟨fun i => ?_, fun i hia hib => ?_⟩
    · have hi := h i; unfold demand at hi; split_ifs at hi <;> omega
    · have hi := h i; simp [demand, hia, hib] at hi; exact hi

end ReductionSection
section CoordinateSortSection
open scoped BigOperators Classical

theorem splitSum (i : Fin n) (f : W n → Nat) : ∑ x, f x = (lows i).sum (fun x => f x + f (insert i x)) := by
  let U := (lows i).image (insert i)
  have split : (Finset.univ : Finset (W n)) = lows i ∪ U := by
    ext x; simp only [Finset.mem_univ, true_iff, Finset.mem_union, lowMem]
    by_cases h : i ∈ x
    · exact Or.inr (Finset.mem_image.mpr ⟨x.erase i, (lowMem ..).mpr (by simp), Finset.insert_erase h⟩)
    · exact Or.inl h
  have dis : Disjoint (lows i) U := by
    apply Finset.disjoint_left.mpr; intro x hx h
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h
    exact (lowMem ..).mp hx (Finset.mem_insert_self ..)
  have inj {x y : W n} (a : x ∈ lows i) (b : y ∈ lows i) (eq : insert i x = insert i y) : x = y := by
    simpa [Finset.erase_insert ((lowMem ..).mp a), Finset.erase_insert ((lowMem ..).mp b)] using
      congrArg (fun z : W n => z.erase i) eq
  rw [split, Finset.sum_union dis, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_image (fun _ => fun a _ b eq => inj a b eq)

def sortCoord (j : Fin n) (w : W n → Nat) (x : W n) : Nat :=
  if j ∈ x then min (w (x.erase j)) (w x) else max (w x) (w (insert j x))

def SortedCoord (j : Fin n) (w : W n → Nat) : Prop :=
  ∀ x, j ∉ x → w (insert j x) ≤ w x

lemma sortCoord_low (j : Fin n) (w : W n → Nat) (x : W n) (h : j ∉ x) :
    sortCoord j w x = max (w x) (w (insert j x)) := by simp [sortCoord, h]

lemma sortCoord_high (j : Fin n) (w : W n → Nat) (x : W n) (h : j ∉ x) :
    sortCoord j w (insert j x) = min (w x) (w (insert j x)) := by
  simp [sortCoord, Finset.erase_insert h]

lemma sorted_self (j : Fin n) (w : W n → Nat) : SortedCoord j (sortCoord j w) := by
  intro x hx
  rw [sortCoord_low _ _ _ hx, sortCoord_high _ _ _ hx]
  exact (min_le_left ..).trans (le_max_left ..)

lemma sorted_other {i j : Fin n} (hij : i ≠ j) {w : W n → Nat}
    (hw : SortedCoord i w) : SortedCoord i (sortCoord j w) := by
  intro x hx
  by_cases hj : j ∈ x
  · have hix : i ∉ x.erase j := fun h => hx (Finset.mem_of_mem_erase h)
    have hji : j ∈ insert i x := Finset.mem_insert_of_mem hj
    simp only [sortCoord, if_pos hj, if_pos hji, Finset.erase_insert_of_ne hij]
    exact min_le_min (hw _ hix) (hw _ hx)
  · have hji : j ∉ insert i x := by simp [hij.symm, hj]
    have hxi : i ∉ insert j x := by simp [hij, hx]
    rw [sortCoord_low _ _ _ hji, sortCoord_low _ _ _ hj, Finset.insert_comm j i]
    exact max_le_max (hw _ hx) (hw _ hxi)

lemma sortCoord_uncross (a b c d : Nat) :
    min a c + min b d ≤ min (max a b) (max c d) + min (min a b) (min c d) := by
  simp only [min_def, max_def]
  split_ifs <;> omega

lemma sortCoord_mass (j : Fin n) (w : W n → Nat) :
    ∑ x, sortCoord j w x = ∑ x, w x := by
  rw [splitSum j (sortCoord j w), splitSum j w]
  apply Finset.sum_congr rfl
  intro x hx
  have no := (lowMem j x).mp hx
  rw [sortCoord_low _ _ _ no, sortCoord_high _ _ _ no]
  omega

lemma pairs_sum (i : Fin n) (w : W n → Nat) :
    pairs w i = ∑ x, if i ∉ x then min (w x) (w (insert i x)) else 0 := by
  unfold pairs lows
  rw [Finset.sum_filter]

def fiberEdge (i j : Fin n) (w : W n → Nat) (x : W n) : Nat :=
  (if i ∉ x then min (w x) (w (insert i x)) else 0) +
  (if i ∉ insert j x then min (w (insert j x)) (w (insert i (insert j x))) else 0)

lemma pairs_fiber (i j : Fin n) (w : W n → Nat) :
    pairs w i = (lows j).sum (fiberEdge i j w) := by
  rw [pairs_sum, splitSum j]
  rfl

lemma sort_fiber_le {i j : Fin n} (h : i ≠ j) (w : W n → Nat)
    {x : W n} (hj : j ∉ x) :
    fiberEdge i j w x ≤ fiberEdge i j (sortCoord j w) x := by
  unfold fiberEdge
  by_cases hi : i ∈ x
  · simp [hi, Finset.mem_insert_of_mem hi]
  · have hi' : i ∉ insert j x := by simp [h, hi]
    have hj' : j ∉ insert i x := by simp [Ne.symm h, hj]
    simp only [if_pos hi, if_pos hi', sortCoord_low _ _ _ hj, sortCoord_low _ _ _ hj']
    rw [Finset.insert_comm i j x, sortCoord_high _ _ _ hj, sortCoord_high _ _ _ hj']
    exact sortCoord_uncross ..

lemma sort_fiber_exact {i j : Fin n} (h : i ≠ j) (w : W n → Nat)
    (e : pairs w i = pairs (sortCoord j w) i) {x : W n} (hj : j ∉ x) :
    fiberEdge i j w x = fiberEdge i j (sortCoord j w) x := by
  rw [pairs_fiber i j, pairs_fiber i j] at e
  exact (Finset.sum_eq_sum_iff_of_le (fun _ hx => sort_fiber_le h w ((lowMem ..).mp hx))).mp
    e x ((lowMem ..).mpr hj)


lemma sortCoord_pairs (i j : Fin n) (w : W n → Nat) :
    pairs w i ≤ pairs (sortCoord j w) i := by
  by_cases h : i = j
  · subst j
    apply Finset.sum_le_sum
    intro x hx
    have no := (lowMem i x).mp hx
    rw [sortCoord_low _ _ _ no, sortCoord_high _ _ _ no,
      min_eq_right ((min_le_left ..).trans (le_max_left ..))]
  · rw [pairs_fiber i j, pairs_fiber i j]
    exact Finset.sum_le_sum (fun _ hx => sort_fiber_le h w ((lowMem ..).mp hx))

lemma sorted_antitone {w : W n → Nat} (h : ∀ i, SortedCoord i w) : Antitone w := by
  intro a b hab
  have add (t : W n) : w (a ∪ t) ≤ w a := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t _ ih =>
        rw [Finset.union_insert]
        by_cases hit : i ∈ a ∪ t
        · simpa [Finset.insert_eq_of_mem hit] using ih
        · exact (h i _ hit).trans ih
  simpa [Finset.union_eq_right.mpr hab] using add b

lemma sortCoord_reflect_one (j : Fin n) (w : W n → Nat)
    (h : ∀ x, sortCoord j w x ≤ 1) : ∀ x, w x ≤ 1 := by
  intro x
  by_cases hit : j ∈ x
  · have hs := h (x.erase j)
    rw [sortCoord_low _ _ _ (Finset.notMem_erase j x), Finset.insert_erase hit] at hs
    exact (le_max_right ..).trans hs
  · have hs := h x
    rw [sortCoord_low _ _ _ hit] at hs
    exact (le_max_left ..).trans hs

end CoordinateSortSection

section DownsetLinkSection
open scoped BigOperators Classical

noncomputable def link (w : W n → Nat) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => j ≠ i ∧ 0 < w {i, j})

lemma link_mem {w : W n → Nat} {i j : Fin n} :
    j ∈ link w i ↔ j ≠ i ∧ 0 < w {i, j} := by simp [link]

lemma edge_endpoint_subset_link {w : W n → Nat} (hw : Antitone w) {i : Fin n}
    {x : W n} (hi : i ∉ x) (hp : 0 < w (insert i x)) : x ⊆ link w i := by
  intro j hj
  refine link_mem.mpr ⟨fun e => hi (e ▸ hj), hp.trans_le (hw ?_)⟩
  simp [Finset.insert_subset_iff, hj]

lemma sorted_pairs {w : W n → Nat} (hw : Antitone w) (i : Fin n) :
    pairs w i = (lows i).sum (fun x => w (insert i x)) := by
  unfold pairs
  apply Finset.sum_congr rfl
  intro x _
  exact min_eq_right (hw (Finset.subset_insert i x))

lemma singleton_pos_two {w : W n → Nat} (hw : Antitone w) (i : Fin n)
    (h : 2 ≤ pairs w i) : 0 < w {i} := by
  by_contra! hz
  have z : pairs w i = 0 := by
    rw [sorted_pairs hw i]
    apply Finset.sum_eq_zero
    intro x _
    have le := hw (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i x))
    omega
  omega

lemma link_bound_demand {a b : Fin n} {w : W n → Nat} (hw : Antitone w) (i : Fin n)
    (h : demand a b i ≤ pairs w i) : demand a b i ≤ w {i} + (link w i).card := by
  have hd2 : 2 ≤ demand a b i := by unfold demand; split_ifs <;> omega
  have hd3 : demand a b i ≤ 3 := by unfold demand; split_ifs <;> omega
  have pos := singleton_pos_two hw i (hd2.trans h)
  by_contra! lt
  have lc : (link w i).card ≤ 1 := by omega
  have sums : pairs w i ≤ ((link w i).powerset).card * w {i} := by
    rw [sorted_pairs hw i]
    have subset : (lows i).filter (fun x => 0 < w (insert i x)) ⊆ (link w i).powerset := by
      intro x hx
      obtain ⟨low, hp⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_powerset.mpr (edge_endpoint_subset_link hw ((lowMem i x).mp low) hp)
    calc
      _ = ((lows i).filter (fun x => 0 < w (insert i x))).sum (fun x => w (insert i x)) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro x _
          split_ifs <;> omega
      _ ≤ ((link w i).powerset).sum (fun _ => w {i}) := by
          refine le_trans (Finset.sum_le_sum (fun x _ => hw ?_))
            (Finset.sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Nat.zero_le _))
          exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i _)
      _ = _ := by simp
  rw [Finset.card_powerset] at sums
  have alt : (link w i).card = 0 ∨ (link w i).card = 1 := by omega
  rcases alt with e | e <;> simp [e] at sums <;> omega

noncomputable def positivePairs (w : W n → Nat) : Finset (W n) :=
  Finset.univ.filter (fun x => x.card = 2 ∧ 0 < w x)

lemma link_to_pairs {w : W n → Nat} (i : Fin n) :
    (link w i).image (fun j => ({i, j} : W n)) =
      (positivePairs w).filter (fun x => i ∈ x) := by
  ext x
  simp only [Finset.mem_image, link_mem, Finset.mem_filter, positivePairs,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, ⟨ne, pos⟩, rfl⟩
    exact ⟨⟨Finset.card_eq_two.mpr ⟨i, j, Ne.symm ne, rfl⟩, pos⟩, by simp⟩
  · rintro ⟨⟨card, pos⟩, mem⟩
    obtain ⟨a, b, ne, rfl⟩ := Finset.card_eq_two.mp card
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact ⟨b, ⟨Ne.symm ne, pos⟩, rfl⟩
    · rw [Finset.pair_comm] at pos ⊢
      exact ⟨a, ⟨ne, pos⟩, rfl⟩

lemma link_count {w : W n → Nat} (i : Fin n) :
    (link w i).card = ((positivePairs w).filter (fun x => i ∈ x)).card := by
  rw [← link_to_pairs]
  symm
  apply Finset.card_image_of_injOn
  intro a ha b hb e
  have na := (link_mem.mp ha).1
  have nb := (link_mem.mp hb).1
  have := congrArg (fun x : W n => x.erase i) e
  simpa [Finset.erase_insert, Ne.symm na, Ne.symm nb] using this

lemma link_total (w : W n → Nat) : ∑ i, (link w i).card = 2 * (positivePairs w).card := by
  simp only [link_count, Finset.card_filter]
  rw [Finset.sum_comm]
  have c (x : W n) (hx : x ∈ positivePairs w) :
      (∑ i : Fin n, if i ∈ x then 1 else 0) = 2 := by
    rw [← Finset.card_filter]
    simpa using (Finset.mem_filter.mp hx).2.1
  rw [Finset.sum_const_nat c, Nat.mul_comm]

lemma mass_at_least_parts (w : W n → Nat) :
    w ∅ + (∑ i : Fin n, w {i}) + (positivePairs w).card ≤ ∑ x, w x := by
  let singles : Finset (W n) := Finset.univ.image (fun i : Fin n => {i})
  have singleCard {x : W n} (hx : x ∈ singles) : x.card = 1 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; simp
  have twoCard {x : W n} (hx : x ∈ positivePairs w) : x.card = 2 :=
    (Finset.mem_filter.mp hx).2.1
  have e : Disjoint ({∅} : Finset (W n)) singles := by
    rw [Finset.disjoint_singleton_left]; intro hx; simpa using singleCard hx
  have ds : Disjoint (({∅} : Finset (W n)) ∪ singles) (positivePairs w) := by
    apply Finset.disjoint_left.mpr; intro x hx hp; have c := twoCard hp
    rcases Finset.mem_union.mp hx with hx | hx
    · simp only [Finset.mem_singleton] at hx; subst x; simp at c
    · have := singleCard hx; omega
  have singleSum : singles.sum w = ∑ i : Fin n, w {i} :=
    Finset.sum_image (fun i _ j _ e => Finset.singleton_inj.mp e)
  calc
    _ ≤ w ∅ + (∑ i : Fin n, w {i}) + (positivePairs w).sum w := by
      apply Nat.add_le_add_left
      simpa using (Finset.sum_le_sum (s := positivePairs w)
        (f := fun _ => 1) (g := w) (fun _ hx => (Finset.mem_filter.mp hx).2.2))
    _ = ((({∅} : Finset (W n)) ∪ singles) ∪ positivePairs w).sum w := by
      rw [Finset.sum_union ds, Finset.sum_union e, Finset.sum_singleton, singleSum]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

lemma sum_demand {a b : Fin n} (hab : a ≠ b) :
    (∑ i : Fin n, demand a b i) + 2 = 3 * n := by
  have eq : ∀ i : Fin n, demand a b i + (if i = a ∨ i = b then 1 else 0) = 3 := by
    intro i; unfold demand; split_ifs <;> omega
  have s := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => eq i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at s
  have c2 : (∑ i : Fin n, if i = a ∨ i = b then 1 else 0) = 2 := by
    rw [← Finset.card_filter]
    have fe : Finset.univ.filter (fun i : Fin n => i = a ∨ i = b) = {a, b} := by
      ext i; simp [Finset.mem_insert, Finset.mem_singleton]
    rw [fe, Finset.card_pair hab]
  rw [c2] at s
  omega

lemma sorted_mass_ab {a b : Fin n} (hab : a ≠ b) {w : W n → Nat} (hw : Antitone w)
    (good : ∀ i, demand a b i ≤ pairs w i) :
    (2 * n ≤ ∑ x, w x) ∧
      ((∑ x, w x) = 2 * n → w ∅ = 1 ∧ (∀ x, w x ≤ 1) ∧ (positivePairs w).card = n - 1) := by
  have hd2 (i : Fin n) : 2 ≤ demand a b i := by unfold demand; split_ifs <;> omega
  have head : 0 < w ∅ := (singleton_pos_two hw a (hd2 a |>.trans (good a))).trans_le (hw (Finset.empty_subset _))
  have ss : n ≤ ∑ i : Fin n, w {i} := by
    simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (f := fun _ => 1) (g := fun i => w {i}) (fun i _ => singleton_pos_two hw i (hd2 i |>.trans (good i))))
  have ls : ∑ i : Fin n, demand a b i ≤ (∑ i : Fin n, w {i}) + 2 * (positivePairs w).card := by
    rw [← link_total w, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => link_bound_demand hw i (good i))
  have sd := sum_demand hab
  have ms := mass_at_least_parts w
  have hn2 : 2 ≤ n := by
    have hsub : ({a, b} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hab, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  refine ⟨by omega, fun h => ⟨by omega, ?_, by omega⟩⟩
  intro x
  have := hw (Finset.empty_subset x)
  omega

lemma sorted_exact_ab {a b : Fin n} (hab : a ≠ b) {w : W n → Nat} (hw : Antitone w)
    (good : ∀ i, demand a b i ≤ pairs w i) (hm : (∑ x, w x) = 2 * n) :
    (∀ i, (link w i).card = demand a b i - 1) ∧
    (∀ x, 0 < w x ↔ x = ∅ ∨ x.card = 1 ∨ x ∈ positivePairs w) := by
  obtain ⟨head, ones, pc⟩ := (sorted_mass_ab hab hw good).2 hm
  have hd2 (i : Fin n) : 2 ≤ demand a b i := by unfold demand; split_ifs <;> omega
  have sp (i : Fin n) : w {i} = 1 := by
    have := singleton_pos_two hw i (hd2 i |>.trans (good i))
    have := ones {i}
    omega
  have dl (i : Fin n) : demand a b i - 1 ≤ (link w i).card := by
    have := link_bound_demand hw i (good i)
    have := sp i
    omega
  have hn2 : 2 ≤ n := by
    have hcard := Finset.card_le_card (Finset.subset_univ ({a, b} : Finset (Fin n)))
    rw [Finset.card_pair hab, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have sd := sum_demand hab
  have sdm1 : ∑ i : Fin n, (demand a b i - 1) = 2 * (n - 1) := by
    have eq (i : Fin n) : (demand a b i - 1) + 1 = demand a b i := by have := hd2 i; omega
    have s := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => eq i)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at s
    change (∑ x : Fin n, (demand a b x - 1)) + n = ∑ x : Fin n, demand a b x at s
    change (∑ x : Fin n, demand a b x) + 2 = 3 * n at sd
    omega
  have de (i : Fin n) : (link w i).card = demand a b i - 1 := by
    have e : ∑ j : Fin n, (demand a b j - 1) = ∑ j : Fin n, (link w j).card := by
      rw [sdm1, link_total, pc]
    exact (Finset.sum_eq_sum_iff_of_le (fun j _ => dl j)).mp e i (Finset.mem_univ i) |>.symm
  refine ⟨de, ?_⟩
  let A : Finset (W n) := Finset.univ.filter (fun x => 0 < w x)
  let s : Finset (W n) := Finset.univ.filter (fun x => x = ∅ ∨ x.card = 1 ∨ x ∈ positivePairs w)
  have sub : s ⊆ A := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases (Finset.mem_filter.mp hx).2 with rfl | hc | hp
    · omega
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc; simp [sp]
    · exact (Finset.mem_filter.mp hp).2.2
  have ac : A.card = 2 * n := by
    rw [Finset.card_filter, ← hm]
    apply Finset.sum_congr rfl; intro x _; have := ones x; split_ifs <;> omega
  have sc : s.card = 2 * n := by
    let singles : Finset (W n) := Finset.univ.image (fun i : Fin n => {i})
    have hs (x : W n) : x ∈ singles ↔ x.card = 1 := by
      simp only [singles, Finset.mem_image, Finset.mem_univ, true_and, Finset.card_eq_one, eq_comm]
    have eq : s = (({∅} : Finset (W n)) ∪ singles) ∪ positivePairs w := by ext x; simp [s, hs, or_assoc]
    have e : Disjoint ({∅} : Finset (W n)) singles := by simp [Finset.disjoint_singleton_left, hs]
    have ds : Disjoint (({∅} : Finset (W n)) ∪ singles) (positivePairs w) := by
      apply Finset.disjoint_left.mpr; intro x hx hp
      have hc := (Finset.mem_filter.mp hp).2.1
      rcases Finset.mem_union.mp hx with hx | hx
      · simp only [Finset.mem_singleton] at hx; subst x; simp at hc
      · have := (hs x).mp hx; omega
    have c : singles.card = n := by
      unfold singles; rw [Finset.card_image_of_injective _ (fun i j e => Finset.singleton_inj.mp e)]; simp
    rw [eq, Finset.card_union_of_disjoint ds, Finset.card_union_of_disjoint e, c, pc, Finset.card_singleton]
    omega
  have e : s = A := Finset.eq_of_subset_of_card_le sub (by omega)
  intro x
  simpa [s, A] using Iff.symm (Finset.ext_iff.mp e x)

lemma sorted_exact_pairs_ab {a b : Fin n} (hab : a ≠ b) {w : W n → Nat} (hw : Antitone w)
    (good : ∀ i, demand a b i ≤ pairs w i) (hm : (∑ x, w x) = 2 * n) (i : Fin n) :
    pairs w i = demand a b i := by
  obtain ⟨_, ones, _⟩ := (sorted_mass_ab hab hw good).2 hm
  obtain ⟨degree, support⟩ := sorted_exact_ab hab hw good hm
  let t : Finset (W n) := insert ∅ ((link w i).image (fun j => {j}))
  have sub : (lows i).filter (fun x => 0 < w (insert i x)) ⊆ t := by
    intro x hx
    obtain ⟨low, hx⟩ := Finset.mem_filter.mp hx
    have no := (lowMem i x).mp low
    have hc : (insert i x).card = x.card + 1 := Finset.card_insert_of_notMem no
    apply Finset.mem_insert.mpr
    rcases (support (insert i x)).mp hx with h | h | h
    · have := congrArg Finset.card h; simp at this
    · exact Or.inl (Finset.card_eq_zero.mp (by omega))
    · have h2 := (Finset.mem_filter.mp h).2.1
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (by omega : x.card = 1)
      exact Or.inr (Finset.mem_image.mpr ⟨j, (edge_endpoint_subset_link hw no hx) (Finset.mem_singleton_self j), rfl⟩)
  have tc : t.card ≤ demand a b i := by
    have hc := Finset.card_insert_le ∅ ((link w i).image (fun j => ({j} : W n)))
    have hl : ((link w i).image (fun j => ({j} : W n))).card ≤ (link w i).card := Finset.card_image_le
    change t.card ≤ _ at hc
    have := degree i
    have hd2 : 2 ≤ demand a b i := by unfold demand; split_ifs <;> omega
    omega
  have le : pairs w i ≤ t.card := by
    rw [sorted_pairs hw i]
    have e : (lows i).sum (fun x => w (insert i x)) = ((lows i).filter (fun x => 0 < w (insert i x))).card := by
      rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro x _; have := ones (insert i x); split_ifs <;> omega
    rw [e]
    exact Finset.card_le_card sub
  exact le_antisymm (le.trans tc) (good i)

end DownsetLinkSection


section SquareLiftSection
open scoped BigOperators Classical symmDiff

def flipBit (i : Fin n) (x : W n) : W n := x ∆ {i}

lemma flip_self (i : Fin n) (x : W n) : flipBit i (flipBit i x) = x := by
  unfold flipBit
  exact symmDiff_symmDiff_cancel_right {i} x

lemma flip_comm (i j : Fin n) (x : W n) : flipBit i (flipBit j x) = flipBit j (flipBit i x) := by
  simp only [flipBit, symmDiff_assoc, symmDiff_comm ({j} : W n) {i}]

lemma flip_mem (i j : Fin n) (x : W n) : j ∈ flipBit i x ↔ if j = i then j ∉ x else j ∈ x := by
  by_cases e : j = i <;> simp [flipBit, Finset.mem_symmDiff, e]

lemma flip_of_low {i : Fin n} {x : W n} (h : i ∉ x) : flipBit i x = insert i x := by
  ext j; by_cases e : j = i
  · subst j; simp [flip_mem, h]
  · simp [flip_mem, e]

lemma flip_nontrivial (i : Fin n) (x : W n) : flipBit i x ≠ x := by
  intro e; have h := flip_mem i i x; rw [e] at h; simp at h

lemma flip_inj_axis (x : W n) : Function.Injective (fun i => flipBit i x) := by
  intro i j h; change flipBit i x = flipBit j x at h; by_contra! e
  have hi := flip_mem i i x; have hj := flip_mem j i x
  rw [h] at hi; simp [e] at hi hj; tauto

lemma flip_pair_axis {i j a b : Fin n} (x : W n) (ij : i ≠ j) (ab : a ≠ b)
    (h : flipBit i (flipBit j x) = flipBit a (flipBit b x)) :
    (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  have p : ({j, i} : W n) = {b, a} := by
    have h' : x ∆ ({j} ∆ {i}) = x ∆ ({b} ∆ {a}) := by simpa only [flipBit, symmDiff_assoc] using h
    have h'' := congrArg (fun z : W n => x ∆ z) h'
    have u : ({j} : W n) ∆ {i} = {j, i} := by rw [Finset.symmDiff_eq_union (by simpa using Ne.symm ij)]; simp
    have v : ({b} : W n) ∆ {a} = {b, a} := by rw [Finset.symmDiff_eq_union (by simpa using Ne.symm ab)]; simp
    simpa only [symmDiff_symmDiff_cancel_left, u, v] using h''
  have im : i = a ∨ i = b := by have m : i ∈ ({b, a} : W n) := p ▸ (by simp); simpa [or_comm] using m
  have jm : j = a ∨ j = b := by have m : j ∈ ({b, a} : W n) := p ▸ (by simp); simpa [or_comm] using m
  rcases im with rfl | rfl <;> rcases jm with rfl | rfl <;> tauto

lemma square_masks (a A b B c C d D : Nat)
    (ha : a ≤ 1) (hA : A ≤ 1) (hb : b ≤ 1) (hB : B ≤ 1)
    (hc : c ≤ 1) (hC : C ≤ 1) (hd : d ≤ 1) (hD : D ≤ 1)
    (pa : 0 < max a A) (pb : 0 < max b B) (pc : 0 < max c C) (pd : 0 < max d D)
    (eab : 0 < min a b + min A B) (eac : 0 < min a c + min A C)
    (ebd : 0 < min b d + min B D) (ecd : 0 < min c d + min C D)
    (nad : 0 < min a A → 0 < min d D → 0 < min b B ∨ 0 < min c C)
    (nbc : 0 < min b B → 0 < min c C → 0 < min a A ∨ 0 < min d D) :
    (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d) ∨ (0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D) := by omega

lemma flip_two_ne {i j : Fin n} (h : i ≠ j) (x : W n) (a : Fin n) :
    flipBit i (flipBit j x) ≠ flipBit a x := by
  intro e; by_cases ia : i = a
  · subst a; exact flip_nontrivial j x (by simpa only [flip_self] using congrArg (flipBit i) e)
  · have hh := congrArg (fun z : W n => i ∈ z) e
    simp only [flip_mem, h, ia, ite_true, ite_false] at hh; tauto

lemma flip_two_ne_self {i j : Fin n} (h : i ≠ j) (x : W n) :
    flipBit i (flipBit j x) ≠ x := by
  intro e; exact h (flip_inj_axis x (by simpa only [flip_self] using (congrArg (flipBit i) e).symm))

def FullSq (w : W n → Nat) (i j : Fin n) (x : W n) : Prop :=
  0 < w x ∧ 0 < w (flipBit i x) ∧ 0 < w (flipBit j x) ∧ 0 < w (flipBit i (flipBit j x))

def HasSq (w : W n → Nat) (i j : Fin n) : Prop := ∃ x, FullSq w i j x

lemma fullSq_rotate {w : W n → Nat} {i j : Fin n} {x : W n} (h : FullSq w i j x) :
    FullSq w i j (flipBit j x) := by
  rcases h with ⟨a, b, c, d⟩
  exact ⟨c, d, by simpa only [flip_self] using a, by simpa only [flip_self] using b⟩

lemma fullSq_swap {w : W n → Nat} {i j : Fin n} {x : W n} (h : FullSq w i j x) :
    FullSq w j i x := by
  rcases h with ⟨a, b, c, d⟩; exact ⟨a, c, b, by simpa only [flip_comm j i x] using d⟩

noncomputable def doubled (w : W n → Nat) (j : Fin n) : Finset (W n) :=
  (lows j).filter (fun x => 0 < min (w x) (w (insert j x)))

lemma doubled_mem {w : W n → Nat} {j : Fin n} {x : W n} :
    x ∈ doubled w j ↔ j ∉ x ∧ 0 < w x ∧ 0 < w (flipBit j x) := by
  rw [doubled, Finset.mem_filter, lowMem]
  constructor
  · rintro ⟨h, p⟩; rw [← flip_of_low h] at p; exact ⟨h, (Nat.lt_min.mp p).1, (Nat.lt_min.mp p).2⟩
  · rintro ⟨h, p, q⟩; exact ⟨h, Nat.lt_min.mpr ⟨p, by simpa only [flip_of_low h] using q⟩⟩

lemma doubled_card {w : W n → Nat} (h : ∀ x, w x ≤ 1) (j : Fin n) :
    (doubled w j).card = pairs w j := by
  unfold doubled pairs; rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro x _
  have := h x; have := h (insert j x); split_ifs <;> omega

lemma doubled_sort (w : W n → Nat) (j : Fin n) : doubled (sortCoord j w) j = doubled w j := by
  ext x; simp only [doubled, Finset.mem_filter, lowMem]
  by_cases h : j ∉ x
  · rw [sortCoord_low _ _ _ h, sortCoord_high _ _ _ h,
      min_eq_right ((min_le_left ..).trans (le_max_left ..))]
  · simp [h]

lemma hasSq_doubles {w : W n → Nat} {i j : Fin n} (hne : i ≠ j) (h : HasSq w i j) :
    ∃ x, x ∈ doubled w j ∧ flipBit i x ∈ doubled w j := by
  obtain ⟨x, h⟩ := h
  have aux {x : W n} (no : j ∉ x) (hs : FullSq w i j x) : x ∈ doubled w j ∧ flipBit i x ∈ doubled w j := by
    rcases hs with ⟨a, b, c, d⟩
    refine ⟨doubled_mem.mpr ⟨no, a, c⟩, doubled_mem.mpr ⟨?_, b, ?_⟩⟩
    · simpa [flip_mem, hne.symm] using no
    · simpa only [flip_comm j i x] using d
  by_cases hit : j ∈ x
  · exact ⟨flipBit j x, aux (by simp [flip_mem, hit]) (fullSq_rotate h)⟩
  · exact ⟨x, aux hit h⟩

lemma hasSq_of_doubles {w : W n → Nat} {i j : Fin n} {x : W n}
    (h : x ∈ doubled w j) (hf : flipBit i x ∈ doubled w j) : HasSq w i j := by
  obtain ⟨_, a, c⟩ := doubled_mem.mp h; obtain ⟨_, b, d⟩ := doubled_mem.mp hf
  exact ⟨x, a, b, c, by simpa only [flip_comm j i x] using d⟩

lemma two_path_diagonal {S : Finset (W n)} (card : S.card = 2) {a : Fin n}
    {x : W n} (hx : x ∈ S) (ha : flipBit a x ∈ S) {i j : Fin n} (ij : i ≠ j)
    {u : W n} (hu : u ∈ S) (hy : flipBit i (flipBit j u) ∈ S) : False := by
  have sub : ({x, flipBit a x} : Finset (W n)) ⊆ S := by
    intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · rw [Finset.mem_singleton.mp hz]; exact ha
  have c2 : ({x, flipBit a x} : Finset (W n)).card = 2 := Finset.card_pair (Ne.symm (flip_nontrivial a x))
  have eq : S = {x, flipBit a x} := (Finset.eq_of_subset_of_card_le sub (by omega)).symm
  rw [eq] at hu hy
  rcases Finset.mem_insert.mp hu with rfl | hu'
  · rcases Finset.mem_insert.mp hy with h | h
    · exact flip_two_ne_self ij _ h
    · exact flip_two_ne ij _ _ (Finset.mem_singleton.mp h)
  · rw [Finset.mem_singleton.mp hu'] at hy
    rcases Finset.mem_insert.mp hy with h | h
    · exact flip_two_ne ij _ _ (h.trans (flip_self a x).symm)
    · exact flip_two_ne_self ij _ ((Finset.mem_singleton.mp h).trans rfl)

lemma three_path {S : Finset (W n)} (card : S.card = 3) {a b : Fin n} (ne : a ≠ b)
    {x y : W n} (hx : x ∈ S) (ha : flipBit a x ∈ S) (hy : y ∈ S) (hb : flipBit b y ∈ S) :
    ∃ r, S = {r, flipBit a r, flipBit b r} := by
  have meet : ∃ r, (r = x ∨ r = flipBit a x) ∧ (r = y ∨ r = flipBit b y) := by
    by_contra hn
    let U : Finset (W n) := {x, flipBit a x}
    let V : Finset (W n) := {y, flipBit b y}
    have dis : Disjoint U V := Finset.disjoint_left.mpr (fun r hr hv =>
      hn ⟨r, by simpa [U] using hr, by simpa [V] using hv⟩)
    have sub : U ∪ V ⊆ S := fun r hr => by
      simp only [U, V, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with (rfl | rfl) | (rfl | rfl) <;> assumption
    have c := Finset.card_le_card sub
    have cu : U.card = 2 := Finset.card_pair (Ne.symm (flip_nontrivial a x))
    have cv : V.card = 2 := Finset.card_pair (Ne.symm (flip_nontrivial b y))
    rw [Finset.card_union_of_disjoint dis, card, cu, cv] at c; omega
  obtain ⟨r, ea, eb⟩ := meet
  have ra : r ∈ S ∧ flipBit a r ∈ S := by
    rcases ea with rfl | rfl
    · exact ⟨hx, ha⟩
    · exact ⟨ha, by simpa only [flip_self] using hx⟩
  have rb : flipBit b r ∈ S := by
    rcases eb with rfl | rfl
    · exact hb
    · simpa only [flip_self] using hy
  have sb : ({r, flipBit a r, flipBit b r} : Finset (W n)) ⊆ S := fun t ht => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> [exact ra.1; exact ra.2; exact rb]
  have cb : ({r, flipBit a r, flipBit b r} : Finset (W n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Ne.symm (flip_nontrivial a r), Ne.symm (flip_nontrivial b r)⟩),
      Finset.card_pair (fun e => ne (flip_inj_axis r e))]
  exact ⟨r, (Finset.eq_of_subset_of_card_le sb (by omega)).symm⟩

lemma path_diagonal {S : Finset (W n)} {r : W n} {a b i j : Fin n}
    (ab : a ≠ b) (ij : i ≠ j) (hS : S = {r, flipBit a r, flipBit b r})
    {x : W n} (hx : x ∈ S) (hy : flipBit i (flipBit j x) ∈ S) :
    flipBit i x ∈ S ∨ flipBit j x ∈ S := by
  have leaves {a b : Fin n} (ab : a ≠ b) (hx : x = flipBit a r)
      (hy : flipBit i (flipBit j x) = flipBit b r) :
      flipBit i x = r ∨ flipBit j x = r := by
    have rr : flipBit a x = r := by rw [hx, flip_self]
    have ee : flipBit i (flipBit j x) = flipBit b (flipBit a x) := by rw [rr, hy]
    rcases flip_pair_axis x ij ab.symm ee with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact Or.inr rr
    · exact Or.inl rr
  have root : r ∈ S := by rw [hS]; simp
  rw [hS] at hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | xa | xb
  · rcases hy with e | e | e
    · exact (flip_two_ne_self ij _ e).elim
    · exact (flip_two_ne ij _ _ e).elim
    · exact (flip_two_ne ij _ _ e).elim
  · rcases hy with e | e | e
    · have rr : flipBit a x = r := by rw [xa, flip_self]
      exact (flip_two_ne ij _ _ (e.trans rr.symm)).elim
    · exact (flip_two_ne_self ij _ (e.trans xa.symm)).elim
    · rcases leaves ab xa e with h | h
      · exact Or.inl (by rw [h]; exact root)
      · exact Or.inr (by rw [h]; exact root)
  · rcases hy with e | e | e
    · have rr : flipBit b x = r := by rw [xb, flip_self]
      exact (flip_two_ne ij _ _ (e.trans rr.symm)).elim
    · rcases leaves ab.symm xb e with h | h
      · exact Or.inl (by rw [h]; exact root)
      · exact Or.inr (by rw [h]; exact root)
    · exact (flip_two_ne_self ij _ (e.trans xb.symm)).elim

lemma flip_preserve_low {i j : Fin n} (h : i ≠ j) {x : W n} (hx : j ∉ x) :
    j ∉ flipBit i x := by simpa [flip_mem, h.symm] using hx

lemma edge_unsort_positive {w : W n → Nat} {i j : Fin n} (ne : i ≠ j)
    (he : pairs w i = pairs (sortCoord j w) i) {x : W n} (lo : j ∉ x)
    (a : 0 < sortCoord j w x) (b : 0 < sortCoord j w (flipBit i x)) :
    0 < min (w x) (w (flipBit i x)) + min (w (flipBit j x)) (w (flipBit j (flipBit i x))) := by
  have aux {x : W n} (lo : j ∉ x) (li : i ∉ x)
      (a : 0 < sortCoord j w x) (b : 0 < sortCoord j w (flipBit i x)) :
      0 < min (w x) (w (flipBit i x)) + min (w (flipBit j x)) (w (flipBit j (flipBit i x))) := by
    have eq := sort_fiber_exact ne w he lo
    have li' : i ∉ insert j x := by simp [ne, li]
    rw [flip_of_low li] at b ⊢
    rw [flip_of_low lo, flip_of_low (by simp [ne.symm, lo] : j ∉ insert i x)]
    unfold fiberEdge at eq
    simp only [if_pos li, if_pos li', Finset.insert_comm i j x] at eq
    omega
  by_cases hit : i ∈ x
  · have e := aux (flip_preserve_low ne lo) (by simp [flip_mem, hit]) b (by simpa only [flip_self] using a)
    simpa only [flip_self, min_comm (w (flipBit i x)) (w x),
      min_comm (w (flipBit j (flipBit i x))) (w (flipBit j x))] using e
  · exact aux lo hit a b

lemma sort_low_pos {w : W n → Nat} {j : Fin n} {x : W n} (hit : j ∈ x)
    (h : 0 < sortCoord j w x) : 0 < sortCoord j w (flipBit j x) := by
  have lo : j ∉ flipBit j x := by simp [flip_mem, hit]
  have he : insert j (flipBit j x) = x := by rw [← flip_of_low lo, flip_self]
  have h' := sorted_self j w _ lo
  rw [he] at h'
  exact h.trans_le h'

lemma normalize_square {w : W n → Nat} {i k j : Fin n}
    (ij : i ≠ j) (kj : k ≠ j) (s : HasSq (sortCoord j w) i k) :
    ∃ x, j ∉ x ∧ FullSq (sortCoord j w) i k x := by
  obtain ⟨x, a, b, c, d⟩ := s
  by_cases h : j ∈ x
  · have hi : j ∈ flipBit i x := by simp [flip_mem, ij.symm, h]
    have hk : j ∈ flipBit k x := by simp [flip_mem, kj.symm, h]
    have hik : j ∈ flipBit i (flipBit k x) := by simp [flip_mem, ij.symm, kj.symm, h]
    refine ⟨flipBit j x, by simp [flip_mem, h], sort_low_pos h a, ?_, ?_, ?_⟩
    · simpa only [flip_comm i j x] using sort_low_pos hi b
    · simpa only [flip_comm k j x] using sort_low_pos hk c
    · simpa only [flip_comm k j x, flip_comm i j (flipBit k x)] using sort_low_pos hik d
  · exact ⟨x, h, a, b, c, d⟩

lemma square_unsort_off_axis {w : W n → Nat} {j i k : Fin n}
    (one : ∀ x, w x ≤ 1) (exactEdge : ∀ i, pairs w i = pairs (sortCoord j w) i)
    (diag : ∀ {u : W n}, u ∈ doubled w j → flipBit i (flipBit k u) ∈ doubled w j →
      flipBit i u ∈ doubled w j ∨ flipBit k u ∈ doubled w j)
    (ij : i ≠ j) (kj : k ≠ j) (s : HasSq (sortCoord j w) i k) : HasSq w i k := by
  obtain ⟨x, hx, p, q, u, v⟩ := normalize_square ij kj s
  let y := flipBit i x
  let z := flipBit k x
  let t := flipBit i z
  have hy : j ∉ y := flip_preserve_low ij hx
  have hz : j ∉ z := flip_preserve_low kj hx
  have ht : j ∉ t := flip_preserve_low ij hz
  have zy : flipBit k y = t := flip_comm k i x
  have pq := edge_unsort_positive ij (exactEdge i) hx p q
  have pu := edge_unsort_positive kj (exactEdge k) hx p u
  have qv := edge_unsort_positive kj (exactEdge k) hy q (by rw [zy]; exact v)
  have uv := edge_unsort_positive ij (exactEdge i) hz u v
  rw [zy] at qv
  have dmem {x : W n} (hx : j ∉ x) : x ∈ doubled w j ↔ 0 < min (w x) (w (flipBit j x)) := by
    simp [doubled_mem, hx, Nat.lt_min]
  have nad (pa : 0 < min (w x) (w (flipBit j x))) (pd : 0 < min (w t) (w (flipBit j t))) :
      0 < min (w y) (w (flipBit j y)) ∨ 0 < min (w z) (w (flipBit j z)) :=
    (diag ((dmem hx).mpr pa) ((dmem ht).mpr pd)).imp (dmem hy).mp (dmem hz).mp
  have nbc (pb : 0 < min (w y) (w (flipBit j y))) (pc : 0 < min (w z) (w (flipBit j z))) :
      0 < min (w x) (w (flipBit j x)) ∨ 0 < min (w t) (w (flipBit j t)) := by
    have ey : flipBit i y = x := flip_self i x
    have r := diag ((dmem hy).mpr pb)
      (show flipBit i (flipBit k y) ∈ doubled w j by rw [zy]; simpa only [t, flip_self] using (dmem hz).mpr pc)
    rw [ey, zy] at r
    exact r.imp (dmem hx).mp (dmem ht).mp
  have maxPos {x : W n} (hx : j ∉ x) (p : 0 < sortCoord j w x) : 0 < max (w x) (w (flipBit j x)) := by
    simpa only [sortCoord_low _ _ _ hx, flip_of_low hx] using p
  rcases square_masks (w x) (w (flipBit j x)) (w y) (w (flipBit j y))
      (w z) (w (flipBit j z)) (w t) (w (flipBit j t))
      (one _) (one _) (one _) (one _) (one _) (one _) (one _) (one _)
      (maxPos hx p) (maxPos hy q) (maxPos hz u) (maxPos ht v) pq pu qv uv nad nbc with h | h
  · exact ⟨x, h⟩
  · refine ⟨flipBit j x, h.1, ?_, ?_, ?_⟩
    · simpa only [flip_comm i j x] using h.2.1
    · simpa only [flip_comm k j x] using h.2.2.1
    · simpa only [flip_comm k j x, flip_comm i j (flipBit k x)] using h.2.2.2

end SquareLiftSection


section ExtremalSquaresSection
open scoped BigOperators Classical

lemma hasSq_symm {w : W n → Nat} {i j : Fin n} (h : HasSq w i j) : HasSq w j i :=
  ⟨h.choose, fullSq_swap h.choose_spec⟩

lemma square_unsort_axis {w : W n → Nat} {a j : Fin n} (ne : a ≠ j)
    (h : HasSq (sortCoord j w) a j) : HasSq w a j := by
  obtain ⟨x, hx, hf⟩ := hasSq_doubles ne h
  rw [doubled_sort] at hx hf
  exact hasSq_of_doubles hx hf

def DemandNeighbors (a b : Fin n) (R : Fin n → Fin n → Prop) : Prop :=
  ∀ j, (j = a ∨ j = b → ∃ u, u ≠ j ∧ R u j) ∧
       (j ≠ a → j ≠ b → ∃ u v, u ≠ v ∧ u ≠ j ∧ v ≠ j ∧ R u j ∧ R v j)

lemma square_unsort_ab {a b : Fin n} {w : W n → Nat} {j : Fin n} {R : Fin n → Fin n → Prop}
    (hR : DemandNeighbors a b R) (loop : ∀ i, ¬ R i i) (one : ∀ x, w x ≤ 1)
    (pairsD : ∀ i, pairs w i = demand a b i) (pres : ∀ i, pairs w i = pairs (sortCoord j w) i)
    (sq : ∀ i k, R i k → HasSq (sortCoord j w) i k) :
    ∀ i k, R i k → HasSq w i k := by
  intro i k hik
  by_cases ij : i = j
  · subst i
    have hkj : k ≠ j := fun e => loop j (by simpa [e] using hik)
    exact hasSq_symm (square_unsort_axis hkj (hasSq_symm (sq _ _ hik)))
  by_cases kj : k = j
  · subst k
    exact square_unsort_axis ij (sq _ _ hik)
  have ik : i ≠ k := fun e => loop k (e ▸ hik)
  refine square_unsort_off_axis one pres (fun {u} hu hy => ?_) ij kj (sq _ _ hik)
  by_cases hj : j = a ∨ j = b
  · obtain ⟨u0, u0j, hu0⟩ := (hR j).1 hj
    obtain ⟨x, hx, hxa⟩ := hasSq_doubles u0j (square_unsort_axis u0j (sq _ _ hu0))
    have c : (doubled w j).card = 2 := by rw [doubled_card one, pairsD j]; simp [demand, hj]
    exact False.elim (two_path_diagonal c hx hxa ik hu hy)
  · push Not at hj
    obtain ⟨u1, u2, u12, u1j, u2j, hu1, hu2⟩ := (hR j).2 hj.1 hj.2
    obtain ⟨x, hx, hxa⟩ := hasSq_doubles u1j (square_unsort_axis u1j (sq _ _ hu1))
    obtain ⟨y, hy0, hyb⟩ := hasSq_doubles u2j (square_unsort_axis u2j (sq _ _ hu2))
    have c : (doubled w j).card = 3 := by rw [doubled_card one, pairsD j]; simp [demand, hj.1, hj.2]
    obtain ⟨r, path⟩ := three_path c u12 hx hxa hy0 hyb
    exact path_diagonal u12 ik path hu hy

lemma sorts_with_lift_ab (a b : Fin n) (w : W n → Nat) (l : List (Fin n))
    (good : ∀ i, demand a b i ≤ pairs w i) :
    ∃ v : W n → Nat, (∀ j ∈ l, SortedCoord j v) ∧
      (∑ x, v x) = ∑ x, w x ∧ (∀ i, pairs w i ≤ pairs v i) ∧
      (((∀ x, v x ≤ 1) ∧ (∀ i, pairs v i = demand a b i)) →
        (∀ x, w x ≤ 1) ∧ (∀ i, pairs w i = demand a b i) ∧
        ∀ R : Fin n → Fin n → Prop, DemandNeighbors a b R → (∀ i, ¬ R i i) →
          (∀ i j, R i j → HasSq v i j) → (∀ i j, R i j → HasSq w i j)) := by
  induction l with
  | nil => exact ⟨w, by simp, rfl, fun _ => le_rfl, fun h => ⟨h.1, h.2, fun _ _ _ => id⟩⟩
  | cons j l ih =>
      obtain ⟨v, hv, m, p, lift⟩ := ih
      refine ⟨sortCoord j v, ?_, (sortCoord_mass j v).trans m,
        fun i => (p i).trans (sortCoord_pairs i j v), ?_⟩
      · intro i hi
        by_cases e : i = j
        · subst i; exact sorted_self _ _
        · exact sorted_other e (hv i ((List.mem_cons.mp hi).resolve_left e))
      · rintro ⟨on, th⟩
        have one := sortCoord_reflect_one j v on
        have pD (i : Fin n) : pairs v i = demand a b i := le_antisymm
          ((sortCoord_pairs i j v).trans (th i).le) ((good i).trans (p i))
        obtain ⟨oneW, pW, liftW⟩ := lift ⟨one, pD⟩
        exact ⟨oneW, pW, fun R two loop sq => liftW R two loop
          (square_unsort_ab two loop one pD (fun i => (pD i).trans (th i).symm) sq)⟩

lemma extremal_squares_ab {a b : Fin n} (hab : a ≠ b) {w : W n → Nat}
    (good : ∀ i, demand a b i ≤ pairs w i) (mass : (∑ x, w x) = 2 * n) :
    (∀ x, w x ≤ 1) ∧ (∀ i, pairs w i = demand a b i) ∧
    ∃ R : Fin n → Fin n → Prop,
      (∀ ⦃i j⦄, R i j → R j i) ∧ (∀ i, ¬ R i i) ∧
      (∀ i, (Finset.univ.filter (R i)).card = demand a b i - 1) ∧
      (∀ i j, R i j → HasSq w i j) := by
  obtain ⟨v, sv, mv, pv, lift⟩ := sorts_with_lift_ab a b w (List.finRange n) good
  have anti := sorted_antitone (fun i => sv i (List.mem_finRange i))
  have gv (i : Fin n) := (good i).trans (pv i)
  have m := mv.trans mass
  obtain ⟨head, one, _⟩ := (sorted_mass_ab hab anti gv).2 m
  have pvD := sorted_exact_pairs_ab hab anti gv m
  obtain ⟨oneW, pW, liftW⟩ := lift ⟨one, pvD⟩
  let R (i j : Fin n) : Prop := j ∈ link v i
  have rs {i j} (h : R i j) : R j i := by
    obtain ⟨ne, pos⟩ := link_mem.mp h
    exact link_mem.mpr ⟨ne.symm, by simpa only [Finset.pair_comm] using pos⟩
  have rl (i : Fin n) : ¬ R i i := fun h => (link_mem.mp h).1 rfl
  have rd := (sorted_exact_ab hab anti gv m).1
  have rD : DemandNeighbors a b R := by
    intro j
    constructor
    · intro hj
      have hc : (link v j).card = 1 := by rw [rd j]; simp [demand, hj]
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc
      have hju : R j u := by change u ∈ link v j; rw [hu]; simp
      exact ⟨u, (link_mem.mp hju).1, rs hju⟩
    · intro hja hjb
      have hc : (link v j).card = 2 := by rw [rd j]; simp [demand, hja, hjb]
      obtain ⟨u1, u2, ne, e⟩ := Finset.card_eq_two.mp hc
      have ha : R j u1 := by change u1 ∈ link v j; rw [e]; simp
      have hb : R j u2 := by change u2 ∈ link v j; rw [e]; simp
      exact ⟨u1, u2, ne, (link_mem.mp ha).1, (link_mem.mp hb).1, rs ha, rs hb⟩
  have sq (i j : Fin n) (h : R i j) : HasSq v i j := by
    obtain ⟨ne, pos⟩ := link_mem.mp h
    have hd2 (k : Fin n) : 2 ≤ demand a b k := by unfold demand; split_ifs <;> omega
    have f (k : Fin n) : flipBit k ∅ = ({k} : W n) := by simp [flip_of_low (by simp : k ∉ (∅ : W n))]
    refine ⟨∅, by omega, ?_, ?_, ?_⟩
    · simpa only [f] using singleton_pos_two anti i ((hd2 i).trans (gv i))
    · simpa only [f] using singleton_pos_two anti j ((hd2 j).trans (gv j))
    · simpa only [f, flip_of_low (by simpa using ne.symm : i ∉ ({j} : W n))] using pos
  refine ⟨oneW, pW, R, @rs, rl, ?_, liftW R rD rl sq⟩
  intro i
  have card (d : DecidablePred (R i)) : (@Finset.filter _ (R i) d Finset.univ).card = demand a b i - 1 := by
    have e : @Finset.filter _ (R i) d Finset.univ = link v i := by ext j; simp [R]
    rw [e, rd]
  exact card _

end ExtremalSquaresSection

section GraphPartitionSection
open scoped BigOperators Classical

lemma reach_symm {R : Fin n → Fin n → Prop} (hsymm : ∀ ⦃i j⦄, R i j → R j i)
    {u v : Fin n} (h : Relation.ReflTransGen R u v) : Relation.ReflTransGen R v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact Relation.ReflTransGen.head (hsymm hxy) ih

lemma comp_even_deg_sum {R : Fin n → Fin n → Prop} (hsymm : ∀ ⦃i j⦄, R i j → R j i)
    (hloop : ∀ i, ¬ R i i) (C : Finset (Fin n)) (closed : ∀ u ∈ C, ∀ v, R u v → v ∈ C) :
    Even (∑ u ∈ C, (Finset.univ.filter (R u)).card) := by
  let E := (C ×ˢ C).filter (fun p : Fin n × Fin n => R p.1 p.2)
  have eq : ∑ u ∈ C, (Finset.univ.filter (R u)).card = E.card := by
    rw [Finset.card_eq_sum_ones]
    have fib := Finset.sum_fiberwise_of_maps_to (s := E) (t := C) (g := Prod.fst)
      (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1) (fun _ => 1)
    rw [← fib]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.card_filter]
    have hmap : E.filter (fun p => p.1 = u) = (Finset.univ.filter (R u)).image (fun v => (u, v)) := by
      ext p; simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨⟨_, _⟩, huv⟩, rfl⟩; exact ⟨p.2, huv, rfl⟩
      · rintro ⟨v, huv, rfl⟩; exact ⟨⟨⟨hu, closed u hu v huv⟩, huv⟩, rfl⟩
    rw [Finset.sum_const, smul_eq_mul, mul_one, hmap,
      Finset.card_image_of_injective _ (fun x y h => (Prod.ext_iff.mp h).2), Finset.card_filter]
  rw [eq]
  let E1 := E.filter (fun p => p.1 < p.2)
  let E2 := E.filter (fun p => p.2 < p.1)
  have dis : Disjoint E1 E2 := Finset.disjoint_left.mpr (fun p h1 h2 =>
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
  have un : E = E1 ∪ E2 := by
    ext p; simp only [E1, E2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      have ne : p.1 ≠ p.2 := fun h => hloop p.1 (by simpa [E, h] using (Finset.mem_filter.mp hp).2)
      rcases lt_or_gt_of_ne ne with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (h | h) <;> exact h.1
  have swapEq : E2 = E1.image Prod.swap := by
    ext p; simp only [E2, E1, E, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, hr⟩, hlt⟩
      exact ⟨p.2, p.1, ⟨⟨⟨h2, h1⟩, hsymm hr⟩, hlt⟩, rfl⟩
    · rintro ⟨x, y, ⟨⟨⟨h1, h2⟩, hr⟩, hlt⟩, rfl⟩
      exact ⟨⟨⟨h2, h1⟩, hsymm hr⟩, hlt⟩
  rw [un, Finset.card_union_of_disjoint dis, swapEq, Finset.card_image_of_injective _ Prod.swap_injective]
  exact ⟨E1.card, by ring⟩

lemma path_mem_reach_b {a b : Fin n} (hab : a ≠ b) {R : Fin n → Fin n → Prop}
    (hsymm : ∀ ⦃i j⦄, R i j → R j i) (hloop : ∀ i, ¬ R i i)
    (hdeg : ∀ i, (Finset.univ.filter (R i)).card = demand a b i - 1) :
    Relation.ReflTransGen R a b := by
  by_contra hnb
  let C : Finset (Fin n) := Finset.univ.filter (Relation.ReflTransGen R a)
  have closed : ∀ u ∈ C, ∀ v, R u v → v ∈ C := fun u hu v huv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.tail (Finset.mem_filter.mp hu).2 huv⟩
  have hev := comp_even_deg_sum hsymm hloop C closed
  have haC : a ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hbC : b ∉ C := fun h => hnb (Finset.mem_filter.mp h).2
  have s1 : (∑ u ∈ C, (Finset.univ.filter (R u)).card) =
      (Finset.univ.filter (R a)).card + ∑ u ∈ C.erase a, (Finset.univ.filter (R u)).card :=
    (Finset.add_sum_erase C (fun u => (Finset.univ.filter (R u)).card) haC).symm
  have s2 : (∑ u ∈ C.erase a, (Finset.univ.filter (R u)).card) = 2 * (C.erase a).card := by
    calc (∑ u ∈ C.erase a, (Finset.univ.filter (R u)).card)
        = ∑ _u ∈ C.erase a, 2 := by
            apply Finset.sum_congr rfl; intro u hu
            have ua : u ≠ a := (Finset.mem_erase.mp hu).1
            have ub : u ≠ b := fun e => hbC (e ▸ (Finset.mem_erase.mp hu).2)
            rw [hdeg u]; simp [demand, ua, ub]
      _ = 2 * (C.erase a).card := by simp [Nat.mul_comm]
  rw [s1, s2, hdeg a] at hev
  have da : demand a b a - 1 = 1 := by simp [demand]
  rw [da] at hev
  obtain ⟨k, hk⟩ := hev
  omega

lemma chain_no_internal_chord {R : Fin n → Fin n → Prop}
    (hsymm : ∀ ⦃i j⦄, R i j → R j i) (hloop : ∀ i, ¬ R i i)
    {l : List (Fin n)} (hnd : l.Nodup)
    (hc : ∀ (k : Nat) (hk : k + 1 < l.length), R l[k] l[k + 1]) (hlen : 2 ≤ l.length)
    (hdeg : ∀ (k : Nat) (hk : 0 < k) (hk' : k + 1 < l.length),
      (Finset.univ.filter (R l[k])).card ≤ 2)
    {v : Fin n} (hRv : R (l[l.length - 1]) v) (hv_prev : v ≠ l[l.length - 2])
    (hv_mem : v ∈ l) :
    v = l[0] ∧ 3 ≤ l.length ∧ 2 ≤ (Finset.univ.filter (R l[0])).card := by
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hv_mem
  have hm_ne_last : m ≠ l.length - 1 := fun e => hloop l[m] (by simpa [e] using hRv)
  have hm_ne_prev : m ≠ l.length - 2 := fun e => hv_prev (by simp [e])
  have hm0 : m = 0 := by
    by_contra hm_pos
    have h1 : 0 < m := Nat.pos_of_ne_zero hm_pos
    have h2 : m + 1 < l.length := by omega
    have hr1 : R l[m] l[m - 1] := hsymm (by simpa [Nat.sub_add_cancel h1] using hc (m - 1) (by omega))
    have hr2 : R l[m] l[m + 1] := hc m h2
    have hr3 : R l[m] l[l.length - 1] := hsymm hRv
    let T : Finset (Fin n) := {l[m - 1], l[m + 1], l[l.length - 1]}
    have hTsub : T ⊆ Finset.univ.filter (R l[m]) := by
      intro z hz; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
    have hn12 : l[m - 1] ≠ l[m + 1] := fun e => by have := (List.Nodup.getElem_inj_iff hnd).mp e; omega
    have hn13 : l[m - 1] ≠ l[l.length - 1] := fun e => by have := (List.Nodup.getElem_inj_iff hnd).mp e; omega
    have hn23 : l[m + 1] ≠ l[l.length - 1] := fun e => by have := (List.Nodup.getElem_inj_iff hnd).mp e; omega
    have hTc : T.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hn12, hn13]), Finset.card_pair hn23]
    have hle := (Finset.card_le_card hTsub).trans (hdeg m h1 h2)
    omega
  have hlen3 : 3 ≤ l.length := by omega
  have h01 : R l[0] l[1] := hc 0 (by omega)
  have h0last : R l[0] l[l.length - 1] := by simpa [hm0] using hsymm hRv
  have h1last : l[1] ≠ l[l.length - 1] := fun e => by have := (List.Nodup.getElem_inj_iff hnd).mp e; omega
  have hsub : ({l[1], l[l.length - 1]} : Finset (Fin n)) ⊆ Finset.univ.filter (R l[0]) := by
    intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01⟩
    · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0last⟩
  have hc2 : ({l[1], l[l.length - 1]} : Finset (Fin n)).card = 2 := Finset.card_pair h1last
  exact ⟨by simp [hm0], hlen3, hc2 ▸ Finset.card_le_card hsub⟩

lemma exists_max_chain (P : List (Fin n) → Prop) (hne : ∃ l, P l)
    (hnd : ∀ l, P l → l.Nodup) :
    ∃ l, P l ∧ ∀ l', P l' → l'.length ≤ l.length := by
  have hlen : ∀ l, P l → l.length ≤ n := fun l hl => by
    have h := List.toFinset_card_of_nodup (hnd l hl)
    have hle : l.toFinset.card ≤ n := (Finset.card_le_univ _).trans (by simp)
    omega
  have hex : ∃ m : Nat, ∃ l, P l ∧ l.length = n - m := by
    obtain ⟨l, hl⟩ := hne
    exact ⟨n - l.length, l, hl, by have := hlen l hl; omega⟩
  let m0 := Nat.find hex
  obtain ⟨l, hl, hlm⟩ := Nat.find_spec hex
  refine ⟨l, hl, fun l' hl' => ?_⟩
  have hlen' := hlen l' hl'
  have hm0 : m0 ≤ n - l'.length := Nat.find_min' hex ⟨l', hl', by omega⟩
  omega

lemma closed_eq_reach {R : Fin n → Fin n → Prop} (v₀ : Fin n) (S : Finset (Fin n))
    (hv0 : v₀ ∈ S) (hsub : ∀ x ∈ S, Relation.ReflTransGen R v₀ x)
    (hclosed : ∀ x ∈ S, ∀ y, R x y → y ∈ S) :
    S = Finset.univ.filter (Relation.ReflTransGen R v₀) := by
  ext y
  rw [Finset.mem_filter]
  constructor
  · intro hy; exact ⟨Finset.mem_univ _, hsub y hy⟩
  · intro hy
    obtain ⟨_, hr⟩ := hy
    induction hr with
    | refl => exact hv0
    | tail _ hxy ih => exact hclosed _ (ih (Finset.mem_univ _)) _ hxy

lemma list_extend_chain {R : Fin n → Fin n → Prop} {l : List (Fin n)} {v : Fin n}
    (hlen : 1 ≤ l.length) (hnd : l.Nodup) (hv : v ∉ l)
    (hc : ∀ (k : Nat) (hk : k + 1 < l.length), R l[k] l[k + 1])
    (hstep : R l[l.length - 1] v) :
    (l ++ [v]).Nodup ∧ ∀ (k : Nat) (hk : k + 1 < (l ++ [v]).length),
      R ((l ++ [v])[k]) ((l ++ [v])[k + 1]) := by
  refine ⟨List.nodup_append'.mpr ⟨hnd, by simp, fun x hx hx' => hv (List.mem_singleton.mp hx' ▸ hx)⟩, fun k hk => ?_⟩
  · simp only [List.length_append, List.length_singleton] at hk
    by_cases hk1 : k + 1 < l.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hk1]
      exact hc k hk1
    · have hk_eq : k = l.length - 1 := by omega
      subst hk_eq
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      simpa [Nat.sub_add_cancel hlen] using hstep

lemma neighbor_other {R : Fin n → Fin n → Prop} (u p : Fin n)
    (hp : R u p) (hdeg : (Finset.univ.filter (R u)).card = 2) :
    ∃ v, v ≠ p ∧ R u v := by
  obtain ⟨x, y, hxy, hset⟩ := Finset.card_eq_two.mp hdeg
  have hpx : p = x ∨ p = y := by
    have pm : p ∈ Finset.univ.filter (R u) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    rw [hset] at pm
    simpa [Finset.mem_insert, Finset.mem_singleton] using pm
  rcases hpx with rfl | rfl
  · refine ⟨y, hxy.symm, ?_⟩
    have hy : y ∈ Finset.univ.filter (R u) := by rw [hset]; simp
    exact (Finset.mem_filter.mp hy).2
  · refine ⟨x, hxy, ?_⟩
    have hx : x ∈ Finset.univ.filter (R u) := by rw [hset]; simp
    exact (Finset.mem_filter.mp hx).2

lemma path_of_component {a b : Fin n} (hab : a ≠ b) {R : Fin n → Fin n → Prop}
    (hsymm : ∀ ⦃i j⦄, R i j → R j i) (hloop : ∀ i, ¬ R i i)
    (hdeg : ∀ i, (Finset.univ.filter (R i)).card = demand a b i - 1) :
    let B := Finset.univ.filter (Relation.ReflTransGen R a)
    ∃ path : Fin B.card → Fin n,
      2 ≤ B.card ∧ Function.Injective path ∧ (∀ i, i ∈ B ↔ ∃ k, path k = i) ∧
      (∀ h0 : 0 < B.card, path ⟨0, h0⟩ = a) ∧
      (∀ hl : B.card - 1 < B.card, path ⟨B.card - 1, hl⟩ = b) ∧
      ∀ (i j : Fin n), i ∈ B →
        (R i j ↔ ∃ (k : Nat) (hk : k + 1 < B.card),
          (path ⟨k, by omega⟩ = i ∧ path ⟨k + 1, hk⟩ = j) ∨
          (path ⟨k, by omega⟩ = j ∧ path ⟨k + 1, hk⟩ = i)) := by
  intro B
  let P (l : List (Fin n)) : Prop :=
    1 ≤ l.length ∧ (∀ h0 : 0 < l.length, l[0] = a) ∧ l.Nodup ∧
      ∀ (k : Nat) (hk : k + 1 < l.length), R l[k] l[k + 1]
  have hne : ∃ l, P l := ⟨[a], by simp, fun _ => rfl, by simp, fun _ hk => by simp at hk⟩
  obtain ⟨l, hl, hmax⟩ := exists_max_chain P hne (fun _ h => h.2.2.1)
  obtain ⟨hlen, h0, hnd, hc⟩ := hl
  have hlast_b : l[l.length - 1] = b := by
    by_contra hnb
    by_cases h1 : l.length = 1
    · have ha_last : l[l.length - 1] = a := by simpa [h1] using h0 hlen
      have hda : (Finset.univ.filter (R a)).card = 1 := by rw [hdeg a]; simp [demand]
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hda
      have hRav : R a v := (Finset.mem_filter.mp (by rw [hv]; simp)).2
      have hva : v ∉ l := by
        intro hmem
        have : l = [a] := by
          obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h1
          have : x = a := h0 (by simp)
          subst this; rfl
        rw [this, List.mem_singleton] at hmem
        exact hloop a (hmem ▸ hRav)
      obtain ⟨hnd', hc'⟩ := list_extend_chain hlen hnd hva hc (ha_last ▸ hRav)
      have hP' : P (l ++ [v]) := ⟨by simp, fun _ => by rw [List.getElem_append_left (by omega)]; exact h0 hlen, hnd', hc'⟩
      have hle := hmax _ hP'
      simp at hle
    · have hlen2 : 2 ≤ l.length := by omega
      have hna : l[l.length - 1] ≠ a := fun e => by
        have hidx : l[l.length - 1] = l[0] := e.trans (h0 hlen).symm
        have := (List.Nodup.getElem_inj_iff hnd).mp hidx
        omega
      have hd_last : (Finset.univ.filter (R l[l.length - 1])).card = 2 := by
        rw [hdeg]; simp [demand, hna, hnb]
      have hprev : R l[l.length - 1] l[l.length - 2] := by
        convert hsymm (hc (l.length - 2) (by omega)) using 2; omega
      obtain ⟨v, hvp, hRv⟩ := neighbor_other _ _ hprev hd_last
      have hv_not : v ∉ l := by
        intro hmem
        have hda : ∀ (k : Nat) (_ : 0 < k) (hk2 : k + 1 < l.length),
            (Finset.univ.filter (R (l[k]'(by omega)))).card ≤ 2 := fun k _ hk2 => by
          rw [hdeg]; unfold demand; split_ifs <;> omega
        have ⟨_, _, hda2⟩ := chain_no_internal_chord hsymm hloop hnd hc hlen2 hda hRv hvp hmem
        rw [h0 hlen, hdeg a] at hda2
        simp [demand] at hda2
      obtain ⟨hnd', hc'⟩ := list_extend_chain hlen hnd hv_not hc hRv
      have hP' : P (l ++ [v]) := ⟨by simp, fun _ => by rw [List.getElem_append_left (by omega)]; exact h0 hlen, hnd', hc'⟩
      have hle := hmax _ hP'
      simp at hle
  have hlen2 : 2 ≤ l.length := by
    by_contra hlt
    have hl1 : l.length = 1 := by omega
    have e : a = b := (h0 hlen).symm.trans (by simpa [hl1] using hlast_b)
    exact hab e
  have hsub_idx (m : Nat) (hm : m < l.length) : Relation.ReflTransGen R a l[m] := by
    induction m with
    | zero => rw [h0 hlen]
    | succ m ih => exact Relation.ReflTransGen.tail (ih (by omega)) (hc m (by omega))
  have hsub : ∀ x ∈ l.toFinset, Relation.ReflTransGen R a x := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
    exact hsub_idx m hm
  have hclosed : ∀ x ∈ l.toFinset, ∀ y, R x y → y ∈ l.toFinset := by
    intro x hx y hxy
    rw [List.mem_toFinset] at hx ⊢
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases hm0 : m = 0
    · subst hm0
      have hda : (Finset.univ.filter (R l[0])).card = 1 := by rw [h0 hlen, hdeg a]; simp [demand]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hda
      have hyz : y = z := by
        have := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩; rw [hz] at this; exact Finset.mem_singleton.mp this
      have h1z : l[1] = z := by
        have := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc 0 hlen2⟩; rw [hz] at this; exact Finset.mem_singleton.mp this
      rw [hyz, ← h1z]; exact List.getElem_mem hlen2
    · by_cases hml : m = l.length - 1
      · subst hml
        have hdb : (Finset.univ.filter (R l[l.length - 1])).card = 1 := by rw [hlast_b, hdeg b]; simp [demand]
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdb
        have hyz : y = z := by
          have := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩; rw [hz] at this; exact Finset.mem_singleton.mp this
        have hpz : l[l.length - 2] = z := by
          have hp : R l[l.length - 1] l[l.length - 2] := by
            convert hsymm (hc (l.length - 2) (by omega)) using 2; omega
          have := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩; rw [hz] at this; exact Finset.mem_singleton.mp this
        rw [hyz, ← hpz]; exact List.getElem_mem (by omega)
      · have h1 : 0 < m := Nat.pos_of_ne_zero hm0
        have h2 : m + 1 < l.length := by omega
        have hna : l[m] ≠ a := fun e => hm0 ((List.Nodup.getElem_inj_iff hnd).mp (e.trans (h0 hlen).symm))
        have hnb : l[m] ≠ b := fun e => hml ((List.Nodup.getElem_inj_iff hnd).mp (e.trans hlast_b.symm))
        have hdm : (Finset.univ.filter (R l[m])).card = 2 := by rw [hdeg]; simp [demand, hna, hnb]
        have hr1 : R l[m] l[m - 1] := hsymm (by simpa [Nat.sub_add_cancel h1] using hc (m - 1) (by omega))
        have hr2 : R l[m] l[m + 1] := hc m h2
        have hne12 : l[m - 1] ≠ l[m + 1] := fun e => by have := (List.Nodup.getElem_inj_iff hnd).mp e; omega
        have hsub2 : ({l[m - 1], l[m + 1]} : Finset (Fin n)) ⊆ Finset.univ.filter (R l[m]) := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1⟩
          · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2⟩
        have heq2 := Finset.eq_of_subset_of_card_le hsub2 (by rw [hdm, Finset.card_pair hne12])
        have hym : y ∈ ({l[m - 1], l[m + 1]} : Finset (Fin n)) :=
          heq2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
        rcases Finset.mem_insert.mp hym with rfl | hy2
        · exact List.getElem_mem (by omega)
        · rw [Finset.mem_singleton.mp hy2]; exact List.getElem_mem h2
  have heqB : l.toFinset = B := closed_eq_reach a l.toFinset (List.mem_toFinset.mpr (by
    have : l[0] ∈ l := List.getElem_mem hlen; rwa [h0 hlen] at this)) hsub hclosed
  have hcard : B.card = l.length := by rw [← heqB, List.toFinset_card_of_nodup hnd]
  let path : Fin B.card → Fin n := fun k => l[k.val]'(hcard ▸ k.isLt)
  refine ⟨path, hcard ▸ hlen2, fun x y e => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp e), ?_, ?_, ?_, ?_⟩
  · intro i
    conv_lhs => rw [← heqB, List.mem_toFinset]
    rw [List.mem_iff_getElem]
    exact ⟨fun ⟨m, hm, e⟩ => ⟨⟨m, hcard.symm ▸ hm⟩, e⟩, fun ⟨k, e⟩ => ⟨k.val, hcard ▸ k.isLt, e⟩⟩
  · intro _; exact h0 hlen
  · intro _; simpa [path, hcard] using hlast_b
  · intro i j hi
    constructor
    · intro hij
      have hj : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.tail (Finset.mem_filter.mp hi).2 hij⟩
      rw [← heqB, List.mem_toFinset] at hi hj
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hi
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hj
      have hmt : m + 1 = t ∨ t + 1 = m := by
        by_contra hno
        push Not at hno
        have hne_mt : m ≠ t := fun e => hloop l[m] (by simpa [e] using hij)
        by_cases hm0 : m = 0
        · subst hm0
          have hda : (Finset.univ.filter (R l[0])).card = 1 := by rw [h0 hlen, hdeg a]; simp [demand]
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hda
          have htz : l[t] = z := by have := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩; rw [hz] at this; exact Finset.mem_singleton.mp this
          have h1z : l[1] = z := by have := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc 0 hlen2⟩; rw [hz] at this; exact Finset.mem_singleton.mp this
          have := (List.Nodup.getElem_inj_iff hnd).mp (htz.trans h1z.symm)
          omega
        · by_cases hml : m = l.length - 1
          · subst hml
            have hdb : (Finset.univ.filter (R l[l.length - 1])).card = 1 := by rw [hlast_b, hdeg b]; simp [demand]
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdb
            have htz : l[t] = z := by have := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩; rw [hz] at this; exact Finset.mem_singleton.mp this
            have hpz : l[l.length - 2] = z := by
              have hp : R l[l.length - 1] l[l.length - 2] := by
                convert hsymm (hc (l.length - 2) (by omega)) using 2; congr 1; omega
              have := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩; rw [hz] at this; exact Finset.mem_singleton.mp this
            have := (List.Nodup.getElem_inj_iff hnd).mp (htz.trans hpz.symm)
            omega
          · have h1 : 0 < m := Nat.pos_of_ne_zero hm0
            have h2 : m + 1 < l.length := by omega
            have hna : l[m] ≠ a := fun e => hm0 ((List.Nodup.getElem_inj_iff hnd).mp (e.trans (h0 hlen).symm))
            have hnb : l[m] ≠ b := fun e => hml ((List.Nodup.getElem_inj_iff hnd).mp (e.trans hlast_b.symm))
            have hdm : (Finset.univ.filter (R l[m])).card = 2 := by rw [hdeg]; simp [demand, hna, hnb]
            have hr1 : R l[m] l[m - 1] := hsymm (by simpa [Nat.sub_add_cancel h1] using hc (m - 1) (by omega))
            have hr2 : R l[m] l[m + 1] := hc m h2
            have hne12 : l[m - 1] ≠ l[m + 1] := fun e => by have := (List.Nodup.getElem_inj_iff hnd).mp e; omega
            have hsub2 : ({l[m - 1], l[m + 1]} : Finset (Fin n)) ⊆ Finset.univ.filter (R l[m]) := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1⟩
              · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2⟩
            have heq2 := Finset.eq_of_subset_of_card_le hsub2 (by rw [hdm, Finset.card_pair hne12])
            have htm : l[t] ∈ ({l[m - 1], l[m + 1]} : Finset (Fin n)) :=
              heq2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
            rcases Finset.mem_insert.mp htm with hte | hte
            · have := (List.Nodup.getElem_inj_iff hnd).mp hte; omega
            · have := (List.Nodup.getElem_inj_iff hnd).mp (Finset.mem_singleton.mp hte); omega
      rcases hmt with rfl | rfl
      · exact ⟨m, hcard ▸ ht, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨t, hcard ▸ hm, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hc k (hcard ▸ hk)
      · exact hsymm (hc k (hcard ▸ hk))

lemma deg2_neighbors {R : Fin n → Fin n → Prop} {u x y : Fin n}
    (hx : R u x) (hy : R u y) (hxy : x ≠ y)
    (hdeg : (Finset.univ.filter (R u)).card = 2) :
    Finset.univ.filter (R u) = {x, y} := by
  have hsub : ({x, y} : Finset (Fin n)) ⊆ Finset.univ.filter (R u) := by
    intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hdeg, Finset.card_pair hxy])).symm

lemma cycle_of_component {R : Fin n → Fin n → Prop}
    (hsymm : ∀ ⦃i j⦄, R i j → R j i) (hloop : ∀ i, ¬ R i i)
    (v₀ : Fin n) (hdeg2 : ∀ u, Relation.ReflTransGen R v₀ u → (Finset.univ.filter (R u)).card = 2) :
    let C := Finset.univ.filter (Relation.ReflTransGen R v₀)
    ∃ ring : Fin C.card → Fin n,
      3 ≤ C.card ∧ Function.Injective ring ∧ (∀ i, i ∈ C ↔ ∃ k, ring k = i) ∧
      ∀ (i j : Fin n), i ∈ C →
        (R i j ↔ ∃ (h l : Fin C.card), l.val = (h.val + 1) % C.card ∧
          ((ring h = i ∧ ring l = j) ∨ (ring h = j ∧ ring l = i))) := by
  intro C
  let P (l : List (Fin n)) : Prop :=
    1 ≤ l.length ∧ (∀ h0 : 0 < l.length, l[0] = v₀) ∧ l.Nodup ∧
      ∀ (k : Nat) (hk : k + 1 < l.length), R l[k] l[k + 1]
  have hne : ∃ l, P l := ⟨[v₀], by simp, fun _ => rfl, by simp, fun _ hk => by simp at hk⟩
  obtain ⟨l, hl, hmax⟩ := exists_max_chain P hne (fun _ h => h.2.2.1)
  obtain ⟨hlen, h0, hnd, hc⟩ := hl
  have hreach_idx (m : Nat) (hm : m < l.length) : Relation.ReflTransGen R v₀ l[m] := by
    induction m with
    | zero => rw [h0 hlen]
    | succ m ih => exact Relation.ReflTransGen.tail (ih (by omega)) (hc m (by omega))
  have hreach (x : Fin n) (hx : x ∈ l) : Relation.ReflTransGen R v₀ x := by
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
    exact hreach_idx m hm
  have hlen2 : 2 ≤ l.length := by
    by_contra hlt
    have hl1 : l.length = 1 := by omega
    have hdv : (Finset.univ.filter (R v₀)).card = 2 := hdeg2 v₀ Relation.ReflTransGen.refl
    obtain ⟨v₁, v₂, _, hv12⟩ := Finset.card_eq_two.mp hdv
    have hRv1 : R v₀ v₁ := (Finset.mem_filter.mp (by rw [hv12]; simp)).2
    have hne1 : v₁ ≠ v₀ := fun e => hloop v₀ (e ▸ hRv1)
    have hl_eq : l = [v₀] := by
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hl1
      have : x = v₀ := h0 (by simp); subst this; rfl
    have hv1_not : v₁ ∉ l := by simpa [hl_eq] using hne1
    obtain ⟨hnd', hc'⟩ := list_extend_chain hlen hnd hv1_not hc (by simpa [hl_eq] using hRv1)
    have hle := hmax (l ++ [v₁]) ⟨by simp, fun _ => by rw [List.getElem_append_left (by omega)]; exact h0 hlen, hnd', hc'⟩
    simp at hle
  have hlast_reach : Relation.ReflTransGen R v₀ l[l.length - 1] := hreach _ (List.getElem_mem (by omega))
  have hprev : R l[l.length - 1] l[l.length - 2] := by
    convert hsymm (hc (l.length - 2) (by omega)) using 2; congr 1; omega
  obtain ⟨v, hvp, hRv⟩ := neighbor_other _ _ hprev (hdeg2 _ hlast_reach)
  have hv_mem : v ∈ l := by
    by_contra hv_not
    obtain ⟨hnd', hc'⟩ := list_extend_chain hlen hnd hv_not hc hRv
    have hle := hmax (l ++ [v]) ⟨by simp, fun _ => by rw [List.getElem_append_left (by omega)]; exact h0 hlen, hnd', hc'⟩
    simp at hle
  have hda : ∀ (k : Nat) (_ : 0 < k) (hk2 : k + 1 < l.length), (Finset.univ.filter (R (l[k]'(by omega)))).card ≤ 2 := by
    intro k _ hk2; exact (hdeg2 _ (hreach_idx k (by omega))).le
  obtain ⟨hv0, hlen3, _⟩ := chain_no_internal_chord hsymm hloop hnd hc hlen2 hda hRv hvp hv_mem
  have hwrap : R l[l.length - 1] l[0] := by rw [← hv0]; exact hRv
  have hclosed : ∀ x ∈ l.toFinset, ∀ y, R x y → y ∈ l.toFinset := by
    intro x hx y hxy
    rw [List.mem_toFinset] at hx ⊢
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
    let pm := (m + l.length - 1) % l.length
    let nm := (m + 1) % l.length
    have hpm_lt : pm < l.length := Nat.mod_lt _ (by omega)
    have hnm_lt : nm < l.length := Nat.mod_lt _ (by omega)
    have hpm_adj : R l[m] l[pm] := by
      by_cases hm0 : m = 0
      · subst hm0; have : pm = l.length - 1 := by simp [pm, Nat.mod_eq_of_lt (by omega : l.length - 1 < l.length)]
        simpa [this] using hsymm hwrap
      · have : pm = m - 1 := by dsimp [pm]; rw [show m + l.length - 1 = (m - 1) + l.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simpa [this, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)] using hsymm (hc (m - 1) (by omega))
    have hnm_adj : R l[m] l[nm] := by
      by_cases hml : m + 1 = l.length
      · have : nm = 0 := by simp [nm, hml]
        simpa [this, show m = l.length - 1 by omega] using hwrap
      · have : nm = m + 1 := Nat.mod_eq_of_lt (by omega)
        simpa [this] using hc m (by omega)
    have hpm_ne : l[pm] ≠ l[nm] := fun e => by
      have := (List.Nodup.getElem_inj_iff hnd).mp e
      by_cases hm0 : m = 0
      · subst hm0
        have hp : pm = l.length - 1 := by simp [pm, Nat.mod_eq_of_lt (by omega : l.length - 1 < l.length)]
        have hn : nm = 1 := by simp [nm, Nat.mod_eq_of_lt (by omega : 1 < l.length)]
        omega
      · by_cases hml : m + 1 = l.length
        · have hp : pm = m - 1 := by dsimp [pm]; rw [show m + l.length - 1 = (m - 1) + l.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hn : nm = 0 := by simp [nm, hml]
          omega
        · have hp : pm = m - 1 := by dsimp [pm]; rw [show m + l.length - 1 = (m - 1) + l.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hn : nm = m + 1 := Nat.mod_eq_of_lt (by omega)
          omega
    have hset := deg2_neighbors hpm_adj hnm_adj hpm_ne (hdeg2 _ (hreach _ (List.getElem_mem hm)))
    have hym : y ∈ ({l[pm], l[nm]} : Finset (Fin n)) := hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
    rcases Finset.mem_insert.mp hym with rfl | hy2
    · exact List.getElem_mem hpm_lt
    · rw [Finset.mem_singleton.mp hy2]; exact List.getElem_mem hnm_lt
  have heqC : l.toFinset = C := closed_eq_reach v₀ l.toFinset (List.mem_toFinset.mpr (by
    have : l[0] ∈ l := List.getElem_mem hlen; rwa [h0 hlen] at this)) (fun x hx => hreach x (List.mem_toFinset.mp hx)) hclosed
  have hcard : C.card = l.length := by rw [← heqC, List.toFinset_card_of_nodup hnd]
  let ring : Fin C.card → Fin n := fun k => l[k.val]'(hcard ▸ k.isLt)
  refine ⟨ring, hcard ▸ hlen3, fun x y e => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp e), ?_, ?_⟩
  · intro i
    conv_lhs => rw [← heqC, List.mem_toFinset]
    rw [List.mem_iff_getElem]
    exact ⟨fun ⟨m, hm, e⟩ => ⟨⟨m, hcard.symm ▸ hm⟩, e⟩, fun ⟨k, e⟩ => ⟨k.val, hcard ▸ k.isLt, e⟩⟩
  · intro i j hi
    have hstep (k : Fin C.card) : R (ring k) (ring ⟨(k.val + 1) % C.card, Nat.mod_lt _ k.pos⟩) := by
      by_cases hk : k.val + 1 = C.card
      · have hm : (k.val + 1) % C.card = 0 := by simp [hk]
        change R l[k.val] l[(k.val + 1) % C.card]
        simp only [hm]
        convert hwrap using 2 <;> omega
      · have hm : (k.val + 1) % C.card = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        change R l[k.val] l[(k.val + 1) % C.card]
        simpa [hm] using hc k.val (by omega)
    constructor
    · intro hij
      have hj : j ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.tail (Finset.mem_filter.mp hi).2 hij⟩
      rw [← heqC, List.mem_toFinset] at hi hj
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hi
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hj
      let pm : Fin C.card := ⟨(m + C.card - 1) % C.card, Nat.mod_lt _ (by omega)⟩
      let nm : Fin C.card := ⟨(m + 1) % C.card, Nat.mod_lt _ (by omega)⟩
      have hpm_cyc : (pm.val + 1) % C.card = m := by
        dsimp [pm]
        by_cases hm0 : m = 0
        · subst hm0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : C.card - 1 < C.card), Nat.sub_add_cancel (by omega), Nat.mod_self]
        · rw [show m + C.card - 1 = (m - 1) + C.card by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : m - 1 < C.card),
            Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0), Nat.mod_eq_of_lt (by omega)]
      have hpm_adj : R l[m] (ring pm) := by simpa [hpm_cyc] using hsymm (hstep pm)
      have hnm_adj : R l[m] (ring nm) := hstep ⟨m, hcard ▸ hm⟩
      have hpm_ne : ring pm ≠ ring nm := fun e => by
        have := congrArg Fin.val (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp e))
        dsimp [pm, nm] at this
        by_cases hm0 : m = 0
        · subst hm0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : C.card - 1 < C.card), Nat.mod_eq_of_lt (by omega : 1 < C.card)] at this; omega
        · by_cases hml : m + 1 = C.card
          · rw [show m + C.card - 1 = (m - 1) + C.card by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m - 1 < C.card), hml, Nat.mod_self] at this; omega
          · rw [show m + C.card - 1 = (m - 1) + C.card by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m - 1 < C.card), Nat.mod_eq_of_lt (by omega)] at this; omega
      have hset := deg2_neighbors hpm_adj hnm_adj hpm_ne (hdeg2 _ (hreach _ (List.getElem_mem hm)))
      have htm : l[t] ∈ ({ring pm, ring nm} : Finset (Fin n)) := hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      rcases Finset.mem_insert.mp htm with hte | hte
      · exact ⟨pm, ⟨m, hcard ▸ hm⟩, hpm_cyc.symm, Or.inr ⟨hte.symm, rfl⟩⟩
      · exact ⟨⟨m, hcard ▸ hm⟩, nm, rfl, Or.inl ⟨rfl, (Finset.mem_singleton.mp hte).symm⟩⟩
    · rintro ⟨h, l', hl', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have : l' = ⟨(h.val + 1) % C.card, Nat.mod_lt _ h.pos⟩ := Fin.ext hl'
        rw [this]; exact hstep h
      · have : l' = ⟨(h.val + 1) % C.card, Nat.mod_lt _ h.pos⟩ := Fin.ext hl'
        rw [this]; exact hsymm (hstep h)

lemma graph_partition_ab {a b : Fin n} (hab : a ≠ b) {R : Fin n → Fin n → Prop}
    (hsymm : ∀ ⦃i j⦄, R i j → R j i) (hloop : ∀ i, ¬ R i i)
    (hdeg : ∀ i, (Finset.univ.filter (R i)).card = demand a b i - 1) :
    let B := Finset.univ.filter (Relation.ReflTransGen R a)
    let P := (Finset.univ \ B).image (fun v => Finset.univ.filter (Relation.ReflTransGen R v))
    a ∈ B ∧ b ∈ B ∧
    (∀ C ∈ P, 3 ≤ C.card ∧ Disjoint C B) ∧
    (∀ C ∈ P, ∀ T ∈ P, C ≠ T → Disjoint C T) ∧
    (∀ i : Fin n, i ∉ B → ∃ C ∈ P, i ∈ C) ∧
    (∃ path : Fin B.card → Fin n, 2 ≤ B.card ∧ Function.Injective path ∧
      (∀ i, i ∈ B ↔ ∃ k, path k = i) ∧
      (∀ h0 : 0 < B.card, path ⟨0, h0⟩ = a) ∧
      (∀ hl : B.card - 1 < B.card, path ⟨B.card - 1, hl⟩ = b) ∧
      ∀ i j, i ∈ B → (R i j ↔ ∃ (k : Nat) (hk : k + 1 < B.card),
        (path ⟨k, by omega⟩ = i ∧ path ⟨k + 1, hk⟩ = j) ∨
        (path ⟨k, by omega⟩ = j ∧ path ⟨k + 1, hk⟩ = i))) ∧
    ∀ C ∈ P, ∃ ring : Fin C.card → Fin n, 3 ≤ C.card ∧ Function.Injective ring ∧
      (∀ i, i ∈ C ↔ ∃ k, ring k = i) ∧
      ∀ i j, i ∈ C → (R i j ↔ ∃ (h l : Fin C.card), l.val = (h.val + 1) % C.card ∧
        ((ring h = i ∧ ring l = j) ∨ (ring h = j ∧ ring l = i))) := by
  intro B P
  have hbB : b ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, path_mem_reach_b hab hsymm hloop hdeg⟩
  have haB : a ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have disjComp (u v : Fin n) (hne : Finset.univ.filter (Relation.ReflTransGen R u) ≠
      Finset.univ.filter (Relation.ReflTransGen R v)) :
      Disjoint (Finset.univ.filter (Relation.ReflTransGen R u))
               (Finset.univ.filter (Relation.ReflTransGen R v)) := by
    apply Finset.disjoint_left.mpr; intro x hxu hxv; apply hne; ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxu hxv ⊢
    exact ⟨fun h => hxv.trans ((reach_symm hsymm hxu).trans h), fun h => hxu.trans ((reach_symm hsymm hxv).trans h)⟩
  have hdegC (v : Fin n) (hv : v ∉ B) (u : Fin n) (hu : Relation.ReflTransGen R v u) :
      (Finset.univ.filter (R u)).card = 2 := by
    have huB : u ∉ B := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp h).2.trans (reach_symm hsymm hu)⟩)
    have ua : u ≠ a := fun e => huB (e ▸ haB)
    have ub : u ≠ b := fun e => huB (e ▸ hbB)
    rw [hdeg u]; simp [demand, ua, ub]
  refine ⟨haB, hbB, ?_, ?_, ?_, path_of_component hab hsymm hloop hdeg, ?_⟩
  · intro C hC; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hC
    have hvB : v ∉ B := (Finset.mem_sdiff.mp hv).2
    obtain ⟨_, h3, _⟩ := cycle_of_component hsymm hloop v (hdegC v hvB)
    refine ⟨h3, disjComp _ _ (fun e => hvB ?_)⟩
    change v ∈ Finset.univ.filter (Relation.ReflTransGen R a)
    rw [← e]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  · intro C hC T hT hCT
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hC; obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hT
    exact disjComp v w hCT
  · intro i hi
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
  · intro C hC; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hC
    exact cycle_of_component hsymm hloop v (hdegC v (Finset.mem_sdiff.mp hv).2)

end GraphPartitionSection

section PathPiecesSection
open scoped BigOperators Classical

def ind (A : Finset (W n)) (x : W n) : Nat := if x ∈ A then 1 else 0

def PathOrder (a b : Fin n) (B : W n) (p : Fin B.card → Fin n) : Prop :=
  Function.Injective p ∧ (∀ k, p k ∈ B) ∧
    (∀ h0 : 0 < B.card, p ⟨0, h0⟩ = a) ∧
    (∀ hl : B.card - 1 < B.card, p ⟨B.card - 1, hl⟩ = b)

lemma pathOrder_card {a b : Fin n} (hab : a ≠ b) (B : W n) (ha : a ∈ B) (hb : b ∈ B) :
    (Finset.univ.filter (PathOrder a b B)).card = Nat.factorial (B.card - 2) := by
  have h2 : 2 ≤ B.card := by
    have hs : ({a, b} : Finset (Fin n)) ⊆ B := Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
    simpa [Finset.card_pair hab] using Finset.card_le_card hs
  let M : Finset (Fin n) := (B.erase a).erase b
  have hM : M.card = B.card - 2 := by
    have h1 : b ∈ B.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem ha]
    omega
  let E := { p : Fin B.card → Fin n // PathOrder a b B p }
  have hEc : (Finset.univ.filter (PathOrder a b B)).card = Fintype.card E :=
    (Fintype.card_subtype (PathOrder a b B)).symm
  let F := Fin (B.card - 2) ≃ { x : Fin n // x ∈ M }
  have eqEF : E ≃ F :=
    { toFun := fun ⟨p, hp⟩ =>
        let g : Fin (B.card - 2) → { x : Fin n // x ∈ M } := fun k =>
          ⟨p ⟨k.val + 1, by omega⟩, by
            have hk0 : (⟨k.val + 1, by omega⟩ : Fin B.card) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
            have hkl : (⟨k.val + 1, by omega⟩ : Fin B.card) ≠ ⟨B.card - 1, by omega⟩ := by
              simp [Fin.ext_iff]; omega
            exact Finset.mem_erase.mpr ⟨fun e => hkl (hp.1 (e.trans (hp.2.2.2 _).symm)),
              Finset.mem_erase.mpr ⟨fun e => hk0 (hp.1 (e.trans (hp.2.2.1 _).symm)), hp.2.1 _⟩⟩⟩
        have hg_inj : Function.Injective g := fun x y e => by
          have := hp.1 (congrArg Subtype.val e)
          exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
        Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
          ⟨hg_inj, by simp [hM]⟩)
      invFun := fun f =>
        let p : Fin B.card → Fin n := fun k =>
          if hk0 : k.val = 0 then a
          else if hkl : k.val = B.card - 1 then b
          else (f ⟨k.val - 1, by omega⟩).1
        have hp_mem : ∀ k, p k ∈ B := fun k => by
          dsimp [p]; split_ifs
          · exact ha
          · exact hb
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (f _).2)
        have hp_inj : Function.Injective p := fun x y e => by
          dsimp [p] at e
          by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
          · exact Fin.ext (by omega)
          · rw [dif_pos hx0, dif_neg hy0] at e
            by_cases hyl : y.val = B.card - 1
            · rw [dif_pos hyl] at e; exact (hab e).elim
            · rw [dif_neg hyl] at e
              have hm := (f ⟨y.val - 1, by omega⟩).2
              rw [← e] at hm; exact ((Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 rfl).elim
          · rw [dif_neg hx0, dif_pos hy0] at e
            by_cases hxl : x.val = B.card - 1
            · rw [dif_pos hxl] at e; exact (hab e.symm).elim
            · rw [dif_neg hxl] at e
              have hm := (f ⟨x.val - 1, by omega⟩).2
              rw [e] at hm; exact ((Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 rfl).elim
          · rw [dif_neg hx0, dif_neg hy0] at e
            by_cases hxl : x.val = B.card - 1 <;> by_cases hyl : y.val = B.card - 1
            · exact Fin.ext (by omega)
            · rw [dif_pos hxl, dif_neg hyl] at e
              have hm := (f ⟨y.val - 1, by omega⟩).2
              rw [← e] at hm; exact ((Finset.mem_erase.mp hm).1 rfl).elim
            · rw [dif_neg hxl, dif_pos hyl] at e
              have hm := (f ⟨x.val - 1, by omega⟩).2
              rw [e] at hm; exact ((Finset.mem_erase.mp hm).1 rfl).elim
            · rw [dif_neg hxl, dif_neg hyl] at e
              have := f.injective (Subtype.ext e)
              exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
        ⟨p, hp_inj, hp_mem, fun h0 => by simp [p], fun hl => by simp [p, show B.card - 1 ≠ 0 by omega]⟩
      left_inv := fun ⟨p, hp⟩ => by
        rcases hp with ⟨hp1, hp2, hp3, hp4⟩
        apply Subtype.ext; funext k; dsimp
        by_cases hk0 : k.val = 0
        · rw [dif_pos hk0]
          have : k = ⟨0, by omega⟩ := Fin.ext hk0
          rw [this, hp3]
        · by_cases hkl : k.val = B.card - 1
          · rw [dif_neg hk0, dif_pos hkl]
            have : k = ⟨B.card - 1, by omega⟩ := Fin.ext hkl
            rw [this, hp4]
          · rw [dite_eq_right hk0, dite_eq_right hkl]; erw [Equiv.ofBijective_apply]
            exact congrArg p (Fin.ext (by dsimp; omega))
      right_inv := fun f => by
        apply Equiv.ext; intro k; apply Subtype.ext
        erw [Equiv.ofBijective_apply]; dsimp only
        have h1 : k.val + 1 ≠ 0 := by omega
        have h2 : k.val + 1 ≠ B.card - 1 := by omega
        rw [dite_eq_right h1, dite_eq_right h2]
        exact congrArg (fun j => (f j).1) (Fin.ext (by dsimp)) }
  rw [hEc, Fintype.card_congr eqEF]
  let eM : { x : Fin n // x ∈ M } ≃ Fin (B.card - 2) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hM])
  have eqFP : F ≃ Equiv.Perm (Fin (B.card - 2)) :=
    { toFun := fun f => f.trans eM
      invFun := fun g => g.trans eM.symm
      left_inv := fun f => by ext x; simp
      right_inv := fun g => by ext x; simp }
  rw [Fintype.card_congr eqFP, Fintype.card_perm, Fintype.card_fin]

noncomputable def toW {r : Nat} (p : Fin r → Fin n) (v : Fin r → Bool) : W n :=
  (Finset.univ.filter (fun k : Fin r => v k = true)).image p

lemma mem_toW {r : Nat} {p : Fin r → Fin n} (hp : Function.Injective p)
    (v : Fin r → Bool) (k : Fin r) : p k ∈ toW p v ↔ v k = true := by
  simp only [toW, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k', hk', e⟩ => (hp e) ▸ hk', fun hk => ⟨k, hk, rfl⟩⟩

lemma toW_subset {r : Nat} (p : Fin r → Fin n) (B : W n) (hp : ∀ k, p k ∈ B)
    (v : Fin r → Bool) : toW p v ⊆ B := by
  intro i hi; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi; exact hp k

lemma toW_injective {r : Nat} {p : Fin r → Fin n} (hp : Function.Injective p) :
    Function.Injective (toW p) := by
  intro u v e; funext k
  have hk := congrArg (fun z : W n => p k ∈ z) e
  simp only [mem_toW hp] at hk
  exact Bool.eq_iff_iff.mpr (by simp [hk])

lemma flipBit_toW {r : Nat} {p : Fin r → Fin n} (hp : Function.Injective p)
    (v : Fin r → Bool) (k : Fin r) :
    flipBit (p k) (toW p v) = toW p (fun j => if j = k then !(v j) else v j) := by
  ext i
  by_cases hi : ∃ j, p j = i
  · obtain ⟨j, rfl⟩ := hi
    by_cases hjk : j = k
    · subst j; simp [flip_mem, mem_toW hp]
    · have hne : p j ≠ p k := fun e => hjk (hp e)
      simp [flip_mem, mem_toW hp, hjk, hne]
  · push Not at hi
    have h1 : i ∉ toW p v := fun h => by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h; exact hi j hj
    have h2 : i ∉ toW p (fun j => if j = k then !(v j) else v j) := fun h => by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h; exact hi j hj
    have hne : i ≠ p k := fun e => hi k e.symm
    simp [flip_mem, hne, h1, h2]

def vS0 {r : Nat} (bg : Fin (r - 2) → Bool) (b0 b1 : Bool) (j : Fin r) : Bool :=
  if _ : j.val = 0 then b0
  else if _ : j.val = 1 then b1
  else bg ⟨j.val - 2, by have := j.isLt; omega⟩

def vSk {r : Nat} (bg α : Fin (r - 2) → Bool) (k : Fin (r - 2)) (bk : Bool) (j : Fin r) : Bool :=
  if _ : j.val ≤ k.val then α ⟨j.val, by have := k.isLt; omega⟩
  else if _ : j.val = k.val + 1 then bk
  else if _ : j.val = k.val + 2 then !(bg k)
  else bg ⟨j.val - 2, by have := j.isLt; omega⟩

noncomputable def pathPiece {r : Nat} (p : Fin r → Fin n)
    (bg α : Fin (r - 2) → Bool) : Finset (W n) :=
  (Finset.univ.image (fun q : Bool × Bool => toW p (vS0 bg q.1 q.2))) ∪
  (Finset.univ.image (fun q : Fin (r - 2) × Bool => toW p (vSk bg α q.1 q.2)))

lemma vS0_ne_vSk {r : Nat} (bg α : Fin (r - 2) → Bool) (b0 b1 : Bool)
    (k : Fin (r - 2)) (bk : Bool) : vS0 bg b0 b1 ≠ vSk bg α k bk := by
  intro e
  have h := congrFun e ⟨k.val + 2, by omega⟩
  have h1 : k.val + 2 ≠ 0 := by omega
  have h2 : k.val + 2 ≠ 1 := by omega
  have h3 : ¬ (k.val + 2 ≤ k.val) := by omega
  have h4 : k.val + 2 ≠ k.val + 1 := by omega
  simp [vS0, vSk, h1, h2, h3, h4] at h

lemma vSk_inj {r : Nat} (bg α : Fin (r - 2) → Bool) :
    Function.Injective (fun q : Fin (r - 2) × Bool => vSk bg α q.1 q.2) := by
  rintro ⟨k1, b1⟩ ⟨k2, b2⟩ e
  have hk : k1 = k2 := by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h := congrFun e ⟨k2.val + 2, by omega⟩
      have h1 : ¬ k2.val + 2 ≤ k1.val := by omega
      have h2 : k2.val + 2 ≠ k1.val + 1 := by omega
      have h3 : k2.val ≠ k1.val := Fin.val_ne_of_ne (Ne.symm hne)
      have h4 : ¬ k2.val + 2 ≤ k2.val := by omega
      have h5 : k2.val + 2 ≠ k2.val + 1 := by omega
      simp [vSk, h1, h2, h3, h4, h5] at h
    · have h := congrFun e ⟨k1.val + 2, by omega⟩
      have h1 : ¬ k1.val + 2 ≤ k1.val := by omega
      have h2 : k1.val + 2 ≠ k1.val + 1 := by omega
      have h3 : ¬ k1.val + 2 ≤ k2.val := by omega
      have h4 : k1.val + 2 ≠ k2.val + 1 := by omega
      have h5 : k1.val ≠ k2.val := Fin.val_ne_of_ne hne
      simp [vSk, h1, h2, h3, h4, h5] at h
  subst hk
  have hb := congrFun e ⟨k1.val + 1, by omega⟩
  have h1 : ¬ k1.val + 1 ≤ k1.val := by omega
  simp [vSk, h1] at hb
  exact Prod.ext rfl hb

lemma pathPiece_card {r : Nat} (hr : 2 ≤ r) {p : Fin r → Fin n} (hp : Function.Injective p)
    (bg α : Fin (r - 2) → Bool) : (pathPiece p bg α).card = 2 * r := by
  have dis : Disjoint
      (Finset.univ.image (fun q : Bool × Bool => toW p (vS0 bg q.1 q.2)))
      (Finset.univ.image (fun q : Fin (r - 2) × Bool => toW p (vSk bg α q.1 q.2))) := by
    apply Finset.disjoint_left.mpr; intro x hx1 hx2
    obtain ⟨q1, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨q2, _, e⟩ := Finset.mem_image.mp hx2
    exact vS0_ne_vSk bg α q1.1 q1.2 q2.1 q2.2 (toW_injective hp e.symm)
  have inj0 : Function.Injective (fun q : Bool × Bool => toW p (vS0 bg q.1 q.2)) := by
    rintro ⟨a0, a1⟩ ⟨b0, b1⟩ e
    have e' := toW_injective hp e
    have h0 := congrFun e' ⟨0, by omega⟩
    have h1 := congrFun e' ⟨1, by omega⟩
    simp [vS0] at h0 h1
    exact Prod.ext h0 h1
  have inj1 : Function.Injective (fun q : Fin (r - 2) × Bool => toW p (vSk bg α q.1 q.2)) :=
    (toW_injective hp).comp (vSk_inj bg α)
  rw [pathPiece, Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ inj0,
    Finset.card_image_of_injective _ inj1, Finset.card_univ, Finset.card_univ,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  omega

def wSq {r : Nat} (bg α : Fin (r - 2) → Bool) (m : Nat) (b0 b1 : Bool) (j : Fin r) : Bool :=
  if _ : j.val < min m (r - 2) then α ⟨j.val, by omega⟩
  else if _ : j.val = m then b0
  else if _ : j.val = m + 1 then b1
  else if _ : 2 ≤ j.val then bg ⟨j.val - 2, by have := j.isLt; omega⟩
  else false

lemma wSq_at0 {r : Nat} (bg α : Fin (r - 2) → Bool) (m : Nat) (hm : m + 1 < r) (b0 b1 : Bool) :
    wSq bg α m b0 b1 ⟨m, by omega⟩ = b0 := by
  have hmin : min m (r - 2) = m := Nat.min_eq_left (by omega)
  simp [wSq, hmin]

lemma wSq_at1 {r : Nat} (bg α : Fin (r - 2) → Bool) (m : Nat) (hm : m + 1 < r) (b0 b1 : Bool) :
    wSq bg α m b0 b1 ⟨m + 1, hm⟩ = b1 := by
  have hmin : min m (r - 2) = m := Nat.min_eq_left (by omega)
  have h1 : ¬ m + 1 < m := by omega
  have h2 : m + 1 ≠ m := by omega
  simp [wSq, hmin, h1, h2]

lemma wSq_mem {r : Nat} (p : Fin r → Fin n) (bg α : Fin (r - 2) → Bool)
    (m : Nat) (hm : m + 1 < r) (b0 b1 : Bool) :
    toW p (wSq bg α m b0 b1) ∈ pathPiece p bg α := by
  induction m generalizing b0 b1 with
  | zero =>
    have eq : wSq bg α 0 b0 b1 = vS0 bg b0 b1 := by
      funext j; dsimp [wSq, vS0]
      split_ifs <;> first | rfl | omega
    rw [eq]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (b0, b1)))
  | succ m ih =>
    let k : Fin (r - 2) := ⟨m, by omega⟩
    have hmin_lt : ∀ a, a < min (m + 1) (r - 2) ↔ a < m + 1 := fun a => by omega
    by_cases hb1 : b1 = !(bg k)
    · have eq : wSq bg α (m + 1) b0 b1 = vSk bg α k b0 := by
        funext j; dsimp [wSq, vSk, k]
        split_ifs with h1 h2 h3 h4 h5 h6
        all_goals first
          | exact absurd h1 (by omega)
          | omega
          | rfl
          | (exact hb1)
      rw [eq]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (k, b0)))
    · have hb1' : b1 = bg k := by cases h1 : b1 <;> cases h2 : bg k <;> simp_all
      have eq : wSq bg α (m + 1) b0 b1 = wSq bg α m (α k) b0 := by
        funext j; dsimp [wSq, k]
        have hmin1 : j.val < min (m + 1) (r - 2) ↔ j.val < m + 1 := by omega
        have hmin0 : j.val < min m (r - 2) ↔ j.val < m := by omega
        by_cases h1 : j.val < m
        · have h1' : j.val < m + 1 := by omega
          simp [hmin1, hmin0, h1, h1']
        · by_cases h2 : j.val = m
          · have h2' : j.val < m + 1 := by omega
            have hmr : m < r - 2 := by omega
            simp [hmin1, hmin0, h1, h2, h2', hmr]
          · have h1n : ¬ j.val < m + 1 := by omega
            by_cases h3 : j.val = m + 1
            · simp [hmin1, hmin0, h1, h2, h1n, h3]
            · by_cases h4 : j.val = m + 2
              · simp [hmin1, hmin0, h1, h2, h1n, h3, h4, hb1', k]
              · simp [hmin1, hmin0, h1, h2, h1n, h3, h4]
      rw [eq]
      exact ih (by omega) (α k) b0

lemma wSq_flip0 {r : Nat} {p : Fin r → Fin n} (hp : Function.Injective p)
    (bg α : Fin (r - 2) → Bool) (m : Nat) (hm : m + 1 < r) (b0 b1 : Bool) :
    flipBit (p ⟨m, by omega⟩) (toW p (wSq bg α m b0 b1)) = toW p (wSq bg α m (!b0) b1) := by
  rw [flipBit_toW hp]; congr 1; funext j
  have hmin : min m (r - 2) = m := Nat.min_eq_left (by omega)
  by_cases hj : j = ⟨m, by omega⟩
  · subst j; simp [wSq, hmin]
  · have hne : j.val ≠ m := fun e => hj (Fin.ext e)
    simp [wSq, hmin, hj, hne]

lemma wSq_flip1 {r : Nat} {p : Fin r → Fin n} (hp : Function.Injective p)
    (bg α : Fin (r - 2) → Bool) (m : Nat) (hm : m + 1 < r) (b0 b1 : Bool) :
    flipBit (p ⟨m + 1, hm⟩) (toW p (wSq bg α m b0 b1)) = toW p (wSq bg α m b0 (!b1)) := by
  rw [flipBit_toW hp]; congr 1; funext j
  have hmin : min m (r - 2) = m := Nat.min_eq_left (by omega)
  by_cases hj : j = ⟨m + 1, hm⟩
  · subst j; simp [wSq, hmin]
  · have hne : j.val ≠ m + 1 := fun e => hj (Fin.ext e)
    simp [wSq, hmin, hj, hne]

lemma pathPiece_fullSq {r : Nat} {p : Fin r → Fin n} (hp : Function.Injective p)
    (bg α : Fin (r - 2) → Bool) (m : Nat) (hm : m + 1 < r) :
    FullSq (ind (pathPiece p bg α)) (p ⟨m, by omega⟩) (p ⟨m + 1, hm⟩) (toW p (wSq bg α m false false)) := by
  have pos {x} (hx : x ∈ pathPiece p bg α) : 0 < ind (pathPiece p bg α) x := by simp [ind, hx]
  refine ⟨pos (wSq_mem p bg α m hm false false), ?_, ?_, ?_⟩
  · rw [wSq_flip0 hp bg α m hm]; exact pos (wSq_mem p bg α m hm true false)
  · rw [wSq_flip1 hp bg α m hm]; exact pos (wSq_mem p bg α m hm false true)
  · rw [wSq_flip1 hp bg α m hm, wSq_flip0 hp bg α m hm]; exact pos (wSq_mem p bg α m hm true true)

lemma pathPiece_pairs {a b : Fin n} (hab : a ≠ b) {B : W n} {p : Fin B.card → Fin n}
    (hp : PathOrder a b B p) (bg α : Fin (B.card - 2) → Bool) (k : Fin B.card) :
    demand a b (p k) ≤ pairs (ind (pathPiece p bg α)) (p k) := by
  have h1 : ∀ x, ind (pathPiece p bg α) x ≤ 1 := fun x => by unfold ind; split_ifs <;> omega
  rw [← doubled_card h1 (p k)]
  have hmem_d {k' : Fin B.card} {x : W n} (hx : x ∈ pathPiece p bg α)
      (hfx : flipBit (p k') x ∈ pathPiece p bg α) (hlo : p k' ∉ x) :
      x ∈ doubled (ind (pathPiece p bg α)) (p k') :=
    doubled_mem.mpr ⟨hlo, by simp [ind, hx], by simp [ind, hfx]⟩
  by_cases hk0 : k.val = 0
  · have hk_lt := k.isLt
    have h2 : 2 ≤ B.card := by
      by_contra hlt
      have h1' : B.card = 1 := by omega
      have h0eq : (⟨0, by omega⟩ : Fin B.card) = ⟨B.card - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      exact hab ((hp.2.2.1 (by omega)).symm.trans ((congrArg p h0eq).trans (hp.2.2.2 (by omega))))
    have h01 : (0 : Nat) + 1 < B.card := by omega
    have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
    rw [hk_eq]
    have hx0 := hmem_d (wSq_mem p bg α 0 h01 false false)
      (by rw [wSq_flip0 hp.1 bg α 0 h01]; exact wSq_mem p bg α 0 h01 true false)
      (by rw [mem_toW hp.1, wSq_at0 bg α 0 h01 false false]; decide)
    have hx1 := hmem_d (wSq_mem p bg α 0 h01 false true)
      (by rw [wSq_flip0 hp.1 bg α 0 h01]; exact wSq_mem p bg α 0 h01 true true)
      (by rw [mem_toW hp.1, wSq_at0 bg α 0 h01 false true]; decide)
    have hne : toW p (wSq bg α 0 false false) ≠ toW p (wSq bg α 0 false true) := fun e => by
      have := congrFun (toW_injective hp.1 e) ⟨1, h01⟩
      rw [wSq_at1 bg α 0 h01 false false, wSq_at1 bg α 0 h01 false true] at this
      exact Bool.false_ne_true this
    have hsub : ({toW p (wSq bg α 0 false false), toW p (wSq bg α 0 false true)} : Finset (W n)) ⊆
        doubled (ind (pathPiece p bg α)) (p ⟨0, by omega⟩) := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx0
      · rw [Finset.mem_singleton.mp hz]; exact hx1
    have hd : demand a b (p ⟨0, by omega⟩) = 2 := by rw [hp.2.2.1]; simp [demand]
    rw [hd, ← Finset.card_pair hne]
    exact Finset.card_le_card hsub
  · by_cases hkl : k.val = B.card - 1
    · have h2 : 2 ≤ B.card := by omega
      have hkm : (B.card - 2) + 1 < B.card := by omega
      have hk_eq : k = ⟨(B.card - 2) + 1, hkm⟩ := Fin.ext (by dsimp; omega)
      rw [hk_eq]
      have hx0 := hmem_d (wSq_mem p bg α (B.card - 2) hkm false false)
        (by rw [wSq_flip1 hp.1 bg α (B.card - 2) hkm]; exact wSq_mem p bg α (B.card - 2) hkm false true)
        (by rw [mem_toW hp.1, wSq_at1 bg α (B.card - 2) hkm false false]; decide)
      have hx1 := hmem_d (wSq_mem p bg α (B.card - 2) hkm true false)
        (by rw [wSq_flip1 hp.1 bg α (B.card - 2) hkm]; exact wSq_mem p bg α (B.card - 2) hkm true true)
        (by rw [mem_toW hp.1, wSq_at1 bg α (B.card - 2) hkm true false]; decide)
      have hne : toW p (wSq bg α (B.card - 2) false false) ≠ toW p (wSq bg α (B.card - 2) true false) := fun e => by
        have := congrFun (toW_injective hp.1 e) ⟨B.card - 2, by omega⟩
        rw [wSq_at0 bg α (B.card - 2) hkm false false, wSq_at0 bg α (B.card - 2) hkm true false] at this
        exact Bool.false_ne_true this
      have hsub : ({toW p (wSq bg α (B.card - 2) false false), toW p (wSq bg α (B.card - 2) true false)} : Finset (W n)) ⊆
          doubled (ind (pathPiece p bg α)) (p ⟨(B.card - 2) + 1, hkm⟩) := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hx0
        · rw [Finset.mem_singleton.mp hz]; exact hx1
      have hd : demand a b (p ⟨(B.card - 2) + 1, hkm⟩) = 2 := by
        have hkl' : (⟨(B.card - 2) + 1, hkm⟩ : Fin B.card) = ⟨B.card - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hkl', hp.2.2.2]; simp [demand]
      rw [hd]
      calc (2 : Nat) = ({toW p (wSq bg α (B.card - 2) false false), toW p (wSq bg α (B.card - 2) true false)} : Finset (W n)).card :=
            (Finset.card_pair hne).symm
        _ ≤ _ := Finset.card_le_card hsub
    · have hm1 : (k.val - 1) + 1 < B.card := by omega
      have hm2 : k.val + 1 < B.card := by omega
      have hmin1 : min (k.val - 1) (B.card - 2) = k.val - 1 := Nat.min_eq_left (by omega)
      have hmin2 : min k.val (B.card - 2) = k.val := Nat.min_eq_left (by omega)
      have hk_eq1 : k = ⟨(k.val - 1) + 1, hm1⟩ := Fin.ext (by dsimp; omega)
      let x0 := toW p (wSq bg α (k.val - 1) false false)
      let x1 := toW p (wSq bg α (k.val - 1) true false)
      let x2 := toW p (wSq bg α k.val false (!(bg ⟨k.val - 1, by omega⟩)))
      have hx0 : x0 ∈ doubled (ind (pathPiece p bg α)) (p k) := by
        rw [hk_eq1]
        exact hmem_d (wSq_mem p bg α _ hm1 false false)
          (by rw [wSq_flip1 hp.1 bg α _ hm1]; exact wSq_mem p bg α _ hm1 false true)
          (by rw [mem_toW hp.1, wSq_at1 bg α _ hm1 false false]; decide)
      have hx1 : x1 ∈ doubled (ind (pathPiece p bg α)) (p k) := by
        rw [hk_eq1]
        exact hmem_d (wSq_mem p bg α _ hm1 true false)
          (by rw [wSq_flip1 hp.1 bg α _ hm1]; exact wSq_mem p bg α _ hm1 true true)
          (by rw [mem_toW hp.1, wSq_at1 bg α _ hm1 true false]; decide)
      have hx2 : x2 ∈ doubled (ind (pathPiece p bg α)) (p k) :=
        hmem_d (wSq_mem p bg α k.val hm2 false _)
          (by rw [show k = ⟨k.val, by omega⟩ from rfl, wSq_flip0 hp.1 bg α k.val hm2]; exact wSq_mem p bg α k.val hm2 true _)
          (by rw [show k = ⟨k.val, by omega⟩ from rfl, mem_toW hp.1, wSq_at0 bg α k.val hm2 false _]; decide)
      have h01 : x0 ≠ x1 := fun e => by
        have := congrFun (toW_injective hp.1 e) ⟨k.val - 1, by omega⟩
        rw [wSq_at0 bg α (k.val - 1) hm1 false false, wSq_at0 bg α (k.val - 1) hm1 true false] at this
        exact Bool.false_ne_true this
      have h02 : x0 ≠ x2 := fun e => by
        have := congrFun (toW_injective hp.1 e) ⟨k.val + 1, hm2⟩
        have hlt1 : ¬ k.val + 1 < k.val - 1 := by omega
        have hne1 : k.val + 1 ≠ k.val - 1 := by omega
        have hne2 : k.val + 1 ≠ k.val - 1 + 1 := by omega
        have hlt2 : ¬ k.val + 1 < k.val := by omega
        have hne3 : k.val + 1 ≠ k.val := by omega
        have hk2 : 2 ≤ k.val + 1 := by omega
        simp [wSq, hmin1, hmin2, hlt1, hne1, hne2, hlt2, hne3, hk2] at this
        cases h : bg ⟨k.val - 1, by omega⟩ <;> simp [h] at this <;> omega
      have h12 : x1 ≠ x2 := fun e => by
        have := congrFun (toW_injective hp.1 e) ⟨k.val + 1, hm2⟩
        have hlt1 : ¬ k.val + 1 < k.val - 1 := by omega
        have hne1 : k.val + 1 ≠ k.val - 1 := by omega
        have hne2 : k.val + 1 ≠ k.val - 1 + 1 := by omega
        have hlt2 : ¬ k.val + 1 < k.val := by omega
        have hne3 : k.val + 1 ≠ k.val := by omega
        have hk2 : 2 ≤ k.val + 1 := by omega
        simp [wSq, hmin1, hmin2, hlt1, hne1, hne2, hlt2, hne3, hk2] at this
        cases h : bg ⟨k.val - 1, by omega⟩ <;> simp [h] at this <;> omega
      have hsub : ({x0, x1, x2} : Finset (W n)) ⊆ doubled (ind (pathPiece p bg α)) (p k) := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hc3 : ({x0, x1, x2} : Finset (W n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
      have hd : demand a b (p k) ≤ 3 := by unfold demand; split_ifs <;> omega
      exact hd.trans (hc3 ▸ Finset.card_le_card hsub)

lemma pathPiece_hasFlip {r : Nat} (hr : 2 ≤ r) {p : Fin r → Fin n} (hp : Function.Injective p)
    (bg α : Fin (r - 2) → Bool) {x : W n} (hx : x ∈ pathPiece p bg α) :
    ∃ k : Fin r, flipBit (p k) x ∈ pathPiece p bg α := by
  rcases Finset.mem_union.mp hx with h0 | h1
  · obtain ⟨⟨b0, b1⟩, _, rfl⟩ := Finset.mem_image.mp h0
    refine ⟨⟨0, by omega⟩, ?_⟩
    have eq : vS0 bg b0 b1 = wSq bg α 0 b0 b1 := by
      funext j; dsimp [vS0, wSq]; split_ifs <;> first | rfl | omega
    rw [eq, wSq_flip0 hp bg α 0 (by omega) b0 b1]; exact wSq_mem p bg α 0 (by omega) (!b0) b1
  · obtain ⟨⟨k, bk⟩, _, rfl⟩ := Finset.mem_image.mp h1
    refine ⟨⟨k.val + 1, by omega⟩, ?_⟩
    have hmem : toW p (wSq bg α (k.val + 1) (!bk) (!(bg k))) ∈ pathPiece p bg α :=
      wSq_mem p bg α (k.val + 1) (by omega) (!bk) (!(bg k))
    have eq1 : vSk bg α k bk = wSq bg α (k.val + 1) bk (!(bg k)) := by
      funext j; dsimp [vSk, wSq]
      split_ifs <;> first | omega | rfl
    rw [eq1, wSq_flip0 hp bg α (k.val + 1) (by omega) bk (!(bg k))]; exact hmem

lemma pathPiece_hasSq_iff {r : Nat} (hr : 2 ≤ r) {p : Fin r → Fin n} (hp : Function.Injective p)
    (bg α : Fin (r - 2) → Bool) {i j : Fin r} (hij : i ≠ j) :
    HasSq (ind (pathPiece p bg α)) (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  constructor
  · suffices aux : ∀ (i j : Fin r), i.val < j.val →
        HasSq (ind (pathPiece p bg α)) (p i) (p j) → i.val + 1 = j.val by
      intro hsq
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact Or.inl (aux i j h hsq)
      · exact absurd (Fin.ext h) hij
      · exact Or.inr (aux j i h (hasSq_symm hsq))
    intro i j hij ⟨x, ha, hb, hc, hd⟩
    have mem (y : W n) (hy : 0 < ind (pathPiece p bg α) y) : y ∈ pathPiece p bg α := by
      unfold ind at hy; split_ifs at hy with h <;> [exact h; omega]
    have hx := mem _ ha; have hxi := mem _ hb; have hxj := mem _ hc; have hxij := mem _ hd
    by_contra hne
    have hij2 : i.val + 1 < j.val := by omega
    have hj2 : 2 ≤ j.val := by omega
    let m : Fin (r - 2) := ⟨j.val - 2, by omega⟩
    have hm2 : m.val + 2 = j.val := by dsimp [m]; omega
    have spec (y : W n) (hy : y ∈ pathPiece p bg α) :
        ∃ v : Fin r → Bool, y = toW p v ∧
          ((∀ t : Fin (r - 2), v ⟨t.val + 2, by omega⟩ = bg t) ∨
           ∃ k : Fin (r - 2), v = vSk bg α k (v ⟨k.val + 1, by omega⟩)) := by
      rcases Finset.mem_union.mp hy with h0 | h1
      · obtain ⟨⟨b0, b1⟩, _, rfl⟩ := Finset.mem_image.mp h0
        exact ⟨vS0 bg b0 b1, rfl, Or.inl fun t => by simp [vS0]⟩
      · obtain ⟨⟨k, bk⟩, _, rfl⟩ := Finset.mem_image.mp h1
        refine ⟨vSk bg α k bk, rfl, Or.inr ⟨k, ?_⟩⟩
        have hbk : vSk bg α k bk ⟨k.val + 1, by omega⟩ = bk := by simp [vSk]
        rw [hbk]
    obtain ⟨vx, rfl, hvx⟩ := spec x hx
    obtain ⟨vxj, hxj_eq, hvxj⟩ := spec (flipBit (p j) (toW p vx)) hxj
    have hvxj_v : vxj = (fun s => if s = j then !(vx s) else vx s) :=
      toW_injective hp (by rw [← hxj_eq, flipBit_toW hp])
    have hex_pair : ∃ y yi : W n, y ∈ pathPiece p bg α ∧ yi ∈ pathPiece p bg α ∧
        yi = flipBit (p i) y ∧ ∃ v vi : Fin r → Bool, y = toW p v ∧ yi = toW p vi ∧
        ((∀ t : Fin (r - 2), v ⟨t.val + 2, by omega⟩ = bg t) ∨ ∃ k : Fin (r - 2), v = vSk bg α k (v ⟨k.val + 1, by omega⟩)) ∧
        ((∀ t : Fin (r - 2), vi ⟨t.val + 2, by omega⟩ = bg t) ∨ ∃ k : Fin (r - 2), vi = vSk bg α k (vi ⟨k.val + 1, by omega⟩)) ∧
        v j = !(bg m) ∧ vi = (fun s => if s = i then !(v s) else v s) := by
      by_cases hvxj_val : vx j = !(bg m)
      · obtain ⟨vxi, hxi_eq, hvxi⟩ := spec (flipBit (p i) (toW p vx)) hxi
        have hvxi_v : vxi = (fun s => if s = i then !(vx s) else vx s) :=
          toW_injective hp (by rw [← hxi_eq, flipBit_toW hp])
        exact ⟨toW p vx, flipBit (p i) (toW p vx), hx, hxi, rfl, vx, vxi, rfl, hxi_eq, hvx, hvxi,
          hvxj_val, hvxi_v⟩
      · obtain ⟨vxij, hxij_eq, hvxij⟩ := spec (flipBit (p i) (flipBit (p j) (toW p vx))) hxij
        have hval : vxj j = !(bg m) := by
          have := congrFun hvxj_v j; simp only [ite_true] at this
          rw [this]; cases h1 : vx j <;> cases h2 : bg m <;> simp_all
        have hxij' : flipBit (p i) (flipBit (p j) (toW p vx)) =
            toW p (fun s => if s = i then !(vxj s) else vxj s) := by
          rw [hxj_eq, flipBit_toW hp]
        exact ⟨flipBit (p j) (toW p vx), flipBit (p i) (flipBit (p j) (toW p vx)), hxj, hxij, rfl,
          vxj, vxij, by rw [hxj_eq], hxij_eq, hvxj, hvxij, hval,
          toW_injective hp (hxij_eq.symm.trans hxij')⟩
    obtain ⟨y, yi, _, _, _, v, vi, _, _, hv, hvi, hvj, hvi_eq⟩ := hex_pair
    have hv_sk : ∃ k : Fin (r - 2), v = vSk bg α k (v ⟨k.val + 1, by omega⟩) ∧ m.val ≤ k.val := by
      rcases hv with h0 | ⟨k, hk⟩
      · have := h0 m; rw [show (⟨m.val + 2, by omega⟩ : Fin r) = j from Fin.ext hm2, hvj] at this
        cases h : bg m <;> simp [h] at this
      · refine ⟨k, hk, ?_⟩
        by_contra hkm
        have h1 : ¬ j.val ≤ k.val := by omega
        have h2 : j.val ≠ k.val + 1 := by omega
        have h3 : j.val ≠ k.val + 2 := by omega
        have h := congrFun hk j; simp [vSk, h1, h2, h3] at h
        have hm_eq : (⟨j.val - 2, by omega⟩ : Fin (r - 2)) = m := Fin.ext (by dsimp [m])
        rw [hm_eq, hvj] at h; cases hbg : bg m <;> simp [hbg] at h
    have hvij : vi j = !(bg m) := by
      rw [hvi_eq]; have : j ≠ i := fun e => by subst e; omega
      simp [this, hvj]
    have hvi_sk : ∃ k' : Fin (r - 2), vi = vSk bg α k' (vi ⟨k'.val + 1, by omega⟩) ∧ m.val ≤ k'.val := by
      rcases hvi with h0 | ⟨k', hk'⟩
      · have := h0 m; rw [show (⟨m.val + 2, by omega⟩ : Fin r) = j from Fin.ext hm2, hvij] at this
        cases h : bg m <;> simp [h] at this
      · refine ⟨k', hk', ?_⟩
        by_contra hkm
        have h1 : ¬ j.val ≤ k'.val := by omega
        have h2 : j.val ≠ k'.val + 1 := by omega
        have h3 : j.val ≠ k'.val + 2 := by omega
        have h := congrFun hk' j; simp [vSk, h1, h2, h3] at h
        have hm_eq : (⟨j.val - 2, by omega⟩ : Fin (r - 2)) = m := Fin.ext (by dsimp [m])
        rw [hm_eq, hvij] at h; cases hbg : bg m <;> simp [hbg] at h
    obtain ⟨k, hk, hmk⟩ := hv_sk
    obtain ⟨k', hk', hmk'⟩ := hvi_sk
    have hkk : k = k' := by
      by_contra hne'; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hlt
      · have hne_i : (⟨k'.val + 2, by omega⟩ : Fin r) ≠ i := fun e => by
          have := congrArg Fin.val e; dsimp at this; omega
        have h := congrFun hk' ⟨k'.val + 2, by omega⟩
        have heq := congrFun hvi_eq ⟨k'.val + 2, by omega⟩
        have hv := congrFun hk ⟨k'.val + 2, by omega⟩
        rw [heq, ite_eq_right hne_i, hv] at h
        have h1' : ¬ k'.val + 2 ≤ k.val := by omega
        have h2' : k'.val + 2 ≠ k.val + 1 := by omega
        have h3' : k'.val ≠ k.val := Fin.val_ne_of_ne (Ne.symm hne')
        simp [vSk, h1', h2', h3'] at h
      · have hne_i : (⟨k.val + 2, by omega⟩ : Fin r) ≠ i := fun e => by
          have := congrArg Fin.val e; dsimp at this; omega
        have h := congrFun hk' ⟨k.val + 2, by omega⟩
        have heq := congrFun hvi_eq ⟨k.val + 2, by omega⟩
        have hv := congrFun hk ⟨k.val + 2, by omega⟩
        rw [heq, ite_eq_right hne_i, hv] at h
        have h1' : ¬ k.val + 2 ≤ k'.val := by omega
        have h2' : k.val + 2 ≠ k'.val + 1 := by omega
        have h3' : k.val ≠ k'.val := Fin.val_ne_of_ne hne'
        simp [vSk, h1', h2', h3'] at h
    subst k'
    have hik : i.val ≤ k.val := by omega
    have hi1 := congrFun hk i; have hi2 := congrFun hk' i; have hi3 := congrFun hvi_eq i
    simp [vSk, hik] at hi1 hi2
    rw [hi3, if_pos rfl, hi1] at hi2
    cases hα : α ⟨i.val, by omega⟩ <;> simp [hα] at hi2
  · rintro (h | h)
    · have hi1 : i.val + 1 < r := by omega
      have hsq := pathPiece_fullSq hp bg α i.val hi1
      have h1 : (⟨i.val, by omega⟩ : Fin r) = i := rfl
      have h2 : (⟨i.val + 1, hi1⟩ : Fin r) = j := Fin.ext h
      exact ⟨_, by simpa [h1, h2] using hsq⟩
    · have hj1 : j.val + 1 < r := by omega
      have hsq := pathPiece_fullSq hp bg α j.val hj1
      have h1 : (⟨j.val, by omega⟩ : Fin r) = j := rfl
      have h2 : (⟨j.val + 1, hj1⟩ : Fin r) = i := Fin.ext h
      exact hasSq_symm ⟨_, by simpa [h1, h2] using hsq⟩

lemma pathPiece_inj {a b : Fin n} (hab : a ≠ b) (B : W n) (hB : 2 ≤ B.card)
    {p1 p2 : Fin B.card → Fin n} (hp1 : PathOrder a b B p1) (hp2 : PathOrder a b B p2)
    (bg1 α1 bg2 α2 : Fin (B.card - 2) → Bool)
    (heq : pathPiece p1 bg1 α1 = pathPiece p2 bg2 α2) :
    p1 = p2 ∧ bg1 = bg2 ∧ α1 = α2 := by
  have himg2 : Finset.univ.image p2 = B := Finset.eq_of_subset_of_card_le
    (fun z hz => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz; exact hp2.2.1 j)
    (by rw [Finset.card_image_of_injective _ hp2.1, Finset.card_univ, Fintype.card_fin])
  have hp_eq : p1 = p2 := by
    have hadj : ∀ (k : Fin B.card), p1 k = p2 k := by
      intro k
      induction hm : k.val using Nat.strong_induction_on generalizing k with
      | _ m ih =>
        subst m
        by_cases hk0 : k.val = 0
        · have h0 : k = ⟨0, by omega⟩ := Fin.ext hk0
          rw [h0, hp1.2.2.1, hp2.2.2.1]
        · by_cases hk1 : k.val = 1
          · have hk1_lt : 1 < B.card := by have := k.isLt; omega
            have hk1_eq : k = ⟨1, hk1_lt⟩ := Fin.ext hk1
            by_cases h2 : B.card = 2
            · have hkl : k = ⟨B.card - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hkl, hp1.2.2.2, hp2.2.2.2]
            · have hsq1 : HasSq (ind (pathPiece p1 bg1 α1)) (p1 ⟨0, by omega⟩) (p1 ⟨1, hk1_lt⟩) :=
                (pathPiece_hasSq_iff hB hp1.1 bg1 α1 (Fin.ne_of_val_ne (by dsimp; omega))).mpr (Or.inl rfl)
              rw [heq, hp1.2.2.1, ← hp2.2.2.1 (by omega)] at hsq1
              obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (by rw [himg2]; exact hp1.2.1 ⟨1, hk1_lt⟩)
              rw [hk1_eq, ← hj] at hsq1 ⊢
              have hj0 : (⟨0, by omega⟩ : Fin B.card) ≠ j := fun e => by
                have he : p2 ⟨0, by omega⟩ = p2 j := congrArg p2 e
                rw [hp2.2.2.1, hj, ← hp1.2.2.1 (by omega)] at he
                have h01 := hp1.1 he
                have := congrArg Fin.val h01; dsimp at this; omega
              rcases (pathPiece_hasSq_iff hB hp2.1 bg2 α2 hj0).mp hsq1 with h | h
              · have : j = ⟨1, hk1_lt⟩ := Fin.ext (by dsimp at h; omega)
                rw [this, ← hk1_eq]
              · simp at h
          · let m' := k.val - 1
            have hm'_lt : m' < k.val := by dsimp [m']; omega
            have hm_prev : m' - 1 < k.val := by dsimp [m']; omega
            have hprev := ih (m' - 1) hm_prev ⟨m' - 1, by dsimp [m']; omega⟩ rfl
            have hcur := ih m' hm'_lt ⟨m', by dsimp [m']; omega⟩ rfl
            have hsq1 : HasSq (ind (pathPiece p1 bg1 α1)) (p1 ⟨m', by dsimp [m']; omega⟩) (p1 k) :=
              (pathPiece_hasSq_iff hB hp1.1 bg1 α1 (Fin.ne_of_val_ne (by dsimp [m']; omega))).mpr (Or.inl (by dsimp [m']; omega))
            rw [heq, hcur] at hsq1
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (by rw [himg2]; exact hp1.2.1 k)
            rw [← hj] at hsq1 ⊢
            have hmj : (⟨m', by dsimp [m']; omega⟩ : Fin B.card) ≠ j := fun e => by
              have he : p2 ⟨m', by dsimp [m']; omega⟩ = p2 j := congrArg p2 e
              rw [← hcur, hj] at he
              have hmk := hp1.1 he
              have := congrArg Fin.val hmk; dsimp [m'] at this; omega
            rcases (pathPiece_hasSq_iff hB hp2.1 bg2 α2 hmj).mp hsq1 with h | h
            · have : j = k := Fin.ext (by dsimp [m'] at h ⊢; omega)
              rw [this]
            · have hj_prev : j = ⟨m' - 1, by dsimp [m']; omega⟩ := Fin.ext (by dsimp [m'] at h ⊢; omega)
              exfalso
              have hne : (⟨m' - 1, by dsimp [m']; omega⟩ : Fin B.card) ≠ k := fun e => by
                have := congrArg Fin.val e; dsimp [m'] at this; omega
              exact hne (hp1.1 (hprev.trans (hj_prev ▸ hj)))
    funext k; exact hadj k
  subst hp_eq
  have hbg : bg1 = bg2 := by
    have hx : toW p1 (vS0 bg1 false false) ∈ pathPiece p1 bg2 α2 := by
      rw [← heq]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (false, false)))
    have hfx : flipBit (p1 ⟨0, by omega⟩) (toW p1 (vS0 bg1 false false)) ∈ pathPiece p1 bg2 α2 := by
      rw [← heq, show vS0 bg1 false false = wSq bg1 α1 0 false false from by
        funext j; dsimp [vS0, wSq]; split_ifs <;> first | rfl | omega,
        wSq_flip0 hp1.1 bg1 α1 0 (by omega) false false]
      exact wSq_mem p1 bg1 α1 0 (by omega) (!false) false
    rcases Finset.mem_union.mp hx with h0 | h1
    · obtain ⟨⟨b0, b1⟩, _, e⟩ := Finset.mem_image.mp h0
      have e' := toW_injective hp1.1 e
      funext t
      have := congrFun e' ⟨t.val + 2, by omega⟩
      simpa [vS0] using this.symm
    · obtain ⟨⟨k, bk⟩, _, e⟩ := Finset.mem_image.mp h1
      exfalso
      have e' := toW_injective hp1.1 e
      have h0' : vS0 bg1 false false = wSq bg1 α1 0 false false := by
        funext j; dsimp [vS0, wSq]; split_ifs <;> first | rfl | omega
      rw [h0', wSq_flip0 hp1.1 bg1 α1 0 (by omega), Bool.not_false] at hfx
      have hx_eq : wSq bg1 α1 0 true false = vS0 bg1 true false := by
        funext j; dsimp [wSq, vS0]; split_ifs <;> first | rfl | omega
      rw [hx_eq] at hfx
      rcases Finset.mem_union.mp hfx with hfx0 | hfx1
      · obtain ⟨⟨b0, b1⟩, _, ef⟩ := Finset.mem_image.mp hfx0
        have ef' := toW_injective hp1.1 ef
        have := congrFun ef' ⟨k.val + 2, by omega⟩
        have ht := congrFun e' ⟨k.val + 2, by omega⟩
        simp [vS0, vSk] at this ht
        cases h : bg2 k <;> simp_all
      · obtain ⟨⟨k', bk'⟩, _, ef⟩ := Finset.mem_image.mp hfx1
        have ef' := toW_injective hp1.1 ef
        have hkk : k = k' := by
          by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · have := congrFun ef' ⟨k'.val + 2, by omega⟩; have ht := congrFun e' ⟨k'.val + 2, by omega⟩
            have h1' : ¬ k'.val + 2 ≤ k.val := by omega
            have h2' : k'.val + 2 ≠ k.val + 1 := by omega
            have h3' : k'.val ≠ k.val := Fin.val_ne_of_ne (Ne.symm hne)
            simp [vS0, vSk, h1', h2', h3'] at this ht
            cases h : bg2 k <;> simp_all
          · have := congrFun ef' ⟨k.val + 2, by omega⟩; have ht := congrFun e' ⟨k.val + 2, by omega⟩
            have h1' : ¬ k.val + 2 ≤ k'.val := by omega
            have h2' : k.val + 2 ≠ k'.val + 1 := by omega
            have h3' : k.val ≠ k'.val := Fin.val_ne_of_ne hne
            simp [vS0, vSk, h1', h2', h3'] at this ht
            cases h : bg2 k <;> simp_all
        subst k'
        have h0e := congrFun e' ⟨0, by omega⟩
        have h0f := congrFun ef' ⟨0, by omega⟩
        simp [vS0, vSk] at h0e h0f
        exact Bool.false_ne_true (h0e.symm.trans h0f)
  subst hbg
  refine ⟨rfl, rfl, ?_⟩
  funext k
  have hx : toW p1 (vSk bg1 α1 k false) ∈ pathPiece p1 bg1 α2 := by
    rw [← heq]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (k, false)))
  rcases Finset.mem_union.mp hx with h0 | h1
  · obtain ⟨⟨b0, b1⟩, _, e⟩ := Finset.mem_image.mp h0
    exfalso; exact vS0_ne_vSk bg1 α1 b0 b1 k false (toW_injective hp1.1 e)
  · obtain ⟨⟨k', bk'⟩, _, e⟩ := Finset.mem_image.mp h1
    have e' := toW_injective hp1.1 e
    have hk : k = k' := by
      by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have := congrFun e' ⟨k'.val + 2, by omega⟩
        have h1' : ¬ k'.val + 2 ≤ k.val := by omega
        have h2' : k'.val + 2 ≠ k.val + 1 := by omega
        have h3' : k'.val ≠ k.val := Fin.val_ne_of_ne (Ne.symm hne)
        simp [vSk, h1', h2', h3'] at this
      · have := congrFun e' ⟨k.val + 2, by omega⟩
        have h1' : ¬ k.val + 2 ≤ k'.val := by omega
        have h2' : k.val + 2 ≠ k'.val + 1 := by omega
        have h3' : k.val ≠ k'.val := Fin.val_ne_of_ne hne
        simp [vSk, h1', h2', h3'] at this
    subst k'
    have hkv := congrFun e' ⟨k.val, by omega⟩
    simpa [vSk] using hkv.symm

noncomputable def pathPieces (a b : Fin n) (B : W n) : Finset (Finset (W n)) :=
  ((Finset.univ.filter (PathOrder a b B)).image (fun p =>
    (Finset.univ : Finset ((Fin (B.card - 2) → Bool) × (Fin (B.card - 2) → Bool))).image
      (fun q => pathPiece p q.1 q.2))).biUnion id

lemma mem_pathPieces {a b : Fin n} (B : W n) (Q : Finset (W n)) :
    Q ∈ pathPieces a b B ↔
      ∃ p, PathOrder a b B p ∧ ∃ bg α : Fin (B.card - 2) → Bool, Q = pathPiece p bg α := by
  rw [pathPieces, Finset.mem_biUnion]
  constructor
  · rintro ⟨_, hS, hQ⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨p, hp, rfl⟩ := hS
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hQ
    exact ⟨p, hp, q.1, q.2, rfl⟩
  · rintro ⟨p, hp, bg, α, rfl⟩
    exact ⟨_, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩,
      Finset.mem_image.mpr ⟨(bg, α), Finset.mem_univ _, rfl⟩⟩

lemma pathPieces_card {a b : Fin n} (hab : a ≠ b) (B : W n) (ha : a ∈ B) (hb : b ∈ B) :
    (pathPieces a b B).card = Nat.factorial (B.card - 2) * 4 ^ (B.card - 2) := by
  have h2 : 2 ≤ B.card := by
    have hs : ({a, b} : Finset (Fin n)) ⊆ B := Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
    simpa [Finset.card_pair hab] using Finset.card_le_card hs
  let T := { p : Fin B.card → Fin n // PathOrder a b B p } ×
    (Fin (B.card - 2) → Bool) × (Fin (B.card - 2) → Bool)
  let f : T → Finset (W n) := fun x => pathPiece x.1.1 x.2.1 x.2.2
  have hinj : Function.Injective f := by
    rintro ⟨⟨p1, hp1⟩, bg1, α1⟩ ⟨⟨p2, hp2⟩, bg2, α2⟩ e
    obtain ⟨ep, ebg, eα⟩ := pathPiece_inj hab B h2 hp1 hp2 bg1 α1 bg2 α2 e
    subst ep; subst ebg; subst eα; rfl
  have himg : pathPieces a b B = Finset.univ.image f := by
    ext Q; rw [mem_pathPieces, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, bg, α, rfl⟩; exact ⟨⟨⟨p, hp⟩, bg, α⟩, Finset.mem_univ _, rfl⟩
    · rintro ⟨⟨⟨p, hp⟩, bg, α⟩, _, rfl⟩; exact ⟨p, hp, bg, α, rfl⟩
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_subtype, pathOrder_card hab B ha hb,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h4 : 2 ^ (B.card - 2) * 2 ^ (B.card - 2) = 4 ^ (B.card - 2) := by
    rw [← Nat.mul_pow]
  rw [h4]

lemma shared_square_next {w : W n → Nat} {i j k : Fin n} {x : W n}
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (card : (doubled w j).card = 3)
    (hx : FullSq w i j x) (hy : HasSq w j k) :
    ∃ y, FullSq w j k y ∧ ∀ z, z ≠ i → z ≠ j → (z ∈ y ↔ z ∈ x) := by
  have hx_low : ∃ p, (p = x ∨ p = flipBit j x) ∧ p ∈ doubled w j ∧ flipBit i p ∈ doubled w j := by
    by_cases hj : j ∈ x
    · have r := fullSq_rotate hx
      refine ⟨flipBit j x, Or.inr rfl, doubled_mem.mpr ⟨by simp [flip_mem, hj], r.1, r.2.2.1⟩,
        doubled_mem.mpr ⟨by simp [flip_mem, ij.symm, hj], r.2.1, by simpa only [flip_comm j i _] using r.2.2.2⟩⟩
    · refine ⟨x, Or.inl rfl, doubled_mem.mpr ⟨hj, hx.1, hx.2.2.1⟩,
        doubled_mem.mpr ⟨by simp [flip_mem, ij.symm, hj], hx.2.1, by simpa only [flip_comm j i x] using hx.2.2.2⟩⟩
  obtain ⟨p, hp_eq, pm, pf⟩ := hx_low
  obtain ⟨q, qm, qf⟩ := hasSq_doubles jk.symm (hasSq_symm hy)
  obtain ⟨r, shape⟩ := three_path card ik pm pf qm qf
  have hrp : r = p ∨ r = flipBit i p := by
    rw [shape] at pm pf
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm pf
    rcases pm with e | e | e
    · exact Or.inl e.symm
    · exact Or.inr (by rw [e, flip_self])
    · rw [e] at pf
      rcases pf with h | h | h
      · exact (flip_two_ne_self ik _ h).elim
      · exact (flip_two_ne ik _ _ h).elim
      · exact (flip_two_ne ik _ _ h).elim
  have hrk : r ∈ doubled w j ∧ flipBit k r ∈ doubled w j := by
    have hr_mem : r ∈ doubled w j := by rw [shape]; simp
    have hk_mem : flipBit k r ∈ doubled w j := by rw [shape]; simp
    exact ⟨hr_mem, hk_mem⟩
  refine ⟨r, ⟨(doubled_mem.mp hrk.1).2.1, (doubled_mem.mp hrk.1).2.2,
    (doubled_mem.mp hrk.2).2.1, (doubled_mem.mp hrk.2).2.2⟩, fun z hzi hzj => ?_⟩
  rcases hrp with rfl | rfl <;> rcases hp_eq with rfl | rfl <;> simp [flip_mem, hzi, hzj]

lemma pathPiece_of_path {a b : Fin n} (hab : a ≠ b) {B : W n} (hB : 2 ≤ B.card)
    {p : Fin B.card → Fin n} (hp : PathOrder a b B p) {w : W n → Nat}
    (one : ∀ x, w x ≤ 1) (pairsD : ∀ k : Fin B.card, pairs w (p k) = demand a b (p k))
    (sq : ∀ (m : Nat) (hm : m + 1 < B.card), HasSq w (p ⟨m, by omega⟩) (p ⟨m + 1, hm⟩)) :
    ∃ (bg α : Fin (B.card - 2) → Bool) (bg_ext : W n),
      Disjoint bg_ext B ∧ ∀ x ∈ pathPiece p bg α, 0 < w (x ∪ bg_ext) := by
  have step_build : ∀ (t : Nat) (ht : t + 1 < B.card),
      ∃ c : (m : Nat) → m ≤ t → W n,
        (∀ m (hm : m ≤ t), FullSq w (p ⟨m, by omega⟩) (p ⟨m + 1, by omega⟩) (c m hm)) ∧
        (∀ m (hm : m + 1 ≤ t) z, z ≠ p ⟨m, by omega⟩ → z ≠ p ⟨m + 1, by omega⟩ →
          (z ∈ c (m + 1) hm ↔ z ∈ c m (by omega))) := by
    intro t
    induction t with
    | zero =>
      intro h0
      refine ⟨fun _ _ => (sq 0 h0).choose, fun m hm => ?_, fun m hm => by omega⟩
      have : m = 0 := by omega
      subst this; exact (sq 0 h0).choose_spec
    | succ t ih =>
      intro ht
      obtain ⟨c, hc_sq, hc_eq⟩ := ih (by omega)
      have hm1 : p ⟨t, by omega⟩ ≠ p ⟨t + 1, by omega⟩ := fun e => by
        have := congrArg Fin.val (hp.1 e); dsimp at this; omega
      have hm2 : p ⟨t + 1, by omega⟩ ≠ p ⟨t + 2, ht⟩ := fun e => by
        have := congrArg Fin.val (hp.1 e); dsimp at this; omega
      have hm3 : p ⟨t, by omega⟩ ≠ p ⟨t + 2, ht⟩ := fun e => by
        have := congrArg Fin.val (hp.1 e); dsimp at this; omega
      have hc3 : (doubled w (p ⟨t + 1, by omega⟩)).card = 3 := by
        rw [doubled_card one, pairsD]
        have hna : p ⟨t + 1, by omega⟩ ≠ a := fun e => by
          have := congrArg Fin.val (hp.1 (e.trans (hp.2.2.1 (by omega)).symm)); dsimp at this; omega
        have hnb : p ⟨t + 1, by omega⟩ ≠ b := fun e => by
          have := congrArg Fin.val (hp.1 (e.trans (hp.2.2.2 (by omega)).symm)); dsimp at this; omega
        simp [demand, hna, hnb]
      obtain ⟨y, hy_sq, hy_eq⟩ := shared_square_next hm1 hm2 hm3 hc3 (hc_sq t le_rfl) (sq (t + 1) ht)
      refine ⟨fun m hm => if hmt : m ≤ t then c m hmt else y, fun m hm => ?_, fun m hm z hz0 hz1 => ?_⟩
      · by_cases hmt : m ≤ t
        · simp only [dif_pos hmt]; exact hc_sq m hmt
        · have hmeq : m = t + 1 := by omega
          subst hmeq; simp only [dif_neg (by omega : ¬ t + 1 ≤ t)]; exact hy_sq
      · by_cases hmt : m + 1 ≤ t
        · simp only [dite_eq_left hmt, dite_eq_left (by omega : m ≤ t)]; exact hc_eq m hmt z hz0 hz1
        · have hmeq : m = t := by omega
          have hnot : ¬ m + 1 ≤ t := by omega
          have hle : m ≤ t := by omega
          simp only [dite_eq_right hnot, dite_eq_left hle]
          subst hmeq; exact hy_eq z hz0 hz1
  obtain ⟨c, hc_sq, hc_eq⟩ := step_build (B.card - 2) (by omega)
  let bg_ext : W n := c 0 (Nat.zero_le _) \ B
  let bg : Fin (B.card - 2) → Bool := fun t => decide (p ⟨t.val + 2, by omega⟩ ∈ c 0 (Nat.zero_le _))
  let α : Fin (B.card - 2) → Bool := fun t => decide (p ⟨t.val, by omega⟩ ∈ c (t.val + 1) (by omega))
  have hdis : Disjoint bg_ext B := Finset.sdiff_disjoint
  have hc_tail : ∀ m (hm : m ≤ B.card - 2) (z : Fin n), z ∉ B → (z ∈ c m hm ↔ z ∈ bg_ext) := by
    intro m hm z hzB
    induction m with
    | zero => simp [bg_ext, hzB]
    | succ m ih =>
      have hz0 : z ≠ p ⟨m, by omega⟩ := fun e => hzB (e ▸ hp.2.1 _)
      have hz1 : z ≠ p ⟨m + 1, by omega⟩ := fun e => hzB (e ▸ hp.2.1 _)
      rw [hc_eq m hm z hz0 hz1, ih (by omega)]
  have hc_hi : ∀ m (hm : m ≤ B.card - 2) (t : Fin (B.card - 2)), m ≤ t.val →
      (p ⟨t.val + 2, by omega⟩ ∈ c m hm ↔ bg t = true) := by
    intro m hm t hmt
    induction m with
    | zero => simp [bg]
    | succ m ih =>
      have hz0 : p ⟨t.val + 2, by omega⟩ ≠ p ⟨m, by omega⟩ := fun e => by
        have := congrArg Fin.val (hp.1 e); dsimp at this; omega
      have hz1 : p ⟨t.val + 2, by omega⟩ ≠ p ⟨m + 1, by omega⟩ := fun e => by
        have := congrArg Fin.val (hp.1 e); dsimp at this; omega
      rw [hc_eq m hm _ hz0 hz1, ih (by omega) (by omega)]
  have hc_lo : ∀ m (hm : m ≤ B.card - 2) (j : Fin B.card) (hjm : j.val < m),
      (p j ∈ c m hm ↔ α ⟨j.val, by omega⟩ = true) := by
    intro m hm j hjm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hje : j.val = m
      · have hpj : p j = p ⟨m, by omega⟩ := congrArg p (Fin.ext hje)
        have hαj : (⟨j.val, by omega⟩ : Fin (B.card - 2)) = ⟨m, by omega⟩ := Fin.ext hje
        rw [hpj, hαj]; simp [α]
      · have hz0 : p j ≠ p ⟨m, by omega⟩ := fun e => by
          have := congrArg Fin.val (hp.1 e); dsimp at this; omega
        have hz1 : p j ≠ p ⟨m + 1, by omega⟩ := fun e => by
          have := congrArg Fin.val (hp.1 e); dsimp at this; omega
        rw [hc_eq m hm _ hz0 hz1, ih (by omega) (by omega)]
  refine ⟨bg, α, bg_ext, hdis, fun x hx => ?_⟩
  have wSq_pos : ∀ m (hm : m ≤ B.card - 2) (b0 b1 : Bool),
      0 < w (toW p (wSq bg α m b0 b1) ∪ bg_ext) := by
    intro m hm b0 b1
    have hsq := hc_sq m hm
    let y : W n :=
      let y0 := if (decide (p ⟨m, by omega⟩ ∈ c m hm) == b0) then c m hm else flipBit (p ⟨m, by omega⟩) (c m hm)
      if (decide (p ⟨m + 1, by omega⟩ ∈ y0) == b1) then y0 else flipBit (p ⟨m + 1, by omega⟩) y0
    have hy_pos : 0 < w y := by
      dsimp [y]; split_ifs with h1 h2
      · exact hsq.1
      · exact hsq.2.2.1
      · exact hsq.2.1
      · rw [flip_comm]; exact hsq.2.2.2
    have hy_eq : toW p (wSq bg α m b0 b1) ∪ bg_ext = y := by
      have hm12 : p ⟨m, by omega⟩ ≠ p ⟨m + 1, by omega⟩ := fun e => by
        have := congrArg Fin.val (hp.1 e); dsimp at this; omega
      have hy0_eq : ∀ z, (z ∈ (if (decide (p ⟨m, by omega⟩ ∈ c m hm) == b0) then c m hm else flipBit (p ⟨m, by omega⟩) (c m hm)) ↔
          if z = p ⟨m, by omega⟩ then b0 = true else z ∈ c m hm) := fun z => by
        by_cases h1 : (decide (p ⟨m, by omega⟩ ∈ c m hm) == b0) = true
        · rw [if_pos h1]
          by_cases hz : z = p ⟨m, by omega⟩
          · subst hz; rw [if_pos rfl]; cases hb0 : b0 <;> simp_all
          · rw [if_neg hz]
        · rw [if_neg h1, flip_mem]
          by_cases hz : z = p ⟨m, by omega⟩
          · subst hz; rw [if_pos rfl, if_pos rfl]; cases hb0 : b0 <;> simp_all
          · rw [if_neg hz, if_neg hz]
      have hy_mem : ∀ z, (z ∈ y ↔ if z = p ⟨m + 1, by omega⟩ then b1 = true else if z = p ⟨m, by omega⟩ then b0 = true else z ∈ c m hm) := fun z => by
        let y0 := if (decide (p ⟨m, by omega⟩ ∈ c m hm) == b0) then c m hm else flipBit (p ⟨m, by omega⟩) (c m hm)
        change z ∈ (if (decide (p ⟨m + 1, by omega⟩ ∈ y0) == b1) then y0 else flipBit (p ⟨m + 1, by omega⟩) y0) ↔ _
        by_cases h2 : (decide (p ⟨m + 1, by omega⟩ ∈ y0) == b1) = true
        · rw [if_pos h2, hy0_eq z]
          by_cases hz1 : z = p ⟨m + 1, by omega⟩
          · subst hz1; rw [if_pos rfl]
            have hy0_m1 : (p ⟨m + 1, by omega⟩ ∈ y0 ↔ b1 = true) := by
              cases hb1 : b1 <;> simp_all
            rw [if_neg hm12.symm]
            rw [hy0_eq, if_neg hm12.symm] at hy0_m1
            exact hy0_m1
          · rw [if_neg hz1]
        · rw [if_neg h2, flip_mem]
          by_cases hz1 : z = p ⟨m + 1, by omega⟩
          · subst hz1; rw [if_pos rfl, if_pos rfl]
            cases hb1 : b1 <;> simp_all
          · rw [if_neg hz1, if_neg hz1, hy0_eq z]
      have himg : Finset.univ.image p = B := Finset.eq_of_subset_of_card_le
        (fun z hz => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz; exact hp.2.1 j)
        (by rw [Finset.card_image_of_injective _ hp.1, Finset.card_univ, Fintype.card_fin])
      ext z
      rw [Finset.mem_union, hy_mem z]
      by_cases hzB : z ∈ B
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hzB)
        have hzbg : p j ∉ bg_ext := fun h => Finset.disjoint_left.mp hdis h hzB
        have hmin : min m (B.card - 2) = m := Nat.min_eq_left hm
        simp only [hzbg, or_false, mem_toW hp.1, wSq, hmin]
        by_cases hjm : j.val < m
        · have hj0 : p j ≠ p ⟨m, by omega⟩ := fun e => by have := congrArg Fin.val (hp.1 e); dsimp at this; omega
          have hj1 : p j ≠ p ⟨m + 1, by omega⟩ := fun e => by have := congrArg Fin.val (hp.1 e); dsimp at this; omega
          simp [hjm, hj0, hj1, hc_lo m hm j hjm]
        · by_cases hje0 : j.val = m
          · have hj_eq : j = ⟨m, by omega⟩ := Fin.ext hje0
            simp [hjm, hje0, hm12, hj_eq]
          · by_cases hje1 : j.val = m + 1
            · have hj_eq : j = ⟨m + 1, by omega⟩ := Fin.ext hje1
              simp [hjm, hje0, hje1, hj_eq]
            · have hj0 : p j ≠ p ⟨m, by omega⟩ := fun e => by have := congrArg Fin.val (hp.1 e); dsimp at this; omega
              have hj1 : p j ≠ p ⟨m + 1, by omega⟩ := fun e => by have := congrArg Fin.val (hp.1 e); dsimp at this; omega
              have hmj2 : m ≤ j.val - 2 := by omega
              have hj2 : 2 ≤ j.val := by omega
              have hj_eq : (⟨(⟨j.val - 2, by omega⟩ : Fin (B.card - 2)).val + 2, by omega⟩ : Fin B.card) = j := Fin.ext (by dsimp; omega)
              simp [hjm, hje0, hje1, hj0, hj1, hj2]
              rw [← hc_hi m hm ⟨j.val - 2, by omega⟩ hmj2, hj_eq]
      · have hz0 : p ⟨m, by omega⟩ ≠ z := fun e => hzB (e ▸ hp.2.1 _)
        have hz1 : p ⟨m + 1, by omega⟩ ≠ z := fun e => hzB (e ▸ hp.2.1 _)
        have hzt : z ∉ toW p (wSq bg α m b0 b1) := fun h => hzB (toW_subset p B hp.2.1 _ h)
        simp only [hzt, false_or, hz0.symm, hz1.symm, ite_false]
        exact (hc_tail m hm z hzB).symm
    rwa [hy_eq]
  rcases Finset.mem_union.mp hx with h0 | h1
  · obtain ⟨⟨b0, b1⟩, _, rfl⟩ := Finset.mem_image.mp h0
    have eq : vS0 bg b0 b1 = wSq bg α 0 b0 b1 := by funext j; dsimp [vS0, wSq]; split_ifs <;> first | rfl | omega
    rw [eq]; exact wSq_pos 0 (Nat.zero_le _) b0 b1
  · obtain ⟨⟨k, bk⟩, _, rfl⟩ := Finset.mem_image.mp h1
    have eq : vSk bg α k bk = wSq bg α (k.val + 1) bk (!(bg k)) := by
      funext j; dsimp [vSk, wSq]; split_ifs <;> first | omega | rfl
    rw [eq]; exact wSq_pos (k.val + 1) (by omega) bk (!(bg k))

end PathPiecesSection

section CyclePiecesSection
open scoped BigOperators Classical symmDiff

def cycNext {d : Nat} (h : Fin d) : Fin d := ⟨(h.val + 1) % d, Nat.mod_lt _ h.pos⟩

lemma cycNext_eq {m : Nat} (h : Fin (m + 3)) : cycNext h = h + 1 := by
  apply Fin.ext
  change (h.val + 1) % (m + 3) = (h.val + (1 : Fin (m + 3)).val) % (m + 3)
  simp [Fin.val_one, Nat.mod_eq_of_lt (show (1 : Nat) < m + 3 by omega)]

lemma cycNext_injective {d : Nat} (hd : 3 ≤ d) : Function.Injective (@cycNext d) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
  intro a b e
  rw [cycNext_eq, cycNext_eq] at e
  exact add_right_cancel e

lemma cycNext_ne {d : Nat} (hd : 3 ≤ d) (h : Fin d) : cycNext h ≠ h := by
  intro e
  have hv := congrArg Fin.val e
  change (h.val + 1) % d = h.val at hv
  by_cases hh : h.val + 1 < d
  · rw [Nat.mod_eq_of_lt hh] at hv; omega
  · have : h.val + 1 = d := by omega
    rw [this, Nat.mod_self] at hv; omega

lemma cycNext_twice_ne {d : Nat} (hd : 3 ≤ d) (h : Fin d) : cycNext (cycNext h) ≠ h := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
  intro e
  rw [cycNext_eq, cycNext_eq, add_assoc] at e
  have z : (1 + 1 : Fin (m + 3)) = 0 := add_left_cancel (by simpa only [add_zero] using e)
  have zv := congrArg Fin.val z
  change (1 % (m + 3) + 1 % (m + 3)) % (m + 3) = 0 at zv
  rw [Nat.mod_eq_of_lt (by omega : 1 < m + 3)] at zv
  rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < m + 3)] at zv
  omega

def geomDelta (x y : W n) : W n := x ∆ y

lemma geomDelta_cancel (x c : W n) : geomDelta (geomDelta x c) c = x :=
  symmDiff_symmDiff_cancel_right c x

lemma geomDelta_empty (c : W n) : geomDelta ∅ c = c := by simp [geomDelta]

lemma geomDelta_single (c : W n) (i : Fin n) : geomDelta {i} c = flipBit i c := by
  change ({i} : W n) ∆ c = c ∆ {i}
  exact symmDiff_comm {i} c

lemma geomDelta_pair (c : W n) {i j : Fin n} (h : i ≠ j) :
    geomDelta {i, j} c = flipBit i (flipBit j c) := by
  change ({i, j} : W n) ∆ c = (c ∆ {j}) ∆ {i}
  have e : ({j} : W n) ∆ {i} = {i, j} := by
    rw [Finset.symmDiff_eq_union (by simpa using h.symm)]
    ext q; simp [or_comm]
  rw [symmDiff_assoc, e, symmDiff_comm]

def RingOrder (C : W n) (r : Fin C.card → Fin n) : Prop :=
  Function.Injective r ∧ (∀ i, i ∈ C ↔ ∃ h, r h = i) ∧
  ∀ h0 : 0 < C.card, r ⟨0, h0⟩ = C.min' (Finset.card_pos.mp h0)

lemma ringOrder_card (C : W n) (hC : 3 ≤ C.card) :
    (Finset.univ.filter (RingOrder C)).card = Nat.factorial (C.card - 1) := by
  let v0 : Fin n := C.min' (Finset.card_pos.mp (by omega))
  have hv0 : v0 ∈ C := Finset.min'_mem C (Finset.card_pos.mp (by omega))
  let M : W n := C.erase v0
  have hM : M.card = C.card - 1 := Finset.card_erase_of_mem hv0
  let E := { r : Fin C.card → Fin n // RingOrder C r }
  let F := Fin (C.card - 1) ≃ { x : Fin n // x ∈ M }
  have hEc : (Finset.univ.filter (RingOrder C)).card = Fintype.card E := by
    rw [Fintype.card_subtype]
  let eqEF : E ≃ F :=
    { toFun := fun ⟨r, hr⟩ =>
        let g : Fin (C.card - 1) → { x : Fin n // x ∈ M } := fun i =>
          ⟨r ⟨i.val + 1, by omega⟩, Finset.mem_erase.mpr
            ⟨fun e => by
              have h0 := hr.1 (e.trans (hr.2.2 (by omega)).symm)
              have := congrArg Fin.val h0; dsimp at this; omega,
             (hr.2.1 _).mpr ⟨_, rfl⟩⟩⟩
        have hg_inj : Function.Injective g := fun i j e => by
          have := hr.1 (congrArg Subtype.val e)
          exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
        Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
          ⟨hg_inj, by simp [Fintype.card_coe, hM]⟩)
      invFun := fun f =>
        let r : Fin C.card → Fin n := fun k =>
          if _ : k.val = 0 then v0 else (f ⟨k.val - 1, by have := k.isLt; omega⟩).1
        have hr_inj : Function.Injective r := by
          intro j k e; dsimp only [r] at e
          by_cases hj : j.val = 0 <;> by_cases hk : k.val = 0
          · exact Fin.ext (hj.trans hk.symm)
          · rw [dif_pos hj, dif_neg hk] at e
            exact absurd e.symm (Finset.mem_erase.mp (f ⟨k.val - 1, _⟩).2).1
          · rw [dif_neg hj, dif_pos hk] at e
            exact absurd e (Finset.mem_erase.mp (f ⟨j.val - 1, _⟩).2).1
          · rw [dif_neg hj, dif_neg hk] at e
            have h1 := congrArg Fin.val (f.injective (Subtype.ext e))
            exact Fin.ext (by dsimp at h1; omega)
        ⟨r, hr_inj, fun i => by
          constructor
          · intro hi
            by_cases hiv : i = v0
            · exact ⟨⟨0, by omega⟩, by dsimp [r]; simp [hiv]⟩
            · have hiM : i ∈ M := Finset.mem_erase.mpr ⟨hiv, hi⟩
              refine ⟨⟨(f.symm ⟨i, hiM⟩).val + 1, by omega⟩, ?_⟩
              dsimp [r]
              exact congrArg Subtype.val (f.apply_symm_apply ⟨i, hiM⟩)
          · rintro ⟨k, rfl⟩; dsimp only [r]
            split_ifs
            · exact hv0
            · exact Finset.erase_subset _ _ (f _).2,
          fun h0 => by dsimp only [r]; rw [dite_eq_left rfl]⟩
      left_inv := fun ⟨r, hr⟩ => by
        apply Subtype.ext; funext k; dsimp
        by_cases hk0 : k.val = 0
        · rw [dite_eq_left hk0]; have hk' : k = ⟨0, by omega⟩ := Fin.ext hk0
          rw [hk', hr.2.2]
        · rw [dite_eq_right hk0]; erw [Equiv.ofBijective_apply]
          exact congrArg r (Fin.ext (by dsimp; omega))
      right_inv := fun f => by
        apply Equiv.ext; intro k; apply Subtype.ext
        erw [Equiv.ofBijective_apply] }
  rw [hEc, Fintype.card_congr eqEF]
  let eM : { x : Fin n // x ∈ M } ≃ Fin (C.card - 1) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hM])
  let eqP : F ≃ Equiv.Perm (Fin (C.card - 1)) := Equiv.equivCongr (Equiv.refl _) eM
  rw [Fintype.card_congr eqP, Fintype.card_perm, Fintype.card_fin]

def cycleEdges {d : Nat} (r : Fin d → Fin n) : Finset (W n) :=
  Finset.univ.image (fun h : Fin d => ({r h, r (cycNext h)} : W n))

def revRing {d : Nat} (r : Fin d → Fin n) (k : Fin d) : Fin n :=
  if _ : k.val = 0 then r k else r ⟨d - k.val, by have := k.isLt; omega⟩

lemma revRing_invol {d : Nat} (r : Fin d → Fin n) : revRing (revRing r) = r := by
  funext k; dsimp only [revRing]
  by_cases hk : k.val = 0
  · simp [hk]
  · have h1 : d - k.val ≠ 0 := by have := k.isLt; omega
    simp only [dif_neg hk, dif_neg h1]
    exact congrArg r (Fin.ext (by have := k.isLt; dsimp; omega))

lemma revRing_ringOrder {C : W n} (hC : 3 ≤ C.card) {r : Fin C.card → Fin n} (hr : RingOrder C r) :
    RingOrder C (revRing r) := by
  let e : Fin C.card ≃ Fin C.card :=
    { toFun := fun k => if _ : k.val = 0 then k else ⟨C.card - k.val, by have := k.isLt; omega⟩
      invFun := fun k => if _ : k.val = 0 then k else ⟨C.card - k.val, by have := k.isLt; omega⟩
      left_inv := fun k => by
        by_cases hk : k.val = 0
        · simp [hk]
        · have hk1 : C.card - k.val ≠ 0 := by have := k.isLt; omega
          dsimp only; rw [dite_eq_right hk, dite_eq_right hk1]
          exact Fin.ext (by have := k.isLt; dsimp; omega)
      right_inv := fun k => by
        by_cases hk : k.val = 0
        · simp [hk]
        · have hk1 : C.card - k.val ≠ 0 := by have := k.isLt; omega
          dsimp only; rw [dite_eq_right hk, dite_eq_right hk1]
          exact Fin.ext (by have := k.isLt; dsimp; omega) }
  have eq : revRing r = r ∘ e := by funext k; dsimp [revRing, e]; split_ifs <;> rfl
  refine ⟨eq ▸ hr.1.comp e.injective, fun i => ?_, fun h0 => by dsimp only [revRing]; simp [hr.2.2 h0]⟩
  rw [eq]; exact (hr.2.1 i).trans ⟨fun ⟨h, hh⟩ => ⟨e.symm h, by simp [hh]⟩, fun ⟨h, hh⟩ => ⟨e h, hh⟩⟩

lemma revRing_ne {C : W n} (hC : 3 ≤ C.card) {r : Fin C.card → Fin n} (hr : RingOrder C r) :
    revRing r ≠ r := fun e => by
  have := congrFun e ⟨1, by omega⟩
  dsimp only [revRing] at this
  rw [dif_neg (by omega : (1 : Nat) ≠ 0)] at this
  have h1 := congrArg Fin.val (hr.1 this); dsimp at h1; omega

lemma cycleEdges_revRing {d : Nat} (hd : 3 ≤ d) (r : Fin d → Fin n) :
    cycleEdges (revRing r) = cycleEdges r := by
  have sub : ∀ s : Fin d → Fin n, cycleEdges (revRing s) ⊆ cycleEdges s := by
    intro s e he
    obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp he
    let revIdx : Fin d := ⟨d - 1 - h.val, by have := h.isLt; omega⟩
    refine Finset.mem_image.mpr ⟨revIdx, Finset.mem_univ _, ?_⟩
    by_cases h0 : h.val = 0
    · have hc : cycNext h = ⟨1, by omega⟩ := Fin.ext (by change (h.val + 1) % d = 1; rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
      have hcc : cycNext revIdx = ⟨0, by omega⟩ := Fin.ext (by
        change (d - 1 - h.val + 1) % d = 0; rw [h0]; simp [Nat.sub_add_cancel (by omega : 1 ≤ d)])
      rw [hc, hcc]; dsimp only [revRing]
      rw [dite_eq_left h0, dite_eq_right (by omega : (1 : Nat) ≠ 0)]
      have hidx : revIdx = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp [revIdx]; omega)
      have hidx0 : (⟨0, by omega⟩ : Fin d) = h := Fin.ext (by dsimp; omega)
      rw [hidx, hidx0, Finset.pair_comm]
    · by_cases hl : h.val = d - 1
      · have hc : cycNext h = ⟨0, by omega⟩ := Fin.ext (by change (h.val + 1) % d = 0; rw [hl, Nat.sub_add_cancel (by omega), Nat.mod_self])
        have hcc : cycNext revIdx = ⟨1, by omega⟩ := Fin.ext (by
          change (d - 1 - h.val + 1) % d = 1; rw [hl]; simp [Nat.mod_eq_of_lt (by omega : 1 < d)])
        rw [hc, hcc]; dsimp only [revRing]
        rw [dite_eq_right h0, dite_eq_left (rfl : (0 : Nat) = 0)]
        have hidx : revIdx = ⟨0, by omega⟩ := Fin.ext (by dsimp [revIdx]; omega)
        have hidx1 : (⟨d - h.val, by have := h.isLt; omega⟩ : Fin d) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, hidx1, Finset.pair_comm]
      · have hc : cycNext h = ⟨h.val + 1, by have := h.isLt; omega⟩ := Fin.ext (by
          change (h.val + 1) % d = h.val + 1; exact Nat.mod_eq_of_lt (by have := h.isLt; omega))
        have hcc : cycNext revIdx = ⟨d - h.val, by have := h.isLt; omega⟩ := Fin.ext (by
          change (d - 1 - h.val + 1) % d = d - h.val
          rw [show d - 1 - h.val + 1 = d - h.val by have := h.isLt; omega, Nat.mod_eq_of_lt (by have := h.isLt; omega)])
        rw [hc, hcc]; dsimp only [revRing]
        rw [dite_eq_right h0, dite_eq_right (by omega : h.val + 1 ≠ 0)]
        have hidx : (⟨d - (h.val + 1), by have := h.isLt; omega⟩ : Fin d) = revIdx :=
          Fin.ext (by dsimp [revIdx]; omega)
        rw [hidx, Finset.pair_comm]
  exact Finset.Subset.antisymm (sub r) (by simpa [revRing_invol r] using sub (revRing r))

lemma ringOrder_neighbor {C : W n} (hC : 3 ≤ C.card) {r : Fin C.card → Fin n} (hr : RingOrder C r)
    (h : Fin C.card) {u : Fin n} (hu : ({r h, u} : W n) ∈ cycleEdges r) (hne : u ≠ r h) :
    u = r (cycNext h) ∨ u = r ⟨(h.val + C.card - 1) % C.card, Nat.mod_lt _ (by omega)⟩ := by
  obtain ⟨t, _, he⟩ := Finset.mem_image.mp hu
  have hrm : r h ∈ ({r t, r (cycNext t)} : W n) := by rw [he]; simp
  rcases Finset.mem_insert.mp hrm with hrt | hrt
  · have ht : h = t := hr.1 hrt; subst t
    have hum : u ∈ ({r h, r (cycNext h)} : W n) := by rw [he]; simp
    left; exact (Finset.mem_insert.mp hum).resolve_left hne |> Finset.mem_singleton.mp
  · have ht : h = cycNext t := hr.1 (Finset.mem_singleton.mp hrt)
    have hum : u ∈ ({r t, r (cycNext t)} : W n) := by rw [he]; simp
    have hu_eq : u = r t := by
      rcases Finset.mem_insert.mp hum with h1 | h1
      · exact h1
      · exact absurd (Finset.mem_singleton.mp h1 |>.trans (congrArg r ht.symm)) hne
    have ht_eq : t = ⟨(h.val + C.card - 1) % C.card, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      have htv : h.val = (t.val + 1) % C.card := congrArg Fin.val ht
      by_cases hl : t.val + 1 = C.card
      · have hv0 : h.val = 0 := by rw [htv, hl, Nat.mod_self]
        change t.val = (h.val + C.card - 1) % C.card
        rw [hv0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; have := t.isLt; omega
      · have hv1 : h.val = t.val + 1 := by rw [htv, Nat.mod_eq_of_lt (by have := t.isLt; omega)]
        change t.val = (h.val + C.card - 1) % C.card
        rw [hv1, show t.val + 1 + C.card - 1 = t.val + C.card by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt t.isLt]
    right; rw [hu_eq, ht_eq]

lemma ringOrder_eq_of_edges {C : W n} (hC : 3 ≤ C.card) {r1 r2 : Fin C.card → Fin n}
    (hr1 : RingOrder C r1) (hr2 : RingOrder C r2) (he : cycleEdges r1 = cycleEdges r2) :
    r1 = r2 ∨ r1 = revRing r2 := by
  have agree : ∀ s2 : Fin C.card → Fin n, RingOrder C s2 → cycleEdges r1 = cycleEdges s2 →
      r1 ⟨1, by omega⟩ = s2 ⟨1, by omega⟩ → r1 = s2 := by
    intro s2 hs2 hes hs1
    funext k
    induction hm : k.val using Nat.strong_induction_on generalizing k with
    | _ m ih =>
      subst m
      by_cases hk0 : k.val = 0
      · have hk0_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hk0_eq, hr1.2.2, hs2.2.2]
      · by_cases hk1 : k.val = 1
        · have hk1_eq : k = ⟨1, by have := k.isLt; omega⟩ := Fin.ext hk1
          rw [hk1_eq, hs1]
        · let m' := k.val - 1
          have hm'_lt : m' < k.val := by dsimp [m']; omega
          have hm_prev : m' - 1 < k.val := by dsimp [m']; omega
          have hprev := ih (m' - 1) hm_prev ⟨m' - 1, by dsimp [m']; omega⟩ rfl
          have hcur := ih m' hm'_lt ⟨m', by dsimp [m']; omega⟩ rfl
          have hk_eq : cycNext ⟨m', by dsimp [m']; omega⟩ = k := Fin.ext (by
            change (m' + 1) % C.card = k.val; rw [Nat.mod_eq_of_lt (by dsimp [m']; have := k.isLt; omega)]; dsimp [m']; omega)
          have hed : ({s2 ⟨m', by dsimp [m']; omega⟩, r1 k} : W n) ∈ cycleEdges s2 := by
            have hed0 : ({s2 ⟨m', by dsimp [m']; omega⟩, r1 (cycNext ⟨m', by dsimp [m']; omega⟩)} : W n) ∈ cycleEdges s2 := by
              rw [← hcur, ← hes]
              exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            rwa [hk_eq] at hed0
          have hne : r1 k ≠ s2 ⟨m', by dsimp [m']; omega⟩ := fun e => by
            have := hr1.1 (e.trans hcur.symm)
            have := congrArg Fin.val this; dsimp [m'] at this; omega
          rcases ringOrder_neighbor hC hs2 ⟨m', by dsimp [m']; omega⟩ hed hne with h | h
          · rw [h, hk_eq]
          · exfalso
            have hpred : (⟨(m' + C.card - 1) % C.card, Nat.mod_lt _ (by omega)⟩ : Fin C.card) =
                ⟨m' - 1, by dsimp [m']; omega⟩ := Fin.ext (by
              dsimp [m']; rw [show k.val - 1 + C.card - 1 = (k.val - 1 - 1) + C.card by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by have := k.isLt; omega)])
            rw [hpred, ← hprev] at h
            have := congrArg Fin.val (hr1.1 h); dsimp [m'] at this; omega
  have h0_eq : r1 ⟨0, by omega⟩ = r2 ⟨0, by omega⟩ := by rw [hr1.2.2, hr2.2.2]
  have hc0 : cycNext (⟨0, by omega⟩ : Fin C.card) = ⟨1, by omega⟩ := Fin.ext (by
    change (0 + 1) % C.card = 1; exact Nat.mod_eq_of_lt (by omega))
  have hed0 : ({r2 ⟨0, by omega⟩, r1 ⟨1, by omega⟩} : W n) ∈ cycleEdges r2 := by
    rw [← h0_eq, ← hc0, ← he]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hne0 : r1 ⟨1, by omega⟩ ≠ r2 ⟨0, by omega⟩ := fun e => by
    have := congrArg Fin.val (hr1.1 (e.trans h0_eq.symm)); dsimp at this; omega
  rcases ringOrder_neighbor hC hr2 ⟨0, by omega⟩ hed0 hne0 with h | h
  · rw [hc0] at h; exact Or.inl (agree r2 hr2 he h)
  · have hidx : (⟨(0 + C.card - 1) % C.card, Nat.mod_lt _ (by omega)⟩ : Fin C.card) = ⟨C.card - 1, by omega⟩ :=
      Fin.ext (by dsimp; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
    rw [hidx] at h
    have hr1_rev : r1 ⟨1, by omega⟩ = revRing r2 ⟨1, by omega⟩ := by
      dsimp only [revRing]; rw [dite_eq_right (by omega : (1 : Nat) ≠ 0)]; exact h
    exact Or.inr (agree (revRing r2) (revRing_ringOrder hC hr2)
      (he.trans (cycleEdges_revRing hC r2).symm) hr1_rev)

noncomputable def cycleGraphs (C : W n) : Finset (Finset (W n)) :=
  (Finset.univ.filter (RingOrder C)).image cycleEdges

lemma cycleGraphs_card (C : W n) (hC : 3 ≤ C.card) :
    (cycleGraphs C).card = Nat.factorial (C.card - 1) / 2 := by
  let S := Finset.univ.filter (RingOrder C)
  have hfib := Finset.card_eq_sum_card_fiberwise (f := cycleEdges) (s := S) (t := cycleGraphs C)
    (fun r hr => Finset.mem_image_of_mem _ hr)
  have h2 : ∀ E ∈ cycleGraphs C, (S.filter (fun r => cycleEdges r = E)).card = 2 := by
    intro E hE
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hE
    have hr' : RingOrder C r := (Finset.mem_filter.mp hr).2
    have hset : S.filter (fun r' => cycleEdges r' = cycleEdges r) = {r, revRing r} := by
      ext r'
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hr'', he⟩; exact ringOrder_eq_of_edges hC hr'' hr' he
      · rintro (rfl | rfl)
        · exact ⟨hr', rfl⟩
        · exact ⟨revRing_ringOrder hC hr', cycleEdges_revRing hC r⟩
    rw [hset, Finset.card_pair (revRing_ne hC hr').symm]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul] at hfib
  have hS : S.card = Nat.factorial (C.card - 1) := ringOrder_card C hC
  omega

def cycleOffset (C : W n) (E : Finset (W n)) (s : W n) : Prop :=
  s = ∅ ∨ (∃ i ∈ C, s = {i}) ∨ s ∈ E

noncomputable def cyclePiece (C c : W n) (E : Finset (W n)) : Finset (W n) :=
  Finset.univ.filter (fun x => cycleOffset C E (geomDelta x c))

lemma geomDelta_flip (i : Fin n) (x c : W n) :
    geomDelta (flipBit i x) c = flipBit i (geomDelta x c) := by
  simp only [geomDelta, flipBit, symmDiff_assoc, symmDiff_comm {i} c]

lemma cycleGraphs_props {C : W n} {E : Finset (W n)} (hC : 3 ≤ C.card) (hE : E ∈ cycleGraphs C) :
    (∀ s ∈ E, s.card = 2 ∧ s ⊆ C) ∧ E.card = C.card ∧
    ∃ r : Fin C.card → Fin n, RingOrder C r ∧ E = cycleEdges r := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hE
  have hro : RingOrder C r := (Finset.mem_filter.mp hr).2
  have hpair_inj : Function.Injective (fun h : Fin C.card => ({r h, r (cycNext h)} : W n)) := by
    intro a b e
    dsimp only at e
    have hm : r a ∈ ({r b, r (cycNext b)} : W n) := by rw [← e]; simp
    rcases Finset.mem_insert.mp hm with h | h
    · exact hro.1 h
    · have ab : a = cycNext b := hro.1 (Finset.mem_singleton.mp h)
      have hh : r (cycNext a) ∈ ({r b, r (cycNext b)} : W n) := by rw [← e]; simp
      have nb : cycNext a ≠ cycNext b := fun en =>
        cycNext_ne hC b (ab.symm.trans (cycNext_injective hC en))
      have cb : cycNext a = b := hro.1 (by
        rcases Finset.mem_insert.mp hh with h1 | h1
        · exact h1
        · exact absurd (hro.1 (Finset.mem_singleton.mp h1)) nb)
      exact absurd ((congrArg cycNext ab).symm.trans cb) (cycNext_twice_ne hC b)
  refine ⟨?_, ?_, r, hro, rfl⟩
  · intro s hs; obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨Finset.card_pair (fun e => cycNext_ne hC h (hro.1 e).symm), fun z hz => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (hro.2.1 _).mpr ⟨_, rfl⟩
    · rw [Finset.mem_singleton.mp hz]; exact (hro.2.1 _).mpr ⟨_, rfl⟩
  · simp [cycleEdges, Finset.card_image_of_injective _ hpair_inj]

lemma cyclePiece_subset {C c : W n} {E : Finset (W n)} (hC : 3 ≤ C.card) (hE : E ∈ cycleGraphs C)
    (hc : c ∈ C.powerset) : cyclePiece C c E ⊆ C.powerset := by
  have hEc := (cycleGraphs_props hC hE).1
  intro x hx; rw [Finset.mem_powerset]
  have hcC : c ⊆ C := Finset.mem_powerset.mp hc
  have hdx : geomDelta x c ⊆ C := by
    rcases (Finset.mem_filter.mp hx).2 with e | ⟨i, hi, e⟩ | hs
    · simp [e]
    · simp [e, hi]
    · exact (hEc _ hs).2
  intro z hz
  by_cases hzc : z ∈ c
  · exact hcC hzc
  · exact hdx (by simp [geomDelta, Finset.mem_symmDiff, hz, hzc])

lemma cyclePiece_card {C c : W n} {E : Finset (W n)} (hC : 3 ≤ C.card) (hE : E ∈ cycleGraphs C) :
    (cyclePiece C c E).card = 2 * C.card + 1 := by
  have hprops := cycleGraphs_props hC hE
  let S := C.image (fun i => ({i} : W n))
  let T : Finset (W n) := insert ∅ (S ∪ E)
  have form (s : W n) : s ∈ T ↔ cycleOffset C E s := by
    simp only [T, S, cycleOffset, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩ | hs)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inr hs)
    · rintro (rfl | ⟨i, hi, rfl⟩ | hs)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inr hs)
  have eq : cyclePiece C c E = T.image (fun s => geomDelta s c) := by
    ext x
    simp only [cyclePiece, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, form]
    exact ⟨fun hx => ⟨geomDelta x c, hx, geomDelta_cancel x c⟩,
      fun ⟨y, hy, hyx⟩ => hyx ▸ by simpa only [geomDelta_cancel] using hy⟩
  have cs : S.card = C.card := Finset.card_image_of_injective _ (fun _ _ e => Finset.singleton_inj.mp e)
  have memS {s : W n} (hs : s ∈ S) : s.card = 1 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs; simp
  have dis : Disjoint S E := Finset.disjoint_left.mpr (fun s hs he => by
    have := memS hs; have := (hprops.1 s he).1; omega)
  have emp : (∅ : W n) ∉ S ∪ E := fun h => by
    rcases Finset.mem_union.mp h with h | h
    · simpa using memS h
    · have := (hprops.1 _ h).1; simp at this
  rw [eq, Finset.card_image_of_injective _ (fun x y e => by
    simpa only [geomDelta_cancel] using congrArg (fun t => geomDelta t c) e)]
  change (insert ∅ (S ∪ E)).card = _
  rw [Finset.card_insert_of_notMem emp, Finset.card_union_of_disjoint dis, cs, hprops.2.1]
  omega

lemma cycleOffset_card_le {C : W n} {E : Finset (W n)} {s : W n} (hC : 3 ≤ C.card) (hE : E ∈ cycleGraphs C)
    (hs : cycleOffset C E s) : s.card ≤ 2 ∧ s ⊆ C := by
  rcases hs with rfl | ⟨i, hi, rfl⟩ | hs
  · simp
  · simp [hi]
  · exact ⟨(cycleGraphs_props hC hE).1 s hs |>.1.le, (cycleGraphs_props hC hE).1 s hs |>.2⟩

lemma cyclePiece_hasSq_iff {C : W n} {E : Finset (W n)} (hC : 3 ≤ C.card) (hE : E ∈ cycleGraphs C)
    (c : W n) {u v : Fin n} (huv : u ≠ v) :
    HasSq (ind (cyclePiece C c E)) u v ↔ ({u, v} : W n) ∈ E := by
  have hEc := (cycleGraphs_props hC hE).1
  have mem_iff {z : W n} : 0 < ind (cyclePiece C c E) z ↔ cycleOffset C E (geomDelta z c) := by
    simp only [ind, cyclePiece, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h <;> simp [h]
  constructor
  · rintro ⟨x, hsq⟩
    let s := geomDelta x c
    let y1 := if u ∈ s then flipBit u x else x
    have hsq1 : FullSq (ind (cyclePiece C c E)) u v y1 := by
      dsimp [y1]; split_ifs
      · exact fullSq_swap (fullSq_rotate (fullSq_swap hsq))
      · exact hsq
    let y := if v ∈ geomDelta y1 c then flipBit v y1 else y1
    have hsqy : FullSq (ind (cyclePiece C c E)) u v y := by
      dsimp [y]; split_ifs
      · exact fullSq_rotate hsq1
      · exact hsq1
    have hu_y : u ∉ geomDelta y c := by
      have hu1 : u ∉ geomDelta y1 c := by
        dsimp [y1]; split_ifs with hu
        · dsimp [s] at hu; rw [geomDelta_flip]; simp [flip_mem, hu]
        · exact hu
      dsimp [y]; split_ifs with hv
      · rw [geomDelta_flip]; simp [flip_mem, huv, hu1]
      · exact hu1
    have hv_y : v ∉ geomDelta y c := by
      dsimp [y]; split_ifs with hv
      · rw [geomDelta_flip]; simp [flip_mem, hv]
      · exact hv
    let sy := geomDelta y c
    have hsy := (cycleOffset_card_le hC hE (mem_iff.mp hsqy.1)).1
    have h4 := mem_iff.mp hsqy.2.2.2
    have heq : geomDelta (flipBit u (flipBit v y)) c = sy ∪ {u, v} := by
      rw [geomDelta_flip, geomDelta_flip]
      ext z; simp only [flip_mem, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      by_cases zu : z = u <;> by_cases zv : z = v <;> simp_all [sy]
    rw [heq] at h4
    have hdis : Disjoint sy ({u, v} : W n) := Finset.disjoint_right.mpr (fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hu_y
      · rw [Finset.mem_singleton.mp hz]; exact hv_y)
    have hc4 := (cycleOffset_card_le hC hE h4).1
    rw [Finset.card_union_of_disjoint hdis, Finset.card_pair huv] at hc4
    have hsy0 : sy = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hsy0, Finset.empty_union] at h4
    rcases h4 with he | ⟨i, _, he⟩ | he
    · have : ({u, v} : W n).card = 0 := he ▸ rfl; simp [Finset.card_pair huv] at this
    · have : ({u, v} : W n).card = 1 := he ▸ rfl; simp [Finset.card_pair huv] at this
    · exact he
  · intro huvE
    have hsub := (cycleGraphs_props hC hE).1 _ huvE
    have huC : u ∈ C := hsub.2 (by simp)
    have hvC : v ∈ C := hsub.2 (by simp)
    refine ⟨c, mem_iff.mpr (Or.inl (symmDiff_self c)), ?_, ?_, ?_⟩
    · rw [mem_iff, geomDelta_flip, show geomDelta c c = ∅ from symmDiff_self c, flip_of_low (by simp)]
      exact Or.inr (Or.inl ⟨u, huC, rfl⟩)
    · rw [mem_iff, geomDelta_flip, show geomDelta c c = ∅ from symmDiff_self c, flip_of_low (by simp)]
      exact Or.inr (Or.inl ⟨v, hvC, rfl⟩)
    · rw [mem_iff, geomDelta_flip, geomDelta_flip, show geomDelta c c = ∅ from symmDiff_self c,
        flip_of_low (by simp [flip_mem, huv]), flip_of_low (by simp)]
      exact Or.inr (Or.inr huvE)

lemma cyclePiece_pairs {C : W n} {E : Finset (W n)} (hC : 3 ≤ C.card) (hE : E ∈ cycleGraphs C)
    (c : W n) {i : Fin n} (hi : i ∈ C) :
    3 ≤ pairs (ind (cyclePiece C c E)) i := by
  obtain ⟨r, hro, rfl⟩ := (cycleGraphs_props hC hE).2.2
  obtain ⟨h, rfl⟩ := (hro.2.1 i).mp hi
  let prev : Fin C.card := ⟨(h.val + C.card - 1) % C.card, Nat.mod_lt _ (by omega)⟩
  let next : Fin C.card := cycNext h
  have hcp : cycNext prev = h := Fin.ext (by
    change ((h.val + C.card - 1) % C.card + 1) % C.card = h.val
    by_cases h0 : h.val = 0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : C.card - 1 < C.card),
        Nat.sub_add_cancel (by omega), Nat.mod_self]
    · rw [show h.val + C.card - 1 = (h.val - 1) + C.card by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : h.val - 1 < C.card),
        Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), Nat.mod_eq_of_lt h.isLt])
  have hp_ne : r prev ≠ r h := fun e => cycNext_ne hC prev (hro.1 (e.trans (congrArg r hcp.symm)).symm)
  have hn_ne : r next ≠ r h := fun e => cycNext_ne hC h (hro.1 e)
  have hpn : r prev ≠ r next := fun e => by
    have h1 : prev = next := hro.1 e
    rw [show next = cycNext (cycNext prev) by dsimp [next]; rw [hcp]] at h1
    exact cycNext_twice_ne hC prev h1.symm
  let S : Finset (W n) := {∅, {r prev}, {r next}}
  have hS3 : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by intro e; exact hpn (Finset.singleton_inj.mp e))]
  let T := S.image (fun s => geomDelta s (c.erase (r h)))
  have hT3 : T.card = 3 := (Finset.card_image_of_injective _ (fun x y e => by
    simpa only [geomDelta_cancel] using congrArg (fun z => geomDelta z (c.erase (r h))) e)).trans hS3
  have hsub : T ⊆ doubled (ind (cyclePiece C c (cycleEdges r))) (r h) := by
    intro x hx; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    have hrn : r h ∉ s := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> simp [hp_ne.symm, hn_ne.symm]
    have hlo : r h ∉ geomDelta s (c.erase (r h)) := by simp [geomDelta, Finset.mem_symmDiff, hrn]
    have hpos_pair {t : W n} (ht : t = ∅ ∨ t = {r prev} ∨ t = {r next}) :
        cycleOffset C (cycleEdges r) t ∧ cycleOffset C (cycleEdges r) (t ∆ {r h}) := by
      rcases ht with rfl | rfl | rfl
      · refine ⟨Or.inl rfl, Or.inr (Or.inl ⟨r h, hi, by simp⟩)⟩
      · refine ⟨Or.inr (Or.inl ⟨r prev, (hro.2.1 _).mpr ⟨_, rfl⟩, rfl⟩),
          Or.inr (Or.inr (Finset.mem_image.mpr ⟨prev, Finset.mem_univ _, by
            rw [hcp, Finset.symmDiff_eq_union (by simp [hp_ne])]; rfl⟩))⟩
      · refine ⟨Or.inr (Or.inl ⟨r next, (hro.2.1 _).mpr ⟨_, rfl⟩, rfl⟩),
          Or.inr (Or.inr (Finset.mem_image.mpr ⟨h, Finset.mem_univ _, by
            rw [Finset.symmDiff_eq_union (by simp [hn_ne]), Finset.pair_comm]; rfl⟩))⟩
    obtain ⟨h0, h1⟩ := hpos_pair (by simpa [S] using hs)
    have hc_eq : c.erase (r h) ∆ c = if r h ∈ c then {r h} else ∅ := by
      ext z; by_cases hzc : z = r h <;> simp only [Finset.mem_symmDiff, Finset.mem_erase, ne_eq] <;>
        by_cases hmc : r h ∈ c <;> simp [hzc, hmc]
    have hd0 : geomDelta (geomDelta s (c.erase (r h))) c = if r h ∈ c then s ∆ {r h} else s := by
      unfold geomDelta; rw [symmDiff_assoc, hc_eq]; split_ifs <;> simp
    have hd1 : geomDelta (flipBit (r h) (geomDelta s (c.erase (r h)))) c = if r h ∈ c then s else s ∆ {r h} := by
      rw [geomDelta_flip, hd0]; unfold flipBit; split_ifs
      · exact symmDiff_symmDiff_cancel_right {r h} s
      · rfl
    refine doubled_mem.mpr ⟨hlo, ?_, ?_⟩
    · simp only [ind, cyclePiece, Finset.mem_filter, Finset.mem_univ, true_and, hd0]
      split_ifs with hmc <;> [simp [h1]; simp [h0]]
    · simp only [ind, cyclePiece, Finset.mem_filter, Finset.mem_univ, true_and, hd1]
      split_ifs with hmc <;> [simp [h0]; simp [h1]]
  have h1 : ∀ x, ind (cyclePiece C c (cycleEdges r)) x ≤ 1 := fun x => by unfold ind; split_ifs <;> omega
  rw [← doubled_card h1]; exact hT3 ▸ Finset.card_le_card hsub

lemma cyclePiece_hasFlip {C : W n} {E : Finset (W n)} (hC : 3 ≤ C.card) (hE : E ∈ cycleGraphs C)
    (c : W n) {x : W n} (hx : x ∈ cyclePiece C c E) :
    ∃ i ∈ C, flipBit i x ∈ cyclePiece C c E := by
  have hEc := (cycleGraphs_props hC hE).1
  have hdx : cycleOffset C E (geomDelta x c) := (Finset.mem_filter.mp hx).2
  rcases hdx with he | ⟨i, hi, he⟩ | hs
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    refine ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [geomDelta_flip, he, flip_of_low (by simp)]
    exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
  · refine ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [geomDelta_flip, he, show flipBit i {i} = ∅ from by ext z; simp [flip_mem]]
    exact Or.inl rfl
  · obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp (hEc _ hs).1
    have huC : u ∈ C := (hEc _ hs).2 (by rw [huv_eq]; simp)
    have hvC : v ∈ C := (hEc _ hs).2 (by rw [huv_eq]; simp)
    refine ⟨u, huC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [geomDelta_flip, huv_eq]
    have hfv : flipBit u ({u, v} : W n) = {v} := by
      ext z; by_cases zu : z = u <;> by_cases zv : z = v <;> simp [flip_mem, zu, zv, huv, huv.symm]
    rw [hfv]; exact Or.inr (Or.inl ⟨v, hvC, rfl⟩)

lemma cyclePiece_inj {C : W n} (hC : 3 ≤ C.card) {c1 c2 : W n} {E1 E2 : Finset (W n)}
    (hE1 : E1 ∈ cycleGraphs C) (hE2 : E2 ∈ cycleGraphs C)
    (he : cyclePiece C c1 E1 = cyclePiece C c2 E2) :
    c1 = c2 ∧ E1 = E2 := by
  have subE : ∀ {A B : Finset (W n)} {ca cb : W n}, A ∈ cycleGraphs C → B ∈ cycleGraphs C →
      cyclePiece C ca A = cyclePiece C cb B → A ⊆ B := by
    intro A B ca cb hA hB hab s hs
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp ((cycleGraphs_props hC hA).1 s hs).1
    have hsq := (cyclePiece_hasSq_iff hC hA ca huv).mpr hs
    rw [hab] at hsq
    exact (cyclePiece_hasSq_iff hC hB cb huv).mp hsq
  have hEeq : E1 = E2 := Finset.Subset.antisymm (subE hE1 hE2 he) (subE hE2 hE1 he.symm)
  subst hEeq
  refine ⟨?_, rfl⟩
  have hc2_in : c2 ∈ cyclePiece C c1 E1 := by
    rw [he]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (symmDiff_self c2)⟩
  have hd : cycleOffset C E1 (geomDelta c2 c1) := (Finset.mem_filter.mp hc2_in).2
  rcases hd with h0 | ⟨i, hi, h1⟩ | h2
  · have hcc : geomDelta (geomDelta c2 c1) c1 = c2 := geomDelta_cancel c2 c1
    rw [h0, geomDelta_empty] at hcc; exact hcc
  · exfalso
    obtain ⟨r, hro, rfl⟩ := (cycleGraphs_props hC hE1).2.2
    obtain ⟨h, rfl⟩ := (hro.2.1 i).mp hi
    let e : W n := {r (cycNext h), r (cycNext (cycNext h))}
    have he_mem : e ∈ cycleEdges r := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hri : r h ∉ e := by
      simp only [e, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun ee => cycNext_ne hC h (hro.1 ee).symm, fun ee => cycNext_twice_ne hC h (hro.1 ee).symm⟩
    have hx1 : geomDelta e c1 ∈ cyclePiece C c1 (cycleEdges r) := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [geomDelta_cancel]; exact Or.inr (Or.inr he_mem)⟩
    rw [he] at hx1
    have hx2 : geomDelta (geomDelta e c1) c2 = insert (r h) e := by
      have hc21 : c1 ∆ c2 = {r h} := by simpa only [geomDelta, symmDiff_comm] using h1
      change (e ∆ c1) ∆ c2 = _
      rw [symmDiff_assoc, hc21]; exact flip_of_low hri
    have hcard := (cycleOffset_card_le hC hE1 (hx2 ▸ (Finset.mem_filter.mp hx1).2)).1
    have he2 := (cycleGraphs_props hC hE1).1 e he_mem
    rw [Finset.card_insert_of_notMem hri, he2.1] at hcard; omega
  · exfalso
    have h2c := (cycleGraphs_props hC hE1).1 _ h2
    have hk : ∃ k ∈ C, k ∉ geomDelta c2 c1 := by
      by_contra hall; push Not at hall
      have := Finset.card_le_card (fun z hz => hall z hz)
      omega
    obtain ⟨k, hkC, hkd⟩ := hk
    have hx1 : geomDelta ({k} : W n) c1 ∈ cyclePiece C c1 E1 := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [geomDelta_cancel]; exact Or.inr (Or.inl ⟨k, hkC, rfl⟩)⟩
    rw [he] at hx1
    have hx2 : geomDelta (geomDelta ({k} : W n) c1) c2 = insert k (geomDelta c2 c1) := by
      have hc21 : c1 ∆ c2 = geomDelta c2 c1 := symmDiff_comm c1 c2
      change ({k} ∆ c1) ∆ c2 = _
      rw [symmDiff_assoc, hc21, symmDiff_comm, ← flip_of_low hkd]; rfl
    have hcard := (cycleOffset_card_le hC hE1 (hx2 ▸ (Finset.mem_filter.mp hx1).2)).1
    rw [Finset.card_insert_of_notMem hkd, h2c.1] at hcard; omega

noncomputable def cyclePieces (C : W n) : Finset (Finset (W n)) :=
  (C.powerset ×ˢ cycleGraphs C).image (fun p => cyclePiece C p.1 p.2)

lemma mem_cyclePieces (C : W n) (Q : Finset (W n)) :
    Q ∈ cyclePieces C ↔ ∃ c ∈ C.powerset, ∃ E ∈ cycleGraphs C, Q = cyclePiece C c E := by
  simp only [cyclePieces, Finset.mem_image, Finset.mem_product]
  exact ⟨fun ⟨⟨c, E⟩, ⟨hc, hE⟩, e⟩ => ⟨c, hc, E, hE, e.symm⟩,
    fun ⟨c, hc, E, hE, e⟩ => ⟨(c, E), ⟨hc, hE⟩, e.symm⟩⟩

lemma cyclePieces_card (C : W n) (hC : 3 ≤ C.card) :
    (cyclePieces C).card = 2 ^ C.card * (Nat.factorial (C.card - 1) / 2) := by
  have hinj : ∀ p1 ∈ C.powerset ×ˢ cycleGraphs C, ∀ p2 ∈ C.powerset ×ˢ cycleGraphs C,
      cyclePiece C p1.1 p1.2 = cyclePiece C p2.1 p2.2 → p1 = p2 := by
    rintro ⟨c1, E1⟩ hp1 ⟨c2, E2⟩ hp2 e
    obtain ⟨hc, hE⟩ := cyclePiece_inj hC (Finset.mem_product.mp hp1).2 (Finset.mem_product.mp hp2).2 e
    subst hc; subst hE; rfl
  rw [cyclePieces, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_powerset,
    cycleGraphs_card C hC]

private lemma one_step_zero {ι : Type*} [Fintype ι] (succ : ι ≃ ι) (f : ι → Int) (p : ι)
    (hf : ∀ i, i ≠ p → f (succ i) = f i) : f (succ p) = f p := by
  have e : (∑ i, (f (succ i) - f i)) = 0 := by
    rw [Finset.sum_sub_distrib, succ.sum_comp f, sub_self]
  have h := Finset.sum_eq_single p (s := (Finset.univ : Finset ι))
    (f := fun i => f (succ i) - f i) (fun i _ ne => sub_eq_zero.mpr (hf i ne)) (by simp)
  omega

private lemma corners_succ_equal {l : Nat} (hn : 3 ≤ l) {ring : Fin l → Fin n}
    (ir : Function.Injective ring) (center : Fin l → W n)
    (step : ∀ i, center (cycNext i) = center i ∨
      center (cycNext i) = flipBit (ring (cycNext i)) (center i)) :
    ∀ i, center (cycNext i) = center i := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 3 := ⟨l - 3, by omega⟩
  let succ : Fin (m + 3) ≃ Fin (m + 3) := Equiv.addRight 1
  have su (i : Fin (m + 3)) : succ i = cycNext i := (cycNext_eq i).symm
  intro i; ext k
  let f : Fin (m + 3) → Int := fun j => if k ∈ center j then 1 else 0
  have hu (j : Fin (m + 3)) (ne : k ≠ ring (succ j)) : f (succ j) = f j := by
    have st := step j; rw [← su] at st
    rcases st with h | h <;> simp [f, h, flip_mem, ne]
  have e : f (succ i) = f i := by
    by_cases ne : k = ring (succ i)
    · refine one_step_zero succ f i (fun j nj => hu j (fun e => nj (succ.injective (ir (e.symm.trans ne)))))
    · exact hu i ne
  rw [su] at e
  by_cases h : k ∈ center (cycNext i) <;> by_cases h' : k ∈ center i <;> simp_all [f]

private lemma corners_constant {l : Nat} (hn : 3 ≤ l) (center : Fin l → W n)
    (step : ∀ i, center (cycNext i) = center i) (i : Fin l) :
    center i = center ⟨0, by omega⟩ := by
  have h (j : Nat) : ∀ hj : j < l, center ⟨j, hj⟩ = center ⟨0, by omega⟩ := by
    induction j with
    | zero => intro hj; rfl
    | succ j ih =>
      intro hj; let q : Fin l := ⟨j, by omega⟩
      have e : cycNext q = ⟨j + 1, hj⟩ := Fin.ext (by change (j + 1) % l = j + 1; exact Nat.mod_eq_of_lt hj)
      rw [← e, step]; exact ih q.isLt
  exact h i.val i.isLt

private def AxisPoint (i : Fin n) (x y : W n) : Prop := y = x ∨ y = flipBit i x
private lemma axisPoint_symm {i : Fin n} {x y : W n} (h : AxisPoint i x y) : AxisPoint i y x :=
  h.elim (fun e => Or.inl e.symm) (fun e => Or.inr (e ▸ (flip_self i x).symm))
private lemma axisPoint_trans {i : Fin n} {x y z : W n} (h : AxisPoint i x y) (g : AxisPoint i y z) :
    AxisPoint i x z := by
  rcases h with rfl | rfl; exact g; rcases g with rfl | rfl; exact Or.inr rfl; exact Or.inl (flip_self i x)

private lemma fullSq_low_edge {w : W n → Nat} {i j : Fin n} {x : W n}
    (ne : i ≠ j) (h : FullSq w i j x) :
    ∃ p, AxisPoint j x p ∧ p ∈ doubled w j ∧ flipBit i p ∈ doubled w j := by
  have low {p : W n} (lo : j ∉ p) (hp : FullSq w i j p) : p ∈ doubled w j ∧ flipBit i p ∈ doubled w j :=
    ⟨doubled_mem.mpr ⟨lo, hp.1, hp.2.2.1⟩, doubled_mem.mpr ⟨by simp [flip_mem, ne.symm, lo], hp.2.1,
      by simpa only [flip_comm j i p] using hp.2.2.2⟩⟩
  by_cases hit : j ∈ x
  · exact ⟨flipBit j x, Or.inr rfl, low (by simp [flip_mem, hit]) (fullSq_rotate h)⟩
  · exact ⟨x, Or.inl rfl, low hit h⟩

private lemma three_path_root {S : Finset (W n)} {a b : Fin n} {r u : W n}
    (ne : a ≠ b) (shape : S = {r, flipBit a r, flipBit b r})
    (hu : u ∈ S) (hv : flipBit a u ∈ S) : r = u ∨ r = flipBit a u := by
  rw [shape] at hu hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with e | e | e
  · exact Or.inl e.symm
  · exact Or.inr (by rw [e, flip_self])
  · rw [e] at hv
    rcases hv with h | h | h
    · exact (flip_two_ne_self ne _ h).elim
    · exact (flip_two_ne ne _ _ h).elim
    · exact (flip_two_ne ne _ _ h).elim

private lemma swap_edge_order {i j : Fin n} {x p r : W n}
    (hp : AxisPoint j x p) (hr : AxisPoint i p r) : ∃ a, AxisPoint i x a ∧ AxisPoint j a r := by
  rcases hp with rfl | rfl; exact ⟨r, hr, Or.inl rfl⟩
  rcases hr with rfl | rfl; exact ⟨x, Or.inl rfl, Or.inr rfl⟩
  exact ⟨flipBit i x, Or.inr rfl, Or.inr (flip_comm i j x)⟩

private lemma squares_shared_edge {w : W n → Nat} {i j k : Fin n} {x y : W n}
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (card : (doubled w j).card = 3)
    (hx : FullSq w i j x) (hy : FullSq w j k y) :
    ∃ r, (∃ a, AxisPoint i x a ∧ AxisPoint j a r) ∧ (∃ b, AxisPoint k y b ∧ AxisPoint j b r) := by
  obtain ⟨p, hp, pm, pf⟩ := fullSq_low_edge ij hx
  obtain ⟨q, hq, qm, qf⟩ := fullSq_low_edge jk.symm (fullSq_swap hy)
  obtain ⟨r, shape⟩ := three_path card ik pm pf qm qf
  have shape' : doubled w j = {r, flipBit k r, flipBit i r} := by
    rw [shape]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  exact ⟨r, swap_edge_order hp (three_path_root ik shape pm pf),
    swap_edge_order hq (three_path_root ik.symm shape' qm qf)⟩

private lemma square_corner_join {w : W n → Nat} {i j : Fin n} {x p q : W n}
    (hx : FullSq w i j x) (left : ∃ b, AxisPoint j x b ∧ AxisPoint i b p)
    (right : ∃ a, AxisPoint i x a ∧ AxisPoint j a q) :
    ∃ c, FullSq w i j c ∧ AxisPoint i p c ∧ AxisPoint j q c := by
  obtain ⟨b, hb, hp⟩ := left; obtain ⟨a, ha, hq⟩ := right
  have fb : FullSq w i j b := hb.elim (fun e => e ▸ hx) (fun e => e ▸ fullSq_rotate hx)
  rcases ha with rfl | rfl
  · exact ⟨b, fb, axisPoint_symm hp, axisPoint_trans (axisPoint_symm hq) hb⟩
  · have hb' : AxisPoint j (flipBit i x) (flipBit i b) :=
      hb.elim (fun e => Or.inl (congrArg (flipBit i) e)) (fun e => Or.inr ((congrArg (flipBit i) e).trans (flip_comm i j x)))
    exact ⟨flipBit i b, fullSq_swap (fullSq_rotate (fullSq_swap fb)),
      axisPoint_trans (axisPoint_symm hp) (Or.inr rfl), axisPoint_trans (axisPoint_symm hq) hb'⟩

lemma ring_centers {l : Nat} {w : W n → Nat} (one : ∀ x, w x ≤ 1)
    {ring : Fin l → Fin n} (pc : ∀ h, pairs w (ring h) = 3) (ir : Function.Injective ring)
    (hl : 3 ≤ l) (hs : ∀ h, HasSq w (ring h) (ring (cycNext h))) :
    ∃ c, ∀ h, FullSq w (ring h) (ring (cycNext h)) c := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 3 := ⟨l - 3, by omega⟩
  let next : Fin (m + 3) ≃ Fin (m + 3) := Equiv.addRight 1
  have su (h : Fin (m + 3)) : next h = cycNext h := (cycNext_eq h).symm
  have sq (h : Fin (m + 3)) : ∃ x, FullSq w (ring h) (ring (next h)) x := by rw [su]; exact hs h
  choose base hbase using sq
  have sharedExists (h : Fin (m + 3)) :
      ∃ r, (∃ a, AxisPoint (ring h) (base h) a ∧ AxisPoint (ring (next h)) a r) ∧
        (∃ b, AxisPoint (ring (next (next h))) (base (next h)) b ∧ AxisPoint (ring (next h)) b r) :=
    squares_shared_edge (fun e => cycNext_ne hl h (by have he := ir e; rw [← su]; exact he.symm))
      (fun e => cycNext_ne hl (next h) (by have he := ir e; rw [← su]; exact he.symm))
      (fun e => cycNext_twice_ne hl h (by have he := ir e; rw [← su, ← su]; exact he.symm))
      ((doubled_card one _).trans (pc (next h))) (hbase h) (hbase (next h))
  choose shared hshared using sharedExists
  have cornerExists (h : Fin (m + 3)) :
      ∃ c, FullSq w (ring h) (ring (next h)) c ∧
        AxisPoint (ring h) (shared (next.symm h)) c ∧ AxisPoint (ring (next h)) (shared h) c := by
    have p := (hshared (next.symm h)).2; rw [next.apply_symm_apply] at p
    exact square_corner_join (hbase h) p (hshared h).1
  choose center hc using cornerExists
  have step (h : Fin (m + 3)) : center (cycNext h) = center h ∨
      center (cycNext h) = flipBit (ring (cycNext h)) (center h) := by
    rw [← su]; have p := (hc (next h)).2.1; rw [next.symm_apply_apply] at p
    exact axisPoint_trans (axisPoint_symm (hc h).2.2) p
  refine ⟨center ⟨0, by omega⟩, fun h => ?_⟩
  rw [← corners_constant hl center (corners_succ_equal hl ir center step) h, ← su]; exact (hc h).1

lemma cyclePiece_of_cycle {C : W n} (hC : 3 ≤ C.card) {ring : Fin C.card → Fin n}
    (ir : Function.Injective ring) (cover : ∀ i, i ∈ C ↔ ∃ h, ring h = i)
    {w : W n → Nat} (one : ∀ x, w x ≤ 1) (pc : ∀ h, pairs w (ring h) = 3)
    (hs : ∀ h, HasSq w (ring h) (ring (cycNext h))) :
    ∃ c ∈ C.powerset, ∃ E ∈ cycleGraphs C, ∃ bg_ext : W n,
      Disjoint bg_ext C ∧ ∀ x ∈ cyclePiece C c E, 0 < w (x ∪ bg_ext) := by
  obtain ⟨c0, hsq⟩ := ring_centers one pc ir hC hs
  let v0 := C.min' (Finset.card_pos.mp (by omega))
  obtain ⟨h0, hh0⟩ := (cover v0).mp (Finset.min'_mem C (Finset.card_pos.mp (by omega)))
  let shift (k : Fin C.card) : Fin C.card := ⟨(h0.val + k.val) % C.card, Nat.mod_lt _ (by omega)⟩
  let r : Fin C.card → Fin n := fun k => ring (shift k)
  have hsh_inj : Function.Injective shift := fun a b e => by
    have hv := congrArg Fin.val e; dsimp only [shift] at hv
    have e' : ((h0.val + a.val : Nat) : ZMod C.card) = ((h0.val + b.val : Nat) : ZMod C.card) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by simpa [Nat.ModEq] using hv)
    push_cast at e'
    have eqz := add_left_cancel e'
    have mod := (ZMod.natCast_eq_natCast_iff _ _ _).mp eqz
    rw [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at mod
    exact Fin.ext mod
  have hro : RingOrder C r := by
    refine ⟨ir.comp hsh_inj, fun i => (cover i).trans ⟨fun ⟨h, hh⟩ => ?_, fun ⟨k, hk⟩ => ⟨_, hk⟩⟩, ?_⟩
    · refine ⟨⟨(h.val + (C.card - h0.val)) % C.card, Nat.mod_lt _ (by omega)⟩, ?_⟩
      let idx : Fin C.card := ⟨(h.val + (C.card - h0.val)) % C.card, Nat.mod_lt _ (by omega)⟩
      have hsub : shift idx = h := Fin.ext (by
        dsimp [shift, idx]
        rw [Nat.add_mod_mod, show h0.val + (h.val + (C.card - h0.val)) = h.val + C.card by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h.isLt])
      change ring (shift idx) = i
      rw [hsub, hh]
    · intro _; dsimp only [r, shift]; simp [Nat.mod_eq_of_lt (by omega : h0.val < C.card), hh0]; rfl
  have hsh_next (k : Fin C.card) : shift (cycNext k) = cycNext (shift k) := Fin.ext (by
    dsimp only [shift, cycNext]
    rw [Nat.add_mod_mod, Nat.mod_add_mod, add_assoc])
  have hEeq : cycleEdges r = cycleEdges ring := by
    ext e; simp only [cycleEdges, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨shift k, by simp [r, hsh_next]⟩
    · rintro ⟨h, rfl⟩
      let idx : Fin C.card := ⟨(h.val + (C.card - h0.val)) % C.card, Nat.mod_lt _ (by omega)⟩
      refine ⟨idx, ?_⟩
      have hsub : shift idx = h := Fin.ext (by
        dsimp [shift, idx]; rw [Nat.add_mod_mod,
          show h0.val + (h.val + (C.card - h0.val)) = h.val + C.card by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h.isLt])
      dsimp [r]; rw [hsh_next, hsub]
  have hE : cycleEdges ring ∈ cycleGraphs C :=
    Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hro⟩, hEeq⟩
  let c := c0 ∩ C; let bg_ext := c0 \ C
  refine ⟨c, Finset.mem_powerset.mpr Finset.inter_subset_right, cycleEdges ring, hE,
    bg_ext, Finset.sdiff_disjoint, fun x hx => ?_⟩
  have hxC := cyclePiece_subset hC hE (Finset.mem_powerset.mpr Finset.inter_subset_right) hx
  have hx_eq : x ∪ bg_ext = x ∆ bg_ext :=
    (Finset.symmDiff_eq_union (Finset.disjoint_right.mpr (fun z hz1 hz2 =>
      Finset.disjoint_left.mp Finset.sdiff_disjoint hz1 (Finset.mem_powerset.mp hxC hz2)))).symm
  have hc0_eq : c ∆ bg_ext = c0 := by
    rw [Finset.symmDiff_eq_union (Finset.disjoint_left.mpr (fun z hz1 hz2 =>
      (Finset.mem_sdiff.mp hz2).2 (Finset.mem_inter.mp hz1).2))]
    ext z; by_cases hz : z ∈ C <;> simp [c, bg_ext, hz]
  have hd_eq : geomDelta (x ∪ bg_ext) c0 = geomDelta x c := by
    unfold geomDelta; rw [hx_eq, ← hc0_eq]
    ext z; simp only [Finset.mem_symmDiff]
    by_cases h1 : z ∈ x <;> by_cases h2 : z ∈ c <;> by_cases h3 : z ∈ bg_ext <;> simp [h1, h2, h3]
  have hoff : cycleOffset C (cycleEdges ring) (geomDelta (x ∪ bg_ext) c0) := by
    rw [hd_eq]; exact (Finset.mem_filter.mp hx).2
  have hshift := geomDelta_cancel (x ∪ bg_ext) c0
  rcases hoff with e | ⟨i, hi, e⟩ | hs'
  · rw [e, geomDelta_empty] at hshift; rw [← hshift]; exact (hsq ⟨0, by omega⟩).1
  · rw [e, geomDelta_single] at hshift
    obtain ⟨h, rfl⟩ := (cover i).mp hi
    rw [← hshift]; exact (hsq h).2.1
  · obtain ⟨h, _, he⟩ := Finset.mem_image.mp hs'
    have hne : ring h ≠ ring (cycNext h) := fun eq => cycNext_ne hC h (ir eq).symm
    rw [← he, geomDelta_pair c0 hne] at hshift
    rw [← hshift]; exact (hsq h).2.2.2

end CyclePiecesSection

section BipartiteTreeSection
open scoped BigOperators Classical

inductive ReachNone {α : Type*} (g : α → Option α) : α → Prop
  | root {j} : g j = none → ReachNone g j
  | step {j k} : g j = some k → ReachNone g k → ReachNone g j

def Good {α : Type*} (S : Finset α) (g : α → Option α) : Prop :=
  (∀ j ∉ S, g j = none) ∧ (∀ j ∈ S, g j = none ∨ ∃ k ∈ S, g j = some k) ∧
  ∀ j ∈ S, ReachNone g j

noncomputable def GoodFinset {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    Finset (α → Option α) :=
  Finset.univ.filter (Good S)

lemma good_empty {α : Type*} [Fintype α] [DecidableEq α] :
    GoodFinset (∅ : Finset α) = {fun _ => none} := by
  ext g
  simp only [GoodFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Good]
  constructor
  · rintro ⟨h1, _⟩; funext j; exact h1 j (Finset.notMem_empty j)
  · rintro rfl; exact ⟨fun _ _ => rfl, fun j hj => by simp at hj, fun j hj => by simp at hj⟩

lemma good_noneSet_nonempty {α : Type*} {S : Finset α} {g : α → Option α}
    (hg : Good S g) (hS : S.Nonempty) : (S.filter (fun j => g j = none)).Nonempty := by
  obtain ⟨j0, hj0⟩ := hS
  have aux : ∀ j, ReachNone g j → j ∈ S → (S.filter (fun x => g x = none)).Nonempty := by
    intro j hr hjS
    induction hr with
    | root h => exact ⟨_, Finset.mem_filter.mpr ⟨hjS, h⟩⟩
    | step h _ ih =>
      rcases hg.2.1 _ hjS with h0 | ⟨k, hkS, hk⟩
      · rw [h] at h0; cases h0
      · rw [h] at hk; cases hk; exact ih hkS
  exact aux j0 (hg.2.2 j0 hj0) hj0

private lemma good_fiber_sum {α : Type*} [Fintype α] [DecidableEq α]
    (S U : Finset α) (hU : U ⊆ S) (w : Option α → Nat) :
    let S' := S \ U
    let w' : Option α → Nat := fun x => match x with | none => ∑ u ∈ U, w (some u) | some k => w (some k)
    ∑ g ∈ (GoodFinset S).filter (fun g => S.filter (fun j => g j = none) = U), ∏ j ∈ S, w (g j) =
      w none ^ U.card * ∑ h ∈ GoodFinset S', ∏ j ∈ S', w' (h j) := by
  intro S' w'
  let FG := (GoodFinset S).filter (fun g => S.filter (fun j => g j = none) = U)
  let collapse : (α → Option α) → (α → Option α) := fun g j =>
    if j ∈ S' then match g j with | some k => if k ∈ S' then some k else none | none => none else none
  let lift (h : α → Option α) := { j : α // j ∈ S' ∧ h j = none } → { u : α // u ∈ U }
  let mkG (h : α → Option α) (φ : lift h) : α → Option α := fun j =>
    if hjS' : j ∈ S' then if hjh : h j = none then some (φ ⟨j, hjS', hjh⟩).1 else h j else none
  have hcol_good : ∀ g ∈ FG, collapse g ∈ GoodFinset S' := by
    intro g hg
    obtain ⟨hgG, hgU⟩ := Finset.mem_filter.mp hg
    have hgS := (Finset.mem_filter.mp hgG).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro j hj; dsimp [collapse]; rw [if_neg hj]
    · intro j hj; dsimp [collapse]; rw [if_pos hj]
      cases hgj : g j with
      | none => exact Or.inl rfl
      | some k => by_cases hk : k ∈ S' <;> simp [hk]
    · intro j hj
      have hjS : j ∈ S := (Finset.mem_sdiff.mp hj).1
      have aux : ∀ x, ReachNone g x → x ∈ S' → ReachNone (collapse g) x := by
        intro x hr hxS'
        induction hr with
        | root hx0 => exact ReachNone.root (by dsimp [collapse]; rw [if_pos hxS', hx0])
        | @step x' k hx _ ih =>
          rcases hgS.2.1 x' (Finset.mem_sdiff.mp hxS').1 with h0 | ⟨k', _, hk⟩
          · rw [hx] at h0; cases h0
          · rw [hx] at hk; cases hk
            by_cases hk' : k ∈ S'
            · exact ReachNone.step (by dsimp [collapse]; rw [if_pos hxS', hx]; simp [hk']) (ih hk')
            · exact ReachNone.root (by dsimp [collapse]; rw [if_pos hxS', hx]; simp [hk'])
      exact aux j (hgS.2.2 j hjS) hj
  have hmk_good : ∀ h ∈ GoodFinset S', ∀ φ : lift h, mkG h φ ∈ FG := by
    intro h hh φ
    have hhS := (Finset.mem_filter.mp hh).2
    have hgood : Good S (mkG h φ) := by
      refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · have hj' : j ∉ S' := fun e => hj (Finset.mem_sdiff.mp e).1
        dsimp [mkG]; rw [dif_neg hj']
      · by_cases hj' : j ∈ S'
        · dsimp [mkG]; rw [dif_pos hj']
          by_cases hjh : h j = none
          · rw [dif_pos hjh]; exact Or.inr ⟨_, hU (φ ⟨j, hj', hjh⟩).2, rfl⟩
          · rw [dif_neg hjh]
            rcases hhS.2.1 j hj' with h0 | ⟨k, hkS', hk⟩
            · exact absurd h0 hjh
            · rw [hk]; exact Or.inr ⟨k, (Finset.mem_sdiff.mp hkS').1, rfl⟩
        · dsimp [mkG]; rw [dif_neg hj']; exact Or.inl rfl
      · by_cases hj' : j ∈ S'
        · have aux : ∀ x, ReachNone h x → x ∈ S' → ReachNone (mkG h φ) x := by
            intro x hr hxS'
            induction hr with
            | @root x' hx0 =>
              have hu : (φ ⟨x', hxS', hx0⟩).1 ∈ U := (φ ⟨x', hxS', hx0⟩).2
              have hnu : (φ ⟨x', hxS', hx0⟩).1 ∉ S' := fun e => (Finset.mem_sdiff.mp e).2 hu
              exact ReachNone.step (by dsimp [mkG]; rw [dite_eq_left hxS', dite_eq_left hx0])
                (ReachNone.root (by dsimp [mkG]; rw [dite_eq_right hnu]))
            | @step x' k' hx _ ih =>
              rcases hhS.2.1 x' hxS' with h0 | ⟨k, hkS', hk⟩
              · rw [hx] at h0; cases h0
              · rw [hx] at hk; cases hk
                have hne : h x' ≠ none := by rw [hx]; simp
                exact ReachNone.step (by dsimp [mkG]; rw [dite_eq_left hxS', dite_eq_right hne, hx]) (ih hkS')
          exact aux j (hhS.2.2 j hj') hj'
        · exact ReachNone.root (by dsimp [mkG]; rw [dite_eq_right hj'])
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩, ?_⟩
    ext j; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hjS, h0⟩
      by_contra hjU
      have hj' : j ∈ S' := Finset.mem_sdiff.mpr ⟨hjS, hjU⟩
      dsimp [mkG] at h0; rw [dite_eq_left hj'] at h0
      by_cases hjh : h j = none
      · rw [dite_eq_left hjh] at h0; cases h0
      · rw [dite_eq_right hjh] at h0; exact hjh h0
    · intro hjU
      have hj' : j ∉ S' := fun e => (Finset.mem_sdiff.mp e).2 hjU
      exact ⟨hU hjU, by dsimp [mkG]; rw [dif_neg hj']⟩
  have hcol_mk : ∀ (h : {h // h ∈ GoodFinset S'}) (φ : lift h.1), collapse (mkG h.1 φ) = h.1 := by
    intro ⟨h, hh⟩ φ; funext j; have hhS := (Finset.mem_filter.mp hh).2
    dsimp [collapse, mkG]
    by_cases hj' : j ∈ S'
    · rw [if_pos hj', dif_pos hj']
      by_cases hjh : h j = none
      · rw [dif_pos hjh]; have hnu : (φ ⟨j, hj', hjh⟩).1 ∉ S' := fun e => (Finset.mem_sdiff.mp e).2 (φ _).2
        simp [hnu, hjh]
      · rw [dif_neg hjh]
        rcases hhS.2.1 j hj' with h0 | ⟨k, hkS', hk⟩
        · exact absurd h0 hjh
        · rw [hk]; simp [hkS']
    · rw [if_neg hj']; exact (hhS.1 j hj').symm
  let E := Σ h : {h // h ∈ GoodFinset S'}, lift h.1
  have hgk_fn : ∀ (g : α → Option α) (hg : g ∈ FG) (j : α), j ∈ S' → collapse g j = none →
      ∃ k, g j = some k ∧ k ∈ U := fun g hg j hjS' hjh => by
    have hgG := (Finset.mem_filter.mp hg).1; have hgU := (Finset.mem_filter.mp hg).2
    have hgS := (Finset.mem_filter.mp hgG).2
    have hjS := (Finset.mem_sdiff.mp hjS').1
    have hgn : g j ≠ none := fun e => (Finset.mem_sdiff.mp hjS').2 (hgU ▸ Finset.mem_filter.mpr ⟨hjS, e⟩)
    rcases hgS.2.1 j hjS with h0 | ⟨k, hkS, hk⟩
    · exact absurd h0 hgn
    · by_cases hkS' : k ∈ S'
      · exfalso; dsimp [collapse] at hjh; rw [if_pos hjS', hk] at hjh; dsimp only at hjh; rw [if_pos hkS'] at hjh; cases hjh
      · exact ⟨k, hk, by by_contra hkU; exact hkS' (Finset.mem_sdiff.mpr ⟨hkS, hkU⟩)⟩
  let eqFE : {g // g ∈ FG} ≃ E :=
    { toFun := fun ⟨g, hg⟩ =>
        ⟨⟨collapse g, hcol_good g hg⟩, fun ⟨j, hjS', hjh⟩ =>
          let hgk := hgk_fn g hg j hjS' hjh
          ⟨Classical.choose hgk, (Classical.choose_spec hgk).2⟩⟩
      invFun := fun ⟨h, φ⟩ => ⟨mkG h.1 φ, hmk_good h.1 h.2 φ⟩
      left_inv := fun ⟨g, hg⟩ => by
        apply Subtype.ext; funext j; dsimp [mkG]
        have hgG := (Finset.mem_filter.mp hg).1; have hgU := (Finset.mem_filter.mp hg).2
        have hgS := (Finset.mem_filter.mp hgG).2
        by_cases hj' : j ∈ S'
        · rw [dite_eq_left hj']
          by_cases hjh : collapse g j = none
          · rw [dite_eq_left hjh]; exact (Classical.choose_spec (hgk_fn g hg j hj' hjh)).1.symm
          · rw [dite_eq_right hjh]; dsimp [collapse]; rw [if_pos hj']
            rcases hgS.2.1 j (Finset.mem_sdiff.mp hj').1 with h0 | ⟨k, _, hgj⟩
            · exfalso; dsimp [collapse] at hjh; rw [if_pos hj', h0] at hjh; exact hjh rfl
            · by_cases hk' : k ∈ S'
              · rw [hgj]; simp [hk']
              · exfalso; dsimp [collapse] at hjh; rw [if_pos hj', hgj] at hjh; dsimp only at hjh; rw [if_neg hk'] at hjh; exact hjh rfl
        · rw [dite_eq_right hj']
          by_cases hjS : j ∈ S
          · have hjU : j ∈ U := by by_contra hnu; exact hj' (Finset.mem_sdiff.mpr ⟨hjS, hnu⟩)
            rw [← hgU] at hjU; exact (Finset.mem_filter.mp hjU).2.symm
          · exact (hgS.1 j hjS).symm
      right_inv := fun ⟨⟨h, hh⟩, φ⟩ => by
        have eq1 : collapse (mkG h φ) = h := hcol_mk ⟨h, hh⟩ φ
        have heq_fn : ∀ {h1 h2 : α → Option α} (eh : h1 = h2) (f1 : lift h1) (f2 : lift h2),
            (∀ j hj1 hj2, f1 ⟨j, hj1⟩ = f2 ⟨j, hj2⟩) → HEq f1 f2 := by
          rintro h1 _ rfl f1 f2 hf; exact heq_of_eq (funext fun ⟨j, hj⟩ => hf j hj hj)
        refine Sigma.ext (Subtype.ext eq1) (heq_fn eq1 _ _ fun j hj1 hj2 => Subtype.ext ?_)
        have hsp := (Classical.choose_spec (hgk_fn (mkG h φ) (hmk_good h hh φ) j hj1.1 hj1.2)).1
        have hmk_val : mkG h φ j = some (φ ⟨j, hj2⟩).1 := by
          dsimp [mkG]; rw [dite_eq_left hj2.1, dite_eq_left hj2.2]
        dsimp only; exact Option.some.inj (hsp.symm.trans hmk_val) }
  rw [← Finset.sum_coe_sort FG (fun g => ∏ j ∈ S, w (g j)), Fintype.sum_equiv eqFE _
    (fun p => ∏ j ∈ S, w (mkG p.1.1 p.2 j)) (fun ⟨g, hg⟩ => Finset.prod_congr rfl fun j _ =>
      congrArg w (congrFun (congrArg Subtype.val (eqFE.left_inv ⟨g, hg⟩)).symm j))]
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (GoodFinset S') (fun h => ∏ j ∈ S', w' (h j)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨h, hh⟩ _ => ?_
  have hS_split : S = U ∪ S' := (Finset.union_sdiff_of_subset hU).symm
  have hS_dis : Disjoint U S' := Finset.disjoint_left.mpr fun j hj1 hj2 => (Finset.mem_sdiff.mp hj2).2 hj1
  have hprod : ∀ φ : lift h, ∏ j ∈ S, w (mkG h φ j) =
      (w none ^ U.card * ∏ j ∈ S'.filter (fun j => h j ≠ none), w (h j)) *
        ∏ j : {j // j ∈ S' ∧ h j = none}, w (some (φ j).1) := by
    intro φ
    rw [hS_split, Finset.prod_union hS_dis]
    have hU_p : ∏ j ∈ U, w (mkG h φ j) = w none ^ U.card := by
      calc ∏ j ∈ U, w (mkG h φ j)
          = ∏ _ ∈ U, w none := Finset.prod_congr rfl fun j hj =>
              congrArg w (by dsimp [mkG]; rw [dite_eq_right (fun e => (Finset.mem_sdiff.mp e).2 hj)])
        _ = w none ^ U.card := Finset.prod_const _
    have hZ_split := Finset.prod_filter_mul_prod_filter_not S' (fun j => h j = none) (fun j => w (mkG h φ j))
    have hnz : ∏ j ∈ S'.filter (fun j => ¬ h j = none), w (mkG h φ j) =
        ∏ j ∈ S'.filter (fun j => h j ≠ none), w (h j) :=
      Finset.prod_congr rfl fun j hj => by
        obtain ⟨hjS', hjh⟩ := Finset.mem_filter.mp hj
        dsimp [mkG]; rw [dite_eq_left hjS', dite_eq_right hjh]
    have hz : ∏ j ∈ S'.filter (fun j => h j = none), w (mkG h φ j) =
        ∏ j : {j // j ∈ S' ∧ h j = none}, w (some (φ j).1) := by
      rw [← Finset.prod_coe_sort (S'.filter (fun j => h j = none)) (fun j => w (mkG h φ j))]
      refine Fintype.prod_equiv (Equiv.subtypeEquivRight (fun j => Finset.mem_filter)) _ _ (fun ⟨j, hj⟩ => by
        obtain ⟨hjS', hjh⟩ := Finset.mem_filter.mp hj
        dsimp [mkG]; rw [dite_eq_left hjS', dite_eq_left hjh]; rfl)
    rw [hU_p, ← hZ_split, hnz, hz]; ring
  simp_rw [hprod, ← Finset.mul_sum]
  rw [mul_assoc]; congr 1
  have hsum_lhs : ∑ φ : lift h, ∏ j : {j // j ∈ S' ∧ h j = none}, w (some (φ j).1) =
      (∑ u ∈ U, w (some u)) ^ (S'.filter (fun j => h j = none)).card := by
    rw [← Fintype.prod_sum (fun (_ : {j // j ∈ S' ∧ h j = none}) (u : {u // u ∈ U}) => w (some u.1))]
    have hsum_u : ∑ u : {u // u ∈ U}, w (some u.1) = ∑ u ∈ U, w (some u) :=
      Finset.sum_coe_sort U (fun u => w (some u))
    simp only [hsum_u, Finset.prod_const, Finset.card_univ, Fintype.card_subtype]
    have hflt : Finset.univ.filter (fun j => j ∈ S' ∧ h j = none) = S'.filter (fun j => h j = none) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hflt]
  rw [hsum_lhs, mul_comm, ← Finset.prod_const]
  rw [Finset.prod_congr rfl (fun j hj => show (∑ u ∈ U, w (some u)) = w' (h j) by
    rw [(Finset.mem_filter.mp hj).2])]
  have hnz' : ∏ j ∈ S'.filter (fun j => h j ≠ none), w (h j) =
      ∏ j ∈ S'.filter (fun j => ¬ h j = none), w' (h j) :=
    Finset.prod_congr rfl fun j hj => by
      obtain ⟨_, hjh⟩ := Finset.mem_filter.mp hj
      cases hhj : h j with
      | none => exact absurd hhj hjh
      | some _ => rfl
  rw [hnz', Finset.prod_filter_mul_prod_filter_not]

private lemma sum_powersetCard_elem {α : Type*} [DecidableEq α] (S : Finset α) (k : Nat)
    (hk : 1 ≤ k) (f : α → Nat) :
    ∑ U ∈ S.powersetCard k, ∑ u ∈ U, f u = Nat.choose (S.card - 1) (k - 1) * ∑ u ∈ S, f u := by
  have h1 : ∀ U ∈ S.powersetCard k, ∑ u ∈ U, f u = ∑ u ∈ S, (if u ∈ U then f u else 0) := by
    intro U hU; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hU).1]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  let F := (S.powersetCard k).filter (fun U => u ∈ U)
  let G := (S.erase u).powersetCard (k - 1)
  have heq : F.card = G.card := Finset.card_bij (fun U _ => U.erase u)
    (fun U hU => by
      obtain ⟨hUS, hUk⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1
      have huU := (Finset.mem_filter.mp hU).2
      exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase u hUS, by rw [Finset.card_erase_of_mem huU, hUk]⟩)
    (fun U1 hU1 U2 hU2 e => by
      have hu1 := (Finset.mem_filter.mp hU1).2; have hu2 := (Finset.mem_filter.mp hU2).2
      rw [← Finset.insert_erase hu1, ← Finset.insert_erase hu2, e])
    (fun V hV => by
      obtain ⟨hVS, hVk⟩ := Finset.mem_powersetCard.mp hV
      have huV : u ∉ V := fun e => (Finset.mem_erase.mp (hVS e)).1 rfl
      refine ⟨insert u V, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨hu, hVS.trans (Finset.erase_subset _ _)⟩,
         by rw [Finset.card_insert_of_notMem huV, hVk]; omega⟩, Finset.mem_insert_self _ _⟩,
        Finset.erase_insert huV⟩)
  rw [heq, Finset.card_powersetCard, Finset.card_erase_of_mem hu]

theorem abel_tree_sum {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (w : Option α → Nat) :
    (∑ g ∈ GoodFinset S, ∏ j ∈ S, w (g j)) =
      if S = ∅ then 1 else w none * (w none + ∑ j ∈ S, w (some j)) ^ (S.card - 1) := by
  induction hm : S.card using Nat.strong_induction_on generalizing S w with
  | _ m ih =>
    by_cases hSe : S = ∅
    · subst hSe; simp [good_empty]
    · have hSn : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
      rw [if_neg hSe]
      have hm1 : 1 ≤ m := hm ▸ hSn.card_pos
      let Upow := S.powerset.filter Finset.Nonempty
      have hfib := Finset.sum_fiberwise_of_maps_to (s := GoodFinset S) (t := Upow)
        (g := fun g => S.filter (fun j => g j = none))
        (f := fun g => ∏ j ∈ S, w (g j))
        (fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
          good_noneSet_nonempty (Finset.mem_filter.mp hg).2 hSn⟩)
      rw [← hfib]
      have hS_in : S ∈ Upow := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hSn⟩
      rw [← Finset.add_sum_erase _ _ hS_in]
      let a := w none; let B := ∑ j ∈ S, w (some j)
      have hU_S : ∑ g ∈ (GoodFinset S).filter (fun g => S.filter (fun j => g j = none) = S),
          ∏ j ∈ S, w (g j) = a ^ m := by
        have hfibS := good_fiber_sum S S Finset.Subset.rfl w
        simp only [Finset.sdiff_self, good_empty, Finset.sum_singleton, Finset.prod_empty, mul_one] at hfibS
        rw [hfibS, hm]
      have hdis : ∀ k ∈ Finset.Ico 1 m, ∀ k' ∈ Finset.Ico 1 m, k ≠ k' →
          Disjoint (S.powersetCard k) (S.powersetCard k') := fun k _ k' _ hne =>
        Finset.disjoint_left.mpr fun U h1 h2 =>
          hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
      have hpart : Upow.erase S = (Finset.Ico 1 m).biUnion (fun k => S.powersetCard k) := by
        ext U; simp only [Upow, Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset,
          Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_powersetCard]
        constructor
        · rintro ⟨hne, ⟨hUS, hUn⟩⟩
          have hc : U.card < m := hm ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hUS, hne⟩)
          exact ⟨U.card, ⟨hUn.card_pos, hc⟩, hUS, rfl⟩
        · rintro ⟨k, ⟨hk1, hkm⟩, hUS, rfl⟩
          exact ⟨fun e => by rw [e, hm] at hkm; omega, hUS, Finset.card_pos.mp hk1⟩
      rw [hU_S, hpart, Finset.sum_biUnion (fun k hk k' hk' hne => hdis k hk k' hk' hne)]
      have hterm : ∀ k ∈ Finset.Ico 1 m,
          ∑ U ∈ S.powersetCard k, ∑ g ∈ (GoodFinset S).filter (fun g => S.filter (fun j => g j = none) = U),
            ∏ j ∈ S, w (g j) = Nat.choose (m - 1) (k - 1) * a ^ k * B ^ (m - k) := by
        intro k hk
        obtain ⟨hk1, hkm⟩ := Finset.mem_Ico.mp hk
        have hsum_U : ∀ U ∈ S.powersetCard k,
            ∑ g ∈ (GoodFinset S).filter (fun g => S.filter (fun j => g j = none) = U), ∏ j ∈ S, w (g j) =
              a ^ k * (∑ u ∈ U, w (some u)) * B ^ (m - k - 1) := by
          intro U hU
          obtain ⟨hUS, hUk⟩ := Finset.mem_powersetCard.mp hU
          let w' : Option α → Nat := fun x => match x with | none => ∑ u ∈ U, w (some u) | some k => w (some k)
          rw [good_fiber_sum S U hUS w]
          change w none ^ U.card * ∑ h ∈ GoodFinset (S \ U), ∏ j ∈ S \ U, w' (h j) = _
          have hS'ne : S \ U ≠ ∅ := fun e => by
            have := Finset.sdiff_eq_empty_iff_subset.mp e
            have := Finset.card_le_card this; omega
          have hS'c : (S \ U).card < m := by
            rw [Finset.card_sdiff_of_subset hUS, hm, hUk]; omega
          rw [ih (S \ U).card hS'c (S \ U) w' rfl, if_neg hS'ne]
          have hBsum : (∑ u ∈ U, w (some u)) + ∑ j ∈ S \ U, w (some j) = B := by
            rw [← Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 => (Finset.mem_sdiff.mp hj2).2 hj1),
              Finset.union_sdiff_of_subset hUS]
          have hSc : (S \ U).card = m - k := by rw [Finset.card_sdiff_of_subset hUS, hm, hUk]
          dsimp only [w'] at *; rw [hBsum, hUk, hSc, mul_assoc]
        rw [Finset.sum_congr rfl hsum_U]
        have hcomm : ∀ U : Finset α, a ^ k * (∑ u ∈ U, w (some u)) * B ^ (m - k - 1) =
            a ^ k * B ^ (m - k - 1) * (∑ u ∈ U, w (some u)) := fun _ => by ring
        simp_rw [hcomm, ← Finset.mul_sum]
        rw [sum_powersetCard_elem S k hk1 (fun u => w (some u)), hm]
        have hpow : B ^ (m - k - 1) * B = B ^ (m - k) := by
          rw [← pow_succ]; congr 1; omega
        calc a ^ k * B ^ (m - k - 1) * (Nat.choose (m - 1) (k - 1) * B)
            = Nat.choose (m - 1) (k - 1) * a ^ k * (B ^ (m - k - 1) * B) := by ring
          _ = Nat.choose (m - 1) (k - 1) * a ^ k * B ^ (m - k) := by rw [hpow]
      rw [Finset.sum_congr rfl hterm]
      have hm_term : a ^ m = Nat.choose (m - 1) (m - 1) * a ^ m * B ^ (m - m) := by simp
      have hreidx : a ^ m + ∑ k ∈ Finset.Ico 1 m, Nat.choose (m - 1) (k - 1) * a ^ k * B ^ (m - k) =
          ∑ r ∈ Finset.range m, a * (a ^ r * B ^ (m - 1 - r) * Nat.choose (m - 1) r) := by
        have hIco : ∑ k ∈ Finset.Ico 1 (m + 1), Nat.choose (m - 1) (k - 1) * a ^ k * B ^ (m - k) =
            a ^ m + ∑ k ∈ Finset.Ico 1 m, Nat.choose (m - 1) (k - 1) * a ^ k * B ^ (m - k) := by
          rw [Finset.sum_Ico_succ_top hm1, add_comm, ← hm_term]
        have hshift : ∑ k ∈ Finset.Ico 1 (m + 1), Nat.choose (m - 1) (k - 1) * a ^ k * B ^ (m - k) =
            ∑ r ∈ Finset.range m, Nat.choose (m - 1) r * a ^ (r + 1) * B ^ (m - (r + 1)) := by
          rw [← Nat.Ico_zero_eq_range,
            (Finset.sum_Ico_add' (fun k => Nat.choose (m - 1) (k - 1) * a ^ k * B ^ (m - k)) 0 m 1).symm]
          exact Finset.sum_congr rfl fun r _ => by simp
        rw [← hIco, hshift]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hpow : a ^ (r + 1) = a * a ^ r := by ring
        have hsub : m - (r + 1) = m - 1 - r := by omega
        rw [hpow, hsub]; ring
      have hbin : ∑ r ∈ Finset.range m, a ^ r * B ^ (m - 1 - r) * Nat.choose (m - 1) r = (a + B) ^ (m - 1) := by
        rw [add_pow a B (m - 1), Nat.sub_add_cancel hm1]; simp only [Nat.cast_id]
      rw [hreidx, ← Finset.mul_sum, hbin]

def partsCond (B : W n) (P : Finset (W n)) : Prop :=
  (∀ C ∈ P, 3 ≤ C.card ∧ Disjoint C B) ∧
  (∀ C ∈ P, ∀ T ∈ P, C ≠ T → Disjoint C T) ∧
  (∀ i : Fin n, i ∉ B → ∃ C ∈ P, i ∈ C)

lemma partsCond_notMem {B : W n} {P : Finset (W n)} (ha : a ∈ B) (hP : partsCond B P) :
    B ∉ P := fun h => Finset.disjoint_left.mp (hP.1 B h).2 ha ha

lemma partsCond_card_sum {B : W n} {P : Finset (W n)} (ha : a ∈ B) (hP : partsCond B P) :
    B.card + ∑ C ∈ P, C.card = n := by
  have hdis : (↑(insert B P) : Set (W n)).PairwiseDisjoint id := by
    intro C hC T hT hne
    simp only [Finset.mem_coe, Finset.mem_insert] at hC hT
    rcases hC with rfl | hC <;> rcases hT with rfl | hT
    · exact absurd rfl hne
    · exact (hP.1 T hT).2.symm
    · exact (hP.1 C hC).2
    · exact hP.2.1 C hC T hT hne
  have huniv : (insert B P).biUnion id = Finset.univ := by
    ext i; simp only [Finset.mem_biUnion, id_eq, Finset.mem_insert, Finset.mem_univ, iff_true]
    by_cases hi : i ∈ B
    · exact ⟨B, Or.inl rfl, hi⟩
    · obtain ⟨C, hCP, hiC⟩ := hP.2.2 i hi; exact ⟨C, Or.inr hCP, hiC⟩
  have hcard := congrArg Finset.card huniv
  rw [Finset.card_biUnion hdis, Finset.sum_insert (partsCond_notMem ha hP), Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

lemma doubled_image_union {D bg : W n} {Q : Finset (W n)} (hQ : Q ⊆ D.powerset)
    (hdis : Disjoint bg D) {i : Fin n} (hi : i ∈ D) (x : W n) :
    x ∈ doubled (ind (Q.image (· ∪ bg))) i ↔
      (x \ D = bg ∧ ∃ u ∈ doubled (ind Q) i, x = u ∪ bg) := by
  have hdis_u : ∀ {u : W n}, u ⊆ D → (u ∪ bg) \ D = bg := fun hu => by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨h, hz⟩ => h.resolve_left (fun hzu => hz (hu hzu)),
      fun h => ⟨Or.inr h, fun hz => Finset.disjoint_left.mp hdis h hz⟩⟩
  have hinj : ∀ {u1 u2 : W n}, u1 ⊆ D → u2 ⊆ D → u1 ∪ bg = u2 ∪ bg → u1 = u2 := fun h1 h2 e => by
    ext z; by_cases hz : z ∈ D
    · exact iff_of_eq (by simpa only [Finset.mem_union, Finset.disjoint_right.mp hdis hz, or_false] using congrArg (z ∈ ·) e)
    · exact ⟨fun h => absurd (h1 h) hz, fun h => absurd (h2 h) hz⟩
  constructor
  · intro hx
    obtain ⟨hix, hpx, hfx⟩ := doubled_mem.mp hx
    have hx_mem : x ∈ Q.image (· ∪ bg) := by unfold ind at hpx; split_ifs at hpx with h <;> [exact h; omega]
    have hfx_mem : flipBit i x ∈ Q.image (· ∪ bg) := by unfold ind at hfx; split_ifs at hfx with h <;> [exact h; omega]
    obtain ⟨u, huQ, rfl⟩ := Finset.mem_image.mp hx_mem
    obtain ⟨v, hvQ, hfv⟩ := Finset.mem_image.mp hfx_mem
    have huD : u ⊆ D := Finset.mem_powerset.mp (hQ huQ)
    have hvD : v ⊆ D := Finset.mem_powerset.mp (hQ hvQ)
    have hflip_eq : flipBit i (u ∪ bg) = flipBit i u ∪ bg := by
      have hib : i ∉ bg := Finset.disjoint_right.mp hdis hi
      ext z; by_cases hzi : z = i
      · subst hzi; simp [flip_mem, hib, fun hiu => hix (Finset.mem_union_left _ hiu)]
      · simp [flip_mem, hzi]
    rw [hflip_eq] at hfv
    have hfu_sub : flipBit i u ⊆ D := fun z hz => by
      by_cases hzi : z = i; exact hzi ▸ hi; simp [flip_mem, hzi] at hz; exact huD hz
    have hv_eq : flipBit i u = v := hinj hfu_sub hvD hfv.symm
    refine ⟨hdis_u huD, u, doubled_mem.mpr ⟨fun hiu => hix (Finset.mem_union_left _ hiu), ?_, ?_⟩, rfl⟩
    · simp [ind, huQ]
    · simp [ind, hv_eq, hvQ]
  · rintro ⟨_, u, hu, rfl⟩
    obtain ⟨hiu, hpu, hfu⟩ := doubled_mem.mp hu
    have huQ : u ∈ Q := by unfold ind at hpu; split_ifs at hpu with h <;> [exact h; omega]
    have hfuQ : flipBit i u ∈ Q := by unfold ind at hfu; split_ifs at hfu with h <;> [exact h; omega]
    have hib : i ∉ bg := Finset.disjoint_right.mp hdis hi
    have hflip_eq : flipBit i (u ∪ bg) = flipBit i u ∪ bg := by
      ext z; by_cases hzi : z = i <;> simp [flip_mem, hzi, hiu, hib]
    refine doubled_mem.mpr ⟨mt Finset.mem_union.mp (not_or.mpr ⟨hiu, hib⟩), ?_, ?_⟩
    · simp [ind, Finset.mem_image_of_mem _ huQ]
    · simp [ind, hflip_eq, Finset.mem_image_of_mem _ hfuQ]

lemma pairs_image_union {D bg : W n} {Q : Finset (W n)} (hQ : Q ⊆ D.powerset)
    (hdis : Disjoint bg D) {i : Fin n} (hi : i ∈ D) :
    pairs (ind (Q.image (· ∪ bg))) i = pairs (ind Q) i := by
  have h1 : ∀ A : Finset (W n), ∀ x, ind A x ≤ 1 := fun A x => by unfold ind; split_ifs <;> omega
  rw [← doubled_card (h1 _), ← doubled_card (h1 _)]
  refine Finset.card_bij (fun x _ => x ∩ D) (fun x hx => ?_) (fun x1 hx1 x2 hx2 e => ?_) (fun u hu => ?_)
  · obtain ⟨_, u, hu, rfl⟩ := (doubled_image_union hQ hdis hi x).mp hx
    have huQ : u ∈ Q := by
      obtain ⟨_, hpu, _⟩ := doubled_mem.mp hu
      unfold ind at hpu; split_ifs at hpu with h <;> [exact h; omega]
    have hud : (u ∪ bg) ∩ D = u := by
      ext z; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hz⟩ => Or.resolve_right h (fun hb => Finset.disjoint_left.mp hdis hb hz),
        fun h => ⟨Or.inl h, Finset.mem_powerset.mp (hQ huQ) h⟩⟩
    rwa [hud]
  · obtain ⟨hb1, u1, hu1, rfl⟩ := (doubled_image_union hQ hdis hi x1).mp hx1
    obtain ⟨hb2, u2, hu2, rfl⟩ := (doubled_image_union hQ hdis hi x2).mp hx2
    have hsp : ∀ s : W n, s = (s ∩ D) ∪ (s \ D) := fun s => by
      ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [hsp (u1 ∪ bg), hsp (u2 ∪ bg), e, hb1, hb2]
  · have huQ : u ∈ Q := by
      obtain ⟨_, hpu, _⟩ := doubled_mem.mp hu
      unfold ind at hpu; split_ifs at hpu with h <;> [exact h; omega]
    refine ⟨u ∪ bg, (doubled_image_union hQ hdis hi _).mpr ⟨?_, u, hu, rfl⟩, ?_⟩
    · ext z; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h, hz⟩ => h.resolve_left (fun hzu => hz (Finset.mem_powerset.mp (hQ huQ) hzu)),
        fun h => ⟨Or.inr h, fun hz => Finset.disjoint_left.mp hdis h hz⟩⟩
    · ext z; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hz⟩ => Or.resolve_right h (fun hb => Finset.disjoint_left.mp hdis hb hz),
        fun h => ⟨Or.inl h, Finset.mem_powerset.mp (hQ huQ) h⟩⟩

lemma pathPiece_subset {a b : Fin n} {B : W n} {Q : Finset (W n)} (hQ : Q ∈ pathPieces a b B) :
    Q ⊆ B.powerset := by
  obtain ⟨p, hp, bg, α, rfl⟩ := (mem_pathPieces B Q).mp hQ
  intro x hx
  rcases Finset.mem_union.mp hx with h0 | h1
  · obtain ⟨⟨b0, b1⟩, _, rfl⟩ := Finset.mem_image.mp h0
    exact Finset.mem_powerset.mpr (toW_subset p B hp.2.1 _)
  · obtain ⟨⟨k, bk⟩, _, rfl⟩ := Finset.mem_image.mp h1
    exact Finset.mem_powerset.mpr (toW_subset p B hp.2.1 _)

lemma image_union_card {D bg : W n} {Q : Finset (W n)} (hQ : Q ⊆ D.powerset)
    (hdis : Disjoint bg D) : (Q.image (· ∪ bg)).card = Q.card :=
  Finset.card_image_of_injOn fun u hu v hv e => by
    ext z; by_cases hz : z ∈ D
    · exact iff_of_eq (by simpa only [Finset.mem_union, Finset.disjoint_right.mp hdis hz, or_false] using congrArg (z ∈ ·) e)
    · exact ⟨fun h => absurd (Finset.mem_powerset.mp (hQ hu) h) hz,
        fun h => absurd (Finset.mem_powerset.mp (hQ hv) h) hz⟩

def PieceAgree (D : W n) (Q : Finset (W n)) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, ∀ i ∉ D, i ∈ x ↔ i ∈ y

lemma pieceAgree_image_union {D bg : W n} {Q : Finset (W n)} (hQ : Q ⊆ D.powerset)
    (hdis : Disjoint bg D) : PieceAgree D (Q.image (· ∪ bg)) := by
  intro x hx y hy i hi
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  have huD : i ∉ u := fun h => hi (Finset.mem_powerset.mp (hQ hu) h)
  have hvD : i ∉ v := fun h => hi (Finset.mem_powerset.mp (hQ hv) h)
  simp only [Finset.mem_union, huD, hvD, false_or]

def Realizes (a b : Fin n) (B : W n) (P : Finset (W n)) (Q0 : Finset (W n))
    (QC : W n → Finset (W n)) (A : Finset (W n)) : Prop :=
  A.card = 2 * n ∧ (∀ i, demand a b i ≤ pairs (ind A) i) ∧
  (∃ bgB : W n, Disjoint bgB B ∧ Q0.image (· ∪ bgB) ⊆ A) ∧
  ∀ C ∈ P, ∃ bgC : W n, Disjoint bgC C ∧ (QC C).image (· ∪ bgC) ⊆ A

lemma realizes_empty {a b : Fin n} (hab : a ≠ b) {B : W n} (ha : a ∈ B) (hb : b ∈ B)
    (hP : partsCond B ∅) {Q0 : Finset (W n)} (hQ0 : Q0 ∈ pathPieces a b B)
    (QC : W n → Finset (W n)) :
    (Finset.univ.filter (Realizes a b B ∅ Q0 QC)).card = 1 := by
  have hB : B = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i => by
    by_contra hi; obtain ⟨C, hC, _⟩ := hP.2.2 i hi; exact Finset.notMem_empty C hC
  obtain ⟨p, hp, bg, α, rfl⟩ := (mem_pathPieces B Q0).mp hQ0
  have h2 : 2 ≤ B.card := by
    have hs : ({a, b} : W n) ⊆ B := Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
    simpa [Finset.card_pair hab] using Finset.card_le_card hs
  have hQcard : (pathPiece p bg α).card = 2 * n := by
    rw [pathPiece_card h2 hp.1 bg α, hB, Finset.card_univ, Fintype.card_fin]
  have hsub : ∀ {A : Finset (W n)}, Realizes a b B ∅ (pathPiece p bg α) QC A ↔ A = pathPiece p bg α := by
    intro A; constructor
    · rintro ⟨hAc, _, ⟨bgB, hdis, hQsub⟩, _⟩
      have hbg0 : bgB = ∅ := Finset.eq_empty_of_forall_notMem fun z hz =>
        Finset.disjoint_left.mp hdis hz (hB ▸ Finset.mem_univ z)
      rw [hbg0] at hQsub; simp only [Finset.union_empty, Finset.image_id'] at hQsub
      exact (Finset.eq_of_subset_of_card_le hQsub (by omega)).symm
    · rintro rfl
      refine ⟨hQcard, fun i => ?_, ⟨∅, Finset.disjoint_empty_left _, by simp⟩, fun C hC => by simp at hC⟩
      have himg : Finset.univ.image p = B := Finset.eq_of_subset_of_card_le
        (fun z hz => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz; exact hp.2.1 j)
        (by rw [Finset.card_image_of_injective _ hp.1, Finset.card_univ, Fintype.card_fin])
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (by rw [himg, hB]; exact Finset.mem_univ i)
      exact pathPiece_pairs hab hp bg α k
  have hset : Finset.univ.filter (Realizes a b B ∅ (pathPiece p bg α) QC) = {pathPiece p bg α} := by
    ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hsub]
  rw [hset, Finset.card_singleton]

lemma realized_bg_unique {a b : Fin n} (hab : a ≠ b) {B : W n} (ha : a ∈ B) (hb : b ∈ B)
    {P : Finset (W n)} (hP : partsCond B P) {Q0 : Finset (W n)} (hQ0 : Q0 ∈ pathPieces a b B)
    {QC : W n → Finset (W n)} (hQC : ∀ C ∈ P, QC C ∈ cyclePieces C)
    {A : Finset (W n)} (hA : Realizes a b B P Q0 QC A) :
    (∀ i, pairs (ind A) i = demand a b i) ∧
    (∃! bgB : W n, Disjoint bgB B ∧ Q0.image (· ∪ bgB) ⊆ A) ∧
    (∀ C ∈ P, ∃! bgC : W n, Disjoint bgC C ∧ (QC C).image (· ∪ bgC) ⊆ A) := by
  have h1 : ∀ x, ind A x ≤ 1 := fun x => by unfold ind; split_ifs <;> omega
  have hmass : ∑ x, ind A x = 2 * n := by
    simp only [ind, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]; exact hA.1
  have hpairs := (extremal_squares_ab hab hA.2.1 hmass).2.1
  have hd_mono : ∀ {S : Finset (W n)} {i : Fin n}, S ⊆ A → doubled (ind S) i ⊆ doubled (ind A) i := by
    intro S i hS x hx
    obtain ⟨hix, hpx, hfx⟩ := doubled_mem.mp hx
    have hxS : x ∈ S := by unfold ind at hpx; split_ifs at hpx with h <;> [exact h; omega]
    have hfxS : flipBit i x ∈ S := by unfold ind at hfx; split_ifs at hfx with h <;> [exact h; omega]
    exact doubled_mem.mpr ⟨hix, by simp [ind, hS hxS], by simp [ind, hS hfxS]⟩
  refine ⟨hpairs, ?_, ?_⟩
  · obtain ⟨bgB, hdis, hsub⟩ := hA.2.2.1
    refine ⟨bgB, ⟨hdis, hsub⟩, fun bg' ⟨hdis', hsub'⟩ => ?_⟩
    obtain ⟨p, hp, bg, α, rfl⟩ := (mem_pathPieces B Q0).mp hQ0
    have hQsub := pathPiece_subset ((mem_pathPieces B _).mpr ⟨p, hp, bg, α, rfl⟩)
    have himg : Finset.univ.image p = B := Finset.eq_of_subset_of_card_le
      (fun z hz => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz; exact hp.2.1 j)
      (by rw [Finset.card_image_of_injective _ hp.1, Finset.card_univ, Fintype.card_fin])
    obtain ⟨ka, _, hka⟩ := Finset.mem_image.mp (by rw [himg]; exact ha)
    have h2_le : 2 ≤ (doubled (ind (pathPiece p bg α)) a).card := by
      rw [doubled_card (fun x => by unfold ind; split_ifs <;> omega)]
      have hd := pathPiece_pairs hab hp bg α ka; rw [hka] at hd
      have hdem : demand a b a = 2 := by simp [demand]
      omega
    have hda : (doubled (ind A) a).card = 2 := by rw [doubled_card h1, hpairs a]; simp [demand]
    have h_eq_bg : ∀ {bgx : W n}, Disjoint bgx B → (pathPiece p bg α).image (· ∪ bgx) ⊆ A →
        doubled (ind ((pathPiece p bg α).image (· ∪ bgx))) a = doubled (ind A) a := by
      intro bgx hdx hsx
      have hge : 2 ≤ (doubled (ind ((pathPiece p bg α).image (· ∪ bgx))) a).card := by
        rw [doubled_card (fun x => by unfold ind; split_ifs <;> omega),
          pairs_image_union hQsub hdx ha, ← doubled_card (fun x => by unfold ind; split_ifs <;> omega)]
        exact h2_le
      exact Finset.eq_of_subset_of_card_le (hd_mono hsx) (by omega)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (doubled (ind A) a).card)
    have hx1 := ((doubled_image_union hQsub hdis ha x).mp ((h_eq_bg hdis hsub).symm ▸ hx)).1
    have hx2 := ((doubled_image_union hQsub hdis' ha x).mp ((h_eq_bg hdis' hsub').symm ▸ hx)).1
    exact hx2.symm.trans hx1
  · intro C hCP
    obtain ⟨bgC, hdis, hsub⟩ := hA.2.2.2 C hCP
    refine ⟨bgC, ⟨hdis, hsub⟩, fun bg' ⟨hdis', hsub'⟩ => ?_⟩
    have hC3 := (hP.1 C hCP).1
    obtain ⟨c, hc, E, hE, hQeq⟩ := (mem_cyclePieces C (QC C)).mp (hQC C hCP)
    have hCsub : QC C ⊆ C.powerset := hQeq ▸ cyclePiece_subset hC3 hE hc
    obtain ⟨i, hiC⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    have hia : i ≠ a := fun e => Finset.disjoint_left.mp (hP.1 C hCP).2 (e ▸ hiC) ha
    have hib : i ≠ b := fun e => Finset.disjoint_left.mp (hP.1 C hCP).2 (e ▸ hiC) hb
    have h3_le : 3 ≤ (doubled (ind (QC C)) i).card := by
      rw [doubled_card (fun x => by unfold ind; split_ifs <;> omega), hQeq]
      exact cyclePiece_pairs hC3 hE c hiC
    have hdi : (doubled (ind A) i).card = 3 := by rw [doubled_card h1, hpairs i]; simp [demand, hia, hib]
    have h_eq_bg : ∀ {bgx : W n}, Disjoint bgx C → (QC C).image (· ∪ bgx) ⊆ A →
        doubled (ind ((QC C).image (· ∪ bgx))) i = doubled (ind A) i := by
      intro bgx hdx hsx
      have hge : 3 ≤ (doubled (ind ((QC C).image (· ∪ bgx))) i).card := by
        rw [doubled_card (fun x => by unfold ind; split_ifs <;> omega),
          pairs_image_union hCsub hdx hiC, ← doubled_card (fun x => by unfold ind; split_ifs <;> omega)]
        exact h3_le
      exact Finset.eq_of_subset_of_card_le (hd_mono hsx) (by omega)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (doubled (ind A) i).card)
    have hx1 := ((doubled_image_union hCsub hdis hiC x).mp ((h_eq_bg hdis hsub).symm ▸ hx)).1
    have hx2 := ((doubled_image_union hCsub hdis' hiC x).mp ((h_eq_bg hdis' hsub').symm ▸ hx)).1
    exact hx2.symm.trans hx1

def iterOpt {α : Type*} (g : α → Option α) : Nat → α → Option α
  | 0, x => some x
  | k + 1, x => match g x with | none => none | some y => iterOpt g k y

def rootChild {α : Type*} (g : α → Option α) : Nat → α → α
  | 0, x => x
  | k + 1, x => match g x with | none => x | some y => rootChild g k y

def pathChild {α : Type*} [DecidableEq α] (g : α → Option α) (C : α) : Nat → α → Option α
  | 0, _ => none
  | k + 1, x => match g x with
    | none => none
    | some y => if y = C then some x else pathChild g C k y

lemma iterOpt_add {α : Type*} (g : α → Option α) (a b : Nat) (x : α) :
    iterOpt g (a + b) x = match iterOpt g a x with | none => none | some z => iterOpt g b z := by
  induction a generalizing x with
  | zero => simp [iterOpt]
  | succ a ih =>
    dsimp [iterOpt]
    cases hgx : g x with
    | none => simp [Nat.succ_add, iterOpt, hgx]
    | some y => simp [Nat.succ_add, iterOpt, hgx, ih y]

lemma reachNone_iter {α : Type*} {g : α → Option α} {x : α} (h : ReachNone g x) :
    ∃ k, 1 ≤ k ∧ iterOpt g k x = none := by
  induction h with
  | root hx => exact ⟨1, le_rfl, by simp [iterOpt, hx]⟩
  | step hx _ ih =>
    obtain ⟨k, _, hk⟩ := ih
    exact ⟨k + 1, by omega, by simp [iterOpt, hx, hk]⟩

lemma reachNone_no_cycle {α : Type*} {g : α → Option α} {x : α} (hr : ReachNone g x)
    {k : Nat} (hk : 1 ≤ k) : iterOpt g k x ≠ some x := by
  obtain ⟨m, hm1, hm⟩ := reachNone_iter hr
  intro hcyc
  have aux : ∀ r : Nat, iterOpt g (r * k) x = some x := by
    intro r; induction r with
    | zero => simp [iterOpt]
    | succ r ih => rw [Nat.succ_mul, iterOpt_add, ih]; exact hcyc
  have hdiv : ∀ q : Nat, ∃ r : Nat, q ≤ r * k := fun q => ⟨q, Nat.le_mul_of_pos_right q hk⟩
  obtain ⟨r, hr_le⟩ := hdiv m
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr_le
  have h1 := aux r
  rw [hd, iterOpt_add, hm] at h1
  cases h1

lemma iterOpt_le_card {α : Type*} [DecidableEq α] {S : Finset α} {g : α → Option α}
    (hg : Good S g) {x : α} (hx : x ∈ S) :
    ∃ k, 1 ≤ k ∧ k ≤ S.card ∧ iterOpt g k x = none := by
  obtain ⟨k0, hk0_pos, hk0⟩ := reachNone_iter (hg.2.2 x hx)
  let P : Nat → Prop := fun k => 1 ≤ k ∧ iterOpt g k x = none
  have hex : ∃ k, P k := ⟨k0, hk0_pos, hk0⟩
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  have hk_min : ∀ j < k, ¬ P j := fun j hj => Nat.find_min hex hj
  refine ⟨k, hk.1, ?_, hk.2⟩
  let f : Fin k → α := fun i => (iterOpt g i.val x).get (Option.isSome_iff_ne_none.mpr fun e =>
    hk_min i.val i.isLt ⟨Nat.pos_of_ne_zero (fun h0 => by rw [h0] at e; simp [iterOpt] at e), e⟩)
  have hf_mem : ∀ i : Fin k, f i ∈ S := by
    intro i; dsimp [f]
    have aux : ∀ t : Nat, ∀ ht : t < k, ∃ y ∈ S, iterOpt g t x = some y := by
      intro t ht; induction t with
      | zero => exact ⟨x, hx, rfl⟩
      | succ t ih =>
        obtain ⟨y, hyS, hy⟩ := ih (by omega)
        rcases hg.2.1 y hyS with hy0 | ⟨z, hzS, hgz⟩
        · exfalso; apply hk_min (t + 1) ht
          refine ⟨by omega, ?_⟩
          rw [show t + 1 = t + 1 from rfl, iterOpt_add, hy]; simp [iterOpt, hy0]
        · refine ⟨z, hzS, ?_⟩
          rw [iterOpt_add, hy]; simp [iterOpt, hgz]
    obtain ⟨y, hyS, hy⟩ := aux i.val i.isLt
    simp only [hy, Option.get_some]; exact hyS
  have hf_inj : Function.Injective f := by
    have hlt_contra : ∀ i j : Fin k, i.val < j.val → f i = f j → False := by
      intro i j hlt e
      have hi_eq : iterOpt g i.val x = some (f i) := by
        dsimp [f]; exact (Option.some_get _).symm
      have hj_eq : iterOpt g j.val x = some (f j) := by
        dsimp [f]; exact (Option.some_get _).symm
      rw [← e] at hj_eq
      apply hk_min (i.val + (k - j.val)) (by omega)
      refine ⟨by omega, ?_⟩
      have hsum : iterOpt g k x = none := hk.2
      rw [show k = j.val + (k - j.val) by omega, iterOpt_add, hj_eq] at hsum
      rw [iterOpt_add, hi_eq]; exact hsum
    intro i j e
    rcases lt_trichotomy i.val j.val with hlt | heq | hlt
    · exact absurd e (hlt_contra i j hlt)
    · exact Fin.ext heq
    · exact absurd e.symm (hlt_contra j i hlt)
  calc k = (Finset.univ : Finset (Fin k)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ S.card := Finset.card_le_card (fun y hy => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact hf_mem i)

lemma rootChild_stable {α : Type*} {g : α → Option α} :
    ∀ k x, 1 ≤ k → iterOpt g k x = none → ∀ f1 f2, k ≤ f1 → k ≤ f2 →
      rootChild g f1 x = rootChild g f2 x
  | 0, _, h, _, _, _, _, _ => by omega
  | k + 1, x, _, hk, f1, f2, hf1, hf2 => by
    obtain ⟨m1, rfl⟩ : ∃ m1, f1 = m1 + 1 := ⟨f1 - 1, by omega⟩
    obtain ⟨m2, rfl⟩ : ∃ m2, f2 = m2 + 1 := ⟨f2 - 1, by omega⟩
    dsimp [rootChild, iterOpt] at hk ⊢
    cases hgx : g x with
    | none => simp
    | some y =>
      rw [hgx] at hk; dsimp only at hk ⊢
      cases hk0 : k with
      | zero => subst hk0; simp [iterOpt] at hk
      | succ k' => rw [hk0] at hk; exact rootChild_stable (k' + 1) y (by omega) hk m1 m2 (by omega) (by omega)

lemma pathChild_stable {α : Type*} [DecidableEq α] {g : α → Option α} (C : α) :
    ∀ k x, 1 ≤ k → iterOpt g k x = none → ∀ f1 f2, k ≤ f1 → k ≤ f2 →
      pathChild g C f1 x = pathChild g C f2 x
  | 0, _, h, _, _, _, _, _ => by omega
  | k + 1, x, _, hk, f1, f2, hf1, hf2 => by
    obtain ⟨m1, rfl⟩ : ∃ m1, f1 = m1 + 1 := ⟨f1 - 1, by omega⟩
    obtain ⟨m2, rfl⟩ : ∃ m2, f2 = m2 + 1 := ⟨f2 - 1, by omega⟩
    dsimp [pathChild, iterOpt] at hk ⊢
    cases hgx : g x with
    | none => simp
    | some y =>
      rw [hgx] at hk; dsimp only at hk ⊢
      by_cases hyC : y = C
      · simp [hyC]
      · simp only [hyC, ↓reduceIte]
        cases hk0 : k with
        | zero => subst hk0; simp [iterOpt] at hk
        | succ k' => rw [hk0] at hk; exact pathChild_stable C (k' + 1) y (by omega) hk m1 m2 (by omega) (by omega)

lemma rootChild_props {α : Type*} [DecidableEq α] {S : Finset α} {g : α → Option α}
    (hg : Good S g) : ∀ f x, x ∈ S → iterOpt g f x = none → 1 ≤ f →
      rootChild g f x ∈ S ∧ g (rootChild g f x) = none := by
  intro f; induction f with
  | zero => intro _ _ _ h; omega
  | succ f ih =>
    intro x hx hix _
    dsimp [rootChild, iterOpt] at hix ⊢
    cases hgx : g x with
    | none => exact ⟨hx, hgx⟩
    | some y =>
      rw [hgx] at hix; dsimp only at hix ⊢
      rcases hg.2.1 x hx with h0 | ⟨y', hyS, hy'⟩
      · rw [hgx] at h0; cases h0
      · rw [hgx] at hy'; cases hy'
        cases hf : f with
        | zero => subst hf; simp [iterOpt] at hix
        | succ f' => subst hf; exact ih y hyS hix (by omega)

lemma pathChild_spec {α : Type*} [DecidableEq α] {g : α → Option α} {C : α} :
    ∀ f x D, pathChild g C f x = some D → ∃ m, iterOpt g m x = some D ∧ g D = some C
  | 0, _, _, h => by simp [pathChild] at h
  | f + 1, x, D, h => by
    dsimp [pathChild] at h
    cases hgx : g x with
    | none => rw [hgx] at h; cases h
    | some y =>
      rw [hgx] at h; dsimp only at h
      by_cases hyC : y = C
      · rw [if_pos hyC] at h; cases h; exact ⟨0, rfl, hyC ▸ hgx⟩
      · rw [if_neg hyC] at h
        obtain ⟨m, hm, hDC⟩ := pathChild_spec f y D h
        exact ⟨m + 1, by simp [iterOpt, hgx, hm], hDC⟩

lemma pathChild_self_none {α : Type*} [DecidableEq α] {S : Finset α} {g : α → Option α}
    (hg : Good S g) {x y : α} (hx : x ∈ S) (hgx : g x = some y) :
    pathChild g x S.card y = none := by
  cases hpc : pathChild g x S.card y with
  | none => rfl
  | some D =>
    obtain ⟨m, hm, hDx⟩ := pathChild_spec S.card y D hpc
    exfalso; apply reachNone_no_cycle (hg.2.2 x hx) (by omega : 1 ≤ m + 2)
    have h1 : iterOpt g 1 x = some y := by simp [iterOpt, hgx]
    rw [show m + 2 = 1 + (m + 1) by omega, iterOpt_add, h1]; dsimp only
    rw [show m + 1 = m + 1 from rfl, iterOpt_add, hm]; simp [iterOpt, hDx]

lemma rootChild_step {α : Type*} [DecidableEq α] {S : Finset α} {g : α → Option α}
    (hg : Good S g) {x y : α} (hx : x ∈ S) (hgx : g x = some y) :
    rootChild g S.card x = rootChild g S.card y := by
  obtain ⟨k, hk1, hkS, hkx⟩ := iterOpt_le_card hg hx
  have hk2 : 2 ≤ k := by
    by_contra hlt; have : k = 1 := by omega
    subst this; simp [iterOpt, hgx] at hkx
  have hky : iterOpt g (k - 1) y = none := by
    rw [show k = 1 + (k - 1) by omega, iterOpt_add] at hkx; simp [iterOpt, hgx] at hkx; exact hkx
  obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 := ⟨S.card - 1, by omega⟩
  calc rootChild g S.card x = rootChild g (m + 1) x := by rw [hm]
    _ = rootChild g m y := by dsimp [rootChild]; rw [hgx]
    _ = rootChild g S.card y := rootChild_stable (k - 1) y (by omega) hky m S.card (by omega) (by omega)

lemma pathChild_step {α : Type*} [DecidableEq α] {S : Finset α} {g : α → Option α}
    (hg : Good S g) {x y C : α} (hx : x ∈ S) (hgx : g x = some y) (hyC : y ≠ C) :
    pathChild g C S.card x = pathChild g C S.card y := by
  obtain ⟨k, hk1, hkS, hkx⟩ := iterOpt_le_card hg hx
  have hk2 : 2 ≤ k := by
    by_contra hlt; have : k = 1 := by omega
    subst this; simp [iterOpt, hgx] at hkx
  have hky : iterOpt g (k - 1) y = none := by
    rw [show k = 1 + (k - 1) by omega, iterOpt_add] at hkx; simp [iterOpt, hgx] at hkx; exact hkx
  obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 := ⟨S.card - 1, by omega⟩
  calc pathChild g C S.card x = pathChild g C (m + 1) x := by rw [hm]
    _ = pathChild g C m y := by dsimp [pathChild]; rw [hgx]; dsimp only; rw [if_neg hyC]
    _ = pathChild g C S.card y := pathChild_stable C (k - 1) y (by omega) hky m S.card (by omega) (by omega)

def PortalValid (P : Finset (W n)) (QC : W n → Finset (W n)) (portal : W n → W n) : Prop :=
  (∀ C ∉ P, portal C = ∅) ∧ ∀ C ∈ P, portal C ∈ QC C

def AttachValid (P : Finset (W n)) (Q0 : Finset (W n)) (QC : W n → Finset (W n))
    (g : W n → Option (W n)) (portal attach : W n → W n) : Prop :=
  (∀ C ∉ P, attach C = ∅) ∧ ∀ C ∈ P, match g C with
    | none => attach C ∈ Q0
    | some D => attach C ∈ (QC D).erase (portal D)

def glueProj (P : Finset (W n)) (g : W n → Option (W n)) (portal attach : W n → W n)
    (j k : Option (W n)) : W n :=
  match k with
  | none => match j with | none => ∅ | some E => attach (rootChild g P.card E)
  | some C => match j with
    | none => portal C
    | some E => match pathChild g C P.card E with
      | none => portal C
      | some D => attach D

noncomputable def glueBg (P : Finset (W n)) (g : W n → Option (W n)) (portal attach : W n → W n)
    (j : Option (W n)) : W n :=
  ((insert (none : Option (W n)) (P.image some)).erase j).biUnion (glueProj P g portal attach j)

noncomputable def gluePiece (P : Finset (W n)) (Q0 : Finset (W n)) (QC : W n → Finset (W n))
    (g : W n → Option (W n)) (portal attach : W n → W n) (j : Option (W n)) : Finset (W n) :=
  (match j with | none => Q0 | some C => QC C).image (· ∪ glueBg P g portal attach j)

noncomputable def glueSet (P : Finset (W n)) (Q0 : Finset (W n)) (QC : W n → Finset (W n))
    (g : W n → Option (W n)) (portal attach : W n → W n) : Finset (W n) :=
  gluePiece P Q0 QC g portal attach none ∪
    P.biUnion (fun C => gluePiece P Q0 QC g portal attach (some C))

lemma glueBg_disjoint {B : W n} {P : Finset (W n)} {Q0 : Finset (W n)} {QC : W n → Finset (W n)}
    (hP : partsCond B P) (hQ0 : Q0 ⊆ B.powerset) (hQC : ∀ C ∈ P, QC C ⊆ C.powerset)
    {g : W n → Option (W n)} (hg : Good P g) {portal attach : W n → W n}
    (hp : PortalValid P QC portal) (ha : AttachValid P Q0 QC g portal attach)
    {j : Option (W n)} (hj : j = none ∨ ∃ C ∈ P, j = some C) :
    Disjoint (glueBg P g portal attach j) (match j with | none => B | some C => C) := by
  rw [glueBg, Finset.disjoint_biUnion_left]
  intro k hk
  have hne : k ≠ j := (Finset.mem_erase.mp hk).1
  have hk_in : k = none ∨ ∃ D ∈ P, k = some D := by
    rcases Finset.mem_insert.mp (Finset.mem_erase.mp hk).2 with rfl | h
    · exact Or.inl rfl
    · obtain ⟨D, hDP, rfl⟩ := Finset.mem_image.mp h
      exact Or.inr ⟨D, hDP, rfl⟩
  have hsub : glueProj P g portal attach j k ⊆ (match k with | none => B | some D => D) := by
    rcases hk_in with rfl | ⟨D, hDP, rfl⟩
    · rcases hj with rfl | ⟨E, hEP, rfl⟩
      · exact absurd rfl hne
      · obtain ⟨k0, hk0_1, hk0_le, hk0_it⟩ := iterOpt_le_card hg hEP
        have hrc_eq := rootChild_stable k0 E hk0_1 hk0_it P.card k0 hk0_le le_rfl
        have hrc := rootChild_props hg k0 E hEP hk0_it hk0_1
        rw [← hrc_eq] at hrc
        have ha_mem := ha.2 (rootChild g P.card E) hrc.1
        rw [hrc.2] at ha_mem
        exact Finset.mem_powerset.mp (hQ0 ha_mem)
    · dsimp [glueProj]
      rcases hj with rfl | ⟨E, hEP, rfl⟩
      · dsimp only; exact Finset.mem_powerset.mp (hQC D hDP (hp.2 D hDP))
      · dsimp only; cases hpc : pathChild g D P.card E with
        | none => exact Finset.mem_powerset.mp (hQC D hDP (hp.2 D hDP))
        | some F =>
          dsimp only
          obtain ⟨m, hm, hFD⟩ := pathChild_spec P.card E F hpc
          have hFP : F ∈ P := by
            have aux : ∀ t x, x ∈ P → iterOpt g t x = some F → F ∈ P := by
              intro t; induction t with
              | zero => intro x hx e; simp [iterOpt] at e; exact e ▸ hx
              | succ t ih =>
                intro x hx e; dsimp [iterOpt] at e
                cases hgx : g x with
                | none => rw [hgx] at e; cases e
                | some y =>
                  rcases hg.2.1 x hx with h0 | ⟨y', hy', e'⟩
                  · rw [hgx] at h0; cases h0
                  · rw [hgx] at e'; cases e'; exact ih y hy' (by simpa [hgx] using e)
            exact aux m E hEP hm
          have ha_mem := ha.2 F hFP
          rw [hFD] at ha_mem
          exact Finset.mem_powerset.mp (hQC D hDP (Finset.erase_subset _ _ ha_mem))
  refine Finset.disjoint_of_subset_left hsub ?_
  rcases hk_in with rfl | ⟨D, hDP, rfl⟩ <;> rcases hj with rfl | ⟨E, hEP, rfl⟩
  · exact absurd rfl hne
  · exact (hP.1 E hEP).2.symm
  · exact (hP.1 D hDP).2
  · exact hP.2.1 D hDP E hEP (fun e => hne (congrArg some e))

lemma glue_attach_eq {P : Finset (W n)} {g : W n → Option (W n)} (hg : Good P g)
    (portal attach : W n → W n) {C : W n} (hCP : C ∈ P) :
    portal C ∪ glueBg P g portal attach (some C) =
      attach C ∪ glueBg P g portal attach (g C) := by
  let L := insert (none : Option (W n)) (P.image some)
  have h1P : 1 ≤ P.card := Finset.card_pos.mpr ⟨C, hCP⟩
  have hL : ∀ j : Option (W n), j ∈ L →
      ∀ x, x ∪ glueBg P g portal attach j =
        (L.biUnion (fun k => if k = j then x else glueProj P g portal attach j k)) := by
    intro j hj x; ext z
    simp only [Finset.mem_union, glueBg, Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · rintro (hzx | ⟨k, ⟨hne, hk⟩, hzk⟩)
      · exact ⟨j, hj, by rw [if_pos rfl]; exact hzx⟩
      · exact ⟨k, hk, by rw [if_neg hne]; exact hzk⟩
    · rintro ⟨k, hk, hzk⟩
      by_cases hkj : k = j
      · left; rwa [if_pos hkj] at hzk
      · right; rw [if_neg hkj] at hzk; exact ⟨k, ⟨hkj, hk⟩, hzk⟩
  have hC_in : (some C : Option (W n)) ∈ L := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hCP)
  have hgC_in : g C ∈ L := by
    rcases hg.2.1 C hCP with h0 | ⟨D, hDP, hD⟩
    · rw [h0]; exact Finset.mem_insert_self _ _
    · rw [hD]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hDP)
  rw [hL _ hC_in, hL _ hgC_in]
  refine Finset.biUnion_congr rfl fun k hk => ?_
  have hg_ne : g C ≠ some C := fun e => reachNone_no_cycle (hg.2.2 C hCP) le_rfl (by simp [iterOpt, e])
  rcases Finset.mem_insert.mp hk with rfl | hkP
  · have hkn : (none : Option (W n)) ≠ some C := by simp
    rw [if_neg hkn]
    rcases hgc : g C with _ | D
    · rw [if_pos rfl]; dsimp [glueProj]
      obtain ⟨m, hm⟩ : ∃ m, P.card = m + 1 := ⟨P.card - 1, by omega⟩
      rw [hm]; simp [rootChild, hgc]
    · have hne : (none : Option (W n)) ≠ some D := by simp
      rw [if_neg hne]; dsimp [glueProj]; rw [rootChild_step hg hCP hgc]
  · obtain ⟨F, hFP, rfl⟩ := Finset.mem_image.mp hkP
    by_cases hFC : F = C
    · subst hFC; rw [if_pos rfl, if_neg hg_ne.symm]
      rcases hgc : g F with _ | D
      · rfl
      · dsimp [glueProj]; rw [pathChild_self_none hg hCP hgc]
    · have hneC : some F ≠ some C := fun e => hFC (Option.some.inj e)
      rw [if_neg hneC]
      rcases hgc : g C with _ | D
      · have hne0 : (some F : Option (W n)) ≠ none := by simp
        rw [if_neg hne0]; dsimp [glueProj]
        obtain ⟨m, hm⟩ : ∃ m, P.card = m + 1 := ⟨P.card - 1, by omega⟩
        rw [hm]; simp [pathChild, hgc]
      · by_cases hFD : F = D
        · subst hFD; rw [if_pos rfl]; dsimp [glueProj]
          obtain ⟨m, hm⟩ : ∃ m, P.card = m + 1 := ⟨P.card - 1, by omega⟩
          rw [hm]; simp [pathChild, hgc]
        · have hneD : some F ≠ some D := fun e => hFD (Option.some.inj e)
          rw [if_neg hneD]; dsimp [glueProj]; rw [pathChild_step hg hCP hgc (Ne.symm hFD)]

lemma glueSet_realizes {a b : Fin n} (hab : a ≠ b) {B : W n} (ha : a ∈ B) (hb : b ∈ B)
    {P : Finset (W n)} (hP : partsCond B P) {Q0 : Finset (W n)} (hQ0 : Q0 ∈ pathPieces a b B)
    {QC : W n → Finset (W n)} (hQC : ∀ C ∈ P, QC C ∈ cyclePieces C)
    {g : W n → Option (W n)} (hg : Good P g) {portal attach : W n → W n}
    (hp : PortalValid P QC portal) (ha_v : AttachValid P Q0 QC g portal attach) :
    Realizes a b B P Q0 QC (glueSet P Q0 QC g portal attach) := by
  have hQ0_sub := pathPiece_subset hQ0
  have hQC_sub : ∀ C ∈ P, QC C ⊆ C.powerset := fun C hCP => by
    obtain ⟨c, hc, E, hE, hQeq⟩ := (mem_cyclePieces C (QC C)).mp (hQC C hCP)
    rw [hQeq]; exact cyclePiece_subset (hP.1 C hCP).1 hE hc
  have h2B : 2 ≤ B.card := by
    have hs : ({a, b} : W n) ⊆ B := Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
    simpa [Finset.card_pair hab] using Finset.card_le_card hs
  have hQ0_card : Q0.card = 2 * B.card := by
    obtain ⟨p, hp', bg, α, rfl⟩ := (mem_pathPieces B Q0).mp hQ0; exact pathPiece_card h2B hp'.1 bg α
  have hQC_card : ∀ C ∈ P, (QC C).card = 2 * C.card + 1 := fun C hCP => by
    obtain ⟨c, hc, E, hE, hQeq⟩ := (mem_cyclePieces C (QC C)).mp (hQC C hCP)
    rw [hQeq]; exact cyclePiece_card (hP.1 C hCP).1 hE
  let Pc := gluePiece P Q0 QC g portal attach
  let A := glueSet P Q0 QC g portal attach
  have hdis_B := glueBg_disjoint hP hQ0_sub hQC_sub hg hp ha_v (Or.inl rfl)
  have hdis_C : ∀ C ∈ P, Disjoint (glueBg P g portal attach (some C)) C := fun C hCP =>
    glueBg_disjoint hP hQ0_sub hQC_sub hg hp ha_v (Or.inr ⟨C, hCP, rfl⟩)
  have hsub_A : Pc none ⊆ A ∧ ∀ C ∈ P, Pc (some C) ⊆ A :=
    ⟨Finset.subset_union_left, fun C hCP =>
      (Finset.subset_biUnion_of_mem (fun C => Pc (some C)) hCP).trans Finset.subset_union_right⟩
  have hcard_T : ∀ m (T : Finset (W n)), T.card = m → T ⊆ P →
      (∀ C ∈ T, g C = none ∨ ∃ D ∈ T, g C = some D) →
      PieceAgree (B ∪ T.biUnion id) (Pc none ∪ T.biUnion (fun C => Pc (some C))) ∧
      (Pc none ∪ T.biUnion (fun C => Pc (some C))).card = 2 * B.card + ∑ C ∈ T, 2 * C.card := by
    intro m; induction m using Nat.strong_induction_on with
    | _ m ih =>
      rintro T rfl hTP hTclosed
      by_cases hTe : T = ∅
      · subst hTe; simp only [Finset.biUnion_empty, Finset.union_empty, Finset.sum_empty, add_zero]
        exact ⟨pieceAgree_image_union hQ0_sub hdis_B, (image_union_card hQ0_sub hdis_B).trans hQ0_card⟩
      · have hTn : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTe
        let depth : W n → Nat := fun C =>
          if h : C ∈ P then Nat.find (reachNone_iter (hg.2.2 C h)) else 0
        obtain ⟨C0, hC0T, hC0max⟩ := Finset.exists_max_image T depth hTn
        have hC0_no_child : ∀ D ∈ T, g D ≠ some C0 := by
          intro D hDT hDC0
          have hDP := hTP hDT; have hC0P := hTP hC0T
          have hexD := reachNone_iter (hg.2.2 D hDP)
          have hexC := reachNone_iter (hg.2.2 C0 hC0P)
          have hC0_spec := Nat.find_spec hexC
          have hD_spec := Nat.find_spec hexD
          have hle_max : depth D ≤ depth C0 := hC0max D hDT
          dsimp [depth] at hle_max; rw [dif_pos hDP, dif_pos hC0P] at hle_max
          set kD := Nat.find hexD; set kC := Nat.find hexC
          have hkD2 : 2 ≤ kD := by
            by_contra hlt; have : kD = 1 := by omega
            have hD2 := hD_spec.2; rw [this] at hD2; simp [iterOpt, hDC0] at hD2
          have hkD_prev : iterOpt g (kD - 1) C0 = none := by
            have := hD_spec.2
            rw [show kD = 1 + (kD - 1) by omega, iterOpt_add] at this
            simpa [iterOpt, hDC0] using this
          have hle_kC : kC ≤ kD - 1 := Nat.find_min' hexC ⟨by omega, hkD_prev⟩
          omega
        let T' := T.erase C0
        have hT'closed : ∀ D ∈ T', g D = none ∨ ∃ E ∈ T', g D = some E := by
          intro D hDT'
          have hDT := Finset.erase_subset C0 T hDT'
          rcases hTclosed D hDT with h0 | ⟨E, hET, hE⟩
          · exact Or.inl h0
          · exact Or.inr ⟨E, Finset.mem_erase.mpr ⟨fun e => hC0_no_child D hDT (e ▸ hE), hET⟩, hE⟩
        have hT'c : T'.card < T.card := Finset.card_erase_lt_of_mem hC0T
        obtain ⟨hAgree', hCard'⟩ := ih T'.card hT'c T' rfl (Finset.erase_subset _ _ |>.trans hTP) hT'closed
        have hC0P := hTP hC0T
        have hdis_blk : Disjoint C0 (B ∪ T'.biUnion id) := by
          rw [Finset.disjoint_union_right]; constructor
          · exact (hP.1 C0 hC0P).2
          · rw [Finset.disjoint_biUnion_right]; intro D hDT'
            exact hP.2.1 C0 hC0P D (hTP (Finset.erase_subset _ _ hDT'))
              (Finset.mem_erase.mp hDT').1.symm
        let UT' := Pc none ∪ T'.biUnion (fun C => Pc (some C))
        have hC0_agree := pieceAgree_image_union (hQC_sub C0 hC0P) (hdis_C C0 hC0P)
        have h_inter_le : (Pc (some C0) ∩ UT').card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
          obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx; obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
          ext z; by_cases hz : z ∈ C0
          · exact hAgree' x hx2 y hy2 z (Finset.disjoint_left.mp hdis_blk hz)
          · exact hC0_agree x hx1 y hy1 z hz
        have h_inter_pos : 1 ≤ (Pc (some C0) ∩ UT').card := by
          refine Finset.card_pos.mpr ⟨portal C0 ∪ glueBg P g portal attach (some C0),
            Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (hp.2 C0 hC0P), ?_⟩⟩
          rw [glue_attach_eq hg portal attach hC0P]
          rcases hTclosed C0 hC0T with h0 | ⟨D, hDT, hD⟩
          · rw [h0]; refine Finset.mem_union_left _ (Finset.mem_image_of_mem _ ?_)
            have ha0 := ha_v.2 C0 hC0P; rw [h0] at ha0; exact ha0
          · have hDC0 : D ≠ C0 := fun e => reachNone_no_cycle (hg.2.2 C0 hC0P) le_rfl (by simp [iterOpt, hD, e])
            have hDT' : D ∈ T' := Finset.mem_erase.mpr ⟨hDC0, hDT⟩
            rw [hD]; refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨D, hDT', Finset.mem_image_of_mem _ ?_⟩)
            have haD := ha_v.2 C0 hC0P; rw [hD] at haD; exact Finset.erase_subset _ _ haD
        have h_inter_eq : (Pc (some C0) ∩ UT').card = 1 := le_antisymm h_inter_le h_inter_pos
        obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp h_inter_eq
        have hw0_1 : w0 ∈ Pc (some C0) := (Finset.mem_inter.mp (hw0 ▸ Finset.mem_singleton_self w0)).1
        have hw0_2 : w0 ∈ UT' := (Finset.mem_inter.mp (hw0 ▸ Finset.mem_singleton_self w0)).2
        have hUeq : Pc none ∪ T.biUnion (fun C => Pc (some C)) = Pc (some C0) ∪ UT' := by
          rw [← Finset.insert_erase hC0T, Finset.biUnion_insert, Finset.union_left_comm _ _ _]
        have hBeq : B ∪ T.biUnion id = C0 ∪ (B ∪ T'.biUnion id) := by
          rw [← Finset.insert_erase hC0T, Finset.biUnion_insert, Finset.union_left_comm _ _ _]; rfl
        refine ⟨?_, ?_⟩
        · rw [hUeq, hBeq]; intro x hx y hy i hi
          have hi1 : i ∉ C0 := fun h => hi (Finset.mem_union_left _ h)
          have hi2 : i ∉ B ∪ T'.biUnion id := fun h => hi (Finset.mem_union_right _ h)
          have ag : ∀ z ∈ Pc (some C0) ∪ UT', i ∈ z ↔ i ∈ w0 := fun z hz => by
            rcases Finset.mem_union.mp hz with hz | hz
            · exact hC0_agree z hz w0 hw0_1 i hi1
            · exact hAgree' z hz w0 hw0_2 i hi2
          exact (ag x hx).trans (ag y hy).symm
        · have hc := Finset.card_union_add_card_inter (Pc (some C0)) UT'
          have hPc_card : (Pc (some C0)).card = 2 * C0.card + 1 :=
            (image_union_card (hQC_sub C0 hC0P) (hdis_C C0 hC0P)).trans (hQC_card C0 hC0P)
          dsimp [UT'] at hc; rw [← hUeq, h_inter_eq, hPc_card, hCard'] at hc
          have hsum_eq : ∑ C ∈ T, 2 * C.card = 2 * C0.card + ∑ C ∈ T', 2 * C.card := by
            rw [← Finset.insert_erase hC0T, Finset.sum_insert (Finset.notMem_erase C0 T)]
          omega
  refine ⟨?_, fun i => ?_, ⟨_, hdis_B, hsub_A.1⟩, fun C hCP => ⟨_, hdis_C C hCP, hsub_A.2 C hCP⟩⟩
  · have hPclosed : ∀ C ∈ P, g C = none ∨ ∃ D ∈ P, g C = some D := hg.2.1
    have hc := (hcard_T P.card P rfl Finset.Subset.rfl hPclosed).2
    have hsum : ∑ C ∈ P, 2 * C.card = 2 * ∑ C ∈ P, C.card := by rw [Finset.mul_sum]
    have hns := partsCond_card_sum ha hP
    change A.card = 2 * n; dsimp [A, glueSet]; rw [hc, hsum]; omega
  · have pairs_le : ∀ {w1 w2 : W n → Nat}, (∀ x, w1 x ≤ w2 x) → pairs w1 i ≤ pairs w2 i := fun hle =>
      Finset.sum_le_sum fun x _ => le_min ((min_le_left _ _).trans (hle x)) ((min_le_right _ _).trans (hle (insert i x)))
    by_cases hiB : i ∈ B
    · obtain ⟨p, hp', bg, α, hQeq⟩ := (mem_pathPieces B Q0).mp hQ0
      have himg : Finset.univ.image p = B := Finset.eq_of_subset_of_card_le
        (fun z hz => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz; exact hp'.2.1 j)
        (by rw [Finset.card_image_of_injective _ hp'.1, Finset.card_univ, Fintype.card_fin])
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (by rw [himg]; exact hiB)
      have hpQ : demand a b (p k) ≤ pairs (ind Q0) (p k) := hQeq ▸ pathPiece_pairs hab hp' bg α k
      rw [← pairs_image_union hQ0_sub hdis_B hiB] at hpQ
      exact hpQ.trans (pairs_le fun x => by
        unfold ind; split_ifs with h1 h2; exact le_rfl; exact absurd (hsub_A.1 h1) h2; exact Nat.zero_le _; exact le_rfl)
    · obtain ⟨C, hCP, hiC⟩ := hP.2.2 i hiB
      obtain ⟨c, hc, E, hE, hQeq⟩ := (mem_cyclePieces C (QC C)).mp (hQC C hCP)
      have hia : i ≠ a := fun e => Finset.disjoint_left.mp (hP.1 C hCP).2 (e ▸ hiC) ha
      have hib : i ≠ b := fun e => Finset.disjoint_left.mp (hP.1 C hCP).2 (e ▸ hiC) hb
      have hpC : 3 ≤ pairs (ind (QC C)) i := hQeq ▸ cyclePiece_pairs (hP.1 C hCP).1 hE c hiC
      rw [← pairs_image_union (hQC_sub C hCP) (hdis_C C hCP) hiC] at hpC
      have hd3 : demand a b i = 3 := by simp [demand, hia, hib]
      rw [hd3]
      exact hpC.trans (pairs_le fun x => by
        unfold ind; split_ifs with h1 h2; exact le_rfl; exact absurd (hsub_A.2 C hCP h1) h2; exact Nat.zero_le _; exact le_rfl)

lemma no_cycle_blocks {L : Finset (Option (W n))}
    {blk : Option (W n) → W n} {Pc : Option (W n) → Finset (W n)}
    (hdis : ∀ j ∈ L, ∀ k ∈ L, j ≠ k → Disjoint (blk j) (blk k))
    (hAgree : ∀ j ∈ L, PieceAgree (blk j) (Pc j))
    (nodes : List (Option (W n))) (verts : List (W n))
    (hlen : nodes.length = verts.length) (h2 : 2 ≤ nodes.length)
    (hnd : nodes.Nodup) (hmem : ∀ j ∈ nodes, j ∈ L)
    (hstep : ∀ (i : Nat) (hi : i < nodes.length),
      verts[i]'(hlen ▸ hi) ∈ Pc (nodes[i]'hi) ∧
      verts[i]'(hlen ▸ hi) ∈ Pc (nodes[(i + 1) % nodes.length]'(Nat.mod_lt _ (by omega)))) :
    ∀ (i : Nat) (hi : i < verts.length), verts[i]'hi = verts[0]'(by omega) := by
  have hcyc_eq : ∀ (s : Nat) (hs : s < nodes.length),
      verts[s]'(hlen ▸ hs) = verts[(s + nodes.length - 1) % nodes.length]'(hlen ▸ Nat.mod_lt _ (by omega)) := by
    intro s hs
    let k := nodes.length
    let prev (r : Nat) : Nat := (r + k - 1) % k
    have hprev_succ : ∀ r < k, (prev r + 1) % k = r := fun r hr => by
      dsimp [prev]; by_cases hr0 : r = 0
      · subst hr0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k), Nat.sub_add_cancel (by omega), Nat.mod_self]
      · rw [show r + k - 1 = (r - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r - 1 < k),
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0), Nat.mod_eq_of_lt hr]
    have hget_n : ∀ {a b} (ha : a < nodes.length) (hb : b < nodes.length),
        a = b → nodes[a]'ha = nodes[b]'hb := by rintro a _ ha hb rfl; rfl
    have hget_v : ∀ {a b} (ha : a < verts.length) (hb : b < verts.length),
        a = b → verts[a]'ha = verts[b]'hb := by rintro a _ ha hb rfl; rfl
    have hblk_eq : ∀ (t : Nat) (ht : t < k), ∀ z ∈ blk (nodes[s]'hs),
        z ∈ verts[(s + t) % k]'(hlen ▸ Nat.mod_lt _ (by omega)) ↔ z ∈ verts[s]'(hlen ▸ hs) := by
      intro t; induction t with
      | zero => intro _ z _; rw [hget_v _ (hlen ▸ hs) (by rw [Nat.add_zero, Nat.mod_eq_of_lt hs])]
      | succ t ih =>
        intro ht z hz
        have hk_len : k = nodes.length := rfl
        have hsk : s < k := hs
        have hnext_idx : (s + (t + 1)) % k ≠ s := fun e => by
          by_cases hst : s + (t + 1) < k
          · rw [Nat.mod_eq_of_lt hst] at e; omega
          · rw [Nat.mod_eq_sub_mod (by omega : k ≤ s + (t + 1)), Nat.mod_eq_of_lt (by omega : s + (t + 1) - k < k)] at e; omega
        have idx_lt := Nat.mod_lt (s + t) (by omega : 0 < k)
        have idx1_lt := Nat.mod_lt (s + (t + 1)) (by omega : 0 < k)
        have idx1_eq : ((s + t) % k + 1) % k = (s + (t + 1)) % k := by
          rw [Nat.add_mod ((s + t) % k) 1 k, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        have h2' := (hstep ((s + t) % k) idx_lt).2
        rw [hget_n _ idx1_lt idx1_eq] at h2'
        have h1' := (hstep ((s + (t + 1)) % k) idx1_lt).1
        have hnodes_ne : nodes[(s + (t + 1)) % k]'idx1_lt ≠ nodes[s]'hs := fun e =>
          hnext_idx ((List.Nodup.getElem_inj_iff hnd).mp e)
        have hz_not : z ∉ blk (nodes[(s + (t + 1)) % k]'idx1_lt) := Finset.disjoint_right.mp
          (hdis _ (hmem _ (List.getElem_mem idx1_lt)) _ (hmem _ (List.getElem_mem hs)) hnodes_ne) hz
        have hrec := hAgree _ (hmem _ (List.getElem_mem idx1_lt)) _ h1' _ h2' z hz_not
        exact hrec.trans (ih (by omega) z hz)
    have hprev_eq : (s + (k - 1)) % k = (s + k - 1) % k := by congr 1; dsimp [k]; omega
    have hmem_s := (hstep s hs).1
    have hmem_p := (hstep (prev s) (Nat.mod_lt _ (by dsimp [k]; omega))).2
    have hp_lt := Nat.mod_lt (s + k - 1) (by dsimp [k]; omega : 0 < k)
    have hps : (prev s + 1) % k = s := hprev_succ s hs
    ext z; by_cases hz : z ∈ blk (nodes[s]'hs)
    · have htmp := hblk_eq (k - 1) (by dsimp [k]; omega) z hz
      rw [hget_v _ (hlen ▸ hp_lt) hprev_eq] at htmp
      exact htmp.symm
    · have h1 := hmem_p; rw [hget_n _ hs hps] at h1
      exact hAgree _ (hmem _ (List.getElem_mem hs)) _ hmem_s _ h1 z hz
  have hall_eq : ∀ d (hd : d < nodes.length),
      verts[d]'(hlen ▸ hd) = verts[0]'(by omega) := by
    intro d; induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have h1 := hcyc_eq (d + 1) hd
      have hidx : (d + 1 + nodes.length - 1) % nodes.length = d := by
        rw [show d + 1 + nodes.length - 1 = d + nodes.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      simp only [hidx] at h1
      exact h1.trans (ih (by omega))
  intro i hi; exact hall_eq i (hlen ▸ hi)

lemma unique_tree_of_pieces {P : Finset (W n)} {B : W n} (hP : partsCond B P)
    {Pc : Option (W n) → Finset (W n)}
    (hAgree : ∀ j ∈ insert (none : Option (W n)) (P.image some),
      PieceAgree (match j with | none => B | some C => C) (Pc j))
    {g1 g2 : W n → Option (W n)} (hg1 : Good P g1) (hg2 : Good P g2)
    {y1 y2 : W n → W n}
    (hy1 : ∀ C ∈ P, y1 C ∈ Pc (some C) ∩ Pc (g1 C))
    (hy2 : ∀ C ∈ P, y2 C ∈ Pc (some C) ∩ Pc (g2 C))
    (hne1 : ∀ C ∈ P, ∀ D, g1 C = some D → y1 C ≠ y1 D)
    (hne2 : ∀ C ∈ P, ∀ D, g2 C = some D → y2 C ≠ y2 D) :
    ∀ C ∈ P, g1 C = g2 C ∧ y1 C = y2 C := by
  let L := insert (none : Option (W n)) (P.image some)
  let blk : Option (W n) → W n := fun j => match j with | none => B | some C => C
  have hdis : ∀ j ∈ L, ∀ k ∈ L, j ≠ k → Disjoint (blk j) (blk k) := by
    intro j hj k hk hjk
    rcases Finset.mem_insert.mp hj with rfl | hjP <;> rcases Finset.mem_insert.mp hk with rfl | hkP
    · exact absurd rfl hjk
    · obtain ⟨C, hCP, rfl⟩ := Finset.mem_image.mp hkP; exact (hP.1 C hCP).2.symm
    · obtain ⟨C, hCP, rfl⟩ := Finset.mem_image.mp hjP; exact (hP.1 C hCP).2
    · obtain ⟨C, hCP, rfl⟩ := Finset.mem_image.mp hjP
      obtain ⟨D, hDP, rfl⟩ := Finset.mem_image.mp hkP
      exact hP.2.1 C hCP D hDP (fun e => hjk (congrArg some e))
  intro C hCP
  by_contra hdiff
  have mkPath (g : W n → Option (W n)) (hg : Good P g) (y : W n → W n)
      (hy : ∀ D ∈ P, y D ∈ Pc (some D) ∩ Pc (g D)) :
      ∃ (k : Nat) (p : Nat → Option (W n)) (v : Nat → W n),
        1 ≤ k ∧ p 0 = some C ∧ p k = none ∧
        (∀ i ≤ k, p i ∈ L) ∧ (∀ i < k, ∃ u ∈ P, p i = some u ∧ p (i + 1) = g u ∧ v i = y u) ∧
        (∀ i j, i ≤ k → j ≤ k → p i = p j → i = j) := by
    let hex := reachNone_iter (hg.2.2 C hCP)
    let k := Nat.find hex
    have hk := Nat.find_spec hex
    have hkmin : ∀ j < k, ¬ (1 ≤ j ∧ iterOpt g j C = none) := fun j hj => Nat.find_min hex hj
    let p (i : Nat) := iterOpt g i C
    have hp_mem : ∀ i < k, ∃ u ∈ P, p i = some u := by
      intro i hi; induction i with
      | zero => exact ⟨C, hCP, rfl⟩
      | succ i ih =>
        obtain ⟨u, huP, hu⟩ := ih (by omega)
        rcases hg.2.1 u huP with h0 | ⟨w, hwP, hw⟩
        · exfalso; apply hkmin (i + 1) hi; refine ⟨by omega, ?_⟩
          dsimp [p] at hu; rw [show i + 1 = i + 1 from rfl, iterOpt_add, hu]; simp [iterOpt, h0]
        · refine ⟨w, hwP, ?_⟩; dsimp [p] at hu ⊢; rw [iterOpt_add, hu]; simp [iterOpt, hw]
    let v (i : Nat) : W n := match p i with | none => ∅ | some u => y u
    refine ⟨k, p, v, hk.1, rfl, hk.2, fun i hi => ?_, fun i hi => ?_, fun i j hi hj e => ?_⟩
    · by_cases hik : i < k
      · obtain ⟨u, huP, hu⟩ := hp_mem i hik
        rw [hu]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ huP)
      · have : i = k := by omega
        subst this; dsimp [p]; rw [hk.2]; exact Finset.mem_insert_self _ _
    · obtain ⟨u, huP, hu⟩ := hp_mem i hi
      refine ⟨u, huP, hu, ?_, by dsimp [v]; rw [hu]⟩
      dsimp [p] at hu ⊢; rw [show i + 1 = i + 1 from rfl, iterOpt_add, hu]; dsimp [iterOpt]
      cases g u <;> rfl
    · have hlt_contra : ∀ i j, i < j → i ≤ k → j ≤ k → p i = p j → False := by
        intro i j hlt hi hj e
        by_cases hjk : j = k
        · subst hjk; obtain ⟨u, _, hu⟩ := hp_mem i (by omega)
          have hp_k : p k = none := hk.2
          rw [hu, hp_k] at e; cases e
        · apply hkmin (i + (k - j)) (by omega)
          refine ⟨by omega, ?_⟩
          have hsum : iterOpt g k C = none := hk.2
          dsimp [p] at e
          rw [show k = j + (k - j) by omega, iterOpt_add, ← e] at hsum
          rw [iterOpt_add]; exact hsum
      rcases lt_trichotomy i j with hlt | rfl | hlt
      · exact absurd e (hlt_contra i j hlt hi hj)
      · rfl
      · exact absurd e.symm (hlt_contra j i hlt hj hi)
  obtain ⟨k1, p1, v1, hk1_1, hp1_0, hp1_k, hp1_L, hp1_step, hp1_inj⟩ := mkPath g1 hg1 y1 hy1
  obtain ⟨k2, p2, v2, hk2_1, hp2_0, hp2_k, hp2_L, hp2_step, hp2_inj⟩ := mkPath g2 hg2 y2 hy2
  let Pmeet (i : Nat) := 1 ≤ i ∧ i ≤ k1 ∧ ∃ j, 1 ≤ j ∧ j ≤ k2 ∧ p1 i = p2 j
  have hmeet : ∃ i, Pmeet i := ⟨k1, hk1_1, le_rfl, k2, hk2_1, le_rfl, hp1_k.trans hp2_k.symm⟩
  let i0 := Nat.find hmeet
  have hi0 := Nat.find_spec hmeet
  obtain ⟨j0, hj0_1, hj0_le, hij⟩ := hi0.2.2
  have hi0_min : ∀ i < i0, ¬ Pmeet i := fun i hi => Nat.find_min hmeet hi
  by_cases h11 : i0 = 1 ∧ j0 = 1
  · obtain ⟨hi0_eq, hj0_eq⟩ := h11
    obtain ⟨u1, hu1P, hu1, hg1u, hv1⟩ := hp1_step 0 (by omega)
    obtain ⟨u2, hu2P, hu2, hg2u, hv2⟩ := hp2_step 0 (by omega)
    rw [hp1_0] at hu1; cases hu1; rw [hp2_0] at hu2; cases hu2
    have hgeq : g1 C = g2 C := by
      have hij' : p1 i0 = p2 j0 := hij
      rw [hi0_eq, hj0_eq] at hij'; rw [← hg1u, ← hg2u]; exact hij'
    have hyne : y1 C ≠ y2 C := fun e => hdiff ⟨hgeq, e⟩
    have hnodes : ([some C, g1 C] : List (Option (W n))).Nodup := by
      simp; rw [← hg1u]; exact fun e => by have := hp1_inj 0 1 (by omega) (by omega) (hp1_0.trans e); omega
    have hhall := no_cycle_blocks hdis hAgree [some C, g1 C] [y1 C, y2 C] rfl le_rfl hnodes
      (fun j hj => by simp at hj; rcases hj with rfl | rfl; exact hp1_0 ▸ hp1_L 0 (by omega); exact hg1u ▸ hp1_L 1 (by omega))
      (fun i hi => by
        dsimp at hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < 2),
            List.getElem_cons_zero, List.getElem_cons_succ]
          exact ⟨(Finset.mem_inter.mp (hy1 C hCP)).1, (Finset.mem_inter.mp (hy1 C hCP)).2⟩
        · simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.mod_self,
            List.getElem_cons_zero, List.getElem_cons_succ]
          have hy2' := Finset.mem_inter.mp (hy2 C hCP); rw [← hgeq] at hy2'
          exact ⟨hy2'.2, hy2'.1⟩)
    exact hyne (hhall 1 (by dsimp; omega)).symm
  · let nodes : List (Option (W n)) := (List.range i0).map p1 ++ (List.range j0).reverse.map (fun j => p2 (j + 1))
    let verts : List (W n) := (List.range i0).map v1 ++ (List.range j0).reverse.map v2
    have hlen_n : nodes.length = i0 + j0 := by simp [nodes]
    have hlen_v : verts.length = i0 + j0 := by simp [verts]
    have h3 : 3 ≤ nodes.length := by rw [hlen_n]; omega
    have hnd : nodes.Nodup := by
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · exact List.Nodup.map_on (fun a ha b hb e => hp1_inj a b (by simp at ha; omega) (by simp at hb; omega) e) List.nodup_range
      · exact List.Nodup.map_on (fun a ha b hb e => by
          have := hp2_inj (a + 1) (b + 1) (by simp at ha; omega) (by simp at hb; omega) e; omega)
          (List.nodup_reverse.mpr List.nodup_range)
      · intro x hx y hy e; subst e
        simp only [List.mem_map, List.mem_range, List.mem_reverse] at hx hy
        obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, hb_eq⟩ := hy
        by_cases ha0 : a = 0
        · subst ha0; rw [hp1_0, ← hp2_0] at hb_eq
          have := hp2_inj 0 (b + 1) (by omega) (by omega) hb_eq.symm; omega
        · exact hi0_min a ha ⟨by omega, by omega, b + 1, by omega, by omega, hb_eq.symm⟩
    have hmem : ∀ j ∈ nodes, j ∈ L := fun j hj => by
      simp only [nodes, List.mem_append, List.mem_map, List.mem_range, List.mem_reverse] at hj
      rcases hj with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · exact hp1_L a (by omega)
      · exact hp2_L (b + 1) (by omega)
    have hget_n1 : ∀ (i : Nat) (hi : i < i0), nodes[i]'(by rw [hlen_n]; omega) = p1 i := fun i hi => by
      simp [nodes, hi]
    have hget_n2 : ∀ (t : Nat) (ht : t < j0),
        nodes[i0 + t]'(by rw [hlen_n]; omega) = p2 (j0 - t) := fun t ht => by
      dsimp [nodes]; rw [List.getElem_append_right (by simp)]
      simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_reverse,
        List.getElem_range]; congr 1; omega
    have hget_v1 : ∀ (i : Nat) (hi : i < i0), verts[i]'(by rw [hlen_v]; omega) = v1 i := fun i hi => by
      simp [verts, hi]
    have hget_v2 : ∀ (t : Nat) (ht : t < j0),
        verts[i0 + t]'(by rw [hlen_v]; omega) = v2 (j0 - 1 - t) := fun t ht => by
      dsimp [verts]; rw [List.getElem_append_right (by simp)]
      simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_reverse,
        List.getElem_range]; congr 1; omega
    have hget_n : ∀ {a b} (ha : a < nodes.length) (hb : b < nodes.length),
        a = b → nodes[a]'ha = nodes[b]'hb := by rintro a _ ha hb rfl; rfl
    have hget_v : ∀ {a b} (ha : a < verts.length) (hb : b < verts.length),
        a = b → verts[a]'ha = verts[b]'hb := by rintro a _ ha hb rfl; rfl
    have hstep : ∀ (i : Nat) (hi : i < nodes.length),
        verts[i]'(by rw [hlen_v, ← hlen_n]; exact hi) ∈ Pc (nodes[i]'hi) ∧
        verts[i]'(by rw [hlen_v, ← hlen_n]; exact hi) ∈
          Pc (nodes[(i + 1) % nodes.length]'(Nat.mod_lt _ (by omega))) := by
      intro i hi
      by_cases hii : i < i0
      · rw [hget_v1 i hii, hget_n1 i hii]
        obtain ⟨u, huP, hu, hgu, hvu⟩ := hp1_step i (by omega)
        have hn1 : nodes[(i + 1) % nodes.length]'(Nat.mod_lt _ (by omega)) = p1 (i + 1) := by
          rw [hget_n (b := i + 1) _ (by rw [hlen_n]; omega) (Nat.mod_eq_of_lt (by rw [hlen_n]; omega))]
          by_cases hil : i + 1 < i0
          · exact hget_n1 (i + 1) hil
          · have hthis : i + 1 = i0 + 0 := by omega
            have hij' : p1 i0 = p2 j0 := hij
            rw [hget_n (b := i0 + 0) _ (by rw [hlen_n]; omega) hthis, hget_n2 0 (by omega), Nat.sub_zero, ← hij']
            congr 1; omega
        rw [hn1, hu, hgu, hvu]; exact Finset.mem_inter.mp (hy1 u huP)
      · have ht : i - i0 < j0 := by rw [hlen_n] at hi; omega
        have hi_eq : i = i0 + (i - i0) := by omega
        have hn0 : nodes[i]'hi = p2 (j0 - (i - i0)) :=
          (hget_n hi (by rw [hlen_n]; omega) hi_eq).trans (hget_n2 (i - i0) ht)
        have hv0 : verts[i]'(by rw [hlen_v, ← hlen_n]; exact hi) = v2 (j0 - 1 - (i - i0)) :=
          (hget_v _ (by rw [hlen_v]; omega) hi_eq).trans (hget_v2 (i - i0) ht)
        have hn1 : nodes[(i + 1) % nodes.length]'(Nat.mod_lt _ (by omega)) = p2 (j0 - 1 - (i - i0)) := by
          by_cases hlast : i + 1 = nodes.length
          · rw [hget_n (b := 0) _ (by omega) (by rw [hlast, Nat.mod_self]), hget_n1 0 (by omega), hp1_0, ← hp2_0]
            congr 1; rw [hlen_n] at hlast; omega
          · rw [hget_n (b := i + 1) _ (by rw [hlen_n]; omega) (Nat.mod_eq_of_lt (by omega))]
            have ht1 : i - i0 + 1 < j0 := by rw [hlen_n] at hi hlast; omega
            rw [hget_n (b := i0 + (i - i0 + 1)) _ (by rw [hlen_n]; omega) (by omega), hget_n2 (i - i0 + 1) ht1]
            congr 1; omega
        rw [hv0, hn0, hn1]
        obtain ⟨u, huP, hu, hgu, hvu⟩ := hp2_step (j0 - 1 - (i - i0)) (by omega)
        have hu1 : j0 - 1 - (i - i0) + 1 = j0 - (i - i0) := by omega
        rw [hu1] at hgu; rw [hu, hgu, hvu]
        have hm := Finset.mem_inter.mp (hy2 u huP)
        exact ⟨hm.2, hm.1⟩
    have hhall := no_cycle_blocks hdis hAgree nodes verts (hlen_n.trans hlen_v.symm) (by omega) hnd hmem hstep
    by_cases hi2 : 2 ≤ i0
    · have he := (hhall 1 (by rw [hlen_v]; omega))
      rw [hget_v1 0 (by omega), hget_v1 1 (by omega)] at he
      obtain ⟨u0, hu0P, hu0, hg0, hv0⟩ := hp1_step 0 (by omega)
      obtain ⟨u1, hu1P, hu1, hg1', hv1⟩ := hp1_step 1 (by omega)
      rw [hp1_0] at hu0; cases hu0; dsimp at hg0
      rw [hg0] at hu1; exact hne1 C hCP u1 hu1 (by rw [← hv0, ← hv1, he.symm])
    · have hj2 : 2 ≤ j0 := by omega
      have he1 := hhall (i0 + (j0 - 1)) (by rw [hlen_v]; omega)
      have he2 := hhall (i0 + (j0 - 2)) (by rw [hlen_v]; omega)
      rw [hget_v2 (j0 - 1) (by omega)] at he1
      rw [hget_v2 (j0 - 2) (by omega)] at he2
      have hidx0 : j0 - 1 - (j0 - 1) = 0 := by omega
      have hidx1 : j0 - 1 - (j0 - 2) = 1 := by omega
      rw [hidx0] at he1; rw [hidx1] at he2
      obtain ⟨u0, hu0P, hu0, hg0, hv0⟩ := hp2_step 0 (by omega)
      obtain ⟨u1, hu1P, hu1, hg1', hv1⟩ := hp2_step 1 (by omega)
      rw [hp2_0] at hu0; cases hu0; dsimp at hg0
      rw [hg0] at hu1
      exact hne2 C hCP u1 hu1 (by rw [← hv0, ← hv1, he1, he2])

lemma glueSet_inj {a b : Fin n} (hab : a ≠ b) {B : W n} (ha : a ∈ B) (hb : b ∈ B)
    {P : Finset (W n)} (hP : partsCond B P) {Q0 : Finset (W n)} (hQ0 : Q0 ∈ pathPieces a b B)
    {QC : W n → Finset (W n)} (hQC : ∀ C ∈ P, QC C ∈ cyclePieces C)
    {g1 g2 : W n → Option (W n)} (hg1 : Good P g1) (hg2 : Good P g2)
    {portal1 portal2 attach1 attach2 : W n → W n}
    (hp1 : PortalValid P QC portal1) (hp2 : PortalValid P QC portal2)
    (ha1 : AttachValid P Q0 QC g1 portal1 attach1) (ha2 : AttachValid P Q0 QC g2 portal2 attach2)
    (heq : glueSet P Q0 QC g1 portal1 attach1 = glueSet P Q0 QC g2 portal2 attach2) :
    g1 = g2 ∧ portal1 = portal2 ∧ attach1 = attach2 := by
  have hQ0_sub := pathPiece_subset hQ0
  have hQC_sub : ∀ C ∈ P, QC C ⊆ C.powerset := fun C hCP => by
    obtain ⟨c, hc, E, hE, hQeq⟩ := (mem_cyclePieces C (QC C)).mp (hQC C hCP)
    rw [hQeq]; exact cyclePiece_subset (hP.1 C hCP).1 hE hc
  have hR1 := glueSet_realizes hab ha hb hP hQ0 hQC hg1 hp1 ha1
  have hdisB1 := glueBg_disjoint hP hQ0_sub hQC_sub hg1 hp1 ha1 (Or.inl rfl)
  have hdisB2 := glueBg_disjoint hP hQ0_sub hQC_sub hg2 hp2 ha2 (Or.inl rfl)
  have hdisC1 : ∀ C ∈ P, Disjoint (glueBg P g1 portal1 attach1 (some C)) C := fun C hCP =>
    glueBg_disjoint hP hQ0_sub hQC_sub hg1 hp1 ha1 (Or.inr ⟨C, hCP, rfl⟩)
  have hdisC2 : ∀ C ∈ P, Disjoint (glueBg P g2 portal2 attach2 (some C)) C := fun C hCP =>
    glueBg_disjoint hP hQ0_sub hQC_sub hg2 hp2 ha2 (Or.inr ⟨C, hCP, rfl⟩)
  have hu := realized_bg_unique hab ha hb hP hQ0 hQC hR1
  have hbg_B : glueBg P g1 portal1 attach1 none = glueBg P g2 portal2 attach2 none :=
    hu.2.1.unique ⟨hdisB1, Finset.subset_union_left⟩
      ⟨hdisB2, heq ▸ Finset.subset_union_left⟩
  have hbg_C : ∀ C ∈ P, glueBg P g1 portal1 attach1 (some C) = glueBg P g2 portal2 attach2 (some C) :=
    fun C hCP => (hu.2.2 C hCP).unique
      ⟨hdisC1 C hCP, (Finset.subset_biUnion_of_mem (fun C => gluePiece P Q0 QC g1 portal1 attach1 (some C)) hCP).trans Finset.subset_union_right⟩
      ⟨hdisC2 C hCP, heq ▸ (Finset.subset_biUnion_of_mem (fun C => gluePiece P Q0 QC g2 portal2 attach2 (some C)) hCP).trans Finset.subset_union_right⟩
  let Pc := gluePiece P Q0 QC g1 portal1 attach1
  have hPc_eq : ∀ j ∈ insert (none : Option (W n)) (P.image some),
      gluePiece P Q0 QC g2 portal2 attach2 j = Pc j := by
    intro j hj; rcases Finset.mem_insert.mp hj with rfl | hjP
    · simp [Pc, gluePiece, hbg_B]
    · obtain ⟨C, hCP, rfl⟩ := Finset.mem_image.mp hjP; simp [Pc, gluePiece, hbg_C C hCP]
  have hAgree : ∀ j ∈ insert (none : Option (W n)) (P.image some),
      PieceAgree (match j with | none => B | some C => C) (Pc j) := by
    intro j hj; rcases Finset.mem_insert.mp hj with rfl | hjP
    · exact pieceAgree_image_union hQ0_sub hdisB1
    · obtain ⟨C, hCP, rfl⟩ := Finset.mem_image.mp hjP; exact pieceAgree_image_union (hQC_sub C hCP) (hdisC1 C hCP)
  let mkY (g : W n → Option (W n)) (p a : W n → W n) (C : W n) := p C ∪ glueBg P g p a (some C)
  have hmemY (g : W n → Option (W n)) (hg : Good P g) (p a : W n → W n)
      (hp : PortalValid P QC p) (ha_v : AttachValid P Q0 QC g p a)
      (hPeq : ∀ j ∈ insert (none : Option (W n)) (P.image some), gluePiece P Q0 QC g p a j = Pc j) :
      (∀ C ∈ P, mkY g p a C ∈ Pc (some C) ∩ Pc (g C)) ∧
      (∀ C ∈ P, ∀ D, g C = some D → mkY g p a C ≠ mkY g p a D) := by
    refine ⟨fun C hCP => Finset.mem_inter.mpr ⟨?_, ?_⟩, fun C hCP D hD e => ?_⟩
    · rw [← hPeq (some C) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hCP))]
      exact Finset.mem_image_of_mem _ (hp.2 C hCP)
    · have hgC_in : g C ∈ insert (none : Option (W n)) (P.image some) := by
        rcases hg.2.1 C hCP with h0 | ⟨D, hDP, hD⟩
        · rw [h0]; exact Finset.mem_insert_self _ _
        · rw [hD]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hDP)
      rw [← hPeq (g C) hgC_in]; dsimp [mkY]; rw [glue_attach_eq hg p a hCP]
      refine Finset.mem_image_of_mem _ ?_
      have hav := ha_v.2 C hCP
      rcases hg.2.1 C hCP with h0 | ⟨D, hDP, hD⟩
      · rw [h0] at hav ⊢; exact hav
      · rw [hD] at hav ⊢; exact Finset.erase_subset _ _ hav
    · have hDP : D ∈ P := by
        rcases hg.2.1 C hCP with h0 | ⟨D', hD'P, hD'⟩
        · rw [hD] at h0; cases h0
        · rw [hD] at hD'; cases hD'; exact hD'P
      have hdisD := glueBg_disjoint hP hQ0_sub hQC_sub hg hp ha_v (Or.inr ⟨D, hDP, rfl⟩)
      have haD := ha_v.2 C hCP; rw [hD] at haD
      have ha_sub : a C ⊆ D := Finset.mem_powerset.mp (hQC_sub D hDP (Finset.erase_subset _ _ haD))
      have hp_sub : p D ⊆ D := Finset.mem_powerset.mp (hQC_sub D hDP (hp.2 D hDP))
      have he_inter := congrArg (· ∩ D) e
      dsimp [mkY] at he_inter
      rw [glue_attach_eq hg p a hCP, hD] at he_inter
      have h_int (u : W n) (hu : u ⊆ D) : (u ∪ glueBg P g p a (some D)) ∩ D = u := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hz⟩ => h.resolve_right (fun hbg => Finset.disjoint_left.mp hdisD hbg hz),
          fun h => ⟨Or.inl h, hu h⟩⟩
      rw [h_int _ ha_sub, h_int _ hp_sub] at he_inter
      exact (Finset.mem_erase.mp haD).1 he_inter
  have hy1 := hmemY g1 hg1 portal1 attach1 hp1 ha1 (fun _ _ => rfl)
  have hy2 := hmemY g2 hg2 portal2 attach2 hp2 ha2 hPc_eq
  have huniq := unique_tree_of_pieces hP hAgree hg1 hg2 hy1.1 hy2.1 hy1.2 hy2.2
  have hg_eq : g1 = g2 := funext fun C => if h : C ∈ P then (huniq C h).1 else (hg1.1 C h).trans (hg2.1 C h).symm
  have h_int (u bg D : W n) (hu : u ⊆ D) (hdis : Disjoint bg D) : (u ∪ bg) ∩ D = u := by
    ext z; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨h, hz⟩ => h.resolve_right (fun hbg => Finset.disjoint_left.mp hdis hbg hz), fun h => ⟨Or.inl h, hu h⟩⟩
  have hp_eq : portal1 = portal2 := funext fun C => by
    by_cases hCP : C ∈ P
    · have heC := congrArg (· ∩ C) (huniq C hCP).2; dsimp [mkY] at heC
      rwa [h_int _ _ C (Finset.mem_powerset.mp (hQC_sub C hCP (hp1.2 C hCP))) (hdisC1 C hCP),
        h_int _ _ C (Finset.mem_powerset.mp (hQC_sub C hCP (hp2.2 C hCP))) (hdisC2 C hCP)] at heC
    · exact (hp1.1 C hCP).trans (hp2.1 C hCP).symm
  have ha_eq : attach1 = attach2 := funext fun C => by
    by_cases hCP : C ∈ P
    · have he' := (huniq C hCP).2; dsimp [mkY] at he'
      rw [glue_attach_eq hg1 portal1 attach1 hCP, glue_attach_eq hg2 portal2 attach2 hCP, ← hg_eq] at he'
      dsimp only at hdisB1 hdisB2
      rcases hg1.2.1 C hCP with h0 | ⟨D, hDP, hD⟩
      · have heB := congrArg (· ∩ B) he'; rw [h0] at heB
        have ha1B := ha1.2 C hCP; have ha2B := ha2.2 C hCP; rw [← hg_eq] at ha2B; rw [h0] at ha1B ha2B
        dsimp only at ha1B ha2B
        rw [← hg_eq] at hdisB2
        rwa [h_int _ _ B (Finset.mem_powerset.mp (hQ0_sub ha1B)) hdisB1,
          h_int _ _ B (Finset.mem_powerset.mp (hQ0_sub ha2B)) hdisB2] at heB
      · have heD := congrArg (· ∩ D) he'; rw [hD] at heD
        have ha1D := ha1.2 C hCP; have ha2D := ha2.2 C hCP; rw [← hg_eq] at ha2D; rw [hD] at ha1D ha2D
        dsimp only at ha1D ha2D
        rw [← hg_eq] at hdisC2
        rwa [h_int _ _ D (Finset.mem_powerset.mp (hQC_sub D hDP (Finset.erase_subset _ _ ha1D))) (hdisC1 D hDP),
          h_int _ _ D (Finset.mem_powerset.mp (hQC_sub D hDP (Finset.erase_subset _ _ ha2D))) (hdisC2 D hDP)] at heD
    · exact (ha1.1 C hCP).trans (ha2.1 C hCP).symm
  exact ⟨hg_eq, hp_eq, ha_eq⟩

private lemma max_depth_no_child {P T : Finset (W n)} {g : W n → Option (W n)}
    (hg : Good P g) (hTP : T ⊆ P) (hTn : T.Nonempty) :
    ∃ C0 ∈ T, ∀ D ∈ T, g D ≠ some C0 := by
  let depth : W n → Nat := fun C => if h : C ∈ P then Nat.find (reachNone_iter (hg.2.2 C h)) else 0
  obtain ⟨C0, hC0T, hC0max⟩ := Finset.exists_max_image T depth hTn
  refine ⟨C0, hC0T, fun D hDT hDC0 => ?_⟩
  have hDP := hTP hDT; have hC0P := hTP hC0T
  have hle := hC0max D hDT
  dsimp [depth] at hle; rw [dif_pos hDP, dif_pos hC0P] at hle
  have hD := Nat.find_spec (reachNone_iter (hg.2.2 D hDP))
  set kD := Nat.find (reachNone_iter (hg.2.2 D hDP))
  have hkD2 : 2 ≤ kD := by
    by_contra hlt; have : kD = 1 := by omega
    have h1 := hD.2; rw [this] at h1; simp [iterOpt, hDC0] at h1
  have hkD_prev : iterOpt g (kD - 1) C0 = none := by
    have h1 := hD.2; rw [show kD = 1 + (kD - 1) by omega, iterOpt_add] at h1
    simpa [iterOpt, hDC0] using h1
  have hleC := Nat.find_min' (reachNone_iter (hg.2.2 C0 hC0P)) ⟨by omega, hkD_prev⟩
  omega

private lemma disjoint_pc_union_card {P : Finset (W n)} {B : W n} (hP : partsCond B P)
    {Pc : W n → Finset (W n)} (hAgree : ∀ C ∈ P, PieceAgree C (Pc C))
    (hCard : ∀ C ∈ P, (Pc C).card = 2 * C.card + 1)
    {S : Finset (W n)} (hSP : S ⊆ P) (hSn : S.Nonempty) :
    2 * (∑ C ∈ S, C.card) + 1 ≤ (S.biUnion Pc).card := by
  induction hm : S.card using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    obtain ⟨C0, hC0S⟩ := hSn
    let IsSubTree (T : Finset (W n)) := ∃ g : W n → Option (W n),
      Good (T.erase C0) g ∧ ∀ C ∈ T.erase C0, (Pc C ∩ Pc (match g C with | none => C0 | some D => D)).Nonempty
    let cands := S.powerset.filter (fun T => C0 ∈ T ∧ IsSubTree T)
    have hC0_mem : {C0} ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hC0S), Finset.mem_singleton_self _,
       fun _ => none, ⟨fun _ _ => rfl, fun C hC => by simp at hC, fun C hC => by simp at hC⟩,
       fun C hC => by simp at hC⟩
    obtain ⟨T, hTc, hTmax⟩ := Finset.exists_max_image cands Finset.card ⟨_, hC0_mem⟩
    obtain ⟨hTS_m, hC0T, g, hg, hlink⟩ := Finset.mem_filter.mp hTc
    have hTS : T ⊆ S := Finset.mem_powerset.mp hTS_m
    have hT_card : ∀ k (U : Finset (W n)), U.card = k → C0 ∈ U → U ⊆ T →
        (∀ C ∈ U.erase C0, g C = none ∨ ∃ D ∈ U.erase C0, g C = some D) →
        PieceAgree (U.biUnion id) (U.biUnion Pc) ∧
        (U.biUnion Pc).card = 2 * (∑ C ∈ U, C.card) + 1 := by
      intro k; induction k using Nat.strong_induction_on with
      | _ k ihk =>
        rintro U rfl hC0U hUT hUcl
        by_cases hU1 : U.erase C0 = ∅
        · have hUeq : U = {C0} := Finset.Subset.antisymm (fun x hx => Finset.mem_singleton.mpr (by
            by_contra hne; exact Finset.notMem_empty x (hU1 ▸ Finset.mem_erase.mpr ⟨hne, hx⟩)))
            (Finset.singleton_subset_iff.mpr hC0U)
          subst hUeq; simp [hAgree C0 (hSP hC0S), hCard C0 (hSP hC0S)]
        · have hUen : (U.erase C0).Nonempty := Finset.nonempty_iff_ne_empty.mpr hU1
          have hUe_sub : U.erase C0 ⊆ T.erase C0 := Finset.erase_subset_erase C0 hUT
          obtain ⟨C1, hC1Ue, hC1_no⟩ := max_depth_no_child hg hUe_sub hUen
          have hC1U : C1 ∈ U := Finset.erase_subset _ _ hC1Ue
          have hC1ne : C1 ≠ C0 := (Finset.mem_erase.mp hC1Ue).1
          let U' := U.erase C1
          have hC0U' : C0 ∈ U' := Finset.mem_erase.mpr ⟨hC1ne.symm, hC0U⟩
          have hU'cl : ∀ D ∈ U'.erase C0, g D = none ∨ ∃ E ∈ U'.erase C0, g D = some E := by
            intro D hDU'
            have hDUe : D ∈ U.erase C0 := Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hDU').1, Finset.erase_subset _ _ (Finset.mem_erase.mp hDU').2⟩
            rcases hUcl D hDUe with h0 | ⟨E, hEUe, hE⟩
            · exact Or.inl h0
            · exact Or.inr ⟨E, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hEUe).1,
                Finset.mem_erase.mpr ⟨fun e => hC1_no D hDUe (e ▸ hE), Finset.erase_subset _ _ hEUe⟩⟩, hE⟩
          obtain ⟨hAg', hCa'⟩ := ihk U'.card (Finset.card_erase_lt_of_mem hC1U) U' rfl
            hC0U' ((Finset.erase_subset _ _).trans hUT) hU'cl
          have hC1P := hSP (hTS (hUT hC1U))
          have hdis_blk : Disjoint C1 (U'.biUnion id) := by
            rw [Finset.disjoint_biUnion_right]; intro D hDU'
            exact hP.2.1 C1 hC1P D (hSP (hTS (hUT (Finset.erase_subset _ _ hDU')))) (Finset.mem_erase.mp hDU').1.symm
          have hC1_ag := hAgree C1 hC1P
          have h_ile : (Pc C1 ∩ U'.biUnion Pc).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
            obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx; obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
            ext z; by_cases hz : z ∈ C1
            · exact hAg' x hx2 y hy2 z (Finset.disjoint_left.mp hdis_blk hz)
            · exact hC1_ag x hx1 y hy1 z hz
          have h_ipos : 1 ≤ (Pc C1 ∩ U'.biUnion Pc).card := by
            obtain ⟨w, hw⟩ := hlink C1 (hUe_sub hC1Ue)
            obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
            refine Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hw1, Finset.mem_biUnion.mpr ⟨_, ?_, hw2⟩⟩⟩
            rcases hUcl C1 hC1Ue with h0 | ⟨D, hDUe, hD⟩
            · rw [h0]; exact hC0U'
            · rw [hD]; exact Finset.mem_erase.mpr ⟨fun e => reachNone_no_cycle (hg.2.2 C1 (hUe_sub hC1Ue)) le_rfl (by simp [iterOpt, hD, e]), Finset.erase_subset _ _ hDUe⟩
          have h_ieq : (Pc C1 ∩ U'.biUnion Pc).card = 1 := le_antisymm h_ile h_ipos
          obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp h_ieq
          have hw0_1 := (Finset.mem_inter.mp (hw0 ▸ Finset.mem_singleton_self w0)).1
          have hw0_2 := (Finset.mem_inter.mp (hw0 ▸ Finset.mem_singleton_self w0)).2
          have hUeq : U.biUnion Pc = Pc C1 ∪ U'.biUnion Pc := by rw [← Finset.insert_erase hC1U, Finset.biUnion_insert]
          have hBeq : U.biUnion id = C1 ∪ U'.biUnion id := by rw [← Finset.insert_erase hC1U, Finset.biUnion_insert]; rfl
          refine ⟨?_, ?_⟩
          · rw [hUeq, hBeq]; intro x hx y hy i hi
            have hi1 : i ∉ C1 := fun h => hi (Finset.mem_union_left _ h)
            have hi2 : i ∉ U'.biUnion id := fun h => hi (Finset.mem_union_right _ h)
            have ag : ∀ z ∈ Pc C1 ∪ U'.biUnion Pc, i ∈ z ↔ i ∈ w0 := fun z hz => by
              rcases Finset.mem_union.mp hz with hz | hz
              · exact hC1_ag z hz w0 hw0_1 i hi1
              · exact hAg' z hz w0 hw0_2 i hi2
            exact (ag x hx).trans (ag y hy).symm
          · have hc := Finset.card_union_add_card_inter (Pc C1) (U'.biUnion Pc)
            rw [← hUeq, h_ieq, hCard C1 hC1P, hCa'] at hc
            have hsum_eq : ∑ C ∈ U, C.card = C1.card + ∑ C ∈ U', C.card := by
              rw [← Finset.insert_erase hC1U, Finset.sum_insert (Finset.notMem_erase C1 U)]
            omega
    have hTc_eq := (hT_card T.card T rfl hC0T Finset.Subset.rfl hg.2.1).2
    by_cases hTS_eq : T = S
    · rw [← hTS_eq, hTc_eq]
    · let R := S \ T
      have hRn : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun e => hTS_eq (Finset.Subset.antisymm hTS (Finset.sdiff_eq_empty_iff_subset.mp e))
      have hRc_lt : R.card < S.card := by
        rw [Finset.card_sdiff_of_subset hTS]; exact Nat.sub_lt (Finset.card_pos.mpr ⟨C0, hC0S⟩) (Finset.card_pos.mpr ⟨C0, hC0T⟩)
      have hRc := ih R.card (hm ▸ hRc_lt) ((Finset.sdiff_subset (s := S) (t := T)).trans hSP) hRn rfl
      have hdis_TR : Disjoint (T.biUnion Pc) (R.biUnion Pc) := Finset.disjoint_left.mpr fun w hwT hwR => by
        obtain ⟨D, hDT, hwD⟩ := Finset.mem_biUnion.mp hwT
        obtain ⟨C, hCR, hwC⟩ := Finset.mem_biUnion.mp hwR
        have hCS := (Finset.mem_sdiff.mp hCR).1; have hCnT := (Finset.mem_sdiff.mp hCR).2
        let g' : W n → Option (W n) := fun x => if x = C then (if D = C0 then none else some D) else g x
        have hg' : Good ((insert C T).erase C0) g' := by
          have hCC0 : C ≠ C0 := fun e => hCnT (e ▸ hC0T)
          refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
          · have hxT : x ∉ T.erase C0 := fun e => hx (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp e).1, Finset.mem_insert_of_mem (Finset.erase_subset _ _ e)⟩)
            have hxC : x ≠ C := fun e => hx (Finset.mem_erase.mpr ⟨by rw [e]; exact hCC0, by rw [e]; exact Finset.mem_insert_self C T⟩)
            dsimp [g']; rw [if_neg hxC]; exact hg.1 x hxT
          · by_cases hxC : x = C
            · subst hxC; dsimp [g']; rw [if_pos rfl]; split_ifs with hD0
              · exact Or.inl rfl
              · exact Or.inr ⟨D, Finset.mem_erase.mpr ⟨hD0, Finset.mem_insert_of_mem hDT⟩, rfl⟩
            · have hxT : x ∈ T.erase C0 := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
                (Finset.mem_insert.mp (Finset.mem_erase.mp hx).2).resolve_left hxC⟩
              dsimp [g']; rw [if_neg hxC]
              rcases hg.2.1 x hxT with h0 | ⟨E, hET, hE⟩
              · exact Or.inl h0
              · exact Or.inr ⟨E, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hET).1, Finset.mem_insert_of_mem (Finset.erase_subset _ _ hET)⟩, hE⟩
          · have aux : ∀ y ∈ T.erase C0, ReachNone g' y := by
              intro y hy
              have aux0 : ∀ z, ReachNone g z → z ∈ T.erase C0 → ReachNone g' z := by
                intro z hr; induction hr with
                | root h0 =>
                  intro hz
                  exact ReachNone.root (by
                    dsimp [g']
                    rw [if_neg (fun e => hCnT (by rw [← e]; exact Finset.erase_subset _ _ hz))]
                    exact h0)
                | step h1 _ ih =>
                  intro hz
                  rcases hg.2.1 _ hz with h0 | ⟨E, hET, hE⟩
                  · rw [h1] at h0; cases h0
                  · rw [h1] at hE; cases hE
                    exact ReachNone.step (by
                      dsimp [g']
                      rw [if_neg (fun e => hCnT (by rw [← e]; exact Finset.erase_subset _ _ hz))]
                      exact h1) (ih hET)
              exact aux0 y (hg.2.2 y hy) hy
            by_cases hxC : x = C
            · subst hxC
              by_cases hD0 : D = C0
              · exact ReachNone.root (by dsimp [g']; rw [if_pos rfl, if_pos hD0])
              · exact ReachNone.step (by dsimp [g']; rw [if_pos rfl, if_neg hD0])
                  (aux D (Finset.mem_erase.mpr ⟨hD0, hDT⟩))
            · have hxT : x ∈ T.erase C0 := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
                (Finset.mem_insert.mp (Finset.mem_erase.mp hx).2).resolve_left hxC⟩
              exact aux x hxT
        have hnew : insert C T ∈ cands := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hCS, hTS⟩),
           Finset.mem_insert_of_mem hC0T, g', hg', fun x hx => by
            by_cases hxC : x = C
            · subst hxC
              by_cases hD0 : D = C0
              · subst hD0; exact ⟨w, by dsimp [g']; rw [if_pos rfl, if_pos rfl]; dsimp only; exact Finset.mem_inter.mpr ⟨hwC, hwD⟩⟩
              · exact ⟨w, by dsimp [g']; rw [if_pos rfl, if_neg hD0]; dsimp only; exact Finset.mem_inter.mpr ⟨hwC, hwD⟩⟩
            · have hxT : x ∈ T.erase C0 := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
                (Finset.mem_insert.mp (Finset.mem_erase.mp hx).2).resolve_left hxC⟩
              dsimp [g']; rw [if_neg hxC]; exact hlink x hxT⟩
        have hle := hTmax _ hnew
        rw [Finset.card_insert_of_notMem hCnT] at hle; omega
      have hc := Finset.card_union_of_disjoint hdis_TR
      have hUeq : T.biUnion Pc ∪ R.biUnion Pc = S.biUnion Pc := by
        dsimp [R]; rw [← Finset.union_biUnion, Finset.union_sdiff_of_subset hTS]
      have hsum : ∑ C ∈ T, C.card + ∑ C ∈ R, C.card = ∑ C ∈ S, C.card := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun C hCT hCR => (Finset.mem_sdiff.mp hCR).2 hCT), Finset.union_sdiff_of_subset hTS]
      dsimp [R] at hc hsum; rw [hUeq] at hc; omega

private lemma realizes_extract_tree {a b : Fin n} (hab : a ≠ b) {B : W n} (ha : a ∈ B) (hb : b ∈ B)
    {P : Finset (W n)} (hP : partsCond B P) {Q0 : Finset (W n)} (hQ0 : Q0 ∈ pathPieces a b B)
    {QC : W n → Finset (W n)} (hQC : ∀ C ∈ P, QC C ∈ cyclePieces C)
    {A : Finset (W n)} (hA : Realizes a b B P Q0 QC A) :
    let bgB := hA.2.2.1.choose
    let bgC : W n → W n := fun C => if h : C ∈ P then (hA.2.2.2 C h).choose else ∅
    let Pc : Option (W n) → Finset (W n) := fun j =>
      (match j with | none => Q0 | some C => QC C).image (· ∪ match j with | none => bgB | some C => bgC C)
    ∃ (g : W n → Option (W n)) (y : W n → W n),
      Good P g ∧ (∀ C ∈ P, y C ∈ Pc (some C) ∩ Pc (g C)) ∧
      (∀ C ∈ P, ∀ D, g C = some D → y C ≠ y D) := by
  intro bgB bgC Pc
  have hQ0_sub := pathPiece_subset hQ0
  have hQC_sub : ∀ C ∈ P, QC C ⊆ C.powerset := fun C hCP => by
    obtain ⟨c, hc, E, hE, hQeq⟩ := (mem_cyclePieces C (QC C)).mp (hQC C hCP)
    rw [hQeq]; exact cyclePiece_subset (hP.1 C hCP).1 hE hc
  have h2B : 2 ≤ B.card := by
    have hs : ({a, b} : W n) ⊆ B := Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
    simpa [Finset.card_pair hab] using Finset.card_le_card hs
  have hQ0_card : Q0.card = 2 * B.card := by
    obtain ⟨p, hp', bg, α, rfl⟩ := (mem_pathPieces B Q0).mp hQ0; exact pathPiece_card h2B hp'.1 bg α
  have hQC_card : ∀ C ∈ P, (QC C).card = 2 * C.card + 1 := fun C hCP => by
    obtain ⟨c, hc, E, hE, hQeq⟩ := (mem_cyclePieces C (QC C)).mp (hQC C hCP)
    rw [hQeq]; exact cyclePiece_card (hP.1 C hCP).1 hE
  have hdisB := hA.2.2.1.choose_spec.1; have hsubB := hA.2.2.1.choose_spec.2
  have hdisC : ∀ C ∈ P, Disjoint (bgC C) C := fun C hCP => by
    dsimp [bgC]; rw [dif_pos hCP]; exact (hA.2.2.2 C hCP).choose_spec.1
  have hsubC : ∀ C ∈ P, Pc (some C) ⊆ A := fun C hCP => by
    dsimp [Pc, bgC]; rw [dif_pos hCP]; exact (hA.2.2.2 C hCP).choose_spec.2
  let IsTree (T : Finset (W n)) := ∃ (g : W n → Option (W n)) (y : W n → W n),
    Good T g ∧ (∀ C ∈ T, y C ∈ Pc (some C) ∩ Pc (g C)) ∧ (∀ C ∈ T, ∀ D, g C = some D → y C ≠ y D)
  let cands := P.powerset.filter IsTree
  have h0_mem : ∅ ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
    fun _ => none, fun _ => ∅, ⟨fun _ _ => rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩,
    fun _ h => by simp at h, fun _ h => by simp at h⟩
  obtain ⟨T, hTc, hTmax⟩ := Finset.exists_max_image cands Finset.card ⟨_, h0_mem⟩
  obtain ⟨hTP_m, g, y, hg, hy, hyne⟩ := Finset.mem_filter.mp hTc
  have hTP : T ⊆ P := Finset.mem_powerset.mp hTP_m
  have hT_card : ∀ m (U : Finset (W n)), U.card = m → U ⊆ T →
      (∀ C ∈ U, g C = none ∨ ∃ D ∈ U, g C = some D) →
      PieceAgree (B ∪ U.biUnion id) (Pc none ∪ U.biUnion (fun C => Pc (some C))) ∧
      (Pc none ∪ U.biUnion (fun C => Pc (some C))).card = 2 * B.card + ∑ C ∈ U, 2 * C.card := by
    intro m; induction m using Nat.strong_induction_on with
    | _ m ih =>
      rintro U rfl hUT hUcl
      by_cases hUe : U = ∅
      · subst hUe; simp only [Finset.biUnion_empty, Finset.union_empty, Finset.sum_empty, add_zero]
        exact ⟨pieceAgree_image_union hQ0_sub hdisB, (image_union_card hQ0_sub hdisB).trans hQ0_card⟩
      · have hUn : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hUe
        obtain ⟨C0, hC0U, hC0_no⟩ := max_depth_no_child hg hUT hUn
        let U' := U.erase C0
        have hU'cl : ∀ D ∈ U', g D = none ∨ ∃ E ∈ U', g D = some E := fun D hDU' => by
          have hDU := Finset.erase_subset _ _ hDU'
          rcases hUcl D hDU with h0 | ⟨E, hEU, hE⟩
          · exact Or.inl h0
          · exact Or.inr ⟨E, Finset.mem_erase.mpr ⟨fun e => hC0_no D hDU (e ▸ hE), hEU⟩, hE⟩
        obtain ⟨hAg', hCa'⟩ := ih U'.card (Finset.card_erase_lt_of_mem hC0U) U' rfl
          ((Finset.erase_subset _ _).trans hUT) hU'cl
        have hC0P := hTP (hUT hC0U)
        have hdis_blk : Disjoint C0 (B ∪ U'.biUnion id) := by
          rw [Finset.disjoint_union_right]; constructor
          · exact (hP.1 C0 hC0P).2
          · rw [Finset.disjoint_biUnion_right]; intro D hDU'
            exact hP.2.1 C0 hC0P D (hTP (hUT (Finset.erase_subset _ _ hDU'))) (Finset.mem_erase.mp hDU').1.symm
        let UU' := Pc none ∪ U'.biUnion (fun C => Pc (some C))
        have hC0_ag := pieceAgree_image_union (hQC_sub C0 hC0P) (hdisC C0 hC0P)
        have h_ile : (Pc (some C0) ∩ UU').card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
          obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx; obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
          ext z; by_cases hz : z ∈ C0
          · exact hAg' x hx2 y hy2 z (Finset.disjoint_left.mp hdis_blk hz)
          · exact hC0_ag x hx1 y hy1 z hz
        have h_ipos : 1 ≤ (Pc (some C0) ∩ UU').card := by
          obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp (hy C0 (hUT hC0U))
          refine Finset.card_pos.mpr ⟨y C0, Finset.mem_inter.mpr ⟨hy1, ?_⟩⟩
          rcases hUcl C0 hC0U with h0 | ⟨D, hDU, hD⟩
          · rw [h0] at hy2; exact Finset.mem_union_left _ hy2
          · have hDC0 : D ≠ C0 := fun e => reachNone_no_cycle (hg.2.2 C0 (hUT hC0U)) le_rfl (by simp [iterOpt, hD, e])
            rw [hD] at hy2; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨D, Finset.mem_erase.mpr ⟨hDC0, hDU⟩, hy2⟩)
        have h_ieq : (Pc (some C0) ∩ UU').card = 1 := le_antisymm h_ile h_ipos
        obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp h_ieq
        have hw0_1 := (Finset.mem_inter.mp (hw0 ▸ Finset.mem_singleton_self w0)).1
        have hw0_2 := (Finset.mem_inter.mp (hw0 ▸ Finset.mem_singleton_self w0)).2
        have hUeq : Pc none ∪ U.biUnion (fun C => Pc (some C)) = Pc (some C0) ∪ UU' := by
          rw [← Finset.insert_erase hC0U, Finset.biUnion_insert]
          exact Finset.union_left_comm _ _ _
        have hBeq : B ∪ U.biUnion id = C0 ∪ (B ∪ U'.biUnion id) := by
          rw [← Finset.insert_erase hC0U, Finset.biUnion_insert]
          exact Finset.union_left_comm _ _ _
        refine ⟨?_, ?_⟩
        · rw [hUeq, hBeq]; intro x hx y hy i hi
          have hi1 : i ∉ C0 := fun h => hi (Finset.mem_union_left _ h)
          have hi2 : i ∉ B ∪ U'.biUnion id := fun h => hi (Finset.mem_union_right _ h)
          have ag : ∀ z ∈ Pc (some C0) ∪ UU', i ∈ z ↔ i ∈ w0 := fun z hz => by
            rcases Finset.mem_union.mp hz with hz | hz
            · exact hC0_ag z hz w0 hw0_1 i hi1
            · exact hAg' z hz w0 hw0_2 i hi2
          exact (ag x hx).trans (ag y hy).symm
        · have hc := Finset.card_union_add_card_inter (Pc (some C0)) UU'
          have hPc_c : (Pc (some C0)).card = 2 * C0.card + 1 :=
            (image_union_card (hQC_sub C0 hC0P) (hdisC C0 hC0P)).trans (hQC_card C0 hC0P)
          dsimp [UU'] at hc; rw [← hUeq, h_ieq, hPc_c, hCa'] at hc
          have hsum : ∑ C ∈ U, 2 * C.card = 2 * C0.card + ∑ C ∈ U', 2 * C.card := by
            rw [← Finset.insert_erase hC0U, Finset.sum_insert (Finset.notMem_erase C0 U)]
          omega
  by_cases hTeq : T = P
  · subst hTeq; exact ⟨g, y, hg, hy, hyne⟩
  · exfalso; let R := P \ T
    have hRn : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun e =>
      hTeq (Finset.Subset.antisymm hTP (Finset.sdiff_eq_empty_iff_subset.mp e))
    let UT := Pc none ∪ T.biUnion (fun C => Pc (some C))
    have hdis_UR : Disjoint UT (R.biUnion (fun C => Pc (some C))) := Finset.disjoint_left.mpr fun w hwU hwR => by
      obtain ⟨C, hCR, hwC⟩ := Finset.mem_biUnion.mp hwR
      have hCP := (Finset.mem_sdiff.mp hCR).1; have hCT := (Finset.mem_sdiff.mp hCR).2
      have hex_u : ∃ u : Option (W n), (u = none ∨ ∃ D ∈ T, u = some D) ∧ w ∈ Pc u ∧ ∀ D, u = some D → w ≠ y D := by
        rcases Finset.mem_union.mp hwU with hw0 | hwT
        · exact ⟨none, Or.inl rfl, hw0, fun _ h => by cases h⟩
        · obtain ⟨D0, hD0T, hwD0⟩ := Finset.mem_biUnion.mp hwT
          let rec aux : ∀ D, ReachNone g D → D ∈ T → w ∈ Pc (some D) →
              ∃ u : Option (W n), (u = none ∨ ∃ E ∈ T, u = some E) ∧ w ∈ Pc u ∧ ∀ E, u = some E → w ≠ y E
            | D, .root h0, hDT, hwD => by
              by_cases hw_y : w = y D
              · exact ⟨none, Or.inl rfl, by rw [hw_y, ← h0]; exact (Finset.mem_inter.mp (hy D hDT)).2, fun _ h => by cases h⟩
              · exact ⟨some D, Or.inr ⟨D, hDT, rfl⟩, hwD, fun E hE => by cases hE; exact hw_y⟩
            | D, .step h1 hr', hDT, hwD => by
              by_cases hw_y : w = y D
              · exact aux _ hr' (by
                  rcases hg.2.1 D hDT with h0 | ⟨E, hET, hE⟩
                  · exact absurd h1 (by rw [h0]; simp)
                  · rw [Option.some.inj (h1.symm.trans hE)]; exact hET)
                  (by rw [hw_y, ← h1]; exact (Finset.mem_inter.mp (hy D hDT)).2)
              · exact ⟨some D, Or.inr ⟨D, hDT, rfl⟩, hwD, fun E hE => by cases hE; exact hw_y⟩
          exact aux D0 (hg.2.2 D0 hD0T) hD0T hwD0
      obtain ⟨u, huT, hwu, hune⟩ := hex_u
      let g' : W n → Option (W n) := fun x => if x = C then u else g x
      let y' : W n → W n := fun x => if x = C then w else y x
      have hnew : insert C T ∈ cands := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hCP, hTP⟩),
          g', y', ⟨fun x hx => by dsimp [g']; rw [if_neg (fun e => hx (by rw [e]; exact Finset.mem_insert_self C T))]; exact hg.1 x (fun h => hx (Finset.mem_insert_of_mem h)),
            fun x hx => by
              rcases Finset.mem_insert.mp hx with rfl | hxT
              · dsimp [g']; rw [if_pos rfl]
                rcases huT with rfl | ⟨D, hDT, rfl⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨D, Finset.mem_insert_of_mem hDT, rfl⟩
              · have hxC : x ≠ C := fun e => hCT (by rw [← e]; exact hxT)
                dsimp [g']; rw [if_neg hxC]
                rcases hg.2.1 x hxT with h0 | ⟨D, hDT, hD⟩
                · exact Or.inl h0
                · exact Or.inr ⟨D, Finset.mem_insert_of_mem hDT, hD⟩,
            fun x hx => by
              have auxG : ∀ z, ReachNone g z → z ∈ T → ReachNone g' z := fun z hr => by
                induction hr with
                | root h0 => intro hzT; exact ReachNone.root (by dsimp [g']; rw [if_neg (fun e => hCT (by rw [← e]; exact hzT))]; exact h0)
                | step h1 _ ih =>
                  intro hzT
                  exact ReachNone.step (by dsimp [g']; rw [if_neg (fun e => hCT (by rw [← e]; exact hzT))]; exact h1)
                    (ih (by
                      rcases hg.2.1 _ hzT with h0 | ⟨E, hET, hE⟩
                      · exact absurd h1 (by rw [h0]; simp)
                      · rw [Option.some.inj (h1.symm.trans hE)]; exact hET))
              rcases Finset.mem_insert.mp hx with rfl | hxT
              · dsimp [g']
                rcases huT with hu0 | ⟨D, hDT, huD⟩
                · exact ReachNone.root (by rw [if_pos rfl, hu0])
                · exact ReachNone.step (by rw [if_pos rfl, huD]) (auxG D (hg.2.2 D hDT) hDT)
              · exact auxG x (hg.2.2 x hxT) hxT⟩,
          fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hxT
            · dsimp [g', y']; simp [hwC, hwu]
            · have hxC : x ≠ C := fun e => hCT (by rw [← e]; exact hxT)
              dsimp [g', y']; rw [if_neg hxC, if_neg hxC]; exact hy x hxT,
          fun x hx D hD => by
            rcases Finset.mem_insert.mp hx with hxC | hxT
            · dsimp [g', y'] at hD ⊢; rw [hxC, if_pos rfl] at hD ⊢
              have hDC : D ≠ C := by
                rcases huT with rfl | ⟨E, hET, rfl⟩
                · cases hD
                · rcases Option.some.inj hD with rfl; exact fun e => hCT (by rw [← e]; exact hET)
              rw [if_neg hDC]; exact hune D hD
            · have hxC : x ≠ C := fun e => hCT (by rw [← e]; exact hxT)
              dsimp [g', y'] at hD ⊢; rw [if_neg hxC] at hD ⊢
              have hDC : D ≠ C := by
                rcases hg.2.1 x hxT with h0 | ⟨E, hET, hE⟩
                · rw [hD] at h0; cases h0
                · rw [hD] at hE; rcases Option.some.inj hE with rfl; exact fun e => hCT (by rw [← e]; exact hET)
              rw [if_neg hDC]; exact hyne x hxT D hD⟩
      have hle := hTmax _ hnew
      rw [Finset.card_insert_of_notMem hCT] at hle; omega
    have hUT_sub : UT ⊆ A := fun w hw => by
      rcases Finset.mem_union.mp hw with hw0 | hwT
      · exact hsubB hw0
      · obtain ⟨C, hCT, hwC⟩ := Finset.mem_biUnion.mp hwT; exact hsubC C (hTP hCT) hwC
    have hR_sub : R.biUnion (fun C => Pc (some C)) ⊆ A := fun w hw => by
      obtain ⟨C, hCR, hwC⟩ := Finset.mem_biUnion.mp hw; exact hsubC C (Finset.mem_sdiff.mp hCR).1 hwC
    have hU_c := Finset.card_union_of_disjoint hdis_UR
    have hA_le : UT.card + (R.biUnion (fun C => Pc (some C))).card ≤ A.card :=
      hU_c ▸ Finset.card_le_card (Finset.union_subset hUT_sub hR_sub)
    dsimp [UT] at hA_le
    have hTc := (hT_card T.card T rfl Finset.Subset.rfl hg.2.1).2
    have hRc := disjoint_pc_union_card hP (fun C hCP => pieceAgree_image_union (hQC_sub C hCP) (hdisC C hCP))
      (fun C hCP => (image_union_card (hQC_sub C hCP) (hdisC C hCP)).trans (hQC_card C hCP))
      (Finset.sdiff_subset) hRn
    have hRc' : 2 * ∑ C ∈ P \ T, C.card + 1 ≤ ((P \ T).biUnion (fun C => Pc (some C))).card := hRc
    have hsumP : ∑ C ∈ T, C.card + ∑ C ∈ R, C.card = ∑ C ∈ P, C.card := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun C hCT hCR => (Finset.mem_sdiff.mp hCR).2 hCT),
        Finset.union_sdiff_of_subset hTP]
    have hT2 : ∑ C ∈ T, 2 * C.card = 2 * ∑ C ∈ T, C.card := by rw [← Finset.mul_sum]
    have hns := partsCond_card_sum ha hP
    have hAc := hA.1
    dsimp [R] at hA_le hsumP
    omega

lemma realizes_exists_glue {a b : Fin n} (hab : a ≠ b) {B : W n} (ha : a ∈ B) (hb : b ∈ B)
    {P : Finset (W n)} (hP : partsCond B P) {Q0 : Finset (W n)} (hQ0 : Q0 ∈ pathPieces a b B)
    {QC : W n → Finset (W n)} (hQC : ∀ C ∈ P, QC C ∈ cyclePieces C)
    {A : Finset (W n)} (hA : Realizes a b B P Q0 QC A) :
    ∃ (g : W n → Option (W n)) (portal attach : W n → W n),
      Good P g ∧ PortalValid P QC portal ∧ AttachValid P Q0 QC g portal attach ∧
      glueSet P Q0 QC g portal attach = A := by
  have hQ0_sub := pathPiece_subset hQ0
  have hQC_sub : ∀ C ∈ P, QC C ⊆ C.powerset := fun C hCP => by
    obtain ⟨c, hc, E, hE, hQeq⟩ := (mem_cyclePieces C (QC C)).mp (hQC C hCP)
    rw [hQeq]
    exact cyclePiece_subset (hP.1 C hCP).1 hE hc
  let bgB := hA.2.2.1.choose
  let bgC : W n → W n := fun C => if h : C ∈ P then (hA.2.2.2 C h).choose else ∅
  let bgA : Option (W n) → W n := fun j => match j with | none => bgB | some C => bgC C
  let Pc : Option (W n) → Finset (W n) := fun j => (match j with | none => Q0 | some C => QC C).image (· ∪ bgA j)
  have hdisB := hA.2.2.1.choose_spec.1; have hsubB := hA.2.2.1.choose_spec.2
  have hdisC : ∀ C ∈ P, Disjoint (bgC C) C := fun C hCP => by
    dsimp [bgC]; rw [dif_pos hCP]; exact (hA.2.2.2 C hCP).choose_spec.1
  have hsubC : ∀ C ∈ P, Pc (some C) ⊆ A := fun C hCP => by
    dsimp [Pc, bgA, bgC]; rw [dif_pos hCP]; exact (hA.2.2.2 C hCP).choose_spec.2
  obtain ⟨g, y, hg, hy, hyne⟩ := realizes_extract_tree hab ha hb hP hQ0 hQC hA
  let portal : W n → W n := fun C => if C ∈ P then y C ∩ C else ∅
  let attach : W n → W n := fun C => if C ∈ P then y C ∩ (match g C with | none => B | some D => D) else ∅
  have h_int (u bg D : W n) (hu : u ⊆ D) (hdis : Disjoint bg D) : (u ∪ bg) ∩ D = u := by
    ext z; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨h, hz⟩ => h.resolve_right (fun hbg => Finset.disjoint_left.mp hdis hbg hz), fun h => ⟨Or.inl h, hu h⟩⟩
  have hp_v : PortalValid P QC portal := ⟨fun C h => if_neg h, fun C hCP => by
    dsimp [portal]; rw [if_pos hCP]
    obtain ⟨u, huQ, heu⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (hy C hCP)).1
    rw [← heu, h_int u (bgA (some C)) C (Finset.mem_powerset.mp (hQC_sub C hCP huQ)) (hdisC C hCP)]
    exact huQ⟩
  have ha_v : AttachValid P Q0 QC g portal attach := ⟨fun C h => if_neg h, fun C hCP => by
    dsimp [attach]; rw [if_pos hCP]
    have hy2 := (Finset.mem_inter.mp (hy C hCP)).2
    rcases hg.2.1 C hCP with h0 | ⟨D, hDP, hD⟩
    · rw [h0] at hy2 ⊢
      obtain ⟨u, huQ, heu⟩ := Finset.mem_image.mp hy2
      rw [← heu, h_int u (bgA none) B (Finset.mem_powerset.mp (hQ0_sub huQ)) hdisB]; exact huQ
    · rw [hD] at hy2 ⊢
      obtain ⟨u, huQ, heu⟩ := Finset.mem_image.mp hy2
      have hsub := Finset.mem_powerset.mp (hQC_sub D hDP huQ)
      rw [← heu, h_int u (bgA (some D)) D hsub (hdisC D hDP)]
      refine Finset.mem_erase.mpr ⟨fun e => hyne C hCP D hD ?_, huQ⟩
      have hyD1 := (Finset.mem_inter.mp (hy D hDP)).1
      obtain ⟨v, hvQ, hev⟩ := Finset.mem_image.mp hyD1
      have hdisD := hdisC D hDP
      have hpD : portal D = v := by
        dsimp [portal]; rw [if_pos hDP, ← hev, h_int v (bgA (some D)) D (Finset.mem_powerset.mp (hQC_sub D hDP hvQ)) hdisD]
      rw [← heu, ← hev, e, hpD]⟩
  let blk : Option (W n) → W n := fun j => match j with | none => B | some C => C
  have hdis_blk : ∀ j ∈ insert (none : Option (W n)) (P.image some),
      Disjoint (bgA j) (blk j) := fun j hj => by
    rcases Finset.mem_insert.mp hj with rfl | hjP
    · exact hdisB
    · obtain ⟨C, hCP, rfl⟩ := Finset.mem_image.mp hjP; exact hdisC C hCP
  have hstep_inv : ∀ C ∈ P, ∀ k ∈ insert (none : Option (W n)) (P.image some), k ≠ some C → k ≠ g C →
      bgA (some C) ∩ blk k = bgA (g C) ∩ blk k := by
    intro C hCP k hkL hkC hkg
    have hgL : g C ∈ insert (none : Option (W n)) (P.image some) := by
      rcases hg.2.1 C hCP with h0 | ⟨D, hDP, hD⟩
      · rw [h0]; exact Finset.mem_insert_self _ _
      · rw [hD]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hDP)
    have hdis_j : ∀ j1 ∈ insert (none : Option (W n)) (P.image some),
        ∀ j2 ∈ insert (none : Option (W n)) (P.image some), j1 ≠ j2 → Disjoint (blk j1) (blk j2) := by
      intro j1 hj1 j2 hj2 hne
      rcases Finset.mem_insert.mp hj1 with rfl | hj1P <;> rcases Finset.mem_insert.mp hj2 with rfl | hj2P
      · exact absurd rfl hne
      · obtain ⟨D, hDP, rfl⟩ := Finset.mem_image.mp hj2P; exact (hP.1 D hDP).2.symm
      · obtain ⟨D, hDP, rfl⟩ := Finset.mem_image.mp hj1P; exact (hP.1 D hDP).2
      · obtain ⟨D1, hD1, rfl⟩ := Finset.mem_image.mp hj1P
        obtain ⟨D2, hD2, rfl⟩ := Finset.mem_image.mp hj2P
        exact hP.2.1 D1 hD1 D2 hD2 (fun e => hne (congrArg some e))
    have hdis1 := hdis_j k hkL (some C) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hCP)) hkC
    have hdis2 := hdis_j k hkL (g C) hgL hkg
    have hy12 := Finset.mem_inter.mp (hy C hCP)
    obtain ⟨u1, hu1, he1⟩ := Finset.mem_image.mp hy12.1
    obtain ⟨u2, hu2, he2⟩ := Finset.mem_image.mp hy12.2
    have hu1_sub : u1 ⊆ C := Finset.mem_powerset.mp (hQC_sub C hCP hu1)
    have hu2_sub : u2 ⊆ blk (g C) := by
      rcases hg.2.1 C hCP with h0 | ⟨D, hDP, hD⟩
      · rw [h0] at hu2 ⊢; exact Finset.mem_powerset.mp (hQ0_sub hu2)
      · rw [hD] at hu2 ⊢; exact Finset.mem_powerset.mp (hQC_sub D hDP hu2)
    have hint1 : bgA (some C) ∩ blk k = y C ∩ blk k := by
      rw [← he1]; ext z; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hb, hzk⟩ => ⟨Or.inr hb, hzk⟩,
        fun ⟨h, hzk⟩ => ⟨h.resolve_left (fun hu => Finset.disjoint_left.mp hdis1 hzk (hu1_sub hu)), hzk⟩⟩
    have hint2 : bgA (g C) ∩ blk k = y C ∩ blk k := by
      rw [← he2]; ext z; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hb, hzk⟩ => ⟨Or.inr hb, hzk⟩,
        fun ⟨h, hzk⟩ => ⟨h.resolve_left (fun hu => Finset.disjoint_left.mp hdis2 hzk (hu2_sub hu)), hzk⟩⟩
    exact hint1.trans hint2.symm
  have hrc_bg : ∀ f x, 1 ≤ f → x ∈ P → iterOpt g f x = none →
      bgA (some x) ∩ B = attach (rootChild g f x) := by
    intro f; induction f with
    | zero => intro _ h; omega
    | succ f ih =>
      intro x _ hxP hit
      dsimp [rootChild, iterOpt] at hit ⊢
      cases hgx : g x with
      | none =>
        have hy1 := (Finset.mem_inter.mp (hy x hxP)).2; rw [hgx] at hy1
        obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hy1
        dsimp [attach]; rw [if_pos hxP, hgx]; dsimp only
        have heq := (Finset.mem_inter.mp (hy x hxP)).1
        obtain ⟨u', hu', he'⟩ := Finset.mem_image.mp heq
        have hu'_dis : Disjoint u' B := Finset.disjoint_of_subset_left (Finset.mem_powerset.mp (hQC_sub x hxP hu')) (hP.1 x hxP).2
        have h1 : bgA (some x) ∩ B = y x ∩ B := by
          rw [← he']; ext z; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hb, hz⟩ => ⟨Or.inr hb, hz⟩,
            fun ⟨h, hz⟩ => ⟨h.resolve_left (fun hw => Finset.disjoint_left.mp hu'_dis hw hz), hz⟩⟩
        rw [h1, ← he, h_int u (bgA none) B (Finset.mem_powerset.mp (hQ0_sub hu)) hdisB]
      | some w =>
        rcases hg.2.1 x hxP with h0 | ⟨w', hw'P, hw'⟩
        · rw [hgx] at h0; cases h0
        · rw [hgx] at hw'; cases hw'
          rw [hgx] at hit; dsimp only at hit
          have hf1 : 1 ≤ f := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp [iterOpt] at hit)
          have hinv := hstep_inv x hxP none (Finset.mem_insert_self _ _) (by simp) (by rw [hgx]; simp)
          rw [hgx] at hinv
          exact hinv.trans (ih w hf1 hw'P hit)
  have hpc_some_bg : ∀ C ∈ P, ∀ f x D, x ∈ P → x ≠ C → pathChild g C f x = some D →
      bgA (some x) ∩ C = attach D := by
    intro C hCP f; induction f with
    | zero => intro _ _ _ _ h; simp [pathChild] at h
    | succ f ih =>
      intro x D hxP hxC hpc; dsimp [pathChild] at hpc
      cases hgx : g x with
      | none => rw [hgx] at hpc; cases hpc
      | some w =>
        rw [hgx] at hpc; dsimp only at hpc
        by_cases hwC : w = C
        · rw [if_pos hwC] at hpc; cases hpc
          dsimp [attach]; rw [if_pos hxP, hgx, hwC]; dsimp only
          obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (hy x hxP)).1
          have hdis_xC : Disjoint u C := Finset.disjoint_of_subset_left (Finset.mem_powerset.mp (hQC_sub x hxP hu))
            (hP.2.1 x hxP C hCP hxC)
          rw [← he]; ext z; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hb, hzc⟩ => ⟨Or.inr hb, hzc⟩,
            fun ⟨h, hzc⟩ => ⟨h.resolve_left (fun hzu => Finset.disjoint_left.mp hdis_xC hzu hzc), hzc⟩⟩
        · rw [if_neg hwC] at hpc
          rcases hg.2.1 x hxP with h0 | ⟨w', hw'P, hw'⟩
          · rw [hgx] at h0; cases h0
          · rw [hgx] at hw'; cases hw'
            have hC_in : some C ∈ insert (none : Option (W n)) (P.image some) :=
              Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hCP)
            have hinv := hstep_inv x hxP (some C) hC_in (fun e => hxC (Option.some.inj e).symm)
              (by rw [hgx]; exact fun e => hwC (Option.some.inj e).symm)
            rw [hgx] at hinv; exact hinv.trans (ih w D hw'P hwC hpc)
  have hpc_none_bg : ∀ C ∈ P, ∀ f x, 1 ≤ f → x ∈ P → x ≠ C → iterOpt g f x = none →
      pathChild g C f x = none → bgA (some x) ∩ C = bgA none ∩ C := by
    intro C hCP f; induction f with
    | zero => intro _ h; omega
    | succ f ih =>
      intro x _ hxP hxC hit hpc; dsimp [pathChild, iterOpt] at hit hpc
      cases hgx : g x with
      | none =>
        have hinv := hstep_inv x hxP (some C) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hCP))
          (fun e => hxC (Option.some.inj e).symm) (by rw [hgx]; simp)
        rwa [hgx] at hinv
      | some w =>
        rw [hgx] at hit hpc; dsimp only at hit hpc
        by_cases hwC : w = C
        · rw [if_pos hwC] at hpc; cases hpc
        · rw [if_neg hwC] at hpc
          rcases hg.2.1 x hxP with h0 | ⟨w', hw'P, hw'⟩
          · rw [hgx] at h0; cases h0
          · rw [hgx] at hw'; cases hw'
            have hf1 : 1 ≤ f := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp [iterOpt] at hit)
            have hinv := hstep_inv x hxP (some C) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hCP))
              (fun e => hxC (Option.some.inj e).symm) (by rw [hgx]; exact fun e => hwC (Option.some.inj e).symm)
            rw [hgx] at hinv
            exact hinv.trans (ih w hf1 hw'P hwC hit hpc)
  have hbg_none_C : ∀ C ∈ P, bgA none ∩ C = portal C := by
    intro C hCP
    have hy1 := (Finset.mem_inter.mp (hy C hCP)).1
    have hy2 := (Finset.mem_inter.mp (hy C hCP)).2
    have hp_eq : portal C = y C ∩ C := by dsimp [portal]; rw [if_pos hCP]
    rw [hp_eq]
    rcases hg.2.1 C hCP with h0 | ⟨w, hwP, hw⟩
    · rw [h0] at hy2
      obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hy2
      have hdis_BC := Finset.disjoint_of_subset_left (Finset.mem_powerset.mp (hQ0_sub hu)) (hP.1 C hCP).2.symm
      rw [← he]; ext z; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hb, hzc⟩ => ⟨Or.inr hb, hzc⟩,
        fun ⟨h, hzc⟩ => ⟨h.resolve_left (fun hzu => Finset.disjoint_left.mp hdis_BC hzu hzc), hzc⟩⟩
    · have hwC : w ≠ C := fun e => reachNone_no_cycle (hg.2.2 C hCP) le_rfl (by simp [iterOpt, hw, e])
      obtain ⟨kw, hkw1, hkw_le, hkw_it⟩ := iterOpt_le_card hg hwP
      have hpc_none := pathChild_self_none hg hCP hw
      rw [pathChild_stable C kw w hkw1 hkw_it P.card kw hkw_le le_rfl] at hpc_none
      have heq := hpc_none_bg C hCP kw w hkw1 hwP hwC hkw_it hpc_none
      rw [← heq]
      rw [hw] at hy2
      obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hy2
      have hdis_wC := Finset.disjoint_of_subset_left (Finset.mem_powerset.mp (hQC_sub w hwP hu)) (hP.2.1 w hwP C hCP hwC)
      rw [← he]; ext z; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hb, hzc⟩ => ⟨Or.inr hb, hzc⟩,
        fun ⟨h, hzc⟩ => ⟨h.resolve_left (fun hzu => Finset.disjoint_left.mp hdis_wC hzu hzc), hzc⟩⟩
  have hbg_eq : ∀ j ∈ insert (none : Option (W n)) (P.image some),
      bgA j = glueBg P g portal attach j := by
    intro j hj
    have hdis_g : Disjoint (glueBg P g portal attach j) (blk j) := by
      rcases Finset.mem_insert.mp hj with rfl | hjP
      · exact glueBg_disjoint hP hQ0_sub hQC_sub hg hp_v ha_v (Or.inl rfl)
      · obtain ⟨C, hCP, rfl⟩ := Finset.mem_image.mp hjP
        exact glueBg_disjoint hP hQ0_sub hQC_sub hg hp_v ha_v (Or.inr ⟨C, hCP, rfl⟩)
    have hdis_a := hdis_blk j hj
    ext z; by_cases hzj : z ∈ blk j
    · exact iff_of_false (Finset.disjoint_right.mp hdis_a hzj) (Finset.disjoint_right.mp hdis_g hzj)
    · have hz_other : ∃ k ∈ (insert (none : Option (W n)) (P.image some)).erase j, z ∈ blk k := by
        by_cases hzB : z ∈ B
        · refine ⟨none, Finset.mem_erase.mpr ⟨fun e => hzj (by rw [← e]; exact hzB), Finset.mem_insert_self _ _⟩, hzB⟩
        · obtain ⟨C, hCP, hzC⟩ := hP.2.2 z hzB
          refine ⟨some C, Finset.mem_erase.mpr ⟨fun e => hzj (by rw [← e]; exact hzC),
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hCP)⟩, hzC⟩
      obtain ⟨k, hk, hzk⟩ := hz_other
      have hjk : k ≠ j := (Finset.mem_erase.mp hk).1
      have hkL := (Finset.mem_erase.mp hk).2
      have hk_eq : bgA j ∩ blk k = glueProj P g portal attach j k := by
        rcases Finset.mem_insert.mp hkL with rfl | hkP
        · rcases Finset.mem_insert.mp hj with rfl | hjP
          · exact absurd rfl hjk
          · obtain ⟨E, hEP, rfl⟩ := Finset.mem_image.mp hjP
            obtain ⟨kE, hkE1, hkE_le, hkE_it⟩ := iterOpt_le_card hg hEP
            rw [hrc_bg kE E hkE1 hEP hkE_it, rootChild_stable kE E hkE1 hkE_it kE P.card le_rfl hkE_le]; rfl
        · obtain ⟨C, hCP, rfl⟩ := Finset.mem_image.mp hkP
          rcases Finset.mem_insert.mp hj with rfl | hjP
          · exact hbg_none_C C hCP
          · obtain ⟨E, hEP, rfl⟩ := Finset.mem_image.mp hjP
            have hEC : E ≠ C := fun e => hjk (congrArg some e).symm
            dsimp [glueProj]
            cases hpc : pathChild g C P.card E with
            | none =>
              obtain ⟨kE, hkE1, hkE_le, hkE_it⟩ := iterOpt_le_card hg hEP
              rw [pathChild_stable C kE E hkE1 hkE_it P.card kE hkE_le le_rfl] at hpc
              exact (hpc_none_bg C hCP kE E hkE1 hEP hEC hkE_it hpc).trans (hbg_none_C C hCP)
            | some D => exact hpc_some_bg C hCP P.card E D hEP hEC hpc
      have h_lhs : z ∈ bgA j ↔ z ∈ bgA j ∩ blk k := by simp [hzk]
      have h_rhs : z ∈ glueBg P g portal attach j ↔ z ∈ glueProj P g portal attach j k := by
        simp only [glueBg, Finset.mem_biUnion, Finset.mem_erase]
        constructor
        · rintro ⟨k', ⟨hk'j, hk'L⟩, hzk'⟩
          by_cases hkk : k' = k
          · exact hkk ▸ hzk'
          · exfalso
            have hsub : glueProj P g portal attach j k' ⊆ blk k' := by
              rcases Finset.mem_insert.mp hk'L with rfl | hk'P
              · rcases Finset.mem_insert.mp hj with rfl | hjP
                · exact absurd rfl hk'j
                · obtain ⟨E, hEP, rfl⟩ := Finset.mem_image.mp hjP
                  obtain ⟨kE, hkE1, hkE_le, hkE_it⟩ := iterOpt_le_card hg hEP
                  dsimp [glueProj]
                  have hst := rootChild_stable kE E hkE1 hkE_it kE P.card le_rfl hkE_le
                  rw [← hst]
                  have hrc := rootChild_props hg kE E hEP hkE_it hkE1
                  have ha_mem := ha_v.2 _ hrc.1; rw [hrc.2] at ha_mem; exact Finset.mem_powerset.mp (hQ0_sub ha_mem)
              · obtain ⟨D, hDP, rfl⟩ := Finset.mem_image.mp hk'P
                dsimp [glueProj]
                rcases Finset.mem_insert.mp hj with rfl | hjP
                · dsimp only; exact Finset.mem_powerset.mp (hQC_sub D hDP (hp_v.2 D hDP))
                · obtain ⟨E, hEP, rfl⟩ := Finset.mem_image.mp hjP
                  dsimp only
                  cases hpc : pathChild g D P.card E with
                  | none => exact Finset.mem_powerset.mp (hQC_sub D hDP (hp_v.2 D hDP))
                  | some F =>
                    obtain ⟨_, _, hFD⟩ := pathChild_spec P.card E F hpc
                    have hFP : F ∈ P := by by_contra hn; rw [hg.1 F hn] at hFD; cases hFD
                    have ha_mem := ha_v.2 F hFP; rw [hFD] at ha_mem
                    exact Finset.mem_powerset.mp (hQC_sub D hDP (Finset.erase_subset _ _ ha_mem))
            have hdis_kk : Disjoint (blk k') (blk k) := by
              rcases Finset.mem_insert.mp hk'L with rfl | hk'P <;> rcases Finset.mem_insert.mp hkL with rfl | hkP
              · exact absurd rfl hkk
              · obtain ⟨D, hDP, rfl⟩ := Finset.mem_image.mp hkP; exact (hP.1 D hDP).2.symm
              · obtain ⟨D, hDP, rfl⟩ := Finset.mem_image.mp hk'P; exact (hP.1 D hDP).2
              · obtain ⟨D1, hD1, rfl⟩ := Finset.mem_image.mp hk'P
                obtain ⟨D2, hD2, rfl⟩ := Finset.mem_image.mp hkP
                exact hP.2.1 D1 hD1 D2 hD2 (fun e => hkk (congrArg some e))
            exact Finset.disjoint_left.mp hdis_kk (hsub hzk') hzk
        · intro hzk'; exact ⟨k, Finset.mem_erase.mp hk, hzk'⟩
      rw [h_lhs, h_rhs, hk_eq]
  refine ⟨g, portal, attach, hg, hp_v, ha_v, ?_⟩
  have hG_real := glueSet_realizes hab ha hb hP hQ0 hQC hg hp_v ha_v
  have hG_sub : glueSet P Q0 QC g portal attach ⊆ A := by
    intro w hw; rcases Finset.mem_union.mp hw with hw0 | hwP
    · have : glueBg P g portal attach none = bgA none := (hbg_eq none (Finset.mem_insert_self _ _)).symm
      rw [gluePiece, this] at hw0; exact hsubB hw0
    · obtain ⟨C, hCP, hwC⟩ := Finset.mem_biUnion.mp hwP
      have : glueBg P g portal attach (some C) = bgA (some C) :=
        (hbg_eq (some C) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hCP))).symm
      rw [gluePiece, this] at hwC; exact hsubC C hCP hwC
  exact Finset.eq_of_subset_of_card_le hG_sub (by rw [hG_real.1, hA.1])

lemma card_fun_filter_pi {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (d : β) (P : Finset α) (F : α → Finset β) :
    (Finset.univ.filter (fun f : α → β => (∀ C ∉ P, f C = d) ∧ ∀ C ∈ P, f C ∈ F C)).card =
      ∏ C ∈ P, (F C).card := by
  let S := Finset.univ.filter (fun f : α → β => (∀ C ∉ P, f C = d) ∧ ∀ C ∈ P, f C ∈ F C)
  let eqP : {f // f ∈ S} ≃ ∀ C : {C // C ∈ P}, {y : β // y ∈ F C.1} :=
    { toFun := fun ⟨f, hf⟩ C => ⟨f C.1, (Finset.mem_filter.mp hf).2.2 C.1 C.2⟩
      invFun := fun φ => ⟨fun C => if h : C ∈ P then (φ ⟨C, h⟩).1 else d,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun C hC => dif_neg hC, fun C hC => by
          simp [hC]⟩⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext; funext C; dsimp only; by_cases hC : C ∈ P
        · simp [hC]
        · rw [dif_neg hC]; exact ((Finset.mem_filter.mp hf).2.1 C hC).symm
      right_inv := fun φ => by funext C; simp [C.2] }
  rw [← Fintype.card_coe S]
  change Fintype.card {f // f ∈ S} = _
  rw [Fintype.card_congr eqP, Fintype.card_pi]
  simp_rw [Fintype.card_coe]
  exact Finset.prod_coe_sort P (fun C => (F C).card)

lemma realizes_card {a b : Fin n} (hab : a ≠ b) {B : W n} (ha : a ∈ B) (hb : b ∈ B)
    {P : Finset (W n)} (hP : partsCond B P) {Q0 : Finset (W n)} (hQ0 : Q0 ∈ pathPieces a b B)
    {QC : W n → Finset (W n)} (hQC : ∀ C ∈ P, QC C ∈ cyclePieces C) :
    2 * n * (Finset.univ.filter (Realizes a b B P Q0 QC)).card =
      (2 * B.card) * (2 * n) ^ P.card * P.prod (fun C => 2 * C.card + 1) := by
  by_cases hPe : P = ∅
  · subst hPe; rw [realizes_empty hab ha hb hP hQ0 QC]
    have hns := partsCond_card_sum ha hP; simp only [Finset.sum_empty, add_zero] at hns
    simp [hns]
  · have hPn : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hPe
    have h2B : 2 ≤ B.card := by
      have hs : ({a, b} : W n) ⊆ B := Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
      simpa [Finset.card_pair hab] using Finset.card_le_card hs
    have hQ0_card : Q0.card = 2 * B.card := by
      obtain ⟨p, hp', bg, α, rfl⟩ := (mem_pathPieces B Q0).mp hQ0; exact pathPiece_card h2B hp'.1 bg α
    have hQC_card : ∀ C ∈ P, (QC C).card = 2 * C.card + 1 := fun C hCP => by
      obtain ⟨c, hc, E, hE, hQeq⟩ := (mem_cyclePieces C (QC C)).mp (hQC C hCP)
      rw [hQeq]; exact cyclePiece_card (hP.1 C hCP).1 hE
    let T := Finset.univ.filter (fun t : (W n → Option (W n)) × (W n → W n) × (W n → W n) =>
      Good P t.1 ∧ PortalValid P QC t.2.1 ∧ AttachValid P Q0 QC t.1 t.2.1 t.2.2)
    have hbij : (Finset.univ.filter (Realizes a b B P Q0 QC)).card = T.card := by
      refine (Finset.card_bij (fun t _ => glueSet P Q0 QC t.1 t.2.1 t.2.2) ?_ ?_ ?_).symm
      · intro ⟨g, p, at_⟩ ht
        obtain ⟨hg, hp, ha_v⟩ := (Finset.mem_filter.mp ht).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, glueSet_realizes hab ha hb hP hQ0 hQC hg hp ha_v⟩
      · intro ⟨g1, p1, a1⟩ h1 ⟨g2, p2, a2⟩ h2 e
        obtain ⟨hg1, hp1, ha1⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨hg2, hp2, ha2⟩ := (Finset.mem_filter.mp h2).2
        obtain ⟨eg, ep, ea⟩ := glueSet_inj hab ha hb hP hQ0 hQC hg1 hg2 hp1 hp2 ha1 ha2 e
        subst eg; subst ep; subst ea; rfl
      · intro A hA
        obtain ⟨g, p, at_, hg, hp, ha_v, rfl⟩ :=
          realizes_exists_glue hab ha hb hP hQ0 hQC (Finset.mem_filter.mp hA).2
        exact ⟨(g, p, at_), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg, hp, ha_v⟩, rfl⟩
    let w0 : Option (W n) → Nat := fun j => match j with | none => 2 * B.card | some D => 2 * D.card
    have hT_eq : T.card = ∑ g ∈ GoodFinset P,
        (Finset.univ.filter (PortalValid P QC)).sum (fun portal =>
          (Finset.univ.filter (AttachValid P Q0 QC g portal)).card) := by
      have hcard_split : T.card = ∑ g : W n → Option (W n),
          if Good P g then ∑ portal : W n → W n,
            if PortalValid P QC portal then (Finset.univ.filter (AttachValid P Q0 QC g portal)).card else 0 else 0 := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Fintype.sum_prod_type]
        by_cases hg : Good P g
        · rw [if_pos hg]
          refine Finset.sum_congr rfl fun portal _ => ?_
          by_cases hp : PortalValid P QC portal
          · rw [if_pos hp, Finset.card_filter]
            refine Finset.sum_congr rfl fun at_ _ => by simp [hg, hp]
          · rw [if_neg hp]; simp [hp]
        · rw [if_neg hg]; simp [hg]
      rw [hcard_split, ← Finset.sum_filter (s := Finset.univ) (p := Good P)]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_filter (s := Finset.univ) (p := PortalValid P QC)]
    have ha_card : ∀ g ∈ GoodFinset P, ∀ portal ∈ Finset.univ.filter (PortalValid P QC),
        (Finset.univ.filter (AttachValid P Q0 QC g portal)).card = ∏ C ∈ P, w0 (g C) := by
      intro g hg portal hp
      have hg' := (Finset.mem_filter.mp hg).2; have hp' := (Finset.mem_filter.mp hp).2
      let F : W n → Finset (W n) := fun C => match g C with | none => Q0 | some D => (QC D).erase (portal D)
      have hfilter_eq : Finset.univ.filter (AttachValid P Q0 QC g portal) =
          Finset.univ.filter (fun f : W n → W n => (∀ C ∉ P, f C = ∅) ∧ ∀ C ∈ P, f C ∈ F C) := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, AttachValid, F]
        refine and_congr_right fun _ => forall₂_congr fun C _ => ?_
        cases g C <;> rfl
      rw [hfilter_eq, card_fun_filter_pi (∅ : W n) P F]
      refine Finset.prod_congr rfl fun C hCP => ?_
      dsimp [F, w0]
      rcases hg'.2.1 C hCP with h0 | ⟨D, hDP, hD⟩
      · rw [h0]; exact hQ0_card
      · rw [hD, Finset.card_erase_of_mem (hp'.2 D hDP), hQC_card D hDP]; dsimp [w0]; try omega
    have hp_card : (Finset.univ.filter (PortalValid P QC)).card = ∏ C ∈ P, (2 * C.card + 1) := by
      have hfilter_eq : Finset.univ.filter (PortalValid P QC) =
          Finset.univ.filter (fun f : W n → W n => (∀ C ∉ P, f C = ∅) ∧ ∀ C ∈ P, f C ∈ QC C) := by
        ext f; simp [PortalValid]
      rw [hfilter_eq, card_fun_filter_pi (∅ : W n) P QC]
      exact Finset.prod_congr rfl hQC_card
    have hg_sum : ∑ g ∈ GoodFinset P, ∏ C ∈ P, w0 (g C) = 2 * B.card * (2 * n) ^ (P.card - 1) := by
      rw [abel_tree_sum P w0, if_neg hPe]
      have hns := partsCond_card_sum ha hP
      have hsum : w0 none + ∑ j ∈ P, w0 (some j) = 2 * n := by
        dsimp [w0]; rw [← Finset.mul_sum]; omega
      rw [hsum]
    have hprod_sum : T.card = 2 * B.card * (2 * n) ^ (P.card - 1) * P.prod (fun C => 2 * C.card + 1) := by
      rw [hT_eq]
      have hin : ∀ g ∈ GoodFinset P,
          (Finset.univ.filter (PortalValid P QC)).sum (fun portal =>
            (Finset.univ.filter (AttachValid P Q0 QC g portal)).card) =
          (∏ C ∈ P, (2 * C.card + 1)) * ∏ C ∈ P, w0 (g C) := by
        intro g hg
        rw [Finset.sum_congr rfl (ha_card g hg), Finset.sum_const, hp_card, smul_eq_mul]
      rw [Finset.sum_congr rfl hin, ← Finset.mul_sum, hg_sum]; ring
    rw [hbij, hprod_sum]
    have h1P : 1 ≤ P.card := hPn.card_pos
    have hpow : 2 * n * (2 * n) ^ (P.card - 1) = (2 * n) ^ P.card := by
      rw [← pow_succ']; congr 1; omega
    calc 2 * n * (2 * B.card * (2 * n) ^ (P.card - 1) * P.prod (fun C => 2 * C.card + 1))
        = 2 * B.card * (2 * n * (2 * n) ^ (P.card - 1)) * P.prod (fun C => 2 * C.card + 1) := by ring
      _ = 2 * B.card * (2 * n) ^ P.card * P.prod (fun C => 2 * C.card + 1) := by rw [hpow]

end BipartiteTreeSection

section OptimumAndCountSection
open scoped BigOperators Classical

def optimumPred (a b : Fin n) (A : Finset (W n)) : Prop :=
  ∃ (m : Nat) (row : Fin m → W n),
    Finset.univ.image row = A ∧ keepsPred a b m row ∧
    ∀ (k : Nat) (other : Fin k → W n), keepsPred a b k other → m ≤ k

lemma exists_pathOrder_univ {a b : Fin n} (hab : a ≠ b) :
    ∃ p : Fin (Finset.univ : W n).card → Fin n, PathOrder a b (Finset.univ : W n) p := by
  have hucard : (Finset.univ : W n).card = n := by rw [Finset.card_univ, Fintype.card_fin]
  have hn : 2 ≤ n := by
    have h2 := Finset.card_le_univ ({a, b} : W n)
    rwa [Finset.card_pair hab, Fintype.card_fin] at h2
  let M : W n := (Finset.univ.erase a).erase b
  have hba : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
  have hM : M.card = n - 2 := by
    rw [Finset.card_erase_of_mem hba, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]; omega
  let f : Fin (n - 2) ≃ { x : Fin n // x ∈ M } :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hM])).symm
  let p : Fin (Finset.univ : W n).card → Fin n := fun k =>
    if _ : k.val = 0 then a
    else if _ : k.val = n - 1 then b
    else (f ⟨k.val - 1, by have := k.isLt; omega⟩).1
  have hp_inj : Function.Injective p := fun j k e => by
    dsimp only [p] at e
    by_cases hj0 : j.val = 0 <;> by_cases hk0 : k.val = 0
    · exact Fin.ext (hj0.trans hk0.symm)
    · rw [dif_pos hj0, dif_neg hk0] at e
      by_cases hkl : k.val = n - 1
      · rw [dif_pos hkl] at e; exact absurd e hab
      · rw [dif_neg hkl] at e
        exact absurd e.symm (Finset.mem_erase.mp (Finset.mem_erase.mp (f _).2).2).1
    · rw [dif_neg hj0, dif_pos hk0] at e
      by_cases hjl : j.val = n - 1
      · rw [dif_pos hjl] at e; exact absurd e.symm hab
      · rw [dif_neg hjl] at e
        exact absurd e (Finset.mem_erase.mp (Finset.mem_erase.mp (f _).2).2).1
    · rw [dif_neg hj0, dif_neg hk0] at e
      by_cases hjl : j.val = n - 1 <;> by_cases hkl : k.val = n - 1
      · exact Fin.ext (hjl.trans hkl.symm)
      · rw [dif_pos hjl, dif_neg hkl] at e
        exact absurd e.symm (Finset.mem_erase.mp (f _).2).1
      · rw [dif_neg hjl, dif_pos hkl] at e
        exact absurd e (Finset.mem_erase.mp (f _).2).1
      · rw [dif_neg hjl, dif_neg hkl] at e
        have h1 := congrArg Fin.val (f.injective (Subtype.ext e))
        exact Fin.ext (by dsimp at h1; omega)
  refine ⟨p, hp_inj, fun _ => Finset.mem_univ _, fun h0 => ?_, fun hl => ?_⟩
  · dsimp [p]
  · dsimp [p]; rw [dite_eq_right (by rw [Fintype.card_fin]; omega), dite_eq_left (by rw [Fintype.card_fin])]

lemma row_of_good_ind {a b : Fin n} (hab : a ≠ b) {A : Finset (W n)}
    (hAc : A.card = 2 * n) (hg : ∀ i, demand a b i ≤ pairs (ind A) i) :
    ∃ row : Fin (2 * n) → W n, Finset.univ.image row = A ∧ keepsPred a b (2 * n) row := by
  let e : Fin (2 * n) ≃ { x : W n // x ∈ A } :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hAc])).symm
  let row : Fin (2 * n) → W n := fun k => (e k).1
  have himg : Finset.univ.image row = A := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, row]
    exact ⟨fun ⟨k, hk⟩ => hk ▸ (e k).2, fun hx => ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩
  have hfreq : freq row = ind A := by
    funext x; unfold freq ind; by_cases hx : x ∈ A
    · rw [if_pos hx]
      have hinj : Function.Injective row := fun j k h => e.injective (Subtype.ext h)
      have hk : e.symm ⟨x, hx⟩ ∈ Finset.univ.filter (fun k => row k = x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
      have heq : Finset.univ.filter (fun k => row k = x) = {e.symm ⟨x, hx⟩} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hk, fun k hk' =>
          hinj ((Finset.mem_filter.mp hk').2.trans (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)).symm)⟩
      rw [heq, Finset.card_singleton]
    · rw [if_neg hx]; apply Finset.card_eq_zero.mpr; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; exact hx (h ▸ (e k).2)
  refine ⟨row, himg, (keeps_iff_demand a b (2 * n) row).mpr (by simpa only [hfreq] using hg)⟩

lemma keeps_min_2n {a b : Fin n} (hab : a ≠ b) {m : Nat} (row : Fin m → W n)
    (hk : keepsPred a b m row) : 2 * n ≤ m := by
  have hg := (keeps_iff_demand a b m row).mp hk
  obtain ⟨v, sv, mv, pv, _⟩ := sorts_with_lift_ab a b (freq row) (List.finRange n) hg
  have anti := sorted_antitone (fun i => sv i (List.mem_finRange i))
  have hm := (sorted_mass_ab hab anti (fun i => (hg i).trans (pv i))).1
  rw [mv, allRows] at hm; exact hm

lemma optimumPred_iff {a b : Fin n} (hab : a ≠ b) (A : Finset (W n)) :
    optimumPred a b A ↔ A.card = 2 * n ∧ ∀ i, demand a b i ≤ pairs (ind A) i := by
  constructor
  · rintro ⟨m, row, rfl, hk, hmin⟩
    obtain ⟨p, hp⟩ := exists_pathOrder_univ hab
    have hn2 : 2 ≤ (Finset.univ : W n).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      have h2 := Finset.card_le_univ ({a, b} : W n)
      rwa [Finset.card_pair hab, Fintype.card_fin] at h2
    let Q0 := pathPiece p (fun _ => false) (fun _ => false)
    have hQ0c : Q0.card = 2 * n := by
      have hpc := pathPiece_card hn2 hp.1 (fun _ => false) (fun _ => false)
      have hu : (Finset.univ : W n).card = n := by rw [Finset.card_univ, Fintype.card_fin]
      exact hpc.trans (by rw [hu])
    have hQ0g : ∀ i, demand a b i ≤ pairs (ind Q0) i := fun i => by
      have hcard_eq : (Finset.univ.image p).card = (Finset.univ : W n).card := by
        rw [Finset.card_image_of_injective _ hp.1, Finset.card_univ, Fintype.card_fin]
      have himg : Finset.univ.image p = Finset.univ := Finset.eq_of_subset_of_card_le
        (Finset.subset_univ _) hcard_eq.ge
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (by rw [himg]; exact Finset.mem_univ i)
      exact pathPiece_pairs hab hp _ _ k
    obtain ⟨row0, _, hk0⟩ := row_of_good_ind hab hQ0c hQ0g
    have hm_eq : m = 2 * n := le_antisymm (hmin (2 * n) row0 hk0) (keeps_min_2n hab row hk)
    have hg := (keeps_iff_demand a b m row).mp hk
    have hmass : ∑ x, freq row x = 2 * n := (allRows row).trans hm_eq
    have h1 := (extremal_squares_ab hab hg hmass).1
    have hfreq_eq : freq row = ind (Finset.univ.image row) := by
      funext x; unfold freq ind
      by_cases hx : x ∈ Finset.univ.image row
      · rw [if_pos hx]
        have hpos : 0 < (Finset.univ.filter (fun k => row k = x)).card := by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hle := h1 x; unfold freq at hle; omega
      · rw [if_neg hx]; apply Finset.card_eq_zero.mpr; ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h; exact hx (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h⟩)
    refine ⟨?_, by rwa [← hfreq_eq]⟩
    have hsum : (Finset.univ.image row).card = ∑ x, ind (Finset.univ.image row) x := by
      simp [ind, Finset.sum_boole]
    rw [hsum, ← hfreq_eq, hmass]
  · rintro ⟨hAc, hg⟩
    obtain ⟨row, himg, hk⟩ := row_of_good_ind hab hAc hg
    exact ⟨2 * n, row, himg, hk, fun k other hk' => keeps_min_2n hab other hk'⟩

def pathsSet (a b : Fin n) : Finset (W n) := Finset.univ.filter (fun B : W n => a ∈ B ∧ b ∈ B)
noncomputable def partsSet (B : W n) : Finset (Finset (W n)) := Finset.univ.filter (partsCond B)
noncomputable def CycleChoice (P : Finset (W n)) : Finset (W n → Finset (W n)) :=
  Finset.univ.filter (fun QC => (∀ C ∉ P, QC C = ∅) ∧ ∀ C ∈ P, QC C ∈ cyclePieces C)

lemma hasSq_image_union {D bg : W n} {Q A : Finset (W n)} (hQ : Q ⊆ D.powerset)
    (hdis : Disjoint bg D) (hsub : Q.image (· ∪ bg) ⊆ A) {u v : Fin n} (hu : u ∈ D) (hv : v ∈ D)
    (hsq : HasSq (ind Q) u v) : HasSq (ind A) u v := by
  obtain ⟨x, hx, hxu, hxv, hxuv⟩ := hsq
  have posQ : ∀ {z}, 0 < ind Q z → z ∈ Q := fun {z} hz => by unfold ind at hz; split_ifs at hz with h <;> [exact h; omega]
  have hu_bg : u ∉ bg := Finset.disjoint_right.mp hdis hu
  have hv_bg : v ∉ bg := Finset.disjoint_right.mp hdis hv
  have hf : ∀ {i z}, i ∈ D → z ⊆ D → flipBit i (z ∪ bg) = flipBit i z ∪ bg := fun {i z} hi hz => by
    have hib : i ∉ bg := Finset.disjoint_right.mp hdis hi
    ext w; by_cases hw : w = i <;> simp [flip_mem, hw, hib]
  have hxD := Finset.mem_powerset.mp (hQ (posQ hx))
  have hxvD := Finset.mem_powerset.mp (hQ (posQ hxv))
  have posA : ∀ {z}, z ∈ Q → 0 < ind A (z ∪ bg) := fun hz => by simp [ind, hsub (Finset.mem_image_of_mem _ hz)]
  refine ⟨x ∪ bg, posA (posQ hx), ?_, ?_, ?_⟩
  · rw [hf hu hxD]; exact posA (posQ hxu)
  · rw [hf hv hxD]; exact posA (posQ hxv)
  · rw [hf hv hxD, hf hu hxvD]; exact posA (posQ hxuv)

lemma optimum_exists_realizes {a b : Fin n} (hab : a ≠ b) {A : Finset (W n)}
    (hAc : A.card = 2 * n) (hg : ∀ i, demand a b i ≤ pairs (ind A) i) :
    ∃ B ∈ pathsSet a b, ∃ P ∈ partsSet B, ∃ Q0 ∈ pathPieces a b B, ∃ QC ∈ CycleChoice P,
      Realizes a b B P Q0 QC A := by
  have hmass : ∑ x, ind A x = 2 * n := by
    simp only [ind, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]; exact hAc
  obtain ⟨one, pairsD, R, hsymm, hloop, hdeg, hsq⟩ := extremal_squares_ab hab hg hmass
  obtain ⟨haB, hbB, hC3, hdisP, hcov, ⟨p, h2B, hp_inj, hp_cov, hp0, hpl, hp_adj⟩, hcyc⟩ :=
    graph_partition_ab hab hsymm hloop hdeg
  let B := Finset.univ.filter (Relation.ReflTransGen R a)
  let P := (Finset.univ \ B).image (fun v => Finset.univ.filter (Relation.ReflTransGen R v))
  have hp_ord : PathOrder a b B p := ⟨hp_inj, fun k => (hp_cov _).mpr ⟨k, rfl⟩, hp0, hpl⟩
  obtain ⟨bg, α, bgB, hdisB, hsubB⟩ := pathPiece_of_path hab h2B hp_ord one (fun k => pairsD (p k))
    (fun m hm => hsq _ _ ((hp_adj _ _ (hp_cov _ |>.mpr ⟨_, rfl⟩)).mpr ⟨m, hm, Or.inl ⟨rfl, rfl⟩⟩))
  have hQ0_mem : pathPiece p bg α ∈ pathPieces a b B :=
    (mem_pathPieces B _).mpr ⟨p, hp_ord, bg, α, rfl⟩
  have hQ0_sub : (pathPiece p bg α).image (· ∪ bgB) ⊆ A := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hpos := hsubB x hx
    unfold ind at hpos; split_ifs at hpos with h <;> [exact h; omega]
  have hC_ex : ∀ C ∈ P, ∃ Q ∈ cyclePieces C, ∃ bgC : W n, Disjoint bgC C ∧ Q.image (· ∪ bgC) ⊆ A := by
    intro C hCP
    obtain ⟨ring, h3C, hr_inj, hr_cov, hr_adj⟩ := hcyc C hCP
    have hpc : ∀ h, pairs (ind A) (ring h) = 3 := fun h => by
      have hrC : ring h ∈ C := (hr_cov _).mpr ⟨h, rfl⟩
      have hra : ring h ≠ a := fun e => Finset.disjoint_left.mp (hC3 C hCP).2 (e ▸ hrC) haB
      have hrb : ring h ≠ b := fun e => Finset.disjoint_left.mp (hC3 C hCP).2 (e ▸ hrC) hbB
      rw [pairsD]; simp [demand, hra, hrb]
    have hrs : ∀ h, HasSq (ind A) (ring h) (ring (cycNext h)) := fun h =>
      hsq _ _ ((hr_adj _ _ ((hr_cov _).mpr ⟨h, rfl⟩)).mpr ⟨h, cycNext h, rfl, Or.inl ⟨rfl, rfl⟩⟩)
    obtain ⟨c, hc, E, hE, bgC, hdisC, hsubC⟩ := cyclePiece_of_cycle h3C hr_inj hr_cov one hpc hrs
    refine ⟨cyclePiece C c E, (mem_cyclePieces C _).mpr ⟨c, hc, E, hE, rfl⟩, bgC, hdisC, fun z hz => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hpos := hsubC x hx
    unfold ind at hpos; split_ifs at hpos with h <;> [exact h; omega]
  let QC : W n → Finset (W n) := fun C => if h : C ∈ P then (hC_ex C h).choose else ∅
  refine ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haB, hbB⟩,
    P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC3, hdisP, hcov⟩,
    pathPiece p bg α, hQ0_mem,
    QC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun C h => dif_neg h, fun C h => by
      dsimp [QC]; rw [dif_pos h]; exact (hC_ex C h).choose_spec.1⟩,
    hAc, hg, ⟨bgB, hdisB, hQ0_sub⟩, fun C hCP => by
      dsimp [QC]; rw [dif_pos hCP]; exact (hC_ex C hCP).choose_spec.2⟩

lemma realizes_image_inter {a b : Fin n} (hab : a ≠ b) {B : W n} (ha : a ∈ B) (hb : b ∈ B)
    {P : Finset (W n)} (hP : partsCond B P) {Q0 : Finset (W n)} (hQ0 : Q0 ∈ pathPieces a b B)
    {QC : W n → Finset (W n)} (hQC : ∀ C ∈ P, QC C ∈ cyclePieces C)
    {A : Finset (W n)} (hA : Realizes a b B P Q0 QC A) :
    A.image (· ∩ B) = Q0 ∧ ∀ C ∈ P, A.image (· ∩ C) = QC C := by
  have hQ0_sub := pathPiece_subset hQ0
  have hQC_sub : ∀ C ∈ P, QC C ⊆ C.powerset := fun C hCP => by
    obtain ⟨c, hc, E, hE, hQeq⟩ := (mem_cyclePieces C (QC C)).mp (hQC C hCP)
    rw [hQeq]
    exact cyclePiece_subset (hP.1 C hCP).1 hE hc
  have h_int (u bg D : W n) (hu : u ⊆ D) (hdis : Disjoint bg D) : (u ∪ bg) ∩ D = u := by
    ext z; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨h, hz⟩ => h.resolve_right (fun hbg => Finset.disjoint_left.mp hdis hbg hz), fun h => ⟨Or.inl h, hu h⟩⟩
  obtain ⟨g, portal, attach, hg, hp, ha_v, rfl⟩ := realizes_exists_glue hab ha hb hP hQ0 hQC hA
  have hdisB := glueBg_disjoint hP hQ0_sub hQC_sub hg hp ha_v (Or.inl rfl)
  have hdisC : ∀ C ∈ P, Disjoint (glueBg P g portal attach (some C)) C := fun C hCP =>
    glueBg_disjoint hP hQ0_sub hQC_sub hg hp ha_v (Or.inr ⟨C, hCP, rfl⟩)
  refine ⟨Finset.Subset.antisymm ?_ ?_, fun C hCP => Finset.Subset.antisymm ?_ ?_⟩
  · intro u hu; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    rcases Finset.mem_union.mp hx with hx0 | hxP
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx0
      rwa [h_int v _ B (Finset.mem_powerset.mp (hQ0_sub hv)) hdisB]
    · obtain ⟨C, hCP, hxC⟩ := Finset.mem_biUnion.mp hxP
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hxC
      have hdis_vB := Finset.disjoint_of_subset_left (Finset.mem_powerset.mp (hQC_sub C hCP hv)) (hP.1 C hCP).2
      have hsub_int : (v ∪ glueBg P g portal attach (some C)) ∩ B =
          glueProj P g portal attach (some C) none := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union, glueBg, Finset.mem_biUnion, Finset.mem_erase]
        constructor
        · rintro ⟨h1 | ⟨k, ⟨hk1, hk2⟩, hzk⟩, hzB⟩
          · exact absurd hzB (Finset.disjoint_left.mp hdis_vB h1)
          · by_cases hk0 : k = none
            · exact hk0 ▸ hzk
            · exfalso
              have hkL : ∃ D ∈ P, k = some D := by
                rcases Finset.mem_insert.mp hk2 with h | h
                · exact absurd h hk0
                · obtain ⟨D, hDP, hDeq⟩ := Finset.mem_image.mp h
                  exact ⟨D, hDP, hDeq.symm⟩
              obtain ⟨D, hDP, rfl⟩ := hkL
              have hdis_kB : glueProj P g portal attach (some C) (some D) ⊆ D := by
                dsimp [glueProj]
                cases hpc : pathChild g D P.card C with
                | none => exact Finset.mem_powerset.mp (hQC_sub D hDP (hp.2 D hDP))
                | some F =>
                  obtain ⟨_, _, hFD⟩ := pathChild_spec P.card C F hpc
                  have hFP : F ∈ P := by by_contra hn; rw [hg.1 F hn] at hFD; cases hFD
                  have ha_m := ha_v.2 F hFP; rw [hFD] at ha_m
                  exact Finset.mem_powerset.mp (hQC_sub D hDP (Finset.erase_subset _ _ ha_m))
              exact Finset.disjoint_left.mp (hP.1 D hDP).2 (hdis_kB hzk) hzB
        · intro hzk
          refine ⟨Or.inr ⟨none, ⟨by simp, Finset.mem_insert_self _ _⟩, hzk⟩, ?_⟩
          obtain ⟨kC, hkC1, hkC_le, hkC_it⟩ := iterOpt_le_card hg hCP
          have hrc := rootChild_props hg kC C hCP hkC_it hkC1
          rw [← rootChild_stable kC C hkC1 hkC_it P.card kC hkC_le le_rfl] at hrc
          have ha_m := ha_v.2 _ hrc.1; rw [hrc.2] at ha_m
          exact Finset.mem_powerset.mp (hQ0_sub ha_m) hzk
      rw [hsub_int]; dsimp [glueProj]
      obtain ⟨kC, hkC1, hkC_le, hkC_it⟩ := iterOpt_le_card hg hCP
      have hrc := rootChild_props hg kC C hCP hkC_it hkC1
      rw [← rootChild_stable kC C hkC1 hkC_it P.card kC hkC_le le_rfl] at hrc
      have ha_m := ha_v.2 _ hrc.1; rwa [hrc.2] at ha_m
  · intro u hu
    exact Finset.mem_image.mpr ⟨u ∪ glueBg P g portal attach none,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu),
      h_int u _ B (Finset.mem_powerset.mp (hQ0_sub hu)) hdisB⟩
  · intro u hu; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    rcases Finset.mem_union.mp hx with hx0 | hxP
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx0
      have hdis_vC := Finset.disjoint_of_subset_left (Finset.mem_powerset.mp (hQ0_sub hv)) (hP.1 C hCP).2.symm
      have h_eq : (v ∪ glueBg P g portal attach none) ∩ C = portal C := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union, glueBg, Finset.mem_biUnion, Finset.mem_erase]
        constructor
        · rintro ⟨h1 | ⟨k, ⟨hk1, hk2⟩, hzk⟩, hzC⟩
          · exact absurd hzC (Finset.disjoint_left.mp hdis_vC h1)
          · rcases Finset.mem_insert.mp hk2 with rfl | hkP
            · exact absurd rfl hk1
            · obtain ⟨D, hDP, rfl⟩ := Finset.mem_image.mp hkP
              by_cases hDC : D = C
              · subst hDC; exact hzk
              · exfalso
                have hpD : glueProj P g portal attach none (some D) ⊆ D :=
                  Finset.mem_powerset.mp (hQC_sub D hDP (hp.2 D hDP))
                exact Finset.disjoint_left.mp (hP.2.1 D hDP C hCP hDC) (hpD hzk) hzC
        · intro hz
          exact ⟨Or.inr ⟨some C, ⟨by simp, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hCP)⟩, hz⟩,
            Finset.mem_powerset.mp (hQC_sub C hCP (hp.2 C hCP)) hz⟩
      rw [h_eq]; exact hp.2 C hCP
    · obtain ⟨D, hDP, hxD⟩ := Finset.mem_biUnion.mp hxP
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hxD
      by_cases hDC : D = C
      · subst hDC; rwa [h_int v _ D (Finset.mem_powerset.mp (hQC_sub D hDP hv)) (hdisC D hDP)]
      · have hdis_vC := Finset.disjoint_of_subset_left (Finset.mem_powerset.mp (hQC_sub D hDP hv)) (hP.2.1 D hDP C hCP hDC)
        have h_eq : (v ∪ glueBg P g portal attach (some D)) ∩ C = glueProj P g portal attach (some D) (some C) := by
          ext z; simp only [Finset.mem_inter, Finset.mem_union, glueBg, Finset.mem_biUnion, Finset.mem_erase]
          constructor
          · rintro ⟨h1 | ⟨k, ⟨hk1, hk2⟩, hzk⟩, hzC⟩
            · exact absurd hzC (Finset.disjoint_left.mp hdis_vC h1)
            · by_cases hkC : k = some C
              · exact hkC ▸ hzk
              · exfalso
                rcases Finset.mem_insert.mp hk2 with rfl | hkP
                · obtain ⟨kD, hkD1, hkD_le, hkD_it⟩ := iterOpt_le_card hg hDP
                  have hrc := rootChild_props hg kD D hDP hkD_it hkD1
                  rw [← rootChild_stable kD D hkD1 hkD_it P.card kD hkD_le le_rfl] at hrc
                  have ha_m := ha_v.2 _ hrc.1; rw [hrc.2] at ha_m
                  exact Finset.disjoint_left.mp (hP.1 C hCP).2 hzC (Finset.mem_powerset.mp (hQ0_sub ha_m) hzk)
                · obtain ⟨E, hEP, rfl⟩ := Finset.mem_image.mp hkP
                  have hEC : E ≠ C := fun e => hkC (congrArg some e)
                  have hsubE : glueProj P g portal attach (some D) (some E) ⊆ E := by
                    dsimp [glueProj]; cases hpc : pathChild g E P.card D with
                    | none => exact Finset.mem_powerset.mp (hQC_sub E hEP (hp.2 E hEP))
                    | some F =>
                      obtain ⟨_, _, hFE⟩ := pathChild_spec P.card D F hpc
                      have hFP : F ∈ P := by by_contra hn; rw [hg.1 F hn] at hFE; cases hFE
                      have ha_m := ha_v.2 F hFP; rw [hFE] at ha_m
                      exact Finset.mem_powerset.mp (hQC_sub E hEP (Finset.erase_subset _ _ ha_m))
                  exact Finset.disjoint_left.mp (hP.2.1 E hEP C hCP hEC) (hsubE hzk) hzC
          · intro hzk
            refine ⟨Or.inr ⟨some C, ⟨fun e => hDC (Option.some.inj e).symm,
              Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hCP)⟩, hzk⟩, ?_⟩
            dsimp [glueProj] at hzk; cases hpc : pathChild g C P.card D with
            | none => rw [hpc] at hzk; exact Finset.mem_powerset.mp (hQC_sub C hCP (hp.2 C hCP)) hzk
            | some F =>
              rw [hpc] at hzk
              obtain ⟨_, _, hFC⟩ := pathChild_spec P.card D F hpc
              have hFP : F ∈ P := by by_contra hn; rw [hg.1 F hn] at hFC; cases hFC
              have ha_m := ha_v.2 F hFP; rw [hFC] at ha_m
              exact Finset.mem_powerset.mp (hQC_sub C hCP (Finset.erase_subset _ _ ha_m)) hzk
        rw [h_eq]; dsimp [glueProj]
        cases hpc : pathChild g C P.card D with
        | none => exact hp.2 C hCP
        | some F =>
          obtain ⟨_, _, hFC⟩ := pathChild_spec P.card D F hpc
          have hFP : F ∈ P := by by_contra hn; rw [hg.1 F hn] at hFC; cases hFC
          have ha_m := ha_v.2 F hFP; rw [hFC] at ha_m; exact Finset.erase_subset _ _ ha_m
  · intro u hu
    exact Finset.mem_image.mpr ⟨u ∪ glueBg P g portal attach (some C),
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hCP, Finset.mem_image_of_mem _ hu⟩),
      h_int u _ C (Finset.mem_powerset.mp (hQC_sub C hCP hu)) (hdisC C hCP)⟩

lemma realizes_canonical_BP {a b : Fin n} (hab : a ≠ b) {B : W n} (ha : a ∈ B) (hb : b ∈ B)
    {P : Finset (W n)} (hP : partsCond B P) {Q0 : Finset (W n)} (hQ0 : Q0 ∈ pathPieces a b B)
    {QC : W n → Finset (W n)} (hQC : ∀ C ∈ P, QC C ∈ cyclePieces C)
    {A : Finset (W n)} (hA : Realizes a b B P Q0 QC A) :
    let RA : Fin n → Fin n → Prop := fun u v => u ≠ v ∧ HasSq (ind A) u v
    B = Finset.univ.filter (Relation.ReflTransGen RA a) ∧
    P = (Finset.univ \ B).image (fun v => Finset.univ.filter (Relation.ReflTransGen RA v)) := by
  intro RA
  have hQ0_sub := pathPiece_subset hQ0
  have hQC_sub : ∀ C ∈ P, QC C ⊆ C.powerset := fun C hCP => by
    obtain ⟨c, hc, E, hE, hQeq⟩ := (mem_cyclePieces C (QC C)).mp (hQC C hCP)
    rw [hQeq]
    exact cyclePiece_subset (hP.1 C hCP).1 hE hc
  obtain ⟨bgB, hdisB, hsubB⟩ := hA.2.2.1
  have hpairs := (realized_bg_unique hab ha hb hP hQ0 hQC hA).1
  obtain ⟨p, hp, bg, α, rfl⟩ := (mem_pathPieces B Q0).mp hQ0
  have hp_img : Finset.univ.image p = B := Finset.eq_of_subset_of_card_le
    (fun z hz => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz; exact hp.2.1 j)
    (by rw [Finset.card_image_of_injective _ hp.1, Finset.card_univ, Fintype.card_fin])
  have hp_cov : ∀ i, i ∈ B ↔ ∃ k, p k = i := fun i => by
    have heq : i ∈ B ↔ i ∈ Finset.univ.image p := by rw [hp_img]
    rw [heq, Finset.mem_image]
    exact ⟨fun ⟨k, _, hk⟩ => ⟨k, hk⟩, fun ⟨k, hk⟩ => ⟨k, Finset.mem_univ _, hk⟩⟩
  have h2B : 2 ≤ B.card := by
    have hs : ({a, b} : W n) ⊆ B := Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
    simpa [Finset.card_pair hab] using Finset.card_le_card hs
  have hr_ex : ∀ C ∈ P, ∃ (c : W n) (r : Fin C.card → Fin n),
      RingOrder C r ∧ c ∈ C.powerset ∧ QC C = cyclePiece C c (cycleEdges r) := by
    intro C hCP
    obtain ⟨c, hc, E, hE, hQeq⟩ := (mem_cyclePieces C (QC C)).mp (hQC C hCP)
    obtain ⟨r, hro, hEeq⟩ := (cycleGraphs_props (hP.1 C hCP).1 hE).2.2
    exact ⟨c, r, hro, hc, hEeq ▸ hQeq⟩
  let ringOf (C : W n) (hCP : C ∈ P) : Fin C.card → Fin n := (hr_ex C hCP).choose_spec.choose
  let R0 : Fin n → Fin n → Prop := fun u v =>
    (∃ (k : Nat) (hk : k + 1 < B.card), (p ⟨k, by omega⟩ = u ∧ p ⟨k + 1, hk⟩ = v) ∨
      (p ⟨k, by omega⟩ = v ∧ p ⟨k + 1, hk⟩ = u)) ∨
    ∃ (C : W n) (hCP : C ∈ P), ∃ h : Fin C.card, (ringOf C hCP h = u ∧ ringOf C hCP (cycNext h) = v) ∨
      (ringOf C hCP h = v ∧ ringOf C hCP (cycNext h) = u)
  have hR0_sub_RA : ∀ u v, R0 u v → RA u v := by
    intro u v huv
    rcases huv with ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨C, hCP, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hne : p ⟨k, by omega⟩ ≠ p ⟨k + 1, hk⟩ := fun e => by
        have := congrArg Fin.val (hp.1 e); dsimp at this; omega
      have hne_i : (⟨k, by omega⟩ : Fin B.card) ≠ ⟨k + 1, hk⟩ := fun e => by
        have := congrArg Fin.val e; dsimp at this; omega
      have hsq := (pathPiece_hasSq_iff h2B hp.1 bg α hne_i).mpr (Or.inl rfl)
      exact ⟨hne, hasSq_image_union hQ0_sub hdisB hsubB (hp.2.1 _) (hp.2.1 _) hsq⟩
    · have hne : p ⟨k + 1, hk⟩ ≠ p ⟨k, by omega⟩ := fun e => by
        have := congrArg Fin.val (hp.1 e); dsimp at this; omega
      have hne_i : (⟨k + 1, hk⟩ : Fin B.card) ≠ ⟨k, by omega⟩ := fun e => by
        have := congrArg Fin.val e; dsimp at this; omega
      have hsq := (pathPiece_hasSq_iff h2B hp.1 bg α hne_i).mpr (Or.inr rfl)
      exact ⟨hne, hasSq_image_union hQ0_sub hdisB hsubB (hp.2.1 _) (hp.2.1 _) hsq⟩
    · let c := (hr_ex C hCP).choose
      let r := ringOf C hCP
      have hspec := (hr_ex C hCP).choose_spec.choose_spec
      have hro := hspec.1; have hc := hspec.2.1; have hQeq := hspec.2.2
      obtain ⟨bgC, hdisC, hsubC⟩ := hA.2.2.2 C hCP
      have hC3 := (hP.1 C hCP).1
      have hne : r h ≠ r (cycNext h) := fun e => cycNext_ne hC3 h (hro.1 e).symm
      have hsq : HasSq (ind (QC C)) (r h) (r (cycNext h)) := by
        rw [hQeq, cyclePiece_hasSq_iff hC3 (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hro⟩, rfl⟩) c hne]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact ⟨hne, hasSq_image_union (hQC_sub C hCP) hdisC hsubC (hro.2.1 _ |>.mpr ⟨_, rfl⟩) (hro.2.1 _ |>.mpr ⟨_, rfl⟩) hsq⟩
    · let c := (hr_ex C hCP).choose
      let r := ringOf C hCP
      have hspec := (hr_ex C hCP).choose_spec.choose_spec
      have hro := hspec.1; have hc := hspec.2.1; have hQeq := hspec.2.2
      obtain ⟨bgC, hdisC, hsubC⟩ := hA.2.2.2 C hCP
      have hC3 := (hP.1 C hCP).1
      have hne : r (cycNext h) ≠ r h := fun e => cycNext_ne hC3 h (hro.1 e)
      have hsq : HasSq (ind (QC C)) (r (cycNext h)) (r h) := by
        rw [hQeq, cyclePiece_hasSq_iff hC3 (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hro⟩, rfl⟩) c hne]
        rw [Finset.pair_comm]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact ⟨hne, hasSq_image_union (hQC_sub C hCP) hdisC hsubC (hro.2.1 _ |>.mpr ⟨_, rfl⟩) (hro.2.1 _ |>.mpr ⟨_, rfl⟩) hsq⟩
  have hRA_eq_R0 : ∀ u v, RA u v ↔ R0 u v := by
    intro u v; constructor
    · intro hRA
      have h1 : ∀ x, ind A x ≤ 1 := fun x => by unfold ind; split_ifs <;> omega
      have hne_uv : u ≠ v := hRA.1
      have hsq_vu : HasSq (ind A) v u := hasSq_symm hRA.2
      have h_nbr : (u = a ∨ u = b → ∃ w, w ≠ u ∧ R0 u w) ∧
          (u ≠ a → u ≠ b → ∃ w1 w2, w1 ≠ w2 ∧ w1 ≠ u ∧ w2 ≠ u ∧ R0 u w1 ∧ R0 u w2) := by
        by_cases huB : u ∈ B
        · obtain ⟨k, rfl⟩ := (hp_cov u).mp huB
          refine ⟨fun hk => ?_, fun hka hkb => ?_⟩
          · by_cases hk0 : k.val = 0
            · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
              refine ⟨p ⟨1, by omega⟩, fun e => by have := congrArg Fin.val (hp.1 e); dsimp at this; omega,
                Or.inl ⟨0, by omega, Or.inl ⟨by rw [hk_eq], rfl⟩⟩⟩
            · have hkl : k.val = B.card - 1 := by
                rcases hk with h | h
                · exact absurd (h.trans (hp.2.2.1 (by omega)).symm) (fun e => hk0 (by have := congrArg Fin.val (hp.1 e); dsimp at this; omega))
                · have := congrArg Fin.val (hp.1 (h.trans (hp.2.2.2 (by omega)).symm)); dsimp at this; omega
              have hk_eq : k = ⟨B.card - 1, by omega⟩ := Fin.ext hkl
              refine ⟨p ⟨B.card - 2, by omega⟩, fun e => by have := congrArg Fin.val (hp.1 e); dsimp at this; omega,
                Or.inl ⟨B.card - 2, by omega, Or.inr ⟨rfl, congrArg p (Fin.ext (by dsimp; omega))⟩⟩⟩
          · have hk0 : k.val ≠ 0 := fun e => hka ((congrArg p (Fin.ext e)).trans (hp.2.2.1 (by omega)))
            have hkl : k.val ≠ B.card - 1 := fun e => hkb ((congrArg p (Fin.ext e)).trans (hp.2.2.2 (by omega)))
            refine ⟨p ⟨k.val - 1, by omega⟩, p ⟨k.val + 1, by omega⟩,
              fun e => by have := congrArg Fin.val (hp.1 e); dsimp at this; omega,
              fun e => by have := congrArg Fin.val (hp.1 e); dsimp at this; omega,
              fun e => by have := congrArg Fin.val (hp.1 e); dsimp at this; omega,
              Or.inl ⟨k.val - 1, by omega, Or.inr ⟨rfl, congrArg p (Fin.ext (by dsimp; omega))⟩⟩,
              Or.inl ⟨k.val, by omega, Or.inl ⟨rfl, rfl⟩⟩⟩
        · refine ⟨fun h => absurd h (by rintro (rfl | rfl) <;> exact huB ‹_›), fun _ _ => ?_⟩
          obtain ⟨C, hCP, huC⟩ := hP.2.2 u huB
          have hC3 := (hP.1 C hCP).1
          let r := ringOf C hCP
          have hro : RingOrder C r := (hr_ex C hCP).choose_spec.choose_spec.1
          obtain ⟨h, rfl⟩ := (hro.2.1 u).mp huC
          let prev : Fin C.card := ⟨(h.val + C.card - 1) % C.card, Nat.mod_lt _ (by omega)⟩
          have hcp : cycNext prev = h := Fin.ext (by
            change ((h.val + C.card - 1) % C.card + 1) % C.card = h.val
            by_cases h0 : h.val = 0
            · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : C.card - 1 < C.card), Nat.sub_add_cancel (by omega), Nat.mod_self]
            · rw [show h.val + C.card - 1 = (h.val - 1) + C.card by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : h.val - 1 < C.card), Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), Nat.mod_eq_of_lt h.isLt])
          refine ⟨r prev, r (cycNext h), fun e => cycNext_twice_ne hC3 prev (by rw [hcp]; exact (hro.1 e).symm),
            fun e => cycNext_ne hC3 prev (hro.1 ((congrArg r hcp).trans e.symm)),
            fun e => cycNext_ne hC3 h (hro.1 e),
            Or.inr ⟨C, hCP, prev, Or.inr ⟨rfl, congrArg r hcp⟩⟩,
            Or.inr ⟨C, hCP, h, Or.inl ⟨rfl, rfl⟩⟩⟩
      by_cases huab : u = a ∨ u = b
      · obtain ⟨w, hwu, hRw⟩ := h_nbr.1 huab
        obtain ⟨x, hx, hfx⟩ := hasSq_doubles hwu (hasSq_symm (hR0_sub_RA u w hRw).2)
        have hsub : ({x, flipBit w x} : Finset (W n)) ⊆ doubled (ind A) u := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz; exact hx; rw [Finset.mem_singleton.mp hz]; exact hfx
        have hcd : (doubled (ind A) u).card = 2 := by rw [doubled_card h1, hpairs u]; simp [demand, huab]
        have heq := (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (Ne.symm (flip_nontrivial w x)), hcd])).symm
        obtain ⟨y, hy, hfy⟩ := hasSq_doubles hne_uv.symm hsq_vu
        rw [heq] at hy hfy
        rcases Finset.mem_insert.mp hy with rfl | hy <;> rcases Finset.mem_insert.mp hfy with hf | hf
        · exact absurd hf (flip_nontrivial v y)
        · have hv := flip_inj_axis y (Finset.mem_singleton.mp hf); exact hv ▸ hRw
        · have hv := flip_inj_axis x (by
            have h1 : flipBit v (flipBit w x) = x := (Finset.mem_singleton.mp hy) ▸ hf
            have h2 := congrArg (flipBit v) h1
            simpa only [flip_self] using h2.symm)
          exact hv ▸ hRw
        · rw [Finset.mem_singleton.mp hy] at hf; exact absurd (Finset.mem_singleton.mp hf) (flip_nontrivial v _)
      · rw [not_or] at huab
        obtain ⟨w1, w2, hw12, hw1u, hw2u, hR1, hR2⟩ := h_nbr.2 huab.1 huab.2
        obtain ⟨x1, hx1, hfx1⟩ := hasSq_doubles hw1u (hasSq_symm (hR0_sub_RA u w1 hR1).2)
        obtain ⟨x2, hx2, hfx2⟩ := hasSq_doubles hw2u (hasSq_symm (hR0_sub_RA u w2 hR2).2)
        have hcd : (doubled (ind A) u).card = 3 := by rw [doubled_card h1, hpairs u]; simp [demand, huab.1, huab.2]
        obtain ⟨r, heq⟩ := three_path hcd hw12 hx1 hfx1 hx2 hfx2
        obtain ⟨y, hy, hfy⟩ := hasSq_doubles hne_uv.symm hsq_vu
        rw [heq] at hy hfy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy hfy
        rcases hy with hy0 | hy1 | hy2 <;> rcases hfy with hf | hf | hf
        · rw [hy0] at hf; exact absurd hf (flip_nontrivial v r)
        · rw [hy0] at hf; exact (flip_inj_axis r hf) ▸ hR1
        · rw [hy0] at hf; exact (flip_inj_axis r hf) ▸ hR2
        · rw [hy1] at hf; exact (flip_inj_axis r (by have := congrArg (flipBit v) hf; simpa only [flip_self] using this.symm)) ▸ hR1
        · rw [hy1] at hf; exact absurd hf (flip_nontrivial v _)
        · by_cases hvv1 : v = w1
          · exact hvv1 ▸ hR1
          · rw [hy1] at hf; exact absurd hf (flip_two_ne hvv1 r w2)
        · rw [hy2] at hf; exact (flip_inj_axis r (by have := congrArg (flipBit v) hf; simpa only [flip_self] using this.symm)) ▸ hR2
        · by_cases hvv2 : v = w2
          · exact hvv2 ▸ hR2
          · rw [hy2] at hf; exact absurd hf (flip_two_ne hvv2 r w1)
        · rw [hy2] at hf; exact absurd hf (flip_nontrivial v _)
    · exact hR0_sub_RA u v
  have hreach_R0 : ∀ u v, R0 u v → (u ∈ B ↔ v ∈ B) ∧ ∀ C ∈ P, (u ∈ C ↔ v ∈ C) := by
    intro u v huv
    rcases huv with ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨C, hCP, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine ⟨iff_of_true (hp.2.1 _) (hp.2.1 _), fun C hCP => ?_⟩
      exact iff_of_false (fun hm => Finset.disjoint_left.mp (hP.1 C hCP).2 hm (hp.2.1 _))
        (fun hm => Finset.disjoint_left.mp (hP.1 C hCP).2 hm (hp.2.1 _))
    · refine ⟨iff_of_true (hp.2.1 _) (hp.2.1 _), fun C hCP => ?_⟩
      exact iff_of_false (fun hm => Finset.disjoint_left.mp (hP.1 C hCP).2 hm (hp.2.1 _))
        (fun hm => Finset.disjoint_left.mp (hP.1 C hCP).2 hm (hp.2.1 _))
    · have hro := (hr_ex C hCP).choose_spec.choose_spec.1
      have h1 : ringOf C hCP h ∈ C := (hro.2.1 _).mpr ⟨_, rfl⟩
      have h2 : ringOf C hCP (cycNext h) ∈ C := (hro.2.1 _).mpr ⟨_, rfl⟩
      refine ⟨iff_of_false (fun hm => Finset.disjoint_left.mp (hP.1 C hCP).2 h1 hm)
        (fun hm => Finset.disjoint_left.mp (hP.1 C hCP).2 h2 hm), fun D hDP => ?_⟩
      by_cases hDC : D = C
      · subst hDC; exact iff_of_true h1 h2
      · exact iff_of_false (fun hm => Finset.disjoint_left.mp (hP.2.1 D hDP C hCP hDC) hm h1)
          (fun hm => Finset.disjoint_left.mp (hP.2.1 D hDP C hCP hDC) hm h2)
    · have hro := (hr_ex C hCP).choose_spec.choose_spec.1
      have h1 : ringOf C hCP h ∈ C := (hro.2.1 _).mpr ⟨_, rfl⟩
      have h2 : ringOf C hCP (cycNext h) ∈ C := (hro.2.1 _).mpr ⟨_, rfl⟩
      refine ⟨iff_of_false (fun hm => Finset.disjoint_left.mp (hP.1 C hCP).2 h2 hm)
        (fun hm => Finset.disjoint_left.mp (hP.1 C hCP).2 h1 hm), fun D hDP => ?_⟩
      by_cases hDC : D = C
      · subst hDC; exact iff_of_true h2 h1
      · exact iff_of_false (fun hm => Finset.disjoint_left.mp (hP.2.1 D hDP C hCP hDC) hm h2)
          (fun hm => Finset.disjoint_left.mp (hP.2.1 D hDP C hCP hDC) hm h1)
  have hmono : ∀ {r s : Fin n → Fin n → Prop} {x y}, (∀ u v, r u v → s u v) →
      Relation.ReflTransGen r x y → Relation.ReflTransGen s x y := by
    intro r s x y hrs h; induction h with | refl => exact .refl | tail _ e ih => exact .tail ih (hrs _ _ e)
  have hB_eq : B = Finset.univ.filter (Relation.ReflTransGen RA a) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hu; obtain ⟨k, rfl⟩ := (hp_cov u).mp hu
      have aux : ∀ m (hm : m < B.card), Relation.ReflTransGen R0 a (p ⟨m, hm⟩) := by
        intro m; induction m with
        | zero => intro hm; rw [hp.2.2.1 hm]
        | succ m ih =>
          intro hm
          exact Relation.ReflTransGen.tail (ih (by omega)) (Or.inl ⟨m, hm, Or.inl ⟨rfl, rfl⟩⟩)
      exact hmono (fun _ _ h => (hRA_eq_R0 _ _).mpr h) (aux k.val k.isLt)
    · intro h
      have h1 := hmono (fun _ _ hxy => (hreach_R0 _ _ ((hRA_eq_R0 _ _).mp hxy)).1) h
      have aux : ∀ x y, Relation.ReflTransGen (fun x y => x ∈ B ↔ y ∈ B) x y → (x ∈ B ↔ y ∈ B) := by
        intro x y hr; induction hr with | refl => rfl | tail _ e ih => exact ih.trans e
      exact (aux a u h1).mp ha
  have hC_eq : ∀ C ∈ P, ∀ v ∈ C, C = Finset.univ.filter (Relation.ReflTransGen RA v) := by
    intro C hCP v hv; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hro := (hr_ex C hCP).choose_spec.choose_spec.1
    have hC3 := (hP.1 C hCP).1
    constructor
    · intro hu
      obtain ⟨iv, rfl⟩ := (hro.2.1 v).mp hv
      obtain ⟨iu, rfl⟩ := (hro.2.1 u).mp hu
      have h0_reach : ∀ k (hk : k < C.card), Relation.ReflTransGen R0 (ringOf C hCP ⟨0, by omega⟩) (ringOf C hCP ⟨k, hk⟩) := by
        intro k; induction k with
        | zero => intro _; exact Relation.ReflTransGen.refl
        | succ k ih =>
          intro hk
          have hcyc : cycNext ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := Fin.ext (by change (k + 1) % C.card = k + 1; exact Nat.mod_eq_of_lt hk)
          exact Relation.ReflTransGen.tail (ih (by omega)) (Or.inr ⟨C, hCP, ⟨k, by omega⟩, Or.inl ⟨rfl, congrArg (ringOf C hCP) hcyc⟩⟩)
      have hsym_R0 : ∀ ⦃x y⦄, R0 x y → R0 y x := by
        rintro x y (⟨k, hk, h | h⟩ | ⟨D, hDP, idx, h | h⟩)
        · exact Or.inl ⟨k, hk, Or.inr h⟩
        · exact Or.inl ⟨k, hk, Or.inl h⟩
        · exact Or.inr ⟨D, hDP, idx, Or.inr h⟩
        · exact Or.inr ⟨D, hDP, idx, Or.inl h⟩
      exact hmono (fun _ _ h => (hRA_eq_R0 _ _).mpr h)
        ((reach_symm hsym_R0 (h0_reach iv.val iv.isLt)).trans (h0_reach iu.val iu.isLt))
    · intro h
      have h1 := hmono (fun _ _ hxy => (hreach_R0 _ _ ((hRA_eq_R0 _ _).mp hxy)).2 C hCP) h
      have aux : ∀ x y, Relation.ReflTransGen (fun x y => x ∈ C ↔ y ∈ C) x y → (x ∈ C ↔ y ∈ C) := by
        intro x y hr; induction hr with | refl => rfl | tail _ e ih => exact ih.trans e
      exact (aux v u h1).mp hv
  refine ⟨hB_eq, ?_⟩
  ext C; simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · intro hCP
    obtain ⟨v, hvC⟩ := Finset.card_pos.mp (show 0 < C.card by have := (hP.1 C hCP).1; omega)
    refine ⟨v, fun hvB => Finset.disjoint_left.mp (hP.1 C hCP).2 hvC (hB_eq ▸ hvB), (hC_eq C hCP v hvC).symm⟩
  · rintro ⟨v, hvB, rfl⟩
    have hvB' : v ∉ B := fun h => hvB (hB_eq ▸ h)
    obtain ⟨C, hCP, hvC⟩ := hP.2.2 v hvB'
    rwa [← hC_eq C hCP v hvC]

lemma realizes_unique_params {a b : Fin n} (hab : a ≠ b)
    {B1 B2 : W n} (hB1 : B1 ∈ pathsSet a b) (hB2 : B2 ∈ pathsSet a b)
    {P1 P2 : Finset (W n)} (hP1 : P1 ∈ partsSet B1) (hP2 : P2 ∈ partsSet B2)
    {Q01 Q02 : Finset (W n)} (hQ01 : Q01 ∈ pathPieces a b B1) (hQ02 : Q02 ∈ pathPieces a b B2)
    {QC1 QC2 : W n → Finset (W n)} (hQC1 : QC1 ∈ CycleChoice P1) (hQC2 : QC2 ∈ CycleChoice P2)
    {A : Finset (W n)} (hR1 : Realizes a b B1 P1 Q01 QC1 A) (hR2 : Realizes a b B2 P2 Q02 QC2 A) :
    B1 = B2 ∧ P1 = P2 ∧ Q01 = Q02 ∧ QC1 = QC2 := by
  have ha1 := (Finset.mem_filter.mp hB1).2.1; have hb1 := (Finset.mem_filter.mp hB1).2.2
  have ha2 := (Finset.mem_filter.mp hB2).2.1; have hb2 := (Finset.mem_filter.mp hB2).2.2
  have hp1 := (Finset.mem_filter.mp hP1).2; have hp2 := (Finset.mem_filter.mp hP2).2
  have hq1 := (Finset.mem_filter.mp hQC1).2; have hq2 := (Finset.mem_filter.mp hQC2).2
  have hBP1 := realizes_canonical_BP hab ha1 hb1 hp1 hQ01 hq1.2 hR1
  have hBP2 := realizes_canonical_BP hab ha2 hb2 hp2 hQ02 hq2.2 hR2
  have hBeq : B1 = B2 := hBP1.1.trans hBP2.1.symm
  have hPeq : P1 = P2 := by rw [hBP1.2, hBP2.2, hBeq]
  subst hBeq; subst hPeq
  have hi1 := realizes_image_inter hab ha1 hb1 hp1 hQ01 hq1.2 hR1
  have hi2 := realizes_image_inter hab ha1 hb1 hp1 hQ02 hq2.2 hR2
  refine ⟨rfl, rfl, hi1.1.symm.trans hi2.1, funext fun C => ?_⟩
  by_cases hC : C ∈ P1
  · exact (hi1.2 C hC).symm.trans (hi2.2 C hC)
  · exact (hq1.1 C hC).trans (hq2.1 C hC).symm

lemma count_equation_aux {a b : Fin n} (hab : a ≠ b) :
    (2 * n) * (Finset.univ.filter (optimumPred a b)).card =
      (pathsSet a b).sum (fun B =>
        Nat.factorial (B.card - 2) * 4 ^ (B.card - 2) * (2 * B.card) *
        (partsSet B).sum (fun P => (2 * n) ^ P.card * P.prod (fun C =>
          2 ^ C.card * (Nat.factorial (C.card - 1) / 2) * (2 * C.card + 1)))) := by
  let S (B : W n) (P : Finset (W n)) (Q0 : Finset (W n)) (QC : W n → Finset (W n)) :=
    Finset.univ.filter (Realizes a b B P Q0 QC)
  have hopt_eq : Finset.univ.filter (optimumPred a b) =
      (pathsSet a b).biUnion (fun B => (partsSet B).biUnion (fun P =>
        (pathPieces a b B).biUnion (fun Q0 => (CycleChoice P).biUnion (fun QC => S B P Q0 QC)))) := by
    ext A; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, optimumPred_iff hab]
    constructor
    · rintro ⟨hAc, hg⟩
      obtain ⟨B, hB, P, hP, Q0, hQ0, QC, hQC, hR⟩ := optimum_exists_realizes hab hAc hg
      exact ⟨B, hB, P, hP, Q0, hQ0, QC, hQC, hR⟩
    · rintro ⟨B, _, P, _, Q0, _, QC, _, hR⟩; exact ⟨hR.1, hR.2.1⟩
  rw [hopt_eq]
  have hd4 : ∀ B ∈ pathsSet a b, ∀ P ∈ partsSet B, ∀ Q0 ∈ pathPieces a b B,
      ((CycleChoice P).biUnion (S B P Q0)).card =
        (CycleChoice P).sum (fun QC => (S B P Q0 QC).card) := by
    intro B hB P hP Q0 hQ0
    refine Finset.card_biUnion fun QC1 h1 QC2 h2 hne => Finset.disjoint_left.mpr fun A hA1 hA2 => hne ?_
    exact (realizes_unique_params hab hB hB hP hP hQ0 hQ0 h1 h2
      (Finset.mem_filter.mp hA1).2 (Finset.mem_filter.mp hA2).2).2.2.2
  have hd3 : ∀ B ∈ pathsSet a b, ∀ P ∈ partsSet B,
      ((pathPieces a b B).biUnion (fun Q0 => (CycleChoice P).biUnion (S B P Q0))).card =
        (pathPieces a b B).sum (fun Q0 => (CycleChoice P).sum (fun QC => (S B P Q0 QC).card)) := by
    intro B hB P hP
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun Q0 hQ0 => hd4 B hB P hP Q0 hQ0
    · intro Q01 h1 Q02 h2 hne; refine Finset.disjoint_left.mpr fun A hA1 hA2 => hne ?_
      obtain ⟨QC1, hQC1, hA1'⟩ := Finset.mem_biUnion.mp hA1
      obtain ⟨QC2, hQC2, hA2'⟩ := Finset.mem_biUnion.mp hA2
      exact (realizes_unique_params hab hB hB hP hP h1 h2 hQC1 hQC2
        (Finset.mem_filter.mp hA1').2 (Finset.mem_filter.mp hA2').2).2.2.1
  have hd2 : ∀ B ∈ pathsSet a b,
      ((partsSet B).biUnion (fun P => (pathPieces a b B).biUnion (fun Q0 =>
        (CycleChoice P).biUnion (S B P Q0)))).card =
        (partsSet B).sum (fun P => (pathPieces a b B).sum (fun Q0 =>
          (CycleChoice P).sum (fun QC => (S B P Q0 QC).card))) := by
    intro B hB
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun P hP => hd3 B hB P hP
    · intro P1 h1 P2 h2 hne; refine Finset.disjoint_left.mpr fun A hA1 hA2 => hne ?_
      obtain ⟨Q01, hQ01, hA1'⟩ := Finset.mem_biUnion.mp hA1
      obtain ⟨QC1, hQC1, hA1''⟩ := Finset.mem_biUnion.mp hA1'
      obtain ⟨Q02, hQ02, hA2'⟩ := Finset.mem_biUnion.mp hA2
      obtain ⟨QC2, hQC2, hA2''⟩ := Finset.mem_biUnion.mp hA2'
      exact (realizes_unique_params hab hB hB h1 h2 hQ01 hQ02 hQC1 hQC2
        (Finset.mem_filter.mp hA1'').2 (Finset.mem_filter.mp hA2'').2).2.1
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl hd2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    have ha := (Finset.mem_filter.mp hB).2.1; have hb := (Finset.mem_filter.mp hB).2.2
    have hP_sum : ∀ P ∈ partsSet B,
        (pathPieces a b B).sum (fun Q0 => (CycleChoice P).sum (fun QC => (2 * n) * (S B P Q0 QC).card)) =
          Nat.factorial (B.card - 2) * 4 ^ (B.card - 2) * (2 * B.card) *
            ((2 * n) ^ P.card * P.prod (fun C =>
              2 ^ C.card * (Nat.factorial (C.card - 1) / 2) * (2 * C.card + 1))) := by
      intro P hP
      have hP' := (Finset.mem_filter.mp hP).2
      have hQ0_term : ∀ Q0 ∈ pathPieces a b B,
          (CycleChoice P).sum (fun QC => (2 * n) * (S B P Q0 QC).card) =
            (2 * B.card) * (2 * n) ^ P.card * P.prod (fun C =>
              2 ^ C.card * (Nat.factorial (C.card - 1) / 2) * (2 * C.card + 1)) := by
        intro Q0 hQ0
        have hconst : ∀ QC ∈ CycleChoice P, (2 * n) * (S B P Q0 QC).card =
            (2 * B.card) * (2 * n) ^ P.card * P.prod (fun C => 2 * C.card + 1) := fun QC hQC =>
          realizes_card hab ha hb hP' hQ0 (Finset.mem_filter.mp hQC).2.2
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        have hCC : (CycleChoice P).card = P.prod (fun C => 2 ^ C.card * (Nat.factorial (C.card - 1) / 2)) := by
          rw [CycleChoice, card_fun_filter_pi (∅ : Finset (W n)) P cyclePieces]
          exact Finset.prod_congr rfl fun C hCP => cyclePieces_card C (hP'.1 C hCP).1
        rw [hCC]
        calc (P.prod (fun C => 2 ^ C.card * (Nat.factorial (C.card - 1) / 2))) *
              ((2 * B.card) * (2 * n) ^ P.card * P.prod (fun C => 2 * C.card + 1))
            = (2 * B.card) * (2 * n) ^ P.card *
                (P.prod (fun C => 2 ^ C.card * (Nat.factorial (C.card - 1) / 2)) *
                  P.prod (fun C => 2 * C.card + 1)) := by ring
          _ = (2 * B.card) * (2 * n) ^ P.card *
                P.prod (fun C => 2 ^ C.card * (Nat.factorial (C.card - 1) / 2) * (2 * C.card + 1)) := by
              rw [← Finset.prod_mul_distrib]
      rw [Finset.sum_congr rfl hQ0_term, Finset.sum_const, pathPieces_card hab B ha hb, smul_eq_mul]
      ring
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl hP_sum, ← Finset.mul_sum]
  · intro B1 h1 B2 h2 hne; refine Finset.disjoint_left.mpr fun A hA1 hA2 => hne ?_
    obtain ⟨P1, hP1, hA1'⟩ := Finset.mem_biUnion.mp hA1
    obtain ⟨Q01, hQ01, hA1''⟩ := Finset.mem_biUnion.mp hA1'
    obtain ⟨QC1, hQC1, hA1'''⟩ := Finset.mem_biUnion.mp hA1''
    obtain ⟨P2, hP2, hA2'⟩ := Finset.mem_biUnion.mp hA2
    obtain ⟨Q02, hQ02, hA2''⟩ := Finset.mem_biUnion.mp hA2'
    obtain ⟨QC2, hQC2, hA2'''⟩ := Finset.mem_biUnion.mp hA2''
    exact (realizes_unique_params hab h1 h2 hP1 hP2 hQ01 hQ02 hQC1 hQC2
      (Finset.mem_filter.mp hA1''').2 (Finset.mem_filter.mp hA2''').2).1

end OptimumAndCountSection

end PEqualNP.Outside.L_meta_57953_aux

open PEqualNP.Outside.L_meta_57953_aux in
theorem PEqualNP.Outside.L_meta_57953 : ∀ (n : Nat) (a b : Fin n), a ≠ b →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let keeps := fun (m : Nat) (row : Fin m → W) =>
    ∀ (lost : Finset (Fin m)) (S : W),
      (lost.card ≤ 1 ∨ (lost.card ≤ 2 ∧ a ∈ S ∧ b ∈ S)) → ∀ p : Nat,
      let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
      let neg := fun (i : Fin n) (x : W) => !(bit i x)
      let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < L.length+C.size,
          ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
        S = Finset.univ
  let optimum := fun A : Finset W => ∃ (m : Nat) (row : Fin m → W),
    Finset.univ.image row = A ∧ keeps m row ∧
    ∀ (k : Nat) (other : Fin k → W), keeps k other → m ≤ k
  let paths := Finset.univ.filter (fun B : W => a ∈ B ∧ b ∈ B)
  let parts := fun B : W => Finset.univ.filter (fun P : Finset W =>
    (∀ C ∈ P, 3 ≤ C.card ∧ Disjoint C B) ∧
    (∀ C ∈ P, ∀ T ∈ P, C ≠ T → Disjoint C T) ∧
    ∀ i : Fin n, i ∉ B → ∃ C ∈ P, i ∈ C)
  let N := 2*n
  N * (Finset.univ.filter optimum).card =
    paths.sum (fun B =>
      Nat.factorial (B.card-2) * 4^(B.card-2) * (2*B.card) *
      (parts B).sum (fun P => N^P.card * P.prod (fun C =>
        2^C.card * (Nat.factorial (C.card-1)/2) * (2*C.card+1)))) := by
  classical
  intro n a b hab W' keeps' optimum' paths' parts' N'
  have hbit : (fun (i : Fin n) (x : W n) => @decide (i ∈ x) (Classical.propDecidable _)) =
      PEqualNP.GraphSeedSamples.bit := by
    funext i x; congr 1
  have hneg : (fun (i : Fin n) (x : W n) => !(@decide (i ∈ x) (Classical.propDecidable _))) =
      PEqualNP.GraphSeedSamples.inv := by
    funext i x; dsimp [PEqualNP.GraphSeedSamples.inv]; congr 2
  have hL : ∀ S : W n,
      letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
      let bit := fun (i : Fin n) (x : W n) => decide (i ∈ x)
      let neg := fun (i : Fin n) (x : W n) => !(bit i x)
      let raw : Finset (W n → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
      (raw ∪ S.image neg).toList = Lbank S := by
    intro S; dsimp [Lbank, PEqualNP.GraphSeedSamples.bank]; congr 1; ext f
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.image_empty, Finset.notMem_empty, or_false, Finset.mem_univ, true_and, hbit, hneg]
  have hk_eq : ∀ (m : Nat) (row : Fin m → W n), keeps' m row ↔ keepsPred a b m row := by
    intro m row
    dsimp [keeps', keepsPred]
    refine forall_congr' fun lost => forall_congr' fun S => forall_congr' fun _ => forall_congr' fun p => ?_
    rw [hL S]; dsimp [Has]
    have hex : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (Lbank S).length C ∧
        C.output < (Lbank S).length + C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < (Lbank S).length + C.size,
          ∀ k : Fin m, k ∉ lost → (C.wires ((Lbank S).map (fun g => g (row k)))).getD j false =
            !(@decide (i ∈ row k) (Classical.propDecidable _))) ↔
        (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (Lbank S).length C ∧
          C.output < (Lbank S).length + C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < (Lbank S).length + C.size,
            ∀ x ∈ kept row lost, (C.wires ((Lbank S).map (fun g => g x))).getD j false = PEqualNP.GraphSeedSamples.inv i x) := by
      have hneg_app : ∀ i x, (!(@decide (i ∈ x) (Classical.propDecidable _))) = PEqualNP.GraphSeedSamples.inv i x :=
        fun i x => congrFun (congrFun hneg i) x
      simp only [hneg_app, kept, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨C, h1, h2, h3, h4, h5⟩; refine ⟨C, h1, h2, h3, h4, fun i => ?_⟩
        obtain ⟨j, hj, h6⟩ := h5 i; exact ⟨j, hj, by rintro _ ⟨k, hk, rfl⟩; exact h6 k hk⟩
      · rintro ⟨C, h1, h2, h3, h4, h5⟩; refine ⟨C, h1, h2, h3, h4, fun i => ?_⟩
        obtain ⟨j, hj, h6⟩ := h5 i; exact ⟨j, hj, fun k hk => h6 _ ⟨k, hk, rfl⟩⟩
    rw [hex]
  have hopt_eq : ∀ A : Finset (W n), optimum' A ↔ optimumPred a b A := by
    intro A; dsimp [optimum', optimumPred]
    constructor
    · rintro ⟨m, row, himg, hk, hmin⟩
      have himg' : ∀ x, (∃ a, row a = x) ↔ x ∈ A := fun x => by
        have h := congrArg (x ∈ ·) himg
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at h; exact h.to_iff
      refine ⟨m, row, ?_, (hk_eq m row).mp hk, fun k other ho => hmin k other ((hk_eq k other).mpr ho)⟩
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact himg' x
    · rintro ⟨m, row, himg, hk, hmin⟩
      have himg' : ∀ x, (∃ a, row a = x) ↔ x ∈ A := fun x => by
        have h := congrArg (x ∈ ·) himg
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at h; exact h.to_iff
      refine ⟨m, row, ?_, (hk_eq m row).mpr hk, fun k other ho => hmin k other ((hk_eq k other).mp ho)⟩
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact himg' x
  have hopt_f : @Finset.filter (Finset (W n)) optimum' (fun x => Classical.propDecidable (optimum' x)) Finset.univ =
      Finset.univ.filter (optimumPred a b) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hopt_eq A]
  have hpaths_f : paths' = pathsSet a b := by
    ext B; dsimp [paths', pathsSet]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hparts_f : ∀ B : W n, parts' B = partsSet B := by
    intro B; ext P; simp only [parts', partsSet, partsCond, Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl
  have h_res := count_equation_aux hab
  dsimp [N']
  rw [hopt_f, hpaths_f]
  simp_rw [hparts_f]
  exact h_res
