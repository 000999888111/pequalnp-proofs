import Mathlib
import PEqualNP.Defs

open scoped BigOperators

namespace PEqualNP.Outside.L_pcx_665_aux

open Finset

open Finset

abbrev Words (m : ℕ) := Fin m → Bool

def errors {m : ℕ} (center x : Words m) : Finset (Fin m) :=
  Finset.univ.filter (fun i => x i ≠ center i)

lemma wordsCard (m : ℕ) : (Finset.univ : Finset (Words m)).card = 2^m := by
  simp

lemma cardAsSum {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = ∑ a : α, if p a then (1 : ℕ) else 0 := by
  exact (Finset.sum_boole (R := ℕ) p Finset.univ).symm

lemma errorsInjective {m : ℕ} (center : Words m) : Function.Injective (errors center) := by
  intro x y h
  funext i
  have hs : x i ≠ center i ↔ y i ≠ center i := by
    simpa [errors] using Iff.of_eq (congrArg (fun s : Finset (Fin m) => i ∈ s) h)
  cases hx : x i <;> cases hy : y i <;> cases hv : center i <;> simp_all

noncomputable def sphereCap (m j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (j+1), m.choose i

lemma ballSize {m : ℕ} (center : Words m) (j : ℕ) :
    (Finset.univ.filter (fun x : Words m => (errors center x).card ≤ j)).card ≤ sphereCap m j := by
  classical
  let subsets := (Finset.range (j+1)).biUnion (fun i => (Finset.univ : Finset (Fin m)).powersetCard i)
  calc
    _ ≤ subsets.card := by
      refine Finset.card_le_card_of_injOn (errors center) ?_ (errorsInjective center).injOn
      intro x hx
      have count : (errors center x).card ≤ j := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      exact Finset.mem_biUnion.mpr ⟨(errors center x).card, Finset.mem_range.mpr (Nat.lt_succ_of_le count),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
    _ ≤ ∑ i ∈ Finset.range (j+1), ((Finset.univ : Finset (Fin m)).powersetCard i).card :=
      Finset.card_biUnion_le
    _ = sphereCap m j := by simp [sphereCap]

noncomputable def tailBound (m B : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, (2^m - B * sphereCap m j)

lemma countTails {m : ℕ} (R : Finset (Fin m)) :
    (∑ j ∈ Finset.range m, if j < R.card then (1 : ℕ) else 0) = R.card := by
  have h : R.card ≤ m := by simpa using Finset.card_le_univ R
  rw [Finset.sum_boole]
  have e : (Finset.range m).filter (fun j => j < R.card) = Finset.range R.card := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp [e]

lemma deterministicTails {m B : ℕ} (send : Words m → Fin B) (decode : Fin B → Words m) :
    tailBound m B ≤ ∑ x : Words m, (errors (decode (send x)) x).card := by
  classical
  let dist := fun x : Words m => (errors (decode (send x)) x).card
  have near (j : ℕ) : (Finset.univ.filter (fun x => dist x ≤ j)).card ≤ B * sphereCap m j := by
    let ball := fun b : Fin B => Finset.univ.filter (fun x : Words m => (errors (decode b) x).card ≤ j)
    calc
      _ ≤ (Finset.univ.biUnion ball).card := Finset.card_le_card (fun x hx =>
        Finset.mem_biUnion.mpr ⟨send x, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hx).2⟩⟩)
      _ ≤ ∑ b : Fin B, (ball b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b : Fin B, sphereCap m j := Finset.sum_le_sum (fun b _ => ballSize (decode b) j)
      _ = B * sphereCap m j := by simp
  have far (j : ℕ) : 2^m - B * sphereCap m j ≤ (Finset.univ.filter (fun x => j < dist x)).card := by
    have cover := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Words m)))
      (fun x => dist x ≤ j)
    simp only [not_le, wordsCard] at cover
    have small := near j
    omega
  calc
    tailBound m B ≤ ∑ j ∈ Finset.range m, (Finset.univ.filter (fun x => j < dist x)).card :=
      Finset.sum_le_sum (fun j _ => far j)
    _ = ∑ x : Words m, dist x := by
      simp_rw [cardAsSum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun x _ => countTails (errors (decode (send x)) x))

lemma randomizedTails {m H B : ℕ} (hH : 0 < H)
    (send : Words m → Fin H → Fin B) (read : Fin m → Fin H → Fin B → Bool)
    (good : ∀ x i, 3*H ≤ 4 * (Finset.univ.filter fun u => read i u (send x u) = x i).card) :
    4 * tailBound m B ≤ m * 2^m := by
  classical
  let err := fun (x : Words m) (i : Fin m) (u : Fin H) => x i ≠ read i u (send x u)
  have one x i : 4 * (Finset.univ.filter (err x i)).card ≤ H := by
    have all := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin H)))
      (fun u => read i u (send x u) = x i)
    have ok := good x i
    have e : (Finset.univ.filter fun u => ¬read i u (send x u) = x i) = Finset.univ.filter (err x i) := by
      ext u
      simp [err, eq_comm]
    rw [e] at all
    simp only [Finset.card_univ, Fintype.card_fin] at all
    omega
  apply Nat.le_of_mul_le_mul_left (c := H) _ hH
  calc
    H * (4 * tailBound m B) = ∑ _u : Fin H, 4 * tailBound m B := by simp
    _ ≤ ∑ u : Fin H, 4 * (∑ x : Words m, (errors (fun i => read i u (send x u)) x).card) :=
      Finset.sum_le_sum (fun u _ => Nat.mul_le_mul_left 4 (deterministicTails (send · u) (fun b i => read i u b)))
    _ = ∑ x : Words m, ∑ i : Fin m, 4 * (Finset.univ.filter (err x i)).card := by
      simp only [errors, err, cardAsSum, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ ≤ ∑ _x : Words m, ∑ _i : Fin m, H :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => one x i
    _ = H * (m * 2^m) := by simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

lemma trianglePrice (s : ℕ) (hs : 0 < s) : s*(s+1)/2 = s+s.choose 2 := by
  have split : s*(s+1) = s*(s-1)+s*2 := by
    calc
      s*(s+1) = s*((s-1)+2) := by congr 1; omega
      _ = _ := Nat.mul_add ..
  rw [Nat.choose_two_right, split]
  omega

lemma budgetPadding {s b g slots : ℕ} (hs : 0 < s)
    (hlo : s*(s-1)/2 < b) (hhi : b ≤ s*(s+1)/2) (hg : g ≤ slots)
    (hcap : 8*slots ≤ s) :
    ∃ k e : ℕ, 7*s ≤ 8*k ∧ k ≤ s+1 ∧ e ≤ s ∧
      1+(k+slots)+(k+slots).choose 2 = b+g+e := by
  have hlo' : s.choose 2 < b := by simpa only [Nat.choose_two_right] using hlo
  have hhi' : b ≤ s+s.choose 2 := (trianglePrice s hs) ▸ hhi
  have passthrough : ∀ q, s ≤ q → q ≤ s+1 → b+g ≤ 1+q+q.choose 2 → 1+q+q.choose 2 ≤ b+g+s →
      ∃ k e : ℕ, 7*s ≤ 8*k ∧ k ≤ s+1 ∧ e ≤ s ∧
        1+(k+slots)+(k+slots).choose 2 = b+g+e := by
    intro q hq hq' low high
    have hks : q - slots + slots = q := by omega
    refine ⟨q-slots,1+q+q.choose 2-(b+g),by omega,by omega,by omega,?_⟩
    rw [hks]
    omega
  by_cases First : b+g ≤ 1+s+s.choose 2
  · exact passthrough s le_rfl (by omega) First (by omega)
  have next : (s+1).choose 2 = s+s.choose 2 := by rw [Nat.choose_succ_succ, Nat.choose_one_right]
  apply passthrough (s+1) (by omega) le_rfl
  · rw [next]
    omega
  · rw [next]
    omega

lemma countFromQueries {V : Type*} [instV : DecidableEq V] {m b g H B : ℕ}
    (S : Finset V) (price : Finset V → ℕ) (hg : 0 < g) (hH : 0 < H)
    (send : Finset V → Fin H → Fin B) (readout : Finset V → Fin H → Fin B → Prop)
    (enc : Words m → Finset V) (query : Fin m → Finset V)
    (encLeft : ∀ x, enc x ⊆ S) (queryRight : ∀ i, Disjoint S (query i))
    (cost : ∀ x i, price (enc x ∪ query i) = if x i then b else b+g)
    (good : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
      ∀ X Y : Finset V, X ⊆ S → Disjoint S Y →
      let p := price (X ∪ Y)
      (p ≤ b ∨ b+g ≤ p) → 3*H ≤ 4*((Finset.univ : Finset (Fin H)).filter
        (fun u => readout Y u (send X u) ↔ p ≤ b)).card) :
    4 * tailBound m B ≤ m * 2^m := by
  classical
  refine randomizedTails hH (fun x => send (enc x))
    (fun i u state => decide (readout (query i) u state)) ?_
  intro x i
  have promise : price (enc x ∪ query i) ≤ b ∨ b+g ≤ price (enc x ∪ query i) := by
    rw [cost]
    cases x i <;> simp
  have holds : price (enc x ∪ query i) ≤ b ↔ x i = true := by
    rw [cost]
    cases x i <;> simp <;> omega
  have decideEq : (fun a b : V => Classical.propDecidable (a = b)) = instV := by
    funext a b
    exact Subsingleton.elim _ _
  dsimp only at good
  rw [decideEq] at good
  have h := good (enc x) (query i) (encLeft x) (queryRight i) promise
  let cutoff := price (enc x ∪ query i)
  suffices sets : (Finset.univ.filter fun u : Fin H =>
        decide (readout (query i) u (send (enc x) u)) = x i) =
      (letI : ∀ p : Prop, Decidable p := Classical.propDecidable;
        Finset.univ.filter (fun u : Fin H => readout (query i) u (send (enc x) u) ↔ cutoff ≤ b)) by
    rw [sets]
    exact h
  refine @Finset.filter_congr (Fin H) _
    (fun u => readout (query i) u (send (enc x) u) ↔ cutoff ≤ b)
    _ (fun _ => Classical.propDecidable _) Finset.univ ?_
  intro u _
  have eq : (decide (readout (query i) u (send (enc x) u)) = x i) ↔
      (readout (query i) u (send (enc x) u) ↔ x i = true) := by
    cases e : x i <;> simp
  rw [eq]
  simp only [cutoff, holds]

abbrev GridV (n : ℕ) := Fin n × Fin n

def pcxGrid {n : ℕ} (x y : GridV n) : Prop :=
  Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1

lemma pcxGridSymm {n : ℕ} {x y : GridV n} (h : pcxGrid x y) : pcxGrid y x := by
  unfold pcxGrid at *
  rwa [Nat.dist_comm y.1.val x.1.val, Nat.dist_comm y.2.val x.2.val]

lemma pcxLineCross {n : ℕ} (P : Fin n → Prop)
    (hyes : ∃ i, P i) (hno : ∃ i, ¬P i) :
    ∃ i j, P i ∧ ¬P j ∧ Nat.dist i.val j.val = 1 := by
  obtain ⟨i, hi⟩ := hyes
  obtain ⟨j, hj⟩ := hno
  have hsize : 0 < n := Nat.zero_lt_of_lt i.isLt
  by_contra! bad
  have adjacent : ∀ (u v : Fin n), v.val = u.val + 1 → (P u ↔ P v) := by
    intro u v huv
    have hd : Nat.dist u.val v.val = 1 := by
      rw [Nat.dist_eq_sub_of_le (by omega)]
      omega
    constructor
    · intro hu
      by_contra hv
      exact bad u v hu hv hd
    · intro hv
      by_contra hu
      exact bad v u hv hu ((Nat.dist_comm _ _).trans hd)
  have same : ∀ k : ℕ, ∀ hk : k < n, P ⟨k, hk⟩ ↔ P ⟨0, hsize⟩ := by
    intro k
    induction k with
    | zero => intro h; rfl
    | succ k ih =>
        intro hk
        exact (adjacent ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ rfl).symm.trans
          (ih (Nat.lt_of_succ_lt hk))
  exact hj ((same j.val j.isLt).2 ((same i.val i.isLt).1 hi))

lemma pcxSeparated {n M : ℕ} (U : Finset (Fin n)) (large : 2 * M ≤ U.card) :
    ∃ I : Fin M ↪ Fin n,
      (∀ i, I i ∈ U) ∧ (∀ i j, i ≠ j → 1 < Nat.dist (I i).val (I j).val) := by
  classical
  let E := U.filter (fun x => x.val % 2 = 0)
  let O := U.filter (fun x => ¬x.val % 2 = 0)
  have hsplit : E.card + O.card = U.card := Finset.card_filter_add_card_filter_not _
  have hparity : ∃ p : ℕ, M ≤ (U.filter (fun x => x.val % 2 = p)).card := by
    by_cases hE : M ≤ E.card
    · exact ⟨0,hE⟩
    · refine ⟨1, ?_⟩
      have hO : M ≤ O.card := by omega
      have eq : O = U.filter (fun x => x.val % 2 = 1) := by
        ext x
        simp only [O, Finset.mem_filter]
        have hmod := Nat.mod_lt x.val (by decide : 0 < 2)
        rw [show (¬ x.val % 2 = 0) ↔ x.val % 2 = 1 by omega]
      rwa [← eq]
  obtain ⟨p,hp⟩ := hparity
  obtain ⟨I,hI⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin M)
    (s := U.filter (fun x => x.val % 2 = p)) (by simpa using hp)
  have used (i : Fin M) : I i ∈ U.filter (fun x => x.val % 2 = p) :=
    hI (Set.mem_range_self i)
  refine ⟨I,fun i => (Finset.mem_filter.mp (used i)).1,?_⟩
  intro i j diff
  have hi := (Finset.mem_filter.mp (used i)).2
  have hj := (Finset.mem_filter.mp (used j)).2
  have hne : (I i).val ≠ (I j).val := fun he => diff (I.injective (Fin.ext he))
  unfold Nat.dist
  omega

def pcxRowMix {n : ℕ} (S : Finset (GridV n)) (k : Fin n) : Prop :=
  (∃ i, (k,i) ∈ S) ∧ (∃ j, (k,j) ∉ S)

def pcxMatching {n M : ℕ} (S : Finset (GridV n)) (L R : Fin M ↪ GridV n) : Prop :=
  (∀ i, L i ∈ S) ∧ (∀ i, R i ∉ S) ∧ (∀ i j, pcxGrid (L i) (R j) ↔ i = j) ∧
    (∀ i j, ¬pcxGrid (L i) (L j)) ∧ (∀ i j, ¬pcxGrid (R i) (R j))

lemma pcxParallelMatching {n M : ℕ} (S : Finset (GridV n))
    (I : Fin M ↪ Fin n) (mix : ∀ i, pcxRowMix S (I i))
    (sep : ∀ i j, i ≠ j → 1 < Nat.dist (I i).val (I j).val) :
    ∃ L R : Fin M ↪ GridV n, pcxMatching S L R := by
  classical
  have chooseEdge (i : Fin M) : ∃ l r : Fin n,
      (I i,l) ∈ S ∧ (I i,r) ∉ S ∧ Nat.dist l.val r.val = 1 :=
    pcxLineCross (fun v => (I i,v) ∈ S) (mix i).1 (mix i).2
  choose l r hl hr dist using chooseEdge
  let L : Fin M ↪ GridV n := ⟨fun i => (I i,l i),fun i j h => I.injective (congrArg Prod.fst h)⟩
  let R : Fin M ↪ GridV n := ⟨fun i => (I i,r i),fun i j h => I.injective (congrArg Prod.fst h)⟩
  have notAdjacent (f g : Fin M → Fin n) {i j : Fin M} (hne : i ≠ j) :
      ¬pcxGrid (I i,f i) (I j,g j) := by
    have h := sep i j hne
    intro hg
    change Nat.dist (I i).val (I j).val + Nat.dist (f i).val (g j).val = 1 at hg
    omega
  refine ⟨L,R,hl,hr,?_,?_,?_⟩
  · intro i j
    change pcxGrid (I i,l i) (I j,r j) ↔ i = j
    constructor
    · intro h
      by_contra hne
      exact notAdjacent l r hne h
    · rintro rfl
      simpa [pcxGrid] using dist i
  · intro i j
    change ¬pcxGrid (I i,l i) (I j,l j)
    by_cases h : i = j
    · subst j
      simp [pcxGrid]
    · exact notAdjacent l l h
  · intro i j
    change ¬pcxGrid (I i,r i) (I j,r j)
    by_cases h : i = j
    · subst j
      simp [pcxGrid]
    · exact notAdjacent r r h

lemma gridCutMatching (n M : ℕ) (S : Finset (GridV n)) (hn : 0 < n)
    (hM : 12 * M ≤ n) (hleft : n * n ≤ 3 * S.card)
    (hright : 3 * S.card ≤ 2 * n * n) :
    ∃ L R : Fin M ↪ GridV n, pcxMatching S L R := by
  classical
  let U := (Finset.univ : Finset (Fin n)).filter (pcxRowMix S)
  by_cases large : 2 * M ≤ U.card
  · obtain ⟨I,hI,sep⟩ := pcxSeparated U large
    exact pcxParallelMatching S I (fun i => (Finset.mem_filter.mp (hI i)).2) sep
  · have hU : 3 * U.card < n := by omega
    have cap : 3 * (U.product (Finset.univ : Finset (Fin n))).card < n * n := by
      change 3 * (U ×ˢ (Finset.univ : Finset (Fin n))).card < n * n
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, ← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hU hn
    have fullRow : ∃ k : Fin n, ∀ i : Fin n, (k,i) ∈ S := by
      by_contra! noFull
      have hs : S ⊆ U.product (Finset.univ : Finset (Fin n)) := by
        intro x hx
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
        exact ⟨⟨x.2,hx⟩, noFull x.1⟩
      have hcard := Finset.card_le_card hs
      omega
    have emptyRow : ∃ k : Fin n, ∀ i : Fin n, (k,i) ∉ S := by
      by_contra! noEmpty
      have hs : Sᶜ ⊆ U.product (Finset.univ : Finset (Fin n)) := by
        intro x hx
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
        exact ⟨noEmpty x.1, ⟨x.2,Finset.mem_compl.mp hx⟩⟩
      have hcard := Finset.card_le_card hs
      have hc := Finset.card_le_univ S
      simp only [Finset.card_compl, Fintype.card_prod, Fintype.card_fin] at hcard hc
      rw [show 2 * n * n = 2 * (n * n) by ring] at hright
      omega
    obtain ⟨u,hu⟩ := fullRow
    obtain ⟨v,hv⟩ := emptyRow
    let swap : GridV n ↪ GridV n := (Equiv.prodComm (Fin n) (Fin n)).toEmbedding
    let S' := S.map swap
    have hs (x : GridV n) : swap x ∈ S' ↔ x ∈ S := by simp [S',swap]
    have hm (k : Fin n) : pcxRowMix S' k :=
      ⟨⟨u,(hs (u,k)).2 (hu k)⟩,⟨v,fun h => hv k ((hs (v,k)).1 h)⟩⟩
    obtain ⟨I,_,sep⟩ := pcxSeparated (M := M) (Finset.univ : Finset (Fin n)) (by simp; omega)
    obtain ⟨L,R,hL,hR,hLR,hLL,hRR⟩ := pcxParallelMatching S' I (fun i => hm (I i)) sep
    have swapMem (x : GridV n) : swap x ∈ S ↔ x ∈ S' := by
      simpa [swap] using (hs (swap x)).symm
    have swapGrid (x y : GridV n) : pcxGrid (swap x) (swap y) ↔ pcxGrid x y := by
      simp [swap,pcxGrid,Nat.add_comm]
    refine ⟨L.trans swap,R.trans swap,fun i => (swapMem (L i)).2 (hL i),
      fun i h => hR i ((swapMem (R i)).1 h),?_,?_,?_⟩
    · intro i j
      exact (swapGrid _ _).trans (hLR i j)
    · intro i j h
      exact hLL i j ((swapGrid _ _).1 h)
    · intro i j h
      exact hRR i j ((swapGrid _ _).1 h)

abbrev padGrid (n : ℕ) (x y : Fin n × Fin n) : Prop :=
  Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1

def padEdges {α : Type*} [DecidableEq α] (R : α → α → Prop) [DecidableRel R]
    (A : Finset α) : Finset (Finset α) :=
  (A.powersetCard 2).filter (fun e => ∃ x ∈ e, ∃ y ∈ e, R x y)

lemma padEdges_pair {α : Type*} [DecidableEq α] {R : α → α → Prop} [DecidableRel R]
    (hirr : ∀ x, ¬R x x) (A e : Finset α) :
    e ∈ padEdges R A ↔ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ R x y ∧ e = {x,y} := by
  constructor
  · intro he
    rcases mem_filter.mp he with ⟨hp, x, hx, y, hy, hxy⟩
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hp
    have hne : x ≠ y := fun h => hirr x (h ▸ hxy)
    have hp : ({x,y} : Finset α) ⊆ e := by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hx
      · exact hy
    have heq := Finset.eq_of_subset_of_card_le hp (by rw [hcard, card_pair hne])
    exact ⟨x, hsub hx, y, hsub hy, hne, hxy, heq.symm⟩
  · rintro ⟨x, hx, y, hy, hne, hr, rfl⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair hne⟩, x, by simp, y, by simp, hr⟩
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hx
    · exact hy

lemma padEdges_union_count {α : Type*} [DecidableEq α] {R : α → α → Prop} [DecidableRel R]
    (hirr : ∀ x, ¬R x x) (hsym : ∀ {x y}, R x y → R y x)
    {A B : Finset α} (hd : Disjoint A B) (hc : ∀ x ∈ A, ∀ y ∈ B, ¬ R x y) :
    (padEdges R (A ∪ B)).card = (padEdges R A).card + (padEdges R B).card := by
  have heq : padEdges R (A ∪ B) = padEdges R A ∪ padEdges R B := by
    ext e
    simp only [mem_union, padEdges_pair hirr]
    constructor
    · rintro ⟨x, hx, y, hy, hne, hr, hpair⟩
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact Or.inl ⟨x, hx, y, hy, hne, hr, hpair⟩
      · exact False.elim (hc x hx y hy hr)
      · exact False.elim (hc y hy x hx (hsym hr))
      · exact Or.inr ⟨x, hx, y, hy, hne, hr, hpair⟩
    · rintro (⟨x, hx, y, hy, hne, hr, hpair⟩ | ⟨x, hx, y, hy, hne, hr, hpair⟩)
      · exact ⟨x, Or.inl hx, y, Or.inl hy, hne, hr, hpair⟩
      · exact ⟨x, Or.inr hx, y, Or.inr hy, hne, hr, hpair⟩
  have hd' : Disjoint (padEdges R A) (padEdges R B) := by
    apply disjoint_left.mpr
    intro e ha hb
    obtain ⟨x, hx, y, hy, hne, hr, rfl⟩ := (padEdges_pair hirr A e).mp ha
    have sub := (mem_powersetCard.mp (mem_filter.mp hb).1).1
    exact disjoint_left.mp hd hx (sub (by simp))
  rw [heq, card_union_of_disjoint hd']

lemma padGrid_irrefl (n : ℕ) (x : Fin n × Fin n) : ¬padGrid n x x := by simp [padGrid]

lemma padGrid_symm (n : ℕ) {x y : Fin n × Fin n} (h : padGrid n x y) : padGrid n y x := by
  simpa only [padGrid, Nat.dist_comm] using h

def padPairEmbed {α β : Type*} (f : α ↪ β) : Finset α ↪ Finset β :=
  ⟨Finset.map f, Finset.map_injective f⟩

lemma padEdges_map_count {α β : Type*} [DecidableEq α] [DecidableEq β]
    {R : α → α → Prop} {Q : β → β → Prop} [DecidableRel R] [DecidableRel Q]
    (hR : ∀ x, ¬R x x) (hQ : ∀ x, ¬Q x x)
    (f : α ↪ β) (hf : ∀ x y, Q (f x) (f y) ↔ R x y) (A : Finset α) :
    (padEdges Q (A.map f)).card = (padEdges R A).card := by
  have hmap : padEdges Q (A.map f) = (padEdges R A).map (padPairEmbed f) := by
    ext e
    constructor
    · intro he
      obtain ⟨x, hx, y, hy, hne, hr, rfl⟩ := (padEdges_pair hQ _ _).mp he
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
      refine mem_map.mpr ⟨{a,b}, (padEdges_pair hR _ _).mpr ?_, ?_⟩
      · exact ⟨a, ha, b, hb, fun h => hne (congrArg f h), (hf a b).mp hr, rfl⟩
      · simp [padPairEmbed]
    · intro he
      obtain ⟨t, ht, rfl⟩ := mem_map.mp he
      obtain ⟨a, ha, b, hb, hne, hr, rfl⟩ := (padEdges_pair hR _ _).mp ht
      apply (padEdges_pair hQ _ _).mpr
      exact ⟨f a, mem_map.mpr ⟨a,ha,rfl⟩, f b, mem_map.mpr ⟨b,hb,rfl⟩,
        fun h => hne (f.injective h), (hf a b).mpr hr, by simp [padPairEmbed]⟩
  rw [hmap, card_map]

def padFull : Finset (Fin 4 × Fin 4) :=
  {(0,0), (0,1), (0,2), (1,0), (1,1), (1,2), (2,0), (2,1), (2,2)}

def padRemainder (r : Fin 12) : Finset (Fin 4 × Fin 4) :=
  match r.val with
  | 0 => ∅
  | 1 => {(0,0), (0,1)}
  | 2 => {(0,0), (0,1), (0,2)}
  | 3 => {(0,0), (0,1), (0,2), (0,3)}
  | 4 => {(0,0), (0,1), (1,0), (1,1)}
  | 5 => {(0,0), (0,1), (0,2), (1,0), (1,1)}
  | 6 => {(0,0), (0,1), (0,2), (0,3), (1,0), (1,1)}
  | 7 => {(0,0), (0,1), (0,2), (1,0), (1,1), (1,2)}
  | 8 => {(0,0), (0,1), (0,2), (0,3), (1,0), (1,1), (1,2)}
  | 9 => {(0,0), (0,1), (0,2), (0,3), (1,0), (1,1), (1,2), (2,0)}
  | 10 => {(0,0), (0,1), (0,2), (0,3), (1,0), (1,1), (1,2), (1,3)}
  | _ => {(0,0), (0,1), (0,2), (0,3), (1,0), (1,1), (1,2), (1,3), (2,0)}

def padOne : Finset (Fin 4 × Fin 4) := {(0,0)}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 0 in
lemma padFull_counts : padFull.card = 9 ∧ (padEdges (padGrid 4) padFull).card = 12 := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 0 in
lemma padRemainder_counts (r : Fin 12) :
    (padEdges (padGrid 4) (padRemainder r)).card = r.val ∧
    (padRemainder r).card ≤ 9 ∧ 8*(padRemainder r).card ≤ 7*r.val+11 := by
  revert r
  decide +kernel

lemma padOne_counts : padOne.card = 1 ∧ (padEdges (padGrid 4) padOne).card = 0 := by decide +kernel

abbrev padTile (n : ℕ) := Fin (2*(n/16)) × Fin (2*(n/16))

def padPlace {n : ℕ} (t : padTile n) : (Fin 4 × Fin 4) ↪ (Fin n × Fin n) where
  toFun p :=
    (⟨8*t.1.val+2+p.1.val, by have h := t.1.isLt; have j := p.1.isLt; omega⟩,
      ⟨8*t.2.val+2+p.2.val, by have h := t.2.isLt; have j := p.2.isLt; omega⟩)
  inj' := by
    intro p q hp
    apply Prod.ext <;> apply Fin.ext
    · have h := congrArg (fun v : Fin n × Fin n => v.1.val) hp
      change 8*t.1.val+2+p.1.val = 8*t.1.val+2+q.1.val at h
      omega
    · have h := congrArg (fun v : Fin n × Fin n => v.2.val) hp
      change 8*t.2.val+2+p.2.val = 8*t.2.val+2+q.2.val at h
      omega

lemma padPlace_grid {n : ℕ} (t : padTile n) (x y : Fin 4 × Fin 4) :
    padGrid n (padPlace t x) (padPlace t y) ↔ padGrid 4 x y := by
  change Nat.dist ((8*t.1.val+2)+x.1.val) ((8*t.1.val+2)+y.1.val) +
      Nat.dist ((8*t.2.val+2)+x.2.val) ((8*t.2.val+2)+y.2.val) = 1 ↔ _
  rw [Nat.dist_add_add_left, Nat.dist_add_add_left]

def padKey {n : ℕ} (t : padTile n) : ℕ × ℕ := (t.1.val, t.2.val)

def padBlock {n : ℕ} (v : Fin n × Fin n) : ℕ × ℕ := (v.1.val/8,v.2.val/8)

lemma padKey_injective (n : ℕ) : Function.Injective (@padKey n) := by
  intro x y h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

lemma padNearCoord {j p v : ℕ} (hp : p < 4) (h : Nat.dist (8*j+2+p) v ≤ 1) : v/8 = j := by
  unfold Nat.dist at h
  omega

lemma padNear {n : ℕ} (t : padTile n) (x : Fin 4 × Fin 4) (v : Fin n × Fin n)
    (h : padPlace t x = v ∨ padGrid n (padPlace t x) v) : padBlock v = padKey t := by
  have hsum : Nat.dist (8*t.1.val+2+x.1.val) v.1.val +
      Nat.dist (8*t.2.val+2+x.2.val) v.2.val ≤ 1 := by
    change Nat.dist (padPlace t x).1.val v.1.val + Nat.dist (padPlace t x).2.val v.2.val ≤ 1
    rcases h with rfl | hg
    · simp
    · exact hg.le
  exact Prod.ext (padNearCoord (j:=t.1.val) x.1.isLt (by omega))
    (padNearCoord (j:=t.2.val) x.2.isLt (by omega))

lemma padSize {n s : ℕ} (hs : 32 ≤ s) (hn : s ≤ (n/16)^2) :
    s+2+n/6 ≤ Fintype.card (padTile n) := by
  have hq : 6 ≤ n/16 := by
    by_contra! h
    have hm : (n/16)^2 ≤ 5^2 := Nat.pow_le_pow_left (by omega) _
    norm_num at hm
    omega
  have hdiv : n/6 ≤ 3*(n/16) := by omega
  have hprod := Nat.mul_le_mul_right (n/16) hq
  simp only [padTile, Fintype.card_prod, Fintype.card_fin]
  nlinarith

def padGood {n : ℕ} (T : Finset (Fin n × Fin n)) : Finset (padTile n) :=
  Finset.univ.filter (fun t => padKey t ∉ T.image padBlock)

lemma padGood_card {n : ℕ} (T : Finset (Fin n × Fin n)) :
    Fintype.card (padTile n) ≤ (padGood T).card + T.card := by
  let bad : Finset (padTile n) := Finset.univ.filter (fun t => padKey t ∈ T.image padBlock)
  have heq : bad.card + (padGood T).card = Fintype.card (padTile n) := by
    simpa [bad, padGood] using
      (card_filter_add_card_filter_not (s:=Finset.univ) (fun t : padTile n => padKey t ∈ T.image padBlock))
  have hsub : bad.image padKey ⊆ T.image padBlock := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp ht).2
  have hb : bad.card ≤ T.card := calc
    _ = (bad.image padKey).card := (card_image_of_injective _ (padKey_injective n)).symm
    _ ≤ (T.image padBlock).card := card_le_card hsub
    _ ≤ T.card := card_image_le
  omega

lemma padCollect_counts {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {R : α → α → Prop} [DecidableRel R] (hirr : ∀ x, ¬R x x)
    (hsym : ∀ {x y}, R x y → R y x) (F : ι → Finset α)
    (sep : ∀ {i j}, i ≠ j → ∀ x ∈ F i, ∀ y ∈ F j, x ≠ y ∧ ¬R x y)
    (U : Finset ι) :
    (U.biUnion F).card = ∑ i ∈ U, (F i).card ∧
    (padEdges R (U.biUnion F)).card = ∑ i ∈ U, (padEdges R (F i)).card := by
  induction U using Finset.induction_on with
  | empty => simp [padEdges]
  | @insert a U ha ih =>
    have hcross : ∀ x ∈ F a, ∀ y ∈ U.biUnion F, x ≠ y ∧ ¬R x y := by
      intro x hx y hy
      obtain ⟨j, hj, hy⟩ := mem_biUnion.mp hy
      exact sep (by rintro rfl; exact ha hj) x hx y hy
    have hdis : Disjoint (F a) (U.biUnion F) :=
      disjoint_left.mpr (fun x hx hy => (hcross x hx x hy).1 rfl)
    rw [biUnion_insert, card_union_of_disjoint hdis,
      padEdges_union_count hirr hsym hdis (fun x hx y hy => (hcross x hx y hy).2),
      sum_insert ha, sum_insert ha, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

lemma padExists {n s k e : ℕ} {T : Finset (Fin n × Fin n)}
    (hs : 32 ≤ s) (hn : s ≤ (n/16)^2) (hT : T.card ≤ n/6)
    (he : e ≤ s) (hk : 7*s ≤ 8*k) (hk2 : k ≤ s+1) :
    ∃ P : Finset (Fin n × Fin n), P.card = k ∧ (padEdges (padGrid n) P).card = e ∧
      ∀ x ∈ P, ∀ y ∈ T, x ≠ y ∧ ¬padGrid n x y := by
  classical
  let q := e/12
  let r : Fin 12 := ⟨e%12,Nat.mod_lt _ (by decide)⟩
  let c := (padRemainder r).card
  have hrc : c ≤ 9 ∧ 8*c ≤ 7*r.val+11 := (padRemainder_counts r).2
  have hqr : 12*q+r.val = e := by dsimp [q, r]; omega
  have hfit : 9*q+c ≤ k := by
    by_cases hq : 0 < q
    · omega
    · omega
  let m := k-(9*q+c)
  let I := Fin q ⊕ Unit ⊕ Fin m
  let cells : I → Finset (Fin 4 × Fin 4) :=
    Sum.elim (fun _ => padFull) (Sum.elim (fun _ => padRemainder r) (fun _ => padOne))
  have htiles := padSize hs hn
  have hgood := padGood_card T
  have hcapacity : Fintype.card I ≤ Fintype.card (padGood T) := by
    simp only [I, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Fintype.card_coe]
    dsimp [m]
    omega
  obtain ⟨place⟩ := Function.Embedding.nonempty_of_card_le hcapacity
  let til (i : I) : padTile n := (place i).val
  let F (i : I) : Finset (Fin n × Fin n) := (cells i).map (padPlace (til i))
  have tile_inj : Function.Injective til := fun a b h => place.injective (Subtype.ext h)
  have hsep : ∀ {i j}, i ≠ j → ∀ x ∈ F i, ∀ y ∈ F j, x ≠ y ∧ ¬padGrid n x y := by
    intro i j hij x hx y hy
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hy
    have keyj := padNear (til j) w (padPlace (til j) w) (Or.inl rfl)
    have bad (h : padPlace (til i) v = padPlace (til j) w ∨
        padGrid n (padPlace (til i) v) (padPlace (til j) w)) : False :=
      hij (tile_inj (padKey_injective n ((padNear (til i) v _ h).symm.trans keyj)))
    exact ⟨fun e => bad (Or.inl e), fun e => bad (Or.inr e)⟩
  let P := (Finset.univ : Finset I).biUnion F
  have counts := padCollect_counts (padGrid_irrefl n) (padGrid_symm n) F hsep Finset.univ
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [counts.1]
    simp only [F, card_map, I, Fintype.sum_sum_type, cells, Sum.elim_inl, Sum.elim_inr,
      sum_const, card_univ, Fintype.card_fin, Fintype.card_unit, nsmul_eq_mul,
      padFull_counts.1, padOne_counts.1, mul_one]
    change q*9+(1*c+m) = k
    dsimp [m]
    omega
  · rw [counts.2]
    simp only [F, padEdges_map_count (padGrid_irrefl 4) (padGrid_irrefl n) _ (padPlace_grid _),
      I, Fintype.sum_sum_type, cells, Sum.elim_inl, Sum.elim_inr, sum_const,
      card_univ, Fintype.card_fin, Fintype.card_unit, nsmul_eq_mul,
      padFull_counts.2, padRemainder_counts, padOne_counts.2, mul_zero, add_zero]
    change q*12+1*r.val = e
    omega
  · intro x hx y hy
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
    have noBad : padKey (til i) ∉ T.image padBlock := (mem_filter.mp (place i).property).2
    have bad (h : padPlace (til i) v = y ∨ padGrid n (padPlace (til i) v) y) : False :=
      noBad (mem_image.mpr ⟨y,hy,padNear (til i) v y h⟩)
    exact ⟨fun e => bad (Or.inl e), fun e => bad (Or.inr e)⟩

noncomputable section PackedCoding

open Finset

variable {V : Type*} [DecidableEq V]

def pairEdges (rel : V → V → Prop) (A : Finset V) : Finset (Finset V) := by
  classical
  exact (A.powersetCard 2).filter (fun e => ∃ x ∈ e, ∃ y ∈ e, rel x y)

def packPrice (rel : V → V → Prop) (A : Finset V) : ℕ := by
  classical
  exact 1 + A.card + (A.powerset.filter
    (fun e => e.card = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, ¬rel x y)).card

lemma mem_pairEdges {rel : V → V → Prop} {A e : Finset V} :
    e ∈ pairEdges rel A ↔ e ⊆ A ∧ e.card = 2 ∧ ∃ x ∈ e, ∃ y ∈ e, rel x y := by
  classical
  simp [pairEdges, and_assoc]

lemma packPrice_add_edges (rel : V → V → Prop) (A : Finset V) :
    packPrice rel A + (pairEdges rel A).card = 1 + A.card + A.card.choose 2 := by
  classical
  let pred := fun e : Finset V => ∃ x ∈ e, ∃ y ∈ e, rel x y
  have heq : A.powerset.filter (fun e => e.card = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, ¬rel x y) =
      (A.powersetCard 2).filter (fun e => ¬pred e) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard, pred]
    push Not
    tauto
  have h := Finset.card_filter_add_card_filter_not (s := A.powersetCard 2) pred
  rw [Finset.card_powersetCard] at h
  unfold packPrice pairEdges
  rw [heq]
  change 1 + A.card + ((A.powersetCard 2).filter (fun e => ¬pred e)).card +
    ((A.powersetCard 2).filter pred).card = 1 + A.card + A.card.choose 2
  omega

lemma pack_eq_pair_of_edge {rel : V → V → Prop} (hIrr : ∀ x, ¬rel x x) {e : Finset V}
    (hcard : e.card = 2) {x y : V} (hx : x ∈ e) (hy : y ∈ e) (hxy : rel x y) : e = {x,y} := by
  have hne : x ≠ y := by
    intro h
    subst y
    exact hIrr x hxy
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · have hz' : z = y := Finset.mem_singleton.mp hz
      exact hz' ▸ hy
  · simpa [Finset.card_pair hne, hcard]

lemma pairEdges_union_separated {rel : V → V → Prop} (hSym : Symmetric rel)
    (hIrr : ∀ x, ¬rel x x) (P Q : Finset V)
    (hSep : ∀ x ∈ P, ∀ y ∈ Q, ¬rel x y) :
    pairEdges rel (P ∪ Q) = pairEdges rel P ∪ pairEdges rel Q := by
  ext e
  simp only [Finset.mem_union, mem_pairEdges]
  constructor
  · rintro ⟨hs, hc, x, hx, y, hy, he⟩
    have eq := pack_eq_pair_of_edge hIrr hc hx hy he
    rcases Finset.mem_union.mp (hs hx) with hxP | hxQ <;>
      rcases Finset.mem_union.mp (hs hy) with hyP | hyQ
    · exact Or.inl ⟨fun _ hz => by rw [eq] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; exact hz.elim (fun h => h ▸ hxP) (fun h => h ▸ hyP), hc, x, hx, y, hy, he⟩
    · exact (hSep x hxP y hyQ he).elim
    · exact (hSep y hyP x hxQ (hSym he)).elim
    · exact Or.inr ⟨fun _ hz => by rw [eq] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; exact hz.elim (fun h => h ▸ hxQ) (fun h => h ▸ hyQ), hc, x, hx, y, hy, he⟩
  · rintro (⟨h, hrest⟩ | ⟨h, hrest⟩)
    · exact ⟨fun _ hl => Finset.mem_union_left Q (h hl), hrest⟩
    · exact ⟨fun _ hr => Finset.mem_union_right P (h hr), hrest⟩

lemma pairEdges_matching {I : Type*} [DecidableEq I]
    {rel : V → V → Prop} (hSym : Symmetric rel) (hIrr : ∀ x, ¬rel x x)
    (L R : I ↪ V) (A B : Finset I)
    (hLR : ∀ i j, L i ≠ R j)
    (hll : ∀ i j, ¬rel (L i) (L j)) (hrr : ∀ i j, ¬rel (R i) (R j))
    (hlr : ∀ i j, rel (L i) (R j) ↔ i = j) :
    pairEdges rel (A.map L ∪ B.map R) = (A ∩ B).image (fun i => {L i, R i}) := by
  ext e
  simp only [mem_pairEdges, Finset.mem_image, Finset.mem_inter]
  constructor
  · rintro ⟨hsub, hc, x, hx, y, hy, hrel⟩
    have eq := pack_eq_pair_of_edge hIrr hc hx hy hrel
    rcases Finset.mem_union.mp (hsub hx) with hxA | hxB <;>
      rcases Finset.mem_union.mp (hsub hy) with hyA | hyB
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hxA
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hyA
      exact (hll i j hrel).elim
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hxA
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hyB
      have eij := (hlr i j).mp hrel
      subst j
      exact ⟨i, ⟨hi, hj⟩, eq.symm⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hxB
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hyA
      have eij := (hlr j i).mp (hSym hrel)
      subst j
      exact ⟨i, ⟨hj, hi⟩, by rw [eq, Finset.pair_comm]⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hxB
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hyB
      exact (hrr i j hrel).elim
  · rintro ⟨i, ⟨hiA, hiB⟩, rfl⟩
    refine ⟨?_, Finset.card_pair (hLR i i), L i, by simp, R i, by simp, (hlr i i).mpr rfl⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, hiA, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i, hiB, rfl⟩)

lemma pairEdges_pad_card {I : Type*} [DecidableEq I]
    {rel : V → V → Prop} (hSym : Symmetric rel) (hIrr : ∀ x, ¬rel x x)
    (L R : I ↪ V) (A B : Finset I) (P : Finset V)
    (hLR : ∀ i j, L i ≠ R j)
    (hll : ∀ i j, ¬rel (L i) (L j)) (hrr : ∀ i j, ¬rel (R i) (R j))
    (hlr : ∀ i j, rel (L i) (R j) ↔ i = j)
    (hpne : ∀ i, L i ∉ P ∧ R i ∉ P)
    (hpad : ∀ x ∈ P, ∀ i, ¬rel x (L i) ∧ ¬rel x (R i)) :
    (pairEdges rel (P ∪ (A.map L ∪ B.map R))).card = (pairEdges rel P).card + (A ∩ B).card := by
  classical
  have hs : ∀ x ∈ P, ∀ y ∈ A.map L ∪ B.map R, ¬rel x y := by
    intro x hx y hy
    rcases Finset.mem_union.mp hy with hy | hy <;> obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
    · exact (hpad x hx i).1
    · exact (hpad x hx i).2
  rw [pairEdges_union_separated hSym hIrr _ _ hs, pairEdges_matching hSym hIrr L R A B hLR hll hrr hlr]
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective]
  · intro i j hij
    change ({L i, R i} : Finset V) = {L j, R j} at hij
    have hm : L i ∈ ({L i, R i} : Finset V) := Finset.mem_insert_self ..
    rw [hij] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.elim (fun h => L.injective h) (fun h => (hLR i j h).elim)
  · apply Finset.disjoint_left.mpr
    intro e he hi
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hi
    exact (hpne i).1 ((mem_pairEdges.mp he).1 (Finset.mem_insert_self ..))

abbrev PackWord (d a : ℕ) := (Fin d × Fin a) → Bool

abbrev PackIndex (d a g : ℕ) := Fin d × (Fin a → Bool) × Fin g

lemma packIndex_card (d a g : ℕ) : Fintype.card (PackIndex d a g) = g*d*2^a := by
  classical
  simp [PackIndex, Fintype.card_fun, mul_assoc, mul_comm, mul_left_comm]

def packedLeftIdx {d a g : ℕ} (σ : PackWord d a) : Finset (PackIndex d a g) := by
  classical
  exact (Finset.univ : Finset (Fin d × Fin g)).image (fun p => (p.1, (fun j => σ (p.1,j)), p.2))

def packedTrue {a : ℕ} (i : Fin a) : Finset (Fin a → Bool) := by
  classical
  exact Finset.univ.filter (fun f => f i = true)

def packedRightIdx {d a g : ℕ} (j : Fin d × Fin a) : Finset (PackIndex d a g) := by
  classical
  exact ((packedTrue j.2) ×ˢ (Finset.univ : Finset (Fin g))).image (fun p => (j.1, p.1, p.2))

lemma packedTrue_card {a : ℕ} (h : 0<a) (j : Fin a) : (packedTrue j).card = 2^(a-1) := by
  classical
  cases a with
  | zero => omega
  | succ a =>
    let ins := Fin.insertNthEquiv (fun _ : Fin (a+1) => Bool) j
    have eq : packedTrue j = (Finset.univ : Finset (Fin a → Bool)).image (fun f => ins (true,f)) := by
      ext f
      simp only [packedTrue, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hf
        refine ⟨j.removeNth f, ?_⟩
        simpa [ins, hf] using Fin.insertNth_self_removeNth j f
      · rintro ⟨q, rfl⟩
        simp [ins]
    rw [eq, Finset.card_image_of_injective]
    · simp [Fintype.card_fun]
    · intro f₁ f₂ eq
      exact congrArg Prod.snd (ins.injective eq)

lemma packedLeftIdx_card {d a g : ℕ} (σ : PackWord d a) :
    (packedLeftIdx (g := g) σ).card = d*g := by
  classical
  unfold packedLeftIdx
  rw [Finset.card_image_of_injective]
  · simp
  · intro p₁ p₂ eq
    exact Prod.ext (congrArg (fun p : PackIndex d a g => p.1) eq)
      (congrArg (fun p : PackIndex d a g => p.2.2) eq)

lemma packedRightIdx_card {d a g : ℕ} (ha : 0<a) (j : Fin d × Fin a) :
    (packedRightIdx (g := g) j).card = 2^(a-1)*g := by
  classical
  unfold packedRightIdx
  rw [Finset.card_image_of_injective, Finset.card_product, packedTrue_card ha]
  · simp
  · intro p₁ p₂ eq
    exact congrArg Prod.snd eq

lemma mem_packedLeftIdx {d a g : ℕ} (σ : PackWord d a) (p : PackIndex d a g) :
    p ∈ packedLeftIdx σ ↔ p.2.1 = fun q => σ (p.1,q) := by
  classical
  constructor
  · intro h
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp h
    rw [← hz]
  · intro h
    exact Finset.mem_image.mpr ⟨(p.1,p.2.2), by simp, Prod.ext rfl (Prod.ext h.symm rfl)⟩

lemma mem_packedRightIdx {d a g : ℕ} (j : Fin d × Fin a) (p : PackIndex d a g) :
    p ∈ packedRightIdx j ↔ p.1 = j.1 ∧ p.2.1 j.2 = true := by
  classical
  constructor
  · intro h
    obtain ⟨z, hz, hz'⟩ := Finset.mem_image.mp h
    rw [← hz']
    exact ⟨rfl, (Finset.mem_filter.mp (Finset.mem_product.mp hz).1).2⟩
  · rintro ⟨eq, h⟩
    exact Finset.mem_image.mpr ⟨p.2, by simp [packedTrue, h], Prod.ext eq.symm rfl⟩

lemma packedIdx_inter_card {d a g : ℕ} (σ : PackWord d a) (j : Fin d × Fin a) :
    (packedLeftIdx (g := g) σ ∩ packedRightIdx j).card = if σ j then g else 0 := by
  classical
  have eq : packedLeftIdx (g := g) σ ∩ packedRightIdx j =
      if σ j then (Finset.univ : Finset (Fin g)).image (fun z => (j.1,(fun k => σ (j.1,k)),z))
      else ∅ := by
    ext p
    rcases p with ⟨k,u,r⟩
    simp only [Finset.mem_inter, mem_packedLeftIdx, mem_packedRightIdx, Bool.cond_eq_ite]
    constructor
    · rintro ⟨h, e, hbit⟩
      subst k
      subst u
      have eqj : σ (j.1,j.2) = σ j := by cases j; rfl
      change σ (j.1,j.2) = true at hbit
      rw [eqj] at hbit
      simp [hbit]
    · by_cases hbit : σ j = true
      · simp only [hbit, if_true, Finset.mem_image, Finset.mem_univ, true_and]
        rintro ⟨z, eq⟩
        obtain rfl : j.1 = k := congrArg (fun p : PackIndex d a g => p.1) eq
        obtain rfl : (fun q => σ (j.1,q)) = u := congrArg (fun p : PackIndex d a g => p.2.1) eq
        exact ⟨rfl, rfl, by simpa using hbit⟩
      · simp [hbit]
  rw [eq]
  split_ifs
  · rw [Finset.card_image_of_injective]
    · simp
    · intro x y eq
      exact congrArg (fun p : PackIndex d a g => p.2.2) eq
  · simp

lemma packedQueries {d a g b k : ℕ} (ha : 0<a) (rel : V → V → Prop)
    (hSym : Symmetric rel) (hIrr : ∀ x, ¬rel x x) (L R : PackIndex d a g ↪ V)
    (S P : Finset V) (hl : ∀ i, L i ∈ S) (hr : ∀ i, R i ∉ S)
    (hll : ∀ i j, ¬rel (L i) (L j)) (hrr : ∀ i j, ¬rel (R i) (R j))
    (hlr : ∀ i j, rel (L i) (R j) ↔ i = j)
    (hpne : ∀ i, L i ∉ P ∧ R i ∉ P)
    (hpad : ∀ x ∈ P, ∀ i, ¬rel x (L i) ∧ ¬rel x (R i))
    (hK : P.card + g*(d+2^(a-1)) = k)
    (hC : 1+k+k.choose 2 = (pairEdges rel P).card + (b+g)) :
    ∃ (X : PackWord d a → Finset V) (Y : (Fin d × Fin a) → Finset V),
      (∀ σ, X σ ⊆ S) ∧ (∀ j, Disjoint S (Y j)) ∧
      ∀ σ j, packPrice rel (X σ ∪ Y j) = if σ j then b else b+g := by
  classical
  let X := fun σ : PackWord d a => (P ∩ S) ∪ (packedLeftIdx σ).map L
  let Y := fun j : Fin d × Fin a => (P \ S) ∪ (packedRightIdx j).map R
  have hLR : ∀ i j, L i ≠ R j := fun i j eq => hr j (eq ▸ hl i)
  refine ⟨X,Y,?_,?_,?_⟩
  · intro σ x hx
    rcases Finset.mem_union.mp hx with hp | hp
    · exact (Finset.mem_inter.mp hp).2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
      exact hl i
  · intro j
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact (Finset.mem_sdiff.mp hy).2 hx
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
      exact hr i hx
  · intro σ j
    let A := packedLeftIdx (g := g) σ
    let B := packedRightIdx (g := g) j
    have eq : X σ ∪ Y j = P ∪ (A.map L ∪ B.map R) := by
      ext x
      simp only [X, Y, A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have sepP : Disjoint P (A.map L ∪ B.map R) := by
      apply Finset.disjoint_left.mpr
      intro x hx h
      rcases Finset.mem_union.mp h with h | h <;> obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
      · exact (hpne i).1 hx
      · exact (hpne i).2 hx
    have sepLR : Disjoint (A.map L) (B.map R) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨l, _, e⟩ := Finset.mem_map.mp hy
      exact hLR i l e.symm
    have cardXY : (X σ ∪ Y j).card = k := by
      rw [eq, Finset.card_union_of_disjoint sepP, Finset.card_union_of_disjoint sepLR,
        Finset.card_map, Finset.card_map, packedLeftIdx_card, packedRightIdx_card ha]
      simpa [Nat.mul_add, mul_comm, mul_left_comm, mul_assoc] using hK
    have edgeXY : (pairEdges rel (X σ ∪ Y j)).card =
        (pairEdges rel P).card + (if σ j then g else 0) := by
      rw [eq, pairEdges_pad_card hSym hIrr L R A B P hLR hll hrr hlr hpne hpad, packedIdx_inter_card]
    have eqFull := packPrice_add_edges rel (X σ ∪ Y j)
    rw [edgeXY, cardXY, hC] at eqFull
    cases hσ : σ j <;> simp only [hσ, Bool.false_eq_true, if_false, if_true, add_zero] at eqFull ⊢ <;> omega

lemma packPrice_exact (rel : V → V → Prop) (A : Finset V) :
    packPrice rel A = (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
      1 + A.card + (A.powerset.filter
        (fun e => e.card = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, ¬rel x y)).card) := by
  classical
  unfold packPrice
  apply congrArg (fun t : Finset (Finset V) => 1 + A.card + t.card)
  ext e
  simp only [Finset.mem_filter]

def packProtocolGood {b g H B : ℕ} (S : Finset V) (price : Finset V → ℕ)
    (send : Finset V → Fin H → Fin B) (readout : Finset V → Fin H → Fin B → Prop) : Prop :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ X Y : Finset V, X ⊆ S → Disjoint S Y →
    let p := price (X ∪ Y)
    (p ≤ b ∨ b+g ≤ p) → 3*H ≤ 4*((Finset.univ : Finset (Fin H)).filter
      (fun u => readout Y u (send X u) ↔ p ≤ b)).card

lemma packProtocolGood_exact {b g H B : ℕ} (S : Finset V) (rel : V → V → Prop)
    (send : Finset V → Fin H → Fin B) (readout : Finset V → Fin H → Fin B → Prop)
    (h : packProtocolGood (b := b) (g := g) S (fun A =>
      letI : ∀ p : Prop, Decidable p := Classical.propDecidable
      1 + A.card + (A.powerset.filter
        (fun e => e.card = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, ¬rel x y)).card) send readout) :
    packProtocolGood (b := b) (g := g) S (packPrice rel) send readout := by
  simpa only [funext (packPrice_exact rel)] using h

end PackedCoding

end PEqualNP.Outside.L_pcx_665_aux

open PEqualNP.Outside.L_pcx_665_aux in
theorem PEqualNP.Outside.L_pcx_665 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n s b g d a : ℕ, 32 ≤ s → s ≤ (n/16)^2 →
  s*(s-1)/2 < b → b ≤ s*(s+1)/2 →
  0 < g → 0 < d → 0 < a →
  g*d*2^a ≤ n/12 → 8*g*(d+2^(a-1)) ≤ s →
  let V := Fin n × Fin n
  let grid := fun x y : V => Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1
  let price := fun A : Finset V => 1 + A.card + (A.powerset.filter
    (fun e => e.card = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, ¬grid x y)).card
  ∀ S : Finset V, n*n ≤ 3*S.card → 3*S.card ≤ 2*n*n →
    ∀ H B : ℕ, 0 < H →
      ∀ (send : Finset V → Fin H → Fin B) (readout : Finset V → Fin H → Fin B → Prop),
      (∀ X Y : Finset V, X ⊆ S → Disjoint S Y →
        let p := price (X ∪ Y)
        (p ≤ b ∨ b+g ≤ p) → 3*H ≤ 4*((Finset.univ : Finset (Fin H)).filter
          (fun u => readout Y u (send X u) ↔ p ≤ b)).card) →
      let m := d*a
      4*((Finset.range m).sum (fun j =>
        2^m - B*((Finset.range (j+1)).sum (fun i => m.choose i)))) ≤ m*2^m) := by
  classical
  intro n s b g d a hs hsq hbLow hbHigh hg hd ha hMatch hCap
  dsimp only
  intro S hLeft hRight H B hH send readout good
  let slots := g*(d+2^(a-1))
  have slotsCap : 8*slots ≤ s := by simpa only [slots, Nat.mul_assoc] using hCap
  have slotsPos : 0 < d+2^(a-1) := Nat.lt_of_lt_of_le hd (Nat.le_add_right _ _)
  have gSlots : g ≤ slots := Nat.le_mul_of_pos_right g slotsPos
  obtain ⟨k,e,hk,hk',he,priceBudget⟩ := budgetPadding (by omega) hbLow hbHigh gSlots slotsCap
  let M := g*d*2^a
  have nPos : 0 < n := by
    by_contra! h
    have zero : n=0 := by omega
    simp [zero] at hsq
    omega
  have fit : 12*M ≤ n := by change M ≤ n/12 at hMatch; omega
  have mass : n*n ≤ 3*S.card := hLeft
  have balance : 3*S.card ≤ 2*n*n := hRight
  obtain ⟨left,right,hl,hr,hlr,hll,hrr⟩ := gridCutMatching n M S nPos fit mass balance
  let label : PackIndex d a g ≃ Fin M := Fintype.equivOfCardEq (by
    rw [packIndex_card, Fintype.card_fin])
  let L := label.toEmbedding.trans left
  let R := label.toEmbedding.trans right
  have leftIn (i : PackIndex d a g) : L i ∈ S := hl (label i)
  have rightOut (i : PackIndex d a g) : R i ∉ S := hr (label i)
  have leftApart (i j : PackIndex d a g) : ¬pcxGrid (L i) (L j) := hll (label i) (label j)
  have rightApart (i j : PackIndex d a g) : ¬pcxGrid (R i) (R j) := hrr (label i) (label j)
  have across (i j : PackIndex d a g) : pcxGrid (L i) (R j) ↔ i=j := by
    change pcxGrid (left (label i)) (right (label j)) ↔ i=j
    rw [hlr, label.injective.eq_iff]
  let ends := (Finset.univ.map L) ∪ (Finset.univ.map R)
  have endsBound : ends.card ≤ n/6 := by
    have total := Finset.card_union_le (Finset.univ.map L) (Finset.univ.map R)
    have both : (Finset.univ.map L).card + (Finset.univ.map R).card = 2*M := by
      simp only [Finset.card_map, Finset.card_univ, packIndex_card, M, two_mul]
    change ends.card ≤ _ at total
    omega
  have leftEnd (i : PackIndex d a g) : L i ∈ ends :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have rightEnd (i : PackIndex d a g) : R i ∈ ends :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  obtain ⟨P,hP,edgeCount,separated⟩ := padExists hs hsq endsBound he hk hk'
  have apartP (i : PackIndex d a g) : L i ∉ P ∧ R i ∉ P :=
    ⟨fun h => (separated _ h _ (leftEnd i)).1 rfl,
      fun h => (separated _ h _ (rightEnd i)).1 rfl⟩
  have padApart (x : GridV n) (hx : x ∈ P) (i : PackIndex d a g) :
      ¬pcxGrid x (L i) ∧ ¬pcxGrid x (R i) :=
    ⟨(separated x hx _ (leftEnd i)).2, (separated x hx _ (rightEnd i)).2⟩
  have edgeEq : pairEdges pcxGrid P = padEdges (padGrid n) P := by
    ext E
    simp [pairEdges, padEdges, pcxGrid]
  have noSelf : ∀ x : GridV n, ¬pcxGrid x x := by
    intro x
    exact padGrid_irrefl n x
  have budget : 1+(k+slots)+(k+slots).choose 2 = (pairEdges pcxGrid P).card+(b+g) := by
    rw [edgeEq, edgeCount, priceBudget]
    omega
  obtain ⟨X,Y,hX,hY,hCost⟩ := packedQueries (b := b) (k := k+slots) ha pcxGrid
    (fun _ _ h => pcxGridSymm h) noSelf L R S P leftIn rightOut leftApart rightApart across apartP padApart
    (by simp [hP,slots]) budget
  let coord : (Fin d × Fin a) ≃ Fin (d*a) := Fintype.equivOfCardEq (by simp)
  let enc : Words (d*a) → Finset (GridV n) := fun x => X (fun j => x (coord j))
  let ask : Fin (d*a) → Finset (GridV n) := fun i => Y (coord.symm i)
  have cost' (x : Words (d*a)) (i : Fin (d*a)) :
      packPrice pcxGrid (enc x ∪ ask i) = if x i then b else b+g := by
    simpa only [enc,ask,Equiv.apply_symm_apply] using
      hCost (fun j => x (coord j)) (coord.symm i)
  change 4 * tailBound (d*a) B ≤ (d*a)*2^(d*a)
  apply countFromQueries S (packPrice pcxGrid) hg hH send readout enc ask
    (fun x => hX _) (fun i => hY _) cost'
  exact packProtocolGood_exact (b := b) (g := g) S pcxGrid send readout good
