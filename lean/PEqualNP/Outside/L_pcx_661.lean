import PEqualNP.Defs
import Mathlib.Data.Nat.Dist
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

namespace PEqualNP.Outside.L_pcx_661

abbrev V (n : ℕ) := Fin n × Fin n

def adj {n : ℕ} (x y : V n) : Prop :=
  Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1

lemma adj_symm {n : ℕ} {x y : V n} : adj x y ↔ adj y x := by
  simp only [adj, Nat.dist_comm]

lemma adj_ne {n : ℕ} {x y : V n} (h : adj x y) : x ≠ y := by
  rintro rfl
  simp [adj] at h

def swap {n : ℕ} (o : Bool) : V n ↪ V n where
  toFun p := if o then p.swap else p
  inj' := by
    intro x y h
    cases o <;> simpa using h

lemma swap_inv {n : ℕ} (o : Bool) (p : V n) : swap o (swap o p) = p := by
  cases o <;> cases p <;> rfl

lemma swap_adj {n : ℕ} (o : Bool) (x y : V n) : adj (swap o x) (swap o y) ↔ adj x y := by
  cases o <;> simp [swap, adj, Nat.add_comm]

def Mixed {n : ℕ} (S : Finset (V n)) (a : Fin n) : Prop :=
  (∃ b, (a,b) ∈ S) ∧ ∃ b, (a,b) ∉ S

noncomputable def mixedRows {n : ℕ} (S : Finset (V n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (Mixed S)

lemma occupied_bound {n : ℕ} (S : Finset (V n))
    (h : ∀ a, (∃ b, (a,b) ∈ S) → Mixed S a) :
    S.card ≤ (mixedRows S).card * n := by
  classical
  suffices S ⊆ (mixedRows S) ×ˢ (Finset.univ : Finset (Fin n)) by
    simpa using Finset.card_le_card this
  intro p hp
  exact Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h p.1 ⟨p.2, hp⟩⟩, Finset.mem_univ _⟩

lemma many_mixed {n : ℕ} (S : Finset (V n))
    (h₁ : n*n ≤ 3*S.card) (h₂ : 3*S.card ≤ 2*n*n) :
    ∃ o : Bool, n ≤ 3 * (mixedRows (S.map (swap o))).card := by
  classical
  by_cases hn : n = 0
  · exact ⟨false, by simp [hn]⟩
  have hn' : 0 < n := by omega
  have hfalse : S.map (swap false) = S := by
    ext p
    simp [swap]
  by_cases hfull : ∃ a : Fin n, ∀ b : Fin n, (a,b) ∈ S
  · by_cases hempty : ∃ c : Fin n, ∀ b : Fin n, (c,b) ∉ S
    · obtain ⟨a, ha⟩ := hfull
      obtain ⟨c, hc⟩ := hempty
      have hm : mixedRows (S.map (swap true)) = Finset.univ := by
        ext b
        simp only [mixedRows, Finset.mem_filter_univ, Finset.mem_univ, iff_true]
        have hs (q : V n) : q ∈ S.map (swap true) ↔ q.swap ∈ S := by
          change q ∈ S.map (swap true) ↔ swap true q ∈ S
          conv_lhs => rw [← swap_inv true q]
          exact Finset.mem_map' (swap true)
        exact ⟨⟨a, (hs _).2 (ha b)⟩, ⟨c, fun h => hc b ((hs _).1 h)⟩⟩
      exact ⟨true, by rw [hm, Finset.card_univ, Fintype.card_fin]; omega⟩
    · have hB := occupied_bound Sᶜ (by
        intro a ha
        push Not at hempty
        obtain ⟨b, hb⟩ := hempty a
        exact ⟨ha, ⟨b, by simpa using hb⟩⟩)
      have hc : (mixedRows Sᶜ) = mixedRows S := by
        ext a
        simp [mixedRows, Mixed, and_comm]
      rw [hc, Finset.card_compl, Fintype.card_prod, Fintype.card_fin] at hB
      have hcard : S.card ≤ n*n := by
        simpa using (Finset.card_le_univ S)
      refine ⟨false, ?_⟩
      rw [hfalse]
      have hsum : n*n ≤ S.card + (mixedRows S).card * n := by omega
      exact Nat.le_of_mul_le_mul_right (c := n) (by nlinarith) hn'
  · have hB := occupied_bound S (by
      intro a ha
      refine ⟨ha, ?_⟩
      push Not at hfull
      exact hfull a)
    refine ⟨false, ?_⟩
    rw [hfalse]
    exact Nat.le_of_mul_le_mul_right (c := n) (by nlinarith) hn'

lemma mixed_cross {n : ℕ} {S : Finset (V n)} {a : Fin n} (h : Mixed S a) :
    ∃ u v : Fin n, (a,u) ∈ S ∧ (a,v) ∉ S ∧ adj (a,u) (a,v) := by
  classical
  by_contra! hh
  cases n with
  | zero => exact Fin.elim0 a
  | succ n =>
    have step (i : Fin n) : (a,i.castSucc) ∈ S ↔ (a,i.succ) ∈ S := by
      have he : adj (a,i.castSucc) (a,i.succ) := by
        simp [adj, Nat.dist]
      constructor
      · intro h
        by_contra hn'
        exact hh _ _ h hn' he
      · intro h
        by_contra hn'
        exact hh _ _ h hn' (adj_symm.mp he)
    have same (i : Fin (n+1)) : (a,i) ∈ S ↔ (a,0) ∈ S := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i hi => exact (step i).symm.trans hi
    obtain ⟨⟨u, hu⟩, v, hv⟩ := h
    exact hv ((same v).2 ((same u).1 hu))

def rowClass {n : ℕ} (a : Fin n) : Bool × Fin 2 :=
  (decide (a.val < n/2), ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩)

lemma find_rows {n : ℕ} (S : Finset (V n)) (hm : n ≤ 3 * (mixedRows S).card) :
    ∃ (a : Fin (n/12) ↪ Fin n) (low : Bool),
      (∀ i, Mixed S (a i)) ∧
      (∀ i, (low = true ↔ (a i).val < n/2)) ∧
      (∀ i j, i ≠ j → 2 ≤ Nat.dist (a i).val (a j).val) := by
  classical
  have hmul : (Finset.univ : Finset (Bool × Fin 2)).card * (n/12) ≤ (mixedRows S).card := by
    simp
    omega
  obtain ⟨c, _, hc⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := rowClass) (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty hmul
  obtain ⟨T, hT, hcT⟩ := Finset.exists_subset_card_eq hc
  let a : Fin (n/12) ↪ Fin n := (Finset.equivFinOfCardEq hcT).symm.toEmbedding.trans
    ⟨Subtype.val, Subtype.val_injective⟩
  have ha (i) : a i ∈ T := ((Finset.equivFinOfCardEq hcT).symm i).property
  have key (i) := Finset.mem_filter.mp (hT (ha i))
  refine ⟨a, c.1, fun i => (Finset.mem_filter.mp (key i).1).2, ?_, ?_⟩
  · intro i
    have e := congrArg Prod.fst (key i).2
    simp only [rowClass] at e
    rw [← e, decide_eq_true_eq]
  · intro i j hij
    have e := congrArg (fun z : Bool × Fin 2 => z.2.val) ((key i).2.trans (key j).2.symm)
    have ne : (a i).val ≠ (a j).val := fun eq => hij (a.injective (Fin.ext eq))
    change (a i).val % 2 = (a j).val % 2 at e
    unfold Nat.dist
    omega


abbrev gridDec {n : ℕ} : DecidableRel (@adj n) := fun x y =>
  inferInstanceAs (Decidable (Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1))

def edges {n : ℕ} (A : Finset (V n)) : Finset (Finset (V n)) :=
  letI := @gridDec n
  (A.powersetCard 2).filter (fun e => ∃ x ∈ e, ∃ y ∈ e, adj x y)

lemma mem_edges {n : ℕ} {A e : Finset (V n)} :
    e ∈ edges A ↔ (e ⊆ A ∧ e.card = 2) ∧ ∃ x ∈ e, ∃ y ∈ e, adj x y := by
  simp [edges, Finset.mem_powersetCard]

lemma edge_pair {n : ℕ} {A e : Finset (V n)} :
    e ∈ edges A ↔ ∃ x ∈ A, ∃ y ∈ A, adj x y ∧ e = {x,y} := by
  rw [mem_edges]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, x, hx, y, hy, hxy⟩
    refine ⟨x, hsub hx, y, hsub hy, hxy, ?_⟩
    have hp : ({x,y} : Finset (V n)).card = 2 :=
      Finset.card_eq_two.mpr ⟨x, y, adj_ne hxy, rfl⟩
    apply (Finset.eq_of_subset_of_card_le ?_ (hcard.le.trans hp.ge)).symm
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨⟨by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption, Finset.card_eq_two.mpr ⟨x, y, adj_ne hxy, rfl⟩⟩,
      x, by simp, y, by simp, hxy⟩

lemma edges_empty {n : ℕ} : edges (∅ : Finset (V n)) = ∅ := by
  ext e
  simp [edge_pair]

lemma edges_union {n : ℕ} {A B : Finset (V n)}
    (h : ∀ x ∈ A, ∀ y ∈ B, ¬ adj x y) :
    edges (A ∪ B) = edges A ∪ edges B := by
  ext e
  simp only [Finset.mem_union, edge_pair]
  constructor
  · rintro ⟨x, hx, y, hy, hadj, rfl⟩
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl ⟨x, hx, y, hy, hadj, rfl⟩
    · exact (h x hx y hy hadj).elim
    · exact (h y hy x hx (adj_symm.mp hadj)).elim
    · exact Or.inr ⟨x, hx, y, hy, hadj, rfl⟩
  · rintro (⟨x, hx, y, hy, hadj, rfl⟩ | ⟨x, hx, y, hy, hadj, rfl⟩)
    · exact ⟨x, Or.inl hx, y, Or.inl hy, hadj, rfl⟩
    · exact ⟨x, Or.inr hx, y, Or.inr hy, hadj, rfl⟩

lemma edges_disjoint {n : ℕ} {A B : Finset (V n)} (h : Disjoint A B) :
    Disjoint (edges A) (edges B) := by
  rw [Finset.disjoint_left]
  intro e hA hB
  obtain ⟨⟨_, _⟩, x, hx, _⟩ := mem_edges.mp hA
  exact Finset.disjoint_left.mp h ((mem_edges.mp hA).1.1 hx) ((mem_edges.mp hB).1.1 hx)

lemma card_edges_union {n : ℕ} {A B : Finset (V n)} (hd : Disjoint A B)
    (h : ∀ x ∈ A, ∀ y ∈ B, ¬ adj x y) :
    (edges (A ∪ B)).card = (edges A).card + (edges B).card := by
  rw [edges_union h, Finset.card_union_of_disjoint (edges_disjoint hd)]

def mapFinset {α β : Type} [DecidableEq β] (f : α ↪ β) : Finset α ↪ Finset β :=
  ⟨Finset.map f, Finset.map_injective f⟩

lemma edges_map {m n : ℕ} (f : V m ↪ V n)
    (hf : ∀ x y, adj (f x) (f y) ↔ adj x y) (A : Finset (V m)) :
    edges (A.map f) = (edges A).map (mapFinset f) := by
  ext e
  rw [edge_pair, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    refine ⟨{a,b}, edge_pair.mpr ⟨a, ha, b, hb, (hf _ _).mp hxy, rfl⟩, ?_⟩
    simp [mapFinset]
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := edge_pair.mp hp
    refine ⟨f a, Finset.mem_map_of_mem _ ha, f b, Finset.mem_map_of_mem _ hb, (hf _ _).mpr hab, ?_⟩
    simp [mapFinset]


def tile {n : ℕ} (base q : ℕ) (hn : base + 4*q ≤ n) {i : ℕ} (hi : i < q*q) :
    V 3 ↪ V n where
  toFun a :=
    have hq : 0 < q := Nat.pos_of_ne_zero (fun h => by simp [h] at hi)
    have hr : i / q < q := Nat.div_lt_of_lt_mul hi
    have hc : i % q < q := Nat.mod_lt _ hq
    (⟨base + 4*(i/q) + a.1.val, by have := a.1.isLt; omega⟩,
     ⟨4*(i%q) + a.2.val, by have := a.2.isLt; omega⟩)
  inj' := by
    intro a b h
    have h₁ := congrArg (fun p : V n => p.1.val) h
    have h₂ := congrArg (fun p : V n => p.2.val) h
    change base + 4*(i/q) + a.1.val = base + 4*(i/q) + b.1.val at h₁
    change 4*(i%q) + a.2.val = 4*(i%q) + b.2.val at h₂
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

lemma tile_adj {n base q i : ℕ} (hn : base + 4*q ≤ n) (hi : i < q*q) (a b : V 3) :
    adj (tile base q hn hi a) (tile base q hn hi b) ↔ adj a b := by
  have hadd (c u v : ℕ) : Nat.dist (c+u) (c+v) = Nat.dist u v := by
    unfold Nat.dist
    omega
  simp only [adj]
  change Nat.dist (base + 4*(i/q) + a.1.val) (base + 4*(i/q) + b.1.val) +
    Nat.dist (4*(i%q) + a.2.val) (4*(i%q) + b.2.val) = 1 ↔ _
  rw [hadd, hadd]

lemma tile_rows {n base q i : ℕ} (hn : base + 4*q ≤ n) (hi : i < q*q) (a : V 3) :
    base ≤ (tile base q hn hi a).1.val ∧ (tile base q hn hi a).1.val < base + 4*q := by
  change base ≤ base + 4*(i/q) + a.1.val ∧ base + 4*(i/q) + a.1.val < base + 4*q
  have hr : i / q < q := Nat.div_lt_of_lt_mul hi
  have ha := a.1.isLt
  omega

lemma tile_separated {n base q i j : ℕ} (hn : base + 4*q ≤ n)
    (hi : i < q*q) (hj : j < q*q) (hne : i ≠ j) (a b : V 3) :
    let x := tile base q hn hi a
    let y := tile base q hn hj b
    x ≠ y ∧ ¬ adj x y := by
  have hr₁ := a.1.isLt
  have hr₂ := b.1.isLt
  have hc₁ := a.2.isLt
  have hc₂ := b.2.isLt
  have h : 2 ≤ Nat.dist (base + 4*(i/q) + a.1.val) (base + 4*(j/q) + b.1.val) +
      Nat.dist (4*(i%q) + a.2.val) (4*(j%q) + b.2.val) := by
    by_cases hr : i/q = j/q
    · have hc : i%q ≠ j%q := by
        intro hc
        have hI := Nat.mod_add_div i q
        have hJ := Nat.mod_add_div j q
        rw [hr,hc] at hI
        exact hne (hI.symm.trans hJ)
      unfold Nat.dist
      omega
    · unfold Nat.dist
      omega
  change 2 ≤ Nat.dist (tile base q hn hi a).1.val (tile base q hn hj b).1.val +
    Nat.dist (tile base q hn hi a).2.val (tile base q hn hj b).2.val at h
  constructor
  · intro heq
    simp [heq] at h
  · intro hadj
    unfold adj at hadj
    omega

lemma pack_tiles {n base q : ℕ} (hn : base + 4*q ≤ n) (L : List (Finset (V 3)))
    (i : ℕ) (hi : i + L.length ≤ q*q) :
    ∃ D : Finset (V n),
      D.card = (L.map Finset.card).sum ∧
      (edges D).card = (L.map fun A => (edges A).card).sum ∧
      ∀ p ∈ D, ∃ j, i ≤ j ∧ j < i+L.length ∧
        ∃ (hj : j < q*q) (a : V 3), tile base q hn hj a = p := by
  induction L generalizing i with
  | nil => exact ⟨∅, by simp, by simp [edges_empty], by simp⟩
  | cons A L ih =>
    have hlen : i + 1 + L.length ≤ q*q := by simp at hi; omega
    have hi' : i < q*q := by omega
    obtain ⟨D, hD, hE, hcover⟩ := ih (i+1) hlen
    let F := A.map (tile base q hn hi')
    have sep (u : V n) (hu : u ∈ F) (v : V n) (hv : v ∈ D) : u ≠ v ∧ ¬ adj u v := by
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨j, hj₀, _, hj, b, rfl⟩ := hcover v hv
      exact tile_separated hn hi' hj (by omega) a b
    have hdis : Disjoint F D := Finset.disjoint_left.mpr
      (fun x h₁ h₂ => (sep x h₁ x h₂).1 rfl)
    have hF : (edges F).card = (edges A).card := by
      rw [edges_map _ (tile_adj hn hi'), Finset.card_map]
    refine ⟨F ∪ D, ?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdis, hD, Finset.card_map]
      rfl
    · rw [card_edges_union hdis (fun u hu v hv => (sep u hu v hv).2), hF, hE]
      rfl
    · intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hp
        exact ⟨i, le_rfl, by simp, hi', a, rfl⟩
      · obtain ⟨j, hj₀, hj₁, hj, a, he⟩ := hcover p hp
        exact ⟨j, by omega, by simp; omega, hj, a, he⟩

def square : Finset (V 3) := {(0,0), (0,1), (1,0), (1,1)}

def path (t : ℕ) : Finset (V 3) :=
  match t with
  | 0 => ∅
  | 1 => {(0,0), (0,1)}
  | 2 => {(0,0), (0,1), (0,2)}
  | _ => {(0,0), (0,1), (0,2), (1,2)}

def dot : Finset (V 3) := {(0,0)}

lemma block_stats :
    (Finset.univ : Finset (V 3)).card = 9 ∧
    (edges (Finset.univ : Finset (V 3))).card = 12 ∧
    square.card = 4 ∧ (edges square).card = 4 ∧
    dot.card = 1 ∧ (edges dot).card = 0 := by
  decide +kernel

lemma path_stats {t : ℕ} (ht : t < 4) :
    (path t).card = (if t = 0 then 0 else t+1) ∧ (edges (path t)).card = t := by
  interval_cases t <;> decide +kernel

lemma budget_packing {n base q s r h : ℕ} (hn : base + 4*q ≤ n)
    (hs : s ≤ q*q) (hs₀ : 32 ≤ s) (hr : r ≤ s/8) (hh : h < s) :
    ∃ D : Finset (V n),
      D.card + r + 1 = s ∧ (edges D).card = h ∧
      ∀ p ∈ D, base ≤ p.1.val ∧ p.1.val < base + 4*q := by
  let a := h / 12
  let c := (h % 12) / 4
  let t := h % 4
  let d := if t = 0 then 0 else t+1
  let p := s-r-1-(9*a+4*c+d)
  have ht : t < 4 := by dsimp [t]; omega
  have hc : c ≤ 2 := by dsimp [c]; omega
  have heq : 12*a+4*c+t = h := by dsimp [a,c,t]; omega
  have hd₂ : d ≤ t+1 := by dsimp [d]; split <;> omega
  have enough : 9*a+4*c+d+r+1 ≤ s := by omega
  have hp : 9*a+4*c+d+p+r+1 = s := by dsimp [p]; omega
  let L : List (Finset (V 3)) := List.replicate a Finset.univ ++
    List.replicate c square ++ (if t = 0 then [] else [path t]) ++ List.replicate p dot
  obtain ⟨hb₁, hb₂, hb₃, hb₄, hb₅, hb₆⟩ := block_stats
  obtain ⟨ht₁, ht₂⟩ := path_stats ht
  have hlen : L.length ≤ q*q := by
    dsimp [L]
    by_cases hz : t = 0
    · simp [hz]
      omega
    · have hd : d = t+1 := by simp [d, hz]
      simp [hz]
      omega
  have hverts : (L.map Finset.card).sum = 9*a+4*c+d+p := by
    by_cases hz : t = 0 <;>
      simp [L, hz, d, hb₁, hb₃, hb₅, ht₁, Nat.mul_comm] <;> omega
  have hedges : (L.map fun A => (edges A).card).sum = h := by
    by_cases hz : t = 0 <;> simp [L, hz, hb₂, hb₄, hb₆, ht₂, Nat.mul_comm] <;> omega
  obtain ⟨D, hD, hE, hcover⟩ := pack_tiles hn L 0 (by simpa using hlen)
  refine ⟨D, by omega, hE.trans hedges, ?_⟩
  intro v hv
  obtain ⟨j, _, _, hj, w, rfl⟩ := hcover v hv
  exact tile_rows hn hj w


lemma far_rows {n : ℕ} {p q : V n} (h : 2 ≤ Nat.dist p.1.val q.1.val) :
    p ≠ q ∧ ¬ adj p q := by
  constructor
  · intro he
    simp [he] at h
  · unfold adj
    omega

lemma cut_layout {n s r h : ℕ} (S : Finset (V n))
    (h₁ : n*n ≤ 3*S.card) (h₂ : 3*S.card ≤ 2*n*n)
    (hs₀ : 32 ≤ s) (hs : s ≤ (n/16)^2) (hr : r ≤ s/8) (hh : h < s) :
    ∃ (x y : Fin (n/12) → V n) (D : Finset (V n)),
      Function.Injective x ∧ Function.Injective y ∧
      (∀ i, x i ∈ S ∧ y i ∉ S ∧ x i ∉ D ∧ y i ∉ D) ∧
      D.card + r + 1 = s ∧ (edges D).card = h ∧
      (∀ i j, adj (x i) (y j) ↔ i = j) ∧
      (∀ i j, ¬ adj (x i) (x j)) ∧ (∀ i j, ¬ adj (y i) (y j)) ∧
      (∀ p ∈ D, ∀ i, ¬ adj p (x i) ∧ ¬ adj p (y i)) := by
  classical
  obtain ⟨o, ho⟩ := many_mixed S h₁ h₂
  obtain ⟨a, low, ha, halves, spaced⟩ := find_rows _ ho
  choose u v hu hv huv using fun i => mixed_cross (ha i)
  let X (i : Fin (n/12)) : V n := (a i, u i)
  let Y (i : Fin (n/12)) : V n := (a i, v i)
  let base := if low then n - n/4 else 0
  have hn : 16 ≤ n := by
    by_contra! hn
    have hzero : n/16 = 0 := by omega
    simp [hzero] at hs
    omega
  have hbase : base + 4*(n/16) ≤ n := by
    dsimp [base]
    split <;> omega
  obtain ⟨D, hD, hE, band⟩ := budget_packing hbase (by simpa [pow_two] using hs) hs₀ hr hh
  have gap (p : V n) (hp : p ∈ D) (i : Fin (n/12)) :
      2 ≤ Nat.dist p.1.val (a i).val := by
    have hband := band p hp
    have hhalf := halves i
    unfold Nat.dist
    cases hl : low
    · simp [base, hl] at hband
      simp [hl] at hhalf
      omega
    · simp [base, hl] at hband
      simp [hl] at hhalf
      omega
  have hx (i) : X i ∈ S.map (swap o) := hu i
  have hy (i) : Y i ∉ S.map (swap o) := hv i
  have hback (p : V n) : swap o p ∈ S ↔ p ∈ S.map (swap o) := by
    conv_rhs => rw [← swap_inv o p]
    exact (Finset.mem_map' (swap o)).symm
  refine ⟨fun i => swap o (X i), fun i => swap o (Y i), D.map (swap o), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact a.injective (congrArg Prod.fst ((swap o).injective hij))
  · intro i j hij
    exact a.injective (congrArg Prod.fst ((swap o).injective hij))
  · intro i
    refine ⟨(hback _).mpr (hx i), fun h => hy i ((hback _).mp h), ?_, ?_⟩
    · rw [Finset.mem_map']
      intro hp
      exact (far_rows (gap (X i) hp i)).1 (rfl : X i = X i)
    · rw [Finset.mem_map']
      intro hp
      exact (far_rows (gap (Y i) hp i)).1 (rfl : Y i = Y i)
  · simpa using hD
  · rw [edges_map _ (swap_adj o), Finset.card_map]
    exact hE
  · intro i j
    rw [swap_adj]
    constructor
    · intro h
      by_contra hne
      exact (far_rows (spaced i j hne)).2 h
    · rintro rfl
      exact huv i
  · intro i j
    rw [swap_adj]
    by_cases h : i = j
    · subst j
      exact fun he => adj_ne he rfl
    · exact (far_rows (spaced i j h)).2
  · intro i j
    rw [swap_adj]
    by_cases h : i = j
    · subst j
      exact fun he => adj_ne he rfl
    · exact (far_rows (spaced i j h)).2
  · intro p hp i
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hp
    rw [swap_adj, swap_adj]
    exact ⟨(far_rows (gap w hw i)).2, (far_rows (gap w hw i)).2⟩

lemma edges_insert {n : ℕ} (a : V n) (B : Finset (V n)) :
    letI := @gridDec n
    edges (insert a B) = edges B ∪ (B.filter (adj a)).image (fun x => {a,x}) := by
  ext e
  simp only [Finset.mem_union, edge_pair, Finset.mem_image, Finset.mem_filter,
    Finset.mem_insert]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (adj_ne hxy rfl).elim
    · exact Or.inr ⟨y, ⟨hy, hxy⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨hx, adj_symm.mp hxy⟩, Finset.pair_comm _ _⟩
    · exact Or.inl ⟨x, hx, y, hy, hxy, rfl⟩
  · rintro (⟨x, hx, y, hy, hxy, rfl⟩ | ⟨y, ⟨hy, hay⟩, rfl⟩)
    · exact ⟨x, Or.inr hx, y, Or.inr hy, hxy, rfl⟩
    · exact ⟨a, Or.inl rfl, y, Or.inr hy, hay, rfl⟩

noncomputable def nonEdges {n : ℕ} (A : Finset (V n)) : Finset (Finset (V n)) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  (Finset.univ.filter (fun e => e.card = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, ¬ adj x y)).filter
    (fun e => e ⊆ A)

lemma price_count {n : ℕ} (A : Finset (V n)) :
    (nonEdges A).card + (edges A).card = A.card.choose 2 := by
  let _ : ∀ p : Prop, Decidable p := Classical.propDecidable
  let P : Finset (Finset (V n)) := A.powersetCard 2
  let edge (e : Finset (V n)) := ∃ x ∈ e, ∃ y ∈ e, adj x y
  have he : P.filter edge = edges A := by
    ext e
    simp [P, edge, mem_edges, Finset.mem_powersetCard]
  have hn : P.filter (fun e => ¬ edge e) = nonEdges A := by
    ext e
    simp only [P, edge, nonEdges, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_univ,
      true_and]
    push Not
    tauto
  have hcount := Finset.card_filter_add_card_filter_not (s := P) edge
  rw [he, hn, Finset.card_powersetCard] at hcount
  rw [Nat.add_comm]
  exact hcount


private lemma induced {n k r h s : ℕ} (S D : Finset (V n)) (x y : Fin k → V n)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hm : ∀ i, x i ∈ S ∧ y i ∉ S ∧ x i ∉ D ∧ y i ∉ D)
    (hc : D.card + 2*r = s) (he : (edges D).card = h)
    (mate : ∀ i j, adj (x i) (y j) ↔ i = j)
    (xx : ∀ i j, ¬ adj (x i) (x j)) (yy : ∀ i j, ¬ adj (y i) (y j))
    (far : ∀ p ∈ D, ∀ i, ¬ adj p (x i) ∧ ¬ adj p (y i))
    (U W : Finset (Fin k)) (hU : U.card = r) (hW : W.card = r) :
    let A := D ∪ (U.image x ∪ W.image y)
    A.card = s ∧ ((edges A).card ≤ h ↔ Disjoint U W) := by
  classical
  let X := U.image x
  let Y := W.image y
  have dXY : Disjoint X Y := by
    apply Finset.disjoint_left.mpr; intro v hv hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hw
    exact (hm j).2.1 (hj ▸ (hm i).1)
  have dD : Disjoint D (X ∪ Y) := by
    apply Finset.disjoint_left.mpr; intro v hv h
    rcases Finset.mem_union.mp h with h | h <;> obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    · exact (hm i).2.2.1 hv
    · exact (hm i).2.2.2 hv
  constructor
  · rw [Finset.card_union_of_disjoint dD, Finset.card_union_of_disjoint dXY, Finset.card_image_of_injective _ hx, Finset.card_image_of_injective _ hy, hU,hW]; omega
  · have H : (edges (D ∪ (X ∪ Y))).card = h + (edges (X ∪ Y)).card := by
      rw [card_edges_union dD, he]; intro p hp z hz
      rcases Finset.mem_union.mp hz with h | h <;> obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      · exact (far p hp i).1
      · exact (far p hp i).2
    rw [H]; constructor
    · intro hle; apply Finset.disjoint_left.mpr; intro i hi hj
      have hh : ({x i,y i} : Finset (V n)) ∈ edges (X ∪ Y) := edge_pair.mpr ⟨_,Finset.mem_union_left _ (Finset.mem_image_of_mem x hi),_,Finset.mem_union_right _ (Finset.mem_image_of_mem y hj),(mate i i).mpr rfl,rfl⟩
      have := Finset.card_pos.mpr ⟨_,hh⟩; omega
    · intro dis
      have nil : edges (X∪Y) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr; intro e hh
        obtain ⟨p,hp,z,hz,hadj,_⟩ := edge_pair.mp hh
        rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hz with hz | hz <;> obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp <;> obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
        · exact xx i j hadj
        · exact Finset.disjoint_left.mp dis hi ((mate i j).mp hadj ▸ hj)
        · exact Finset.disjoint_left.mp dis hj ((mate j i).mp (adj_symm.mp hadj) ▸ hi)
        · exact yy i j hadj
      simp [nil]

private abbrev Layer (k r : ℕ) := ↥((Finset.univ : Finset (Fin k)).powersetCard r)
private lemma layer_card {k r : ℕ} (u : Layer k r) : u.val.card = r := (Finset.mem_powersetCard.mp u.property).2
private lemma layer_size (k r : ℕ) : Fintype.card (Layer k r) = k.choose r := by simp [Layer,Finset.card_powersetCard]
private lemma disj_kernel {k r : ℕ} (hkr : 2*r ≤ k) (f : Layer k r → ℚ)
    (hf : ∀ T : Layer k r, (∑ u, if Disjoint T.val u.val then f u else 0) = 0) : ∀ u, f u = 0 := by
  classical
  let av := fun T : Finset (Fin k) => ∑ u : Layer k r, if Disjoint T u.val then f u else 0
  have down (m : ℕ) : ∀ T : Finset (Fin k), T.card + m = r → av T = 0 := by
    induction m with
    | zero => intro T h; exact hf ⟨T,Finset.mem_powersetCard.mpr ⟨T.subset_univ,by omega⟩⟩
    | succ m ih =>
      intro T hT
      let Q := Finset.univ \ T
      have hh : ∑ i ∈ Q, av (insert i T) = 0 := Finset.sum_eq_zero fun i hi => ih _ (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hi).2]; omega)
      unfold av at hh; rw [Finset.sum_comm] at hh
      have one (u : Layer k r) : (∑ i ∈ Q, if Disjoint (insert i T) u.val then f u else 0) = (k-r-T.card : ℕ) * (if Disjoint T u.val then f u else 0 : ℚ) := by
        simp only [Finset.disjoint_insert_left]
        by_cases hd : Disjoint T u.val
        · simp only [hd, and_true, ite_true, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have he : Q.filter (fun i => i ∉ u.val) = Finset.univ \ (T ∪ u.val) := by ext i; simp [Q, not_or]
          rw [he,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_union_of_disjoint hd,layer_card,Finset.card_univ,Fintype.card_fin]; congr 2; omega
        · simp [hd]
      simp_rw [one] at hh; rw [← Finset.mul_sum] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast (show k-r-T.card ≠ 0 by omega))
  let mass := fun (J T : Finset (Fin k)) => ∑ u : Layer k r, if J ⊆ u.val ∧ Disjoint T u.val then f u else 0
  have allzero (J : Finset (Fin k)) : ∀ T : Finset (Fin k), J.card + T.card ≤ r → mass J T = 0 := by
    induction J using Finset.induction_on with
    | empty => intro T ht; simpa [mass,av] using down (r-T.card) T (by simp at ht; omega)
    | @insert i J hi ih =>
      intro T hT; rw [Finset.card_insert_of_notMem hi] at hT
      have h1 := ih T (by omega)
      have h2 := ih (insert i T) (by have := Finset.card_insert_le i T; omega)
      have hsplit : mass (insert i J) T + mass J (insert i T) = mass J T := by
        unfold mass; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro u _
        by_cases ha : i ∈ u.val <;> simp [Finset.disjoint_insert_left,Finset.insert_subset_iff,ha]
      linarith
  intro u
  have h := allzero u.val ∅ (by simp [layer_card]); simp only [mass, Finset.disjoint_empty_left, and_true] at h
  have he (v : Layer k r) : u.val ⊆ v.val ↔ u = v := by
    constructor
    · intro huv; exact Subtype.ext (Finset.eq_of_subset_of_card_le huv (by rw [layer_card,layer_card]))
    · rintro rfl; rfl
  simpa [he] using h

private def feats (M d : ℕ) := (Finset.range d).biUnion (fun j => (Finset.univ : Finset (Fin M)).powersetCard (j+1))
private lemma feat_mem {M d : ℕ} (a : Finset (Fin M)) : a ∈ feats M d ↔ 0 < a.card ∧ a.card ≤ d := by
  simp only [feats, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨j,hj,h⟩; omega
  · intro h; exact ⟨a.card-1,by omega,by omega⟩
private lemma rank_cert {k r M d : ℕ} (hkr : 2*r ≤ k) (L R : Layer k r → Finset (Fin M))
    (H : ∀ u v, (Disjoint u.val v.val ↔ (L u ∩ R v).Nonempty) ∧ (L u ∩ R v).card ≤ d) :
    k.choose r ≤ (Finset.range d).sum (fun j => M.choose (j+1)) := by
  classical
  let F := feats M d
  let X := Layer k r
  let J := ↥F
  let A : (X → ℚ) →ₗ[ℚ] (J → ℚ) := {
    toFun f j := ∑ u, if j.val ⊆ L u then f u else 0
    map_add' f g := by funext j; simp only [Pi.add_apply, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro u _; split <;> simp
    map_smul' c f := by funext j; simp only [Pi.smul_apply, RingHom.id_apply,smul_eq_mul,Finset.mul_sum,mul_ite,mul_zero] }
  have column (u v : X) : (∑ j : J, if j.val ⊆ L u ∧ j.val ⊆ R v then (-1 : ℚ)^j.val.card else 0) = if Disjoint u.val v.val then -1 else 0 := by
    let Z := L u ∩ R v
    let p := fun j : Finset (Fin M) => j ⊆ L u ∧ j ⊆ R v
    have he : F.filter p = Z.powerset.erase ∅ := by
      ext j; simp only [F,Finset.mem_filter,feat_mem,Finset.mem_erase,Finset.mem_powerset,p, ← Finset.subset_inter_iff]; change _ ↔ j ≠ ∅ ∧ j ⊆ Z
      constructor
      · rintro ⟨⟨hp,_⟩,hs⟩; exact ⟨Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp hp),hs⟩
      · rintro ⟨hn,hs⟩; exact ⟨⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hn), (Finset.card_le_card hs).trans (H u v).2⟩,hs⟩
    have rem := Finset.sum_erase_add (s:=Z.powerset) (fun j => (-1 : ℚ)^j.card) (Finset.empty_mem_powerset Z)
    have tot : (∑ j ∈ Z.powerset, (-1 : ℚ)^j.card) = if Z = ∅ then 1 else 0 := by
      exact_mod_cast Finset.sum_powerset_neg_one_pow_card (x:=Z)
    have ht : (∑ j : J, if j.val ⊆ L u ∧ j.val ⊆ R v then (-1 : ℚ)^j.val.card else 0) = ∑ j ∈ F.filter p, (-1 : ℚ)^j.card := by
      rw [Finset.sum_filter]; exact Finset.sum_attach F (fun j => if p j then (-1 : ℚ)^j.card else 0)
    rw [ht,he]; rw [tot] at rem; simp only [Finset.card_empty,pow_zero] at rem
    by_cases h : Disjoint u.val v.val
    · have hne : Z ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ((H u v).1.mp h); simp [h,hne] at rem ⊢; linarith
    · have hz : Z = ∅ := by simpa [Finset.nonempty_iff_ne_empty] using (mt (H u v).1.mpr h)
      simp [h,hz]
  have inj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf; funext u; apply disj_kernel hkr f _ u
    intro v
    have zero (j : J) : (∑ w : X, if j.val ⊆ L w then f w else 0) = 0 := congrFun hf (j : J)
    have sum0 : (∑ j : J, (if j.val ⊆ R v then (-1 : ℚ)^j.val.card else 0) * ∑ w : X, if j.val ⊆ L w then f w else 0) = 0 := by simp [zero]
    simp only [Finset.mul_sum] at sum0; rw [Finset.sum_comm] at sum0
    have row (w : X) : (∑ j : J, (if j.val ⊆ R v then (-1 : ℚ)^j.val.card else 0) * (if j.val ⊆ L w then f w else 0)) = (if Disjoint w.val v.val then -1 else 0) * f w := by
      rw [← column,Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _
      by_cases h1 : j.val ⊆ R v <;> by_cases h2 : j.val ⊆ L w <;> simp [h1,h2]
    simp_rw [row] at sum0
    have he w : (if Disjoint (w : X).val v.val then (-1:ℚ) else 0)*f w = -(if Disjoint v.val w.val then f w else 0) := by by_cases h : Disjoint v.val w.val <;> simp [disjoint_comm (a:=w.val),h]
    simp_rw [he] at sum0; simpa only [Finset.sum_neg_distrib,neg_eq_zero] using sum0
  have hd := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_pi, X, J, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,Fintype.card_fin] at hd
  apply hd.trans; apply le_trans (Finset.card_biUnion_le); simp

private lemma fool_cert {k r M d : ℕ} (hkr : 2*r ≤ k) (L R : Layer k r → Finset (Fin M))
    (H : ∀ u v, (Disjoint u.val v.val ↔ (L u ∩ R v).Nonempty) ∧ (L u ∩ R v).card ≤ d) : (2*r).choose r ≤ M := by
  classical
  let emb : Fin (2*r) ↪ Fin k := Fin.castLEEmb hkr
  let left (u : Layer (2*r) r) : Layer k r := ⟨u.val.map emb, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [layer_card]⟩⟩
  let right (u : Layer (2*r) r) : Layer k r := ⟨(Finset.univ \ u.val).map emb, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [Finset.card_sdiff_of_subset,layer_card]; omega⟩⟩
  have dis (u v : Layer (2*r) r) : Disjoint (left u).val (right v).val ↔ u = v := by
    change Disjoint (u.val.map emb) ((Finset.univ \ v.val).map emb) ↔ _
    rw [Finset.disjoint_map,Finset.disjoint_left]; constructor
    · intro h; apply Subtype.ext; apply Finset.eq_of_subset_of_card_le _ (by rw [layer_card,layer_card])
      intro i hi; by_contra hn; exact h hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩)
    · rintro rfl i hi hh; exact (Finset.mem_sdiff.mp hh).2 hi
  choose tag ht using fun u => (H (left u) (right u)).1.mp ((dis u u).mpr rfl)
  have inj : Function.Injective tag := by
    intro u v he; apply (dis u v).mp; apply (H _ _).1.mpr
    exact ⟨tag u,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (ht u)).1,he ▸ (Finset.mem_inter.mp (ht v)).2⟩⟩
  simpa only [layer_size,Fintype.card_fin] using Fintype.card_le_of_injective tag inj

private lemma main_bound {n s b M d : ℕ} (hs₀ : 32 ≤ s) (hs : s ≤ (n/16)^2)
    (hb₁ : s*(s-1)/2 < b) (hb₂ : b ≤ s*(s+1)/2) (S : Finset (V n))
    (hS₁ : n*n ≤ 3*S.card) (hS₂ : 3*S.card ≤ 2*n*n) (L R : Fin M → Finset (V n) → Prop)
    (H : ∀ X Y : Finset (V n), X ⊆ S → Disjoint S Y →
      let z := @Finset.filter (Fin M) (fun i => L i X ∧ R i Y) (fun _ => Classical.propDecidable _) Finset.univ
      (b < 1+(X∪Y).card+(nonEdges (X∪Y)).card ↔ z.Nonempty) ∧ z.card ≤ d) :
    let r := min (s/16) ((n/12)/2)
    (2*r).choose r ≤ M ∧ (n/12).choose r ≤ (Finset.range d).sum (fun j => M.choose (j+1)) := by
  classical
  let r := min (s/16) ((n/12)/2)
  let h := s*(s+1)/2-b
  have hmul : s*(s-1)+2*s = s*(s+1) := by rw [Nat.mul_comm 2 s, ← Nat.mul_add]; congr 1; omega
  have htri : s*(s+1)/2 = s*(s-1)/2 + s := by omega
  have hh : h < s := by dsimp [h]; omega
  have hrk : 2*r ≤ n/12 := by dsimp [r]; omega
  have hr : 2*r-1 ≤ s/8 := by dsimp [r]; omega
  have hrpos : 0 < r := by
    have hn : 24 ≤ n := by
      by_contra! h
      have hn : n/16 ≤ 1 := by omega
      have := Nat.pow_le_pow_left hn 2
      omega
    dsimp [r]; omega
  obtain ⟨x,y,D,hx,hy,hm,hD,hE,mates,xx,yy,far⟩ := cut_layout S hS₁ hS₂ hs₀ hs hr hh
  let X := fun u : Layer (n/12) r => (D ∩ S) ∪ u.val.image x
  let Y := fun v : Layer (n/12) r => (D \ S) ∪ v.val.image y
  let ls := fun u => Finset.univ.filter (fun i => L i (X u))
  let rs := fun v => Finset.univ.filter (fun i => R i (Y v))
  have main (u v) : (Disjoint u.val v.val ↔ (ls u ∩ rs v).Nonempty) ∧ (ls u ∩ rs v).card ≤ d := by
    have sx : X u ⊆ S := by
      intro p hp; rcases Finset.mem_union.mp hp with hp | hp
      · exact (Finset.mem_inter.mp hp).2
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp; exact (hm i).1
    have sy : Disjoint S (Y v) := by
      apply Finset.disjoint_left.mpr; intro p hp hz; rcases Finset.mem_union.mp hz with hz | hz
      · exact (Finset.mem_sdiff.mp hz).2 hp
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz; exact (hm i).2.1 hp
    have heq : X u ∪ Y v = D ∪ (u.val.image x ∪ v.val.image y) := by ext p; by_cases hp : p ∈ S <;> simp only [X,Y,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff,hp] <;> tauto
    have hc := H (X u) (Y v) sx sy
    have hz : @Finset.filter (Fin M) (fun i => L i (X u) ∧ R i (Y v)) (fun _ => Classical.propDecidable _) Finset.univ = ls u ∩ rs v := by ext i; simp [ls,rs]
    dsimp only at hc; rw [hz] at hc
    refine ⟨Iff.trans ?_ hc.1,hc.2⟩
    rw [heq]; obtain ⟨hcard,hiff⟩ := induced S D x y hx hy hm (by omega : D.card+2*r=s) hE mates xx yy far u.val v.val (layer_card u) (layer_card v)
    rw [← hiff, hcard]; have hc2 := price_count (D ∪ (u.val.image x ∪ v.val.image y)); rw [hcard,Nat.choose_two_right] at hc2; dsimp [h]; omega
  exact ⟨fool_cert hrk ls rs main, rank_cert hrk ls rs main⟩

end PEqualNP.Outside.L_pcx_661

theorem PEqualNP.Outside.L_pcx_661 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n s b : ℕ, 32 ≤ s → s ≤ (n / 16)^2 →
  s*(s-1)/2 < b → b ≤ s*(s+1)/2 →
  let V := Fin n × Fin n
  let k := n/12
  let r := min (s/16) (k/2)
  let grid := fun x y : V => Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1
  let E := (Finset.univ : Finset (Finset V)).filter
    (fun e => e.card = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, ¬ grid x y)
  let price := fun A : Finset V => 1 + A.card + (E.filter (fun e => e ⊆ A)).card
  ∀ S : Finset V, n*n ≤ 3*S.card → 3*S.card ≤ 2*n*n →
    ∀ M d : ℕ, ∀ L R : Fin M → Finset V → Prop,
      (∀ X Y : Finset V, X ⊆ S → Disjoint S Y →
        let z := ((Finset.univ : Finset (Fin M)).filter (fun i => L i X ∧ R i Y)).card
        (b < price (X ∪ Y) ↔ 0 < z) ∧ z ≤ d) →
      (2*r).choose r ≤ M ∧
        k.choose r ≤ (Finset.range d).sum (fun j => M.choose (j+1))) := by
  intro n s b hs₀ hs hb₁ hb₂
  dsimp only
  intro S hS₁ hS₂ M d L R H
  apply PEqualNP.Outside.L_pcx_661.main_bound hs₀ hs hb₁ hb₂ S hS₁ hS₂ L R
  intro X Y hx hy
  have hh := H X Y hx hy
  dsimp only at hh ⊢
  rw [← Finset.card_pos]
  unfold PEqualNP.Outside.L_pcx_661.nonEdges PEqualNP.Outside.L_pcx_661.adj
  convert! hh using 1 <;> congr!
