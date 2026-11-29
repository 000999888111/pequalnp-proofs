import PEqualNP.Defs
import Mathlib.Data.Nat.Dist
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

namespace PEqualNP.Outside.L_pcx_663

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
    (hs : s ≤ q*q+1) (hs₀ : 32 ≤ s) (hr : r ≤ s/8) (hh : h < s) :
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
    (hs₀ : 32 ≤ s) (hs : s ≤ (n/16)^2+1) (hr : r ≤ s/8) (hh : h < s) :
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
    A.card = s ∧ (edges A).card = h + (U ∩ W).card := by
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
    rw [H]
    congr 1
    let f := fun i : Fin k => ({x i, y i} : Finset (V n))
    have eqs : edges (X ∪ Y) = (U ∩ W).image f := by
      ext e
      constructor
      · intro hh
        obtain ⟨p,hp,z,hz,hadj,rfl⟩ := edge_pair.mp hh
        rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hz with hz | hz <;> obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp <;> obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
        · exact (xx i j hadj).elim
        · obtain rfl := (mate i j).mp hadj
          exact Finset.mem_image_of_mem f (Finset.mem_inter.mpr ⟨hi,hj⟩)
        · obtain rfl := (mate j i).mp (adj_symm.mp hadj)
          rw [Finset.pair_comm]; exact Finset.mem_image_of_mem f (Finset.mem_inter.mpr ⟨hj,hi⟩)
        · exact (yy i j hadj).elim
      · intro hh
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hh
        exact edge_pair.mpr ⟨_,Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_inter.mp hi).1),_,Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_inter.mp hi).2),(mate i i).mpr rfl,rfl⟩
    rw [eqs]; apply Finset.card_image_of_injective
    intro i j hij
    have hi : x i ∈ f j := hij ▸ (show x i ∈ f i by simp [f])
    rcases (show x i = x j ∨ x i = y j by simpa [f] using hi) with h | h
    · exact hx h
    · exact ((hm j).2.1 (h ▸ (hm i).1)).elim

private abbrev Layer (k r : ℕ) := ↥((Finset.univ : Finset (Fin k)).powersetCard r)
private lemma layer_card {k r : ℕ} (u : Layer k r) : u.val.card = r := (Finset.mem_powersetCard.mp u.property).2
private lemma layer_size (k r : ℕ) : Fintype.card (Layer k r) = k.choose r := by simp [Layer,Finset.card_powersetCard]
private lemma labelBound {k r g M : ℕ} (tag : Layer k r → Fin M)
    (near : ∀ u v, tag u = tag v → r - (u.val ∩ v.val).card < g) :
    k.choose r ≤ M * (Finset.range g).sum (fun j => r.choose j * (k-r).choose j) := by
  classical
  let B := (Finset.range g).sum (fun j => r.choose j * (k-r).choose j)
  have cap (i : Fin M) : (Finset.univ.filter (fun u => tag u = i)).card ≤ B := by
    let F := Finset.univ.filter (fun u => tag u = i)
    change F.card ≤ B
    by_cases h : F.Nonempty
    · obtain ⟨v,hv⟩ := h
      let E := fun j => (v.val.powersetCard j) ×ˢ ((Finset.univ \ v.val).powersetCard j)
      let code := fun u : Layer k r => (v.val \ u.val, u.val \ v.val)
      calc
        F.card ≤ ((Finset.range g).biUnion E).card := by
          apply Finset.card_le_card_of_injOn code
          · intro u hu
            have ht := near v u ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hu).2.symm)
            have c₁ := Finset.card_sdiff_add_card_inter v.val u.val
            have c₂ := Finset.card_sdiff_add_card_inter u.val v.val
            rw [Finset.inter_comm] at c₂
            rw [layer_card] at c₁ c₂
            apply Finset.mem_biUnion.mpr
            refine ⟨(v.val \ u.val).card, Finset.mem_range.mpr (by omega), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,rfl⟩, Finset.mem_powersetCard.mpr ⟨?_,by change (u.val \ v.val).card = _; omega⟩⟩⟩
            intro a ha; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp ha).2⟩
          · intro u hu w hw eq
            have h₁ := congrArg Prod.fst eq
            have h₂ := congrArg Prod.snd eq
            change v.val \ u.val = v.val \ w.val at h₁
            change u.val \ v.val = w.val \ v.val at h₂
            apply Subtype.ext; ext a
            by_cases ha : a ∈ v.val
            · have hh : a ∉ u.val ↔ a ∉ w.val := by simpa [ha] using Finset.ext_iff.mp h₁ a
              tauto
            · have := Finset.ext_iff.mp h₂ a; simpa [ha] using this
        _ ≤ _ := (Finset.card_biUnion_le).trans (by simp [E,B,Finset.card_powersetCard,Finset.card_sdiff_of_subset,layer_card])
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have bound := Finset.card_le_mul_card_image_of_maps_to (f:=tag) (s:=Finset.univ) (t:=Finset.univ) (fun _ _ => Finset.mem_univ _) B (fun i _ => cap i)
  simpa [layer_size,B,Nat.mul_comm] using bound

private lemma gapBound {n s b g M : ℕ} (hs₀ : 32 ≤ s) (hs : s ≤ (n/16)^2)
    (hb₁ : s*(s-1)/2 < b) (hb₂ : b ≤ s*(s+1)/2) (S : Finset (V n))
    (hS₁ : n*n ≤ 3*S.card) (hS₂ : 3*S.card ≤ 2*n*n) (L R : Fin M → Finset (V n) → Prop)
    (H : ∀ X Y : Finset (V n), X ⊆ S → Disjoint S Y →
      (1+(X∪Y).card+(nonEdges (X∪Y)).card ≤ b → ∃ i, L i X ∧ R i Y) ∧
      (b+g ≤ 1+(X∪Y).card+(nonEdges (X∪Y)).card → ¬ ∃ i, L i X ∧ R i Y)) :
    let r := min (s/16) ((n/12)/2)
    (n/12).choose r ≤ M * (Finset.range g).sum (fun j => r.choose j * ((n/12)-r).choose j) := by
  classical
  let r := min (s/16) ((n/12)/2)
  have hmul : s*(s-1)+2*s = s*(s+1) := by rw [Nat.mul_comm 2 s, ← Nat.mul_add]; congr 1; omega
  have hnext : (s+1)*s = s*(s+1) := Nat.mul_comm _ _
  have hrpos : 0 < r := by
    have hn : 24 ≤ n := by
      by_contra! h
      have hn : n/16 ≤ 1 := by omega
      have := Nat.pow_le_pow_left hn 2
      omega
    dsimp [r]; omega
  have hev : ∃ v h : ℕ, s ≤ v ∧ v ≤ s+1 ∧ h < v ∧ 1+v+v*(v-1)/2 = b+r+h := by
    by_cases ha : b+r ≤ 1+s+s*(s-1)/2
    · exact ⟨s,1+s+s*(s-1)/2-(b+r),le_rfl,by omega,by omega,by omega⟩
    · refine ⟨s+1,1+(s+1)+(s+1)*s/2-(b+r),by omega,le_rfl,by omega,?_⟩
      simp only [Nat.add_sub_cancel]; have := min_le_left (s/16) ((n/12)/2); dsimp [r] at *; omega
  obtain ⟨v,h,hv,hv',hh,balance⟩ := hev
  have hr : 2*r-1 ≤ v/8 := by dsimp [r]; omega
  obtain ⟨x,y,D,hx,hy,hm,hD,hE,mates,xx,yy,far⟩ := cut_layout S hS₁ hS₂ (hs₀.trans hv) (show v ≤ (n/16)^2+1 by omega) hr hh
  let X := fun u : Layer (n/12) r => (D ∩ S) ∪ u.val.image x
  let Y := fun w : Layer (n/12) r => (D \ S) ∪ w.val.image y
  have cross (u w : Layer (n/12) r) :
      (r ≤ (u.val ∩ w.val).card → ∃ i, L i (X u) ∧ R i (Y w)) ∧
      (g+(u.val ∩ w.val).card ≤ r → ¬ ∃ i, L i (X u) ∧ R i (Y w)) := by
    have sx : X u ⊆ S := by
      intro p hp; rcases Finset.mem_union.mp hp with hp | hp
      · exact (Finset.mem_inter.mp hp).2
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp; exact (hm i).1
    have sy : Disjoint S (Y w) := by
      apply Finset.disjoint_left.mpr; intro p hp hz; rcases Finset.mem_union.mp hz with hz | hz
      · exact (Finset.mem_sdiff.mp hz).2 hp
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz; exact (hm i).2.1 hp
    have heq : X u ∪ Y w = D ∪ (u.val.image x ∪ w.val.image y) := by ext p; by_cases hp : p ∈ S <;> simp only [X,Y,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff,hp] <;> tauto
    have cert := H (X u) (Y w) sx sy
    rw [heq] at cert
    obtain ⟨hc,he⟩ := induced S D x y hx hy hm (by omega : D.card+2*r=v) hE mates xx yy far u.val w.val (layer_card u) (layer_card w)
    have hp := price_count (D ∪ (u.val.image x ∪ w.val.image y))
    rw [hc,he,Nat.choose_two_right] at hp; rw [hc] at cert
    exact ⟨fun h => cert.1 (by omega),fun h => cert.2 (by omega)⟩
  choose tag ht using fun u => (cross u u).1 (by simp [layer_card])
  apply labelBound tag
  intro u w hw
  by_contra! hn
  have shared : ∃ i, L i (X u) ∧ R i (Y w) := ⟨tag u,(ht u).1,hw ▸ (ht w).2⟩
  have hi := Finset.card_le_card (Finset.inter_subset_left (s₁:=u.val) (s₂:=w.val))
  rw [layer_card] at hi
  exact (cross u w).2 (by omega) shared

end PEqualNP.Outside.L_pcx_663

theorem PEqualNP.Outside.L_pcx_663 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n s b g : ℕ, 32 ≤ s → s ≤ (n / 16)^2 →
  s*(s-1)/2 < b → b ≤ s*(s+1)/2 → 0 < g →
  let V := Fin n × Fin n
  let k := n/12
  let r := min (s/16) (k/2)
  let grid := fun x y : V => Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1
  let E := (Finset.univ : Finset (Finset V)).filter
    (fun e => e.card = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, ¬ grid x y)
  let price := fun A : Finset V => 1 + A.card + (E.filter (fun e => e ⊆ A)).card
  ∀ S : Finset V, n*n ≤ 3*S.card → 3*S.card ≤ 2*n*n →
    ∀ M : ℕ, ∀ L R : Fin M → Finset V → Prop,
      (∀ X Y : Finset V, X ⊆ S → Disjoint S Y →
        (price (X ∪ Y) ≤ b → ∃ i, L i X ∧ R i Y) ∧
        (b+g ≤ price (X ∪ Y) → ¬ ∃ i, L i X ∧ R i Y)) →
      k.choose r ≤ M * ((Finset.range g).sum (fun j => r.choose j * (k-r).choose j))) := by
  intro n s b g hs₀ hs hb₁ hb₂ hg
  dsimp only
  intro S hS₁ hS₂ M L R H
  apply PEqualNP.Outside.L_pcx_663.gapBound hs₀ hs hb₁ hb₂ S hS₁ hS₂ L R
  intro X Y hx hy
  have hh := H X Y hx hy
  unfold PEqualNP.Outside.L_pcx_663.nonEdges PEqualNP.Outside.L_pcx_663.adj
  convert! hh using 1 <;> congr!
