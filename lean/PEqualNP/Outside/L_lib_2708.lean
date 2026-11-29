import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

namespace PEqualNP.Outside.L_lib_2708


private abbrev Pt := Nat × Nat
private abbrev inside (p q : Pt) := p.1 ≤ q.1 ∧ p.2 ≤ q.2

private def cuts (P M : Finset Pt) (f : Pt → Nat) (n : Nat) :=
  insert 1 (((P.image (fun p => f p+1)) ∪ (M.image f)).filter (fun i => i ≤ n))

private def upper (C : Finset Nat) (n s : Nat) :=
  ((Finset.Icc s n).filter (fun v => ∀ k ∈ C, s < k → v < k)).sup id

private theorem upper_le (C : Finset Nat) (n s : Nat) : upper C n s ≤ n := by
  exact Finset.sup_le fun i hi => (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2

private theorem le_upper (C : Finset Nat) {s t n : Nat} (hst : s ≤ t) (ht : t ≤ n)
    (h : ∀ k ∈ C, s < k → t < k) : t ≤ upper C n s :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hst, ht⟩, h⟩)

private theorem upper_lt (C : Finset Nat) {k s n : Nat} (hk : k ∈ C) (hs : s < k) :
    upper C n s < k := by
  apply (Finset.sup_lt_iff (by change 0 < k; omega)).mpr
  exact fun v hv => (Finset.mem_filter.mp hv).2 k hk hs

private theorem containing (C : Finset Nat) (hn : 1 ∈ C) {t n : Nat} (ht : t ∈ Finset.Icc 1 n) :
    ∃ s ∈ C, s ≤ t ∧ t ≤ upper C n s := by
  let B := C.filter (· ≤ t)
  have hB : B.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨hn, (Finset.mem_Icc.mp ht).1⟩⟩
  have hm := Finset.mem_filter.mp (Finset.max'_mem B hB)
  refine ⟨B.max' hB, hm.1, hm.2, le_upper C hm.2 (Finset.mem_Icc.mp ht).2 ?_⟩
  intro k hk hsk
  by_contra! h
  exact (not_lt_of_ge (Finset.le_max' B k (Finset.mem_filter.mpr ⟨hk,h⟩))) hsk

private theorem cuts_card (P M : Finset Pt) (f : Pt → Nat) (n : Nat) :
    (cuts P M f n).card ≤ P.card + M.card + 1 := by
  unfold cuts
  exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right
    ((Finset.card_filter_le ..).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le))) 1)

private theorem free_profile (P M : Finset Pt) (f : Pt → Nat) {n s t : Nat}
    (hst : s ≤ t) (htu : t ≤ upper (cuts P M f n) n s) :
    (∀ p ∈ P, (s ≤ f p ↔ t ≤ f p)) ∧ (∀ m ∈ M, (f m ≤ s ↔ f m ≤ t)) := by
  have ht := htu.trans (upper_le (cuts P M f n) n s)
  constructor
  · intro p hp
    refine ⟨fun h => ?_, fun h => hst.trans h⟩
    by_contra! hh
    have hk : f p + 1 ∈ cuts P M f n := Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp), by omega⟩)
    have := upper_lt (n := n) _ hk (show s < f p + 1 by omega)
    omega
  · intro m hm
    refine ⟨fun h => h.trans hst, fun h => ?_⟩
    by_contra! hh
    have hk : f m ∈ cuts P M f n := Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm), h.trans ht⟩)
    exact (not_lt_of_ge h) (htu.trans_lt (upper_lt _ hk hh))

private def rank (C : Finset Nat) (s : Nat) := (C.filter (· < s)).card

private theorem rank_strict (C : Finset Nat) {a b : Nat} (ha : a ∈ C) (hlt : a < b) :
    rank C a < rank C b := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,
    (Finset.mem_filter.mp h).2.trans hlt⟩, ?_⟩
  intro h
  have me : a ∈ C.filter (· < b) := Finset.mem_filter.mpr ⟨ha,hlt⟩
  rw [← h] at me
  exact (lt_irrefl a) (Finset.mem_filter.mp me).2

private theorem rank_bound (C : Finset Nat) {a : Nat} (ha : a ∈ C) : rank C a < C.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset .., ?_⟩
  intro h
  have : a ∈ C.filter (· < a) := h.symm ▸ ha
  exact (lt_irrefl a) (Finset.mem_filter.mp this).2

private theorem diagonal_bound (X Y : Finset Nat) (S : Finset Pt) (h : Nat)
    (hX : X.card ≤ h+1) (hY : Y.card ≤ h+1) (hS : S ⊆ X ×ˢ Y)
    (hanti : ∀ a ∈ S, ∀ b ∈ S, a.1 < b.1 → ¬ a.2 < b.2) : S.card ≤ 2*h+1 := by
  let code := fun p : Pt => rank X p.1 + (h - rank Y p.2)
  have hmap : Set.MapsTo code (↑S) (↑(Finset.range (2*h+1))) := by
    intro a ha
    have H := Finset.mem_product.mp (hS ha)
    have := rank_bound X H.1
    exact Finset.mem_range.mpr (by dsimp [code]; omega)
  have hinj : (S : Set Pt).InjOn code := by
    intro a ha b hb he
    have A := Finset.mem_product.mp (hS ha)
    have B := Finset.mem_product.mp (hS hb)
    have ba := rank_bound Y A.2
    have bb := rank_bound Y B.2
    dsimp [code] at he
    have drop : ∀ p ∈ S, ∀ q ∈ S, p.1 < q.1 →
        rank X p.1 + (h - rank Y p.2) < rank X q.1 + (h - rank Y q.2) := by
      intro p hp q hq hx
      have P := Finset.mem_product.mp (hS hp)
      have Q := Finset.mem_product.mp (hS hq)
      have rx := rank_strict X P.1 hx
      have hy := le_of_not_gt (hanti p hp q hq hx)
      have ry : rank Y q.2 ≤ rank Y p.2 := by
        obtain hlt | heq := lt_or_eq_of_le hy
        · exact (rank_strict Y Q.2 hlt).le
        · rw [heq]
      omega
    have hx : a.1 = b.1 := by
      rcases lt_trichotomy a.1 b.1 with h | h | h
      · have := drop a ha b hb h; omega
      · exact h
      · have := drop b hb a ha h; omega
    apply Prod.ext hx
    rw [hx] at he
    rcases lt_trichotomy a.2 b.2 with h | h | h
    · have := rank_strict Y A.2 h; omega
    · exact h
    · have := rank_strict Y B.2 h; omega
  simpa using Finset.card_le_card_of_injOn code hmap hinj

private theorem cuts_mem_bound (P M : Finset Pt) (f : Pt → Nat) (n : Nat)
    (hn : 0 < n) (hm : ∀ m ∈ M, 1 ≤ f m) {s : Nat} (hs : s ∈ cuts P M f n) :
    s ∈ Finset.Icc 1 n := by
  simp only [cuts, Finset.mem_insert, Finset.mem_filter, Finset.mem_union,
    Finset.mem_image] at hs
  apply Finset.mem_Icc.mpr
  rcases hs with rfl | ⟨hp|hm', hh⟩
  · omega
  · obtain ⟨p,_,rfl⟩ := hp; omega
  · obtain ⟨m,h,rfl⟩ := hm'; exact ⟨hm _ h,hh⟩

private def region (W H : Nat) (P M : Finset Pt) :=
  ((Finset.Icc 1 W) ×ˢ Finset.Icc 1 H).filter (fun z =>
    (∀ p ∈ P, ¬ inside z p) ∧ (∀ m ∈ M, ¬ inside m z))

private theorem x_profile {W H : Nat} (P M : Finset Pt) {s i : Nat}
    (hs : 1 ≤ s) (hi : s ≤ i) (he : i ≤ upper (cuts P M Prod.fst W) W s) (j : Nat) :
    (i,j) ∈ region W H P M ↔ (s,j) ∈ region W H P M := by
  have hmax := he.trans (upper_le _ _ _)
  obtain ⟨hp,hm⟩ := free_profile P M Prod.fst hi he
  simp only [region, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, inside]
  simp_all only [show 1 ≤ i by omega, show s ≤ W by omega, and_self, true_and]

private theorem y_profile {W H : Nat} (P M : Finset Pt) {s j : Nat}
    (hs : 1 ≤ s) (hj : s ≤ j) (he : j ≤ upper (cuts P M Prod.snd H) H s) (i : Nat) :
    (i,j) ∈ region W H P M ↔ (i,s) ∈ region W H P M := by
  have hmax := he.trans (upper_le _ _ _)
  obtain ⟨hp,hm⟩ := free_profile P M Prod.snd hj he
  simp only [region, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, inside]
  simp_all only [show 1 ≤ j by omega, show s ≤ H by omega, and_self]



private def countIn (R : Finset (Nat × Nat)) (A B : Finset Nat) := ((A ×ˢ B).filter (· ∈ R)).card

private theorem splitX (R : Finset (Nat × Nat)) (A A' B : Finset Nat) (hd : Disjoint A A') :
    countIn R (A ∪ A') B = countIn R A B + countIn R A' B := by
  unfold countIn
  rw [Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.disjoint_product.mpr (Or.inl hd))

private theorem splitY (R : Finset (Nat × Nat)) (A B B' : Finset Nat) (hd : Disjoint B B') :
    countIn R A (B ∪ B') = countIn R A B + countIn R A B' := by
  unfold countIn
  rw [Finset.product_union, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.disjoint_product.mpr (Or.inr hd))

private theorem rectangle_count (R : Finset (Nat × Nat)) (x y : Nat) (hxy : (x,y) ∈ R)
    (A B E F : Finset Nat) (ha : Disjoint A E) (hb : Disjoint B F)
    (hx : ∀ i ∈ E, ∀ j, (i,j) ∈ R ↔ (x,j) ∈ R)
    (hy : ∀ j ∈ F, ∀ i, (i,j) ∈ R ↔ (i,y) ∈ R) :
    countIn R (A ∪ E) (B ∪ F) = countIn R A B +
      E.card * (B.filter (fun j => (x,j) ∈ R)).card +
      F.card * (A.filter (fun i => (i,y) ∈ R)).card + E.card * F.card := by
  have c : (E ×ˢ B).filter (· ∈ R) = E ×ˢ (B.filter (fun j => (x,j) ∈ R)) := by
    ext ⟨i,j⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨fun h => ⟨h.1.1,h.1.2,(hx i h.1.1 j).mp h.2⟩,
      fun h => ⟨⟨h.1,h.2.1⟩,(hx i h.1 j).mpr h.2.2⟩⟩
  have r : (A ×ˢ F).filter (· ∈ R) = (A.filter (fun i => (i,y) ∈ R)) ×ˢ F := by
    ext ⟨i,j⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨fun h => ⟨⟨h.1.1,(hy j h.1.2 i).mp h.2⟩,h.1.2⟩,
      fun h => ⟨⟨h.1.1,h.2⟩,(hy j h.2 i).mpr h.1.2⟩⟩
  have e : (E ×ˢ F).filter (· ∈ R) = E ×ˢ F := by
    apply Finset.filter_eq_self.mpr
    rintro ⟨i,j⟩ hij
    have h := Finset.mem_product.mp hij
    exact (hx i h.1 j).mpr ((hy j h.2 x).mpr hxy)
  rw [splitX _ _ _ _ ha, splitY _ _ _ _ hb, splitY _ _ _ _ hb]
  unfold countIn
  rw [c, r, e, Finset.card_product, Finset.card_product, Finset.card_product,
    Nat.mul_comm (A.filter _).card F.card]
  omega

private theorem count_match (R : Finset (Nat × Nat)) (A B : Finset Nat)
    (p : Nat × Nat → Prop) [DecidablePred p]
    (h : ∀ v ∈ R, (v.1 ∈ A ∧ v.2 ∈ B) ↔ p v) :
    countIn R A B = (R.filter p).card := by
  apply congrArg Finset.card
  ext v
  simp only [Finset.mem_filter, Finset.mem_product]
  exact ⟨fun t => ⟨t.2,(h v t.2).mp t.1⟩, fun t => ⟨(h v t.1).mpr t.2,t.1⟩⟩

private theorem sliceX (R : Finset (Nat × Nat)) (x : Nat) (B : Finset Nat) :
    countIn R {x} B = (B.filter (fun j => (x,j) ∈ R)).card := by
  have e : (({x} : Finset Nat) ×ˢ B).filter (· ∈ R) =
      ({x} : Finset Nat) ×ˢ (B.filter (fun j => (x,j) ∈ R)) := by
    ext ⟨i,j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]; grind
  simp only [countIn,e,Finset.card_product,Finset.card_singleton,one_mul]

private theorem sliceY (R : Finset (Nat × Nat)) (A : Finset Nat) (y : Nat) :
    countIn R A {y} = (A.filter (fun i => (i,y) ∈ R)).card := by
  have e : (A ×ˢ ({y} : Finset Nat)).filter (· ∈ R) =
      (A.filter (fun i => (i,y) ∈ R)) ×ˢ ({y} : Finset Nat) := by
    ext ⟨i,j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    constructor <;> rintro ⟨⟨a,b⟩,c⟩
    · subst j; exact ⟨⟨a,c⟩,rfl⟩
    · subst j; exact ⟨⟨a,rfl⟩,b⟩
  simp only [countIn,e,Finset.card_product,Finset.card_singleton,mul_one]

private def side (up : Bool) (c v : Nat) := if up then c ≤ v else v ≤ c

private instance (up : Bool) (c v : Nat) : Decidable (side up c v) := by
  unfold side; split <;> infer_instance

private def span (up : Bool) (N c : Nat) := (Finset.Icc 1 N).filter (side up c)
private def band (up : Bool) (c z : Nat) := if up then Finset.Ico z c else Finset.Ioc c z
private def distance (up : Bool) (c z : Nat) := if up then c-z else z-c

private theorem span_join (u : Bool) {N s z : Nat} (hs : s ∈ Finset.Icc 1 N)
    (hz : z ∈ Finset.Icc 1 N) (hsz : side u z s) :
    span u N z = span u N s ∪ band u s z := by
  simp only [Finset.mem_Icc] at hs hz
  ext a
  cases u <;> simp [span,band,side] at * <;> omega

private theorem span_disj (u : Bool) (N s z : Nat) : Disjoint (span u N s) (band u s z) := by
  rw [Finset.disjoint_left]
  intro a
  cases u <;> simp [span,band,side] <;> omega

private theorem band_card (u : Bool) (s z : Nat) : (band u s z).card = distance u s z := by
  cases u <;> simp [band,distance]

private def quadrant (u : Bool) (R : Finset (Nat × Nat)) (z : Nat × Nat) :=
  (R.filter (fun p => side u z.1 p.1 ∧ side u z.2 p.2)).card
private def column (u : Bool) (R : Finset (Nat × Nat)) (z : Nat × Nat) :=
  (R.filter (fun p => p.1 = z.1 ∧ side u z.2 p.2)).card
private def line (u : Bool) (R : Finset (Nat × Nat)) (z : Nat × Nat) :=
  (R.filter (fun p => p.2 = z.2 ∧ side u z.1 p.1)).card

private theorem expansion (u : Bool) (W H : Nat) (R : Finset (Nat × Nat))
    (hR : R ⊆ (Finset.Icc 1 W) ×ˢ Finset.Icc 1 H)
    (s z : Nat × Nat) (hs : s ∈ R) (hz : z ∈ R)
    (hzx : side u z.1 s.1) (hzy : side u z.2 s.2)
    (hx : ∀ i ∈ band u s.1 z.1, ∀ j, (i,j) ∈ R ↔ (s.1,j) ∈ R)
    (hy : ∀ j ∈ band u s.2 z.2, ∀ i, (i,j) ∈ R ↔ (i,s.2) ∈ R) :
    quadrant u R z = quadrant u R s +
      distance u s.1 z.1 * column u R s + distance u s.2 z.2 * line u R s +
      distance u s.1 z.1 * distance u s.2 z.2 := by
  have hs' := Finset.mem_product.mp (hR hs)
  have hz' := Finset.mem_product.mp (hR hz)
  have q (p : Nat × Nat) : countIn R (span u W p.1) (span u H p.2) = quadrant u R p := by
    apply count_match
    intro v hv
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp (hR hv)
    simp [span,h1,h2]
  have c : countIn R {s.1} (span u H s.2) = column u R s := by
    apply count_match
    intro v hv
    have h2 := (Finset.mem_product.mp (hR hv)).2
    simp [span,h2]
  have r : countIn R (span u W s.1) {s.2} = line u R s := by
    apply count_match
    intro v hv
    have h1 := (Finset.mem_product.mp (hR hv)).1
    simp [span,h1,and_comm]
  rw [← q z, ← q s, ← c, ← r, sliceX, sliceY,
    span_join u hs'.1 hz'.1 hzx, span_join u hs'.2 hz'.2 hzy,
    rectangle_count R s.1 s.2 hs _ _ _ _ (span_disj ..) (span_disj ..) hx hy,
    band_card, band_card]


end PEqualNP.Outside.L_lib_2708

open PEqualNP.Outside.L_lib_2708

theorem PEqualNP.Outside.L_lib_2708 : let T := Nat × Nat
let leq := fun (p q : T) => p.1 ≤ q.1 ∧ p.2 ≤ q.2
∀ W H : Nat, 0 < W → 0 < H →
  let board := (Finset.Icc 1 W) ×ˢ (Finset.Icc 1 H)
  ∀ P M : Finset T, P ⊆ board → M ⊆ board →
    (∀ u ∈ M, ∀ v ∈ P, ¬ leq u v) →
    let h := P.card+M.card
    let R := board.filter (fun z => (∀ p ∈ P, ¬ leq z p) ∧ (∀ m ∈ M, ¬ leq m z))
    let D := fun (z : T) => (R.filter (fun v => leq v z)).card
    let U := fun (z : T) => (R.filter (fun v => leq z v)).card
    let starts := fun (f : T → Nat) (n : Nat) =>
      insert 1 (((P.image (fun p => f p+1)) ∪ (M.image f)).filter (fun i => i ≤ n))
    let xs := starts Prod.fst W
    let ys := starts Prod.snd H
    let top := fun (C : Finset Nat) (n lo : Nat) =>
      ((Finset.Icc lo n).filter (fun v => ∀ k ∈ C, lo < k → v < k)).sup id
    let hi := fun (s : T) => (top xs W s.1,top ys H s.2)
    let boxes := (xs ×ˢ ys).filter (fun s => s ∈ R)
    let col := fun (s : T) => (R.filter (fun v => v.1 = s.1 ∧ v.2 ≤ s.2)).card
    let row := fun (s : T) => (R.filter (fun v => v.2 = s.2 ∧ v.1 ≤ s.1)).card
    let colUp := fun (s : T) => (R.filter (fun v => v.1 = s.1 ∧ s.2 ≤ v.2)).card
    let rowUp := fun (s : T) => (R.filter (fun v => v.2 = s.2 ∧ s.1 ≤ v.1)).card
    ∀ L : Nat,
      let early := boxes.filter (fun s => L ≤ D s)
      let anchors := early.filter (fun s => ∀ v ∈ early, v.1 = s.1 → s.2 ≤ v.2)
      let crossing := boxes.filter (fun s => D s < L ∧ L ≤ D (hi s))
      anchors.card ≤ h+1 ∧ crossing.card ≤ 2*h+1 ∧
      ∀ G : Nat, ((∃ z ∈ R, L ≤ D z ∧ G ≤ U z) ↔
        (∃ z ∈ anchors, G ≤ U z) ∨
        ∃ s ∈ crossing, ∃ z : T, leq s z ∧ leq z (hi s) ∧
          let e := hi s
          let i := z.1-s.1
          let j := z.2-s.2
          let m := e.1-z.1
          let n := e.2-z.2
          L ≤ D s+i*col s+j*row s+i*j ∧ G ≤ U e+m*colUp e+n*rowUp e+m*n) := by
  intro T leq W H hW hH board P M hP hM hfeasible h R D U starts xs ys top hi boxes
    col row colUp rowUp L early anchors crossing
  have HR : R ⊆ board := Finset.filter_subset .. 
  have hxB {x : Nat} (hx : x ∈ xs) : x ∈ Finset.Icc 1 W :=
    cuts_mem_bound P M Prod.fst W hW (fun m hm => (Finset.mem_Icc.mp
      (Finset.mem_product.mp (hM hm)).1).1) hx
  have hyB {y : Nat} (hy : y ∈ ys) : y ∈ Finset.Icc 1 H :=
    cuts_mem_bound P M Prod.snd H hH (fun m hm => (Finset.mem_Icc.mp
      (Finset.mem_product.mp (hM hm)).2).1) hy
  have lohi {s : T} (hs : s ∈ xs ×ˢ ys) : leq s (hi s) := by
    have xy := Finset.mem_product.mp hs
    exact ⟨le_upper _ le_rfl (Finset.mem_Icc.mp (hxB xy.1)).2 (fun _ _ h => h),
      le_upper _ le_rfl (Finset.mem_Icc.mp (hyB xy.2)).2 (fun _ _ h => h)⟩
  have xprof {s : T} (hs : s ∈ xs ×ˢ ys) {i : Nat} (lo : s.1 ≤ i)
      (up : i ≤ (hi s).1) (j : Nat) : (i,j) ∈ R ↔ (s.1,j) ∈ R :=
    x_profile P M (Finset.mem_Icc.mp (hxB (Finset.mem_product.mp hs).1)).1 lo up j
  have yprof {s : T} (hs : s ∈ xs ×ˢ ys) {j : Nat} (lo : s.2 ≤ j)
      (up : j ≤ (hi s).2) (i : Nat) : (i,j) ∈ R ↔ (i,s.2) ∈ R :=
    y_profile P M (Finset.mem_Icc.mp (hyB (Finset.mem_product.mp hs).2)).1 lo up i
  have cells {s z : T} (hs : s ∈ xs ×ˢ ys) (lo : leq s z) (up : leq z (hi s)) :
      z ∈ R ↔ s ∈ R := (xprof hs lo.1 up.1 z.2).trans (yprof hs lo.2 up.2 s.1)
  have contain {z : T} (hz : z ∈ R) : ∃ s ∈ boxes, leq s z ∧ leq z (hi s) := by
    obtain ⟨zx,zy⟩ := Finset.mem_product.mp (HR hz)
    obtain ⟨x,hx,xl,xu⟩ := containing xs (Finset.mem_insert_self ..) zx
    obtain ⟨y,hy,yl,yu⟩ := containing ys (Finset.mem_insert_self ..) zy
    let s : T := (x,y)
    have hs : s ∈ xs ×ˢ ys := Finset.mem_product.mpr ⟨hx,hy⟩
    have lo : leq s z := ⟨xl,yl⟩
    have up : leq z (hi s) := ⟨xu,yu⟩
    exact ⟨s,Finset.mem_filter.mpr ⟨hs,(cells hs lo up).mp hz⟩,lo,up⟩
  have Dmono {a b : T} (hab : leq a b) : D a ≤ D b := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hr,hl⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hr,hl.1.trans hab.1,hl.2.trans hab.2⟩
  have Uanti {a b : T} (hab : leq a b) : U b ≤ U a := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hr,hl⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hr,hab.1.trans hl.1,hab.2.trans hl.2⟩
  have xsB : xs.card ≤ h+1 := cuts_card P M Prod.fst W
  have ysB : ys.card ≤ h+1 := cuts_card P M Prod.snd H
  have bx {s : T} (hs : s ∈ boxes) : s ∈ xs ×ˢ ys := (Finset.mem_filter.mp hs).1
  have br {s : T} (hs : s ∈ boxes) : s ∈ R := (Finset.mem_filter.mp hs).2
  have eb {s : T} (hs : s ∈ early) : s ∈ boxes := (Finset.mem_filter.mp hs).1
  have an {s : T} (hs : s ∈ anchors) : s ∈ early := (Finset.mem_filter.mp hs).1
  have cb {s : T} (hs : s ∈ crossing) : s ∈ boxes := (Finset.mem_filter.mp hs).1
  constructor
  · apply le_trans _ xsB
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro s hs
      exact (Finset.mem_product.mp (bx (eb (an hs)))).1
    · intro a ha b hb he
      exact Prod.ext he (le_antisymm ((Finset.mem_filter.mp ha).2 b (an hb) he.symm)
        ((Finset.mem_filter.mp hb).2 a (an ha) he))
  constructor
  · apply diagonal_bound xs ys crossing h xsB ysB (fun s hs => bx (cb hs))
    intro a ha b hb hx hy
    have bs := Finset.mem_product.mp (bx (cb hb))
    have hab : leq (hi a) b := ⟨(upper_lt _ bs.1 hx).le,(upper_lt _ bs.2 hy).le⟩
    have hl : L ≤ D (hi a) := (Finset.mem_filter.mp ha).2.2
    exact (not_lt_of_ge (hl.trans (Dmono hab))) (Finset.mem_filter.mp hb).2.1
  have formula {s z : T} (hs : s ∈ boxes) (lo : leq s z) (up : leq z (hi s)) :
      D z = D s + (z.1-s.1)*col s + (z.2-s.2)*row s + (z.1-s.1)*(z.2-s.2) ∧
      U z = U (hi s) + ((hi s).1-z.1)*colUp (hi s) + ((hi s).2-z.2)*rowUp (hi s) +
        ((hi s).1-z.1)*((hi s).2-z.2) := by
    have grid := bx hs
    have endpt := lohi grid
    have hz := (cells grid lo up).mpr (br hs)
    have he := (cells grid endpt (show leq (hi s) (hi s) from ⟨le_rfl,le_rfl⟩)).mpr (br hs)
    constructor
    · apply expansion false W H R HR s z (br hs) hz lo.1 lo.2
      · intro i hi j
        obtain ⟨il,iu⟩ := Finset.mem_Ioc.mp hi
        exact xprof grid il.le (iu.trans up.1) j
      · intro j hj i
        obtain ⟨jl,ju⟩ := Finset.mem_Ioc.mp hj
        exact yprof grid jl.le (ju.trans up.2) i
    · apply expansion true W H R HR (hi s) z he hz up.1 up.2
      · intro i hi j
        obtain ⟨il,iu⟩ := Finset.mem_Ico.mp hi
        exact (xprof grid (lo.1.trans il) iu.le j).trans
          (xprof grid endpt.1 le_rfl j).symm
      · intro j hj i
        obtain ⟨jl,ju⟩ := Finset.mem_Ico.mp hj
        exact (yprof grid (lo.2.trans jl) ju.le i).trans
          (yprof grid endpt.2 le_rfl i).symm
  intro G
  constructor
  · rintro ⟨z,hz,hl,hg⟩
    obtain ⟨s,hs,lo,up⟩ := contain hz
    by_cases hse : L ≤ D s
    · left
      have hse' : s ∈ early := Finset.mem_filter.mpr ⟨hs,hse⟩
      let C := early.filter (fun v => v.1 = s.1)
      have hsC : s ∈ C := Finset.mem_filter.mpr ⟨hse',rfl⟩
      obtain ⟨v,hv,hm⟩ := Finset.exists_min_image C Prod.snd ⟨s,hsC⟩
      obtain ⟨hve,hvx⟩ := Finset.mem_filter.mp hv
      refine ⟨v,Finset.mem_filter.mpr ⟨hve,?_⟩,hg.trans (Uanti ?_)⟩
      · intro w hw h
        exact hm w (Finset.mem_filter.mpr ⟨hw,h.trans hvx⟩)
      · exact ⟨hvx ▸ lo.1,(hm s hsC).trans lo.2⟩
    · right
      have hf := formula hs lo up
      exact ⟨s,Finset.mem_filter.mpr ⟨hs,lt_of_not_ge hse,hl.trans (Dmono up)⟩,
        z,lo,up,hf.1 ▸ hl,hf.2 ▸ hg⟩
  · rintro (⟨z,ha,hg⟩ | ⟨s,hs,z,lo,up,hl,hg⟩)
    · exact ⟨z,br (eb (an ha)),(Finset.mem_filter.mp (an ha)).2,hg⟩
    · have hf := formula (cb hs) lo up
      exact ⟨z,(cells (bx (cb hs)) lo up).mpr (br (cb hs)),hf.1.symm ▸ hl,hf.2.symm ▸ hg⟩
