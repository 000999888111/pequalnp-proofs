import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61172_aux

private def fwStep {P : Type*} (M : P → P → Nat) (k : P) : P → P → Nat :=
  fun i j => min (M i j) (M i k + M k j)

private def fwClose {P : Type*} (ks : List P) (M₀ : P → P → Nat) : P → P → Nat :=
  ks.foldl fwStep M₀

private lemma fwClose_le {P : Type*} (ks : List P) (M₀ : P → P → Nat) (i j : P) :
    fwClose ks M₀ i j ≤ M₀ i j := by
  induction ks generalizing M₀ with
  | nil => exact le_rfl
  | cons k ks ih => exact (ih (fwStep M₀ k)).trans (Nat.min_le_left _ _)

private lemma fwClose_symm {P : Type*} (ks : List P) (M₀ : P → P → Nat)
    (hsym : ∀ a b, M₀ a b = M₀ b a) (i j : P) :
    fwClose ks M₀ i j = fwClose ks M₀ j i := by
  induction ks generalizing M₀ with
  | nil => exact hsym i j
  | cons k ks ih =>
    apply ih
    intro a b
    dsimp only [fwStep]
    rw [hsym a b, hsym a k, hsym k b, Nat.add_comm]

private lemma fwClose_tri_aux {P : Type*} (ks : List P) (M₀ : P → P → Nat) (S : P → Prop)
    (hS : ∀ m, S m → ∀ i j, M₀ i j ≤ M₀ i m + M₀ m j) :
    ∀ m, (S m ∨ m ∈ ks) → ∀ i j, fwClose ks M₀ i j ≤ fwClose ks M₀ i m + fwClose ks M₀ m j := by
  induction ks generalizing M₀ S with
  | nil =>
    intro m hm i j
    rcases hm with hm | hm
    · exact hS m hm i j
    · cases hm
  | cons k ks ih =>
    have hStep : ∀ m, (S m ∨ m = k) → ∀ i j,
        fwStep M₀ k i j ≤ fwStep M₀ k i m + fwStep M₀ k m j := by
      intro m hm i j
      rcases hm with hm | rfl
      · have hij := hS m hm i j
        have hik := hS m hm i k
        have hkj := hS m hm k j
        dsimp only [fwStep]
        omega
      · dsimp only [fwStep]
        omega
    intro m hm i j
    apply ih (fwStep M₀ k) (fun m => S m ∨ m = k) hStep m
    rcases hm with hm | hm
    · exact Or.inl (Or.inl hm)
    · simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hm

private lemma fwClose_triangle {p : Nat} (M₀ : Fin (p + 1) → Fin (p + 1) → Nat)
    (i k j : Fin (p + 1)) :
    fwClose (List.finRange (p + 1)) M₀ i j ≤
      fwClose (List.finRange (p + 1)) M₀ i k + fwClose (List.finRange (p + 1)) M₀ k j :=
  fwClose_tri_aux (List.finRange (p + 1)) M₀ (fun _ => False)
    (fun _ h => False.elim h) k (Or.inr (List.mem_finRange k)) i j

private lemma fwClose_monotone_bound {P : Type*} (ks : List P) (M₀ C : P → P → Nat)
    (hle : ∀ i j, C i j ≤ M₀ i j) (htri : ∀ i k j, C i j ≤ C i k + C k j) (i j : P) :
    C i j ≤ fwClose ks M₀ i j := by
  induction ks generalizing M₀ with
  | nil => exact hle i j
  | cons k ks ih =>
    apply ih
    intro a b
    exact Nat.le_min.mpr ⟨hle a b, (htri a k b).trans (Nat.add_le_add (hle a k) (hle k b))⟩

private lemma fwClose_sound_lt {P : Type*} (ks : List P) (M₀ : P → P → Nat) (bound : Nat)
    (h : P → Int) :
    (∀ i j, M₀ i j < bound → |h i - h j| ≤ (M₀ i j : Int)) →
    ∀ i j, fwClose ks M₀ i j < bound → |h i - h j| ≤ (fwClose ks M₀ i j : Int) := by
  induction ks generalizing M₀ with
  | nil =>
    intro hinit i j hlt
    exact hinit i j hlt
  | cons k ks ih =>
    intro hinit
    apply ih (fwStep M₀ k)
    intro a b hab
    dsimp only [fwStep] at hab ⊢
    rcases le_total (M₀ a b) (M₀ a k + M₀ k b) with hle | hle
    · rw [min_eq_left hle] at hab ⊢
      exact hinit a b hab
    · rw [min_eq_right hle] at hab ⊢
      have ha : M₀ a k < bound := by omega
      have hb : M₀ k b < bound := by omega
      have h1 := hinit a k ha
      have h2 := hinit k b hb
      rw [abs_le] at h1 h2 ⊢
      omega

private def walkCost {P : Type*} (cost : P → P → Nat) {E : SimpleGraph P} :
    ∀ {i j : P}, E.Walk i j → Nat
  | _, _, .nil => 0
  | u, _, @SimpleGraph.Walk.cons _ _ _ v _ _ w' => cost u v + walkCost cost w'

private lemma walkCost_append {P : Type*} (cost : P → P → Nat) {E : SimpleGraph P}
    {i k j : P} (w₁ : E.Walk i k) (w₂ : E.Walk k j) :
    walkCost cost (w₁.append w₂) = walkCost cost w₁ + walkCost cost w₂ := by
  induction w₁ with
  | nil => simp [walkCost]
  | cons _ _ ih => simp [walkCost, ih, Nat.add_assoc]

private lemma fwClose_exists_walk {P : Type*} (ks : List P) (M₀ cost : P → P → Nat)
    (E : SimpleGraph P) (bound : Nat) :
    (∀ i j, M₀ i j < bound → ∃ w : E.Walk i j, walkCost cost w ≤ M₀ i j) →
    ∀ i j, fwClose ks M₀ i j < bound → ∃ w : E.Walk i j, walkCost cost w ≤ fwClose ks M₀ i j := by
  induction ks generalizing M₀ with
  | nil =>
    intro hinit i j hlt
    exact hinit i j hlt
  | cons k ks ih =>
    intro hinit
    apply ih (fwStep M₀ k)
    intro a b hab
    dsimp only [fwStep] at hab ⊢
    rcases le_total (M₀ a b) (M₀ a k + M₀ k b) with hle | hle
    · rw [min_eq_left hle] at hab ⊢
      exact hinit a b hab
    · rw [min_eq_right hle] at hab ⊢
      have ha : M₀ a k < bound := by omega
      have hb : M₀ k b < bound := by omega
      rcases hinit a k ha with ⟨w₁, hw₁⟩
      rcases hinit k b hb with ⟨w₂, hw₂⟩
      refine ⟨w₁.append w₂, ?_⟩
      rw [walkCost_append]
      exact Nat.add_le_add hw₁ hw₂

private lemma d_le_walkCost {P : Type*} (D cost : P → P → Nat) (E : SimpleGraph P)
    (hD0 : ∀ u, D u u = 0) (hDtri : ∀ u v w, D u w ≤ D u v + D v w)
    (hDcost : ∀ u v, D u v ≤ cost u v) {u v : P} (w : E.Walk u v) :
    D u v ≤ walkCost cost w := by
  induction w with
  | nil => rw [hD0]; exact Nat.zero_le _
  | @cons u v z _ w' ih =>
    exact (hDtri u v z).trans (Nat.add_le_add (hDcost u v) ih)

private lemma split_primitive_walk {P : Type*} (D cost : P → P → Nat) (E : SimpleGraph P)
    (i j : P) (hD0 : ∀ u, D u u = 0) (hDsym : ∀ u v, D u v = D v u)
    (hDtri : ∀ u v w, D u w ≤ D u v + D v w) (hDcost : ∀ u v, D u v ≤ cost u v)
    (hprim : 0 < D i j ∧ ∀ k : P, 0 < D i k → 0 < D k j → D i j < D i k + D k j)
    {u : P} (w : E.Walk u j) (h0 : D i u = 0) (hw : walkCost cost w ≤ D i j) :
    ∃ a b : P, D i a = 0 ∧ D j b = 0 ∧ E.Adj a b ∧ cost a b = D i j := by
  match w with
  | .nil =>
    rw [h0] at hprim
    exact absurd hprim.1 (Nat.lt_irrefl 0)
  | @SimpleGraph.Walk.cons _ _ _ m _ hadj w' =>
    have hdmj : D m j ≤ walkCost cost w' := d_le_walkCost D cost E hD0 hDtri hDcost w'
    have hdim : D i m ≤ cost u m := by
      have h1 := hDtri i u m
      have h2 := hDcost u m
      omega
    have hwc : walkCost cost (SimpleGraph.Walk.cons hadj w') = cost u m + walkCost cost w' := rfl
    by_cases hdim0 : D i m = 0
    · exact split_primitive_walk D cost E i j hD0 hDsym hDtri hDcost hprim w' hdim0 (by omega)
    · have hdmj0 : D m j = 0 := by
        by_contra hne
        have hpos1 : 0 < D i m := Nat.pos_of_ne_zero hdim0
        have hpos2 : 0 < D m j := Nat.pos_of_ne_zero hne
        have hlt := hprim.2 m hpos1 hpos2
        omega
      refine ⟨u, m, h0, ?_, hadj, ?_⟩
      · rw [hDsym j m]; exact hdmj0
      · have htri : D i j ≤ D i u + (D u m + D m j) :=
          (hDtri i u j).trans (Nat.add_le_add_left (hDtri u m j) _)
        have hdum := hDcost u m
        omega

private lemma walk_parity {V : Type*} {G : SimpleGraph V} (side : V → Bool)
    (hbip : ∀ x y, G.Adj x y → side x ≠ side y) {u v : V} (w : G.Walk u v) :
    w.length % 2 = 0 ↔ side u = side v := by
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    have hne := hbip a b hadj
    simp only [SimpleGraph.Walk.length_cons]
    cases ha : side a <;> cases hb : side b <;> cases hc : side c <;> simp_all <;> omega

private lemma dist_parity {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (side : V → Bool) (hbip : ∀ x y, G.Adj x y → side x ≠ side y)
    (u x : V) (hu : side u = false) :
    (G.dist u x : Int) % 2 = if side x = false then 0 else 1 := by
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist u x
  have hp := walk_parity side hbip w
  rw [hw, hu] at hp
  cases hx : side x
  · rw [hx] at hp
    have h0 : G.dist u x % 2 = 0 := hp.mpr rfl
    simp only [↓reduceIte]
    omega
  · rw [hx] at hp
    have h1 : G.dist u x % 2 ≠ 0 := by
      intro h0
      have := hp.mp h0
      contradiction
    simp only [Bool.true_eq_false, ↓reduceIte]
    omega

private lemma dist_lt_n {n : Nat} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (u v : Fin n) : G.dist u v < n := by
  obtain ⟨w, _⟩ := hconn.exists_walk_length_eq_dist u v
  let p := w.toPath
  have hle : G.dist u v ≤ p.1.length := SimpleGraph.dist_le p.1
  have hnodup : p.1.support.Nodup := p.2.support_nodup
  have hcard : p.1.support.length ≤ Fintype.card (Fin n) := hnodup.length_le_card
  have hsup : p.1.support.length = p.1.length + 1 := p.1.length_support
  have hfin : Fintype.card (Fin n) = n := Fintype.card_fin n
  omega

private lemma walk_height_bound {V : Type*} {G : SimpleGraph V} (H : V → Int)
    (hH : ∀ x y, G.Adj x y → |H x - H y| = 1) {u v : V} (w : G.Walk u v) :
    |H u - H v| ≤ (w.length : Int) := by
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    have h1 : |H a - H b| ≤ 1 := (hH a b hadj).le
    simp only [SimpleGraph.Walk.length_cons]
    rw [abs_le] at h1 ih ⊢
    omega

private lemma height_bound_of_H {V P : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (tip : P → V) (h : P → Int) (H : V → Int)
    (hH1 : ∀ x y, G.Adj x y → |H x - H y| = 1) (hH2 : ∀ i, H (tip i) = 6 * h i)
    (i j : P) : |h i - h j| ≤ ((G.dist (tip i) (tip j) / 6 : Nat) : Int) := by
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist (tip i) (tip j)
  have hb := walk_height_bound H hH1 w
  rw [hw, hH2 i, hH2 j, abs_le] at hb
  rw [abs_le]
  omega

private lemma H_of_all_bounds {V : Type*} {p : Nat} {G : SimpleGraph V} (hconn : G.Connected)
    (side : V → Bool) (hbip : ∀ x y, G.Adj x y → side x ≠ side y)
    (tip : Fin (p + 1) → V) (htip : ∀ i, side (tip i) = false)
    (h : Fin (p + 1) → Int)
    (hb : ∀ i j, |h i - h j| ≤ ((G.dist (tip i) (tip j) / 6 : Nat) : Int)) :
    ∃ H : V → Int, (∀ x y, G.Adj x y → |H x - H y| = 1) ∧ (∀ i, H (tip i) = 6 * h i) := by
  let S : V → Finset Int := fun x =>
    Finset.univ.image (fun i : Fin (p + 1) => 6 * h i + (G.dist (tip i) x : Int))
  have hSne : ∀ x, (S x).Nonempty := by
    intro x
    exact ⟨6 * h 0 + (G.dist (tip 0) x : Int), Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  let H : V → Int := fun x => (S x).min' (hSne x)
  refine ⟨H, ?_, ?_⟩
  · intro x y hadj
    have hxmem : H x ∈ S x := Finset.min'_mem (S x) (hSne x)
    rcases Finset.mem_image.mp hxmem with ⟨i, _, hi⟩
    have hymem : H y ∈ S y := Finset.min'_mem (S y) (hSne y)
    rcases Finset.mem_image.mp hymem with ⟨j, _, hj⟩
    have hy_le : H y ≤ 6 * h i + (G.dist (tip i) y : Int) :=
      Finset.min'_le (S y) _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hx_le : H x ≤ 6 * h j + (G.dist (tip j) x : Int) :=
      Finset.min'_le (S x) _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hdy : G.dist (tip i) y ≤ G.dist (tip i) x + 1 := by
      have h1 : G.dist x y ≤ 1 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj .nil)
      have h2 : G.dist (tip i) y ≤ G.dist (tip i) x + G.dist x y := hconn.dist_triangle
      omega
    have hdx : G.dist (tip j) x ≤ G.dist (tip j) y + 1 := by
      have h1 : G.dist y x ≤ 1 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj.symm .nil)
      have h2 : G.dist (tip j) x ≤ G.dist (tip j) y + G.dist y x := hconn.dist_triangle
      omega
    have hpx := dist_parity hconn side hbip (tip i) x (htip i)
    have hpy := dist_parity hconn side hbip (tip j) y (htip j)
    have hne := hbip x y hadj
    have hxy_bound : H x - H y = 1 ∨ H x - H y = -1 := by
      cases hcx : side x <;> cases hcy : side y
      · simp_all
      · rw [hcx] at hpx; rw [hcy] at hpy; simp only [↓reduceIte, Bool.true_eq_false] at hpx hpy
        omega
      · rw [hcx] at hpx; rw [hcy] at hpy; simp only [↓reduceIte, Bool.true_eq_false] at hpx hpy
        omega
      · simp_all
    rcases hxy_bound with hpos | hneg
    · rw [hpos]; decide
    · rw [hneg]; decide
  · intro i
    have hle : H (tip i) ≤ 6 * h i := by
      have hmem : 6 * h i + (G.dist (tip i) (tip i) : Int) ∈ S (tip i) :=
        Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hmin := Finset.min'_le (S (tip i)) _ hmem
      simpa [SimpleGraph.dist_self] using hmin
    have hmem : H (tip i) ∈ S (tip i) := Finset.min'_mem (S (tip i)) (hSne (tip i))
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    have hbd := hb j i
    rw [abs_le] at hbd
    omega

end PEqualNP.Outside.L_meta_61172_aux

theorem PEqualNP.Outside.L_meta_61172 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n p : Nat,
  let V := Fin n
  let P := Fin (p+1)
  ∀ (G : SimpleGraph V) (side : V → Bool) (tip : P → V),
    G.Connected → (∀ x y, G.Adj x y → side x ≠ side y) →
    (∀ i, side (tip i) = false) →
    let cost := fun i j : P => G.dist (tip i) (tip j) / 6
    let close := fun (E : SimpleGraph P) =>
      (List.finRange (p+1)).foldl
        (fun (D : P → P → Nat) k => fun i j => min (D i j) (D i k + D k j))
        (fun i j => if i = j then 0 else if E.Adj i j then cost i j else n+1)
    let D := close ⊤
    let primitive := fun i j : P => 0 < D i j ∧ ∀ k : P,
      0 < D i k → 0 < D k j → D i j < D i k + D k j
    ∀ E : SimpleGraph P,
      ((∀ h : P → Int,
        (∃ H : V → Int, (∀ x y, G.Adj x y → |H x - H y| = 1) ∧
          (∀ i, H (tip i) = 6*h i)) ↔
          ∀ i j, E.Adj i j → |h i-h j| ≤ (cost i j : Int)) ↔
       ((∀ i j, D i j = 0 → close E i j = 0) ∧
        (∀ i j, primitive i j → ∃ a b : P,
          D i a = 0 ∧ D j b = 0 ∧ E.Adj a b ∧ cost a b = D i j)))) := by
  classical
  intro n p V P G side tip hconn hbip htip cost close D primitive E
  let initE : SimpleGraph P → P → P → Nat := fun E' i j =>
    @ite _ (i = j) (Classical.propDecidable _) 0
      (@ite _ (E'.Adj i j) (Classical.propDecidable _) (cost i j) (n + 1))
  have hcost_symm : ∀ a b : P, cost a b = cost b a := by
    intro a b
    dsimp only [cost]
    rw [SimpleGraph.dist_comm]
  have hcost_lt : ∀ a b : P, cost a b < n + 1 := by
    intro a b
    have hlt := PEqualNP.Outside.L_meta_61172_aux.dist_lt_n G hconn (tip a) (tip b)
    dsimp only [cost]
    omega
  have hinit_symm : ∀ (E' : SimpleGraph P) (a b : P), initE E' a b = initE E' b a := by
    intro E' a b
    dsimp only [initE]
    by_cases hab : a = b
    · subst hab; simp
    · have hba : b ≠ a := Ne.symm hab
      by_cases hadj : E'.Adj a b
      · have hbadj : E'.Adj b a := hadj.symm
        simp [hab, hba, hadj, hbadj, hcost_symm]
      · have hbadj : ¬ E'.Adj b a := fun h => hadj h.symm
        simp [hab, hba, hadj, hbadj]
  have hD0 : ∀ u : P, D u u = 0 := by
    intro u
    have hle := PEqualNP.Outside.L_meta_61172_aux.fwClose_le (List.finRange (p + 1)) (initE ⊤) u u
    have h0 : initE ⊤ u u = 0 := by simp [initE]
    change PEqualNP.Outside.L_meta_61172_aux.fwClose (List.finRange (p + 1)) (initE ⊤) u u = 0
    omega
  have hDsym : ∀ u v : P, D u v = D v u :=
    PEqualNP.Outside.L_meta_61172_aux.fwClose_symm (List.finRange (p + 1)) (initE ⊤) (hinit_symm ⊤)
  have hDtri : ∀ u v w : P, D u w ≤ D u v + D v w :=
    fun u v w => PEqualNP.Outside.L_meta_61172_aux.fwClose_triangle (initE ⊤) u v w
  have hDcost : ∀ u v : P, D u v ≤ cost u v := by
    intro u v
    have hle := PEqualNP.Outside.L_meta_61172_aux.fwClose_le (List.finRange (p + 1)) (initE ⊤) u v
    change PEqualNP.Outside.L_meta_61172_aux.fwClose (List.finRange (p + 1)) (initE ⊤) u v ≤ cost u v
    by_cases huv : u = v
    · subst huv
      have h0 : initE ⊤ u u = 0 := by simp [initE]
      omega
    · have hadj : (⊤ : SimpleGraph P).Adj u v := huv
      have h1 : initE ⊤ u v = cost u v := by simp [initE, huv, hadj]
      omega
  have hEsymm : ∀ u v : P, close E u v = close E v u :=
    PEqualNP.Outside.L_meta_61172_aux.fwClose_symm (List.finRange (p + 1)) (initE E) (hinit_symm E)
  have hEtri : ∀ u v w : P, close E u w ≤ close E u v + close E v w :=
    fun u v w => PEqualNP.Outside.L_meta_61172_aux.fwClose_triangle (initE E) u v w
  have hE_adj_le : ∀ a b : P, E.Adj a b → close E a b ≤ cost a b := by
    intro a b hadj
    have hne : a ≠ b := E.ne_of_adj hadj
    have hle := PEqualNP.Outside.L_meta_61172_aux.fwClose_le (List.finRange (p + 1)) (initE E) a b
    have h1 : initE E a b = cost a b := by simp [initE, hne, hadj]
    change PEqualNP.Outside.L_meta_61172_aux.fwClose (List.finRange (p + 1)) (initE E) a b ≤ cost a b
    omega
  have hE_self : ∀ s : P, close E s s = 0 := by
    intro s
    have hle := PEqualNP.Outside.L_meta_61172_aux.fwClose_le (List.finRange (p + 1)) (initE E) s s
    have h0 : initE E s s = 0 := by simp [initE]
    change PEqualNP.Outside.L_meta_61172_aux.fwClose (List.finRange (p + 1)) (initE E) s s = 0
    omega
  have hLHS_imp_le : (∀ h : P → Int,
      (∃ H : V → Int, (∀ x y, G.Adj x y → |H x - H y| = 1) ∧ (∀ i, H (tip i) = 6 * h i)) ↔
        ∀ i j, E.Adj i j → |h i - h j| ≤ (cost i j : Int)) →
      ∀ i j, close E i j ≤ D i j := by
    intro hLHS
    have hle_cost : ∀ s t : P, close E s t ≤ cost s t := by
      intro s t
      let h : P → Int := fun j => (close E s j : Int)
      have hE_bound : ∀ a b : P, E.Adj a b → |h a - h b| ≤ (cost a b : Int) := by
        intro a b hadj
        have h1 : close E s b ≤ close E s a + close E a b := hEtri s a b
        have h2 : close E s a ≤ close E s b + close E b a := hEtri s b a
        have hc1 : close E a b ≤ cost a b := hE_adj_le a b hadj
        have hc2 : close E b a ≤ cost a b := by rw [hcost_symm a b]; exact hE_adj_le b a hadj.symm
        dsimp only [h]
        rw [abs_le]
        omega
      obtain ⟨H, hH1, hH2⟩ := (hLHS h).mpr hE_bound
      have hst := PEqualNP.Outside.L_meta_61172_aux.height_bound_of_H hconn tip h H hH1 hH2 s t
      dsimp only [h] at hst
      rw [hE_self s] at hst
      change |(0 : Int) - (close E s t : Int)| ≤ (cost s t : Int) at hst
      rw [abs_le] at hst
      omega
    intro i j
    apply PEqualNP.Outside.L_meta_61172_aux.fwClose_monotone_bound (List.finRange (p + 1)) (initE ⊤) (close E)
    · intro a b
      by_cases hab : a = b
      · subst hab; rw [hE_self a]; exact Nat.zero_le _
      · have hadj : (⊤ : SimpleGraph P).Adj a b := hab
        have h1 : initE ⊤ a b = cost a b := by simp [initE, hab, hadj]
        rw [h1]
        exact hle_cost a b
    · exact hEtri
  have h_le_imp_LHS : (∀ i j, close E i j ≤ D i j) →
      (∀ h : P → Int,
        (∃ H : V → Int, (∀ x y, G.Adj x y → |H x - H y| = 1) ∧ (∀ i, H (tip i) = 6 * h i)) ↔
          ∀ i j, E.Adj i j → |h i - h j| ≤ (cost i j : Int)) := by
    intro hle h
    constructor
    · rintro ⟨H, hH1, hH2⟩ i j _
      exact PEqualNP.Outside.L_meta_61172_aux.height_bound_of_H hconn tip h H hH1 hH2 i j
    · intro hE
      apply PEqualNP.Outside.L_meta_61172_aux.H_of_all_bounds hconn side hbip tip htip h
      intro i j
      have hlt : close E i j < n + 1 :=
        Nat.lt_of_le_of_lt ((hle i j).trans (hDcost i j)) (hcost_lt i j)
      have hsound : |h i - h j| ≤ (close E i j : Int) := by
        change |h i - h j| ≤ (PEqualNP.Outside.L_meta_61172_aux.fwClose (List.finRange (p + 1)) (initE E) i j : Int)
        apply PEqualNP.Outside.L_meta_61172_aux.fwClose_sound_lt (List.finRange (p + 1)) (initE E) (n + 1) h
        · intro a b hab
          dsimp only [initE] at hab ⊢
          by_cases heq : a = b
          · simp [heq]
          · by_cases hadj : E.Adj a b
            · simp only [heq, ↓reduceIte, hadj]
              exact hE a b hadj
            · simp only [heq, ↓reduceIte, hadj] at hab
              exact absurd hab (Nat.lt_irrefl _)
        · exact hlt
      have hle' : (close E i j : Int) ≤ (cost i j : Int) :=
        Int.ofNat_le.mpr ((hle i j).trans (hDcost i j))
      exact hsound.trans hle'
  constructor
  · intro hLHS
    have hle := hLHS_imp_le hLHS
    refine ⟨?_, ?_⟩
    · intro i j h0
      have := hle i j
      omega
    · intro i j hprim
      have hlt : close E i j < n + 1 :=
        Nat.lt_of_le_of_lt ((hle i j).trans (hDcost i j)) (hcost_lt i j)
      have hex : ∃ w : E.Walk i j, PEqualNP.Outside.L_meta_61172_aux.walkCost cost w ≤ close E i j := by
        change ∃ w : E.Walk i j, PEqualNP.Outside.L_meta_61172_aux.walkCost cost w ≤
          PEqualNP.Outside.L_meta_61172_aux.fwClose (List.finRange (p + 1)) (initE E) i j
        apply PEqualNP.Outside.L_meta_61172_aux.fwClose_exists_walk (List.finRange (p + 1)) (initE E) cost E (n + 1)
        · intro a b hab
          dsimp only [initE] at hab ⊢
          by_cases heq : a = b
          · subst heq
            refine ⟨.nil, ?_⟩
            simp [PEqualNP.Outside.L_meta_61172_aux.walkCost]
          · by_cases hadj : E.Adj a b
            · refine ⟨SimpleGraph.Walk.cons hadj .nil, ?_⟩
              simp [heq, hadj, PEqualNP.Outside.L_meta_61172_aux.walkCost]
            · simp only [heq, ↓reduceIte, hadj] at hab
              exact absurd hab (Nat.lt_irrefl _)
        · exact hlt
      rcases hex with ⟨w, hw⟩
      exact PEqualNP.Outside.L_meta_61172_aux.split_primitive_walk D cost E i j hD0 hDsym hDtri hDcost hprim w (hD0 i) (hw.trans (hle i j))
  · rintro ⟨hzero, hprim⟩
    apply h_le_imp_LHS
    have hstrong : ∀ d : Nat, ∀ i j : P, D i j = d → close E i j ≤ D i j := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro i j hd
        by_cases hd0 : d = 0
        · rw [hd0] at hd
          rw [hzero i j hd, hd]
        · have hpos : 0 < D i j := by omega
          by_cases hp : primitive i j
          · rcases hprim i j hp with ⟨a, b, hia, hjb, hadj, hcost⟩
            have hca : close E i a = 0 := hzero i a hia
            have hcb : close E b j = 0 := by rw [hEsymm b j]; exact hzero j b hjb
            have hcab : close E a b ≤ cost a b := hE_adj_le a b hadj
            have htri1 := hEtri i a j
            have htri2 := hEtri a b j
            omega
          · have hexk : ∃ k : P, 0 < D i k ∧ 0 < D k j ∧ D i k + D k j ≤ D i j := by
              by_contra hnone
              apply hp
              refine ⟨hpos, ?_⟩
              intro k hk1 hk2
              by_contra hnot
              apply hnone
              exact ⟨k, hk1, hk2, by omega⟩
            rcases hexk with ⟨k, hk1, hk2, hsum⟩
            have hik := ih (D i k) (by omega) i k rfl
            have hkj := ih (D k j) (by omega) k j rfl
            have htri := hEtri i k j
            omega
    intro i j
    exact hstrong (D i j) i j rfl
