import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2799
open Finset
open scoped Classical
variable {V D : Type*} [Fintype V] [Fintype D] [LinearOrder D]

def Consistent (R : V → V → D → D → Prop) (f : V → D) := ∀ x y, R x y (f x) (f y)

noncomputable def trim (R : V → V → D → D → Prop) (S : Finset (V × D)) : Finset (V × D) := by
  classical exact S.filter (fun p => ∀ y, ∃ b, (y, b) ∈ S ∧ R p.1 y p.2 b)

noncomputable def rounds (R : V → V → D → D → Prop) : ℕ → Finset (V × D) → Finset (V × D)
  | 0, S => S
  | k + 1, S => rounds R k (trim R S)

theorem trim_subset (R : V → V → D → D → Prop) (S) : trim R S ⊆ S := filter_subset _ _
theorem rounds_subset (R : V → V → D → D → Prop) (k S) : rounds R k S ⊆ S := by
  induction k generalizing S with
  | zero => exact Subset.rfl
  | succ k ih => exact (ih _).trans (trim_subset R S)

theorem trim_last (R : V → V → D → D → Prop) (k S) :
    rounds R (k + 1) S = trim R (rounds R k S) := by
  induction k generalizing S with
  | zero => rfl
  | succ n ih => exact ih (trim R S)

theorem stabilized (R : V → V → D → D → Prop) (k : ℕ) (S : Finset (V × D)) (budget : S.card ≤ k) :
    trim R (rounds R k S) = rounds R k S := by
  classical
  induction k generalizing S with
  | zero =>
    have eq : S = ∅ := card_eq_zero.mp (by omega)
    subst S
    simp [rounds, trim]
  | succ k ih =>
    by_cases fix : trim R S = S
    · have stays (n : ℕ) : rounds R n S = S := by
        induction n with
        | zero => rfl
        | succ n it => simpa only [rounds, fix] using it
      rw [stays, fix]
    · have strict := card_lt_card ((trim_subset R S).ssubset_of_ne fix)
      exact ih _ (by omega)

theorem retained (R : V → V → D → D → Prop) (k S) (f : V → D)
    (valid : Consistent R f) (available : ∀ x, (x, f x) ∈ S) :
    ∀ x, (x, f x) ∈ rounds R k S := by
  induction k generalizing S with
  | zero => exact available
  | succ k ih =>
    apply ih (trim R S)
    intro x
    exact mem_filter.mpr ⟨available x, fun y => ⟨f y, available y, valid x y⟩⟩

theorem prune_exact (R : V → V → D → D → Prop) (symm : ∀ x y a b, R x y a b → R y x b a)
    (closed : ∀ x y a b c d, R x y a b → R x y c d → R x y (min a c) (min b d))
    (S : Finset (V × D)) (k : ℕ) (budget : S.card ≤ k) :
    (∀ x, ∃ a, (x, a) ∈ rounds R k S) ↔ ∃ f : V → D, (∀ x, (x, f x) ∈ S) ∧ Consistent R f := by
  classical
  let T := rounds R k S
  constructor
  · intro alive
    let fiber (x : V) := univ.filter (fun a => (x, a) ∈ T)
    have nonempty (x) : (fiber x).Nonempty := by
      obtain ⟨a, h⟩ := alive x
      exact ⟨a, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    let f (x : V) := (fiber x).min' (nonempty x)
    have member (x) : (x, f x) ∈ T := (mem_filter.mp (show f x ∈ fiber x from min'_mem (fiber x) (nonempty x))).2
    have lowest (x a) (m : (x, a) ∈ T) : f x ≤ a := min'_le (fiber x) a (mem_filter.mpr ⟨mem_univ _, m⟩)
    have support (x y : V) : ∃ b, (y, b) ∈ T ∧ R x y (f x) b := by
      have h : (x, f x) ∈ trim R T := by rw [stabilized R k S budget]; exact member x
      exact (mem_filter.mp h).2 y
    refine ⟨f, fun x => rounds_subset R k S (member x),?_⟩
    intro x y
    obtain ⟨b, mb, rb⟩ := support x y
    obtain ⟨a, ma, ra⟩ := support y x
    simpa [min_eq_left (lowest x a ma), min_eq_right (lowest y b mb)] using
      closed x y _ _ _ _ rb (symm _ _ _ _ ra)
  · rintro ⟨f, range, ok⟩ x
    exact ⟨f x, retained R k S f ok range x⟩

end PEqualNP.Outside.L_lib_2799

namespace PEqualNP.Outside.L_lib_2799
open Finset
variable {n : ℕ}
def low (base : ℤ) (a : Fin n) := base + 3 * (a.val : ℤ)
def band (menu : Finset (Fin n)) (base : ℤ) (height : ℕ) (q : ℤ) :=
  ∃ a ∈ menu, low base a ≤ q ∧ q ≤ low base a + height

theorem band_between (menu : Finset (Fin n)) (base : ℤ) (height : ℕ)
    (gaps : ∀ a ∈ menu, ∀ b ∈ menu, a.val < b.val →
      (∀ j ∈ menu, a.val < j.val → j.val < b.val → False) → 3 * (b.val - a.val) ≤ height + 1)
    {x z y : ℤ} (hx : band menu base height x) (hy : band menu base height y)
    (left : x ≤ z) (right : z ≤ y) : band menu base height z := by
  classical
  obtain ⟨a, ha, la, _⟩ := hx
  obtain ⟨b, hb, _, ub⟩ := hy
  let L := menu.filter (fun i => low base i ≤ z)
  let p := L.max' ⟨a, mem_filter.mpr ⟨ha, la.trans left⟩⟩
  have hp : p ∈ L := max'_mem _ _
  obtain ⟨pm, lp⟩ := mem_filter.mp hp
  by_cases inside : z ≤ low base p + height
  · exact ⟨p, pm, lp, inside⟩
  have lb : low base p < low base b := by omega
  have pb : p.val < b.val := by unfold low at lb; omega
  let U := menu.filter (fun i => p.val < i.val)
  let q := U.min' ⟨b, mem_filter.mpr ⟨hb, pb⟩⟩
  have hq : q ∈ U := min'_mem _ _
  obtain ⟨qm, pq⟩ := mem_filter.mp hq
  have empty (j) (jm : j ∈ menu) (pj : p.val < j.val) (jq : j.val < q.val) : False := by
    have h : q ≤ j := min'_le _ j (mem_filter.mpr ⟨jm, pj⟩)
    omega
  have gap := gaps p pm q qm pq empty
  have beyond : z < low base q := by
    by_contra! insideQ
    have h : q ≤ p := le_max' _ q (mem_filter.mpr ⟨qm, insideQ⟩)
    omega
  unfold low at inside beyond
  omega

theorem min_differences {P : ℤ → Prop} (convex : ∀ {a b c}, P a → P c → a ≤ b → b ≤ c → P b)
    {x y u v : ℤ} (a : P (x - y)) (b : P (u - v)) : P (min x u - min y v) := by
  by_cases xu : x ≤ u <;> by_cases yv : y ≤ v
  · simpa [min_eq_left xu, min_eq_left yv] using a
  · rw [min_eq_left xu, min_eq_right (by omega : v ≤ y)]
    exact convex a b (by omega) (by omega)
  · rw [min_eq_right (by omega : u ≤ x), min_eq_left yv]
    exact convex b a (by omega) (by omega)
  · simpa [min_eq_right (by omega : u ≤ x), min_eq_right (by omega : v ≤ y)] using b

end PEqualNP.Outside.L_lib_2799

namespace PEqualNP.Outside.L_lib_2799
open Finset
def ink (v : ℤ) : Fin 3 := ⟨(v % 3).toNat, by omega⟩
def edge (a b : Fin 3) : ℤ := if (a.val + 1) % 3 = b.val then 1 else - 1
theorem ink_val (x : ℤ) : ((ink x).val:ℤ) = x % 3 := by simp [ink, Int.emod_nonneg]
theorem ink_self (x : Fin 3) : ink x.val = x := by apply Fin.ext; dsimp [ink]; omega
theorem ink_eq (a b : ℤ) : ink a = ink b ↔ a % 3 = b % 3 := by
  constructor
  · intro h
    rw [←ink_val,←ink_val, h]
  · intro h; exact Fin.ext (congrArg Int.toNat h)
theorem walk_step (a b : ℤ) (h : b - a = 1 ∨ b - a = -1) :
    ink a ≠ ink b ∧ edge (ink a) (ink b) = b - a := by
  have aa := ink_val a
  have bb := ink_val b
  constructor
  · rw [ne_eq, ink_eq]
    omega
  · unfold edge
    split <;> omega

def slope (up i : ℕ) : ℤ := if i ≤ up then i else 2 * (up:ℤ) - i

theorem telescope (v : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ range n, (v (i + 1) - v i)) = v n - v 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

theorem realize_slit (len : ℕ) (start finish : Fin 3) (s : ℤ)
    (bound : -(len:ℤ) ≤ s ∧ s ≤ len) (parity : (s - len) % 2 = 0)
    (color : ((start.val:ℤ) + s) % 3 = (finish.val:ℤ) % 3) :
    ∃ f : ℕ → Fin 3, f 0 = start ∧ f len = finish ∧ (∀ i < len, f i ≠ f (i + 1)) ∧
      (∑ i ∈ range len, edge (f i) (f (i + 1))) = s := by
  let u := ((s + len)/2).toNat
  have hu : u ≤ len ∧ (2:ℤ) * u - len = s := by dsimp [u]; omega
  let v (i : ℕ) : ℤ := start.val + slope u i
  have unit (i : ℕ) : v (i + 1) - v i = 1 ∨ v (i + 1) - v i = -1 := by
    simp only [v, slope, Nat.cast_add, Nat.cast_one]
    split_ifs <;> omega
  have first : v 0 = start.val := by simp [v, slope]
  have last : v len = start.val + s := by unfold v slope; split <;> omega
  refine ⟨fun i => ink (v i), by simpa only [first] using ink_self start,?_, fun i _ => (walk_step _ _ (unit i)).1,?_⟩
  · calc ink (v len) = ink finish.val := ink_eq _ _ |>.mpr (last ▸ color)
         _ = _ := ink_self _
  · calc
      _ = ∑ i ∈ range len, (v (i + 1) - v i) := sum_congr rfl fun i _ => (walk_step _ _ (unit i)).2
      _ = v len - v 0 := telescope v len
      _ = _ := by rw [last, first]; ring

theorem signed_band {K h : ℕ} (c d : ℤ) (parity : (c + h) % 2 = 0) (a : Fin (2 * K + 1)) :
    (-(h:ℤ) ≤ 6 * ((a.val:ℤ) - K) - c - 2 * d ∧ 6 * ((a.val:ℤ) - K) - c - 2 * d ≤ h) ↔
      low ((-c - h)/2 - 3 * K) a ≤ d ∧ d ≤ low ((-c - h)/2 - 3 * K) a + h := by
  unfold low
  omega

end PEqualNP.Outside.L_lib_2799

namespace PEqualNP.Outside.L_lib_2799
open Finset

def signedOK {K} (orig : ℤ) (L R : Fin (2 * K + 1) → Bool) (a : Fin (2 * K + 1)) : Prop :=
  L a = true ∧ ∃ b, R b = true ∧ 6 * ((a.val:ℤ) - K + (b.val:ℤ) - K) = orig

def slitAllowed {K} (height : ℕ) (orig c : ℤ) (O : Bool) (L R : Fin (2 * K + 1) → Bool) (d : ℤ) : Prop :=
  O = true ∨ ∃ a, signedOK orig L R a ∧
    -(height:ℤ) ≤ 6 * ((a.val:ℤ) - K) - c - 2 * d ∧ 6 * ((a.val:ℤ) - K) - c - 2 * d ≤ height

theorem slit_interval {K h : ℕ} (orig c : ℤ) (O : Bool) (L R : Fin (2 * K + 1) → Bool)
    (parity : (c + h) % 2 = 0)
    (promise : O = false → ∀ a b, a.val < b.val → signedOK orig L R a → signedOK orig L R b →
      (∀ j, a.val < j.val → j.val < b.val → ¬ signedOK orig L R j) → 3 * (b.val - a.val) ≤ h + 1)
    {l x r : ℤ} (hl : slitAllowed h orig c O L R l) (hr : slitAllowed h orig c O L R r)
    (lx : l ≤ x) (xr : x ≤ r) : slitAllowed h orig c O L R x := by
  classical
  cases O with
  | true => exact Or.inl rfl
  | false =>
    let menu := univ.filter (signedOK orig L R)
    have eq (d : ℤ) : slitAllowed h orig c false L R d ↔ band menu ((-c - h)/2 - 3 * K) h d := by
      simp only [slitAllowed, Bool.false_eq_true, false_or, band, menu, mem_filter, mem_univ, true_and]
      exact exists_congr fun a => and_congr_right fun _ => signed_band c d parity a
    apply (eq _).mpr
    apply band_between menu _ _ _ ((eq _).mp hl) ((eq _).mp hr) lx xr
    intro a ha b hb ab none
    apply promise rfl a b ab (mem_filter.mp ha).2 (mem_filter.mp hb).2
    intro j aj jb ok
    exact none j (mem_filter.mpr ⟨mem_univ _, ok⟩) aj jb

theorem edge_sum_bounds (f : ℕ → Fin 3) (n : ℕ) :
    -(n:ℤ) ≤ (∑ i ∈ range n, edge (f i) (f (i + 1))) ∧
    (∑ i ∈ range n, edge (f i) (f (i + 1))) ≤ n ∧
    ((∑ i ∈ range n, edge (f i) (f (i + 1))) - n) % 2 = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ, Nat.cast_succ]
    have unit : edge (f n) (f (n + 1)) = 1 ∨ edge (f n) (f (n + 1)) = -1 := by unfold edge; split <;> simp
    omega

theorem signed_slit_iff {K h : ℕ} (orig c qb qt phase : ℤ) (rb rt : Fin 3)
    (L R : Fin (2 * K + 1) → Bool) (parity : (c + h) % 2 = 0)
    (ends : (c - (rb.val:ℤ) + (rt.val:ℤ)) % 3 = 0) :
    slitAllowed h orig c false L R (qb - qt) ↔
      ∃ (a b : Fin (2 * K + 1)) (f : ℕ → Fin 3), L a = true ∧ R b = true ∧
        f 0 = ink (rb.val + phase + 2 * qb) ∧ f h = ink (rt.val + phase + 2 * qt) ∧
        (∀ i < h, f i ≠ f (i + 1)) ∧
        let left := c + 2 * (qb - qt) + (∑ i ∈ range h, edge (f i) (f (i + 1)))
        left = 6 * ((a.val:ℤ) - K) ∧ orig - left = 6 * ((b.val:ℤ) - K) := by
  constructor
  · rintro (no|⟨a, ⟨la, b, rbm, bal⟩, bounds⟩)
    · contradiction
    let s := 6 * ((a.val:ℤ) - K) - c - 2 * (qb - qt)
    have col : (((ink (rb.val + phase + 2 * qb)).val:ℤ) + s) % 3 =
        ((ink (rt.val + phase + 2 * qt)).val:ℤ) % 3 := by
      rw [ink_val, ink_val]
      dsimp [s]
      omega
    obtain ⟨f, bot, top, adj, total⟩ := realize_slit h _ _ s bounds (by dsimp [s]; omega) col
    exact ⟨a, b, f, la, rbm, bot, top, adj, by dsimp only; rw [total]; dsimp [s]; constructor <;> omega⟩
  · rintro ⟨a, b, f, la, rbm, _, _, _, left, right⟩
    have bounds := edge_sum_bounds f h
    exact Or.inr ⟨a, ⟨la, b, rbm, by omega⟩, by omega⟩

end PEqualNP.Outside.L_lib_2799

namespace PEqualNP.Outside.L_lib_2799.Mesh
open Finset

theorem prefix_interval (s : ℕ → ℤ) (a n : ℕ) :
    (∑ i ∈ range n, s (a + i)) = (∑ i ∈ range (a + n), s i) - ∑ i ∈ range a, s i := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Nat.add_succ, sum_range_succ, ih]; ring

variable (H V : ℕ → ℕ → ℤ)
def rim (l r a b : ℕ) : ℤ :=
  (H r a - H l a) + (V r b - V r a) - (H r b - H l b) - (V l b - V l a)

theorem split_x (l m r a b : ℕ) : rim H V l r a b = rim H V l m a b + rim H V m r a b := by
  unfold rim; ring

theorem split_y (l r a m b : ℕ) : rim H V l r a b = rim H V l r a m + rim H V l r m b := by
  unfold rim; ring

theorem tiled (X Y : ℕ → ℕ) (n m : ℕ)
    (flat : ∀ i < n, ∀ j < m, rim H V (X i) (X (i + 1)) (Y j) (Y (j + 1)) = 0) :
    rim H V (X 0) (X n) (Y 0) (Y m) = 0 := by
  have stripe (i : ℕ) (hi : i < n) (j : ℕ) (hj : j ≤ m) :
      rim H V (X i) (X (i + 1)) (Y 0) (Y j) = 0 := by
    induction j with
    | zero => simp [rim]
    | succ j ih =>
      rw [split_y H V _ _ _ (Y j), ih (by omega), flat i hi j (by omega), add_zero]
  induction n with
  | zero => simp [rim]
  | succ n ih =>
    rw [split_x H V _ (X n), ih (fun i hi j hj => flat i (by omega) j hj)
      (fun i hi j hj => stripe i (by omega) j hj), stripe n (by omega) m (by omega), add_zero]

def corner (X Y : ℕ → ℕ) (i j : ℕ) : ℤ :=
  H (X i) (Y 0) - H (X 0) (Y 0) + (V (X i) (Y j) - V (X i) (Y 0))

theorem corner_north (X Y : ℕ → ℕ) (i j : ℕ) :
    corner H V X Y i (j + 1) - corner H V X Y i j = V (X i) (Y (j + 1)) - V (X i) (Y j) := by
  unfold corner; ring

theorem corner_east (X Y : ℕ → ℕ) (i j : ℕ)
    (flat : ∀ t < j, rim H V (X i) (X (i + 1)) (Y t) (Y (t + 1)) = 0) :
    corner H V X Y (i + 1) j - corner H V X Y i j = H (X (i + 1)) (Y j) - H (X i) (Y j) := by
  have result := tiled H V (fun k => X (i + k)) Y 1 j (by
    intro k hk t ht
    obtain rfl : k = 0 := by omega
    simpa using flat t ht)
  simp only [Nat.add_zero] at result
  unfold rim at result
  unfold corner
  omega

def patch (l r a b x y : ℕ) : ℤ :=
  if y = b then (V l b - V l a) + (H x b - H l b)
  else if x = r then (H r a - H l a) + (V r y - V r a)
  else (H x a - H l a) + (V x y - V x a)

theorem patch_sides {l r a b : ℕ} (width : l < r) (height : a < b) (flat : rim H V l r a b = 0) :
    (∀ x, patch H V l r a b x a = H x a - H l a) ∧
    (∀ x, patch H V l r a b x b = (V l b - V l a) + (H x b - H l b)) ∧
    (∀ y, patch H V l r a b l y = V l y - V l a) ∧
    (∀ y, patch H V l r a b r y = (H r a - H l a) + (V r y - V r a)) := by
  unfold rim at flat
  unfold patch
  refine ⟨?_,?_,?_,?_⟩
  all_goals intro k
  all_goals split_ifs <;> subst_vars <;> omega

theorem patch_intact {l r a b x y : ℕ} (flat : rim H V l x a b = 0) :
    patch H V l r a b x y = (H x a - H l a) + (V x y - V x a) := by
  unfold rim at flat
  unfold patch
  split_ifs <;> subst_vars <;> omega

theorem patch_intact_east {l r a b x y : ℕ}
    (flat : rim H V l x a b = 0) (neighbor : rim H V l (x + 1) a b = 0)
    (strip : rim H V x (x + 1) a y = 0) :
    patch H V l r a b (x + 1) y - patch H V l r a b x y = H (x + 1) y - H x y := by
  rw [patch_intact H V neighbor, patch_intact H V flat]
  unfold rim at strip
  omega

theorem patch_intact_north {l r a b x y : ℕ} (flat : rim H V l x a b = 0) :
    patch H V l r a b x (y + 1) - patch H V l r a b x y = V x (y + 1) - V x y := by
  rw [patch_intact H V flat, patch_intact H V flat]
  ring

end PEqualNP.Outside.L_lib_2799.Mesh

namespace PEqualNP.Outside.L_lib_2799.Mesh
variable {X Y : ℕ → ℕ} {m h : ℕ}
def Cell (X : ℕ → ℕ) (i x : ℕ) := X i ≤ x ∧ x ≤ X (i + 1)

theorem monotone_on {f : ℕ → ℕ} {m : ℕ} (inc : ∀ i < m, f i < f (i + 1))
    {i j : ℕ} (ij : i ≤ j) (jm : j ≤ m) : f i ≤ f j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ j ih =>
    by_cases eq : i = j + 1
    · simp [eq]
    · exact (ih (by omega) (by omega)).trans (inc j (by omega)).le

theorem covered {f : ℕ → ℕ} {n x : ℕ} (pos : 0 < n) (start : f 0 ≤ x) (bound : x ≤ f n) :
    ∃ i, i < n ∧ Cell f i x := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases below : f n ≤ x
    · exact ⟨n, by omega, below, bound⟩
    · have hn : 0 < n := by
        by_contra! hz
        obtain rfl : n = 0 := by omega
        omega
      obtain ⟨i, hi, place⟩ := ih hn (by omega)
      exact ⟨i, by omega, place⟩

theorem shared_seam {f : ℕ → ℕ} {n i j x : ℕ} (inc : ∀ k < n, f k < f (k + 1)) (hj : j < n)
    (lt : i < j) (a : Cell f i x) (b : Cell f j x) : j = i + 1 ∧ x = f j := by
  obtain ⟨_, ar⟩ := a
  obtain ⟨bl, _⟩ := b
  by_cases near : j = i + 1
  · exact ⟨near, by subst j; omega⟩
  · have le := monotone_on inc (i:=i + 1 + 1) (j:=j) (by omega) (by omega)
    have strict := inc (i + 1) (by omega)
    omega

variable (H V : ℕ → ℕ → ℤ)
def chart (X Y : ℕ → ℕ) (i j x y : ℕ) : ℤ :=
  corner H V X Y i j + patch H V (X i) (X (i + 1)) (Y j) (Y (j + 1)) x y

theorem chart_glue (ix : ∀ i < m, X i < X (i + 1)) (iy : ∀ j < h, Y j < Y (j + 1))
    (flat : ∀ i < m, ∀ j < h, rim H V (X i) (X (i + 1)) (Y j) (Y (j + 1)) = 0)
    {i j k l x y : ℕ} (hi : i < m) (hj : j < h) (hk : k < m) (hl : l < h)
    (sx : Cell X i x) (sy : Cell Y j y) (tx : Cell X k x) (ty : Cell Y l y) :
    chart H V X Y i j x y = chart H V X Y k l x y := by
  have ex (u j : ℕ) (hu : u + 1 < m) (hj : j < h) :
      chart H V X Y u j (X (u + 1)) y = chart H V X Y (u + 1) j (X (u + 1)) y := by
    obtain ⟨_, _, _, rt⟩ := patch_sides H V (ix u (by omega)) (iy j hj) (flat u (by omega) j hj)
    obtain ⟨_, _, lt, _⟩ := patch_sides H V (ix (u + 1) hu) (iy j hj) (flat (u + 1) hu j hj)
    have c := corner_east H V X Y u j (fun t ht => flat u (by omega) t (by omega))
    simp only [chart, rt, lt]
    omega
  have ey (i u : ℕ) (hi : i < m) (hu : u + 1 < h) :
      chart H V X Y i u x (Y (u + 1)) = chart H V X Y i (u + 1) x (Y (u + 1)) := by
    obtain ⟨_, top, _, _⟩ := patch_sides H V (ix i hi) (iy u (by omega)) (flat i hi u (by omega))
    obtain ⟨bot, _, _, _⟩ := patch_sides H V (ix i hi) (iy (u + 1) hu) (flat i hi (u + 1) hu)
    have c := corner_north H V X Y i u
    simp only [chart, top, bot]
    omega
  trans chart H V X Y k j x y
  · rcases lt_trichotomy i k with ik|eq|ki
    · obtain ⟨rfl, rfl⟩ := shared_seam ix hk ik sx tx
      exact ex _ _ hk hj
    · subst k; rfl
    · obtain ⟨rfl, rfl⟩ := shared_seam ix hi ki tx sx
      exact (ex _ _ hi hj).symm
  · rcases lt_trichotomy j l with jl|eq|lj
    · obtain ⟨rfl, rfl⟩ := shared_seam iy hl jl sy ty
      exact ey _ _ hk hl
    · subst l; rfl
    · obtain ⟨rfl, rfl⟩ := shared_seam iy hj lj ty sy
      exact (ey _ _ hk hj).symm

theorem paste (ix : ∀ i < m, X i < X (i + 1)) (iy : ∀ j < h, Y j < Y (j + 1))
    (flat : ∀ i < m, ∀ j < h, rim H V (X i) (X (i + 1)) (Y j) (Y (j + 1)) = 0) :
    ∃ p : ℕ → ℕ → ℤ, ∀ i < m, ∀ j < h, ∀ x y, Cell X i x → Cell Y j y →
      p x y = chart H V X Y i j x y := by
  classical
  let witness (x y : ℕ) (s : ℤ) := ∃ i < m, ∃ j < h, Cell X i x ∧ Cell Y j y ∧ s = chart H V X Y i j x y
  let p (x y : ℕ) := if e : ∃ s, witness x y s then e.choose else 0
  refine ⟨p,?_⟩
  intro i hi j hj x y cx cy
  have e : ∃ s, witness x y s := ⟨_, i, hi, j, hj, cx, cy, rfl⟩
  simp only [p, dite_eq_left e]
  obtain ⟨u, hu, v, hv, ux, vy, eq⟩ := e.choose_spec
  exact eq.trans (chart_glue H V ix iy flat hu hv hi hj ux vy cx cy)

end PEqualNP.Outside.L_lib_2799.Mesh

namespace PEqualNP.Outside.L_lib_2799.Mesh

def Interior (l r a b x y : ℕ) := l < x ∧ x < r ∧ a < y ∧ y < b

theorem common_edge {f : ℕ → ℕ} {n x : ℕ} (pos : 0 < n) (start : f 0 ≤ x) (bound : x < f n) :
    ∃ i, i < n ∧ Cell f i x ∧ Cell f i (x + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases below : f n ≤ x
    · exact ⟨n, by omega, ⟨below, by omega⟩, by unfold Cell; omega⟩
    · have hn : 0 < n := by
        by_contra! hz
        obtain rfl : n = 0 := by omega
        omega
      obtain ⟨i, hi, a, b⟩ := ih hn (by omega)
      exact ⟨i, by omega, a, b⟩

theorem interior_unique {f : ℕ → ℕ} {n i j x : ℕ} (inc : ∀ k < n, f k < f (k + 1))
    (hi : i < n) (hj : j < n) (inside : f i < x ∧ x < f (i + 1)) (other : Cell f j x) : i = j := by
  rcases lt_trichotomy i j with lt|eq|lt
  · have above := monotone_on inc (i:=i + 1) (j:=j) (by omega) (by omega)
    obtain ⟨_, _⟩ := other
    omega
  · exact eq
  · have below := monotone_on inc (i:=j + 1) (j:=i) (by omega) (by omega)
    obtain ⟨_, _⟩ := other
    omega

theorem slit_east {l r a b t x y : ℕ}
    (bounds : l ≤ x ∧ x + 1 ≤ r ∧ a ≤ y ∧ y ≤ b) (space : l + 2 ≤ t ∧ t + 2 ≤ r)
    (v : Interior l r a b x y → x = t) (w : Interior l r a b (x + 1) y → x + 1 = t) :
    y = a ∨ y = b := by unfold Interior at *; omega

theorem baseline_north {l r a b x y : ℕ}
    (bounds : l ≤ x ∧ x ≤ r ∧ a ≤ y ∧ y + 1 ≤ b) (space : a + 2 ≤ b)
    (v : ¬Interior l r a b x y) (w : ¬Interior l r a b x (y + 1)) :
    x = l ∨ x = r := by unfold Interior at *; omega

end PEqualNP.Outside.L_lib_2799.Mesh

namespace PEqualNP.Outside.L_lib_2799
open Finset

def delta (a b u v : Fin 3) : ℤ := (edge u v - edge a b)/2

theorem delta_facts : ∀ a b u v : Fin 3, -1 ≤ delta a b u v ∧ delta a b u v ≤ 1 ∧
    2 * delta a b u v = edge u v - edge a b := by decide

theorem step_mod : ∀ a b : Fin 3, a ≠ b → ((a.val:ℤ) + edge a b) % 3 = b.val := by decide

theorem restore_edge (a b : Fin 3) (proper : a ≠ b) (p q : ℤ)
    (unit : -1 ≤ edge a b + 2 * (q - p) ∧ edge a b + 2 * (q - p) ≤ 1) :
    ink (a.val + 2 * p) ≠ ink (b.val + 2 * q) ∧
    edge (ink (a.val + 2 * p)) (ink (b.val + 2 * q)) = edge a b + 2 * (q - p) := by
  have sm := step_mod a b proper
  have e : edge a b = 1 ∨ edge a b = -1 := by unfold edge; split <;> simp
  let s := edge a b + 2 * (q - p)
  have h : (a.val + 2 * p + s) - (a.val + 2 * p) = 1 ∨ (a.val + 2 * p + s) - (a.val + 2 * p) = -1 := by dsimp [s]; omega
  have c : ink (a.val + 2 * p + s) = ink (b.val + 2 * q) := by rw [ink_eq]; dsimp [s]; omega
  have restored := walk_step _ _ h
  rw [c] at restored
  exact ⟨restored.1, by dsimp [s] at restored; omega⟩

def pref (f : ℕ → ℤ) (n : ℕ) := ∑ i ∈ range n, f i

theorem pref_double (f g e : ℕ → ℤ) (n : ℕ) (h : ∀ i < n, 2 * e i = f i - g i) :
    2 * pref e n = pref f n - pref g n := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    have last := h n (by omega)
    have p := ih (fun i hi => h i (by omega))
    simp only [pref, sum_range_succ] at p ⊢
    omega

theorem pref_bound (f : ℕ → ℤ) (a b : ℕ) (ab : a ≤ b) (h : ∀ i, -1 ≤ f i ∧ f i ≤ 1) :
    -(b - a:ℕ) ≤ pref f b - pref f a ∧ pref f b - pref f a ≤ (b - a:ℕ) := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp
  | succ b ih =>
    by_cases eq : a = b + 1
    · simp [eq]
    · have prev := ih (by omega)
      have last := h b
      simp only [pref, sum_range_succ] at prev ⊢
      omega

def hp (f : ℕ → ℕ → Fin 3) (x y : ℕ) := pref (fun i => edge (f i y) (f (i + 1) y)) x
def vp (f : ℕ → ℕ → Fin 3) (x y : ℕ) := pref (fun i => edge (f x i) (f x (i + 1))) y
def dh (ref f : ℕ → ℕ → Fin 3) (x y : ℕ) := pref (fun i => delta (ref i y) (ref (i + 1) y) (f i y) (f (i + 1) y)) x
def dv (ref f : ℕ → ℕ → Fin 3) (x y : ℕ) := pref (fun i => delta (ref x i) (ref x (i + 1)) (f x i) (f x (i + 1))) y

theorem rim_relative (ref f : ℕ → ℕ → Fin 3) (l r a b : ℕ) :
    2 * Mesh.rim (dh ref f) (dv ref f) l r a b =
      Mesh.rim (hp f) (vp f) l r a b - Mesh.rim (hp ref) (vp ref) l r a b := by
  have hor (x y : ℕ) : 2 * dh ref f x y = hp f x y - hp ref x y :=
    pref_double _ _ _ _ (fun i _ => (delta_facts _ _ _ _).2.2)
  have ver (x y : ℕ) : 2 * dv ref f x y = vp f x y - vp ref x y :=
    pref_double _ _ _ _ (fun i _ => (delta_facts _ _ _ _).2.2)
  simp only [Mesh.rim]
  linarith only [hor r a, hor l a, hor r b, hor l b, ver r b, ver r a, ver l b, ver l a]

end PEqualNP.Outside.L_lib_2799

namespace PEqualNP.Outside.L_lib_2799
open Mesh Finset

def ProperBox (f : ℕ → ℕ → Fin 3) (l r a b : ℕ) :=
 (∀ x, l ≤ x → x < r → ∀ y, a ≤ y → y ≤ b → f x y ≠ f (x + 1) y) ∧
 (∀ x, l ≤ x → x ≤ r → ∀ y, a ≤ y → y < b → f x y ≠ f x (y + 1))

theorem squareFlat : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ d → c ≠ d →
    edge a b + edge b d = edge a c + edge c d := by decide

theorem unit_rim {f : ℕ → ℕ → Fin 3} {x y : ℕ} (h1 : f x y ≠ f (x + 1) y)
    (h2 : f x y ≠ f x (y + 1)) (h3 : f (x + 1) y ≠ f (x + 1) (y + 1))
    (h4 : f x (y + 1) ≠ f (x + 1) (y + 1)) :
    rim (hp f) (vp f) x (x + 1) y (y + 1) = 0 := by
  have face := squareFlat _ _ _ _ h1 h2 h3 h4
  simp only [rim, hp, vp, pref, sum_range_succ]
  omega

theorem box_rim {f : ℕ → ℕ → Fin 3} {l r a b : ℕ} (lr : l ≤ r) (ab : a ≤ b)
    (ok : ProperBox f l r a b) : rim (hp f) (vp f) l r a b = 0 := by
  have tiled := Mesh.tiled (hp f) (vp f) (fun i => l + i) (fun j => a + j) (r - l) (b - a) (by
    intro i hi j hj
    simp only [← Nat.add_assoc]
    apply unit_rim
    · exact ok.1 _ (by omega) (by omega) _ (by omega) (by omega)
    · exact ok.2 _ (by omega) (by omega) _ (by omega) (by omega)
    · exact ok.2 _ (by omega) (by omega) _ (by omega) (by omega)
    · exact ok.1 _ (by omega) (by omega) _ (by omega) (by omega))
  simpa only [Nat.add_zero, show l + (r - l) = r by omega, show a + (b - a) = b by omega] using tiled

theorem box_rel {f g : ℕ → ℕ → Fin 3} {l r a b : ℕ} (lr : l ≤ r) (ab : a ≤ b)
    (p : ProperBox f l r a b) (q : ProperBox g l r a b) : rim (dh f g) (dv f g) l r a b = 0 := by
  have eq := rim_relative f g l r a b
  rw [box_rim lr ab p, box_rim lr ab q] at eq
  omega

theorem ProperBox.restrict {f : ℕ → ℕ → Fin 3} {l r a b l' r' a' b' : ℕ}
    (p : ProperBox f l r a b) (ll : l ≤ l') (rr : r' ≤ r) (aa : a ≤ a') (bb : b' ≤ b) :
    ProperBox f l' r' a' b' := by
  constructor
  · intro x h1 h2 y h3 h4
    exact p.1 _ (by omega) (by omega) _ (by omega) (by omega)
  · intro x h1 h2 y h3 h4
    exact p.2 _ (by omega) (by omega) _ (by omega) (by omega)

theorem integrate_relative {m h : ℕ} {X Y : ℕ → ℕ} (ref f : ℕ → ℕ → Fin 3)
    (cut : ℕ → ℕ → Prop) (ix : ∀ i < m, X i < X (i + 1)) (iy : ∀ j < h, Y j < Y (j + 1))
    (holes : ∀ i < m, ∀ j < h, cut i j →
      rim (hp f) (vp f) (X i) (X (i + 1)) (Y j) (Y (j + 1)) =
      rim (hp ref) (vp ref) (X i) (X (i + 1)) (Y j) (Y (j + 1)))
    (boxes : ∀ i < m, ∀ j < h, ¬cut i j →
      ProperBox ref (X i) (X (i + 1)) (Y j) (Y (j + 1)) ∧ ProperBox f (X i) (X (i + 1)) (Y j) (Y (j + 1))) :
    ∃ p : ℕ → ℕ → ℤ, ∀ i < m, ∀ j < h, ∀ x y, Cell X i x → Cell Y j y →
      p x y = chart (dh ref f) (dv ref f) X Y i j x y ∧
      (x < X (i + 1) → (¬cut i j ∨ y = Y j ∨ y = Y (j + 1)) →
        p (x + 1) y - p x y = delta (ref x y) (ref (x + 1) y) (f x y) (f (x + 1) y)) ∧
      (y < Y (j + 1) → (¬cut i j ∨ x = X i ∨ x = X (i + 1)) →
        p x (y + 1) - p x y = delta (ref x y) (ref x (y + 1)) (f x y) (f x (y + 1))) := by
  classical
  have flat (i) (hi : i < m) (j) (hj : j < h) :
      rim (dh ref f) (dv ref f) (X i) (X (i + 1)) (Y j) (Y (j + 1)) = 0 := by
    by_cases hc : cut i j
    · have eq := rim_relative ref f (X i) (X (i + 1)) (Y j) (Y (j + 1))
      rw [holes i hi j hj hc] at eq
      omega
    · obtain ⟨r, g⟩ := boxes i hi j hj hc
      exact box_rel (ix i hi).le (iy j hj).le r g
  obtain ⟨p, law⟩ := paste _ _ ix iy flat
  refine ⟨p,?_⟩
  intro i hi j hj x y hx hy
  have sides := patch_sides (dh ref f) (dv ref f) (ix i hi) (iy j hj) (flat i hi j hj)
  have subbox (intact : ¬cut i j) (u v s t : ℕ) (lu : X i ≤ u) (uv : u ≤ v) (vr : v ≤ X (i + 1))
      (as_ : Y j ≤ s) (st : s ≤ t) (tb : t ≤ Y (j + 1)) : rim (dh ref f) (dv ref f) u v s t = 0 := by
    obtain ⟨r, g⟩ := boxes _ hi _ hj intact
    exact box_rel uv st (r.restrict lu vr as_ tb) (g.restrict lu vr as_ tb)
  have orig := law i hi j hj x y hx hy
  refine ⟨orig,?_,?_⟩
  · intro next mode
    have hx' : Cell X i (x + 1) := ⟨Nat.le_trans hx.1 (by omega), by omega⟩
    rw [law i hi j hj (x + 1) y hx' hy, orig]
    unfold chart
    rw [add_sub_add_left_eq_sub]
    have d : dh ref f (x + 1) y - dh ref f x y = delta (ref x y) (ref (x + 1) y) (f x y) (f (x + 1) y) := by simp [dh, pref, sum_range_succ]
    rcases mode with intact|rfl|rfl
    · rw [patch_intact_east _ _ (subbox intact _ _ _ _ le_rfl hx.1 hx.2 le_rfl (iy j hj).le le_rfl)
          (subbox intact _ _ _ _ le_rfl hx'.1 hx'.2 le_rfl (iy j hj).le le_rfl)
          (subbox intact _ _ _ _ hx.1 (by omega) hx'.2 le_rfl hy.1 hy.2)]
      exact d
    · rw [sides.1, sides.1]; omega
    · rw [sides.2.1, sides.2.1]; omega
  · intro next mode
    have hy' : Cell Y j (y + 1) := ⟨Nat.le_trans hy.1 (by omega), by omega⟩
    rw [law i hi j hj x (y + 1) hx hy', orig]
    unfold chart
    rw [add_sub_add_left_eq_sub]
    have d : dv ref f x (y + 1) - dv ref f x y = delta (ref x y) (ref x (y + 1)) (f x y) (f x (y + 1)) := by simp [dv, pref, sum_range_succ]
    rcases mode with intact|rfl|rfl
    · rw [patch_intact_north _ _ (subbox intact _ _ _ _ le_rfl hx.1 hx.2 le_rfl (iy j hj).le le_rfl)]
      exact d
    · rw [sides.2.2.1, sides.2.2.1]; omega
    · rw [sides.2.2.2, sides.2.2.2]; omega

end PEqualNP.Outside.L_lib_2799

namespace PEqualNP.Outside.L_lib_2799
open Mesh

theorem chart_bound {m h i j x y : ℕ} {X Y : ℕ → ℕ} (ref f : ℕ → ℕ → Fin 3)
    (ix : ∀ i < m, X i < X (i + 1)) (iy : ∀ j < h, Y j < Y (j + 1))
    (hi : i < m) (hj : j < h) (cx : Cell X i x) (cy : Cell Y j y) :
    let p := chart (dh ref f) (dv ref f) X Y i j x y
    (-(2:ℤ) * (X m + Y h) ≤ p ∧ p ≤ 2 * (X m + Y h)) := by
  dsimp only
  have hb (l r y : ℕ) (lr : l ≤ r) (hi : r ≤ X m) :
      -(X m:ℤ) ≤ dh ref f r y - dh ref f l y ∧ dh ref f r y - dh ref f l y ≤ X m := by
    have z := pref_bound (fun i => delta (ref i y) (ref (i + 1) y) (f i y) (f (i + 1) y)) l r lr
      (fun i => ⟨(delta_facts _ _ _ _).1, (delta_facts _ _ _ _).2.1⟩)
    change _ ≤ pref _ _ - pref _ _ ∧ pref _ _ - pref _ _ ≤ _
    omega
  have vb (a b x : ℕ) (ab : a ≤ b) (hj : b ≤ Y h) :
      -(Y h:ℤ) ≤ dv ref f x b - dv ref f x a ∧ dv ref f x b - dv ref f x a ≤ Y h := by
    have z := pref_bound (fun i => delta (ref x i) (ref x (i + 1)) (f x i) (f x (i + 1))) a b ab
      (fun i => ⟨(delta_facts _ _ _ _).1, (delta_facts _ _ _ _).2.1⟩)
    change _ ≤ pref _ _ - pref _ _ ∧ pref _ _ - pref _ _ ≤ _
    omega
  have rw := monotone_on ix (i:=i + 1) (j:=m) hi le_rfl
  have bh := monotone_on iy (i:=j + 1) (j:=h) hj le_rfl
  have wd := ix i hi
  have ht := iy j hj
  have c1 := hb (X 0) (X i) (Y 0) (monotone_on ix (by omega) hi.le) (by omega)
  have c2 := vb (Y 0) (Y j) (X i) (monotone_on iy (by omega) hj.le) (by omega)
  obtain ⟨xl, xr⟩ := cx
  obtain ⟨ya, yb⟩ := cy
  unfold chart corner patch
  split_ifs
  · have v := vb (Y j) (Y (j + 1)) (X i) ht.le bh
    have u := hb (X i) x (Y (j + 1)) xl (by omega)
    omega
  · have u := hb (X i) (X (i + 1)) (Y j) wd.le rw
    have v := vb (Y j) y (X (i + 1)) ya (by omega)
    omega
  · have u := hb (X i) x (Y j) xl (by omega)
    have v := vb (Y j) y x ya (by omega)
    omega

end PEqualNP.Outside.L_lib_2799

namespace PEqualNP.Outside.L_lib_2799
open Finset Mesh

def outside (f : ℕ → ℕ → Fin 3) (l t a b : ℕ) :=
  hp f t a - hp f l a - (hp f t b - hp f l b) - (vp f l b - vp f l a)

theorem path_change (old new : ℕ → Fin 3) (p : ℕ → ℤ) (a b : ℕ) (ab : a ≤ b)
    (steps : ∀ i, a ≤ i → i < b → p (i + 1) - p i = delta (old i) (old (i + 1)) (new i) (new (i + 1))) :
    let f := fun i => edge (new i) (new (i + 1))
    let g := fun i => edge (old i) (old (i + 1))
    pref f b - pref f a - (pref g b - pref g a) = 2 * (p b - p a) := by
  dsimp only
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp
  | succ b ih =>
    by_cases eq : a = b + 1
    · simp [eq]
    · have z := ih (by omega) (fun i h1 h2 => steps i h1 (by omega))
      have last := steps b (by omega) (by omega)
      have e := (delta_facts (old b) (old (b + 1)) (new b) (new (b + 1))).2.2
      simp only [pref, sum_range_succ] at z ⊢
      omega

theorem outside_change (ref f : ℕ → ℕ → Fin 3) (p : ℕ → ℕ → ℤ) {l t a b : ℕ}
    (lt : l ≤ t) (ab : a ≤ b)
    (bot : ∀ i, l ≤ i → i < t → p (i + 1) a - p i a = delta (ref i a) (ref (i + 1) a) (f i a) (f (i + 1) a))
    (top : ∀ i, l ≤ i → i < t → p (i + 1) b - p i b = delta (ref i b) (ref (i + 1) b) (f i b) (f (i + 1) b))
    (wall : ∀ j, a ≤ j → j < b → p l (j + 1) - p l j = delta (ref l j) (ref l (j + 1)) (f l j) (f l (j + 1))) :
    outside f l t a b = outside ref l t a b + 2 * (p t a - p t b) := by
  have d := path_change (ref · a) (f · a) (p · a) l t lt bot
  have u := path_change (ref · b) (f · b) (p · b) l t lt top
  have w := path_change (ref l) (f l) (p l) a b ab wall
  dsimp only at d u w
  unfold outside hp vp
  linarith only [d, u, w]

theorem path_ends (f : ℕ → Fin 3) (a b : ℕ) (ab : a ≤ b) (legal : ∀ i, a ≤ i → i < b → f i ≠ f (i + 1)) :
    let d := pref (fun i => edge (f i) (f (i + 1))) b - pref (fun i => edge (f i) (f (i + 1))) a
    (d - ((f b).val:ℤ) + (f a).val) % 3 = 0 ∧ (d - (b - a:ℕ)) % 2 = 0 := by
  dsimp only
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp
  | succ b ih =>
    by_cases eq : a = b + 1
    · simp [eq]
    · have z := ih (by omega) (fun i h1 h2 => legal i h1 (by omega))
      have last := step_mod _ _ (legal b (by omega) (by omega))
      have ep : edge (f b) (f (b + 1)) = 1 ∨ edge (f b) (f (b + 1)) = -1 := by unfold edge; split  <;> simp
      simp only [pref, sum_range_succ] at z ⊢
      omega

theorem outside_ends (ref : ℕ → ℕ → Fin 3) {l t a b : ℕ} (lt : l ≤ t) (ab : a ≤ b)
    (bot : ∀ i, l ≤ i → i < t → ref i a ≠ ref (i + 1) a)
    (top : ∀ i, l ≤ i → i < t → ref i b ≠ ref (i + 1) b)
    (wall : ∀ j, a ≤ j → j < b → ref l j ≠ ref l (j + 1)) :
    (outside ref l t a b - ((ref t a).val:ℤ) + (ref t b).val) % 3 = 0 ∧
      (outside ref l t a b + (b - a:ℕ)) % 2 = 0 := by
  have d := path_ends (ref · a) l t lt bot
  have u := path_ends (ref · b) l t lt top
  have w := path_ends (ref l) a b ab wall
  dsimp only at d u w
  unfold outside hp vp
  omega

theorem left_rim (f : ℕ → ℕ → Fin 3) (l t a b : ℕ) :
    rim (hp f) (vp f) l t a b = outside f l t a b + (vp f t b - vp f t a) := by
  unfold rim outside; ring

end PEqualNP.Outside.L_lib_2799

namespace PEqualNP.Outside.L_lib_2799
open Mesh Finset

abbrev Idx (m h : ℕ) := Fin m × Fin h
abbrev Coloring := ℕ → ℕ → Fin 3

structure Frame (m h : ℕ) where
  X : ℕ → ℕ
  Y : ℕ → ℕ
  S : Finset (Idx m h)
  T : Idx m h → ℕ
  hm : 0 < m
  hh : 0 < h
  x0 : X 0 = 0
  y0 : Y 0 = 0
  incX : ∀ i < m, X i < X (i + 1)
  incY : ∀ j < h, Y j < Y (j + 1)
  space : ∀ z ∈ S, X z.1.val + 2 ≤ T z ∧ T z + 2 ≤ X (z.1.val + 1) ∧ Y z.2.val + 2 ≤ Y (z.2.val + 1)

namespace Frame
variable {m h : ℕ} (g : Frame m h)
abbrev l (z : Idx m h) := g.X z.1.val
abbrev r (z : Idx m h) := g.X (z.1.val + 1)
abbrev a (z : Idx m h) := g.Y z.2.val
abbrev b (z : Idx m h) := g.Y (z.2.val + 1)
def box (z : Idx m h) (x y : ℕ) := Cell g.X z.1 x ∧ Cell g.Y z.2 y
def interior (z : Idx m h) (x y : ℕ) := Interior (g.l z) (g.r z) (g.a z) (g.b z) x y
def live (D : Finset (Idx m h)) (x y : ℕ) := ∀ z ∈ g.S, g.l z < x → x < g.r z → g.a z < y → y < g.b z → z ∈ D ∧ x = g.T z
def legal (D : Finset (Idx m h)) (f : Coloring) := ∀ x ≤ g.X m, ∀ y ≤ g.Y h, g.live D x y →
  (x < g.X m → g.live D (x + 1) y → f x y ≠ f (x + 1) y) ∧ (y < g.Y h → g.live D x (y + 1) → f x y ≠ f x (y + 1))
abbrev wind (f : Coloring) (z : Idx m h) := rim (hp f) (vp f) (g.l z) (g.r z) (g.a z) (g.b z)

theorem dim (z : Idx m h) : g.l z < g.r z ∧ g.a z < g.b z ∧ g.r z ≤ g.X m ∧ g.b z ≤ g.Y h :=
  ⟨g.incX _ z.1.isLt, g.incY _ z.2.isLt, monotone_on g.incX (z.1.isLt) le_rfl,
   monotone_on g.incY (z.2.isLt) le_rfl⟩

theorem around {x y : ℕ} (hx : x ≤ g.X m) (hy : y ≤ g.Y h) : ∃ z, g.box z x y := by
  obtain ⟨i, hi, cx⟩ := covered g.hm (show g.X 0 ≤ x by rw [g.x0]; omega) hx
  obtain ⟨j, hj, cy⟩ := covered g.hh (show g.Y 0 ≤ y by rw [g.y0]; omega) hy
  exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), cx, cy⟩

theorem local_live {D : Finset (Idx m h)} {z : Idx m h} {x y : ℕ} (box : g.box z x y) :
    g.live D x y ↔ (z ∈ g.S → g.interior z x y → z ∈ D ∧ x = g.T z) := by
  constructor
  · intro live mem inside
    exact live z mem inside.1 inside.2.1 inside.2.2.1 inside.2.2.2
  · intro ok w hw xl xr ya yb
    have ix := interior_unique g.incX w.1.isLt z.1.isLt ⟨xl, xr⟩ box.1
    have iy := interior_unique g.incY w.2.isLt z.2.isLt ⟨ya, yb⟩ box.2
    obtain rfl : w = z := Prod.ext (Fin.ext ix) (Fin.ext iy)
    exact ok hw ⟨xl, xr, ya, yb⟩

theorem base_loc {z : Idx m h} {x y : ℕ} (box : g.box z x y) :
    g.live ∅ x y ↔ ¬(z ∈ g.S ∧ g.interior z x y) := by
  rw [g.local_live box]
  simp

theorem lift_base {D : Finset (Idx m h)} {x y : ℕ} (base : g.live ∅ x y) : g.live D x y := by
  intro z mem h1 h2 h3 h4
  exact False.elim (notMem_empty _ (base _ mem h1 h2 h3 h4).1)

theorem regular_box {D : Finset (Idx m h)} {f : Coloring} (leg : g.legal D f)
    (z : Idx m h) (open_ : z ∉ g.S) : ProperBox f (g.l z) (g.r z) (g.a z) (g.b z) := by
  have dim := g.dim z
  have on (u v) (hu : Cell g.X z.1 u) (hv : Cell g.Y z.2 v) : g.live D u v :=
    (g.local_live ⟨hu, hv⟩).mpr (fun hz => False.elim (open_ hz))
  constructor
  · intro x lx xr y ay yb
    dsimp only [l, r, a, b] at dim lx xr ay yb
    exact (leg x (by omega) y (by omega) (on x y ⟨lx, by omega⟩ ⟨ay, yb⟩)).1 (by omega)
      (on (x + 1) y ⟨by omega, by omega⟩ ⟨ay, yb⟩)
  · intro x lx xr y ay yb
    dsimp only [l, r, a, b] at dim lx xr ay yb
    exact (leg x (by omega) y (by omega) (on x y ⟨lx, xr⟩ ⟨ay, by omega⟩)).2 (by omega)
      (on x (y + 1) ⟨lx, xr⟩ ⟨by omega, by omega⟩)

theorem axis_not_inside {F : ℕ → ℕ} {n i j : ℕ} (inc : ∀ k < n, F k < F (k + 1)) (hi : i ≤ n) (hj : j < n) :
    ¬(F j < F i ∧ F i < F (j + 1)) := by
  intro ⟨a, b⟩
  by_cases h : i ≤ j
  · exact (not_lt_of_ge (monotone_on inc h hj.le)) a
  · exact (not_lt_of_ge (monotone_on inc (show j + 1 ≤ i by omega) hi)) b

theorem mesh_x (i : ℕ) (hi : i ≤ m) (y : ℕ) : g.live ∅ (g.X i) y := by
  intro z _ xl xr
  exact False.elim (axis_not_inside g.incX hi z.1.isLt ⟨xl, xr⟩)

theorem mesh_y (j : ℕ) (hj : j ≤ h) (x : ℕ) : g.live ∅ x (g.Y j) := by
  intro z _ _ _ ya yb
  exact False.elim (axis_not_inside g.incY hj z.2.isLt ⟨ya, yb⟩)

theorem along {P : ℕ → Prop} (a n : ℕ) (base : P a) (step : ∀ x, a ≤ x → x < n → P x → P (x + 1))
    (an : a ≤ n) : P n := by
  induction n with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact base
  | succ n ih =>
    by_cases eq : a = n + 1
    · simpa [eq] using base
    · exact step n (by omega) (by omega) (ih (fun i hi hn => step i hi (by omega)) (by omega))

theorem propagate (P : ℕ → ℕ → Prop) (base : P 0 0)
    (east : ∀ x < g.X m, ∀ y ≤ g.Y h, g.live ∅ x y → g.live ∅ (x + 1) y → P x y → P (x + 1) y)
    (north : ∀ x ≤ g.X m, ∀ y < g.Y h, g.live ∅ x y → g.live ∅ x (y + 1) → P x y → P x (y + 1)) :
    ∀ x ≤ g.X m, ∀ y ≤ g.Y h, g.live ∅ x y → P x y := by
  have bottom (x) (hx : x ≤ g.X m) : P x 0 := by
    apply along (P:=fun u => P u 0) 0 x base _ (by omega)
    intro t _ ht
    apply east t (by omega) 0 (by omega)  <;> simpa only [g.y0] using g.mesh_y 0 (by omega) _
  have col (i) (hi : i ≤ m) (y) (hy : y ≤ g.Y h) : P (g.X i) y := by
    have bound := monotone_on g.incX hi le_rfl
    apply along 0 y (bottom _ bound) _ (by omega)
    intro t _ ht
    exact north _ bound _ (by omega) (g.mesh_x _ hi _) (g.mesh_x _ hi _)
  have row (j) (hj : j ≤ h) (x) (hx : x ≤ g.X m) : P x (g.Y j) := by
    have bound := monotone_on g.incY hj le_rfl
    have left : P 0 (g.Y j) := by simpa only [g.x0] using col 0 (by omega) (g.Y j) bound
    apply along (P:=fun u => P u (g.Y j)) 0 x left _ (by omega)
    intro t _ ht
    exact east _ (by omega) _ bound (g.mesh_y _ hj _) (g.mesh_y _ hj _)
  intro x hx y hy live
  obtain ⟨z, hz⟩ := g.around hx hy
  have q := (g.base_loc hz).mp live
  by_cases mem : z ∈ g.S
  · obtain ⟨⟨lx, xr⟩, ⟨ay, yb⟩⟩ := hz
    have ee : x = g.l z ∨ x = g.r z ∨ y = g.a z ∨ y = g.b z := by
      simp only [mem, true_and] at q
      unfold interior Interior at q
      dsimp only [l, r, a, b] at q ⊢
      omega
    rcases ee with rfl|rfl|rfl|rfl
    · exact col _ z.1.isLt.le _ hy
    · exact col _ z.1.isLt _ hy
    · exact row _ z.2.isLt.le _ hx
    · exact row _ z.2.isLt _ hx
  · have on (s) (sy : Cell g.Y z.2 s) := (g.base_loc (z:=z) ⟨hz.1, sy⟩).mpr (by simp [mem])
    apply along (g.a z) y (row _ z.2.isLt.le x hx) _ hz.2.1
    intro t at_ ty
    dsimp only [a] at at_
    exact north x hx t (by omega) (on t ⟨at_, by have := hz.2.2; omega⟩)
      (on (t + 1) ⟨by omega, by have := hz.2.2; omega⟩)

end Frame
end PEqualNP.Outside.L_lib_2799

namespace PEqualNP.Outside.L_lib_2799
open Mesh Finset

namespace Frame
variable {m h K : ℕ} (g : Frame m h)
abbrev J (K : ℕ) := Fin (2 * K + 1)
abbrev qBound := 2 * (g.X m + g.Y h) + 2
def EdgeOK (s p q : ℤ) := -1 ≤ s + 2 * (q - p) ∧ s + 2 * (q - p) ≤ 1
def colored (ref : Coloring) (q : ℕ → ℕ → ℤ) : Coloring := fun x y => ink ((ref x y).val + 2 * q x y)
abbrev rawEast (z : Idx m h) (c : Coloring) := rim (hp c) (vp c) (g.l z) (g.T z) (g.a z) (g.b z)
abbrev rawWest (z : Idx m h) (c : Coloring) := rim (hp c) (vp c) (g.T z) (g.r z) (g.a z) (g.b z)
abbrev part (z : Idx m h) (c : Coloring) := outside c (g.l z) (g.T z) (g.a z) (g.b z)
def Graphic (ref : Coloring) (A : ℕ → ℕ → Fin 3 → Bool) (O : Idx m h → Bool)
    (L R : Idx m h → J K → Bool) : Prop :=
  ∃ D f, D ⊆ g.S ∧ g.legal D f ∧
  (∀ x ≤ g.X m, ∀ y ≤ g.Y h, g.live ∅ x y → A x y (f x y) = true) ∧
  ∀ z ∈ g.S, g.wind f z = g.wind ref z ∧ (z ∉ D → O z = true) ∧
    (z ∈ D → ∃ a b, L z a = true ∧ R z b = true ∧ g.rawEast z f = 6 * ((a.val:ℤ) - K) ∧ g.rawWest z f = 6 * ((b.val:ℤ) - K))
def Model (ref : Coloring) (A : ℕ → ℕ → Fin 3 → Bool) (O : Idx m h → Bool)
    (L R : Idx m h → J K → Bool) (q : ℕ → ℕ → ℤ) : Prop :=
  (∀ x ≤ g.X m, ∀ y ≤ g.Y h, -(g.qBound:ℤ) ≤ q x y ∧ q x y ≤ g.qBound) ∧
  (∀ x ≤ g.X m, ∀ y ≤ g.Y h, g.live ∅ x y → A x y (colored ref q x y) = true) ∧
  (∀ x < g.X m, ∀ y ≤ g.Y h, g.live ∅ x y → g.live ∅ (x + 1) y →
      EdgeOK (edge (ref x y) (ref (x + 1) y)) (q x y) (q (x + 1) y)) ∧
  (∀ x ≤ g.X m, ∀ y < g.Y h, g.live ∅ x y → g.live ∅ x (y + 1) →
      EdgeOK (edge (ref x y) (ref x (y + 1))) (q x y) (q x (y + 1))) ∧
  ∀ z ∈ g.S, slitAllowed (g.b z - g.a z) (g.wind ref z) (g.part z ref) (O z) (L z) (R z)
      (q (g.T z) (g.a z) - q (g.T z) (g.b z))

def Incs (ref f : Coloring) (q : ℕ → ℕ → ℤ) : Prop :=
  (∀ x < g.X m, ∀ y ≤ g.Y h, g.live ∅ x y → g.live ∅ (x + 1) y →
      q (x + 1) y - q x y = delta (ref x y) (ref (x + 1) y) (f x y) (f (x + 1) y)) ∧
  (∀ x ≤ g.X m, ∀ y < g.Y h, g.live ∅ x y → g.live ∅ x (y + 1) →
      q x (y + 1) - q x y = delta (ref x y) (ref x (y + 1)) (f x y) (f x (y + 1)))

theorem choose_offset (a b : Fin 3) (q : ℤ) : ∃ t : ℤ, 0 ≤ t ∧ t ≤ 2 ∧ ink (a.val + 2 * (q + t)) = b := by
  let t := (2 * ((b.val:ℤ) - a.val) - q) % 3
  refine ⟨t, by dsimp [t]; omega, by dsimp [t]; omega,?_⟩
  apply Fin.ext
  have hh := ink_val (a.val + 2 * (q + t))
  dsimp [t] at hh ⊢
  omega

theorem advance_color {a b u v : Fin 3} {q p : ℤ} (ab : a ≠ b) (uv : u ≠ v)
    (inc : p - q = delta a b u v) (initial : ink (a.val + 2 * q) = u) : ink (b.val + 2 * p) = v := by
  have h := delta_facts a b u v
  have s := step_mod a b ab
  have t := step_mod u v uv
  have k := ink_val (a.val + 2 * q)
  rw [initial] at k
  apply Fin.ext
  have target := ink_val (b.val + 2 * p)
  omega

theorem offset_all {ref f : Coloring} {q : ℕ → ℕ → ℤ} {D}
    (old : g.legal ∅ ref) (new : g.legal D f) (inc : g.Incs ref f q)
    (center : colored ref q 0 0 = f 0 0) :
    ∀ x ≤ g.X m, ∀ y ≤ g.Y h, g.live ∅ x y → colored ref q x y = f x y := by
  apply g.propagate (fun x y => colored ref q x y = f x y) center
  · intro x hx y hy p r start
    exact advance_color ((old x hx.le y hy p).1 hx r)
      ((new x hx.le y hy (g.lift_base p)).1 hx (g.lift_base r)) (inc.1 _ hx _ hy p r) start
  · intro x hx y hy p r start
    exact advance_color ((old x hx y hy.le p).2 hy r)
      ((new x hx y hy.le (g.lift_base p)).2 hy (g.lift_base r)) (inc.2 _ hx _ hy p r) start

theorem hole_outside {ref f : Coloring} {q : ℕ → ℕ → ℤ} (inc : g.Incs ref f q)
    (z : Idx m h) (t : ℕ) (lt : g.l z ≤ t) (tr : t ≤ g.r z) :
    outside f (g.l z) t (g.a z) (g.b z) = outside ref (g.l z) t (g.a z) (g.b z) + 2 * (q t (g.a z) - q t (g.b z)) := by
  have dim := g.dim z
  apply outside_change ref f q lt dim.2.1.le
  · intro i li it
    exact inc.1 i (by omega) _ (by omega) (g.mesh_y _ z.2.isLt.le _) (g.mesh_y _ z.2.isLt.le _)
  · intro i li it
    exact inc.1 i (by omega) _ (by omega) (g.mesh_y _ z.2.isLt _) (g.mesh_y _ z.2.isLt _)
  · intro j aj jb
    exact inc.2 _ (by omega) j (by omega) (g.mesh_x _ z.1.isLt.le _) (g.mesh_x _ z.1.isLt.le _)

theorem hole_ends {ref : Coloring} (old : g.legal ∅ ref) (z : Idx m h) (mem : z ∈ g.S) :
    (g.part z ref - ((ref (g.T z) (g.a z)).val:ℤ) + (ref (g.T z) (g.b z)).val) % 3 = 0 ∧
      (g.part z ref + (g.b z - g.a z:ℕ)) % 2 = 0 := by
  have dim := g.dim z
  have sp := g.space z mem
  change g.l z + 2 ≤ g.T z ∧ g.T z + 2 ≤ g.r z ∧ g.a z + 2 ≤ g.b z at sp
  apply outside_ends ref (by omega : g.l z ≤ g.T z) dim.2.1.le
  · intro i _ it
    exact (old i (by omega) (g.a z) (by omega) (g.mesh_y _ z.2.isLt.le _)).1 (by omega) (g.mesh_y _ z.2.isLt.le _)
  · intro i _ it
    exact (old i (by omega) (g.b z) (by omega) (g.mesh_y _ z.2.isLt _)).1 (by omega) (g.mesh_y _ z.2.isLt _)
  · intro j _ jb
    exact (old (g.l z) (by omega) j (by omega) (g.mesh_x _ z.1.isLt.le _)).2 (by omega) (g.mesh_x _ z.1.isLt.le _)

end Frame
end PEqualNP.Outside.L_lib_2799

namespace PEqualNP.Outside.L_lib_2799.Frame
open Mesh Finset
variable {m h K : ℕ} (g : Frame m h)

theorem cover_east {x y : ℕ} (hx : x < g.X m) (hy : y ≤ g.Y h) (v : g.live ∅ x y) (w : g.live ∅ (x + 1) y) :
    ∃ z, g.box z x y ∧ x < g.r z ∧ (z ∉ g.S ∨ y = g.a z ∨ y = g.b z) := by
  obtain ⟨i, hi, cx, cw⟩ := common_edge g.hm (show g.X 0 ≤ x by rw [g.x0]; omega) hx
  obtain ⟨j, hj, cy⟩ := covered g.hh (show g.Y 0 ≤ y by rw [g.y0]; omega) hy
  let z : Idx m h := (⟨i, hi⟩, ⟨j, hj⟩)
  have bx : g.box z x y := ⟨cx, cy⟩
  have bw : g.box z (x + 1) y := ⟨cw, cy⟩
  have xr : x + 1 ≤ g.r z := cw.2
  refine ⟨z, bx, by omega,?_⟩
  by_cases mem : z ∈ g.S
  · right
    have q := g.space z mem
    apply slit_east (t:=g.T z) ⟨cx.1, cw.2, cy.1, cy.2⟩ ⟨q.1, q.2.1⟩
    · intro interior
      exact False.elim ((g.base_loc bx).mp v ⟨mem, interior⟩)
    · intro interior
      exact False.elim ((g.base_loc bw).mp w ⟨mem, interior⟩)
  · exact Or.inl mem

theorem cover_north {x y : ℕ} (hx : x ≤ g.X m) (hy : y < g.Y h) (v : g.live ∅ x y) (w : g.live ∅ x (y + 1)) :
    ∃ z, g.box z x y ∧ y < g.b z ∧ (z ∉ g.S ∨ x = g.l z ∨ x = g.r z) := by
  obtain ⟨i, hi, cx⟩ := covered g.hm (show g.X 0 ≤ x by rw [g.x0]; omega) hx
  obtain ⟨j, hj, cy, cw⟩ := common_edge g.hh (show g.Y 0 ≤ y by rw [g.y0]; omega) hy
  let z : Idx m h := (⟨i, hi⟩, ⟨j, hj⟩)
  have bx : g.box z x y := ⟨cx, cy⟩
  have bw : g.box z x (y + 1) := ⟨cx, cw⟩
  have yr : y + 1 ≤ g.b z := cw.2
  refine ⟨z, bx, by omega,?_⟩
  by_cases mem : z ∈ g.S
  · right
    apply baseline_north ⟨cx.1, cx.2, cy.1, cw.2⟩ (g.space z mem).2.2
    · intro interior
      exact (g.base_loc bx).mp v ⟨mem, interior⟩
    · intro interior
      exact (g.base_loc bw).mp w ⟨mem, interior⟩
  · exact Or.inl mem

theorem get_potential {D : Finset (Idx m h)} {ref f : Coloring}
    (old : g.legal ∅ ref) (new : g.legal D f) (winds : ∀ z ∈ g.S, g.wind f z = g.wind ref z) :
    ∃ q : ℕ → ℕ → ℤ, g.Incs ref f q ∧
      (∀ x ≤ g.X m, ∀ y ≤ g.Y h, -(g.qBound:ℤ) ≤ q x y ∧ q x y ≤ g.qBound) ∧
      ∀ x ≤ g.X m, ∀ y ≤ g.Y h, g.live ∅ x y → colored ref q x y = f x y := by
  let cut (i j : ℕ) := ∃ (hi : i < m) (hj : j < h), (⟨i, hi⟩, ⟨j, hj⟩) ∈ g.S
  have exactcut (z : Idx m h) : cut z.1 z.2 ↔ z ∈ g.S := by
    constructor
    · rintro ⟨_, _, hz⟩; exact hz
    · intro hz; exact ⟨z.1.isLt, z.2.isLt, hz⟩
  obtain ⟨p, law⟩ := integrate_relative ref f cut g.incX g.incY (by
    intro i hi j hj x
    exact winds (⟨i, hi⟩, ⟨j, hj⟩) ((exactcut _).mp x)) (by
    intro i hi j hj no
    let z : Idx m h := (⟨i, hi⟩, ⟨j, hj⟩)
    have reg : z ∉ g.S := fun mem => no ((exactcut z).mpr mem)
    exact ⟨g.regular_box old z reg, g.regular_box new z reg⟩)
  obtain ⟨t, tlo, thi, start⟩ := choose_offset (ref 0 0) (f 0 0) (p 0 0)
  let q (x y : ℕ) := p x y + t
  have inc : g.Incs ref f q := by
    constructor
    · intro x hx y hy v w
      obtain ⟨z, bx, xr, mode⟩ := g.cover_east hx hy v w
      have diff := (law _ z.1.isLt _ z.2.isLt x y bx.1 bx.2).2.1 xr (mode.imp (fun no yes => no ((exactcut z).mp yes)) id)
      dsimp [q]; omega
    · intro x hx y hy v w
      obtain ⟨z, bx, yr, mode⟩ := g.cover_north hx hy v w
      have diff := (law _ z.1.isLt _ z.2.isLt x y bx.1 bx.2).2.2 yr (mode.imp (fun no yes => no ((exactcut z).mp yes)) id)
      dsimp [q]; omega
  refine ⟨q, inc,?_, g.offset_all old new inc start⟩
  intro x hx y hy
  obtain ⟨z, bx⟩ := g.around hx hy
  have eq := (law _ z.1.isLt _ z.2.isLt x y bx.1 bx.2).1
  have bound := chart_bound ref f g.incX g.incY z.1.isLt z.2.isLt bx.1 bx.2
  dsimp only at bound
  dsimp [q, qBound]
  omega

theorem actual_slit_sum (f : Coloring) (x a b : ℕ) (ab : a ≤ b) :
    (∑ i ∈ range (b - a), edge (f x (a + i)) (f x (a + (i + 1)))) = vp f x b - vp f x a := by
  have eq := prefix_interval (fun k => edge (f x k) (f x (k + 1))) a (b - a)
  simpa only [vp, pref, show a + (b - a) = b by omega, Nat.add_assoc] using eq

theorem extract {ref : Coloring} (old : g.legal ∅ ref) {A : ℕ → ℕ → Fin 3 → Bool}
    {O : Idx m h → Bool} {L R : Idx m h → J K → Bool} (witness : g.Graphic ref A O L R) :
    ∃ q, g.Model ref A O L R q := by
  obtain ⟨D, f, _, leg, lists, rims⟩ := witness
  obtain ⟨q, inc, bound, colors⟩ := g.get_potential old leg (fun z hz => (rims z hz).1)
  have u (a b c d : Fin 3) (p r : ℤ) (eq : r - p = delta a b c d) : EdgeOK (edge a b) p r := by
    have hh := (delta_facts a b c d).2.2
    have s : edge c d = 1 ∨ edge c d = -1 := by unfold edge; split <;> simp
    unfold EdgeOK; omega
  refine ⟨q, bound, fun x hx y hy vl => by rw [colors x hx y hy vl]; exact lists x hx y hy vl,
    fun x hx y hy v w => u _ _ _ _ _ _ (inc.1 _ hx _ hy v w),
    fun x hx y hy v w => u _ _ _ _ _ _ (inc.2 _ hx _ hy v w),?_⟩
  intro z hz
  by_cases opened : O z = true
  · exact Or.inl opened
  · have inD : z ∈ D := by by_contra n; exact opened ((rims z hz).2.1 n)
    obtain ⟨a, b, la, rb, left, right⟩ := (rims z hz).2.2 inD
    have split := split_x (hp f) (vp f) (g.l z) (g.T z) (g.r z) (g.a z) (g.b z)
    change g.wind f z = g.rawEast z f + g.rawWest z f at split
    have wind := (rims z hz).1
    have dim := g.dim z
    have sp := g.space z hz
    change g.l z + 2 ≤ g.T z ∧ g.T z + 2 ≤ g.r z ∧ g.a z + 2 ≤ g.b z at sp
    have out := g.hole_outside inc z (g.T z) (by omega) (by omega)
    have east := left_rim f (g.l z) (g.T z) (g.a z) (g.b z)
    change g.rawEast z f = outside f (g.l z) (g.T z) (g.a z) (g.b z) + _ at east
    have endpoint := actual_slit_sum f (g.T z) (g.a z) (g.b z) dim.2.1.le
    have bounds := edge_sum_bounds (fun i => f (g.T z) (g.a z + i)) (g.b z - g.a z)
    rw [endpoint] at bounds
    exact Or.inr ⟨a, ⟨la, b, rb, by omega⟩, by dsimp only [part]; omega⟩

end PEqualNP.Outside.L_lib_2799.Frame

namespace PEqualNP.Outside.L_lib_2799.Frame
open Mesh Finset
variable {m h : ℕ} (g : Frame m h)

noncomputable def paint (D : Finset (Idx m h)) (base : Coloring) (paths : Idx m h → ℕ → Fin 3) (x y : ℕ) : Fin 3 := by
  classical
  exact if e : ∃ z ∈ D, g.interior z x y then paths e.choose (y - g.a e.choose) else base x y

theorem paint_base {D : Finset (Idx m h)} {c : Coloring} {paths} (sub : D ⊆ g.S) {x y}
    (live : g.live ∅ x y) : g.paint D c paths x y = c x y := by
  have no : ¬∃ z ∈ D, g.interior z x y := by
    rintro ⟨z, mem, it⟩
    exact notMem_empty _ (live z (sub mem) it.1 it.2.1 it.2.2.1 it.2.2.2).1
  simp [paint, no]

theorem paint_interior {D : Finset (Idx m h)} {c : Coloring} {paths} {z x y} (mem : z ∈ D)
    (it : g.interior z x y) : g.paint D c paths x y = paths z (y - g.a z) := by
  classical
  have e : ∃ w ∈ D, g.interior w x y := ⟨z, mem, it⟩
  have inside := e.choose_spec.2
  have bx : Cell g.X z.1 x := ⟨it.1.le, it.2.1.le⟩
  have by_ : Cell g.Y z.2 y := ⟨it.2.2.1.le, it.2.2.2.le⟩
  have ix := interior_unique g.incX e.choose.1.isLt z.1.isLt ⟨inside.1, inside.2.1⟩ bx
  have iy := interior_unique g.incY e.choose.2.isLt z.2.isLt ⟨inside.2.2.1, inside.2.2.2⟩ by_
  have same : e.choose = z := Prod.ext (Fin.ext ix) (Fin.ext iy)
  simp only [paint, dite_eq_left e, same]

theorem paint_path {D : Finset (Idx m h)} {c : Coloring} {paths : Idx m h → ℕ → Fin 3} (sub : D ⊆ g.S)
    (ends : ∀ z ∈ D, paths z 0 = c (g.T z) (g.a z) ∧ paths z (g.b z - g.a z) = c (g.T z) (g.b z))
    {z : Idx m h} (mem : z ∈ D) {y : ℕ} (lo : g.a z ≤ y) (hi : y ≤ g.b z) :
    g.paint D c paths (g.T z) y = paths z (y - g.a z) := by
  by_cases bottom : y = g.a z
  · rw [bottom, g.paint_base sub (g.mesh_y _ z.2.isLt.le _), Nat.sub_self, (ends z mem).1]
  by_cases top : y = g.b z
  · rw [top, g.paint_base sub (g.mesh_y _ z.2.isLt _), (ends z mem).2]
  have sp := g.space z (sub mem)
  change g.l z + 2 ≤ g.T z ∧ g.T z + 2 ≤ g.r z ∧ g.a z + 2 ≤ g.b z at sp
  exact g.paint_interior mem ⟨by omega, by omega, by omega, by omega⟩

theorem paint_legal {D : Finset (Idx m h)} {c : Coloring} {paths : Idx m h → ℕ → Fin 3}
    (sub : D ⊆ g.S) (old : g.legal ∅ c)
    (ends : ∀ z ∈ D, paths z 0 = c (g.T z) (g.a z) ∧ paths z (g.b z - g.a z) = c (g.T z) (g.b z))
    (steps : ∀ z ∈ D, ∀ i < g.b z - g.a z, paths z i ≠ paths z (i + 1)) : g.legal D (g.paint D c paths) := by
  intro x hx y hy vl
  constructor
  · intro edge vl'
    obtain ⟨i, hi, cx, cw⟩ := common_edge g.hm (show g.X 0 ≤ x by rw [g.x0]; omega) edge
    obtain ⟨j, hj, cy⟩ := covered g.hh (show g.Y 0 ≤ y by rw [g.y0]; omega) hy
    let z : Idx m h := (⟨i, hi⟩, ⟨j, hj⟩)
    have bx : g.box z x y := ⟨cx, cy⟩
    have bw : g.box z (x + 1) y := ⟨cw, cy⟩
    have both : g.live ∅ x y ∧ g.live ∅ (x + 1) y := by
      by_cases mem : z ∈ g.S
      · have sp := g.space z mem
        have axis := slit_east (l:=g.l z) (r:=g.r z) (a:=g.a z) (b:=g.b z) (t:=g.T z)
          ⟨cx.1, cw.2, cy.1, cy.2⟩ ⟨sp.1, sp.2.1⟩
          (fun it => ((g.local_live bx).mp vl mem it).2) (fun it => ((g.local_live bw).mp vl' mem it).2)
        rcases axis with rfl|rfl
        · exact ⟨g.mesh_y _ z.2.isLt.le _, g.mesh_y _ z.2.isLt.le _⟩
        · exact ⟨g.mesh_y _ z.2.isLt _, g.mesh_y _ z.2.isLt _⟩
      · exact ⟨(g.base_loc bx).mpr (by simp [mem]), (g.base_loc bw).mpr (by simp [mem])⟩
    rw [g.paint_base sub both.1, g.paint_base sub both.2]
    exact (old _ hx _ hy both.1).1 edge both.2
  · intro edge vl'
    obtain ⟨i, hi, cx⟩ := covered g.hm (show g.X 0 ≤ x by rw [g.x0]; omega) hx
    obtain ⟨j, hj, cy, cw⟩ := common_edge g.hh (show g.Y 0 ≤ y by rw [g.y0]; omega) edge
    let z : Idx m h := (⟨i, hi⟩, ⟨j, hj⟩)
    have bx : g.box z x y := ⟨cx, cy⟩
    have bw : g.box z x (y + 1) := ⟨cx, cw⟩
    by_cases both : g.live ∅ x y ∧ g.live ∅ x (y + 1)
    · rw [g.paint_base sub both.1, g.paint_base sub both.2]
      exact (old _ hx _ hy both.1).2 edge both.2
    have any : (z ∈ g.S ∧ g.interior z x y) ∨ (z ∈ g.S ∧ g.interior z x (y + 1)) := by
      by_contra! no
      exact both ⟨(g.base_loc bx).mpr (fun h => no.1 h.1 h.2), (g.base_loc bw).mpr (fun h => no.2 h.1 h.2)⟩
    have owned : z ∈ D ∧ x = g.T z := any.elim (fun h => (g.local_live bx).mp vl h.1 h.2)
      (fun h => (g.local_live bw).mp vl' h.1 h.2)
    obtain ⟨mem, rfl⟩ := owned
    have lo : g.a z ≤ y := cy.1
    have hi' : y + 1 ≤ g.b z := cw.2
    rw [g.paint_path sub ends mem lo (by omega), g.paint_path sub ends mem (by omega) hi']
    have eq : y + 1 - g.a z = (y - g.a z) + 1 := by omega
    rw [eq]
    exact steps z mem _ (by omega)

end PEqualNP.Outside.L_lib_2799.Frame

namespace PEqualNP.Outside.L_lib_2799.Frame
open Mesh Finset
variable {m h K : ℕ} (g : Frame m h)

theorem keep_wind {ref f : Coloring} {q : ℕ → ℕ → ℤ} (inc : g.Incs ref f q) (z : Idx m h) :
    g.wind f z = g.wind ref z := by
  have dim := g.dim z
  have out := g.hole_outside inc z (g.r z) dim.1.le le_rfl
  have right := path_change (ref (g.r z)) (f (g.r z)) (q (g.r z)) (g.a z) (g.b z) dim.2.1.le (by
    intro j aj jb
    exact inc.2 (g.r z) dim.2.2.1 _ (by omega) (g.mesh_x _ z.1.isLt _) (g.mesh_x _ z.1.isLt _))
  change vp f (g.r z) (g.b z) - vp f (g.r z) (g.a z) -
    (vp ref (g.r z) (g.b z) - vp ref (g.r z) (g.a z)) = _ at right
  change rim _ _ _ _ _ _ = rim _ _ _ _ _ _
  rw [left_rim, left_rim]; omega

theorem realize {ref : Coloring} (old : g.legal ∅ ref) {A : ℕ → ℕ → Fin 3 → Bool}
    {O : Idx m h → Bool} {L R : Idx m h → J K → Bool} {q} (model : g.Model ref A O L R q) :
    g.Graphic ref A O L R := by
  classical
  let D := g.S.filter (fun z => O z = false)
  let c := colored ref q
  have sub : D ⊆ g.S := filter_subset _ _
  have choose (z : Idx m h) (mem : z ∈ D) : ∃ (path : ℕ → Fin 3), path 0 = c (g.T z) (g.a z) ∧
      path (g.b z - g.a z) = c (g.T z) (g.b z) ∧ (∀ t < g.b z - g.a z, path t ≠ path (t + 1)) ∧
      ∃ a b, L z a = true ∧ R z b = true ∧
      let left := g.part z ref + 2 * (q (g.T z) (g.a z) - q (g.T z) (g.b z))+
        (∑ i ∈ range (g.b z - g.a z), edge (path i) (path (i + 1)))
      left = 6 * ((a.val:ℤ) - K) ∧ g.wind ref z - left = 6 * ((b.val:ℤ) - K) := by
    obtain ⟨hz, flag⟩ := mem_filter.mp mem
    have menu := model.2.2.2.2 z hz
    rw [flag] at menu
    have e := g.hole_ends old z hz
    have closed := (signed_slit_iff (g.wind ref z) (g.part z ref) (q (g.T z) (g.a z))
      (q (g.T z) (g.b z)) 0 (ref (g.T z) (g.a z)) (ref (g.T z) (g.b z)) (L z) (R z) e.2 e.1).mp menu
    obtain ⟨aa, bb, path, la, rb, first, last, edges, both⟩ := closed
    exact ⟨path, by simpa [c, colored] using first, by simpa [c, colored] using last, edges, aa, bb, la, rb, both⟩
  let paths (z : Idx m h) := if mem : z ∈ D then (choose z mem).choose else fun _ => (0 : Fin 3)
  have pathlaw (z) (mem : z ∈ D) := (choose z mem).choose_spec
  have ends (z) (mem : z ∈ D) :
      paths z 0 = c (g.T z) (g.a z) ∧ paths z (g.b z - g.a z) = c (g.T z) (g.b z) := by
    simpa only [paths, dite_eq_left mem] using And.intro (pathlaw z mem).1 (pathlaw z mem).2.1
  have step (z) (mem : z ∈ D) : ∀ t < g.b z - g.a z, paths z t ≠ paths z (t + 1) := by
    simpa only [paths, dite_eq_left mem] using (pathlaw z mem).2.2.1
  let f := g.paint D c paths
  have same {x y} (v : g.live ∅ x y) : f x y = c x y := g.paint_base sub v
  have result_x {x y} (hx : x < g.X m) (hy : y ≤ g.Y h) (v : g.live ∅ x y) (w : g.live ∅ (x + 1) y) :=
    restore_edge _ _ ((old _ hx.le _ hy v).1 hx w) _ _ (model.2.2.1 _ hx _ hy v w)
  have result_y {x y} (hx : x ≤ g.X m) (hy : y < g.Y h) (v : g.live ∅ x y) (w : g.live ∅ x (y + 1)) :=
    restore_edge _ _ ((old _ hx _ hy.le v).2 hy w) _ _ (model.2.2.2.1 _ hx _ hy v w)
  have base : g.legal ∅ c := by
    intro x hx y hy v
    exact ⟨fun next w => (result_x next hy v w).1, fun next w => (result_y hx next v w).1⟩
  have inc : g.Incs ref f q := by
    constructor
    · intro x hx y hy v w
      rw [same v, same w]
      have e := (result_x hx hy v w).2
      change edge (c x y) (c (x + 1) y) = _ at e
      have d := (delta_facts (ref x y) (ref (x + 1) y) (c x y) (c (x + 1) y)).2.2
      omega
    · intro x hx y hy v w
      rw [same v, same w]
      have e := (result_y hx hy v w).2
      change edge (c x y) (c x (y + 1)) = _ at e
      have d := (delta_facts (ref x y) (ref x (y + 1)) (c x y) (c x (y + 1))).2.2
      omega
  refine ⟨D, f, sub, g.paint_legal sub base ends step,?_,?_⟩
  · intro x hx y hy v
    rw [same v]; exact model.2.1 _ hx _ hy v
  intro z hz
  have whole := g.keep_wind inc z
  refine ⟨whole,?_,?_⟩
  · intro notD
    cases op : O z with
    | true => rfl
    | false => exact False.elim (notD (mem_filter.mpr ⟨hz, op⟩))
  · intro mem
    have sp := g.space z hz
    change g.l z + 2 ≤ g.T z ∧ g.T z + 2 ≤ g.r z ∧ g.a z + 2 ≤ g.b z at sp
    have dim := g.dim z
    obtain ⟨aa, bb, la, rb, eq⟩ := (pathlaw z mem).2.2.2
    have psum : (∑ i ∈ range (g.b z - g.a z), edge (paths z i) (paths z (i + 1))) =
        vp f (g.T z) (g.b z) - vp f (g.T z) (g.a z) := by
      rw [←actual_slit_sum f _ _ _ dim.2.1.le]
      apply sum_congr rfl
      intro i hi
      have bound := mem_range.mp hi
      have e (j : ℕ) (hj : j ≤ g.b z - g.a z) :
          f (g.T z) (g.a z + j) = paths z j := by
        have w := g.paint_path (c:=c) (paths:=paths) sub ends mem
          (y:=g.a z + j) (by omega) (by omega)
        simpa only [Nat.add_sub_cancel_left] using w
      rw [e i (by omega), e (i + 1) (by omega)]
    have out := g.hole_outside inc z (g.T z) (by omega) (by omega)
    have left := left_rim f (g.l z) (g.T z) (g.a z) (g.b z)
    change g.rawEast z f = outside f (g.l z) (g.T z) (g.a z) (g.b z) + _ at left
    have split := split_x (hp f) (vp f) (g.l z) (g.T z) (g.r z) (g.a z) (g.b z)
    change g.wind f z = g.rawEast z f + g.rawWest z f at split
    dsimp only at eq
    simp only [paths, dite_eq_left mem] at psum
    change outside f (g.l z) (g.T z) (g.a z) (g.b z) = g.part z ref + _ at out
    exact ⟨aa, bb, la, rb, by omega, by omega⟩

end PEqualNP.Outside.L_lib_2799.Frame

namespace PEqualNP.Outside.L_lib_2799.Frame
open Finset
variable {m h K : ℕ} (g : Frame m h)
abbrev V := Fin (g.X m + 1) × Fin (g.Y h + 1)
abbrev Ht := Fin (2 * g.qBound + 1)
def read (d : g.Ht) : ℤ := (d.val:ℤ) - g.qBound
def put (v : ℤ) (h : -(g.qBound:ℤ) ≤ v ∧ v ≤ g.qBound) : g.Ht :=
  ⟨(v + g.qBound).toNat, by omega⟩
theorem read_put (v : ℤ) (hr : -(g.qBound:ℤ) ≤ v ∧ v ≤ g.qBound) : g.read (g.put v hr) = v := by
  change (((v + g.qBound).toNat:ℕ):ℤ) - g.qBound = v
  omega
theorem read_bounds (d : g.Ht) : -(g.qBound:ℤ) ≤ g.read d ∧ g.read d ≤ g.qBound := by
  have h := d.isLt
  change d.val < 2 * g.qBound + 1 at h
  unfold read; omega
theorem read_min (a b : g.Ht) : g.read (min a b) = min (g.read a) (g.read b) := by
  rcases le_total a b with h|h
  · have le : a.val ≤ b.val := h
    rw [min_eq_left h, min_eq_left (by unfold read; omega : g.read a ≤ g.read b)]
  · have le : b.val ≤ a.val := h
    rw [min_eq_right h, min_eq_right (by unfold read; omega : g.read b ≤ g.read a)]

def Unary (A : ℕ → ℕ → Fin 3 → Bool) (ref : Coloring) (u : g.V) (d : g.Ht) : Prop :=
  g.live ∅ u.1 u.2 → A u.1 u.2 (ink ((ref u.1 u.2).val + 2 * g.read d)) = true

def straight (ref : Coloring) (u v : g.V) (d e : g.Ht) : Prop :=
  (g.live ∅ u.1 u.2 ∧ g.live ∅ v.1 v.2 ∧
    ((v.1.val = u.1.val + 1 ∧ v.2 = u.2) ∨ (v.1 = u.1 ∧ v.2.val = u.2.val + 1))) →
      EdgeOK (edge (ref u.1 u.2) (ref v.1 v.2)) (g.read d) (g.read e)

def picks (z : Idx m h) (u v : g.V) : Prop :=
  z ∈ g.S ∧ u.1.val = g.T z ∧ u.2.val = g.a z ∧ v.1.val = g.T z ∧ v.2.val = g.b z

def oneMenu (ref : Coloring) (O : Idx m h → Bool) (L R : Idx m h → J K → Bool)
    (z : Idx m h) (u v : g.V) (d e : g.Ht) :=
  g.picks z u v → slitAllowed (g.b z - g.a z) (g.wind ref z) (g.part z ref) (O z) (L z) (R z) (g.read d - g.read e)

def encodedRel (ref : Coloring) (O : Idx m h → Bool) (L R : Idx m h → J K → Bool)
    (u v : g.V) (d e : g.Ht) : Prop :=
  (g.straight ref u v d e ∧ g.straight ref v u e d) ∧
    ∀ z, g.oneMenu ref O L R z u v d e ∧ g.oneMenu ref O L R z v u e d

def Promise (ref : Coloring) (O : Idx m h → Bool) (L R : Idx m h → J K → Bool) := ∀ z ∈ g.S, O z = false →
  ∀ a b, a.val < b.val → signedOK (g.wind ref z) (L z) (R z) a → signedOK (g.wind ref z) (L z) (R z) b →
  (∀ j, a.val < j.val → j.val < b.val → ¬signedOK (g.wind ref z) (L z) (R z) j) →
  3 * (b.val - a.val) ≤ g.b z - g.a z + 1

theorem enc_symm {ref O L R} {x y a b} (v : g.encodedRel (K:=K) ref O L R x y a b) :
    g.encodedRel ref O L R y x b a := ⟨v.1.symm, fun z => (v.2 z).symm⟩

theorem enc_min {ref O L R} (old : g.legal ∅ ref) (gap : g.Promise (K:=K) ref O L R)
    {u v a b c d} (p : g.encodedRel ref O L R u v a b) (q : g.encodedRel ref O L R u v c d) :
    g.encodedRel ref O L R u v (min a c) (min b d) := by
  have st {u v a b c d} (p : g.straight ref u v a b) (q : g.straight ref u v c d) :
      g.straight ref u v (min a c) (min b d) := by
    intro h
    have s := p h
    have t := q h
    simp only [EdgeOK, read_min] at s t ⊢
    exact min_differences (P:=fun delta => -1 ≤ edge (ref u.1 u.2) (ref v.1 v.2) + 2 * delta ∧
      edge (ref u.1 u.2) (ref v.1 v.2) + 2 * delta ≤ 1) (by intros; omega) s t
  have mn {z u v a b c d} (p : g.oneMenu ref O L R z u v a b) (q : g.oneMenu ref O L R z u v c d) :
      g.oneMenu ref O L R z u v (min a c) (min b d) := by
    intro pick
    rw [g.read_min, g.read_min]
    exact min_differences (fun ha hc => slit_interval (g.wind ref z) (g.part z ref) (O z) (L z) (R z) (g.hole_ends old z pick.1).2 (gap z pick.1) ha hc) (p pick) (q pick)
  exact ⟨⟨st p.1.1 q.1.1, st p.1.2 q.1.2⟩, fun z => ⟨mn (p.2 z).1 (q.2 z).1, mn (p.2 z).2 (q.2 z).2⟩⟩

end PEqualNP.Outside.L_lib_2799.Frame

namespace PEqualNP.Outside.L_lib_2799.Frame
open Finset
variable {m h K : ℕ} (g : Frame m h)

def point (x y : ℕ) (hx : x ≤ g.X m) (hy : y ≤ g.Y h) : g.V := (⟨x, by omega⟩, ⟨y, by omega⟩)
def extend (s : g.V → g.Ht) (x y : ℕ) : ℤ :=
  if h : x ≤ g.X m ∧ y ≤ g.Y h then g.read (s (g.point x y h.1 h.2)) else 0
theorem extend_at (s : g.V → g.Ht) (v : g.V) : g.extend s v.1 v.2 = g.read (s v) := by
  have hv : v.1.val ≤ g.X m ∧ v.2.val ≤ g.Y h := ⟨by have := v.1.isLt; omega, by have := v.2.isLt; omega⟩
  simp [extend, hv, point]

theorem finite_iff {ref : Coloring} {A : ℕ → ℕ → Fin 3 → Bool} {O : Idx m h → Bool}
    {L R : Idx m h → J K → Bool} :
    (∃ s : g.V → g.Ht, (∀ u, g.Unary A ref u (s u)) ∧ Consistent (g.encodedRel ref O L R) s) ↔
      ∃ q, g.Model ref A O L R q := by
  constructor
  · rintro ⟨s, mask, good⟩
    let q := g.extend s
    have atp (x y : ℕ) (hx : x ≤ g.X m) (hy : y ≤ g.Y h) :
        q x y = g.read (s (g.point x y hx hy)) := g.extend_at s (g.point x y hx hy)
    refine ⟨q,?_,?_,?_,?_,?_⟩
    · intro x hx y hy; rw [atp x y hx hy]; exact g.read_bounds _
    · intro x hx y hy live
      unfold colored; rw [atp x y hx hy]
      exact mask (g.point x y hx hy) live
    · intro x hx y hy v w
      let u := g.point x y hx.le hy
      let t := g.point (x + 1) y hx hy
      rw [atp x y hx.le hy, atp (x + 1) y hx hy]
      exact (good u t).1.1 ⟨v, w, Or.inl ⟨rfl, rfl⟩⟩
    · intro x hx y hy v w
      let u := g.point x y hx hy.le
      let t := g.point x (y + 1) hx hy
      rw [atp x y hx hy.le, atp x (y + 1) hx hy]
      exact (good u t).1.1 ⟨v, w, Or.inr ⟨rfl, rfl⟩⟩
    · intro z hz
      have sz := g.dim z
      have sp : g.l z + 2 ≤ g.T z ∧ g.T z + 2 ≤ g.r z ∧ g.a z + 2 ≤ g.b z := g.space z hz
      have tx : g.T z ≤ g.X m := by omega
      have ba : g.a z ≤ g.Y h := by omega
      let bot := g.point (g.T z) (g.a z) tx ba
      let top := g.point (g.T z) (g.b z) tx sz.2.2.2
      rw [atp _ _ tx ba, atp _ _ tx sz.2.2.2]
      exact ((good bot top).2 z).1 ⟨hz, rfl, rfl, rfl, rfl⟩
  · rintro ⟨q, model⟩
    have bound (v : g.V) := model.1 v.1 (by have := v.1.isLt; omega) v.2 (by have := v.2.isLt; omega)
    let s (v : g.V) := g.put (q v.1 v.2) (bound v)
    have rd (v : g.V) : g.read (s v) = q v.1 v.2 := g.read_put _ _
    have straight (u v : g.V) : g.straight ref u v (s u) (s v) := by
      rintro ⟨lu, lv, hv|hv⟩
      · obtain ⟨x, y⟩ := hv
        have step := model.2.2.1 u.1.val (by have := v.1.isLt; omega) u.2.val (by have := u.2.isLt; omega) lu
        rw [rd, rd, x, y]
        simp only [x, y] at lv
        exact step lv
      · obtain ⟨x, y⟩ := hv
        have step := model.2.2.2.1 u.1.val (by have := u.1.isLt; omega) u.2.val (by have := v.2.isLt; omega) lu
        rw [rd, rd, x, y]
        simp only [x, y] at lv
        exact step lv
    have menu (z) (u v : g.V) : g.oneMenu ref O L R z u v (s u) (s v) := by
      rintro ⟨mem, ux, uy, vx, vy⟩
      rw [rd, rd, ux, uy, vx, vy]
      exact model.2.2.2.2 z mem
    refine ⟨s,?_, fun u v => ⟨⟨straight u v, straight v u⟩, fun z => ⟨menu z u v, menu z v u⟩⟩⟩
    intro u live
    rw [rd]
    exact model.2.1 u.1 (by have := u.1.isLt; omega) u.2 (by have := u.2.isLt; omega) live

theorem graph_finite {ref : Coloring} (old : g.legal ∅ ref) {A : ℕ → ℕ → Fin 3 → Bool}
    {O : Idx m h → Bool} {L R : Idx m h → J K → Bool} :
    (∃ s : g.V → g.Ht, (∀ u, g.Unary A ref u (s u)) ∧ Consistent (g.encodedRel ref O L R) s) ↔
      g.Graphic ref A O L R := by
  rw [g.finite_iff]
  exact ⟨fun ⟨_, m⟩ => g.realize old m, g.extract old⟩

end PEqualNP.Outside.L_lib_2799.Frame

namespace PEqualNP.Outside.L_lib_2799.Bank
open scoped Classical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
variable {n m : ℕ}
abbrev Col (m : ℕ) := Fin m → Bool
def raw (x : Fin m → Fin n → Bool) (i : Fin m) := List.ofFn (x i)
def val (x : Fin m → Fin n → Bool) (gs : List Gate) (p : ℕ) : Col m :=
  fun i => ((Circuit.mk gs 0).wires (raw x i)).getD p false
def conj (f g : Col m) : Col m := fun i => f i && g i
def disj (f g : Col m) : Col m := fun i => f i || g i
theorem wirelen (gs : List Gate) (u : List Bool) : ((Circuit.mk gs 0).wires u).length = u.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih => simpa [Circuit.wires, List.foldl_append, Nat.add_assoc] using congrArg Nat.succ ih

theorem old (x : Fin m → Fin n → Bool) (gs : List Gate) (g : Gate) {p} (hp : p < n + gs.length) :
    val x (gs++[g]) p = val x gs p := by
  funext i
  have len := wirelen gs (raw x i)
  rw [show (raw x i).length = n by simp [raw]] at len
  simp only [val, Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (((Circuit.mk gs 0).wires (raw x i)) ++ [_]).getD p false = _
  exact List.getD_append _ _ _ _ (by omega)

theorem fresh (x : Fin m → Fin n → Bool) (gs : List Gate) (g : Gate) (i : Fin m) :
    val x (gs++[g]) (n + gs.length) i = g.op.eval (g.inputs.map fun p => val x gs p i) := by
  have len := wirelen gs (raw x i)
  rw [show (raw x i).length = n by simp [raw]] at len
  simp only [val, Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change ( ((Circuit.mk gs 0).wires (raw x i)) ++ [_]).getD _ false = _
  rw [←len, List.getD_append_right _ _ _ _ (by omega)]
  simp

theorem extendBack (gs : List Gate) (g : Gate) (h : ReadsBack (n) ⟨gs, 0⟩)
    (ok : ∀ p ∈ g.inputs, p < n + gs.length) : ReadsBack (n) ⟨gs++[g], 0⟩ := by
  intro j hj p hp
  simp only [List.length_append, List.length_singleton] at hj
  by_cases hj' : j < gs.length
  · apply h j hj' p
    simpa only [gateAt, List.getD_append _ _ _ _ hj'] using hp
  · obtain rfl : j = gs.length := by omega
    apply ok
    simpa [gateAt, List.getD_append_right _ _ _ _ (le_refl _)] using hp

def Built (x : Fin m → Fin n → Bool) (k : ℕ) (S : Set (Col m)) :=
  ∃ gs : List Gate, Monotone2 ⟨gs, 0⟩ ∧ ReadsBack n ⟨gs, 0⟩ ∧ gs.length ≤ k ∧
    ∀ f ∈ S, ∃ p < n + gs.length, val x gs p = f
variable {x : Fin m → Fin n → Bool} {k : ℕ} {S : Set (Col m)}

theorem start : Built x 0 (Set.range (fun j : Fin n => fun i => x i j)) := by
  refine ⟨[], by simp [Monotone2], by simp [ReadsBack], by simp,?_⟩
  rintro f ⟨j, rfl⟩
  exact ⟨j, by simp, by funext i; simp [val, Circuit.wires, raw]⟩
theorem Built.relax {K : ℕ} {T : Set (Col m)} (ih : Built x k S) (sz : k ≤ K) (sub : T ⊆ S) : Built x K T := by
  obtain ⟨gs, fan, back, le, signal⟩ := ih
  exact ⟨gs, fan, back, le.trans sz, fun f hf => signal f (sub hf)⟩

theorem Built.andGate {f z : Col m} (ih : Built x k S) (hf : f ∈ S) (hg : z ∈ S) : Built x (k + 1) (insert (conj f z) S) := by
  obtain ⟨gs, fan, back, sz, sig⟩ := ih
  obtain ⟨a, ha, ea⟩ := sig _ hf
  obtain ⟨b, hb, eb⟩ := sig _ hg
  let g : Gate := ⟨.and,[a, b]⟩
  refine ⟨gs++[g],?_,?_, by simpa using sz,?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with oj|nj
    · exact fan j oj
    · obtain rfl : j = g := List.mem_singleton.mp nj
      simp [g]
  · apply extendBack _ _ back
    simp_all [g]
  · intro f mem
    rcases mem with rfl|mem
    · refine ⟨n + gs.length, by simp,?_⟩
      funext i; rw [fresh]; simp [g, GateOp.eval, ea, eb, conj]
    · obtain ⟨p, hp, eq⟩ := sig _ mem
      exact ⟨p, by simp; omega, (old _ _ _ hp).trans eq⟩

theorem Built.orGate {f z : Col m} (ih : Built x k S) (hf : f ∈ S) (hg : z ∈ S) : Built x (k + 1) (insert (disj f z) S) := by
  obtain ⟨gs, fan, back, sz, sig⟩ := ih
  obtain ⟨a, ha, ea⟩ := sig _ hf
  obtain ⟨b, hb, eb⟩ := sig _ hg
  let g : Gate := ⟨.or,[a, b]⟩
  refine ⟨gs++[g],?_,?_, by simpa using sz,?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with oj|nj
    · exact fan j oj
    · obtain rfl : j = g := List.mem_singleton.mp nj
      simp [g]
  · apply extendBack _ _ back
    simp_all [g]
  · intro f mem
    rcases mem with rfl|mem
    · refine ⟨n + gs.length, by simp,?_⟩
      funext i; rw [fresh]; simp [g, GateOp.eval, ea, eb, disj]
    · obtain ⟨p, hp, eq⟩ := sig _ mem
      exact ⟨p, by simp; omega, (old _ _ _ hp).trans eq⟩

noncomputable def Grow (x : Fin m → Fin n → Bool) (k : ℕ) (S : Set (Col m))
    (b : ℕ) (f : Col m) := ∃ T, Built x (k + b) T ∧ S ⊆ T ∧ f ∈ T

theorem batch {ι : Type} (s : Finset ι) (F : ι → Col m) (b : ℕ) (H : Built x k S)
    (make : ∀ {K T}, Built x K T → S ⊆ T → ∀ a ∈ s, Grow x K T b (F a)) :
    ∃ T, Built x (k + s.card * b) T ∧ S ⊆ T ∧ ∀ a ∈ s, F a ∈ T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨S, by simpa using H, Set.Subset.rfl, by simp⟩
  | @insert a s fresh ih =>
    obtain ⟨U, hU, sub, allU⟩ := ih (fun h st i hi => make h st i (Finset.mem_insert_of_mem hi))
    obtain ⟨T, hT, ut, hit⟩ := make hU sub a (Finset.mem_insert_self _ _)
    refine ⟨T, by simpa [Finset.card_insert_of_notMem fresh, Nat.add_mul, Nat.add_assoc] using hT, sub.trans ut,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hh
    · exact hit
    · exact ut (allU _ hh)

theorem allFold {ι : Type} (s : Finset ι) (F : ι → Col m) (H : Built x k S)
    (unit : (fun _ => true) ∈ S) (get : ∀ a ∈ s, F a ∈ S) :
    Grow x k S s.card (fun j => decide (∀ a ∈ s, F a j = true)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨S, by simpa using H, Set.Subset.rfl, by simpa using unit⟩
  | @insert a s fr ih =>
    obtain ⟨T, h, st, ft⟩ := ih (fun a ha => get a (Finset.mem_insert_of_mem ha))
    have g := Built.andGate h (st (get a (Finset.mem_insert_self _ _))) ft
    refine ⟨_, by simpa [Finset.card_insert_of_notMem fr, Nat.add_assoc] using g, st.trans (Set.subset_insert _ _),?_⟩
    apply Set.mem_insert_iff.mpr; left
    funext j
    simp [conj, Bool.decide_and]

theorem anyFold {ι : Type} (s : Finset ι) (F : ι → Col m) (H : Built x k S)
    (unit : (fun _ => false) ∈ S) (get : ∀ a ∈ s, F a ∈ S) :
    Grow x k S s.card (fun j => decide (∃ a ∈ s, F a j = true)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨S, by simpa using H, Set.Subset.rfl, by simpa using unit⟩
  | @insert a s fr ih =>
    obtain ⟨T, h, st, ft⟩ := ih (fun a ha => get a (Finset.mem_insert_of_mem ha))
    have g := Built.orGate h (st (get a (Finset.mem_insert_self _ _))) ft
    refine ⟨_, by simpa [Finset.card_insert_of_notMem fr, Nat.add_assoc] using g, st.trans (Set.subset_insert _ _),?_⟩
    apply Set.mem_insert_iff.mpr; left
    funext j
    simp [disj, Bool.decide_or]

end PEqualNP.Outside.L_lib_2799.Bank

namespace PEqualNP.Outside.L_lib_2799.Bank
open Finset
open scoped Classical
variable {m n k : ℕ} {x : Fin m → Fin n → Bool} {S : Set (Col m)}

noncomputable def denote (p : Fin m → Prop) : Col m := fun i => decide (p i)

def Make (x : Fin m → Fin n → Bool) (S : Set (Col m)) (cost : ℕ) (f : Col m) :=
  ∀ {k T}, Built x k T → S ⊆ T → Grow x k T cost f

theorem memo {f : Col m} (hit : f ∈ S) : Make x S 0 f := by
  intro k T b sub
  exact ⟨T, by simpa using b, Set.Subset.rfl, sub hit⟩

theorem make_and {p q : Fin m → Prop} {a b : ℕ}
    (P : Make x S a (denote p)) (Q : Make x S b (denote q)) :
    Make x S (a + b + 1) (denote (fun i => p i ∧ q i)) := by
  intro k T built sub
  obtain ⟨U, bu, tu, pu⟩ := P built sub
  obtain ⟨W, bw, uw, qw⟩ := Q bu (sub.trans tu)
  have add := bw.andGate (uw pu) qw
  refine ⟨_, by simpa [Nat.add_assoc] using add, (tu.trans uw).trans (Set.subset_insert _ _),?_⟩
  apply Set.mem_insert_iff.mpr; left
  funext i
  by_cases hp : p i <;> by_cases hq : q i <;> simp [denote, conj, hp, hq]

theorem make_quant {I : Type} [Fintype I] (isAll : Bool) (p : I → Fin m → Prop) (cost : ℕ)
    (ready : ∀ i, Make x S cost (denote (p i))) (unit : (fun _ : Fin m => isAll) ∈ S) :
    Make x S (Fintype.card I * (cost + 1))
      (denote (fun d => if isAll then ∀ i, p i d else ∃ i, p i d)) := by
  intro k T built sub
  obtain ⟨U, b, tu, hits⟩ := batch (univ : Finset I) (fun i => denote (p i)) cost built
    (fun bt tu i _ => ready i bt (sub.trans tu))
  cases isAll with
  | false =>
    obtain ⟨W, bw, uw, hit⟩ := anyFold univ (fun i => denote (p i)) b (tu (sub unit)) hits
    refine ⟨W, by simpa [Nat.mul_add, Nat.add_assoc] using bw, tu.trans uw,?_⟩
    refine Eq.mp (congrArg (fun F => F ∈ W) ?_) hit
    funext d
    apply Bool.eq_iff_iff.mpr
    simp [denote]
  | true =>
    obtain ⟨W, bw, uw, hit⟩ := allFold univ (fun i => denote (p i)) b (tu (sub unit)) hits
    refine ⟨W, by simpa [Nat.mul_add, Nat.add_assoc] using bw, tu.trans uw,?_⟩
    refine Eq.mp (congrArg (fun F => F ∈ W) ?_) hit
    funext d
    apply Bool.eq_iff_iff.mpr
    simp [denote]

theorem make_all {I : Type} [Fintype I] (p : I → Fin m → Prop) (cost)
    (ready : ∀ i, Make x S cost (denote (p i))) (unit : (fun _ : Fin m => true) ∈ S) :
    Make x S (Fintype.card I * (cost + 1)) (denote (fun d => ∀ i, p i d)) :=
  make_quant true p cost ready unit

theorem make_any {I : Type} [Fintype I] (p : I → Fin m → Prop) (cost)
    (ready : ∀ i, Make x S cost (denote (p i))) (unit : (fun _ : Fin m => false) ∈ S) :
    Make x S (Fintype.card I * (cost + 1)) (denote (fun d => ∃ i, p i d)) :=
  make_quant false p cost ready unit

variable {V D : Type} [Fintype V] [Fintype D] [LinearOrder D]
abbrev Rel (V D : Type) := V → V → D → D → Prop

def stepCost (v d : ℕ) := v * d * (v * (d * 2 + 1) + 1)

theorem build_rounds (R : Fin m → Rel V D) (initial : Fin m → Finset (V × D))
    (ready : ∀ v w a b, denote (fun i => R i v w a b) ∈ S)
    (first : ∀ p, denote (fun i => p ∈ initial i) ∈ S)
    (units : ∀ b : Bool, (fun _ : Fin m => b) ∈ S)
    (B : Built x k S) (r : ℕ) :
    ∃ T, Built x (k + r * stepCost (Fintype.card V) (Fintype.card D)) T ∧ S ⊆ T ∧
      ∀ p, denote (fun i => p ∈ rounds (R i) r (initial i)) ∈ T := by
  induction r with
  | zero => exact ⟨S, by simpa using B, Set.Subset.rfl, first⟩
  | succ r ih =>
    obtain ⟨U, bu, su, avail⟩ := ih
    let count := Fintype.card V * (Fintype.card D * 2 + 1) + 1
    obtain ⟨W, bw, uw, hit⟩ := batch (univ : Finset (V × D))
      (fun p => denote (fun i => p ∈ rounds (R i) (r + 1) (initial i))) count bu (by
        intro K T b ut p _
        have conj_support (y : V) (v : D) : Make x U 1 (denote (fun i => (y, v) ∈ rounds (R i) r (initial i) ∧ R i p.1 y p.2 v)) := make_and (x:=x)
          (memo (avail (y, v))) (memo (su (ready p.1 y p.2 v)))
        have support (y : V) : Make x U (Fintype.card D * 2) (denote (fun i => ∃ v, (y, v) ∈ rounds (R i) r (initial i) ∧ R i p.1 y p.2 v)) := make_any (fun v i => (y, v) ∈ rounds (R i) r (initial i) ∧ R i p.1 y p.2 v)
          1 (conj_support y) (su (units false))
        have all : Make x U (Fintype.card V * (Fintype.card D * 2 + 1)) (denote (fun i => ∀ y, ∃ v, (y, v) ∈ rounds (R i) r (initial i) ∧ R i p.1 y p.2 v)) := make_all _ _ support (su (units true))
        have last := make_and (memo (avail p)) all b ut
        simpa only [count, Nat.zero_add, trim_last, trim, mem_filter] using last)
    refine ⟨W,?_, su.trans uw, fun p => hit p (mem_univ _)⟩
    simpa [stepCost, count, Fintype.card_prod, Nat.succ_mul, Nat.add_assoc] using bw

end PEqualNP.Outside.L_lib_2799.Bank

namespace PEqualNP.Outside.L_lib_2799.Bank
open Finset
open scoped Classical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
variable {m n k : ℕ} {x : Fin m → Fin n → Bool} {S : Set (Col m)}

theorem spend {a b : ℕ} {f : Col m} (le : a ≤ b) (P : Make x S a f) : Make x S b f := by
  intro k T B sub
  obtain ⟨U, bu, tu, hit⟩ := P B sub
  exact ⟨U, bu.relax (by omega) Set.Subset.rfl, tu, hit⟩

theorem make_or {p q : Fin m → Prop} {a b : ℕ}
    (P : Make x S a (denote p)) (Q : Make x S b (denote q)) :
    Make x S (a + b + 1) (denote (fun i => p i ∨ q i)) := by
  intro k T built sub
  obtain ⟨U, bu, tu, pu⟩ := P built sub
  obtain ⟨W, bw, uw, qw⟩ := Q bu (sub.trans tu)
  have add := bw.orGate (uw pu) qw
  refine ⟨_, by simpa [Nat.add_assoc] using add, (tu.trans uw).trans (Set.subset_insert _ _),?_⟩
  apply Set.mem_insert_iff.mpr; left
  funext i
  by_cases hp : p i <;> by_cases hq : q i <;> simp [denote, disj, hp, hq]

theorem fixed (p : Prop) (units : ∀ b : Bool, (fun _ : Fin m => b) ∈ S) :
    Make x S 0 (denote fun _ => p) := memo (units (decide p))

variable {V D : Type} [Fintype V] [Fintype D] [LinearOrder D]

theorem accept (R : Fin m → Rel V D) (initial : Fin m → Finset (V × D))
    (ready : ∀ v w a b, denote (fun i => R i v w a b) ∈ S)
    (first : ∀ p, denote (fun i => p ∈ initial i) ∈ S)
    (units : ∀ b : Bool, (fun _ : Fin m => b) ∈ S)
    (B : Built x k S) :
    let v := Fintype.card V
    let d := Fintype.card D
    ∃ G : Circuit, Monotone2 G ∧ ReadsBack n G ∧
      G.size ≤ k + v * d * stepCost v d + v * (d + 1) ∧ G.output < n + G.size ∧
      ∀ i, (∀ x y a b, R i x y a b → R i y x b a) →
        (∀ x y a b c d, R i x y a b → R i x y c d → R i x y (min a c) (min b d)) →
        ((G.wires (raw x i)).getD G.output false = true ↔
          ∃ f : V → D, (∀ v, (v, f v) ∈ initial i) ∧ Consistent (R i) f) := by
  classical
  dsimp only
  let r := Fintype.card V * Fintype.card D
  obtain ⟨T, bt, st, roundsHit⟩ := build_rounds R initial ready first units B r
  have fiber (v : V) : Make x T (Fintype.card D * (0 + 1))
      (denote (fun i => ∃ a, (v, a) ∈ rounds (R i) r (initial i))) :=
    make_any _ 0 (fun a => memo (roundsHit (v, a))) (st (units false))
  obtain ⟨U, bu, _, hit⟩ := make_all _ _ fiber (st (units true)) bt Set.Subset.rfl
  obtain ⟨gs, mono, back, size, sig⟩ := bu
  obtain ⟨p, pb, ep⟩ := sig _ hit
  refine ⟨⟨gs, p⟩, mono, back, by simpa [Circuit.size, r] using size, pb,?_⟩
  intro i sym closed
  have cap : (initial i).card ≤ r := by simpa [r] using (card_le_univ (initial i))
  have eq := congrFun ep i
  change (val x gs p i = true) ↔ _
  rw [eq]
  simp only [denote, decide_eq_true_eq]
  exact prune_exact (R i) sym closed _ r cap

theorem build_menu {j : ℕ} (op : Fin m → Prop) (left right : Fin j → Fin m → Prop)
    (test : Fin j → Fin j → Prop) (units : ∀ b : Bool, (fun _ : Fin m => b) ∈ S)
    (ow : denote op ∈ S) (lw : ∀ z, denote (left z) ∈ S) (rw : ∀ z, denote (right z) ∈ S) :
    Make x S (j * (j * 3 + 1) + 1) (denote (fun i => op i ∨
      ∃ a b, left a i ∧ right b i ∧ test a b)) := by
  have pair (a b : Fin j) : Make x S 2
      (denote (fun i => left a i ∧ right b i ∧ test a b)) :=
    make_and (memo (lw a)) (make_and (memo (rw b)) (fixed _ units))
  have row (a : Fin j) : Make x S (j * 3)
      (denote (fun i => ∃ b, left a i ∧ right b i ∧ test a b)) := by
    intro k T B sub
    simpa only [Fintype.card_fin] using make_any _ 2 (pair a) (units false) B sub
  have all : Make x S (j * (j * 3 + 1))
      (denote (fun i => ∃ a b, left a i ∧ right b i ∧ test a b)) := by
    intro k T B sub
    simpa only [Fintype.card_fin] using make_any _ (j * 3) row (units false) B sub
  intro k T B sub
  simpa only [Nat.zero_add] using make_or (memo ow) all B sub

end PEqualNP.Outside.L_lib_2799.Bank

namespace PEqualNP.Outside.L_lib_2799.Frame
open Finset Bank
open scoped Classical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
variable {m h K rows n : ℕ} (g : Frame m h)
variable {x : Fin rows → Fin n → Bool} {S : Set (Col rows)}
def menuCost (j : ℕ) := j * (j * 3 + 1) + 1
def columnCost (z j : ℕ) := z * (menuCost j + menuCost j + 1 + 1) + 1
def bankCost (v d z j : ℕ) := (v * v * (d * d)) * columnCost z j + v * d * stepCost v d + v * (d + 1)

theorem make_menu {ref : Coloring} (O : Fin rows → Idx m h → Bool) (L R : Fin rows → Idx m h → J K → Bool)
    (units : ∀ b : Bool, (fun _ : Fin rows => b) ∈ S)
    (ow : ∀ z, denote (fun i => O i z = true) ∈ S)
    (lw : ∀ z a, denote (fun i => L i z a = true) ∈ S) (rw : ∀ z a, denote (fun i => R i z a = true) ∈ S)
    (z : Idx m h) (u v : g.V) (d e : g.Ht) :
    Make x S (menuCost (2 * K + 1)) (denote (fun i => g.oneMenu ref (O i) (L i) (R i) z u v d e)) := by
  classical
  by_cases hit : g.picks z u v
  · let test (a b : J K) := 6 * ((a.val:ℤ) - K + (b.val:ℤ) - K) = g.wind ref z ∧
      -(g.b z - g.a z:ℕ) ≤ 6 * ((a.val:ℤ) - K) - g.part z ref - 2 * (g.read d - g.read e) ∧
      6 * ((a.val:ℤ) - K) - g.part z ref - 2 * (g.read d - g.read e) ≤ (g.b z - g.a z:ℕ)
    have same : denote (fun i => g.oneMenu ref (O i) (L i) (R i) z u v d e) =
        denote (fun i => O i z = true ∨ ∃ a b, L i z a = true ∧ R i z b = true ∧ test a b) := by
      funext i
      apply Bool.eq_iff_iff.mpr
      simp only [denote, decide_eq_true_eq, oneMenu, hit, true_implies, slitAllowed, signedOK, test]
      constructor
      · rintro (op|⟨a, ⟨l, b, r, bal⟩, bounds⟩)
        · exact Or.inl op
        · exact Or.inr ⟨a, b, l, r, bal, bounds⟩
      · rintro (op|⟨a, b, l, r, bal, bounds⟩)
        · exact Or.inl op
        · exact Or.inr ⟨a, ⟨l, b, r, bal⟩, bounds⟩
    rw [same]
    exact build_menu _ _ _ test units (ow z) (lw z) (rw z)
  · have same : denote (fun i => g.oneMenu ref (O i) (L i) (R i) z u v d e) = (fun _ => true) := by
      funext i; simp [denote, oneMenu, hit]
    rw [same]
    exact spend (Nat.zero_le _) (memo (units true))

theorem physical {ref : Coloring} (old : g.legal ∅ ref)
    (A : Fin rows → ℕ → ℕ → Fin 3 → Bool) (O : Fin rows → Idx m h → Bool)
    (L R : Fin rows → Idx m h → J K → Bool)
    (start : Built x 0 S) (units : ∀ b : Bool, (fun _ : Fin rows => b) ∈ S)
    (aw : ∀ u d, denote (fun i => g.Unary (A i) ref u d) ∈ S)
    (ow : ∀ z, denote (fun i => O i z = true) ∈ S)
    (lw : ∀ z a, denote (fun i => L i z a = true) ∈ S) (rw : ∀ z a, denote (fun i => R i z a = true) ∈ S) :
    ∃ G : Circuit, Monotone2 G ∧ ReadsBack n G ∧
      G.size ≤ bankCost (Fintype.card g.V) (Fintype.card g.Ht) (m * h) (2 * K + 1) ∧ G.output < n + G.size ∧
      ∀ i, g.Promise ref (O i) (L i) (R i) →
      ((G.wires (raw x i)).getD G.output false = true ↔
        ∃ s : g.V → g.Ht, (∀ v, g.Unary (A i) ref v (s v)) ∧ Consistent (g.encodedRel ref (O i) (L i) (R i)) s) := by
  classical
  let cost := menuCost (2 * K + 1)
  have make (u v : g.V) (d e : g.Ht) : Make x S (columnCost (m * h) (2 * K + 1))
      (denote (fun i => g.encodedRel ref (O i) (L i) (R i) u v d e)) := by
    have one (z) : Make x S (cost + cost + 1) (denote (fun i =>
        g.oneMenu ref (O i) (L i) (R i) z u v d e ∧ g.oneMenu ref (O i) (L i) (R i) z v u e d)) :=
      make_and (g.make_menu O L R units ow lw rw z u v d e) (g.make_menu O L R units ow lw rw z v u e d)
    have all : Make x S (Fintype.card (Idx m h) * (cost + cost + 1 + 1)) (denote (fun i => ∀ z,
        g.oneMenu ref (O i) (L i) (R i) z u v d e ∧ g.oneMenu ref (O i) (L i) (R i) z v u e d)) :=
      make_all _ _ one (units true)
    intro k T bt st
    simpa only [encodedRel, columnCost, cost, Idx, Fintype.card_prod, Fintype.card_fin, Nat.zero_add] using
      make_and (fixed (g.straight ref u v d e ∧ g.straight ref v u e d) units) all bt st
  let F (p : (g.V × g.V) × (g.Ht × g.Ht)) := denote (fun i => g.encodedRel ref (O i) (L i) (R i) p.1.1 p.1.2 p.2.1 p.2.2)
  obtain ⟨T, bt, st, rel⟩ := batch univ F (columnCost (m * h) (2 * K + 1)) start
    (fun B sub p _ => make p.1.1 p.1.2 p.2.1 p.2.2 B sub)
  let initial (i : Fin rows) := univ.filter (fun p : g.V × g.Ht => g.Unary (A i) ref p.1 p.2)
  have first (p : g.V × g.Ht) : denote (fun i => p ∈ initial i) ∈ T := by
    simpa only [initial, mem_filter, mem_univ, true_and] using st (aw p.1 p.2)
  obtain ⟨G, mo, back, sz, out, acc⟩ := accept (fun i => g.encodedRel ref (O i) (L i) (R i)) initial
    (fun v w a b => rel ((v, w), (a, b)) (mem_univ _)) first (fun b => st (units b)) bt
  refine ⟨G, mo, back,?_, out,?_⟩
  · simpa only [bankCost, card_univ, Fintype.card_prod, Nat.zero_add] using sz
  intro i gap
  simpa only [initial, mem_filter, mem_univ, true_and] using
    acc i (fun _ _ _ _ => g.enc_symm) (fun _ _ _ _ _ _ => g.enc_min old gap)

end PEqualNP.Outside.L_lib_2799.Frame

namespace PEqualNP.Outside.L_lib_2799.Frame
open Bank

private theorem add_pow {B x y a b : ℕ} (base : 2 ≤ B) (p : x ≤ B^a) (q : y ≤ B^b) :
    x + y ≤ B^(max a b + 1) := by
  have nonzero : 1 ≤ B := by omega
  have h1 := p.trans (Nat.pow_le_pow_right nonzero (le_max_left a b))
  have h2 := q.trans (Nat.pow_le_pow_right nonzero (le_max_right a b))
  calc x + y ≤ B^(max a b) * 2 := by omega
       _ ≤ B^(max a b) * B := Nat.mul_le_mul_left _ base
       _ = _ := (pow_succ _ _).symm

private theorem mul_pow {B x y a b : ℕ} (p : x ≤ B^a) (q : y ≤ B^b) : x * y ≤ B^(a + b) := by
  rw [pow_add]; exact Nat.mul_le_mul p q

theorem size_bound {m h K : ℕ} (g : Frame m h) :
    bankCost (Fintype.card g.V) (Fintype.card g.Ht) (m * h) (2 * K + 1) ≤ (64 * (g.X m + g.Y h + K + 2))^36 := by
  let T := 64 * (g.X m + g.Y h + K + 2)
  have Tlarge : 3 ≤ T := by dsimp [T]; omega
  have base : 2 ≤ T := by omega
  have inc_bound {f : ℕ → ℕ} {n : ℕ} (inc : ∀ k < n, f k < f (k + 1)) (i : ℕ) (hi : i ≤ n) : i ≤ f i := by
    induction i with
    | zero => omega
    | succ i ih => have := inc i (by omega); have := ih (by omega); omega
  have wm := inc_bound g.incX m le_rfl
  have hh := inc_bound g.incY h le_rfl
  have small (x : ℕ) (h : x ≤ T) : x ≤ T^1 := by simpa
  have w := small (g.X m + 1) (by dsimp [T]; omega)
  have heightP := small (g.Y h + 1) (by dsimp [T]; omega)
  have v : Fintype.card g.V ≤ T^2 := by simpa only [V, Fintype.card_prod, Fintype.card_fin] using mul_pow w heightP
  have d : Fintype.card g.Ht ≤ T^1 := by simp only [Ht, Fintype.card_fin, pow_one]; dsimp [T, qBound]; omega
  have z : m * h ≤ T^2 := mul_pow (small m (by dsimp [T]; omega)) (small h (by dsimp [T]; omega))
  have j := small (2 * K + 1) (by dsimp [T]; omega)
  have one := small 1 (by omega)
  have two := small 2 base
  have three := small 3 Tlarge
  have menu := add_pow base (mul_pow j (add_pow base (mul_pow j three) one)) one
  have column := add_pow base (mul_pow z (add_pow base (add_pow base (add_pow base menu menu) one) one)) one
  have root := mul_pow (mul_pow (mul_pow v v) (mul_pow d d)) column
  have perRound := mul_pow (mul_pow v d) (add_pow base (mul_pow v (add_pow base (mul_pow d two) one)) one)
  have last := mul_pow v (add_pow base d one)
  have full := add_pow base (add_pow base root (mul_pow (mul_pow v d) perRound)) last
  exact full.trans (Nat.pow_le_pow_right (by omega : 1 ≤ T) (by decide))

end PEqualNP.Outside.L_lib_2799.Frame

namespace PEqualNP.Outside.L_lib_2799.Wires

private theorem flatLength {α : Type} {n k : ℕ} (f : Fin n → List α)
    (hlen : ∀ i, (f i).length = k) :
    (List.ofFn f).flatten.length = n * k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, hlen, ih _ (fun i => hlen i.succ)]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem flatIndex {α : Type} {n k : ℕ} (f : Fin n → List α)
    (hlen : ∀ i, (f i).length = k) (i : Fin n) (j : ℕ) (hj : j < k) (d : α) :
    (List.ofFn f).flatten.getD (i.val * k + j) d = (f i).getD j d := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ ?_ i
    · have h : j < (f 0).length := by simpa [hlen] using hj
      simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left h]
    · intro i
      have h : (f 0).length ≤ i.succ.val * k + j := by
        rw [hlen, Fin.val_succ, Nat.add_mul, Nat.one_mul]
        omega
      have eq : i.succ.val * k + j - (f 0).length = i.val * k + j := by
        rw [hlen, Fin.val_succ, Nat.add_mul, Nat.one_mul]
        omega
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right h, eq]
      simpa only [List.getD_eq_getElem?_getD] using
        ih (fun i => f i.succ) (fun i => hlen i.succ) i

def colors {W H : ℕ} (A : Fin (W + 1) → Fin (H + 1) → Fin 3 → Bool) :=
  (List.ofFn (fun x => (List.ofFn (fun y => List.ofFn (A x y))).flatten)).flatten

def options {m h j : ℕ} (O : Fin m × Fin h → Bool)
    (L R : Fin m × Fin h → Fin j → Bool) :=
  (List.ofFn (fun i : Fin m => (List.ofFn (fun k : Fin h =>
    O (i, k) :: (List.ofFn (L (i, k)) ++ List.ofFn (R (i, k))))).flatten)).flatten

def bits {W H m h j : ℕ} (A : Fin (W + 1) → Fin (H + 1) → Fin 3 → Bool)
    (O : Fin m × Fin h → Bool) (L R : Fin m × Fin h → Fin j → Bool) :=
  colors A ++ options O L R ++ [false, true]

private theorem colorLength {W H : ℕ} (A : Fin (W + 1) → Fin (H + 1) → Fin 3 → Bool) :
    (colors A).length = (W + 1) * ((H + 1) * 3) :=
  flatLength _ (fun _ => flatLength _ (fun _ => List.length_ofFn))

private theorem optionLength {m h j : ℕ} (O : Fin m × Fin h → Bool)
    (L R : Fin m × Fin h → Fin j → Bool) :
    (options O L R).length = m * (h * (1 + 2 * j)) :=
  flatLength _ (fun _ => flatLength _ (fun _ => by simp; omega))

theorem bitsLength {W H m h j : ℕ} (A : Fin (W + 1) → Fin (H + 1) → Fin 3 → Bool)
    (O : Fin m × Fin h → Bool) (L R : Fin m × Fin h → Fin j → Bool) :
    (bits A O L R).length = 3 * (W + 1) * (H + 1) + m * h * (1 + 2 * j) + 2 := by
  simp only [bits, List.length_append, colorLength, optionLength, List.length_cons, List.length_nil]
  ring

private theorem blockIndexLT {n k i j : ℕ} (hi : i < n) (hj : j < k) :
    i * k + j < n * k := calc
  _ < i * k + k := Nat.add_lt_add_left hj _
  _ = (i + 1) * k := by ring
  _ ≤ n * k := Nat.mul_le_mul_right k hi

private theorem appendWithin {α : Type} {a : List α} (b : List α) {i : ℕ} (hi : i < a.length) (d : α) :
    (a ++ b).getD i d = a.getD i d := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hi]

private theorem appendOffset {α : Type} (a b : List α) (i : ℕ) (d : α) :
    (a ++ b).getD (a.length + i) d = b.getD i d := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

private theorem fnIndex {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn f).getD i.val d = f i := by
  simp [List.getD_eq_getElem?_getD, i.isLt]

def colorWire {W H : ℕ} (x : Fin (W + 1)) (y : Fin (H + 1)) (c : Fin 3) :=
  x.val * ((H + 1) * 3) + (y.val * 3 + c.val)

def menuWire (W H j : ℕ) {m h : ℕ} (i : Fin m) (k : Fin h) (r : ℕ) :=
  (W + 1) * ((H + 1) * 3) + (i.val * (h * (1 + 2 * j)) + (k.val * (1 + 2 * j) + r))

def constantWire (W H m h j : ℕ) (b : Bool) :=
  ((W + 1) * ((H + 1) * 3) + m * (h * (1 + 2 * j))) + b.toNat

theorem colorWireLT {W H m h j : ℕ} (x : Fin (W + 1)) (y : Fin (H + 1)) (c : Fin 3) :
    colorWire x y c < 3 * (W + 1) * (H + 1) + m * h * (1 + 2 * j) + 2 := by
  have hx := blockIndexLT x.isLt (blockIndexLT y.isLt c.isLt)
  unfold colorWire
  have eq : (W + 1) * ((H + 1) * 3) = 3 * (W + 1) * (H + 1) := by ring
  rw [eq] at hx
  omega

theorem menuWireLT (W H j : ℕ) {m h : ℕ} (i : Fin m) (k : Fin h) {r : ℕ} (hr : r < 1 + 2 * j) :
    menuWire W H j i k r < 3 * (W + 1) * (H + 1) + m * h * (1 + 2 * j) + 2 := by
  have hx := blockIndexLT i.isLt (blockIndexLT k.isLt hr)
  have eq₁ : (W + 1) * ((H + 1) * 3) = 3 * (W + 1) * (H + 1) := by ring
  have eq₂ : m * (h * (1 + 2 * j)) = m * h * (1 + 2 * j) := by ring
  unfold menuWire
  rw [eq₁, ← eq₂]
  omega

theorem constantWireLT (W H m h j : ℕ) (b : Bool) :
    constantWire W H m h j b < 3 * (W + 1) * (H + 1) + m * h * (1 + 2 * j) + 2 := by
  have eq₁ : (W + 1) * ((H + 1) * 3) = 3 * (W + 1) * (H + 1) := by ring
  have eq₂ : m * (h * (1 + 2 * j)) = m * h * (1 + 2 * j) := by ring
  unfold constantWire
  rw [eq₁, eq₂]
  cases b <;> simp

variable {W H m h j : ℕ} (A : Fin (W + 1) → Fin (H + 1) → Fin 3 → Bool)
  (O : Fin m × Fin h → Bool) (L R : Fin m × Fin h → Fin j → Bool)

theorem getColor (x : Fin (W + 1)) (y : Fin (H + 1)) (c : Fin 3) :
    (bits A O L R).getD (colorWire x y c) false = A x y c := by
  have hy := blockIndexLT y.isLt c.isLt
  have hx := blockIndexLT x.isLt hy
  have hc : colorWire x y c < (colors A).length := by simpa [colorWire, colorLength] using hx
  unfold bits
  rw [List.append_assoc, appendWithin _ hc]
  unfold colors colorWire
  rw [flatIndex _ (fun _ => flatLength _ (fun _ => List.length_ofFn)) x _ hy,
      flatIndex _ (fun _ => List.length_ofFn) y _ c.isLt, fnIndex]

private theorem getMenu (i : Fin m) (k : Fin h) (r : ℕ) (hr : r < 1 + 2 * j) :
    (bits A O L R).getD (menuWire W H j i k r) false =
      (O (i, k) :: (List.ofFn (L (i, k)) ++ List.ofFn (R (i, k)))).getD r false := by
  have hk := blockIndexLT k.isLt hr
  have hi := blockIndexLT i.isLt hk
  have hb : i.val * (h * (1 + 2 * j)) + (k.val * (1 + 2 * j) + r) < (options O L R).length := by
    simpa [optionLength] using hi
  unfold bits menuWire
  rw [List.append_assoc, ← colorLength A, appendOffset, appendWithin _ hb]
  unfold options
  rw [flatIndex _ (fun _ => flatLength _ (fun _ => by simp; omega)) i _ hk,
      flatIndex _ (fun _ => by simp; omega) k _ hr]

theorem getOpen (i : Fin m) (k : Fin h) :
    (bits A O L R).getD (menuWire W H j i k 0) false = O (i, k) := by
  rw [getMenu A O L R i k 0 (by omega)]
  rfl

theorem getLeft (i : Fin m) (k : Fin h) (a : Fin j) :
    (bits A O L R).getD (menuWire W H j i k (a.val + 1)) false = L (i, k) a := by
  rw [getMenu A O L R i k _ (by have := a.isLt; omega)]
  change (List.ofFn (L (i, k)) ++ List.ofFn (R (i, k))).getD a.val false = _
  rw [appendWithin _ (by simp), fnIndex]

theorem getRight (i : Fin m) (k : Fin h) (a : Fin j) :
    (bits A O L R).getD (menuWire W H j i k (j + a.val + 1)) false = R (i, k) a := by
  rw [getMenu A O L R i k _ (by have := a.isLt; omega)]
  change (List.ofFn (L (i, k)) ++ List.ofFn (R (i, k))).getD (j + a.val) false = _
  simpa only [List.length_ofFn, fnIndex] using
    appendOffset (List.ofFn (L (i, k))) (List.ofFn (R (i, k))) a.val false

theorem getConstant (b : Bool) :
    (bits A O L R).getD (constantWire W H m h j b) false = b := by
  unfold bits constantWire
  rw [← colorLength A, ← optionLength O L R, ← List.length_append, appendOffset]
  cases b <;> rfl

end PEqualNP.Outside.L_lib_2799.Wires

namespace PEqualNP.Outside.L_lib_2799.Frame
open Bank Wires
open scoped Classical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

variable {m h : ℕ} (g : Frame m h)
abbrev ColorData := Fin (g.X m + 1) → Fin (g.Y h + 1) → Fin 3 → Bool
abbrev Assign (K : ℕ) := g.ColorData × ((Idx m h → Bool) × ((Idx m h → J K → Bool) × (Idx m h → J K → Bool)))
abbrev width (K : ℕ) := 3 * (g.X m + 1) * (g.Y h + 1) + m * h * (1 + 2 * (2 * K + 1)) + 2
def natColor (A : g.ColorData) (x y : ℕ) (c : Fin 3) : Bool :=
  if e : x ≤ g.X m ∧ y ≤ g.Y h then A ⟨x, by omega⟩ ⟨y, by omega⟩ c else false
theorem natColor_at (A : g.ColorData) (v : g.V) (c : Fin 3) : g.natColor A v.1 v.2 c = A v.1 v.2 c := by
  have h : v.1.val ≤ g.X m ∧ v.2.val ≤ g.Y h := ⟨by have := v.1.isLt; omega, by have := v.2.isLt; omega⟩
  simp [natColor, h]

theorem output (K : ℕ) (ref : Coloring) (old : g.legal ∅ ref) :
    ∃ G : Circuit, Monotone2 G ∧ ReadsBack (g.width K) G ∧ G.size ≤ (64 * (g.X m + g.Y h + K + 2))^36 ∧
      G.output < g.width K + G.size ∧ ∀ (A : g.ColorData) (O : Idx m h → Bool) (L R : Idx m h → J K → Bool),
        g.Promise ref O L R →
        ((G.wires (bits A O L R)).getD G.output false = true ↔ g.Graphic ref (g.natColor A) O L R) := by
  classical
  let rows := Fintype.card (g.Assign K)
  let eqv := Fintype.equivFin (g.Assign K)
  let sample (i : Fin rows) := eqv.symm i
  let A (i : Fin rows) := (sample i).1
  let O (i : Fin rows) := (sample i).2.1
  let L (i : Fin rows) := (sample i).2.2.1
  let R (i : Fin rows) := (sample i).2.2.2
  let bs (i : Fin rows) := bits (A i) (O i) (L i) (R i)
  have len (i : Fin rows) : (bs i).length = g.width K := bitsLength _ _ _ _
  let x (i : Fin rows) (p : Fin (g.width K)) := (bs i).getD p.val false
  let S := Set.range (fun p : Fin (g.width K) => fun i => x i p)
  have col {f : Col rows} (p : ℕ) (hp : p < g.width K) (hit : ∀ i, (bs i).getD p false = f i) : f ∈ S :=
    ⟨⟨p, hp⟩, funext hit⟩
  have units (b : Bool) : (fun _ : Fin rows => b) ∈ S :=
    col (constantWire (g.X m) (g.Y h) m h (2 * K + 1) b) (constantWireLT _ _ _ _ _ _) (fun _ => getConstant _ _ _ _ b)
  have form {f : Fin rows → Bool} (hit : f ∈ S) : denote (fun i => f i = true) ∈ S := by
    have eq : denote (fun i => f i = true) = f := by funext i; simp [denote]
    rwa [eq]
  have aw (u : g.V) (d : g.Ht) : denote (fun i => g.Unary (g.natColor (A i)) ref u d) ∈ S := by
    by_cases live : g.live ∅ u.1 u.2
    · let c := ink ((ref u.1 u.2).val + 2 * g.read d)
      have raw : (fun i => A i u.1 u.2 c) ∈ S := col (colorWire u.1 u.2 c)
        (colorWireLT (m:=m) (h:=h) (j:=2 * K + 1) _ _ _) (fun i => getColor (A i) (O i) (L i) (R i) _ _ _)
      simpa only [Unary, live, true_implies, natColor_at, c] using form raw
    · have eq : denote (fun i => g.Unary (g.natColor (A i)) ref u d) = (fun _ => true) := by
        funext i; simp [denote, Unary, live]
      rw [eq]; exact units true
  have ow (z : Idx m h) : denote (fun i => O i z = true) ∈ S := form (col (menuWire (g.X m) (g.Y h) (2 * K + 1) z.1 z.2 0)
    (menuWireLT _ _ _ _ _ (by omega)) (fun i => getOpen (A i) (O i) (L i) (R i) z.1 z.2))
  have lw (z : Idx m h) (a : J K) : denote (fun i => L i z a = true) ∈ S := form (col (menuWire (g.X m) (g.Y h) (2 * K + 1) z.1 z.2 (a.val + 1))
    (menuWireLT _ _ _ _ _ (by have := a.isLt; omega)) (fun i => getLeft (A i) (O i) (L i) (R i) z.1 z.2 a))
  have rw' (z : Idx m h) (a : J K) : denote (fun i => R i z a = true) ∈ S := form
    (col (menuWire (g.X m) (g.Y h) (2 * K + 1) z.1 z.2 ((2 * K + 1) + a.val + 1))
      (menuWireLT _ _ _ _ _ (by have := a.isLt; omega)) (fun i => getRight (A i) (O i) (L i) (R i) z.1 z.2 a))
  obtain ⟨G, mo, back, sz, out, acc⟩ := g.physical (x:=x) old (fun i => g.natColor (A i)) O L R
    (start (x:=x)) units aw ow lw rw'
  refine ⟨G, mo, back, sz.trans (size_bound g), out,?_⟩
  intro aa oo ll rr gap
  let d : g.Assign K := (aa, oo, ll, rr)
  let i : Fin rows := eqv d
  have sm : sample i = d := eqv.symm_apply_apply d
  have bits_eq : raw x i = bs i := by
    apply List.ext_getElem
    · simp [raw, len]
    · intro j h1 h2
      simp only [raw, List.getElem_ofFn, x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  have app := acc i (by simpa only [A, O, L, R, sm, d] using gap)
  rw [bits_eq] at app
  have res := app.trans (g.graph_finite old)
  simpa only [bs, A, O, L, R, sm, d] using res

end PEqualNP.Outside.L_lib_2799.Frame

namespace PEqualNP.Outside.L_lib_2799.Frame
open Finset Mesh
def postedRim (f : Coloring) (l r a b : ℕ) : ℤ :=
 (∑ i ∈ range (r - l), edge (f (l + i) a) (f (l + i + 1) a)) +
 (∑ i ∈ range (b - a), edge (f r (a + i)) (f r (a + i + 1))) -
 (∑ i ∈ range (r - l), edge (f (l + i) b) (f (l + i + 1) b)) -
 (∑ i ∈ range (b - a), edge (f l (a + i)) (f l (a + i + 1)))

theorem posted_rim (f : Coloring) {l r a b : ℕ} (x : l ≤ r) (y : a ≤ b) :
    postedRim f l r a b = rim (hp f) (vp f) l r a b := by
  have ex (y : ℕ) := prefix_interval (fun u => edge (f u y) (f (u + 1) y)) l (r - l)
  have ey (x : ℕ) := prefix_interval (fun v => edge (f x v) (f x (v + 1))) a (b - a)
  unfold postedRim
  rw [ex, ex, ey, ey, show l + (r - l) = r by omega, show a + (b - a) = b by omega]
  rfl

variable {m h K : ℕ} (g : Frame m h)
def postedOk (ref : Coloring) (L R : Idx m h → J K → Bool) (z : Idx m h) (a : J K) :=
  L z a = true ∧ ∃ b, R z b = true ∧ 6 * (((a.val:ℤ) - K) + ((b.val:ℤ) - K)) = postedRim ref (g.l z) (g.r z) (g.a z) (g.b z)

theorem posted_ok {ref : Coloring} {L R : Idx m h → J K → Bool} (z : Idx m h) (a : J K) :
    g.postedOk ref L R z a ↔ signedOK (g.wind ref z) (L z) (R z) a := by
  unfold postedOk signedOK
  rw [posted_rim ref (g.dim z).1.le (g.dim z).2.1.le]
  exact and_congr_right fun _ => exists_congr fun b => and_congr_right fun _ => by
    have eq : ((a.val:ℤ) - K) + ((b.val:ℤ) - K) = (a.val:ℤ) - K + b.val - K := by ring
    rw [eq]

def postedGraphic (ref : Coloring) (A : g.ColorData) (O : Idx m h → Bool) (L R : Idx m h → J K → Bool) :=
  ∃ D f, D ⊆ g.S ∧ g.legal D f ∧
    (∀ x : Fin (g.X m + 1), ∀ y : Fin (g.Y h + 1), g.live ∅ x y → A x y (f x y) = true) ∧
    ∀ z ∈ g.S, postedRim f (g.l z) (g.r z) (g.a z) (g.b z) = postedRim ref (g.l z) (g.r z) (g.a z) (g.b z) ∧
      (z ∉ D → O z = true) ∧ (z ∈ D → ∃ a b, L z a = true ∧ R z b = true ∧
        postedRim f (g.l z) (g.T z) (g.a z) (g.b z) = 6 * ((a.val:ℤ) - K) ∧
        postedRim f (g.T z) (g.r z) (g.a z) (g.b z) = 6 * ((b.val:ℤ) - K))

theorem posted_graphic {ref : Coloring} {A : g.ColorData} {O : Idx m h → Bool} {L R : Idx m h → J K → Bool} :
    g.Graphic ref (g.natColor A) O L R ↔ g.postedGraphic ref A O L R := by
  apply exists_congr; intro D
  apply exists_congr; intro f
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr
  · constructor
    · intro hw x y live
      simpa only [g.natColor_at A (x, y)] using hw x (by have := x.isLt; omega) y (by have := y.isLt; omega) live
    · intro hw x hx y hy live
      have eq := g.natColor_at A (g.point x y hx hy) (f x y)
      exact eq.trans (hw _ _ live)
  · apply forall_congr'; intro z
    apply forall_congr'; intro hz
    have dim := g.dim z
    have sp : g.l z + 2 ≤ g.T z ∧ g.T z + 2 ≤ g.r z ∧ g.a z + 2 ≤ g.b z := g.space z hz
    simp only [posted_rim f dim.1.le dim.2.1.le, posted_rim ref dim.1.le dim.2.1.le,
      posted_rim f (show g.l z ≤ g.T z by omega) dim.2.1.le, posted_rim f (show g.T z ≤ g.r z by omega) dim.2.1.le,
      wind, rawEast, rawWest]

end PEqualNP.Outside.L_lib_2799.Frame

open PEqualNP.Outside.L_lib_2799

namespace PEqualNP.Outside.L_lib_2799

theorem signed_step_eq (a b : Fin 3) (d : Decidable ((a.val+1)%3=b.val)) :
    @ite ℤ ((a.val+1)%3=b.val) d 1 (-1) = edge a b := by
  by_cases h : (a.val+1)%3=b.val <;> simp [edge,h]

end PEqualNP.Outside.L_lib_2799

theorem PEqualNP.Outside.L_lib_2799 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m h K : Nat, 0 < m → 0 < h → ∀ X Y : Nat → Nat,
  X 0 = 0 → Y 0 = 0 → (∀ i < m, X i < X (i+1)) → (∀ j < h, Y j < Y (j+1)) →
  let W := X m
  let H := Y h
  let I := Fin m × Fin h
  let J := Fin (2*K+1)
  let C := Nat → Nat → Fin 3
  let x0 := fun z : I => X z.1.val
  let x1 := fun z : I => X (z.1.val+1)
  let y0 := fun z : I => Y z.2.val
  let y1 := fun z : I => Y (z.2.val+1)
  let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
  let east := fun (f : C) (x y n : Nat) => ∑ i ∈ Finset.range n, step (f (x+i) y) (f (x+i+1) y)
  let north := fun (f : C) (x y n : Nat) => ∑ i ∈ Finset.range n, step (f x (y+i)) (f x (y+i+1))
  let rim := fun (f : C) (l r a b : Nat) =>
    east f l a (r-l) + north f r a (b-a) - east f l b (r-l) - north f l a (b-a)
  let val := fun k : J => (k.val : Int)-(K : Int)
  ∀ (S : Finset I) (T : I → Nat),
    (∀ z ∈ S, x0 z+2 ≤ T z ∧ T z+2 ≤ x1 z ∧ y0 z+2 ≤ y1 z) →
    let live := fun (D : Finset I) (x y : Nat) => ∀ z ∈ S,
      x0 z < x → x < x1 z → y0 z < y → y < y1 z → z ∈ D ∧ x = T z
    let legal := fun (D : Finset I) (f : C) => ∀ x ≤ W, ∀ y ≤ H, live D x y →
      (x < W → live D (x+1) y → f x y ≠ f (x+1) y) ∧
      (y < H → live D x (y+1) → f x y ≠ f x (y+1))
    ∀ ref : C, legal ∅ ref →
      let orig := fun z : I => rim ref (x0 z) (x1 z) (y0 z) (y1 z)
      let N := W+H+K+2
      let inputs := 3*(W+1)*(H+1)+m*h*(1+2*(2*K+1))+2
      ∃ G : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 G ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs G ∧
        G.size ≤ (64*N)^36 ∧ G.output < inputs+G.size ∧
        ∀ (A : Fin (W+1) → Fin (H+1) → Fin 3 → Bool)
          (O : I → Bool) (L R : I → J → Bool),
          let opts := (List.ofFn (fun i : Fin m => (List.ofFn (fun j : Fin h =>
            O (i,j) :: (List.ofFn (L (i,j)) ++ List.ofFn (R (i,j))))).flatten)).flatten
          let bits := (List.ofFn (fun x => (List.ofFn (fun y => List.ofFn (A x y))).flatten)).flatten ++ opts ++ [false,true]
          let ok := fun z a => L z a = true ∧ ∃ k : J, R z k = true ∧ 6*(val a + val k) = orig z
          (∀ z ∈ S, O z = false → ∀ a b : J, a.val < b.val → ok z a → ok z b →
            (∀ j : J, a.val < j.val → j.val < b.val → ¬ok z j) →
            3*(b.val-a.val) ≤ y1 z-y0 z+1) →
          ((G.wires bits).getD G.output false = true ↔ ∃ (D : Finset I) (f : C),
            D ⊆ S ∧ legal D f ∧
            (∀ x : Fin (W+1), ∀ y : Fin (H+1), live ∅ x.val y.val → A x y (f x.val y.val) = true) ∧
            ∀ z ∈ S, rim f (x0 z) (x1 z) (y0 z) (y1 z) = orig z ∧
              (z ∉ D → O z = true) ∧ (z ∈ D → ∃ a b : J, L z a = true ∧ R z b = true ∧
                rim f (x0 z) (T z) (y0 z) (y1 z) = 6*val a ∧
                rim f (T z) (x1 z) (y0 z) (y1 z) = 6*val b))) := by
  classical
  dsimp only
  intro m h K hm hh X Y x0 y0 incX incY S T space ref old
  let g : Frame m h := ⟨X,Y,S,T,hm,hh,x0,y0,incX,incY,space⟩
  obtain ⟨G,mono,back,size,out,accept⟩ := g.output K ref old
  refine ⟨G,mono,back,size,out,?_⟩
  intro A O L R gap
  simp only [signed_step_eq] at gap ⊢
  have ok (z : Idx m h) (a : Frame.J K) := g.posted_ok (ref:=ref) (L:=L) (R:=R) z a
  have promise : g.Promise ref O L R := by
    intro z hz flag a b lt ha hb none
    exact gap z hz flag a b lt ((ok z a).mpr ha) ((ok z b).mpr hb)
      (fun j aj jb ok => none j aj jb ((g.posted_ok (ref:=ref) (L:=L) (R:=R) z j).mp ok))
  exact (accept A O L R promise).trans (g.posted_graphic (ref:=ref) (A:=A) (O:=O) (L:=L) (R:=R))
