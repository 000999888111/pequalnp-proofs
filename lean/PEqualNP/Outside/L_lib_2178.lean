import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Tauto
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Nat.Dist
import Mathlib.Order.Int.LeastGreatest

namespace PEqualNP.Outside.L_lib_2178

open SimpleGraph

abbrev Grid (D : Nat) := Fin (D+1) × Fin (D+1)

def band (b l n : Nat) : Prop := n % (b+l) ≤ b

def graph (D b l : Nat) : SimpleGraph (Grid D) where
  Adj u v := (band b l u.1.val ∨ band b l u.2.val) ∧
    (band b l v.1.val ∨ band b l v.2.val) ∧
    Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1
  symm := ⟨by
    intro u v h
    refine ⟨h.2.1, h.1, ?_⟩
    rw [Nat.dist_comm v.1.val u.1.val, Nat.dist_comm v.2.val u.2.val]
    exact h.2.2⟩
  loopless := ⟨by intro u h; simpa using h.2.2⟩

def xy {D : Nat} (u : Grid D) : Int := (u.1.val : Int) + u.2.val

def delta (a c : Fin 3) : Int :=
  if ((c.val : Int) - a.val) % 3 = 1 then 1 else -1

lemma delta_abs (a c : Fin 3) : |delta a c| = 1 := by
  unfold delta
  split <;> decide

lemma unit_cases {z : Int} (h : |z| = 1) : z = 1 ∨ z = -1 := by
  by_cases hz : 0 ≤ z
  · left
    rwa [abs_of_nonneg hz] at h
  · right
    rw [abs_of_nonpos (by omega)] at h
    omega

lemma delta_mod {a c : Fin 3} (h : a ≠ c) :
    (delta a c - ((c.val : Int) - a.val)) % 3 = 0 := by
  unfold delta
  have ha := a.isLt
  have hc := c.isLt
  have hn : a.val ≠ c.val := fun e => h (Fin.ext e)
  split <;> omega

def coord (D n : Nat) : Fin (D+1) := ⟨min n D, by omega⟩

@[simp] lemma coord_val (D n : Nat) (h : n ≤ D) : (coord D n).val = n :=
  min_eq_left h

def colorAt {D : Nat} (f : Grid D → Fin 3) (x y : Nat) : Fin 3 :=
  f (coord D x, coord D y)

lemma at_fin {D : Nat} (f : Grid D → Fin 3) (u : Grid D) :
    colorAt f u.1.val u.2.val = f u := by
  have hx := u.1.isLt
  have hy := u.2.isLt
  unfold colorAt
  congr 1
  exact Prod.ext (Fin.ext (coord_val _ _ (by omega))) (Fin.ext (coord_val _ _ (by omega)))

def integral (g : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => integral g n + g n

lemma integral_forward (g : Nat → Int) (a c : Nat) (hac : a ≤ c)
    (hg : ∀ i, a ≤ i → i < c → |g i| ≤ 1) :
    |integral g c - integral g a| ≤ (c : Int) - a := by
  induction c with
  | zero => have : a = 0 := by omega
            simp [this]
  | succ c ih =>
    by_cases he : a = c+1
    · simp [he]
    have hb : a ≤ c := by omega
    have hrec := ih hb (fun i hi hic => hg i hi (by omega))
    have hn := hg c hb (by omega)
    rw [integral, show integral g c + g c - integral g a =
      (integral g c - integral g a) + g c by omega]
    have ht := abs_add_le (integral g c - integral g a) (g c)
    omega

lemma integral_bound (g : Nat → Int) (a c : Nat) (hg : ∀ i, |g i| ≤ 1) :
    |integral g c - integral g a| ≤ |(c : Int) - a| := by
  rcases le_total a c with h | h
  · rw [abs_of_nonneg (by omega : 0 ≤ (c : Int) - a)]
    exact integral_forward g a c h (fun i _ _ => hg i)
  · rw [abs_sub_comm (integral g c), abs_sub_comm (c : Int),
      abs_of_nonneg (by omega : 0 ≤ (a : Int) - c)]
    exact integral_forward g c a h (fun i _ _ => hg i)

lemma interval_zero (F : Nat → Int) (a c : Nat) (ha : a ≤ c)
    (hf : ∀ i, a ≤ i → i < c → (F (i+1) - F i) % 3 = 0) :
    (F c - F a) % 3 = 0 := by
  induction c with
  | zero => have : a = 0 := by omega
            simp [this]
  | succ c ih =>
    by_cases he : a = c+1
    · simp [he]
    have hb : a ≤ c := by omega
    have hrec := ih hb (fun i hi hic => hf i hi (by omega))
    have hn := hf c hb (by omega)
    omega

lemma interval_const (F : Nat → Int) (a c : Nat) (ha : a ≤ c)
    (hf : ∀ i, a ≤ i → i < c → F (i+1) = F i) : F c = F a := by
  induction c with
  | zero => have : a = 0 := by omega
            simp [this]
  | succ c ih =>
    by_cases he : a = c+1
    · simp [he]
    have hb : a ≤ c := by omega
    exact (hf c hb (by omega)).trans (ih hb (fun i hi hic => hf i hi (by omega)))

lemma adj_h {D b l x y : Nat} (hx : x+1 ≤ D) (hy : y ≤ D)
    (hsite : band b l y ∨ (band b l x ∧ band b l (x+1))) :
    (graph D b l).Adj (coord D x, coord D y) (coord D (x+1), coord D y) := by
  change (_ ∨ _) ∧ (_ ∨ _) ∧ Nat.dist (coord D x).val (coord D (x+1)).val +
    Nat.dist (coord D y).val (coord D y).val = 1
  simp only [coord_val _ _ (by omega : x ≤ D), coord_val _ _ hx, coord_val _ _ hy]
  refine ⟨by tauto, by tauto, ?_⟩
  simp [Nat.dist_eq_sub_of_le (by omega : x ≤ x+1)]

lemma adj_v {D b l x y : Nat} (hx : x ≤ D) (hy : y+1 ≤ D)
    (hsite : band b l x ∨ (band b l y ∧ band b l (y+1))) :
    (graph D b l).Adj (coord D x, coord D y) (coord D x, coord D (y+1)) := by
  change (_ ∨ _) ∧ (_ ∨ _) ∧ Nat.dist (coord D x).val (coord D x).val +
    Nat.dist (coord D y).val (coord D (y+1)).val = 1
  simp only [coord_val _ _ hx, coord_val _ _ (by omega : y ≤ D), coord_val _ _ hy]
  refine ⟨by tauto, by tauto, ?_⟩
  simp [Nat.dist_eq_sub_of_le (by omega : y ≤ y+1)]

def horiz {D : Nat} (f : Grid D → Fin 3) (x y : Nat) : Int :=
  delta (colorAt f x y) (colorAt f (x+1) y)

def vert {D : Nat} (f : Grid D → Fin 3) (x y : Nat) : Int :=
  delta (colorAt f x y) (colorAt f x (y+1))

def X {D : Nat} (f : Grid D → Fin 3) (x y : Nat) : Int :=
  integral (fun i => horiz f i y) x

def Y {D : Nat} (f : Grid D → Fin 3) (x y : Nat) : Int :=
  integral (vert f x) y

lemma square {D b l : Nat} {f : Grid D → Fin 3}
    (hf : ∀ u v, (graph D b l).Adj u v → f u ≠ f v)
    {x y : Nat} (hx : x+1 ≤ D) (hy : y+1 ≤ D)
    (hs : (band b l y ∧ band b l (y+1)) ∨ (band b l x ∧ band b l (x+1))) :
    horiz f x y + vert f (x+1) y = vert f x y + horiz f x (y+1) := by
  have h₁ := delta_mod (hf _ _ (adj_h hx (by omega) (by tauto : band b l y ∨ _)))
  have h₂ := delta_mod (hf _ _ (adj_v hx hy (by tauto : band b l (x+1) ∨ _)))
  have h₃ := delta_mod (hf _ _ (adj_v (by omega : x ≤ D) hy (by tauto : band b l x ∨ _)))
  have h₄ := delta_mod (hf _ _ (adj_h hx hy (by tauto : band b l (y+1) ∨ _)))
  have a₁ := delta_abs (colorAt f x y) (colorAt f (x+1) y)
  have a₂ := delta_abs (colorAt f (x+1) y) (colorAt f (x+1) (y+1))
  have a₃ := delta_abs (colorAt f x y) (colorAt f x (y+1))
  have a₄ := delta_abs (colorAt f x (y+1)) (colorAt f (x+1) (y+1))
  change (horiz f x y - _) % 3 = 0 at h₁
  change (vert f (x+1) y - _) % 3 = 0 at h₂
  change (vert f x y - _) % 3 = 0 at h₃
  change (horiz f x (y+1) - _) % 3 = 0 at h₄
  change |horiz f x y| = 1 at a₁
  change |vert f (x+1) y| = 1 at a₂
  change |vert f x y| = 1 at a₃
  change |horiz f x (y+1)| = 1 at a₄
  rcases unit_cases a₁ with a₁|a₁ <;> rcases unit_cases a₂ with a₂|a₂ <;>
    rcases unit_cases a₃ with a₃|a₃ <;> rcases unit_cases a₄ with a₄|a₄ <;> omega



lemma band_convex {b l a c i : Nat} (hl : 2 ≤ l) (ha : band b l a)
    (hc : band b l c) (hai : a ≤ i) (hic : i ≤ c) (hw : c-a < l) :
    band b l i := by
  unfold band at *
  have hp : 0 < b+l := by omega
  have ha' := Nat.mod_add_div a (b+l)
  have hc' := Nat.mod_add_div c (b+l)
  have hi' := Nat.mod_add_div i (b+l)
  have hd : a / (b+l) ≤ c / (b+l) := Nat.div_le_div_right (by omega)
  have he : a / (b+l) = c / (b+l) := by
    by_contra hn
    have hm : a / (b+l) + 1 ≤ c / (b+l) := by omega
    have hh := Nat.mul_le_mul_left (b+l) hm
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega
  have h₁ : a / (b+l) ≤ i / (b+l) := Nat.div_le_div_right hai
  have h₂ : i / (b+l) ≤ c / (b+l) := Nat.div_le_div_right hic
  have hiq : i / (b+l) = c / (b+l) := by omega
  rw [hiq] at hi'
  omega

-- Across a strip, each needed square has either two full rows or two full columns.
lemma strip_horizontal {D b l A B c x y : Nat} {f : Grid D → Fin 3}
    (hf : ∀ u v, (graph D b l).Adj u v → f u ≠ f v)
    (hl : 2 ≤ l) (hw : B-A < l) (hD : B ≤ D)
    (hx : x+1 ≤ D) (hc₁ : A ≤ c) (hc₂ : c ≤ B) (hy₁ : A ≤ y) (hy₂ : y ≤ B)
    (hanchor : (∃ j, A ≤ j ∧ j ≤ B ∧ band b l j) → band b l c)
    (hsite : band b l y ∨ (band b l x ∧ band b l (x+1))) :
    horiz f x c + Y f (x+1) y - Y f x y -
      (Y f (x+1) c - Y f x c) = horiz f x y := by
  let F : Nat → Int := fun j => Y f (x+1) j - Y f x j - horiz f x j
  have hstep : ∀ j, min y c ≤ j → j < max y c → F (j+1) = F j := by
    intro j hj hk
    have hjD : j+1 ≤ D := by omega
    have hsq : (band b l j ∧ band b l (j+1)) ∨ (band b l x ∧ band b l (x+1)) := by
      rcases hsite with hrow | hcol
      · have hrow' := hanchor ⟨y, hy₁, hy₂, hrow⟩
        have hmin : band b l (min y c) := by rcases le_total y c with h|h <;> simp [Nat.min_eq_left, Nat.min_eq_right, h, hrow, hrow']
        have hmax : band b l (max y c) := by rcases le_total y c with h|h <;> simp [Nat.max_eq_left, Nat.max_eq_right, h, hrow, hrow']
        exact Or.inl ⟨band_convex hl hmin hmax hj (by omega) (by omega),
          band_convex hl hmin hmax (by omega) (by omega) (by omega)⟩
      · exact Or.inr hcol
    have hs := square hf hx hjD hsq
    change Y f (x+1) (j+1) - Y f x (j+1) - horiz f x (j+1) =
      Y f (x+1) j - Y f x j - horiz f x j
    simp only [Y, integral]
    change horiz f x j + vert f (x+1) j = vert f x j + horiz f x (j+1) at hs
    omega
  have h := interval_const F (min y c) (max y c) (by omega) hstep
  have he : F y = F c := by
    rcases le_total y c with hle|hle
    · simpa [min_eq_left hle, max_eq_right hle, eq_comm] using h
    · simpa [min_eq_right hle, max_eq_left hle] using h
  dsimp [F] at he
  omega

lemma dist_cases {a b c d : Nat} (h : Nat.dist a c + Nat.dist b d = 1) :
    (c = a+1 ∧ d = b) ∨ (a = c+1 ∧ d = b) ∨
    (c = a ∧ d = b+1) ∨ (c = a ∧ b = d+1) := by
  rcases le_total a c with h₁|h₁ <;> rcases le_total b d with h₂|h₂
  · rw [Nat.dist_eq_sub_of_le h₁, Nat.dist_eq_sub_of_le h₂] at h
    omega
  · rw [Nat.dist_eq_sub_of_le h₁, Nat.dist_comm b d, Nat.dist_eq_sub_of_le h₂] at h
    omega
  · rw [Nat.dist_comm a c, Nat.dist_eq_sub_of_le h₁, Nat.dist_eq_sub_of_le h₂] at h
    omega
  · rw [Nat.dist_comm a c, Nat.dist_comm b d, Nat.dist_eq_sub_of_le h₁,
      Nat.dist_eq_sub_of_le h₂] at h
    omega

def edgeGood {D : Nat} (f : Grid D → Fin 3) (w : Grid D → Int) (u v : Grid D) : Prop :=
  |w v - w u| = 1 ∧ (w v - w u - ((f v).val - ((f u).val : Int))) % 3 = 0

lemma edgeGood_swap {D : Nat} {f : Grid D → Fin 3} {w : Grid D → Int} {u v : Grid D}
    (h : edgeGood f w v u) : edgeGood f w u v := by
  rw [edgeGood] at *
  exact ⟨by rw [abs_sub_comm]; exact h.1, by have := h.2; omega⟩

lemma strip {D b l A B : Nat} {f : Grid D → Fin 3}
    (hf : ∀ u v, (graph D b l).Adj u v → f u ≠ f v)
    (hl : 2 ≤ l) (hAB : A ≤ B) (hw : B-A < l) (hD : B ≤ D) :
    ∃ w : Grid D → Int, ∀ u v, A ≤ u.2.val → u.2.val ≤ B →
      A ≤ v.2.val → v.2.val ≤ B → (graph D b l).Adj u v → edgeGood f w u v := by
  have hex : ∃ c, A ≤ c ∧ c ≤ B ∧
      ((∃ j, A ≤ j ∧ j ≤ B ∧ band b l j) → band b l c) := by
    by_cases h : ∃ j, A ≤ j ∧ j ≤ B ∧ band b l j
    · obtain ⟨c, h₁, h₂, h₃⟩ := h
      exact ⟨c, h₁, h₂, fun _ => h₃⟩
    · exact ⟨A, le_rfl, hAB, fun h' => (h h').elim⟩
  obtain ⟨c, hc₁, hc₂, hc⟩ := hex
  let w : Grid D → Int := fun u =>
    X f u.1.val c + Y f u.1.val u.2.val - Y f u.1.val c
  refine ⟨w, ?_⟩
  have hh : ∀ u v : Grid D, A ≤ u.2.val → u.2.val ≤ B →
      (graph D b l).Adj u v → v.1.val = u.1.val+1 → v.2.val = u.2.val →
      edgeGood f w u v := by
    intro u v hu₁ hu₂ huv hx hy
    have hsite : band b l u.2.val ∨ (band b l u.1.val ∧ band b l (u.1.val+1)) := by
      have h₁ := huv.1
      have h₂ := huv.2.1
      rw [hx, hy] at h₂
      tauto
    have hd := v.1.isLt
    have hdiff : w v - w u = horiz f u.1.val u.2.val := by
      dsimp [w]
      rw [hx, hy]
      have he := strip_horizontal hf hl hw hD (by omega : u.1.val+1 ≤ D)
        hc₁ hc₂ hu₁ hu₂ hc hsite
      have hx' : X f (u.1.val+1) c = X f u.1.val c + horiz f u.1.val c := rfl
      omega
    rw [edgeGood, hdiff, horiz, at_fin,
      show colorAt f (u.1.val+1) u.2.val = f v by rw [← hx, ← hy, at_fin]]
    exact ⟨delta_abs _ _, delta_mod (hf _ _ huv)⟩
  have hv : ∀ u v : Grid D, (graph D b l).Adj u v →
      v.1.val = u.1.val → v.2.val = u.2.val+1 → edgeGood f w u v := by
    intro u v huv hx hy
    have hdiff : w v - w u = vert f u.1.val u.2.val := by
      dsimp [w]
      rw [hx, hy]
      have hy' : Y f u.1.val (u.2.val+1) = Y f u.1.val u.2.val + vert f u.1.val u.2.val := rfl
      omega
    rw [edgeGood, hdiff, vert, at_fin,
      show colorAt f u.1.val (u.2.val+1) = f v by rw [← hx, ← hy, at_fin]]
    exact ⟨delta_abs _ _, delta_mod (hf _ _ huv)⟩
  intro u v hu₁ hu₂ hv₁ hv₂ he
  rcases dist_cases he.2.2 with ⟨hx, hy⟩|⟨hx, hy⟩|⟨hx, hy⟩|⟨hx, hy⟩
  · exact hh u v hu₁ hu₂ he hx hy
  · exact edgeGood_swap (hh v u hv₁ hv₂ he.symm hx hy.symm)
  · exact hv u v he hx hy
  · exact edgeGood_swap (hv v u he.symm hx.symm hy)

lemma flip_adj {D b l : Nat} {u v : Grid D} (h : (graph D b l).Adj u v) :
    (graph D b l).Adj u.swap v.swap := by
  exact ⟨h.1.symm, h.2.1.symm, by simpa [Nat.add_comm] using h.2.2⟩


def variation {D b l : Nat} (p : Grid D → Nat) {u v : Grid D} :
    (graph D b l).Walk u v → Nat
  | .nil => 0
  | .cons (u := a) (v := c) _ q => Nat.dist (p a) (p c) + variation p q

lemma variation_append {D b l : Nat} (p : Grid D → Nat) {u v w : Grid D}
    (a : (graph D b l).Walk u v) (c : (graph D b l).Walk v w) :
    variation p (a.append c) = variation p a + variation p c := by
  induction a with
  | nil => simp [variation]
  | cons h a ih => simp [variation, ih, Nat.add_assoc]

lemma variation_ge {D b l : Nat} (p : Grid D → Nat) {u v : Grid D}
    (a : (graph D b l).Walk u v) : Nat.dist (p u) (p v) ≤ variation p a := by
  induction a with
  | nil => simp [variation]
  | @cons u v w h a ih =>
    exact (Nat.dist.triangle_inequality (p u) (p v) (p w)).trans (Nat.add_le_add_left ih _)

lemma variation_closed {D b l : Nat} (p : Grid D → Nat) {u v w : Grid D}
    (a : (graph D b l).Walk u u) (hv : v ∈ a.support) (hw : w ∈ a.support) :
    2 * Nat.dist (p v) (p w) ≤ variation p a := by
  obtain ⟨a₁, a₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp hv
  have hws : w ∈ (a₂.append a₁).support := by
    rw [Walk.mem_support_append_iff] at hw ⊢
    exact hw.symm
  obtain ⟨a₃, a₄, ha⟩ := Walk.mem_support_iff_exists_append.mp hws
  have h₁ := variation_ge p a₃
  have h₂ := variation_ge p a₄
  rw [Nat.dist_comm (p w)] at h₂
  have he := congrArg (variation p) ha
  rw [variation_append, variation_append] at he
  rw [variation_append]
  omega

lemma variation_length {D b l : Nat} {u v : Grid D} (a : (graph D b l).Walk u v) :
    variation (fun z => z.1.val) a + variation (fun z => z.2.val) a = a.length := by
  induction a with
  | nil => rfl
  | cons h a ih =>
    have he := h.2.2
    simp only [variation, Walk.length_cons]
    omega

lemma walk_parity {D b l : Nat} {u v : Grid D} (a : (graph D b l).Walk u v) :
    ((a.length : Int) - (xy v - xy u)) % 2 = 0 := by
  induction a with
  | nil => simp
  | cons h a ih =>
    have he := dist_cases h.2.2
    simp only [xy, Walk.length_cons, Nat.cast_succ] at *
    rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> omega

lemma walk_good {D b l : Nat} {u v : Grid D} (a : (graph D b l).Walk u v)
    (f : Grid D → Fin 3) (w : Grid D → Int)
    (hw : ∀ i j, i ∈ a.support → j ∈ a.support → (graph D b l).Adj i j →
      edgeGood f w i j) :
    |w v - w u| ≤ a.length ∧
      (w v - w u - ((a.length : Int))) % 2 = 0 ∧
      (w v - w u - ((f v).val - ((f u).val : Int))) % 3 = 0 := by
  induction a with
  | nil => simp
  | @cons u v k h a ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih (fun i j hi hj hij =>
      hw i j (List.mem_cons_of_mem _ hi) (List.mem_cons_of_mem _ hj) hij)
    obtain ⟨g₁,g₂⟩ := hw u v (by simp) (List.mem_cons_of_mem _ a.start_mem_support) h
    simp only [Walk.length_cons, Nat.cast_succ]
    have ht := abs_add_le (w k - w v) (w v - w u)
    rw [show w k - w v + (w v - w u) = w k - w u by omega] at ht
    have g₁ := unit_cases g₁
    refine ⟨by omega, ?_, by omega⟩
    rcases g₁ with g₁|g₁ <;> omega

lemma reach_h {D b l y : Nat} (hy : y ≤ D) (hs : band b l y) :
    ∀ x, x ≤ D → (graph D b l).Reachable (coord D 0, coord D y) (coord D x, coord D y)
  | 0, _ => .rfl
  | x+1, hx => (reach_h hy hs x (by omega)).trans (adj_h hx hy (.inl hs)).reachable

lemma reach_v {D b l x : Nat} (hx : x ≤ D) (hs : band b l x) :
    ∀ y, y ≤ D → (graph D b l).Reachable (coord D x, coord D 0) (coord D x, coord D y)
  | 0, _ => .rfl
  | y+1, hy => (reach_v hx hs y (by omega)).trans (adj_v hx hy (.inl hs)).reachable

lemma band_zero (b l : Nat) : band b l 0 := by simp [band]

lemma reach_site {D b l : Nat} {u : Grid D}
    (hu : band b l u.1.val ∨ band b l u.2.val) :
    (graph D b l).Reachable (coord D 0, coord D 0) u := by
  have hx : u.1.val ≤ D := by have := u.1.isLt; omega
  have hy : u.2.val ≤ D := by have := u.2.isLt; omega
  have he : (coord D u.1.val, coord D u.2.val) = u :=
    Prod.ext (Fin.ext (coord_val _ _ hx)) (Fin.ext (coord_val _ _ hy))
  rw [← he]
  rcases hu with hu|hu
  · exact (reach_h (Nat.zero_le _) (band_zero b l) _ hx).trans (reach_v hx hu _ hy)
  · exact (reach_v (Nat.zero_le _) (band_zero b l) _ hy).trans (reach_h hy hu _ hx)

-- A residue fixes both the color modulo three and the grid parity.
def residue {D : Nat} (f : Grid D → Fin 3) (u : Grid D) : Int :=
  3 * xy u + 4 * (f u).val

noncomputable def weight {D : Nat} (g : SimpleGraph (Grid D)) (f : Grid D → Fin 3)
    (u v : Grid D) : Int :=
  ((g.dist u v : Int) + residue f u - residue f v) / 6

lemma weight_low {D b l : Nat} {u v : Grid D}
    {f : Grid D → Fin 3} (hr : (graph D b l).Reachable u v) :
    ((graph D b l).dist u v : Int) + residue f u - residue f v ≤
      6 * weight (graph D b l) f u v + 4 := by
  obtain ⟨a,ha⟩ := hr.exists_walk_length_eq_dist
  have hp := walk_parity a
  rw [ha] at hp
  unfold weight residue
  omega

lemma weight_bound {D b l : Nat} {u v : Grid D} {f : Grid D → Fin 3} {w : Grid D → Int}
    (hl : |w v - w u| ≤ (graph D b l).dist u v)
    (hp : (w v - w u - (xy v - xy u)) % 2 = 0)
    (hc : (w v - w u - ((f v).val - ((f u).val : Int))) % 3 = 0) :
    w v - w u + residue f u - residue f v ≤ 6 * weight (graph D b l) f u v := by
  have ha := le_abs_self (w v - w u)
  unfold weight
  unfold residue
  omega


lemma integral_parity (g : Nat → Int) (hg : ∀ i, |g i| = 1) (a : Nat) :
    (integral g a - (a : Int)) % 2 = 0 := by
  induction a with
  | zero => simp [integral]
  | succ a ih =>
    have he := hg a
    have he := unit_cases he
    simp only [integral, Nat.cast_succ]
    rcases he with he|he <;> omega

lemma line_mod (g C : Nat → Int) (a c : Nat)
    (hg : ∀ i, min a c ≤ i → i < max a c → (g i - (C (i+1) - C i)) % 3 = 0) :
    (integral g c - integral g a - (C c - C a)) % 3 = 0 := by
  let F : Nat → Int := fun n => integral g n - C n
  have he := interval_zero F (min a c) (max a c) (by omega) (by
    intro i hi hj
    have hh := hg i hi hj
    simp only [F, integral]
    omega)
  rcases le_total a c with h|h
  · rw [min_eq_left h, max_eq_right h] at he
    dsimp [F] at he
    omega
  · rw [min_eq_right h, max_eq_left h] at he
    dsimp [F] at he
    omega

lemma to_int_dist (a c : Nat) : (Nat.dist a c : Int) = |(a : Int) - c| := by
  rcases le_total a c with h|h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (by omega)]
    omega
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_of_nonneg (by omega)]

lemma corner_weights {D b l a c : Nat} {f : Grid D → Fin 3}
    (hf : ∀ u v, (graph D b l).Adj u v → f u ≠ f v)
    (ha : a ≤ D) (hc : c ≤ D) (hsa : band b l a) (hsc : band b l c) :
    ∃ w : Grid D → Int, ∀ u v, u.1.val = a ∨ u.2.val = c →
      v.1.val = a ∨ v.2.val = c → (graph D b l).Reachable u v →
      w v - w u + residue f u - residue f v ≤ 6 * weight (graph D b l) f u v := by
  let w : Grid D → Int := fun u => X f u.1.val c + Y f a u.2.val
  refine ⟨w, ?_⟩
  have hm : ∀ u : Grid D, u.1.val = a ∨ u.2.val = c →
      (w u - (X f a c + Y f a c) - ((f u).val - ((colorAt f a c).val : Int))) % 3 = 0 := by
    intro u hu
    have hu₁ := u.1.isLt
    have hu₂ := u.2.isLt
    have he := at_fin f u
    rcases hu with h|h
    · have hp := line_mod (vert f a) (fun i => (colorAt f a i).val) c u.2.val
        (fun i _ hi => delta_mod (hf _ _ (adj_v ha (by omega : i+1 ≤ D) (.inl hsa))))
      change (Y f a u.2.val - Y f a c - _) % 3 = 0 at hp
      rw [h] at he
      rw [he] at hp
      dsimp [w]
      rw [h]
      omega
    · have hp := line_mod (fun i => horiz f i c) (fun i => (colorAt f i c).val) a u.1.val
        (fun i _ hi => delta_mod (hf _ _ (adj_h (by omega : i+1 ≤ D) hc (.inl hsc))))
      change (X f u.1.val c - X f a c - _) % 3 = 0 at hp
      rw [h] at he
      rw [he] at hp
      dsimp [w]
      rw [h]
      omega
  have hp : ∀ u : Grid D, (w u - xy u) % 2 = 0 := by
    intro u
    have h₁ := integral_parity (fun i => horiz f i c) (fun i => delta_abs _ _) u.1.val
    have h₂ := integral_parity (vert f a) (fun i => delta_abs _ _) u.2.val
    change (X f u.1.val c - (u.1.val : Int)) % 2 = 0 at h₁
    change (Y f a u.2.val - (u.2.val : Int)) % 2 = 0 at h₂
    dsimp [w, xy]
    omega
  intro u v hu hv hr
  obtain ⟨p, hp'⟩ := hr.exists_walk_length_eq_dist
  have h₁ := variation_ge (fun z => z.1.val) p
  have h₂ := variation_ge (fun z => z.2.val) p
  have h₃ := variation_length p
  have hdist : ((Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val : Nat) : Int) ≤
      (graph D b l).dist u v := by omega
  have hx := integral_bound (fun i => horiz f i c) u.1.val v.1.val
    (fun i => le_of_eq (delta_abs _ _))
  have hy := integral_bound (vert f a) u.2.val v.2.val
    (fun i => le_of_eq (delta_abs _ _))
  change |X f v.1.val c - X f u.1.val c| ≤ |(v.1.val : Int) - u.1.val| at hx
  change |Y f a v.2.val - Y f a u.2.val| ≤ |(v.2.val : Int) - u.2.val| at hy
  have ht := abs_add_le (X f v.1.val c - X f u.1.val c) (Y f a v.2.val - Y f a u.2.val)
  have hw' : w v - w u = (X f v.1.val c - X f u.1.val c) +
      (Y f a v.2.val - Y f a u.2.val) := by dsimp [w]; omega
  refine weight_bound (w := w) ?_ ?_ ?_ 
  · rw [hw']
    simp only [Nat.cast_add, to_int_dist, abs_sub_comm (u.1.val : Int),
      abs_sub_comm (u.2.val : Int)] at hdist
    omega
  · have h₁ := hp u
    have h₂ := hp v
    omega
  · have h₁ := hm u hu
    have h₂ := hm v hv
    omega

lemma strip_weights {D b l : Nat} {f : Grid D → Fin 3} {u v : Grid D}
    {w : Grid D → Int} (p : (graph D b l).Walk u v) (hp : p.length = (graph D b l).dist u v)
    (hw : ∀ i j, i ∈ p.support → j ∈ p.support → (graph D b l).Adj i j →
      edgeGood f w i j) :
    w v - w u + residue f u - residue f v ≤ 6 * weight (graph D b l) f u v := by
  obtain ⟨h₁,h₂,h₃⟩ := walk_good p f w hw
  have he := walk_parity p
  exact weight_bound (by rwa [hp] at h₁) (by omega) h₃


def pathLast {α : Type*} (a : α) : List α → α
  | [] => a
  | x :: xs => pathLast x xs

def pathCost {α : Type*} (w : α → α → Int) (a : α) : List α → Int
  | [] => 0
  | x :: xs => w a x + pathCost w x xs

lemma pathLast_mem {α : Type*} (a : α) (xs : List α) :
    pathLast a xs ∈ a :: xs := by
  induction xs generalizing a with
  | nil => simp [pathLast]
  | cons x xs ih => exact List.mem_cons_of_mem _ (ih x)

lemma pathLast_append {α : Type*} (a : α) (xs ys : List α) :
    pathLast a (xs ++ ys) = pathLast (pathLast a xs) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simpa only [List.cons_append, pathLast] using ih x

lemma pathCost_append {α : Type*} (w : α → α → Int) (a : α) (xs ys : List α) :
    pathCost w a (xs ++ ys) = pathCost w a xs + pathCost w (pathLast a xs) ys := by
  induction xs generalizing a with
  | nil => simp [pathCost, pathLast]
  | cons x xs ih => simp [pathCost, pathLast, ih, add_assoc]

lemma pathCost_lower {α : Type*} (w : α → α → Int) (B : Int) (hb : ∀ a c, -B ≤ w a c)
    (a : α) (xs : List α) : -B * (xs.length : Int) ≤ pathCost w a xs := by
  induction xs generalizing a with
  | nil => simp [pathCost]
  | cons x xs ih =>
    have he := hb a x
    have hh := ih x
    simp only [pathCost, List.length_cons, Nat.cast_succ, mul_add, mul_one]
    omega

-- Maximize the negative path cost over paths with distinct vertices.
lemma costs_feasible {α : Type*} (w : α → α → Int) (N : Nat) (B : Int)
    (hB : 0 ≤ B) (hb : ∀ a c, -B ≤ w a c)
    (hn : ∀ (a : α) (xs : List α), (a :: xs).Nodup → xs.length ≤ N)
    (hc : ∀ (a : α) (xs : List α), (a :: xs).Nodup →
      0 ≤ pathCost w a (xs ++ [a])) :
    ∃ H : α → Int, ∀ u v, H v - H u ≤ w u v := by
  classical
  let S : α → Int → Prop := fun a z =>
    ∃ xs : List α, (a :: xs).Nodup ∧ z = -pathCost w a xs
  have hex : ∀ a, ∃ m, S a m ∧ ∀ z, S a z → z ≤ m := by
    intro a
    apply Int.exists_greatest_of_bdd
    · refine ⟨B * (N : Int), ?_⟩
      rintro z ⟨xs, hs, rfl⟩
      have h₁ := pathCost_lower w B hb a xs
      have h₂ : (xs.length : Int) ≤ N := by exact_mod_cast hn a xs hs
      have h₃ := Int.mul_le_mul_of_nonneg_left h₂ hB
      rw [neg_mul] at h₁
      omega
    · exact ⟨0, [], by simp, rfl⟩
  choose H hm hmax using hex
  refine ⟨H, ?_⟩
  intro u v
  by_cases huv : u = v
  · subst v
    have h := hc u [] (by simp)
    simpa [pathCost] using h
  obtain ⟨xs, hs, he⟩ := hm v
  by_cases hu : u ∈ xs
  · obtain ⟨as, bs, rfl⟩ := List.mem_iff_append.mp hu
    have hp : (v :: (as ++ [u])).Nodup := by
      have hs' : ((v :: (as ++ [u])) ++ bs).Nodup := by
        simpa [List.append_assoc] using hs
      exact List.Nodup.sublist (List.sublist_append_left _ _) hs'
    have hbs : (u :: bs).Nodup := by
      have hs' : ((v :: as) ++ u :: bs).Nodup := hs
      exact List.Nodup.sublist (List.sublist_append_right _ _) hs'
    have hh := hc v (as ++ [u]) hp
    have hlast : pathLast v (as ++ [u]) = u := by simp [pathLast_append, pathLast]
    rw [pathCost_append, hlast] at hh
    simp only [pathCost, add_zero] at hh
    have hmax' := hmax u (-pathCost w u bs) ⟨bs, hbs, rfl⟩
    have he' : as ++ u :: bs = (as ++ [u]) ++ bs := by simp
    rw [he', pathCost_append, hlast] at he
    omega
  · have hnodup : (u :: v :: xs).Nodup := List.nodup_cons.mpr
      ⟨fun h => (List.mem_cons.mp h).elim huv hu, hs⟩
    have hh := hmax u (-pathCost w u (v :: xs)) ⟨v :: xs, hnodup, rfl⟩
    simp only [pathCost] at hh
    omega

lemma path_potential {α : Type*} (w : α → α → Int) (p : α → Int)
    (a : α) (xs : List α)
    (hw : ∀ u v, u ∈ a :: xs → v ∈ a :: xs → p v - p u ≤ 6 * w u v) :
    p (pathLast a xs) - p a ≤ 6 * pathCost w a xs := by
  induction xs generalizing a with
  | nil => simp [pathCost, pathLast]
  | cons b bs ih =>
    have hh := hw a b (by simp) (by simp)
    have hrec := ih b (fun u v hu hv => hw u v
      (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hv))
    change p (pathLast b bs) - p a ≤ 6 * (w a b + pathCost w b bs)
    omega


def rim {D : Nat} (u : Grid D) : Prop :=
  u.1.val = 0 ∨ u.1.val = D ∨ u.2.val = 0 ∨ u.2.val = D

lemma band_end (s b l : Nat) (hl : 2 ≤ l) : band b l (s*(b+l)+b) := by
  unfold band
  rw [Nat.mul_comm s, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : b < b+l)]

lemma rim_band {D b l a : Nat} (he : band b l D) (ha : a = 0 ∨ a = D) :
    band b l a := by
  rcases ha with rfl|rfl
  · exact band_zero b l
  · exact he

lemma rim_site {D b l : Nat} {u : Grid D} (hb : band b l D) (h : rim u) :
    band b l u.1.val ∨ band b l u.2.val := by
  rcases h with h|h|h|h
  · exact Or.inl (rim_band hb (Or.inl h))
  · exact Or.inl (rim_band hb (Or.inr h))
  · exact Or.inr (rim_band hb (Or.inl h))
  · exact Or.inr (rim_band hb (Or.inr h))

lemma narrow_bounds {α : Type*} (xs : List α) (f : α → Nat) (l D : Nat)
    (hne : xs ≠ []) (hD : ∀ u ∈ xs, f u ≤ D)
    (hd : ∀ u ∈ xs, ∀ v ∈ xs, Nat.dist (f u) (f v) < l) :
    ∃ A B, A ≤ B ∧ B-A < l ∧ B ≤ D ∧ ∀ u ∈ xs, A ≤ f u ∧ f u ≤ B := by
  classical
  let S := (xs.map f).toFinset
  have he : S.Nonempty := by
    cases xs with
    | nil => contradiction
    | cons u us => exact ⟨f u, by simp [S]⟩
  have hv : ∀ z, z ∈ S ↔ ∃ u ∈ xs, f u = z := by
    intro z
    simp [S]
  let A := S.min' he
  let B := S.max' he
  obtain ⟨a, ha, hea⟩ := (hv A).mp (Finset.min'_mem S he)
  obtain ⟨b, hb, heb⟩ := (hv B).mp (Finset.max'_mem S he)
  have hab : A ≤ B := Finset.min'_le S B (Finset.max'_mem S he)
  have hh := hd a ha b hb
  rw [hea, heb, Nat.dist_eq_sub_of_le hab] at hh
  refine ⟨A, B, hab, hh, by rw [← heb]; exact hD b hb, ?_⟩
  intro u hu
  have hm := (hv (f u)).mpr ⟨u, hu, rfl⟩
  exact ⟨Finset.min'_le S _ hm, Finset.le_max' S _ hm⟩

def pathWalk {α : Type*} {D b l : Nat} (enc : α → Grid D)
    (step : ∀ u v, (graph D b l).Walk (enc u) (enc v)) (a : α) :
    (xs : List α) → (graph D b l).Walk (enc a) (enc (pathLast a xs))
  | [] => .nil
  | x :: xs => (step a x).append (pathWalk enc step x xs)

lemma path_support {α : Type*} {D b l : Nat} (enc : α → Grid D)
    (step : ∀ u v, (graph D b l).Walk (enc u) (enc v)) (a : α) (xs : List α) :
    ∀ x ∈ a :: xs, enc x ∈ (pathWalk enc step a xs).support := by
  induction xs generalizing a with
  | nil =>
    intro x hx
    have he : x = a := by simpa using hx
    subst x
    exact Walk.start_mem_support _
  | cons b bs ih =>
    intro x hx
    change enc x ∈ ((step a b).append (pathWalk enc step b bs)).support
    rw [Walk.mem_support_append_iff]
    rcases List.mem_cons.mp hx with rfl|hx
    · exact Or.inl (Walk.start_mem_support _)
    · exact Or.inr (ih b x hx)

lemma path_short {α : Type*} {D b l : Nat} (enc : α → Grid D)
    (step : ∀ u v, (graph D b l).Walk (enc u) (enc v))
    (hs : ∀ u v, (step u v).length = (graph D b l).dist (enc u) (enc v))
    (f : Grid D → Fin 3) (a : α) (xs : List α) :
    ((pathWalk enc step a xs).length : Int) + residue f (enc a) -
      residue f (enc (pathLast a xs)) ≤
      6 * pathCost (fun u v => weight (graph D b l) f (enc u) (enc v)) a xs +
      4 * (xs.length : Int) := by
  induction xs generalizing a with
  | nil => simp [pathWalk, pathLast, pathCost]
  | cons x xs ih =>
    have ht := weight_low (f := f) (show (graph D b l).Reachable (enc a) (enc x) from ⟨step a x⟩)
    rw [← hs a x] at ht
    have hh := ih x
    simp only [pathWalk, Walk.length_append, Nat.cast_add, pathLast, pathCost, List.length_cons, Nat.cast_succ]
    omega

lemma path_strip {α : Type*} {D b l : Nat} (enc : α → Grid D)
    (step : ∀ u v, (graph D b l).Walk (enc u) (enc v))
    (hs : ∀ u v, (step u v).length = (graph D b l).dist (enc u) (enc v))
    (f : Grid D → Fin 3) (w : Grid D → Int) (a : α) (xs : List α)
    (hw : ∀ i j, i ∈ (pathWalk enc step a xs).support →
      j ∈ (pathWalk enc step a xs).support → (graph D b l).Adj i j → edgeGood f w i j) :
    w (enc (pathLast a xs)) - w (enc a) + residue f (enc a) -
      residue f (enc (pathLast a xs)) ≤
      6 * pathCost (fun u v => weight (graph D b l) f (enc u) (enc v)) a xs := by
  induction xs generalizing a with
  | nil => simp [pathWalk, pathLast, pathCost]
  | cons x xs ih =>
    have h₁ := strip_weights (w := w) (f := f) (step a x) (hs a x)
      (fun i j hi hj he => hw i j ((Walk.mem_support_append_iff _ _).mpr (Or.inl hi))
        ((Walk.mem_support_append_iff _ _).mpr (Or.inl hj)) he)
    have h₂ := ih x (fun i j hi hj he => hw i j ((Walk.mem_support_append_iff _ _).mpr (Or.inr hi))
        ((Walk.mem_support_append_iff _ _).mpr (Or.inr hj)) he)
    simp only [pathLast, pathCost]
    omega

-- A negative cycle is short enough that an opposite-side span forces a narrow strip.
lemma short_cycle {α : Type*} {D b l : Nat} (enc : α → Grid D)
    (f : Grid D → Fin 3) (hf : ∀ u v, (graph D b l).Adj u v → f u ≠ f v)
    (hl : 2 ≤ l) (hband : band b l D) (hrim : ∀ u, rim (enc u))
    (hr : ∀ u v, (graph D b l).Reachable (enc u) (enc v))
    (a : α) (xs : List α)
    (hcase : 2*(xs.length+1) ≤ D+l+2 ∨
      ∃ j k, (j = 0 ∨ j = D) ∧ (k = 0 ∨ k = D) ∧
        ∀ u ∈ a :: xs, (enc u).1.val = j ∨ (enc u).2.val = k) :
    0 ≤ pathCost (fun u v => weight (graph D b l) f (enc u) (enc v)) a (xs ++ [a]) := by
  classical
  let c := pathLast a xs
  let W : α → α → Int := fun u v => weight (graph D b l) f (enc u) (enc v)
  change 0 ≤ pathCost W a (xs ++ [a])
  rw [pathCost_append]
  simp only [pathCost, add_zero]
  change 0 ≤ pathCost W a xs + W c a
  have hlast : c ∈ a :: xs := pathLast_mem a xs
  have hadjacent : (∃ j k, (j = 0 ∨ j = D) ∧ (k = 0 ∨ k = D) ∧
        ∀ u ∈ a :: xs, (enc u).1.val = j ∨ (enc u).2.val = k) →
      0 ≤ pathCost W a xs + W c a := by
    rintro ⟨j,k,hj,hk,hpins⟩
    have hjD : j ≤ D := by omega
    have hkD : k ≤ D := by omega
    obtain ⟨w, hw⟩ := corner_weights hf hjD hkD (rim_band hband hj) (rim_band hband hk)
    let h : α → Int := fun u => w (enc u) - residue f (enc u)
    have hb : ∀ u v, u ∈ a :: xs → v ∈ a :: xs → h v - h u ≤ 6 * W u v := by
      intro u v hu hv
      have hh := hw (enc u) (enc v) (hpins u hu) (hpins v hv) (hr u v)
      change _ ≤ 6 * W u v at hh
      dsimp [h]
      omega
    have h₁ := path_potential W h a xs hb
    have h₂ := hb c a hlast (by simp)
    change h c - h a ≤ _ at h₁
    omega
  rcases hcase with hcard|h
  · by_contra hneg
    choose S hS using (fun u v => (hr u v).exists_walk_length_eq_dist)
    let p := pathWalk enc S a xs
    let q := S c a
    let r := p.append q
    have h₁ := path_short enc S hS f a xs
    change (p.length : Int) + residue f (enc a) - residue f (enc c) ≤
      6 * pathCost W a xs + 4 * (xs.length : Int) at h₁
    have h₂ := weight_low (f := f) (hr c a)
    rw [← hS c a] at h₂
    change (q.length : Int) + residue f (enc c) - residue f (enc a) ≤ 6 * W c a + 4 at h₂
    have hrlen : r.length = p.length + q.length := Walk.length_append _ _
    have hshort : r.length < 2*(D+l) := by omega
    have hsupport : ∀ u ∈ a :: xs, enc u ∈ r.support := by
      intro u hu
      exact (Walk.mem_support_append_iff _ _).mpr (Or.inl (path_support enc S a xs u hu))
    have finish : (∃ w : Grid D → Int, ∀ i j, i ∈ r.support → j ∈ r.support →
        (graph D b l).Adj i j → edgeGood f w i j) → False := by
      rintro ⟨w, hw⟩
      have hu := path_strip enc S hS f w a xs (fun i j hi hj he =>
        hw i j ((Walk.mem_support_append_iff _ _).mpr (.inl hi))
          ((Walk.mem_support_append_iff _ _).mpr (.inl hj)) he)
      have hv := strip_weights (f := f) (w := w) q (hS c a) (fun i j hi hj he =>
        hw i j ((Walk.mem_support_append_iff _ _).mpr (.inr hi))
          ((Walk.mem_support_append_iff _ _).mpr (.inr hj)) he)
      change w (enc c) - w (enc a) + residue f (enc a) - residue f (enc c) ≤
        6 * pathCost W a xs at hu
      change w (enc a) - w (enc c) + residue f (enc c) - residue f (enc a) ≤
        6 * W c a at hv
      omega
    have xspan : (∃ u ∈ r.support, u.1.val = 0) → (∃ u ∈ r.support, u.1.val = D) →
        2*D ≤ variation (fun z => z.1.val) r := by
      rintro ⟨u,hu,he⟩ ⟨v,hv,hf'⟩
      simpa [he, hf', Nat.dist_zero_left] using variation_closed (fun z => z.1.val) r hu hv
    have yspan : (∃ u ∈ r.support, u.2.val = 0) → (∃ u ∈ r.support, u.2.val = D) →
        2*D ≤ variation (fun z => z.2.val) r := by
      rintro ⟨u,hu,he⟩ ⟨v,hv,hf'⟩
      simpa [he, hf', Nat.dist_zero_left] using variation_closed (fun z => z.2.val) r hu hv
    by_cases hx : (∃ u ∈ r.support, u.1.val = 0) ∧ (∃ u ∈ r.support, u.1.val = D)
    · have hd := xspan hx.1 hx.2
      have hh := variation_length r
      obtain ⟨A,B,hAB,hw,hB,hbounds⟩ := narrow_bounds r.support (fun z => z.2.val) l D
        (by intro he; have := r.start_mem_support; rw [he] at this; simpa using this)
        (fun u _ => Nat.le_of_lt_succ u.2.isLt) (by
          intro u hu v hv
          have ht := variation_closed (fun z => z.2.val) r hu hv
          omega)
      obtain ⟨w,hw'⟩ := strip hf hl hAB hw hB
      exact finish ⟨w, fun i j hi hj he =>
        hw' i j (hbounds i hi).1 (hbounds i hi).2 (hbounds j hj).1 (hbounds j hj).2 he⟩
    by_cases hy : (∃ u ∈ r.support, u.2.val = 0) ∧ (∃ u ∈ r.support, u.2.val = D)
    · have hd := yspan hy.1 hy.2
      have hh := variation_length r
      obtain ⟨A,B,hAB,hw,hB,hbounds⟩ := narrow_bounds r.support (fun z => z.1.val) l D
        (by intro he; have := r.start_mem_support; rw [he] at this; simpa using this)
        (fun u _ => Nat.le_of_lt_succ u.1.isLt) (by
          intro u hu v hv
          have ht := variation_closed (fun z => z.1.val) r hu hv
          omega)
      let f' : Grid D → Fin 3 := fun u => f u.swap
      have hf' : ∀ u v, (graph D b l).Adj u v → f' u ≠ f' v :=
        fun u v he => hf u.swap v.swap (flip_adj he)
      obtain ⟨w,hw'⟩ := strip hf' hl hAB hw hB
      refine finish ⟨fun u => w u.swap, ?_⟩
      intro i j hi hj he
      simpa [edgeGood, f'] using hw' i.swap j.swap
        (hbounds i hi).1 (hbounds i hi).2 (hbounds j hj).1 (hbounds j hj).2 (flip_adj he)
    have axis : ∀ F : Grid D → Nat,
        ¬((∃ u ∈ r.support, F u = 0) ∧ (∃ u ∈ r.support, F u = D)) →
        ∃ j, (j = 0 ∨ j = D) ∧ ∀ u ∈ r.support, F u = 0 ∨ F u = D → F u = j := by
      intro F hF
      by_cases h : ∃ u ∈ r.support, F u = 0
      · exact ⟨0, Or.inl rfl, fun u hu he => he.elim id (fun e => (hF ⟨h,u,hu,e⟩).elim)⟩
      · exact ⟨D, Or.inr rfl, fun u hu he => he.elim (fun e => (h ⟨u,hu,e⟩).elim) id⟩
    obtain ⟨j,hj,hj'⟩ := axis (fun u => u.1.val) hx
    obtain ⟨k,hk,hk'⟩ := axis (fun u => u.2.val) hy
    apply hneg
    apply hadjacent
    refine ⟨j,k,hj,hk,fun u hu => ?_⟩
    have he := hsupport u hu
    rcases hrim u with h|h|h|h
    · exact Or.inl (hj' _ he (Or.inl h))
    · exact Or.inl (hj' _ he (Or.inr h))
    · exact Or.inr (hk' _ he (Or.inl h))
    · exact Or.inr (hk' _ he (Or.inr h))
  · exact hadjacent h


-- Take the maximum of the lower bounds that the pin heights impose.
lemma extend_pins {D b l : Nat} (T : Finset (Grid D))
    (hsite : ∀ u ∈ T, band b l u.1.val ∨ band b l u.2.val)
    (F : {u // u ∈ T} → Int) (hpar : ∀ u, (F u - xy u.val) % 2 = 0)
    (hLip : ∀ u v, F v - F u ≤ (graph D b l).dist u.val v.val) :
    ∃ h : Grid D → Int, (∀ u v, (graph D b l).Adj u v → |h u - h v| = 1) ∧
      ∀ u : {u // u ∈ T}, h u.val = F u := by
  classical
  by_cases he : T.Nonempty
  · obtain ⟨a,ha⟩ := he
    let S (v : Grid D) : Finset Int :=
      T.attach.image (fun u => F u - ((graph D b l).dist u.val v : Int))
    have hs : ∀ v, (S v).Nonempty := fun v =>
      ⟨_, Finset.mem_image.mpr ⟨⟨a,ha⟩, Finset.mem_attach _ _, rfl⟩⟩
    let h : Grid D → Int := fun v => (S v).max' (hs v)
    have hle : ∀ (v : Grid D) (u : {u // u ∈ T}),
        F u - ((graph D b l).dist u.val v : Int) ≤ h v := by
      intro v u
      exact Finset.le_max' (S v) _ (Finset.mem_image.mpr ⟨u, Finset.mem_attach _ _, rfl⟩)
    have hattain : ∀ v, ∃ u : {u // u ∈ T},
        F u - ((graph D b l).dist u.val v : Int) = h v := by
      intro v
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (Finset.max'_mem (S v) (hs v))
      exact ⟨u, hu⟩
    have hpin : ∀ u : {u // u ∈ T}, h u.val = F u := by
      intro u
      have h₁ := hle u.val u
      simp only [SimpleGraph.dist_self, Nat.cast_zero, sub_zero] at h₁
      obtain ⟨v,hv⟩ := hattain u.val
      have hh := hLip u v
      rw [SimpleGraph.dist_comm] at hh
      omega
    have hstep : ∀ u v, (graph D b l).Adj u v → h v - h u ≤ 1 := by
      intro u v huv
      obtain ⟨z,hz⟩ := hattain v
      have h₁ := hle u z
      have h₂ := huv.symm.reachable.dist_triangle_right z.val
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr huv.symm] at h₂
      omega
    have hphase : ∀ v : Grid D, band b l v.1.val ∨ band b l v.2.val →
        (h v - xy v) % 2 = 0 := by
      intro v hv
      obtain ⟨z,hz⟩ := hattain v
      have hr := (reach_site (hsite z.val z.property)).symm.trans (reach_site hv)
      obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
      have h₁ := walk_parity p
      rw [hp] at h₁
      have h₂ := hpar z
      omega
    refine ⟨h, ?_, hpin⟩
    intro u v huv
    have h₁ := hstep u v huv
    have h₂ := hstep v u huv.symm
    have h₃ := hphase u huv.1
    have h₄ := hphase v huv.2.1
    have hp := walk_parity ((Walk.nil (u := v)).cons huv)
    change ((1 : Int) - (xy v - xy u)) % 2 = 0 at hp
    have hn : h u - h v = 1 ∨ h u - h v = -1 := by omega
    rcases hn with hn|hn <;> rw [hn] <;> decide
  · refine ⟨xy, ?_, fun u => (he ⟨u.val,u.property⟩).elim⟩
    intro u v huv
    have hh := dist_cases huv.2.2
    have h : xy u - xy v = 1 ∨ xy u - xy v = -1 := by
      unfold xy
      rcases hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> omega
    rcases h with h|h <;> rw [h] <;> decide

lemma make_lift {D b l : Nat} (T : Finset (Grid D))
    (hl : 2 ≤ l) (hb : band b l D) (hT : ∀ u ∈ T, rim u)
    (hcase : 2*T.card ≤ D+l+2 ∨ ∃ a c : Nat, (a = 0 ∨ a = D) ∧ (c = 0 ∨ c = D) ∧
       ∀ u ∈ T, u.1.val = a ∨ u.2.val = c)
    (f : Grid D → Fin 3) (hf : ∀ u v, (graph D b l).Adj u v → f u ≠ f v) :
    ∃ h : Grid D → Int, (∀ u v, (graph D b l).Adj u v → |h u - h v| = 1) ∧
      ∀ u ∈ T, h u % 3 = ((f u).val : Int) := by
  classical
  let Pin := {u // u ∈ T}
  let W : Pin → Pin → Int := fun u v => weight (graph D b l) f u.val v.val
  have hsite : ∀ u ∈ T, band b l u.1.val ∨ band b l u.2.val :=
    fun u hu => rim_site hb (hT u hu)
  have hr : ∀ u v : Pin, (graph D b l).Reachable u.val v.val :=
    fun u v => (reach_site (hsite u.val u.property)).symm.trans (reach_site (hsite v.val v.property))
  have hlen : ∀ (a : Pin) (xs : List Pin), (a :: xs).Nodup → xs.length+1 ≤ T.card := by
    intro a xs hn
    have ht : (a :: xs).toFinset ⊆ T.attach := fun u _ => Finset.mem_attach _ _
    have he := Finset.card_le_card ht
    rw [List.toFinset_card_of_nodup hn, Finset.card_attach, List.length_cons] at he
    exact he
  have hcycle : ∀ (a : Pin) (xs : List Pin), (a :: xs).Nodup →
      0 ≤ pathCost W a (xs ++ [a]) := by
    intro a xs hn
    apply short_cycle (fun u : Pin => u.val) f hf hl hb (fun u => hT u.val u.property) hr a xs
    rcases hcase with h|⟨j,k,hj,hk,h⟩
    · have := hlen a xs hn
      exact Or.inl (by omega)
    · exact Or.inr ⟨j,k,hj,hk,fun u _ => h u.val u.property⟩
  let B : Int := 6*(D : Int)+8
  have hW : ∀ u v, -B ≤ W u v := by
    intro u v
    have hu₁ := u.val.1.isLt
    have hu₂ := u.val.2.isLt
    have hv₁ := v.val.1.isLt
    have hv₂ := v.val.2.isLt
    have hfu := (f u.val).isLt
    have hfv := (f v.val).isLt
    dsimp [B, W, weight, residue, xy]
    omega
  obtain ⟨H,hH⟩ := costs_feasible W T.card B (by dsimp [B]; omega) hW
    (fun a xs hn => by have := hlen a xs hn; omega) hcycle
  let F : Pin → Int := fun u => 6*H u + residue f u.val
  have hLip : ∀ u v : Pin, F v - F u ≤ (graph D b l).dist u.val v.val := by
    intro u v
    have hh := hH u v
    dsimp [W, weight] at hh
    dsimp [F]
    omega
  have hpar : ∀ u : Pin, (F u - xy u.val) % 2 = 0 := by
    intro u
    dsimp [F, residue]
    omega
  obtain ⟨h,hh,hpin⟩ := extend_pins T hsite F hpar hLip
  refine ⟨h,hh,fun u hu => ?_⟩
  rw [show h u = F ⟨u,hu⟩ from hpin ⟨u,hu⟩]
  dsimp [F, residue]
  omega

end PEqualNP.Outside.L_lib_2178

theorem PEqualNP.Outside.L_lib_2178 : ∀ s b l : Nat, 0 < s → 0 < b → 2 ≤ l →
  let D := s*(b+l)+b
  let V := Fin (D+1) × Fin (D+1)
  let site := fun (u : V) => u.1.val % (b+l) ≤ b ∨ u.2.val % (b+l) ≤ b
  let adj := fun (u v : V) => site u ∧ site v ∧
    Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1
  let legal := fun (f : V → Fin 3) => ∀ u v, adj u v → f u ≠ f v
  let lift := fun (h : V → Int) => ∀ u v, adj u v → |h u - h v| = 1
  let rim := fun (u : V) => u.1.val = 0 ∨ u.1.val = D ∨ u.2.val = 0 ∨ u.2.val = D
  ∀ (T : Finset V), (∀ u ∈ T, rim u) →
    (2*T.card ≤ D+l+2 ∨ ∃ a c : Nat, (a = 0 ∨ a = D) ∧ (c = 0 ∨ c = D) ∧
       ∀ u ∈ T, u.1.val = a ∨ u.2.val = c) →
    ∀ P : V → Fin 3 → Prop,
      (∃ f : V → Fin 3, legal f ∧ ∀ u ∈ T, P u (f u)) ↔
      ∃ h : V → Int, lift h ∧ ∀ u ∈ T, ∃ c : Fin 3, P u c ∧ h u % 3 = (c.val : Int) := by
  intro s b l hs hb hl
  dsimp only
  intro T hT hcase P
  let D := s*(b+l)+b
  constructor
  · rintro ⟨f,hf,hP⟩
    obtain ⟨h,hh,hm⟩ := PEqualNP.Outside.L_lib_2178.make_lift
      (D := D) T hl (PEqualNP.Outside.L_lib_2178.band_end s b l hl) hT hcase f hf
    exact ⟨h,hh,fun u hu => ⟨f u,hP u hu,hm u hu⟩⟩
  · rintro ⟨h,hh,hP⟩
    let f : PEqualNP.Outside.L_lib_2178.Grid D → Fin 3 := fun u =>
      ⟨(h u % 3).toNat, by omega⟩
    have hm : ∀ u, ((f u).val : Int) = h u % 3 := by
      intro u
      dsimp [f]
      omega
    refine ⟨f, ?_, ?_⟩
    · intro u v huv hf
      have he := congrArg Fin.val hf
      have hu := hm u
      have hv := hm v
      have hdiff := PEqualNP.Outside.L_lib_2178.unit_cases (hh u v huv)
      rcases hdiff with hd|hd <;> omega
    · intro u hu
      obtain ⟨c,hc,he⟩ := hP u hu
      have e : f u = c := Fin.ext (by have := hm u; omega)
      rwa [e]
