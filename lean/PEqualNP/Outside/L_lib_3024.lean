import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_3024_aux

open BigOperators

abbrev C := Fin 3

def total {V A : Type} [AddCommMonoid A] (weight : V → V → A) (p : Nat → V) (l : Nat) : A :=
  ∑ i ∈ Finset.range l, weight (p i) (p (i+1))

def shift {V : Type} (p : Nat → V) (a : Nat) (i : Nat) := p (a+i)

def join {V : Type} (p q : Nat → V) (a i : Nat) := if i < a then p i else q (i-a)

def valid {V : Type} (adj : V → V → Prop) (p : Nat → V) (l : Nat) : Prop :=
  ∀ i < l, adj (p i) (p (i+1))

theorem join_left {V : Type} {p q : Nat → V} {a i : Nat}
    (h : p a = q 0) (hi : i ≤ a) : join p q a i = p i := by
  by_cases lt : i < a
  · simp [join, lt]
  · have eq : i = a := by omega
    subst i
    simp [join, h]

theorem join_right {V : Type} (p q : Nat → V) (a i : Nat) :
    join p q a (a+i) = q i := by
  simp [join]

theorem total_congr {V A : Type} [AddCommMonoid A] (w : V → V → A)
    {p q : Nat → V} {l : Nat} (h : ∀ i ≤ l, p i = q i) : total w p l = total w q l := by
  apply Finset.sum_congr rfl
  intro i hi
  have lt := Finset.mem_range.mp hi
  rw [h i (by omega), h (i+1) (by omega)]

theorem total_add {V A : Type} [AddCommMonoid A] (w : V → V → A) (p : Nat → V) (a b : Nat) :
    total w p (a+b) = total w p a + total w (shift p a) b := by
  simp only [total, Finset.sum_range_add, shift, Nat.add_assoc]

theorem total_join {V A : Type} [AddCommMonoid A] (w : V → V → A) {p q : Nat → V}
    {a : Nat} (b : Nat) (h : p a = q 0) :
    total w (join p q a) (a+b) = total w p a + total w q b := by
  rw [total_add, total_congr w (fun _ hi => join_left h hi)]
  congr 1
  apply total_congr
  intro i _
  exact join_right p q a i

theorem valid_join {V : Type} {adj : V → V → Prop} {p q : Nat → V} {a b : Nat}
    (hp : valid adj p a) (hq : valid adj q b) (h : p a = q 0) :
    valid adj (join p q a) (a+b) := by
  intro i hi
  by_cases il : i < a
  · rw [join_left h (by omega : i ≤ a), join_left h (by omega : i+1 ≤ a)]
    exact hp i il
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : a ≤ i)
    rw [join_right, Nat.add_assoc, join_right]
    exact hq j (by omega)

def restrict {V : Type} (p : Nat → V) (l : Nat) (i : Fin (l+1)) := p i.val

def extend {V : Type} {l : Nat} (p : Fin (l+1) → V) (i : Nat) :=
  p ⟨min i l, by omega⟩

theorem extend_le {V : Type} {l : Nat} (p : Fin (l+1) → V) (i : Nat) (hi : i ≤ l) :
    extend p i = p ⟨i, by omega⟩ := by
  unfold extend
  congr 1
  apply Fin.ext
  exact min_eq_left hi

theorem fin_total {V A : Type} [AddCommMonoid A] (w : V → V → A) (p : Nat → V) (l : Nat) :
    (∑ i : Fin l, w (restrict p l i.castSucc) (restrict p l i.succ)) = total w p l :=
  Fin.sum_univ_eq_sum_range (fun i => w (p i) (p (i+1))) l

theorem fin_valid {V : Type} {l : Nat} (adj : V → V → Prop) (p : Fin (l+1) → V) :
    (∀ i : Fin l, adj (p i.castSucc) (p i.succ)) ↔ valid adj (extend p) l := by
  constructor
  · intro h i hi
    rw [extend_le p i (by omega), extend_le p (i+1) (by omega)]
    exact h ⟨i, hi⟩
  · intro h i
    have a := h i i.isLt
    rw [extend_le p i.val (by have := i.isLt; omega),
      extend_le p (i.val+1) (by have := i.isLt; omega)] at a
    exact a

theorem extend_total {V A : Type} [AddCommMonoid A] {l : Nat} (w : V → V → A)
    (p : Fin (l+1) → V) :
    (∑ i : Fin l, w (p i.castSucc) (p i.succ)) = total w (extend p) l := by
  rw [← fin_total]
  apply Finset.sum_congr rfl
  intro i _
  have hi := i.isLt
  simp only [restrict, Fin.val_castSucc, Fin.val_succ, extend_le p i.val (by omega),
    extend_le p (i.val+1) (by omega)]
  rfl

theorem split_loop {V : Type} (w : V → V → Int) (p : Nat → V) {l i j : Nat}
    (ij : i < j) (jl : j < l) (eq : p i = p j) :
    let q := join p (shift p j) i
    q 0 = p 0 ∧ q (i+(l-j)) = p l ∧
      total w p l = total w q (i+(l-j)) + total w (shift p i) (j-i) := by
  have equ : p i = shift p j 0 := by simpa [shift] using eq
  refine ⟨join_left equ (Nat.zero_le _), ?_, ?_⟩
  · rw [join_right]
    simp only [shift, Nat.add_sub_of_le (by omega : j ≤ l)]
  · rw [total_join w _ equ]
    have one := total_add w p i (j-i)
    rw [Nat.add_sub_of_le (by omega : i ≤ j)] at one
    have two := total_add w p j (l-j)
    rw [Nat.add_sub_of_le (by omega : j ≤ l)] at two
    omega

theorem repeated {V : Type} [Fintype V] (p : Nat → V) {l : Nat} (large : Fintype.card V < l) :
    ∃ i j, i < j ∧ j < l ∧ p i = p j := by
  classical
  let f (i : Fin l) := p i.val
  have ni : ¬ Function.Injective f := by
    intro inj
    have h := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin] at h
    omega
  unfold Function.Injective at ni
  push Not at ni
  obtain ⟨i, j, e, ne⟩ := ni
  have ine : i.val ≠ j.val := fun h => ne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne ine with lt | lt
  · exact ⟨i, j, lt, j.isLt, e⟩
  · exact ⟨j, i, lt, i.isLt, e.symm⟩

theorem all_cycles {V : Type} [Fintype V] (w : V → V → Int)
    (short : ∀ l (p : Nat → V), 1 ≤ l → l ≤ Fintype.card V → p 0 = p l → 0 ≤ total w p l) :
    ∀ l (p : Nat → V), p 0 = p l → 0 ≤ total w p l := by
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro p closed
    by_cases zero : l = 0
    · subst l; simp [total]
    by_cases small : l ≤ Fintype.card V
    · exact short l p (by omega) small closed
    obtain ⟨i, j, ij, jl, eq⟩ := repeated p (by omega : Fintype.card V < l)
    obtain ⟨qa, qb, qs⟩ := split_loop w p ij jl eq
    have s1 := ih (i+(l-j)) (by omega) (join p (shift p j) i) (qa.trans (closed.trans qb.symm))
    have sg : shift p i 0 = shift p i (j-i) := by
      simp [shift, Nat.add_sub_of_le (by omega : i ≤ j), eq]
    have s2 := ih (j-i) (by omega) (shift p i) sg
    omega

theorem compress {V : Type} [Fintype V] (w : V → V → Int)
    (cyc : ∀ l (p : Nat → V), p 0 = p l → 0 ≤ total w p l) :
    ∀ l (p : Nat → V), ∃ k ≤ Fintype.card V, ∃ q : Nat → V,
      q 0 = p 0 ∧ q k = p l ∧ total w q k ≤ total w p l := by
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro p
    by_cases small : l ≤ Fintype.card V
    · exact ⟨l, small, p, rfl, rfl, le_rfl⟩
    obtain ⟨i, j, ij, jl, eq⟩ := repeated p (by omega : Fintype.card V < l)
    obtain ⟨qa, qb, qs⟩ := split_loop w p ij jl eq
    obtain ⟨k, hk, q, hs, he, hc⟩ := ih (i+(l-j)) (by omega) (join p (shift p j) i)
    have sg : shift p i 0 = shift p i (j-i) := by
      simp [shift, Nat.add_sub_of_le (by omega : i ≤ j), eq]
    have nonneg := cyc (j-i) _ sg
    exact ⟨k, hk, q, hs.trans qa, he.trans qb, by omega⟩

theorem potentials {V : Type} [Fintype V] (w : V → V → Int) (base : V)
    (short : ∀ l (p : Nat → V), 1 ≤ l → l ≤ Fintype.card V → p 0 = p l → 0 ≤ total w p l) :
    ∃ q : V → Int, ∀ i j, q j - q i ≤ w i j := by
  classical
  let M := Fintype.card V
  let codes := Fin (M+1) × (Fin (M+1) → V)
  let paths (v : V) : Finset codes := Finset.univ.filter (fun z => z.2 0 = base ∧ z.2 z.1 = v)
  let vals (v : V) := (paths v).image (fun z => total w (extend z.2) z.1.val)
  have mpos : 0 < M := Fintype.card_pos_iff.mpr ⟨base⟩
  have mem (v : V) (l : Nat) (hl : l ≤ M) (p : Nat → V) (h0 : p 0 = base) (hlast : p l = v) :
      total w p l ∈ vals v := by
    refine Finset.mem_image.mpr ⟨(⟨l, by omega⟩, restrict p M),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hlast⟩, ?_⟩
    apply total_congr
    intro i hi
    rw [extend_le _ _ (by omega : i ≤ M)]
    rfl
  have ne (v : V) : (vals v).Nonempty :=
    ⟨_, mem v 1 (by omega) (fun i => if i = 0 then base else v) (by simp) (by simp)⟩
  let q (v : V) := (vals v).min' (ne v)
  refine ⟨q, fun i j => ?_⟩
  have qi := Finset.min'_mem (vals i) (ne i)
  obtain ⟨z, hz, eq⟩ := Finset.mem_image.mp qi
  obtain ⟨h0, he⟩ := (Finset.mem_filter.mp hz).2
  let p := extend z.2
  have hstart : p 0 = base := by simpa [p, extend] using h0
  have finish : p z.1.val = i := by
    simpa only [p, extend_le z.2 _ (Nat.le_of_lt_succ z.1.isLt), Fin.eta] using he
  let tail (a : Nat) := if a = 0 then i else j
  have link : p z.1.val = tail 0 := by simpa [tail] using finish
  let r := join p tail z.1.val
  have r0 : r 0 = base := (join_left link (Nat.zero_le _)).trans hstart
  have rl : r (z.1.val + 1) = j := by simp [r, join_right, tail]
  have rc : total w r (z.1.val+1) = q i + w i j := by
    rw [total_join w 1 link, eq]
    simp [total, tail, q]
  obtain ⟨k, hk, s, hs, se, sc⟩ := compress w (all_cycles w short) _ r
  have hq := Finset.min'_le (vals j) _ (mem j k hk s (hs.trans r0) (se.trans rl))
  change q j ≤ total w s k at hq
  omega

section Distance

variable {V : Type} (G : SimpleGraph V) (w : V → V → Nat)

def costs (a : Nat) (u v : V) : Set Nat :=
  {q | ∃ (l : Nat) (p : Nat → V), a ≤ l ∧ p 0 = u ∧ p l = v ∧ valid G.Adj p l ∧ q = total w p l}

noncomputable def dist (a : Nat) (u v : V) : Nat := sInf (costs G w a u v)

theorem route_walk {u v : V} (walk : G.Walk u v) :
    ∃ (l : Nat) (p : Nat → V), p 0 = u ∧ p l = v ∧ valid G.Adj p l := by
  induction walk with
  | nil => exact ⟨0, fun _ => _, rfl, rfl, fun i h => by omega⟩
  | @cons u z v e walk ih =>
    obtain ⟨l, p, a, b, good⟩ := ih
    let head (i : Nat) := if i = 0 then u else z
    have link : head 1 = p 0 := by simp [head, a]
    refine ⟨1+l, join head p 1, (join_left link (by omega)).trans (by simp [head]), ?_,
      valid_join ?_ good link⟩
    · rw [join_right, b]
    · intro i hi
      have eq : i = 0 := by omega
      simpa [eq, head] using e

theorem neighbor_of_connected {n : Nat} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (conn : G.Connected) (u : Fin n) : ∃ v, G.Adj u v := by
  have v0 : (0 : Nat) < n := by omega
  have v1 : (1 : Nat) < n := by omega
  have nu : ∃ v : Fin n, u ≠ v := by
    by_cases h : u.val = 0
    · refine ⟨⟨1,v1⟩, ?_⟩
      intro e
      have := congrArg Fin.val e
      simp [h] at this
    · exact ⟨⟨0,v0⟩, fun e => h (congrArg Fin.val e)⟩
  obtain ⟨v, une⟩ := nu
  obtain ⟨walk⟩ := conn u v
  obtain ⟨l, p, start, finish, good⟩ := route_walk G walk
  have pos : 0 < l := by
    by_contra h
    have hl : l = 0 := by omega
    exact une (start.symm.trans (hl ▸ finish))
  exact ⟨p 1, start ▸ good 0 pos⟩

theorem long_route (conn : G.Connected) (nbr : ∀ u, ∃ v, G.Adj u v)
    (a : Nat) (u v : V) : ∃ l ≥ a, ∃ p : Nat → V, p 0 = u ∧ p l = v ∧ valid G.Adj p l := by
  obtain ⟨walk⟩ := conn u v
  obtain ⟨r, p, pu, pv, good⟩ := route_walk G walk
  obtain ⟨z, uz⟩ := nbr u
  let loop (i : Nat) := if i % 2 = 0 then u else z
  have link : loop (2*a) = p 0 := by simp [loop, pu]
  refine ⟨2*a+r, by omega, join loop p (2*a), ?_, ?_, valid_join ?_ good link⟩
  · rw [join_left link (Nat.zero_le _)]
    simp [loop]
  · rw [join_right, pv]
  · intro i _
    by_cases even : i % 2 = 0
    · have odd : (i+1) % 2 ≠ 0 := by omega
      simpa [loop, even, odd] using uz
    · have odd : (i+1) % 2 = 0 := by omega
      simpa [loop, even, odd] using uz.symm

theorem dist_exists (conn : G.Connected) (nbr : ∀ u, ∃ v, G.Adj u v) (a : Nat) (u v : V) :
    ∃ l ≥ a, ∃ p : Nat → V, p 0 = u ∧ p l = v ∧ valid G.Adj p l ∧
      total w p l = dist G w a u v := by
  obtain ⟨l, h, p, pu, pv, hp⟩ := long_route G conn nbr a u v
  have nonempty : (costs G w a u v).Nonempty := ⟨_, l, p, h, pu, pv, hp, rfl⟩
  obtain ⟨s, q, hs, qu, qv, hq, eq⟩ := Nat.sInf_mem nonempty
  exact ⟨s, hs, q, qu, qv, hq, eq.symm⟩

theorem dist_le {a l : Nat} {u v : V} (p : Nat → V) (ha : a ≤ l)
    (pu : p 0 = u) (pv : p l = v) (hp : valid G.Adj p l) :
    dist G w a u v ≤ total w p l :=
  Nat.sInf_le ⟨l, p, ha, pu, pv, hp, rfl⟩

theorem dist_zero (u : V) : dist G w 0 u u = 0 := by
  have h := dist_le G w (a := 0) (l := 0) (fun _ => u) (by omega) rfl rfl
    (fun i hi => by omega)
  simpa [total] using h

theorem dist_mono (conn : G.Connected) (nbr : ∀ u, ∃ v, G.Adj u v)
    {a b : Nat} (ab : a ≤ b) (u v : V) : dist G w a u v ≤ dist G w b u v := by
  obtain ⟨l, hl, p, hu, hv, valid, eq⟩ := dist_exists G w conn nbr b u v
  exact (dist_le G w p (ab.trans hl) hu hv valid).trans_eq eq

theorem dist_triangle (conn : G.Connected) (nbr : ∀ u, ∃ v, G.Adj u v)
    (a b : Nat) (u v z : V) : dist G w (a+b) u z ≤ dist G w a u v + dist G w b v z := by
  obtain ⟨l, hl, p, pu, pv, hp, ep⟩ := dist_exists G w conn nbr a u v
  obtain ⟨r, hr, q, qv, qz, hq, eq⟩ := dist_exists G w conn nbr b v z
  have link := pv.trans qv.symm
  have bd := dist_le G w (join p q l) (Nat.add_le_add hl hr)
    ((join_left link (Nat.zero_le _)).trans pu) (by rw [join_right, qz]) (valid_join hp hq link)
  rw [total_join w r link, ep, eq] at bd
  exact bd

theorem dist_single {u v : V} (a : Nat) (ha : a ≤ 1) (adj : G.Adj u v) :
    dist G w a u v ≤ w u v := by
  let p (i : Nat) := if i = 0 then u else v
  have h := dist_le G w p (l := 1) ha (u := u) (v := v)
    (by simp [p]) (by simp [p]) (by
      intro i hi
      have : i = 0 := by omega
      subst i
      simpa [p] using adj)
  simpa [total, p] using h

theorem dist_product [Nonempty V] (conn : G.Connected) (nbr : ∀ u, ∃ v, G.Adj u v)
    (a b : Nat) (u v : V) :
    dist G w (a+b) u v = sInf (Set.range fun z => dist G w a u z + dist G w b z v) := by
  apply le_antisymm
  · obtain ⟨z, hz⟩ := Nat.sInf_mem (Set.range_nonempty (fun z : V => dist G w a u z + dist G w b z v))
    rw [← hz]
    exact dist_triangle G w conn nbr a b u z v
  · obtain ⟨l, hl, p, pu, pv, hp, eq⟩ := dist_exists G w conn nbr (a+b) u v
    have one : dist G w a u (p a) ≤ total w p a :=
      dist_le G w p le_rfl pu rfl (fun i hi => hp i (by omega))
    have two : dist G w b (p a) v ≤ total w (shift p a) (l-a) := by
      apply dist_le G w _ (by omega)
      · simp [shift]
      · simpa [shift, Nat.add_sub_of_le (by omega : a ≤ l)] using pv
      · intro i hi
        simpa [shift, Nat.add_assoc] using hp (a+i) (by omega)
    have sub := Nat.sInf_le (Set.mem_range_self (f := fun z : V => dist G w a u z + dist G w b z v) (p a))
    have split := total_add w p a (l-a)
    rw [Nat.add_sub_of_le (by omega : a ≤ l)] at split
    omega

theorem dist_exact (a : Nat) (u v : V) : dist G w a u v =
    sInf {q : Nat | ∃ (l : Nat) (p : Fin (l+1) → V), a ≤ l ∧ p 0 = u ∧ p (Fin.last l) = v ∧
      (∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)) ∧
      q = ∑ i : Fin l, w (p i.castSucc) (p i.succ)} := by
  unfold dist
  congr 1
  ext q
  constructor
  · rintro ⟨l, p, ha, hu, hv, hp, eq⟩
    exact ⟨l, restrict p l, ha, hu, hv, fun i => hp i i.isLt, eq.trans (fin_total _ _ _).symm⟩
  · rintro ⟨l, p, ha, hu, hv, hp, eq⟩
    refine ⟨l, extend p, ha, ?_, ?_, (fin_valid G.Adj p).mp hp, eq.trans (extend_total w p)⟩
    · simpa [extend] using hu
    · simpa [extend, Fin.last] using hv

end Distance

def orient (a b : C) : Nat := if b = a+1 then 0 else 1

def fee {V : Type} (c : V → C) (u v : V) := orient (c u) (c v)

theorem orient_sum : ∀ a b : C, a ≠ b → orient a b + orient b a = 1 := by
  decide +kernel

def paint (c : C) (h : Int) : C := ⟨(((c.val : Int) + 2*h) % 3).toNat, by omega⟩

def colorResidue (c g : C) : Int := ((2 * (g-c)).val : Int)

theorem colorResidue_spec : ∀ c g : C, ((c.val : Int) + 2*colorResidue c g) % 3 = g.val := by
  decide +kernel

theorem colorResidue_bounds (c g : C) : 0 ≤ colorResidue c g ∧ colorResidue c g < 3 := by
  have h := (2 * (g-c)).isLt
  unfold colorResidue
  omega

theorem paint_eq (c g : C) (z : Int) : paint c z = g ↔ z % 3 = colorResidue c g := by
  have spec := colorResidue_spec c g
  have br := colorResidue_bounds c g
  constructor
  · intro eq
    have hv := congrArg Fin.val eq
    simp only [paint] at hv
    omega
  · intro re
    apply Fin.ext
    simp only [paint]
    omega

theorem paint_add (c : C) (a b : Int) : paint (paint c a) b = paint c (a+b) := by
  apply Fin.ext
  simp only [paint]
  omega

theorem paint_zero : ∀ c : C, paint c 0 = c := by decide +kernel

theorem bad_residue : ∀ a b : C, a ≠ b →
    ((b.val : Int) - a.val + 2 * ((orient a b : Int)+1)) % 3 = 0 := by
  decide +kernel

theorem paint_edge (a b : C) (ne : a ≠ b) (x y : Int) :
    paint a x = paint b y ↔ (y - x - ((orient a b : Int)+1)) % 3 = 0 := by
  have spec := bad_residue a b ne
  constructor
  · intro eq
    have hv := congrArg Fin.val eq
    simp only [paint] at hv
    omega
  · intro re
    apply Fin.ext
    simp only [paint]
    omega

def amount (a b : C) : Int := if a = b then 0 else if b = a+2 then 1 else -1

theorem amount_spec : ∀ a b : C, paint a (amount a b) = b ∧
    (-1 ≤ amount a b ∧ amount a b ≤ 1) ∧ (a = b → amount a b = 0) := by
  decide +kernel

def lifted {V : Type} (f : Nat → V → C) : Nat → V → Int
  | 0, _ => 0
  | t+1, u => lifted f t u + amount (f t u) (f (t+1) u)

theorem paint_lifted {V : Type} (f : Nat → V → C) (t : Nat) (u : V) :
    paint (f 0 u) (lifted f t u) = f t u := by
  induction t with
  | zero => exact paint_zero _
  | succ t ih =>
    rw [lifted, ← paint_add, ih, (amount_spec _ _).1]

def Lift {V : Type} (G : SimpleGraph V) (c : V → C) (T : Nat) (H : Nat → V → Int) : Prop :=
  ∀ t s, t ≤ T → s ≤ T → Nat.dist t s ≤ 1 →
    ∀ u v, G.Adj u v → H s v - H t u ≤ fee c u v

theorem lift_schedule {V : Type} (G : SimpleGraph V) (c : V → C) (T : Nat)
    (f : Fin (T+1) → V → C) (first : f 0 = c)
    (good : ∀ t u v, G.Adj u v → f t u ≠ f t v)
    (freeze : ∀ (t : Fin T) u v, G.Adj u v →
      f t.succ u = f t.castSucc u ∨ f t.succ v = f t.castSucc v) :
    ∃ H, (∀ u, H 0 u = 0) ∧ Lift G c T H ∧ ∀ t u, paint (c u) (H t.val u) = f t u := by
  let g := extend f
  let H := lifted g
  have gzero : g 0 = c := by simpa [g, extend] using first
  have realize (t : Nat) (u : V) : paint (c u) (H t u) = g t u := by
    rw [← gzero]
    exact paint_lifted g t u
  have fext (t : Fin (T+1)) : g t.val = f t := by
    change extend f t.val = f t
    exact extend_le f _ (Nat.le_of_lt_succ t.isLt)
  have stationary (t : Nat) (ht : t < T) (u v : V) (e : G.Adj u v) :
      H (t+1) u = H t u ∨ H (t+1) v = H t v := by
    let i : Fin T := ⟨t, ht⟩
    have hs : g (t+1) = f i.succ := fext i.succ
    have ht' : g t = f i.castSucc := fext i.castSucc
    have h : g (t+1) u = g t u ∨ g (t+1) v = g t v := by
      rw [hs, ht']
      exact freeze i u v e
    rcases h with hu | hv
    · left
      simp [H, lifted, (amount_spec _ _).2.2 hu.symm]
    · right
      simp [H, lifted, (amount_spec _ _).2.2 hv.symm]
  have static (u v : V) (e : G.Adj u v) (t : Nat) (bt : t ≤ T) :
      (fee c u v : Int)-1 ≤ H t v - H t u ∧ H t v - H t u ≤ fee c u v := by
    have ne : c u ≠ c v := by simpa only [first] using good 0 u v e
    induction t with
    | zero =>
      have h := orient_sum _ _ ne
      change (fee c u v : Int)-1 ≤ (0 : Int)-0 ∧ (0 : Int)-0 ≤ fee c u v
      exact ⟨by unfold fee; omega, by omega⟩
    | succ t ih =>
      have old := ih (by omega)
      have fixed := stationary t (by omega) u v e
      let a := amount (g t u) (g (t+1) u)
      let b := amount (g t v) (g (t+1) v)
      have hu : H (t+1) u = H t u + a := rfl
      have hv : H (t+1) v = H t v + b := rfl
      have ab : -1 ≤ a ∧ a ≤ 1 := (amount_spec _ _).2.1
      have bb : -1 ≤ b ∧ b ≤ 1 := (amount_spec _ _).2.1
      let i : Fin (T+1) := ⟨t+1, by omega⟩
      have eq : g (t+1) = f i := fext i
      have neq : paint (c u) (H (t+1) u) ≠ paint (c v) (H (t+1) v) := by
        rw [realize, realize, eq]
        exact good i u v e
      have forbid : (H (t+1) v - H (t+1) u - ((fee c u v : Int)+1)) % 3 ≠ 0 :=
        fun eq => neq ((paint_edge _ _ ne _ _).mpr eq)
      rcases fixed with fixed | fixed <;> omega
  refine ⟨H, fun _ => rfl, ?_, fun t u => (realize t.val u).trans (congrFun (fext t) u)⟩
  intro t s ht hs near u v e
  have cases : t = s ∨ s = t+1 ∨ t = s+1 := by unfold Nat.dist at near; omega
  rcases cases with rfl | rfl | rfl
  · exact (static u v e t ht).2
  · rcases stationary t (by omega) u v e with hu | hv
    · simpa only [hu] using (static u v e (t+1) hs).2
    · simpa only [hv] using (static u v e t ht).2
  · rcases stationary s (by omega) u v e with hu | hv
    · simpa only [hu] using (static u v e s hs).2
    · simpa only [hv] using (static u v e (s+1) ht).2

theorem schedule_lift {V : Type} {G : SimpleGraph V} {c : V → C} {T : Nat}
    (proper : ∀ u v, G.Adj u v → c u ≠ c v) {H : Nat → V → Int}
    (zero : ∀ u, H 0 u = 0) (good : Lift G c T H) :
    let f := fun (t : Fin (T+1)) u => paint (c u) (H t.val u)
    f 0 = c ∧ (∀ t u v, G.Adj u v → f t u ≠ f t v) ∧
      ∀ (t : Fin T) u v, G.Adj u v →
        f t.succ u = f t.castSucc u ∨ f t.succ v = f t.castSucc v := by
  dsimp only
  refine ⟨funext (fun u => by simp [zero, paint_zero]), ?_, ?_⟩
  · intro t u v e heq
    have near : Nat.dist t.val t.val ≤ 1 := by simp [Nat.dist]
    have tt : t.val ≤ T := by omega
    have a := good t t tt tt near u v e
    have b := good t t tt tt near v u e.symm
    have s := orient_sum _ _ (proper u v e)
    have r := (paint_edge _ _ (proper u v e) _ _).mp heq
    unfold fee at a b
    omega
  · intro t u v e
    let a := t.val
    let b := a+1
    have at' : a ≤ T := by dsimp [a]; omega
    have bt : b ≤ T := by dsimp [a, b]; omega
    have aa : Nat.dist a a ≤ 1 := by simp [Nat.dist]
    have ab : Nat.dist a b ≤ 1 := by unfold Nat.dist; dsimp [b]; omega
    have ba : Nat.dist b a ≤ 1 := by unfold Nat.dist; dsimp [b]; omega
    have bb : Nat.dist b b ≤ 1 := by simp [Nat.dist]
    by_cases hu : H b u = H a u
    · left
      exact congrArg (paint (c u)) hu
    by_cases hv : H b v = H a v
    · right
      exact congrArg (paint (c v)) hv
    exfalso
    have h1 := good a a at' at' aa u v e
    have h2 := good a b at' bt ab u v e
    have h3 := good b a bt at' ba u v e
    have h4 := good b b bt bt bb u v e
    have h5 := good a a at' at' aa v u e.symm
    have h6 := good a b at' bt ab v u e.symm
    have h7 := good b a bt at' ba v u e.symm
    have h8 := good b b bt bt bb v u e.symm
    have sum := orient_sum _ _ (proper u v e)
    unfold fee at h1 h2 h3 h4 h5 h6 h7 h8
    omega

theorem along {V : Type} {G : SimpleGraph V} {c : V → C} {T : Nat} {H : Nat → V → Int}
    (h : Lift G c T H) (l : Nat) (p : Nat → V) (hp : valid G.Adj p l)
    (t s : Nat) (ht : t ≤ T) (hs : s ≤ T) (he : Nat.dist t s ≤ l) :
    H s (p l) - H t (p 0) ≤ total (fee c) p l := by
  induction l generalizing p t s with
  | zero =>
    have eq : t = s := by unfold Nat.dist at he; omega
    subst s
    simp [total]
  | succ l ih =>
    let mid := if t < s then t+1 else if s < t then t-1 else t
    have mt : mid ≤ T := by dsimp [mid]; split <;> (try split) <;> omega
    have tm : Nat.dist t mid ≤ 1 := by unfold Nat.dist; dsimp [mid]; split <;> (try split) <;> omega
    have ms : Nat.dist mid s ≤ l := by
      unfold Nat.dist at *
      dsimp [mid]
      split <;> (try split) <;> omega
    have step : H mid (p 1) - H t (p 0) ≤ fee c (p 0) (p 1) :=
      h t mid ht mt tm _ _ (hp 0 (by omega))
    have vr : valid G.Adj (shift p 1) l := by
      intro i hi
      simpa only [shift, Nat.add_assoc] using hp (1+i) (by omega)
    have path := ih (shift p 1) vr mid s mt hs ms
    change H s (p (1+l)) - H mid (p 1) ≤ _ at path
    have ts := total_add (fee c) p 1 l
    have one : total (fee c) p 1 = fee c (p 0) (p 1) := by simp [total]
    rw [one, Nat.add_comm 1 l] at ts
    rw [Nat.add_comm 1 l] at path
    omega

theorem lift_bound {V : Type} {G : SimpleGraph V} {c : V → C} {T : Nat} {H : Nat → V → Int}
    (conn : G.Connected) (nbr : ∀ u, ∃ v, G.Adj u v) (h : Lift G c T H)
    (t s : Nat) (ht : t ≤ T) (hs : s ≤ T) (u v : V) :
    H s v - H t u ≤ dist G (fee c) (Nat.dist t s) u v := by
  obtain ⟨l, hl, p, a, b, good, eq⟩ := dist_exists G (fee c) conn nbr (Nat.dist t s) u v
  have low := along h l p good t s ht hs hl
  rwa [a, b, eq] at low

theorem telescope {V : Type} (q : V → Int) (p : Nat → V) (l : Nat) :
    total (fun u v => q v-q u) p l = q (p l) - q (p 0) := by
  induction l with
  | zero => simp [total]
  | succ l ih =>
    unfold total at *
    rw [Finset.sum_range_succ, ih]
    dsimp only
    omega

theorem cycle_iff {O : Type} [Fintype O] (base : O) (w : O → O → Int) :
    (∃ q : O → Int, ∀ i j, q j-q i ≤ w i j) ↔
      ∀ (l : Nat) (p : Fin (l+1) → O), 1 ≤ l → l ≤ Fintype.card O → p 0 = p (Fin.last l) →
        0 ≤ ∑ i : Fin l, w (p i.castSucc) (p i.succ) := by
  constructor
  · rintro ⟨q, hq⟩ l p _ _ closed
    rw [extend_total]
    have h : total (fun i j => q j-q i) (extend p) l ≤ total w (extend p) l :=
      Finset.sum_le_sum (fun i _ => hq _ _)
    rw [telescope] at h
    have eq : extend p 0 = extend p l := by simpa [extend, Fin.last] using closed
    simpa [eq] using h
  · intro test
    apply potentials w base
    intro l p hl hc eq
    simpa only [fin_total] using test l (restrict p l) hl hc eq

noncomputable def travel {V : Type} (G : SimpleGraph V) (c : V → C) (t s : Nat) (u v : V) : Nat :=
  dist G (fee c) (Nat.dist t s) u v

theorem travel_step {V : Type} {G : SimpleGraph V} {c : V → C}
    (conn : G.Connected) (nbr : ∀ u, ∃ v, G.Adj u v)
    (r t s : Nat) (v u z : V) (near : Nat.dist t s ≤ 1) (e : G.Adj u z) :
    travel G c r s v z ≤ travel G c r t v u + fee c u z := by
  have tr : Nat.dist r s ≤ Nat.dist r t + Nat.dist t s := by unfold Nat.dist; omega
  unfold travel
  have d1 := dist_mono G (fee c) conn nbr tr v z
  have d2 := dist_triangle G (fee c) conn nbr (Nat.dist r t) (Nat.dist t s) v u z
  have d3 := dist_single G (fee c) _ near e
  omega

theorem extend_heights {V O : Type} [Fintype O] {G : SimpleGraph V} {c : V → C} {T : Nat}
    (conn : G.Connected) (nbr : ∀ u, ∃ v, G.Adj u v) (base : O)
    (time : O → Nat) (site : O → V) (h : O → Int)
    (ok : ∀ i j, h j-h i ≤ travel G c (time i) (time j) (site i) (site j)) :
    ∃ H, Lift G c T H ∧ ∀ i, H (time i) (site i) = h i := by
  classical
  let cost (t : Nat) (u : V) (i : O) := h i + (travel G c (time i) t (site i) u : Int)
  let candidates (t : Nat) (u : V) := Finset.univ.image (cost t u)
  have ne (t : Nat) (u : V) : (candidates t u).Nonempty :=
    ⟨_, Finset.mem_image.mpr ⟨base, Finset.mem_univ _, rfl⟩⟩
  let H (t : Nat) (u : V) : Int := (candidates t u).min' (ne t u)
  have hit (t : Nat) (u : V) : ∃ i, cost t u i = H t u := by
    obtain ⟨i, _, eq⟩ := Finset.mem_image.mp (Finset.min'_mem (candidates t u) (ne t u))
    exact ⟨i, eq⟩
  have lower (t : Nat) (u : V) (i : O) : H t u ≤ cost t u i :=
    Finset.min'_le (candidates t u) _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  refine ⟨H, ?_, ?_⟩
  · intro t s _ _ near u v adj
    obtain ⟨i, imin⟩ := hit t u
    have hi := lower s v i
    have path := travel_step conn nbr (time i) t s (site i) u v near adj (c := c)
    dsimp [cost] at hi imin
    omega
  · intro i
    apply le_antisymm
    · have h := lower (time i) (site i) i
      simpa [cost, travel, Nat.dist, dist_zero] using h
    · obtain ⟨j, hj⟩ := hit (time i) (site i)
      dsimp [cost] at hj
      have hh := ok j i
      omega

noncomputable def rounded {V O : Type} (G : SimpleGraph V) (c : V → C)
    (time : O → Nat) (site : O → V) (anchor : O → Bool) (res : O → Int) (i j : O) : Int :=
  let raw := ((travel G c (time i) (time j) (site i) (site j) : Int) + res i - res j) / 3
  if anchor i && anchor j then min 0 raw else raw

def times {k T n : Nat} (atTime : Fin k → Fin (T+1)) : Fin n ⊕ Fin k → Nat :=
  Sum.elim (fun _ => 0) (fun i => (atTime i).val)

def sites {n k : Nat} (site : Fin k → Fin n) : Fin n ⊕ Fin k → Fin n :=
  Sum.elim id site

def anchors {n k : Nat} : Fin n ⊕ Fin k → Bool :=
  Sum.elim (fun _ => true) (fun _ => false)

def residues {n k : Nat} (c : Fin n → C) (site : Fin k → Fin n) (goal : Fin k → C) :
    Fin n ⊕ Fin k → Int :=
  Sum.elim (fun _ => 0) (fun i => colorResidue (c (site i)) (goal i))

theorem checkpoints {n k T : Nat} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (c : Fin n → C)
    (conn : G.Connected) (proper : ∀ u v, G.Adj u v → c u ≠ c v)
    (atTime : Fin k → Fin (T+1)) (site : Fin k → Fin n) (goal : Fin k → C) :
    (∃ f : Fin (T+1) → Fin n → C, f 0 = c ∧
      (∀ t u v, G.Adj u v → f t u ≠ f t v) ∧
      (∀ (t : Fin T) u v, G.Adj u v →
        f t.succ u = f t.castSucc u ∨ f t.succ v = f t.castSucc v) ∧
      ∀ i, f (atTime i) (site i) = goal i) ↔
    ∀ (l : Nat) (p : Fin (l+1) → Fin n ⊕ Fin k), 1 ≤ l → l ≤ n+k → p 0 = p (Fin.last l) →
      0 ≤ ∑ i : Fin l,
        rounded G c (times atTime) (sites site) anchors (residues c site goal) (p i.castSucc) (p i.succ) := by
  let O := Fin n ⊕ Fin k
  let base : O := .inl ⟨0, by omega⟩
  let time : O → Nat := times atTime
  let loc : O → Fin n := sites site
  let a : O → Bool := anchors
  let r : O → Int := residues c site goal
  let w := rounded G c time loc a r
  have nbr := neighbor_of_connected hn conn
  have Tle (i : O) : time i ≤ T := by
    rcases i with _ | i
    · exact Nat.zero_le T
    · exact Nat.le_of_lt_succ (atTime i).isLt
  have cyc : (∃ q : O → Int, ∀ i j, q j-q i ≤ w i j) ↔
      ∀ (l : Nat) (p : Fin (l+1) → O), 1 ≤ l → l ≤ n+k → p 0 = p (Fin.last l) →
        0 ≤ ∑ i : Fin l, w (p i.castSucc) (p i.succ) := by
    simpa only [O, Fintype.card_sum, Fintype.card_fin] using cycle_iff base w
  change _ ↔ ∀ (l : Nat) (p : Fin (l+1) → O), 1 ≤ l → l ≤ n+k → p 0 = p (Fin.last l) →
    0 ≤ ∑ i : Fin l, w (p i.castSucc) (p i.succ)
  rw [← cyc]
  constructor
  · rintro ⟨f, first, good, freeze, observed⟩
    obtain ⟨H, H0, hl, realize⟩ := lift_schedule G c T f first good freeze
    let z (i : O) := H (time i) (loc i)
    have modz (i : O) : z i % 3 = r i := by
      rcases i with u | i
      · change H 0 u % 3 = 0
        rw [H0]
        decide
      · exact (paint_eq _ _ _).mp ((realize (atTime i) (site i)).trans (observed i))
    let q (i : O) := z i / 3
    have decomp (i : O) : z i = r i + 3*q i := by
      dsimp [q]
      have hm := modz i
      omega
    have q0 (i : O) (ha : a i = true) : q i = 0 := by
      rcases i with u | i
      · change H 0 u / 3 = 0
        rw [H0]
        decide
      · cases ha
    refine ⟨q, fun i j => ?_⟩
    have hb : z j-z i ≤ travel G c (time i) (time j) (loc i) (loc j) :=
      lift_bound conn nbr hl _ _ (Tle i) (Tle j) _ _
    rw [decomp i, decomp j] at hb
    have raw : q j-q i ≤ ((travel G c (time i) (time j) (loc i) (loc j) : Int) + r i - r j)/3 := by
      omega
    dsimp only [w, rounded]
    by_cases h : (a i && a j) = true
    · rw [ite_eq_left h]
      have ha : a i = true ∧ a j = true := by
        cases hi : a i <;> cases hj : a j <;> simp_all
      obtain ⟨ai, aj⟩ := ha
      exact le_min (by simp [q0 i ai, q0 j aj]) raw
    · rw [ite_eq_right h]
      exact raw
  · rintro ⟨q, bound⟩
    let h (i : O) := r i + 3*(q i - q base)
    have ab : a base = true := rfl
    have zero (u : Fin n) : h (.inl u) = 0 := by
      have au : a (.inl u) = true := rfl
      have b1 := bound base (.inl u)
      have b2 := bound (.inl u) base
      dsimp only [w, rounded] at b1 b2
      simp only [ab, au, Bool.and_self, ite_true] at b1 b2
      have al := b1.trans (min_le_left _ _)
      have bl := b2.trans (min_le_left _ _)
      change 0 + 3 * (q (.inl u) - q base) = 0
      omega
    have ok (i j : O) : h j-h i ≤ travel G c (time i) (time j) (loc i) (loc j) := by
      have b := bound i j
      dsimp only [w, rounded] at b
      have raw : q j-q i ≤
          ((travel G c (time i) (time j) (loc i) (loc j) : Int) + r i - r j)/3 := by
        by_cases he : (a i && a j) = true
        · rw [ite_eq_left he] at b
          exact b.trans (min_le_right _ _)
        · rwa [ite_eq_right he] at b
      dsimp only [h]
      omega
    obtain ⟨H, hgood, marks⟩ := extend_heights (T := T) conn nbr base time loc h ok
    have start (u : Fin n) : H 0 u = 0 := (marks (.inl u)).trans (zero u)
    obtain ⟨eq, col, freeze⟩ := schedule_lift proper start hgood
    refine ⟨_, eq, col, freeze, fun i => ?_⟩
    apply (paint_eq _ _ _).mpr
    have e : H (atTime i).val (site i) = h (.inr i) := marks (.inr i)
    rw [e]
    have br := colorResidue_bounds (c (site i)) (goal i)
    change ((colorResidue (c (site i)) (goal i)) + 3 * (q (.inr i) - q base)) % 3 =
      colorResidue (c (site i)) (goal i)
    omega

end PEqualNP.Outside.L_lib_3024_aux

open PEqualNP.Outside.L_lib_3024_aux in
theorem PEqualNP.Outside.L_lib_3024 : ∀ n k T : Nat, 2 ≤ n →
  let V := Fin n
  let P := (Fin n) ⊕ (Fin k)
  ∀ (G : SimpleGraph V) (c : V → Fin 3), G.Connected →
  (∀ u v, G.Adj u v → c u ≠ c v) →
  let fee := fun u v : V => if c v = c u + 1 then (0 : Nat) else 1
  let D := fun (a : Nat) (u v : V) => sInf {q : Nat | ∃ (l : Nat) (p : Fin (l+1) → V),
    a ≤ l ∧ p 0 = u ∧ p (Fin.last l) = v ∧
    (∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)) ∧
    q = Finset.univ.sum (fun i : Fin l => fee (p i.castSucc) (p i.succ))}
  (∀ a b u v, D (a+b) u v =
    sInf (Set.range (fun w : V => D a u w + D b w v))) ∧
  ∀ (atTime : Fin k → Fin (T+1)) (site : Fin k → V) (goal : Fin k → Fin 3),
    let whenAt : P → Nat := Sum.elim (fun _ => 0) (fun i => (atTime i).val)
    let whereAt : P → V := Sum.elim id site
    let anchor : P → Bool := Sum.elim (fun _ => true) (fun _ => false)
    let residue : P → Int := Sum.elim (fun _ => 0)
      (fun i => ↑((2 * (goal i - c (site i))).val))
    let weight := fun i j : P =>
      let q := ((D (Nat.dist (whenAt i) (whenAt j)) (whereAt i) (whereAt j) : Int)
        + residue i - residue j) / 3
      if anchor i && anchor j then min 0 q else q
    (∃ f : Fin (T+1) → V → Fin 3, f 0 = c ∧
      (∀ t u v, G.Adj u v → f t u ≠ f t v) ∧
      (∀ (t : Fin T) u v, G.Adj u v →
        f t.succ u = f t.castSucc u ∨ f t.succ v = f t.castSucc v) ∧
      ∀ i, f (atTime i) (site i) = goal i) ↔
    ∀ (l : Nat) (p : Fin (l+1) → P), 1 ≤ l → l ≤ n+k →
      p 0 = p (Fin.last l) →
      0 ≤ Finset.univ.sum (fun i : Fin l => weight (p i.castSucc) (p i.succ)) := by
  intro n k T hn V P G c conn proper localFee D
  have hd : D = dist G (fee c) := by
    funext a u v
    exact (dist_exact G (fee c) a u v).symm
  rw [hd]
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact ⟨dist_product G (fee c) conn (neighbor_of_connected hn conn), checkpoints hn G c conn proper⟩
