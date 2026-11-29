import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Lattice
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.AbsoluteValue.Basic

namespace PEqualNP.Outside.L_lib_2766


theorem extend {ι : Type} [Fintype ι] [Nonempty ι] (Q : (ι → ℤ) → Prop)
    (hmax : ∀ x y, Q x → Q y → Q (x ⊔ y)) (hmin : ∀ x y, Q x → Q y → Q (x ⊓ y))
    (htr : ∀ x c, Q x → Q (fun j => x j + c))
    (D : ι → ι → ℤ) (hatt : ∀ i j, ∃ x, Q x ∧ x j - x i = D i j)
    (z : ι → ℤ) (hz : ∀ i j, z j - z i ≤ D i j) : Q z := by
  have hy : ∀ i j, ∃ y, Q y ∧ y i = z i ∧ y j ≤ z j := by
    intro i j
    obtain ⟨x, hx, hxe⟩ := hatt j i
    refine ⟨fun l => x l + (z i - x i), htr _ _ hx, by simp, ?_⟩
    have := hz j i
    simp only
    omega
  choose y hyQ hyi hyj using hy
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  let vv : ι → ι → ℤ := fun i => Finset.univ.inf' hne (y i)
  have hvQ : ∀ i, Q (vv i) := fun i =>
    Finset.inf'_induction hne (y i) (fun a ha b hb => hmin a b ha hb) (fun j _ => hyQ i j)
  have hvi : ∀ i, vv i i = z i := by
    intro i
    apply le_antisymm
    · calc vv i i ≤ y i i i := by
            have := Finset.inf'_le (y i) (Finset.mem_univ i)
            exact this i
        _ = z i := hyi i i
    · simp only [vv, Finset.inf'_apply]
      exact Finset.le_inf' _ _ (fun j _ => (hyi i j).ge)
  have hvj : ∀ i j, vv i j ≤ z j := by
    intro i j
    calc vv i j ≤ y i j j := by
          have := Finset.inf'_le (y i) (Finset.mem_univ j)
          exact this j
      _ ≤ z j := hyj i j
  let w : ι → ℤ := Finset.univ.sup' hne vv
  have hwQ : Q w := Finset.sup'_induction hne vv (fun a ha b hb => hmax a b ha hb) (fun i _ => hvQ i)
  have hw : w = z := by
    funext j
    apply le_antisymm
    · simp only [w, Finset.sup'_apply]
      exact Finset.sup'_le _ _ (fun i _ => hvj i j)
    · calc z j = vv j j := (hvi j).symm
        _ ≤ w j := by
          have := Finset.le_sup' vv (Finset.mem_univ j)
          exact this j
  rw [← hw]; exact hwQ



theorem abs1 {x : ℤ} (h : |x| = 1) : x = 1 ∨ x = -1 := by
  rcases abs_eq (by norm_num : (0:ℤ) ≤ 1) |>.mp h with h | h <;> simp [h]

theorem lip {V : Type} {G : SimpleGraph V} {H : V → ℤ}
    (hs : ∀ a c, G.Adj a c → |H a - H c| = 1) {a c : V} (w : G.Walk a c) :
    H a - H c ≤ w.length ∧ H c - H a ≤ w.length := by
  induction w with
  | nil => simp
  | cons hadj p ih =>
    rename_i x y z
    have := abs1 (hs _ _ hadj)
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

theorem parw {V : Type} {G : SimpleGraph V} {H H' : V → ℤ}
    (hs : ∀ a c, G.Adj a c → |H a - H c| = 1) (hs' : ∀ a c, G.Adj a c → |H' a - H' c| = 1)
    {a c : V} (w : G.Walk a c) : (H a - H' a) % 2 = (H c - H' c) % 2 := by
  induction w with
  | nil => rfl
  | cons hadj p ih =>
    have := abs1 (hs _ _ hadj)
    have := abs1 (hs' _ _ hadj)
    omega

theorem tipclose {V P : Type} {G : SimpleGraph V} (hc : G.Connected) {H : V → ℤ}
    (hs : ∀ a c, G.Adj a c → |H a - H c| = 1) (tip : P → V) (h : P → ℤ)
    (ht : ∀ i, H (tip i) = 6 * h i) (i j : P) (hd : G.dist (tip i) (tip j) < 6) : h i = h j := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist (tip i) (tip j)
  have := lip hs w
  rw [hw, ht, ht] at this
  omega

theorem distb {V P : Type} {G : SimpleGraph V} (hc : G.Connected) {H : V → ℤ}
    (hs : ∀ a c, G.Adj a c → |H a - H c| = 1) (tip : P → V) (h : P → ℤ)
    (ht : ∀ i, H (tip i) = 6 * h i) (i j : P) : h j - h i ≤ G.dist (tip i) (tip j) := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist (tip i) (tip j)
  have := lip hs w
  rw [hw, ht, ht] at this
  omega

theorem abs1' {x : ℤ} (h : x = 1 ∨ x = -1) : |x| = 1 := by
  rcases h with h | h <;> simp [h]

theorem reach {V P E : Type} {G : SimpleGraph V} (hc : G.Connected) (tip : P → V)
    (u v : E → P) (A : E → Finset ℤ) {h h' : P → ℤ} {H H' : V → ℤ}
    (hs : ∀ a c, G.Adj a c → |H a - H c| = 1) (hs' : ∀ a c, G.Adj a c → |H' a - H' c| = 1)
    (ht : ∀ i, H (tip i) = 6 * h i) (ht' : ∀ i, H' (tip i) = 6 * h' i)
    (hA : ∀ e, h (v e) - h (u e) ∈ A e) (hA' : ∀ e, h' (v e) - h' (u e) ∈ A e) (s i : P)
    (hr : Relation.ReflTransGen (fun i j : P => G.dist (tip i) (tip j) < 6 ∨ ∃ e, ((u e = i ∧ v e = j) ∨ (u e = j ∧ v e = i)) ∧
        ∀ x ∈ A e, ∀ y ∈ A e, x % 2 = y % 2) s i) (h0 : h s % 2 = h' s % 2) : h i % 2 = h' i % 2 := by
  induction hr with
  | refl => exact h0
  | tail _ hl ih =>
    rename_i b c _
    rcases hl with hd | ⟨e, he, hpe⟩
    · rw [← tipclose hc hs tip h ht b c hd, ← tipclose hc hs' tip h' ht' b c hd]; exact ih
    · have := hpe _ (hA e) _ (hA' e)
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2 <;> omega

theorem clos {V P E : Type} {G : SimpleGraph V} (tip : P → V)
    (u v : E → P) (A : E → Finset ℤ) {h h' : P → ℤ} {H H' : V → ℤ}
    (hs : ∀ a c, G.Adj a c → |H a - H c| = 1) (hs' : ∀ a c, G.Adj a c → |H' a - H' c| = 1)
    (ht : ∀ i, H (tip i) = 6 * h i) (ht' : ∀ i, H' (tip i) = 6 * h' i)
    (hA : ∀ e, h (v e) - h (u e) ∈ A e) (hA' : ∀ e, h' (v e) - h' (u e) ∈ A e)
    (hconv : ∀ e x y z, x ∈ A e → z ∈ A e → x % 2 = y % 2 → y % 2 = z % 2 → x ≤ y → y ≤ z → y ∈ A e)
    (hP : ∀ a, H a % 2 = H' a % 2) (hp : ∀ i, h i % 2 = h' i % 2) :
    ((∀ a c, G.Adj a c → |max (H a) (H' a) - max (H c) (H' c)| = 1) ∧
      (∀ i, max (H (tip i)) (H' (tip i)) = 6 * max (h i) (h' i)) ∧
      (∀ e, max (h (v e)) (h' (v e)) - max (h (u e)) (h' (u e)) ∈ A e)) ∧
    ((∀ a c, G.Adj a c → |min (H a) (H' a) - min (H c) (H' c)| = 1) ∧
      (∀ i, min (H (tip i)) (H' (tip i)) = 6 * min (h i) (h' i)) ∧
      (∀ e, min (h (v e)) (h' (v e)) - min (h (u e)) (h' (u e)) ∈ A e)) := by
  have key : ∀ e y, (y = h (v e) - h (u e) ∨ y = h' (v e) - h' (u e) ∨
      (min (h (v e) - h (u e)) (h' (v e) - h' (u e)) ≤ y ∧ y ≤ max (h (v e) - h (u e)) (h' (v e) - h' (u e)) ∧
        y % 2 = (h (v e) - h (u e)) % 2)) → y ∈ A e := by
    intro e y hy
    have p1 := hp (v e)
    have p2 := hp (u e)
    rcases hy with hy | hy | ⟨h1, h2, h3⟩
    · rw [hy]; exact hA e
    · rw [hy]; exact hA' e
    · rcases le_total (h (v e) - h (u e)) (h' (v e) - h' (u e)) with hl | hl
      · exact hconv e _ y _ (hA e) (hA' e) (by omega) (by omega) (by omega) (by omega)
      · exact hconv e _ y _ (hA' e) (hA e) (by omega) (by omega) (by omega) (by omega)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a c hac
    have := abs1 (hs _ _ hac); have := abs1 (hs' _ _ hac); have := hP a; have := hP c
    exact abs1' (by omega)
  · intro i; rw [ht, ht']; omega
  · intro e; apply key; have := hp (v e); have := hp (u e); omega
  · intro a c hac
    have := abs1 (hs _ _ hac); have := abs1 (hs' _ _ hac); have := hP a; have := hP c
    exact abs1' (by omega)
  · intro i; rw [ht, ht']; omega
  · intro e; apply key; have := hp (v e); have := hp (u e); omega


theorem m54 : (∀ n p q k r : Nat, let P := Fin (p+1)
  let T := Fin (k+1)
  ∀ (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (tip : P → Fin n)
      (u v : Fin q → P) (A : Fin q → Finset Int) (port : T → P) (bit : T → Bool)
      (seed : Fin r → P),
    G.Connected → (∀ a c, G.Adj a c → side a ≠ side c) →
    (∀ i, side (tip i) = false) → bit 0 = false →
    (∀ e x y z, x ∈ A e → z ∈ A e → x % 2 = y % 2 → y % 2 = z % 2 →
      x ≤ y → y ≤ z → y ∈ A e) →
    let link := fun i j : P =>
      G.dist (tip i) (tip j) < 6 ∨ ∃ e, ((u e = i ∧ v e = j) ∨ (u e = j ∧ v e = i)) ∧
        ∀ x ∈ A e, ∀ y ∈ A e, x % 2 = y % 2
    (∀ i, (∃ a, Relation.ReflTransGen link (port a) i) ∨
          (∃ b, Relation.ReflTransGen link (seed b) i)) →
    let trace := fun (g : Fin r → Bool) (z : T → Int) =>
      ∃ (h : P → Int) (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
        h (port 0) = 0 ∧ (∀ a, H a % 3 = ((f a).val : Int)) ∧
        (∀ a c, G.Adj a c → |H a - H c| = 1) ∧ (∀ i, H (tip i) = 6*h i) ∧
        (∀ a, h (port a) = 2*z a+(if bit a then 1 else 0)) ∧
        (∀ b, h (seed b) % 2 = (if g b then 1 else 0)) ∧
        ∀ e, mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧ h (v e)-h (u e) ∈ A e
    ∃ (live : (Fin r → Bool) → Bool) (D : (Fin r → Bool) → T → T → Int),
      ∀ g, (live g = true ↔ ∃ z, trace g z) ∧
        (∀ z, trace g z ↔ live g = true ∧ z 0 = 0 ∧ ∀ i j, z j-z i ≤ D g i j) ∧
        (live g = true → (∀ i, D g i i = 0) ∧
          (∀ i j a, D g i a ≤ D g i j+D g j a) ∧
          ∀ i, trace g (fun j => D g i j-D g i 0))) := by
  intro n p q k r P T G side tip u v A port bit seed hc hside htip hbit hconv link hreach trace
  have fin3 : ∀ x y : Fin 3, ∃ m : Fin 3, m ≠ x ∧ m ≠ y := by decide
  have key : ∀ g, ∃ (l : Bool) (Dg : T → T → ℤ), (l = true ↔ ∃ z, trace g z) ∧
      (∀ z, trace g z ↔ l = true ∧ z 0 = 0 ∧ ∀ i j, z j - z i ≤ Dg i j) ∧
      (l = true → (∀ i, Dg i i = 0) ∧ (∀ i j a, Dg i a ≤ Dg i j + Dg j a) ∧
        ∀ i, trace g (fun j => Dg i j - Dg i 0)) := by
    intro g
    let Q : (T → ℤ) → Prop := fun z => ∃ (h : P → ℤ) (H : Fin n → ℤ),
      (∀ a c, G.Adj a c → |H a - H c| = 1) ∧ (∀ i, H (tip i) = 6*h i) ∧
      (∀ a, h (port a) = 2*z a+(if bit a then 1 else 0)) ∧
      (∀ b, h (seed b) % 2 = (if g b then 1 else 0)) ∧ ∀ e, h (v e)-h (u e) ∈ A e
    have hTQ : ∀ z, trace g z ↔ Q z ∧ z 0 = 0 := by
      intro z; constructor
      · rintro ⟨h, H, f, mid, h0, -, hs, ht, hp, hsd, he⟩
        refine ⟨⟨h, H, hs, ht, hp, hsd, fun e => (he e).2.2⟩, ?_⟩
        have := hp 0
        rw [hbit] at this
        simp at this
        omega
      · rintro ⟨⟨h, H, hs, ht, hp, hsd, he⟩, hz0⟩
        choose mid hmid using fun e => fin3 (⟨(H (tip (u e)) % 3).toNat, by omega⟩ : Fin 3)
          ⟨(H (tip (v e)) % 3).toNat, by omega⟩
        refine ⟨h, H, fun a => ⟨(H a % 3).toNat, by omega⟩, mid, ?_, ?_, hs, ht, hp, hsd,
          fun e => ⟨(hmid e).1, (hmid e).2, he e⟩⟩
        · have := hp 0
          rw [hbit, hz0] at this
          simpa using this
        · intro a
          simp only
          omega
    have hmm : ∀ x y, Q x → Q y → Q (x ⊔ y) ∧ Q (x ⊓ y) := by
      rintro x y ⟨h, H, hs, ht, hp, hsd, he⟩ ⟨h', H', hs', ht', hp', hsd', he'⟩
      have hpp : ∀ i, h i % 2 = h' i % 2 := by
        intro i
        rcases hreach i with ⟨a, ha⟩ | ⟨b, hb⟩
        · exact reach hc tip u v A hs hs' ht ht' he he' _ i ha (by rw [hp, hp']; omega)
        · exact reach hc tip u v A hs hs' ht ht' he he' _ i hb (by rw [hsd, hsd'])
      have hPP : ∀ a, H a % 2 = H' a % 2 := by
        intro a
        obtain ⟨w⟩ := hc.preconnected (tip 0) a
        have := parw hs hs' w
        have := ht 0
        have := ht' 0
        omega
      obtain ⟨⟨m1, m2, m3⟩, n1, n2, n3⟩ := clos tip u v A hs hs' ht ht' he he' hconv hPP hpp
      refine ⟨⟨fun i => max (h i) (h' i), fun a => max (H a) (H' a), m1, m2, ?_, ?_, m3⟩,
        ⟨fun i => min (h i) (h' i), fun a => min (H a) (H' a), n1, n2, ?_, ?_, n3⟩⟩
      · intro a
        simp only [Pi.sup_apply]
        rw [hp, hp']
        omega
      · intro b
        have := hsd b
        have := hsd' b
        have := hpp (seed b)
        simp only
        omega
      · intro a
        simp only [Pi.inf_apply]
        rw [hp, hp']
        omega
      · intro b
        have := hsd b
        have := hsd' b
        have := hpp (seed b)
        simp only
        omega
    have htr : ∀ x c, Q x → Q (fun j => x j + c) := by
      rintro x c ⟨h, H, hs, ht, hp, hsd, he⟩
      refine ⟨fun i => h i + 2*c, fun a => H a + 12*c, ?_, ?_, ?_, ?_, ?_⟩
      · intro a c' hac
        have e1 : H a + 12*c - (H c' + 12*c) = H a - H c' := by ring
        simp only
        rw [e1]
        exact hs a c' hac
      · intro i
        simp only
        rw [ht]
        ring
      · intro a
        simp only
        rw [hp]
        ring
      · intro b
        have := hsd b
        simp only
        omega
      · intro e
        have e1 : h (v e) + 2*c - (h (u e) + 2*c) = h (v e) - h (u e) := by ring
        simp only
        rw [e1]
        exact he e
    have hbd : ∀ i j x, Q x → x j - x i ≤ G.dist (tip (port i)) (tip (port j)) := by
      rintro i j x ⟨h, H, hs, ht, hp, -, -⟩
      have := distb hc hs tip h ht (port i) (port j)
      rw [hp, hp] at this
      split_ifs at this <;> omega
    by_cases hl : ∃ z, trace g z
    · have hQne : ∃ x, Q x := ⟨_, ((hTQ _).1 hl.choose_spec).1⟩
      have hatt : ∀ i j, ∃ d : ℤ, (∃ x, Q x ∧ x j - x i = d) ∧ ∀ x, Q x → x j - x i ≤ d := by
        intro i j
        obtain ⟨d, ⟨x, hx, hxd⟩, hd⟩ := Int.exists_greatest_of_bdd
          (P := fun d => ∃ x, Q x ∧ x j - x i = d)
          ⟨_, fun d ⟨x, hx, hxd⟩ => hxd ▸ hbd i j x hx⟩
          (let ⟨x, hx⟩ := hQne; ⟨_, x, hx, rfl⟩)
        exact ⟨d, ⟨x, hx, hxd⟩, fun y hy => hd _ ⟨y, hy, rfl⟩⟩
      choose D hDa hDb using hatt
      have hext := extend Q (fun x y hx hy => (hmm x y hx hy).1) (fun x y hx hy => (hmm x y hx hy).2)
        htr D hDa
      have tri : ∀ i j a, D i a ≤ D i j + D j a := by
        intro i j a
        obtain ⟨x, hx, hxe⟩ := hDa i a
        have := hDb i j x hx
        have := hDb j a x hx
        omega
      have char : ∀ z, trace g z ↔ true = true ∧ z 0 = 0 ∧ ∀ i j, z j - z i ≤ D i j := by
        intro z
        rw [hTQ]
        constructor
        · rintro ⟨hq, h0⟩
          exact ⟨rfl, h0, fun i j => hDb i j z hq⟩
        · rintro ⟨-, h0, hz⟩
          exact ⟨hext z hz, h0⟩
      refine ⟨true, D, by simpa using hl, char, fun _ => ⟨?_, tri, ?_⟩⟩
      · intro i
        obtain ⟨x, hx, hxe⟩ := hDa i i
        omega
      · intro i
        rw [char]
        refine ⟨rfl, by simp, fun l j => ?_⟩
        have := tri i l j
        show D i j - D i 0 - (D i l - D i 0) ≤ D l j
        omega
    · refine ⟨false, fun _ _ => 0, by simpa using hl, fun z => ?_, by simp⟩
      simp only [Bool.false_eq_true, false_and, iff_false]
      exact fun hz => hl ⟨z, hz⟩
  choose live D hD using key
  exact ⟨live, D, hD⟩

abbrev GB (r : ℕ) := (Fin r → Bool) × Bool

abbrev Node (r : ℕ) := Option (((Fin r → Bool) × Fin (r+1)) ⊕ (((Fin r → Bool) × Fin r) ⊕ Fin r))

abbrev Edge (r : ℕ) := ((Fin r → Bool) × Fin (r+1)) ⊕ ((Fin r → Bool) × Fin r × Fin 3)

def tipf (p : ℕ) (i : Fin (p+1)) : Fin (18*p+1) := ⟨18*i.val, by omega⟩

def yv {r : ℕ} (g0 : Fin r → Bool) (b0 : Bool) (g : Fin r → Bool) (j : Fin (r+1)) : ℤ :=
  if g = g0 then (if b0 then 0 else 2) else
    if ∃ i : Fin r, i.val < j.val ∧ g0 i ≠ g i then 2 else 0

def hN {r : ℕ} (g0 : Fin r → Bool) (b0 : Bool) : Node r → ℤ
  | none => 0
  | some (Sum.inl (g, j)) => yv g0 b0 g j
  | some (Sum.inr (Sum.inl (g, i))) => yv g0 b0 g i.castSucc + (if g0 i then 1 else 0)
  | some (Sum.inr (Sum.inr i)) => if g0 i then 1 else 0

def eu {r : ℕ} : Edge r → Node r
  | Sum.inl _ => none
  | Sum.inr (g, i, c) => if c = 0 then some (Sum.inl (g, i.castSucc)) else
      if c = 1 then some (Sum.inr (Sum.inr i)) else some (Sum.inr (Sum.inl (g, i)))

def ev {r : ℕ} : Edge r → Node r
  | Sum.inl (g, j) => some (Sum.inl (g, j))
  | Sum.inr (g, i, c) => if c = 2 then some (Sum.inl (g, i.succ)) else some (Sum.inr (Sum.inl (g, i)))

def eA {r : ℕ} : Edge r → Finset ℤ
  | Sum.inl _ => {0, 2}
  | Sum.inr (g, i, c) => if c = 0 then {0, 1} else if c = 1 then {0, 2} else
      if g i then {-1, 0, 2} else {-1, 0, 1}

def tport {r : ℕ} : Option (GB r) → Node r
  | none => none
  | some (g, b) => some (Sum.inl (g, if b then Fin.last r else 0))

def xv {r : ℕ} : Option (GB r) → ℤ
  | none => 0
  | some (_, b) => if b then 1 else 0

theorem yv_mem {r : ℕ} (g0 : Fin r → Bool) (b0 : Bool) (g : Fin r → Bool) (j : Fin (r+1)) :
    yv g0 b0 g j = 0 ∨ yv g0 b0 g j = 2 := by
  unfold yv; split_ifs <;> simp

theorem hN_bd {r : ℕ} (g0 : Fin r → Bool) (b0 : Bool) (w : Node r) :
    0 ≤ hN g0 b0 w ∧ hN g0 b0 w ≤ 3 := by
  rcases w with _ | (⟨g, j⟩ | (⟨g, i⟩ | i))
  · simp [hN]
  · simp only [hN]; rcases yv_mem g0 b0 g j with h | h <;> rw [h] <;> omega
  · simp only [hN]; rcases yv_mem g0 b0 g i.castSucc with h | h <;> rw [h] <;> split_ifs <;> omega
  · simp only [hN]; split_ifs <;> omega

theorem yv_step {r : ℕ} (g0 : Fin r → Bool) (b0 : Bool) (g : Fin r → Bool) (i : Fin r) :
    yv g0 b0 g i.succ - (yv g0 b0 g i.castSucc + (if g0 i then 1 else 0)) ∈
      (if g i then {-1, 0, 2} else {-1, 0, 1} : Finset ℤ) := by
  unfold yv
  by_cases hg : g = g0
  · subst hg; cases b0 <;> cases h : g i <;> simp
  · rw [if_neg hg, if_neg hg]
    have key : (∃ i' : Fin r, i'.val < i.succ.val ∧ g0 i' ≠ g i') ↔
        (∃ i' : Fin r, i'.val < i.castSucc.val ∧ g0 i' ≠ g i') ∨ g0 i ≠ g i := by
      simp only [Fin.val_succ, Fin.coe_castSucc]
      constructor
      · rintro ⟨i', h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
        · exact Or.inl ⟨i', h, h2⟩
        · right; rwa [← Fin.ext h]
      · rintro (⟨i', h1, h2⟩ | h)
        · exact ⟨i', by omega, h2⟩
        · exact ⟨i, by omega, h⟩
    by_cases h1 : ∃ i' : Fin r, i'.val < i.castSucc.val ∧ g0 i' ≠ g i'
    · rw [if_pos (key.2 (Or.inl h1)), if_pos h1]
      cases g0 i <;> cases g i <;> simp
    · by_cases hm : g0 i = g i
      · have h2 : ¬ ∃ i' : Fin r, i'.val < i.succ.val ∧ g0 i' ≠ g i' :=
          fun h => (key.1 h).elim h1 (fun h' => h' hm)
        rw [if_neg h2, if_neg h1, hm]
        cases g i <;> simp
      · rw [if_pos (key.2 (Or.inr hm)), if_neg h1]
        cases h3 : g0 i <;> cases h4 : g i <;> simp_all

theorem yv_port {r : ℕ} (g0 : Fin r → Bool) (b0 : Bool) (g : Fin r → Bool) (b : Bool)
    (hne : (g, b) ≠ (g0, b0)) :
    yv g0 b0 g (if b then Fin.last r else 0) = 2 * (if b then 1 else 0) := by
  unfold yv
  by_cases hg : g = g0
  · subst hg
    have : b ≠ b0 := fun h => hne (by rw [h])
    cases b <;> cases b0 <;> simp_all
  · rw [if_neg hg]
    cases b
    · simp
    · have : ∃ i, g0 i ≠ g i := by
        by_contra h; push_neg at h; exact hg (funext fun i => (h i).symm)
      obtain ⟨i, hi⟩ := this
      simp only [if_true]
      rw [if_pos ⟨i, by simp, hi⟩]
      simp

theorem tport_x {r : ℕ} (g0 : Fin r → Bool) (b0 : Bool) (w : Option (GB r))
    (hw : w ≠ some (g0, b0)) : hN g0 b0 (tport w) = 2 * xv w := by
  rcases w with _ | ⟨g, b⟩
  · simp [hN, tport, xv]
  · simp only [tport, hN, xv]
    exact yv_port g0 b0 g b (fun h => hw (by rw [h]))

theorem tport_even {r : ℕ} (g0 : Fin r → Bool) (b0 : Bool) (w : Option (GB r)) :
    hN g0 b0 (tport w) = 0 ∨ hN g0 b0 (tport w) = 2 := by
  rcases w with _ | ⟨g, b⟩
  · simp [hN, tport]
  · simp only [tport, hN]; exact yv_mem _ _ _ _

theorem edge_ok {r : ℕ} (g0 : Fin r → Bool) (b0 : Bool) (e0 : Edge r) :
    hN g0 b0 (ev e0) - hN g0 b0 (eu e0) ∈ eA e0 := by
  rcases e0 with ⟨g, j⟩ | ⟨g, i, c⟩
  · simp only [ev, eu, eA, hN]; rcases yv_mem g0 b0 g j with h | h <;> simp [h]
  · fin_cases c
    · simp [ev, eu, eA, hN]; try (cases g0 i <;> simp)
    · simp [ev, eu, eA, hN]; rcases yv_mem g0 b0 g i.castSucc with h | h <;> simp [h]
    · simp only [ev, eu, eA, hN]; simpa using yv_step g0 b0 g i

theorem conv_eA {r : ℕ} (e0 : Edge r) (x y z : ℤ) (hx : x ∈ eA e0) (hz : z ∈ eA e0)
    (h1 : x % 2 = y % 2) (h2 : y % 2 = z % 2) (h3 : x ≤ y) (h4 : y ≤ z) : y ∈ eA e0 := by
  rcases e0 with ⟨g, j⟩ | ⟨g, i, c⟩ <;> simp only [eA] at hx hz ⊢ <;> (try split_ifs at hx hz ⊢) <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hz ⊢ <;> omega

theorem pathH (p : ℕ) (h : Fin (p+1) → ℤ) (hb : ∀ i, 0 ≤ h i ∧ h i ≤ 3) :
    ∃ H : Fin (18*p+1) → ℤ, (∀ a c, (SimpleGraph.pathGraph (18*p+1)).Adj a c → |H a - H c| = 1) ∧
      ∀ i, H (tipf p i) = 6 * h i := by
  let tm : Fin (18*p+1) → Fin (p+1) → ℤ := fun a i => 6 * h i - |(a.val : ℤ) - 18 * i.val|
  have hne : (Finset.univ : Finset (Fin (p+1))).Nonempty := Finset.univ_nonempty
  refine ⟨fun a => Finset.univ.sup' hne (tm a), ?_, ?_⟩
  · intro a c hac
    rw [SimpleGraph.pathGraph_adj] at hac
    have hle : ∀ x y : Fin (18*p+1), |(x.val:ℤ) - y.val| = 1 →
        Finset.univ.sup' hne (tm x) ≤ Finset.univ.sup' hne (tm y) + 1 := by
      intro x y hxy
      apply Finset.sup'_le
      intro i _
      have h1 := Finset.le_sup' (tm y) (Finset.mem_univ i)
      have h2 := abs_sub_abs_le_abs_sub ((y.val:ℤ) - 18*i.val) ((x.val:ℤ) - 18*i.val)
      have : (y.val:ℤ) - 18*i.val - ((x.val:ℤ) - 18*i.val) = -((x.val:ℤ) - y.val) := by ring
      rw [this, abs_neg, hxy] at h2
      simp only [tm] at h1 ⊢
      linarith
    have hpar : ∀ x : Fin (18*p+1), (Finset.univ.sup' hne (tm x) + x.val) % 2 = 0 := by
      intro x
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (tm x)
      rw [hi]; simp only [tm]
      rcases abs_cases ((x.val:ℤ) - 18*i.val) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega
    have hd : |(a.val:ℤ) - c.val| = 1 := by
      rw [abs_eq (by norm_num)]; omega
    have h1 := hle a c hd
    have h2 := hle c a (by rw [abs_sub_comm]; exact hd)
    have h3 := hpar a
    have h4 := hpar c
    show |Finset.univ.sup' hne (tm a) - Finset.univ.sup' hne (tm c)| = 1
    rw [abs_eq (by norm_num)]
    omega
  · intro i
    apply le_antisymm
    · apply Finset.sup'_le
      intro j _
      simp only [tm, tipf]
      have := hb i
      have := hb j
      by_cases hij : i = j
      · subst hij; simp
      · have : i.val ≠ j.val := Fin.val_ne_of_ne hij
        push_cast
        rcases abs_cases ((18 * (i.val:ℤ)) - 18*j.val) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega
    · have := Finset.le_sup' (tm (tipf p i)) (Finset.mem_univ i)
      show 6 * h i ≤ Finset.univ.sup' hne (tm (tipf p i))
      refine le_trans (le_of_eq ?_) this
      simp [tm, tipf]

theorem lower (r B : Nat) (hlt : B < 2*2^r) (hP : ∀ n p q k : Nat, let P := Fin (p+1)
  let T := Fin (k+1)
  ∀ (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (tip : P → Fin n)
      (u v : Fin q → P) (A : Fin q → Finset Int) (port : T → P) (bit : T → Bool)
      (seed : Fin r → P),
    G.Connected → (∀ a c, G.Adj a c → side a ≠ side c) →
    (∀ i, side (tip i) = false) → bit 0 = false →
    (∀ e x y z, x ∈ A e → z ∈ A e → x % 2 = y % 2 → y % 2 = z % 2 →
      x ≤ y → y ≤ z → y ∈ A e) →
    let link := fun i j : P =>
      G.dist (tip i) (tip j) < 6 ∨ ∃ e, ((u e = i ∧ v e = j) ∨ (u e = j ∧ v e = i)) ∧
        ∀ x ∈ A e, ∀ y ∈ A e, x % 2 = y % 2
    (∀ i, (∃ a, Relation.ReflTransGen link (port a) i) ∨
          (∃ b, Relation.ReflTransGen link (seed b) i)) →
    let trace := fun (g : Fin r → Bool) (z : T → Int) =>
      ∃ (h : P → Int) (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
        h (port 0) = 0 ∧ (∀ a, H a % 3 = ((f a).val : Int)) ∧
        (∀ a c, G.Adj a c → |H a - H c| = 1) ∧ (∀ i, H (tip i) = 6*h i) ∧
        (∀ a, h (port a) = 2*z a+(if bit a then 1 else 0)) ∧
        (∀ b, h (seed b) % 2 = (if g b then 1 else 0)) ∧
        ∀ e, mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧ h (v e)-h (u e) ∈ A e
    let canFill := fun (S : Finset T) (x : T → Int) =>
      ∃ (g : Fin r → Bool) (z : T → Int), trace g z ∧ ∀ i ∈ S, z i = x i
    ∀ (S : Finset T) (x : T → Int), 0 ∉ S → x 0 = 0 → ¬ canFill S x →
      ∃ U : Finset T, U ⊆ S ∧ U.card ≤ B ∧ ¬ canFill U x) : False := by
  have hcard : 0 < Fintype.card (Node r) := Fintype.card_pos
  obtain ⟨p, hp⟩ : ∃ p, Fintype.card (Node r) = p + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hcard).symm⟩
  obtain ⟨eP⟩ : Nonempty (Node r ≃ Fin (p+1)) := ⟨Fintype.equivFinOfCardEq hp⟩
  obtain ⟨eQ⟩ : Nonempty (Edge r ≃ Fin (Fintype.card (Edge r))) := ⟨Fintype.equivFin _⟩
  obtain ⟨k, hk, ⟨eK⟩⟩ : ∃ k, k = 2*2^r ∧ Nonempty (Fin k ≃ GB r) :=
    ⟨Fintype.card (GB r), by simp [mul_comm], ⟨(Fintype.equivFin _).symm⟩⟩
  obtain ⟨eT, heT⟩ : ∃ e : Fin (k+1) ≃ Option (GB r), e 0 = none :=
    ⟨(finSuccEquiv k).trans (Equiv.optionCongr eK), by simp⟩
  refine absurd (hP (18*p+1) p (Fintype.card (Edge r)) k
    (SimpleGraph.pathGraph (18*p+1)) (fun a => decide (a.val % 2 = 1)) (tipf p)
    (fun e => eP (eu (eQ.symm e))) (fun e => eP (ev (eQ.symm e))) (fun e => eA (eQ.symm e))
    (fun t => eP (tport (eT t))) (fun _ => false) (fun b => eP (some (Sum.inr (Sum.inr b))))
    (SimpleGraph.pathGraph_connected _) ?side ?tip rfl ?conv ?reach (Finset.univ.erase 0)
    (fun t => xv (eT t)) (by simp) (by simp [heT, xv]) ?nf) ?main
  case side =>
    intro a c hac
    rw [SimpleGraph.pathGraph_adj] at hac
    by_cases h : a.val % 2 = 1 <;> simp [h] <;> omega
  case tip =>
    intro i; show decide ((tipf p i).val % 2 = 1) = false; rw [decide_eq_false_iff_not]; simp only [tipf]; omega
  case conv =>
    intro e x y z hx hz h1 h2 h3 h4
    exact conv_eA _ x y z hx hz h1 h2 h3 h4
  case reach =>
    intro i
    obtain ⟨w, rfl⟩ := eP.surjective i
    rcases w with _ | (⟨g, j⟩ | (⟨g, i⟩ | i))
    · refine Or.inl ⟨0, ?_⟩
      simp only [heT, tport]
      exact Relation.ReflTransGen.refl
    · refine Or.inl ⟨0, Relation.ReflTransGen.single (Or.inr ⟨eQ (Sum.inl (g, j)), Or.inl ⟨?_, ?_⟩, ?_⟩)⟩
      · simp [heT, tport, eu]
      · simp [ev]
      · simp only [Equiv.symm_apply_apply, eA, Finset.mem_insert, Finset.mem_singleton]
        rintro x (rfl | rfl) y (rfl | rfl) <;> norm_num
    · refine Or.inr ⟨i, Relation.ReflTransGen.single (Or.inr ⟨eQ (Sum.inr (g, i, 1)), Or.inl ⟨?_, ?_⟩, ?_⟩)⟩
      · simp [eu]
      · simp [ev]
      · simp only [Equiv.symm_apply_apply, eA, Finset.mem_insert, Finset.mem_singleton]
        simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
        rintro x (rfl | rfl) y (rfl | rfl) <;> norm_num
    · exact Or.inr ⟨i, Relation.ReflTransGen.refl⟩
  case nf =>
    rintro ⟨g, z, ⟨h, H, f, mid, h0, -, -, -, hp, hs, he⟩, hzx⟩
    have hpo : h (eP none) = 0 := by simpa [heT, tport] using h0
    have hy : ∀ b : Bool, h (eP (some (Sum.inl (g, if b then Fin.last r else 0)))) =
        2 * (if b then 1 else 0) := by
      intro b
      have h1 := hp (eT.symm (some (g, b)))
      have h2 := hzx (eT.symm (some (g, b))) (by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro h; have := congrArg eT h; simp [heT] at this)
      simp only [Equiv.apply_symm_apply, tport, xv] at h1 h2
      rw [h1, h2]; simp
    have he' : ∀ e0, h (eP (ev e0)) - h (eP (eu e0)) ∈ eA e0 := fun e0 => by
      simpa using (he (eQ e0)).2.2
    have claim : ∀ m (hm : m < r+1), h (eP (some (Sum.inl (g, ⟨m, hm⟩)))) = 0 := by
      intro m
      induction m with
      | zero => intro hm; simpa using hy false
      | succ m ih =>
        intro hm
        have ih' := ih (by omega)
        have e1 := he' (Sum.inl (g, ⟨m+1, hm⟩))
        have e2 := he' (Sum.inr (g, ⟨m, by omega⟩, 0))
        have e3 := he' (Sum.inr (g, ⟨m, by omega⟩, 1))
        have e4 := he' (Sum.inr (g, ⟨m, by omega⟩, 2))
        have s := hs ⟨m, by omega⟩
        simp only [eu, ev, eA, Fin.castSucc_mk, Fin.succ_mk, Fin.isValue, ↓reduceIte,
          one_ne_zero, zero_ne_one, Finset.mem_insert, Finset.mem_singleton] at e1 e2 e3 e4 s
        simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at e2 e3 e4
        rw [hpo] at e1
        rw [ih'] at e2
        cases hg : g ⟨m, by omega⟩ <;> simp only [hg, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at e4 s <;> omega
    have h1 := claim r (by omega)
    have h2 := hy true
    simp only [if_true] at h2
    rw [show (Fin.last r) = ⟨r, by omega⟩ from rfl] at h2
    omega
  case main =>
    rintro ⟨U, hUS, hUc, hUn⟩
    have hS : ∃ t ∈ (Finset.univ.erase (0 : Fin (k+1))), t ∉ U := by
      by_contra hc
      push_neg at hc
      have := Finset.card_le_card (show Finset.univ.erase (0 : Fin (k+1)) ⊆ U from hc)
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨t, htS, htU⟩ := hS
    have ht0 : t ≠ 0 := (Finset.mem_erase.1 htS).1
    obtain ⟨⟨g0, b0⟩, hgt⟩ : ∃ w, eT t = some w :=
      Option.ne_none_iff_exists'.1 (fun h => ht0 (eT.injective (h.trans heT.symm)))
    apply hUn
    obtain ⟨H, hH1, hH2⟩ := pathH p (fun i => hN g0 b0 (eP.symm i)) (fun i => hN_bd g0 b0 _)
    have hf : ∀ j, (⟨(H (tipf p j) % 3).toNat, by omega⟩ : Fin 3) ≠ 1 := by
      intro j hj
      have := congrArg Fin.val hj
      have h6 := hH2 j
      simp only [Fin.val_one] at this
      omega
    refine ⟨g0, fun t' => hN g0 b0 (tport (eT t')) / 2,
      ⟨fun i => hN g0 b0 (eP.symm i), H, fun a => ⟨(H a % 3).toNat, by omega⟩, fun _ => 1,
        ?_, ?_, hH1, hH2, ?_, ?_, ?_⟩, ?_⟩
    · simp [heT, tport, hN]
    · intro a
      simp only
      omega
    · intro a
      have := tport_even g0 b0 (eT a)
      simp only [Equiv.symm_apply_apply, Bool.false_eq_true, ↓reduceIte]
      omega
    · intro b
      simp only [Equiv.symm_apply_apply, hN]
      cases g0 b <;> simp
    · intro e
      refine ⟨(hf _).symm, (hf _).symm, ?_⟩
      simp only [Equiv.symm_apply_apply]
      exact edge_ok g0 b0 (eQ.symm e)
    · intro t' ht'
      have hne : eT t' ≠ some (g0, b0) := by
        intro h
        apply htU
        have : t' = t := eT.injective (h.trans hgt.symm)
        rw [← this]
        exact ht'
      simp only
      rw [tport_x g0 b0 _ hne]
      omega

end PEqualNP.Outside.L_lib_2766

theorem PEqualNP.Outside.L_lib_2766 : (∀ r B : Nat,
  (∀ n p q k : Nat, let P := Fin (p+1)
  let T := Fin (k+1)
  ∀ (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (tip : P → Fin n)
      (u v : Fin q → P) (A : Fin q → Finset Int) (port : T → P) (bit : T → Bool)
      (seed : Fin r → P),
    G.Connected → (∀ a c, G.Adj a c → side a ≠ side c) →
    (∀ i, side (tip i) = false) → bit 0 = false →
    (∀ e x y z, x ∈ A e → z ∈ A e → x % 2 = y % 2 → y % 2 = z % 2 →
      x ≤ y → y ≤ z → y ∈ A e) →
    let link := fun i j : P =>
      G.dist (tip i) (tip j) < 6 ∨ ∃ e, ((u e = i ∧ v e = j) ∨ (u e = j ∧ v e = i)) ∧
        ∀ x ∈ A e, ∀ y ∈ A e, x % 2 = y % 2
    (∀ i, (∃ a, Relation.ReflTransGen link (port a) i) ∨
          (∃ b, Relation.ReflTransGen link (seed b) i)) →
    let trace := fun (g : Fin r → Bool) (z : T → Int) =>
      ∃ (h : P → Int) (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
        h (port 0) = 0 ∧ (∀ a, H a % 3 = ((f a).val : Int)) ∧
        (∀ a c, G.Adj a c → |H a - H c| = 1) ∧ (∀ i, H (tip i) = 6*h i) ∧
        (∀ a, h (port a) = 2*z a+(if bit a then 1 else 0)) ∧
        (∀ b, h (seed b) % 2 = (if g b then 1 else 0)) ∧
        ∀ e, mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧ h (v e)-h (u e) ∈ A e
    let canFill := fun (S : Finset T) (x : T → Int) =>
      ∃ (g : Fin r → Bool) (z : T → Int), trace g z ∧ ∀ i ∈ S, z i = x i
    ∀ (S : Finset T) (x : T → Int), 0 ∉ S → x 0 = 0 → ¬ canFill S x →
      ∃ U : Finset T, U ⊆ S ∧ U.card ≤ B ∧ ¬ canFill U x) ↔ 2*2^r ≤ B) := by
  intro r B
  constructor
  · intro hP
    by_contra hlt
    push_neg at hlt
    exact PEqualNP.Outside.L_lib_2766.lower r B hlt hP
  · intro hB n p q k P T G side tip u v A port bit seed hc hside htip hbit hconv link hreach trace canFill S x h0S hx0 hnf
    obtain ⟨live, D, hD⟩ := PEqualNP.Outside.L_lib_2766.m54 n p q k r G side tip u v A port bit seed hc hside htip hbit hconv hreach
    have hV : ∀ g, ∃ V : Finset T, V ⊆ S ∧ V.card ≤ 2 ∧ ¬ ∃ z, trace g z ∧ ∀ i ∈ V, z i = x i := by
      intro g
      by_cases hl : live g = true
      · obtain ⟨hD0, hDt, -⟩ := (hD g).2.2 hl
        have hex : ∃ i ∈ insert 0 S, ∃ j ∈ insert 0 S, D g i j < x j - x i := by
          by_contra hno
          push_neg at hno
          apply hnf
          have hne : (insert 0 S).Nonempty := Finset.insert_nonempty _ _
          let z : T → ℤ := fun j => (insert 0 S).inf' hne (fun w => x w + D g w j)
          have hzw : ∀ w ∈ insert 0 S, z w = x w := by
            intro w hw
            apply le_antisymm
            · have := Finset.inf'_le (fun w' => x w' + D g w' w) hw
              rw [hD0] at this
              simpa using this
            · exact Finset.le_inf' _ _ (fun w' hw' => by have := hno w' hw' w hw; linarith)
          have hzt : ∀ i j, z j - z i ≤ D g i j := by
            intro i j
            obtain ⟨w, hw, hwe⟩ := Finset.exists_mem_eq_inf' hne (fun w => x w + D g w i)
            have h1 : z j ≤ x w + D g w j := Finset.inf'_le (fun w' => x w' + D g w' j) hw
            have h2 := hDt w i j
            have h3 : z i = x w + D g w i := hwe
            linarith
          refine ⟨g, z, ((hD g).2.1 z).2 ⟨hl, ?_, hzt⟩, fun i hi => hzw i (Finset.mem_insert_of_mem hi)⟩
          rw [hzw 0 (Finset.mem_insert_self _ _), hx0]
        obtain ⟨i, hi, j, hj, hij⟩ := hex
        refine ⟨({i, j} : Finset T).erase 0, ?_, ?_, ?_⟩
        · intro t ht
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with ⟨ht0, rfl | rfl⟩
          · exact (Finset.mem_insert.1 hi).resolve_left ht0
          · exact (Finset.mem_insert.1 hj).resolve_left ht0
        · calc _ ≤ ({i, j} : Finset T).card := Finset.card_erase_le
            _ ≤ 2 := Finset.card_le_two
        · rintro ⟨z, hz, hzx⟩
          have hzt := ((hD g).2.1 z).1 hz
          have ei : z i = x i := by
            by_cases hi0 : i = 0
            · rw [hi0, hzt.2.1, hx0]
            · exact hzx i (by simp [hi0])
          have ej : z j = x j := by
            by_cases hj0 : j = 0
            · rw [hj0, hzt.2.1, hx0]
            · exact hzx j (by simp [hj0])
          have := hzt.2.2 i j
          linarith
      · refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
        rintro ⟨z, hz, -⟩
        exact hl (((hD g).1).2 ⟨z, hz⟩)
    choose V hVS hVc hVn using hV
    refine ⟨Finset.univ.biUnion V, ?_, ?_, ?_⟩
    · exact Finset.biUnion_subset.2 (fun g _ => hVS g)
    · calc _ ≤ ∑ g, (V g).card := Finset.card_biUnion_le
        _ ≤ ∑ _g : Fin r → Bool, 2 := Finset.sum_le_sum (fun g _ => hVc g)
        _ = 2*2^r := by simp [Finset.sum_const, Finset.card_univ, mul_comm]
        _ ≤ B := hB
    · rintro ⟨g, z, hz, hzx⟩
      exact hVn g ⟨z, hz, fun i hi => hzx i (Finset.mem_biUnion.2 ⟨g, Finset.mem_univ _, hi⟩)⟩
