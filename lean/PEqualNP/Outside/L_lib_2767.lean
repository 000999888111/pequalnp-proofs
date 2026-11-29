import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_lib_2767


private def comb (b : Bool) (x y : Int) : Int := if b then max x y else min x y

private lemma comb_one (b : Bool) (x y : Int) : comb b x y = x ∨ comb b x y = y := by
  by_cases h : x ≤ y <;> cases b <;> simp [comb, max_def, min_def, h]

private lemma comb_aff (b : Bool) (a c x y : Int) (ha : 0 ≤ a) :
    comb b (a*x+c) (a*y+c) = a*comb b x y+c := by
  by_cases h : x ≤ y
  · have h' : a*x+c ≤ a*y+c := by have t := Int.mul_le_mul_of_nonneg_left h ha; omega
    cases b <;> simp [comb, min_eq_left h, max_eq_right h, min_eq_left h', max_eq_right h']
  · have hy : y ≤ x := by omega
    have hy' : a*y+c ≤ a*x+c := by have t := Int.mul_le_mul_of_nonneg_left hy ha; omega
    cases b <;> simp [comb, min_eq_right hy, max_eq_left hy, min_eq_right hy', max_eq_left hy']

private lemma comb_mod (b : Bool) (x y : Int) (h : x%2 = y%2) : (comb b x y)%2 = x%2 := by
  rcases comb_one b x y with hh|hh <;> rw [hh] <;> omega

private lemma comb_mono (b : Bool) {x y X Y : Int} (h : x ≤ X) (hh : y ≤ Y) : comb b x y ≤ comb b X Y := by
  cases b
  · exact min_le_min h hh
  · exact max_le_max h hh

private lemma comb_bounds (b : Bool) (x y X Y : Int) :
    min (X-x) (Y-y) ≤ comb b X Y - comb b x y ∧ comb b X Y - comb b x y ≤ max (X-x) (Y-y) := by
  let lo := min (X-x) (Y-y)
  let hi := max (X-x) (Y-y)
  have ll : lo ≤ X-x := min_le_left _ _
  have lr : lo ≤ Y-y := min_le_right _ _
  have ul : X-x ≤ hi := le_max_left _ _
  have ur : Y-y ≤ hi := le_max_right _ _
  have q := comb_mono b (show 1*x+lo ≤ X by omega) (show 1*y+lo ≤ Y by omega)
  have t := comb_mono b (show X ≤ 1*x+hi by omega) (show Y ≤ 1*y+hi by omega)
  rw [comb_aff b 1 lo x y (by decide), one_mul] at q
  rw [comb_aff b 1 hi x y (by decide), one_mul] at t
  change lo ≤ _ ∧ _ ≤ hi
  omega

private lemma walk_bound {I : Type} {G : SimpleGraph I} (H : I → Int) (edge : ∀ a b, G.Adj a b → |H a - H b| = 1)
    {a b : I} (p : G.Walk a b) : |H a - H b| ≤ (p.length : Int) := by
  induction p with
  | nil => simp
  | @cons a b c h w ih =>
    have he := edge a b h
    have ht := abs_add_le (H a-H b) (H b-H c)
    have hh : H a-H b + (H b-H c) = H a-H c := by omega
    rw [hh,he] at ht
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

private lemma node_par {I : Type} {G : SimpleGraph I} (conn : G.Connected) (s : I) (H J : I → Int)
    (he : ∀ a b, G.Adj a b → |H a-H b| = 1) (je : ∀ a b, G.Adj a b → |J a-J b| = 1)
    (base : H s = J s) (v : I) : H v % 2 = J v % 2 := by
  obtain ⟨p⟩ := conn s v
  have aux {a b : I} (w : G.Walk a b) : H a%2 = J a%2 → H b%2 = J b%2 := by
    induction w with
    | nil => exact id
    | @cons a b c h w ih =>
      intro h0
      apply ih
      have h1 := he _ _ h
      have h2 := je _ _ h
      rw [abs_eq (by decide : (0:Int) ≤ 1)] at h1 h2
      rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> omega
  exact aux p (by rw [base])




private def med (a b c : Int) := max (min a b) (min (max a b) c)

private lemma med_left (a x : Int) : med a a x = a := by simp [med]
private lemma med_mid (a x : Int) : med a x a = a := by simp [med, min_comm, max_comm]
private lemma med_right (a x : Int) : med x a a = a := by simp [med, min_comm, max_comm]

private lemma pairs_fill {I : Type} [DecidableEq I] (F : (I → Int) → Prop)
    (hm : ∀ a b c, F a → F b → F c → F (fun i => med (a i) (b i) (c i))) (x : I → Int) (S : Finset I)
    (localF : ∀ U ⊆ S, U.card ≤ 2 → ∃ z, F z ∧ ∀ i ∈ U, z i = x i) :
    ∃ z, F z ∧ ∀ i ∈ S, z i = x i := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.card ≤ 2
    · exact localF S Finset.Subset.rfl h
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp (Nat.lt_of_not_ge h)
    have pick (i : I) (hi : i ∈ S) := ih (S.erase i) (Finset.erase_ssubset hi)
      (fun U hu => localF U (hu.trans (Finset.erase_subset i S)))
    obtain ⟨A,FA,Ae⟩ := pick a ha
    obtain ⟨B,FB,Be⟩ := pick b hb
    obtain ⟨C,FC,Ce⟩ := pick c hc
    refine ⟨_,hm A B C FA FB FC,?_⟩
    intro i hi
    by_cases ia : i = a
    · subst i
      rw [Be _ (Finset.mem_erase.mpr ⟨hab,hi⟩),Ce _ (Finset.mem_erase.mpr ⟨hac,hi⟩)]
      exact med_right _ _
    by_cases ib : i = b
    · subst i
      rw [Ae _ (Finset.mem_erase.mpr ⟨ia,hi⟩),Ce _ (Finset.mem_erase.mpr ⟨hbc,hi⟩)]
      exact med_mid _ _
    rw [Ae _ (Finset.mem_erase.mpr ⟨ia,hi⟩),Be _ (Finset.mem_erase.mpr ⟨ib,hi⟩)]
    exact med_left _ _

private lemma branches {I : Type} [DecidableEq I] (r : Nat) (F : (Fin r → Bool) → (I → Int) → Prop)
    (hm : ∀ g a b c, F g a → F g b → F g c → F g (fun i => med (a i) (b i) (c i)))
    (x : I → Int) (S : Finset I) :
    (∃ g z, F g z ∧ ∀ i ∈ S, z i = x i) ↔
    ∀ U ⊆ S, U.card ≤ 2*2^r → ∃ g z, F g z ∧ ∀ i ∈ U, z i = x i := by
  classical
  constructor
  · rintro ⟨g,z,h,m⟩ U hs _
    exact ⟨g,z,h,fun i hi => m i (hs hi)⟩
  · intro H
    by_contra hh
    have fail (g : Fin r → Bool) : ∃ U ⊆ S, U.card ≤ 2 ∧ ¬∃ z, F g z ∧ ∀ i ∈ U, z i = x i := by
      by_contra! no
      obtain ⟨z,h,m⟩ := pairs_fill (F g) (hm g) x S (by simpa using no)
      exact hh ⟨g,z,h,m⟩
    choose bad sub sz unfill using fail
    let U := Finset.univ.biUnion bad
    have su : U ⊆ S := by intro i hi; obtain ⟨g,_,h⟩ := Finset.mem_biUnion.mp hi; exact sub g h
    have cu : U.card ≤ 2*2^r := calc
      U.card ≤ ∑ g : Fin r → Bool, (bad g).card := Finset.card_biUnion_le
      _ ≤ ∑ _g : Fin r → Bool, 2 := Finset.sum_le_sum (fun g _ => sz g)
      _ = _ := by simp [Nat.mul_comm]
    obtain ⟨g,z,h,m⟩ := H U su cu
    exact unfill g ⟨z,h,fun i hi => m i (Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,hi⟩)⟩

end PEqualNP.Outside.L_lib_2767

open PEqualNP.Outside.L_lib_2767 in

theorem PEqualNP.Outside.L_lib_2767 : ∀ n p q k r : Nat, let P := Fin (p+1)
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
      ∃ (g : Fin r → Bool) (z : T → Int), trace g z ∧ ∀ a ∈ S, z a = x a
    ∀ (S : Finset T) (x : T → Int), canFill S x ↔
      ∀ U ⊆ S, U.card ≤ 2 * 2^r → canFill U x := by
  intro n p q k r P T G side tip u v A port bit seed connected _ _ _ convex link reach trace canFill S x
  have closed (b : Bool) (g : Fin r → Bool) (z w : T → Int) (hz : trace g z)
      (hw : trace g w) : trace g (fun i => comb b (z i) (w i)) := by
    obtain ⟨h,H,f,mid,h0,hf,he,ht,hp,hs,hm⟩ := hz
    obtain ⟨j,J,f',mid',j0,jf,je,jt,jp,js,jm⟩ := hw
    have step {i l : P} (edge : link i l) (par : h i % 2 = j i % 2) :
        h l % 2 = j l % 2 := by
      rcases edge with near | ⟨e,ends,one⟩
      · obtain ⟨walk,len⟩ := connected.exists_walk_length_eq_dist (tip i) (tip l)
        have dh := walk_bound H he walk
        have dj := walk_bound J je walk
        rw [len,ht,ht,abs_le] at dh
        rw [len,jt,jt,abs_le] at dj
        omega
      · have hd := one _ (hm e).2.2 _ (jm e).2.2
        rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
    have path {i l : P} (hpath : Relation.ReflTransGen link i l)
        (par : h i % 2 = j i % 2) : h l % 2 = j l % 2 := by
      induction hpath with
      | refl => exact par
      | tail _ edge ih => exact step edge ih
    have pinpar (i : P) : h i % 2 = j i % 2 := by
      rcases reach i with ⟨a,ha⟩ | ⟨a,ha⟩
      · apply path ha
        rw [hp,jp]
        omega
      · exact path ha ((hs a).trans (js a).symm)
    have base : H (tip (port 0)) = J (tip (port 0)) := by rw [ht,jt,h0,j0]
    have pH := node_par connected (tip (port 0)) H J he je base
    let K := fun a => comb b (H a) (J a)
    let d := fun i => comb b (h i) (j i)
    have dtip (i : P) : K (tip i) = 6*d i := by
      simpa [K,d,ht,jt] using comb_aff b 6 0 (h i) (j i) (by decide)
    let F := fun a : Fin n => (⟨(K a % 3).toNat, by omega⟩ : Fin 3)
    have color (a : Fin n) : K a % 3 = ((F a).val : Int) := by dsimp [F]; omega
    have zero (i : P) : F (tip i) = 0 := by
      apply Fin.ext
      have hh := color (tip i)
      rw [dtip] at hh
      change (F (tip i)).val = 0
      omega
    refine ⟨d,K,F,(fun _ => 1),?_,color,?_,dtip,?_,?_,?_⟩
    · dsimp [d]; rw [h0,j0]; cases b <;> simp [comb]
    · intro a c e
      have hh := he a c e
      have jj := je a c e
      rw [abs_eq (by decide : (0 : Int) ≤ 1)] at hh jj ⊢
      have bound := comb_bounds b (H c) (J c) (H a) (J a)
      have pa := comb_mod b (H a) (J a) (pH a)
      have pc := comb_mod b (H c) (J c) (pH c)
      dsimp [K]
      rcases hh with hh|hh <;> rcases jj with jj|jj <;> rw [hh,jj] at bound <;>
        (try simp only [min_self,max_self] at bound) <;> omega
    · intro a
      dsimp [d]
      rw [hp,jp]
      exact comb_aff b 2 _ _ _ (by decide)
    · intro t
      exact (comb_mod b _ _ (pinpar _)).trans (hs t)
    · intro e
      refine ⟨by rw [zero]; exact (by decide : (1 : Fin 3) ≠ 0),
        by rw [zero]; exact (by decide : (1 : Fin 3) ≠ 0),?_⟩
      have bound := comb_bounds b (h (u e)) (j (u e)) (h (v e)) (j (v e))
      have uv := comb_mod b (h (u e)) (j (u e)) (pinpar _)
      have vv := comb_mod b (h (v e)) (j (v e)) (pinpar _)
      have pu := pinpar (u e)
      have pv := pinpar (v e)
      have hd := (hm e).2.2
      have jd := (jm e).2.2
      dsimp [d]
      rcases le_total (h (v e)-h (u e)) (j (v e)-j (u e)) with lo|lo
      · rw [min_eq_left lo,max_eq_right lo] at bound
        exact convex e _ _ _ hd jd (by omega) (by omega) bound.1 bound.2
      · rw [min_eq_right lo,max_eq_left lo] at bound
        exact convex e _ _ _ jd hd (by omega) (by omega) bound.1 bound.2
  apply branches r trace _ x S
  intro g a b c ha hb hc
  exact closed true g _ _ (closed false g a b ha hb)
    (closed false g _ c (closed true g a b ha hb) hc)
