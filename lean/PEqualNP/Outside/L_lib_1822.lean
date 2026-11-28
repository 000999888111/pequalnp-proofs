import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1822_aux

open Finset

section Pot
variable {V : Type} [DecidableEq V] {m : ℕ} (src dst : Fin m → V)

def IsWalk : V → List (Fin m × Bool) → V → Prop
  | a, [], b => a = b
  | a, (e, true) :: l, b => src e = a ∧ IsWalk (dst e) l b
  | a, (e, false) :: l, b => dst e = a ∧ IsWalk (src e) l b

def wflow : List (Fin m × Bool) → Fin m → ℤ
  | [], _ => 0
  | (e, s) :: l, e' => (if e' = e then (if s then 1 else -1) else 0) + wflow l e'

def netOut (d : Fin m → ℤ) (v : V) : ℤ :=
  ∑ e, ((if src e = v then d e else 0) - (if dst e = v then d e else 0))

theorem netOut_add (x y : Fin m → ℤ) (v : V) :
    netOut src dst (fun e => x e + y e) v = netOut src dst x v + netOut src dst y v := by
  unfold netOut
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  split_ifs <;> ring

theorem netOut_sub (x y : Fin m → ℤ) (v : V) :
    netOut src dst (fun e => x e - y e) v = netOut src dst x v - netOut src dst y v := by
  unfold netOut
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  split_ifs <;> ring

theorem netOut_single (e : Fin m) (c : ℤ) (v : V) :
    netOut src dst (fun e' => if e' = e then c else 0) v =
      (if src e = v then c else 0) - (if dst e = v then c else 0) := by
  unfold netOut
  rw [Finset.sum_eq_single e]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ e) h

theorem walk_net : ∀ (l : List (Fin m × Bool)) (a b : V), IsWalk src dst a l b → ∀ w,
    netOut src dst (wflow l) w = (if w = a then 1 else 0) - (if w = b then 1 else 0) := by
  intro l
  induction l with
  | nil =>
    intro a b h w
    simp only [IsWalk] at h
    subst h
    have : wflow (m := m) [] = fun _ => 0 := by funext e; rfl
    rw [this]; simp [netOut]
  | cons x l ih =>
    intro a b h w
    obtain ⟨e, s⟩ := x
    have hsplit : wflow ((e, s) :: l) =
        fun e' => (if e' = e then (if s then (1 : ℤ) else -1) else 0) + wflow l e' := by
      funext e'; rfl
    rw [hsplit, netOut_add, netOut_single]
    cases s with
    | true =>
      simp only [IsWalk] at h
      obtain ⟨hs, hw⟩ := h
      rw [ih _ _ hw w]
      subst hs
      simp only [ite_true]
      by_cases h1 : src e = w <;> by_cases h2 : dst e = w <;> by_cases h3 : w = b <;>
        simp_all [eq_comm]
    | false =>
      simp only [IsWalk] at h
      obtain ⟨hs, hw⟩ := h
      rw [ih _ _ hw w]
      subst hs
      by_cases h1 : src e = w <;> by_cases h2 : dst e = w <;> by_cases h3 : w = b <;>
        simp_all [eq_comm]

theorem wflow_append : ∀ (l1 l2 : List (Fin m × Bool)) (e : Fin m),
    wflow (l1 ++ l2) e = wflow l1 e + wflow l2 e := by
  intro l1
  induction l1 with
  | nil => intro l2 e; simp [wflow]
  | cons x l ih =>
    intro l2 e
    obtain ⟨e0, s⟩ := x
    simp only [List.cons_append, wflow, ih]
    ring

theorem walk_append_edge : ∀ (l : List (Fin m × Bool)) (a : V) (e : Fin m),
    IsWalk src dst a l (src e) → IsWalk src dst a (l ++ [(e, true)]) (dst e) := by
  intro l
  induction l with
  | nil => intro a e h; simp only [IsWalk] at h; subst h; simp [IsWalk]
  | cons x l ih =>
    intro a e h
    obtain ⟨e0, s⟩ := x
    cases s with
    | true =>
      simp only [IsWalk] at h
      simp only [List.cons_append, IsWalk]
      exact ⟨h.1, ih _ _ h.2⟩
    | false =>
      simp only [IsWalk] at h
      simp only [List.cons_append, IsWalk]
      exact ⟨h.1, ih _ _ h.2⟩

theorem walk_exists (o : V) : ∀ v,
    Relation.ReflTransGen (fun u v => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)) o v →
    ∃ l, IsWalk src dst o l v := by
  intro v h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], rfl⟩
  | head hab _ ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨e, he⟩ := hab
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨(e, true) :: l, ?_⟩
      simp only [IsWalk]; exact ⟨h1, h2 ▸ hl⟩
    · refine ⟨(e, false) :: l, ?_⟩
      simp only [IsWalk]; exact ⟨h2, h1 ▸ hl⟩

theorem potential [Fintype V] (D : Fin m → ℤ) (o : V)
    (horth : ∀ d : Fin m → ℤ, (∀ v, netOut src dst d v = 0) → ∑ e, d e * D e = 0)
    (hconn : ∀ v, Relation.ReflTransGen
      (fun u v => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)) o v) :
    ∃ φ : V → ℤ, ∀ e, φ (dst e) - φ (src e) = D e := by
  classical
  have hw : ∀ v, ∃ l, IsWalk src dst o l v := fun v => walk_exists src dst o v (hconn v)
  let val : List (Fin m × Bool) → ℤ := fun l => ∑ e, wflow l e * D e
  have huniq : ∀ v l1 l2, IsWalk src dst o l1 v → IsWalk src dst o l2 v → val l1 = val l2 := by
    intro v l1 l2 h1 h2
    have hc : ∀ w, netOut src dst (fun e => wflow l1 e - wflow l2 e) w = 0 := by
      intro w
      rw [netOut_sub, walk_net src dst l1 o v h1 w, walk_net src dst l2 o v h2 w]
      ring
    have := horth _ hc
    have hs : val l1 - val l2 = ∑ e, (wflow l1 e - wflow l2 e) * D e := by
      simp only [val]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun e _ => by ring)
    linarith
  refine ⟨fun v => val (Classical.choose (hw v)), ?_⟩
  intro e
  have hs := Classical.choose_spec (hw (src e))
  have hd := Classical.choose_spec (hw (dst e))
  have hext := walk_append_edge src dst _ o e hs
  have h1 := huniq _ _ _ hd hext
  simp only at h1 ⊢
  rw [h1]
  simp only [val, wflow_append]
  have : ∑ x, (wflow (Classical.choose (hw (src e))) x + wflow [(e, true)] x) * D x
      = ∑ x, wflow (Classical.choose (hw (src e))) x * D x + ∑ x, wflow [(e, true)] x * D x := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [this]
  have h2 : ∑ x, wflow [(e, true)] x * D x = D e := by
    rw [Finset.sum_eq_single e]
    · simp [wflow]
    · intro b _ hb; simp [wflow, hb]
    · intro h; exact absurd (Finset.mem_univ e) h
  rw [h2]; ring

end Pot

theorem color_step (a b : ℕ) (ha : a < 3) (hb : b < 3) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (h : ((b : ℤ) - a - s) % 3 = 0) :
    a ≠ b ∧ (if (a + 1) % 3 = b then (1 : ℤ) else -1) = s := by
  constructor
  · intro hab; subst hab; omega
  · split_ifs with h1 <;> omega

theorem step_color (a b : ℕ) (ha : a < 3) (hb : b < 3) (hab : a ≠ b) :
    let s : ℤ := if (a + 1) % 3 = b then 1 else -1
    (s = 1 ∨ s = -1) ∧ ((b : ℤ) - a - s) % 3 = 0 := by
  intro s
  simp only [s]
  split_ifs with h1
  · exact ⟨Or.inl rfl, by omega⟩
  · exact ⟨Or.inr rfl, by omega⟩

def clampc (x : ℤ) : ℤ := max 0 (min x 3)

theorem clampc_term (x k : ℤ) :
    clampc (x - 3 * k) = 3 * (if k < x / 3 then 1 else 0) + (if k = x / 3 then x % 3 else 0) := by
  unfold clampc
  split_ifs <;> omega

theorem clampc_edge (x y k : ℤ) (hxy : y - x ≤ 1 ∧ x - y ≤ 1) :
    clampc (y - 3 * k) - clampc (x - 3 * k) = if k = min x y / 3 then y - x else 0 := by
  unfold clampc
  split_ifs <;> omega

theorem clampc_range (x : ℤ) : 0 ≤ clampc x ∧ clampc x ≤ 3 := by
  unfold clampc; omega

section Blocks
variable {V : Type} (ψ : V → ℤ)

def qB (B : Finset ℤ) (v : V) : ℤ := ∑ k ∈ B, clampc (ψ v - 3 * k)

theorem qB_mod (B : Finset ℤ) (v : V) :
    (qB ψ B v - (if ψ v / 3 ∈ B then ψ v % 3 else 0)) % 3 = 0 := by
  unfold qB
  rw [Finset.sum_congr rfl (fun k _ => clampc_term (ψ v) k), Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_ite_eq']
  omega

theorem qB_edge (B : Finset ℤ) (u w : V) (h : ψ w - ψ u ≤ 1 ∧ ψ u - ψ w ≤ 1) :
    qB ψ B w - qB ψ B u = if min (ψ u) (ψ w) / 3 ∈ B then ψ w - ψ u else 0 := by
  unfold qB
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun k _ => clampc_edge (ψ u) (ψ w) k h),
    Finset.sum_ite_eq']

theorem qB_insert (B : Finset ℤ) (k : ℤ) (hk : k ∉ B) (v : V) :
    qB ψ (insert k B) v = qB ψ B v + clampc (ψ v - 3 * k) := by
  unfold qB; rw [Finset.sum_insert hk]; ring

theorem qB_empty (v : V) : qB ψ ∅ v = 0 := by simp [qB]

end Blocks

theorem main : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (h m n : Nat) (src dst : Fin m → Fin (h+1)) (port : Fin n → Fin n → Fin (h+1)),
  let V := Fin (h+1)
  let adj := fun u v : V => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)
  let circ := fun (d : Fin m → Int) => ∀ v : V,
    (∑ e : Fin m, if src e = v then d e else 0) =
    (∑ e : Fin m, if dst e = v then d e else 0)
  let step := fun (f : V → Fin 3) (e : Fin m) =>
    if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1
  let proper := fun (f : V → Fin 3) => ∀ e, f (src e) ≠ f (dst e)
  (∀ v : V, Relation.ReflTransGen adj 0 v) →
  ∀ (g : V → Fin 3), proper g → ∀ (A : V → Fin 3 → Bool),
  let good := fun f : V → Fin 3 => proper f ∧ (∀ v, A v (f v) = true) ∧
    ∀ d, circ d → (∑ e : Fin m, d e * step f e) = ∑ e : Fin m, d e * step g e
  let move := fun (a b : V → Fin 3) => ∃ p : V → Fin 4,
    (∀ v, (b v).val = ((a v).val + 2*(p v).val) % 3) ∧
    ∀ e, step b e - step a e = 2*((((p (dst e)).val : Int)) - ((p (src e)).val : Int))
  let marks := fun (f : V → Fin 3) (π : Equiv.Perm (Fin n)) =>
    ∀ i j, f (port i j) = 1 ↔ π i = j
  (∀ f, good f → ∃ π : Equiv.Perm (Fin n), ∀ i, f (port i (π i)) = 1) →
  ∀ (σ τ : Equiv.Perm (Fin n)) (f g' : V → Fin 3),
  good f → good g' → marks f σ → marks g' τ →
  let orbit := Relation.ReflTransGen (fun i j : Fin n => τ i = σ j)
  let c := (Finset.univ.filter (fun i : Fin n => σ i ≠ τ i ∧ ∀ j, orbit i j → i ≤ j)).card
  ∃ (d : Nat) (F : Fin (d+1) → V → Fin 3) (P : Fin (d+1) → Equiv.Perm (Fin n)),
    d ≤ c ∧ F 0 = f ∧ P 0 = σ ∧ P (Fin.last d) = τ ∧
    (∀ t, good (F t) ∧ marks (F t) (P t)) ∧ (∀ s : Fin d, move (F s.castSucc) (F s.succ)) ∧
    (∀ t i, P t i = σ i ∨ P t i = τ i) ∧
    ∀ s t : Fin (d+1), s ≤ t → ∀ i, P s i = τ i → P t i = τ i) := by
  intro h m n src dst port V adj circ step proper hconn g hg A good move marks hH σ τ f g'
    hf hg' hmf hmg orbit c

  have hstep : ∀ (F : V → Fin 3) e, F (src e) ≠ F (dst e) →
      (step F e = 1 ∨ step F e = -1) ∧
        (((F (dst e)).val : ℤ) - (F (src e)).val - step F e) % 3 = 0 := by
    intro F e hne
    have hv : (F (src e)).val ≠ (F (dst e)).val := fun hh => hne (Fin.ext hh)
    have := step_color (F (src e)).val (F (dst e)).val (F (src e)).isLt (F (dst e)).isLt hv
    simp only at this
    have hs : step F e = (if ((F (src e)).val + 1) % 3 = (F (dst e)).val then (1 : ℤ) else -1) := by
      simp only [step]; split_ifs <;> rfl
    rw [hs]; exact this

  let D : Fin m → ℤ := fun e => (step g' e - step f e) / 2
  have hD : ∀ e, 2 * D e = step g' e - step f e := by
    intro e
    have h1 := (hstep f e (hf.1 e)).1
    have h2 := (hstep g' e (hg'.1 e)).1
    simp only [D]; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num

  have hcirc : ∀ d : Fin m → ℤ, (∀ v, netOut src dst d v = 0) → circ d := by
    intro d hd v
    have := hd v
    unfold netOut at this
    rw [Finset.sum_sub_distrib] at this
    convert sub_eq_zero.mp this
  have horth : ∀ d : Fin m → ℤ, (∀ v, netOut src dst d v = 0) → ∑ e, d e * D e = 0 := by
    intro d hd
    have h1 := hf.2.2 d (hcirc d hd)
    have h2 := hg'.2.2 d (hcirc d hd)
    have h3 : ∑ e, d e * (2 * D e) = 0 := by
      simp only [hD, mul_sub, Finset.sum_sub_distrib]; linarith
    have h4 : ∑ e, d e * (2 * D e) = 2 * ∑ e, d e * D e := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun e _ => by ring)
    linarith
  obtain ⟨φ, hφ⟩ := potential src dst D (0 : V) horth hconn

  have hχ : ∀ v : V, ((((g' v).val : ℤ) - (f v).val - 2 * φ v) -
      (((g' 0).val : ℤ) - (f 0).val - 2 * φ 0)) % 3 = 0 := by
    intro v
    have hv := hconn v
    induction hv with
    | refl => simp
    | tail _ hab ih =>
      rename_i b c'
      obtain ⟨e, he⟩ := hab
      have s1 := (hstep f e (hf.1 e)).2
      have s2 := (hstep g' e (hg'.1 e)).2
      have hd := hD e
      have hp := hφ e
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2; omega
      · subst h1; subst h2; omega
  let X : ℤ := ((g' 0).val : ℤ) - (f 0).val - 2 * φ 0
  let ψ : V → ℤ := fun v => φ v + 2 * X
  have hψ : ∀ e, ψ (dst e) - ψ (src e) = D e := by intro e; simp only [ψ]; linarith [hφ e]
  have hψmod : ∀ v, (((g' v).val : ℤ) - (f v).val - 2 * ψ v) % 3 = 0 := by
    intro v; have := hχ v; simp only [ψ, X] at this ⊢; omega
  have hDr : ∀ e, D e = 1 ∨ D e = 0 ∨ D e = -1 := by
    intro e
    have h1 := (hstep f e (hf.1 e)).1
    have h2 := (hstep g' e (hg'.1 e)).1
    have := hD e
    omega
  let FB : Finset ℤ → V → Fin 3 := fun B v => if ψ v / 3 ∈ B then g' v else f v
  have hFBval : ∀ B v, FB B v = f v ∨ FB B v = g' v := by
    intro B v
    by_cases hb : ψ v / 3 ∈ B
    · right; exact if_pos hb
    · left; exact if_neg hb
  have hFBcol : ∀ B v, (((FB B v).val : ℤ) - (f v).val - 2 * qB ψ B v) % 3 = 0 := by
    intro B v
    have hq := qB_mod ψ B v
    have hm := hψmod v
    by_cases hb : ψ v / 3 ∈ B
    · have e1 : FB B v = g' v := if_pos hb
      rw [e1]; rw [if_pos hb] at hq; omega
    · have e1 : FB B v = f v := if_neg hb
      rw [e1]; rw [if_neg hb] at hq; omega
  have hFBstep : ∀ B e, FB B (src e) ≠ FB B (dst e) ∧
      step (FB B) e = step f e + 2 * (qB ψ B (dst e) - qB ψ B (src e)) := by
    intro B e
    have hqe := qB_edge ψ B (src e) (dst e) (by have := hψ e; have := hDr e; omega)
    have hs : step f e + 2 * (qB ψ B (dst e) - qB ψ B (src e)) = 1 ∨
        step f e + 2 * (qB ψ B (dst e) - qB ψ B (src e)) = -1 := by
      have h1 := (hstep f e (hf.1 e)).1
      have h2 := (hstep g' e (hg'.1 e)).1
      have h3 := hD e
      have h4 := hψ e
      rw [hqe]; split_ifs <;> omega
    have hmod : (((FB B (dst e)).val : ℤ) - (FB B (src e)).val -
        (step f e + 2 * (qB ψ B (dst e) - qB ψ B (src e)))) % 3 = 0 := by
      have c1 := hFBcol B (dst e)
      have c2 := hFBcol B (src e)
      have s1 := (hstep f e (hf.1 e)).2
      omega
    have := color_step (FB B (src e)).val (FB B (dst e)).val (Fin.isLt _) (Fin.isLt _) _ hs hmod
    refine ⟨fun hh => this.1 (congrArg Fin.val hh), ?_⟩
    rw [← this.2]
    simp only [step]; split_ifs <;> rfl
  have hsum0 : ∀ (d : Fin m → ℤ), circ d → ∀ q : V → ℤ,
      ∑ e, d e * (q (dst e) - q (src e)) = 0 := by
    intro d hd q
    have hd' : ∀ v : V, (∑ e, if src e = v then d e else 0) = (∑ e, if dst e = v then d e else 0) := by
      intro v; convert hd v
    have k1 : ∀ sel : Fin m → V,
        ∑ e, d e * q (sel e) = ∑ v, q v * ∑ e, (if sel e = v then d e else 0) := by
      intro sel
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [Finset.sum_eq_single (sel e)]
      · simp; ring
      · intro b _ hb; simp [Ne.symm hb]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    have : ∑ e, d e * (q (dst e) - q (src e)) = ∑ e, d e * q (dst e) - ∑ e, d e * q (src e) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun e _ => by ring)
    rw [this, k1 dst, k1 src, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero (fun v _ => by rw [hd' v]; ring)
  have hFBgood : ∀ B, good (FB B) := by
    intro B
    refine ⟨fun e => (hFBstep B e).1, fun v => ?_, fun d hd => ?_⟩
    · rcases hFBval B v with h1 | h1 <;> rw [h1]
      · exact hf.2.1 v
      · exact hg'.2.1 v
    · rw [← hf.2.2 d hd]
      have hz := hsum0 d hd (qB ψ B)
      calc ∑ e, d e * step (FB B) e
          = ∑ e, (d e * step f e + 2 * (d e * (qB ψ B (dst e) - qB ψ B (src e)))) :=
            Finset.sum_congr rfl (fun e _ => by rw [(hFBstep B e).2]; ring)
        _ = ∑ e, d e * step f e := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz]; ring
  classical
  have hF1 : ∀ B v, FB B v = 1 → f v = 1 ∨ g' v = 1 := by
    intro B v hv
    rcases hFBval B v with h1 | h1 <;> rw [h1] at hv
    · left; exact hv
    · right; exact hv
  have hport1 : ∀ B i j, FB B (port i j) = 1 → j = σ i ∨ j = τ i := by
    intro B i j hv
    rcases hF1 B _ hv with h1 | h1
    · left; exact ((hmf i j).1 h1).symm
    · right; exact ((hmg i j).1 h1).symm
  have hσport : ∀ B i, σ i ≠ τ i → (FB B (port i (σ i)) = 1 ↔ ψ (port i (σ i)) / 3 ∉ B) := by
    intro B i hne
    have hf1 : f (port i (σ i)) = 1 := (hmf i (σ i)).2 rfl
    have hg1 : g' (port i (σ i)) ≠ 1 := fun hh => hne ((hmg i (σ i)).1 hh).symm
    constructor
    · intro hv hb
      have e1 : FB B (port i (σ i)) = g' (port i (σ i)) := if_pos hb
      rw [e1] at hv; exact hg1 hv
    · intro hb
      have e1 : FB B (port i (σ i)) = f (port i (σ i)) := if_neg hb
      rw [e1]; exact hf1
  have hτport : ∀ B i, σ i ≠ τ i → (FB B (port i (τ i)) = 1 ↔ ψ (port i (τ i)) / 3 ∈ B) := by
    intro B i hne
    have hg1 : g' (port i (τ i)) = 1 := (hmg i (τ i)).2 rfl
    have hf1 : f (port i (τ i)) ≠ 1 := fun hh => hne ((hmf i (τ i)).1 hh)
    constructor
    · intro hv
      by_contra hb
      have e1 : FB B (port i (τ i)) = f (port i (τ i)) := if_neg hb
      rw [e1] at hv; exact hf1 hv
    · intro hb
      have e1 : FB B (port i (τ i)) = g' (port i (τ i)) := if_pos hb
      rw [e1]; exact hg1
  have hrow : ∀ i, σ i ≠ τ i → ψ (port i (σ i)) / 3 = ψ (port i (τ i)) / 3 := by
    intro i hne
    obtain ⟨π, hπ⟩ := hH _ (hFBgood {ψ (port i (σ i)) / 3})
    have h1 := hπ i
    rcases hport1 _ i _ h1 with h2 | h2
    · exfalso; rw [h2] at h1; exact ((hσport _ i hne).1 h1) (Finset.mem_singleton_self _)
    · rw [h2] at h1
      have := (hτport _ i hne).1 h1
      rw [Finset.mem_singleton] at this; exact this.symm
  have hnext : ∀ i j, σ i ≠ τ i → τ i = σ j → σ j ≠ τ j := by
    intro i j hne hij hh
    have hji : j = i := τ.injective (by rw [← hh, ← hij])
    subst hji; exact hne hij.symm
  have hcol : ∀ i j, σ i ≠ τ i → τ i = σ j → ψ (port i (τ i)) / 3 = ψ (port j (σ j)) / 3 := by
    intro i j hne hij
    have hne' := hnext i j hne hij
    obtain ⟨π, hπ⟩ := hH _ (hFBgood {ψ (port j (σ j)) / 3})
    have hr : π (π.symm (τ i)) = τ i := π.apply_symm_apply _
    have h1 := hπ (π.symm (τ i))
    rw [hr] at h1
    rcases hF1 _ _ h1 with h2 | h2
    · have h3 : σ (π.symm (τ i)) = τ i := (hmf _ (τ i)).1 h2
      have hrj : π.symm (τ i) = j := σ.injective (h3.trans hij)
      rw [hrj, hij] at h1
      exact absurd (Finset.mem_singleton_self _) ((hσport _ j hne').1 h1)
    · have h3 : τ (π.symm (τ i)) = τ i := (hmg _ (τ i)).1 h2
      have hri : π.symm (τ i) = i := τ.injective h3
      rw [hri] at h1
      have := (hτport _ i hne).1 h1
      rw [Finset.mem_singleton] at this; exact this
  let κ : Fin n → ℤ := fun i => ψ (port i (σ i)) / 3
  have horb : ∀ i j, orbit i j → σ i ≠ τ i → σ j ≠ τ j ∧ κ j = κ i := by
    intro i j hij hne
    induction hij with
    | refl => exact ⟨hne, rfl⟩
    | @tail b c' _ hst ih =>
      obtain ⟨hb, hκ⟩ := ih
      refine ⟨hnext b c' hb hst, ?_⟩
      simp only [κ] at hκ ⊢
      rw [← hcol b c' hb hst, ← hrow b hb, hκ]
  let K : Finset ℤ := (Finset.univ.filter (fun i => σ i ≠ τ i)).image κ
  have hKc : K.card ≤ c := by
    let Rs := Finset.univ.filter (fun i : Fin n => σ i ≠ τ i ∧ ∀ j, orbit i j → i ≤ j)
    have hsub : K ⊆ Rs.image κ := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
      have hne : σ i ≠ τ i := (Finset.mem_filter.1 hi).2
      let O := Finset.univ.filter (fun j => orbit i j)
      have hO : O.Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
      have hrO : orbit i (O.min' hO) := (Finset.mem_filter.1 (O.min'_mem hO)).2
      obtain ⟨hr1, hr2⟩ := horb i _ hrO hne
      refine Finset.mem_image.2 ⟨O.min' hO, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr1, fun j hj => ?_⟩, hr2⟩
      exact O.min'_le j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hrO.trans hj⟩)
    calc K.card ≤ (Rs.image κ).card := Finset.card_le_card hsub
      _ ≤ Rs.card := Finset.card_image_le
      _ = c := by simp only [c, Rs]; convert rfl

  have hmarks : ∀ (B : Finset ℤ) (π : Equiv.Perm (Fin n)),
      (∀ i, FB B (port i (π i)) = 1) → marks (FB B) π := by
    intro B π hπ i j
    constructor
    · intro hj
      have h1 := hport1 B i j hj
      have h2 := hport1 B i _ (hπ i)
      by_cases hne : σ i = τ i
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          · rw [h1, h2]; try exact hne
            try exact hne.symm
      · have hr := hrow i hne
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · rw [h1, h2]
        · exfalso
          have a1 := (hσport B i hne).1 (h1 ▸ hj)
          have a2 := (hτport B i hne).1 (h2 ▸ hπ i)
          exact a1 (hr ▸ a2)
        · exfalso
          have a1 := (hσport B i hne).1 (h2 ▸ hπ i)
          have a2 := (hτport B i hne).1 (h1 ▸ hj)
          exact a1 (hr ▸ a2)
        · rw [h1, h2]
    · intro hj; rw [← hj]; exact hπ i

  let L : List ℤ := K.sort (· ≤ ·)
  have hLnd : L.Nodup := Finset.sort_nodup _ _
  have hLlen : L.length = K.card := Finset.length_sort _
  let Bt : ℕ → Finset ℤ := fun t => (L.take t).toFinset
  have hBmono : ∀ s t, s ≤ t → Bt s ⊆ Bt t := by
    intro s t hst x hx
    simp only [Bt, List.mem_toFinset] at hx ⊢
    exact List.take_subset_take_left L hst hx
  have hBsucc : ∀ t (ht : t < L.length), Bt (t + 1) = insert L[t] (Bt t) ∧ L[t] ∉ Bt t := by
    intro t ht
    constructor
    · have e : L.take (t+1) = L.take t ++ [L[t]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem ht]; rfl
      ext x
      simp only [Bt]
      rw [e, List.mem_toFinset, Finset.mem_insert, List.mem_toFinset, List.mem_append,
        List.mem_singleton]
      tauto
    · intro hm
      simp only [Bt, List.mem_toFinset] at hm
      rw [List.mem_take_iff_getElem] at hm
      obtain ⟨j, hj, hjt⟩ := hm
      have := (List.Nodup.getElem_inj_iff hLnd).1 hjt
      omega
  have hB0 : Bt 0 = ∅ := by simp [Bt]
  have hBd : Bt L.length = K := by
    simp only [Bt, List.take_length]
    exact Finset.sort_toFinset _ _
  let d := L.length
  let F : Fin (d + 1) → V → Fin 3 := fun t => FB (Bt t.val)
  have hPex : ∀ t : Fin (d + 1), ∃ π : Equiv.Perm (Fin n), ∀ i, F t (port i (π i)) = 1 :=
    fun t => hH _ (hFBgood _)
  let P : Fin (d + 1) → Equiv.Perm (Fin n) := fun t => Classical.choose (hPex t)
  have hP : ∀ t i, F t (port i (P t i)) = 1 := fun t => Classical.choose_spec (hPex t)
  have hPm : ∀ t, marks (F t) (P t) := fun t => hmarks _ _ (hP t)
  have hF0 : F 0 = f := by
    funext v
    show FB (Bt 0) v = f v
    rw [hB0]; exact if_neg (Finset.notMem_empty _)
  refine ⟨d, F, P, ?_, hF0, ?_, ?_, fun t => ⟨hFBgood _, hPm t⟩, ?_, ?_, ?_⟩
  · show L.length ≤ c
    rw [hLlen]; exact hKc
  · apply Equiv.ext; intro i
    have h1 := hP 0 i
    rw [hF0] at h1
    exact ((hmf i _).1 h1).symm
  · ext i
    have hall : ∀ i, F (Fin.last d) (port i (τ i)) = 1 := by
      intro i
      show FB (Bt L.length) (port i (τ i)) = 1
      rw [hBd]
      by_cases hne : σ i = τ i
      · rcases hFBval K (port i (τ i)) with h1 | h1 <;> rw [h1]
        · exact (hmf i (τ i)).2 hne
        · exact (hmg i (τ i)).2 rfl
      · rw [hτport K i hne, ← hrow i hne]
        exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩, rfl⟩
    exact congrArg Fin.val ((hPm (Fin.last d) i (τ i)).1 (hall i))
  · intro s
    have hs : s.val < L.length := s.isLt
    obtain ⟨hins, hnot⟩ := hBsucc s.val hs
    have eB : Bt (s.succ).val = insert L[s.val] (Bt s.castSucc.val) := by
      simp only [Fin.val_succ, Fin.val_castSucc]; exact hins
    refine ⟨fun v => ⟨(clampc (ψ v - 3 * L[s.val])).toNat, by have := clampc_range (ψ v - 3 * L[s.val]); omega⟩,
      fun v => ?_, fun e => ?_⟩
    · show (FB (Bt (s.succ).val) v).val = ((FB (Bt s.castSucc.val) v).val +
        2 * (clampc (ψ v - 3 * L[s.val])).toNat) % 3
      have c1 := hFBcol (Bt (s.succ).val) v
      have c2 := hFBcol (Bt s.castSucc.val) v
      rw [eB, qB_insert ψ _ _ (by simpa using hnot)] at c1
      rw [eB]
      have r := clampc_range (ψ v - 3 * L[s.val])
      have := (FB (insert L[s.val] (Bt s.castSucc.val)) v).isLt
      have := (FB (Bt s.castSucc.val) v).isLt
      have hk : ((clampc (ψ v - 3 * L[s.val])).toNat : ℤ) = clampc (ψ v - 3 * L[s.val]) :=
        Int.toNat_of_nonneg r.1
      omega
    · show step (FB (Bt (s.succ).val)) e - step (FB (Bt s.castSucc.val)) e =
        2 * (((clampc (ψ (dst e) - 3 * L[s.val])).toNat : ℤ) - ((clampc (ψ (src e) - 3 * L[s.val])).toNat : ℤ))
      rw [(hFBstep _ e).2, (hFBstep _ e).2, eB, qB_insert ψ _ _ (by simpa using hnot),
        qB_insert ψ _ _ (by simpa using hnot)]
      have r1 := clampc_range (ψ (dst e) - 3 * L[s.val])
      have r2 := clampc_range (ψ (src e) - 3 * L[s.val])
      rw [Int.toNat_of_nonneg r1.1, Int.toNat_of_nonneg r2.1]
      ring
  · intro t i
    rcases hport1 _ i _ (hP t i) with h | h
    · left; exact h
    · right; exact h
  · intro s t hst i hs
    by_cases hne : σ i = τ i
    · rcases hport1 _ i _ (hP t i) with h | h
      · rw [h, hne]
      · exact h
    · have h1 := hP s i
      rw [hs] at h1
      have hb := (hτport _ i hne).1 h1
      have hb' := hBmono _ _ (Fin.le_iff_val_le_val.1 hst) hb
      have h2 : F t (port i (τ i)) = 1 := (hτport _ i hne).2 hb'
      exact (hPm t i (τ i)).1 h2

end PEqualNP.Outside.L_lib_1822_aux

theorem PEqualNP.Outside.L_lib_1822 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (h m n : Nat) (src dst : Fin m → Fin (h+1)) (port : Fin n → Fin n → Fin (h+1)),
  let V := Fin (h+1)
  let adj := fun u v : V => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)
  let circ := fun (d : Fin m → Int) => ∀ v : V,
    (∑ e : Fin m, if src e = v then d e else 0) =
    (∑ e : Fin m, if dst e = v then d e else 0)
  let step := fun (f : V → Fin 3) (e : Fin m) =>
    if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1
  let proper := fun (f : V → Fin 3) => ∀ e, f (src e) ≠ f (dst e)
  (∀ v : V, Relation.ReflTransGen adj 0 v) →
  ∀ (g : V → Fin 3), proper g → ∀ (A : V → Fin 3 → Bool),
  let good := fun f : V → Fin 3 => proper f ∧ (∀ v, A v (f v) = true) ∧
    ∀ d, circ d → (∑ e : Fin m, d e * step f e) = ∑ e : Fin m, d e * step g e
  let move := fun (a b : V → Fin 3) => ∃ p : V → Fin 4,
    (∀ v, (b v).val = ((a v).val + 2*(p v).val) % 3) ∧
    ∀ e, step b e - step a e = 2*((((p (dst e)).val : Int)) - ((p (src e)).val : Int))
  let marks := fun (f : V → Fin 3) (π : Equiv.Perm (Fin n)) =>
    ∀ i j, f (port i j) = 1 ↔ π i = j
  (∀ f, good f → ∃ π : Equiv.Perm (Fin n), ∀ i, f (port i (π i)) = 1) →
  ∀ (σ τ : Equiv.Perm (Fin n)) (f g' : V → Fin 3),
  good f → good g' → marks f σ → marks g' τ →
  let orbit := Relation.ReflTransGen (fun i j : Fin n => τ i = σ j)
  let c := (Finset.univ.filter (fun i : Fin n => σ i ≠ τ i ∧ ∀ j, orbit i j → i ≤ j)).card
  ∃ (d : Nat) (F : Fin (d+1) → V → Fin 3) (P : Fin (d+1) → Equiv.Perm (Fin n)),
    d ≤ c ∧ F 0 = f ∧ P 0 = σ ∧ P (Fin.last d) = τ ∧
    (∀ t, good (F t) ∧ marks (F t) (P t)) ∧ (∀ s : Fin d, move (F s.castSucc) (F s.succ)) ∧
    (∀ t i, P t i = σ i ∨ P t i = τ i) ∧
    ∀ s t : Fin (d+1), s ≤ t → ∀ i, P s i = τ i → P t i = τ i) :=
  PEqualNP.Outside.L_lib_1822_aux.main
