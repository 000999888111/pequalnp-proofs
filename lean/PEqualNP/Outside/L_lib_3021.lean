import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3021

variable {V : Type}

def Q (G : SimpleGraph V) (f : V → V → Nat) (u v : V) (l k : Nat) : Prop :=
  ∃ p : Fin (l+1) → V, (∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)) ∧
    p 0 = u ∧ p (Fin.last l) = v ∧
    (Finset.univ.sum fun t : Fin l => f (p t.castSucc) (p t.succ)) = k

lemma Q_nil (G : SimpleGraph V) (f : V → V → Nat) (u : V) : Q G f u u 0 0 :=
  ⟨fun _ => u, fun i => i.elim0, rfl, rfl, by simp⟩

lemma Q_snoc {G : SimpleGraph V} {f : V → V → Nat} {u v w : V} {l k : Nat}
    (h : Q G f u v l k) (ha : G.Adj v w) : Q G f u w (l+1) (k + f v w) := by
  obtain ⟨p, hp, h0, hl, hs⟩ := h
  refine ⟨Fin.snoc (α := fun _ => V) p w, ?_, ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hl]; exact ha
    | cast i =>
      rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hp i
  · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; exact h0
  · rw [Fin.snoc_last]
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
    rw [hs, hl]

lemma tele : ∀ (l : Nat) (g : Fin (l+1) → Int) (h : Fin l → Int),
    (∀ i : Fin l, g i.succ - g i.castSucc ≤ h i) →
    g (Fin.last l) - g 0 ≤ Finset.univ.sum h := by
  intro l
  induction l with
  | zero => intro g h _; simp
  | succ l ih =>
    intro g h hh
    have h1 := ih (fun i => g i.castSucc) (fun i => h i.castSucc) (fun i => by
      have := hh i.castSucc
      rwa [Fin.succ_castSucc] at this)
    have h2 := hh (Fin.last l)
    rw [Fin.succ_last] at h2
    change g (Fin.last (l+1)) - g (Fin.last l).castSucc ≤ h (Fin.last l) at h2
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_zero] at h1
    omega

end PEqualNP.Outside.L_lib_3021

open PEqualNP.Outside.L_lib_3021 in
theorem PEqualNP.Outside.L_lib_3021 : (∀ n k T : Nat, 2 ≤ n →
  let V := Fin n
  let P := (Fin n) ⊕ (Fin k)
  ∀ (G : SimpleGraph V) (c : V → Fin 3), G.Connected →
  (∀ u v, G.Adj u v → c u ≠ c v) →
  ∀ (atTime : Fin k → Fin (T+1)) (site : Fin k → V) (want : Fin k → Int),
  let whenAt : P → Nat := Sum.elim (fun _ => 0) (fun i => (atTime i).val)
  let whereAt : P → V := Sum.elim id site
  let value : P → Int := Sum.elim (fun _ => 0) want
  let fee := fun u v : V => if c v = c u + 1 then (0 : Nat) else 1
  let walk := fun (l : Nat) (p : Fin (l+1) → V) =>
    ∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)
  (∃ z : Fin (T+1) → V → Int, (∀ v, z 0 v = 0) ∧
    (∀ t u v, G.Adj u v →
      ((c u).val + 2*z t u) % 3 ≠ ((c v).val + 2*z t v) % 3) ∧
    (∀ (t : Fin T) v, |z t.succ v - z t.castSucc v| ≤ 1) ∧
    (∀ (t : Fin T) u v, G.Adj u v →
      z t.succ u = z t.castSucc u ∨ z t.succ v = z t.castSucc v) ∧
    ∀ i, z (atTime i) (site i) = want i) ↔
  ∀ (i j : P) (l : Nat) (p : Fin (l+1) → V),
    Nat.dist (whenAt i) (whenAt j) ≤ l → walk l p →
    p 0 = whereAt i → p (Fin.last l) = whereAt j →
    value j - value i ≤ (↑(Finset.univ.sum (fun t : Fin l =>
      fee (p t.castSucc) (p t.succ))) : Int)) := by
  intro n k T hn V P G c hG hc atTime site want whenAt whereAt value fee walk
  have key : ∀ u v, G.Adj u v → fee u v + fee v u = 1 ∧
      ((fee u v = 0 ∧ (c v).val = ((c u).val + 1) % 3) ∨
       (fee u v = 1 ∧ (c u).val = ((c v).val + 1) % 3)) := by
    intro u v h
    have gen : ∀ a b : Fin 3, a ≠ b →
        (if b = a + 1 then (0:Nat) else 1) + (if a = b + 1 then (0:Nat) else 1) = 1 ∧
        (((if b = a + 1 then (0:Nat) else 1) = 0 ∧ b.val = (a.val + 1) % 3) ∨
         ((if b = a + 1 then (0:Nat) else 1) = 1 ∧ a.val = (b.val + 1) % 3)) := by
      decide
    exact gen (c u) (c v) (hc u v h)
  have hwT : ∀ i : P, whenAt i < T + 1 := by
    intro i
    cases i with
    | inl v => exact Nat.succ_pos T
    | inr i => exact (atTime i).isLt
  constructor
  · rintro ⟨z, z0, zc, zs, zr, zw⟩ i j l p hd hp h0 hl

    have inv : ∀ (t : Fin (T+1)) u v, G.Adj u v → z t v - z t u ≤ (fee u v : Int) := by
      intro t
      induction t using Fin.induction with
      | zero =>
        intro u v _
        rw [z0, z0]; omega
      | succ t ih =>
        intro u v h
        have a1 := ih u v h
        have a2 := ih v u h.symm
        have s1 := abs_le.mp (zs t u)
        have s2 := abs_le.mp (zs t v)
        have r := zr t u v h
        have col := zc t.succ u v h
        have := key u v h
        have := (c u).isLt
        have := (c v).isLt
        omega
    have two : ∀ (τ : Fin T) u v, G.Adj u v → z τ.succ v - z τ.castSucc u ≤ (fee u v : Int) ∧
        z τ.castSucc v - z τ.succ u ≤ (fee u v : Int) := by
      intro τ u v h
      have a := inv τ.succ u v h
      have b := inv τ.castSucc u v h
      rcases zr τ u v h with r | r <;> omega
    have cross : ∀ (s t : Fin (T+1)) u v, G.Adj u v → s.val ≤ t.val + 1 → t.val ≤ s.val + 1 →
        z t v - z s u ≤ (fee u v : Int) := by
      intro s t u v h h1 h2
      rcases Nat.lt_trichotomy s.val t.val with hlt | heq | hgt
      · have hsT : s.val < T := by have := t.isLt; omega
        have es : (⟨s.val, hsT⟩ : Fin T).castSucc = s := Fin.ext rfl
        have et : (⟨s.val, hsT⟩ : Fin T).succ = t := Fin.ext (by simp; omega)
        have := (two ⟨s.val, hsT⟩ u v h).1
        rwa [es, et] at this
      · have : s = t := Fin.ext heq
        subst this; exact inv _ u v h
      · have htT : t.val < T := by have := s.isLt; omega
        have et : (⟨t.val, htT⟩ : Fin T).castSucc = t := Fin.ext rfl
        have es : (⟨t.val, htT⟩ : Fin T).succ = s := Fin.ext (by simp; omega)
        have := (two ⟨t.val, htT⟩ u v h).2
        rwa [es, et] at this
    have zval : ∀ i : P, z ⟨whenAt i, hwT i⟩ (whereAt i) = value i := by
      intro i
      cases i with
      | inl v => exact z0 v
      | inr i => exact zw i
    have ha := hwT i
    have hb := hwT j
    unfold Nat.dist at hd
    let τ : Nat → Nat := fun m =>
      if whenAt i ≤ whenAt j then min (whenAt i + m) (whenAt j)
      else max (whenAt i - m) (whenAt j)
    have τT : ∀ m, τ m < T + 1 := by
      intro m; simp only [τ]; split <;> omega
    have hτ0 : τ 0 = whenAt i := by simp only [τ]; split <;> omega
    have hτl : τ l = whenAt j := by simp only [τ]; split <;> omega
    have := tele l (fun m => z ⟨τ m.val, τT _⟩ (p m))
      (fun t => (fee (p t.castSucc) (p t.succ) : Int)) (fun m => by
        refine cross _ _ _ _ (hp m) ?_ ?_
        · simp only [Fin.val_castSucc, Fin.val_succ, τ]; split <;> omega
        · simp only [Fin.val_castSucc, Fin.val_succ, τ]; split <;> omega)
    simp only [Fin.val_last, Fin.val_zero, hτ0, hτl, h0, hl, zval] at this
    rw [Nat.cast_sum]
    exact this
  · intro H
    have nb : ∀ v : V, ∃ u, G.Adj v u := by
      intro v
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
      obtain ⟨w, hw⟩ := exists_ne v
      obtain ⟨q⟩ := hG.preconnected v w
      cases q with
      | nil => exact absurd rfl hw
      | cons h _ => exact ⟨_, h⟩
    have bounce : ∀ (a v : V) (l m : Nat), Q G fee a v l m → Q G fee a v (l+2) (m+1) := by
      intro a v l m h
      obtain ⟨u, hu⟩ := nb v
      have h2 := Q_snoc (Q_snoc h hu) hu.symm
      have e : m + fee v u + fee u v = m + 1 := by
        have := (key v u hu).1; omega
      rwa [e] at h2
    have pad : ∀ (a v : V) (l m r : Nat), Q G fee a v l m → Q G fee a v (l+2*r) (m+r) := by
      intro a v l m r h
      induction r with
      | zero => simpa using h
      | succ r ih => exact bounce _ _ _ _ ih
    have use : ∀ (i j : P) (l m : Nat), Q G fee (whereAt i) (whereAt j) l m →
        Nat.dist (whenAt i) (whenAt j) ≤ l → value j - value i ≤ (m : Int) := by
      intro i j l m h hd
      obtain ⟨p, hp, h0, hl, hs⟩ := h
      rw [← hs]
      exact H i j l p hd hp h0 hl
    let S : Nat → V → Set Int := fun t v =>
      {x | ∃ (i : P) (l m : Nat), Q G fee (whereAt i) v l m ∧
        Nat.dist (whenAt i) t ≤ l ∧ x = value i + (m : Int)}
    have ne : ∀ t v, (S t v).Nonempty := by
      intro t v
      refine ⟨_, Sum.inl v, _, _, pad v v 0 0 t (Q_nil G fee v), ?_, rfl⟩
      change Nat.dist 0 t ≤ 0 + 2 * t
      unfold Nat.dist; omega
    have bdd : ∀ t v, BddBelow (S t v) := by
      intro t v
      refine ⟨-(T:Int), ?_⟩
      rintro x ⟨i, l, m, hq, _, rfl⟩
      have hq' := pad _ _ _ _ T hq
      have hd : Nat.dist (whenAt i) 0 ≤ l + 2 * T := by
        have := hwT i
        unfold Nat.dist; omega
      have := use i (Sum.inl v) _ _ hq' hd
      change (0:Int) - value i ≤ ((m + T : Nat) : Int) at this
      push_cast at this
      omega
    let Z : Nat → V → Int := fun t v => sInf (S t v)
    have mem : ∀ t v, Z t v ∈ S t v := fun t v => Int.csInf_mem (ne t v) (bdd t v)
    have le : ∀ t v x, x ∈ S t v → Z t v ≤ x := fun t v x hx => csInf_le (bdd t v) hx
    have edge : ∀ s t u v, G.Adj u v → t ≤ s + 1 → s ≤ t + 1 → Z t v ≤ Z s u + (fee u v : Int) := by
      intro s t u v h h1 h2
      obtain ⟨i, l, m, hq, hd, e⟩ := mem s u
      have := le t v (value i + ((m + fee u v : Nat) : Int))
        ⟨i, _, _, Q_snoc hq h, by unfold Nat.dist at hd ⊢; omega, rfl⟩
      push_cast at this
      omega
    have step : ∀ s t v, t ≤ s + 1 → s ≤ t + 1 → Z t v ≤ Z s v + 1 := by
      intro s t v h1 h2
      obtain ⟨i, l, m, hq, hd, e⟩ := mem s v
      have := le t v (value i + ((m + 1 : Nat) : Int))
        ⟨i, _, _, bounce _ _ _ _ hq, by unfold Nat.dist at hd ⊢; omega, rfl⟩
      push_cast at this
      omega
    refine ⟨fun t v => Z t.val v, ?_, ?_, ?_, ?_, ?_⟩
    · intro v
      change Z 0 v = 0
      apply le_antisymm
      · exact le 0 v 0 ⟨Sum.inl v, 0, 0, Q_nil G fee v, by
          change Nat.dist 0 0 ≤ 0
          unfold Nat.dist; omega, rfl⟩
      · obtain ⟨i, l, m, hq, hd, e⟩ := mem 0 v
        have := use i (Sum.inl v) l m hq hd
        change (0:Int) - value i ≤ (m : Int) at this
        omega
    · intro t u v h
      have a1 := edge t.val t.val u v h (by omega) (by omega)
      have a2 := edge t.val t.val v u h.symm (by omega) (by omega)
      have := key u v h
      have := (c u).isLt
      have := (c v).isLt
      change ((c u).val + 2 * Z t.val u) % 3 ≠ ((c v).val + 2 * Z t.val v) % 3
      omega
    · intro t v
      have a1 := step t.val (t.val+1) v (by omega) (by omega)
      have a2 := step (t.val+1) t.val v (by omega) (by omega)
      change |Z (t.val+1) v - Z t.val v| ≤ 1
      rw [abs_le]; omega
    · intro t u v h
      change Z (t.val+1) u = Z t.val u ∨ Z (t.val+1) v = Z t.val v
      have s1 := step t.val (t.val+1) u (by omega) (by omega)
      have s2 := step (t.val+1) t.val u (by omega) (by omega)
      have e1 := edge t.val t.val u v h (by omega) (by omega)
      have e2 := edge t.val t.val v u h.symm (by omega) (by omega)
      have e3 := edge (t.val+1) t.val u v h (by omega) (by omega)
      have e4 := edge t.val (t.val+1) v u h.symm (by omega) (by omega)
      have e5 := edge t.val (t.val+1) u v h (by omega) (by omega)
      have e6 := edge (t.val+1) t.val v u h.symm (by omega) (by omega)
      have e7 := edge (t.val+1) (t.val+1) u v h (by omega) (by omega)
      have e8 := edge (t.val+1) (t.val+1) v u h.symm (by omega) (by omega)
      have := (key u v h).1
      omega
    · intro i
      change Z (atTime i).val (site i) = want i
      apply le_antisymm
      · exact le _ _ _ ⟨Sum.inr i, 0, 0, Q_nil G fee (site i), by
          change Nat.dist (atTime i).val (atTime i).val ≤ 0
          unfold Nat.dist; omega, by
          change want i = want i + ((0:Nat):Int)
          simp⟩
      · obtain ⟨j, l, m, hq, hd, e⟩ := mem (atTime i).val (site i)
        have := use j (Sum.inr i) l m hq hd
        change want i - value j ≤ (m : Int) at this
        omega
