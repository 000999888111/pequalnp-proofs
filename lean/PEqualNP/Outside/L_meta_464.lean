import Mathlib.Tactic.Ring
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_464

lemma decode {m K u v p z : ℕ} (hK : 0 < K) (hv : v < m) (hp1 : 1 ≤ p) (hp2 : p ≤ K)
    (hz : z + 1 = m + K * (u * m + v) + p) :
    m ≤ z ∧ (z - m) / K = u * m + v ∧ (z - m) % K = p - 1 ∧
      (u * m + v) / m = u ∧ (u * m + v) % m = v := by
  have hm : 0 < m := by omega
  have hmz : m ≤ z := by
    generalize K * (u * m + v) = T at hz
    omega
  have h1 : (z - m) / K = u * m + v ∧ (z - m) % K = p - 1 := by
    rw [Nat.div_mod_unique hK]
    constructor
    · generalize K * (u * m + v) = T at hz ⊢
      omega
    · omega
  have h2 : (u * m + v) / m = u ∧ (u * m + v) % m = v := by
    rw [Nat.div_mod_unique hm]
    exact ⟨by ring, hv⟩
  exact ⟨hmz, h1.1, h1.2, h2.1, h2.2⟩

lemma internal_lt {m k : ℕ} (u v : Fin m) {i : ℕ} (hi : i < 2 * k) :
    m + 2 * k * (u.val * m + v.val) + i < m + 2 * k * (m * m) := by
  have hu : u.val + 1 ≤ m := u.isLt
  have hv : v.val < m := v.isLt
  have huv : u.val * m + v.val + 1 ≤ m * m := by
    calc
      u.val * m + v.val + 1 ≤ u.val * m + m := by omega
      _ = (u.val + 1) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m hu
  calc
    m + 2 * k * (u.val * m + v.val) + i <
        m + 2 * k * (u.val * m + v.val) + 2 * k := by omega
    _ = m + 2 * k * (u.val * m + v.val + 1) := by ring
    _ ≤ m + 2 * k * (m * m) := Nat.add_le_add_left (Nat.mul_le_mul_left _ huv) _

lemma mul_add_inj {d a b i j : ℕ} (hi : i < d) (hj : j < d)
    (h : d * a + i = d * b + j) : a = b ∧ i = j := by
  have hab : a = b := by
    rcases lt_trichotomy a b with hab | hab | hba
    · have hmul := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hab)
      simp only [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at hmul
      omega
    · exact hab
    · have hmul := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hba)
      simp only [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at hmul
      omega
  subst b
  exact ⟨rfl, Nat.add_left_cancel h⟩

theorem cycle_lb :
    ∀ (m k : ℕ) (H : SimpleGraph (Fin m)) (Q : Fin m → Fin m → ℕ → Fin (m + 2 * k * (m * m)) → Prop) (S : SimpleGraph (Fin (m + 2 * k * (m * m)))), 1 ≤ k → (∀ (u v : Fin m) (p : ℕ) (x : Fin (m + 2 * k * (m * m))), Q u v p x ↔ (p = 0 ∧ x.val = u.val) ∨ (p = 2 * k + 1 ∧ x.val = v.val) ∨ (1 ≤ p ∧ p ≤ 2 * k ∧ x.val + 1 = m + 2 * k * (u.val * m + v.val) + p)) → (∀ x y : Fin (m + 2 * k * (m * m)), S.Adj x y ↔ ∃ u v : Fin m, u < v ∧ H.Adj u v ∧ ∃ p : ℕ, p ≤ 2 * k ∧ ((Q u v p x ∧ Q u v (p + 1) y) ∨ (Q u v p y ∧ Q u v (p + 1) x))) → ∀ (x : Fin (m + 2 * k * (m * m))) (c : S.Walk x x), c.IsCycle → 6 * k + 3 ≤ c.length := by
  intro m k H Q S hk hQ hS x c hc
  have q_unique : ∀ (u v : Fin m) (p : ℕ) (a b : Fin (m + 2 * k * (m * m))),
      Q u v p a → Q u v p b → a = b := by
    intro u v p a b ha hb
    apply Fin.ext
    rcases (hQ u v p a).1 ha with ⟨_, ha'⟩ | ⟨_, ha'⟩ | ⟨_, _, ha'⟩ <;>
      rcases (hQ u v p b).1 hb with ⟨_, hb'⟩ | ⟨_, hb'⟩ | ⟨_, _, hb'⟩ <;>
      omega
  have inner_adj_val : ∀ {a b : Fin (m + 2 * k * (m * m))},
      S.Adj a b → m ≤ a.val → m ≤ b.val → b.val = a.val + 1 ∨ a.val = b.val + 1 := by
    intro a b hab hma hmb
    obtain ⟨u, v, -, -, p, -, h⟩ := (hS a b).1 hab
    have hu := u.isLt; have hv := v.isLt
    rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · rcases (hQ u v p a).1 ha with ⟨_, ha'⟩ | ⟨_, ha'⟩ | ⟨_, _, ha'⟩ <;>
        rcases (hQ u v (p + 1) b).1 hb with ⟨_, hb'⟩ | ⟨_, hb'⟩ | ⟨_, _, hb'⟩ <;>
        omega
    · rcases (hQ u v p b).1 hb with ⟨_, hb'⟩ | ⟨_, hb'⟩ | ⟨_, _, hb'⟩ <;>
        rcases (hQ u v (p + 1) a).1 ha with ⟨_, ha'⟩ | ⟨_, ha'⟩ | ⟨_, _, ha'⟩ <;>
        omega
  have inner_step : ∀ {u v : Fin m} {r : ℕ} {a b : Fin (m + 2 * k * (m * m))},
      u < v → 1 ≤ r → r ≤ 2 * k → Q u v r a → S.Adj a b →
      Q u v (r - 1) b ∨ Q u v (r + 1) b := by
    intro u v r a b _ hr1 hr2 ha hab
    rcases (hQ u v r a).1 ha with ⟨h0, _⟩ | ⟨hhi, _⟩ | ⟨_, _, haval⟩
    · omega
    · omega
    · obtain ⟨_, hblk1, hrem1, hbu1, hbv1⟩ := decode (by omega) v.isLt hr1 hr2 haval
      obtain ⟨u', v', -, -, p', hp', h⟩ := (hS a b).1 hab
      rcases h with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
      · rcases (hQ u' v' p' a).1 ha' with ⟨_, ha0⟩ | ⟨_, ha1⟩ | ⟨hp1', hp2', haval'⟩
        · omega
        · omega
        · obtain ⟨_, hblk2, hrem2, hbu2, hbv2⟩ := decode (by omega) v'.isLt hp1' hp2' haval'
          have hbe : u'.val * m + v'.val = u.val * m + v.val := hblk2.symm.trans hblk1
          have hue : u' = u := Fin.ext (by rw [← hbu2, ← hbu1, hbe])
          have hve : v' = v := Fin.ext (by rw [← hbv2, ← hbv1, hbe])
          have hpe : p' = r := by omega
          subst hue hve hpe
          exact Or.inr hb'
      · rcases (hQ u' v' (p' + 1) a).1 ha' with ⟨_, ha0⟩ | ⟨_, ha1⟩ | ⟨hp1', hp2', haval'⟩
        · omega
        · omega
        · obtain ⟨_, hblk2, hrem2, hbu2, hbv2⟩ := decode (by omega) v'.isLt hp1' hp2' haval'
          have hbe : u'.val * m + v'.val = u.val * m + v.val := hblk2.symm.trans hblk1
          have hue : u' = u := Fin.ext (by rw [← hbu2, ← hbu1, hbe])
          have hve : v' = v := Fin.ext (by rw [← hbv2, ← hbv1, hbe])
          have hpe : p' = r - 1 := by omega
          subst hue hve hpe
          exact Or.inl hb'
  have exists_hub : ∃ i ≤ c.length, (c.getVert i).val < m := by
    by_contra hno
    push Not at hno
    have h3 : 3 ≤ c.length := hc.three_le_length
    have hstep : ∀ i < c.length,
        (c.getVert (i + 1)).val = (c.getVert i).val + 1 ∨
        (c.getVert i).val = (c.getVert (i + 1)).val + 1 := by
      intro i hi
      exact inner_adj_val (c.adj_getVert_succ hi) (hno i (by omega)) (hno (i + 1) (by omega))
    rcases hstep 0 (by omega) with hup | hdn
    · have hup_all : ∀ i, i < c.length → (c.getVert (i + 1)).val = (c.getVert i).val + 1 := by
        intro i hi
        induction i with
        | zero => exact hup
        | succ j ih =>
          have hprev := ih (by omega)
          rcases hstep (j + 1) hi with hok | hback
          · exact hok
          · have hneq := hc.getVert_sub_one_ne_getVert_add_one (i := j + 1) (by omega)
            rw [show j + 1 + 1 = j + 2 by omega] at hback
            rw [show j + 1 - 1 = j by omega, show j + 1 + 1 = j + 2 by omega] at hneq
            exact absurd (Fin.ext (by omega)) hneq
      have hval : ∀ i, i ≤ c.length → (c.getVert i).val = (c.getVert 0).val + i := by
        intro i hi
        induction i with
        | zero => simp
        | succ j ih =>
          have h1 := ih (by omega)
          have h2 := hup_all j (by omega)
          omega
      have hend := hval c.length le_rfl
      rw [c.getVert_length, c.getVert_zero] at hend
      omega
    · have hdn_all : ∀ i, i < c.length → (c.getVert i).val = (c.getVert (i + 1)).val + 1 := by
        intro i hi
        induction i with
        | zero => exact hdn
        | succ j ih =>
          have hprev := ih (by omega)
          rcases hstep (j + 1) hi with hback | hok
          · have hneq := hc.getVert_sub_one_ne_getVert_add_one (i := j + 1) (by omega)
            rw [show j + 1 + 1 = j + 2 by omega] at hback
            rw [show j + 1 - 1 = j by omega, show j + 1 + 1 = j + 2 by omega] at hneq
            exact absurd (Fin.ext (by omega)) hneq
          · exact hok
      have hval : ∀ i, i ≤ c.length → (c.getVert i).val + i = (c.getVert 0).val := by
        intro i hi
        induction i with
        | zero => simp
        | succ j ih =>
          have h1 := ih (by omega)
          have h2 := hdn_all j (by omega)
          omega
      have hend := hval c.length le_rfl
      rw [c.getVert_length, c.getVert_zero] at hend
      omega
  obtain ⟨i₀, -, hi₀⟩ := exists_hub
  let h₀ := c.getVert i₀
  have hh₀ : h₀ ∈ c.support := c.getVert_mem_support i₀
  let c' := c.rotate h₀ hh₀
  have hlen : c'.length = c.length := c.length_rotate h₀ hh₀
  have hc' : c'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hh₀).mpr hc
  suffices hgoal : 6 * k + 3 ≤ c'.length by omega
  have next_hub : ∀ t : ℕ, t < c'.length → (c'.getVert t).val < m →
      t + (2 * k + 1) ≤ c'.length ∧ ∃ u v : Fin m, u < v ∧
        ((∀ r, r ≤ 2 * k + 1 → Q u v r (c'.getVert (t + r))) ∨
         (∀ r, r ≤ 2 * k + 1 → Q u v (2 * k + 1 - r) (c'.getVert (t + r)))) := by
    intro t ht htm
    have hadj0 : S.Adj (c'.getVert t) (c'.getVert (t + 1)) := c'.adj_getVert_succ ht
    obtain ⟨u, v, huv, -, p, hp, h⟩ := (hS (c'.getVert t) (c'.getVert (t + 1))).1 hadj0
    have hv := v.isLt; have hu := u.isLt
    have hcases : (Q u v 0 (c'.getVert t) ∧ Q u v 1 (c'.getVert (t + 1))) ∨
        (Q u v (2 * k + 1) (c'.getVert t) ∧ Q u v (2 * k) (c'.getVert (t + 1))) := by
      rcases h with ⟨hA, hB⟩ | ⟨hB, hA⟩
      · rcases (hQ u v p _).1 hA with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, htval⟩
        · exact Or.inl ⟨hA, hB⟩
        · omega
        · have := Nat.le_add_right m (2 * k * (u.val * m + v.val)); omega
      · rcases (hQ u v (p + 1) _).1 hA with ⟨h0, _⟩ | ⟨hptop, _⟩ | ⟨_, _, htval⟩
        · omega
        · have hp2 : p = 2 * k := by omega
          subst hp2
          exact Or.inr ⟨hA, hB⟩
        · have := Nat.le_add_right m (2 * k * (u.val * m + v.val)); omega
    rcases hcases with ⟨hQ0, hQ1⟩ | ⟨hQtop, hQpre⟩
    · have hf : ∀ r, r ≤ 2 * k + 1 → t + r ≤ c'.length ∧ Q u v r (c'.getVert (t + r)) := by
        intro r
        induction r using Nat.strong_induction_on with
        | ind r ih =>
          intro hr
          cases r with
          | zero => exact ⟨by omega, by simpa using hQ0⟩
          | succ r =>
            by_cases hr0 : r = 0
            · subst hr0; exact ⟨by omega, by simpa using hQ1⟩
            · obtain ⟨htr, hQr⟩ := ih r (Nat.lt_succ_self r) (by omega)
              have htr_m : m ≤ (c'.getVert (t + r)).val := by
                rcases (hQ u v r _).1 hQr with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, _, hval⟩
                · omega
                · omega
                · have := Nat.le_add_right m (2 * k * (u.val * m + v.val)); omega
              have htr_lt : t + r < c'.length := by
                rcases lt_or_eq_of_le htr with hlt | heq
                · exact hlt
                · have : (c'.getVert (t + r)).val = h₀.val := by rw [heq, c'.getVert_length]
                  omega
              have hadjr : S.Adj (c'.getVert (t + r)) (c'.getVert (t + r + 1)) := c'.adj_getVert_succ htr_lt
              refine ⟨by omega, ?_⟩
              rcases inner_step huv (by omega) (by omega) hQr hadjr with hback | hfwd
              · have ⟨_, hQprev⟩ := ih (r - 1) (by omega) (by omega)
                have heq_idx : t + r - 1 = t + (r - 1) := by omega
                have hsame : c'.getVert (t + r - 1) = c'.getVert (t + r + 1) := by
                  rw [heq_idx]
                  exact q_unique u v (r - 1) _ _ hQprev hback
                exact absurd hsame (hc'.getVert_sub_one_ne_getVert_add_one (i := t + r) (by omega))
              · exact hfwd
      exact ⟨(hf (2 * k + 1) le_rfl).1, u, v, huv, Or.inl (fun r hr => (hf r hr).2)⟩
    · have hb : ∀ r, r ≤ 2 * k + 1 → t + r ≤ c'.length ∧ Q u v (2 * k + 1 - r) (c'.getVert (t + r)) := by
        intro r
        induction r using Nat.strong_induction_on with
        | ind r ih =>
          intro hr
          cases r with
          | zero => exact ⟨by omega, by simpa using hQtop⟩
          | succ r =>
            by_cases hr0 : r = 0
            · subst hr0
              refine ⟨by omega, ?_⟩
              simpa [show 2 * k + 1 - 1 = 2 * k by omega] using hQpre
            · obtain ⟨htr, hQr⟩ := ih r (Nat.lt_succ_self r) (by omega)
              have htr_m : m ≤ (c'.getVert (t + r)).val := by
                rcases (hQ u v (2 * k + 1 - r) _).1 hQr with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, _, hval⟩
                · omega
                · omega
                · have := Nat.le_add_right m (2 * k * (u.val * m + v.val)); omega
              have htr_lt : t + r < c'.length := by
                rcases lt_or_eq_of_le htr with hlt | heq
                · exact hlt
                · have : (c'.getVert (t + r)).val = h₀.val := by rw [heq, c'.getVert_length]
                  omega
              have hadjr : S.Adj (c'.getVert (t + r)) (c'.getVert (t + r + 1)) := c'.adj_getVert_succ htr_lt
              refine ⟨by omega, ?_⟩
              rcases inner_step huv (by omega) (by omega) hQr hadjr with hdown | hup
              · simpa [show 2 * k + 1 - r - 1 = 2 * k + 1 - (r + 1) by omega, show t + r + 1 = t + (r + 1) by omega] using hdown
              · have ⟨_, hQprev⟩ := ih (r - 1) (by omega) (by omega)
                have heq_idx : t + r - 1 = t + (r - 1) := by omega
                have hq_idx : 2 * k + 1 - (r - 1) = (2 * k + 1 - r) + 1 := by omega
                rw [hq_idx] at hQprev
                have hsame : c'.getVert (t + r - 1) = c'.getVert (t + r + 1) := by
                  rw [heq_idx]
                  exact q_unique u v ((2 * k + 1 - r) + 1) _ _ hQprev hup
                exact absurd hsame (hc'.getVert_sub_one_ne_getVert_add_one (i := t + r) (by omega))
      exact ⟨(hb (2 * k + 1) le_rfl).1, u, v, huv, Or.inr (fun r hr => (hb r hr).2)⟩
  have q0_val : ∀ (u v : Fin m) (z : Fin (m + 2 * k * (m * m))), Q u v 0 z → z.val = u.val := by
    intro u v z hz
    rcases (hQ u v 0 z).1 hz with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ <;> omega
  have qtop_val : ∀ (u v : Fin m) (z : Fin (m + 2 * k * (m * m))), Q u v (2 * k + 1) z → z.val = v.val := by
    intro u v z hz
    rcases (hQ u v (2 * k + 1) z).1 hz with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h, _⟩ <;> omega
  have hlt0 : 0 < c'.length := lt_of_lt_of_le (by omega) hc'.three_le_length
  have h0m : (c'.getVert 0).val < m := by rw [c'.getVert_zero]; exact hi₀
  obtain ⟨h2k1, u₁, v₁, huv₁, hleg₁⟩ := next_hub 0 hlt0 h0m
  have hend₁_ne : c'.getVert (2 * k + 1) ≠ h₀ := by
    intro heq
    have hv0 : (c'.getVert (2 * k + 1)).val = h₀.val := congrArg Fin.val heq
    have h0' : (c'.getVert 0).val = h₀.val := by rw [c'.getVert_zero]
    have huv₁' : u₁.val < v₁.val := huv₁
    rcases hleg₁ with hf | hb
    · have hz0 := q0_val u₁ v₁ (c'.getVert 0) (by simpa using hf 0 (by omega))
      have hz1 := qtop_val u₁ v₁ (c'.getVert (2 * k + 1)) (by simpa using hf (2 * k + 1) le_rfl)
      omega
    · have hz0 := qtop_val u₁ v₁ (c'.getVert 0) (by simpa using hb 0 (by omega))
      have hz1 := q0_val u₁ v₁ (c'.getVert (2 * k + 1)) (by simpa [Nat.sub_self] using hb (2 * k + 1) le_rfl)
      omega
  have h2k1' : 2 * k + 1 ≤ c'.length := by simpa using h2k1
  have h2k1_ne : 2 * k + 1 ≠ c'.length := fun heq =>
    hend₁_ne ((hc'.getVert_endpoint_iff h2k1').2 (Or.inr heq))
  have h2k1_lt : 2 * k + 1 < c'.length := lt_of_le_of_ne h2k1' h2k1_ne
  have h2k1_m : (c'.getVert (2 * k + 1)).val < m := by
    rcases hleg₁ with hf | hb
    · have hz := qtop_val u₁ v₁ (c'.getVert (2 * k + 1)) (by simpa using hf (2 * k + 1) le_rfl)
      omega
    · have hz := q0_val u₁ v₁ (c'.getVert (2 * k + 1)) (by simpa [Nat.sub_self] using hb (2 * k + 1) le_rfl)
      omega
  obtain ⟨h4k2, u₂, v₂, huv₂, hleg₂⟩ := next_hub (2 * k + 1) h2k1_lt h2k1_m
  have hend₂_ne : c'.getVert (4 * k + 2) ≠ h₀ := by
    intro heq
    have h4val : (c'.getVert (4 * k + 2)).val = (c'.getVert 0).val := by
      rw [heq, c'.getVert_zero]
    have huv₁' : u₁.val < v₁.val := huv₁
    have huv₂' : u₂.val < v₂.val := huv₂
    have h4eq : (2 * k + 1) + (2 * k + 1) = 4 * k + 2 := by omega
    rcases hleg₁ with hf₁ | hb₁ <;> rcases hleg₂ with hf₂ | hb₂
    · have e0 := q0_val u₁ v₁ (c'.getVert 0) (by simpa using hf₁ 0 (by omega))
      have e1 := qtop_val u₁ v₁ (c'.getVert (2 * k + 1)) (by simpa using hf₁ (2 * k + 1) le_rfl)
      have e2 := q0_val u₂ v₂ (c'.getVert (2 * k + 1)) (by simpa using hf₂ 0 (by omega))
      have e3 := qtop_val u₂ v₂ (c'.getVert (4 * k + 2)) (by simpa [h4eq] using hf₂ (2 * k + 1) le_rfl)
      omega
    · have e0 := q0_val u₁ v₁ (c'.getVert 0) (by simpa using hf₁ 0 (by omega))
      have e1 := qtop_val u₁ v₁ (c'.getVert (2 * k + 1)) (by simpa using hf₁ (2 * k + 1) le_rfl)
      have e2 := qtop_val u₂ v₂ (c'.getVert (2 * k + 1)) (by simpa using hb₂ 0 (by omega))
      have e3 := q0_val u₂ v₂ (c'.getVert (4 * k + 2)) (by simpa [h4eq, Nat.sub_self] using hb₂ (2 * k + 1) le_rfl)
      have hue : u₂ = u₁ := Fin.ext (by omega)
      have hve : v₂ = v₁ := Fin.ext (by omega)
      have hqA : Q u₁ v₁ (2 * k) (c'.getVert (2 * k)) := by simpa using hf₁ (2 * k) (by omega)
      have hqB : Q u₁ v₁ (2 * k) (c'.getVert (2 * k + 2)) := by
        have h := hb₂ 1 (by omega)
        rw [hue, hve, show (2 * k + 1) + 1 = 2 * k + 2 by omega, show 2 * k + 1 - 1 = 2 * k by omega] at h
        exact h
      have hsame := q_unique u₁ v₁ (2 * k) _ _ hqA hqB
      have hneq := hc'.getVert_sub_one_ne_getVert_add_one (i := 2 * k + 1) (by omega)
      rw [show (2 * k + 1) - 1 = 2 * k by omega, show (2 * k + 1) + 1 = 2 * k + 2 by omega] at hneq
      exact absurd hsame hneq
    · have e0 := qtop_val u₁ v₁ (c'.getVert 0) (by simpa using hb₁ 0 (by omega))
      have e1 := q0_val u₁ v₁ (c'.getVert (2 * k + 1)) (by simpa [Nat.sub_self] using hb₁ (2 * k + 1) le_rfl)
      have e2 := q0_val u₂ v₂ (c'.getVert (2 * k + 1)) (by simpa using hf₂ 0 (by omega))
      have e3 := qtop_val u₂ v₂ (c'.getVert (4 * k + 2)) (by simpa [h4eq] using hf₂ (2 * k + 1) le_rfl)
      have hue : u₂ = u₁ := Fin.ext (by omega)
      have hve : v₂ = v₁ := Fin.ext (by omega)
      have hqA : Q u₁ v₁ 1 (c'.getVert (2 * k)) := by
        simpa [show 2 * k + 1 - 2 * k = 1 by omega] using hb₁ (2 * k) (by omega)
      have hqB : Q u₁ v₁ 1 (c'.getVert (2 * k + 2)) := by
        have h := hf₂ 1 (by omega)
        rw [hue, hve, show (2 * k + 1) + 1 = 2 * k + 2 by omega] at h
        exact h
      have hsame := q_unique u₁ v₁ 1 _ _ hqA hqB
      have hneq := hc'.getVert_sub_one_ne_getVert_add_one (i := 2 * k + 1) (by omega)
      rw [show (2 * k + 1) - 1 = 2 * k by omega, show (2 * k + 1) + 1 = 2 * k + 2 by omega] at hneq
      exact absurd hsame hneq
    · have e0 := qtop_val u₁ v₁ (c'.getVert 0) (by simpa using hb₁ 0 (by omega))
      have e1 := q0_val u₁ v₁ (c'.getVert (2 * k + 1)) (by simpa [Nat.sub_self] using hb₁ (2 * k + 1) le_rfl)
      have e2 := qtop_val u₂ v₂ (c'.getVert (2 * k + 1)) (by simpa using hb₂ 0 (by omega))
      have e3 := q0_val u₂ v₂ (c'.getVert (4 * k + 2)) (by simpa [h4eq, Nat.sub_self] using hb₂ (2 * k + 1) le_rfl)
      omega
  have h4k2_ne : 4 * k + 2 ≠ c'.length := fun heq =>
    hend₂_ne ((hc'.getVert_endpoint_iff (show 4 * k + 2 ≤ c'.length by omega)).2 (Or.inr heq))
  have h4k2_lt : 4 * k + 2 < c'.length := lt_of_le_of_ne (by omega) h4k2_ne
  have h4k2_m : (c'.getVert (4 * k + 2)).val < m := by
    have h4eq : (2 * k + 1) + (2 * k + 1) = 4 * k + 2 := by omega
    rcases hleg₂ with hf | hb
    · have hz := qtop_val u₂ v₂ (c'.getVert (4 * k + 2)) (by simpa [h4eq] using hf (2 * k + 1) le_rfl)
      omega
    · have hz := q0_val u₂ v₂ (c'.getVert (4 * k + 2)) (by simpa [h4eq, Nat.sub_self] using hb (2 * k + 1) le_rfl)
      omega
  obtain ⟨h6k3, -⟩ := next_hub (4 * k + 2) h4k2_lt h4k2_m
  omega

end PEqualNP.Outside.L_meta_464

theorem PEqualNP.Outside.L_meta_464 :
    ∀ (m k : ℕ) (H : SimpleGraph (Fin m)) (Q : Fin m → Fin m → ℕ → Fin (m + 2 * k * (m * m)) → Prop) (S : SimpleGraph (Fin (m + 2 * k * (m * m)))), 1 ≤ k → (∀ (u v : Fin m) (p : ℕ) (x : Fin (m + 2 * k * (m * m))), Q u v p x ↔ (p = 0 ∧ x.val = u.val) ∨ (p = 2 * k + 1 ∧ x.val = v.val) ∨ (1 ≤ p ∧ p ≤ 2 * k ∧ x.val + 1 = m + 2 * k * (u.val * m + v.val) + p)) → (∀ x y : Fin (m + 2 * k * (m * m)), S.Adj x y ↔ ∃ u v : Fin m, u < v ∧ H.Adj u v ∧ ∃ p : ℕ, p ≤ 2 * k ∧ ((Q u v p x ∧ Q u v (p + 1) y) ∨ (Q u v p y ∧ Q u v (p + 1) x))) → ∀ (x : Fin (m + 2 * k * (m * m))) (c : S.Walk x x), c.IsCycle → 6 * k + 3 ≤ c.length :=
  PEqualNP.Outside.L_meta_464.cycle_lb
